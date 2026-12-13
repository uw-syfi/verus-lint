//! `--parse-cache`: findings are the same with or without the cache, and an entry is reused only
//! for exactly the inputs it was computed from (content, path, crate, config, build). Each test
//! is a negative control for one key part: change it between two runs over one cache directory
//! and the changed result must show.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use std::fs;
use std::path::Path;
use std::sync::Arc;
use verus_lint_ast::{
    AstConfig, Diagnostic, ParseCache, RuleRegistry, RunOptions, Workspace, parse::ParsedFile, run,
};

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, text).unwrap();
}

fn fixture(root: &Path) {
    write(
        root,
        "Cargo.toml",
        "[workspace]\nmembers = [\"spec/*\", \"lib/*\"]\n",
    );
    write(
        root,
        "spec/a/Cargo.toml",
        "[package]\nname = \"spec-a\"\nversion = \"0.1.0\"\n",
    );
    write(
        root,
        "lib/b/Cargo.toml",
        "[package]\nname = \"lib-b\"\nversion = \"0.1.0\"\n",
    );
    write(
        root,
        "spec/a/src/lib.rs",
        "verus! { spec fn s() -> int { 1 } }\n",
    );
    write(
        root,
        "lib/b/src/lib.rs",
        "pub fn f() -> u64 { 1 }\nmod tests;\n",
    );
    write(root, "lib/b/src/tests.rs", "fn t() { println!(\"x\"); }\n");
}

const CFG: &str = r#"
[ast.rules.no-exec]
kind = "no_exec_layers"
include = ["spec/**"]

[ast.rules.no-print]
kind = "crate_hygiene"
forbid_macros = ["println"]
tests = true

[ast.rules.surface]
kind = "public_surface"
include = ["lib/*/src/lib.rs"]
allow = ["fn f"]
"#;

/// Rendered findings, and the cache's (parse hits, parse misses, findings hits, findings misses).
fn lint(root: &Path, cfg: &str, cache: &Arc<ParseCache>) -> (Vec<String>, [usize; 4]) {
    let before = [
        cache.hits(),
        cache.misses(),
        cache.finding_hits(),
        cache.finding_misses(),
    ];
    let cfg = AstConfig::from_toml(cfg).unwrap();
    let ws = Workspace::load_with(root, &cfg.test_files, &cfg.skip_dirs, Some(cache)).unwrap();
    let opts = RunOptions {
        cache: Some(cache.clone()),
        ..RunOptions::default()
    };
    let r = run(&ws, &cfg, &RuleRegistry::with_builtins(), &opts).unwrap();
    let after = [
        cache.hits(),
        cache.misses(),
        cache.finding_hits(),
        cache.finding_misses(),
    ];
    let d = r.diagnostics.iter().map(Diagnostic::render).collect();
    (d, [0, 1, 2, 3].map(|i| after[i] - before[i]))
}

/// The same run without a cache.
fn lint_uncached(root: &Path, cfg: &str) -> Vec<String> {
    let cfg = AstConfig::from_toml(cfg).unwrap();
    let ws = Workspace::load(root, &cfg.test_files, &cfg.skip_dirs).unwrap();
    let r = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap();
    r.diagnostics.iter().map(Diagnostic::render).collect()
}

fn setup() -> (tempfile::TempDir, tempfile::TempDir, Arc<ParseCache>) {
    let t = tempfile::tempdir().unwrap();
    fixture(t.path());
    let c = tempfile::tempdir().unwrap();
    let cache = Arc::new(ParseCache::with_build(c.path(), [1; 32]).unwrap());
    (t, c, cache)
}

#[test]
fn second_run_reads_everything_from_the_cache_with_the_same_findings() {
    let (t, _c, cache) = setup();
    let plain = lint_uncached(t.path(), CFG);
    assert!(plain.iter().any(|d| d.contains("println")), "{plain:#?}");
    let (cold, n) = lint(t.path(), CFG, &cache);
    assert_eq!(n, [0, 3, 0, 3]);
    let (warm, n) = lint(t.path(), CFG, &cache);
    assert_eq!(n, [3, 0, 3, 0]);
    assert_eq!(cold, plain);
    assert_eq!(warm, plain);
}

#[test]
fn a_changed_file_is_parsed_again_and_its_plant_found() {
    let (t, _c, cache) = setup();
    let (clean, _) = lint(t.path(), CFG, &cache);
    assert!(!clean.iter().any(|d| d.contains("no-exec")), "{clean:#?}");
    write(
        t.path(),
        "spec/a/src/lib.rs",
        "verus! { spec fn s() -> int { 1 } exec fn planted() {} }\n",
    );
    let (d, n) = lint(t.path(), CFG, &cache);
    assert_eq!(
        n,
        [2, 1, 2, 1],
        "only the changed file is parsed and judged again"
    );
    assert!(
        d.iter()
            .any(|x| x.contains("no-exec") && x.contains("planted")),
        "{d:#?}"
    );
    assert_eq!(d, lint_uncached(t.path(), CFG));
    // Back to the old content: its entries are still valid and are reused.
    write(
        t.path(),
        "spec/a/src/lib.rs",
        "verus! { spec fn s() -> int { 1 } }\n",
    );
    let (d, n) = lint(t.path(), CFG, &cache);
    assert_eq!(n, [3, 0, 3, 0]);
    assert_eq!(d, clean);
}

#[test]
fn the_same_content_at_another_path_is_its_own_entry() {
    let (t, _c, cache) = setup();
    lint(t.path(), CFG, &cache);
    // The println file's bytes, now also at a path no rule judges as test code.
    write(
        t.path(),
        "lib/b/src/extra.rs",
        "fn t() { println!(\"x\"); }\n",
    );
    let (d, n) = lint(t.path(), CFG, &cache);
    assert_eq!(n, [3, 1, 3, 1]);
    assert!(d.iter().any(|x| x.contains("lib/b/src/extra.rs")), "{d:#?}");
}

#[test]
fn a_config_change_judges_every_file_again() {
    let (t, _c, cache) = setup();
    let (d, _) = lint(t.path(), CFG, &cache);
    assert!(!d.iter().any(|x| x.contains("`pub fn f`")), "{d:#?}");
    let cfg = CFG.replace("allow = [\"fn f\"]", "allow = [\"fn g\"]");
    let (d, n) = lint(t.path(), &cfg, &cache);
    assert_eq!(n, [3, 0, 0, 3], "parses are reused, findings are not");
    assert!(d.iter().any(|x| x.contains("`pub fn f`")), "{d:#?}");
    assert_eq!(d, lint_uncached(t.path(), &cfg));
}

#[test]
fn a_renamed_crate_judges_its_files_again() {
    let (t, _c, cache) = setup();
    let cfg = CFG.replace("allow = [\"fn f\"]", "allow = [\"fn g\"]");
    let (d, _) = lint(t.path(), &cfg, &cache);
    assert!(d.iter().any(|x| x.contains("surface of `lib-b`")), "{d:#?}");
    write(
        t.path(),
        "lib/b/Cargo.toml",
        "[package]\nname = \"lib-renamed\"\nversion = \"0.1.0\"\n",
    );
    let (d, n) = lint(t.path(), &cfg, &cache);
    assert_eq!(
        n,
        [3, 0, 1, 2],
        "the renamed crate's two files are judged again"
    );
    assert!(
        d.iter().any(|x| x.contains("surface of `lib-renamed`")),
        "{d:#?}"
    );
    assert_eq!(d, lint_uncached(t.path(), &cfg));
}

#[test]
fn another_build_never_reads_this_builds_entries() {
    let (t, c, cache) = setup();
    lint(t.path(), CFG, &cache);
    let other = Arc::new(ParseCache::with_build(c.path(), [2; 32]).unwrap());
    let (_, n) = lint(t.path(), CFG, &other);
    assert_eq!(n, [0, 3, 0, 3]);
}

#[test]
fn an_unreadable_entry_is_a_miss() {
    let (t, c, cache) = setup();
    let (clean, _) = lint(t.path(), CFG, &cache);
    let mut entries = Vec::new();
    for d in fs::read_dir(c.path()).unwrap() {
        for e in fs::read_dir(d.unwrap().path()).unwrap() {
            entries.push(e.unwrap().path());
        }
    }
    assert_eq!(entries.len(), 6, "three parses and three findings sets");
    for (i, e) in entries.iter().enumerate() {
        let mut bytes = fs::read(e).unwrap();
        if i % 2 == 0 {
            bytes.truncate(bytes.len() / 2);
        } else {
            let last = bytes.len() - 1;
            bytes[last] ^= 0xff;
            bytes.push(0);
            bytes.truncate(40);
        }
        fs::write(e, bytes).unwrap();
    }
    let (d, n) = lint(t.path(), CFG, &cache);
    assert_eq!(n, [0, 3, 0, 3]);
    assert_eq!(d, clean);
}

#[test]
fn every_fact_survives_the_round_trip() {
    let src = "#![allow(x)]\nuse a::b as c;\ntype T = u8;\nmod m;\n\
               #[derive(Clone)]\npub struct S { pub f: u64 }\npub enum E { A }\n\
               pub const K: u8 = 1;\npub static V: u8 = 2;\npub trait Tr {}\npub union U { a: u8 }\n\
               impl Tr for S {}\nmacro_rules! mm { () => {} }\n\
               verus! {\n\
               spec fn s(x: int) -> int { match x { 0 => 1, _ => x } }\n\
               proof fn p() ensures true { reveal(s); let ghost g = 1int; \
               #[cfg(x)] let tracked t = 1int; #[cfg(y)] proof { } }\n\
               fn e(v: Vec<u8>) -> (r: u64) requires v.len() > 0 { let c = |a: u8| a; 2 }\n\
               broadcast use foo;\n\
               }\n\
               #[cfg(test)]\nmod tests { fn t() {} }\n";
    let c = tempfile::tempdir().unwrap();
    let cache = ParseCache::with_build(c.path(), [3; 32]).unwrap();
    let fresh = ParsedFile::parse("a/src/lib.rs", src.to_string(), false);
    let (first, _) = cache.parse("a/src/lib.rs", src.to_string(), false);
    let (second, _) = cache.parse("a/src/lib.rs", src.to_string(), false);
    assert_eq!((cache.misses(), cache.hits()), (1, 1));
    assert!(fresh.parse_error.is_none(), "{:?}", fresh.parse_error);
    for (what, n) in [
        ("surface", fresh.surface.len()),
        ("cfg_ghost_stmts", fresh.cfg_ghost_stmts.len()),
        ("fns", fresh.fns.len()),
        ("tokens", fresh.tokens.len()),
    ] {
        assert!(n > 0, "the fixture exercises {what}");
    }
    assert_eq!(format!("{first:?}"), format!("{fresh:?}"));
    assert_eq!(format!("{second:?}"), format!("{fresh:?}"));
}
