//! The runner over a real workspace on disk: crate discovery, `--rule`, `--changed`, levels,
//! test-code policy and parse errors.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use std::fs;
use std::path::Path;
use verus_lint_ast::{AstConfig, Level, RuleRegistry, RunOptions, Workspace, run};

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, text).unwrap();
}

fn fixture() -> tempfile::TempDir {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(
        r,
        "Cargo.toml",
        "[workspace]\nmembers = [\"spec/*\", \"lib/*\"]\nexclude = [\"lib/skip\"]\n",
    );
    for (dir, name) in [
        ("spec/a", "spec-a"),
        ("lib/b", "lib-b"),
        ("lib/skip", "skip"),
    ] {
        write(
            r,
            &format!("{dir}/Cargo.toml"),
            &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
        );
    }
    write(
        r,
        "spec/a/src/lib.rs",
        "verus! { exec fn e() {} }\nmod tests;\n",
    );
    write(
        r,
        "spec/a/src/tests.rs",
        "verus! { exec fn in_test() {} }\n",
    );
    write(r, "lib/b/src/lib.rs", "fn f() { println!(\"x\"); }\n");
    write(r, "lib/b/src/bad.rs", "fn broken( {\n");
    write(
        r,
        "lib/skip/src/lib.rs",
        "verus! { exec fn skipped() {} }\n",
    );
    write(r, "lib/b/target/x.rs", "fn ignored( {\n");
    t
}

const CFG: &str = r#"
[ast.rules.no-exec]
kind = "no_exec_layers"
include = ["spec/**"]

[ast.rules.no-print]
kind = "crate_hygiene"
forbid_macros = ["println"]
level = "warn"

[ast.rules.gate]
kind = "crate_hygiene"
test_modules_gated = true
"#;

fn go(opts: &RunOptions) -> Vec<String> {
    let t = fixture();
    let cfg = AstConfig::from_toml(CFG).unwrap();
    let ws = Workspace::load(t.path(), &cfg.test_files, &cfg.skip_dirs).unwrap();
    assert_eq!(
        ws.crates
            .iter()
            .map(|c| c.name.as_str())
            .collect::<Vec<_>>(),
        ["lib-b", "spec-a"]
    );
    let r = run(&ws, &cfg, &RuleRegistry::with_builtins(), opts).unwrap();
    r.diagnostics
        .iter()
        .map(|d| {
            format!(
                "{}:{} {:?}",
                d.rule,
                d.file.as_deref().unwrap_or("-"),
                d.level
            )
        })
        .collect()
}

#[test]
fn full_run() {
    let d = go(&RunOptions::default());
    assert_eq!(
        d,
        [
            "parse:lib/b/src/bad.rs Deny",
            "no-print:lib/b/src/lib.rs Warn",
            "no-exec:spec/a/src/lib.rs Deny",
            "gate:spec/a/src/lib.rs Deny",
        ],
        "{d:#?}"
    );
    let _ = Level::Deny;
}

#[test]
fn rule_filter() {
    let d = go(&RunOptions {
        rules: vec!["no_exec_layers".into()],
        changed: None,
    });
    assert_eq!(
        d,
        [
            "parse:lib/b/src/bad.rs Deny",
            "no-exec:spec/a/src/lib.rs Deny"
        ],
        "{d:#?}"
    );
}

#[test]
fn changed_files_only() {
    let d = go(&RunOptions {
        rules: vec![],
        changed: Some(vec!["./lib/b/src/lib.rs".into()]),
    });
    assert_eq!(d, ["no-print:lib/b/src/lib.rs Warn"], "{d:#?}");
}

#[test]
fn unknown_rule_is_an_error() {
    let t = fixture();
    let cfg = AstConfig::from_toml("[ast.rules.x]\nkind = \"nope\"\n").unwrap();
    let ws = Workspace::load(t.path(), &cfg.test_files, &cfg.skip_dirs).unwrap();
    let e = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap_err();
    assert!(e.to_string().contains("unknown rule `nope`"), "{e}");
    let cfg =
        AstConfig::from_toml("[ast.rules.x]\nkind = \"no_exec_layers\"\nbogus = 1\n").unwrap();
    let e = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap_err();
    assert!(e.to_string().contains("bogus"), "{e}");
}

/// Both 0.5.0 kinds load from a config file and run on a crate on disk: a private undocumented
/// const and a bare literal in a function are found, a documented const and its own value are not.
#[test]
fn item_docs_and_magic_literals_from_config() {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(r, "Cargo.toml", "[workspace]\nmembers = [\"lib/*\"]\n");
    write(
        r,
        "lib/c/Cargo.toml",
        "[package]\nname = \"lib-c\"\nversion = \"0.1.0\"\n",
    );
    write(
        r,
        "lib/c/src/lib.rs",
        "/// Bytes in a page.\nconst PAGE: usize = 4096;\nconst ROWS: usize = 64;\n\
         fn f(n: usize) -> usize { n * PAGE + 1000 }\n",
    );
    let cfg = AstConfig::from_toml(
        "[ast.rules.const-docs]\nkind = \"require_item_docs\"\nitems = [\"const\", \"static\"]\n\n\
         [ast.rules.magic]\nkind = \"no_magic_literal\"\nmin = 16\n",
    )
    .unwrap();
    let ws = Workspace::load(r, &cfg.test_files, &cfg.skip_dirs).unwrap();
    let d = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap();
    let got: Vec<_> = d
        .diagnostics
        .iter()
        .map(|d| format!("{}:{}", d.rule, d.line))
        .collect();
    assert_eq!(got, ["const-docs:3", "magic:4"], "{:#?}", d.diagnostics);
}
