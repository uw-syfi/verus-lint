//! The runner over a real workspace on disk: crate discovery, `--rule`, `--changed`, levels,
//! test-code policy and parse errors.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use std::fs;
use std::path::Path;
use verus_lint_ast::{AstConfig, Diagnostic, Level, RuleRegistry, RunOptions, Workspace, run};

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
        ..RunOptions::default()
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
        ..RunOptions::default()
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

/// A workspace where `lib/dirty` prints, `lib/clean` does not, and `lib/mixed` has one printing
/// file and one clean file; the config (on disk, so findings name its lines) excludes all three
/// plus a path that matches no file.
fn unused_exclude_fixture(flag: bool, split: bool) -> (tempfile::TempDir, AstConfig) {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(r, "Cargo.toml", "[workspace]\nmembers = [\"lib/*\"]\n");
    for name in ["dirty", "clean", "mixed"] {
        write(
            r,
            &format!("lib/{name}/Cargo.toml"),
            &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
        );
    }
    write(r, "lib/dirty/src/lib.rs", "fn f() { println!(\"x\"); }\n");
    write(r, "lib/clean/src/lib.rs", "fn f() {}\n");
    write(r, "lib/mixed/src/lib.rs", "mod a;\nfn f() {}\n");
    write(r, "lib/mixed/src/a.rs", "fn g() { println!(\"y\"); }\n");
    let rule = format!(
        "[ast.rules.no-print]\nkind = \"crate_hygiene\"\nforbid_macros = [\"println\"]\n\
         report_unused_exclude = {flag}\nexclude = [\n  \"lib/dirty/**\",\n  \"lib/clean/src/lib.rs\",\n  \
         \"lib/mixed/**\",\n  \"lib/gone/**\",\n]\n"
    );
    if split {
        write(
            r,
            "verus-lint.toml",
            "include = [\"verus-lint.d\"]\n\n[ast]\n",
        );
        write(r, "verus-lint.d/no-print.toml", &rule);
    } else {
        write(r, "verus-lint.toml", &rule);
    }
    let cfg = AstConfig::load(&r.join("verus-lint.toml")).unwrap();
    (t, cfg)
}

fn unused_exclude_run(flag: bool, split: bool, changed: Option<Vec<String>>) -> Vec<String> {
    let (t, cfg) = unused_exclude_fixture(flag, split);
    let ws = Workspace::load(t.path(), &cfg.test_files, &cfg.skip_dirs).unwrap();
    let opts = RunOptions {
        rules: vec![],
        changed,
        ..RunOptions::default()
    };
    let r = run(&ws, &cfg, &RuleRegistry::with_builtins(), &opts).unwrap();
    r.diagnostics.iter().map(Diagnostic::render).collect()
}

#[test]
fn unused_exclude_entries_are_reported() {
    // The literal path names a clean file and the last glob matches no file: both are stale.
    // `lib/dirty/**` keeps out a finding, and `lib/mixed/**` counts because one of its files does.
    let d = unused_exclude_run(true, false, None);
    let want = [
        "error[no-print]: verus-lint.toml:7:1: exclude entry `lib/clean/src/lib.rs` keeps out no finding of `no-print`\n  \
         help: delete the entry: the files it names are clean (report_unused_exclude)",
        "error[no-print]: verus-lint.toml:9:1: exclude entry `lib/gone/**` keeps out no finding of `no-print`\n  \
         help: delete the entry: the files it names are clean (report_unused_exclude)",
    ];
    assert_eq!(d, want, "{d:#?}");
}

#[test]
fn unused_exclude_names_the_included_file() {
    let d = unused_exclude_run(true, true, None);
    assert_eq!(d.len(), 2, "{d:#?}");
    assert!(
        d[0].starts_with(
            "error[no-print]: verus-lint.d/no-print.toml:7:1: exclude entry `lib/clean/src/lib.rs`"
        ),
        "{d:#?}"
    );
}

#[test]
fn unused_exclude_is_off_by_default_and_on_changed_runs() {
    assert_eq!(unused_exclude_run(false, false, None), Vec::<String>::new());
    let changed = Some(vec!["lib/clean/src/lib.rs".into()]);
    assert_eq!(
        unused_exclude_run(true, false, changed),
        Vec::<String>::new()
    );
}

/// A workspace where `lib/a` prints under an allow comment with a reason, prints under a bare one,
/// and carries an allow comment over a line that no longer prints; `lib/t`'s test file carries one
/// too. The instance honors allow comments; `report` sets `report_unused_allow`.
fn unused_allow_run(
    report: bool,
    overridable: bool,
    changed: Option<Vec<String>>,
    allowed: bool,
) -> Result<Vec<String>, String> {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(r, "Cargo.toml", "[workspace]\nmembers = [\"lib/*\"]\n");
    write(
        r,
        "lib/a/Cargo.toml",
        "[package]\nname = \"a\"\nversion = \"0.1.0\"\n",
    );
    write(
        r,
        "lib/a/src/lib.rs",
        "fn kept() {\n    // verus-lint: allow(no-print): the demo prints\n    println!(\"x\");\n}\n\
         fn bare() {\n    // verus-lint: allow(no-print)\n    println!(\"y\");\n}\n\
         fn stale() {\n    // verus-lint: allow(no-print): it printed once\n    let _ = 1;\n}\n\
         fn other() {\n    // verus-lint: allow(another-rule): not ours\n    let _ = 2;\n}\n\
         const S: &str = \"verus-lint: allow(no-print): a string, not a comment\";\nmod tests;\n",
    );
    write(
        r,
        "lib/a/src/tests.rs",
        "// verus-lint: allow(no-print): test code is not judged\nfn t() {}\n",
    );
    write(
        r,
        "verus-lint.toml",
        &format!(
            "[ast.rules.no-print]\nkind = \"crate_hygiene\"\nforbid_macros = [\"println\"]\n\
             overridable = {overridable}\nreport_unused_allow = {report}\n"
        ),
    );
    let cfg = AstConfig::load(&r.join("verus-lint.toml")).map_err(|e| format!("{e:#}"))?;
    let ws = Workspace::load(r, &cfg.test_files, &cfg.skip_dirs).unwrap();
    let opts = RunOptions {
        rules: vec![],
        changed,
        allowed,
        ..RunOptions::default()
    };
    let rep =
        run(&ws, &cfg, &RuleRegistry::with_builtins(), &opts).map_err(|e| format!("{e:#}"))?;
    Ok(rep.diagnostics.iter().map(Diagnostic::render).collect())
}

#[test]
fn unused_allow_comments_are_reported() {
    // The used comment passes; the bare one leaves its finding (and is not stale twice); the
    // stale one is a finding; another rule's comment, a string and test code are not ours.
    let d = unused_allow_run(true, true, None, false).unwrap();
    assert_eq!(d.len(), 2, "{d:#?}");
    assert!(
        d[0].starts_with("error[no-print]: lib/a/src/lib.rs:7:"),
        "{d:#?}"
    );
    assert!(
        d[0].contains("(the allow comment above gives no reason)"),
        "{d:#?}"
    );
    assert!(
        d[1].starts_with(
            "error[no-print]: lib/a/src/lib.rs:10:1: allow comment for `no-print` keeps out no finding"
        ),
        "{d:#?}"
    );
}

#[test]
fn unused_allow_is_off_by_default_on_changed_runs_and_needs_overridable() {
    let d = unused_allow_run(false, true, None, false).unwrap();
    assert!(d.len() == 1 && d[0].contains("gives no reason"), "{d:#?}");
    let d = unused_allow_run(true, true, Some(vec!["lib/a/src/lib.rs".into()]), false).unwrap();
    assert!(
        d.iter().all(|l| !l.contains("keeps out no finding")),
        "{d:#?}"
    );
    let e = unused_allow_run(true, false, None, false).unwrap_err();
    assert!(
        e.contains("`report_unused_allow` needs `overridable`"),
        "{e}"
    );
}

#[test]
fn allowed_lists_the_findings_allow_comments_keep_out() {
    // With --allowed the kept finding prints at level allow, naming its comment; the bare one is
    // still a plain finding, and nothing else changes.
    let d = unused_allow_run(true, true, None, true).unwrap();
    assert_eq!(d.len(), 3, "{d:#?}");
    assert!(
        d.iter()
            .any(|l| l.starts_with("allow[no-print]: lib/a/src/lib.rs:3:")
                && l.contains("(kept out by the allow comment on line 2: the demo prints)")),
        "{d:#?}"
    );
}

/// `note`: every finding of the instance is printed as a line of a report, and none fails the run.
#[test]
fn a_note_instance_prints_and_never_fails() {
    let cfg = AstConfig::from_toml(
        "[ast.rules.no-exec]\nkind = \"no_exec_layers\"\nlevel = \"note\"\ninclude = [\"spec/**\"]\n",
    )
    .unwrap();
    let ws = Workspace::from_memory(
        &[("spec/a/src/lib.rs", "verus! { exec fn e() {} }\n")],
        &cfg.test_files,
    )
    .unwrap();
    let r = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap();
    assert_eq!(r.denied(), 0);
    assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
    assert!(
        r.diagnostics[0].render().starts_with("note[no-exec]: "),
        "{:#?}",
        r.diagnostics
    );
}

/// Runs `no-print` with `counts` over a crate whose `lib.rs` prints twice and whose `a.rs` does not.
fn counts_run(counts: &str, changed: Option<Vec<String>>) -> Vec<String> {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(r, "Cargo.toml", "[workspace]\nmembers = [\"lib\"]\n");
    write(
        r,
        "lib/Cargo.toml",
        "[package]\nname = \"lib\"\nversion = \"0.1.0\"\n",
    );
    write(
        r,
        "lib/src/lib.rs",
        "mod a;\nfn f() { println!(\"x\"); }\nfn g() { println!(\"y\"); }\n",
    );
    write(r, "lib/src/a.rs", "fn h() {}\n");
    write(
        r,
        "verus-lint.toml",
        &format!(
            "[ast.rules.no-print]\nkind = \"crate_hygiene\"\nforbid_macros = [\"println\"]\n\
             [ast.rules.no-print.counts]\n{counts}\n"
        ),
    );
    let cfg = AstConfig::load(&r.join("verus-lint.toml")).unwrap();
    let ws = Workspace::load(r, &cfg.test_files, &cfg.skip_dirs).unwrap();
    let opts = RunOptions {
        changed,
        ..RunOptions::default()
    };
    let r = run(&ws, &cfg, &RuleRegistry::with_builtins(), &opts).unwrap();
    r.diagnostics
        .iter()
        .map(|d| format!("{}: {}", d.line, d.message))
        .collect()
}

#[test]
fn a_counted_file_holds_exactly_its_number() {
    assert_eq!(counts_run("\"lib/src/lib.rs\" = 2", None), [""; 0]);
    // More than the number: each finding is back, with both numbers.
    let more = counts_run("\"lib/src/lib.rs\" = 1", None);
    assert_eq!(more.len(), 2, "{more:#?}");
    assert!(
        more.iter()
            .all(|m| m.ends_with("(the file holds 2 findings, `counts` allows 1)")),
        "{more:#?}"
    );
    // Fewer, none, no such file, and a number of 0: the entry is the finding.
    for (counts, want) in [
        (
            "\"lib/src/lib.rs\" = 3",
            "3 finding(s) of `no-print`, and it holds 2",
        ),
        (
            "\"lib/src/lib.rs\" = 2\n\"lib/src/a.rs\" = 1",
            "1 finding(s) of `no-print`, and it holds 0",
        ),
        (
            "\"lib/src/lib.rs\" = 2\n\"lib/src/gone.rs\" = 1",
            "1 finding(s) of `no-print`, and it holds 0",
        ),
        (
            "\"lib/src/lib.rs\" = 2\n\"lib/src/a.rs\" = 0",
            "0 finding(s) of `no-print`, and it holds 0",
        ),
    ] {
        let got = counts_run(counts, None);
        assert_eq!(got.len(), 1, "{counts}: {got:#?}");
        assert!(got[0].ends_with(want), "{counts}: {got:#?}");
        let line = 4 + counts.lines().count();
        assert!(
            got[0].starts_with(&format!("{line}: ")),
            "{counts}: {got:#?}"
        );
    }
    // A run over some files sees too few of them to call a number too high.
    let some = Some(vec!["lib/src/a.rs".to_string()]);
    assert_eq!(counts_run("\"lib/src/lib.rs\" = 3", some), [""; 0]);
}
