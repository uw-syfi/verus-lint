//! The walk enters dot-directories (a `#[path]` module may live in one) but not `.git`, and an
//! ignore file hides nothing from the rules.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use std::fs;
use std::path::Path;
use verus_lint_ast::{AstConfig, RuleRegistry, RunOptions, Workspace, run};

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, text).unwrap();
}

const CFG: &str = r#"
[ast.rules.ghost-cfg]
kind = "ghost_cfg_allowlist"
guard_features = ["mut-*"]

[ast.rules.trust-markers]
kind = "tcb_boundary"
forbid = ["unsafe"]
reason = "in a verified crate"
"#;

/// A crate whose `src/lib.rs` pulls `rel` in with `#[path]`; `rel` holds a gated item and an
/// `unsafe` block. Returns the findings' rule ids and paths.
fn findings(rel: &str, extra: &[(&str, &str)]) -> Vec<(String, String)> {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(
        r,
        "Cargo.toml",
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    );
    write(
        r,
        "src/lib.rs",
        &format!("#[path = \"../{rel}\"]\nmod h;\n"),
    );
    write(
        r,
        rel,
        "#[cfg(not(verus_keep_ghost))]\nfn f() {}\npub fn g() { unsafe {} }\n",
    );
    for (p, text) in extra {
        write(r, p, text);
    }
    let cfg = AstConfig::from_toml(CFG).unwrap();
    let ws = Workspace::load(r, &cfg.test_files, &cfg.skip_dirs).unwrap();
    let out = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap();
    let mut v: Vec<(String, String)> = out
        .diagnostics
        .iter()
        .map(|d| (d.rule.clone(), d.file.clone().unwrap_or_default()))
        .collect();
    v.sort();
    v
}

fn both(path: &str) -> Vec<(String, String)> {
    vec![
        ("ghost-cfg".to_string(), path.to_string()),
        ("trust-markers".to_string(), path.to_string()),
    ]
}

#[test]
fn a_path_module_in_a_dot_directory_is_judged_by_every_rule() {
    assert_eq!(findings(".hidden/h.rs", &[]), both(".hidden/h.rs"));
}

#[test]
fn git_is_not_walked() {
    assert_eq!(findings(".git/h.rs", &[]), []);
}

#[test]
fn an_ignore_file_hides_nothing() {
    let ignored = [(".gitignore", ".hidden/\n"), (".ignore", ".hidden/\n")];
    assert_eq!(findings(".hidden/h.rs", &ignored), both(".hidden/h.rs"));
}
