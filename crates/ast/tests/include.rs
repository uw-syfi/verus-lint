//! A config split with a top-level `include`: the same findings as one file, and every way a
//! split config is refused. Each refusal test has a negative control that is accepted.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use std::fs;
use std::path::Path;
use std::process::Command;

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, text).unwrap();
}

const NO_EXEC: &str = "[ast.rules.no-exec]\nkind = \"no_exec_layers\"\ninclude = [\"spec/**\"]\n";
const NO_PRINT: &str = "[ast.rules.no-print]\nkind = \"crate_hygiene\"\nforbid_macros = [\"println\"]\nlevel = \"warn\"\n";
const GATE: &str = "[ast.rules.gate]\nkind = \"crate_hygiene\"\ntest_modules_gated = true\n";

/// A two-crate workspace with findings for all three instances.
fn workspace() -> tempfile::TempDir {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(
        r,
        "Cargo.toml",
        "[workspace]\nmembers = [\"spec/a\", \"lib/b\"]\n",
    );
    for (dir, name) in [("spec/a", "spec-a"), ("lib/b", "lib-b")] {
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
    write(r, "spec/a/src/tests.rs", "fn t() {}\n");
    write(r, "lib/b/src/lib.rs", "fn f() { println!(\"x\"); }\n");
    write(r, "lib/b/src/other.rs", "fn g() { println!(\"y\"); }\n");
    t
}

/// Run the binary in `root` with config `cfg` (relative to `root`): (exit code, stdout, stderr).
fn lint(root: &Path, cfg: &str, extra: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_verus-lint-ast"))
        .current_dir(root)
        .args(["--config", cfg, "--format", "json"])
        .args(extra)
        .output()
        .unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

/// `split/verus-lint.toml` (workspace root `..`) with `main_rules`, and `files` in
/// `split/verus-lint.d/`.
fn split(r: &Path, main_rules: &str, files: &[(&str, &str)]) {
    write(
        r,
        "split/verus-lint.toml",
        &format!(
            "include = [\"verus-lint.d\"]\n\n[ast]\nroot = \"..\"\ntest_files = [\"**/tests.rs\"]\n\n{main_rules}"
        ),
    );
    for (name, text) in files {
        write(r, &format!("split/verus-lint.d/{name}"), text);
    }
}

#[test]
fn split_config_gives_the_same_findings() {
    let t = workspace();
    let r = t.path();
    write(
        r,
        "one.toml",
        &format!("[ast]\ntest_files = [\"**/tests.rs\"]\n\n{NO_EXEC}\n{NO_PRINT}\n{GATE}"),
    );
    split(
        r,
        GATE,
        &[("no-exec.toml", NO_EXEC), ("README.md", "not a config\n")],
    );
    // A single included file works as well as a directory.
    write(r, "split/extra.toml", NO_PRINT);
    let main = fs::read_to_string(r.join("split/verus-lint.toml")).unwrap();
    fs::write(
        r.join("split/verus-lint.toml"),
        main.replace("[\"verus-lint.d\"]", "[\"verus-lint.d\", \"extra.toml\"]"),
    )
    .unwrap();
    for extra in [
        &[][..],
        &["--rule", "no-print"][..],
        &["--rule", "crate_hygiene"][..],
        &["--changed", "lib/b/src/lib.rs,spec/a/src/lib.rs"][..],
    ] {
        let one = lint(r, "one.toml", extra);
        let split = lint(r, "split/verus-lint.toml", extra);
        assert_eq!(one.0, split.0, "{extra:?}: {}", split.2);
        assert_eq!(one.1, split.1, "{extra:?}");
        assert!(
            one.1.contains("\"rule\""),
            "{extra:?}: no findings to compare"
        );
    }
    let all = lint(r, "one.toml", &[]).1;
    for id in ["no-exec", "no-print", "gate"] {
        assert!(
            all.contains(&format!("\"rule\": \"{id}\"")),
            "{id} found nothing: {all}"
        );
    }
    // Negative control: without one included file the findings differ.
    fs::remove_file(r.join("split/verus-lint.d/no-exec.toml")).unwrap();
    assert_ne!(
        lint(r, "one.toml", &[]).1,
        lint(r, "split/verus-lint.toml", &[]).1
    );
}

#[test]
fn duplicate_id_across_included_files_is_refused() {
    let t = workspace();
    let r = t.path();
    split(r, "", &[("a.toml", NO_PRINT), ("b.toml", NO_PRINT)]);
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains(
            "rule instance `no-print` is defined twice: in split/verus-lint.d/a.toml and in split/verus-lint.d/b.toml"
        ),
        "{err}"
    );
    // Negative control: a different id in the second file is accepted.
    write(
        r,
        "split/verus-lint.d/b.toml",
        &NO_PRINT.replace("no-print", "no-print-2"),
    );
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 0, "{err}");
}

#[test]
fn duplicate_id_between_main_and_included_file_is_refused() {
    let t = workspace();
    let r = t.path();
    split(r, NO_PRINT, &[("no-print.toml", NO_PRINT)]);
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains(
            "rule instance `no-print` is defined twice: in split/verus-lint.toml and in split/verus-lint.d/no-print.toml"
        ),
        "{err}"
    );
    // Negative control: the instance in the main file only.
    fs::remove_file(r.join("split/verus-lint.d/no-print.toml")).unwrap();
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 0, "{err}");
}

#[test]
fn unknown_top_level_key_in_included_file_is_refused() {
    let t = workspace();
    let r = t.path();
    for (bad, what) in [
        ("include = [\"x\"]\n", "top-level key `include`"),
        ("[rules]\ndirs = []\n", "top-level key `rules`"),
        ("[ast]\ntest_files = []\n", "key `ast.test_files`"),
    ] {
        split(r, "", &[("a.toml", &format!("{bad}{NO_PRINT}"))]);
        let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
        assert_eq!(code, 2, "{err}");
        assert!(
            err.contains(&format!("split/verus-lint.d/a.toml: {what} is not allowed")),
            "{err}"
        );
    }
    // Negative control: the rule table alone.
    split(r, "", &[("a.toml", NO_PRINT)]);
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 0, "{err}");
}

#[test]
fn missing_include_path_is_refused() {
    let t = workspace();
    let r = t.path();
    split(r, "", &[]);
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains(
            "include `verus-lint.d` in split/verus-lint.toml: split/verus-lint.d is neither a file nor a directory"
        ),
        "{err}"
    );
    // Negative control: the directory exists (an empty one is fine).
    fs::create_dir_all(r.join("split/verus-lint.d")).unwrap();
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 0, "{err}");
}

#[test]
fn config_errors_name_the_file_of_the_instance() {
    let t = workspace();
    let r = t.path();
    let bogus = "[ast.rules.bad]\nkind = \"no_such_rule\"\n";
    split(r, "", &[("bad.toml", bogus)]);
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("split/verus-lint.d/bad.toml: [ast.rules.bad]: unknown rule `no_such_rule`"),
        "{err}"
    );
    // A schema error is reported against the included file too.
    split(
        r,
        "",
        &[(
            "bad.toml",
            "[ast.rules.bad]\nkind = \"crate_hygiene\"\ntests = 3\n",
        )],
    );
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("split/verus-lint.d/bad.toml: [ast.rules.bad]"),
        "{err}"
    );
    // An instance in the main file of a split config names the main file.
    split(r, bogus, &[]);
    fs::remove_file(r.join("split/verus-lint.d/bad.toml")).unwrap();
    let (code, _, err) = lint(r, "split/verus-lint.toml", &[]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("split/verus-lint.toml: [ast.rules.bad]: unknown rule"),
        "{err}"
    );
    // Without `include` the message is unchanged: no file prefix.
    write(r, "one.toml", bogus);
    let (code, _, err) = lint(r, "one.toml", &[]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("error: [ast.rules.bad]: unknown rule `no_such_rule`"),
        "{err}"
    );
}
