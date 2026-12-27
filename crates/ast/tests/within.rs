//! `--within` and `--not-asked`: only one folder's findings are reported and counted, and what is left out has a reason.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use std::fs;
use std::path::Path;
use std::process::Command;

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, text).unwrap();
}

/// Crates in `lib/` , `external/` and `externals/`, each with one denied and one warned finding.
fn workspace() -> tempfile::TempDir {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(
        r,
        "Cargo.toml",
        "[workspace]\nmembers = [\"lib/a\", \"external/b\", \"externals/c\"]\n",
    );
    for dir in ["lib/a", "external/b", "externals/c"] {
        let name = dir.replace('/', "-");
        write(
            r,
            &format!("{dir}/Cargo.toml"),
            &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
        );
        write(
            r,
            &format!("{dir}/src/lib.rs"),
            "fn f() { println!(\"x\"); eprintln!(\"y\"); }\n",
        );
    }
    write(
        r,
        "verus-lint.toml",
        "[ast.rules.no-print]\nkind = \"crate_hygiene\"\nforbid_macros = [\"println\"]\nlevel = \"deny\"\n\
         [ast.rules.no-eprint]\nkind = \"crate_hygiene\"\nforbid_macros = [\"eprintln\"]\nlevel = \"warn\"\n",
    );
    t
}

/// (exit code, stdout, stderr) of the binary at `root`.
fn lint(root: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_verus-lint-ast"))
        .current_dir(root)
        .args(args)
        .output()
        .unwrap();
    (
        out.status.code().unwrap(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

/// The `level[rule]: file` heads of the findings.
fn heads(stdout: &str) -> Vec<String> {
    stdout
        .lines()
        .filter(|l| !l.starts_with(' '))
        .map(|l| l.splitn(3, ':').take(2).collect::<Vec<_>>().join(":"))
        .collect()
}

#[test]
fn only_the_folders_findings_are_reported_and_counted() {
    let t = workspace();
    let (rc, all, _) = lint(t.path(), &[]);
    assert_eq!((rc, heads(&all).len()), (1, 6), "control: {all}");
    for dir in ["external", "external/", "./external"] {
        let (rc, out, _) = lint(t.path(), &["--within", dir]);
        assert_eq!(rc, 1);
        assert_eq!(
            heads(&out),
            [
                "error[no-print]: external/b/src/lib.rs",
                "warning[no-eprint]: external/b/src/lib.rs"
            ],
            "{dir}: `externals` is another folder"
        );
    }
    // Clean there, red elsewhere: the exit status is the folder's.
    write(t.path(), "external/b/src/lib.rs", "fn f() {}\n");
    let (rc, out, _) = lint(t.path(), &["--within", "external"]);
    assert_eq!((rc, out.as_str()), (0, ""));
}

#[test]
fn a_rule_left_out_has_a_name_and_a_reason() {
    let t = workspace();
    let args = ["--within", "external", "--not-asked", "left.toml"];
    write(
        t.path(),
        "left.toml",
        "# why each\nno-print = \"its author's own business\"\n",
    );
    let (rc, out, _) = lint(t.path(), &args);
    assert_eq!(
        (rc, heads(&out)),
        (0, vec!["warning[no-eprint]: external/b/src/lib.rs".into()])
    );
    for (text, want) in [
        ("no-prnt = \"why\"\n", "no rule instance is named `no-prnt`"),
        ("no-print = \" \"\n", "`no-print` has no reason"),
        ("no-print\n", "a line is `<rule> = \"<reason>\"`"),
        (
            "[no-print]\nreason = \"why\"\n",
            "a line is `<rule> = \"<reason>\"`",
        ),
    ] {
        write(t.path(), "left.toml", text);
        let (rc, out, err) = lint(t.path(), &args);
        assert_eq!((rc, out.as_str()), (2, ""), "{text}");
        assert!(err.contains(want), "{err}");
    }
    fs::remove_file(t.path().join("left.toml")).unwrap();
    assert_eq!(lint(t.path(), &args).0, 2, "a list that is not there");
    assert_eq!(lint(t.path(), &args[2..]).0, 2, "a list without a folder");
}

#[test]
fn a_file_that_does_not_parse_is_reported_there() {
    let t = workspace();
    write(t.path(), "external/b/src/lib.rs", "fn f( {\n");
    let (rc, out, _) = lint(t.path(), &["--within", "external"]);
    assert_eq!(
        (rc, heads(&out)),
        (1, vec!["error[parse]: external/b/src/lib.rs".into()])
    );
}

#[test]
fn a_folder_with_nothing_in_it_is_no_verdict() {
    let t = workspace();
    for dir in ["exernal", "external/b/src/lib.rs", ""] {
        let (rc, out, err) = lint(t.path(), &["--within", dir]);
        assert_eq!((rc, out.as_str()), (2, ""), "{dir}");
        assert!(
            err.contains("no file of the workspace is in that folder"),
            "{err}"
        );
    }
}
