//! Rule `unread_mod`, on real directories: each way a compiled file can escape the lint is refused with its reason,
//! and each legal way to name a module file passes.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use std::fs;
use std::path::Path;
use verus_lint_ast::{AstConfig, RuleRegistry, RunOptions, Workspace, run};

const CFG: &str = r#"
[ast]
skip_dirs = ["vendored"]

[ast.rules.markers]
kind = "tcb_boundary"
forbid = ["external_body"]
tests = true
reason = "nowhere"

[ast.rules.unread-mod]
kind = "unread_mod"
tests = true
includes = []
"#;
/// What each hidden file holds: `markers` refuses it wherever it is read.
const TRUSTED: &str = "#[verifier::external_body]\npub fn f() {}\n";

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, text).unwrap();
}

/// A workspace of one member, `a`, holding `files` (paths from the workspace root); `links` are (link, target).
fn workspace(files: &[(&str, &str)], links: &[(&str, &str)]) -> tempfile::TempDir {
    let t = tempfile::tempdir().unwrap();
    let r = t.path();
    write(
        r,
        "ws/Cargo.toml",
        "[workspace]\nmembers = [\"a\", \"b*\"]\n",
    );
    write(r, "ws/a/Cargo.toml", "[package]\nname = \"a\"\n");
    for (p, text) in files {
        write(&r.join("ws"), p, text);
    }
    for (link, target) in links {
        let at = r.join("ws").join(link);
        fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::os::unix::fs::symlink(target, at).unwrap();
    }
    t
}

/// The findings as `rule file:line message`.
fn findings(files: &[(&str, &str)], links: &[(&str, &str)]) -> Vec<String> {
    findings_with(CFG, files, links)
}

/// [`findings`] under the configuration `cfg`.
fn findings_with(cfg: &str, files: &[(&str, &str)], links: &[(&str, &str)]) -> Vec<String> {
    let t = workspace(files, links);
    let cfg = AstConfig::from_toml(cfg).unwrap();
    let ws = Workspace::load(&t.path().join("ws"), &cfg.test_files, &cfg.skip_dirs).unwrap();
    let out = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap();
    let at = |f: &Option<String>| f.clone().unwrap_or_default();
    out.diagnostics
        .iter()
        .map(|d| format!("{} {}:{} {}", d.rule, at(&d.file), d.line, d.message))
        .collect()
}

/// `files` and `links` give exactly the finding `want` (and none of `markers`: no rule sees the hidden file).
#[track_caller]
fn refused(files: &[(&str, &str)], links: &[(&str, &str)], want: &str) {
    assert_eq!(findings(files, links), [format!("unread-mod {want}")]);
}

/// The finding for `file`, which nothing reaches, for the reason `why`.
fn dead(file: &str, why: &str) -> String {
    format!("unread-mod {file}:1 no crate root leads to this file, so it is not compiled: {why}")
}

/// `files` give exactly the finding that `file` is not compiled, for the reason `why`.
#[track_caller]
fn unreached(files: &[(&str, &str)], file: &str, why: &str) {
    assert_eq!(findings(files, &[]), [dead(file, why)]);
}

#[test]
fn a_file_in_a_directory_the_walk_does_not_enter() {
    refused(
        &[
            ("a/src/lib.rs", "mod target;"),
            ("a/src/target/mod.rs", TRUSTED),
        ],
        &[],
        "a/src/lib.rs:1 `mod target`: the lint did not read its file `a/src/target/mod.rs`: `a/src/target` is a directory the lint does not enter",
    );
    refused(
        &[
            ("a/src/lib.rs", "mod vendored;"),
            ("a/src/vendored.rs", "mod x;"),
            ("a/src/vendored/x.rs", TRUSTED),
        ],
        &[],
        "a/src/vendored.rs:1 `mod x`: the lint did not read its file `a/src/vendored/x.rs`: `a/src/vendored` is a directory the lint does not enter",
    );
}

#[test]
fn a_file_behind_a_symlink() {
    let real = ("other/x.rs", TRUSTED);
    refused(
        &[("a/src/lib.rs", "mod x;"), real],
        &[("a/src/x.rs", "../../other/x.rs")],
        "a/src/lib.rs:1 `mod x`: the lint did not read its file `a/src/x.rs`: `a/src/x.rs` is a symlink, which the lint does not follow",
    );
    refused(
        &[("a/src/lib.rs", "mod d { mod x; }"), real],
        &[("a/src/d", "../../other")],
        "a/src/lib.rs:1 `mod d::x`: the lint did not read its file `a/src/d/x.rs`: `a/src/d` is a symlink, which the lint does not follow",
    );
    // By name this is `a/src/x.rs`, which was read; the compiler goes through the link to `other/x.rs`.
    let got = findings(
        &[
            ("a/src/lib.rs", "#[path = \"d/../x.rs\"] mod x;"),
            ("a/src/x.rs", ""),
            real,
            ("other/deep/y.rs", ""),
        ],
        &[("a/src/d", "../../other/deep")],
    );
    let link = "unread-mod a/src/lib.rs:1 `mod x`: the lint did not read its file `a/src/x.rs`: `a/src/d` is a symlink, which the lint does not follow";
    let not_that_one = dead("a/src/x.rs", "no `mod x;` in `a/src/lib.rs`");
    assert_eq!(got, [link.to_string(), not_that_one]);
}

#[test]
fn a_file_in_a_crate_that_is_no_member() {
    refused(
        &[
            ("a/src/lib.rs", "mod n;"),
            ("a/src/n/Cargo.toml", "[package]\nname = \"n\""),
            ("a/src/n/mod.rs", TRUSTED),
        ],
        &[],
        "a/src/lib.rs:1 `mod n`: the lint did not read its file `a/src/n/mod.rs`: `a/src/n` has a `Cargo.toml` of its own and is no member of the workspace",
    );
}

#[test]
fn a_file_a_path_attribute_names() {
    let lib = |p: &str| format!("#[path = \"{p}\"] mod x;");
    let case = |p: &str, file: &str, why: &str| {
        let want = format!(
            "a/src/lib.rs:1 `mod x`: the lint did not read its file `{}`: {why}",
            file.trim_start_matches("./")
        );
        refused(&[("a/src/lib.rs", &lib(p)), (file, TRUSTED)], &[], &want);
    };
    case(
        "../../loose/x.rs",
        "loose/x.rs",
        "no crate of the workspace holds it",
    );
    case("x.inc", "a/src/x.inc", "its name does not end in `.rs`");
    case(
        "../target/x.rs",
        "a/target/x.rs",
        "`a/target` is a directory the lint does not enter",
    );
    case("../../../x.rs", "../x.rs", "it is outside the workspace");
    // The same file in one configuration only, beside one that was read.
    refused(
        &[
            (
                "a/src/lib.rs",
                "#[cfg_attr(feature = \"f\", path = \"../../loose/x.rs\")] mod x;",
            ),
            ("a/src/x.rs", ""),
            ("loose/x.rs", TRUSTED),
        ],
        &[],
        "a/src/lib.rs:1 `mod x`: the lint did not read its file `loose/x.rs`: no crate of the workspace holds it",
    );
}

#[test]
fn a_file_that_does_not_parse() {
    let got = findings(
        &[("a/src/lib.rs", "mod x;"), ("a/src/x.rs", "pub fn f( {}")],
        &[],
    );
    assert_eq!(got.len(), 2, "{got:#?}");
    assert!(
        got[0]
            .starts_with("unread-mod a/src/lib.rs:1 `mod x`: its file `a/src/x.rs` does not parse"),
        "{got:#?}"
    );
    assert!(
        got[1].starts_with("parse a/src/x.rs:1 verus_syn cannot parse this file"),
        "{got:#?}"
    );
}

#[test]
fn a_file_that_is_not_utf8() {
    let t = workspace(&[("a/src/lib.rs", "mod x;")], &[]);
    fs::write(t.path().join("ws/a/src/x.rs"), b"// \xff\n").unwrap();
    let cfg = AstConfig::from_toml(CFG).unwrap();
    let ws = Workspace::load(&t.path().join("ws"), &cfg.test_files, &cfg.skip_dirs).unwrap();
    let out = run(
        &ws,
        &cfg,
        &RuleRegistry::with_builtins(),
        &RunOptions::default(),
    )
    .unwrap();
    let got: Vec<&str> = out.diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(got.len(), 2, "{got:#?}");
    assert!(
        got[0].contains("`mod x`: its file `a/src/x.rs` does not parse")
            && got[0].contains("cannot read it"),
        "{got:#?}"
    );
}

#[test]
fn a_mod_with_no_file() {
    refused(
        &[("a/src/lib.rs", "#[cfg(feature = \"gen\")]\nmod x;")],
        &[],
        "a/src/lib.rs:2 `mod x`: no file at `a/src/x.rs` or `a/src/x/mod.rs`",
    );
    refused(
        &[("a/src/lib.rs", "#[path = \"gen.rs\"] mod x;")],
        &[],
        "a/src/lib.rs:1 `mod x`: no file at `a/src/gen.rs`",
    );
}

#[test]
fn a_mod_the_lint_cannot_settle() {
    let inside = |line: u32| {
        format!(
            "a/src/lib.rs:{line} `mod` inside a macro: its file is known only once the macro is expanded"
        )
    };
    for (src, line) in [
        ("macro_rules! m { ($n:ident) => { mod $n; } }", 1),
        (
            "macro_rules! m { ($($t:tt)*) => { $($t)* } }\nm! { mod target; }",
            2,
        ),
        (
            "macro_rules! m { ($k:tt $n:ident) => { $k $n; } }\nm!(mod target);",
            2,
        ),
    ] {
        refused(
            &[("a/src/lib.rs", src), ("a/src/target/mod.rs", TRUSTED)],
            &[],
            &inside(line),
        );
    }
    let unclear =
        "its `path` attribute is no plain string, or depends on a `cfg` of the module around it";
    refused(
        &[(
            "a/src/lib.rs",
            "#[cfg_attr(feature = \"f\", path = \"../../loose\")] mod o { mod x; }",
        )],
        &[],
        &format!("a/src/lib.rs:1 `mod o::x`: {unclear}"),
    );
}

#[test]
fn a_crate_root_that_was_not_read() {
    refused(
        &[
            (
                "a/Cargo.toml",
                "[package]\nname = \"a\"\n[lib]\npath = \"target/lib.rs\"",
            ),
            ("a/target/lib.rs", TRUSTED),
        ],
        &[],
        "a/Cargo.toml:0 the lint did not read `a/target/lib.rs` (`[lib]` of `a`): `a/target` is a directory the lint does not enter",
    );
    refused(
        &[("a/src/lib.rs", ""), ("other/t.rs", TRUSTED)],
        &[("a/tests/t.rs", "../../other/t.rs")],
        "a/Cargo.toml:0 the lint did not read `a/tests/t.rs` (by its place a crate root of `a`): `a/tests/t.rs` is a symlink, which the lint does not follow",
    );
}

/// Files as (path, text).
type Files = &'static [(&'static str, &'static str)];

/// Each legal form: what it is, the files that use it, and the file it names.
const FORMS: &[(&str, Files, &str)] = &[
    (
        "x.rs beside lib.rs",
        &[("a/src/lib.rs", "mod x;")],
        "a/src/x.rs",
    ),
    ("x/mod.rs", &[("a/src/lib.rs", "mod x;")], "a/src/x/mod.rs"),
    (
        "under x/ from x.rs",
        &[("a/src/lib.rs", "mod x;"), ("a/src/x.rs", "mod y;")],
        "a/src/x/y.rs",
    ),
    (
        "beside x/mod.rs",
        &[("a/src/lib.rs", "mod x;"), ("a/src/x/mod.rs", "mod y;")],
        "a/src/x/y.rs",
    ),
    (
        "a raw name",
        &[("a/src/lib.rs", "mod r#type;")],
        "a/src/type.rs",
    ),
    (
        "inside verus!",
        &[("a/src/lib.rs", "verus! { mod x; }")],
        "a/src/x.rs",
    ),
    (
        "in an inline module",
        &[("a/src/lib.rs", "mod o { pub mod x; }")],
        "a/src/o/x.rs",
    ),
    (
        "in an inline module of x.rs",
        &[
            ("a/src/lib.rs", "mod x;"),
            ("a/src/x.rs", "mod o { mod y; }"),
        ],
        "a/src/x/o/y.rs",
    ),
    (
        "#[path] beside x.rs",
        &[
            ("a/src/lib.rs", "mod x;"),
            ("a/src/x.rs", "#[path = \"x_tests.rs\"] mod tests;"),
        ],
        "a/src/x_tests.rs",
    ),
    (
        "a mod in a #[path] file",
        &[
            ("a/src/lib.rs", "#[path = \"d/x.rs\"] mod x;"),
            ("a/src/d/x.rs", "mod y;"),
        ],
        "a/src/d/y.rs",
    ),
    (
        "#[path] on an inline module",
        &[("a/src/lib.rs", "#[path = \"d\"] mod o { mod x; }")],
        "a/src/d/x.rs",
    ),
    (
        "#[path] into another member",
        &[
            ("a/src/lib.rs", "#[path = \"../../b/src/x.rs\"] mod x;"),
            ("b/Cargo.toml", "[package]\nname = \"b\""),
        ],
        "b/src/x.rs",
    ),
    (
        "a cfg-gated module",
        &[(
            "a/src/lib.rs",
            "#[cfg(all(feature = \"f\", not(test)))] mod x;",
        )],
        "a/src/x.rs",
    ),
    (
        "a path in one configuration",
        &[
            (
                "a/src/lib.rs",
                "#[cfg_attr(feature = \"f\", path = \"y.rs\")] mod x;",
            ),
            ("a/src/x.rs", ""),
        ],
        "a/src/y.rs",
    ),
    (
        "beside a test's root file",
        &[("a/src/lib.rs", ""), ("a/tests/t.rs", "mod support;")],
        "a/tests/support/mod.rs",
    ),
    (
        "beside a binary's root file",
        &[("a/src/bin/t.rs", "mod x;")],
        "a/src/bin/x.rs",
    ),
    (
        "beside a root the manifest names",
        &[
            (
                "a/Cargo.toml",
                "[package]\nname = \"a\"\n[[bin]]\nname = \"t\"\npath = \"src/t.rs\"",
            ),
            ("a/src/t.rs", "mod x;"),
        ],
        "a/src/x.rs",
    ),
    (
        "beside the build script",
        &[
            (
                "a/Cargo.toml",
                "[package]\nname = \"a\"\nbuild = \"build/b.rs\"",
            ),
            ("a/build/b.rs", "mod x;"),
        ],
        "a/build/x.rs",
    ),
    (
        "an inline module a macro names",
        &[(
            "a/src/lib.rs",
            "macro_rules! m { ($n:ident) => { mod $n { pub fn f() {} } } }\nmod x;",
        )],
        "a/src/x.rs",
    ),
];

/// Every form passes, and each file it names is read under the path the compiler uses: `markers` finds all of them.
#[test]
fn every_legal_form_passes_and_is_read() {
    for (form, files, named) in FORMS {
        let mut all = files.to_vec();
        all.push((named, TRUSTED));
        let got = findings(&all, &[]);
        let read = |g: &String| g.starts_with(&format!("markers {named}:1 "));
        assert!(got.len() == 1 && got.iter().all(read), "{form}: {got:#?}");
    }
}

/// A module of a test's root file is beside it: the place a plain `t.rs` would look is refused as no file.
#[test]
fn a_root_file_and_a_module_file_look_in_different_places() {
    let got = findings(
        &[
            ("a/src/lib.rs", ""),
            ("a/tests/t.rs", "mod x;"),
            ("a/tests/t/x.rs", ""),
        ],
        &[],
    );
    let no_file =
        "unread-mod a/tests/t.rs:1 `mod x`: no file at `a/tests/x.rs` or `a/tests/x/mod.rs`";
    let why = "`a/tests/t.rs` is a crate root or named by `#[path]`, so its modules are beside it and not in `a/tests/t`";
    assert_eq!(got, [no_file.to_string(), dead("a/tests/t/x.rs", why)]);
}

#[test]
fn an_include_is_refused_but_for_one_in_each_file_listed() {
    let includes =
        |line: u32| format!("a/src/lib.rs:{line} `include!` brings in code that no rule reads");
    for src in [
        "include!(\"x.inc\");",
        "pub const T: u8 = std::include!(concat!(env!(\"OUT_DIR\"), \"/t.rs\"));",
        "macro_rules! m { () => { include!(\"x.inc\"); } }",
        "use std::include as bring;",
        "use std::prelude::v1::include as bring; bring!(\"x.inc\");",
        "verus! { include!(\"x.inc\"); }",
    ] {
        refused(
            &[("a/src/lib.rs", src), ("a/src/x.inc", TRUSTED)],
            &[],
            &includes(1),
        );
    }
    let word = "a/src/lib.rs:1 `include` inside a macro, which may call it as `include!`: give another thing another name";
    for src in [
        "macro_rules! m { ($i:ident) => { $i!(\"x.inc\"); } } m!(include);",
        "macro_rules! m { ($($p:tt)*) => { $($p)*!(\"x.inc\"); } } m! { std::include }",
    ] {
        refused(
            &[("a/src/lib.rs", src), ("a/src/x.inc", TRUSTED)],
            &[],
            word,
        );
    }
    let other = "pub struct S { pub include: u8 }\npub fn include(s: &S) -> u8 { assert!(s.include > 0); s.include }";
    assert_eq!(findings(&[("a/src/lib.rs", other)], &[]), [""; 0]);
    let listed = CFG.replace("includes = []", "includes = [\"a/src/lib.rs\"]");
    let got = |src: &str| findings_with(&listed, &[("a/src/lib.rs", src)], &[]);
    assert_eq!(got("include!(\"x.inc\");"), [""; 0]);
    assert_eq!(
        got("include!(\"x.inc\");\ninclude!(\"y.inc\");"),
        [format!("unread-mod {}", includes(2))]
    );
    let unused = "unread-mod :0 `includes` entry `a/src/lib.rs` lets no `include!` pass: delete it";
    assert_eq!(got("const T: &str = include_str!(\"x.inc\");"), [unused]);
}

#[test]
fn a_file_whose_mod_line_is_lost() {
    // Each legal form without the `mod` line that named the file: rustc passes, and the file is not compiled.
    let lib = ("a/src/lib.rs", "pub mod other;");
    let other = ("a/src/other.rs", "");
    let proof = "verus! { proof fn lemma() ensures true {} }";
    unreached(
        &[lib, other, ("a/src/x.rs", proof)],
        "a/src/x.rs",
        "no `mod x;` in `a/src/lib.rs`",
    );
    unreached(
        &[lib, other, ("a/src/x/mod.rs", proof)],
        "a/src/x/mod.rs",
        "no `mod x;` in `a/src/lib.rs`",
    );
    unreached(
        &[lib, other, ("a/src/other/built_of.rs", proof)],
        "a/src/other/built_of.rs",
        "no `mod built_of;` in `a/src/other.rs`",
    );
    unreached(
        &[
            ("a/src/lib.rs", "pub mod o { pub mod y; }"),
            ("a/src/o/y.rs", ""),
            ("a/src/o/x.rs", proof),
        ],
        "a/src/o/x.rs",
        "no `mod x;` in `a/src/lib.rs`",
    );
    unreached(
        &[
            ("a/src/lib.rs", "#[path = \"d/y.rs\"] mod y;"),
            ("a/src/d/y.rs", ""),
            ("a/src/d/x.rs", proof),
        ],
        "a/src/d/x.rs",
        "no `mod x;` in `a/src/d/y.rs`",
    );
    unreached(
        &[
            ("a/src/lib.rs", ""),
            ("a/src/main.rs", ""),
            ("a/src/x.rs", proof),
        ],
        "a/src/x.rs",
        "no `mod x;` in `a/src/lib.rs` or `a/src/main.rs`",
    );
    // Words that are not a `mod` line: a comment, a string, an inline module of the name.
    for text in [
        "// mod x;",
        "/* mod x; */",
        "pub const T: &str = \"mod x;\";",
        "/// mod x;\npub fn f() {}",
        "mod x {}",
        "const T: &str = include_str!(\"x.rs\");",
    ] {
        unreached(
            &[("a/src/lib.rs", text), ("a/src/x.rs", proof)],
            "a/src/x.rs",
            "no `mod x;` in `a/src/lib.rs`",
        );
    }
}

#[test]
fn a_test_file_whose_mod_line_is_lost() {
    let lib = ("a/src/lib.rs", "");
    unreached(
        &[
            lib,
            ("a/tests/t.rs", "mod support;"),
            ("a/tests/support/mod.rs", "mod y;"),
            ("a/tests/support/y.rs", ""),
            ("a/tests/support/x.rs", "#[test] fn t() {}"),
        ],
        "a/tests/support/x.rs",
        "no `mod x;` in `a/tests/support/mod.rs`",
    );
    unreached(
        &[
            lib,
            ("a/tests/dir/main.rs", ""),
            ("a/tests/dir/x.rs", "#[test] fn t() {}"),
        ],
        "a/tests/dir/x.rs",
        "no `mod x;` in `a/tests/dir/main.rs`",
    );
    unreached(
        &[
            lib,
            ("a/tests/t.rs", ""),
            ("a/tests/dir/x.rs", "#[test] fn t() {}"),
        ],
        "a/tests/dir/x.rs",
        "its parent module has no file: neither `a/tests/dir.rs` nor `a/tests/dir/mod.rs` is there",
    );
}

#[test]
fn a_renamed_file_is_named_beside_its_old_mod_line() {
    let got = findings(&[("a/src/lib.rs", "mod x;"), ("a/src/renamed.rs", "")], &[]);
    let old = "unread-mod a/src/lib.rs:1 `mod x`: no file at `a/src/x.rs` or `a/src/x/mod.rs`";
    let new = dead("a/src/renamed.rs", "no `mod renamed;` in `a/src/lib.rs`");
    assert_eq!(got, [old.to_string(), new]);
}

#[test]
fn a_tree_of_lost_files_names_each() {
    let got = findings(
        &[
            ("a/src/lib.rs", ""),
            ("a/src/x.rs", "mod y;"),
            ("a/src/x/y.rs", ""),
            ("a/src/x/z.rs", ""),
        ],
        &[],
    );
    let below = "its parent module `a/src/x.rs` is not reached either";
    assert_eq!(
        got,
        [
            dead("a/src/x.rs", "no `mod x;` in `a/src/lib.rs`"),
            dead("a/src/x/y.rs", below),
            dead("a/src/x/z.rs", below),
        ]
    );
    // Two files that name only each other are no better off.
    let got = findings(
        &[
            ("a/src/lib.rs", ""),
            ("a/src/x.rs", "#[path = \"y.rs\"] mod y;"),
            ("a/src/y.rs", "#[path = \"x.rs\"] mod x;"),
        ],
        &[],
    );
    assert_eq!(got.len(), 2, "{got:#?}");
}

#[test]
fn a_file_a_macro_declares_is_refused_at_the_macro_too() {
    let src = "macro_rules! m { ($n:ident) => { mod $n; } }\nm!(x);";
    let got = findings(&[("a/src/lib.rs", src), ("a/src/x.rs", "")], &[]);
    let at = "unread-mod a/src/lib.rs:1 `mod` inside a macro: its file is known only once the macro is expanded";
    let why = "no `mod x;` in `a/src/lib.rs`";
    assert_eq!(got, [at.to_string(), dead("a/src/x.rs", why)]);
}

#[test]
fn a_file_an_include_names_is_reached() {
    let cfg = CFG.replace("includes = []", "includes = [\"a/src/d/y.rs\"]");
    let files = |src: &'static str| {
        [
            ("a/src/lib.rs", "#[path = \"d/y.rs\"] mod y;"),
            ("a/src/d/y.rs", src),
            ("a/src/d/x.rs", "mod z;"),
            ("a/src/d/z.rs", ""),
        ]
    };
    for src in ["include!(\"x.rs\");", "include! { r#\"../d/x.rs\"# }"] {
        assert_eq!(findings_with(&cfg, &files(src), &[]), [""; 0], "{src}");
    }
    let got = findings_with(&cfg, &files("include!(concat!(\"x\", \".rs\"));"), &[]);
    assert_eq!(got.len(), 2, "a path in pieces is not followed: {got:#?}");
}

/// Which files Cargo takes for a target by name depends on the manifest.
#[test]
fn a_target_cargo_is_told_not_to_look_for() {
    let manifest = |keys: &str| format!("[package]\nname = \"a\"\n{keys}");
    let got = |keys: &str, file: &str| {
        findings(
            &[
                ("a/Cargo.toml", &manifest(keys)),
                ("a/src/lib.rs", ""),
                (file, ""),
            ],
            &[],
        )
    };
    for (keys, file) in [
        ("autotests = false", "a/tests/t.rs"),
        ("autobins = false", "a/src/bin/t.rs"),
        ("autobins = false", "a/src/main.rs"),
        ("autoexamples = false", "a/examples/t.rs"),
        ("autobenches = false", "a/benches/t/main.rs"),
        ("build = false", "a/build.rs"),
        ("build = \"src/lib.rs\"", "a/build.rs"),
        ("autotests = false\n[[test]]\nname = \"u\"", "a/tests/t.rs"),
        (
            "autotests = false\n[[test]]\nname = \"t\"\npath = \"src/lib.rs\"",
            "a/tests/t.rs",
        ),
    ] {
        let got = got(keys, file);
        let is_dead = |g: &String| g.starts_with(&dead(file, ""));
        assert!(
            got.len() == 1 && got.iter().all(is_dead),
            "{keys}: {got:#?}"
        );
    }
    for (keys, file) in [
        ("", "a/tests/t.rs"),
        ("", "a/src/bin/t/main.rs"),
        ("", "a/src/main.rs"),
        ("", "a/build.rs"),
        ("build = true", "a/build.rs"),
        ("autotests = false\n[[test]]\nname = \"t\"", "a/tests/t.rs"),
        (
            "autotests = false\n[[test]]\nname = \"t\"\npath = \"tests/t.rs\"",
            "a/tests/t.rs",
        ),
        (
            "autobenches = false\n[[bench]]\nname = \"t\"",
            "a/benches/t/main.rs",
        ),
        ("autobins = false\n[[bin]]\nname = \"a\"", "a/src/main.rs"),
    ] {
        assert_eq!(got(keys, file), [""; 0], "{keys} {file}");
    }
    let lib = |keys: &str| {
        findings(
            &[
                ("a/Cargo.toml", &manifest(keys)),
                ("a/src/main.rs", ""),
                ("a/src/lib.rs", ""),
            ],
            &[],
        )
    };
    let why = "no `mod lib;` in `a/src/main.rs`";
    let gone = [dead("a/src/lib.rs", why)];
    assert_eq!(lib("[lib]\npath = \"src/main.rs\""), gone);
    assert_eq!(lib("autolib = false"), gone);
    assert_eq!(lib("autolib = false\n[lib]\nname = \"b\""), [""; 0]);
}

/// An instance judges the files of its scope, and a crate outside it may still be the one that names a file.
#[test]
fn a_scope_hides_the_finding_and_not_the_mod_line() {
    let files = [
        ("a/src/lib.rs", "#[path = \"../../b/src/x.rs\"] mod x;"),
        ("a/src/lost.rs", ""),
        ("b/Cargo.toml", "[package]\nname = \"b\""),
        ("b/src/lib.rs", ""),
        ("b/src/x.rs", ""),
        ("b/src/lost.rs", ""),
    ];
    let cfg = CFG.replace("includes = []", "include = [\"b/**\"]");
    let want = dead("b/src/lost.rs", "no `mod lost;` in `b/src/lib.rs`");
    assert_eq!(findings_with(&cfg, &files, &[]), [want]);
}
