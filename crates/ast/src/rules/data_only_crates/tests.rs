use crate::check_snippet;

const CFG: &str = "crates = [\"wire/**\"]\nderives = [\"Clone\", \"Copy\", \"Debug\", \"Default\", \"Eq\", \"PartialEq\"]\n\
                   types = [\"std::boxed::Box\", \"std::collections::BTreeMap\", \"std::option::Option\", \
                   \"std::result::Result\", \"std::string::String\", \"std::vec::Vec\"]\n";
const ROOT: &str = "[workspace]\n[workspace.dependencies]\nids = { path = \"wire/ids\" }\nplain = { path = \"plain\" }\nserde = \"1\"\n";
const IDS: &str = "#![forbid(unsafe_code)]\n#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub struct Id(pub u64);\n";
const GOOD: &str = r#"//! Data.
#![forbid(unsafe_code)]
#![cfg_attr(docsrs, doc = "d")]
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
pub mod rows;
pub use rows::Row;
pub use ids::{self, Id};
pub type Rows<T> = Result<Vec<T>, String>;
/// One.
#[derive(Clone, Default, PartialEq, Debug)]
pub struct One<'a, const N: usize> {
    pub id: Option<ids::Id>,
    pub at: &'a [Row],
    pub by: BTreeMap<String, Box<crate::rows::Row>>,
    pub sizes: ([u8; N], f64, alloc::string::String),
    pub build: fn(&mut dyn std::fmt::Write) -> u64,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Tree { Leaf, Pair { a: i64, b: &'static str } }
/// Whoever serves.
pub trait Serve { type Out: Send; fn go(&mut self, wake: std::task::Waker) -> Self::Out; fn twice(&self) -> u64 { 2 } }
impl One<'_, 3> {
    pub fn new() -> Self { let seen: BTreeSet<u64> = BTreeSet::new(); assert!(!(seen.len() == 1)); Self::default() }
    pub fn text(&self) -> String { let mut s = format!("{}", vec![1].len()); let _ = write!(s, "x"); s }
    pub fn is_leaf(t: Tree) -> bool { matches!(t, Tree::Leaf if !(1 == 2)) }
}
#[cfg(test)]
mod tests;
#[cfg(test)]
mod inline { use std::rc::Rc; struct T(Rc<u8>); impl Drop for T { fn drop(&mut self) {} } }
"#;
const TESTS: &str = "struct T; impl Clone for T { fn clone(&self) -> T { T } }\n";
const ROWS: &str =
    "use super::*;\n#[derive(Clone, PartialEq, Debug)]\npub struct Row { pub id: super::Id }\n";
const DEPS: &str = "[dependencies]\nids.workspace = true\n";

/// The findings of a good workspace with `edits`: a file replaced or added.
fn run(edits: &[(&str, &str)]) -> Vec<String> {
    let manifest = format!("[package]\nname = \"data\"\n{DEPS}");
    let mut files = vec![
        ("Cargo.toml", ROOT),
        ("plain/Cargo.toml", "[package]\nname = \"plain\"\n"),
        (
            "plain/src/lib.rs",
            "pub struct P; impl Drop for P { fn drop(&mut self) {} }\n",
        ),
        ("wire/ids/Cargo.toml", "[package]\nname = \"ids\"\n"),
        ("wire/ids/src/lib.rs", IDS),
        ("wire/data/Cargo.toml", manifest.as_str()),
        ("wire/data/src/lib.rs", GOOD),
        ("wire/data/src/rows.rs", ROWS),
        ("wire/data/src/tests.rs", TESTS),
        ("wire/data/tests/it.rs", TESTS),
    ];
    files.retain(|(p, _)| !edits.iter().any(|(q, _)| p == q));
    files.extend_from_slice(edits);
    check_snippet("data_only_crates", CFG, &files)
        .unwrap()
        .into_iter()
        .map(|d| d.message)
        .collect()
}

/// `src` appended to the good root gives exactly the findings that hold `wants`, in order.
fn refused(src: &str, wants: &[&str]) {
    let d = run(&[("wire/data/src/lib.rs", &format!("{GOOD}{src}\n"))]);
    assert_eq!(d.len(), wants.len(), "{src}\n{d:#?}");
    for (d, w) in d.iter().zip(wants) {
        assert!(
            d.starts_with("wire/data/src/lib.rs:") && d.contains(w),
            "{src}\n{d}\nwant {w}"
        );
    }
}

#[test]
fn good_crates_pass() {
    assert_eq!(run(&[]), Vec::<String>::new());
}

#[test]
fn no_data_crate_passes() {
    let files = [
        ("Cargo.toml", "[workspace]\n"),
        ("plain/src/lib.rs", "unsafe fn f() {}"),
    ];
    assert!(
        check_snippet("data_only_crates", CFG, &files)
            .unwrap()
            .is_empty()
    );
    assert!(
        check_snippet(
            "data_only_crates",
            "crates = []\nderives = []\ntypes = []",
            &files
        )
        .is_err()
    );
}

#[test]
fn a_trait_is_only_derived() {
    for t in [
        "Drop",
        "Clone",
        "PartialEq",
        "Eq",
        "Ord",
        "std::hash::Hash",
        "std::fmt::Display",
        "Serve",
        "From<Row>",
    ] {
        let name = t.split('<').next().unwrap();
        refused(
            &format!("pub struct X; impl {t} for X {{}}"),
            &[&format!("`impl {name}` by hand")],
        );
    }
    refused(
        "fn f() { struct X; impl Drop for X { fn drop(&mut self) {} } }",
        &["`impl Drop` by hand"],
    );
    refused(
        "mod m { impl<T> Clone for super::Rows<T> {} }",
        &["`impl Clone` by hand"],
    );
    refused(
        "#[cfg(any(test, unix))] impl Drop for Row {}",
        &["`impl Drop` by hand"],
    );
    refused("#[derive(Clone, Hash)] pub struct X;", &["`derive(Hash)`"]);
    refused(
        "#[derive(ids::Clone)] pub struct X;",
        &["`derive(ids::Clone)`"],
    );
    refused(
        "#[cfg_attr(all(unix, windows), derive(Hash))] pub struct X;",
        &["`derive(Hash)`"],
    );
    refused(
        "impl Row { fn clone(&self) -> Row { loop {} } fn r#eq(&self) {} }",
        &["method `clone`", "method `r#eq`"],
    );
}

#[test]
fn a_field_is_data() {
    for (t, want) in [
        ("std::task::Waker", "type `std::task::Waker`"),
        ("std::rc::Rc<u8>", "type `std::rc::Rc`"),
        ("Vec<Cell<u8>>", "type `Cell`"),
        ("Box<dyn Send>", "is not data"),
        ("*const u8", "is not data"),
        ("&'static mut u8", "is not data"),
        ("std::task::Row", "type `std::task::Row`"),
        ("std::io::Result<u8>", "type `std::io::Result`"),
        ("thread::Result<u8>", "type `thread::Result`"),
        ("Box<Serve>", "type `Serve`"),
        ("task::Row", "type `task::Row`"),
        ("self::task::Row", "type `self::task::Row`"),
        ("<Row as Serve>::Out", "is not data"),
        (
            "Box<fn() -> dyn Send, A = u8>",
            "an argument the rule cannot read",
        ),
        ("m!()", "is not data"),
    ] {
        let more: &[&str] = if t == "m!()" { &["macro `m!`"] } else { &[] };
        let wants = [&[want], more].concat();
        refused(&format!("pub struct X {{ pub f: {t} }}"), &wants);
        refused(&format!("pub enum X {{ A, B({t}) }}"), &wants);
        refused(&format!("pub type X = ({t}, u8);"), &wants);
    }
    // Before edition 2021 a bare trait name is its trait object.
    refused(
        "mod p { pub trait Tree {} } pub struct X(Box<p::Tree>);",
        &["type `p::Tree`"],
    );
    refused(
        "pub struct X<T>(Vec<T>);",
        &["type parameter `T`", "type `T`"],
    );
    refused(
        "pub enum X<T: Copy> { A(Rows<T>) }",
        &["type parameter `T`", "type `T`"],
    );
}

#[test]
fn an_import_keeps_its_name() {
    refused(
        "mod p { use std::io::Result; }",
        &["`std::io::Result` has the name"],
    );
    refused(
        "mod p { use core::option::Option; use std::fmt::{Write, Error}; }",
        &[],
    );
    refused("pub use std::rc::Rc;", &["`pub use` of `std::rc::Rc`"]);
    refused(
        "pub(crate) use ::std::{rc::{self, Rc}};",
        &["`pub use` of `std::rc::Rc`", "`pub use` of `std::rc`"],
    );
    refused("pub use core;", &["`pub use` of `core`"]);
    refused("use std::task::*;", &["a glob import"]);
    refused("use std::task::Waker as Rowe;", &["`Waker as Rowe`"]);
    refused("use rows::Row as Line;", &["`Row as Line`"]);
    refused(
        "mod p { use std::iter::Tree; }",
        &["`std::iter::Tree` has the name"],
    );
    refused("mod p { use std::rows; }", &["`std::rows` has the name"]);
    refused(
        "mod p { use std::ids::{self}; }",
        &["`std::ids` has the name"],
    );
    refused(
        "extern crate alloc;",
        &["an item a data crate does not hold"],
    );
}

#[test]
fn no_code_out_of_sight() {
    refused(
        "macro_rules! m { () => { impl Drop for Row {} } }",
        &["`macro_rules!` where an item stands"],
    );
    refused(
        "std::thread_local! { static A: u8 = 1; }",
        &["`std::thread_local!` where an item stands"],
    );
    refused(
        "fn f() { thread_local!(static A: u8 = 1); }",
        &["macro `thread_local!`"],
    );
    refused("fn f() { include!(\"x.rs\"); }", &["macro `include!`"]);
    refused(
        "fn f() { vec![{ impl Drop for Row {} }]; }",
        &["`impl` inside a macro's arguments"],
    );
    refused(
        "fn f() { vec![include!(\"x.rs\")]; }",
        &["macro `include!`"],
    );
    refused("trait T { m!(); }", &["inside a `trait`", "macro `m!`"]);
    refused("impl Row { m!(); }", &["inside an `impl`", "macro `m!`"]);
    refused(
        "#[automatically_derived] struct X;",
        &["attribute `automatically_derived`"],
    );
    refused(
        "#[path = \"rows.rs\"] mod rows2;",
        &["`mod rows2`: its file", "attribute `path`"],
    );
    refused(
        "#[cfg_attr(unix, path = \"rows.rs\")] mod rows2;",
        &["`mod rows2`: its file", "attribute `path`"],
    );
    refused(
        "#[doc = include_str!(\"x\")] struct X;",
        &["macro `include_str!`"],
    );
    refused("mod target;", &["`mod target`: its file"]);
}

#[test]
fn no_unsafe_code() {
    let one = |f: &str, src: &str, want: &str| assert_eq!(run(&[(f, src)]), [want]);
    let (lib, ids) = (
        "wire/ids/src/lib.rs",
        IDS.replace("#![forbid(unsafe_code)]", ""),
    );
    let none = "wire/ids/src/lib.rs: no `#![forbid(unsafe_code)]`";
    one(lib, &ids, none);
    one(lib, &format!("#![deny(unsafe_code)]{ids}"), none);
    one(
        lib,
        &format!("#![cfg_attr(unix, forbid(unsafe_code))]{ids}"),
        none,
    );
    one(
        lib,
        &format!("{IDS}unsafe extern \"C\" fn f() {{}}\n"),
        "wire/ids/src/lib.rs:4: `unsafe`",
    );
    one(
        "wire/data/tests/it.rs",
        "fn f() { unsafe {} }",
        "wire/data/tests/it.rs:1: `unsafe`",
    );
    one(
        "wire/data/src/tests.rs",
        "unsafe fn f() {}",
        "wire/data/src/tests.rs:1: `unsafe`",
    );
}

#[test]
fn a_file_the_library_may_compile_is_judged() {
    let bad = "impl Drop for super::Row {}";
    let want = |f: &str| {
        format!("wire/data/src/{f}:1: `impl Drop` by hand: a data crate only derives traits")
    };
    // The same file for the tests and for the library.
    let both = format!("{GOOD}#[cfg(not(test))]\nmod tests;\n");
    let d = run(&[
        ("wire/data/src/lib.rs", &both),
        ("wire/data/src/tests.rs", bad),
    ]);
    assert_eq!(d, [want("tests.rs")]);
    // No `mod` reaches it.
    assert_eq!(run(&[("wire/data/src/lost.rs", bad)]), [want("lost.rs")]);
    // Below a module, and below the tests.
    let nested = format!("{ROWS}mod deep;\n");
    let d = run(&[
        ("wire/data/src/rows.rs", &nested),
        ("wire/data/src/rows/deep/mod.rs", bad),
    ]);
    assert_eq!(d, [want("rows/deep/mod.rs")]);
    let nested = format!("{TESTS}mod deep;\n");
    let d = run(&[
        ("wire/data/src/tests.rs", &nested),
        ("wire/data/src/tests/deep.rs", bad),
    ]);
    assert_eq!(d, Vec::<String>::new());
    let d = run(&[("wire/data/src/lost.rs", "fn f( {")]);
    let want = "wire/data/src/lost.rs:1: cannot be parsed";
    assert!(d.iter().any(|d| d.starts_with(want)), "{d:#?}");
}

#[test]
fn a_dependency_is_a_data_crate() {
    let package = "[package]\nname = \"data\"\n";
    for (deps, place, name, of) in [
        (
            "[dependencies]\nserde = \"1\"\n",
            "dependencies",
            "serde",
            "serde",
        ),
        (
            "[dependencies]\nserde.workspace = true\n",
            "dependencies",
            "serde",
            "serde",
        ),
        (
            "[dependencies]\nids = \"1\"\n",
            "dependencies",
            "ids",
            "ids",
        ),
        (
            "[dependencies]\nids = { package = \"vstd\", version = \"1\" }\n",
            "dependencies",
            "ids",
            "vstd",
        ),
        (
            "[dependencies]\nids = { package = \"plain\", path = \"../../plain\" }\n",
            "dependencies",
            "ids",
            "plain",
        ),
        (
            "[dependencies]\nplain = { path = \"../../plain\", optional = true }\n",
            "dependencies",
            "plain",
            "plain",
        ),
        (
            "[dependencies]\nplain = { path = \"../../../wire/ids\" }\n",
            "dependencies",
            "plain",
            "plain",
        ),
        (
            "[dev-dependencies]\nplain.workspace = true\n",
            "dev-dependencies",
            "plain",
            "plain",
        ),
        (
            "[dev_dependencies]\nplain.workspace = true\n",
            "dev_dependencies",
            "plain",
            "plain",
        ),
        (
            "[build-dependencies]\nplain.workspace = true\n",
            "build-dependencies",
            "plain",
            "plain",
        ),
        (
            "[target.'cfg(unix)'.dependencies]\nlibc = \"1\"\n",
            "target.cfg(unix).dependencies",
            "libc",
            "libc",
        ),
        (
            "[target.'cfg(unix)'.dev-dependencies]\nlibc = \"1\"\n",
            "target.cfg(unix).dev-dependencies",
            "libc",
            "libc",
        ),
    ] {
        let d = run(&[("wire/data/Cargo.toml", &format!("{package}{deps}"))]);
        let want = format!(
            "wire/data/Cargo.toml: [{place}] `{name}` (package `{of}`) is not a data crate of this workspace"
        );
        assert_eq!(d, [want], "{deps}");
    }
    let ok = format!(
        "{package}[dependencies]\nids = {{ path = \"../ids\" }}\n[dev-dependencies]\nids.workspace = true\n"
    );
    assert_eq!(run(&[("wire/data/Cargo.toml", &ok)]), Vec::<String>::new());
}

#[test]
fn a_manifest_makes_one_plain_library() {
    let package = "[package]\nname = \"data\"\n";
    for (head, tail, want) in [
        ("build = \"x.rs\"\n", "", "a build script"),
        (
            "",
            "[package.metadata.verus]\nverify = true\n",
            "`verify = true`",
        ),
        (
            "",
            "[lib]\nproc-macro = true\n",
            "a procedural macro library",
        ),
        ("", "[lib]\npath = \"src/rows.rs\"\n", "`[lib] path`"),
        ("", "[[bin]]\nname = \"b\"\n", "a binary"),
    ] {
        let d = run(&[(
            "wire/data/Cargo.toml",
            &format!("{package}{head}{DEPS}{tail}"),
        )]);
        assert!(d.len() == 1 && d[0].contains(want), "{want}: {d:#?}");
    }
    for (f, want) in [
        ("wire/data/build.rs", "Cargo.toml: a build script"),
        ("wire/data/src/main.rs", "src/main.rs: a binary"),
        ("wire/data/src/bin/b.rs", "src/bin/b.rs: a binary"),
    ] {
        let d = run(&[(f, "fn main() {}")]);
        assert!(d.len() == 1 && d[0].contains(want), "{want}: {d:#?}");
    }
}

#[test]
fn a_crate_outside_the_members_is_named() {
    let d = tempfile::tempdir().unwrap();
    let write = |f: &str, text: &str| {
        let p = d.path().join(f);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers = [\"wire/*\"]\n");
    for c in ["wire/a", "wire/a/deep", "plain"] {
        let name = c.replace('/', "-");
        write(
            &format!("{c}/Cargo.toml"),
            &format!("[package]\nname = \"{name}\"\n"),
        );
        write(&format!("{c}/src/lib.rs"), "#![forbid(unsafe_code)]\n");
    }
    let ws = crate::Workspace::load(d.path(), &[], &[]).unwrap();
    let mut rule: crate::RuleInstanceCfg = toml::from_str(CFG).unwrap();
    rule.kind = Some("data_only_crates".into());
    let mut cfg = crate::AstConfig::default();
    cfg.rules.insert("wire".into(), rule);
    let rules = crate::RuleRegistry::with_builtins();
    let r = crate::run(&ws, &cfg, &rules, &crate::RunOptions::default()).unwrap();
    let found: Vec<_> = r.diagnostics.into_iter().map(|d| d.message).collect();
    assert_eq!(
        found,
        ["wire/a/deep/Cargo.toml: a crate the workspace's `members` leave out"]
    );
}
