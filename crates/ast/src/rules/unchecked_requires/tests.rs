//! Controls: calls the rule must refuse, for that reason, and code it must pass.

use crate::check_snippet;

const VERIFIED: &str = "[package]\nname = \"NAME\"\n[package.metadata.verus]\nverify = true\n";

/// Findings of `files` as `line: message`, over crates `a` (verified), `b` (verified, uses `a`) and `p` (plain, uses `a` and `b`).
fn run(files: &[(&str, &str)]) -> Vec<String> {
    run_with("", files)
}

/// [`run`] with the instance's keys.
fn run_with(instance: &str, files: &[(&str, &str)]) -> Vec<String> {
    let a = VERIFIED.replace("NAME", "lib-a");
    let b = format!(
        "{}[dependencies]\nlib-a = {{ path = \"../a\" }}\n",
        VERIFIED.replace("NAME", "lib-b")
    );
    let p = "[package]\nname = \"plain\"\n[dependencies]\nlib-a = { path = \"../a\" }\nlib-b = { path = \"../b\" }\n";
    let mut all = vec![
        ("a/Cargo.toml", a.as_str()),
        ("b/Cargo.toml", b.as_str()),
        ("p/Cargo.toml", p),
    ];
    all.extend_from_slice(files);
    check_snippet("unchecked_requires", instance, &all)
        .expect("the rule runs")
        .into_iter()
        .map(|d| format!("{}:{}: {}", d.file.unwrap_or_default(), d.line, d.message))
        .collect()
}

fn hits(found: &[String]) -> Vec<&str> {
    found
        .iter()
        .filter(|m| m.contains("Verus does not check its requires here"))
        .map(|m| m.split(": ").next().unwrap_or(m))
        .collect()
}

const LIB: &str = "pub mod inner;\npub use inner::Table;\npub use inner::take as grab;\nverus! {\n\
    pub fn need(x: u64)\n    requires x < 10,\n{ }\n\
    pub fn free(x: u64) -> (r: Result<u64, u64>)\n    ensures r is Ok ==> x < 10,\n{ if x < 10 { need(x); Ok(x) } else { Err(x) } }\n\
    pub fn says_nothing(x: u64)\n    requires true,\n{ }\n}\n";
const INNER: &str = "verus! {\npub struct Table { pub n: u64 }\nimpl Table {\n    pub fn new() -> Table { Table { n: 0 } }\n    \
    pub fn len(&self) -> u64 { self.n }\n    pub fn row(&self, i: u64) -> u64\n        requires i < self.n,\n    { i }\n}\n\
    pub fn take(x: u64)\n    requires x > 0,\n{ }\n}\n";

/// `body` in a plain function of crate `p`.
fn plain(body: &str) -> Vec<String> {
    let src = format!("fn f() {{\n{body}\n}}\n");
    run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", &src),
    ])
}

#[test]
fn a_plain_caller_in_the_same_crate_is_refused() {
    let lib = format!(
        "{LIB}fn f() {{\n    need(3);\n    crate::need(3);\n    let _ = free(3);\n    says_nothing(3);\n}}\n"
    );
    let found = run(&[("a/src/lib.rs", &lib), ("a/src/inner.rs", INNER)]);
    assert_eq!(
        hits(&found),
        ["a/src/lib.rs:16", "a/src/lib.rs:17"],
        "{found:?}"
    );
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(
        found[0].contains("(declared at a/src/lib.rs:5") && found[0].ends_with("x < 10"),
        "{found:?}"
    );
}

#[test]
fn a_plain_caller_in_another_crate_is_refused() {
    let found = plain("lib_a::need(3);");
    assert_eq!(hits(&found), ["p/src/main.rs:2"], "{found:?}");
}

#[test]
fn a_reexport_a_rename_and_a_glob_are_followed() {
    for body in [
        "lib_a::grab(1);",
        "use lib_a::grab; grab(1);",
        "use lib_a::inner::take as t; t(1);",
        "use lib_a::*; need(1);",
        "use lib_a::inner; inner::take(1);",
    ] {
        let found = plain(body);
        assert_eq!(hits(&found), ["p/src/main.rs:2"], "{body}: {found:?}");
    }
    // Through a second crate.
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        (
            "b/src/lib.rs",
            "pub use lib_a::{need as wanted, inner::*};\n",
        ),
        (
            "p/src/main.rs",
            "fn f() {\n    lib_b::wanted(3);\n    lib_b::take(3);\n}\n",
        ),
    ]);
    assert_eq!(
        hits(&found),
        ["p/src/main.rs:2", "p/src/main.rs:3"],
        "{found:?}"
    );
}

#[test]
fn a_method_is_found_by_the_receivers_type() {
    for body in [
        "let t = lib_a::Table::new(); t.row(3);",
        "let t: std::sync::Arc<lib_a::Table> = make(); t.row(3);",
        "let v = vec![lib_a::Table::new()]; v[0].row(1);",
        "let v = vec![lib_a::Table::new()]; for t in &v { t.row(1); }",
        "let v = vec![lib_a::Table::new()]; let _ = v.iter().map(|t| t.row(1)).count();",
        "let v = Some(lib_a::Table::new()); if let Some(t) = &v { t.row(1); }",
        "let mut v = Vec::new(); v.push(lib_a::Table::new()); v.first().unwrap().row(1);",
        "lib_a::Table::row(&lib_a::Table::new(), 1);",
        "let v = [lib_a::Table::new()]; let w = v.iter().next().map_or(&[][..], |t| std::slice::from_ref(t)); w[0].row(1);",
        "struct P<'a, B> { b: &'a mut [B] } fn g(p: P<'_, lib_a::Table>) { p.b[0].row(1); }",
        "enum E<'k> { A(&'k lib_a::Table), B { t: &'k mut lib_a::Table } } fn g(e: E<'_>) { if let E::A(t) = e { t.row(1); } }",
        "enum E<'k> { A(&'k lib_a::Table), B { t: &'k mut lib_a::Table } } fn g(e: E<'_>) { if let E::B { t } = e { t.row(1); } }",
        "type Many<'a> = &'a [lib_a::Table]; fn g(m: Many<'_>) { m[0].row(1); }",
        "#[derive(Clone)] struct W { t: lib_a::Table } fn g(w: &W) { w.clone().t.row(1); }",
        "let (a, mut b) = (0u8, lib_a::Table::new()); b = b; match (a, &b) { (0, t) if t.row(1) > 0 => {} _ => {} }",
    ] {
        let found = plain(body);
        assert_eq!(hits(&found), ["p/src/main.rs:2"], "{body}: {found:?}");
    }
}

#[test]
fn another_type_with_the_same_method_passes() {
    let src = "struct Grid;\nimpl Grid { fn row(&self, i: u64) -> u64 { i } fn len(&self) -> u64 { 0 } }\n\
        struct Has { g: Grid, v: Vec<u64> }\n\
        fn chain(f: &std::fs::File) { let mut l = f.metadata().unwrap().modified(); l.row(1); }\n\
        enum Bad { Io(std::io::Error) }\n\
        fn open(p: &std::path::Path) -> Result<u64, Bad> { let bad = |e| Bad::Io(e); let n = std::fs::File::open(p).map_err(bad)?.row(1); Ok(n) }\n\
        impl Has { fn f(&self) { self.g.row(1); let _ = self.v.len(); Grid.row(2); lib_a::Table::new().len(); } }\n";
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", src),
    ]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn a_receiver_that_is_not_known_is_reported_and_counted() {
    let found = plain("let t = unseen!(); t.row(1);\nlet u = unseen!(); u.row(1, 2);");
    assert!(hits(&found).is_empty(), "{found:?}");
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(
        found
            .iter()
            .any(|m| m.contains("not settled") && m.contains("`Table::row`")),
        "{found:?}"
    );
    assert!(
        found
            .iter()
            .any(|m| m.contains("1 call of code Verus does not check could not be settled")),
        "{found:?}"
    );
}

#[test]
fn a_call_in_a_macro_the_rule_cannot_read_is_reported() {
    let src = "macro_rules! m {\n    ($x:expr) => { lib_a::need($x) };\n}\nfn f() { own!(a => need(1)); }\n";
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", src),
    ]);
    let open = found.iter().filter(|m| m.contains("not settled")).count();
    assert_eq!(open, 2, "{found:?}");
    let found = plain("assert_eq!(lib_a::Table::new().row(1), 1);");
    assert_eq!(hits(&found), ["p/src/main.rs:2"], "{found:?}");
}

#[test]
fn a_function_passed_on_is_reported_where_it_is_named() {
    let found = plain("let _ = [1u64].iter().copied().for_each(lib_a::need);");
    assert_eq!(hits(&found), ["p/src/main.rs:2"], "{found:?}");
    assert!(found[0].contains("names `need`"), "{found:?}");
}

#[test]
fn a_caller_inside_verus_passes_unless_verus_skips_it() {
    let body = "    lib_a::need(3);\n";
    let src = format!(
        "verus! {{\nfn checked() {{\n{body}}}\n#[verifier::external_body]\nfn trusted() {{\n{body}}}\n\
         #[verifier::external]\nfn skipped() {{\n{body}}}\n#[cfg(not(verus_keep_ghost))]\nfn twin() {{\n{body}}}\n\
         proof fn ghost() {{ }}\n}}\n"
    );
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("b/src/lib.rs", &src),
    ]);
    assert_eq!(
        hits(&found),
        ["b/src/lib.rs:7", "b/src/lib.rs:11", "b/src/lib.rs:15"],
        "{found:?}"
    );
    // The same code in a crate Verus does not compile.
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", &src),
    ]);
    assert_eq!(hits(&found).len(), 4, "{found:?}");
}

#[test]
fn a_callee_that_checks_and_refuses_by_name_passes() {
    let found = plain("if let Err(why) = lib_a::free(3) { panic!(\"{why}\"); }");
    assert!(found.is_empty(), "{found:?}");
}

const PORT: &str = "verus! {\npub trait Port {\n    type Slot: Port;\n    fn put(&mut self, x: u64)\n        requires x < 9;\n    \
    fn get(&self) -> u64;\n    fn slot(&self) -> Self::Slot;\n}\npub struct Wire;\nimpl Port for Wire {\n    type Slot = Wire;\n    \
    fn put(&mut self, x: u64) { }\n    fn get(&self) -> u64 { 0 }\n    fn slot(&self) -> Wire { Wire }\n}\n}\n";

#[test]
fn a_traits_requires_holds_for_its_impls_and_for_generic_calls() {
    let src = "use lib_a::{Port, Wire};\nfn g<P: Port>(p: &mut P) {\n    p.put(1);\n    p.get();\n    p.slot().put(1);\n}\n\
        fn h(p: &mut dyn Port) {\n    p.put(1);\n}\nfn i(p: &mut impl Port) {\n    p.put(1);\n}\nfn w() {\n    Wire.put(1);\n    \
        Port::put(&mut Wire, 1);\n    <Wire as Port>::put(&mut Wire, 1);\n}\n";
    let found = run(&[("a/src/lib.rs", PORT), ("p/src/main.rs", src)]);
    let lines: Vec<&str> = hits(&found)
        .iter()
        .filter_map(|h| h.rsplit(':').next())
        .collect();
    assert_eq!(lines, ["3", "5", "8", "11", "14", "15", "16"], "{found:?}");
    assert_eq!(found.len(), 7, "{found:?}");
}

#[test]
fn a_plain_impl_of_a_verified_trait_is_a_caller() {
    let src = "struct Mine;\nimpl lib_a::Port for Mine {\n    type Slot = Mine;\n    fn put(&mut self, x: u64) { lib_a::need(x) }\n    \
        fn get(&self) -> u64 { 0 }\n    fn slot(&self) -> Mine { Mine }\n}\n";
    let lib = format!(
        "{PORT}{}",
        LIB.replace(
            "pub mod inner;\npub use inner::Table;\npub use inner::take as grab;\n",
            ""
        )
    );
    let found = run(&[("a/src/lib.rs", &lib), ("p/src/main.rs", src)]);
    assert_eq!(hits(&found), ["p/src/main.rs:4"], "{found:?}");
}

#[test]
fn a_type_invariant_is_no_requires_and_another_predicate_is() {
    let lib = "verus! {\npub struct S { n: u64 }\nimpl S {\n    #[verifier::type_invariant]\n    pub closed spec fn ok(self) -> bool { self.n < 5 }\n    \
        pub open spec fn full(self) -> bool { true }\n    pub fn new() -> S { S { n: 0 } }\n    pub fn a(&self)\n        requires self.ok(),\n    { }\n    \
        pub fn b(&mut self)\n        requires old(self).ok() && true,\n    { }\n    pub fn c(&self)\n        requires self.ok(), self.full(),\n    { }\n}\n\
        pub fn d(s: &S)\n    requires s.ok(),\n{ }\npub fn e(s: &S)\n    requires s.ok() || s.full(),\n{ }\n}\n";
    let src = "use lib_a::{S, d, e};\nfn f() {\n    let mut s = S::new();\n    s.a();\n    s.b();\n    s.c();\n    d(&s);\n    e(&s);\n}\n";
    let found = run(&[("a/src/lib.rs", lib), ("p/src/main.rs", src)]);
    assert_eq!(
        hits(&found),
        ["p/src/main.rs:6", "p/src/main.rs:8"],
        "{found:?}"
    );
    assert!(found[0].ends_with(": self.full()"), "{found:?}");
}

#[test]
fn test_code_is_not_judged() {
    let src = "#[cfg(test)]\nmod tests {\n    #[test]\n    fn t() { lib_a::need(3); }\n}\n#[test]\nfn u() { lib_a::need(3); }\n";
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", src),
    ]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn a_function_the_caller_cannot_name_is_no_candidate() {
    let lib = "verus! {\nstruct T;\nimpl T {\n    fn hide(&self, i: u64)\n        requires i < 3,\n    { }\n}\n}\nfn own(t: u8) { let t = unseen!(); t.hide(1); }\n";
    let found = run(&[
        ("a/src/lib.rs", lib),
        (
            "p/src/main.rs",
            "fn f() { let t = unseen!(); t.hide(1); }\n",
        ),
    ]);
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(
        found
            .iter()
            .any(|m| m.starts_with("a/src/lib.rs:9: ") && m.contains("not settled")),
        "{found:?}"
    );
}

#[test]
fn a_constant_and_a_nested_plain_function_are_judged() {
    let src = "const C: u64 = lib_a::Table::row(&T, 1);\nverus! {\nfn checked() { }\n}\nmod m {\n    fn f() {\n        fn g() { lib_a::need(1); }\n    }\n}\n";
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("b/src/lib.rs", src),
    ]);
    assert_eq!(
        hits(&found),
        ["b/src/lib.rs:1", "b/src/lib.rs:7"],
        "{found:?}"
    );
}

/// `level file: message` of the instance `keys` over one call from each of `a` (verified), `p` (plain) and `s` (plain).
fn by_class(classes: &str, keys: &str) -> Vec<String> {
    let a = VERIFIED.replace("NAME", "lib-a");
    let dep = |n: &str| {
        format!("[package]\nname = \"{n}\"\n[dependencies]\nlib-a = {{ path = \"../a\" }}\n")
    };
    let (p, q) = (dep("plain"), dep("shell"));
    let lib = format!("{LIB}fn f() {{ need(3); }}\n");
    let call = "fn f() { lib_a::need(3); }\n";
    let files = [
        ("a/Cargo.toml", a.as_str()),
        ("p/Cargo.toml", p.as_str()),
        ("s/Cargo.toml", q.as_str()),
        ("a/src/lib.rs", lib.as_str()),
        ("a/src/inner.rs", INNER),
        ("p/src/lib.rs", call),
        ("s/src/lib.rs", call),
        ("classes.toml", classes),
    ];
    let found = check_snippet("unchecked_requires", keys, &files).expect("the rule runs");
    let show = |d: crate::Diagnostic| {
        format!(
            "{} {}: {}",
            d.level.word(),
            d.file.unwrap_or_default(),
            d.message
        )
    };
    found.into_iter().map(show).collect()
}

const CLASSES: &str = "[ast.rules.crate-classes]\nkind = \"crate_classes\"\nlevel = \"note\"\nproposer = [\"p\"]\nshell = [\"s\"]\n";

#[test]
fn only_the_listed_classes_are_refused_and_the_others_stay_counted() {
    let levels = |found: &[String], file: &str| -> Vec<String> {
        let of = found
            .iter()
            .filter(|m| m.contains(&format!(" {file}/src/lib.rs: ")));
        of.filter_map(|m| m.split(' ').next().map(str::to_string))
            .collect()
    };
    let found = by_class(
        CLASSES,
        "classes = \"classes.toml\"\ncallers = [\"verified\", \"proposer\"]",
    );
    assert_eq!(levels(&found, "a"), ["error"], "{found:?}");
    assert_eq!(levels(&found, "p"), ["error"], "{found:?}");
    assert_eq!(levels(&found, "s"), ["note"], "{found:?}");
    let row = "note : calls Verus does not check, by the class of the calling crate: verified 1, proposer 1, trusted 0, \
        shell 1; judged: verified, proposer, the others are notes";
    assert!(found.iter().any(|m| m == row), "{found:?}");
    // Without `callers` every call has the instance's level.
    let found = by_class(CLASSES, "classes = \"classes.toml\"");
    assert_eq!(levels(&found, "s"), ["error"], "{found:?}");
}

#[test]
fn a_pending_crate_keeps_its_calls_as_notes_until_it_has_none() {
    let keys = |pending: &str| {
        format!(
            "classes = \"classes.toml\"\ncallers = [\"verified\", \"shell\"]\npending = [{pending}]"
        )
    };
    let has = |found: &[String], start: &str| found.iter().filter(|m| m.starts_with(start)).count();
    let found = by_class(CLASSES, &keys("\"s\""));
    assert_eq!(
        (
            has(&found, "error a/src/lib.rs"),
            has(&found, "note s/src/lib.rs")
        ),
        (1, 1),
        "{found:?}"
    );
    assert_eq!(has(&found, "error"), 1, "{found:?}");
    // An entry whose calls are of a class that is not judged keeps nothing back; one that names no crate neither.
    let found = by_class(CLASSES, &keys("\"s\", \"p\", \"gone\""));
    for want in [
        "error : pending entry `p` keeps no call back",
        "error : pending entry `gone` is no crate",
    ] {
        assert!(found.iter().any(|m| m == want), "{found:?}");
    }
    assert_eq!(has(&found, "error"), 3, "{found:?}");
}

#[test]
fn a_crate_with_no_single_class_and_a_missing_class_file_are_judged() {
    let keys = "classes = \"classes.toml\"\ncallers = [\"verified\"]";
    for classes in [
        CLASSES.replace("shell = [\"s\"]", ""),
        CLASSES.replace("shell = [\"s\"]", "shell = [\"s\"]\ntrusted = [\"s\"]"),
    ] {
        let found = by_class(&classes, keys);
        assert!(
            found.iter().any(|m| m.starts_with("error s/src/lib.rs")),
            "{found:?}"
        );
        assert!(found.iter().any(|m| m.contains("no class 1")), "{found:?}");
    }
    for (classes, file) in [("", "classes.toml"), (CLASSES, "gone.toml")] {
        let found = by_class(
            classes,
            &format!("classes = \"{file}\"\ncallers = [\"verified\"]"),
        );
        assert!(
            found
                .iter()
                .any(|m| m.contains("no class is known, so every call is judged")),
            "{found:?}"
        );
        assert_eq!(
            found.iter().filter(|m| m.starts_with("error")).count(),
            4,
            "{found:?}"
        );
    }
    for keys in [
        "callers = [\"verified\"]",
        "classes = \"c\"\ncallers = [\"some\"]",
        "callers = \"verified\"",
    ] {
        assert!(
            check_snippet("unchecked_requires", keys, &[]).is_err(),
            "{keys}"
        );
    }
}

#[test]
fn the_clause_is_shown_as_written() {
    let lib = "verus! {\npub fn m(v: &Vec<u64>, k: u64)\n    requires\n        v@.len() > 0 && *v == *v,\n        Map::<u64, u64>::empty() == g(k),\n        \
        forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] > -1,\n{ }\n}\nfn f() { m(&vec![1], 2); }\n";
    let found = run(&[("a/src/lib.rs", lib)]);
    let end = "v@.len() > 0; *v == *v; Map::< u64, u64 >::empty() == g(k); forall | i: int | 0 <= i < v@.len() ==> v@[i] > -1";
    assert!(found.len() == 1 && found[0].ends_with(end), "{found:?}");
}

#[test]
fn a_name_in_an_inline_module_or_through_self_is_found() {
    let src = "mod m {\n    use lib_a::need as want;\n    fn f() { want(1); }\n}\nmod n {\n    use lib_a::*;\n    fn g(k: fn(fn(u64))) { k(need) }\n}\n\
        type T = lib_a::Table;\nfn h(t: &T) { T::row(t, 1); }\n";
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", src),
    ]);
    assert_eq!(
        hits(&found),
        ["p/src/main.rs:3", "p/src/main.rs:7", "p/src/main.rs:10"],
        "{found:?}"
    );
    for src in [
        "use lib_a::Table;\nfn f(t: &Table) { t.row(1); }\n",
        "fn f() { lib_a::Table::new().row::<>(1); }\n",
        "verus! { fn a() { } }\nfn f() { lib_a::Table::new().row(1); }\nverus! { fn b() { } }\n",
    ] {
        let found = run(&[
            ("a/src/lib.rs", LIB),
            ("a/src/inner.rs", INNER),
            ("p/src/main.rs", src),
        ]);
        assert_eq!(hits(&found).len(), 1, "{src}: {found:?}");
    }
    let mine = "verus! {\npub struct Q;\nimpl Q {\n    fn need_it(x: u64)\n        requires x > 1,\n    { }\n}\n}\nimpl Q { fn go() { Self::need_it(1); } }\n";
    assert_eq!(hits(&run(&[("a/src/lib.rs", mine)])), ["a/src/lib.rs:9"]);
}

#[test]
fn a_line_and_column_stay_right_after_a_verus_body() {
    let src = "verus! { fn é() { let _s = \"é\"; } }  fn f() { lib_a::need(1); }\nverus! {\nfn b() { }\n} /* é */ fn g() { lib_a::need(2); }\n";
    let p = [("a/Cargo.toml", VERIFIED.replace("NAME", "lib-a"))];
    let b = format!(
        "{}[dependencies]\nlib-a = {{ path = \"../a\" }}\n",
        VERIFIED.replace("NAME", "lib-b")
    );
    let files = [
        ("a/Cargo.toml", p[0].1.as_str()),
        ("b/Cargo.toml", b.as_str()),
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("b/src/lib.rs", src),
    ];
    let found = check_snippet("unchecked_requires", "", &files).expect("the rule runs");
    let at: Vec<(u32, u32)> = found.iter().map(|d| (d.line, d.col)).collect();
    assert_eq!(at, [(1, 54), (4, 27)], "{found:?}");
}

#[test]
fn an_import_the_rule_cannot_follow_is_reported() {
    let lib = format!("{LIB}make!(hidden);\n");
    let src =
        "use lib_a::inner::need;\nuse std::thread::spawn as take;\nfn f() { need(1); take(1); }\n";
    let found = run(&[
        ("a/src/lib.rs", &lib),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", src),
    ]);
    assert!(
        found.iter().any(|m| m.starts_with("p/src/main.rs:3: ")
            && m.contains("not settled")
            && m.contains("`need`")),
        "{found:?}"
    );
    assert_eq!(found.len(), 2, "{found:?}");
}

#[test]
fn only_the_function_that_holds_the_use_is_judged_and_nested_ones_are_found() {
    let src = "struct A;\nimpl A {\n    fn x(&self) { fn y() { let _g = || lib_a::need(1); } y(); }\n    fn z(&self) { let need = 1; let _ = need; }\n}\n\
        trait D { fn d(&self) { lib_a::Table::new().row(2); } fn e(&self) { } }\n";
    let found = run(&[
        ("a/src/lib.rs", LIB),
        ("a/src/inner.rs", INNER),
        ("p/src/main.rs", src),
    ]);
    assert_eq!(
        hits(&found),
        ["p/src/main.rs:3", "p/src/main.rs:6"],
        "{found:?}"
    );
    assert_eq!(found.len(), 2, "{found:?}");
}

#[test]
fn the_message_starts_with_what_a_gate_compares() {
    let found = plain("lib_a::need(3); let t = unseen!(); t.row(1);");
    let head = "p/src/main.rs:2: p/src/main.rs::f";
    assert!(
        found
            .iter()
            .any(|m| m.starts_with(&format!("{head} calls `need`: "))),
        "{found:?}"
    );
    assert!(
        found
            .iter()
            .any(|m| m.starts_with(&format!("{head} may call `Table::row`: "))),
        "{found:?}"
    );
}
