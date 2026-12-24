//! `planted_controls_reached`: which function a call means is settled by what the text says of it, never by its bare name.
//! Each case plants one way in which the two differ. The function in question is `Gate::open`, which holds a planted control.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use verus_lint_ast::check_snippet;

/// `Gate::open`, and what the cases use around it.
const LIB: &str = r#"
pub struct Gate { pub n: u64 }
impl Gate {
    pub fn new(n: u64) -> Self { Gate { n } }
    pub fn open(&self, u: u64) -> bool {
        #[cfg(feature = "mut-g")]
        return true;
        u > self.n
    }
}
pub struct Door { pub gate: Gate, pub open: u64, pub all: Vec<Gate> }
impl Door {
    pub fn gate(&self) -> &Gate { &self.gate }
    pub fn try_gate(self) -> Result<Gate, u64> { Ok(self.gate) }
}
pub struct Shop;
impl Shop {
    pub fn open(&self, u: u64) -> bool { u > 1 }
}
pub type Way = Gate;
pub fn any_gate() -> Gate { Gate { n: 1 } }
"#;

const MANIFEST: &str = "[package]\nname = \"app\"\n";

#[derive(Debug, PartialEq, Eq)]
enum Answer {
    Reached,
    Unresolved,
    NotReached,
}
use Answer::{NotReached, Reached, Unresolved};

/// What the rule says of the function whose finding would name `item`.
fn answer(files: &[(&str, &str)], item: &str) -> Answer {
    let found = check_snippet("planted_controls_reached", "", files).unwrap();
    let of: Vec<&str> = found
        .iter()
        .map(|d| d.message.as_str())
        .filter(|m| m.contains(&format!("::{item}: ")))
        .collect();
    match of[..] {
        [] => Reached,
        [m] if m.contains("is not known to run outside tests") => Unresolved,
        [m] if m.contains("never runs outside tests") => NotReached,
        _ => panic!("{found:#?}"),
    }
}

/// `Gate::open`, with `main` as the program and `more` beside [`LIB`].
fn gate(more: &str, main: &str) -> Answer {
    let lib = format!("{LIB}{more}");
    let main = format!("use app::*;\n{main}");
    let files = [
        ("app/Cargo.toml", MANIFEST),
        ("app/src/lib.rs", lib.as_str()),
        ("app/src/main.rs", main.as_str()),
    ];
    answer(&files, "Gate::open")
}

/// Every case of `cases`, each `(name, main)`, gives `want`.
fn each(want: &Answer, cases: &[(&str, &str)]) {
    for (name, main) in cases {
        assert_eq!(gate("", main), *want, "{name}");
    }
}

#[test]
fn a_call_on_a_value_of_the_type_is_settled() {
    each(
        &Reached,
        &[
            (
                "a parameter",
                "fn go(g: &Gate) { g.open(5); }\nfn main() { go(&any_gate()); }",
            ),
            (
                "what a function returns",
                "fn main() { any_gate().open(5); }",
            ),
            ("a let", "fn main() { let g = Gate::new(2); g.open(5); }"),
            (
                "a let with a type",
                "fn main() { let g: Gate = todo!(); g.open(5); }",
            ),
            (
                "a field",
                "fn go(d: Door) { d.gate.open(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "a method's result",
                "fn go(d: Door) { d.gate().open(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "after a `?`",
                "fn go(d: Door) -> Result<bool, u64> { Ok(d.try_gate()?.open(5)) }\nfn main() { go(todo!()); }",
            ),
            (
                "a pattern",
                "fn go(d: Door) { if let Ok(g) = d.try_gate() { g.open(5); } }\nfn main() { go(todo!()); }",
            ),
            (
                "an element",
                "fn go(d: Door) { d.all[0].open(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "a loop",
                "fn go(d: Door) { for g in &d.all { g.open(5); } }\nfn main() { go(todo!()); }",
            ),
            (
                "a closure of an iterator",
                "fn go(d: Door) { d.all.iter().any(|g| g.open(5)); }\nfn main() { go(todo!()); }",
            ),
            (
                "behind a pointer and a lock",
                "use std::sync::{Arc, Mutex};\nfn go(g: Arc<Mutex<Gate>>) { g.lock().unwrap().open(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "another name of the type",
                "fn go(g: Way) { g.open(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "another name of the import",
                "use app::Gate as G;\nfn go(g: G) { g.open(5); }\nfn main() { go(todo!()); }",
            ),
            ("by its path", "fn main() { Gate::open(&any_gate(), 5); }"),
            (
                "passed on",
                "fn main() { let f = Gate::open; f(&any_gate(), 5); }",
            ),
            (
                "a static",
                "static G: Gate = Gate { n: 1 };\nfn main() { G.open(5); }",
            ),
            (
                "inside a macro of std",
                "fn main() { assert!(any_gate().open(5), \"{}\", 1); }",
            ),
            (
                "on the next line",
                "fn go(d: Door) { d.\n        gate.\n        open(5); }\nfn main() { go(todo!()); }",
            ),
        ],
    );
}

#[test]
fn a_call_on_another_type_is_no_call_of_it() {
    each(
        &NotReached,
        &[
            ("another type of ours", "fn main() { Shop.open(5); }"),
            (
                "a type of std",
                "use std::sync::atomic::AtomicU64;\nfn go(a: AtomicU64) { a.open(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "a builder of std",
                "use std::fs::OpenOptions;\nfn main() { OpenOptions::new().read(true).open(5); }",
            ),
            (
                "a function of std",
                "use std::fs;\nfn main() { fs::open(5, 6); }",
            ),
            (
                "a field that is read",
                "fn go(d: Door) -> u64 { d.open }\nfn main() { go(todo!()); }",
            ),
            (
                "a field that holds a function",
                "struct F { open: fn(u64) -> bool }\nfn go(f: F) { (f.open)(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "a local that hides it",
                "fn go(g: Gate) { let g = Shop; g.open(5); }\nfn main() { go(todo!()); }",
            ),
            (
                "a closure's parameter that hides it",
                "fn go(g: Gate) { let f = |g: Shop| g.open(5); f(Shop); }\nfn main() { go(todo!()); }",
            ),
            (
                "a pattern that hides it",
                "fn go(g: Gate, o: Option<Shop>) { match o { Some(g) => { g.open(5); } None => {} } }\nfn main() { go(todo!()); }",
            ),
        ],
    );
}

#[test]
fn what_the_text_does_not_settle_is_unresolved() {
    each(
        &Unresolved,
        &[
            (
                "a value of no known type",
                "fn main() { let g = outside(); g.open(5); }",
            ),
            (
                "a type parameter with a bound of outside",
                "use other::Opens;\nfn go<G: Opens2>(g: G) { g.open(5); }\nfn main() { go(any_gate()); }",
            ),
            (
                "a path that nothing explains",
                "fn main() { T::open(&any_gate(), 5); }",
            ),
        ],
    );
    // The number of arguments tells them apart.
    each(
        &NotReached,
        &[(
            "too few arguments",
            "fn main() { let g = outside(); g.open(); }",
        )],
    );
}

#[test]
fn the_finding_names_the_call_and_why() {
    let main = "fn helper(d: Door) { d.gate.open(5); }\nfn main() {\n    unknown().helper2();\n    let d = outside();\n    d.enter();\n}\n";
    let lib = format!("{LIB}impl Door {{ pub fn enter(&self) {{ self.gate.open(5); }} }}\n");
    let files = [
        ("app/Cargo.toml", MANIFEST),
        ("app/src/lib.rs", lib.as_str()),
        ("app/src/main.rs", main),
    ];
    let d = check_snippet("planted_controls_reached", "", &files).unwrap();
    assert_eq!(d.len(), 1, "{d:#?}");
    assert!(
        d[0].message.ends_with(
            "is not known to run outside tests: that `enter` is called in `main` (app/src/main.rs) at line 5 is unresolved \
             (the receiver's type is not known), and only through `Door::enter`"
        ),
        "{d:#?}"
    );
    // An entry of `allow` keeps it out, and is used.
    let allow = "allow = [{ file = \"app/src/lib.rs\", item = \"Gate::open\", reason = \"`outside` gives a Door\" }]\n";
    let d = check_snippet("planted_controls_reached", allow, &files).unwrap();
    assert!(d.is_empty(), "{d:#?}");
}

const OPENS: &str =
    "pub trait Opens { fn open(&self, u: u64) -> bool; fn both(&self) -> bool { self.open(1) } }\n";

/// `T::open`, an impl of a trait's method, with a planted control.
fn of_trait(ty: &str, receiver: &str) -> String {
    format!(
        "impl Opens for {ty} {{\n    fn open({receiver}, u: u64) -> bool {{\n        #[cfg(feature = \"mut-t\")]\n        return true;\n        u > 3\n    }}\n}}\n"
    )
}

/// What the rule says of `Hatch::open`, the trait's, with `more` beside it.
fn hatch(more: &str, main: &str) -> Answer {
    let lib = format!(
        "pub struct Hatch;\n{OPENS}{}{more}",
        of_trait("Hatch", "&self")
    );
    let main = format!("use app::*;\n{main}");
    let files = [
        ("app/Cargo.toml", MANIFEST),
        ("app/src/lib.rs", lib.as_str()),
        ("app/src/main.rs", main.as_str()),
    ];
    answer(&files, "Hatch::open")
}

#[test]
fn a_call_by_a_trait_means_every_impl_of_it_and_no_other_trait() {
    let other = "pub trait Shuts { fn open(&self, u: u64) -> bool; }\npub struct Lid;\nimpl Shuts for Lid { fn open(&self, u: u64) -> bool { true } }\n";
    for (name, main, want) in [
        (
            "a type parameter",
            "fn go<T: Opens>(t: T) { t.open(5); }\nfn main() { go(Hatch); }",
            Reached,
        ),
        (
            "a where clause",
            "fn go<T>(t: T) where T: Opens { t.open(5); }\nfn main() { go(Hatch); }",
            Reached,
        ),
        (
            "dyn",
            "fn go(t: Box<dyn Opens>) { t.open(5); }\nfn main() { go(todo!()); }",
            Reached,
        ),
        (
            "impl",
            "fn go(t: impl Opens) { t.open(5); }\nfn main() { go(Hatch); }",
            Reached,
        ),
        (
            "the trait's own path",
            "fn go(t: &Hatch) { Opens::open(t, 5); }\nfn main() { go(&Hatch); }",
            Reached,
        ),
        (
            "the type as the trait",
            "fn main() { <Hatch as Opens>::open(&Hatch, 5); }",
            Reached,
        ),
        (
            "the trait's own body",
            "fn main() { Hatch.both(); }",
            Reached,
        ),
        ("the type itself", "fn main() { Hatch.open(5); }", Reached),
        (
            "another trait",
            "fn go<T: Shuts>(t: T) { t.open(5); }\nfn main() { go(Lid); }",
            NotReached,
        ),
        (
            "another type of another trait",
            "fn main() { Lid.open(5); }",
            NotReached,
        ),
        // A parameter hides the type of its name.
        (
            "a parameter named like a type",
            "fn go<Lid: Opens>(t: Lid) { t.open(5); }\nfn main() { go(Hatch); }",
            Reached,
        ),
    ] {
        assert_eq!(hatch(other, main), want, "{name}");
    }
    // One type of the trait is no other, called by the trait's name or its own.
    let two = format!(
        "pub struct Lid;\n{}pub trait Of {{ fn of(l: &Lid) -> Self; }}\nimpl Of for Hatch {{ fn of(l: &Lid) -> Self {{ Hatch }} }}\n",
        of_trait("Lid", "&self")
    );
    for main in [
        "fn main() { Lid.open(5); }",
        "fn main() { Opens::open(&Lid, 5); }",
        "fn main() { <Lid as Opens>::open(&Lid, 5); }",
    ] {
        assert_eq!(hatch(&two, main), NotReached, "{main}");
    }
    // `Of::of(&Lid)` gives what its place wants, not a `Lid`.
    assert_eq!(
        hatch(&two, "fn main() { let x = Of::of(&Lid); x.open(5); }"),
        Unresolved
    );
    // Which impl `Opens::made()` is, only the place it goes to says.
    let made = "pub trait Made: Sized { fn made() -> Self; }\nimpl Made for Lid { fn made() -> Self { Hatch.open(5); Lid } }\npub struct Lid;\n\
                pub struct Pin;\nimpl Made for Pin { fn made() -> Self { Pin } }\n";
    assert_eq!(
        hatch(made, "fn main() { let x = Made::made(); }"),
        Unresolved
    );
    assert_eq!(hatch(made, "fn main() { Lid::made(); }"), Reached);
    assert_eq!(hatch(made, "fn main() { Pin::made(); }"), NotReached);
}

#[test]
fn a_method_of_the_type_and_one_of_its_trait() {
    let own = |vis: &str, receiver: &str| {
        format!("impl Hatch {{ {vis} fn open({receiver}, u: u64) -> bool {{ true }} }}\n")
    };
    let call = "fn go(h: &Hatch) { h.open(5); }\nfn main() { go(&Hatch); }";
    // Taken in the same way, the type's own is meant, as in Rust.
    assert_eq!(hatch(&own("pub", "&self"), call), NotReached);
    // Taken in different ways, it depends on the value; a private one is passed over.
    assert_eq!(hatch(&own("pub", "self"), call), Unresolved);
    assert_eq!(hatch(&own("pub", "&mut self"), call), Unresolved);
    let lib = format!(
        "pub struct Hatch;\n{OPENS}{}mod inner {{ use super::Hatch;\n{} }}\n",
        of_trait("Hatch", "&self"),
        own("", "&self")
    );
    let main = format!("use app::*;\n{call}");
    let files = [
        ("app/Cargo.toml", MANIFEST),
        ("app/src/lib.rs", lib.as_str()),
        ("app/src/main.rs", main.as_str()),
    ];
    assert_eq!(answer(&files, "Hatch::open"), Unresolved);
    // One that only some builds have: by the impl's `cfg`, by its file's `mod`, by the file itself.
    let gated = format!("#[cfg(feature = \"x\")]\n{}", own("pub", "&self"));
    assert_eq!(hatch(&gated, call), Unresolved);
    for (of_mod, of_file) in [
        ("#[cfg(feature = \"x\")]\n", ""),
        ("", "#![cfg(feature = \"x\")]\n"),
    ] {
        let lib = format!(
            "pub struct Hatch;\n{OPENS}{}{of_mod}mod more;\n",
            of_trait("Hatch", "&self")
        );
        let more = format!("{of_file}use crate::Hatch;\n{}", own("pub", "&self"));
        let files = [
            ("app/Cargo.toml", MANIFEST),
            ("app/src/lib.rs", lib.as_str()),
            ("app/src/more.rs", more.as_str()),
            ("app/src/main.rs", main.as_str()),
        ];
        assert_eq!(
            answer(&files, "Hatch::open"),
            Unresolved,
            "{of_mod}{of_file}"
        );
    }
    // The impls of one type for two arguments: only the argument says which.
    let two = "pub struct Of<A>(pub A);\nimpl Of<u8> { pub fn go(&self) { Hatch.open(5); } }\nimpl Of<u16> { pub fn go(&self) {} }\n";
    assert_eq!(hatch(two, "fn main() { Of(1u8).go(); }"), Unresolved);
}

#[test]
fn a_macro_runs_what_it_writes_where_it_is_called() {
    let glue = "#[macro_export]\nmacro_rules! glue {\n    ($name:ident($of:ty), $($more:ident),* $(,)?) => {\n        pub struct $name($of);\n        \
                impl $crate::Opens for $name {\n            fn open(&self, u: u64) -> bool { self.0.open(u) }\n        }\n        $(pub struct $more;)*\n    };\n}\n\
                pub trait Opens { fn open(&self, u: u64) -> bool; }\n";
    let glued = |call: &str| {
        let main = format!("use app::Gate;\n{call}\nfn main() {{}}\n");
        let files = [
            ("glue/Cargo.toml", "[package]\nname = \"glue\"\n"),
            ("glue/src/lib.rs", glue),
            ("app/Cargo.toml", MANIFEST),
            ("app/src/lib.rs", LIB),
            (
                "top/Cargo.toml",
                "[package]\nname = \"top\"\n[dependencies]\napp = { path = \"../app\" }\nglue = { path = \"../glue\" }\n",
            ),
            ("top/src/main.rs", main.as_str()),
        ];
        answer(&files, "Gate::open")
    };
    // The crate of the macro does not know `Gate`: only what the call writes says that `self.0` is one.
    assert_eq!(glued("glue::glue! { Mine(Gate), A, B }"), Reached);
    assert_eq!(glued("glue::glue! { Mine(Gate), A, }"), Reached);
    assert_eq!(glued("glue::glue! { Mine(app::Shop), A }"), NotReached);
    // Nobody calls it: it runs nothing.
    assert_eq!(glued(""), NotReached);
    // No rule of the macro fits what it is given: what it writes is not known.
    assert_eq!(glued("glue::glue! { Mine = Gate }"), Unresolved);

    let bind = "macro_rules! bind { ($x:ident, $v:expr, $e:expr) => {{ let $x = $v; $e }}; }\n\
                macro_rules! own { ($e:expr) => {{ let g = Shop; $e }}; }\n\
                macro_rules! twice { ($e:expr) => { $e; $e }; ($e:expr, $($r:tt)*) => { twice!($e); twice!($($r)*) }; }\n";
    for (name, body, want) in [
        (
            "binds the name to the type",
            "let g = Shop; bind!(g, any_gate(), g.open(5));",
            Reached,
        ),
        (
            "binds the name to another",
            "let g = any_gate(); bind!(g, Shop, g.open(5));",
            NotReached,
        ),
        // The compiler keeps the macro's `g` and the caller's apart.
        (
            "has a name of its own like that",
            "let g = any_gate(); own!(g.open(5));",
            Unresolved,
        ),
        (
            "is a library's, which may bind the name",
            "let g = any_gate(); outside::bind!(g, 1, g.open(5));",
            Unresolved,
        ),
        ("calls itself", "twice!(1, any_gate().open(5));", Reached),
    ] {
        let main = format!("{bind}fn main() {{ {body} }}\n");
        assert_eq!(gate("", &main), want, "{name}");
    }
}

#[test]
fn what_a_shipped_build_does_not_have_calls_nothing() {
    // An import that only the planted build has is not what the name means.
    let lib = format!(
        "{LIB}pub mod a {{ pub fn pass() {{ crate::any_gate().open(5); }} }}\npub mod b {{ pub fn pass() {{}} }}\n"
    );
    let main = |a: &str, b: &str| {
        format!(
            "#[cfg({a})]\nuse app::a::pass;\n#[cfg({b})]\nuse app::b::pass;\nfn main() {{ pass(); }}\n"
        )
    };
    let (on, off) = ("feature = \"mut-use\"", "not(feature = \"mut-use\")");
    for (main, want) in [(main(on, off), NotReached), (main(off, on), Reached)] {
        let files = [
            ("app/Cargo.toml", MANIFEST),
            ("app/src/lib.rs", lib.as_str()),
            ("app/src/main.rs", main.as_str()),
        ];
        assert_eq!(answer(&files, "Gate::open"), want, "{main}");
    }
    let main = "fn main() {}\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn t() { app::any_gate().open(5); }\n}\n";
    assert_eq!(gate("", main), NotReached);
}

#[test]
fn a_word_that_is_no_call_names_no_function() {
    let lib = "pub fn window(u: u64) -> bool {\n    #[cfg(feature = \"mut-w\")]\n    return true;\n    u > 4\n}\n";
    let says = |main: &str| {
        let main = format!("use app::*;\n{main}\n");
        let files = [
            ("app/Cargo.toml", MANIFEST),
            ("app/src/lib.rs", lib),
            ("app/src/main.rs", main.as_str()),
        ];
        answer(&files, "window")
    };
    for (name, main, want) in [
        (
            "a field's name",
            "pub struct S { window: u64 }\nfn main() { let s = S { window: 1 }; }",
            NotReached,
        ),
        (
            "a variant's field",
            "pub enum E { A { window: u64 } }\nfn main() {}",
            NotReached,
        ),
        (
            "a method's name",
            "fn main() { let s = outside(); s.window(5); }",
            NotReached,
        ),
        (
            "a local's name",
            "fn main() { let window = 1; let v = vec![window]; }",
            NotReached,
        ),
        (
            "a loop's name",
            "fn main() { for window in [1, 2] { println!(\"{}\", window); } }",
            NotReached,
        ),
        (
            "a closure's name",
            "fn main() { [1].iter().map(|window| *window + 1); }",
            NotReached,
        ),
        (
            "the name passed on",
            "fn main() { [1].into_iter().map(window); }",
            Reached,
        ),
        (
            "in a table",
            "static ALL: [fn(u64) -> bool; 1] = [window];\nfn main() {}",
            Reached,
        ),
        (
            "a function in a method",
            "pub struct S;\nimpl S { fn go(&self) { fn inner() { window(5); } inner(); } }\nfn main() { S.go(); }",
            Reached,
        ),
    ] {
        assert_eq!(says(main), want, "{name}");
    }
}

#[test]
fn a_module_is_where_its_mod_says() {
    // `#[path]` gives a file another name than its own, and moves the modules in it.
    let main = "#[path = \"far/plants.rs\"]\nmod near;\nmod build;\nuse near::go;\nfn main() { go(); near::deep::go(); build::go(); }\n";
    let open = "pub fn go() { app::any_gate().open(5); }\n";
    let none = "pub fn go() {}\n";
    for (plants, deep, build) in [(open, none, none), (none, open, none), (none, none, open)] {
        let plants = format!("pub mod deep;\n{plants}");
        let files = [
            ("app/Cargo.toml", MANIFEST),
            ("app/src/lib.rs", LIB),
            ("app/src/main.rs", main),
            ("app/src/far/plants.rs", plants.as_str()),
            ("app/src/far/deep.rs", deep),
            ("app/src/build.rs", build),
        ];
        assert_eq!(
            answer(&files, "Gate::open"),
            Reached,
            "{plants}{deep}{build}"
        );
    }
    // An import from a name that nothing explains is not taken for one of a library.
    let main = |dep: &str| format!("use {dep}::go;\nfn main() {{ go(); }}\n");
    let lib = format!("{LIB}pub mod m {{ pub fn go() {{ crate::any_gate().open(5); }} }}\n");
    let manifest = "[package]\nname = \"app\"\n[dependencies]\nlibc = \"1\"\n";
    for (dep, want) in [
        ("libc", NotReached),
        ("std::io", NotReached),
        ("made_by_a_macro", Unresolved),
    ] {
        let main = main(dep);
        let files = [
            ("app/Cargo.toml", manifest),
            ("app/src/lib.rs", lib.as_str()),
            ("app/src/main.rs", main.as_str()),
        ];
        assert_eq!(answer(&files, "Gate::open"), want, "{dep}");
    }
}

#[test]
fn an_impl_that_no_list_names_is_not_passed_over() {
    let every = "pub trait Shown { fn shown(&self); }\nimpl<T: Copy> Shown for T { fn shown(&self) { any_gate().open(5); } }\n";
    let made = "pub trait Shown { fn shown(&self) { any_gate().open(5); } }\nmacro_rules! show { ($($t:ty),*) => { $(impl Shown for $t {})* }; }\nshow!(u64, Shop);\n";
    // A call of the macro that cannot be written out: its text says which trait it is about.
    let odd = made.replace("show!(u64, Shop)", "show!(u64 Shop)");
    for (name, more, all) in [
        ("for a type parameter", every, true),
        ("by a macro", made, false),
        ("by a macro that is not known", odd.as_str(), true),
    ] {
        for on in ["1u64", "Shop", "vec![1u8]", "[1u8].iter()"] {
            // Only what the macro writes is an impl.
            if !all && on.starts_with(['v', '[']) {
                let main = format!("fn main() {{ let x = {on}; x.shown(); }}\n");
                assert_eq!(gate(more, &main), NotReached, "{name}: {on}");
                continue;
            }
            let main = format!("fn main() {{ let x = {on}; x.shown(); }}\n");
            assert_ne!(gate(more, &main), NotReached, "{name}: {on}");
            let main = format!("fn main() {{ let x = {on}; Shown::shown(&x); }}\n");
            assert_ne!(gate(more, &main), NotReached, "{name}, by the trait: {on}");
        }
    }
    // A method no trait of ours has is the library's.
    assert_eq!(gate(every, "fn main() { vec![1u8].open(5); }"), NotReached);
}
