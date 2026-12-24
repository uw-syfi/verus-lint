//! `closed_surface`: a facade crate shows functions and closed types, and lets no code of its
//! caller in.
//!
//! For the crate between checked code and plain Rust: a caller sees functions on concrete types and
//! holds values it cannot look into. Every file the instance sees is judged; an item counts as shown
//! when it is written `pub` (alone, not `pub(crate)`), in a private module too, since a signature can
//! still hand its values out.
//!
//! Refused:
//! * a `pub trait`: a caller could implement it, and its default bodies are the caller's to call;
//! * a generic parameter, lifetimes included, on a `pub` struct, enum, `type` or executable
//!   function, or on an `impl` block with one: a type parameter brings the caller's own code in;
//! * `impl Trait` and `dyn Trait` in the interface of a `pub` item (parameters, returns, fields,
//!   aliases, constants and statics): the type behind it is not shown;
//! * a `pub` field, ghost ones included, and a `pub enum`, whose variants are always open: data that both sides read
//!   belongs in a plain crate;
//! * an impl, derived or written, of a trait that is not in `traits` (`Deref` hands out what the type
//!   closes over);
//! * a `pub use` whose path does not start with a crate of `reexport`, `crate`, `self`, `super` or a
//!   module of the crate; a `pub extern crate`;
//! * a `cfg` or `cfg_attr` that names anything but `not`, `all`, `any` and the names in `cfg`: the build
//!   that is checked is the build that ships. `cfg_attr` may apply lint levels alone;
//! * a macro call whose name is not in `macros`, and every `macro_rules!`: an item a macro writes is
//!   not seen here;
//! * `#[path = ..]`: the file it names may lie where the instance does not look.
//!
//! Parameters: `traits`, `reexport`, `cfg` (default none), `macros` (default `verus`), `help`.
//!
//! ```toml
//! [ast.rules.serving-surface]
//! kind = "closed_surface"
//! include = ["std/engine/serving/src/**"]
//! traits = ["Debug"]
//! reexport = ["coral_wire"]
//! cfg = ["verus_keep_ghost", "test"]
//! macros = ["verus", "assert", "proof"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnMode, ItemKind, ParsedFile, Tok, TokKind, TypeKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "closed_surface";
/// One-line summary.
pub const SUMMARY: &str = "a facade crate shows only functions and closed types: no trait, generic, `dyn`, open field or feature";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    traits: Vec<String>,
    #[serde(default)]
    reexport: Vec<String>,
    #[serde(default)]
    cfg: Vec<String>,
    #[serde(default = "verus_only")]
    macros: Vec<String>,
    help: Option<String>,
}

fn verus_only() -> Vec<String> {
    vec!["verus".to_string()]
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule { p: params(ID, t)? }))
}

const HELP: &str = "show a function on a concrete type; keep the rest `pub(crate)`";
/// The attributes a `cfg_attr` may apply: levels of lints change no code.
const LEVELS: [&str; 5] = ["allow", "expect", "warn", "deny", "forbid"];

/// `node` is an `impl Trait` or a `dyn Trait` type (its tokens joined without spaces).
fn opaque(node: &str) -> Option<&'static str> {
    ["impl", "dyn"].into_iter().find(|kw| {
        node.strip_prefix(kw)
            .and_then(|r| r.chars().next())
            .is_some_and(|c| {
                c.is_uppercase() || "'?:(~".contains(c) || node[kw.len()..].contains("::")
            })
    })
}

fn is_word(t: &Tok, w: &str) -> bool {
    t.kind == TokKind::Ident && t.text == w
}

impl Rule {
    fn cfg_ok(&self, names: &[String]) -> Option<String> {
        names
            .iter()
            .find(|n| {
                !["not", "all", "any"].contains(&n.as_str()) && !self.p.cfg.iter().any(|c| c == *n)
            })
            .cloned()
    }

    fn types(&self, f: &ParsedFile, say: &mut dyn FnMut(u32, u32, String)) {
        for t in f.items.iter().filter(|t| t.public) {
            match t.kind {
                ItemKind::Trait => {
                    say(
                        t.line,
                        t.col,
                        format!("`pub trait {}`: a caller could implement it", t.name),
                    );
                }
                ItemKind::Enum => {
                    say(
                        t.line,
                        t.col,
                        format!("`pub enum {}`: its variants are open data", t.name),
                    );
                }
                _ => {}
            }
        }
        for t in &f.types {
            for d in t.derives.iter().chain(&t.cfg_derives) {
                if !self.p.traits.contains(&d.name) {
                    say(
                        d.line,
                        d.col,
                        format!(
                            "`{}` derives `{}`, which is not in `traits`",
                            t.name, d.name
                        ),
                    );
                }
            }
            if !t.public {
                continue;
            }
            if t.type_params.as_ref().is_none_or(|p| !p.is_empty()) {
                say(
                    t.line,
                    t.col,
                    format!("`{}` has a generic parameter", t.name),
                );
            }
            if t.kind == TypeKind::Struct {
                for x in t.fields.iter().filter(|x| x.public) {
                    let name = x.name.as_deref().unwrap_or("a positional one");
                    say(
                        x.line,
                        x.col,
                        format!("`{}` has a public field, {name}", t.name),
                    );
                }
            }
        }
        for i in &f.trait_impls {
            if !self.p.traits.contains(&i.trait_name) {
                let to = i.self_type.as_deref().unwrap_or("a type");
                say(
                    i.line,
                    i.col,
                    format!(
                        "`impl {} for {to}`: the trait is not in `traits`",
                        i.trait_path
                    ),
                );
            }
        }
        for s in f.type_sites.iter().filter(|s| s.public) {
            if let Some(kw) = s.nodes.iter().find_map(|n| opaque(n)) {
                say(
                    s.line,
                    s.col,
                    format!(
                        "`{}` shows a type written `{kw} ..`, which hides what it is",
                        s.owner
                    ),
                );
            }
        }
    }

    fn functions(f: &ParsedFile, say: &mut dyn FnMut(u32, u32, String)) {
        for x in f.fns.iter().filter(|x| x.declared_pub) {
            if matches!(x.mode, FnMode::Spec | FnMode::Proof) {
                continue;
            }
            if x.signature.starts_with(&format!("fn{}<", x.name)) {
                say(
                    x.line,
                    x.col,
                    format!("`{}` has a generic parameter", x.name),
                );
            }
        }
        // `impl<` opens a block whose methods all have the parameter.
        for w in f.tokens.windows(2) {
            if is_word(&w[0], "impl") && w[1].text == "<" {
                say(
                    w[0].line,
                    w[0].col,
                    "an `impl` block with a generic parameter".to_string(),
                );
            }
            if is_word(&w[0], "pub") && is_word(&w[1], "extern") {
                say(
                    w[0].line,
                    w[0].col,
                    "`pub extern` shows another crate or a foreign function".to_string(),
                );
            }
        }
    }

    fn builds(&self, f: &ParsedFile, say: &mut dyn FnMut(u32, u32, String)) {
        for a in &f.attrs {
            match a.path.as_str() {
                "path" => say(
                    a.line,
                    a.col,
                    "`#[path]` names a file this rule may not see".to_string(),
                ),
                "cfg" => {
                    if let Some(n) = self.cfg_ok(&a.arg_idents) {
                        say(
                            a.line,
                            a.col,
                            format!("`cfg({})` names `{n}`, which is not in `cfg`", a.args),
                        );
                    }
                }
                "cfg_attr" => {
                    if let Some(x) = a
                        .cfg_attr
                        .iter()
                        .find(|x| !LEVELS.contains(&x.path.as_str()))
                    {
                        say(
                            a.line,
                            a.col,
                            format!(
                                "`cfg_attr` applies `{}`; only a lint level may depend on the build",
                                x.path
                            ),
                        );
                    }
                }
                _ => {}
            }
        }
        for m in &f.macros {
            if !self.p.macros.contains(&m.name) {
                say(
                    m.line,
                    m.col,
                    format!(
                        "`{}!` is not in `macros`: what it writes is not seen",
                        m.name
                    ),
                );
            }
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let help = self.p.help.as_deref().unwrap_or(HELP);
        let mut say = |line: u32, col: u32, what: String| {
            out.push(Diagnostic::at(&f.path, line, col, what).help(help));
        };
        self.types(f, &mut say);
        Self::functions(f, &mut say);
        self.builds(f, &mut say);
        let own: Vec<&str> = ctx
            .crate_of(f)
            .into_iter()
            .flat_map(|c| ctx.crate_files(c))
            .flat_map(|x| x.mods.iter().map(|m| m.name.as_str()))
            .collect();
        for u in f.surface.iter().filter(|u| u.public && u.keyword == "use") {
            let head = u
                .name
                .trim_start_matches("::")
                .split("::")
                .next()
                .unwrap_or("");
            if !(["crate", "self", "super"].contains(&head)
                || own.contains(&head)
                || self.p.reexport.iter().any(|r| r == head))
            {
                say(
                    u.line,
                    u.col,
                    format!("`pub use {}` shows another crate's item", u.name),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const PARAMS: &str =
        "traits = [\"Debug\"]\nreexport = [\"plain\"]\ncfg = [\"verus_keep_ghost\", \"test\"]";

    fn found(src: &str) -> Vec<String> {
        let files = [
            ("s/Cargo.toml", "[package]\nname = \"s\""),
            ("s/src/lib.rs", src),
        ];
        check_snippet("closed_surface", PARAMS, &files)
            .unwrap()
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    #[test]
    fn a_closed_crate_passes() {
        let src = "#![forbid(unsafe_code)]\nmod inner;\npub use inner::Door;\npub use plain::Request;\n\
                   #[cfg(verus_keep_ghost)]\nuse x::Spec;\n\
                   verus! {\n#[derive(Debug)] pub struct Door { inner: Engine<u8> }\n\
                   pub(crate) trait Own { fn f(&self); }\npub(crate) struct Open<T> { pub(crate) t: T }\n\
                   impl Door { pub fn ask(&self, r: Request) -> (a: Option<u8>) { None }\n\
                   pub closed spec fn serves(&self) -> spec_fn(u8) -> bool { |x: u8| true }\n\
                   fn own<T>(t: T, d: &dyn Own) -> impl Own { t } }\n}\n\
                   #[cfg(test)] mod tests { pub trait T {} }\n";
        assert_eq!(found(src), Vec::<String>::new());
    }

    #[test]
    fn each_open_shape_is_refused_once() {
        let mut wrong = Vec::new();
        for (src, needle) in [
            ("pub trait T {}", "`pub trait T`"),
            ("mod m { pub trait T {} }", "`pub trait T`"),
            (
                "verus! { pub trait T { spec fn s() -> bool; } }",
                "`pub trait T`",
            ),
            ("pub struct S<T> { t: T }", "`S` has a generic parameter"),
            (
                "pub struct S<'a> { t: &'a u8 }",
                "`S` has a generic parameter",
            ),
            (
                "pub struct S<const N: usize> { t: [u8; N] }",
                "`S` has a generic parameter",
            ),
            ("pub type A<T> = Vec<T>;", "`A` has a generic parameter"),
            ("pub fn f<T>(t: T) {}", "`f` has a generic parameter"),
            (
                "verus! { impl S { pub fn f<T: Into<u8>>(&self, t: T) {} } }",
                "`f` has a generic parameter",
            ),
            (
                "struct S<T>(T); impl<T> S<T> { fn f() {} }",
                "an `impl` block with a generic parameter",
            ),
            ("pub fn f(t: impl Fn(u8)) {}", "a type written `impl ..`"),
            (
                "pub fn f() -> Option<impl Copy> { None::<u8> }",
                "a type written `impl ..`",
            ),
            (
                "pub fn f() -> Box<dyn std::any::Any> { x() }",
                "a type written `dyn ..`",
            ),
            (
                "pub fn f(t: &(dyn Send + 'static)) {}",
                "a type written `dyn ..`",
            ),
            ("pub type A = Box<dyn Send>;", "a type written `dyn ..`"),
            ("pub const F: &dyn Send = &1u8;", "a type written `dyn ..`"),
            ("pub struct S { pub x: u8 }", "a public field, x"),
            ("pub struct S(pub u8);", "a public field, a positional one"),
            (
                "verus! { pub struct S { pub ghost x: int } }",
                "a public field, x",
            ),
            ("pub struct S { pub x: Ghost<int> }", "a public field, x"),
            ("pub enum E { A(u8) }", "`pub enum E`"),
            (
                "struct S; impl std::ops::Deref for S { type Target = u8; fn deref(&self) -> &u8 { &0 } }",
                "`impl std::ops::Deref for S`",
            ),
            ("#[derive(Debug, Clone)] pub struct S;", "derives `Clone`"),
            (
                "#[cfg_attr(test, derive(Clone))] struct S;",
                "derives `Clone`",
            ),
            ("pub use engine::Token;", "`pub use engine::Token`"),
            ("pub use ::engine::*;", "shows another crate's item"),
            ("pub extern crate engine;", "`pub extern`"),
            ("#[cfg(feature = \"x\")] fn f() {}", "names `feature`"),
            (
                "#[cfg(any(test, debug_assertions))] fn f() {}",
                "names `debug_assertions`",
            ),
            (
                "#[cfg_attr(verus_keep_ghost, inline)] fn f() {}",
                "`cfg_attr` applies `inline`",
            ),
            ("macro_rules! m { () => {} }", "`macro_rules!`"),
            ("include!(\"x.rs\");", "`include!`"),
            ("#[path = \"../x.rs\"] mod m;", "`#[path]`"),
        ] {
            let got = found(src);
            if got.iter().filter(|m| m.contains(needle)).count() != 1 {
                wrong.push(format!("{src}: {got:#?}"));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    #[test]
    fn unknown_keys_are_refused() {
        assert!(check_snippet("closed_surface", "allow = [\"x\"]", &[]).is_err());
    }
}
