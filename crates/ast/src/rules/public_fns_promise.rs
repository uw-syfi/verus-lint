//! `public_fns_promise`: every public executable function over a type says what it leaves.
//!
//! A type whose values are built by calls (a builder) is only as good as what those calls promise. Verus checks the body of a function
//! without an `ensures` and tells its caller nothing: whatever the last call then promises of the value rests on nothing, and no proof fails.
//!
//! Judged is each executable function declared `pub`, or in a trait, that is a method of one of `types`, or has one of them in a parameter or
//! in what it returns. A finding is one that
//!
//! * has no `ensures`; or
//! * stands outside `verus!`, where it can have none; or
//! * is given one of `types` as `&mut` and has an `ensures` that does not name it: what it wrote there is unsaid.
//!
//! A function of a trait's `impl` has the trait's `ensures`, so the trait's declaration is judged in its place. `ensures true` and its kin are
//! `no_trivial_spec_body`'s (`tautological_ensures`). A function that has one of `types` inside a type of its own is judged only when that type
//! is listed too, and a type's own `type_invariant` counts for nothing.
//!
//! ```toml
//! [ast.rules.builder-words-promise]
//! kind = "public_fns_promise"
//! include = ["plan/builders/src/**"]
//! types = ["Builder"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, FnMode, ParsedFile, TypeTree};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "public_fns_promise";
/// One-line summary.
pub const SUMMARY: &str = "a public executable function that takes or gives a listed type has an ensures, which names what it writes";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("types", NameKind::Type)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    types: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or no type.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.types.is_empty() {
        bail!("rule `{ID}`: `types` names no type");
    }
    Ok(Box::new(Rule { p }))
}

/// How a function has `self`: the text between the parenthesis and the word, or nothing.
fn receiver(f: &FnInfo) -> Option<&str> {
    let inside = f.signature.split_once('(')?.1;
    let first = inside.split([',', ')', ':']).next()?;
    first.strip_suffix("self")
}

impl Rule {
    /// Does the type hold one of `types`? `Self` is the type of the `impl`.
    fn holds(&self, f: &FnInfo, t: &TypeTree) -> bool {
        let listed = |n: &TypeTree| {
            n.ident.as_ref().is_some_and(|i| {
                let i = if i == "Self" {
                    f.impl_self.as_ref().unwrap_or(i)
                } else {
                    i
                };
                self.p.types.contains(i)
            })
        };
        listed(t) || t.any_below(&listed)
    }

    /// The names under which the function is given one of `types`, each with whether it may write there.
    fn given(&self, f: &FnInfo) -> Vec<(String, bool)> {
        let mut all = Vec::new();
        if f.impl_self
            .as_ref()
            .is_some_and(|t| self.p.types.contains(t))
            && let Some(r) = receiver(f)
        {
            all.push(("self".to_owned(), r.starts_with('&') && r.ends_with("mut")));
        }
        for p in f.params.iter().filter(|p| self.holds(f, &p.tree)) {
            let writes =
                p.ty.starts_with("&mut") || (p.ty.starts_with("&'") && p.ty.contains("mut"));
            all.push((p.name.clone().unwrap_or_default(), writes));
        }
        all
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, file: &ParsedFile, _ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for f in &file.fns {
            if f.mode != FnMode::Exec || f.impl_trait.is_some() || !(f.declared_pub || f.in_trait) {
                continue;
            }
            let given = self.given(f);
            if given.is_empty() && !f.output_tree.as_ref().is_some_and(|t| self.holds(f, t)) {
                continue;
            }
            let what = if !f.in_verus {
                "stands outside `verus!`, so it promises nothing".to_owned()
            } else if f.ensures.is_empty() {
                "has no `ensures`, so it promises nothing".to_owned()
            } else {
                let unsaid: Vec<_> = given
                    .iter()
                    .filter(|(n, writes)| *writes && !f.ensures.iter().any(|t| t.text == *n))
                    .map(|(n, _)| format!("`{n}`"))
                    .collect();
                if unsaid.is_empty() {
                    continue;
                }
                format!(
                    "may write {}, and its `ensures` does not name it",
                    unsaid.join(", ")
                )
            };
            let name = f
                .impl_self
                .as_ref()
                .map_or_else(|| f.name.clone(), |t| format!("{t}::{}", f.name));
            out.push(
                Diagnostic::at(&file.path, f.line, f.col, format!("`{name}` {what}")).help(
                    self.p.help.as_deref().unwrap_or(
                        "say in an `ensures` what the value holds afterwards; what a caller builds with this function rests on it",
                    ),
                ),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ID;
    use crate::check_snippet;

    fn found(src: &str) -> Vec<String> {
        check_snippet(ID, "types = [\"Builder\"]", &[("plan/b/src/words.rs", src)])
            .unwrap()
            .into_iter()
            .map(|d| format!("{}: {}", d.line, d.message))
            .collect()
    }

    #[test]
    fn a_word_that_promises_nothing() {
        let got = found(
            "verus! {\n\
             pub fn input(b: &mut Builder, n: u64) -> (r: u64) { n }\n\
             pub fn new() -> (r: Builder) { Builder {} }\n\
             pub fn tried() -> (r: Result<Builder, u64>) { Err(1) }\n\
             pub fn read(b: &Builder) -> (r: u64) requires b.ok() { 1 }\n\
             impl Builder {\n\
             pub fn refuse(&mut self) { }\n\
             pub fn done(self) -> (r: u64) { 1 }\n\
             pub fn empty() -> (r: Self) { Builder {} }\n\
             }\n\
             impl Buf { pub fn shaped(n: u64, b: &mut Builder) -> (r: Buf) { Buf {} } }\n\
             pub trait IntoLaunch { fn put(self, b: &mut Builder); }\n\
             }\n\
             pub fn plain(b: &mut Builder) { }\n",
        );
        let none = "has no `ensures`, so it promises nothing";
        assert_eq!(
            got,
            [
                format!("2: `input` {none}"),
                format!("3: `new` {none}"),
                format!("4: `tried` {none}"),
                format!("5: `read` {none}"),
                format!("7: `Builder::refuse` {none}"),
                format!("8: `Builder::done` {none}"),
                format!("9: `Builder::empty` {none}"),
                format!("11: `Buf::shaped` {none}"),
                format!("12: `put` {none}"),
                "14: `plain` stands outside `verus!`, so it promises nothing".to_owned(),
            ]
        );
    }

    #[test]
    fn what_is_written_is_named() {
        let got = found(
            "verus! {\n\
             pub fn input(b: &mut Builder, n: u64) -> (r: u64) ensures r == n { n }\n\
             pub fn lent<'a>(b: &'a mut Builder) -> (r: u64) ensures r == 1 { 1 }\n\
             impl Builder { pub fn refuse(&mut self) -> (r: u64) ensures r == 1 { 1 } }\n\
             }\n",
        );
        assert_eq!(
            got,
            [
                "2: `input` may write `b`, and its `ensures` does not name it",
                "3: `lent` may write `b`, and its `ensures` does not name it",
                "4: `Builder::refuse` may write `self`, and its `ensures` does not name it",
            ]
        );
    }

    #[test]
    fn what_passes() {
        let got = found(
            "verus! {\n\
             pub fn input(b: &mut Builder, n: u64) -> (r: u64) ensures r == n, final(b).holds(n) { n }\n\
             pub fn read(b: &Builder) -> (r: u64) ensures r == 1 { 1 }\n\
             impl Builder {\n\
             pub fn refuse(&mut self) ensures !final(self).ok() { }\n\
             pub fn done(mut self) -> (r: u64) ensures r == 1 { 1 }\n\
             pub open spec fn ok(self) -> bool { true }\n\
             pub proof fn lemma(self) { }\n\
             fn own(&mut self) { }\n\
             pub(crate) fn near(&mut self) { }\n\
             }\n\
             impl IntoLaunch for u64 { fn put(self, b: &mut Builder) { } }\n\
             pub trait IntoLaunch { fn put(self, b: &mut Builder) ensures final(b).ok(); }\n\
             impl Buf { pub fn len(self) -> (r: u64) { 1 } pub fn same(self) -> (r: Self) { self } }\n\
             }\n",
        );
        assert!(got.is_empty(), "{got:#?}");
    }

    #[test]
    fn no_type_is_refused() {
        let e = check_snippet(ID, "types = []", &[("a/src/lib.rs", "")]).unwrap_err();
        assert!(format!("{e:#}").contains("names no type"), "{e:#}");
    }
}
