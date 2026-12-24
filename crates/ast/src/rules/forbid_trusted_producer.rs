//! `forbid_trusted_producer`: no unchecked code may produce a value of a listed type (a proof
//! token whose only legal producer is a verified function).
//!
//! A token type is unforgeable only if every way to obtain one goes through code the verifier
//! checks. This rule refuses the four ways around that:
//!
//! * (a) a trusted function (`#[verifier::external_body]`, `#[verifier(external_body)]` or
//!   `#[verifier::external_fn_specification]`, see `attributes`) whose return type mentions a
//!   listed type anywhere: `T`, `Tracked<T>`, `Ghost<T>`, `(u8, T)`, `&T`, `Self` in an `impl T`;
//! * (b) an `assume_specification[ .. ]` whose return type mentions a listed type;
//! * (c) an unchecked constructor (`Tracked::assume_new`, `Tracked::assume_new_fallback`, see
//!   `constructors`) whose generic arguments name a listed type (`Tracked::<T>::assume_new`,
//!   `<Tracked<T>>::assume_new`), or that is used inside a function whose signature, or any
//!   `let` type annotation in its body, names a listed type;
//! * (d) a generic producer: a function or `assume_specification` with a type parameter `X` that
//!   returns `Tracked<X>` (see `wrappers`) or `tracked X`, and is trusted or uses an unchecked
//!   constructor. It forges every type, the listed ones included.
//!
//! A listed name also covers its renames (`use ..::T as U;`) and every `type` alias whose target
//! mentions it, anywhere in the workspace.
//!
//! * `types`: identifiers of the protected types (matched against a path's last segment).
//! * `attributes`: function attributes that mark trusted code.
//! * `constructors`: paths of unchecked constructors, matched as a path suffix.
//! * `wrappers`: the generic wrappers whose `Wrapper<X>` return makes a generic producer.
//!
//! ```toml
//! [ast.rules.valid-launch-anti-forgery]
//! kind = "forbid_trusted_producer"
//! types = ["ValidLaunchProof"]
//! exclude = ["tests/**"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, ParsedFile, TypeTree};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "forbid_trusted_producer";
/// One-line summary.
pub const SUMMARY: &str =
    "no trusted function, assumed specification or unchecked constructor produces a listed type";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("types", NameKind::Type)];

fn default_attrs() -> Vec<String> {
    vec![
        "verifier::external_body".into(),
        "verifier::external_fn_specification".into(),
    ]
}

fn default_ctors() -> Vec<String> {
    vec![
        "Tracked::assume_new".into(),
        "Tracked::assume_new_fallback".into(),
    ]
}

fn default_wrappers() -> Vec<String> {
    vec!["Tracked".into()]
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    types: Vec<String>,
    #[serde(default = "default_attrs")]
    attributes: Vec<String>,
    #[serde(default = "default_ctors")]
    constructors: Vec<String>,
    #[serde(default = "default_wrappers")]
    wrappers: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or an empty `types`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.types.is_empty() {
        bail!("rule `{ID}`: `types` is empty");
    }
    if p.types.iter().any(|t| t.is_empty() || t.contains("::")) {
        bail!("rule `{ID}`: each `types` entry is one identifier");
    }
    Ok(Box::new(Rule { p }))
}

/// The listed names plus every rename and alias that reaches one, over the whole workspace.
fn closure_names(types: &[String], ctx: &WorkspaceCtx<'_>) -> BTreeSet<String> {
    let mut names: BTreeSet<String> = types.iter().cloned().collect();
    loop {
        let before = names.len();
        for f in &ctx.ws.files {
            for r in &f.use_renames {
                if names.contains(&r.name) {
                    names.insert(r.rename.clone());
                }
            }
            for a in &f.type_aliases {
                if a.target_idents.iter().any(|i| names.contains(i)) {
                    names.insert(a.name.clone());
                }
            }
        }
        if names.len() == before {
            return names;
        }
    }
}

/// The listed names as seen inside `func`: `Self` counts in an `impl` of a listed type.
fn names_in<'n>(names: &'n BTreeSet<String>, func: Option<&FnInfo>) -> Names<'n> {
    Names {
        set: names,
        self_listed: func
            .and_then(|f| f.impl_self.as_ref())
            .is_some_and(|s| names.contains(s)),
    }
}

struct Names<'n> {
    set: &'n BTreeSet<String>,
    self_listed: bool,
}

impl Names<'_> {
    fn is(&self, ident: &str) -> bool {
        self.set.contains(ident) || (self.self_listed && ident == "Self")
    }

    /// The first listed name the type mentions, at any depth.
    fn in_tree<'t>(&self, t: &'t TypeTree) -> Option<&'t str> {
        if let Some(i) = t.ident.as_deref()
            && self.is(i)
        {
            return Some(i);
        }
        t.children.iter().find_map(|c| self.in_tree(c))
    }
}

/// Does `t` return a value of a free type parameter: `Wrapper<X>` at any depth, or a bare `X`
/// declared `tracked`? Returns `X`.
fn generic_return<'t>(
    t: &'t TypeTree,
    tracked: bool,
    type_params: &[String],
    wrappers: &[String],
) -> Option<&'t str> {
    let is_param = |c: &TypeTree| {
        c.bare
            && type_params
                .iter()
                .any(|p| Some(p.as_str()) == c.ident.as_deref())
    };
    if tracked && is_param(t) {
        return t.ident.as_deref();
    }
    wrapped_param(t, wrappers, &is_param)
}

/// The first `Wrapper<X>` node at any depth whose argument `X` satisfies `is_param`.
fn wrapped_param<'t>(
    t: &'t TypeTree,
    wrappers: &[String],
    is_param: &dyn Fn(&TypeTree) -> bool,
) -> Option<&'t str> {
    if t.ident.as_ref().is_some_and(|i| wrappers.contains(i))
        && let Some(c) = t.children.iter().find(|c| is_param(c))
    {
        return c.ident.as_deref();
    }
    t.children
        .iter()
        .find_map(|c| wrapped_param(c, wrappers, is_param))
}

/// Is `path` (`a::b::c`) equal to `ctor` or does it end with `::ctor`?
fn path_is(path: &str, ctor: &str) -> bool {
    path == ctor
        || path
            .strip_suffix(ctor)
            .is_some_and(|rest| rest.ends_with("::"))
}

fn within(at: (u32, u32), span: ((u32, u32), (u32, u32))) -> bool {
    span.0 < at && at < span.1
}

/// The innermost function whose body holds `at`.
fn enclosing(f: &ParsedFile, at: (u32, u32)) -> Option<&FnInfo> {
    f.fns
        .iter()
        .filter(|func| func.body_span.is_some_and(|s| within(at, s)))
        .max_by_key(|func| func.body_span.map(|s| s.0))
}

/// A listed name the function's signature (name to body) or a `let` annotation in its body names.
fn fn_mentions<'a>(f: &'a ParsedFile, func: &FnInfo, names: &Names<'_>) -> Option<&'a str> {
    let body = func.body_span?;
    let sig = f
        .tokens_between((func.line, 0), body.0)
        .iter()
        .find(|t| names.is(&t.text))
        .map(|t| t.text.as_str());
    sig.or_else(|| {
        f.let_types
            .iter()
            .filter(|l| within((l.line, l.col), body))
            .find_map(|l| names.in_tree(&l.tree))
    })
}

impl Rule {
    fn trusted_attr<'a>(&self, func: &'a FnInfo) -> Option<&'a str> {
        func.attrs
            .iter()
            .find(|a| self.p.attributes.contains(a))
            .map(String::as_str)
    }

    fn ctor_of(&self, path: &str) -> Option<&str> {
        self.p
            .constructors
            .iter()
            .find(|c| path_is(path, c))
            .map(String::as_str)
    }

    fn check_file(&self, f: &ParsedFile, names: &BTreeSet<String>, out: &mut Vec<Diagnostic>) {
        let help = self.p.help.as_deref().unwrap_or(
            "a protected type is produced only by verified code; delete the trusted producer and \
             call the verified one",
        );
        let mut flagged: BTreeSet<(u32, u32)> = BTreeSet::new();
        // (a) and (d) for trusted functions.
        for func in &f.fns {
            let Some(attr) = self.trusted_attr(func) else {
                continue;
            };
            let Some(t) = &func.output_tree else { continue };
            let n = names_in(names, Some(func));
            let msg = if let Some(hit) = n.in_tree(t) {
                format!(
                    "`#[{attr}]` fn `{}` returns `{hit}` (in `{}`)",
                    func.name, t.text
                )
            } else if let Some(x) =
                generic_return(t, func.output_tracked, &func.type_params, &self.p.wrappers)
            {
                format!(
                    "`#[{attr}]` fn `{}` returns `{}` for any `{x}`: a generic forger",
                    func.name, t.text
                )
            } else {
                continue;
            };
            flagged.insert((func.line, func.col));
            out.push(Diagnostic::at(&f.path, func.line, func.col, msg).help(help));
        }
        // (b) and (d) for assumed specifications.
        for s in &f.assume_specs {
            let Some(t) = &s.output_tree else { continue };
            let n = names_in(names, None);
            let msg = if let Some(hit) = n.in_tree(t) {
                format!(
                    "`assume_specification[{}]` returns `{hit}` (in `{}`)",
                    s.path, t.text
                )
            } else if let Some(x) =
                generic_return(t, s.output_tracked, &s.type_params, &self.p.wrappers)
            {
                format!(
                    "`assume_specification[{}]` returns `{}` for any `{x}`: a generic forger",
                    s.path, t.text
                )
            } else {
                continue;
            };
            out.push(Diagnostic::at(&f.path, s.line, s.col, msg).help(help));
        }
        // (c) and (d) for unchecked constructors.
        for e in &f.expr_paths {
            let Some(ctor) = self.ctor_of(&e.path) else {
                continue;
            };
            let func = enclosing(f, (e.line, e.col));
            let n = names_in(names, func);
            let msg = if let Some(hit) = e.generic_args.iter().find_map(|g| n.in_tree(g)) {
                format!("`{ctor}` names `{hit}`")
            } else if let Some(func) = func
                && let Some(hit) = fn_mentions(f, func, &n)
            {
                format!("`{ctor}` in fn `{}`, which names `{hit}`", func.name)
            } else if let Some(func) = func
                && !flagged.contains(&(func.line, func.col))
                && let Some(t) = &func.output_tree
                && let Some(x) =
                    generic_return(t, func.output_tracked, &func.type_params, &self.p.wrappers)
            {
                format!(
                    "`{ctor}` in fn `{}`, which returns `{}` for any `{x}`: a generic forger",
                    func.name, t.text
                )
            } else {
                continue;
            };
            out.push(Diagnostic::at(&f.path, e.line, e.col, msg).help(help));
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        // A rename or alias in any file widens what every file may not produce.
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let names = closure_names(&self.p.types, ctx);
        for f in ctx.files() {
            self.check_file(f, &names, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "types = [\"ValidLaunchProof\"]";

    fn run(src: &str) -> Vec<crate::diag::Diagnostic> {
        check_snippet("forbid_trusted_producer", CFG, &[("a/src/lib.rs", src)]).unwrap()
    }

    #[test]
    fn a_external_body_returning_the_type_is_refused() {
        let src = "verus! {\n\
                   #[verifier::external_body]\npub proof fn f() -> (tracked p: ValidLaunchProof) { unimplemented!() }\n\
                   #[verifier(external_body)]\nfn g() -> (r: (u8, Tracked<launch::ValidLaunchProof>)) { unimplemented!() }\n\
                   #[verifier::external_body]\nfn h(x: &u8) -> Ghost<&ValidLaunchProof> { unimplemented!() }\n\
                   impl ValidLaunchProof {\n#[verifier::external_body]\nproof fn mint() -> (tracked s: Self) { unimplemented!() }\n}\n\
                   }\n";
        let d = run(src);
        assert_eq!(d.len(), 4, "{d:#?}");
        assert_eq!(d[0].line, 3);
        assert!(
            d[1].message.contains("Tracked<launch::ValidLaunchProof>"),
            "{d:#?}"
        );
        assert!(d[3].message.contains("`Self`"), "{d:#?}");
    }

    #[test]
    fn a_alias_and_rename_do_not_hide_the_type() {
        let src = "use launch::ValidLaunchProof as Vlp;\ntype Tok = Tracked<Vlp>;\nverus! {\n\
                   #[verifier::external_body]\nfn f() -> Tok { unimplemented!() }\n}\n";
        let d = run(src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("`Tok`"), "{d:#?}");
    }

    #[test]
    fn b_assume_specification_returning_the_type_is_refused() {
        let src = "verus! {\n\
                   pub assume_specification[ launch::make ](x: u64) -> (r: Tracked<ValidLaunchProof>);\n\
                   pub assume_specification[ launch::other ](x: u64) -> (r: u64);\n}\n";
        let d = run(src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].line, 2);
        assert!(d[0].message.contains("launch::make"), "{d:#?}");
    }

    #[test]
    fn c_assume_new_naming_the_type_is_refused() {
        let src = "verus! {\n\
                   fn turbofish() { let t = Tracked::<ValidLaunchProof>::assume_new(); }\n\
                   fn qself() { let t = <Tracked<ValidLaunchProof>>::assume_new(); }\n\
                   fn sig() -> (r: Tracked<ValidLaunchProof>) { Tracked::assume_new() }\n\
                   fn annotated() { let t: Tracked<ValidLaunchProof> = vstd::prelude::Tracked::assume_new_fallback(); }\n\
                   fn unrelated() { let t: Tracked<Other> = Tracked::assume_new(); }\n\
                   }\n";
        let d = run(src);
        assert_eq!(d.len(), 4, "{d:#?}");
        assert_eq!(
            d.iter().map(|d| d.line).collect::<Vec<_>>(),
            [2, 3, 4, 5],
            "{d:#?}"
        );
        assert!(d[3].message.contains("assume_new_fallback"), "{d:#?}");
    }

    #[test]
    fn d_generic_forgers_are_refused() {
        let src = "verus! {\n\
                   #[verifier::external_body]\nfn forge<T>() -> Tracked<T> { unimplemented!() }\n\
                   fn forge2<A>() -> (r: Tracked<A>) { Tracked::assume_new() }\n\
                   #[verifier::external_body]\nproof fn forge3<T>() -> (tracked t: T) { unimplemented!() }\n\
                   pub assume_specification<T>[ lib::forge4::<T> ]() -> Tracked<T>;\n\
                   }\n";
        let d = run(src);
        assert_eq!(d.len(), 4, "{d:#?}");
        assert!(
            d.iter().all(|d| d.message.contains("generic forger")),
            "{d:#?}"
        );
    }

    #[test]
    fn verified_producers_and_unrelated_trusted_code_pass() {
        let src = "verus! {\n\
                   pub proof fn prove_launch(tracked w: &Witness, k: Kernel) -> (tracked p: ValidLaunchProof)\n\
                       requires w.covers(k),\n    ensures p.kernel() == k,\n\
                   { ValidLaunchProof::from_witness(w, k) }\n\
                   #[verifier::external_body]\nfn raw_len(x: &[u8]) -> (r: usize) ensures r == x.len() { x.len() }\n\
                   #[verifier::external_body]\nfn wrap<T>(x: T) -> Box<T> { Box::new(x) }\n\
                   fn generic<T>(t: Tracked<T>) -> Tracked<T> { t }\n\
                   fn takes(p: Tracked<ValidLaunchProof>) -> u64 { 0 }\n\
                   }\n";
        let d = run(src);
        assert!(d.is_empty(), "{d:#?}");
    }
}
