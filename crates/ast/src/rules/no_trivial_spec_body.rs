//! `no_trivial_spec_body`: no placeholder definitions.
//!
//! Flags identity closures (`|x| x`), closures whose body is one of the configured constants (`|_,
//! _| true`), and configured expressions inside the methods of configured types (`Set::empty()` in
//! `impl Claim`).
//!
//! * `identity_closures`: flag `|x| x` (default false).
//! * `constant_closures`: literal bodies to flag (`["true"]`; `"*"` flags any literal).
//! * `impl_types`, `forbid_exprs`: token patterns (`Set::empty()`, `|_| 0`) not allowed in
//!   method bodies of an `impl` whose self type or trait is listed.
//!
//! * `tautological_ensures`: flag `ensures` clauses that state nothing: `true`, `X == X`,
//!   `X ==> X`, `X <==> X`, `s =~= s`, and these as the conclusion of an implication, under a
//!   quantifier, as a conjunct or as a disjunct (default false). Function, loop and closure
//!   `ensures` alike.
//!
//! A real definition that looks like a placeholder is kept with an allow comment, when the
//! instance sets `overridable = true`: `// verus-lint: allow(<instance id>): <reason>`.
//!
//! ```toml
//! [ast.rules.spec-placeholders]
//! kind = "no_trivial_spec_body"
//! include = ["spec/**"]
//! identity_closures = true
//! constant_closures = ["true"]
//!
//! [ast.rules.trivial-ensures]
//! kind = "no_trivial_spec_body"
//! tautological_ensures = true
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ClosureBody, ParsedFile};
use crate::pattern::Pattern;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "no_trivial_spec_body";
/// One-line summary.
pub const SUMMARY: &str =
    "no placeholder definitions: identity or constant closures, configured stub expressions";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("impl_types", NameKind::Type),
    NameParam::new("forbid_exprs", NameKind::Words),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    identity_closures: bool,
    #[serde(default)]
    constant_closures: Vec<String>,
    #[serde(default)]
    impl_types: Vec<String>,
    #[serde(default)]
    forbid_exprs: Vec<String>,
    #[serde(default)]
    tautological_ensures: bool,
    help: Option<String>,
}

struct Rule {
    p: Params,
    exprs: Vec<Pattern>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, nothing to flag, or `forbid_exprs` without `impl_types`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if !p.identity_closures
        && p.constant_closures.is_empty()
        && p.forbid_exprs.is_empty()
        && !p.tautological_ensures
    {
        bail!(
            "rule `{ID}`: set `identity_closures`, `constant_closures`, `forbid_exprs` or `tautological_ensures`"
        );
    }
    if p.forbid_exprs.is_empty() != p.impl_types.is_empty() {
        bail!("rule `{ID}`: `forbid_exprs` and `impl_types` go together");
    }
    let exprs = p
        .forbid_exprs
        .iter()
        .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty expression")))
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, exprs }))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let help = self
            .p
            .help
            .as_deref()
            .unwrap_or("write the real definition; a placeholder makes every statement built on it trivially true");
        for c in &f.closures {
            let what = match &c.body {
                ClosureBody::Ident(x)
                    if self.p.identity_closures && c.params.len() == 1 && c.params[0] == *x =>
                {
                    format!("identity closure `|{x}| {x}`")
                }
                ClosureBody::Lit(l)
                    if self.p.constant_closures.iter().any(|k| k == "*" || k == l) =>
                {
                    format!("constant closure `|{}| {l}`", c.params.join(", "))
                }
                _ => continue,
            };
            out.push(
                Diagnostic::at(
                    &f.path,
                    c.line,
                    c.col,
                    format!("{what} is a placeholder definition"),
                )
                .help(help),
            );
        }
        if self.p.tautological_ensures {
            for t in super::tautology::trivial_ensures(&f.tokens) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        t.line,
                        t.col,
                        format!("{} (a vacuous ensures clause)", t.reason),
                    )
                    .help(
                        self.p
                            .help
                            .as_deref()
                            .unwrap_or("state what the function guarantees, or delete the clause"),
                    ),
                );
            }
        }
        for func in &f.fns {
            let Some((a, b)) = func.body_span else {
                continue;
            };
            let Some(ty) = [&func.impl_trait, &func.impl_self]
                .into_iter()
                .flatten()
                .find(|t| self.p.impl_types.contains(t))
            else {
                continue;
            };
            let body = f.tokens_between(a, b);
            for pat in &self.exprs {
                for i in pat.find_all(body, ctx.ws.aliases(f)) {
                    let t = &body[i];
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!(
                                "`{}` in `{ty}::{}` is a hardcoded placeholder",
                                pat.text, func.name
                            ),
                        )
                        .help(help),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn closures() {
        let src = "verus! {\n\
            spec fn a() -> spec_fn(int) -> int { |x| x }\n\
            spec fn b() -> spec_fn(int, int) -> bool { |_, _| true }\n\
            spec fn c() -> spec_fn(int) -> int { |x: int| x + 1 }\n\
            spec fn d() -> bool { forall|x: int| x == x }\n\
            spec fn e() -> Seq<int> { Seq::new(3, |i: int| 0) }\n}\n";
        let d = check_snippet(
            "no_trivial_spec_body",
            "identity_closures = true\nconstant_closures = [\"true\"]",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [2, 3], "{d:#?}");
    }

    fn ensures(src: &str) -> Vec<String> {
        check_snippet(
            "no_trivial_spec_body",
            "tautological_ensures = true",
            &[("core/runtime/src/x.rs", src)],
        )
        .unwrap()
        .into_iter()
        .map(|d| d.message)
        .collect()
    }

    /// Ported from coral's `trivial-ensures` check.
    #[test]
    fn legitimate_ensures_pass() {
        let src = "verus! {\n\
            pub proof fn lemma_ok(a: int, b: int, p: bool, q: bool, r: bool, s: Seq<int>)\n\
                requires a == b\n\
                ensures\n\
                    a == b,\n\
                    old(a) == a,\n\
                    final(s) =~= s,\n\
                    p && q ==> q && r,\n\
                    p && q <==> q && r,\n\
                    p || q ==> q || r,\n\
                    p ==> p && q,\n\
                    p || q && true,\n\
                    forall|i: int| 0 <= i < s.len() ==> s[i] == s[0],\n\
            {\n\
                let ensures = true;\n\
            }\n\
            }\n";
        let m = ensures(src);
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn rejects_trivial_tautologies() {
        let cases = [
            (
                "verus! { pub proof fn f() ensures true {} }",
                "trivial `ensures true`",
            ),
            (
                "verus! { pub proof fn f(x: int) ensures x == x {} }",
                "trivial tautology `X == X`",
            ),
            (
                "verus! { pub proof fn f(msg: int, j: nat) ensures occ_of(msg, j) == occ_of(msg, j), {} }",
                "trivial tautology `X == X`",
            ),
            (
                "verus! { pub proof fn f(p: bool, x: int) ensures p ==> x == x {} }",
                "trivial tautology `X == X`",
            ),
            (
                "verus! { pub proof fn f(n: nat) ensures forall|i: nat| i < n ==> true {} }",
                "trivial `ensures true`",
            ),
            (
                "verus! { pub proof fn f(p: bool, x: int) ensures p ==> { &&& x == x } {} }",
                "trivial tautology `X == X`",
            ),
            (
                "verus! { pub proof fn f(s: Seq<int>) ensures s =~= s {} }",
                "trivial tautology `X =~= X`",
            ),
            (
                "verus! { pub proof fn f(p: bool) ensures p || true {} }",
                "trivial `ensures true`",
            ),
            (
                "verus! { pub proof fn f(p: bool) ensures p ==> p {} }",
                "trivial tautology `X ==> X`",
            ),
            (
                "verus! { pub proof fn f(p: bool) ensures p <==> p {} }",
                "trivial tautology `X <==> X`",
            ),
            (
                "verus! { pub proof fn f(x: Option<int>) ensures match x { Some(v) => v >= 0, None => false }, true {} }",
                "trivial `ensures true`",
            ),
            (
                "verus! { fn f() { let mut i = 0; while i < 3 invariant i <= 3 ensures i >= i { i += 1; } } }",
                "trivial tautology `X >= X`",
            ),
        ];
        for (src, want) in cases {
            let m = ensures(src);
            assert!(m.iter().any(|x| x.contains(want)), "{src}: {m:?}");
        }
    }

    #[test]
    fn stub_exprs_in_impls_and_the_allow_comment() {
        let src = "verus! {\n\
            impl Claim for Req {\n  spec fn reads(&self) -> Set<int> { Set::empty() }\n  spec fn n(&self) -> spec_fn(int) -> int { |_| 0 }\n}\n\
            impl Other for X { spec fn reads(&self) -> Set<int> { Set::empty() } }\n\
            impl Req for Y { spec fn r(&self) -> Set<int> { Set::empty() } }\n\
            impl Req {\n  // verus-lint: allow(no_trivial_spec_body): the request reads nothing by design\n  spec fn none(&self) -> Set<int> { Set::empty() }\n}\n\
            impl Req {\n  // verus-lint: allow(no_trivial_spec_body)\n  spec fn z(&self) -> Set<int> { Set::empty() }\n}\n}\n";
        let inst = "impl_types = [\"Req\"]\nforbid_exprs = [\"Set::empty()\", \"|_| 0\"]\noverridable = true";
        let d = check_snippet("no_trivial_spec_body", inst, &[("lib/a/src/lib.rs", src)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [3, 4, 7, 14], "{d:#?}");
        assert!(d[3].message.contains("gives no reason"), "{d:#?}");
    }
}
