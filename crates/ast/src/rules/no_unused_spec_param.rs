//! `no_unused_spec_param`: every parameter of a public `spec fn` is read by its body or its
//! clauses. An unused parameter usually means the definition forgot an input it claims to
//! depend on.
//!
//! * `public_only`: judge only public functions (default true).
//! * `trait_impls`: also judge methods of trait impls, whose signatures the trait fixes (default false).
//! * `modes`: function modes judged (default `["spec"]`).
//!
//! A parameter whose name starts with `_` is unused on purpose.
//!
//! ```toml
//! [ast.rules.spec-params]
//! kind = "no_unused_spec_param"
//! include = ["spec/**"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnMode, ParsedFile};
use crate::registry::{AstRule, params};
use crate::rules::modes::Modes;
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "no_unused_spec_param";
/// One-line summary.
pub const SUMMARY: &str = "public spec functions read every parameter";

const fn yes() -> bool {
    true
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "yes")]
    public_only: bool,
    #[serde(default)]
    trait_impls: bool,
    modes: Option<Modes>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for func in &f.fns {
            let mode_ok = self
                .0
                .modes
                .as_ref()
                .map_or(func.mode == FnMode::Spec, |m| m.has(func.mode));
            let Some((_, body_end)) = func.body_span else {
                continue;
            };
            if !mode_ok
                || (self.0.public_only && !func.public)
                || (!self.0.trait_impls && func.impl_trait.is_some())
            {
                continue;
            }
            let rest = f.tokens_between(func.params_end, body_end);
            for p in &func.params {
                let Some(name) = &p.name else { continue };
                if name.starts_with('_') || rest.iter().any(|t| t.is_ident(name)) {
                    continue;
                }
                out.push(
                    Diagnostic::at(&f.path, p.line, p.col, format!("parameter `{name}` of `{}` is never read", func.name))
                        .help("use it in the definition, drop it, or name it `_name` if the signature must keep it"),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn unused_params() {
        let src = "verus! {\n\
            pub open spec fn f(a: int, b: int) -> int { a }\n\
            pub open spec fn g(a: int, _b: int) -> int recommends a > 0 { 1 }\n\
            spec fn private(a: int) -> int { 0 }\n\
            pub open spec fn h(a: int) -> (r: int) { 0 }\n\
            impl T for S { open spec fn m(&self, a: int) -> int { 0 } }\n\
            pub proof fn p(a: int) {}\n\
            pub uninterp spec fn u(a: int) -> int;\n}\n";
        let d = check_snippet("no_unused_spec_param", "", &[("spec/a/src/lib.rs", src)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [2, 5], "{d:#?}");
        let d = check_snippet(
            "no_unused_spec_param",
            "public_only = false\ntrait_impls = true",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 4, "{d:#?}");
    }
}
