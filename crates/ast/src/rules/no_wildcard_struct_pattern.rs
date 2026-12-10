//! `no_wildcard_struct_pattern`: no `match` arm pattern ignores fields with `..`
//! (`Foo { a, .. }`). An evaluator that matches this way silently skips fields added later.
//!
//! * `tuple_struct`: also flag `Foo(..)` and `Foo(a, ..)` (default false).
//! * `modes`: only inside functions of these modes (`spec`, `proof`, `exec`; default all).
//!
//! ```toml
//! [ast.rules.spec-no-rest]
//! kind = "no_wildcard_struct_pattern"
//! include = ["spec/**"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::{AstRule, params};
use crate::rules::modes::Modes;
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "no_wildcard_struct_pattern";
/// One-line summary.
pub const SUMMARY: &str = "match arms name every field (no `Foo { .. }` patterns)";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    tuple_struct: bool,
    #[serde(default)]
    modes: Modes,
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
        for arm in f
            .arms
            .iter()
            .filter(|a| self.0.modes.admits(a.func.as_ref()))
        {
            for r in arm.rests.iter().filter(|r| self.0.tuple_struct || !r.tuple) {
                let shown = if r.tuple {
                    format!("{}(..)", r.path)
                } else {
                    format!("{} {{ .. }}", r.path)
                };
                out.push(
                    Diagnostic::at(&f.path, r.line, r.col, format!("match arm pattern `{shown}` ignores fields"))
                        .help("bind every field (`_` for one you do not need), so a new field cannot be skipped silently"),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const SRC: &str = "verus! {\n\
        spec fn f(e: E) -> int {\n  match e {\n    E::A { x, .. } => x,\n    E::B(y, ..) => y,\n    E::C { x, y: _ } => x,\n    _ => 0,\n  }\n}\n\
        spec fn g(e: E) -> int { let E::A { x, .. } = e; x }\n}\n";

    #[test]
    fn rest_in_match_arms() {
        let d = check_snippet(
            "no_wildcard_struct_pattern",
            "",
            &[("spec/a/src/lib.rs", SRC)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].line, 4);
        let d = check_snippet(
            "no_wildcard_struct_pattern",
            "tuple_struct = true",
            &[("spec/a/src/lib.rs", SRC)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn modes_filter() {
        let d = check_snippet(
            "no_wildcard_struct_pattern",
            "modes = [\"exec\"]",
            &[("spec/a/src/lib.rs", SRC)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
