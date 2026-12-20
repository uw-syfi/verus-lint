//! `no_module_broadcast_use`: no `broadcast use` at module scope.
//!
//! A `broadcast use` item directly in a module (a `verus!` block or a `mod` body) puts the
//! named lemmas' `ensures` into every query of every function of that module, whether or not
//! the function reads them: each proof pays for the group's quantifiers, and a later edit to
//! one proof can come to depend on a lemma it never named. Inside a function body (at its top,
//! in a `proof { }` block or in an `assert .. by { }`) the lemmas reach only that proof. Files
//! that keep a module-level use on purpose go in the instance's `exclude`.
//!
//! No parameters.
//!
//! ```toml
//! [ast.rules.no-module-broadcast-use]
//! kind = "no_module_broadcast_use"
//! include = ["core/**"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::AstRule;
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};

/// Rule id.
pub const ID: &str = "no_module_broadcast_use";
/// One-line summary.
pub const SUMMARY: &str =
    "no `broadcast use` at module scope: name broadcast lemmas inside the proofs that read them";

struct Rule;

/// Build the rule.
///
/// # Errors
/// Any parameter (the rule takes none).
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    if let Some(k) = t.keys().next() {
        bail!("rule `{ID}`: takes no parameters (got `{k}`)");
    }
    Ok(Box::new(Rule))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for u in f.broadcast_use_items.iter().filter(|u| !u.in_fn) {
            out.push(
                Diagnostic::at(
                    &f.path,
                    u.line,
                    u.col,
                    format!(
                        "module-level `broadcast use {}`: every function of the module carries these lemmas",
                        u.paths.join(", ")
                    ),
                )
                .help(
                    "delete it if no proof needs it; else put `broadcast use` in each proof that reads it (at the \
                     top of a proof fn's body, or in the `proof { }` or `assert .. by { }` that needs it)",
                ),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    fn check(src: &str) -> Vec<crate::diag::Diagnostic> {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", src),
        ];
        check_snippet("no_module_broadcast_use", "", &files).unwrap()
    }

    #[test]
    fn a_module_level_broadcast_use_is_refused() {
        let d = check(
            "verus! {\nbroadcast use {vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};\n\
             proof fn p() {}\nmod m {\n    broadcast use crate::group_laws;\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(2, 1), (5, 5)], "{d:#?}");
        assert!(
            d[0].message.contains(
                "module-level `broadcast use vstd::set::group_set_lemmas, vstd::map::group_map_lemmas`"
            ),
            "{d:#?}"
        );
        assert!(d[1].message.contains("crate::group_laws"), "{d:#?}");
        assert!(
            d[0].help
                .as_deref()
                .unwrap()
                .contains("delete it if no proof needs it"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_broadcast_use_inside_a_function_passes() {
        let d = check(
            "verus! {\nproof fn p(s: Set<int>) {\n    broadcast use vstd::set::group_set_lemmas;\n}\n\
             fn e(x: u64) {\n    proof {\n        broadcast use vstd::map::group_map_lemmas;\n    }\n    \
             assert(x == x) by {\n        broadcast use vstd::seq::group_seq_axioms;\n    }\n}\n\
             impl S {\n    proof fn q() {\n        broadcast use crate::group_laws;\n    }\n}\n\
             trait T {\n    proof fn r() {\n        broadcast use crate::group_laws;\n    }\n}\n\
             broadcast group group_laws {\n    lemma_a,\n}\n}\n",
        );
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_parameter_is_refused() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", ""),
        ];
        assert!(check_snippet("no_module_broadcast_use", "x = 1", &files).is_err());
    }
}
