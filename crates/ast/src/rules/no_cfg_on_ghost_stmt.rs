//! `no_cfg_on_ghost_stmt`: no `#[cfg(..)]` or `#[cfg_attr(..)]` on a ghost statement.
//!
//! Inside `verus!`, Verus ignores a `cfg` attribute on a ghost statement: a `proof { }` block
//! (expression or statement), a `let ghost` or a `let tracked`. The statement is kept in every
//! configuration. A planted negative control written as
//! `#[cfg(not(feature = "mut-x"))] proof { .. }`, or as two cfg'd `let ghost` twins, therefore
//! verifies the normal code with the feature on (or the mutant twin shadows the real one in the
//! normal build), and passes for the wrong reason. Attributes on items and on exec `let`
//! statements are honored and stay allowed.
//!
//! No parameters.
//!
//! ```toml
//! [ast.rules.cfg-on-ghost-stmt]
//! kind = "no_cfg_on_ghost_stmt"
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::AstRule;
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};

/// Rule id.
pub const ID: &str = "no_cfg_on_ghost_stmt";
/// One-line summary.
pub const SUMMARY: &str = "no `cfg` or `cfg_attr` on a `proof { }` block, `let ghost` or `let tracked` (Verus ignores it)";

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
        for g in &f.cfg_ghost_stmts {
            out.push(
                Diagnostic::at(
                    &f.path,
                    g.line,
                    g.col,
                    format!(
                        "`#[{}]` on a `{}`: Verus ignores it, so the statement is kept in every configuration",
                        g.attr, g.stmt
                    ),
                )
                .help("move the ghost code into an item-level lemma with a cfg'd empty twin, and call the lemma"),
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
        check_snippet("no_cfg_on_ghost_stmt", "", &files).unwrap()
    }

    #[test]
    fn cfg_on_a_proof_block_is_refused() {
        let d = check(
            "verus! {\nfn f(x: u64) {\n    #[cfg(not(feature = \"mut-x\"))]\n    proof {\n        lemma(x);\n    }\n    \
             let y = x;\n    #[cfg_attr(feature = \"mut-y\", verifier::rlimit(1))]\n    proof { lemma(y); }\n    \
             let z = { #[cfg(feature = \"mut-z\")] proof { lemma(y); } 1 };\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(3, 5), (8, 5), (10, 15)], "{d:#?}");
        assert!(
            d[0].message
                .contains("`#[cfg(not(feature=\"mut-x\"))]` on a `proof { }`"),
            "{d:#?}"
        );
        assert!(
            d[0].help
                .as_deref()
                .unwrap()
                .contains("item-level lemma with a cfg'd empty twin"),
            "{d:#?}"
        );
    }

    #[test]
    fn cfg_on_a_ghost_or_tracked_let_is_refused() {
        let d = check(
            "verus! {\nfn f(x: u64) {\n    #[cfg(not(feature = \"mut-x\"))]\n    let ghost g = x;\n    \
             #[cfg(feature = \"mut-x\")]\n    let ghost g = x + 1;\n    \
             #[cfg(not(feature = \"mut-t\"))]\n    let tracked t = make();\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(3, 5), (5, 5), (7, 5)], "{d:#?}");
        assert!(d[0].message.contains("on a `let ghost`"), "{d:#?}");
        assert!(d[2].message.contains("on a `let tracked`"), "{d:#?}");
    }

    #[test]
    fn a_parameter_is_refused() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", ""),
        ];
        assert!(check_snippet("no_cfg_on_ghost_stmt", "x = 1", &files).is_err());
    }

    #[test]
    fn cfg_on_an_item_or_an_exec_let_passes() {
        let d = check(
            "verus! {\n#[cfg(not(feature = \"mut-x\"))]\nproof fn lemma_x() {}\n\
             #[cfg(feature = \"mut-x\")]\nproof fn lemma_x() {}\n\
             fn f(x: u64) {\n    #[cfg(feature = \"mut-y\")]\n    let y = x;\n    \
             #[cfg(not(feature = \"mut-y\"))]\n    let mut y: u64 = x + 1;\n    proof { lemma_x(); }\n    \
             #[verifier::spinoff_prover]\n    proof { lemma_x(); }\n    let ghost g = y;\n}\n}\n",
        );
        assert!(d.is_empty(), "{d:#?}");
    }
}
