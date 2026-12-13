//! `no_cfg_on_proof_block`: no `#[cfg(..)]` or `#[cfg_attr(..)]` on a `proof { }` block.
//!
//! Inside `verus!`, Verus ignores a `cfg` attribute on a `proof { }` block expression or
//! statement: the block is verified whatever the configuration. A planted negative control
//! written as `#[cfg(not(feature = "mut-x"))] proof { .. }` therefore still verifies with the
//! feature on, and passes for the wrong reason. Attributes on items and on `let` statements are
//! honored and stay allowed.
//!
//! No parameters.
//!
//! ```toml
//! [ast.rules.cfg-on-proof-block]
//! kind = "no_cfg_on_proof_block"
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::AstRule;
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};

/// Rule id.
pub const ID: &str = "no_cfg_on_proof_block";
/// One-line summary.
pub const SUMMARY: &str =
    "no `cfg` or `cfg_attr` attribute on a `proof { }` block (Verus ignores it)";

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
        for b in &f.cfg_proof_blocks {
            out.push(
                Diagnostic::at(
                    &f.path,
                    b.line,
                    b.col,
                    format!(
                        "`#[{}]` on a `proof {{ }}` block: Verus ignores it, so the block is verified in every configuration",
                        b.attr
                    ),
                )
                .help("move the proof into an item-level lemma with a cfg'd empty twin, and call the lemma"),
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
        check_snippet("no_cfg_on_proof_block", "", &files).unwrap()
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
                .contains("`#[cfg(not(feature=\"mut-x\"))]` on a `proof { }` block"),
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
    fn a_parameter_is_refused() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", ""),
        ];
        assert!(check_snippet("no_cfg_on_proof_block", "x = 1", &files).is_err());
    }

    #[test]
    fn cfg_on_an_item_or_a_let_passes() {
        let d = check(
            "verus! {\n#[cfg(not(feature = \"mut-x\"))]\nproof fn lemma_x() {}\n\
             #[cfg(feature = \"mut-x\")]\nproof fn lemma_x() {}\n\
             fn f(x: u64) {\n    #[cfg(feature = \"mut-y\")]\n    let y = x;\n    proof { lemma_x(); }\n    \
             #[verifier::spinoff_prover]\n    proof { lemma_x(); }\n}\n}\n",
        );
        assert!(d.is_empty(), "{d:#?}");
    }
}
