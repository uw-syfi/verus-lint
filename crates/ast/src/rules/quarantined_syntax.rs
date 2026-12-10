//! `quarantined_syntax`: confine constructs to the layers allowed to use them. The instance's
//! `exclude` is the allowlist.
//!
//! * `patterns`: token patterns anywhere in code (`choose|`, `nonlinear_arith`, `integer_ring`).
//! * `spec_signature_types`: types that may not appear in a `spec fn` signature (`Seq<u8>`:
//!   raw bytes stay at the byte boundary).
//!
//! ```toml
//! [ast.rules.bytes]
//! kind = "quarantined_syntax"
//! spec_signature_types = ["Seq<u8>"]
//! exclude = ["spec/**", "lib/plan/reader/**"]
//! reason = "outside the byte-boundary crates"
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnMode, ParsedFile};
use crate::pattern::Pattern;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "quarantined_syntax";
/// One-line summary.
pub const SUMMARY: &str =
    "confine configured constructs and spec-signature types to allowlisted layers";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    patterns: Vec<String>,
    #[serde(default)]
    spec_signature_types: Vec<String>,
    reason: Option<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    pats: Vec<Pattern>,
    types: Vec<String>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or nothing to quarantine.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.patterns.is_empty() && p.spec_signature_types.is_empty() {
        bail!("rule `{ID}`: set `patterns` or `spec_signature_types`");
    }
    let pats = p
        .patterns
        .iter()
        .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty pattern")))
        .collect::<Result<_>>()?;
    let types = p
        .spec_signature_types
        .iter()
        .map(|t| t.split_whitespace().collect())
        .collect();
    Ok(Box::new(Rule { p, pats, types }))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let reason = self
            .p
            .reason
            .as_deref()
            .unwrap_or("outside the layers allowed to use it");
        let help = self.p.help.as_deref().unwrap_or(
            "keep this construct in the allowlisted layers; express the code without it here",
        );
        for pat in &self.pats {
            for i in pat.find_all(&f.tokens) {
                let t = &f.tokens[i];
                out.push(
                    Diagnostic::at(&f.path, t.line, t.col, format!("`{}` {reason}", pat.text))
                        .help(help),
                );
            }
        }
        for func in f.fns.iter().filter(|x| x.mode == FnMode::Spec) {
            for (ty, shown) in self.types.iter().zip(&self.p.spec_signature_types) {
                if contains_type(&func.signature, ty) {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            func.line,
                            func.col,
                            format!(
                                "`{shown}` in the signature of `spec fn {}` {reason}",
                                func.name
                            ),
                        )
                        .help(help),
                    );
                }
            }
        }
    }
}

/// `sig` contains the type `ty` as whole tokens (`Seq<u8>` is not in `MySeq<u8>`).
fn contains_type(sig: &str, ty: &str) -> bool {
    sig.match_indices(ty).any(|(i, _)| {
        let before = sig[..i].chars().next_back();
        let after = sig[i + ty.len()..].chars().next();
        !before.is_some_and(|c| c.is_alphanumeric() || c == '_')
            && !after.is_some_and(|c| c.is_alphanumeric() || c == '_')
    })
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn choose_and_nlarith() {
        let src = "// choose| in a comment\nverus! { spec fn f() -> int { choose|x: int| x > 0 }\n\
                   proof fn g(a: int) by (nonlinear_arith) {} }\nconst S: &str = \"choose|integer_ring\";\n";
        let d = check_snippet(
            "quarantined_syntax",
            "patterns = [\"choose|\", \"nonlinear_arith\", \"integer_ring\"]",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn seq_u8_in_spec_signatures_only() {
        let src = "verus! {\nspec fn a(b: Seq<u8>) -> bool { true }\nspec fn r() -> Seq<u8> { seq![] }\n\
                   spec fn ok(b: Seq<u64>, c: MySeq<u8>) -> bool { true }\nfn exec_ok(b: Seq<u8>) {}\n}\n";
        let d = check_snippet(
            "quarantined_syntax",
            "spec_signature_types = [\"Seq<u8>\"]",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn exclude_is_the_allowlist() {
        let src = "verus! { spec fn f() -> int { choose|x: int| x > 0 } }";
        let d = check_snippet(
            "quarantined_syntax",
            "patterns = [\"choose|\"]\nexclude = [\"spec/**\"]",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
