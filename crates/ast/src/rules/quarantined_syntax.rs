//! `quarantined_syntax`: confine constructs to the layers allowed to use them. The instance's
//! `exclude` is the allowlist.
//!
//! * `patterns`: token patterns anywhere in code (`choose|`, `nonlinear_arith`, `integer_ring`).
//! * `spec_signature_types`: types that may not appear in a `spec fn` signature (`Seq<u8>`:
//!   raw bytes stay at the byte boundary).
//! * `allow`: per-item exceptions, `[{ file = "a/src/x.rs", item = "f" }]`: a `patterns` finding
//!   inside the function `item` of `file` (the innermost function whose lines hold it; a method is
//!   `Type::name` or its bare name) is kept out. An entry that keeps out no finding of its file is
//!   itself a finding, so the list only shrinks as the sites go.
//!
//! ```toml
//! [ast.rules.bytes]
//! kind = "quarantined_syntax"
//! spec_signature_types = ["Seq<u8>"]
//! exclude = ["spec/**", "lib/plan/reader/**"]
//! reason = "outside the byte-boundary crates"
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnInfo, FnMode, ParsedFile};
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
struct Allow {
    file: String,
    item: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    patterns: Vec<String>,
    #[serde(default)]
    allow: Vec<Allow>,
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
        let allows: Vec<&Allow> = self.p.allow.iter().filter(|a| a.file == f.path).collect();
        let mut used = vec![false; allows.len()];
        for pat in &self.pats {
            for i in pat.find_all(&f.tokens) {
                let t = &f.tokens[i];
                if let Some(func) = enclosing_fn(f, t.line) {
                    let qualified = func
                        .impl_self
                        .as_ref()
                        .map(|s| format!("{s}::{}", func.name));
                    if let Some(k) = allows.iter().position(|a| {
                        a.item == func.name || qualified.as_deref() == Some(a.item.as_str())
                    }) {
                        used[k] = true;
                        continue;
                    }
                }
                out.push(
                    Diagnostic::at(&f.path, t.line, t.col, format!("`{}` {reason}", pat.text))
                        .help(help),
                );
            }
        }
        for (a, _) in allows.iter().zip(&used).filter(|(_, u)| !**u) {
            out.push(
                Diagnostic::at(
                    &f.path,
                    1,
                    1,
                    format!("allow entry `{}` keeps out no finding", a.item),
                )
                .help("remove the entry: the item has no quarantined construct left (or is gone)"),
            );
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

/// The innermost function of `f` whose lines hold `line`.
fn enclosing_fn(f: &ParsedFile, line: u32) -> Option<&FnInfo> {
    f.fns
        .iter()
        .filter(|x| x.line <= line && line <= x.end_line)
        .min_by_key(|x| x.end_line - x.line)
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
    fn allow_keeps_out_one_item_and_reports_an_unused_entry() {
        let src = "verus! {\nfn named(x: u8)\n    requires x > 0,\n{\n}\n\nfn other(x: u8)\n    requires x > 0,\n{\n}\n\n\
                   impl S {\nfn m(x: u8)\n    requires x > 0,\n{\n}\n}\n}\n";
        let cfg = "patterns = [\"requires\"]\nallow = [{ file = \"lib/a/src/lib.rs\", item = \"named\" }, \
                   { file = \"lib/a/src/lib.rs\", item = \"S::m\" }, { file = \"lib/a/src/lib.rs\", item = \"gone\" }, \
                   { file = \"lib/b/src/lib.rs\", item = \"other\" }]";
        let d = check_snippet("quarantined_syntax", cfg, &[("lib/a/src/lib.rs", src)]).unwrap();
        let msgs: Vec<&str> = d.iter().map(|x| x.message.as_str()).collect();
        // `other` is allowed only in lib/b, so its site in lib/a stays; `gone` keeps out nothing.
        assert_eq!(msgs.len(), 2, "{d:#?}");
        assert!(msgs.iter().any(|m| m.contains("`requires`")), "{d:#?}");
        assert!(
            msgs.iter()
                .any(|m| m.contains("allow entry `gone` keeps out no finding")),
            "{d:#?}"
        );
        assert!(
            d.iter().any(|x| x.line == 8),
            "the `other` site stays: {d:#?}"
        );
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
