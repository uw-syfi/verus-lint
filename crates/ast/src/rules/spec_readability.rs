//! `spec_readability`: specification files read as definitions.
//!
//! Proofs live in proof files (`lemmas.rs`, `proofs.rs`; a bodiless trait `proof fn`, a law
//! implementors must prove, is part of the definition and stays); a definition file carries no solver tuning (`rlimit`), no
//! `reveal`/`hide` and no `broadcast use` (`#[trigger]` stays allowed); a `spec fn` stays short.
//!
//! ```toml
//! [ast.rules.spec-readability]
//! kind = "spec_readability"
//! include = ["spec/**"]
//! proof_files = ["lemmas.rs", "proofs.rs"]            # file names (or directory names without .rs)
//! forbid_in_definitions = ["rlimit", "reveal", "broadcast_use"]
//! max_spec_fn_lines = 50                              # 0: no cap
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnMode, ParsedFile};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "spec_readability";
/// One-line summary.
pub const SUMMARY: &str = "proofs only in proof files; no rlimit/reveal/broadcast use in definition files; short spec fns";

fn default_proof_files() -> Vec<String> {
    vec!["lemmas.rs".into(), "proofs.rs".into()]
}
fn default_forbid() -> Vec<String> {
    vec!["rlimit".into(), "reveal".into(), "broadcast_use".into()]
}
const fn default_max() -> u32 {
    50
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_proof_files")]
    proof_files: Vec<String>,
    #[serde(default = "default_forbid")]
    forbid_in_definitions: Vec<String>,
    #[serde(default = "default_max")]
    /// 0: no cap.
    max_spec_fn_lines: u32,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if let Some(bad) = p
        .forbid_in_definitions
        .iter()
        .find(|k| !["rlimit", "reveal", "broadcast_use"].contains(&k.as_str()))
    {
        bail!(
            "rule `{ID}`: forbid_in_definitions: unknown construct `{bad}` (rlimit, reveal, broadcast_use)"
        );
    }
    Ok(Box::new(Rule(p)))
}

impl Rule {
    fn is_proof_file(&self, f: &ParsedFile) -> bool {
        self.0.proof_files.iter().any(|p| {
            f.file_name() == p
                || f.path
                    .split('/')
                    .rev()
                    .skip(1)
                    .any(|d| Some(d) == p.strip_suffix(".rs"))
        })
    }
    fn forbids(&self, k: &str) -> bool {
        self.0.forbid_in_definitions.iter().any(|x| x == k)
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let proof_file = self.is_proof_file(f);
        let files = self.0.proof_files.join(", ");
        for func in &f.fns {
            if func.mode == FnMode::Proof && func.has_body && !proof_file {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        func.line,
                        func.col,
                        format!("`proof fn {}` in a definition file", func.name),
                    )
                    .help(format!(
                        "move proofs to a proof file ({files}) so definitions read on their own"
                    )),
                );
            }
            let max = self.0.max_spec_fn_lines;
            if func.mode == FnMode::Spec && max > 0 {
                let n = func.end_line.saturating_sub(func.line) + 1;
                if n > max {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            func.line,
                            func.col,
                            format!("`spec fn {}` is {n} lines (cap {max})", func.name),
                        )
                        .help("split it into named spec fns a reader can check one at a time"),
                    );
                }
            }
        }
        if proof_file {
            return;
        }
        if self.forbids("rlimit") {
            for a in f.attrs.iter().filter(|a| {
                a.path.split("::").any(|s| s == "rlimit")
                    || a.arg_idents.iter().any(|i| i == "rlimit")
            }) {
                out.push(
                    Diagnostic::at(&f.path, a.line, a.col, "`rlimit` in a definition file")
                        .help("a definition needs no solver budget; move the proof that needs it to a proof file"),
                );
            }
        }
        if self.forbids("reveal") {
            for &(l, c) in &f.reveals {
                out.push(
                    Diagnostic::at(&f.path, l, c, "`reveal`/`hide` in a definition file")
                        .help(format!("reveal inside proofs, in a proof file ({files})")),
                );
            }
        }
        if self.forbids("broadcast_use") {
            for &(l, c) in &f.broadcast_uses {
                out.push(
                    Diagnostic::at(&f.path, l, c, "`broadcast use` in a definition file")
                        .help(format!("import broadcast lemmas where proofs need them, in a proof file ({files})")),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn proof_fn_only_in_proof_files() {
        let def = "verus! { spec fn s() -> int { 1 } proof fn p() {} }";
        let lem = "verus! { proof fn q() {} }";
        let d = check_snippet(
            "spec_readability",
            "",
            &[("spec/a/src/lib.rs", def), ("spec/a/src/lemmas.rs", lem)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("proof fn p"));
    }

    #[test]
    fn bodiless_trait_laws_stay() {
        let def = "verus! { pub trait Rule { spec fn allows(&self) -> bool; proof fn law(&self) ensures self.allows(); } }";
        let d = check_snippet("spec_readability", "", &[("spec/a/src/lib.rs", def)]).unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn tuning_forbidden_in_definitions_trigger_allowed() {
        let src = "verus! {\nbroadcast use group_x;\n#[verifier::rlimit(20)]\nproof fn p() { reveal(f); }\n\
                   spec fn t(s: Seq<int>) -> bool { forall|i: int| #[trigger] s[i] > 0 }\n}\n";
        let d = check_snippet(
            "spec_readability",
            "proof_files = []",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        let msgs: Vec<_> = d.iter().map(|d| d.message.as_str()).collect();
        assert!(msgs.iter().any(|m| m.contains("rlimit")), "{msgs:?}");
        assert!(msgs.iter().any(|m| m.contains("reveal")), "{msgs:?}");
        assert!(msgs.iter().any(|m| m.contains("broadcast use")), "{msgs:?}");
        assert!(!msgs.iter().any(|m| m.contains("trigger")), "{msgs:?}");
        let lem = check_snippet("spec_readability", "", &[("spec/a/src/lemmas.rs", src)]).unwrap();
        assert!(lem.is_empty(), "{lem:#?}");
    }

    #[test]
    fn long_spec_fn() {
        let body = "    1 +\n".repeat(60);
        let src = format!("verus! {{\nspec fn long() -> int {{\n{body}    0\n}}\n}}\n");
        let d = check_snippet(
            "spec_readability",
            "max_spec_fn_lines = 50",
            &[("spec/a/src/lib.rs", &src)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("63 lines"), "{d:#?}");
    }
}
