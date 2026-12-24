//! `forbid_path_in_external_body_ensures`: a trusted function body (one the verifier does not
//! check, such as `#[verifier::external_body]`) must not promise a configured predicate in its
//! `ensures`.
//!
//! Otherwise the trusted code could assume a top-level claim instead of proving it.
//!
//! * `forbid`: identifiers or paths (`served_ok`, `claims::served_ok`) not allowed in the `ensures`.
//! * `attributes`: which function attributes mark trusted code (default `["verifier::external_body"]`).
//!
//! ```toml
//! [ast.rules.trusted-ensures]
//! kind = "forbid_path_in_external_body_ensures"
//! forbid = ["served_ok", "step_done"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::ParsedFile;
use crate::pattern::Pattern;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "forbid_path_in_external_body_ensures";
/// One-line summary.
pub const SUMMARY: &str = "trusted (external_body) functions may not ensure configured predicates";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("forbid", NameKind::Item)];

fn default_attrs() -> Vec<String> {
    vec!["verifier::external_body".into()]
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    forbid: Vec<String>,
    #[serde(default = "default_attrs")]
    attributes: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    pats: Vec<Pattern>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or an empty `forbid`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.forbid.is_empty() {
        bail!("rule `{ID}`: `forbid` is empty");
    }
    let pats = p
        .forbid
        .iter()
        .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty path")))
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, pats }))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let help = self.p.help.as_deref().unwrap_or(
            "a trusted function states only what its unchecked body does; prove the claim in verified code from that",
        );
        for func in &f.fns {
            let Some(attr) = func.attrs.iter().find(|a| self.p.attributes.contains(a)) else {
                continue;
            };
            for pat in &self.pats {
                for i in pat.find_all(&func.ensures, ctx.ws.aliases(f)) {
                    let t = &func.ensures[i];
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!("`#[{attr}]` fn `{}` ensures `{}`", func.name, pat.text),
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
    fn external_body_may_not_ensure_the_claim() {
        let src = "verus! {\n\
                   #[verifier::external_body]\nfn bad(x: u64) -> (r: bool)\n    ensures r ==> claims::served_ok(x),\n{ true }\n\
                   #[verifier(external_body)]\nfn bad2() ensures step_done() {}\n\
                   #[verifier::external_body]\nfn ok(x: u64) -> (r: u64) ensures r == x { x }\n\
                   fn verified(x: u64) -> (r: bool) ensures r ==> served_ok(x) { true }\n}\n";
        let d = check_snippet(
            "forbid_path_in_external_body_ensures",
            "forbid = [\"served_ok\", \"step_done\"]",
            &[("tcb/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
        assert_eq!(d[0].line, 4);
        assert!(d[1].message.contains("step_done"), "{d:#?}");
    }
}
