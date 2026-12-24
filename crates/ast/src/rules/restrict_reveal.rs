//! `restrict_reveal`: each configured symbol may be `reveal`ed (or `reveal_with_fuel`ed) only in
//! the files its globs name.
//!
//! Use it to keep an expensive definition opaque everywhere except the module that owns its proofs.
//!
//! * `symbols`: symbol (last path segment, or a `::` path suffix) to the workspace-relative globs
//!   of the files allowed to reveal it.
//!
//! ```toml
//! [ast.rules.reveal-decode]
//! kind = "restrict_reveal"
//! symbols = { decode = ["lib/layout/**"] }
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::ParsedFile;
use crate::registry::{AstRule, params};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Result, bail};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::BTreeMap;

/// Rule id.
pub const ID: &str = "restrict_reveal";
/// One-line summary.
pub const SUMMARY: &str = "configured symbols are revealed only in their allowed files";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("symbols{}", NameKind::Item)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    symbols: BTreeMap<String, Vec<String>>,
    help: Option<String>,
}

struct Rule {
    help: Option<String>,
    symbols: Vec<(String, Vec<String>, GlobSet)>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, no symbol, or a bad glob.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.symbols.is_empty() {
        bail!("rule `{ID}`: `symbols` is empty");
    }
    let symbols = p
        .symbols
        .into_iter()
        .map(|(s, g)| {
            let set = globset(&g)?;
            Ok((s, g, set))
        })
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule {
        help: p.help,
        symbols,
    }))
}

fn names(path: &str, sym: &str) -> bool {
    path == sym || path.ends_with(&format!("::{sym}"))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for r in f.reveal_targets.iter().filter(|r| !r.hide) {
            for (sym, globs, set) in &self.symbols {
                if names(&r.path, sym) && !set.is_match(&f.path) {
                    let help = self.help.clone().unwrap_or_else(|| {
                        format!(
                            "call a lemma proved where `{sym}` may be revealed ({})",
                            globs.join(", ")
                        )
                    });
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            r.line,
                            r.col,
                            format!(
                                "`reveal({})` outside the files allowed to reveal `{sym}`",
                                r.path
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
    fn reveal_only_at_home() {
        let src = "verus! { proof fn p() { reveal(decode); reveal(fmt::decode); reveal_with_fuel(decode, 2); hide(decode); reveal(decoder); } }";
        let inst = "symbols = { decode = [\"lib/layout/**\"] }";
        let d = check_snippet("restrict_reveal", inst, &[("lib/user/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 3, "{d:#?}");
        let d = check_snippet("restrict_reveal", inst, &[("lib/layout/src/lib.rs", src)]).unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
