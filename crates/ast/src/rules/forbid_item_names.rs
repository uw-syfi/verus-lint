//! `forbid_item_names`: functions and `broadcast use` items whose names match a configured glob.
//!
//! A codebase that adopts a naming convention for a costly construct (an unfold lemma made
//! `broadcast`, a group of such lemmas used for a whole module) can refuse new ones by name while
//! the existing ones are worked down.
//!
//! * `fns`: function patterns. `name` is a glob over the function's name (`lemma_*_def`);
//!   `broadcast = true` matches only `broadcast` functions (`broadcast proof fn`).
//! * `broadcast_uses`: `broadcast use` patterns. `path` is a glob over the last segment of each
//!   path the item names (`group_*_defs`); `module_scope = true` matches only items outside a
//!   function body (a proof's own `broadcast use` passes).
//! * `reason`: why, appended to each message; `help`: what to do instead.
//!
//! Each message starts with a stable key, `<file>::<fn>` (`<file>::<Type>::<fn>` inside an `impl`)
//! or `<file>::broadcast use <path>`, then `: `, so a diff-scoped run can match findings per item.
//!
//! ```toml
//! [ast.rules.def-broadcasts]
//! kind = "forbid_item_names"
//! fns = [{ name = "lemma_*_def", broadcast = true }]
//! broadcast_uses = [{ path = "group_*_defs", module_scope = true }]
//! reason = "an unfold lemma made broadcast unfolds the definition in every proof of the module"
//! help = "call the lemma where the proof needs it"
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result, bail};
use globset::{Glob, GlobMatcher};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "forbid_item_names";
/// One-line summary.
pub const SUMMARY: &str = "functions and broadcast uses whose names match a configured glob";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FnPat {
    name: String,
    #[serde(default)]
    broadcast: bool,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UsePat {
    path: String,
    #[serde(default)]
    module_scope: bool,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    fns: Vec<FnPat>,
    #[serde(default)]
    broadcast_uses: Vec<UsePat>,
    reason: Option<String>,
    help: Option<String>,
}

struct Rule {
    fns: Vec<(FnPat, GlobMatcher)>,
    uses: Vec<(UsePat, GlobMatcher)>,
    reason: String,
    help: Option<String>,
}

fn matcher(glob: &str) -> Result<GlobMatcher> {
    Ok(Glob::new(glob)
        .with_context(|| format!("rule `{ID}`: bad glob `{glob}`"))?
        .compile_matcher())
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, no pattern, or a bad glob.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.fns.is_empty() && p.broadcast_uses.is_empty() {
        bail!("rule `{ID}`: neither `fns` nor `broadcast_uses` names a pattern");
    }
    let fns = p
        .fns
        .into_iter()
        .map(|f| {
            let m = matcher(&f.name)?;
            Ok((f, m))
        })
        .collect::<Result<_>>()?;
    let uses = p
        .broadcast_uses
        .into_iter()
        .map(|u| {
            let m = matcher(&u.path)?;
            Ok((u, m))
        })
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule {
        fns,
        uses,
        reason: p
            .reason
            .unwrap_or_else(|| "has a name this codebase refuses".to_string()),
        help: p.help,
    }))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for func in &f.fns {
            let hit = self
                .fns
                .iter()
                .find(|(p, m)| m.is_match(&func.name) && (!p.broadcast || func.broadcast));
            let Some((p, _)) = hit else { continue };
            let name = func
                .impl_self
                .as_ref()
                .map_or_else(|| func.name.clone(), |t| format!("{t}::{}", func.name));
            let what = if p.broadcast {
                format!("`broadcast` fn `{}`", func.name)
            } else {
                format!("fn `{}`", func.name)
            };
            let mut d = Diagnostic::at(
                &f.path,
                func.line,
                func.col,
                format!("{}::{name}: {what} {}", f.path, self.reason),
            );
            if let Some(h) = &self.help {
                d = d.help(h.clone());
            }
            out.push(d);
        }
        for u in &f.broadcast_use_items {
            for path in &u.paths {
                let last = path.rsplit("::").next().unwrap_or(path);
                let hit = self
                    .uses
                    .iter()
                    .any(|(p, m)| m.is_match(last) && (!p.module_scope || !u.in_fn));
                if !hit {
                    continue;
                }
                let scope = if u.in_fn { "" } else { "module-scope " };
                let mut d = Diagnostic::at(
                    &f.path,
                    u.line,
                    u.col,
                    format!(
                        "{}::broadcast use {path}: {scope}`broadcast use {path}` {}",
                        f.path, self.reason
                    ),
                );
                if let Some(h) = &self.help {
                    d = d.help(h.clone());
                }
                out.push(d);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const INST: &str = "fns = [{ name = \"lemma_*_def\", broadcast = true }]\n\
                        broadcast_uses = [{ path = \"group_*_defs\", module_scope = true }]\n\
                        reason = \"is refused\"";

    #[test]
    fn broadcast_def_lemmas_by_name() {
        let src = "verus! {\n\
                   pub broadcast proof fn lemma_wf_def(x: int) ensures f(x) {}\n\
                   pub proof fn lemma_inv_def(x: int) ensures f(x) {}\n\
                   pub broadcast proof fn lemma_wf_mono(x: int) ensures f(x) {}\n\
                   }\n";
        let d = check_snippet("forbid_item_names", INST, &[("a/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .starts_with("a/src/lib.rs::lemma_wf_def: `broadcast` fn `lemma_wf_def`"),
            "{d:#?}"
        );
    }

    #[test]
    fn module_scope_group_uses_only() {
        let src = "verus! {\n\
                   broadcast use crate::state::group_store_defs;\n\
                   broadcast use group_align_laws;\n\
                   proof fn p() { broadcast use group_store_defs; }\n\
                   }\n";
        let d = check_snippet("forbid_item_names", INST, &[("a/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.starts_with(
                "a/src/lib.rs::broadcast use crate::state::group_store_defs: module-scope"
            ),
            "{d:#?}"
        );
    }

    #[test]
    fn no_pattern_is_refused() {
        assert!(
            check_snippet(
                "forbid_item_names",
                "reason = \"x\"",
                &[("a/src/lib.rs", "")]
            )
            .is_err()
        );
    }
}
