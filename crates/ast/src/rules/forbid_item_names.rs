//! `forbid_item_names`: functions, fields and `broadcast use` items whose names match a configured glob.
//!
//! A codebase that adopts a naming convention for a costly construct (an unfold lemma made
//! `broadcast`, a group of such lemmas used for a whole module) can refuse new ones by name while
//! the existing ones are worked down.
//!
//! * `fns`: function patterns. `name` is a glob over the function's name (`lemma_*_def`);
//!   `broadcast = true` matches only `broadcast` functions (`broadcast proof fn`); `modes` (`["exec"]`) only functions
//!   of the listed modes, for an ending that is a leftover on running code and notation in a specification;
//!   `trait_impls = false` passes a function of an `impl Trait for ..`, whose name the trait gives (default true).
//! * `fields`: named fields of a struct or of an enum's variant. `name` is a glob over the field's name, `of` one over
//!   its owner (`Run`, `Kind::Copy`), so a word that is wrong in one type stays free in every other.
//! * Each `fns` and `fields` entry may have its own `help`, such as the name to use.
//! * `broadcast_uses`: `broadcast use` patterns. `path` is a glob over the last segment of each
//!   path the item names (`group_*_defs`); `module_scope = true` matches only items outside a
//!   function body (a proof's own `broadcast use` passes).
//! * `reason`: why, appended to each message; `help`: what to do instead.
//!
//! Each message starts with a stable key, `<file>::<fn>` (`<file>::<Type>::<fn>` inside an `impl`)
//! or `<file>::<Type>.<field>` or `<file>::broadcast use <path>`, then `: `, so a diff-scoped run can match findings per item.
//!
//! ```toml
//! [ast.rules.def-broadcasts]
//! kind = "forbid_item_names"
//! fns = [{ name = "lemma_*_def", broadcast = true }]
//! broadcast_uses = [{ path = "group_*_defs", module_scope = true }]
//! reason = "an unfold lemma made broadcast unfolds the definition in every proof of the module"
//! help = "call the lemma where the proof needs it"
//!
//! [ast.rules.old-names]
//! kind = "forbid_item_names"
//! fns = [{ name = "*_x", modes = ["exec"], trait_impls = false }]
//! fields = [{ of = "Run", name = "steps", help = "a run lists `invocations`" }]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, SiteKind};
use crate::registry::{AstRule, params};
use crate::rules::modes::Modes;
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result, bail};
use globset::{Glob, GlobMatcher};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "forbid_item_names";
/// One-line summary.
pub const SUMMARY: &str =
    "functions, fields and broadcast uses whose names match a configured glob";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FnPat {
    name: String,
    #[serde(default)]
    broadcast: bool,
    #[serde(default)]
    modes: Modes,
    #[serde(default = "yes")]
    trait_impls: bool,
    help: Option<String>,
}

const fn yes() -> bool {
    true
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FieldPat {
    of: String,
    name: String,
    help: Option<String>,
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
    fields: Vec<FieldPat>,
    #[serde(default)]
    broadcast_uses: Vec<UsePat>,
    reason: Option<String>,
    help: Option<String>,
}

struct Rule {
    fns: Vec<(FnPat, GlobMatcher)>,
    fields: Vec<(FieldPat, GlobMatcher, GlobMatcher)>,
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
    if p.fns.is_empty() && p.fields.is_empty() && p.broadcast_uses.is_empty() {
        bail!("rule `{ID}`: none of `fns`, `fields` and `broadcast_uses` names a pattern");
    }
    let fns = p
        .fns
        .into_iter()
        .map(|f| {
            let m = matcher(&f.name)?;
            Ok((f, m))
        })
        .collect::<Result<_>>()?;
    let fields = p
        .fields
        .into_iter()
        .map(|f| {
            let (of, name) = (matcher(&f.of)?, matcher(&f.name)?);
            Ok((f, of, name))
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
        fields,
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
            let hit = self.fns.iter().find(|(p, m)| {
                m.is_match(&func.name)
                    && (!p.broadcast || func.broadcast)
                    && p.modes.has(func.mode)
                    && (p.trait_impls || func.impl_trait.is_none())
            });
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
            if let Some(h) = p.help.as_ref().or(self.help.as_ref()) {
                d = d.help(h.clone());
            }
            out.push(d);
        }
        for site in f.type_sites.iter().filter(|s| s.kind == SiteKind::Field) {
            let Some(name) = &site.name else { continue };
            let hit = self
                .fields
                .iter()
                .find(|(_, of, m)| of.is_match(&site.owner) && m.is_match(name));
            let Some((p, ..)) = hit else { continue };
            let mut d = Diagnostic::at(
                &f.path,
                site.line,
                site.col,
                format!(
                    "{}::{}.{name}: field `{name}` of `{}` {}",
                    f.path, site.owner, site.owner, self.reason
                ),
            );
            if let Some(h) = p.help.as_ref().or(self.help.as_ref()) {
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
    fn an_ending_is_judged_by_mode_and_where_the_name_is_given() {
        let inst = "fns = [{ name = \"*_x\", modes = [\"exec\"], trait_impls = false, help = \"say what it does\" }]\nhelp = \"other\"";
        let src = "fn plain_x() {}\n\
                   verus! {\n\
                   fn canon_x() {}\n\
                   spec fn n_x(x: int) -> int { x }\n\
                   proof fn lemma_by_x() {}\n\
                   trait Side { fn left_x(&self); }\n\
                   impl Side for u8 { fn left_x(&self) {} }\n\
                   impl Own { fn right_x(&self) {} }\n\
                   fn max() {}\n\
                   }\n";
        let d = check_snippet("forbid_item_names", inst, &[("a/src/lib.rs", src)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 3, 6, 8], "{d:#?}");
        assert_eq!(d[0].help.as_deref(), Some("say what it does"));
        assert!(
            d[3].message.starts_with("a/src/lib.rs::Own::right_x: "),
            "{d:#?}"
        );
        let all = "fns = [{ name = \"*_x\" }]";
        let d = check_snippet("forbid_item_names", all, &[("a/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 7, "every mode and impl by default: {d:#?}");
    }

    #[test]
    fn a_field_is_judged_with_its_owner() {
        let inst = "fields = [{ of = \"Run\", name = \"steps\", help = \"`invocations`\" }, { of = \"Part::*\", name = \"at\" }]";
        let src = "verus! {\n\
                   pub struct Run { pub steps: u64 }\n\
                   pub struct Limits { pub steps: u64, pub at: u64 }\n\
                   pub enum Part { Copy { at: u64 }, Launch(u64) }\n\
                   }\n\
                   mod other { struct Run { at: u8, steps: u8 } }\n\
                   fn f(steps: u64) { let at = steps; }\n";
        let d = check_snippet("forbid_item_names", inst, &[("a/src/lib.rs", src)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [2, 4, 6], "{d:#?}");
        assert!(
            d[0].message.starts_with("a/src/lib.rs::Run.steps: "),
            "{d:#?}"
        );
        assert_eq!(d[0].help.as_deref(), Some("`invocations`"));
        assert!(
            d[1].message.starts_with("a/src/lib.rs::Part::Copy.at: "),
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
