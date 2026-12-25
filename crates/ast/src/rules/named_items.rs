//! `named_items`: every open-obligation function is named by exactly one registry entry.
//!
//! An uninterpreted spec function, or a spec function a codebase uses as a named premise, is an
//! open obligation: the verifier knows nothing about it, so a proof resting on it holds only if
//! someone discharges it. This rule keeps each one visible: it must be named by exactly one entry
//! of a registry, so it has an owner and a date, and a deleted function must leave its entry.
//!
//! * The functions: `uninterp = true` (default) takes every `spec fn` (and `spec const`) that is only a name, `uninterp` or with
//!   `external_body` ([`crate::unseen`]); `names` (globs,
//!   default none) adds every `spec fn` whose name matches (`premise_*`). Only the instance's files
//!   outside test code, and with `verified_only = true` (default) only crates whose manifest sets
//!   `[package.metadata.verus] verify = true`.
//! * `registry`: `{ dir, kind }`. `kind = "toml"`: each `.toml` file under `dir` is one entry and
//!   names the functions in its `names = [..]` array; an entry name that matches no function is
//!   a finding (the function was deleted, so its entry goes). `kind = "md"` with `columns`: each
//!   `.md` file under `dir` (a directory ledger, one row per file) names the functions written
//!   backticked in the first of those columns its table has (`Items`, `Function`), a span
//!   `a::b::f` naming `f`.
//! * `baseline`: `[{ name, owner }]`, functions not yet named, each with the owner who writes its
//!   entry. A baseline name that is named by an entry, or that matches no function, is itself a
//!   finding, so the list only shrinks.
//!
//! Findings: a function named by no entry (and not in the baseline), a function named by two or
//! more entries, a stale entry name (toml) and a stale baseline name.
//!
//! ```toml
//! [ast.rules.burndown-names]
//! kind = "named_items"
//! exclude = ["tcb/**"]
//! names = ["premise_*"]
//! registry = { dir = "release/burndown.d", kind = "toml" }
//! baseline = [{ name = "slot_holds", owner = "session-lead" }]
//! ```

use crate::diag::Diagnostic;
use crate::ledger::backticked;
use crate::names::{NameKind, NameParam};
use crate::parse::FnMode;
use crate::registry::{AstRule, Scope, params};
use crate::unseen;
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result, bail};
use globset::{Glob, GlobMatcher};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "named_items";
/// One-line summary.
pub const SUMMARY: &str =
    "every uninterpreted or named-premise function is named by exactly one registry entry";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("names", NameKind::Fn)];

const fn yes() -> bool {
    true
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    dir: String,
    kind: String,
    #[serde(default)]
    columns: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Base {
    name: String,
    owner: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "yes")]
    uninterp: bool,
    #[serde(default)]
    names: Vec<String>,
    #[serde(default = "yes")]
    verified_only: bool,
    registry: Registry,
    #[serde(default)]
    baseline: Vec<Base>,
}

struct Rule {
    p: Params,
    globs: Vec<GlobMatcher>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an unknown registry kind, an md registry without its column,
/// or a bad glob.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    match p.registry.kind.as_str() {
        "toml" => {}
        "md" if !p.registry.columns.is_empty() => {}
        "md" => bail!("rule `{ID}`: an md registry needs its `columns`"),
        k => bail!("rule `{ID}`: registry kind `{k}` is not `toml` or `md`"),
    }
    if !p.uninterp && p.names.is_empty() {
        bail!("rule `{ID}`: set `uninterp = true` or `names`");
    }
    let globs = p
        .names
        .iter()
        .map(|g| {
            Ok(Glob::new(g)
                .with_context(|| format!("rule `{ID}`: bad glob `{g}`"))?
                .compile_matcher())
        })
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, globs }))
}

/// One function site: file, line, column.
type Site = (String, u32, u32);

impl Rule {
    /// The functions in scope, by name (first site).
    fn items(&self, ctx: &WorkspaceCtx<'_>) -> BTreeMap<String, Site> {
        let mut out = BTreeMap::new();
        for f in ctx.files() {
            if self.p.verified_only
                && !f
                    .crate_index
                    .and_then(|i| ctx.ws.crates.get(i))
                    .is_some_and(|c| c.verified)
            {
                continue;
            }
            if self.p.uninterp {
                for site in unseen::sites(f) {
                    let t = &f.tokens[site.name];
                    if !f.is_test_line(t.line) {
                        out.entry(t.text.to_string())
                            .or_insert_with(|| (f.path.clone(), t.line, t.col));
                    }
                }
            }
            for func in &f.fns {
                if !f.is_test_line(func.line)
                    && func.mode == FnMode::Spec
                    && self.globs.iter().any(|g| g.is_match(&func.name))
                {
                    out.entry(func.name.clone())
                        .or_insert_with(|| (f.path.clone(), func.line, func.col));
                }
            }
        }
        out
    }

    /// Each entry's path and the names it lists, with errors about unreadable entries.
    fn entries(&self, ctx: &WorkspaceCtx<'_>) -> (Vec<(String, Vec<String>)>, Vec<String>) {
        let dir = self.p.registry.dir.trim_end_matches('/');
        let mut out = Vec::new();
        let mut errs = Vec::new();
        if self.p.registry.kind == "md" {
            if let Some(ledger) = ctx.ledger(dir) {
                for f in &ledger.files {
                    let mut names = Vec::new();
                    for t in &f.tables {
                        let Some(i) = self.p.registry.columns.iter().find_map(|c| t.column(c))
                        else {
                            continue;
                        };
                        for (_, cells) in &t.rows {
                            for span in cells.get(i).map(|c| backticked(c)).unwrap_or_default() {
                                let last = span.rsplit("::").next().unwrap_or(&span);
                                let name: String = last
                                    .chars()
                                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                                    .collect();
                                if !name.is_empty() {
                                    names.push(name);
                                }
                            }
                        }
                    }
                    names.sort();
                    names.dedup();
                    out.push((f.path.clone(), names));
                }
            }
            return (out, errs);
        }
        for path in ctx.ws.list(dir, "toml") {
            let Some(text) = ctx.ws.read(&path) else {
                continue;
            };
            match text.parse::<toml::Table>() {
                Ok(t) => {
                    let names = t
                        .get("names")
                        .and_then(toml::Value::as_array)
                        .map(|a| {
                            a.iter()
                                .filter_map(|v| v.as_str().map(String::from))
                                .collect()
                        })
                        .unwrap_or_default();
                    out.push((path, names));
                }
                Err(e) => errs.push(format!("{path}: {e}")),
            }
        }
        (out, errs)
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let items = self.items(ctx);
        let (entries, errs) = self.entries(ctx);
        out.extend(errs.into_iter().map(Diagnostic::workspace));
        let dir = self.p.registry.dir.trim_end_matches('/');
        let mut named: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (path, names) in &entries {
            for n in names {
                named.entry(n.as_str()).or_default().push(path.as_str());
                if self.p.registry.kind == "toml" && !items.contains_key(n) {
                    out.push(Diagnostic::workspace(format!(
                        "{path} names `{n}`, which is no uninterpreted or named-premise function of a verified \
                         crate here: the function is gone, so remove the name (or the entry)"
                    )));
                }
            }
        }
        let base: BTreeSet<&str> = self.p.baseline.iter().map(|b| b.name.as_str()).collect();
        for (name, (file, line, col)) in &items {
            let by = named.get(name.as_str()).map_or(&[][..], Vec::as_slice);
            match by.len() {
                0 if base.contains(name.as_str()) => {}
                0 => out.push(
                    Diagnostic::at(
                        file,
                        *line,
                        *col,
                        format!("`{name}` is an open obligation named by no entry of {dir}"),
                    )
                    .help(format!(
                        "name it in exactly one entry of {dir} (its owner and date), or define it"
                    )),
                ),
                1 => {}
                _ => out.push(Diagnostic::at(
                    file,
                    *line,
                    *col,
                    format!(
                        "`{name}` is named by {} entries of {dir} ({}): name it in exactly one",
                        by.len(),
                        by.join(", ")
                    ),
                )),
            }
        }
        for b in &self.p.baseline {
            if !items.contains_key(&b.name) {
                out.push(Diagnostic::workspace(format!(
                    "baseline name `{}` (owner {}) matches no open-obligation function: remove it",
                    b.name, b.owner
                )));
            } else if named.contains_key(b.name.as_str()) {
                out.push(Diagnostic::workspace(format!(
                    "baseline name `{}` (owner {}) is now named by an entry of {dir}: remove it from the baseline",
                    b.name, b.owner
                )));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const SRC: &str = "verus! {\npub uninterp spec fn slot_holds(s: u32) -> bool;\npub uninterp spec fn cache_fact(s: u32) -> bool;\n\
                       pub open spec fn premise_logits(x: nat) -> bool { x > 0 }\npub open spec fn other(x: nat) -> bool { x > 0 }\n}\n";
    const CFG: &str = "names = [\"premise_*\"]\nregistry = { dir = \"release/burndown.d\", kind = \"toml\" }\nverified_only = false\n";

    fn run(cfg: &str, files: &[(&str, &str)]) -> Vec<String> {
        let mut all = vec![("lib/a/src/lib.rs", SRC)];
        all.extend_from_slice(files);
        check_snippet("named_items", cfg, &all)
            .unwrap()
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    #[test]
    fn an_external_body_spec_fn_needs_an_entry_as_an_uninterp_one_does() {
        let seen = "verus! {\n#[verifier::external_body]\npub closed spec fn shut(s: u32) -> bool { arbitrary() }\n\
                    #[verifier::external_body]\npub fn trusted() { }\n}\n";
        let row = |names: &str| {
            format!(
                "key = \"a\"\nnames = [\"slot_holds\", \"cache_fact\", \"premise_logits\"{names}]\n"
            )
        };
        let with = |names: &str| {
            run(
                CFG,
                &[
                    ("lib/a/src/b.rs", seen),
                    ("release/burndown.d/a.toml", &row(names)),
                ],
            )
        };
        assert_eq!(with(", \"shut\""), Vec::<String>::new());
        let d = with("");
        assert!(d.len() == 1 && d[0].contains("`shut`"), "{d:?}");
    }

    #[test]
    fn each_function_needs_exactly_one_entry() {
        let one = "key = \"a\"\nnames = [\"slot_holds\", \"cache_fact\"]\n";
        let two = "key = \"b\"\nnames = [\"premise_logits\"]\n";
        let d = run(
            CFG,
            &[
                ("release/burndown.d/a.toml", one),
                ("release/burndown.d/b.toml", two),
            ],
        );
        assert_eq!(d, Vec::<String>::new());
        // Unnamed.
        let d = run(CFG, &[("release/burndown.d/a.toml", one)]);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("`premise_logits` is an open obligation named by no entry"),
            "{d:#?}"
        );
        // Named twice.
        let dup = "key = \"c\"\nnames = [\"slot_holds\"]\n";
        let d = run(
            CFG,
            &[
                ("release/burndown.d/a.toml", one),
                ("release/burndown.d/b.toml", two),
                ("release/burndown.d/c.toml", dup),
            ],
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("`slot_holds` is named by 2 entries"),
            "{d:#?}"
        );
        // A deleted function's name left in an entry.
        let stale = "key = \"d\"\nnames = [\"gone_fn\"]\n";
        let d = run(
            CFG,
            &[
                ("release/burndown.d/a.toml", one),
                ("release/burndown.d/b.toml", two),
                ("release/burndown.d/d.toml", stale),
            ],
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("names `gone_fn`, which is no uninterpreted"),
            "{d:#?}"
        );
    }

    #[test]
    fn baseline_only_shrinks() {
        let one = "names = [\"slot_holds\", \"cache_fact\"]\n";
        let cfg = format!("{CFG}baseline = [{{ name = \"premise_logits\", owner = \"x\" }}]\n");
        assert_eq!(
            run(&cfg, &[("release/burndown.d/a.toml", one)]),
            Vec::<String>::new()
        );
        let named = "names = [\"premise_logits\"]\n";
        let d = run(
            &cfg,
            &[
                ("release/burndown.d/a.toml", one),
                ("release/burndown.d/b.toml", named),
            ],
        );
        assert!(
            d.iter()
                .any(|m| m.contains("baseline name `premise_logits` (owner x) is now named")),
            "{d:#?}"
        );
        let cfg2 = format!(
            "{CFG}baseline = [{{ name = \"premise_logits\", owner = \"x\" }}, {{ name = \"gone\", owner = \"y\" }}]\n"
        );
        let d = run(&cfg2, &[("release/burndown.d/a.toml", one)]);
        assert!(
            d.iter()
                .any(|m| m.contains("baseline name `gone` (owner y) matches no")),
            "{d:#?}"
        );
    }

    #[test]
    fn md_rows_name_items_by_column() {
        let cfg = "registry = { dir = \"tcb/TRUSTED.d\", kind = \"md\", columns = [\"Items\", \"Function\"] }\nverified_only = false\n";
        let row = "| Row | Items |\n| --- | --- |\n| `r` | `a::slot_holds` (uninterpreted), `cache_fact` |\n";
        assert_eq!(
            run(cfg, &[("tcb/TRUSTED.d/r.md", row)]),
            Vec::<String>::new()
        );
        let d = run(
            cfg,
            &[("tcb/TRUSTED.d/r.md", row), ("tcb/TRUSTED.d/s.md", row)],
        );
        assert_eq!(d.len(), 2, "{d:#?}");
        let d = run(cfg, &[]);
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn bad_configuration_is_refused() {
        assert!(
            check_snippet(
                "named_items",
                "registry = { dir = \"d\", kind = \"md\" }",
                &[]
            )
            .is_err()
        );
        assert!(
            check_snippet(
                "named_items",
                "registry = { dir = \"d\", kind = \"csv\" }",
                &[]
            )
            .is_err()
        );
        assert!(
            check_snippet(
                "named_items",
                "uninterp = false\nregistry = { dir = \"d\", kind = \"toml\" }",
                &[]
            )
            .is_err()
        );
    }
}
