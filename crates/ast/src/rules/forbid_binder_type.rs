//! `forbid_binder_type`: quantifiers may not range over configured types.
//!
//! A premise that quantifies over every value of a type a proof cannot pin down (every store,
//! every mesh) is easily unsatisfiable: one degenerate value refutes it, and a theorem resting on
//! it then holds vacuously. This rule refuses such binders in `forall|..|`, `exists|..|` and
//! `choose|..|`:
//!
//! * `types`: a binder whose written type names one of these identifiers anywhere
//!   (`LoggedStore<PagedKv>` names both) is a finding.
//! * `bounded_by`: a binder whose written type is a type parameter in scope (of the enclosing
//!   function, `impl` or `trait`) with a trait bound whose last segment is one of these
//!   (`St: StateStore`, inline or in a `where` clause) is a finding.
//! * `untyped` (default false): a binder with no written type (`forall|m| ..`) is a finding: its
//!   type cannot be seen, so it could be any of the above.
//! * `guards`: `[{ type = "MeshV", any_of = [["booted_at", "mesh_wf"], ["booted_certified"]] }]`.
//!   A binder whose type names `type` is allowed when the quantifier's body is an implication
//!   `A ==> B` whose antecedent's `&&` / `&&&` conjuncts include, for one listed set, a call to
//!   every name of the set with the binder among its arguments
//!   (`forall|m: MeshV, k: Ks| booted_at(m, k) && mesh_wf(m) ==> p(m)`).
//! * `allow`: `[{ file, item }]`, the per-item baseline: a finding inside function `item` (the
//!   enclosing function's name, or `Type::name` for a method) of the exact workspace path `file`
//!   is kept out. An entry that keeps out no finding is itself a finding, so the list only
//!   shrinks.
//! * `reason`, `help`: appended to each message, and the help line.
//!
//! Each message starts with a stable key, ``<file>::<item>: binder `<name>: <type>` ``, so a
//! diff-scoped run can match findings per item. The rule reads written syntax only: a type alias
//! that hides a listed type is not seen (forbid the alias with `forbid_type_pattern`).
//!
//! ```toml
//! [ast.rules.session-binders]
//! kind = "forbid_binder_type"
//! include = ["engine/session/**"]
//! types = ["MeshV", "PagedKv"]
//! bounded_by = ["StateStore"]
//! untyped = true
//! guards = [{ type = "MeshV", any_of = [["booted_at", "mesh_wf"]] }]
//! allow = [{ file = "engine/session/src/premise.rs", item = "cache_premise" }]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, QuantBinder, QuantInfo};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "forbid_binder_type";
/// One-line summary.
pub const SUMMARY: &str =
    "quantifiers do not range over configured types, bounded type parameters or unseen types";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Guard {
    #[serde(rename = "type")]
    ty: String,
    any_of: Vec<Vec<String>>,
}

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
    types: Vec<String>,
    #[serde(default)]
    bounded_by: Vec<String>,
    #[serde(default)]
    untyped: bool,
    #[serde(default)]
    guards: Vec<Guard>,
    #[serde(default)]
    allow: Vec<Allow>,
    reason: Option<String>,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, nothing to refuse, or an empty guard set.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.types.is_empty() && p.bounded_by.is_empty() && !p.untyped {
        bail!("rule `{ID}`: set `types`, `bounded_by` or `untyped = true`");
    }
    for g in &p.guards {
        if g.any_of.is_empty() || g.any_of.iter().any(Vec::is_empty) {
            bail!(
                "rule `{ID}`: guard for `{}` has an empty `any_of` set",
                g.ty
            );
        }
    }
    Ok(Box::new(Rule(p)))
}

impl Rule {
    /// Why `b` is refused in `q`, or `None`.
    fn refusal(&self, q: &QuantInfo, b: &QuantBinder) -> Option<String> {
        let Some(ty) = &b.ty else {
            return self.0.untyped.then(|| {
                "has no written type, so the rule cannot see what it ranges over".to_string()
            });
        };
        if let Some(bound) = b
            .param_bounds
            .iter()
            .flatten()
            .find(|x| self.0.bounded_by.contains(x))
        {
            return Some(format!(
                "ranges over every value of type parameter `{ty}` (bound `{bound}`)"
            ));
        }
        let named = self.0.types.iter().find(|t| b.ty_idents.contains(t))?;
        let guarded = self
            .0
            .guards
            .iter()
            .filter(|g| b.ty_idents.contains(&g.ty))
            .flat_map(|g| &g.any_of)
            .any(|set| {
                set.iter().all(|name| {
                    q.guard
                        .iter()
                        .any(|c| c.name == *name && c.args.contains(&b.name))
                })
            });
        if guarded {
            return None;
        }
        let guard_note = self
            .0
            .guards
            .iter()
            .find(|g| b.ty_idents.contains(&g.ty))
            .map(|g| {
                let sets: Vec<String> = g.any_of.iter().map(|s| s.join(" && ")).collect();
                format!(" with no guard (`{} ==> ..`)", sets.join("` or `"))
            })
            .unwrap_or_default();
        Some(format!("ranges over every `{named}`{guard_note}"))
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let reason = self
            .0
            .reason
            .as_deref()
            .map_or_else(String::new, |r| format!(" {r}"));
        let help = self.0.help.as_deref().unwrap_or(
            "state the fact of the one value the proof holds (the session's own store, a booted mesh), not of every value",
        );
        let allows: Vec<&Allow> = self.0.allow.iter().filter(|a| a.file == f.path).collect();
        let mut used = vec![false; allows.len()];
        for q in &f.quantifiers {
            let item = q.func.as_ref().map(|c| {
                (
                    c.name.clone(),
                    c.impl_self.as_ref().map(|s| format!("{s}::{}", c.name)),
                )
            });
            for b in &q.binders {
                let Some(why) = self.refusal(q, b) else {
                    continue;
                };
                if let Some((name, qualified)) = &item
                    && let Some(k) = allows.iter().position(|a| {
                        a.item == *name || qualified.as_deref() == Some(a.item.as_str())
                    })
                {
                    used[k] = true;
                    continue;
                }
                let key = item.as_ref().map_or_else(
                    || "<no fn>".to_string(),
                    |(n, qn)| qn.clone().unwrap_or_else(|| n.clone()),
                );
                let shown =
                    b.ty.as_deref()
                        .map_or_else(|| b.name.clone(), |t| format!("{}: {t}", b.name));
                out.push(
                    Diagnostic::at(
                        &f.path,
                        b.line,
                        b.col,
                        format!("{}::{key}: binder `{shown}` {why}{reason}", f.path),
                    )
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
                .help("remove the entry: the item has no refused binder left (or is gone)"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "types = [\"MeshV\", \"PagedKv\", \"PairStore\", \"Recurrent\", \"LoggedStore\"]\n\
        bounded_by = [\"StateStore\"]\nuntyped = true\n\
        guards = [{ type = \"MeshV\", any_of = [[\"booted_at\", \"mesh_wf\"], [\"booted_certified\"]] }]\n";
    const FILE: &str = "engine/session/src/premise.rs";

    fn run(src: &str, extra: &str) -> Vec<String> {
        check_snippet(
            "forbid_binder_type",
            &format!("{CFG}{extra}"),
            &[(FILE, src)],
        )
        .unwrap()
        .into_iter()
        .map(|d| format!("{}: {}", d.line, d.message))
        .collect()
    }

    #[test]
    fn the_14970_cache_premise_shape_is_refused() {
        let src = "verus! {\npub open spec fn cache_premise<St: StateStore>(m: MeshV) -> bool {\n    \
                   forall|c: Seq<CallRec>, st: St, s: u32| st.inv() ==> slot_holds(c, s, h(st))\n}\n}\n";
        let d = run(src, "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].contains("cache_premise: binder `st: St` ranges over every value of type parameter `St` (bound `StateStore`)"), "{d:#?}");
    }

    #[test]
    fn impl_and_where_bounds_are_seen() {
        let src = "verus! {\nimpl<S: StateStore> X<S> {\n    spec fn f() -> bool { forall|st: S| st.inv() }\n}\n\
                   spec fn g<T>() -> bool where T: coral::StateStore { exists|t: T| t.inv() }\n\
                   spec fn ok<T: Other>() -> bool { forall|t: T| t.inv() }\n}\n";
        let d = run(src, "");
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d.iter().any(|m| m.contains("X::f: binder `st: S`")),
            "{d:#?}"
        );
        assert!(d.iter().any(|m| m.contains("::g: binder `t: T`")), "{d:#?}");
    }

    #[test]
    fn listed_types_are_refused_nested_too() {
        let src = "verus! {\nspec fn g() -> bool { forall|st: LoggedStore<PagedKv>| st.inv() }\n\
                   spec fn h() -> bool { forall|m: MeshV| slot_advance(m) }\n\
                   spec fn c() -> MeshV { choose|m: MeshV| p(m) }\n}\n";
        let d = run(src, "");
        assert_eq!(d.len(), 3, "{d:#?}");
        assert!(
            d.iter().any(|m| m
                .contains("binder `st: LoggedStore<PagedKv>` ranges over every `PagedKv`")
                || m.contains("binder `st: LoggedStore<PagedKv>` ranges over every `LoggedStore`")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|m| m.contains("binder `m: MeshV` ranges over every `MeshV` with no guard")),
            "{d:#?}"
        );
    }

    #[test]
    fn mesh_guard_must_be_complete_and_conjunctive() {
        let src = "verus! {\n\
            spec fn ok() -> bool { forall|m: MeshV, kset: Ks| #[trigger] booted_at(m, kset) && mesh_wf(m) ==> slot_advance(m) }\n\
            spec fn ok2() -> bool { forall|m: MeshV| booted_certified(m) ==> p(m) }\n\
            spec fn ok3() -> bool { forall|m: MeshV, k: Ks| (booted_at(m, k) && (mesh_wf(m) && q(k))) ==> p(m) }\n\
            spec fn ok4() -> bool { &&& forall|m: MeshV, k: Ks| { &&& booted_at(m, k) &&& mesh_wf(m) } ==> p(m) }\n\
            spec fn missing() -> bool { forall|m: MeshV, k: Ks| booted_at(m, k) ==> slot_advance(m) }\n\
            spec fn disjunct() -> bool { forall|m: MeshV, k: Ks| booted_at(m, k) || mesh_wf(m) ==> p(m) }\n\
            spec fn other_arg() -> bool { forall|m: MeshV, n: MeshV| booted_at(n, k) && mesh_wf(n) ==> p(m) }\n\
            spec fn consequent() -> bool { forall|m: MeshV| p(m) ==> booted_certified(m) }\n}\n";
        let d = run(src, "");
        let lines: Vec<u32> = d
            .iter()
            .map(|m| m.split(':').next().unwrap().parse().unwrap())
            .collect();
        assert_eq!(lines, vec![6, 7, 8, 9], "{d:#?}");
    }

    #[test]
    fn untyped_binders_and_plain_types() {
        let src = "verus! {\nspec fn u() -> bool { forall|m| #[trigger] cache_premise(m) }\n\
                   spec fn ok(st: PagedKv) -> bool { forall|i: int| 0 <= i < 3 ==> st.f(i) }\n}\n";
        let d = run(src, "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].contains("u: binder `m` has no written type"), "{d:#?}");
        let off =
            check_snippet("forbid_binder_type", "types = [\"MeshV\"]", &[(FILE, src)]).unwrap();
        assert!(off.is_empty(), "untyped defaults to off: {off:#?}");
    }

    #[test]
    fn allow_keeps_out_one_item_and_reports_an_unused_entry() {
        let src = "verus! {\nspec fn kept() -> bool { forall|m: MeshV| p(m) }\nspec fn other() -> bool { forall|m: MeshV| p(m) }\n}\n";
        let d = run(
            src,
            &format!(
                "allow = [{{ file = \"{FILE}\", item = \"kept\" }}, {{ file = \"{FILE}\", item = \"gone\" }}, {{ file = \"x.rs\", item = \"other\" }}]\n"
            ),
        );
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d.iter()
                .any(|m| m.starts_with("3: ") && m.contains("::other: binder")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|m| m.contains("allow entry `gone` keeps out no finding")),
            "{d:#?}"
        );
    }

    #[test]
    fn empty_configuration_is_refused() {
        assert!(check_snippet("forbid_binder_type", "guards = []", &[(FILE, "")]).is_err());
        assert!(
            check_snippet(
                "forbid_binder_type",
                "types = [\"A\"]\nguards = [{ type = \"A\", any_of = [[]] }]",
                &[(FILE, "")]
            )
            .is_err()
        );
    }
}
