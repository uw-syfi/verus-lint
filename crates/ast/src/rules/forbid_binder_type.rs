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
//! * `roots` (default none): theorem names (`compose`, `Type::new`). When set, only the quantifiers their premises
//!   reach are judged: those written in a root's `requires`, and those in the bodies of the spec functions the
//!   `requires` calls, followed through spec function bodies by name. A theorem's premises then may not range over a
//!   deployment type at all, while the same binder elsewhere stays free.
//! * `premise_fns` (default none; needs `roots`): spec functions that are a theorem's premises without being named by
//!   any root's `requires` (a claim's antecedent `P ==> Q`, or the open premises a lemma proves it from). Each entry is
//!   `name` or `a::b::name`: the qualifier's segments must appear, in order, among the defining file's path components
//!   (its directories and its file stem: `theorem::booted_premises` matches `src/theorem/premises.rs`). A trailing `*`
//!   in the name matches every name with that prefix (`deploy_closure::open_*`). Their bodies are judged and followed
//!   like a spec function a root's `requires` calls. An entry that matches no spec function with a body is a finding,
//!   so a rename cannot drop a premise from the rule silently.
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
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, FnMode, ParsedFile, QuantBinder, QuantInfo, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "forbid_binder_type";
/// One-line summary.
pub const SUMMARY: &str =
    "quantifiers do not range over configured types, bounded type parameters or unseen types";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("types", NameKind::Type),
    NameParam::new("guards[].type", NameKind::Type),
    NameParam::new("roots", NameKind::Fn),
    NameParam::new("premise_fns", NameKind::Fn),
];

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
    #[serde(default)]
    roots: Vec<String>,
    #[serde(default)]
    premise_fns: Vec<String>,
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
    if !p.premise_fns.is_empty() && p.roots.is_empty() {
        bail!(
            "rule `{ID}`: `premise_fns` needs `roots` (without roots every quantifier is judged already)"
        );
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

    fn scope(&self) -> Scope {
        if self.0.roots.is_empty() {
            Scope::File
        } else {
            Scope::Workspace
        }
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if self.0.roots.is_empty() {
            self.judge(f, &|_| true, out);
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if self.0.roots.is_empty() {
            return;
        }
        let (reached, spans, unmatched) = self.reach(ctx);
        for e in unmatched {
            out.push(
                Diagnostic::workspace(format!(
                    "premise fn `{e}` matches no spec function with a body in the included files"
                ))
                .help("name the premise's spec function as it is now, or remove the entry if the premise is gone"),
            );
        }
        for f in ctx.files() {
            let mine = spans.get(f.path.as_str());
            self.judge(
                f,
                &|q: &QuantInfo| {
                    q.func
                        .as_ref()
                        .is_some_and(|c| c.mode == FnMode::Spec && reached.contains(&c.name))
                        || mine
                            .is_some_and(|v| v.iter().any(|(lo, hi)| (*lo..=*hi).contains(&q.line)))
                },
                out,
            );
        }
    }
}

/// `item` names `func` (its bare name, or `Type::name`).
fn names(item: &str, func: &FnInfo) -> bool {
    item == func.name
        || func
            .impl_self
            .as_ref()
            .is_some_and(|s| item == format!("{s}::{}", func.name))
}

/// The identifiers `toks` calls: an identifier followed by `(`, or by a turbofish and `(`.
fn calls_in(toks: &[Tok]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        if t.kind != TokKind::Ident {
            continue;
        }
        let mut k = i + 1;
        if toks.get(k).is_some_and(|x| x.text == ":")
            && toks.get(k + 1).is_some_and(|x| x.text == ":")
            && toks.get(k + 2).is_some_and(|x| x.text == "<")
        {
            let mut depth = 0usize;
            for (j, x) in toks.iter().enumerate().skip(k + 2) {
                match x.text.as_str() {
                    "<" => depth += 1,
                    ">" => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            k = j + 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
        }
        if toks.get(k).is_some_and(|x| x.text == "(") {
            out.push(t.text.to_string());
        }
    }
    out
}

/// `entry` (`name`, `a::b::name`, a trailing `*` in the name a prefix) names spec fn `func` of file `path`.
fn premise_names(entry: &str, path: &str, func: &FnInfo) -> bool {
    let mut segs: Vec<&str> = entry.split("::").collect();
    let name = segs.pop().unwrap_or_default();
    let named = name
        .strip_suffix('*')
        .map_or(func.name == name, |pre| func.name.starts_with(pre));
    if !named {
        return false;
    }
    let comps: Vec<&str> = path
        .split('/')
        .map(|c| c.strip_suffix(".rs").unwrap_or(c))
        .collect();
    let mut at = comps.iter();
    segs.iter().all(|s| at.any(|c| c == s))
}

/// Each root's `requires` line spans, by file.
type Spans<'c> = BTreeMap<&'c str, Vec<(u32, u32)>>;

impl Rule {
    /// The spec functions the roots' `requires` and the `premise_fns` reach (by name, through spec fn bodies,
    /// transitively), each root's `requires` line span by file, and the `premise_fns` entries that match nothing.
    fn reach<'c>(&self, ctx: &WorkspaceCtx<'c>) -> (BTreeSet<String>, Spans<'c>, Vec<String>) {
        let mut matched = vec![false; self.0.premise_fns.len()];
        let mut spec: BTreeMap<&str, Vec<(&ParsedFile, &FnInfo)>> = BTreeMap::new();
        let mut spans: BTreeMap<&str, Vec<(u32, u32)>> = BTreeMap::new();
        let mut work: Vec<String> = Vec::new();
        for f in ctx.files() {
            for func in &f.fns {
                if func.mode == FnMode::Spec && func.has_body {
                    spec.entry(func.name.as_str()).or_default().push((f, func));
                    for (k, e) in self.0.premise_fns.iter().enumerate() {
                        if premise_names(e, &f.path, func) {
                            matched[k] = true;
                            work.push(func.name.clone());
                        }
                    }
                }
                if self.0.roots.iter().any(|r| names(r, func)) && !func.requires.is_empty() {
                    let lo = func
                        .requires
                        .iter()
                        .map(|t| t.line)
                        .min()
                        .unwrap_or(func.line);
                    let hi = func
                        .requires
                        .iter()
                        .map(|t| t.line)
                        .max()
                        .unwrap_or(func.line);
                    spans.entry(f.path.as_str()).or_default().push((lo, hi));
                    work.extend(calls_in(&func.requires));
                }
            }
        }
        let mut reached = BTreeSet::new();
        while let Some(n) = work.pop() {
            if !reached.insert(n.clone()) {
                continue;
            }
            for (f, func) in spec.get(n.as_str()).map(Vec::as_slice).unwrap_or_default() {
                if let Some((a, b)) = func.body_span {
                    work.extend(calls_in(f.tokens_between(a, b)));
                }
            }
        }
        let unmatched = self
            .0
            .premise_fns
            .iter()
            .zip(&matched)
            .filter(|(_, m)| !**m)
            .map(|(e, _)| e.clone())
            .collect();
        (reached, spans, unmatched)
    }

    fn judge(&self, f: &ParsedFile, keep: &dyn Fn(&QuantInfo) -> bool, out: &mut Vec<Diagnostic>) {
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
        for q in f.quantifiers.iter().filter(|q| keep(q)) {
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
    fn roots_judge_only_what_their_requires_reach() {
        let cfg = "types = [\"MeshV\", \"ModelProgram\"]\nbounded_by = [\"StateStore\"]\nuntyped = true\n\
                   roots = [\"compose\", \"Core::new\"]\n";
        let src = "verus! {\n\
            pub closed spec fn at_boot() -> bool { forall|m: MeshV| booted_at(m) ==> p(m) }\n\
            pub closed spec fn premises() -> bool { at_boot() && inner() }\n\
            pub closed spec fn inner() -> bool { forall|i: nat| i < 3 ==> q(i) }\n\
            pub closed spec fn unrelated() -> bool { forall|m: MeshV| p(m) }\n\
            pub fn compose(x: u8)\n    requires\n        premises(),\n        forall|pr: ModelProgram| certified(pr),\n{\n}\n\
            impl Core {\n    pub fn new()\n        requires forall|s: nat| s < 2 ==> q(s),\n    {\n    }\n}\n\
            }\n";
        let d = check_snippet("forbid_binder_type", cfg, &[(FILE, src)])
            .unwrap()
            .into_iter()
            .map(|d| format!("{}: {}", d.line, d.message))
            .collect::<Vec<_>>();
        // The guarded mesh binder two calls deep and the program binder in the requires; not `unrelated`, not the
        // step and slot binders.
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d.iter()
                .any(|m| m.starts_with("2: ") && m.contains("::at_boot: binder `m: MeshV`")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|m| m.starts_with("9: ") && m.contains("binder `pr: ModelProgram`")),
            "{d:#?}"
        );
    }

    #[test]
    fn premise_fns_are_judged_and_followed() {
        let cfg = "types = [\"MeshV\", \"ModelProgram\"]\nuntyped = true\nroots = [\"compose\"]\n\
                   premise_fns = [\"theorem::booted\", \"deploy_closure::open_*\", \"gone::p\"]\n";
        let prem = "verus! {\n\
            pub open spec fn booted(m: MeshV) -> bool { helper() && forall|i: nat| i < 2 ==> q(i) }\n\
            pub closed spec fn helper() -> bool { forall|p: ModelProgram| certified(p) }\n\
            }\n";
        let clos = "verus! {\n\
            pub closed spec fn open_c1(m: MeshV) -> bool { forall|p: ModelProgram| served(p) }\n\
            pub closed spec fn shut() -> bool { forall|p: ModelProgram| served(p) }\n\
            }\n";
        // Same names outside the qualifier's files are not premises.
        let other = "verus! {\n\
            pub closed spec fn booted2() -> bool { forall|p: ModelProgram| served(p) }\n\
            pub closed spec fn open_x() -> bool { forall|p: ModelProgram| served(p) }\n\
            pub fn compose()\n    requires\n        true,\n{\n}\n\
            }\n";
        let d = check_snippet(
            "forbid_binder_type",
            cfg,
            &[
                ("serve/src/theorem/premises.rs", prem),
                ("serve/src/theorem/deploy_closure.rs", clos),
                ("serve/src/other.rs", other),
            ],
        )
        .unwrap()
        .into_iter()
        .map(|d| d.message)
        .collect::<Vec<_>>();
        assert_eq!(d.len(), 3, "{d:#?}");
        assert!(
            d.iter()
                .any(|m| m.contains("::helper: binder `p: ModelProgram`")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|m| m.contains("::open_c1: binder `p: ModelProgram`")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|m| m.contains("premise fn `gone::p` matches no spec function")),
            "{d:#?}"
        );
        assert!(
            check_snippet(
                "forbid_binder_type",
                "types = [\"A\"]\npremise_fns = [\"p\"]",
                &[(FILE, "")]
            )
            .is_err(),
            "premise_fns without roots"
        );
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
