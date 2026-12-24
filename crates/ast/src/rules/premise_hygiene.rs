//! `premise_hygiene`: an instance premise constrains every value its conclusion speaks of.
//!
//! A premise instance `premise_x_at(e, x, a, ..) := A ==> B` is quantified over all its parameters where it is used.
//! A parameter that its conclusion `B` reads but its antecedent `A` never mentions is free: the premise then claims
//! `B` for every value of it, and two values that give `B` two different right-hand sides against one left-hand side
//! make the whole premise false at every deployment.
//!
//! * `names`: globs of the premise functions judged (`premise_*_at`), spec functions with a body.
//! * `record_types`: parameter types that name the record the premise describes (`Env`, `RowCtx`): such a parameter
//!   may appear in the conclusion alone, and so may anything computed from it inside the body.
//! * A parameter of any other type that appears in the conclusion (after the body's first top-level `==>`; the
//!   whole body when there is none) and not in the antecedent is a finding. A use is the identifier itself, not a
//!   field name after `.`.
//! * `bundle`: `{ fn, forbid, allow }`. In the body of each spec function named `fn` (`env_base`), a call to a name
//!   matching a `forbid` glob (`*_facts`) that `allow` does not list is a finding: a new facts predicate assumed for
//!   every environment needs its own review, not a silent conjunct.
//! * `baseline`: `[{ file, item }]`, functions kept out; an entry that keeps out no finding is itself a finding.
//!
//! ```toml
//! [ast.rules.premise-free-params]
//! kind = "premise_hygiene"
//! include = ["engine/logits/**"]
//! names = ["premise_*_at"]
//! record_types = ["Env", "RowCtx"]
//! bundle = { fn = "env_base", forbid = ["*_facts"], allow = ["exp_facts"] }
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result, bail};
use globset::{Glob, GlobMatcher};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "premise_hygiene";
/// One-line summary.
pub const SUMMARY: &str = "an instance premise constrains every parameter its conclusion reads; no new facts conjunct in the bundle";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("names", NameKind::Fn),
    NameParam::new("record_types", NameKind::Type),
    NameParam::new("bundle.fn", NameKind::Fn),
    NameParam::new("bundle.forbid", NameKind::Fn),
    NameParam::new("bundle.allow", NameKind::Fn),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Bundle {
    #[serde(rename = "fn")]
    func: String,
    forbid: Vec<String>,
    #[serde(default)]
    allow: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Item {
    file: String,
    item: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    names: Vec<String>,
    #[serde(default)]
    record_types: Vec<String>,
    bundle: Option<Bundle>,
    #[serde(default)]
    baseline: Vec<Item>,
}

struct Rule {
    p: Params,
    names: Vec<GlobMatcher>,
    forbid: Vec<GlobMatcher>,
}

fn glob(g: &str) -> Result<GlobMatcher> {
    Ok(Glob::new(g)
        .with_context(|| format!("rule `{ID}`: bad glob `{g}`"))?
        .compile_matcher())
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, a bad glob, or nothing to check.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.names.is_empty() && p.bundle.is_none() {
        bail!("rule `{ID}`: set `names` or `bundle`");
    }
    let names = p.names.iter().map(|g| glob(g)).collect::<Result<_>>()?;
    let forbid = p
        .bundle
        .iter()
        .flat_map(|b| &b.forbid)
        .map(|g| glob(g))
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, names, forbid }))
}

/// The tokens of `func`'s body, without its outer braces.
fn body<'a>(f: &'a ParsedFile, func: &FnInfo) -> &'a [Tok] {
    let Some((a, b)) = func.body_span else {
        return &[];
    };
    let mut t = f.tokens_between(a, b);
    if t.first().is_some_and(|x| x.text == "{") && t.last().is_some_and(|x| x.text == "}") {
        t = &t[1..t.len() - 1];
    }
    t
}

/// The index of the first `==>` at depth 0 in `t`.
fn top_implies(t: &[Tok]) -> Option<usize> {
    let mut depth = 0usize;
    for i in 0..t.len() {
        match t[i].kind {
            TokKind::Open => depth += 1,
            TokKind::Close => depth = depth.saturating_sub(1),
            _ if depth == 0
                && t[i].text == "="
                && t.get(i + 1).is_some_and(|x| x.text == "=")
                && t.get(i + 2).is_some_and(|x| x.text == ">") =>
            {
                return Some(i);
            }
            _ => {}
        }
    }
    None
}

/// Whether `t` uses the identifier `name` (not as a field after `.`).
fn uses(t: &[Tok], name: &str) -> bool {
    t.iter()
        .enumerate()
        .any(|(i, x)| x.is_ident(name) && !(i > 0 && t[i - 1].text == "."))
}

/// The head identifier of a written type, past references (`&RowCtx` -> `RowCtx`, `Seq<int>` -> `Seq`).
fn head(ty: &str) -> &str {
    let t = ty.trim_start_matches(['&', '*']).trim_start_matches("mut");
    let end = t
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
        .unwrap_or(t.len());
    let path = &t[..end];
    path.rsplit("::").next().unwrap_or(path)
}

/// The identifiers `t` calls (followed by `(`, or by a turbofish and `(`).
fn calls(t: &[Tok]) -> Vec<&str> {
    let mut out = Vec::new();
    for (i, x) in t.iter().enumerate() {
        if x.kind != TokKind::Ident {
            continue;
        }
        let mut k = i + 1;
        if t.get(k).is_some_and(|y| y.text == ":") && t.get(k + 2).is_some_and(|y| y.text == "<") {
            let mut depth = 0usize;
            for (j, y) in t.iter().enumerate().skip(k + 2) {
                match y.text.as_str() {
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
        if t.get(k).is_some_and(|y| y.text == "(") {
            out.push(x.text.as_str());
        }
    }
    out
}

impl Rule {
    /// Findings for one file, each with the function it is in.
    fn file_findings(&self, f: &ParsedFile) -> Vec<(String, Diagnostic)> {
        let mut out = Vec::new();
        for func in &f.fns {
            if func.mode != FnMode::Spec || f.is_test_line(func.line) {
                continue;
            }
            let t = body(f, func);
            if t.is_empty() {
                continue;
            }
            if self.names.iter().any(|g| g.is_match(&func.name)) {
                let (ante, concl) = top_implies(t).map_or((&t[..0], t), |i| (&t[..i], &t[i + 3..]));
                for p in &func.params {
                    let Some(name) = &p.name else { continue };
                    if self.p.record_types.iter().any(|r| r == head(&p.ty)) {
                        continue;
                    }
                    if uses(concl, name) && !uses(ante, name) {
                        out.push((
                            func.name.clone(),
                            Diagnostic::at(
                                &f.path,
                                p.line,
                                p.col,
                                format!(
                                    "{}::{}: parameter `{name}: {}` appears in the conclusion but not in the antecedent, \
                                     so the premise claims its conclusion for every `{name}`",
                                    f.path, func.name, p.ty
                                ),
                            )
                            .help("compute it from the record the premise describes (Env, RowCtx), or constrain it in the antecedent"),
                        ));
                    }
                }
            }
            if let Some(b) = &self.p.bundle
                && func.name == b.func
            {
                for c in calls(t) {
                    if self.forbid.iter().any(|g| g.is_match(c)) && !b.allow.iter().any(|a| a == c)
                    {
                        out.push((
                            func.name.clone(),
                            Diagnostic::at(
                                &f.path,
                                func.line,
                                func.col,
                                format!(
                                    "{}::{}: conjunct `{c}` is a facts predicate the bundle's allowlist does not name",
                                    f.path, func.name
                                ),
                            )
                            .help("a new assumed facts predicate needs its own review: add it to the allowlist in a reviewed change, or prove it"),
                        ));
                    }
                }
            }
        }
        out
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
        let mut used = vec![false; self.p.baseline.len()];
        for f in ctx.files() {
            for (item, d) in self.file_findings(f) {
                if let Some(k) = self
                    .p
                    .baseline
                    .iter()
                    .position(|b| b.file == f.path && b.item == item)
                {
                    used[k] = true;
                    continue;
                }
                out.push(d);
            }
        }
        for (b, _) in self.p.baseline.iter().zip(&used).filter(|(_, u)| !**u) {
            out.push(Diagnostic::workspace(format!(
                "baseline entry `{}` ({}) keeps out no finding: remove it",
                b.item, b.file
            )));
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "names = [\"premise_*_at\"]\nrecord_types = [\"Env\", \"RowCtx\"]\n\
                       bundle = { fn = \"env_base\", forbid = [\"*_facts\"], allow = [\"exp_facts\", \"sqrt_facts\"] }\n";
    const FILE: &str = "engine/logits/src/premises.rs";

    fn run(src: &str, extra: &str) -> Vec<String> {
        check_snippet("premise_hygiene", &format!("{CFG}{extra}"), &[(FILE, src)])
            .unwrap()
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    // The shape W-law refuted: the DAG, op and cut are quantified freely, read only in the conclusion.
    const OLD: &str = "verus! {\npub closed spec fn premise_a1_point_at(e: Env, c: CallRec, cut: CutNode, g: Dag, kind: Op, \
                       ops: Seq<int>, xs: Seq<Tensor>, n: nat, p: nat) -> bool {\n    ({\n        &&& (rec_row(e, c).pre)(xs)\n        \
                       &&& p < n\n        &&& !is_mixer(kind)\n    }) ==> ({\n        &&& row_of(rec_row(e, c).out(xs)[cut.out].vals, n, p) \
                       == row_point_ref(xs, g, kind, ops, cut, n, p)\n    })\n}\n}\n";

    #[test]
    fn the_refuted_a1_point_shape_is_refused() {
        let d = run(OLD, "");
        assert_eq!(d.len(), 3, "{d:#?}");
        for p in ["cut: CutNode", "g: Dag", "ops: Seq<int>"] {
            assert!(
                d.iter()
                    .any(|m| m.contains(&format!("parameter `{p}` appears in the conclusion"))),
                "{p}: {d:#?}"
            );
        }
    }

    #[test]
    fn a_premise_over_its_record_passes() {
        let src = "verus! {\npub closed spec fn premise_k0_early_at(e: Env, x: RowCtx, t: nat, k: nat) -> bool {\n    \
                   ({ &&& env_base(e) &&& t < x.h.len() &&& k < n_of(cp_of(e)) }) ==> ({\n        let g = cp_of(e);\n        \
                   step_ok(g, x.c0, t, k)\n    })\n}\n}\n";
        assert_eq!(run(src, ""), Vec::<String>::new());
        // A field named like a parameter is not a use.
        let src2 = "verus! {\npub closed spec fn premise_f_at(e: Env, t: nat) -> bool { (e.ok) ==> (e.t == 0) }\n}\n";
        assert_eq!(run(src2, ""), Vec::<String>::new());
    }

    #[test]
    fn a_new_facts_conjunct_in_the_bundle_is_refused() {
        let ok = "verus! {\npub open spec fn env_base(e: Env) -> bool { exp_facts() && sqrt_facts() && wf(e) }\n}\n";
        assert_eq!(run(ok, ""), Vec::<String>::new());
        let bad = "verus! {\npub open spec fn env_base(e: Env) -> bool { exp_facts() && tanh_facts::<u8>() && wf(e) }\n}\n";
        let d = run(bad, "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("conjunct `tanh_facts` is a facts predicate"),
            "{d:#?}"
        );
    }

    #[test]
    fn baseline_keeps_out_and_only_shrinks() {
        let cfg = format!("baseline = [{{ file = \"{FILE}\", item = \"premise_a1_point_at\" }}]\n");
        assert_eq!(run(OLD, &cfg), Vec::<String>::new());
        let d = run("verus! {\n}\n", &cfg);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("baseline entry `premise_a1_point_at`"),
            "{d:#?}"
        );
    }
}
