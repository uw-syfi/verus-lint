//! `require_witness`: a theorem counts only with a concrete witness that its premises can hold.
//!
//! A theorem whose premises no real input satisfies proves nothing. This rule asks for a proof
//! function, the witness, that states the theorem's premises of one concrete value whose family
//! differs from a named degenerate one, and that Verus checks in full:
//!
//! * `theorem`: the theorem's function name. It must be defined once in the included files.
//! * `witness`: the witness's function name. It must be defined once in the included files, as a
//!   free `proof fn` (not `axiom fn`, not in an `impl` or trait) with a body, no type parameters,
//!   no parameters and no `requires` (each of these could hide an unsatisfiable premise), no
//!   `external*` or `cfg`/`cfg_attr` attribute, and no `admit(..)`, `assume(..)` or
//!   `assume_specification` in its body.
//! * `exec` (default false): the witness may instead be an exec `fn` inside `verus!` (no mode, or
//!   `exec`), under the same rules (free, a body, no type parameters, no parameters, no `requires`
//!   beyond `assumed`, no `external*`/`cfg` attribute, no `admit`/`assume`), whose every `while`,
//!   `loop` and `for` carries `decreases` in its header: it must terminate for its `ensures` to
//!   say anything. Verus checks the exec body, so it can build values no spec function can name
//!   (a program read through executable code, vectors, per-rank layouts).
//! * `refuse_empty_seq` (default false): a premise call in the witness's `ensures` with an argument that is an
//!   empty sequence literal (`seq![]`, `Seq::empty()`, `Seq::<T>::empty()`) is a finding: a premise quantified over a
//!   sequence (`forall i < ps.len() ..`) holds of the empty one for no reason, so stating it there witnesses
//!   nothing. `empty_seq_ok` lists premises for which the empty sequence is the real value (the followers of a
//!   world-1 mesh).
//! * `assumed` (default none): premises the witness may require instead of stating: named facts
//!   no proof can discharge but the release discloses (a fact about mathematics, such as the
//!   exponential's, that the verifier cannot define). Each conjunct of the witness's `requires`
//!   must then be a call to one of these names; any other `requires` conjunct, or a clause with a
//!   top-level `==>` or `||`, is still a finding. An assumed name is not asked of the `ensures`. A project
//!   counts an `assumed` name as an open hole until it closes.
//! * `trusted` (default none) with `trusted_ledger = { path, columns }`: premises the witness may require like
//!   `assumed` ones, that are permanent trusted facts rather than open holes (the real exponential's, which no
//!   verifier can define). Each must be a row of the trust ledger: the leading name of a row, the first backticked
//!   span of its cell in one of `columns` (`()` or arguments dropped), in a table of the markdown file or directory
//!   `path`. A name mentioned later in a cell (`` `exp_facts()` (read by `hole_x`) ``) is not a row. A `trusted` name the ledger does not hold,
//!   or one also in `assumed`, is a finding.
//! * Its `ensures` states each premise as a top-level conjunct: a call `p(..)` (any path, any
//!   turbofish) for every conjunct of the theorem's `requires` and every name in `premises`.
//!   Conjuncts split at `,`, `&&` and `&&&`, through parentheses and into the body of an
//!   `exists|..|`; a clause with a top-level `==>`, `<==`, `<==>`, `||` or `|||` states no
//!   conjunct. A `requires` conjunct that is not such a call is itself a finding: a witness can
//!   only be checked against named premises.
//! * Its `ensures` also has a top-level conjunct `x != d()` (or `d() != x`) with `d` the
//!   `distinct_from` name, where the first identifier of `x` is an argument of one of the premise
//!   calls: the premises hold of a value whose family is not `d`. A conjunct `x == d()`, or `d`
//!   inside a premise call's arguments, is a finding.
//!
//! The rule is syntactic; Verus checks that the witness's body proves its `ensures`. Not seen: a
//! witness whose body calls another function that is itself trusted (the trusted boundary's own
//! rules cover those), and a witness inside a module gated by `cfg`.
//!
//! ```toml
//! [ast.rules.session-witness]
//! kind = "require_witness"
//! include = ["engine/**"]
//! theorem = "session_served_ok"
//! witness = "lemma_session_witness"
//! distinct_from = "exact"
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "require_witness";
/// One-line summary.
pub const SUMMARY: &str =
    "a theorem has a checked witness stating its premises for a non-degenerate value";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    theorem: String,
    witness: String,
    distinct_from: String,
    #[serde(default)]
    premises: Vec<String>,
    #[serde(default)]
    assumed: Vec<String>,
    #[serde(default)]
    trusted: Vec<String>,
    trusted_ledger: Option<TrustedLedger>,
    #[serde(default)]
    exec: bool,
    #[serde(default)]
    refuse_empty_seq: bool,
    #[serde(default)]
    empty_seq_ok: Vec<String>,
}

/// Where the `trusted` premises' rows are: a markdown file or directory, and the columns that name them.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct TrustedLedger {
    path: String,
    columns: Vec<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or an empty name.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.theorem.is_empty() || p.witness.is_empty() || p.distinct_from.is_empty() {
        bail!("rule `{ID}`: `theorem`, `witness` and `distinct_from` must be non-empty");
    }
    if !p.trusted.is_empty()
        && p.trusted_ledger
            .as_ref()
            .is_none_or(|l| l.columns.is_empty())
    {
        bail!(
            "rule `{ID}`: `trusted` needs `trusted_ledger = {{ path, columns }}`, the rows that name them"
        );
    }
    Ok(Box::new(Rule(p)))
}

/// Logical operators whose presence at depth 0 makes a clause state no conjunct.
const NOT_CONJUNCTIVE: [&str; 5] = ["==>", "<==", "<==>", "||", "|||"];

/// The operator starting at punctuation token `i`: the run of joint punctuation characters.
fn op_at(t: &[Tok], i: usize) -> String {
    let mut s = String::new();
    let mut j = i;
    while let Some(tok) = t.get(j) {
        let TokKind::Punct { joint } = tok.kind else {
            break;
        };
        s.push_str(&tok.text);
        j += 1;
        if !joint {
            break;
        }
    }
    s
}

/// Walk `t` at depth 0 (outside groups, turbofish `::<..>` and quantifier binders `|..|`),
/// calling `f(i, op)` for each depth-0 operator starting at `i`; `f` returns false to stop.
fn walk_top(t: &[Tok], mut f: impl FnMut(usize, &str) -> bool) {
    let mut depth = 0usize;
    let mut angle = 0usize;
    let mut i = 0;
    while i < t.len() {
        let tok = &t[i];
        match tok.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => depth = depth.saturating_sub(1),
            TokKind::Ident
                if depth == 0
                    && angle == 0
                    && ["exists", "forall", "choose"].contains(&tok.text.as_str())
                    && t.get(i + 1).is_some_and(|n| n.is_punct("|")) =>
            {
                // Skip the binder list to its closing `|`.
                let mut j = i + 2;
                while j < t.len() && !t[j].is_punct("|") {
                    j += 1;
                }
                i = j + 1;
                continue;
            }
            TokKind::Punct { .. } => {
                let op = op_at(t, i);
                let n = op.chars().count();
                let after_path = i >= 2 && t[i - 1].is_punct(":") && t[i - 2].is_punct(":");
                if angle > 0 || op.ends_with("::<") || (after_path && op.starts_with('<')) {
                    // Inside a turbofish every `<` opens and every `>` closes.
                    for ch in op.chars() {
                        match ch {
                            '<' => angle += 1,
                            '>' => angle = angle.saturating_sub(1),
                            _ => {}
                        }
                    }
                } else if depth == 0 && !f(i, &op) {
                    return;
                }
                i += n;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
}

/// `t` split at depth-0 operators in `seps`.
fn split_top<'a>(t: &'a [Tok], seps: &[&str]) -> Vec<&'a [Tok]> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut cuts = Vec::new();
    walk_top(t, |i, op| {
        if seps.contains(&op) {
            cuts.push((i, op.chars().count()));
        }
        true
    });
    for (i, n) in cuts {
        out.push(&t[start..i]);
        start = i + n;
    }
    out.push(&t[start..]);
    out.into_iter().filter(|s| !s.is_empty()).collect()
}

/// Whether `t` has a depth-0 operator in `ops`.
fn has_top(t: &[Tok], ops: &[&str]) -> bool {
    let mut hit = false;
    walk_top(t, |_, op| {
        hit = ops.contains(&op);
        !hit
    });
    hit
}

/// Index of the group close matching the open at `i`.
fn close_of(t: &[Tok], i: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (j, tok) in t.iter().enumerate().skip(i) {
        match tok.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return Some(j);
                }
            }
            _ => {}
        }
    }
    None
}

/// Conjuncts, and clauses that state none.
type Conjuncts<'a> = (Vec<&'a [Tok]>, Vec<&'a [Tok]>);

/// The top-level conjuncts of a clause list (`requires` or `ensures` tokens), and the clauses
/// that state no conjunct (a top-level `==>`, `<==`, `<==>`, `||` or `|||`).
fn conjuncts(t: &[Tok]) -> Conjuncts<'_> {
    let mut out = (Vec::new(), Vec::new());
    for c in split_top(t, &[","]) {
        conj_clause(c, &mut out);
    }
    out
}

fn conj_clause<'a>(t: &'a [Tok], out: &mut Conjuncts<'a>) {
    if t.is_empty() {
        return;
    }
    if t[0].is_ident("exists") && t.get(1).is_some_and(|n| n.is_punct("|")) {
        let mut j = 2;
        while j < t.len() && !t[j].is_punct("|") {
            j += 1;
        }
        conj_clause(&t[(j + 1).min(t.len())..], out);
        return;
    }
    if has_top(t, &NOT_CONJUNCTIVE) {
        out.1.push(t);
        return;
    }
    let pieces = split_top(t, &["&&", "&&&"]);
    if pieces.len() > 1 || pieces.first().is_some_and(|p| p.len() != t.len()) {
        for p in pieces {
            conj_clause(p, out);
        }
        return;
    }
    if t[0].is_punct("(") && close_of(t, 0) == Some(t.len() - 1) {
        conj_clause(&t[1..t.len() - 1], out);
        return;
    }
    out.0.push(t);
}

/// `t` as a whole call `a::b::name::<..>(args)`: the name and the argument tokens.
fn call_head(t: &[Tok]) -> Option<(&str, &[Tok])> {
    let first = t.first().filter(|x| x.kind == TokKind::Ident)?;
    let mut name = first.text.as_str();
    let mut i = 1;
    while op_at(t, i) == "::" && t.get(i + 2).is_some_and(|n| n.kind == TokKind::Ident) {
        name = t[i + 2].text.as_str();
        i += 3;
    }
    let op = op_at(t, i);
    if op == "::<" || (op == "::" && t.get(i + 2).is_some_and(|n| n.is_punct("<"))) {
        // Skip the turbofish to its matching `>`.
        let mut angle = 0usize;
        while i < t.len() && !(angle == 0 && t[i].is_punct("(")) {
            if t[i].is_punct("<") {
                angle += 1;
            } else if t[i].is_punct(">") {
                angle = angle.saturating_sub(1);
            }
            i += 1;
        }
    }
    if !t.get(i)?.is_punct("(") || close_of(t, i)? != t.len() - 1 {
        return None;
    }
    Some((name, &t[i + 1..t.len() - 1]))
}

/// The first identifier of an operand, through leading `(`, `*` and `&`.
fn root(t: &[Tok]) -> Option<&str> {
    t.iter()
        .find(|x| !(x.is_punct("(") || x.is_punct("*") || x.is_punct("&")))
        .filter(|x| x.kind == TokKind::Ident)
        .map(|x| x.text.as_str())
}

/// The two sides of a conjunct at its depth-0 comparison `cmp`, when it has exactly one
/// depth-0 operator of the comparison family.
fn sides<'a>(t: &'a [Tok], cmp: &str) -> Option<(&'a [Tok], &'a [Tok])> {
    let mut at = None;
    let mut others = false;
    walk_top(t, |i, op| {
        if op == cmp && at.is_none() {
            at = Some((i, op.chars().count()));
        } else if ["==", "!=", "===", "!==", "&&", "&&&"].contains(&op) {
            others = true;
        }
        true
    });
    let (i, n) = at?;
    (!others).then(|| (&t[..i], &t[i + n..]))
}

fn text(t: &[Tok]) -> String {
    let mut s = String::new();
    for (k, tok) in t.iter().enumerate() {
        let word = |x: &Tok| matches!(x.kind, TokKind::Ident | TokKind::Literal);
        if k > 0 && word(tok) && word(&t[k - 1]) {
            s.push(' ');
        }
        s.push_str(&tok.text);
    }
    if s.chars().count() > 100 {
        s = s.chars().take(97).collect::<String>() + "...";
    }
    s
}

/// The single definition of `name` among the in-scope files (test code excluded), or the
/// number of definitions found.
fn find<'a>(ctx: &WorkspaceCtx<'a>, name: &str) -> Result<(&'a ParsedFile, &'a FnInfo), usize> {
    let mut hits = Vec::new();
    for f in ctx.files() {
        for func in &f.fns {
            if func.name == name && !f.is_test_line(func.line) {
                hits.push((f, func));
            }
        }
    }
    match hits.as_slice() {
        [one] => Ok(*one),
        _ => Err(hits.len()),
    }
}

impl Rule {
    fn missing(&self, what: &str, name: &str, n: usize) -> Diagnostic {
        let what = if what == "theorem" {
            format!("theorem `{name}`")
        } else {
            format!("witness `{name}` of theorem `{}`", self.0.theorem)
        };
        let msg = if n == 0 {
            format!("{what} is not defined in the included files")
        } else {
            format!("{what} is defined {n} times in the included files")
        };
        Diagnostic::workspace(msg).help(format!(
            "define one free `proof fn {}()` whose ensures states the theorem's premises of a value whose family is not `{}()`",
            self.0.witness, self.0.distinct_from
        ))
    }

    /// The premise names: each conjunct of the theorem's `requires` (a finding for any that is
    /// not a call), then `premises`.
    fn premises(&self, f: &ParsedFile, th: &FnInfo, out: &mut Vec<Diagnostic>) -> Vec<String> {
        let mut names = Vec::new();
        let (conj, opaque) = conjuncts(&th.requires);
        for c in conj {
            if let Some((name, _)) = call_head(c) {
                names.push(name.to_string());
            } else {
                out.push(
                    Diagnostic::at(&f.path, c[0].line, c[0].col, format!(
                        "theorem `{}`'s requires conjunct `{}` is not a call to a named predicate, so no witness can be checked against it",
                        self.0.theorem, text(c)
                    ))
                    .help("name the premise as a spec fn and require the call"),
                );
            }
        }
        for c in opaque {
            out.push(
                Diagnostic::at(&f.path, c[0].line, c[0].col, format!(
                    "theorem `{}`'s requires clause `{}` has a top-level `==>` or `||`, so no witness can be checked against it",
                    self.0.theorem, text(c)
                ))
                .help("name the clause as a spec fn and require the call"),
            );
        }
        names.extend(self.0.premises.iter().cloned());
        names.retain(|n| !self.0.assumed.contains(n) && !self.0.trusted.contains(n));
        names.sort();
        names.dedup();
        names
    }

    /// Findings about the witness's form: its mode, place, attributes, parameters, `requires`
    /// and assumed steps.
    fn form_problems(&self, f: &ParsedFile, w: &FnInfo) -> Vec<String> {
        let mut bad = Vec::new();
        let proof = w.mode == FnMode::Proof && w.explicit_mode && !w.axiom;
        let exec = self.0.exec && w.mode == FnMode::Exec;
        if !(proof || exec) || !w.in_verus {
            bad.push(if self.0.exec {
                "is not a `proof fn` or an exec `fn` inside `verus!`".to_string()
            } else {
                "is not a `proof fn` inside `verus!`".to_string()
            });
        }
        if w.impl_self.is_some() || w.in_trait || w.impl_trait.is_some() {
            bad.push("is a method, not a free function".to_string());
        }
        if !w.has_body {
            bad.push("has no body".to_string());
        }
        for a in &w.attrs {
            if a.starts_with("verifier::external")
                || a == "verifier::assume_specification"
                || a == "cfg"
                || a == "cfg_attr"
            {
                bad.push(format!(
                    "has attribute `{a}`, so Verus does not check it on every build"
                ));
            }
        }
        if !w.type_params.is_empty() {
            bad.push(format!(
                "has type parameters ({}): a witness is one concrete value",
                w.type_params.join(", ")
            ));
        }
        if !w.params.is_empty() {
            bad.push("has parameters: a witness takes nothing it could assume".to_string());
        }
        if !w.requires.is_empty() {
            let (conj, opaque) = conjuncts(&w.requires);
            let listed = |n: &str| self.0.assumed.iter().chain(&self.0.trusted).any(|a| a == n);
            let unlisted = conj
                .iter()
                .any(|c| !call_head(c).is_some_and(|(n, _)| listed(n)));
            if unlisted || !opaque.is_empty() {
                let mut lists = Vec::new();
                if !self.0.assumed.is_empty() {
                    lists.push(format!("`assumed` ({})", self.0.assumed.join(", ")));
                }
                if !self.0.trusted.is_empty() {
                    lists.push(format!("`trusted` ({})", self.0.trusted.join(", ")));
                }
                let allowed = if lists.is_empty() {
                    String::new()
                } else {
                    format!(" but the rule's {}", lists.join(" and "))
                };
                bad.push(format!(
                    "has requires `{}`: a witness assumes nothing{allowed}",
                    text(&w.requires)
                ));
            }
        }
        if let Some((a, b)) = w.body_span {
            let body = f.tokens_between(a, b);
            if exec {
                bad.extend(loops_without_decreases(body));
            }
            for (k, tok) in body.iter().enumerate() {
                let call = body
                    .get(k + 1)
                    .is_some_and(|n| n.is_punct("(") || n.is_punct("!"));
                if ((tok.is_ident("admit") || tok.is_ident("assume")) && call)
                    || tok.is_ident("assume_specification")
                {
                    bad.push(format!(
                        "calls `{}` at line {}: an assumed step proves nothing",
                        tok.text, tok.line
                    ));
                }
            }
        }
        bad
    }

    /// Findings about the witness's `ensures`: each premise a top-level conjunct call, none of a
    /// value built from `distinct_from`, and a `x != distinct_from()` conjunct with `x` an
    /// argument of a premise call.
    fn ensures_problems(&self, w: &FnInfo, premises: &[String]) -> Vec<String> {
        let mut bad = Vec::new();
        let (conj, _) = conjuncts(&w.ensures);
        let calls: Vec<(&str, &[Tok])> = conj.iter().copied().filter_map(call_head).collect();
        let d = self.0.distinct_from.as_str();
        let is_d = |t: &[Tok]| call_head(t).is_some_and(|(n, a)| n == d && a.is_empty());
        for p in premises {
            match calls.iter().find(|(n, _)| n == p) {
                None => bad.push(format!(
                    "does not state premise `{p}(..)` as a top-level conjunct of its ensures"
                )),
                Some((_, args)) if args.iter().any(|t| t.is_ident(d)) => {
                    bad.push(format!("states premise `{p}` of a value built from `{d}`"));
                }
                Some(_) => {}
            }
            if self.0.refuse_empty_seq && !self.0.empty_seq_ok.contains(p) {
                for (_, args) in calls.iter().filter(|(n, _)| n == p) {
                    if let Some(e) = split_top(args, &[","])
                        .into_iter()
                        .find(|a| is_empty_seq(a))
                    {
                        bad.push(format!(
                            "states premise `{p}` at the empty sequence `{}`: a premise over a sequence holds of \
                             the empty one for no reason, so it witnesses nothing (keep it an assumed hole)",
                            text(e)
                        ));
                    }
                }
            }
        }
        let prem_args: Vec<&[Tok]> = calls
            .iter()
            .filter(|(n, _)| premises.iter().any(|p| p == n))
            .map(|(_, a)| *a)
            .collect();
        let mut distinct = false;
        for c in &conj {
            if let Some((l, r)) = sides(c, "==")
                && (is_d(l) || is_d(r))
            {
                bad.push(format!(
                    "states `{}`: the premises are witnessed at `{d}()`",
                    text(c)
                ));
            }
            if let Some((l, r)) = sides(c, "!=") {
                let other = if is_d(r) {
                    Some(l)
                } else if is_d(l) {
                    Some(r)
                } else {
                    None
                };
                if let Some(x) = other.and_then(root)
                    && prem_args.iter().any(|a| a.iter().any(|t| t.is_ident(x)))
                {
                    distinct = true;
                }
            }
        }
        if !distinct {
            bad.push(format!(
                "does not state `x != {d}()` as a top-level conjunct of its ensures, with x an argument of a premise call"
            ));
        }
        bad
    }

    fn check_witness(
        &self,
        f: &ParsedFile,
        w: &FnInfo,
        premises: &[String],
        out: &mut Vec<Diagnostic>,
    ) {
        let mut bad = self.form_problems(f, w);
        bad.extend(self.ensures_problems(w, premises));
        for msg in bad {
            out.push(
                Diagnostic::at(
                    &f.path,
                    w.line,
                    w.col,
                    format!(
                        "witness `{}` of theorem `{}` {msg}",
                        self.0.witness, self.0.theorem
                    ),
                )
                .help(format!(
                    "a free, fully checked `proof fn {}() ensures <each premise call>, x != {}()` with x an argument of a premise",
                    self.0.witness, self.0.distinct_from
                )),
            );
        }
    }

    /// Each `trusted` name is a row of the trust ledger and not also `assumed`.
    fn check_trusted(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let Some(l) = &self.0.trusted_ledger else {
            return;
        };
        if self.0.trusted.is_empty() {
            return;
        }
        let Some(ledger) = ctx.ledger(&l.path) else {
            out.push(Diagnostic::workspace(format!(
                "trust ledger `{}` (the rows of the `trusted` premises) is not in the workspace",
                l.path
            )));
            return;
        };
        let rows: BTreeSet<String> = l
            .columns
            .iter()
            .flat_map(|c| {
                ledger
                    .rows_with(&[c.as_str()])
                    .into_iter()
                    .filter_map(move |r| crate::ledger::backticked(r.cell(c)).into_iter().next())
            })
            .map(|n| n.split('(').next().unwrap_or(&n).trim().to_string())
            .collect();
        for n in &self.0.trusted {
            if self.0.assumed.contains(n) {
                out.push(Diagnostic::workspace(format!(
                    "premise `{n}` is both `assumed` (an open hole) and `trusted` (a permanent trusted fact)"
                )).help("keep it in one list: `assumed` until it is proved, or `trusted` with its ledger row"));
            }
            if !rows.contains(n) {
                out.push(Diagnostic::workspace(format!(
                    "trusted premise `{n}` is named by no row of the trust ledger `{}` (columns {})",
                    l.path,
                    l.columns.join(", ")
                )).help("a trusted premise needs its row in the trust ledger, reviewed like any trust change; until \
                         then it is an `assumed` hole"));
            }
        }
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
        self.check_trusted(ctx, out);
        let premises = match find(ctx, &self.0.theorem) {
            Ok((f, th)) => self.premises(f, th, out),
            Err(n) => {
                out.push(self.missing("theorem", &self.0.theorem, n));
                return;
            }
        };
        if premises.is_empty() {
            out.push(Diagnostic::workspace(format!(
                "theorem `{}` has no requires and the rule names no `premises`: there is nothing for witness `{}` to state",
                self.0.theorem, self.0.witness
            )).help("list the predicates the theorem's input carries in `premises`"));
            return;
        }
        match find(ctx, &self.0.witness) {
            Ok((f, w)) => self.check_witness(f, w, &premises, out),
            Err(n) => out.push(self.missing("witness", &self.0.witness, n)),
        }
    }
}

/// Whether an argument is an empty sequence literal: `seq![]`, `Seq::empty()` or `Seq::<T>::empty()` (any path
/// before `Seq`).
fn is_empty_seq(arg: &[Tok]) -> bool {
    let s: String = arg.iter().map(|t| t.text.as_str()).collect();
    if s == "seq![]" {
        return true;
    }
    let Some(i) = s.rfind("Seq::") else {
        return false;
    };
    let (path, rest) = s.split_at(i);
    (path.is_empty() || path.ends_with("::"))
        && (rest == "Seq::empty()" || (rest.starts_with("Seq::<") && rest.ends_with(">::empty()")))
}

/// Each `while`, `loop` or `for` of `body` with no `decreases` in its header (between the
/// keyword and the loop body's `{`): an exec witness must terminate, or its `ensures` is never
/// reached and states nothing.
fn loops_without_decreases(body: &[Tok]) -> Vec<String> {
    let mut bad = Vec::new();
    for (k, tok) in body.iter().enumerate() {
        if !(tok.is_ident("while") || tok.is_ident("loop") || tok.is_ident("for")) {
            continue;
        }
        let mut depth = 0usize;
        let mut decreases = false;
        for t in &body[k + 1..] {
            match t.kind {
                TokKind::Open if depth == 0 && t.text == "{" => break,
                TokKind::Open => depth += 1,
                TokKind::Close => depth = depth.saturating_sub(1),
                _ if depth == 0 && t.is_ident("decreases") => decreases = true,
                _ => {}
            }
        }
        if !decreases {
            bad.push(format!(
                "has a `{}` at line {} with no `decreases`: an exec witness must terminate",
                tok.text, tok.line
            ));
        }
    }
    bad
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str =
        "theorem = \"served\"\nwitness = \"lemma_witness\"\ndistinct_from = \"exact\"";

    const THEOREM: &str = "pub proof fn served<S: Rules>(sd: Deploy, recs: Seq<Rec>)\n\
        requires\n    deploy_ok::<S, Q>(sd),\n    &&& all_ranks(recs, sd.world)\n    &&& covered(sd.kset),\n\
        ensures served_ok(sd),\n{}\n";

    fn run(witness: &str) -> Vec<crate::Diagnostic> {
        let src = format!("verus! {{\n{THEOREM}{witness}\n}}\n");
        check_snippet("require_witness", CFG, &[("a/src/lib.rs", &src)]).unwrap()
    }

    #[test]
    fn a_premise_at_an_empty_sequence_is_refused_when_asked() {
        let theorem = "pub proof fn served(sd: Deploy)\n    requires deploy_ok(sd), signed_at(sd.programs), \
                       followers_named(0, sd.world, sd.followers),\n{}\n";
        let w = |ens: &str| {
            format!(
                "verus! {{\n{theorem}proof fn lemma_witness() -> (sd: Deploy)\n    ensures deploy_ok(sd), {ens}, sd.rho != exact(),\n{{ mk() }}\n}}\n"
            )
        };
        let base = format!("{CFG}\nrefuse_empty_seq = true\nempty_seq_ok = [\"followers_named\"]");
        let check = |cfg: &str, src: &str| {
            check_snippet("require_witness", cfg, &[("a/src/lib.rs", src)])
                .unwrap()
                .into_iter()
                .map(|d| d.message)
                .collect::<Vec<_>>()
        };
        for empty in [
            "Seq::empty()",
            "Seq::<ModelProgram>::empty()",
            "seq![]",
            "vstd::seq::Seq::<u8>::empty()",
        ] {
            let src = w(&format!(
                "signed_at({empty}), followers_named(0, 1, Seq::empty())"
            ));
            let d = check(&base, &src);
            assert_eq!(d.len(), 1, "{empty}: {d:#?}");
            assert!(
                d[0].contains("states premise `signed_at` at the empty sequence"),
                "{d:#?}"
            );
            // Off by default.
            assert_eq!(check(CFG, &src), Vec::<String>::new(), "{empty}");
        }
        // A real sequence passes; so does the allowed follower list at world 1.
        let ok = w("signed_at(seq![p0()]), followers_named(0, 1, Seq::empty())");
        assert_eq!(check(&base, &ok), Vec::<String>::new());
        // Not an empty literal: a call whose name only ends like one.
        let ok2 = w("signed_at(MySeq::empty()), followers_named(0, 1, Seq::empty())");
        assert_eq!(check(&base, &ok2), Vec::<String>::new());
    }

    #[test]
    fn exec_witness_only_when_enabled_and_terminating() {
        let ens = "ensures\n        deploy_ok::<Tp2, Req>(sd),\n        all_ranks(rs(), sd.world) && covered(sd.kset),\n        sd.rho != exact(),";
        let exec_cfg = format!("{CFG}\nexec = true");
        let check = |cfg: &str, w: &str| {
            let src = format!("verus! {{\n{THEOREM}{w}\n}}\n");
            check_snippet("require_witness", cfg, &[("a/src/lib.rs", &src)]).unwrap()
        };
        let plain = format!(
            "fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ let v = vec![1u8, 2]; build(v) }}"
        );
        // Off by default: an exec witness is refused.
        let d = check(CFG, &plain);
        assert!(
            d.iter().any(|x| x.message.contains("not a `proof fn`")),
            "{d:#?}"
        );
        // Enabled: an exec fn, and a proof fn, pass.
        assert_eq!(check(&exec_cfg, &plain), []);
        let exec_kw = plain.replacen("fn lemma_witness", "exec fn lemma_witness", 1);
        assert_eq!(check(&exec_cfg, &exec_kw), []);
        let proof =
            format!("proof fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ lemma_build() }}");
        assert_eq!(check(&exec_cfg, &proof), []);
        // A loop with decreases passes; one without is refused, whichever kind.
        let ok_loop = format!(
            "fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ let mut i = 0; while i < 2\n invariant i <= 2,\n decreases 2 - i,\n {{ i += 1; }} build(i) }}"
        );
        assert_eq!(check(&exec_cfg, &ok_loop), []);
        for bad_loop in [
            "let mut i = 0; while i < 2 { i += 1; } build(i)",
            "loop { if done() { break; } } build(0)",
            "for i in iter(f(x)) { g(i); } build(0)",
        ] {
            let w = format!("fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ {bad_loop} }}");
            let d = check(&exec_cfg, &w);
            assert!(
                d.iter().any(|x| x.message.contains("with no `decreases`")),
                "{bad_loop}: {d:#?}"
            );
        }
        // The other form rules still hold for an exec witness.
        let req = format!(
            "fn lemma_witness(n: u8) -> (sd: Deploy)\n    requires n > 0,\n    {ens}\n{{ build(n) }}"
        );
        let d = check(&exec_cfg, &req);
        assert!(
            d.iter().any(|x| x.message.contains("has parameters")),
            "{d:#?}"
        );
        assert!(
            d.iter().any(|x| x.message.contains("has requires")),
            "{d:#?}"
        );
        let ext = format!(
            "#[verifier::external_body]\nfn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ build(0) }}"
        );
        let d = check(&exec_cfg, &ext);
        assert!(
            d.iter()
                .any(|x| x.message.contains("verifier::external_body")),
            "{d:#?}"
        );
        let implied = "fn lemma_witness() -> (sd: Deploy)\n    ensures sd.ok() ==> deploy_ok::<Tp2, Req>(sd), all_ranks(rs(), sd.world), covered(sd.kset), sd.rho != exact(),\n{ build(0) }";
        let d = check(&exec_cfg, implied);
        assert!(
            d.iter()
                .any(|x| x.message.contains("does not state premise `deploy_ok(..)`")),
            "{d:#?}"
        );
    }

    #[test]
    fn concrete_witness_passes() {
        let d = run(
            "proof fn lemma_witness() -> (sd: Deploy)\n    ensures\n        deploy_ok::<Tp2, Req>(sd),\n        all_ranks(seq![r0(), r1()], sd.world) && covered(sd.kset),\n        sd.rho != exact(),\n{ lemma_build() }",
        );
        assert!(d.is_empty(), "{d:#?}");
        let d = run(
            "proof fn lemma_witness()\n    ensures exists|sd: Deploy<A, B>| (deploy_ok::<Tp2, Req>(sd) && all_ranks(rs(), sd.world)) && covered(sd.kset) && rel::exact() != sd.d.rho,\n{ lemma_build() }",
        );
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn exact_family_is_refused() {
        let d = run(
            "proof fn lemma_witness() -> (sd: Deploy)\n    ensures deploy_ok::<Tp2, Req>(sd), all_ranks(rs(), sd.world), covered(sd.kset), sd.rho == exact(),\n{ lemma_build() }",
        );
        assert!(
            d.iter()
                .any(|x| x.message.contains("witnessed at `exact()`")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|x| x.message.contains("does not state `x != exact()`")),
            "{d:#?}"
        );
        // A premise of a value built from the exact family, beside an unrelated distinct fact.
        let d = run(
            "proof fn lemma_witness() -> (sd: Deploy)\n    ensures deploy_ok::<Tp2, Req>(with(exact())), all_ranks(rs(), sd.world), covered(sd.kset), sd.rho != exact(),\n{ lemma_build() }",
        );
        assert!(
            d.iter().any(|x| x.message.contains("built from `exact`")),
            "{d:#?}"
        );
        // The distinct fact about a value no premise reads.
        let d = run(
            "proof fn lemma_witness() -> (sd: Deploy)\n    ensures deploy_ok::<Tp2, Req>(sd), all_ranks(rs(), sd.world), covered(sd.kset), other().rho != exact(),\n{ lemma_build() }",
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.contains("does not state `x != exact()`"),
            "{d:#?}"
        );
    }

    #[test]
    fn trusted_or_assumed_witness_is_refused() {
        let ens = "ensures deploy_ok::<Tp2, Req>(sd), all_ranks(rs(), sd.world), covered(sd.kset), sd.rho != exact(),";
        let d = run(&format!(
            "#[verifier::external_body]\nproof fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ unimplemented!() }}"
        ));
        assert!(
            d.iter()
                .any(|x| x.message.contains("verifier::external_body")),
            "{d:#?}"
        );
        let d = run(&format!(
            "proof fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ admit(); }}"
        ));
        assert!(
            d.iter().any(|x| x.message.contains("calls `admit`")),
            "{d:#?}"
        );
        let d = run(&format!(
            "proof fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ let x = mk(); assume(x.ok()); x }}"
        ));
        assert!(
            d.iter().any(|x| x.message.contains("calls `assume`")),
            "{d:#?}"
        );
        let d = run(&format!(
            "axiom fn lemma_witness() -> (sd: Deploy)\n    {ens}\n{{ mk() }}"
        ));
        assert!(
            d.iter().any(|x| x.message.contains("not a `proof fn`")),
            "{d:#?}"
        );
        let d = run(&format!(
            "proof fn lemma_witness(t: Tok) -> (sd: Deploy)\n    requires t.ok(),\n    {ens}\n{{ mk() }}"
        ));
        assert!(
            d.iter().any(|x| x.message.contains("has parameters")),
            "{d:#?}"
        );
        assert!(
            d.iter().any(|x| x.message.contains("has requires")),
            "{d:#?}"
        );
        let d = run(&format!(
            "proof fn lemma_witness<B: Bad>() -> (sd: Deploy)\n    {ens}\n{{ B::boom() }}"
        ));
        assert!(
            d.iter().any(|x| x.message.contains("type parameters")),
            "{d:#?}"
        );
    }

    #[test]
    fn assumed_premise_may_be_required() {
        let cfg = format!("{CFG}\nassumed = [\"exp_facts\"]");
        let theorem =
            "pub proof fn served(sd: Deploy)\n    requires exp_facts(), deploy_ok(sd),\n{}\n";
        let ok = format!(
            "verus! {{\n{theorem}proof fn lemma_witness() -> (sd: Deploy)\n    requires exp_facts(),\n    ensures deploy_ok(sd), sd.rho != exact(),\n{{ mk() }}\n}}\n"
        );
        let d = check_snippet("require_witness", &cfg, &[("a/src/lib.rs", &ok)]).unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // Without the `assumed` entry the same witness is refused.
        let d = check_snippet("require_witness", CFG, &[("a/src/lib.rs", &ok)]).unwrap();
        assert!(
            d.iter().any(|x| x.message.contains("has requires")),
            "{d:#?}"
        );
        // Any other requires conjunct is still refused.
        let other = format!(
            "verus! {{\n{theorem}proof fn lemma_witness() -> (sd: Deploy)\n    requires exp_facts(), sd.ok(),\n    ensures deploy_ok(sd), sd.rho != exact(),\n{{ mk() }}\n}}\n"
        );
        let d = check_snippet("require_witness", &cfg, &[("a/src/lib.rs", &other)]).unwrap();
        assert!(
            d.iter().any(|x| x.message.contains("has requires")
                && x.message.contains("but the rule's `assumed` (exp_facts)")),
            "{d:#?}"
        );
        let other = format!(
            "verus! {{\n{theorem}proof fn lemma_witness() -> (sd: Deploy)\n    requires lowering_laws(),\n    ensures deploy_ok(sd), sd.rho != exact(),\n{{ mk() }}\n}}\n"
        );
        let d = check_snippet("require_witness", &cfg, &[("a/src/lib.rs", &other)]).unwrap();
        assert!(
            d.iter().any(|x| x.message.contains("has requires")),
            "{d:#?}"
        );
    }

    #[test]
    fn premise_under_an_implication_does_not_count() {
        let d = run(
            "proof fn lemma_witness() -> (sd: Deploy)\n    ensures sd.rho != exact(), sd.ok() ==> deploy_ok::<Tp2, Req>(sd), all_ranks(rs(), sd.world) || false, covered(sd.kset),\n{ mk() }",
        );
        assert!(
            d.iter()
                .any(|x| x.message.contains("premise `deploy_ok(..)`")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|x| x.message.contains("premise `all_ranks(..)`")),
            "{d:#?}"
        );
        assert!(
            !d.iter()
                .any(|x| x.message.contains("premise `covered(..)`")),
            "{d:#?}"
        );
    }

    #[test]
    fn missing_witness_or_theorem_is_a_finding() {
        let d = run("proof fn lemma_other() ensures true {}");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("witness `lemma_witness` of theorem `served` is not defined"),
            "{d:#?}"
        );
        let d = check_snippet(
            "require_witness",
            CFG,
            &[(
                "a/src/lib.rs",
                "verus! { proof fn lemma_witness() ensures true {} }",
            )],
        )
        .unwrap();
        assert!(
            d[0].message.contains("theorem `served` is not defined"),
            "{d:#?}"
        );
    }

    #[test]
    fn unnamed_theorem_premise_is_a_finding() {
        let src = "verus! {\npub proof fn served(sd: Deploy)\n    requires sd.rho == exact(), deploy_ok(sd),\n{}\n\
            proof fn lemma_witness() -> (sd: Deploy) ensures deploy_ok(sd), sd.rho != exact(), { mk() }\n}\n";
        let d = check_snippet("require_witness", CFG, &[("a/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("requires conjunct `sd.rho==exact()` is not a call"),
            "{d:#?}"
        );
    }

    #[test]
    fn implication_in_theorem_requires_is_a_finding() {
        let src = "verus! {\npub proof fn served(sd: Deploy)\n    requires deploy_ok(sd), sd.big() ==> covered(sd),\n{}\n\
            proof fn lemma_witness() -> (sd: Deploy) ensures deploy_ok(sd), sd.rho != exact(), { mk() }\n}\n";
        let d = check_snippet("require_witness", CFG, &[("a/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("has a top-level `==>`"), "{d:#?}");
    }

    #[test]
    fn trusted_premises_need_a_ledger_row_and_are_not_holes() {
        let ledger = "| Premise | What it assumes |\n| --- | --- |\n| `exp_facts()` | the exponential's laws |\n";
        let theorem =
            "pub proof fn served(sd: Deploy)\n    requires exp_facts(), deploy_ok(sd),\n{}\n";
        let ok = format!(
            "verus! {{\n{theorem}proof fn lemma_witness() -> (sd: Deploy)\n    requires exp_facts(),\n    ensures deploy_ok(sd), sd.rho != exact(),\n{{ mk() }}\n}}\n"
        );
        let cfg = format!(
            "{CFG}\ntrusted = [\"exp_facts\"]\ntrusted_ledger = {{ path = \"docs/trust.md\", columns = [\"Premise\"] }}"
        );
        let files = [("a/src/lib.rs", ok.as_str()), ("docs/trust.md", ledger)];
        let d = check_snippet("require_witness", &cfg, &files).unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // Negative control: a trusted name the ledger does not hold.
        let cfg2 = cfg.replace(
            "trusted = [\"exp_facts\"]",
            "trusted = [\"exp_facts\", \"lowering_laws\"]",
        );
        let d = check_snippet("require_witness", &cfg2, &files).unwrap();
        assert!(
            d.iter().any(|x| x
                .message
                .contains("trusted premise `lowering_laws` is named by no row")),
            "{d:#?}"
        );
        // A name in both lists is refused; a missing ledger file is refused.
        let both = format!("{cfg}\nassumed = [\"exp_facts\"]");
        let d = check_snippet("require_witness", &both, &files).unwrap();
        assert!(
            d.iter().any(|x| x.message.contains("both `assumed`")),
            "{d:#?}"
        );
        let d = check_snippet("require_witness", &cfg, &files[..1]).unwrap();
        assert!(
            d.iter()
                .any(|x| x.message.contains("is not in the workspace")),
            "{d:#?}"
        );
        // `trusted` without a ledger is a configuration error.
        assert!(
            check_snippet(
                "require_witness",
                &format!("{CFG}\ntrusted = [\"exp_facts\"]"),
                &files
            )
            .is_err()
        );
    }

    #[test]
    fn a_name_mentioned_after_a_rows_leading_name_is_not_a_row() {
        let ledger = "| Premise | What it assumes |\n| --- | --- |\n| `exp_facts()` (read by `hole_land`) | laws |\n";
        let theorem =
            "pub proof fn served(sd: Deploy)\n    requires hole_land(), deploy_ok(sd),\n{}\n";
        let w = format!(
            "verus! {{\n{theorem}proof fn lemma_witness() -> (sd: Deploy)\n    requires hole_land(),\n    ensures deploy_ok(sd), sd.rho != exact(),\n{{ mk() }}\n}}\n"
        );
        let cfg = format!(
            "{CFG}\ntrusted = [\"hole_land\"]\ntrusted_ledger = {{ path = \"docs/trust.md\", columns = [\"Premise\"] }}"
        );
        let d = check_snippet(
            "require_witness",
            &cfg,
            &[("a/src/lib.rs", w.as_str()), ("docs/trust.md", ledger)],
        )
        .unwrap();
        assert!(
            d.iter().any(|x| x
                .message
                .contains("trusted premise `hole_land` is named by no row")),
            "{d:#?}"
        );
    }
}
