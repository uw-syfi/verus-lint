//! Syntactic tautologies in `ensures` clauses, for `no_trivial_spec_body`'s
//! `tautological_ensures`.
//!
//! Every `ensures` keyword that starts a clause list (functions, loops, closures) is read up to
//! the next clause keyword, `;` or the body's brace, split on top-level commas, and each clause is
//! judged: `true`, `X == X` (also `===`, `=~=`, `=~~=`, `<=`, `>=`), `X ==> X`, `X <==> X`, and
//! any of these as the conclusion of an implication, under a quantifier or trigger, as a
//! conjunct, or as a disjunct (a disjunction with a trivial disjunct is trivial; a conjunction
//! inside a disjunction only when every conjunct is). Operator precedence follows Verus, lowest
//! first: `&&&`, `|||`, `==>`/`<==>`, `||`, `&&`.

use crate::parse::{Tok, TokKind};

const END_KEYWORDS: [&str; 12] = [
    "requires",
    "ensures",
    "decreases",
    "recommends",
    "opens_invariants",
    "no_unwind",
    "default_ensures",
    "invariant",
    "invariant_except_break",
    "returns",
    "unwind",
    "where",
];
const PREV_NON_CLAUSE: [&str; 12] = [
    ".", "let", "mut", "ref", "fn", "struct", "enum", "type", "const", "static", "mod", "use",
];
const NEXT_NON_CLAUSE: [&str; 8] = [":", "=", ";", ")", "]", "}", ".", ","];

/// A trivial clause: why, and where.
pub struct Finding {
    /// `trivial tautology `X == X``, `trivial `ensures true``.
    pub reason: String,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

const fn open(t: &Tok) -> bool {
    matches!(t.kind, TokKind::Open)
}
const fn close(t: &Tok) -> bool {
    matches!(t.kind, TokKind::Close)
}
fn is(t: &Tok, s: &str) -> bool {
    t.text == s
}
fn angle_open(t: &Tok) -> bool {
    open(t) || (matches!(t.kind, TokKind::Punct { .. }) && t.text == "<")
}
fn angle_close(t: &Tok) -> bool {
    close(t) || (matches!(t.kind, TokKind::Punct { .. }) && t.text == ">")
}

fn match_delim(toks: &[Tok], start: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(start) {
        if open(t) {
            depth += 1;
        } else if close(t) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// Tokens compared for equality: kind (identifier, literal, punctuation) and text.
fn key(toks: &[Tok]) -> Vec<(u8, &str)> {
    toks.iter()
        .map(|t| {
            let k = match t.kind {
                TokKind::Ident => 0,
                TokKind::Literal => 1,
                _ => 2,
            };
            (k, t.text.as_str())
        })
        .collect()
}

fn strip_outer(mut toks: &[Tok]) -> &[Tok] {
    while toks.len() >= 2
        && (is(&toks[0], "(") || is(&toks[0], "{"))
        && match_delim(toks, 0) == Some(toks.len() - 1)
    {
        toks = &toks[1..toks.len() - 1];
    }
    toks
}

/// After a quantifier's `|`: the index just past the closing `|` of its binder.
fn skip_binder(toks: &[Tok], mut i: usize) -> Option<usize> {
    let mut depth = 0usize;
    while i < toks.len() {
        let t = &toks[i];
        if angle_open(t) {
            depth += 1;
        } else if angle_close(t) {
            depth = depth.saturating_sub(1);
        } else if is(t, "|") && depth == 0 {
            return Some(i + 1);
        }
        i += 1;
    }
    None
}

fn split_clauses(toks: &[Tok]) -> Vec<&[Tok]> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut depth = 0usize;
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        if depth == 0
            && t.kind == TokKind::Ident
            && ["forall", "exists", "choose"].contains(&t.text.as_str())
            && toks.get(i + 1).is_some_and(|n| is(n, "|"))
        {
            i = skip_binder(toks, i + 2).unwrap_or(toks.len());
            continue;
        }
        if open(t) {
            depth += 1;
        } else if close(t) {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && is(t, ",") {
            if i > start {
                parts.push(&toks[start..i]);
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < toks.len() {
        parts.push(&toks[start..]);
    }
    parts
}

/// Split on a top-level run of exactly `width` `ch` characters (`&&&`, `||`).
fn split_op<'a>(toks: &'a [Tok], ch: &str, width: usize) -> Vec<&'a [Tok]> {
    let toks = strip_outer(toks);
    let mut parts = Vec::new();
    let mut start = 0;
    let mut depth = 0usize;
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        if open(t) {
            depth += 1;
        } else if close(t) {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && is(t, ch) {
            let run = toks[i..].iter().take_while(|x| is(x, ch)).count();
            if run == width {
                if i > start {
                    parts.push(&toks[start..i]);
                }
                i += run;
                start = i;
                continue;
            }
            i += run;
            continue;
        }
        i += 1;
    }
    if start < toks.len() {
        parts.push(&toks[start..]);
    }
    parts
}

fn found(reason: impl Into<String>, t: &Tok) -> Option<Finding> {
    Some(Finding {
        reason: reason.into(),
        line: t.line,
        col: t.col,
    })
}

/// Judge one layered operator level (`&&&`/`&&` conjunction, or `|||`/`||` disjunction).
fn conj(parts: &[&[Tok]], inside_disj: bool) -> Option<Finding> {
    if inside_disj {
        let mut rs = parts.iter().map(|c| check(c, true));
        let first = rs.next()?;
        return if first.is_some() && rs.all(|r| r.is_some()) {
            first
        } else {
            None
        };
    }
    parts.iter().find_map(|c| check(c, false))
}

/// `Some` if `toks` is a syntactic tautology.
#[allow(
    clippy::too_many_lines,
    reason = "one function per precedence ladder keeps the order readable"
)]
fn check(toks: &[Tok], inside_disj: bool) -> Option<Finding> {
    let toks = strip_outer(toks);
    if toks.is_empty() {
        return None;
    }
    if toks.len() >= 3
        && toks[0].kind == TokKind::Ident
        && (is(&toks[0], "forall") || is(&toks[0], "exists"))
        && is(&toks[1], "|")
        && let Some(after) = skip_binder(toks, 2)
    {
        return check(&toks[after..], inside_disj);
    }
    if toks.len() >= 2
        && is(&toks[0], "#")
        && is(&toks[1], "[")
        && let Some(end) = match_delim(toks, 1)
    {
        return check(&toks[end + 1..], inside_disj);
    }
    let conjs3 = split_op(toks, "&", 3);
    if conjs3.len() > 1 || (conjs3.len() == 1 && conjs3[0].len() < toks.len()) {
        return conj(&conjs3, inside_disj);
    }
    let disjs3 = split_op(toks, "|", 3);
    if disjs3.len() > 1 || (disjs3.len() == 1 && disjs3[0].len() < toks.len()) {
        return disjs3.iter().find_map(|d| check(d, true));
    }
    let mut depth = 0usize;
    for i in 0..toks.len() {
        let t = &toks[i];
        if open(t) {
            depth += 1;
        } else if close(t) {
            depth = depth.saturating_sub(1);
        } else if depth == 0
            && is(t, "=")
            && i + 2 < toks.len()
            && is(&toks[i + 1], "=")
            && is(&toks[i + 2], ">")
        {
            let rhs = key(strip_outer(&toks[i + 3..]));
            if i > 0 && is(&toks[i - 1], "<") {
                let lhs = key(strip_outer(&toks[..i - 1]));
                return (!lhs.is_empty() && lhs == rhs)
                    .then(|| found("trivial tautology `X <==> X`", t))
                    .flatten();
            }
            let lhs = key(strip_outer(&toks[..i]));
            if !lhs.is_empty() && lhs == rhs {
                return found("trivial tautology `X ==> X`", t);
            }
            return check(&toks[i + 3..], inside_disj);
        }
    }
    let disjs2 = split_op(toks, "|", 2);
    if disjs2.len() > 1 {
        return disjs2.iter().find_map(|d| check(d, true));
    }
    let conjs2 = split_op(toks, "&", 2);
    if conjs2.len() > 1 {
        return conj(&conjs2, inside_disj);
    }
    if toks.len() == 1 && toks[0].is_ident("true") {
        return found("trivial `ensures true`", &toks[0]);
    }
    // A single top-level reflexive relation.
    let mut rel: Vec<(usize, usize, &str)> = Vec::new();
    let mut depth = 0usize;
    let n = toks.len();
    let at = |k: usize, s: &str| k < n && is(&toks[k], s);
    let mut i = 0;
    while i < n {
        let t = &toks[i];
        if open(t) {
            depth += 1;
        } else if close(t) {
            depth = depth.saturating_sub(1);
        } else if depth == 0 {
            let prev = if i > 0 { toks[i - 1].text.as_str() } else { "" };
            if is(t, "=") && !["!", "<", ">", "="].contains(&prev) {
                let op = if at(i + 1, "~") && at(i + 2, "~") && at(i + 3, "=") {
                    Some((4, "=~~="))
                } else if at(i + 1, "=") && at(i + 2, "=") {
                    Some((3, "==="))
                } else if at(i + 1, "~") && at(i + 2, "=") {
                    Some((3, "=~="))
                } else if at(i + 1, "=") && !(at(i + 2, ">") || at(i + 2, "=")) {
                    Some((2, "=="))
                } else {
                    None
                };
                if let Some((len, op)) = op {
                    rel.push((i, len, op));
                    i += len;
                    continue;
                }
            } else if (is(t, "<") || is(t, ">"))
                && at(i + 1, "=")
                && !(at(i + 2, "=") || at(i + 2, ">"))
            {
                rel.push((i, 2, if is(t, "<") { "<=" } else { ">=" }));
                i += 2;
                continue;
            }
        }
        i += 1;
    }
    if let [(idx, len, op)] = rel.as_slice() {
        let lhs = key(strip_outer(&toks[..*idx]));
        let rhs = key(strip_outer(&toks[idx + len..]));
        if !lhs.is_empty() && lhs == rhs {
            return found(format!("trivial tautology `X {op} X`"), &toks[*idx]);
        }
    }
    None
}

/// Does the `{` at `toks[j]` open an expression block inside the clause list (not the body)?
fn expr_brace(toks: &[Tok], j: usize, pending: usize) -> bool {
    if pending > 0 {
        return true;
    }
    if j == 0 {
        return false;
    }
    let prev = &toks[j - 1];
    if ["|", "&", "!", "(", "[", "=", ":", "<"].contains(&prev.text.as_str()) {
        return true;
    }
    if is(prev, ">") && j >= 2 && is(&toks[j - 2], "=") {
        return true;
    }
    prev.kind == TokKind::Ident && ["else", "match", "if", "ensures"].contains(&prev.text.as_str())
}

/// Every trivial `ensures` clause in a file's tokens.
pub fn trivial_ensures(toks: &[Tok]) -> Vec<Finding> {
    let mut out = Vec::new();
    let n = toks.len();
    let mut i = 0;
    while i < n {
        if !toks[i].is_ident("ensures") {
            i += 1;
            continue;
        }
        let prev = if i > 0 { toks[i - 1].text.as_str() } else { "" };
        let next = toks.get(i + 1).map_or("", |t| t.text.as_str());
        if PREV_NON_CLAUSE.contains(&prev) || NEXT_NON_CLAUSE.contains(&next) {
            i += 1;
            continue;
        }
        let mut j = i + 1;
        let mut depth = 0usize;
        let mut pending = 0usize;
        while j < n {
            let t = &toks[j];
            if depth == 0 {
                if is(t, ";")
                    || (t.kind == TokKind::Ident && END_KEYWORDS.contains(&t.text.as_str()))
                {
                    break;
                }
                if t.is_ident("if") || t.is_ident("match") {
                    pending += 1;
                } else if is(t, "{") {
                    if !expr_brace(toks, j, pending) {
                        break;
                    }
                    pending = pending.saturating_sub(1);
                }
            }
            if open(t) {
                depth += 1;
            } else if close(t) {
                depth = depth.saturating_sub(1);
            }
            j += 1;
        }
        out.extend(
            split_clauses(&toks[i + 1..j])
                .into_iter()
                .filter_map(|c| check(c, false)),
        );
        i = j;
    }
    out
}
