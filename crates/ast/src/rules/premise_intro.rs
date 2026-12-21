//! Rule `proof_reachable`'s derived "premise intro" category (`premise_intros = true`): the token
//! shapes it reads. A premise is a spec function a `require_witness` rule's `premises` names, or a
//! top-level conjunct of one (closed under conjuncts); an intro of premise `P` is a proof function
//! whose `ensures` is `P(params)` or `A ==> P(params)`, where:
//!
//! * `P` is a premise defined in the lemma's own file (where its closed body is visible);
//! * the call's arguments are the lemma's own parameters, each a bare name, all of them, in order,
//!   and a turbofish, when written, lists the lemma's type parameters in order;
//! * `A` names no premise: a lemma that reads one premise off another is an elimination.
//!
//! The graph side (who reaches the intro) is in `planted_controls_reached::Rule::check_proof`.

use crate::parse::{FnInfo, Tok, TokKind};
use std::collections::HashSet;

/// Index of the matching close of the group opened at `open`.
fn group_end(toks: &[Tok], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Index of the `>` closing the turbofish `<` at `open` (angle brackets are punctuation, not
/// groups); delimiter groups inside are skipped.
fn angle_end(toks: &[Tok], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = open;
    while i < toks.len() {
        let t = &toks[i];
        if t.kind == TokKind::Open {
            i = group_end(toks, i)?;
        } else if t.is_punct("<") {
            depth += 1;
        } else if t.is_punct(">") && !(i > 0 && toks[i - 1].is_punct("-")) {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

/// Start of every top-level occurrence of the operator `pat`, one punctuation character per piece
/// (`==>` is `=`, `=`, `>`, joined), not inside a longer operator (`<==>`); groups are skipped.
fn top_level(toks: &[Tok], pat: &[&str]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if toks[i].kind == TokKind::Open {
            match group_end(toks, i) {
                Some(e) => i = e + 1,
                None => return out,
            }
            continue;
        }
        let hit = pat.len() <= toks.len() - i
            && pat.iter().enumerate().all(|(k, p)| {
                toks[i + k].is_punct(p)
                    && (k + 1 == pat.len()
                        || matches!(toks[i + k].kind, TokKind::Punct { joint: true }))
            })
            && !(i > 0 && matches!(toks[i - 1].kind, TokKind::Punct { joint: true }));
        if hit {
            out.push(i);
            i += pat.len();
        } else {
            i += 1;
        }
    }
    out
}

/// Split at top-level `,` (a trailing comma leaves no empty last piece).
fn commas(toks: &[Tok]) -> Vec<&[Tok]> {
    let mut out = Vec::new();
    let mut from = 0;
    for at in top_level(toks, &[","]) {
        out.push(&toks[from..at]);
        from = at + 1;
    }
    if from < toks.len() {
        out.push(&toks[from..]);
    }
    out
}

/// A call written as exactly `a::b::f(..)` or `f::<T, U>(..)`: the callee's name, the turbofish's
/// pieces and the argument pieces.
pub(crate) struct Call<'t> {
    pub name: &'t str,
    pub turbofish: Option<Vec<&'t [Tok]>>,
    pub args: Vec<&'t [Tok]>,
}

/// `toks` as exactly one call, or `None`.
pub(crate) fn as_call(toks: &[Tok]) -> Option<Call<'_>> {
    let mut i = 0;
    let mut name = None;
    let mut turbofish = None;
    loop {
        let t = toks.get(i)?;
        if t.kind != TokKind::Ident {
            return None;
        }
        name = Some(t.text.as_str());
        i += 1;
        if toks.get(i).is_some_and(|t| t.is_punct(":"))
            && toks.get(i + 1).is_some_and(|t| t.is_punct(":"))
        {
            i += 2;
            if toks.get(i).is_some_and(|t| t.is_punct("<")) {
                let end = angle_end(toks, i)?;
                turbofish = Some(commas(&toks[i + 1..end]));
                i = end + 1;
                break;
            }
            continue;
        }
        break;
    }
    toks.get(i).filter(|t| t.is_punct("("))?;
    let end = group_end(toks, i)?;
    if end + 1 != toks.len() {
        return None;
    }
    Some(Call {
        name: name?,
        turbofish,
        args: commas(&toks[i + 1..end]),
    })
}

/// The names of a spec function body's top-level conjuncts that are exactly one call: the body
/// split at top-level `&&&` and `&&` (a leading `&&&` leaves an empty first piece, skipped).
pub(crate) fn conjunct_calls(body: &[Tok]) -> Vec<&str> {
    let mut cuts: Vec<(usize, usize)> = top_level(body, &["&", "&", "&"])
        .into_iter()
        .map(|a| (a, 3))
        .collect();
    let triple: HashSet<usize> = cuts.iter().flat_map(|&(a, _)| [a, a + 1, a + 2]).collect();
    cuts.extend(
        top_level(body, &["&", "&"])
            .into_iter()
            .filter(|a| !triple.contains(a))
            .map(|a| (a, 2)),
    );
    cuts.sort_unstable();
    let mut out = Vec::new();
    let mut from = 0;
    for (at, len) in cuts.into_iter().chain(std::iter::once((body.len(), 0))) {
        if let Some(c) = as_call(&body[from..at]) {
            out.push(c.name);
        }
        from = at + len;
    }
    out
}

/// The premise lemma `info` introduces (see the module docs), given the premise names and the
/// names of the spec functions with a body its own file defines.
pub(crate) fn intro_premise<'p>(
    info: &FnInfo,
    premises: &'p HashSet<String>,
    own_specs: &HashSet<&str>,
) -> Option<&'p str> {
    let mut ens: &[Tok] = &info.ensures;
    if ens.last().is_some_and(|t| t.is_punct(",")) {
        ens = &ens[..ens.len() - 1];
    }
    if ens.is_empty() || !top_level(ens, &[","]).is_empty() {
        return None;
    }
    let (ante, concl): (&[Tok], &[Tok]) = match top_level(ens, &["=", "=", ">"]).first() {
        Some(&at) => (&ens[..at], &ens[at + 3..]),
        None => (&[], ens),
    };
    let call = as_call(concl)?;
    let premise = premises.get(call.name)?;
    if !own_specs.contains(call.name)
        || ante
            .iter()
            .any(|t| t.kind == TokKind::Ident && premises.contains(&t.text))
    {
        return None;
    }
    let bare = |pieces: &[&[Tok]]| -> Option<Vec<String>> {
        pieces
            .iter()
            .map(|p| match p {
                [t] if t.kind == TokKind::Ident => Some(t.text.clone()),
                _ => None,
            })
            .collect()
    };
    let params: Option<Vec<String>> = info.params.iter().map(|p| p.name.clone()).collect();
    if bare(&call.args)? != params? {
        return None;
    }
    if let Some(tf) = &call.turbofish
        && bare(tf)? != info.type_params
    {
        return None;
    }
    Some(premise.as_str())
}
