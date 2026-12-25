//! Rule `proof_reachable`'s derived "premise intro" category (`premise_intros = true`): the token
//! shapes it reads. A premise is a spec function a `require_witness` rule's `premises` names, or a
//! top-level conjunct of one (closed under conjuncts); an intro of premise `P` is a proof function
//! whose `ensures` is `P(params)` or `A ==> P(params)`, where:
//!
//! * `P` is a premise defined in the lemma's own file (where its closed body is visible);
//! * the call's arguments are the lemma's own parameters, each a bare name, all of them, in order,
//!   and a turbofish, when written, lists the lemma's type parameters in order;
//! * `A` names neither `P` nor a premise `P` is a conjunct of: a lemma that reads `P` off a
//!   premise holding it is an elimination. (`A` may name `P`'s own conjuncts: an intro builds a
//!   conjunction from its parts.)
//!
//! The graph side (who reaches the intro) is in `planted_controls_reached::Rule::check_proof`.

use crate::parse::{FnInfo, Tok, TokKind};
use std::collections::{HashMap, HashSet};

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
/// (`==>` is `=`, `=`, `>`, joined), not inside a longer operator (`<==>`); groups and turbofish
/// type arguments are skipped.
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
        // A turbofish's type arguments (`f::<A, B>`) are no top-level operands.
        if toks[i].is_punct("<") && i >= 2 && toks[i - 1].is_punct(":") && toks[i - 2].is_punct(":")
        {
            match angle_end(toks, i) {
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
pub struct Call<'t> {
    pub name: &'t str,
    pub turbofish: Option<Vec<&'t [Tok]>>,
    pub args: Vec<&'t [Tok]>,
}

/// `toks` as exactly one call, or `None`.
pub fn as_call(toks: &[Tok]) -> Option<Call<'_>> {
    let mut i = 0;
    let mut name;
    let mut turbofish = None;
    loop {
        let t = toks.get(i)?;
        if t.kind != TokKind::Ident {
            return None;
        }
        name = t.text.as_str();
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
        name,
        turbofish,
        args: commas(&toks[i + 1..end]),
    })
}

/// Is `toks` no plain conjunction at top level: a quantifier, closure, `let`, `if` or `match`
/// (whose scope runs to the end, taking later `&&` in), or an operator binding looser than `&&`
/// or written with `=` (`==>`, `<==>`, `||`, `==`)? Conservative: such a piece is not split.
fn binds_or_compares(toks: &[Tok]) -> bool {
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        if t.kind == TokKind::Open {
            match group_end(toks, i) {
                Some(e) => i = e + 1,
                None => return true,
            }
            continue;
        }
        if t.is_punct("|")
            || t.is_punct("=")
            || ["forall", "exists", "choose", "let", "if", "match"]
                .iter()
                .any(|k| t.is_ident(k))
        {
            return true;
        }
        i += 1;
    }
    false
}

/// `toks` cut at the given operator starts, each `len` long.
fn cut<'t>(toks: &'t [Tok], at: &[usize], len: usize) -> Vec<&'t [Tok]> {
    let mut out = Vec::new();
    let mut from = 0;
    for &a in at {
        out.push(&toks[from..a]);
        from = a + len;
    }
    out.push(&toks[from..]);
    out
}

/// The names of a spec function body's top-level conjuncts that are exactly one call: the body
/// cut at top-level `&&&` bullets, and a bullet that is a plain conjunction cut again at `&&`.
pub fn conjunct_calls(body: &[Tok]) -> Vec<&str> {
    let mut out = Vec::new();
    for bullet in cut(body, &top_level(body, &["&", "&", "&"]), 3) {
        let pieces = if binds_or_compares(bullet) {
            vec![bullet]
        } else {
            cut(bullet, &top_level(bullet, &["&", "&"]), 2)
        };
        out.extend(pieces.into_iter().filter_map(as_call).map(|c| c.name));
    }
    out
}

/// The premise lemma `info` introduces (see the module docs), given each premise with the
/// premises holding it (itself and those it is a conjunct of, transitively) and the names of the
/// spec functions with a body its own file defines.
pub fn intro_premise<'p>(
    info: &FnInfo,
    premises: &'p HashMap<String, HashSet<String>>,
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
    let (premise, holders) = premises.get_key_value(call.name)?;
    if !own_specs.contains(call.name)
        || ante
            .iter()
            .any(|t| t.kind == TokKind::Ident && holders.contains(t.text.as_str()))
    {
        return None;
    }
    let bare = |pieces: &[&[Tok]]| -> Option<Vec<String>> {
        pieces
            .iter()
            .map(|p| match p {
                [t] if t.kind == TokKind::Ident => Some(t.text.to_string()),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::ParsedFile;

    /// Coral's shapes: a bulleted bundle with turbofish conjuncts, premises whose bodies are
    /// quantifiers over `&&` chains, intros with a parenthesized quantifier antecedent.
    const SRC: &str = "verus! {\n\
        pub closed spec fn served<D: Dec, L: Run>(sp: Sp, dag: Dag) -> bool {\n    \
            &&& mem_empty::<L>(dag)\n    &&& sampler::<D, L>(sp, dag)\n}\n\
        pub closed spec fn mem_empty<L: Run>(dag: Dag) -> bool {\n    \
            forall|m: Mesh, b: Boot| #[trigger] certified::<L>(m, b, dag) && mesh_wf(m) ==> empty::<L>(m)\n}\n\
        pub closed spec fn sampler<D: Dec, L: Run>(sp: Sp, dag: Dag) -> bool {\n    \
            forall|m: Mesh| certified::<L>(m, m, dag) && mesh_wf(m) && served_by::<D>(m, sp) ==> picks::<D>(m)\n}\n\
        pub proof fn lemma_mem_empty_intro<L: Run>(dag: Dag)\n    ensures\n        \
            (forall|m: Mesh, b: Boot| #[trigger] certified::<L>(m, b, dag) && mesh_wf(m) ==> empty::<L>(m))\n            \
            ==> mem_empty::<L>(dag),\n{\n}\n\
        pub proof fn lemma_served_intro<D: Dec, L: Run>(sp: Sp, dag: Dag)\n    ensures\n        \
            ({\n            &&& mem_empty::<L>(dag)\n            &&& sampler::<D, L>(sp, dag)\n        }) ==> served::<D, L>(sp, dag),\n{\n}\n\
        pub proof fn lemma_sampler_of_served<D: Dec, L: Run>(sp: Sp, dag: Dag)\n    ensures\n        \
            served::<D, L>(sp, dag) ==> sampler::<D, L>(sp, dag),\n{\n}\n\
        pub proof fn lemma_mem_empty_swapped<L: Run, M: Run>(dag: Dag)\n    ensures\n        \
            mem_empty::<M>(dag),\n{\n}\n\
        pub proof fn lemma_two_clauses<L: Run>(dag: Dag)\n    ensures\n        \
            dag == dag,\n        mem_empty::<L>(dag),\n{\n}\n\
        }\n";

    fn file() -> ParsedFile {
        ParsedFile::parse("serve/src/premises.rs", SRC.to_string(), false)
    }

    fn body<'f>(f: &'f ParsedFile, name: &str) -> &'f [Tok] {
        let info = f.fns.iter().find(|i| i.name == name).unwrap();
        let (open, close) = info.body_span.unwrap();
        f.tokens_between(open, close)
    }

    #[test]
    fn conjuncts_are_bullets_and_plain_chains_only() {
        let f = file();
        assert_eq!(conjunct_calls(body(&f, "served")), ["mem_empty", "sampler"]);
        // A quantifier's `&&` chain is inside its scope: `mesh_wf(m)` is no conjunct of the premise.
        assert_eq!(conjunct_calls(body(&f, "mem_empty")), Vec::<&str>::new());
        assert_eq!(conjunct_calls(body(&f, "sampler")), Vec::<&str>::new());
    }

    #[test]
    fn intros_eliminations_and_swapped_type_arguments() {
        let f = file();
        let holders: HashMap<String, HashSet<String>> = [
            ("served", vec!["served"]),
            ("mem_empty", vec!["mem_empty", "served"]),
            ("sampler", vec!["sampler", "served"]),
        ]
        .into_iter()
        .map(|(p, h)| (p.to_string(), h.into_iter().map(str::to_string).collect()))
        .collect();
        let own: HashSet<&str> = ["served", "mem_empty", "sampler"].into_iter().collect();
        let intro = |name: &str| {
            let info = f.fns.iter().find(|i| i.name == name).unwrap();
            intro_premise(info, &holders, &own)
        };
        assert_eq!(intro("lemma_mem_empty_intro"), Some("mem_empty"));
        assert_eq!(intro("lemma_served_intro"), Some("served"));
        assert_eq!(intro("lemma_sampler_of_served"), None);
        assert_eq!(intro("lemma_mem_empty_swapped"), None);
        // A second ensures clause: no intro.
        assert_eq!(intro("lemma_two_clauses"), None);
        // Not defined in the lemma's file: no intro.
        let elsewhere: HashSet<&str> = HashSet::new();
        let info = f
            .fns
            .iter()
            .find(|i| i.name == "lemma_mem_empty_intro")
            .unwrap();
        assert_eq!(intro_premise(info, &holders, &elsewhere), None);
    }
}
