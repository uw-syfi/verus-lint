//! **The specifications that say nothing of themselves.** To the verifier two forms are one thing, a function that is only a name:
//!
//! * `uninterp spec fn f(..) -> T;`
//! * a `spec fn` with `external_body` among its attributes, whose body is never looked at (`{ arbitrary() }`, or any other text).
//!
//! Both exist for a `spec const` too. A rule that asks for one form alone is passed by the other, so every rule asks [`sites`].
//!
//! The attribute counts wherever it stands among the item's attributes, in each spelling: `#[verifier::external_body]`,
//! `#[verifier(external_body)]`, `#[external_body]`, inside a `#[cfg_attr(.., ..)]`, whatever its condition, and as an inner attribute at
//! the start of the body, `{ #![verifier::external_body] .. }`. The mode counts as a word (`spec fn`) and as an attribute
//! (`#[verifier::spec] fn`, which needs no `verus!`). The item is read from the tokens, so one in the body of a macro counts too. An exec or a proof function with `external_body` is another thing, a trusted one, and is not listed.

use crate::parse::{ParsedFile, Tok, TokKind};

/// How an item says that it is only a name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// The keyword `uninterp`.
    Uninterp,
    /// The attribute `external_body` on a `spec` item.
    ExternalBody,
}

/// One such item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Site {
    /// The index of the item's name among the file's tokens.
    pub name: usize,
    /// Which form it has.
    pub form: Form,
    /// It is a `const`, not a function.
    pub is_const: bool,
}

impl Site {
    /// The item's form in words, for a finding.
    #[must_use]
    pub const fn shown(&self) -> &'static str {
        match (self.form, self.is_const) {
            (Form::Uninterp, false) => "`uninterp spec fn`",
            (Form::Uninterp, true) => "`uninterp spec const`",
            (Form::ExternalBody, false) => "`external_body` on a `spec fn`",
            (Form::ExternalBody, true) => "`external_body` on a `spec const`",
        }
    }
}

/// The words that may stand before `fn` or `const`.
const WORDS: [&str; 14] = [
    "pub",
    "open",
    "closed",
    "uninterp",
    "broadcast",
    "spec",
    "proof",
    "exec",
    "axiom",
    "default",
    "const",
    "async",
    "unsafe",
    "extern",
];

/// The index of the delimiter that opens the group which `toks[close]` closes.
fn opens(toks: &[Tok], close: usize) -> Option<usize> {
    let mut depth = 0usize;
    for i in (0..=close).rev() {
        match toks[i].kind {
            TokKind::Close => depth += 1,
            TokKind::Open => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// The item whose name is `toks[name]`, if it is one that is only a name.
fn site(toks: &[Tok], name: usize) -> Option<Site> {
    let word = name.checked_sub(1).filter(|_| name < toks.len())?;
    let is_const = toks[word].is_ident("const");
    if !is_const && !toks[word].is_ident("fn") {
        return None;
    }
    let (mut spec, mut uninterp) = (false, false);
    // `at`: the first token of what was read so far.
    let mut at = word;
    while let Some(i) = at.checked_sub(1) {
        let t = &toks[i];
        if t.is_punct(")") {
            // `pub(super)`, `open(crate)`, `spec(checked)`: a group that belongs to the word before it.
            let Some(before) = opens(toks, i).and_then(|o| o.checked_sub(1)) else {
                break;
            };
            if !["pub", "open", "spec"]
                .iter()
                .any(|w| toks[before].is_ident(w))
            {
                break;
            }
            spec |= toks[before].is_ident("spec");
            at = before;
        } else if t.kind == TokKind::Literal && i > 0 && toks[i - 1].is_ident("extern") {
            at = i - 1;
        } else if t.kind == TokKind::Ident && WORDS.iter().any(|w| t.text == *w) {
            spec |= t.text == "spec";
            uninterp |= t.text == "uninterp";
            at = i;
        } else {
            break;
        }
    }
    // The attributes before it, the nearest first.
    let mut unread = false;
    while at > 0 && toks[at - 1].is_punct("]") {
        let Some(open) = opens(toks, at - 1) else {
            break;
        };
        if open == 0 || !toks[open - 1].is_punct("#") {
            break;
        }
        let attr = &toks[open..at];
        unread |= attr.iter().any(|t| t.is_ident("external_body"));
        spec |= says(attr, "spec");
        uninterp |= says(attr, "uninterp");
        at = open - 1;
    }
    let form = if !spec {
        return None;
    } else if uninterp {
        Form::Uninterp
    } else if unread || (!is_const && unread_inside(toks, name)) {
        Form::ExternalBody
    } else {
        return None;
    };
    Some(Site {
        name,
        form,
        is_const,
    })
}

/// Whether the attribute `attr` gives its item the mode `word`: `#[verifier::spec]`, `#[verifier(spec)]`, `#[verus::internal(spec)]`. A function
/// named by such a word, `when_used_as_spec(spec)`, is another thing.
fn says(attr: &[Tok], word: &str) -> bool {
    let of = |t: &Tok| t.is_ident("verifier") || t.is_ident("internal");
    (2..attr.len()).any(|i| {
        attr[i].is_ident(word)
            && ((attr[i - 1].is_punct("(") && of(&attr[i - 2]))
                || (i > 2
                    && attr[i - 1].is_punct(":")
                    && attr[i - 2].is_punct(":")
                    && of(&attr[i - 3])))
    })
}

/// The words that start the next item after a body.
const NEXT: [&str; 21] = [
    "pub",
    "open",
    "closed",
    "uninterp",
    "broadcast",
    "spec",
    "proof",
    "exec",
    "axiom",
    "const",
    "static",
    "unsafe",
    "extern",
    "impl",
    "trait",
    "mod",
    "struct",
    "enum",
    "use",
    "type",
    "global",
];

/// Whether the function named by `toks[name]` has `external_body` as an inner attribute, `{ #![verifier::external_body] .. }`.
fn unread_inside(toks: &[Tok], name: usize) -> bool {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(name + 1) {
        match t.kind {
            TokKind::Open => {
                if depth == 0 && t.is_punct("{") && inner(toks, i + 1) {
                    return true;
                }
                depth += 1;
            }
            // Past the end of the impl, the trait or the macro that holds the item.
            TokKind::Close if depth == 0 => return false,
            TokKind::Close => depth -= 1,
            _ if depth > 0 => {}
            // The end of an item without a body.
            _ if t.is_punct(";") || t.is_ident("fn") => return false,
            _ => {
                let next = t.is_punct("#") || NEXT.iter().any(|w| t.is_ident(w));
                if next && toks[i - 1].is_punct("}") {
                    return false;
                }
            }
        }
    }
    false
}

/// Whether one of the inner attributes that start at `toks[at]` is `external_body`.
fn inner(toks: &[Tok], mut at: usize) -> bool {
    let is = |i: usize, s: &str| toks.get(i).is_some_and(|t| t.is_punct(s));
    while is(at, "#") && is(at + 1, "!") && is(at + 2, "[") {
        let (start, mut depth) = (at + 2, 0usize);
        for (i, t) in toks.iter().enumerate().skip(start) {
            match t.kind {
                TokKind::Open => depth += 1,
                TokKind::Close => depth -= 1,
                _ if t.is_ident("external_body") => return true,
                _ => {}
            }
            if depth == 0 {
                at = i + 1;
                break;
            }
        }
        if at < start {
            return false;
        }
    }
    false
}

/// **Every item of `f` that is only a name**, in the file's order.
#[must_use]
pub fn sites(f: &ParsedFile) -> Vec<Site> {
    let mut at: Vec<usize> = [f.positions("fn"), f.positions("const")].concat();
    at.sort_unstable();
    at.into_iter()
        .filter_map(|i| site(&f.tokens, i + 1))
        .collect()
}
