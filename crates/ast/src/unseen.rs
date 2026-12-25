//! **The specifications that say nothing of themselves.** To the verifier two forms are one thing, a function that is only a name:
//!
//! * `uninterp spec fn f(..) -> T;`
//! * a `spec fn` with `external_body` among its attributes, whose body is never looked at (`{ arbitrary() }`, or any other text).
//!
//! Both exist for a `spec const` too. A rule that asks for one form alone is passed by the other, so every rule asks [`sites`].
//!
//! The attribute counts wherever it stands among the item's attributes, in each spelling: `#[verifier::external_body]`,
//! `#[verifier(external_body)]`, `#[external_body]`, and inside a `#[cfg_attr(.., ..)]`, whatever its condition. The item is read from the
//! tokens, so one in the body of a macro counts too. An exec or a proof function with `external_body` is another thing, a trusted one, and is not listed.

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
    if !spec {
        return None;
    }
    let found = |form| {
        Some(Site {
            name,
            form,
            is_const,
        })
    };
    if uninterp {
        return found(Form::Uninterp);
    }
    // The attributes before it, the nearest first.
    while at > 0 && toks[at - 1].is_punct("]") {
        let Some(open) = opens(toks, at - 1) else {
            break;
        };
        if open == 0 || !toks[open - 1].is_punct("#") {
            break;
        }
        if toks[open..at].iter().any(|t| t.is_ident("external_body")) {
            return found(Form::ExternalBody);
        }
        at = open - 1;
    }
    None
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
