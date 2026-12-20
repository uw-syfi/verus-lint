//! Token patterns: a short spelling of a run of consecutive tokens.
//!
//! A pattern is split into identifiers and single punctuation characters and matched against a
//! file's flat token list (comments, doc comments and string contents never match):
//! `unsafe`, `external_body`, `assume(` (the identifier followed by a parenthesis), `admit()`
//! (an empty call), `println!`, `choose|`, `Tracked::assume_new`, `Seq<u8>`. A match right after
//! the keyword `fn` is a definition, not a use, and is skipped.
//!
//! A path pattern names a path whatever its generic arguments: at each `::` between two
//! identifiers of the pattern, the source may give the earlier segment balanced generic
//! arguments, with or without a turbofish (`Tracked::<u8>::assume_new`,
//! `Map::<K, Vec<V>>::empty`, `Seq<u8>::empty` in a type), and the pattern's first segment may be
//! the self type of a qualified path (`<Ghost<u8>>::assume_new`, `<vstd::Ghost>::assume_new`).
//! Likewise a call's turbofish before its parenthesis is skipped (`f::<T>(` matches `f(`).
//! A pattern that writes generic arguments itself (`Seq<u8>`, `A::<T>::b`) matches them as
//! written. Imports and aliases are not resolved: `use vstd::prelude::Tracked as T;` then
//! `T::assume_new()` does not match `Tracked::assume_new`.

use crate::parse::{Tok, TokKind};

/// A compiled pattern.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pattern {
    /// The pattern as written.
    pub text: String,
    parts: Vec<Part>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Part {
    Ident(String),
    Punct(char),
}

impl Pattern {
    /// Compile a pattern; `None` if it holds no token.
    #[must_use]
    pub fn new(text: &str) -> Option<Self> {
        let mut parts = Vec::new();
        let mut chars = text.chars().peekable();
        while let Some(&c) = chars.peek() {
            if c.is_whitespace() {
                chars.next();
            } else if c.is_alphanumeric() || c == '_' {
                let mut s = String::new();
                while let Some(&d) = chars.peek() {
                    if d.is_alphanumeric() || d == '_' {
                        s.push(d);
                        chars.next();
                    } else {
                        break;
                    }
                }
                parts.push(Part::Ident(s));
            } else {
                parts.push(Part::Punct(c));
                chars.next();
            }
        }
        (!parts.is_empty()).then(|| Self {
            text: text.to_string(),
            parts,
        })
    }

    fn part_matches(p: &Part, t: &Tok) -> bool {
        match p {
            Part::Ident(s) => t.is_ident(s) || (t.kind == TokKind::Literal && t.text == *s),
            Part::Punct(c) => {
                matches!(
                    t.kind,
                    TokKind::Punct { .. } | TokKind::Open | TokKind::Close
                ) && t.text.starts_with(*c)
            }
        }
    }

    /// Indices of the first token of every match in `toks`.
    #[must_use]
    pub fn find_all(&self, toks: &[Tok]) -> Vec<usize> {
        (0..toks.len())
            .filter(|&i| self.matches_at(toks, i) && !(i > 0 && toks[i - 1].is_ident("fn")))
            .collect()
    }

    /// Whether the pattern matches the tokens starting at `i`.
    fn matches_at(&self, toks: &[Tok], i: usize) -> bool {
        let mut t = i;
        let mut seg = 0; // identifier segments of the pattern matched so far
        let mut p = 0;
        while p < self.parts.len() {
            if self.path_sep(p) {
                // Between two path segments: skip the earlier segment's generic arguments
                // (`::<..>` or `<..>`), then, after the first segment of a qualified path's
                // self type, its closing `>`.
                t = skip_generics(toks, t);
                if seg == 1 && qualified_self_open(toks, i) && is_punct(toks.get(t), '>') {
                    t += 1;
                }
                if !(is_punct(toks.get(t), ':') && is_punct(toks.get(t + 1), ':')) {
                    return false;
                }
                t += 2;
                p += 2;
                continue;
            }
            if p > 0
                && matches!(self.parts[p - 1], Part::Ident(_))
                && self.parts[p] == Part::Punct('(')
                && is_punct(toks.get(t), ':')
            {
                // A call's turbofish: `assume_new::<T>(` is the call `assume_new(`.
                t = skip_generics(toks, t);
            }
            match toks.get(t) {
                Some(tok) if Self::part_matches(&self.parts[p], tok) => {}
                _ => return false,
            }
            if matches!(self.parts[p], Part::Ident(_)) {
                seg += 1;
            }
            t += 1;
            p += 1;
        }
        true
    }

    /// Whether parts `p` and `p + 1` are a `::` between two identifiers of the pattern.
    fn path_sep(&self, p: usize) -> bool {
        p > 0
            && matches!(self.parts[p - 1], Part::Ident(_))
            && self.parts.get(p) == Some(&Part::Punct(':'))
            && self.parts.get(p + 1) == Some(&Part::Punct(':'))
            && matches!(self.parts.get(p + 2), Some(Part::Ident(_)))
    }
}

fn is_punct(t: Option<&Tok>, c: char) -> bool {
    t.is_some_and(|t| matches!(t.kind, TokKind::Punct { .. }) && t.text.starts_with(c))
}

/// The index after the generic arguments at `t` (`::<..>` or `<..>`, balanced, `->` and
/// delimited groups inside skipped), or `t` itself when none start there or they do not close.
fn skip_generics(toks: &[Tok], t: usize) -> usize {
    let open = if is_punct(toks.get(t), ':')
        && is_punct(toks.get(t + 1), ':')
        && is_punct(toks.get(t + 2), '<')
    {
        t + 2
    } else if is_punct(toks.get(t), '<') {
        t
    } else {
        return t;
    };
    let (mut angle, mut group) = (0usize, 0usize);
    for (j, tok) in toks.iter().enumerate().skip(open) {
        match tok.kind {
            TokKind::Open => group += 1,
            TokKind::Close if group == 0 => return t,
            TokKind::Close => group -= 1,
            TokKind::Punct { .. } if group == 0 => match tok.text.as_str() {
                "<" => angle += 1,
                // `>` of `->` or `=>` closes nothing.
                ">" if !is_arrow_head(toks, j) => {
                    angle -= 1;
                    if angle == 0 {
                        return j + 1;
                    }
                }
                ";" => return t,
                _ => {}
            },
            _ => {}
        }
    }
    t
}

fn is_arrow_head(toks: &[Tok], j: usize) -> bool {
    j > 0
        && matches!(toks[j - 1].kind, TokKind::Punct { joint: true })
        && (toks[j - 1].text == "-" || toks[j - 1].text == "=")
}

/// Whether the token before `i` opens a qualified path's self type that holds the path starting
/// at `i` (`<Ghost<u8>>::f`, `<a::Ghost>::f`): a `<` reached back over `seg::` pairs (and a
/// leading `::`), not itself generic arguments (after an identifier other than a keyword, a `::`
/// or a `>`).
fn qualified_self_open(toks: &[Tok], i: usize) -> bool {
    let mut j = i;
    while j >= 3
        && is_punct(toks.get(j - 1), ':')
        && is_punct(toks.get(j - 2), ':')
        && toks[j - 3].kind == TokKind::Ident
    {
        j -= 3;
    }
    if j >= 2 && is_punct(toks.get(j - 1), ':') && is_punct(toks.get(j - 2), ':') {
        j -= 2;
    }
    if j == 0 || !is_punct(toks.get(j - 1), '<') {
        return false;
    }
    let Some(before) = j.checked_sub(2).map(|k| &toks[k]) else {
        return true;
    };
    match before.kind {
        TokKind::Ident => KEYWORDS_BEFORE_EXPR.iter().any(|k| before.is_ident(k)),
        TokKind::Punct { .. } => !(before.text == ":" || before.text == ">"),
        _ => true,
    }
}

/// Keywords an expression or type may follow, so a `<` after one opens a qualified path.
const KEYWORDS_BEFORE_EXPR: &[&str] = &[
    "return", "in", "if", "else", "match", "while", "let", "break", "yield", "as", "dyn", "impl",
    "mut", "const", "static", "move", "where", "for",
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::ParsedFile;

    fn hits(pat: &str, src: &str) -> usize {
        let f = ParsedFile::parse("x.rs", src.into(), false);
        Pattern::new(pat).map_or(0, |p| p.find_all(&f.tokens).len())
    }

    #[test]
    fn spellings() {
        assert_eq!(hits("assume(", "fn f() { assume(x); let assume = 1; }"), 1);
        assert_eq!(hits("admit()", "fn f() { admit(); admit(x); }"), 1);
        assert_eq!(
            hits(
                "Tracked::assume_new",
                "let t = Tracked::assume_new(); let g = Ghost::assume_new();"
            ),
            1
        );
        assert_eq!(hits("println!", "fn f() { println!(\"println!\"); }"), 1);
        assert_eq!(
            hits("choose|", "spec fn f() -> int { choose|x: int| x > 0 }"),
            1
        );
        assert_eq!(hits("Seq<u8>", "fn f(b: Seq<u8>, c: Seq<u64>) {}"), 1);
        assert_eq!(
            hits(
                "mint_once",
                "fn mint_once() {} fn g() { RankSlot::mint_once(); }"
            ),
            1
        );
        assert_eq!(
            hits(
                "unsafe",
                "// unsafe\n/// unsafe\nfn f() { let s = \"unsafe\"; }"
            ),
            0
        );
    }

    #[test]
    fn path_segments_skip_generic_arguments() {
        let p = "Tracked::assume_new";
        for src in [
            "let t = Tracked::<u8>::assume_new();",
            "let t = Tracked::<(u8, Vec<u64>)>::assume_new();",
            "let t = Tracked::<Map<K, Seq<V>>>::assume_new();",
            "let t = Tracked::<Box<dyn Fn(u8) -> u8>>::assume_new();",
            "let t = Tracked::<[u8; N]>::assume_new();",
            "let f = Tracked::<u8>::assume_new;",
            "let t = <Tracked<u8>>::assume_new();",
            "let t = <Tracked>::assume_new();",
            "let t = <vstd::prelude::Tracked<u8>>::assume_new();",
            "fn f() -> Tracked<u8> { return <Tracked<u8>>::assume_new(); }",
            "let t: Tracked<u8> = Tracked::assume_new::<>();",
        ] {
            assert_eq!(hits(p, src), 1, "{src}");
        }
        assert_eq!(
            hits("Ghost::assume_new", "let g = Ghost::<T, U>::assume_new();"),
            1
        );
        assert_eq!(hits("a::b::c", "a::<X>::b::<Y<Z>>::c()"), 1);
        assert_eq!(hits("Seq::empty", "type S = Seq<u8>::empty;"), 1);
        assert_eq!(hits("assume(", "assume::<T>(x);"), 1);
    }

    #[test]
    fn generic_arguments_do_not_join_unrelated_tokens() {
        let p = "Tracked::assume_new";
        for src in [
            // another method of the same type
            "let t = Tracked::<u8>::other(); assume_new();",
            // another type's method, the pattern's type only an argument
            "let t = Vec::<Tracked<u8>>::assume_new();",
            "let t = <Vec<Tracked>>::assume_new();",
            "let t = <Foo<Tracked>>::assume_new();",
            // a trait's method on the type, not the type's own
            "let t = <Tracked<u8> as Default>::assume_new();",
            // generic arguments that never close
            "let t = Tracked::<u8; assume_new();",
            "let t = Tracked::<u8)::assume_new();",
            // the segments separated by anything but generic arguments
            "let t = Tracked; ::assume_new();",
            "let t = Tracked::x::assume_new();",
            // a comparison, not a turbofish, before a call's parenthesis
            "if assume_new < (x) {}",
            // a definition
            "fn assume_new() {}",
        ] {
            assert_eq!(hits(p, src), 0, "{src}");
        }
        assert_eq!(hits("A::b", "A::<T>::c(); b();"), 0);
        assert_eq!(hits("assume(", "if assume < (x) {}"), 0);
        // a pattern that writes generic arguments matches them as written
        assert_eq!(hits("Seq<u8>", "fn f(b: Seq<u64>, c: Seq<u8>) {}"), 1);
        assert_eq!(hits("A::<T>::b", "A::<T>::b(); A::<U>::b(); A::b();"), 1);
    }
}
