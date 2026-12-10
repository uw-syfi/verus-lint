//! Token patterns: a short spelling of a run of consecutive tokens.
//!
//! A pattern is split into identifiers and single punctuation characters and matched against a
//! file's flat token list (comments, doc comments and string contents never match):
//! `unsafe`, `external_body`, `assume(` (the identifier followed by a parenthesis), `admit()`
//! (an empty call), `println!`, `choose|`, `Tracked::assume_new`, `Seq<u8>`. A match right after
//! the keyword `fn` is a definition, not a use, and is skipped.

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
        let n = self.parts.len();
        if toks.len() < n {
            return Vec::new();
        }
        (0..=toks.len() - n)
            .filter(|&i| {
                self.parts
                    .iter()
                    .zip(&toks[i..i + n])
                    .all(|(p, t)| Self::part_matches(p, t))
                    && !(i > 0 && toks[i - 1].is_ident("fn"))
            })
            .collect()
    }
}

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
}
