//! `typed_rest_patterns`: a pattern of a listed type names every field (no `T { a, .. }`), wherever the
//! pattern stands: a `match` arm, `let`, `if let`, a parameter, `matches!(..)` or Verus's `matches`.
//!
//! A check that takes a record apart with `..` skips a field added to the record later. Without the
//! `..` the new field does not compile until the check reads it or names it `field: _`.
//!
//! * `types`: the struct and enum names. A pattern counts when its path's last segment is one (`T { .. }`)
//!   or the segment before it is (`T::V { .. }`); `Self` is the `impl`'s type. A type or variant brought
//!   in under another name (`use T::*`, `use T as U`) is not seen.
//! * `variant_tests`: allow a pattern that binds no field (`T::V { .. }`): it tests the variant and reads
//!   nothing (default false).
//! * `help`: the fix to print.
//!
//! One finding per pattern, so a ratchet over the count per file keeps new ones out. A struct expression
//! (`T { a, ..base }`) is not a pattern and is not reported.
//!
//! ```toml
//! [ast.rules.record-rest]
//! kind = "typed_rest_patterns"
//! types = ["Launch", "ArgBinding"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "typed_rest_patterns";
/// One-line summary.
pub const SUMMARY: &str = "patterns of listed types name every field (no `T { a, .. }` anywhere)";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    types: Vec<String>,
    #[serde(default)]
    variant_tests: bool,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or no type.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.types.is_empty() {
        bail!("rule `{ID}`: `types` names no type");
    }
    Ok(Box::new(Rule(p)))
}

/// The path ending right before token `open`: the index of its first token and its segments.
fn path_before(toks: &[Tok], open: usize) -> Option<(usize, Vec<&str>)> {
    let mut at = open.checked_sub(1)?;
    let mut segs = Vec::new();
    loop {
        if toks[at].kind != TokKind::Ident {
            return None;
        }
        segs.push(toks[at].text.as_str());
        if at < 3 || !toks[at - 1].is_punct(":") || !toks[at - 2].is_punct(":") {
            break;
        }
        at -= 3;
    }
    segs.reverse();
    Some((at, segs))
}

impl Rule {
    /// The path shown for a pattern of a listed type, else `None`.
    fn listed(&self, segs: &[&str], impl_self: Option<&str>) -> Option<String> {
        let hit = segs.iter().rev().take(2).any(|s| {
            let name = if *s == "Self" { impl_self } else { Some(*s) };
            name.is_some_and(|n| self.0.types.iter().any(|t| t == n))
        });
        hit.then(|| segs.join("::"))
    }
}

/// The self type of the innermost function around `at`.
fn impl_self(f: &ParsedFile, line: u32) -> Option<&str> {
    f.fns
        .iter()
        .filter(|x| x.line <= line && line <= x.end_line)
        .max_by_key(|x| x.line)
        .and_then(|x| x.impl_self.as_deref())
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let toks = &f.tokens;
        let mut opens: Vec<usize> = Vec::new();
        for (i, t) in toks.iter().enumerate() {
            match t.kind {
                TokKind::Open => opens.push(i),
                TokKind::Close => {
                    let Some(open) = opens.pop() else { continue };
                    // `.. }`: the rest marker stands right before the brace and after `{` or `,`.
                    let rest = t.text == "}"
                        && i >= open + 3
                        && toks[i - 1].is_punct(".")
                        && toks[i - 2].is_punct(".")
                        && (i - 3 == open || toks[i - 3].is_punct(","));
                    let binds = i - 3 != open;
                    if !rest || (self.0.variant_tests && !binds) {
                        continue;
                    }
                    let Some((first, segs)) = path_before(toks, open) else {
                        continue;
                    };
                    let Some(path) = self.listed(&segs, impl_self(f, toks[first].line)) else {
                        continue;
                    };
                    let shown = if binds { "{ a, .. }" } else { "{ .. }" };
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            toks[first].line,
                            toks[first].col,
                            format!("pattern `{path} {shown}` skips fields"),
                        )
                        .help(self.0.help.as_deref().unwrap_or(
                            "name every field (`field: _` for one left unread on purpose), so a new field cannot be skipped silently",
                        )),
                    );
                }
                _ => {}
            }
        }
        out.sort_by_key(|d| (d.line, d.col));
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const SRC: &str = "verus! {\n\
        spec fn a(b: B) -> int { match b { B::Meta { w, .. } => w, B::Null => 0, C::Meta { w, .. } => w } }\n\
        fn c(l: L) { let L { grid, .. } = l; if let B::Buf { off, .. } = l.b { } }\n\
        fn d(L { grid, .. }: L) -> bool { matches!(l.b, m::B::Meta { w: 3, .. }) }\n\
        spec fn e(b: B) -> bool { b matches B::Meta { w, .. } && w > 0 }\n\
        impl B { fn f(&self) -> bool { match self { Self::Meta { w, .. } => true, _ => false } } }\n\
        impl C { fn g(&self) -> bool { match self { Self::Meta { w, .. } => true, _ => false } } }\n\
        fn h(l: L) -> L { let L { grid, block: _ } = l; L { grid, ..l } }\n\
        fn i(b: B) -> bool { match b { B::Meta { .. } => true, _ => false } }\n\
        fn j(v: B) { for x in L::ALL { let r = 1..; } }\n\
        fn k(o: O) { let O { inner: B::Meta { w, .. }, .. } = o; }\n}\n";

    fn lines(cfg: &str) -> Vec<u32> {
        let d = check_snippet("typed_rest_patterns", cfg, &[("a/src/lib.rs", SRC)]).unwrap();
        d.iter().map(|d| d.line).collect()
    }

    #[test]
    fn every_pattern_position_of_a_listed_type() {
        // 2: B's arm, not C's; 3: `let` and `if let`; 4: a parameter and `matches!`; 5: Verus's `matches`;
        // 6: `Self` in B's impl, not in C's (7); 8: exhaustive, and a struct update; 9: a variant test;
        // 11: nested in an unlisted type's pattern.
        assert_eq!(
            lines("types = [\"B\", \"L\"]"),
            [2, 3, 3, 4, 4, 5, 6, 9, 11]
        );
        assert_eq!(
            lines("types = [\"B\", \"L\"]\nvariant_tests = true"),
            [2, 3, 3, 4, 4, 5, 6, 11]
        );
        assert_eq!(lines("types = [\"C\"]"), [2, 7]);
    }

    #[test]
    fn no_type_is_refused() {
        assert!(check_snippet("typed_rest_patterns", "types = []", &[("a.rs", "")]).is_err());
    }
}
