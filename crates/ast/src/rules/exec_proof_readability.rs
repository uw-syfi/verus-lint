//! `exec_proof_readability`: an exec function reads as code, with its proofs in lemmas.
//!
//! Inside `verus!`, an exec function's body may hold ghost code. A little keeps the code readable (a short
//! `proof { lemma(..); }` that calls a lemma); a lot hides the code among its proof. In the body of an exec
//! function with a body (closures in it included, functions nested in it judged on their own), each of these is a
//! finding:
//!
//! * **a long proof block**: a `proof { }` block whose contents span more than `max_proof_lines` (10) code lines.
//!   A code line holds at least one token between the braces: blank lines, comments and the braces' own lines
//!   (when they hold nothing else) do not count;
//! * **an assert-by with a proof body**: `assert(..) by { .. }`, `assert forall|..| .. by { .. }`, or
//!   `assert(..) by (tactic) .. { .. }`, anywhere in the body (inside a `proof { }` block too). A one-line
//!   `assert(..) by (nonlinear_arith);` with no braced body passes;
//! * **a wall of reveals**: more than `max_reveals` (2) `reveal(..)` and `reveal_with_fuel(..)` calls in the one
//!   function (`hide` does not count). One finding, at the function's name.
//!
//! The fix is the same for each: move the proof into a lemma (in a sibling proof file) and call it from a short
//! `proof { }` block.
//!
//! * `allow`: `[{ file, item, count }]`, a downward-only ratchet for the sites that predate the rule. Function
//!   `item` (`name`, or `Type::name` for a method) of `file` may hold exactly `count` findings. More is a finding at
//!   each of them, so the ratchet never grows; fewer, an entry whose function holds none, or an entry whose file
//!   the instance does not judge, is a finding at the file's first line (lower `count`, or delete the entry).
//!
//! The rule's default level is `warn`: it reports and never fails a run.
//!
//! ```toml
//! [ast.rules.exec-proof-readability]
//! kind = "exec_proof_readability"
//! max_proof_lines = 10
//! max_reveals = 2
//! allow = [{ file = "src/run.rs", item = "Runner::step", count = 2 }]
//! ```

use crate::config::Level;
use crate::diag::Diagnostic;
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::BTreeMap;

/// Rule id.
pub const ID: &str = "exec_proof_readability";
/// One-line summary.
pub const SUMMARY: &str = "in an exec fn: no proof block over max_proof_lines, no assert-by with a body, no more than max_reveals reveals";

const fn default_max_proof_lines() -> usize {
    10
}
const fn default_max_reveals() -> usize {
    2
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Allow {
    file: String,
    item: String,
    count: usize,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_max_proof_lines")]
    max_proof_lines: usize,
    #[serde(default = "default_max_reveals")]
    max_reveals: usize,
    #[serde(default)]
    allow: Vec<Allow>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

/// One finding before the ratchet: where, what, and how to fix it.
struct Site {
    line: u32,
    col: u32,
    what: String,
    help: &'static str,
}

type Pos = (u32, u32);

const fn pos(t: &Tok) -> Pos {
    (t.line, t.col)
}

/// The index of the token closing the group `toks[open]` opens.
fn group_end(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
    }
    toks.len().saturating_sub(1)
}

/// The function's name as an allow entry spells it.
fn item_name(f: &FnInfo) -> String {
    f.impl_self
        .as_ref()
        .map_or_else(|| f.name.clone(), |s| format!("{s}::{}", f.name))
}

impl Rule {
    /// The findings in exec function `func`'s body, `toks` the file's tokens and `nested` the body spans of the
    /// functions nested in it (judged on their own).
    #[allow(
        clippy::too_many_lines,
        reason = "one token walk finds the three kinds"
    )]
    fn sites(&self, f: &ParsedFile, func: &FnInfo, nested: &[(Pos, Pos)]) -> Vec<Site> {
        let Some((open, close)) = func.body_span else {
            return Vec::new();
        };
        let toks = &f.tokens;
        let lo = toks.partition_point(|t| pos(t) <= open);
        let hi = toks.partition_point(|t| pos(t) < close);
        let outside_nested = |p: Pos| !nested.iter().any(|&(a, b)| a <= p && p <= b);
        let mut out = Vec::new();
        let mut i = lo;
        while i < hi {
            let t = &toks[i];
            if !outside_nested(pos(t)) {
                i += 1;
                continue;
            }
            if t.is_ident("proof") && toks.get(i + 1).is_some_and(|n| n.is_punct("{")) {
                let end = group_end(toks, i + 1);
                let mut lines: Vec<u32> = toks[i + 2..end].iter().map(|t| t.line).collect();
                lines.dedup();
                if lines.len() > self.0.max_proof_lines {
                    out.push(Site {
                        line: t.line,
                        col: t.col,
                        what: format!(
                            "proof block of {} code lines (max {}) in exec fn",
                            lines.len(),
                            self.0.max_proof_lines
                        ),
                        help: "move the proof into a lemma (in a sibling proof file) and call it from a short `proof { }` block",
                    });
                }
            } else if t.is_ident("assert")
                && !toks.get(i + 1).is_some_and(|n| n.is_punct("!"))
                && let Some(body) = assert_by_body(toks, i, hi)
            {
                out.push(Site {
                    line: t.line,
                    col: t.col,
                    what: "`assert .. by { .. }` in exec fn".into(),
                    help: "state the fact as a lemma and call it from a short `proof { }` block",
                });
                // The body is judged as part of this site: a nested assert-by in it is not a second finding.
                i = body;
            }
            i += 1;
        }
        let reveals: Vec<_> = f
            .reveal_targets
            .iter()
            .filter(|r| !r.hide && (r.line, r.col) > open && (r.line, r.col) < close)
            .filter(|r| outside_nested((r.line, r.col)))
            .collect();
        if reveals.len() > self.0.max_reveals {
            out.push(Site {
                line: func.line,
                col: func.col,
                what: format!(
                    "{} reveal calls in exec fn (max {})",
                    reveals.len(),
                    self.0.max_reveals
                ),
                help: "move the steps that need the revealed bodies into a lemma that reveals them, and call it",
            });
        }
        out
    }
}

/// For the `assert` token at `toks[at]` (before `hi`): the index of the closing brace of its proof body when it is
/// an assert-by with a braced body, else `None`. The statement ends at a `;` or `,` at its own depth, or where the
/// enclosing group closes.
fn assert_by_body(toks: &[Tok], at: usize, hi: usize) -> Option<usize> {
    let mut i = at + 1;
    let mut seen_by = false;
    while i < hi {
        let t = &toks[i];
        match t.kind {
            TokKind::Open if seen_by && t.text == "{" => return Some(group_end(toks, i)),
            TokKind::Open => i = group_end(toks, i),
            TokKind::Close => return None,
            TokKind::Punct { .. } if t.text == ";" || t.text == "," => return None,
            TokKind::Ident if t.text == "by" => seen_by = true,
            _ => {}
        }
        i += 1;
    }
    None
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn default_level(&self) -> Level {
        Level::Warn
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let bodies: Vec<(Pos, Pos)> = f.fns.iter().filter_map(|g| g.body_span).collect();
        let mut by_item: BTreeMap<String, Vec<Site>> = BTreeMap::new();
        for func in &f.fns {
            if func.mode != FnMode::Exec || !func.in_verus {
                continue;
            }
            let Some((open, close)) = func.body_span else {
                continue;
            };
            let nested: Vec<_> = bodies
                .iter()
                .copied()
                .filter(|&(a, b)| a > open && b < close)
                .collect();
            let sites = self.sites(f, func, &nested);
            if !sites.is_empty() {
                by_item.entry(item_name(func)).or_default().extend(sites);
            }
        }
        for a in self.0.allow.iter().filter(|a| a.file == f.path) {
            let n = by_item.get(&a.item).map_or(0, Vec::len);
            if n < a.count {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        1,
                        1,
                        format!(
                            "allow entry `{}` allows {} finding(s), but the function holds {n}",
                            a.item, a.count
                        ),
                    )
                    .help(if n == 0 {
                        "delete the entry: the ratchet only shrinks"
                    } else {
                        "lower the entry's count to what the function holds: the ratchet only shrinks"
                    }),
                );
            }
        }
        for (item, list) in by_item {
            let allowed = self
                .0
                .allow
                .iter()
                .find(|a| a.file == f.path && a.item == item)
                .map_or(0, |a| a.count);
            if list.len() <= allowed {
                continue;
            }
            let over = if allowed == 0 {
                String::new()
            } else {
                format!(
                    " ({} such findings, its allow entry allows {allowed})",
                    list.len()
                )
            };
            for s in list {
                out.push(
                    Diagnostic::at(&f.path, s.line, s.col, format!("{item}: {}{over}", s.what))
                        .help(s.help),
                );
            }
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for a in &self.0.allow {
            if !ctx.files().any(|f| f.path == a.file) {
                out.push(
                    Diagnostic::at(
                        &a.file,
                        1,
                        1,
                        format!(
                            "allow entry `{}` names a file this instance does not judge",
                            a.item
                        ),
                    )
                    .help("delete the entry: the ratchet only shrinks"),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;
    use crate::diag::Diagnostic;
    use std::fmt::Write as _;

    fn check_with(cfg: &str, src: &str) -> Vec<Diagnostic> {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", src),
        ];
        check_snippet("exec_proof_readability", cfg, &files).unwrap()
    }

    fn check(src: &str) -> Vec<Diagnostic> {
        check_with("", src)
    }

    fn lines(n: usize) -> String {
        (0..n).fold(String::new(), |mut s, i| {
            let _ = writeln!(s, "        lemma_{i}(x);");
            s
        })
    }

    const CLEAN: &str = "verus! {\n\
        proof fn lemma(x: u64) {\n    assert(x >= 0) by { lemma_y(); }\n    reveal(a); reveal(b); reveal(c);\n}\n\
        spec fn s(x: u64) -> bool { x > 0 }\n\
        fn f(x: u64) -> u64 {\n    proof {\n        lemma(x);\n        // a comment line\n\n        lemma(x);\n    }\n    \
        assert(x >= 0) by (nonlinear_arith);\n    assert(x >= 0);\n    assert!(x >= 0);\n    reveal(a);\n    \
        reveal_with_fuel(b, 2);\n    hide(c);\n    x\n}\n}\n";

    #[test]
    fn a_clean_exec_fn_passes() {
        let d = check(CLEAN);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_long_proof_block_is_found() {
        let src = format!(
            "verus! {{\nfn f(x: u64) {{\n    proof {{\n{}    }}\n    proof {{\n{}    }}\n}}\n}}\n",
            lines(11),
            lines(10)
        );
        let d = check(&src);
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(3, 5)], "{d:#?}");
        assert!(
            d[0].message
                .contains("f: proof block of 11 code lines (max 10) in exec fn"),
            "{d:#?}"
        );
        assert_eq!(d[0].level, crate::config::Level::Warn, "{d:#?}");
        // The cap is a parameter.
        let d = check_with("max_proof_lines = 9", &src);
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn an_assert_by_with_a_body_is_found() {
        let d = check(
            "verus! {\nimpl T {\nfn f(&self, x: u64) {\n    assert(x >= 0) by {\n        lemma(x);\n    }\n    \
             proof { assert forall|i: int| p(i) by { lemma(i); } }\n    \
             assert(x * x >= 0) by (nonlinear_arith) requires x >= 0 { }\n    \
             assert(x >= 0) by (nonlinear_arith);\n    assert(a) by { assert(b) by { lemma(); } }\n}\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(4, 5), (7, 13), (8, 5), (10, 5)], "{d:#?}");
        assert!(
            d[0].message
                .contains("T::f: `assert .. by { .. }` in exec fn"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_wall_of_reveals_is_found() {
        let d = check(
            "verus! {\nfn f(x: u64) {\n    reveal(a);\n    proof { reveal_with_fuel(b, 3); }\n    reveal(c);\n    \
             hide(d);\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(2, 4)], "{d:#?}");
        assert!(
            d[0].message
                .contains("f: 3 reveal calls in exec fn (max 2)"),
            "{d:#?}"
        );
    }

    #[test]
    fn spec_proof_and_plain_rust_fns_are_not_judged() {
        let body = format!(
            "    proof {{\n{}    }}\n    assert(x) by {{ l(); }}\n",
            lines(12)
        );
        let src = format!(
            "verus! {{\nproof fn p(x: u64) {{\n{body}}}\n}}\nfn plain(x: u64) {{\n{body}}}\n"
        );
        let d = check(&src);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_nested_fn_is_judged_on_its_own() {
        let d = check(
            "verus! {\nfn outer(x: u64) {\n    reveal(a);\n    fn inner() {\n        reveal(b);\n        \
             reveal(c);\n        assert(t) by { l(); }\n    }\n    reveal(d);\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.message.as_str())).collect();
        assert_eq!(got.len(), 1, "{d:#?}");
        assert!(got[0].1.starts_with("inner: `assert"), "{d:#?}");
    }

    #[test]
    fn the_ratchet_keeps_out_exactly_its_count_and_only_shrinks() {
        let src = "verus! {\nimpl T {\nfn f(x: u64) {\n    assert(a) by { l(); }\n    assert(b) by { l(); }\n}\n}\n}\n";
        let entry = |n: usize| {
            format!("allow = [{{ file = \"a/src/lib.rs\", item = \"T::f\", count = {n} }}]")
        };
        // Exactly the count: kept out.
        let d = check_with(&entry(2), src);
        assert!(d.is_empty(), "{d:#?}");
        // One more than the entry allows: every site is a finding, naming the count.
        let d = check_with(&entry(1), src);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(d[0].message.contains("its allow entry allows 1"), "{d:#?}");
        // An entry above the count: lower it.
        let d = check_with(&entry(3), src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("allows 3 finding(s), but the function holds 2"),
            "{d:#?}"
        );
        assert!(
            d[0].help
                .as_deref()
                .unwrap()
                .contains("lower the entry's count"),
            "{d:#?}"
        );
        // An entry for a function with none, or for a file not judged: delete it.
        let d = check_with(
            "allow = [{ file = \"a/src/lib.rs\", item = \"g\", count = 1 }, \
             { file = \"a/src/gone.rs\", item = \"h\", count = 1 }]",
            CLEAN,
        );
        let got: Vec<_> = d.iter().map(|d| d.message.as_str()).collect();
        assert_eq!(got.len(), 2, "{d:#?}");
        assert!(
            got.iter()
                .any(|m| m.contains("`g` allows 1 finding(s), but the function holds 0")),
            "{d:#?}"
        );
        assert!(
            got.iter()
                .any(|m| m.contains("`h` names a file this instance does not judge")),
            "{d:#?}"
        );
    }

    #[test]
    fn an_unknown_parameter_is_refused() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", ""),
        ];
        assert!(check_snippet("exec_proof_readability", "max_lines = 1", &files).is_err());
    }
}
