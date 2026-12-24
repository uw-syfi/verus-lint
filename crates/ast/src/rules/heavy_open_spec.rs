//! `heavy_open_spec`: a heavy `pub open spec fn` is closed by default.
//!
//! An open spec fn's body is part of its public interface: every caller's proof sees it, and the
//! solver unfolds it in every caller's context. A heavy body belongs behind a `closed spec fn`
//! with a lemma interface, or behind `#[verifier::opaque]`. A finding names each `pub open spec
//! fn` inside `verus! { }` (visibility exactly `pub`; `pub(crate)`, `closed` and trait impl methods
//! pass, and so does `pub open(crate) spec fn` unless `open_crate = true`; `open(super)` and `open(self)` pass always, since
//! no proof outside one module sees the body, except `open(super)` right under the crate's root, which is `open(crate)`) that is not
//! `#[verifier::opaque]` and whose body meets any of:
//!
//! * `quantifier`: a `forall` or `exists` anywhere in the body;
//! * `N lines (max M)`: more than `max_lines` lines carrying body code (blank and comment-only
//!   lines do not count);
//! * `N conjuncts (max M)`: more than `max_conjuncts` `&&&` bullets at the top level of the body;
//! * `invariant, N conjuncts (max M)`: the name is a struct invariant (`wf`, `inv`, `wf_*`,
//!   `inv_*`, `*_wf`, `*_inv`) with more than `max_inv_conjuncts` top-level conjuncts (`&&&`
//!   bullets, or `&&` operands in a body without bullets).
//!
//! The message is `<key>: heavy open spec (<criteria>)`, a stable key, `<file>::<fn>` (`<file>::<Type>::<fn>` inside an
//! `impl`), so a diff-scoped run can match findings per function. Set `overridable = true` to
//! accept `// verus-lint: allow(<instance id>): <reason>` above the function; a comment with no
//! reason is itself reported.
//!
//! ```toml
//! [ast.rules.heavy-open-spec]
//! kind = "heavy_open_spec"
//! exclude = ["core/spec/**"]
//! overridable = true
//! max_lines = 10            # default 10
//! max_conjuncts = 4         # default 4
//! max_inv_conjuncts = 3     # default 3
//! open_crate = true         # also judge `pub open(crate) spec fn` (default false)
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "heavy_open_spec";
/// One-line summary.
pub const SUMMARY: &str =
    "a pub open spec fn with a quantifier, a long body or many conjuncts is closed or opaque";

const fn default_max_lines() -> u32 {
    10
}
const fn default_max_conjuncts() -> u32 {
    4
}
const fn default_max_inv_conjuncts() -> u32 {
    3
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    clippy::struct_field_names,
    reason = "the field names are the config keys"
)]
struct Params {
    #[serde(default = "default_max_lines")]
    max_lines: u32,
    #[serde(default = "default_max_conjuncts")]
    max_conjuncts: u32,
    #[serde(default = "default_max_inv_conjuncts")]
    max_inv_conjuncts: u32,
    /// Also judge `pub open(crate) spec fn`: its body unfolds in every proof of its crate.
    #[serde(default)]
    open_crate: bool,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

/// A struct invariant's name: `wf`, `inv`, `wf_*`, `inv_*`, `*_wf`, `*_inv`.
fn is_invariant_name(n: &str) -> bool {
    matches!(n, "wf" | "inv")
        || n.starts_with("wf_")
        || n.starts_with("inv_")
        || n.ends_with("_wf")
        || n.ends_with("_inv")
}

fn is_amp(t: &Tok) -> bool {
    matches!(t.kind, TokKind::Punct { .. }) && t.text == "&"
}

const fn joint(t: &Tok) -> bool {
    matches!(t.kind, TokKind::Punct { joint: true })
}

/// `(bullets, ands)`: the `&&&` bullets and the `&&` operators at depth 0 of `body`.
fn top_level_conjunctions(body: &[Tok]) -> (u32, u32) {
    let (mut bullets, mut ands, mut depth, mut i) = (0, 0, 0i32, 0);
    while i < body.len() {
        let t = &body[i];
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => depth -= 1,
            _ if depth == 0 && is_amp(t) && joint(t) && body.get(i + 1).is_some_and(is_amp) => {
                if joint(&body[i + 1]) && body.get(i + 2).is_some_and(is_amp) {
                    bullets += 1;
                    i += 3;
                } else {
                    ands += 1;
                    i += 2;
                }
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    (bullets, ands)
}

/// Is the body of `func` open in one module only: `open(self)`, or `open(super)` in a file whose parent is not the crate's
/// root? (An inline module lies deeper than its file: there the answer may be no where it could be yes.)
fn open_in_one_module(f: &ParsedFile, func: &FnInfo) -> bool {
    let at = f.token_index((func.line, func.col));
    // Back from the function's name over its modifiers.
    let words = f.tokens[..at].iter().rev().take_while(|t| {
        !(t.is_punct(";") || t.is_punct("{") || t.is_punct("}") || t.is_punct("]"))
    });
    let words: Vec<&str> = words.map(|t| t.text.as_str()).collect();
    let within = |module: &str| words.windows(4).any(|w| w == [")", module, "(", "open"]);
    let path = f.path.strip_suffix(".rs").unwrap_or(&f.path);
    let path = path.strip_suffix("/mod").unwrap_or(path);
    let deep = path
        .rsplit_once("src/")
        .is_some_and(|(_, module)| module.contains('/') && !module.starts_with("bin/"));
    within("self") || within("super") && deep
}

impl Rule {
    /// The criteria `func`'s body meets, worded for the message; empty when it is light.
    fn criteria(&self, f: &ParsedFile, func: &FnInfo) -> Vec<String> {
        let Some((open, close)) = func.body_span else {
            return Vec::new();
        };
        let body = f.tokens_between(open, close);
        let mut hit = Vec::new();
        if body
            .iter()
            .any(|t| t.is_ident("forall") || t.is_ident("exists"))
        {
            hit.push("quantifier".to_string());
        }
        let mut lines: Vec<u32> = body.iter().map(|t| t.line).collect();
        lines.dedup();
        let n = u32::try_from(lines.len()).unwrap_or(u32::MAX);
        if n > self.0.max_lines {
            hit.push(format!("{n} lines (max {})", self.0.max_lines));
        }
        let (bullets, ands) = top_level_conjunctions(body);
        if bullets > self.0.max_conjuncts {
            hit.push(format!(
                "{bullets} conjuncts (max {})",
                self.0.max_conjuncts
            ));
        }
        let conjuncts = if bullets > 0 {
            bullets
        } else if ands > 0 {
            ands + 1
        } else {
            0
        };
        if is_invariant_name(&func.name) && conjuncts > self.0.max_inv_conjuncts {
            hit.push(format!(
                "invariant, {conjuncts} conjuncts (max {})",
                self.0.max_inv_conjuncts
            ));
        }
        hit
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for func in &f.fns {
            if func.mode != FnMode::Spec
                || !func.in_verus
                || !(func.open
                    || (self.0.open_crate && func.open_crate && !open_in_one_module(f, func)))
                || !func.declared_pub
                || func.attrs.iter().any(|a| a == "verifier::opaque")
            {
                continue;
            }
            let hit = self.criteria(f, func);
            if hit.is_empty() {
                continue;
            }
            let name = func
                .impl_self
                .as_ref()
                .map_or_else(|| func.name.clone(), |t| format!("{t}::{}", func.name));
            out.push(
                Diagnostic::at(
                    &f.path,
                    func.line,
                    func.col,
                    format!("{}::{name}: heavy open spec ({})", f.path, hit.join(", ")),
                )
                .help("make it `closed` (with a lemma interface) or `#[verifier::opaque]`"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;
    use crate::diag::Diagnostic;

    const P: &str = "std/a/src/lib.rs";

    fn run(instance: &str, src: &str) -> Vec<Diagnostic> {
        check_snippet("heavy_open_spec", instance, &[(P, src)]).unwrap()
    }

    fn one(src: &str) -> String {
        let d = run("", src);
        assert_eq!(d.len(), 1, "{d:#?}");
        d[0].message.clone()
    }

    #[test]
    fn open_crate_is_judged_only_when_asked() {
        let src = "verus! {\npub open(crate) spec fn all_pos(s: Seq<int>) -> bool {\n    forall|i: int| 0 <= i < s.len() ==> s[i] > 0\n}\n}\n";
        let off = run("", src);
        assert_eq!(off.len(), 0, "{off:#?}");
        let d = run("open_crate = true", src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(
            d[0].message,
            "std/a/src/lib.rs::all_pos: heavy open spec (quantifier)"
        );
        // A closed one stays out either way.
        let closed = src.replace("open(crate)", "closed");
        let kept = run("open_crate = true", &closed);
        assert_eq!(kept.len(), 0, "{kept:#?}");
    }

    #[test]
    fn open_in_one_module_passes() {
        let src = |open: &str| {
            format!(
                "verus! {{\n#[verifier::inline]\npub open({open}) spec fn all_pos(s: Seq<int>) -> bool {{\n    forall|i: int| s[i] > 0\n}}\n}}\n"
            )
        };
        let found = |path: &str, open: &str| {
            let files = [(path, src(open))];
            let files = files.each_ref().map(|(p, s)| (*p, s.as_str()));
            check_snippet("heavy_open_spec", "open_crate = true", &files)
                .unwrap()
                .len()
        };
        for (path, open, want) in [
            ("std/a/src/x/y.rs", "super", 0),
            ("std/a/src/x/y/mod.rs", "super", 0),
            ("std/a/src/x.rs", "self", 0),
            // The parent is the crate's root: every proof of the crate sees it.
            ("std/a/src/x.rs", "super", 1),
            ("std/a/src/x/mod.rs", "super", 1),
            ("std/a/src/x/y.rs", "crate", 1),
            ("std/a/src/x/y.rs", "in crate", 1),
        ] {
            assert_eq!(found(path, open), want, "{path} {open}");
        }
        // The word in the function before is not this one's.
        let two = format!("{}{}", src("super"), src("crate"));
        let d = check_snippet(
            "heavy_open_spec",
            "open_crate = true",
            &[("std/a/src/x/y.rs", &two)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    #[test]
    fn a_quantifier_fires() {
        let m = one(
            "verus! {\npub open spec fn all_pos(s: Seq<int>) -> bool {\n    forall|i: int| 0 <= i < s.len() ==> s[i] > 0\n}\n}\n",
        );
        assert_eq!(m, "std/a/src/lib.rs::all_pos: heavy open spec (quantifier)");
        let m = one(
            "verus! {\npub open spec fn some(s: Seq<int>) -> bool { exists|i: int| s[i] == 0 }\n}\n",
        );
        assert!(m.contains("(quantifier)"), "{m}");
    }

    #[test]
    fn a_long_body_fires() {
        let body = "    1 +\n".repeat(11);
        let m = one(&format!(
            "verus! {{\npub open spec fn long() -> int {{\n{body}    0\n}}\n}}\n"
        ));
        assert!(m.contains("(12 lines (max 10))"), "{m}");
        let d = run(
            "max_lines = 12",
            &format!("verus! {{\npub open spec fn long() -> int {{\n{body}    0\n}}\n}}\n"),
        );
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn comment_and_blank_lines_do_not_count() {
        let pad = "    // why\n\n".repeat(10);
        let d = run(
            "",
            &format!("verus! {{\npub open spec fn f() -> int {{\n{pad}    0\n}}\n}}\n"),
        );
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn many_conjuncts_fire() {
        let m = one(
            "verus! {\npub open spec fn f(a: int) -> bool {\n    &&& a > 0\n    &&& a > 1\n    &&& a > 2\n    &&& (a > 3 && a > 4)\n    &&& a > 5\n}\n}\n",
        );
        assert!(m.contains("(5 conjuncts (max 4))"), "{m}");
        let d = run(
            "",
            "verus! {\npub open spec fn f(a: int) -> bool {\n    &&& a > 0\n    &&& a > 1\n    &&& a > 2\n    &&& { &&& a > 3 &&& a > 4 }\n}\n}\n",
        );
        assert!(d.is_empty(), "nested bullets are not top level: {d:#?}");
    }

    #[test]
    fn an_invariant_with_many_conjuncts_fires() {
        let m = one(
            "verus! {\nimpl S {\n    pub open spec fn wf(&self) -> bool {\n        self.a > 0 && self.b > 0 && self.c > 0 && self.d > 0\n    }\n}\n}\n",
        );
        assert_eq!(
            m,
            "std/a/src/lib.rs::S::wf: heavy open spec (invariant, 4 conjuncts (max 3))"
        );
        let d = run(
            "",
            "verus! {\nimpl S {\n    pub open spec fn sum(&self) -> bool {\n        self.a > 0 && self.b > 0 && self.c > 0 && self.d > 0\n    }\n}\n}\n",
        );
        assert!(d.is_empty(), "not an invariant name: {d:#?}");
    }

    #[test]
    fn several_criteria_are_named_together() {
        let body = "    &&& forall|i: int| s[i] > 0\n".repeat(5);
        let m = one(&format!(
            "verus! {{\npub open spec fn inv_s(s: Seq<int>) -> bool {{\n{body}}}\n}}\n"
        ));
        assert!(
            m.contains("(quantifier, 5 conjuncts (max 4), invariant, 5 conjuncts (max 3))"),
            "{m}"
        );
    }

    #[test]
    fn light_closed_opaque_and_restricted_pass() {
        let q = "forall|i: int| s[i] > 0";
        let src = format!(
            "verus! {{\n\
             impl V {{ pub open spec fn len(&self) -> nat {{ self.v.len() }} }}\n\
             pub closed spec fn a(s: Seq<int>) -> bool {{ {q} }}\n\
             #[verifier::opaque]\npub open spec fn b(s: Seq<int>) -> bool {{ {q} }}\n\
             pub(crate) open spec fn c(s: Seq<int>) -> bool {{ {q} }}\n\
             pub open(crate) spec fn d(s: Seq<int>) -> bool {{ {q} }}\n\
             open spec fn e(s: Seq<int>) -> bool {{ {q} }}\n\
             impl T for S {{ open spec fn g(s: Seq<int>) -> bool {{ {q} }} }}\n\
             pub trait U {{ open spec fn h(s: Seq<int>) -> bool {{ {q} }} }}\n\
             }}\n\
             pub fn exec_outside(s: &[u64]) -> bool {{ s.iter().all(|x| *x > 0) }}\n"
        );
        let d = run("", &src);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn an_allow_comment_needs_a_reason() {
        let src = |c: &str| {
            format!(
                "verus! {{\n{c}\npub open spec fn all(s: Seq<int>) -> bool {{ forall|i: int| s[i] > 0 }}\n}}\n"
            )
        };
        let ok = src("// verus-lint: allow(heavy_open_spec): callers unfold it to pick i");
        let d = run("overridable = true", &ok);
        assert!(d.is_empty(), "{d:#?}");
        let bare = src("// verus-lint: allow(heavy_open_spec)");
        let d = run("overridable = true", &bare);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("gives no reason"), "{d:#?}");
    }
}
