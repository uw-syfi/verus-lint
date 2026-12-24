//! `scoped_calls`: configured calls happen only inside a closure that a configured wrapper runs.
//!
//! Some calls are sound only under a wrapper that records them. For example, a vendor library call
//! issued on a raw stream handle while a graph capture is open must go through the runtime's
//! recording call, which attests the captured nodes; issued directly, it lands in the graph
//! unrecorded. A source lint cannot see when a capture is open, but it can make every such call
//! lexically owned by the wrapper:
//!
//! * `calls`: function or method names (last path segment) whose call must be scoped
//!   (`raw_stream`). A call is the name followed by `(`, or by a turbofish and `(`; a definition
//!   (`fn raw_stream`) is not a call.
//! * `within`: the wrappers (`run_lib_call`). A call is scoped when it sits inside a closure that
//!   is a direct argument of a wrapper call (`run_lib_call(t, || ..)`), or inside a closure bound
//!   by `let name = |..| ..` whose every other mention in the enclosing function is a direct
//!   argument of a wrapper call. A `None => call()` arm beside `Some(t) => run_lib_call(t, call)`
//!   runs the closure outside the wrapper, so it is a finding that names the escaping line.
//! * `carriers`: `[{ file, item }]`, functions that may make the calls anywhere in their body
//!   (thin wrappers around one vendor call). A call of a carrier's name is itself judged like a
//!   call in `calls`, so a carrier's callers must scope it in turn.
//! * `allow`: `[{ file, item }]`, the per-item baseline: findings inside function `item` of
//!   `file` are kept out. An entry that keeps out no finding is itself a finding, so the list
//!   only shrinks.
//! * `reason`, `help`: appended to each message, and the help line.
//!
//! Names are matched by last segment within the instance's files; scope the instance to the code
//! that defines and uses them.
//!
//! ```toml
//! [ast.rules.raw-stream-in-capture]
//! kind = "scoped_calls"
//! include = ["tcb/*-ffi/**"]
//! calls = ["raw_stream"]
//! within = ["run_lib_call"]
//! carriers = [{ file = "tcb/cuda-ffi/src/blas.rs", item = "gemm_ws" }]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ClosureInfo, FnInfo, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "scoped_calls";
/// One-line summary.
pub const SUMMARY: &str =
    "configured calls happen only inside a closure that a configured wrapper runs";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("calls", NameKind::Fn),
    NameParam::new("within", NameKind::Fn),
    NameParam::new("carriers[].item", NameKind::Fn),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Item {
    file: String,
    item: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    calls: Vec<String>,
    within: Vec<String>,
    #[serde(default)]
    carriers: Vec<Item>,
    #[serde(default)]
    allow: Vec<Item>,
    reason: Option<String>,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or an empty `calls` or `within`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.calls.is_empty() || p.within.is_empty() {
        bail!("rule `{ID}`: `calls` and `within` must be non-empty");
    }
    Ok(Box::new(Rule(p)))
}

/// The last segment of an item name (`Type::name` -> `name`).
fn last(item: &str) -> &str {
    item.rsplit("::").next().unwrap_or(item)
}

/// `item` names `func` (its bare name, or `Type::name`).
fn names(item: &str, func: &FnInfo) -> bool {
    item == func.name
        || func
            .impl_self
            .as_ref()
            .is_some_and(|s| item == format!("{s}::{}", func.name))
}

/// The index after a turbofish `::<..>` starting at `i`, or `i` when none starts there.
fn after_turbofish(toks: &[Tok], i: usize) -> usize {
    let is = |k: usize, s: &str| toks.get(k).is_some_and(|t| t.text == s);
    if !(is(i, ":") && is(i + 1, ":") && is(i + 2, "<")) {
        return i;
    }
    let mut depth = 0usize;
    for (k, t) in toks.iter().enumerate().skip(i + 2) {
        match t.text.as_str() {
            "<" => depth += 1,
            ">" => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return k + 1;
                }
            }
            "(" | ")" | "{" | "}" | ";" => return i,
            _ => {}
        }
    }
    i
}

/// The name called by the argument list whose `(` is at `open`: the identifier before it (past
/// a turbofish), for a call `f(..)`, a path call `a::f(..)` or a method call `x.f(..)`.
fn callee_of(toks: &[Tok], open: usize) -> Option<&str> {
    let mut k = open.checked_sub(1)?;
    if toks[k].text == ">" {
        // Skip back over a turbofish `::<..>`.
        let mut depth = 0usize;
        loop {
            match toks[k].text.as_str() {
                ">" => depth += 1,
                "<" => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
            k = k.checked_sub(1)?;
        }
        k = k.checked_sub(3)?; // the `::` before `<`, then the name
    }
    (toks[k].kind == TokKind::Ident).then_some(toks[k].text.as_str())
}

/// For the token at `i`, the call it is a direct argument of: the callee of the innermost
/// unclosed `(` before it, when `i` is at that group's top level.
fn direct_arg_of(toks: &[Tok], i: usize) -> Option<&str> {
    let mut depth = 0usize;
    for k in (0..i).rev() {
        match toks[k].kind {
            TokKind::Close => depth += 1,
            TokKind::Open if depth > 0 => depth -= 1,
            TokKind::Open => return (toks[k].text == "(").then(|| callee_of(toks, k)).flatten(),
            _ => {}
        }
    }
    None
}

fn inside(c: &ClosureInfo, at: (u32, u32)) -> bool {
    (c.line, c.col) <= at && at <= c.end
}

impl Rule {
    /// Whether closure `c` runs only under a wrapper; `Err(line)` names an escaping mention of a
    /// bound closure.
    fn closure_scoped(&self, f: &ParsedFile, func: &FnInfo, c: &ClosureInfo) -> Result<bool, u32> {
        if let Some(callee) = &c.arg_of {
            return Ok(self.0.within.contains(callee));
        }
        let Some(name) = &c.bound_to else {
            return Ok(false);
        };
        let toks = f.tokens_between((func.line, 1), (func.end_line, u32::MAX));
        let mut any = false;
        for (k, t) in toks.iter().enumerate() {
            if !t.is_ident(name) || (t.line, t.col) < (c.line, c.col) {
                continue;
            }
            // The binding itself (`let name =`, `let mut name =`).
            let prev = k.checked_sub(1).map(|j| toks[j].text.as_str());
            if matches!(prev, Some("let" | "mut")) {
                continue;
            }
            if inside(c, (t.line, t.col)) {
                continue;
            }
            any = true;
            if !direct_arg_of(toks, k)
                .is_some_and(|callee| self.0.within.iter().any(|w| w == callee))
            {
                return Err(t.line);
            }
        }
        Ok(any)
    }
}

impl Rule {
    /// When token `i` is an unscoped call of a name in `raw`: its enclosing function and, for a
    /// call in a bound closure that escapes, the closure's name and the escaping line.
    fn unscoped<'f>(
        &self,
        f: &'f ParsedFile,
        raw: &[&str],
        i: usize,
    ) -> Option<(&'f FnInfo, Option<(String, u32)>)> {
        let toks = &f.tokens;
        let t = &toks[i];
        if t.kind != TokKind::Ident || !raw.contains(&t.text.as_str()) {
            return None;
        }
        if toks
            .get(after_turbofish(toks, i + 1))
            .is_none_or(|n| n.text != "(")
            || (i > 0 && toks[i - 1].is_ident("fn"))
        {
            return None;
        }
        let at = (t.line, t.col);
        let func = f
            .fns
            .iter()
            .filter(|x| (x.line..=x.end_line).contains(&t.line))
            .min_by_key(|x| x.end_line - x.line)?;
        if self
            .0
            .carriers
            .iter()
            .any(|c| c.file == f.path && names(&c.item, func))
        {
            return None;
        }
        let mut enclosing: Vec<&ClosureInfo> =
            f.closures.iter().filter(|c| inside(c, at)).collect();
        enclosing.sort_by_key(|c| std::cmp::Reverse((c.line, c.col)));
        for c in enclosing {
            match self.closure_scoped(f, func, c) {
                Ok(true) => return None,
                Ok(false) => {}
                Err(line) => {
                    return Some((func, Some((c.bound_to.clone().unwrap_or_default(), line))));
                }
            }
        }
        Some((func, None))
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let reason = self
            .0
            .reason
            .as_deref()
            .map_or_else(String::new, |r| format!(" {r}"));
        let within = self.0.within.join("`/`");
        let help = self.0.help.clone().unwrap_or_else(|| {
            format!("make the call inside a closure passed to `{within}`, and run that closure nowhere else")
        });
        let raw: Vec<&str> = self
            .0
            .calls
            .iter()
            .map(String::as_str)
            .chain(self.0.carriers.iter().map(|c| last(&c.item)))
            .collect();
        let allows: Vec<&Item> = self.0.allow.iter().filter(|a| a.file == f.path).collect();
        let mut used = vec![false; allows.len()];
        for (i, t) in f.tokens.iter().enumerate() {
            let Some((func, escape)) = self.unscoped(f, &raw, i) else {
                continue;
            };
            if let Some(k) = allows.iter().position(|a| names(&a.item, func)) {
                used[k] = true;
                continue;
            }
            let why = escape.map_or_else(
                || format!("outside a closure that only `{within}` runs"),
                |(name, line)| {
                    format!("in closure `{name}`, which line {line} also runs outside `{within}`")
                },
            );
            out.push(
                Diagnostic::at(
                    &f.path,
                    t.line,
                    t.col,
                    format!(
                        "{}::{}: `{}()` called {why}{reason}",
                        f.path, func.name, t.text
                    ),
                )
                .help(help.clone()),
            );
        }
        for (a, _) in allows.iter().zip(&used).filter(|(_, u)| !**u) {
            out.push(
                Diagnostic::at(
                    &f.path,
                    1,
                    1,
                    format!("allow entry `{}` keeps out no finding", a.item),
                )
                .help("remove the entry: the item makes no unscoped call any more (or is gone)"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "calls = [\"raw_stream\"]\nwithin = [\"run_lib_call\"]\n";
    const FILE: &str = "tcb/ffi/src/blas.rs";

    fn run(src: &str, extra: &str) -> Vec<String> {
        check_snippet("scoped_calls", &format!("{CFG}{extra}"), &[(FILE, src)])
            .unwrap()
            .into_iter()
            .map(|d| format!("{}: {}", d.line, d.message))
            .collect()
    }

    #[test]
    fn a_closure_passed_to_the_wrapper_passes() {
        let src = "impl L {\n    fn ok(&self, s: &Rt, t: [u64; 4]) -> R {\n        \
                   unsafe { s.run_lib_call(t, || mm(s.raw_stream())) }\n    }\n\
                   fn ok2(&self, s: &Rt, t: [u64; 4]) -> R {\n        let call = || mm(s.raw_stream());\n        \
                   unsafe { s.run_lib_call(t, call) }\n    }\n}\n";
        assert_eq!(run(src, ""), Vec::<String>::new());
    }

    #[test]
    fn a_direct_call_is_refused() {
        let src = "fn bad(s: &Rt) -> R {\n    mm(s.raw_stream())\n}\nimpl Rt {\n    fn raw_stream(&self) -> P { self.s }\n}\n";
        let d = run(src, "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].starts_with("2: ")
                && d[0].contains(
                    "::bad: `raw_stream()` called outside a closure that only `run_lib_call` runs"
                ),
            "{d:#?}"
        );
    }

    #[test]
    fn a_bound_closure_also_run_directly_is_refused() {
        // The shape of today's vendor wrappers: the untagged arm runs the call unrecorded.
        let src = "fn matmul_raw(s: &Rt, tag: Option<[u64; 4]>) -> R {\n    let call = || {\n        \
                   mm(s.raw_stream())\n    };\n    match tag {\n        Some(t) => unsafe { s.run_lib_call(t, call) },\n        \
                   None => call(),\n    }\n}\n";
        let d = run(src, "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("in closure `call`, which line 7 also runs outside `run_lib_call`"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_closure_given_to_another_call_is_refused() {
        let src = "fn bad(s: &Rt) -> R {\n    other(|| mm(s.raw_stream()))\n}\n";
        assert_eq!(run(src, "").len(), 1);
    }

    #[test]
    fn carriers_pass_and_their_callers_are_judged() {
        let src = "impl L {\n    pub fn gemm(&self, s: &Rt) -> R { mm(s.raw_stream()) }\n    \
                   pub fn gemm_tagged(&self, s: &Rt, t: [u64; 4]) -> R {\n        \
                   unsafe { s.run_lib_call(t, || self.gemm(s)) }\n    }\n    \
                   pub fn leak(&self, s: &Rt) -> R { self.gemm::<u8>(s) }\n}\n";
        let d = run(
            src,
            &format!("carriers = [{{ file = \"{FILE}\", item = \"L::gemm\" }}]\n"),
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].starts_with("6: ") && d[0].contains("::leak: `gemm()` called"),
            "{d:#?}"
        );
    }

    #[test]
    fn allow_keeps_out_one_item_and_reports_an_unused_entry() {
        let src = "fn kept(s: &Rt) -> R { mm(s.raw_stream()) }\nfn other(s: &Rt) -> R { mm(s.raw_stream()) }\n";
        let d = run(
            src,
            &format!(
                "allow = [{{ file = \"{FILE}\", item = \"kept\" }}, {{ file = \"{FILE}\", item = \"gone\" }}]\n"
            ),
        );
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d.iter()
                .any(|m| m.starts_with("2: ") && m.contains("::other:")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|m| m.contains("allow entry `gone` keeps out no finding")),
            "{d:#?}"
        );
    }

    #[test]
    fn empty_configuration_is_refused() {
        assert!(
            check_snippet(
                "scoped_calls",
                "calls = []\nwithin = [\"w\"]",
                &[(FILE, "")]
            )
            .is_err()
        );
        assert!(
            check_snippet(
                "scoped_calls",
                "calls = [\"c\"]\nwithin = []",
                &[(FILE, "")]
            )
            .is_err()
        );
    }
}
