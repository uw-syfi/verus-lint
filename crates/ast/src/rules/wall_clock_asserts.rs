//! `wall_clock_asserts`: no `assert!` bounds how long something took by the wall clock.
//!
//! A test process shares its host. Waiting for a core counts as elapsed time, so `assert!(t.elapsed() <
//! Duration::from_secs(25))` fails on a busy host though the code under test is unchanged. Bound the
//! thread's CPU time or count the operations instead. A test of a wait (the wait ended at a refusal, not
//! at its timeout) has no CPU time to read: keep it far under the timeout it rules out, with an allow
//! comment naming that timeout.
//!
//! Found: in the first argument of `assert!` or `debug_assert!`, an elapsed time that is less than something
//! (`t.elapsed() < d`, `d >= t.elapsed().as_secs()`). An elapsed time is a call of `elapsed` or
//! `duration_since`, or a name the same function binds to an expression holding one (`let took =
//! t.elapsed();`). A lower bound (`t.elapsed() >= d`) holds on any host and passes, and so does a loop
//! condition. A time that a helper returns is not seen, so a count of the findings is a floor.
//!
//! Set `tests = true` on the instance: these asserts are in test code.
//!
//! ```toml
//! [ast.rules.wall-clock-asserts]
//! kind = "wall_clock_asserts"
//! tests = true
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "wall_clock_asserts";
/// One-line summary.
pub const SUMMARY: &str = "no `assert!` bounds a duration read from the wall clock";

/// The calls that read how much time passed.
const CLOCKS: [&str; 2] = ["elapsed", "duration_since"];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

/// The index after the group that opens at `open`.
fn after_group(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
    }
    toks.len()
}

/// Whether token `i` starts a clock call (`elapsed(`).
fn clock_call(toks: &[Tok], i: usize) -> bool {
    CLOCKS.iter().any(|c| toks[i].is_ident(c)) && toks.get(i + 1).is_some_and(|n| n.is_punct("("))
}

/// The names `body` binds by `let` to an expression holding a clock call.
fn clock_names(body: &[Tok]) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    for (i, t) in body.iter().enumerate() {
        if !t.is_ident("let") {
            continue;
        }
        let name = if body.get(i + 1).is_some_and(|n| n.is_ident("mut")) {
            i + 2
        } else {
            i + 1
        };
        let Some(n) = body.get(name).filter(|n| n.kind == TokKind::Ident) else {
            continue;
        };
        if !body.get(name + 1).is_some_and(|n| n.is_punct("=")) {
            continue;
        }
        // The bound expression, up to its `;`: a clock call inside a block or a call of it is another value.
        let mut j = name + 2;
        while j < body.len() && !body[j].is_punct(";") {
            if clock_call(body, j) {
                out.insert(n.text.as_str());
                break;
            }
            j = if body[j].kind == TokKind::Open {
                after_group(body, j)
            } else {
                j + 1
            };
        }
    }
    out
}

/// The first elapsed time of `arg` that is less than something.
fn bounded(arg: &[Tok], names: &BTreeSet<&str>) -> Option<usize> {
    (0..arg.len()).find(|&i| {
        let call = clock_call(arg, i);
        let field = i > 0 && arg[i - 1].is_punct(".");
        let name = arg[i].kind == TokKind::Ident && names.contains(arg[i].text.as_str()) && !field;
        if !call && !name {
            return false;
        }
        // Past the call and any method on the time (`.as_secs_f64()`).
        let mut end = if call { after_group(arg, i + 1) } else { i + 1 };
        while end + 2 < arg.len()
            && arg[end].is_punct(".")
            && arg[end + 1].kind == TokKind::Ident
            && arg[end + 2].is_punct("(")
        {
            end = after_group(arg, end + 2);
        }
        if arg.get(end).is_some_and(|t| t.is_punct("<")) {
            return true;
        }
        // `d > t.elapsed()`: back over the receiver's path to the comparison.
        let mut start = i;
        while start >= 2 && arg[start - 1].is_punct(".") && arg[start - 2].kind == TokKind::Ident {
            start -= 2;
        }
        let before = |k: usize| start.checked_sub(k).map(|p| &arg[p]);
        before(1).is_some_and(|t| t.is_punct(">"))
            || (before(1).is_some_and(|t| t.is_punct("="))
                && before(2).is_some_and(|t| t.is_punct(">")))
    })
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let toks = &f.tokens;
        for func in f.fns.iter().filter(|x| x.has_body) {
            let Some((start, end)) = func.body_span else {
                continue;
            };
            let a = toks.partition_point(|t| (t.line, t.col) < start);
            let b = toks.partition_point(|t| (t.line, t.col) <= end).max(a);
            let body = &toks[a..b];
            if !(0..body.len()).any(|i| clock_call(body, i)) {
                continue;
            }
            let names = clock_names(body);
            for i in 0..body.len() {
                let is_assert = (body[i].is_ident("assert") || body[i].is_ident("debug_assert"))
                    && body.get(i + 1).is_some_and(|t| t.is_punct("!"))
                    && body.get(i + 2).is_some_and(|t| t.kind == TokKind::Open);
                if !is_assert {
                    continue;
                }
                // The first argument: up to a comma outside any group.
                let last = after_group(body, i + 2) - 1;
                let mut stop = i + 3;
                while stop < last && !body[stop].is_punct(",") {
                    stop = if body[stop].kind == TokKind::Open {
                        after_group(body, stop)
                    } else {
                        stop + 1
                    };
                }
                if bounded(&body[i + 3..stop.min(last)], &names).is_some() {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            body[i].line,
                            body[i].col,
                            "assert bounds a time read from the wall clock".to_string(),
                        )
                        .help(self.0.help.as_deref().unwrap_or(
                            "a busy host makes it fail: bound the thread's CPU time or count operations",
                        )),
                    );
                }
            }
        }
        // A nested function's body is also its outer function's.
        out.sort_by_key(|d| (d.line, d.col));
        out.dedup_by_key(|d| (d.line, d.col));
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    fn lines(src: &str) -> Vec<u32> {
        let d = check_snippet("wall_clock_asserts", "", &[("a/src/lib.rs", src)]).unwrap();
        d.iter().map(|d| d.line).collect()
    }

    #[test]
    fn an_upper_bound_on_elapsed_time_is_found() {
        let src = "fn a() {\n\
                   let t = Instant::now();\n\
                   assert!(t.elapsed() < Duration::from_secs(1), \"late {:?}\", t.elapsed());\n\
                   assert!(t.elapsed().as_secs_f64() <= 25.0);\n\
                   assert!(ok && s.t0.elapsed() < LIMIT);\n\
                   assert!(LIMIT > t.elapsed());\n\
                   debug_assert!(LIMIT >= t.elapsed());\n\
                   let took = b.duration_since(a);\n\
                   let mut ms = t.elapsed().as_millis();\n\
                   assert!(took < LIMIT && n == 3);\n\
                   assert!(ms < 5);\n}\n";
        assert_eq!(lines(src), [3, 4, 5, 6, 7, 10, 11]);
    }

    #[test]
    fn a_lower_bound_a_poll_and_another_value_pass() {
        let src = "fn a() {\n\
                   assert!(t.elapsed() >= Duration::from_millis(300));\n\
                   assert!(FLOOR < t.elapsed());\n\
                   while t.elapsed() < LIMIT { step(); }\n\
                   assert!(count < 3, \"after {:?}\", t.elapsed());\n\
                   let n = run(|| t.elapsed());\n\
                   assert!(n < 3);\n\
                   assert!(row.took < 3);\n\
                   assert_eq!(stop_within(w, LIMIT), Some(true));\n}\n\
                   fn b() { let took = cpu_secs() - start; assert!(took < 25.0); }\n\
                   fn c() { let took = t.elapsed(); fn d() { assert!(1 < 2); } }\n";
        assert_eq!(lines(src), [] as [u32; 0]);
    }
}
