//! `asserted_causes`: every cause a check refuses with is asserted by a test that reads the whole refusal.
//!
//! A check that returns `Result<_, Refusal>` can refuse for many causes. A test that asserts only
//! `check(x).is_err()` passes when the check refuses for another reason than the one the test plants, so it
//! does not show that the planted defect is found. A cause that no test names may never be returned at all.
//! Both halves are judged per crate:
//!
//! 1. A cause of the crate's exec code outside tests is named in its test code. The causes are: a `const` of
//!    type `&'static str`; an exec function without parameters that returns `&'static str`; and a string
//!    literal in the body of any other exec function (the arguments of a message macro, such as `panic!`, and
//!    of `expect` are no causes, nor is `""`). Test code names a const by its name, a function by calling it,
//!    and any of them by repeating its text. An import is no use.
//! 2. Test code asserts no less than the whole refusal. Refused there: `.is_err()`; a negated `.is_ok()`
//!    (`!x.is_ok()`, `x.is_ok() == false`, `assert_eq!(x.is_ok(), false)`); the negated call of a test helper that
//!    returns `.is_ok()` as a `bool`; and a pattern of the refusal type that leaves out one of `fields`
//!    (`Refusal::Failed { cause, .. }` without `rule`) or every value of a tuple variant
//!    (`Refusal::Unsupported(_)`). `x.is_ok()` as it stands (the check accepts) passes.
//!
//! * `refusals`: the names of the refusal enums (`["Refusal", "LibraryRefusal"]`).
//! * `fields`: the fields a pattern of one of its variants with named fields must read (`["rule", "cause"]`), of those
//!   the variant declares. A pattern inside `!matches!(..)` says what did not happen and may read less.
//! * `not_causes`: variants whose value is no cause (`["NotYetChecked"]`): `_` passes in them.
//! * `together`: `true` judges all crates of the instance as one: a cause may be named by a test of any of them, and a
//!   variant's fields are read from the crate that declares it. For a library cut into crates whose tests go through the
//!   top one.
//! * `help`: the help line.
//!
//! Set `tests = true` on the instance: half 2 judges test code. A cause named by a test that asserts something
//! else, and several sites sharing one cause of which a test reaches only one, are not seen: the rule gives a
//! floor, and a reviewer reads the rest.
//!
//! ```toml
//! [ast.rules.refusal-causes-asserted]
//! kind = "asserted_causes"
//! include = ["std/engine/plan-verifier/**"]
//! tests = true
//! refusals = ["Refusal"]
//! fields = ["rule", "cause"]
//! not_causes = ["NotYetChecked"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, FnMode, ParsedFile, SiteKind, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "asserted_causes";
/// One-line summary.
pub const SUMMARY: &str =
    "every cause a check refuses with is named by a test, and tests assert the whole refusal";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("refusals", NameKind::Type),
    NameParam::new("fields", NameKind::Field),
    NameParam::new("not_causes", NameKind::Item),
];

/// Macros whose string arguments are messages.
const MESSAGES: [&str; 15] = [
    "panic",
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "unreachable",
    "unimplemented",
    "todo",
    "format",
    "print",
    "println",
    "eprintln",
    "write",
];

const HELP: &str = "assert the whole refusal: `assert_eq!(check(&x), Err(Refusal::Failed { rule, cause, .. }))` \
                    with every field written, or `matches!` on a pattern that names them";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    refusals: Vec<String>,
    fields: Vec<String>,
    #[serde(default)]
    not_causes: Vec<String>,
    #[serde(default)]
    together: bool,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or an empty `refusals` or `fields`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.refusals.is_empty() || p.fields.is_empty() {
        bail!("rule `{ID}`: `refusals` and `fields` must be non-empty");
    }
    Ok(Box::new(Rule(p)))
}

/// A cause: what the message calls it, how test code names it, and where it is.
struct Cause<'a> {
    what: String,
    name: Named<'a>,
    file: &'a str,
    line: u32,
    col: u32,
}

enum Named<'a> {
    Const(&'a str),
    Call(&'a str),
    Text(&'a str),
}

/// The index of the token that closes the group opened at `open` (the last token when none does).
fn close_of(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
    }
    toks.len().saturating_sub(1)
}

/// The index of the token that opens the group closed at `close`.
fn open_of(toks: &[Tok], close: usize) -> usize {
    let mut depth = 0usize;
    for i in (0..=close).rev() {
        match toks[i].kind {
            TokKind::Close => depth += 1,
            TokKind::Open => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
    }
    0
}

fn punct(toks: &[Tok], i: usize, s: &str) -> bool {
    toks.get(i).is_some_and(|t| t.is_punct(s))
}

/// The tokens of a function's body.
fn body<'a>(f: &'a ParsedFile, func: &FnInfo) -> &'a [Tok] {
    func.body_span
        .map_or(&[], |(from, to)| f.tokens_between(from, to))
}

fn is_text(ty: &str) -> bool {
    matches!(ty, "&'staticstr" | "&str")
}

/// The function returns one text (`-> &'static str`, `-> (r: &'static str)`).
fn returns_text(func: &FnInfo) -> bool {
    let out = func.output.as_str();
    is_text(out)
        || out
            .strip_prefix('(')
            .and_then(|o| o.strip_suffix(')'))
            .and_then(|o| o.split_once(':'))
            .is_some_and(|(_, ty)| is_text(ty))
}

/// The causes of one file's exec code outside tests.
fn causes<'a>(f: &'a ParsedFile, out: &mut Vec<Cause<'a>>) {
    let test = |line: u32| f.is_test_line(line);
    for s in &f.type_sites {
        if s.kind == SiteKind::Const
            && s.nodes.first().is_some_and(|n| is_text(n))
            && s.owner != "_"
            && !test(s.line)
        {
            out.push(Cause {
                what: format!("`{}`", s.owner),
                name: Named::Const(s.owner.rsplit("::").next().unwrap_or(&s.owner)),
                file: &f.path,
                line: s.line,
                col: s.col,
            });
        }
    }
    let mut seen = BTreeSet::new();
    for func in &f.fns {
        if func.mode != FnMode::Exec || !func.has_body || test(func.line) {
            continue;
        }
        if func.params.is_empty() && returns_text(func) {
            out.push(Cause {
                what: format!("`{}()`", func.name),
                name: Named::Call(&func.name),
                file: &f.path,
                line: func.line,
                col: func.col,
            });
            continue;
        }
        let toks = body(f, func);
        let mut i = 0;
        while i < toks.len() {
            let message = (MESSAGES.iter().any(|m| toks[i].is_ident(m)) && punct(toks, i + 1, "!"))
                .then_some(i + 2)
                .or_else(|| toks[i].is_ident("expect").then_some(i + 1))
                // An attribute: `#[allow(.., reason = "..")]`.
                .or_else(|| toks[i].is_punct("#").then_some(i + 1))
                .filter(|&o| toks.get(o).is_some_and(|t| t.kind == TokKind::Open));
            if let Some(open) = message {
                i = close_of(toks, open) + 1;
                continue;
            }
            let t = &toks[i];
            // `b".."` and `c".."` are data. A nested function's body is also its outer function's.
            if let Some(text) = t.str_value().filter(|s| !s.is_empty())
                && !t.text.starts_with(['b', 'c'])
                && seen.insert((t.line, t.col))
            {
                out.push(Cause {
                    what: format!("\"{text}\""),
                    name: Named::Text(text),
                    file: &f.path,
                    line: t.line,
                    col: t.col,
                });
            }
            i += 1;
        }
    }
}

/// What test code names: identifiers, called identifiers and string texts, imports left out.
#[derive(Default)]
struct Uses<'a> {
    idents: BTreeSet<&'a str>,
    calls: BTreeSet<&'a str>,
    texts: BTreeSet<&'a str>,
}

impl<'a> Uses<'a> {
    fn read(&mut self, f: &'a ParsedFile) {
        let toks = &f.tokens;
        let mut i = 0;
        while i < toks.len() {
            let t = &toks[i];
            if t.is_ident("use") {
                while i < toks.len() && !toks[i].is_punct(";") {
                    i += 1;
                }
                continue;
            }
            if f.is_test_line(t.line) {
                if t.kind == TokKind::Ident {
                    self.idents.insert(&t.text);
                    if punct(toks, i + 1, "(") && !(i > 0 && toks[i - 1].is_ident("fn")) {
                        self.calls.insert(&t.text);
                    }
                } else if let Some(s) = t.str_value() {
                    self.texts.insert(s);
                }
            }
            i += 1;
        }
    }

    fn name(&self, c: &Named<'_>) -> bool {
        match c {
            Named::Const(n) => self.idents.contains(n),
            Named::Call(n) => self.calls.contains(n),
            Named::Text(s) => self.texts.contains(s),
        }
    }
}

/// The index where the postfix expression that ends just before token `end` starts: back over names, paths,
/// field reads, calls with their turbofish, indexing and `?`.
fn receiver_start(toks: &[Tok], end: usize) -> usize {
    let mut start = end;
    while let Some(k) = start.checked_sub(1) {
        let t = &toks[k];
        start = match t.kind {
            TokKind::Close => open_of(toks, k),
            TokKind::Ident if !matches!(t.text.as_str(), "return" | "in" | "if" | "match") => k,
            TokKind::Literal => k,
            TokKind::Punct { .. } if matches!(t.text.as_str(), "." | ":" | "?") => k,
            // A turbofish `f::<A, B<C>>(..)`: back to its `<`.
            TokKind::Punct { .. } if t.text == ">" => {
                let mut depth = 0usize;
                let Some(lt) = (0..=k).rev().find(|&j| {
                    if toks[j].is_punct(">") {
                        depth += 1;
                    } else if toks[j].is_punct("<") {
                        depth -= 1;
                    }
                    depth == 0
                }) else {
                    return start;
                };
                if !(lt > 0 && toks[lt - 1].is_punct(":")) {
                    return start;
                }
                lt
            }
            _ => return start,
        };
    }
    start
}

/// The bool expression `toks[start..end]` is asserted false: negated, compared with `false`, or an argument of
/// `assert_eq!` beside `false`.
fn negated(toks: &[Tok], start: usize, end: usize) -> bool {
    if start > 0 && toks[start - 1].is_punct("!") {
        return true;
    }
    let ident =
        |i: Option<usize>, s: &str| i.and_then(|i| toks.get(i)).is_some_and(|t| t.is_ident(s));
    if punct(toks, end, "=") && punct(toks, end + 1, "=") && ident(Some(end + 2), "false") {
        return true;
    }
    if punct(toks, end, "!") && punct(toks, end + 1, "=") && ident(Some(end + 2), "true") {
        return true;
    }
    // `assert_eq!(x, false, ..)` and `assert_eq!(false, x, ..)`; `assert_ne!` with `true`.
    let (open, other) = if start > 0 && toks[start - 1].is_punct("(") {
        if !punct(toks, end, ",") {
            return false;
        }
        (start - 1, end + 1)
    } else if start > 2 && toks[start - 1].is_punct(",") && toks[start - 3].is_punct("(") {
        (start - 3, start - 2)
    } else {
        return false;
    };
    let mac = open.checked_sub(2);
    punct(toks, open.wrapping_sub(1), "!")
        && (ident(mac, "assert_eq") && ident(Some(other), "false")
            || ident(mac, "assert_ne") && ident(Some(other), "true"))
}

/// The test helpers of a file that return `.is_ok()` as a bool: functions `-> bool` and closures bound by `let`.
fn ok_helpers(f: &ParsedFile) -> BTreeSet<&str> {
    let reads_ok = |toks: &[Tok]| {
        (0..toks.len()).any(|i| toks[i].is_ident("is_ok") && i > 0 && toks[i - 1].is_punct("."))
    };
    let fns = f.fns.iter().filter(|x| {
        f.is_test_line(x.line)
            && (x.output == "bool" || x.output.ends_with(":bool)"))
            && reads_ok(body(f, x))
    });
    // A closure's result is a bool when its expression ends in `.is_ok()` (`end` is its last character).
    let closures = f.closures.iter().filter(|c| {
        let toks = f.tokens_between((c.line, c.col), (c.end.0, c.end.1 + 1));
        let end = toks.len() - toks.iter().rev().take_while(|t| t.is_punct("}")).count();
        f.is_test_line(c.line) && end > 3 && toks[end - 3].is_ident("is_ok")
    });
    fns.map(|x| x.name.as_str())
        .chain(closures.filter_map(|c| c.bound_to.as_deref()))
        .collect()
}

/// The named fields of a crate's enum variants, `E::V` -> fields.
type VariantFields<'a> = BTreeMap<&'a str, BTreeSet<&'a str>>;

/// Token `i` is inside a `!matches!(..)`.
fn in_negated_matches(toks: &[Tok], i: usize) -> bool {
    let mut depth = 0usize;
    for k in (3..i).rev() {
        match toks[k].kind {
            TokKind::Close => depth += 1,
            TokKind::Open if depth > 0 => depth -= 1,
            TokKind::Open
                if toks[k - 1].is_punct("!")
                    && toks[k - 2].is_ident("matches")
                    && toks[k - 3].is_punct("!") =>
            {
                return true;
            }
            // A block or a statement: past every macro call.
            TokKind::Open if toks[k].text == "{" => return false,
            _ => {}
        }
    }
    false
}

impl Rule {
    /// What the refusal variant at token `i` (`Refusal :: V`) leaves out, or `None` when it is whole.
    fn left_out(&self, toks: &[Tok], i: usize, declared: &VariantFields<'_>) -> Option<String> {
        if !(self.0.refusals.iter().any(|r| toks[i].text == *r)
            && punct(toks, i + 1, ":")
            && punct(toks, i + 2, ":"))
        {
            return None;
        }
        let variant = toks.get(i + 3).filter(|t| t.kind == TokKind::Ident)?;
        if self.0.not_causes.iter().any(|c| variant.text == *c) {
            return None;
        }
        let open = i + 4;
        let group = toks.get(open).filter(|t| t.kind == TokKind::Open)?;
        let close = close_of(toks, open);
        let at = |v: &str| format!("`{}::{v}`", toks[i].text);
        if group.is_punct("(") {
            let none = toks[open + 1..close]
                .iter()
                .all(|t| t.is_ident("_") || t.is_punct(",") || t.is_punct("."));
            return none.then(|| format!("{} without its value", at(&variant.text)));
        }
        if !group.is_punct("{") {
            return None;
        }
        if in_negated_matches(toks, i) {
            return None;
        }
        let known = declared.get(format!("{}::{}", toks[i].text, variant.text).as_str());
        // The fields at the group's top level: a name after `{` or `,`, not bound to `_`.
        let mut read = BTreeSet::new();
        let mut k = open + 1;
        while k < close {
            if toks[k].kind == TokKind::Open {
                k = close_of(toks, k) + 1;
                continue;
            }
            let first = toks[k - 1].is_punct("{") && k == open + 1 || toks[k - 1].is_punct(",");
            let ignored =
                punct(toks, k + 1, ":") && toks.get(k + 2).is_some_and(|t| t.is_ident("_"));
            if first && toks[k].kind == TokKind::Ident && !ignored {
                read.insert(toks[k].text.as_str());
            }
            k += 1;
        }
        let missing: Vec<String> = self
            .0
            .fields
            .iter()
            .filter(|x| known.is_none_or(|k| k.contains(x.as_str())) && !read.contains(x.as_str()))
            .map(|x| format!("`{x}`"))
            .collect();
        (!missing.is_empty())
            .then(|| format!("{} without {}", at(&variant.text), missing.join(" and ")))
    }

    /// Half 2 on one file's test code.
    fn weak_asserts(
        &self,
        f: &ParsedFile,
        declared: &VariantFields<'_>,
        out: &mut Vec<Diagnostic>,
    ) {
        let toks = &f.tokens;
        let helpers = ok_helpers(f);
        for (i, t) in toks.iter().enumerate() {
            if t.kind != TokKind::Ident || !f.is_test_line(t.line) {
                continue;
            }
            let method = i > 0 && toks[i - 1].is_punct(".") && punct(toks, i + 1, "(");
            let call = punct(toks, i + 1, "(") && !method && !(i > 0 && toks[i - 1].is_ident("fn"));
            let message = if method && t.is_ident("is_err") {
                "a test asserts `.is_err()`: any refusal passes, whatever its cause".to_string()
            } else if method
                && t.is_ident("is_ok")
                && negated(toks, receiver_start(toks, i), close_of(toks, i + 1) + 1)
            {
                "a test asserts a negated `.is_ok()`: any refusal passes, whatever its cause"
                    .to_string()
            } else if call
                && helpers.contains(t.text.as_str())
                && negated(toks, receiver_start(toks, i), close_of(toks, i + 1) + 1)
            {
                format!(
                    "a test asserts that `{}(..)`, which returns `.is_ok()`, is false: any refusal passes, whatever \
                     its cause",
                    t.text
                )
            } else if let Some(less) = self.left_out(toks, i, declared) {
                format!("a test reads {less}: it does not assert the whole refusal")
            } else {
                continue;
            };
            out.push(
                Diagnostic::at(&f.path, t.line, t.col, message)
                    .help(self.0.help.as_deref().unwrap_or(HELP)),
            );
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Crate
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        // One crate at a time, or all of them at once.
        let size = if self.0.together {
            ctx.crates().len().max(1)
        } else {
            1
        };
        for group in ctx.crates().chunks(size) {
            let files = || group.iter().flat_map(|c| ctx.crate_files(c));
            let (mut all, mut uses) = (Vec::new(), Uses::default());
            let mut declared = VariantFields::new();
            for s in files().flat_map(|f| &f.type_sites) {
                if let (SiteKind::Field, Some(name)) = (s.kind, &s.name) {
                    declared.entry(&s.owner).or_default().insert(name);
                }
            }
            for f in files() {
                causes(f, &mut all);
                uses.read(f);
                self.weak_asserts(f, &declared, out);
            }
            for cause in all.iter().filter(|x| !uses.name(&x.name)) {
                out.push(
                    Diagnostic::at(
                        cause.file,
                        cause.line,
                        cause.col,
                        format!("no test names the cause {}", cause.what),
                    )
                    .help(self.0.help.as_deref().unwrap_or(HELP)),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "tests = true\nrefusals = [\"Refusal\", \"LibraryRefusal\"]\nfields = [\"rule\", \"cause\"]\n\
                       not_causes = [\"NotYetChecked\"]\n";

    /// `(line, message)` of each finding in a crate whose library is `src` and whose test module is `test`.
    fn found(src: &str, test: &str) -> Vec<(u32, String)> {
        let lib = format!("{src}\n#[cfg(test)]\nmod tests {{\nuse super::*;\n{test}\n}}\n");
        check_snippet("asserted_causes", CFG, &[("a/src/lib.rs", &lib)])
            .unwrap()
            .into_iter()
            .map(|d| (d.line, d.message))
            .collect()
    }

    const NO_CONTRACT: &str =
        "verus! {\npub const NO_CONTRACT: &'static str = \"no such contract\";\n}";

    #[test]
    fn a_const_no_test_names_is_found() {
        let got = found(
            NO_CONTRACT,
            "use super::NO_CONTRACT;\n#[test] fn t() { assert!(check(&d()).is_ok()); }",
        );
        assert_eq!(
            got,
            [(2, "no test names the cause `NO_CONTRACT`".to_string())]
        );
    }

    #[test]
    fn crates_judged_together_share_their_tests_and_their_variants() {
        let part = format!("{NO_CONTRACT}\npub enum Refusal {{ Rows {{ rows: u64 }} }}");
        let test = "#[test]\nfn t() { is(NO_CONTRACT); assert!(matches!(c(), Err(Refusal::Rows { rows: 1 }))); }";
        let run = |more: &str, test: &str| -> Vec<(String, u32)> {
            check_snippet(
                "asserted_causes",
                &format!("{CFG}{more}"),
                &[
                    ("a/src/lib.rs", part.as_str()),
                    ("b/src/lib.rs", ""),
                    ("b/tests/t.rs", test),
                ],
            )
            .unwrap()
            .into_iter()
            .map(|d| (d.file.unwrap_or_default(), d.line))
            .collect()
        };
        assert_eq!(run("together = true\n", test), []);
        // Each crate alone: `a` has no test, and `b` does not know the variant's fields.
        let alone = [
            ("a/src/lib.rs".to_string(), 2),
            ("b/tests/t.rs".to_string(), 2),
        ];
        assert_eq!(run("", test), alone);
        // Together, a cause that no test names is still found.
        let none = "#[test]\nfn t() {}";
        assert_eq!(run("together = true\n", none), alone[..1]);
    }

    #[test]
    fn a_const_covered_only_by_is_err_is_found_twice() {
        let got = found(
            NO_CONTRACT,
            "#[test] fn t() { assert!(check(&d()).is_err()); }",
        );
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(got[0].1.contains("NO_CONTRACT") && got[1].1.contains(".is_err()"));
    }

    #[test]
    fn a_const_asserted_in_the_whole_refusal_passes() {
        for test in [
            "#[test] fn t() { assert_eq!(check(&d()), Err(Refusal::Failed { rule: Rule::Ranges, cause: NO_CONTRACT, site, values: vec![] })); }",
            "#[test] fn t() { assert!(matches!(check(&d()), Err(Refusal::Failed { rule: Rule::Ranges, cause: super::NO_CONTRACT, .. }))); }",
            "fn refused(d: &D, cause: &'static str) { assert_eq!(check(d), Err(Refusal::Failed { rule: Rule::Ranges, cause, site })); }\n\
             #[test] fn t() { refused(&d(), NO_CONTRACT); }",
            "#[test] fn t() { match check(&d()) { Err(Refusal::Failed { rule, cause, .. }) => assert_eq!((rule, cause), (Rule::Ranges, NO_CONTRACT)), _ => panic!() } }",
            "#[test] fn t() { assert_eq!(check(&d()), Err(Refusal::Unsupported(\"no such contract\"))); let _ = NO_CONTRACT; }",
        ] {
            assert_eq!(found(NO_CONTRACT, test), [], "{test}");
        }
    }

    #[test]
    fn a_function_cause_counts_when_called() {
        let src = "pub fn view_off_device() -> &'static str { \"a view off its device\" }\n\
                   fn named(r: Rule) -> (c: &'static str) { match r { Rule::A => \"cause a\", _ => \"cause b\" } }";
        let got = found(
            src,
            "#[test] fn t() { assert_eq!(r(), view_off_device()); is(\"cause a\"); }",
        );
        assert_eq!(
            got,
            [(2, "no test names the cause \"cause b\"".to_string())]
        );
        let got = found(
            src,
            "#[test] fn t() { is(\"cause a\"); is(\"cause b\"); let view_off_device = 1; }",
        );
        assert_eq!(
            got,
            [(1, "no test names the cause `view_off_device()`".to_string())]
        );
    }

    #[test]
    fn a_literal_cause_counts_and_messages_proofs_and_tests_do_not() {
        let src = "verus! {\n\
                   fn check(x: u64) -> Result<(), Refusal> {\n\
                   #[allow(clippy::x, reason = \"why\")]\n\
                   let mut cause = \"\";\n\
                   if x > 3 { return Err(Refusal::Unsupported(\"padded history\")); }\n\
                   if x > 2 { cause = \"a late unit\"; }\n\
                   let y = v.get(0).expect(\"checked above\");\n\
                   if x > 9 { panic!(\"never {}\", x); }\n\
                   let m = b\"magic\";\n\
                   refuse(cause)\n}\n\
                   proof fn p() { let s = \"proof text\"; }\n\
                   spec fn q() -> &'static str { \"spec text\" }\n}";
        let got = found(
            src,
            "#[test] fn t() { is(\"padded history\"); let s = \"only a test\"; }",
        );
        assert_eq!(
            got,
            [(6, "no test names the cause \"a late unit\"".to_string())]
        );
    }

    #[test]
    fn a_negated_is_ok_is_found_in_every_form() {
        for weak in [
            "assert!(!check::<A, B<C>>(&d).is_ok());",
            "assert!(check(&d).is_ok() == false);",
            "assert!(check(&d).is_ok() != true);",
            "assert_eq!(check(&d).is_ok(), false);",
            "assert_eq!(false, s.check(&d)?.is_ok(), \"msg\");",
            "assert_ne!(check(&d).is_ok(), true);",
            "if a && !m::check(&d).is_ok() { n += 1; }",
        ] {
            let got = found("", &format!("#[test] fn t() {{ {weak} }}"));
            assert_eq!(got.len(), 1, "{weak}: {got:?}");
            assert!(got[0].1.contains("negated `.is_ok()`"), "{got:?}");
        }
        for fine in [
            "assert!(check(&d).is_ok());",
            "assert_eq!(check(&d).is_ok(), true);",
            "assert!(!list.is_empty() && check(&d).is_ok());",
            "assert_eq!(n, 3); assert!(!done);",
        ] {
            assert_eq!(
                found("", &format!("#[test] fn t() {{ {fine} }}")),
                [],
                "{fine}"
            );
        }
    }

    #[test]
    fn the_negated_call_of_a_helper_that_returns_is_ok_is_found() {
        let helper =
            "fn table(d: Vec<u8>) -> bool { let t = build(d); check_device_table(&t).is_ok() }\n";
        let got = found(
            "",
            &format!(
                "{helper}#[test] fn t() {{ assert!(table(vec![1])); assert!(!table(vec![1, 1])); }}"
            ),
        );
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].1.contains("`table(..)`"), "{got:?}");
        let closure = "#[test] fn t() { let ok = |d: u8| check(d).is_ok(); assert!(ok(1)); assert!(!ok(2)); }";
        assert_eq!(found("", closure).len(), 1);
        // A bool helper that reads no result.
        assert_eq!(
            found(
                "",
                "fn even(n: u8) -> bool { n % 2 == 0 }\n#[test] fn t() { assert!(!even(3)); }"
            ),
            []
        );
    }

    #[test]
    fn a_pattern_that_leaves_out_the_rule_or_the_cause_is_found() {
        for (pattern, less) in [
            ("Refusal::Failed { cause, .. }", "without `rule`"),
            (
                "Refusal::Failed { rule: Rule::Order, .. }",
                "without `cause`",
            ),
            (
                "Refusal::Failed { rule: _, cause: _, site, values }",
                "without `rule` and `cause`",
            ),
            (
                "Refusal::Failed { site: Site { cause, rule, .. }, .. }",
                "without `rule` and `cause`",
            ),
            ("Refusal::Unsupported(_)", "without its value"),
            ("crate::Refusal::Unsupported(..)", "without its value"),
            (
                "Refusal::Library(LibraryRefusal::Mismatch(_, _, _))",
                "`LibraryRefusal::Mismatch` without",
            ),
        ] {
            let got = found(
                "",
                &format!("#[test] fn t() {{ assert!(matches!(check(&d), Err({pattern}))); }}"),
            );
            assert_eq!(got.len(), 1, "{pattern}: {got:?}");
            assert!(got[0].1.contains(less), "{pattern}: {got:?}");
        }
        for pattern in [
            "Refusal::Failed { rule, cause, .. }",
            "Refusal::Unsupported(what)",
            "Refusal::Library(LibraryRefusal::Mismatch(_, _, cause))",
            "Refusal::Library(LibraryRefusal::Mismatch(0, _, NO_RULE))",
            "Refusal::NotYetChecked(_)",
        ] {
            let got = found(
                "",
                &format!(
                    "#[test] fn t() {{ match check(&d) {{ Err({pattern}) => (), _ => panic!() }} }}"
                ),
            );
            assert_eq!(got, [], "{pattern}");
        }
        // Shipped code may read less: it maps a refusal, it asserts nothing.
        assert_eq!(
            found(
                "fn f(r: Refusal) -> u8 { match r { Refusal::Failed { site, .. } => 1, _ => 2 } }",
                ""
            ),
            []
        );
    }

    #[test]
    fn a_variant_owes_only_the_fields_it_declares() {
        let src = "pub enum LibraryRefusal { RowCount { rows: u64, named: u64 }, Bad { cause: u8, at: u64 } }";
        let test = |p: &str| {
            found(
                src,
                &format!("#[test] fn t() {{ assert!(matches!(check(&d()), Err({p}))); }}"),
            )
        };
        assert_eq!(test("LibraryRefusal::RowCount { rows: 1, .. }"), []);
        let got = test("LibraryRefusal::Bad { at: 1, .. }");
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].1.contains("without `cause`:"), "{got:?}");
    }

    #[test]
    fn a_negated_pattern_may_read_only_the_rule() {
        let p = "matches!(r, Err(Refusal::Failed { rule: Rule::InputBounds, .. }))";
        assert_eq!(
            found(
                "",
                &format!("#[test] fn t() {{ assert!(!{p}, \"{{r:?}}\"); }}")
            ),
            []
        );
        assert_eq!(
            found("", &format!("#[test] fn t() {{ assert!(!done && {p}); }}")).len(),
            1
        );
    }

    #[test]
    fn a_test_file_of_the_crate_counts_and_another_crates_does_not() {
        let cause = ("a/src/lib.rs", "pub const C: &'static str = \"c\";");
        let test = "#[test] fn t() { refused(C); }";
        let at = |path| {
            check_snippet(
                "asserted_causes",
                CFG,
                &[
                    ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
                    ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
                    cause,
                    (path, test),
                    ("b/src/lib.rs", ""),
                ],
            )
            .unwrap()
            .len()
        };
        assert_eq!(at("a/tests/t.rs"), 0);
        assert_eq!(at("b/tests/t.rs"), 1);
    }

    #[test]
    fn empty_parameters_are_refused() {
        for cfg in [
            "refusals = []\nfields = [\"rule\"]",
            "refusals = [\"R\"]\nfields = []",
            "refusals = [\"R\"]",
        ] {
            assert!(check_snippet("asserted_causes", cfg, &[]).is_err(), "{cfg}");
        }
    }
}
