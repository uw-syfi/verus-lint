//! `same_field_values`: a field that nearly every value of its type is written with alike is no choice.
//!
//! A table that each plugin or each target fills in (`Settings { depth: 1, .. }`) grows fields that one of them needs
//! and all others switch off. This rule reads the struct literals of `types` in the files that the instance judges and
//! reports each field whose written values are the same in all of them but `others` (default 0). Fewer than `least`
//! literals that write the field (default 3) say nothing, and are not reported.
//!
//! * A field that a literal leaves to its base (`..BASE`) is not counted: the base's own literal writes it.
//! * Values are compared by their tokens. A name whose meaning hangs on the file, a function, a local or a constant
//!   (`plans`, `MAX_PAGES`, also in shorthand), makes the value one of its own, unlike every other: two crates may
//!   call different things by one name. `Type::NONE`, `Some(4)`, `true` and `Duration::from_secs(9)` are compared.
//! * Test code is not read, and neither is a pattern before `=`, `=>` or `|` (`let Settings { depth, .. } = s`).
//!
//! Not seen: a literal of a renamed type or of an alias, `Self { .. }`, and one inside a macro's own syntax. Read as a
//! literal though it is none: a pattern inside another one or in a list (`Some(Settings { depth: 1 }) =>`,
//! `matches!(s, Settings { depth: 1 })`, a parameter `Settings { depth }: Settings`).
//!
//! A finding stands at the first literal that writes the commonest value, and begins with `<Type>.<field>: `, so a
//! diff-scoped run matches it wherever the literals stand.
//!
//! ```toml
//! [ast.rules.no-choice-fields]
//! kind = "same_field_values"
//! include = ["targets/**"]
//! types = ["Settings"]
//! others = 2
//! reason = "is no choice of a target"
//! help = "hold the value once in the shared code"
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::BTreeMap;

/// Rule id.
pub const ID: &str = "same_field_values";
/// One-line summary.
pub const SUMMARY: &str = "a field that nearly every literal of its type writes alike";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("types", NameKind::Type)];

const fn three() -> usize {
    3
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    types: Vec<String>,
    #[serde(default)]
    others: usize,
    #[serde(default = "three")]
    least: usize,
    reason: Option<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, no type, or a `least` that lets one literal speak.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.types.is_empty() {
        bail!("rule `{ID}`: `types` is empty");
    }
    if p.least < 2 || p.least <= p.others {
        bail!("rule `{ID}`: `least` is at least 2 and more than `others`");
    }
    Ok(Box::new(Rule { p }))
}

/// One field as a literal writes it.
struct Written<'a> {
    file: &'a ParsedFile,
    line: u32,
    col: u32,
    /// The value's tokens, or `None` where a name in it means something of the file's own.
    value: Option<String>,
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut all: BTreeMap<(&str, &str), Vec<Written<'_>>> = BTreeMap::new();
        for f in ctx.files() {
            for ty in &self.p.types {
                for &at in f.positions(ty) {
                    if !f.is_test_line(f.tokens[at].line) {
                        for (field, w) in literal(f, at) {
                            all.entry((ty.as_str(), field)).or_default().push(w);
                        }
                    }
                }
            }
        }
        for ((ty, field), written) in all {
            if written.len() < self.p.least {
                continue;
            }
            let mut count: BTreeMap<&str, (usize, &Written<'_>)> = BTreeMap::new();
            for w in &written {
                if let Some(v) = &w.value {
                    count.entry(v).or_insert((0, w)).0 += 1;
                }
            }
            // The first in the order of the values where two are as common.
            let Some((value, (n, first))) = count
                .into_iter()
                .min_by_key(|(_, (n, _))| std::cmp::Reverse(*n))
            else {
                continue;
            };
            if written.len() - n > self.p.others {
                continue;
            }
            let reason = self.p.reason.as_deref().unwrap_or("is written alike");
            let mut d = Diagnostic::at(
                &first.file.path,
                first.line,
                first.col,
                format!(
                    "{ty}.{field}: field `{field}` of `{ty}` {reason}: {n} of {} literals write `{value}`",
                    written.len()
                ),
            );
            if let Some(h) = &self.p.help {
                d = d.help(h.clone());
            }
            out.push(d);
        }
    }
}

/// The fields that the literal of the type named at token `at` writes; none where no literal stands there.
fn literal(f: &ParsedFile, at: usize) -> Vec<(&str, Written<'_>)> {
    const NO_VALUE: [&str; 7] = ["struct", "enum", "union", "trait", "impl", "for", "let"];
    let toks = &f.tokens;
    let is = |t: usize, s: &str| toks.get(t).is_some_and(|t| t.text == s);
    let opens = |t: usize| {
        toks.get(t)
            .is_some_and(|t| t.kind == TokKind::Open && t.text == "{")
    };
    // The start of the path that ends in the type's name.
    let mut start = at;
    while start >= 3
        && is(start - 1, ":")
        && is(start - 2, ":")
        && toks[start - 3].kind == TokKind::Ident
    {
        start -= 3;
    }
    // `-> T {` begins a body, and `struct T {` a definition.
    let before = start.checked_sub(1).map(|t| toks[t].text.as_str());
    if !opens(at + 1) || before.is_some_and(|b| b == ">" || NO_VALUE.contains(&b)) {
        return Vec::new();
    }
    let Some(end) = close(toks, at + 1) else {
        return Vec::new();
    };
    // A pattern: `T { .. } =>`, `T { .. } = v`, `T { .. } | ..`.
    if (is(end + 1, "=") && !is(end + 2, "=")) || (is(end + 1, "|") && !is(end + 2, "|")) {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut t = at + 2;
    while t < end {
        let stop = comma(toks, t, end);
        let name = &toks[t];
        // An attribute on a field, or `..BASE`.
        if name.kind == TokKind::Ident {
            let value = if is(t + 1, ":") && t + 1 < stop {
                compared(&toks[t + 2..stop])
            } else if t + 1 == stop {
                None
            } else {
                // Statements: a block behind a bound (`where S: T {`), and no literal.
                return Vec::new();
            };
            out.push((
                name.text.as_str(),
                Written {
                    file: f,
                    line: name.line,
                    col: name.col,
                    value,
                },
            ));
        }
        t = stop + 1;
    }
    out
}

/// The index of the delimiter that closes the one at `open`.
fn close(toks: &[Tok], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (t, tok) in toks.iter().enumerate().skip(open) {
        match tok.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return Some(t);
                }
            }
            _ => {}
        }
    }
    None
}

/// The index of the comma that ends the field at `t`, or `end`. A comma between the bars of a closure that is the
/// value, or in a turbofish, ends nothing.
fn comma(toks: &[Tok], mut t: usize, end: usize) -> usize {
    let is = |t: usize, s: &str| t < end && toks[t].text == s;
    if is(t + 1, ":") {
        t = behind_bars(toks, t + 2, end);
    }
    let mut angle = 0usize;
    while t < end {
        match toks[t].kind {
            TokKind::Open => t = close(toks, t).unwrap_or(end),
            TokKind::Punct { .. } => match toks[t].text.as_str() {
                "<" if t > 0 && toks[t - 1].text == ":" => angle += 1,
                "<" if angle > 0 => angle += 1,
                ">" if angle > 0 && toks[t - 1].text != "-" => angle -= 1,
                "," if angle == 0 => return t,
                _ => {}
            },
            _ => {}
        }
        t += 1;
    }
    end
}

/// The index behind the parameters of the closures that the value at `t` begins with (`|a, b| ..`, `move || ..`,
/// `|a| |b| ..`), or `t`. Any other bar is an operator.
fn behind_bars(toks: &[Tok], mut t: usize, end: usize) -> usize {
    let bar = |t: usize| t < end && toks[t].text == "|";
    loop {
        let open = t + usize::from(t < end && toks[t].is_ident("move"));
        if !bar(open) {
            return t;
        }
        let Some(shut) = (open + 1..end).find(|&t| bar(t)) else {
            return t;
        };
        t = shut + 1;
    }
}

/// The tokens of a value, joined; `None` where one of them is a name that only its file explains.
fn compared(value: &[Tok]) -> Option<String> {
    let text = |t: usize| value.get(t).map_or("", |t| t.text.as_str());
    let of_the_file = |(t, tok): (usize, &Tok)| {
        let s = tok.text.as_str();
        // A path's segment, a member, a field's name in a literal, a type or a variant, a word of the language.
        let in_path = text(t + 1) == ":" && text(t + 2) == ":";
        let after = t.checked_sub(1).map_or("", text);
        let known = in_path
            || after == ":" && t > 1 && text(t - 2) == ":"
            || after == "." && !(t > 1 && text(t - 2) == ".")
            || text(t + 1) == ":"
            || s.starts_with(char::is_uppercase) && s.contains(char::is_lowercase)
            || ["true", "false", "_", "as", "move", "mut"].contains(&s)
            || s.starts_with(|c: char| "iuf".contains(c)) && s[1..].parse::<u32>().is_ok()
            || ["usize", "isize", "bool", "str"].contains(&s);
        tok.kind == TokKind::Ident && !known
    };
    if value.iter().enumerate().any(of_the_file) {
        return None;
    }
    let mut out = String::new();
    for (t, tok) in value.iter().enumerate() {
        // `[1,]` is `[1]`.
        let trailing =
            tok.text == "," && value.get(t + 1).is_some_and(|n| n.kind == TokKind::Close);
        if !trailing {
            let word = |s: &str| s.ends_with(|c: char| c.is_alphanumeric() || c == '_');
            if word(&out)
                && tok
                    .text
                    .starts_with(|c: char| c.is_alphanumeric() || c == '_')
            {
                out.push(' ');
            }
            out.push_str(&tok.text);
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    fn found(inst: &str, files: &[&str]) -> Vec<String> {
        let names: Vec<_> = (0..files.len())
            .map(|n| format!("t{n}/src/lib.rs"))
            .collect();
        let files: Vec<_> = names
            .iter()
            .map(String::as_str)
            .zip(files.iter().copied())
            .collect();
        let d = check_snippet("same_field_values", inst, &files).unwrap();
        d.into_iter().map(|d| d.message).collect()
    }

    fn keys(inst: &str, files: &[&str]) -> Vec<String> {
        let key = |m: String| m.split(": ").next().unwrap_or_default().to_string();
        found(inst, files).into_iter().map(key).collect()
    }

    const ALL: &str = "types = [\"Set\"]";
    const NONE: [&str; 0] = [];

    #[test]
    fn a_field_that_all_write_alike_is_found_and_one_that_differs_is_not() {
        let got = found(
            ALL,
            &[
                "pub const A: Set = Set { depth: 1, pages: Some(4), wait: Duration::from_secs(9) };",
                "pub const B: Set = shared::Set { depth: 1, pages: None, wait: Duration::from_secs(9), };",
                "fn c() -> Set { Set { depth: 1, pages: None, wait: Duration::from_secs(8) } }",
            ],
        );
        assert_eq!(
            got,
            ["Set.depth: field `depth` of `Set` is written alike: 3 of 3 literals write `1`"]
        );
    }

    #[test]
    fn so_many_others_may_differ_and_so_few_literals_say_nothing() {
        let files = [
            "const A: Set = Set { off: &[] };",
            "const B: Set = Set { off: &[] };",
            "const C: Set = Set { off: &[], one: true };",
            "const D: Set = Set { off: &[4], one: true };",
        ];
        assert_eq!(keys(ALL, &files), NONE);
        let one = "types = [\"Set\"]\nothers = 1";
        assert_eq!(
            keys(one, &files),
            ["Set.off"],
            "`one` is written twice only"
        );
        let two = "types = [\"Set\"]\nleast = 2";
        assert_eq!(keys(two, &files), ["Set.one"]);
    }

    #[test]
    fn a_name_of_the_file_is_no_equal_value() {
        for value in [
            "plans: plans",
            "plans",
            "plans: MAX",
            "plans: f(3)",
            "plans: &[size(1)]",
        ] {
            let src = format!("const A: Set = Set {{ {value} }};");
            assert!(keys(ALL, &[&src, &src, &src]).is_empty(), "{value}");
        }
        for value in [
            "plans: Kind::MAX",
            "plans: Pace { pages: 64, time: Duration::from_micros(90) }",
            "plans: |_, _| Ok(None)",
            "plans: Vec::<(u8, u8)>::new()",
            "plans: 4 as u64",
        ] {
            let src = format!("const A: Set = Set {{ {value}, z }};");
            assert_eq!(keys(ALL, &[&src, &src, &src]), ["Set.plans"], "{value}");
        }
    }

    #[test]
    fn no_field_is_lost_behind_a_bar() {
        for value in [
            "on: || None",
            "on: move || None",
            "on: |_, _| Ok(None)",
            "on: |_| |_, _| 4",
            "on: Flag::A | Flag::B",
            "on: true || false",
            "on: Vec::<(u8, u8)>::new()",
            "on",
        ] {
            let src = format!("const A: Set = Set {{ {value}, depth: 1 }};");
            let got = keys(ALL, &[&src, &src, &src]);
            assert!(got.contains(&"Set.depth".to_string()), "{value}: {got:?}");
            assert!(got.len() <= 2, "{value}: {got:?}");
        }
    }

    #[test]
    fn a_base_a_pattern_a_definition_and_a_test_write_nothing() {
        let writes = "const A: Set = Set { depth: 1 };";
        for other in [
            "const B: Set = Set { ..A };",
            "fn f(s: Set) { let Set { depth: 1 } = s else { return }; }",
            "fn f(s: Set) -> u8 { match s { Set { depth: 1 } => 1, _ => 2 } }",
            "pub struct Set { depth: u8 }",
            "impl Set { fn f() {} }",
            "#[cfg(test)]\nmod tests { const T: Set = Set { depth: 1 }; }",
        ] {
            assert!(keys(ALL, &[writes, writes, other]).is_empty(), "{other}");
        }
        assert_eq!(keys(ALL, &[writes, writes, writes]), ["Set.depth"]);
    }

    #[test]
    fn it_stands_at_the_first_that_writes_the_commonest_value() {
        let d = check_snippet(
            "same_field_values",
            "types = [\"Set\"]\nothers = 1\nreason = \"is no choice\"\nhelp = \"hold it once\"",
            &[
                ("a/src/lib.rs", "const A: Set = Set { on: true };"),
                ("b/src/lib.rs", "\nconst B: Set = Set { on: false };"),
                ("c/src/lib.rs", "const C: Set = Set { on: false };"),
            ],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!((d[0].file.as_deref(), d[0].line), (Some("b/src/lib.rs"), 2));
        assert!(d[0].message.contains("is no choice: 2 of 3"), "{d:#?}");
        assert_eq!(d[0].help.as_deref(), Some("hold it once"));
        for bad in [
            "types = []",
            "types = [\"Set\"]\nleast = 1",
            "types = [\"Set\"]\nothers = 3",
        ] {
            assert!(
                check_snippet("same_field_values", bad, &[]).is_err(),
                "{bad}"
            );
        }
    }
}
