//! `paired_cfg`: a compiler cfg that selects a planted defect is written in one form, beside the Cargo feature that
//! switches planted defects on.
//!
//! A cfg set with `--cfg` is unknown to Cargo: anybody can set one, in `RUSTFLAGS` or a build script, and no build
//! result records it. So the cfg alone must select nothing. Every identifier token `key` (also written `r#key`, in
//! test code and in macro bodies too) stands in exactly
//!
//! ```text
//! all(<with>, <key> = "<value>")
//! ```
//!
//! with an optional comma after the value (rustfmt adds one when it wraps a long attribute). `<value>` is a plain
//! string literal (no raw, byte or C string, no escape) that `values`, a regex, matches in full. The form is a
//! predicate of a `#[cfg(..)]`, `#![cfg(..)]`, `cfg!(..)` or `cfg_attr(..)`: alone, or under `not`, `any` and `all`.
//! Whatever stands around it, no predicate then changes its value with `key` unless `with` holds.
//!
//! Every other token `key` is a finding at that token. Comments, doc comments and string contents hold no tokens.
//! The rule reads the source as written: a macro that takes the accepted form apart (one that turns its `all` into
//! `any`, or drops `with`) can still build a predicate on `key` alone.
//! Set `tests = true` on the instance, so test code is read too.
//!
//! ```toml
//! [ast.rules.planted-cfg]
//! kind = "paired_cfg"
//! tests = true
//! key = "planted"
//! with = 'feature = "mutant"'
//! values = "mut-[a-z0-9-]+"
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::rules::no_feature_cfg_in_verus::match_open;
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result, bail};
use regex::Regex;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "paired_cfg";
/// One-line summary.
pub const SUMMARY: &str =
    "a compiler cfg that selects planted code is written only as `all(<feature>, <key> = \"..\")`";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("key", NameKind::Words)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    key: String,
    with: String,
    values: String,
    help: Option<String>,
}

struct Rule {
    p: Params,
    values: Regex,
    /// `with` as written: its name and its string literal, quotes included.
    with: (String, String),
}

/// Is `s` a plain identifier?
pub(crate) fn is_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters: a `key` that is no identifier, a `with` that is not `name = "value"`, a `values`
/// that is no regex.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if !is_name(&p.key) {
        bail!("rule `{ID}`: `key` must be one identifier, not `{}`", p.key);
    }
    let with = p
        .with
        .split_once('=')
        .map(|(n, v)| (n.trim().to_string(), v.trim().to_string()))
        .filter(|(n, v)| {
            let value = v.strip_prefix('"').and_then(|v| v.strip_suffix('"'));
            is_name(n)
                && *n != p.key
                && value.is_some_and(|v| !v.is_empty() && !v.contains(['"', '\\']))
        });
    let Some(with) = with else {
        bail!(
            "rule `{ID}`: `with` must be another cfg, written `name = \"value\"`, not `{}`",
            p.with
        );
    };
    let values = Regex::new(&format!(r"\A(?:{})\z", p.values))
        .with_context(|| format!("rule `{ID}`: `values`"))?;
    Ok(Box::new(Rule { p, values, with }))
}

/// Is the token the identifier `s`, not written `r#s`?
fn plain(t: Option<&Tok>, s: &str) -> bool {
    t.is_some_and(|t| t.kind == TokKind::Ident && t.text == s)
}

fn punct(t: Option<&Tok>, s: &str) -> bool {
    t.is_some_and(|t| t.is_punct(s))
}

/// The token `back` places before `at`.
fn before(toks: &[Tok], at: usize, back: usize) -> Option<&Tok> {
    at.checked_sub(back).map(|i| &toks[i])
}

/// The opening delimiter of the innermost group holding the token at `at`.
fn enclosing_open(toks: &[Tok], at: usize) -> Option<usize> {
    let mut i = at;
    while i > 0 {
        i -= 1;
        match toks[i].kind {
            TokKind::Open => return Some(i),
            TokKind::Close => i = match_open(toks, i)?,
            _ => {}
        }
    }
    None
}

/// Is the token at `at` in a predicate of a `cfg`, `cfg_attr` or `cfg!`, under nothing but `not`, `any` and `all`?
fn in_predicate(toks: &[Tok], mut at: usize) -> bool {
    while let Some(open) = enclosing_open(toks, at) {
        let name = before(toks, open, 1);
        if !toks[open].is_punct("(") {
            return false;
        }
        if punct(name, "!") {
            return plain(before(toks, open, 2), "cfg");
        }
        if plain(name, "cfg") || plain(name, "cfg_attr") {
            // `#[cfg(`, `#![cfg(`, or `cfg(` as what a `cfg_attr(` applies.
            let outer = before(toks, open, 2);
            if punct(outer, "[") {
                return punct(before(toks, open, 3), "#")
                    || (punct(before(toks, open, 3), "!") && punct(before(toks, open, 4), "#"));
            }
            let applied = enclosing_open(toks, open - 1)
                .is_some_and(|o| plain(before(toks, o, 1), "cfg_attr"));
            if !(applied && punct(outer, ",")) {
                return false;
            }
        } else if !["not", "any", "all"].iter().any(|w| plain(name, w)) {
            return false;
        }
        at = open - 1;
    }
    false
}

impl Rule {
    /// The accepted form, as a message shows it.
    fn form(&self, value: &str) -> String {
        format!(
            "all({} = {}, {} = {value})",
            self.with.0, self.with.1, self.p.key
        )
    }

    /// What is wrong with the token `key` at `at`; `None` when it stands in the one form.
    fn wrong(&self, toks: &[Tok], at: usize) -> Option<String> {
        let key = &self.p.key;
        if !in_predicate(toks, at) {
            return Some(format!(
                "`{key}` outside a predicate of `cfg`, `cfg_attr` or `cfg!`"
            ));
        }
        let value = toks
            .get(at + 2)
            .filter(|t| punct(toks.get(at + 1), "=") && t.kind == TokKind::Literal);
        let Some(value) = value.map(|t| t.text.as_str()) else {
            return Some(format!(
                "`{key}` without a value: write `{}`",
                self.form("\"..\"")
            ));
        };
        let named = value
            .strip_prefix('"')
            .and_then(|v| v.strip_suffix('"'))
            .is_some_and(|v| self.values.is_match(v));
        if !named {
            return Some(format!(
                "`{key} = {value}`: the value must be a plain string that matches `{}` in full",
                self.p.values
            ));
        }
        let end = at + 3 + usize::from(punct(toks.get(at + 3), ","));
        let paired = toks[at].text == *key
            && punct(before(toks, at, 1), ",")
            && before(toks, at, 2)
                .is_some_and(|t| t.kind == TokKind::Literal && t.text == self.with.1)
            && punct(before(toks, at, 3), "=")
            && plain(before(toks, at, 4), &self.with.0)
            && punct(before(toks, at, 5), "(")
            && plain(before(toks, at, 6), "all")
            && punct(toks.get(end), ")");
        (!paired).then(|| {
            format!(
                "`{key} = {value}` alone can select code: write exactly `{}`",
                self.form(value)
            )
        })
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for (at, t) in f.tokens.iter().enumerate() {
            if t.is_ident(&self.p.key)
                && let Some(message) = self.wrong(&f.tokens, at)
            {
                let help = self.p.help.clone().unwrap_or_else(|| {
                    format!(
                        "`{} = {}` is what keeps the planted code out of every other build",
                        self.with.0, self.with.1
                    )
                });
                out.push(Diagnostic::at(&f.path, t.line, t.col, message).help(help));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Diagnostic, check_snippet};

    const INST: &str = "tests = true\nkey = \"coral_mut\"\nwith = 'feature = \"mutant\"'\nvalues = \"mut-[a-z0-9-]+\"\n";
    const GOOD: &str = "all(feature = \"mutant\", coral_mut = \"mut-a\")";

    fn run_at(path: &str, src: &str) -> Vec<Diagnostic> {
        check_snippet("paired_cfg", INST, &[(path, src)]).unwrap()
    }

    fn run(src: &str) -> Vec<Diagnostic> {
        run_at("a/src/lib.rs", src)
    }

    /// Each source has one finding, with `want` in its message, at the column of its first `coral_mut` token.
    fn refused(cases: &[(&str, &str, &str)]) {
        for (name, src, want) in cases {
            for (path, src) in [
                ("a/src/lib.rs", (*src).to_string()),
                ("a/tests/t.rs", (*src).to_string()),
                ("a/src/lib.rs", format!("verus! {{\n{src}\n}}")),
                (
                    "a/src/lib.rs",
                    format!("macro_rules! m {{ () => {{\n{src}\n}}; }}"),
                ),
            ] {
                let d = run_at(path, &src);
                assert_eq!(d.len(), 1, "{name} in {src}: {d:#?}");
                assert!(d[0].message.contains(want), "{name}: {d:#?}");
                let at = src
                    .find("r#coral_mut")
                    .or_else(|| src.find("coral_mut"))
                    .unwrap();
                let line = src[..at].matches('\n').count() + 1;
                let col = at - src[..at].rfind('\n').map_or(0, |n| n + 1) + 1;
                assert_eq!(
                    (d[0].line as usize, d[0].col as usize),
                    (line, col),
                    "{name}: {d:#?}"
                );
            }
        }
    }

    #[test]
    fn a_key_without_a_value_is_refused() {
        refused(&[
            ("bare key", "#[cfg(coral_mut)] fn p() {}", "without a value"),
            (
                "over two lines",
                "#[cfg(\n    coral_mut\n)] fn p() {}",
                "without a value",
            ),
            (
                "bare beside the feature",
                "#[cfg(all(feature = \"mutant\", coral_mut))] fn p() {}",
                "without a value",
            ),
            (
                "a bare raw identifier",
                "#[cfg(r#coral_mut)] fn p() {}",
                "without a value",
            ),
        ]);
        let d = run(
            "macro_rules! m { ($v:literal) => { #[cfg(all(feature = \"mutant\", coral_mut = $v))] fn p() {} }; }",
        );
        assert!(
            d.len() == 1 && d[0].message.contains("without a value"),
            "{d:#?}"
        );
        let d = run(&format!(
            "#[cfg({GOOD})] fn p() {{}}\nmacro_rules! m {{ () => {{ #[cfg(coral_mut)] fn q() {{}} }}; }}"
        ));
        assert!(d.len() == 1 && d[0].line == 2, "{d:#?}");
    }

    #[test]
    fn a_value_that_names_no_control_is_refused() {
        refused(&[
            (
                "no prefix",
                "#[cfg(all(feature = \"mutant\", coral_mut = \"no-prefix\"))] fn p() {}",
                "in full",
            ),
            (
                "empty",
                "#[cfg(all(feature = \"mutant\", coral_mut = \"\"))] fn p() {}",
                "in full",
            ),
            (
                "underscore",
                "#[cfg(all(feature = \"mutant\", coral_mut = \"mut_x\"))] fn p() {}",
                "in full",
            ),
            (
                "a longer name",
                "#[cfg(all(feature = \"mutant\", coral_mut = \"mut-a b\"))] fn p() {}",
                "in full",
            ),
            (
                "a name inside another",
                "#[cfg(all(feature = \"mutant\", coral_mut = \"x-mut-a\"))] fn p() {}",
                "in full",
            ),
            (
                "an escape",
                "#[cfg(all(feature = \"mutant\", coral_mut = \"mut\\x2da\"))] fn p() {}",
                "in full",
            ),
            (
                "a raw string",
                "#[cfg(all(feature = \"mutant\", coral_mut = r\"mut-a\"))] fn p() {}",
                "in full",
            ),
            (
                "a byte string",
                "#[cfg(all(feature = \"mutant\", coral_mut = b\"mut-a\"))] fn p() {}",
                "in full",
            ),
        ]);
    }

    #[test]
    fn a_value_without_the_feature_beside_it_is_refused() {
        refused(&[
            (
                "alone",
                "#[cfg(coral_mut = \"mut-a\")] fn p() {}",
                "write exactly",
            ),
            (
                "under not",
                "#[cfg(not(coral_mut = \"mut-a\"))] fn p() {}",
                "write exactly",
            ),
            (
                "any for all",
                "#[cfg(any(feature = \"mutant\", coral_mut = \"mut-a\"))] fn p() {}",
                "write exactly",
            ),
            (
                "in cfg_attr",
                "#[cfg_attr(coral_mut = \"mut-a\", inline)] fn p() {}",
                "write exactly",
            ),
            (
                "in cfg!",
                "fn p() { if cfg!(coral_mut = \"mut-a\") {} }",
                "write exactly",
            ),
            (
                "raw identifier",
                "#[cfg(r#coral_mut = \"mut-a\")] fn p() {}",
                "write exactly",
            ),
            (
                "raw identifier, paired",
                "#[cfg(all(feature = \"mutant\", r#coral_mut = \"mut-a\"))] fn p() {}",
                "write exactly",
            ),
            (
                "the other order",
                "#[cfg(all(coral_mut = \"mut-a\", feature = \"mutant\"))] fn p() {}",
                "write exactly",
            ),
            (
                "another feature",
                "#[cfg(all(feature = \"mutants\", coral_mut = \"mut-a\"))] fn p() {}",
                "write exactly",
            ),
            (
                "the feature as a raw string",
                "#[cfg(all(feature = r\"mutant\", coral_mut = \"mut-a\"))] fn p() {}",
                "write exactly",
            ),
            (
                "a third part before",
                "#[cfg(all(test, feature = \"mutant\", coral_mut = \"mut-a\"))] fn p() {}",
                "write exactly",
            ),
            (
                "a third part after",
                "#[cfg(all(feature = \"mutant\", coral_mut = \"mut-a\", test))] fn p() {}",
                "write exactly",
            ),
            (
                "the feature not in the same all",
                "#[cfg(all(feature = \"mutant\", not(coral_mut = \"mut-a\")))] fn p() {}",
                "write exactly",
            ),
            (
                "in the module, not the attribute",
                "#[cfg(feature = \"mutant\")] mod m { #[cfg(coral_mut = \"mut-a\")] fn p() {} }",
                "write exactly",
            ),
        ]);
    }

    #[test]
    fn a_key_outside_a_predicate_is_refused() {
        refused(&[
            (
                "a variable",
                "fn p() { let coral_mut = 1; }",
                "outside a predicate",
            ),
            (
                "an argument",
                "fn p() { m!(coral_mut); }",
                "outside a predicate",
            ),
            (
                "a doc attribute a macro takes",
                "macro_rules! m { (#[doc $($t:tt)*]) => { #[cfg($($t)*)] fn p() {} } } m!(#[doc coral_mut = \"mut-a\"]);",
                "outside a predicate",
            ),
            (
                "a doc list a macro takes",
                "macro_rules! m { (#[doc($($t:tt)*)]) => { #[cfg($($t)*)] fn p() {} } } m!(#[doc(coral_mut = \"mut-a\")]);",
                "outside a predicate",
            ),
            (
                "a doc attribute's cfg",
                "#[doc(cfg(coral_mut = \"mut-a\"))] fn p() {}",
                "outside a predicate",
            ),
            (
                "another macro",
                "fn p() { m!(all(feature = \"mutant\", coral_mut = \"mut-a\")); }",
                "outside a predicate",
            ),
            (
                "another attribute",
                "#[pick(all(feature = \"mutant\", coral_mut = \"mut-a\"))] fn p() {}",
                "outside a predicate",
            ),
            (
                "what a cfg_attr applies",
                "#[cfg_attr(test, pick(all(feature = \"mutant\", coral_mut = \"mut-a\")))] fn p() {}",
                "outside a predicate",
            ),
            (
                "a function named cfg",
                "fn p() { [cfg(all(feature = \"mutant\", coral_mut = \"mut-a\"))]; }",
                "outside a predicate",
            ),
        ]);
    }

    #[test]
    fn the_one_form_passes() {
        let sites = [
            format!("#[cfg({GOOD})] fn p() {{}}"),
            format!("#[cfg(not({GOOD}))] fn p() {{}}"),
            format!("#[cfg(any(test, not(all(unix, {GOOD}))))] fn p() {{}}"),
            format!("#[cfg_attr({GOOD}, inline)] fn p() {{}}"),
            format!("#[cfg_attr(unix, cfg({GOOD}))] fn p() {{}}"),
            format!("#[cfg_attr(unix, inline, cfg_attr(not({GOOD}), cold))] fn p() {{}}"),
            format!("fn p() -> bool {{ cfg!({GOOD}) || core::cfg!(not({GOOD})) }}"),
            format!(
                "fn p() {{ #[cfg({GOOD})] let x = 1; match 1 {{ #[cfg({GOOD})] 1 => {{}} _ => {{}} }} }}"
            ),
            // As rustfmt wraps a long one.
            "#[cfg(all(\n    feature = \"mutant\",\n    coral_mut = \"mut-a\",\n))]\nfn p() {}"
                .to_string(),
        ];
        for s in sites {
            for src in [
                s.clone(),
                format!("verus! {{ {s} }}"),
                format!("macro_rules! m {{ () => {{ {s} }}; }}"),
            ] {
                let d = run(&src);
                assert!(d.is_empty(), "{src}: {d:#?}");
            }
        }
        let d = run(&format!("#![cfg({GOOD})]\nfn p() {{}}"));
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn text_that_is_no_code_passes() {
        for src in [
            "// #[cfg(coral_mut)]\nfn p() {}",
            "/// `#[cfg(coral_mut = \"x\")]`\nfn p() {}",
            "//! #[cfg(coral_mut)]\nfn p() {}",
            "/* a /* coral_mut */ coral_mut */ fn p() {}",
            "const P: &str = \"coral_mut = \\\"x\\\"\";",
            "const P: &str = r#\"#[cfg(coral_mut)]\"#;",
            "#[cfg(coral_mutant_check)] fn p() {}",
            "#[cfg(feature = \"mutant\")] fn p() {}",
        ] {
            assert!(run(src).is_empty(), "{src}: {:#?}", run(src));
        }
    }

    #[test]
    fn malformed_parameters_are_errors() {
        let ok = [
            ("key", "'coral_mut'"),
            ("with", "'feature = \"mutant\"'"),
            ("values", "'mut-a'"),
        ];
        let inst = |k: &str, v: &str| {
            let line = |(n, d): &(&str, &str)| format!("{n} = {}\n", if *n == k { v } else { d });
            ok.iter().map(line).collect::<Vec<_>>().concat()
        };
        let run = |i: &str| check_snippet("paired_cfg", i, &[("a/src/lib.rs", "fn p() {}")]);
        let d = run(&inst("", "")).unwrap();
        assert!(d.is_empty(), "{d:#?}");
        for (k, v) in [
            ("key", "''"),
            ("key", "'a b'"),
            ("key", "'r#a'"),
            ("with", "'mutant'"),
            ("with", "'feature = mutant'"),
            ("with", "'feature = \"\"'"),
            ("with", "'coral_mut = \"a\"'"),
            ("with", "'feature = \"a\", b = \"c\"'"),
            ("values", "'('"),
        ] {
            assert!(run(&inst(k, v)).is_err(), "{k} = {v}");
        }
        assert!(run("key = 'a'\n").is_err());
        assert!(run(&format!("{}more = 1\n", inst("", ""))).is_err());
    }
}
