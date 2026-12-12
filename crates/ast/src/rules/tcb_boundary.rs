//! `tcb_boundary`: keep the trusted computing base small, explicit and inventoried.
//!
//! An instance does any of four things over the files it includes:
//!
//! * `forbid`: token patterns (`unsafe`, `external_body`, `assume(`, `admit()`, ...) that may not
//!   appear; the trusted crates are what the instance excludes.
//! * `require_tag`: each match of these patterns needs a tag naming a ledger row within `window`
//!   lines above it (a trusted mint documents which trust premise it rests on).
//! * `loc`: caps on the lines of all included files together (non-test and total). By default
//!   every line counts. With `count = "code"`, a line counts only if it holds something besides
//!   whitespace and comments (`//`, `///`, `//!` and `/* */`, nested or not), so documenting
//!   trusted code costs no budget. The ledger's counts use the same mode.
//! * `ledger`: a markdown table listing every included crate with its line counts, plus a
//!   totals sentence, kept equal to the source.
//!
//! ```toml
//! [ast.rules.tcb-unsafe]
//! kind = "tcb_boundary"
//! forbid = ["unsafe"]
//! exclude = ["tcb/*-ffi/**"]
//! tests = true
//! reason = "outside the FFI crates"
//!
//! [ast.rules.tcb-inventory]
//! kind = "tcb_boundary"
//! include = ["tcb/**"]
//! tests = true
//! loc = { max_non_test = 2000, max_total = 2200 }   # add count = "code" to skip comments and blanks
//! ledger = { file = "tcb/TRUSTED.md", totals = "Totals: {lines} lines, {non_test} non-test" }
//! ```

use crate::diag::Diagnostic;
use crate::ledger::{backticked, count, table_with, tables};
use crate::parse::ParsedFile;
use crate::pattern::Pattern;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "tcb_boundary";
/// One-line summary.
pub const SUMMARY: &str = "trusted markers only inside the allowlisted trusted code; tagged mints; LoC caps; ledger in sync";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct TagCfg {
    patterns: Vec<String>,
    /// The tag, with `{row}` where the row name goes: "Trust row `{row}`".
    tag: String,
    #[serde(default = "default_window")]
    window: u32,
    /// The ledger whose tables' backticked first cells are the row names.
    ledger: String,
}

const fn default_window() -> u32 {
    12
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct LocCfg {
    max_non_test: Option<u64>,
    max_total: Option<u64>,
    #[serde(default)]
    count: LocCount,
}

/// Which lines `loc` (and the ledger) count.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum LocCount {
    /// Every line, as editors number them.
    #[default]
    All,
    /// Lines with something besides whitespace and comments.
    Code,
}

/// Per line of `src`: holds something besides whitespace and comments. Line and block comments
/// (nested, as in Rust) are skipped; string, raw string and char literals are code, so a `//`
/// inside one does not start a comment.
fn code_lines(src: &str) -> Vec<bool> {
    let b = src.as_bytes();
    let mut lines = vec![false];
    let mut i = 0;
    let mut depth = 0usize; // block comment nesting
    let mark = |lines: &mut Vec<bool>| {
        if let Some(l) = lines.last_mut() {
            *l = true;
        }
    };
    while i < b.len() {
        let c = b[i];
        let next = b.get(i + 1).copied();
        if c == b'\n' {
            lines.push(false);
            i += 1;
        } else if depth > 0 {
            match (c, next) {
                (b'*', Some(b'/')) => {
                    depth -= 1;
                    i += 2;
                }
                (b'/', Some(b'*')) => {
                    depth += 1;
                    i += 2;
                }
                _ => i += 1,
            }
        } else if c == b'/' && next == Some(b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if c == b'/' && next == Some(b'*') {
            depth = 1;
            i += 2;
        } else if c.is_ascii_whitespace() {
            i += 1;
        } else if c == b'"' || (c == b'r' && matches!(next, Some(b'"' | b'#'))) {
            // A string or raw string literal: every non-blank line it spans is code.
            let mut hashes = 0;
            if c == b'r' {
                i += 1;
                while b.get(i) == Some(&b'#') {
                    hashes += 1;
                    i += 1;
                }
                if b.get(i) != Some(&b'"') {
                    // `r#ident` or an identifier starting with `r`.
                    mark(&mut lines);
                    continue;
                }
            }
            mark(&mut lines);
            i += 1;
            while i < b.len() {
                match b[i] {
                    b'\\' if c == b'"' => i += 2,
                    b'"' if b[i + 1..]
                        .iter()
                        .take(hashes)
                        .filter(|&&h| h == b'#')
                        .count()
                        == hashes =>
                    {
                        i += 1 + hashes;
                        break;
                    }
                    b'\n' => {
                        lines.push(false);
                        i += 1;
                    }
                    w if w.is_ascii_whitespace() => i += 1,
                    _ => {
                        mark(&mut lines);
                        i += 1;
                    }
                }
            }
        } else if c == b'\'' {
            // A char literal (`'x'`, `'\n'`) is skipped whole; a lifetime is one quote.
            mark(&mut lines);
            if next == Some(b'\\') {
                i += 2;
                while i < b.len() && b[i] != b'\'' && b[i] != b'\n' {
                    i += 1;
                }
                i += 1;
            } else if let Some(len) = src[i + 1..].chars().next().map(char::len_utf8)
                && b.get(i + 1 + len) == Some(&b'\'')
            {
                i += len + 2;
            } else {
                i += 1;
            }
        } else {
            mark(&mut lines);
            i += 1;
        }
    }
    if src.ends_with('\n') {
        lines.pop();
    }
    lines
}

/// `(lines, non-test lines)` of `f` under `mode`.
fn file_counts(f: &ParsedFile, mode: LocCount) -> (u64, u64) {
    match mode {
        LocCount::All => (u64::from(f.lines), u64::from(f.non_test_lines)),
        LocCount::Code => {
            let code = code_lines(f.source.strip_prefix('\u{feff}').unwrap_or(&f.source));
            let mut all = 0;
            let mut prod = 0;
            for (n, _) in (1u32..).zip(&code).filter(|(_, c)| **c) {
                all += 1;
                if !f.is_test_line(n) {
                    prod += 1;
                }
            }
            (all, prod)
        }
    }
}

fn col_crate() -> String {
    "Crate".into()
}
fn col_lines() -> String {
    "Lines".into()
}
fn col_non_test() -> String {
    "Non-test lines".into()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct LedgerCfg {
    file: String,
    #[serde(default = "col_crate")]
    crate_column: String,
    #[serde(default = "col_lines")]
    lines_column: String,
    #[serde(default = "col_non_test")]
    non_test_column: String,
    /// A sentence with `{lines}` and `{non_test}` that states the totals.
    totals: Option<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    forbid: Vec<String>,
    reason: Option<String>,
    require_tag: Option<TagCfg>,
    loc: Option<LocCfg>,
    ledger: Option<LedgerCfg>,
}

struct Rule {
    p: Params,
    forbid: Vec<Pattern>,
    tagged: Vec<Pattern>,
    tag: Option<regex::Regex>,
    totals: Option<regex::Regex>,
}

fn compile(list: &[String]) -> Result<Vec<Pattern>> {
    list.iter()
        .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty pattern `{s}`")))
        .collect()
}

fn template(t: &str, keys: &[&str]) -> Result<regex::Regex> {
    let mut re = regex::escape(t);
    for k in keys {
        let esc = regex::escape(&format!("{{{k}}}"));
        if !re.contains(&esc) {
            return Err(anyhow!("rule `{ID}`: template `{t}` lacks `{{{k}}}`"));
        }
        re = re.replace(
            &esc,
            if *k == "row" {
                "([A-Za-z0-9_.:-]+)"
            } else {
                "([0-9][0-9,]*)"
            },
        );
    }
    Ok(regex::Regex::new(&re)?)
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let forbid = compile(&p.forbid)?;
    let tagged = p
        .require_tag
        .as_ref()
        .map_or_else(|| Ok(Vec::new()), |t| compile(&t.patterns))?;
    let tag = p
        .require_tag
        .as_ref()
        .map(|t| template(&t.tag, &["row"]))
        .transpose()?;
    let totals = p
        .ledger
        .as_ref()
        .and_then(|l| l.totals.as_ref())
        .map(|t| template(t, &["lines", "non_test"]))
        .transpose()?;
    Ok(Box::new(Rule {
        p,
        forbid,
        tagged,
        tag,
        totals,
    }))
}

fn ledger_rows(text: &str) -> BTreeSet<String> {
    tables(text)
        .iter()
        .flat_map(|t| t.rows.iter())
        .filter_map(|(_, cells)| backticked(cells.first()?).into_iter().next())
        .collect()
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        if self.p.loc.is_some() || self.p.ledger.is_some() || self.p.require_tag.is_some() {
            Scope::Workspace
        } else {
            Scope::File
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let reason = self
            .p
            .reason
            .as_deref()
            .unwrap_or("outside the trusted code");
        for pat in &self.forbid {
            for i in pat.find_all(&f.tokens) {
                let t = &f.tokens[i];
                out.push(
                    Diagnostic::at(&f.path, t.line, t.col, format!("`{}` {reason}", pat.text))
                        .help("trusted constructs live only in the allowlisted trusted crates; prove it instead, or move it there and inventory it"),
                );
            }
        }
        let (Some(cfg), Some(tag)) = (&self.p.require_tag, &self.tag) else {
            return;
        };
        let rows = ctx
            .read(&cfg.ledger)
            .map(|t| ledger_rows(&t))
            .unwrap_or_default();
        for pat in &self.tagged {
            for i in pat.find_all(&f.tokens) {
                let t = &f.tokens[i];
                let from = t.line.saturating_sub(cfg.window).max(1);
                let window: Vec<&str> = (from..=t.line).map(|l| f.line_text(l)).collect();
                let name = window
                    .iter()
                    .rev()
                    .find_map(|l| tag.captures_iter(l).last().map(|c| c[1].to_string()));
                match name {
                    None => out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!(
                                "`{}` without a `{}` tag in the {} lines above it",
                                pat.text, cfg.tag, cfg.window
                            ),
                        )
                        .help(format!(
                            "name the ledger row ({}) this trust rests on in a comment above it",
                            cfg.ledger
                        )),
                    ),
                    Some(n) if !rows.contains(&n) => out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!(
                                "`{}` tagged with row `{n}`, which {} does not list",
                                pat.text, cfg.ledger
                            ),
                        )
                        .help("add the row to the ledger (a reviewed trust change) or fix the tag"),
                    ),
                    Some(_) => {}
                }
            }
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mode = self.p.loc.as_ref().map_or(LocCount::All, |l| l.count);
        let mut per_crate: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
        for f in ctx.files() {
            let dir = ctx.crate_of(f).map_or("", |c| c.dir.as_str());
            let e = per_crate.entry(dir).or_default();
            let (all, prod) = file_counts(f, mode);
            e.0 += all;
            e.1 += prod;
        }
        let (total, prod) = per_crate
            .values()
            .fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        if let Some(loc) = &self.p.loc {
            if let Some(m) = loc.max_non_test
                && prod > m
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "the trusted code has {prod} non-test lines (cap {m})"
                    ))
                    .help("shrink the trusted code: move logic into verified crates"),
                );
            }
            if let Some(m) = loc.max_total
                && total > m
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "the trusted code has {total} lines, tests included (cap {m})"
                    ))
                    .help("shrink the trusted code: move logic into verified crates"),
                );
            }
        }
        if let Some(l) = &self.p.ledger {
            self.ledger(l, ctx, &per_crate, (total, prod), out);
        }
    }
}

impl Rule {
    fn ledger(
        &self,
        l: &LedgerCfg,
        ctx: &WorkspaceCtx<'_>,
        per_crate: &BTreeMap<&str, (u64, u64)>,
        (total, prod): (u64, u64),
        out: &mut Vec<Diagnostic>,
    ) {
        let Some(text) = ctx.read(&l.file) else {
            out.push(
                Diagnostic::workspace(format!("{} does not exist", l.file))
                    .help("write the ledger of trusted crates"),
            );
            return;
        };
        let ts = tables(&text);
        let cols = [
            l.crate_column.as_str(),
            l.lines_column.as_str(),
            l.non_test_column.as_str(),
        ];
        let Some(t) = table_with(&ts, &cols) else {
            out.push(Diagnostic::workspace(format!(
                "{} has no table with columns {}",
                l.file,
                cols.join(", ")
            )));
            return;
        };
        let (ci, li, ni) = (
            t.column(cols[0]).unwrap_or(0),
            t.column(cols[1]).unwrap_or(0),
            t.column(cols[2]).unwrap_or(0),
        );
        let mut rows: BTreeMap<String, (u32, Option<u64>, Option<u64>)> = BTreeMap::new();
        for (line, cells) in &t.rows {
            let get = |i: usize| cells.get(i).map_or("", String::as_str);
            if let Some(name) = backticked(get(ci)).into_iter().next() {
                rows.insert(name, (*line, count(get(li)), count(get(ni))));
            }
        }
        let fix = format!("update {} to the source's counts", l.file);
        for (dir, (t_all, t_prod)) in per_crate {
            match rows.get(*dir) {
                None => out.push(Diagnostic::workspace(format!("{dir} has no row (`{dir}` | lines | non-test lines |) in {}", l.file)).help(fix.clone())),
                Some((line, a, p)) if (*a, *p) != (Some(*t_all), Some(*t_prod)) => out.push(
                    Diagnostic::workspace(format!(
                        "{}:{line}: says {dir} has {} lines, {} non-test; the source has {t_all}, {t_prod}",
                        l.file,
                        a.map_or_else(|| "?".into(), |v| v.to_string()),
                        p.map_or_else(|| "?".into(), |v| v.to_string())
                    ))
                    .help(fix.clone()),
                ),
                Some(_) => {}
            }
        }
        for (name, (line, ..)) in &rows {
            if !per_crate.contains_key(name.as_str()) {
                out.push(
                    Diagnostic::workspace(format!(
                        "{}:{line}: has a row for {name}, which is not an included crate",
                        l.file
                    ))
                    .help("delete the row, or include the crate"),
                );
            }
        }
        if let (Some(re), Some(tpl)) = (&self.totals, &l.totals) {
            match re.captures(&text) {
                None => out.push(
                    Diagnostic::workspace(format!("{} has no totals sentence \"{tpl}\"", l.file))
                        .help(fix),
                ),
                Some(c) if (count(&c[1]), count(&c[2])) != (Some(total), Some(prod)) => out.push(
                    Diagnostic::workspace(format!(
                        "{} totals say {} lines, {} non-test; the source has {total}, {prod}",
                        l.file, &c[1], &c[2]
                    ))
                    .help(fix),
                ),
                Some(_) => {}
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn forbid_outside_allowlist() {
        let files = [
            ("tcb/ffi/src/lib.rs", "pub fn f() { unsafe { g() } }"),
            (
                "engine/src/lib.rs",
                "pub fn f() { unsafe { g() } } // unsafe\nconst S: &str = \"unsafe\";",
            ),
        ];
        let d = check_snippet(
            "tcb_boundary",
            "forbid = [\"unsafe\"]\nexclude = [\"tcb/**\"]",
            &files,
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].file.as_deref(), Some("engine/src/lib.rs"));
    }

    #[test]
    fn assume_and_admit_spellings() {
        let src =
            "verus! { proof fn p() { assume(false); admit(); } fn admit_all(x: u8) { admit(x); } }";
        let d = check_snippet(
            "tcb_boundary",
            "forbid = [\"assume(\", \"admit()\"]",
            &[("e/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn tags_name_ledger_rows() {
        let ledger = "| Row | File |\n| --- | --- |\n| `alloc` | x |\n";
        let ok = "// Trust row `alloc`\n#[verifier::external_body]\nfn mint() -> Tracked<T> { Tracked::assume_new() }\n";
        let bad = "// Trust row `nope`\n#[verifier::external_body]\nfn mint() {}\n";
        let none = "#[verifier::external_body]\nfn mint() {}\n";
        let cfg = "require_tag = { patterns = [\"external_body\", \"Tracked::assume_new\"], tag = \"Trust row `{row}`\", ledger = \"TRUSTED.md\" }";
        let d = check_snippet(
            "tcb_boundary",
            cfg,
            &[
                ("TRUSTED.md", ledger),
                ("a/src/lib.rs", ok),
                ("b/src/lib.rs", bad),
                ("c/src/lib.rs", none),
            ],
        )
        .unwrap();
        let files: Vec<_> = d.iter().map(|d| d.file.as_deref().unwrap_or("")).collect();
        assert_eq!(files, ["b/src/lib.rs", "c/src/lib.rs"], "{d:#?}");
    }

    #[test]
    fn loc_caps_and_ledger_sync() {
        let lib = "pub fn f() {}\n#[cfg(test)]\nmod tests {\n}\n";
        let ok = "| Crate | Lines | Non-test lines |\n| --- | --- | --- |\n| `tcb/a` | 4 | 1 |\n\nTotals: 4 lines, 1 non-test.\n";
        let cfg = "tests = true\nloc = { max_non_test = 1, max_total = 4 }\nledger = { file = \"T.md\", totals = \"Totals: {lines} lines, {non_test} non-test\" }";
        let d = check_snippet(
            "tcb_boundary",
            cfg,
            &[("T.md", ok), ("tcb/a/src/lib.rs", lib)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        let drift = ok
            .replace("| 4 | 1 |", "| 5 | 1 |")
            .replace("4 lines", "9 lines");
        let d = check_snippet(
            "tcb_boundary",
            cfg,
            &[("T.md", &drift), ("tcb/a/src/lib.rs", lib)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
        let tight = cfg.replace("max_total = 4", "max_total = 3");
        let d = check_snippet(
            "tcb_boundary",
            &tight,
            &[("T.md", ok), ("tcb/a/src/lib.rs", lib)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("4 lines, tests included (cap 3)"));
        let stale = format!("{ok}| `tcb/gone` | 1 | 1 |\n");
        let stale = stale.replace("\n\nTotals", "\n| `tcb/gone` | 1 | 1 |\n\nTotals");
        let d = check_snippet(
            "tcb_boundary",
            cfg,
            &[("T.md", &stale), ("tcb/a/src/lib.rs", lib)],
        )
        .unwrap();
        assert!(d.iter().any(|d| d.message.contains("tcb/gone")), "{d:#?}");
    }

    #[test]
    fn code_lines_skip_comments_and_blanks() {
        let src = "//! crate doc\n\n/// item doc\npub fn f() { // trailing\n    /* a\n       /* nested */\n    still comment */ let s = \"// not a comment\";\n    let r = r#\"\n\n\"#;\n    let c = '/'; let l: &'static str = \"\";\n}\n";
        let got: Vec<bool> = super::code_lines(src);
        assert_eq!(
            got,
            [
                false, false, false, true, false, false, true, true, false, true, true, true
            ],
            "{src}"
        );
    }

    #[test]
    fn loc_count_code_ignores_docs() {
        let lib = "/// Doc.\npub fn f() {}\n\n// note\n#[cfg(test)]\nmod tests {\n    /* t */\n}\n";
        let base = "tests = true\nloc = { max_non_test = 1, max_total = 3 COUNT}";
        let run = |cfg: &str, src: &str| {
            check_snippet("tcb_boundary", cfg, &[("tcb/a/src/lib.rs", src)]).unwrap()
        };
        let code = base.replace("COUNT", ", count = \"code\" ");
        let all = base.replace("COUNT", "");
        // Code lines: `pub fn f`, `#[cfg(test)]`, `mod tests {`, `}`: 4 total, 1 non-test.
        let d = run(&code.replace("max_total = 3", "max_total = 4"), lib);
        assert!(d.is_empty(), "{d:#?}");
        let d = run(&code, lib);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.contains("4 lines, tests included (cap 3)"),
            "{d:#?}"
        );
        // The default counts all 8 lines, 4 of them non-test.
        let d = run(&all, lib);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d.iter()
                .any(|d| d.message.contains("4 non-test lines (cap 1)")),
            "{d:#?}"
        );
        assert!(
            d.iter()
                .any(|d| d.message.contains("8 lines, tests included")),
            "{d:#?}"
        );
        // Negative control: more doc lines change nothing under "code", and do by default.
        let documented = format!(
            "//! Crate doc.\n//!\n/* block\n   doc */\n{}",
            lib.replace("/// Doc.\n", "/// Doc.\n///\n/// More.\n\n")
        );
        let tight = code.replace("max_total = 3", "max_total = 4");
        let d = run(&tight, &documented);
        assert!(d.is_empty(), "{d:#?}");
        let loose_all = all
            .replace("max_non_test = 1", "max_non_test = 4")
            .replace("max_total = 3", "max_total = 8");
        let d = run(&loose_all, lib);
        assert!(d.is_empty(), "{d:#?}");
        let d = run(&loose_all, &documented);
        assert!(!d.is_empty(), "{d:#?}");
    }

    #[test]
    fn loc_count_rejects_unknown_mode() {
        let e = check_snippet(
            "tcb_boundary",
            "loc = { max_total = 1, count = \"words\" }",
            &[("a/src/lib.rs", "")],
        );
        assert!(e.is_err());
    }
}
