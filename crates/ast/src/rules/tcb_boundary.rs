//! `tcb_boundary`: keep the trusted computing base small, explicit and inventoried.
//!
//! An instance does any of four things over the files it includes:
//!
//! * `forbid`: token patterns (`unsafe`, `external_body`, `assume(`, `admit()`, ...) that may not
//!   appear; the trusted crates are what the instance excludes.
//! * `require_tag`: each match of these patterns needs a tag naming a ledger row within `window`
//!   lines above it (a trusted mint documents which trust premise it rests on). With `items`
//!   (a list of column names), the item the match belongs to must also be listed in the cited
//!   row: a backticked span of one of those columns names it, so a tag alone
//!   cannot trust a new function; the row's reviewed text must name it. A type specification
//!   (`#[verifier::external_type_specification] struct ExT(T);`) is also listed by `T`. With
//!   `unique_in` (a column naming files, `"File"`), a row lists only items of the files that this
//!   cell of it names, and each item is listed in exactly one row, so each trusted item rests on
//!   one premise: the cited row's cell names the match's file, and no other row lists the item
//!   that names the file too, or that names files of this instance and none that has an item of
//!   that name.
//! * `loc`: caps on the lines of all included files together (non-test and total). By default
//!   every line counts. With `count = "code"`, a line counts only if it holds something besides
//!   whitespace and comments (`//`, `///`, `//!` and `/* */`, nested or not), so documenting
//!   trusted code costs no budget. The ledger's counts use the same mode. With `test_cfgs` (compiler
//!   cfgs that no shipped build sets, say the one of a fake driver), a line that compiles only under
//!   them counts as test code: an item, statement, field, field value or match arm under
//!   `#[cfg(x)]`, `#[cfg(any(x, test))]` with every alternative listed, or `#[cfg(all(x, ..))]`, and
//!   each line of a file that only a `mod` under such a cfg declares. What `not(x)` gates still
//!   counts. Only this count changes: every rule judges those lines as before.
//! * `ledger`: a markdown table listing every included crate with its line counts, plus a
//!   totals sentence, kept equal to the source. With `counts = false` the table only has to list
//!   every included crate (and nothing else); the `loc` caps still bound the code, and a cap
//!   finding prints the per-crate counts.
//!
//! With `unsafe_traits = true` (beside `forbid = ["unsafe"]`), two uses of `unsafe` that hold no
//! unsafe operation are judged by what they are, not by the token:
//!
//! * an `unsafe trait` declaration is accepted anywhere if its body holds no other `unsafe`
//!   token (no unsafe fn, no unsafe block): the keyword only marks who may implement it;
//! * an `unsafe impl` of a trait some file of the workspace declares that way is accepted only
//!   in a crate Verus verifies (`[package.metadata.verus] verify = true`), so a plain-Rust crate
//!   (say one with `forbid(unsafe_code)`) cannot implement it. Every other `unsafe impl`
//!   (`Send`, `Sync`, a trait declared outside the workspace) stays refused.
//!
//! A ledger path (`ledger.file`, `require_tag.ledger`) names a file or a directory. In a directory
//! ledger each `.md` file holds one row, named by its path relative to the directory without
//! `.md`: a tag's row exists when its file does, and a body row filed under another row's name is
//! a finding of the `ledger` check (see [`crate::ledger`]).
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
//!                                                    # add exact = true to refuse a cap above the count
//! ledger = { file = "tcb/TRUSTED.md", totals = "Totals: {lines} lines, {non_test} non-test" }
//!
//! [ast.rules.tcb-rows]                               # one file per row, no committed counts
//! kind = "tcb_boundary"
//! include = ["tcb/**"]
//! loc = { max_total = 2200 }
//! ledger = { file = "tcb/TRUSTED.d", counts = false }  # tcb/TRUSTED.d/tcb/ffi.md lists `tcb/ffi`
//! ```

use crate::diag::Diagnostic;
use crate::ledger::{Ledger, backticked, count};
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, ParsedFile, Tok, TokKind};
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
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("forbid", NameKind::Words),
    NameParam::new("require_tag.patterns", NameKind::Words),
];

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
    /// Columns of the cited row whose backticked spans list the items it trusts (`["Items",
    /// "Function"]`). When non-empty, the function (or, outside any function, the item) a match
    /// belongs to must be listed in one of them.
    #[serde(default)]
    items: Vec<String>,
    /// A column whose backticked spans name files (`"File"`). When set (with `items`), a row lists
    /// only items of the files it names there, and one row alone lists an item (module docs).
    #[serde(default)]
    unique_in: Option<String>,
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
    /// A cap above the measured count is refused too, so a change that shrinks the trusted
    /// code must lower the cap in the same change and no headroom is left for later.
    #[serde(default)]
    exact: bool,
    /// Compiler cfgs that no shipped build sets: what compiles only under them is counted as tests.
    #[serde(default)]
    test_cfgs: Vec<String>,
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
pub(super) fn code_lines(src: &str) -> Vec<bool> {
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

/// `(lines, non-test lines)` of `f` under `mode`; `cfgs` are the names of `loc.test_cfgs` and `test`.
fn file_counts(f: &ParsedFile, mode: LocCount, cfgs: &BTreeSet<String>) -> (u64, u64) {
    let spans: Vec<(u32, u32)> = f
        .cfg_spans
        .iter()
        .filter(|(_, _, names)| names.iter().all(|n| cfgs.contains(n)))
        .map(|&(a, b, _)| (a, b))
        .collect();
    let test = |n: u32| f.is_test_line(n) || spans.iter().any(|&(a, b)| a <= n && n <= b);
    let counted: Vec<bool> = match mode {
        LocCount::All => (0..f.lines).map(|_| true).collect(),
        LocCount::Code => code_lines(f.source.strip_prefix('\u{feff}').unwrap_or(&f.source)),
    };
    let mut all = 0;
    let mut prod = 0;
    for (n, _) in (1u32..).zip(&counted).filter(|(_, c)| **c) {
        all += 1;
        if !test(n) {
            prod += 1;
        }
    }
    (all, prod)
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
    /// Whether rows carry line counts the rule checks (default). With `counts = false` the ledger
    /// only has to list every included crate; the `loc` caps still bound the code.
    #[serde(default = "yes")]
    counts: bool,
}

const fn yes() -> bool {
    true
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
    /// Judge `unsafe trait` declarations and `unsafe impl`s of them by what they hold (module docs).
    #[serde(default)]
    unsafe_traits: bool,
}

struct Rule {
    p: Params,
    /// The traits the workspace declares `unsafe trait` with no unsafe item, built once.
    declared: std::sync::OnceLock<std::collections::BTreeSet<String>>,
    forbid: Vec<Pattern>,
    tagged: Vec<Pattern>,
    tag: Option<regex::Regex>,
    totals: Option<regex::Regex>,
}

fn compile(list: &[String]) -> Result<Vec<Pattern>> {
    list.iter()
        .map(|s| Pattern::new(s).map_err(|e| anyhow!("rule `{ID}`: {e}")))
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
    if let Some(l) = &p.ledger
        && !l.counts
        && l.totals.is_some()
    {
        return Err(anyhow!(
            "rule `{ID}`: `ledger.totals` needs `counts = true`"
        ));
    }
    let totals = p
        .ledger
        .as_ref()
        .and_then(|l| l.totals.as_ref())
        .map(|t| template(t, &["lines", "non_test"]))
        .transpose()?;
    if p.unsafe_traits && !p.forbid.iter().any(|f| f == "unsafe") {
        return Err(anyhow!(
            "rule `{ID}`: `unsafe_traits` needs `forbid = [\"unsafe\"]`"
        ));
    }
    Ok(Box::new(Rule {
        p,
        declared: std::sync::OnceLock::new(),
        forbid,
        tagged,
        tag,
        totals,
    }))
}

/// Index of the token closing the group opened at `open` (`toks.len()` when unclosed).
fn group_end(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0i32;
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
    toks.len()
}

/// For `unsafe` at `i` followed by `trait Name ... { body }`: the name, and whether the body
/// holds no other `unsafe` token.
fn unsafe_trait_decl(toks: &[Tok], i: usize) -> Option<(String, bool)> {
    if !toks.get(i + 1)?.is_ident("trait") {
        return None;
    }
    let name = toks
        .get(i + 2)
        .filter(|t| t.kind == TokKind::Ident)?
        .text
        .clone();
    let open =
        (i + 3..toks.len()).find(|&j| toks[j].kind == TokKind::Open && toks[j].text == "{")?;
    let end = group_end(toks, open);
    let clean = !toks[open..end].iter().any(|t| t.is_ident("unsafe"));
    Some((name.to_string(), clean))
}

/// For `unsafe` at `i` followed by `impl [<..>] Path for ..`: the trait's last path segment.
fn unsafe_impl_trait(toks: &[Tok], i: usize) -> Option<String> {
    if !toks.get(i + 1)?.is_ident("impl") {
        return None;
    }
    let mut j = i + 2;
    let mut angle = 0i32;
    let mut last = None;
    while j < toks.len() {
        let t = &toks[j];
        match t.kind {
            TokKind::Punct { .. } if t.text == "<" => angle += 1,
            TokKind::Punct { .. } if t.text == ">" => angle -= 1,
            TokKind::Ident if angle == 0 && t.is_ident("for") => return last,
            TokKind::Ident if angle == 0 => last = Some(t.text.to_string()),
            TokKind::Open if t.text == "{" => return None,
            _ => {}
        }
        j += 1;
    }
    None
}

impl Rule {
    /// Whether the file at `path` has a tagged construct whose item is `is` (its name, its owners and
    /// the type it specifies); `None` when this instance does not judge the file.
    fn holds(&self, ctx: &WorkspaceCtx<'_>, path: &str, is: &TrustedItem) -> Option<bool> {
        let g = ctx.files().find(|g| g.path == path)?;
        let aliases = ctx.ws.aliases(g);
        Some(self.tagged.iter().any(|pat| {
            pat.find_in(g, aliases)
                .into_iter()
                .any(|i| trusted_item(g, &g.tokens[i]).is_some_and(|it| it.same_name(is)))
        }))
    }

    /// `unsafe` at token `i` of `f` is an accepted `unsafe trait` declaration or an accepted
    /// `unsafe impl` of one (module docs).
    fn accepted_unsafe(&self, f: &ParsedFile, i: usize, ctx: &WorkspaceCtx<'_>) -> bool {
        if let Some((_, clean)) = unsafe_trait_decl(&f.tokens, i) {
            return clean;
        }
        let Some(name) = unsafe_impl_trait(&f.tokens, i) else {
            return false;
        };
        let declared = self.declared.get_or_init(|| {
            ctx.ws
                .files
                .iter()
                .flat_map(|g| {
                    (0..g.tokens.len())
                        .filter(|&k| g.tokens[k].is_ident("unsafe"))
                        .filter_map(|k| unsafe_trait_decl(&g.tokens, k))
                        .filter(|(_, clean)| *clean)
                        .map(|(n, _)| n)
                        .collect::<Vec<_>>()
                })
                .collect()
        });
        declared.contains(&name) && ctx.crate_of(f).is_some_and(|c| c.verified)
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        if self.p.loc.is_some()
            || self.p.ledger.is_some()
            || self.p.require_tag.is_some()
            || self.p.unsafe_traits
        {
            Scope::Workspace
        } else {
            Scope::File
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let aliases = ctx.ws.aliases(f);
        let reason = self
            .p
            .reason
            .as_deref()
            .unwrap_or("outside the trusted code");
        for pat in &self.forbid {
            for i in pat.find_in(f, aliases) {
                let t = &f.tokens[i];
                if self.p.unsafe_traits && pat.text == "unsafe" && self.accepted_unsafe(f, i, ctx) {
                    continue;
                }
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
            .ledger(&cfg.ledger)
            .map(|l| l.row_names())
            .unwrap_or_default();
        for pat in &self.tagged {
            for i in pat.find_in(f, aliases) {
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
                        .help(format!(
                            "add the row to {} (a reviewed trust change; in a directory ledger, the file {}/{n}.md) or fix the tag",
                            cfg.ledger,
                            cfg.ledger.trim_end_matches('/')
                        )),
                    ),
                    Some(n) => {
                        if !cfg.items.is_empty()
                            && let Some(l) = ctx.ledger(&cfg.ledger)
                            && let Some(d) =
                                unlisted(f, t, &pat.text, &n, &l, cfg, &|path, is| {
                                    self.holds(ctx, path, is)
                                })
                        {
                            out.push(d);
                        }
                    }
                }
            }
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mode = self.p.loc.as_ref().map_or(LocCount::All, |l| l.count);
        let mut cfgs: BTreeSet<String> = self
            .p
            .loc
            .iter()
            .flat_map(|l| l.test_cfgs.iter().cloned())
            .collect();
        if !cfgs.is_empty() {
            cfgs.insert("test".into());
        }
        let gated = ctx.ws.cfg_module_files(&cfgs);
        let mut per_crate: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
        for f in ctx.files() {
            let dir = ctx.crate_of(f).map_or("", |c| c.dir.as_str());
            let e = per_crate.entry(dir).or_default();
            let (all, prod) = file_counts(f, mode, &cfgs);
            e.0 += all;
            if !gated.contains(f.path.as_str()) {
                e.1 += prod;
            }
        }
        let (total, prod) = per_crate
            .values()
            .fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        let breakdown = per_crate
            .iter()
            .map(|(d, (a, p))| format!("{d}: {a} lines, {p} non-test"))
            .collect::<Vec<_>>()
            .join("; ");
        let shrink = format!(
            "shrink the trusted code: move logic into verified crates (per crate: {breakdown})"
        );
        if let Some(loc) = &self.p.loc {
            let caps = [
                (loc.max_non_test, prod, "non-test lines"),
                (loc.max_total, total, "lines, tests included"),
            ];
            for (cap, n, what) in caps {
                let Some(m) = cap else { continue };
                if n > m {
                    out.push(
                        Diagnostic::workspace(format!("the trusted code has {n} {what} (cap {m})"))
                            .help(shrink.clone()),
                    );
                } else if loc.exact && n < m {
                    out.push(
                        Diagnostic::workspace(format!(
                            "the trusted code has {n} {what} but the cap is {m}: lower the cap to {n}"
                        ))
                        .help(format!(
                            "loc.exact = true: a cap above the count leaves headroom a later change can spend unseen (per crate: {breakdown})"
                        )),
                    );
                }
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
        let Some(ledger) = ctx.ledger(&l.file) else {
            out.push(
                Diagnostic::workspace(format!("{} does not exist", l.file))
                    .help("write the ledger of trusted crates"),
            );
            return;
        };
        out.extend(ledger.misfiled());
        let mut cols = vec![l.crate_column.as_str()];
        if l.counts {
            cols.extend([l.lines_column.as_str(), l.non_test_column.as_str()]);
        }
        if !ledger.has_table_with(&cols) {
            out.push(Diagnostic::workspace(format!(
                "{} has no table with columns {}",
                l.file,
                cols.join(", ")
            )));
            return;
        }
        let mut rows: BTreeMap<String, (String, Option<u64>, Option<u64>)> = BTreeMap::new();
        for r in ledger.rows_with(&cols) {
            if let Some(name) = backticked(r.cell(&l.crate_column)).into_iter().next() {
                rows.insert(
                    name,
                    (
                        r.at(),
                        count(r.cell(&l.lines_column)),
                        count(r.cell(&l.non_test_column)),
                    ),
                );
            }
        }
        let fix = if l.counts {
            format!("update {} to the source's counts", l.file)
        } else {
            format!("add the crate's row to {}", l.file)
        };
        for (dir, (t_all, t_prod)) in per_crate {
            match rows.get(*dir) {
                None if l.counts => out.push(Diagnostic::workspace(format!("{dir} has no row (`{dir}` | lines | non-test lines |) in {}", l.file)).help(fix.clone())),
                None => out.push(Diagnostic::workspace(format!("{dir} has no row (`{dir}` in column {}) in {}", l.crate_column, l.file)).help(fix.clone())),
                Some((at, a, p)) if l.counts && (*a, *p) != (Some(*t_all), Some(*t_prod)) => out.push(
                    Diagnostic::workspace(format!(
                        "{at}: says {dir} has {} lines, {} non-test; the source has {t_all}, {t_prod}",
                        a.map_or_else(|| "?".into(), |v| v.to_string()),
                        p.map_or_else(|| "?".into(), |v| v.to_string())
                    ))
                    .help(fix.clone()),
                ),
                Some(_) => {}
            }
        }
        for (name, (at, ..)) in &rows {
            if !per_crate.contains_key(name.as_str()) {
                out.push(
                    Diagnostic::workspace(format!(
                        "{at}: has a row for {name}, which is not an included crate"
                    ))
                    .help("delete the row, or include the crate"),
                );
            }
        }
        if let (Some(re), Some(tpl)) = (&self.totals, &l.totals) {
            let text: String = ledger
                .files
                .iter()
                .filter_map(|f| ctx.read(&f.path))
                .collect::<Vec<_>>()
                .join("\n");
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

/// The item a match at `t` belongs to, as `(name, self type, trait)`: the innermost function
/// whose lines (from its `fn` keyword to its end) hold it, with its impl's self type and trait.
/// Otherwise, the match sits in the attributes of the item that follows it: the nearest
/// function, or documentable item (a struct, say), starting at or below it.
pub(super) fn owner(f: &ParsedFile, t: &Tok) -> Option<(String, Option<String>, Option<String>)> {
    let of = |g: &FnInfo| (g.name.clone(), g.impl_self.clone(), g.impl_trait.clone());
    if let Some(g) = f
        .fns
        .iter()
        .filter(|g| (g.line..=g.end_line).contains(&t.line))
        .max_by_key(|g| g.line)
    {
        return Some(of(g));
    }
    let next_fn = f
        .fns
        .iter()
        .filter(|g| g.line >= t.line)
        .min_by_key(|g| g.line);
    let next_item = f
        .items
        .iter()
        .filter(|i| i.line >= t.line)
        .min_by_key(|i| i.line);
    match (next_fn, next_item) {
        (Some(g), Some(i)) if i.line < g.line => Some((i.name.clone(), None, None)),
        (Some(g), _) => Some(of(g)),
        (None, Some(i)) => Some((i.name.clone(), None, None)),
        (None, None) => None,
    }
}

/// The type a type specification at `t` specifies: `T` when the item `name` that follows is
/// `struct name(T);` and `#[verifier::external_type_specification]` is one of its attributes (in the
/// attribute and comment lines around `t`, down to the item).
fn specified(f: &ParsedFile, t: &Tok, name: &str) -> Option<String> {
    let d = f
        .types
        .iter()
        .find(|d| d.name == name && d.line >= t.line)?;
    // The item's attribute block: up from the match over attribute and comment lines, down to the item.
    let mut from = t.line;
    while from > 1 {
        let above = f.line_text(from - 1).trim_start();
        if !(above.starts_with("#[") || above.starts_with("//")) {
            break;
        }
        from -= 1;
    }
    let marked = (from..=d.line).any(|l| f.line_text(l).contains("external_type_specification"));
    marked.then(|| d.single_field.clone()).flatten()
}

/// A backticked span reduced to the path it names: generics, an argument list and a leading
/// `&` dropped (`run<E: G>` and `run()` are `run`).
fn span_path(span: &str) -> &str {
    let s = span.trim().trim_start_matches('&');
    let end = s.find(['<', '(', ' ']).unwrap_or(s.len());
    &s[..end]
}

/// Whether `cell` lists the item `name` (of `owners`, its impl's self type and trait).
///
/// A span lists it when it is `Owner::name` for one of the owners, or ends with `::Owner::name`
/// (a path to it). A free function is listed by the span `name` or a path ending `::name`. A
/// method is listed by the bare span `name` only when the same cell also holds a span naming one
/// of its owners: the ledger's `Type` (`a`, `b`) form.
fn listed(cell: &str, name: &str, owners: &[&str]) -> bool {
    let spans = backticked(cell);
    let paths: Vec<&str> = spans.iter().map(|s| span_path(s)).collect();
    let names = |p: &str, q: &str| p == q || p.ends_with(&format!("::{q}"));
    if owners.is_empty() {
        return paths.iter().any(|p| names(p, name));
    }
    let qualified = owners.iter().any(|o| {
        let q = format!("{o}::{name}");
        paths.iter().any(|p| names(p, &q))
    });
    qualified || (paths.contains(&name) && owners.iter().any(|o| paths.contains(o)))
}

/// The cells of `columns` in the rows the ledger holds under `row` (a directory ledger's row
/// file; in a file ledger, the rows whose first cell names `row`), or `None` when no table of
/// those rows has any of the columns.
fn row_cells<'a>(l: &'a Ledger, row: &str, columns: &[String]) -> Option<Vec<&'a str>> {
    let mut out = Vec::new();
    let mut any = false;
    for file in &l.files {
        if l.dir && file.row.as_deref() != Some(row) {
            continue;
        }
        for table in &file.tables {
            let cols: Vec<usize> = columns.iter().filter_map(|c| table.column(c)).collect();
            if cols.is_empty() {
                continue;
            }
            for (_, cells) in &table.rows {
                let first = cells.first().map(|c| backticked(c));
                if !l.dir && first.and_then(|b| b.into_iter().next()).as_deref() != Some(row) {
                    continue;
                }
                any = true;
                out.extend(
                    cols.iter()
                        .filter_map(|&i| cells.get(i))
                        .map(String::as_str),
                );
            }
        }
    }
    any.then_some(out)
}

/// The item that a trusted construct belongs to.
struct TrustedItem {
    name: String,
    /// The impl's type and trait, for a method.
    owners: Vec<String>,
    /// The type that a type specification is about.
    specified: Option<String>,
}

impl TrustedItem {
    /// Whether a ledger cell that lists the one lists the other.
    fn same_name(&self, o: &Self) -> bool {
        (self.name == o.name && self.owners == o.owners)
            || (self.specified.is_some() && self.specified == o.specified)
    }
}

/// The item that the construct at `t` belongs to.
fn trusted_item(f: &ParsedFile, t: &Tok) -> Option<TrustedItem> {
    let (name, self_ty, trait_) = owner(f, t)?;
    let owners: Vec<String> = [self_ty, trait_].into_iter().flatten().collect();
    let specified = owners.is_empty().then(|| specified(f, t, &name)).flatten();
    Some(TrustedItem {
        name,
        owners,
        specified,
    })
}

/// The finding for an item that its cited row lists (`item`, found in a cell by `lists`), where the row
/// does not name the item's file, or where another row lists it that may not (`unique_in`, module docs).
/// `holds` says whether a file has such an item.
#[allow(clippy::too_many_arguments, reason = "the parts of one finding")]
fn not_its_own(
    f: &ParsedFile,
    t: &Tok,
    what: &str,
    row: &str,
    l: &Ledger,
    cfg: &TagCfg,
    item: &str,
    lists: &dyn Fn(&str) -> bool,
    holds: &dyn Fn(&str) -> Option<bool>,
) -> Option<Diagnostic> {
    let col = cfg.unique_in.as_deref()?;
    let (cited, others): (Vec<_>, Vec<_>) = l
        .rows_with(&[col])
        .into_iter()
        .filter(|r| cfg.items.iter().any(|c| lists(r.cell(c))))
        .partition(|r| {
            let name = if l.dir {
                r.file.row.clone()
            } else {
                r.cells
                    .first()
                    .and_then(|c| backticked(c).into_iter().next())
            };
            name.as_deref() == Some(row)
        });
    let files = |cell: &str| -> Vec<String> {
        backticked(cell)
            .iter()
            .map(|p| span_path(p).to_string())
            .collect()
    };
    if !cited.is_empty() && !cited.iter().any(|r| files(r.cell(col)).contains(&f.path)) {
        return Some(
            Diagnostic::at(
                &f.path,
                t.line,
                t.col,
                format!("`{what}` of `{item}` tagged with row `{row}`, which lists `{item}` but does not name {} in its `{col}` column", f.path),
            )
            .help("a row lists only items of the files it names: name the file there (a reviewed trust change) or fix the tag"),
        );
    }
    // Another row may list an item of this name that stands in a file of its own.
    let others: Vec<String> = others
        .into_iter()
        .filter(|r| {
            let named = files(r.cell(col));
            let found: Vec<bool> = named.iter().filter_map(|p| holds(p)).collect();
            named.contains(&f.path) || (!found.is_empty() && !found.contains(&true))
        })
        .map(|r| r.at())
        .collect();
    if others.is_empty() {
        return None;
    }
    Some(
        Diagnostic::at(
            &f.path,
            t.line,
            t.col,
            format!(
                "`{what}` of `{item}` tagged with row `{row}`, but {} also list(s) `{item}` for {}",
                others.join(", "),
                f.path
            ),
        )
        .help("each trusted item rests on one row: drop it from all rows but one (a reviewed trust change)"),
    )
}

/// The finding for a match at `t`, tagged with row `row`, whose item that row does not list, or
/// that another row lists too. `holds` says whether a file has such an item (`Rule::holds`).
fn unlisted(
    f: &ParsedFile,
    t: &Tok,
    what: &str,
    row: &str,
    l: &Ledger,
    cfg: &TagCfg,
    holds: &dyn Fn(&str, &TrustedItem) -> Option<bool>,
) -> Option<Diagnostic> {
    let cols = cfg
        .items
        .iter()
        .map(|c| format!("`{c}`"))
        .collect::<Vec<_>>()
        .join(" or ");
    let file = if l.dir {
        format!("{}/{row}.md", cfg.ledger.trim_end_matches('/'))
    } else {
        cfg.ledger.clone()
    };
    let Some(is) = trusted_item(f, t) else {
        return Some(
            Diagnostic::at(
                &f.path,
                t.line,
                t.col,
                format!("`{what}` tagged with row `{row}` belongs to no function or item to look up in {file}"),
            )
            .help("move it into a function the row lists"),
        );
    };
    let name = &is.name;
    let owners: Vec<&str> = is.owners.iter().map(String::as_str).collect();
    let item = owners
        .first()
        .map_or_else(|| name.clone(), |o| format!("{o}::{name}"));
    let Some(cells) = row_cells(l, row, &cfg.items) else {
        return Some(
            Diagnostic::at(
                &f.path,
                t.line,
                t.col,
                format!("`{what}` of `{item}` tagged with row `{row}`, whose file {file} has no {cols} column to list it in"),
            )
            .help("cite a row that lists the items it trusts, or add the column (a reviewed trust change)"),
        );
    };
    let lists = |c: &str| {
        listed(c, name, &owners)
            || is
                .specified
                .as_deref()
                .is_some_and(|a| listed(c, a, &owners))
    };
    if cells.iter().any(|c| lists(c)) {
        return not_its_own(f, t, what, row, l, cfg, &item, &lists, &|p| holds(p, &is));
    }
    let spell = owners
        .iter()
        .map(|o| format!("`{o}::{name}`"))
        .chain(owners.is_empty().then(|| format!("`{name}`")))
        .collect::<Vec<_>>()
        .join(" or ");
    Some(
        Diagnostic::at(
            &f.path,
            t.line,
            t.col,
            format!("`{what}` of `{item}` tagged with row `{row}`, but {file} does not list `{item}` in its {cols} column"),
        )
        .help(format!(
            "a tag alone does not trust an item: add {spell} to the row's {cols} cell in {file} (a reviewed trust change) or remove the trusted construct"
        )),
    )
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

    const VERIFIED: &str = "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n";
    const PLAIN: &str = "[package]\nname = \"p\"\n";
    const TRAITS: &str = "forbid = [\"unsafe\"]\nexclude = [\"tcb/**\"]\nunsafe_traits = true";

    fn traits_findings(files: &[(&str, &str)]) -> Vec<String> {
        check_snippet("tcb_boundary", TRAITS, files)
            .unwrap()
            .into_iter()
            .map(|d| format!("{}:{}", d.file.unwrap_or_default(), d.line))
            .collect()
    }

    #[test]
    fn unsafe_trait_declaration_holding_nothing_unsafe_passes_anywhere() {
        let decl = "pub unsafe trait VerifiedPolicy {\n    fn sound(&self) -> bool;\n}\n";
        let d = traits_findings(&[("e/Cargo.toml", PLAIN), ("e/src/lib.rs", decl)]);
        assert!(d.is_empty(), "{d:?}");
    }

    #[test]
    fn unsafe_trait_declaration_with_an_unsafe_item_is_refused() {
        let decl = "pub unsafe trait Raw {\n    unsafe fn poke(&self);\n}\n";
        let d = traits_findings(&[("e/Cargo.toml", PLAIN), ("e/src/lib.rs", decl)]);
        assert_eq!(d, ["e/src/lib.rs:1", "e/src/lib.rs:2"]);
    }

    #[test]
    fn unsafe_impl_of_a_declared_trait_only_in_a_verified_crate() {
        let decl = (
            "e/src/lib.rs",
            "pub unsafe trait VerifiedPolicy {\n    fn sound(&self) -> bool;\n}\n",
        );
        let imp = "struct R;\nunsafe impl<'a> e::VerifiedPolicy for R {\n    fn sound(&self) -> bool { true }\n}\n";
        // a verified crate implements it: accepted
        let d = traits_findings(&[
            ("e/Cargo.toml", PLAIN),
            decl,
            ("v/Cargo.toml", VERIFIED),
            ("v/src/lib.rs", imp),
        ]);
        assert!(d.is_empty(), "{d:?}");
        // a plain-Rust crate implements it: refused
        let d = traits_findings(&[
            ("e/Cargo.toml", PLAIN),
            decl,
            ("p/Cargo.toml", PLAIN),
            ("p/src/lib.rs", imp),
        ]);
        assert_eq!(d, ["p/src/lib.rs:2"]);
    }

    #[test]
    fn unsafe_impl_send_and_unsafe_blocks_stay_refused_in_a_verified_crate() {
        let src = "struct R;\nunsafe impl Send for R {}\nunsafe impl Sync for R {}\nfn f() { unsafe { g() } }\n";
        let d = traits_findings(&[("v/Cargo.toml", VERIFIED), ("v/src/lib.rs", src)]);
        assert_eq!(d, ["v/src/lib.rs:2", "v/src/lib.rs:3", "v/src/lib.rs:4"]);
    }

    #[test]
    fn unsafe_traits_needs_forbid_unsafe() {
        assert!(
            check_snippet(
                "tcb_boundary",
                "forbid = [\"assume(\"]\nunsafe_traits = true",
                &[("a/src/lib.rs", "")]
            )
            .is_err()
        );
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
    fn loc_exact_refuses_slack() {
        // Code lines: `pub fn f`, `#[cfg(test)]`, `mod tests {`, `}`: 4 total, 1 non-test.
        let lib = "pub fn f() {}\n#[cfg(test)]\nmod tests {\n}\n";
        let run = |caps: &str| {
            let cfg = format!("tests = true\nloc = {{ count = \"code\", {caps} }}");
            check_snippet("tcb_boundary", &cfg, &[("tcb/a/src/lib.rs", lib)]).unwrap()
        };
        // Equal caps pass, exact or not.
        let d = run("max_non_test = 1, max_total = 4, exact = true");
        assert!(d.is_empty(), "{d:#?}");
        let d = run("max_non_test = 1, max_total = 4");
        assert!(d.is_empty(), "{d:#?}");
        // Over a cap fails with the unchanged message, exact or not.
        for exact in ["", ", exact = true"] {
            let d = run(&format!("max_non_test = 1, max_total = 3{exact}"));
            assert_eq!(d.len(), 1, "{d:#?}");
            assert_eq!(
                d[0].message, "the trusted code has 4 lines, tests included (cap 3)",
                "{d:#?}"
            );
        }
        // Under a cap passes without exact (back-compat) and fails with it.
        let d = run("max_non_test = 2, max_total = 5");
        assert!(d.is_empty(), "{d:#?}");
        let d = run("max_non_test = 2, max_total = 5, exact = false");
        assert!(d.is_empty(), "{d:#?}");
        let d = run("max_non_test = 2, max_total = 5, exact = true");
        let msgs: Vec<_> = d.iter().map(|d| d.message.as_str()).collect();
        assert_eq!(
            msgs,
            [
                "the trusted code has 1 non-test lines but the cap is 2: lower the cap to 1",
                "the trusted code has 4 lines, tests included but the cap is 5: lower the cap to 4",
            ],
            "{d:#?}"
        );
        assert!(
            d.iter().all(|d| d
                .help
                .as_deref()
                .is_some_and(|h| h.contains("tcb/a: 4 lines, 1 non-test"))),
            "{d:#?}"
        );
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

    #[test]
    fn directory_ledger_rows_are_files() {
        let file_of = |n: &str| format!("| Row | File |\n| --- | --- |\n| `{n}` | x |\n");
        let ok = "// Trust row `alloc`\n#[verifier::external_body]\nfn mint() {}\n";
        let cfg = "require_tag = { patterns = [\"external_body\"], tag = \"Trust row `{row}`\", ledger = \"T.d\" }";
        let (alloc, other) = (file_of("alloc"), file_of("other"));
        let d = check_snippet(
            "tcb_boundary",
            cfg,
            &[
                ("T.d/alloc.md", &alloc),
                ("T.d/other.md", &other),
                ("a/src/lib.rs", ok),
            ],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // Negative control: the row's file is gone, so the tag names no row.
        let d = check_snippet(
            "tcb_boundary",
            cfg,
            &[("T.d/other.md", &other), ("a/src/lib.rs", ok)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("row `alloc`"), "{d:#?}");
        assert!(
            d[0].help.as_deref().unwrap_or("").contains("T.d/alloc.md"),
            "{d:#?}"
        );
    }

    #[test]
    fn directory_inventory_without_counts() {
        let lib = "pub fn f() {}\npub fn g() {}\n";
        let row = "| Crate | Premise |\n| --- | --- |\n| `tcb/a` | p |\n";
        let cfg = "loc = { max_total = 2 }\nledger = { file = \"T.d\", counts = false }";
        let run =
            |cfg: &str, files: &[(&str, &str)]| check_snippet("tcb_boundary", cfg, files).unwrap();
        let d = run(cfg, &[("T.d/tcb/a.md", row), ("tcb/a/src/lib.rs", lib)]);
        assert!(d.is_empty(), "{d:#?}");
        // A stale count table is not needed and not read.
        let stale = "| Crate | Lines | Non-test lines | Premise |\n| --- | --- | --- | --- |\n| `tcb/a` | 99 | 99 | p |\n";
        let d = run(cfg, &[("T.d/tcb/a.md", stale), ("tcb/a/src/lib.rs", lib)]);
        assert!(d.is_empty(), "{d:#?}");
        // Negative controls: over the cap; a crate with no row; a row in another row's file.
        let d = run(
            &cfg.replace("max_total = 2", "max_total = 1"),
            &[("T.d/tcb/a.md", row), ("tcb/a/src/lib.rs", lib)],
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.contains("2 lines, tests included (cap 1)"),
            "{d:#?}"
        );
        assert!(
            d[0].help
                .as_deref()
                .unwrap_or("")
                .contains("tcb/a: 2 lines, 2 non-test"),
            "{d:#?}"
        );
        let d = run(
            cfg,
            &[
                ("T.d/tcb/a.md", row),
                ("tcb/a/src/lib.rs", lib),
                ("tcb/b/src/lib.rs", ""),
            ],
        );
        assert!(
            d.iter().any(|d| d.message.contains("tcb/b has no row")),
            "{d:#?}"
        );
        let d = run(cfg, &[("T.d/tcb/x.md", row), ("tcb/a/src/lib.rs", lib)]);
        assert!(
            d.iter()
                .any(|d| d.message.contains("in the file of row `tcb/x`")),
            "{d:#?}"
        );
        // Totals need counts.
        let e = check_snippet(
            "tcb_boundary",
            &cfg.replace(
                "counts = false",
                "counts = false, totals = \"T: {lines} {non_test}\"",
            ),
            &[("tcb/a/src/lib.rs", lib)],
        );
        assert!(e.is_err());
    }

    #[test]
    fn directory_ledger_tags_in_out_of_line_test_modules() {
        // A file compiled only under `#[cfg(test)] mod x;` is test code (0.5.3); with `tests = true`
        // its tags still resolve against the directory ledger's row files.
        let lib = "#[cfg(test)]\nmod x;\npub fn f() {}\n";
        let tagged =
            |r: &str| format!("// Trust row `{r}`\n#[verifier::external_body]\nfn mint() {{}}\n");
        let alloc_row = "| Row | File |\n| --- | --- |\n| `alloc` | x |\n";
        let cfg = "tests = true\nrequire_tag = { patterns = [\"external_body\"], tag = \"Trust row `{row}`\", ledger = \"T.d\" }";
        let run = |cfg: &str, x: &str| {
            check_snippet(
                "tcb_boundary",
                cfg,
                &[
                    ("T.d/alloc.md", alloc_row),
                    ("a/src/lib.rs", lib),
                    ("a/src/x.rs", x),
                ],
            )
            .unwrap()
        };
        let d = run(cfg, &tagged("alloc"));
        assert!(d.is_empty(), "{d:#?}");
        // Negative control: a row with no file is refused inside the test module too.
        let d = run(cfg, &tagged("nope"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].file.as_deref(), Some("a/src/x.rs"), "{d:#?}");
        assert!(
            d[0].help.as_deref().unwrap_or("").contains("T.d/nope.md"),
            "{d:#?}"
        );
        // Without `tests = true` the test module is not judged at all.
        let d = run(&cfg.replace("tests = true\n", ""), &tagged("nope"));
        assert!(d.is_empty(), "{d:#?}");
    }

    const ITEMS_CFG: &str = "tests = true\nrequire_tag = { patterns = [\"external_body\", \"Tracked::assume_new\"], tag = \"Trust row `{row}`\", ledger = \"T.d\", items = [\"Items\", \"Function\"] }";

    fn tagged_fn(row: &str, head: &str, name: &str, tail: &str) -> String {
        format!(
            "{head}\n// Trust row `{row}`\n#[verifier::external_body]\nfn {name}() {{}}\n{tail}\n"
        )
    }

    #[test]
    fn items_listed_pass() {
        let row = "| Row | File | Items |\n| --- | --- | --- |\n| `alloc` | x | `mint`, `Pool::take`, `Store` (`len`, `base`), `Dev::open` |\n";
        let src = [
            tagged_fn("alloc", "", "mint", ""),
            tagged_fn("alloc", "impl Pool {", "take", "}"),
            tagged_fn("alloc", "impl Store {", "len", "}"),
            tagged_fn("alloc", "impl Dev for Io {", "open", "}"),
        ];
        for s in &src {
            let d = check_snippet(
                "tcb_boundary",
                ITEMS_CFG,
                &[("T.d/alloc.md", row), ("a/src/lib.rs", s)],
            )
            .unwrap();
            assert!(d.is_empty(), "{s}\n{d:#?}");
        }
    }

    #[test]
    fn items_unlisted_refused() {
        // Planted negative controls: a tag that names a real row, on an item the row does not list.
        let row = "| Row | File | Items |\n| --- | --- | --- |\n| `alloc` | x | `mint`, `Store` (`len`) |\n";
        let cases = [
            (
                tagged_fn("alloc", "impl DeviceIo for Io {", "set_kv_pool", "}"),
                "`Io::set_kv_pool`",
            ),
            (tagged_fn("alloc", "", "sneak", ""), "`sneak`"),
            // A bare `len` lists a method only beside its owner's span.
            (
                tagged_fn("alloc", "impl Other {", "len", "}"),
                "`Other::len`",
            ),
            (
                "// Trust row `alloc`\nfn grab() -> Tracked<P> { Tracked::assume_new() }\n".into(),
                "`grab`",
            ),
        ];
        for (s, item) in &cases {
            let d = check_snippet(
                "tcb_boundary",
                ITEMS_CFG,
                &[("T.d/alloc.md", row), ("a/src/lib.rs", s)],
            )
            .unwrap();
            assert_eq!(d.len(), 1, "{s}\n{d:#?}");
            let m = &d[0].message;
            assert!(
                m.contains(item) && m.contains("row `alloc`") && m.contains("T.d/alloc.md"),
                "{d:#?}"
            );
            assert_eq!(d[0].file.as_deref(), Some("a/src/lib.rs"));
        }
        // Without `items`, the same tags pass: only the row's existence is checked.
        let plain = ITEMS_CFG.replace(", items = [\"Items\", \"Function\"]", "");
        for (s, _) in &cases {
            let d = check_snippet(
                "tcb_boundary",
                &plain,
                &[("T.d/alloc.md", row), ("a/src/lib.rs", s)],
            )
            .unwrap();
            assert!(d.is_empty(), "{d:#?}");
        }
    }

    #[test]
    fn items_function_column_and_trait_spelling() {
        let row = "| Row | File | Function | Authorized call sites | Premise |\n| --- | --- | --- | --- | --- |\n| `mint` | x | `RankSlot::mint_once` | y | p |\n| `mint` | x | `DeviceIo::arena_store` | y | p |\n";
        let run = |s: &str| {
            check_snippet(
                "tcb_boundary",
                ITEMS_CFG,
                &[("T.d/mint.md", row), ("a/src/lib.rs", s)],
            )
            .unwrap()
        };
        let d = run(&tagged_fn("mint", "impl RankSlot {", "mint_once", "}"));
        assert!(d.is_empty(), "{d:#?}");
        // A trait method is listed by `Trait::name` as well as `Type::name`.
        let d = run(&tagged_fn(
            "mint",
            "impl DeviceIo for CertifiedIo {",
            "arena_store",
            "}",
        ));
        assert!(d.is_empty(), "{d:#?}");
        let d = run(&tagged_fn(
            "mint",
            "impl DeviceIo for CertifiedIo {",
            "set_kv_pool",
            "}",
        ));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].help
                .as_deref()
                .unwrap_or("")
                .contains("`CertifiedIo::set_kv_pool` or `DeviceIo::set_kv_pool`"),
            "{d:#?}"
        );
        // The same name under another type is not listed.
        assert_eq!(
            run(&tagged_fn("mint", "impl PeerSlot {", "mint_once", "}")).len(),
            1
        );
    }

    #[test]
    fn items_row_without_item_column() {
        let row = "| Premise | Statement |\n| --- | --- |\n| `kf` | s |\n";
        let d = check_snippet(
            "tcb_boundary",
            ITEMS_CFG,
            &[
                ("T.d/kf.md", row),
                ("a/src/lib.rs", &tagged_fn("kf", "", "f", "")),
            ],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.contains("has no `Items` or `Function` column"),
            "{d:#?}"
        );
    }

    #[test]
    fn items_in_a_file_ledger_are_per_row() {
        let ledger = "| Row | File | Items |\n| --- | --- | --- |\n| `alloc` | x | `mint` |\n| `other` | x | `grab` |\n";
        let cfg = ITEMS_CFG.replace("T.d", "T.md");
        let run = |s: &str| {
            check_snippet(
                "tcb_boundary",
                &cfg,
                &[("T.md", ledger), ("a/src/lib.rs", s)],
            )
            .unwrap()
        };
        let d = run(&tagged_fn("alloc", "", "mint", ""));
        assert!(d.is_empty(), "{d:#?}");
        // Listed, but under another row.
        let d = run(&tagged_fn("alloc", "", "grab", ""));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("T.md does not list `grab`"), "{d:#?}");
    }

    const UNIQUE_CFG: &str = "tests = true\nrequire_tag = { patterns = [\"external_body\"], tag = \"Trust row `{row}`\", window = 3, ledger = \"T.d\", items = [\"Items\"], unique_in = \"File\" }";

    #[test]
    fn unique_in_refuses_an_item_two_rows_list() {
        let src = format!(
            "{}{}",
            tagged_fn("alloc", "", "mint", ""),
            tagged_fn("free", "", "drop_it", "")
        );
        let alloc =
            "| Row | File | Items |\n| --- | --- | --- |\n| `alloc` | `a/src/lib.rs` | `mint` |\n";
        let free = "| Row | File | Items |\n| --- | --- | --- |\n| `free` | `a/src/lib.rs` | `drop_it` |\n";
        let ok = check_snippet(
            "tcb_boundary",
            UNIQUE_CFG,
            &[
                ("T.d/alloc.md", alloc),
                ("T.d/free.md", free),
                ("a/src/lib.rs", &src),
            ],
        )
        .unwrap();
        assert!(ok.is_empty(), "{ok:#?}");
        // Planted negative control: row `free` lists `mint` too, for the same file.
        let both = "| Row | File | Items |\n| --- | --- | --- |\n| `free` | `a/src/lib.rs` | `drop_it`, `mint` |\n";
        let d = check_snippet(
            "tcb_boundary",
            UNIQUE_CFG,
            &[
                ("T.d/alloc.md", alloc),
                ("T.d/free.md", both),
                ("a/src/lib.rs", &src),
            ],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("`mint` tagged with row `alloc`, but T.d/free.md:3 also list(s) `mint`"),
            "{d:#?}"
        );
        // A row about another file may list a function of the same name.
        let elsewhere = "| Row | File | Items |\n| --- | --- | --- |\n| `free` | `b/src/lib.rs` | `drop_it`, `mint` |\n";
        let d = check_snippet(
            "tcb_boundary",
            UNIQUE_CFG,
            &[
                ("T.d/alloc.md", alloc),
                ("T.d/free.md", free),
                ("T.d/other.md", &elsewhere.replace("`free`", "`other`")),
                ("a/src/lib.rs", &src),
            ],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // Planted negative control: row `free` names another file of the instance, which has no `mint`.
        let far = both.replace("a/src/lib.rs", "a/src/free.rs");
        let files = |free_src: &str, alloc: &str| {
            check_snippet(
                "tcb_boundary",
                UNIQUE_CFG,
                &[
                    ("T.d/alloc.md", alloc),
                    ("T.d/free.md", &far),
                    ("a/src/lib.rs", &tagged_fn("alloc", "", "mint", "")),
                    ("a/src/free.rs", free_src),
                ],
            )
            .unwrap()
        };
        let drop_it = tagged_fn("free", "", "drop_it", "");
        let d = files(&drop_it, alloc);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("`mint` tagged with row `alloc`, but T.d/free.md:3 also list(s) `mint`"),
            "{d:#?}"
        );
        // That file has a `mint` of its own: each row lists its own file's.
        let own = format!("{drop_it}{}", tagged_fn("free", "", "mint", ""));
        assert!(files(&own, alloc).is_empty(), "{:#?}", files(&own, alloc));
        // Planted negative control: the cited row lists the item and names another file.
        let d = files(&own, &alloc.replace("a/src/lib.rs", "a/src/gone.rs"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("which lists `mint` but does not name a/src/lib.rs in its `File` column"),
            "{d:#?}"
        );
        // Without `unique_in`, two rows may list it.
        let plain = UNIQUE_CFG.replace(", unique_in = \"File\"", "");
        let d = check_snippet(
            "tcb_boundary",
            &plain,
            &[
                ("T.d/alloc.md", alloc),
                ("T.d/free.md", both),
                ("a/src/lib.rs", &src),
            ],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_type_specification_is_listed_by_the_type_it_specifies() {
        let src = "verus! {\n// Trust row `dev`\n#[verifier::external_type_specification]\n#[verifier::external_body]\npub struct ExDevice(Device);\n}\n";
        let row = "| Row | File | Items |\n| --- | --- | --- |\n| `dev` | `a/src/lib.rs` | the type specification of `Device` |\n";
        let d = check_snippet(
            "tcb_boundary",
            UNIQUE_CFG,
            &[("T.d/dev.md", row), ("a/src/lib.rs", src)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // Planted negative control: without the type specification attribute, `Device` does not list `ExDevice`.
        let plain = src.replace("#[verifier::external_type_specification]\n", "");
        let d = check_snippet(
            "tcb_boundary",
            UNIQUE_CFG,
            &[("T.d/dev.md", row), ("a/src/lib.rs", &plain)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("`ExDevice`"), "{d:#?}");
    }

    const FAKE_MANIFEST: (&str, &str) = ("a/Cargo.toml", "[package]\nname = \"a\"\n");

    /// `(lines, non-test lines)` that the count finds in `files`.
    fn counted(test_cfgs: &str, files: &[(&str, &str)]) -> (String, String) {
        let cfg = format!(
            "tests = true\nloc = {{ max_non_test = 0, max_total = 0, count = \"code\"{test_cfgs} }}"
        );
        let d = check_snippet("tcb_boundary", &cfg, &[&[FAKE_MANIFEST], files].concat()).unwrap();
        let n = |what: &str| {
            let of = d.iter().find(|x| x.message.contains(what));
            of.map_or_else(
                || "0".into(),
                |x| x.message.split(' ').nth(4).unwrap_or("?").to_string(),
            )
        };
        (n(" lines, tests included"), n(" non-test lines"))
    }

    const LISTED: &str = ", test_cfgs = [\"fake\", \"probe\"]";

    #[test]
    fn what_compiles_only_under_a_listed_cfg_counts_as_tests() {
        // Each piece, and how many of its lines count without the list and with it.
        let pieces = [
            ("#[cfg(fake)]\nfn f() {\n    g();\n}\n", 4, 0),
            ("#[cfg(any(test, fake))]\nuse a::b;\n", 2, 0),
            ("#[cfg(any(probe, fake))]\nstatic S: u8 = 1;\n", 2, 0),
            ("#[cfg(all(fake, unix))]\nfn f() {}\n", 2, 0),
            (
                "struct S {\n    a: u8,\n    #[cfg(probe)]\n    b: u8,\n}\n",
                5,
                3,
            ),
            (
                "fn f() -> S {\n    S {\n        a: 1,\n        #[cfg(probe)]\n        b: h(\n            2,\n        ),\n    }\n}\n",
                9,
                5,
            ),
            (
                "fn f(&self) {\n    #[cfg(probe)]\n    self.log.op(\n        1,\n    );\n    #[cfg(fake)]\n    let a = 1;\n    #[cfg(fake)]\n    x.y = 2;\n    g();\n}\n",
                11,
                3,
            ),
            (
                "fn f(x: u8) {\n    match x {\n        #[cfg(fake)]\n        1 => {\n            g();\n        }\n        _ => {}\n    }\n}\n",
                9,
                5,
            ),
            (
                "impl T {\n    #[cfg(fake)]\n    fn f() {}\n    fn g() {}\n}\n",
                5,
                3,
            ),
        ];
        for (src, all, left) in pieces {
            let files = [("a/src/lib.rs", src)];
            let said = |c| counted(c, &files);
            assert_eq!(said(LISTED), (all.to_string(), left.to_string()), "{src}");
        }
    }

    /// Planted negative controls: what a build without the cfg compiles, or a cfg that is not listed, counts.
    #[test]
    fn what_a_shipped_build_can_compile_still_counts() {
        for gate in [
            "#[cfg(not(fake))]",
            "#[cfg(other)]",
            "#[cfg(any(fake, other))]",
            "#[cfg(any(fake, not(fake)))]",
            "#[cfg(any(fake, feature = \"x\"))]",
            "#[cfg(all(not(fake), other))]",
            "#[cfg(fake = \"1\")]",
            "#[cfg_attr(fake, inline)]",
            "#[allow(fake)]",
        ] {
            let src = format!("{gate}\nfn f() {{}}\n");
            let said = counted(LISTED, &[("a/src/lib.rs", &src)]);
            assert_eq!(said, ("2".into(), "2".into()), "{gate}");
        }
        let src = "#[cfg(fake)]\nfn f() {}\n";
        let said = counted("", &[("a/src/lib.rs", src)]);
        assert_eq!(said, ("2".into(), "2".into()), "no list");
    }

    #[test]
    fn a_file_that_only_a_listed_cfg_declares_counts_as_tests() {
        let files = |lib: &'static str| {
            [
                ("a/src/lib.rs", lib),
                ("a/src/fake.rs", "fn f() {}\nmod below;\n"),
                ("a/src/fake/below.rs", "fn g() {}\n"),
            ]
        };
        let said = |lib| counted(LISTED, &files(lib));
        assert_eq!(said("#[cfg(fake)]\nmod fake;\n"), ("5".into(), "0".into()));
        // Planted negative controls: declared for every build, for the builds without the cfg, and twice.
        assert_eq!(said("mod fake;\n"), ("4".into(), "4".into()));
        assert_eq!(
            said("#[cfg(not(fake))]\nmod fake;\n"),
            ("5".into(), "5".into())
        );
        let twice = "#[cfg(fake)]\nmod fake;\n#[path = \"fake.rs\"]\nmod served;\n";
        // Of `served` the compiler looks for `below` beside lib.rs, so fake/below.rs is still the fake's alone.
        assert_eq!(said(twice), ("7".into(), "4".into()));
        let below = |at| {
            let files = [
                ("a/src/lib.rs", twice),
                ("a/src/fake.rs", "#[path = \"fake/x.rs\"]\nmod x;\n"),
                ("a/src/fake/x.rs", "mod y;\n"),
                (at, "fn g() {}\n"),
            ];
            counted(LISTED, &files)
        };
        // What the second declaration reaches in its turn, file by file.
        assert_eq!(below("a/src/fake/y.rs"), ("8".into(), "6".into()));
        assert_eq!(below("a/src/fake/z.rs"), ("8".into(), "5".into()));
    }
}
