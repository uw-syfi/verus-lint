//! `declared_premises`: a claim declares the trust rows its crate rests on.
//!
//! Every declared premise is a row of the ledger, and every premise the crate's code or manifest
//! shows it uses is declared.
//!
//! Each included file (a crate's claim module) must declare `pub const <name>: &[&str] = &[..]`
//! with at least one entry. Each entry must be a row of the ledger: a name captured (group 1) by
//! one of `row_patterns` on a line of one of the `ledger` files (a path is a file, or a
//! directory whose `.md` files at any depth are read). Each `require` entry names a premise the
//! file must declare when any of its conditions holds for the file's crate:
//!
//! * `source`: a token pattern (as `tcb_boundary`'s `forbid`: `RankSlot::mint_once`) appears in
//!   a file under the crate's `src/` (comments and strings never match);
//! * `dependency`: the crate's manifest names one of these crates under `[dependencies]`,
//!   `[dev-dependencies]`, `[build-dependencies]` or a `[target.*]` table;
//! * `named_in`: a ledger file names the crate: `pattern` (default `{crate}`, the crate's
//!   directory) appears in `file` (a file or directory), restricted to the `## ` sections that
//!   contain `section` and to the lines matching the regex `line`, when set.
//!
//! Ledger lines are read with table rows that span several lines joined (see
//! [`crate::ledger::logical_lines`]), so `row_patterns` and `line` see a whole row.
//!
//! ```toml
//! [ast.rules.claim-premises]
//! kind = "declared_premises"
//! include = ["engines/**/src/claim.rs"]
//! ledger = ["tcb/TRUSTED.md", "tcb/TRUSTED.d"]
//! row_patterns = ['\*\*([A-Za-z0-9_-]+)\*\*:', '^\|\s*`([A-Za-z0-9_-]+)`\s*\|']
//!
//! [[ast.rules.claim-premises.require]]
//! premise = "open-once"
//! why = "calls `RankSlot::mint_once`"
//! source = ["RankSlot::mint_once"]
//!
//! [[ast.rules.claim-premises.require]]
//! premise = "net-adapter"
//! why = "depends on the HTTP adapter"
//! dependency = ["tcb-http"]
//! ```

use crate::diag::Diagnostic;
use crate::ledger::logical_lines;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, TokKind};
use crate::pattern::Pattern;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{CrateInfo, WorkspaceCtx};
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "declared_premises";
/// One-line summary.
pub const SUMMARY: &str = "a claim declares its premises; each is a ledger row; each premise its code or manifest uses is declared";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("name", NameKind::Const)];

fn default_name() -> String {
    "PREMISES".into()
}

fn default_pattern() -> String {
    "{crate}".into()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct NamedIn {
    file: String,
    section: Option<String>,
    line: Option<String>,
    #[serde(default = "default_pattern")]
    pattern: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Require {
    premise: String,
    why: Option<String>,
    #[serde(default)]
    source: Vec<String>,
    #[serde(default)]
    dependency: Vec<String>,
    #[serde(default)]
    named_in: Vec<NamedIn>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_name")]
    name: String,
    ledger: Vec<String>,
    row_patterns: Vec<String>,
    #[serde(default)]
    require: Vec<Require>,
}

struct Req {
    p: Require,
    source: Vec<Pattern>,
    lines: Vec<Option<regex::Regex>>,
}

struct Rule {
    p: Params,
    rows: Vec<regex::Regex>,
    require: Vec<Req>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, a bad regular expression, an empty token pattern, or a
/// `require` entry with no condition.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let mut p: Params = params(ID, t)?;
    if p.ledger.is_empty() || p.row_patterns.is_empty() {
        bail!("rule `{ID}`: `ledger` and `row_patterns` must not be empty");
    }
    let rows = p
        .row_patterns
        .iter()
        .map(|r| regex::Regex::new(r))
        .collect::<Result<_, _>>()?;
    let require = std::mem::take(&mut p.require)
        .into_iter()
        .map(|r| {
            if r.source.is_empty() && r.dependency.is_empty() && r.named_in.is_empty() {
                bail!(
                    "rule `{ID}`: require `{}` has no condition (`source`, `dependency` or `named_in`)",
                    r.premise
                );
            }
            let source = r
                .source
                .iter()
                .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty source pattern")))
                .collect::<Result<_>>()?;
            let lines = r
                .named_in
                .iter()
                .map(|n| n.line.as_deref().map(regex::Regex::new).transpose())
                .collect::<Result<_, _>>()?;
            Ok(Req {
                p: r,
                source,
                lines,
            })
        })
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, rows, require }))
}

/// The string entries of `pub const <name>: &[&str] = &[..]`, or `None` without one.
fn declared(f: &ParsedFile, name: &str) -> Option<Vec<String>> {
    let t = &f.tokens;
    let i = (2..t.len()).find(|&i| {
        t[i].kind == TokKind::Ident
            && t[i].text == name
            && t[i - 1].is_ident("const")
            && t[i - 2].is_ident("pub")
    })?;
    let eq = (i + 1..t.len()).find(|&k| t[k].is_punct("=") || t[k].is_punct(";"))?;
    let ty: String = t[i + 1..eq].iter().map(|x| x.text.as_str()).collect();
    if ty != ":&[&str]" || !t[eq].is_punct("=") {
        return None;
    }
    let open = eq + 2;
    if !(t.get(eq + 1)?.is_punct("&") && t.get(open)?.is_punct("[")) {
        return None;
    }
    let mut out = Vec::new();
    for x in &t[open + 1..] {
        if x.is_punct("]") {
            return Some(out);
        }
        if let Some(v) = x.str_value() {
            out.push(v.to_string());
        }
    }
    None
}

/// The text of `## ` sections of `text` that contain `needle`, joined.
fn sections(text: &str, needle: &str) -> String {
    let mut out = String::new();
    let mut cur = String::new();
    for line in text.split_inclusive('\n') {
        if line.starts_with("## ") {
            if cur.contains(needle) {
                out.push_str(&cur);
            }
            cur.clear();
        }
        cur.push_str(line);
    }
    if cur.contains(needle) {
        out.push_str(&cur);
    }
    out
}

/// Crate names a manifest depends on (normal, dev, build and target-specific).
fn dependencies(manifest: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(doc) = toml::from_str::<toml::Table>(manifest) else {
        return out;
    };
    let mut tables = vec![&doc];
    if let Some(toml::Value::Table(targets)) = doc.get("target") {
        tables.extend(targets.values().filter_map(toml::Value::as_table));
    }
    for t in tables {
        for key in ["dependencies", "dev-dependencies", "build-dependencies"] {
            if let Some(toml::Value::Table(d)) = t.get(key) {
                out.extend(d.keys().cloned());
            }
        }
    }
    out
}

impl Rule {
    fn rows(&self, ctx: &WorkspaceCtx<'_>) -> BTreeSet<String> {
        let mut rows = BTreeSet::new();
        for l in &self.p.ledger {
            let Some(ledger) = ctx.ledger(l) else {
                continue;
            };
            for f in &ledger.files {
                for (_, line) in logical_lines(&f.text) {
                    for re in &self.rows {
                        rows.extend(
                            re.captures_iter(&line)
                                .filter_map(|c| c.get(1))
                                .map(|m| m.as_str().to_string()),
                        );
                    }
                }
            }
        }
        rows
    }

    /// Does any condition of `r` hold for crate `c`?
    fn required(r: &Req, c: &CrateInfo, ctx: &WorkspaceCtx<'_>) -> bool {
        let src = if c.dir.is_empty() {
            "src/".to_string()
        } else {
            format!("{}/src/", c.dir)
        };
        if !r.source.is_empty()
            && c.files
                .iter()
                .map(|&i| &ctx.ws.files[i])
                .filter(|f| f.path.starts_with(&src))
                .any(|f| {
                    r.source
                        .iter()
                        .any(|p| !p.find_in(f, ctx.ws.aliases(f)).is_empty())
                })
        {
            return true;
        }
        if !r.p.dependency.is_empty() {
            let manifest = if c.dir.is_empty() {
                "Cargo.toml".to_string()
            } else {
                format!("{}/Cargo.toml", c.dir)
            };
            let deps = ctx
                .read(&manifest)
                .map(|m| dependencies(&m))
                .unwrap_or_default();
            if r.p.dependency.iter().any(|d| deps.contains(d)) {
                return true;
            }
        }
        r.p.named_in.iter().zip(&r.lines).any(|(n, line)| {
            let needle = n.pattern.replace("{crate}", &c.dir);
            ctx.ledger(&n.file).is_some_and(|l| {
                l.files.iter().any(|f| {
                    let text = n
                        .section
                        .as_deref()
                        .map_or_else(|| f.text.to_string(), |s| sections(&f.text, s));
                    logical_lines(&text)
                        .into_iter()
                        .map(|(_, x)| x)
                        .filter(|x| line.as_ref().is_none_or(|re| re.is_match(x)))
                        .any(|x| x.contains(&needle))
                })
            })
        })
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let rows = self.rows(ctx);
        let name = &self.p.name;
        let ledgers = self.p.ledger.join(", ");
        for f in ctx.files() {
            let Some(names) = declared(f, name) else {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        0,
                        0,
                        format!("missing `pub const {name}: &[&str] = &[...]`"),
                    )
                    .help("declare the trust rows the claim rests on"),
                );
                continue;
            };
            if names.is_empty() {
                out.push(Diagnostic::at(&f.path, 0, 0, format!("`{name}` is empty")));
            }
            for n in names.iter().filter(|n| !rows.contains(*n)) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        0,
                        0,
                        format!("premise `{n}` is not a row in {ledgers}"),
                    )
                    .help("name an existing trust row, or add the row"),
                );
            }
            let Some(c) = ctx.crate_of(f) else { continue };
            for r in &self.require {
                if !names.contains(&r.p.premise) && Self::required(r, c, ctx) {
                    let why =
                        r.p.why
                            .as_deref()
                            .map(|w| format!(" ({w})"))
                            .unwrap_or_default();
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            0,
                            0,
                            format!("missing required premise `{}`{why}", r.p.premise),
                        )
                        .help("add the premise: the crate uses the trust seam it names"),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const INST: &str = r#"
include = ["engines/**/src/claim.rs"]
ledger = ["tcb/TRUSTED.md", "tcb/TRUSTED.d"]
row_patterns = ['\*\*([A-Za-z0-9_-]+)\*\*:', '^\|\s*`([A-Za-z0-9_-]+)`\s*\|', '^-\s+`([A-Za-z0-9_-]+)`\s*:']

[[require]]
premise = "live-device-io"
why = "named in the live-device-io rows"
named_in = [{ file = "tcb/TRUSTED.md", section = "Trust row `live-device-io`" }, { file = "tcb/TRUSTED.d/live-device-io.md" }]

[[require]]
premise = "open-once"
why = "calls `RankSlot::mint_once`"
source = ["RankSlot::mint_once"]

[[require]]
premise = "code-pin"
dependency = ["ffi-common"]
source = ["register_pinned"]

[[require]]
premise = "facade-open"
named_in = [{ file = "tcb/TRUSTED.d/facade-open.md", line = '^\| `facade-open` \|.*\| `cuda_ffi::open` \|', pattern = "`{crate}/" }]

[[require]]
premise = "net-adapter"
dependency = ["tcb-http"]
"#;

    const MINT: &str = "| Row | File | Function | Authorized call sites | Premise |\n| --- | --- | --- | --- | --- |\n";

    fn ws<'a>(claim: &'a str, extra: &[(&'a str, &'a str)]) -> Vec<(&'a str, &'a str)> {
        let mut v = vec![
            (
                "tcb/TRUSTED.md",
                "- `frame_ok`: ok\n## Live seam\nTrust row `live-device-io` covers engines/live.\n## Other\nengines/demo is fine\n",
            ),
            (
                "tcb/TRUSTED.d/http.md",
                "| Crate | Premise |\n| --- | --- |\n| `tcb/http` | **net-adapter**: ok |\n",
            ),
            (
                "tcb/TRUSTED.d/open-once.md",
                "| Row | File |\n| --- | --- |\n| `open-once` | `f` |\n",
            ),
            ("engines/demo/Cargo.toml", "[package]\nname = \"demo\"\n"),
            ("engines/demo/src/claim.rs", claim),
        ];
        v.extend_from_slice(extra);
        v
    }

    fn run(files: &[(&str, &str)]) -> Vec<String> {
        check_snippet("declared_premises", INST, files)
            .unwrap()
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    #[test]
    fn declared_rows_pass() {
        let m = run(&ws(
            "pub const PREMISES: &[&str] = &[\"net-adapter\", \"open-once\", \"frame_ok\"];\n",
            &[],
        ));
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn unknown_missing_and_empty() {
        let m = run(&ws(
            "pub const PREMISES: &[&str] = &[\"net-adapter\", \"nope\"];\n",
            &[],
        ));
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("premise `nope` is not a row"), "{m:?}");
        let m = run(&ws("const PREMISES: &[&str] = &[\"net-adapter\"];\n", &[]));
        assert!(m[0].contains("missing `pub const PREMISES"), "{m:?}");
        let m = run(&ws("pub const PREMISES: &[&str] = &[];\n", &[]));
        assert!(m[0].contains("is empty"), "{m:?}");
    }

    #[test]
    fn required_premises() {
        let claim = "pub const PREMISES: &[&str] = &[\"frame_ok\"];\n";
        // source: a call (not a comment) requires open-once
        let m = run(&ws(
            claim,
            &[(
                "engines/demo/src/a.rs",
                "// RankSlot::mint_once in a comment\nfn f() { }\n",
            )],
        ));
        assert!(m.is_empty(), "{m:?}");
        let m = run(&ws(
            claim,
            &[(
                "engines/demo/src/a.rs",
                "fn f() { RankSlot::mint_once(); }\n",
            )],
        ));
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("missing required premise `open-once` (calls `RankSlot::mint_once`)"),
            "{m:?}"
        );
        // dependency, in any dependency table
        let files = [(
            "engines/demo/Cargo.toml",
            "[package]\nname = \"demo\"\n[target.'cfg(unix)'.dependencies]\nffi-common.workspace = true\n",
        )];
        let mut w = ws(claim, &[]);
        w.retain(|(p, _)| *p != "engines/demo/Cargo.toml");
        w.extend_from_slice(&files);
        let m = run(&w);
        assert!(m.iter().any(|x| x.contains("`code-pin`")), "{m:?}");
        // named_in: section-restricted, and line-restricted with a pattern
        let live = [
            ("engines/live/Cargo.toml", "[package]\nname = \"live\"\n"),
            ("engines/live/src/claim.rs", claim),
        ];
        let m = run(&ws(claim, &live));
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("`live-device-io`"), "{m:?}");
        let cuda = format!(
            "{MINT}| `facade-open` | `x` | `cuda_ffi::open` | `engines/demo/src/serve.rs` | p |\n| `facade-open` | `x` | `hip_ffi::open` | none | p |\n"
        );
        let m = run(&ws(claim, &[("tcb/TRUSTED.d/facade-open.md", &cuda)]));
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("`facade-open`"), "{m:?}");
        let hip = format!(
            "{MINT}| `facade-open` | `x` | `cuda_ffi::open` | none | p |\n| `facade-open` | `x` | `hip_ffi::open` | `engines/demo/src/serve.rs` | p |\n"
        );
        let m = run(&ws(claim, &[("tcb/TRUSTED.d/facade-open.md", &hip)]));
        assert!(m.is_empty(), "{m:?}");
        // A row spanning lines is read whole: the `line` regex and the pattern match across its
        // continuation lines, and a row name or bold premise on a continuation line counts.
        let wrapped = format!(
            "{MINT}| `facade-open` | `x` | `cuda_ffi::open`\n  | `engines/demo/src/serve.rs` | First.\n  **wrapped-row**: second.\n  |\n"
        );
        let m = run(&ws(
            "pub const PREMISES: &[&str] = &[\"frame_ok\", \"wrapped-row\"];\n",
            &[("tcb/TRUSTED.d/facade-open.md", &wrapped)],
        ));
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("`facade-open`"), "{m:?}");
        assert!(
            check_snippet(
                "declared_premises",
                "ledger = [\"x\"]\nrow_patterns = [\"(a)\"]\n[[require]]\npremise = \"p\"",
                &[]
            )
            .is_err()
        );
    }
}
