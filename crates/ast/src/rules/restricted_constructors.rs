//! `restricted_constructors`: only allowlisted files may call a capability constructor (a mint
//! that creates a token from nothing).
//!
//! A typed constructor (`type` + `function`) matches `Type::function` in every spelling that
//! names the type: `Type::f`, `Type::<A>::f`, `<Type>::f`, `<Type as Trait>::f`, `path::Type::f`.
//! A rename of the type (`use ..::Type as X;`, `type X = ..Type..;`) outside its `home` would
//! hide calls, so it is itself a finding. A bare constructor (`function` only) matches any path
//! or method call ending in that name. Definitions (`fn f`) are not calls. Callers come from
//! `allow` and/or from a markdown ledger row (`ledger`), so the allowlist has one home. The
//! ledger is a file or a directory of row files (see [`crate::ledger`]); rows come from every
//! table with both columns.
//!
//! ```toml
//! [ast.rules.mint-callsite]
//! kind = "restricted_constructors"
//! ledger = { file = "TRUSTED.md", key_column = "Function", sites_column = "Authorized call sites" }
//! constructors = [
//!   { name = "Slot::mint_once", function = "mint_once" },
//!   { name = "HostSlot::mint", type = "HostSlot", function = "mint", home = ["lib/memory/**"] },
//! ]
//! ```

use crate::diag::Diagnostic;
use crate::ledger::{Ledger, backticked};
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Result, bail};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "restricted_constructors";
/// One-line summary.
pub const SUMMARY: &str =
    "capability constructors called only from allowlisted files; no renames that hide them";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("constructors[].name", NameKind::Fn),
    NameParam::new("constructors[].type", NameKind::Type),
    NameParam::new("constructors[].function", NameKind::Fn),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Ctor {
    name: String,
    #[serde(rename = "type")]
    ty: Option<String>,
    function: String,
    #[serde(default)]
    home: Vec<String>,
    #[serde(default)]
    allow: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct LedgerCfg {
    file: String,
    key_column: String,
    sites_column: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    constructors: Vec<Ctor>,
    ledger: Option<LedgerCfg>,
}

struct Rule {
    p: Params,
    homes: Vec<GlobSet>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.constructors.is_empty() {
        bail!("rule `{ID}`: `constructors` is empty");
    }
    let homes = p
        .constructors
        .iter()
        .map(|c| globset(&c.home))
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, homes }))
}

/// Callers per constructor name from the ledger, plus findings about the ledger itself.
fn ledger_sites(
    cfg: &LedgerCfg,
    ledger: &Ledger,
    names: &[&str],
) -> (BTreeMap<String, BTreeSet<String>>, Vec<Diagnostic>) {
    let mut sites: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut errs = Vec::new();
    let cols = [cfg.key_column.as_str(), cfg.sites_column.as_str()];
    if !ledger.has_table_with(&cols) {
        errs.push(Diagnostic::workspace(format!(
            "{} has no table with columns {}, {}",
            cfg.file, cfg.key_column, cfg.sites_column
        )));
        return (sites, errs);
    }
    for r in ledger.rows_with(&cols) {
        let Some(key) = backticked(r.cell(&cfg.key_column)).into_iter().next() else {
            continue;
        };
        let cell = r.cell(&cfg.sites_column);
        let files = backticked(cell);
        if files.is_empty() && cell != "none" {
            errs.push(Diagnostic::workspace(format!(
                "{}: `{key}` lists no call sites (backticked files, or `none`)",
                r.at()
            )));
        }
        sites.entry(key).or_default().extend(files);
    }
    for n in names {
        if !sites.contains_key(*n) {
            errs.push(
                Diagnostic::workspace(format!(
                    "{} has no row for constructor `{n}` in its {} column",
                    cfg.file, cfg.key_column
                ))
                .help("every restricted constructor is inventoried with its authorized call sites"),
            );
        }
    }
    (sites, errs)
}

/// The type a `Type::f` path names, walking back from the `::` before `f` at token `i`.
fn type_before(toks: &[Tok], i: usize) -> Option<String> {
    if i < 3 || !(toks[i - 1].is_punct(":") && toks[i - 2].is_punct(":")) {
        return None;
    }
    // Walk back over the path before the `::`: generic arguments (`<..>`, any tokens inside),
    // `::` separators and the identifiers they join. An identifier at depth 0 counts only when a
    // `::` follows it, so `return <T as Tr>::f` starts at the `<`.
    let mut start = i - 2; // index of the first `:` of the `::`
    let mut depth = 0u32;
    while start > 0 {
        let t = &toks[start - 1];
        let right = &toks[start];
        let ok = if depth > 0 {
            match t.kind {
                TokKind::Ident => true,
                TokKind::Punct { .. } => {
                    if t.text == ">" {
                        depth += 1;
                    } else if t.text == "<" {
                        depth -= 1;
                    }
                    matches!(t.text.as_str(), ":" | "," | "&" | "'" | "<" | ">")
                }
                _ => false,
            }
        } else {
            match t.kind {
                TokKind::Ident => right.is_punct(":"),
                TokKind::Punct { .. } if t.text == ":" => true,
                TokKind::Punct { .. } if t.text == ">" => {
                    depth += 1;
                    true
                }
                _ => false,
            }
        };
        if !ok {
            break;
        }
        start -= 1;
    }
    let path = &toks[start..i - 2];
    if path.first().is_some_and(|t| t.is_punct("<")) {
        // `<Type as Trait>::f` or `<Type>::f`: the qself type's last identifier at depth 1.
        let mut d = 0i32;
        let mut last = None;
        for t in path {
            if t.is_punct("<") {
                d += 1;
            } else if t.is_punct(">") {
                d -= 1;
                if d == 0 {
                    break;
                }
            } else if d == 1 && t.is_ident("as") {
                break;
            } else if d == 1 && t.kind == TokKind::Ident {
                last = Some(t.text.to_string());
            }
        }
        return last;
    }
    let mut d = 0i32;
    let mut last = None;
    for t in path {
        if t.is_punct("<") {
            d += 1;
        } else if t.is_punct(">") {
            d -= 1;
        } else if d == 0 && t.kind == TokKind::Ident {
            last = Some(t.text.to_string());
        }
    }
    last
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        if self.p.ledger.is_some() {
            Scope::Workspace
        } else {
            Scope::File
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let names: Vec<&str> = self
            .p
            .constructors
            .iter()
            .map(|c| c.name.as_str())
            .collect();
        let sites = self
            .p
            .ledger
            .as_ref()
            .and_then(|l| ctx.ledger(&l.file).map(|t| ledger_sites(l, &t, &names).0))
            .unwrap_or_default();
        let source = self.p.ledger.as_ref().map_or_else(
            || "the rule's `allow` list".to_string(),
            |l| format!("{} ({})", l.file, l.sites_column),
        );
        for (c, home) in self.p.constructors.iter().zip(&self.homes) {
            let allowed = c.allow.iter().any(|a| a == &f.path)
                || sites.get(&c.name).is_some_and(|s| s.contains(&f.path));
            if !allowed {
                for (i, t) in f.tokens.iter().enumerate() {
                    if !t.is_ident(&c.function) || (i > 0 && f.tokens[i - 1].is_ident("fn")) {
                        continue;
                    }
                    let hit = c
                        .ty
                        .as_ref()
                        .is_none_or(|ty| type_before(&f.tokens, i).as_deref() == Some(ty.as_str()));
                    if hit {
                        out.push(
                            Diagnostic::at(&f.path, t.line, t.col, format!("`{}` called outside its authorized call sites", c.name))
                                .help(format!("a new call site is a trust change: add this file to {source}, reviewed as one")),
                        );
                    }
                }
            }
            if home.is_match(&f.path) {
                continue;
            }
            let hidden = c.ty.as_deref().unwrap_or(&c.function);
            for r in f.use_renames.iter().filter(|r| r.name == hidden) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        r.line,
                        r.col,
                        format!(
                            "`{hidden}` renamed to `{}`; a rename hides `{}` calls from this rule",
                            r.rename, c.name
                        ),
                    )
                    .help(format!("use `{hidden}` by its own name")),
                );
            }
            if c.ty.is_some() {
                for a in f
                    .type_aliases
                    .iter()
                    .filter(|a| a.target_idents.iter().any(|x| x == hidden))
                {
                    out.push(
                        Diagnostic::at(&f.path, a.line, a.col, format!("`type {}` aliases `{hidden}`; an alias hides `{}` calls from this rule", a.name, c.name))
                            .help(format!("use `{hidden}` by its own name")),
                    );
                }
            }
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let Some(l) = &self.p.ledger else { return };
        let names: Vec<&str> = self
            .p
            .constructors
            .iter()
            .map(|c| c.name.as_str())
            .collect();
        match ctx.ledger(&l.file) {
            Some(t) => out.extend(ledger_sites(l, &t, &names).1),
            None => out.push(Diagnostic::workspace(format!("{} does not exist", l.file))),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = r#"
        ledger = { file = "T.md", key_column = "Function", sites_column = "Authorized call sites" }
        constructors = [
          { name = "RankSlot::mint_once", function = "mint_once" },
          { name = "HostSlot::mint", type = "HostSlot", function = "mint", home = ["mem/**"] },
        ]
    "#;
    const LEDGER: &str = "| Row | Function | Authorized call sites |\n| --- | --- | --- |\n\
        | `a` | `RankSlot::mint_once` | `eng/src/boot.rs` |\n| `b` | `HostSlot::mint` | `dev/src/host.rs` |\n";

    fn run(files: &[(&str, &str)]) -> Vec<String> {
        let mut all = vec![("T.md", LEDGER)];
        all.extend_from_slice(files);
        check_snippet("restricted_constructors", CFG, &all)
            .unwrap()
            .iter()
            .map(|d| {
                format!(
                    "{}:{} {}",
                    d.file.as_deref().unwrap_or("-"),
                    d.line,
                    d.message
                )
            })
            .collect()
    }

    #[test]
    fn authorized_sites_and_definitions_pass() {
        let d = run(&[
            ("eng/src/boot.rs", "fn b() { RankSlot::mint_once(); }"),
            ("dev/src/host.rs", "fn h() { HostSlot::mint(); }"),
            (
                "mem/src/lib.rs",
                "impl HostSlot { fn mint() {} } fn mint_once() {}",
            ),
        ]);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn every_spelling_outside_sites() {
        let src = "fn x() {\n RankSlot::mint_once();\n s.mint_once();\n HostSlot::mint();\n HostSlot::<A>::mint();\n\
                   <HostSlot>::mint();\n <HostSlot as Tr>::mint();\n a::HostSlot::mint();\n Other::mint();\n }";
        let d = run(&[("eng/src/other.rs", src)]);
        assert_eq!(d.len(), 7, "{d:#?}");
        assert!(!d.iter().any(|l| l.contains(":9 ")), "{d:#?}");
    }

    #[test]
    fn wrong_mint_at_an_authorized_file() {
        let d = run(&[("dev/src/host.rs", "fn h() { RankSlot::mint_once(); }")]);
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    #[test]
    fn renames_outside_home() {
        let d = run(&[
            (
                "eng/src/a.rs",
                "use mem::{HostSlot as H};\ntype K = Box<HostSlot>;\n",
            ),
            ("mem/src/b.rs", "use crate::HostSlot as H;\n"),
        ]);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(d.iter().all(|l| l.starts_with("eng/")), "{d:#?}");
    }

    #[test]
    fn tests_and_comments_exempt() {
        let d = run(&[
            ("eng/src/tests.rs", "fn t() { HostSlot::mint(); }"),
            (
                "eng/src/lib.rs",
                "// HostSlot::mint()\nconst S: &str = \"HostSlot::mint\";\n#[cfg(test)]\nmod tests { fn t() { HostSlot::mint(); } }\n",
            ),
        ]);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn ledger_rows_required() {
        let d = check_snippet(
            "restricted_constructors",
            CFG,
            &[(
                "T.md",
                "| Function | Authorized call sites |\n|---|---|\n| `HostSlot::mint` | |\n",
            )],
        )
        .unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert!(
            m.iter().any(|x| x.contains("lists no call sites")),
            "{m:#?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("no row for constructor `RankSlot::mint_once`")),
            "{m:#?}"
        );
    }

    #[test]
    fn directory_ledger_rows_from_every_file() {
        let cfg = CFG.replace("file = \"T.md\"", "file = \"T.d\"");
        let a = "| Row | Function | Authorized call sites |\n| --- | --- | --- |\n| `a` | `RankSlot::mint_once` | `eng/src/boot.rs` |\n";
        let b = "| Row | Function | Authorized call sites |\n| --- | --- | --- |\n| `b` | `HostSlot::mint` | `dev/src/host.rs` |\n";
        let boot = ("eng/src/boot.rs", "fn b() { RankSlot::mint_once(); }");
        let host = ("dev/src/host.rs", "fn h() { HostSlot::mint(); }");
        let d = check_snippet(
            "restricted_constructors",
            &cfg,
            &[("T.d/a.md", a), ("T.d/b.md", b), boot, host],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // Negative control: without b's file, its constructor has no row and its caller is refused.
        let d = check_snippet(
            "restricted_constructors",
            &cfg,
            &[("T.d/a.md", a), boot, host],
        )
        .unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert!(
            m.iter()
                .any(|x| x.contains("no row for constructor `HostSlot::mint`")),
            "{m:#?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("`HostSlot::mint` called outside")),
            "{m:#?}"
        );
    }
}
