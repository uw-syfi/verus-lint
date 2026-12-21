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
//! `once_in_main = true` makes a constructor a once-per-process mint: each authorized file calls
//! it exactly once, as a call (not a function value), directly in the body of its `fn main`. A
//! call inside a nested block (a loop, `if`, `match` arm or inner `fn`) or a closure, a second
//! call, a file with no `fn main`, and an authorized file with no call are findings.
//!
//! ```toml
//! [ast.rules.mint-callsite]
//! kind = "restricted_constructors"
//! ledger = { file = "TRUSTED.md", key_column = "Function", sites_column = "Authorized call sites" }
//! constructors = [
//!   { name = "Slot::mint_once", function = "mint_once" },
//!   { name = "HostSlot::mint", type = "HostSlot", function = "mint", home = ["lib/memory/**"] },
//!   { name = "Admitted::new", type = "Admitted", function = "new", once_in_main = true },
//! ]
//! ```

use crate::diag::Diagnostic;
use crate::ledger::{Ledger, backticked};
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
    #[serde(default)]
    once_in_main: bool,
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
                last = Some(t.text.clone());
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
            last = Some(t.text.clone());
        }
    }
    last
}

/// The tokens of `f` that call or name constructor `c`.
fn hits(f: &ParsedFile, c: &Ctor) -> Vec<usize> {
    f.tokens
        .iter()
        .enumerate()
        .filter(|&(i, t)| {
            t.is_ident(&c.function)
                && !(i > 0 && f.tokens[i - 1].is_ident("fn"))
                && c.ty
                    .as_ref()
                    .is_none_or(|ty| type_before(&f.tokens, i).as_deref() == Some(ty.as_str()))
        })
        .map(|(i, _)| i)
        .collect()
}

/// The token range `(open, close)` of the body braces of the file's `fn main`, if any.
fn main_body(toks: &[Tok]) -> Option<(usize, usize)> {
    let at = (1..toks.len()).find(|&i| toks[i].is_ident("main") && toks[i - 1].is_ident("fn"))?;
    let open = (at..toks.len()).find(|&i| toks[i].kind == TokKind::Open && toks[i].text == "{")?;
    let mut depth = 0usize;
    for (j, t) in toks.iter().enumerate().skip(open) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return Some((open, j));
                }
            }
            _ => {}
        }
    }
    None
}

/// Why the call at token `i` is not directly in the body `(open, close)` of `fn main`, if it is
/// not: it is outside that body, inside a nested `{..}` block, or in a statement that starts a
/// closure, a loop or an async block.
fn not_direct(toks: &[Tok], (open, close): (usize, usize), i: usize) -> Option<&'static str> {
    if i <= open || i >= close {
        return Some("outside the body of `fn main`");
    }
    // The delimiters open between the body brace and the call; the call's statement starts after
    // the last `;` or block-closing `}` at the body's own level.
    let mut stack: Vec<&str> = Vec::new();
    let mut start = open + 1;
    for (j, t) in toks.iter().enumerate().take(i).skip(open + 1) {
        match t.kind {
            TokKind::Open => stack.push(t.text.as_str()),
            TokKind::Close => {
                stack.pop();
                if stack.is_empty() && t.text == "}" {
                    start = j + 1;
                }
            }
            _ if stack.is_empty() && t.is_punct(";") => start = j + 1,
            _ => {}
        }
    }
    if stack.contains(&"{") {
        return Some(
            "inside a nested block (a loop, `if`, `match` arm, closure body or inner `fn`)",
        );
    }
    let stmt = &toks[start..i];
    if stmt.iter().any(|t| t.is_punct("|")) {
        return Some("inside a closure");
    }
    if stmt.iter().any(|t| {
        ["loop", "while", "for", "async"]
            .iter()
            .any(|k| t.is_ident(k))
    }) {
        return Some("inside a loop or an async block");
    }
    None
}

/// The once-per-process findings of an authorized file of constructor `c` (`once_in_main`).
fn once_in_main(f: &ParsedFile, c: &Ctor, out: &mut Vec<Diagnostic>) {
    let hs = hits(f, c);
    let help = "a once-per-process mint is called exactly once, directly in the body of `fn main`";
    let Some(&first) = hs.first() else {
        out.push(
            Diagnostic::at(
                &f.path,
                1,
                1,
                format!("authorized call site of `{}` never calls it", c.name),
            )
            .help(help),
        );
        return;
    };
    for &i in &hs[1..] {
        let t = &f.tokens[i];
        out.push(
            Diagnostic::at(
                &f.path,
                t.line,
                t.col,
                format!(
                    "`{}` called {} times in this file; it is called once",
                    c.name,
                    hs.len()
                ),
            )
            .help(help),
        );
    }
    let t = &f.tokens[first];
    if !f
        .tokens
        .get(first + 1)
        .is_some_and(|n| n.kind == TokKind::Open && n.text == "(")
    {
        out.push(
            Diagnostic::at(
                &f.path,
                t.line,
                t.col,
                format!(
                    "`{}` named without a call: a function value can be called many times",
                    c.name
                ),
            )
            .help(help),
        );
        return;
    }
    let why = main_body(&f.tokens).map_or(Some("in a file with no `fn main`"), |body| {
        not_direct(&f.tokens, body, first)
    });
    if let Some(why) = why {
        out.push(
            Diagnostic::at(&f.path, t.line, t.col, format!("`{}` called {why}", c.name)).help(help),
        );
    }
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
                for i in hits(f, c) {
                    let t = &f.tokens[i];
                    out.push(
                        Diagnostic::at(&f.path, t.line, t.col, format!("`{}` called outside its authorized call sites", c.name))
                            .help(format!("a new call site is a trust change: add this file to {source}, reviewed as one")),
                    );
                }
            } else if c.once_in_main {
                once_in_main(f, c, out);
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

    /// A config with one once-per-process mint, authorized at `bin/main.rs` and `bin/other.rs`.
    fn run_once(files: &[(&str, &str)]) -> Vec<String> {
        let cfg = r#"
            ledger = { file = "T.md", key_column = "Function", sites_column = "Authorized call sites" }
            constructors = [
              { name = "Admitted::new", type = "Admitted", function = "new", home = ["lib/**"], once_in_main = true },
            ]
        "#;
        let ledger = "| Function | Authorized call sites |\n| --- | --- |\n\
            | `Admitted::new` | `bin/main.rs`, `bin/other.rs` |\n";
        let mut all = vec![("T.md", ledger)];
        all.extend_from_slice(files);
        check_snippet("restricted_constructors", cfg, &all)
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

    const OTHER_OK: (&str, &str) = ("bin/other.rs", "fn main() { let a = Admitted::new(); }");

    #[test]
    fn once_in_main_accepts_one_direct_call() {
        let main = "fn main() -> Result<(), String> {\n    let args = parse();\n    let mut a = Admitted::new();\n    \
                    run(&args, &mut a)?;\n    if args.x { go(&mut a); }\n    Ok(())\n}\nfn go(a: &mut Admitted) {}\n";
        let d = run_once(&[("bin/main.rs", main), OTHER_OK]);
        assert!(d.is_empty(), "{d:#?}");
        // An argument position is direct too: evaluated once.
        let d = run_once(&[
            ("bin/main.rs", "fn main() { serve(&mut Admitted::new()); }"),
            OTHER_OK,
        ]);
        assert!(d.is_empty(), "{d:#?}");
    }

    /// Negative control: a second call in an authorized file.
    #[test]
    fn once_in_main_refuses_a_second_call() {
        let main = "fn main() {\n    let a = Admitted::new();\n    let b = Admitted::new();\n}\n";
        let d = run_once(&[("bin/main.rs", main), OTHER_OK]);
        assert_eq!(
            d,
            ["bin/main.rs:3 `Admitted::new` called 2 times in this file; it is called once"],
            "{d:#?}"
        );
        // A second call in another function of the file counts too.
        let main =
            "fn main() { let a = Admitted::new(); }\nfn again() { let b = Admitted::new(); }\n";
        let d = run_once(&[("bin/main.rs", main), OTHER_OK]);
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    /// Negative control: a call inside a loop, each loop form.
    #[test]
    fn once_in_main_refuses_a_call_in_a_loop() {
        for body in [
            "loop { let a = Admitted::new(); }",
            "for _ in 0..2 { let a = Admitted::new(); }",
            "while go() { let a = Admitted::new(); }",
            "let v: Vec<_> = (0..2).map(|_| Admitted::new()).collect();",
            "let f = || Admitted::new();",
            "let f = move || { Admitted::new() };",
        ] {
            let main = format!("fn main() {{\n    {body}\n}}\n");
            let d = run_once(&[("bin/main.rs", &main), OTHER_OK]);
            assert_eq!(d.len(), 1, "{body}: {d:#?}");
            assert!(
                d[0].starts_with("bin/main.rs:2 `Admitted::new` called inside"),
                "{body}: {d:#?}"
            );
        }
    }

    #[test]
    fn once_in_main_refuses_other_placements() {
        let cases = [
            (
                "fn main() { if x { let a = Admitted::new(); } }",
                "inside a nested block",
            ),
            (
                "fn main() { helper(); }\nfn helper() { let a = Admitted::new(); }",
                "outside the body of `fn main`",
            ),
            (
                "fn main() { fn inner() { let a = Admitted::new(); } }",
                "inside a nested block",
            ),
            (
                "fn start() { let a = Admitted::new(); }",
                "in a file with no `fn main`",
            ),
            (
                "fn main() { let v: Vec<_> = std::iter::repeat_with(Admitted::new).take(2).collect(); }",
                "named without a call",
            ),
            ("fn main() { }", "never calls it"),
        ];
        for (src, why) in cases {
            let d = run_once(&[("bin/main.rs", src), OTHER_OK]);
            assert_eq!(d.len(), 1, "{src}: {d:#?}");
            assert!(d[0].contains(why), "{src}: {d:#?}");
        }
    }

    #[test]
    fn once_in_main_keeps_the_site_rule() {
        // An unauthorized file is refused as before, whatever its placement.
        let d = run_once(&[
            ("bin/main.rs", "fn main() { let a = Admitted::new(); }"),
            OTHER_OK,
            ("bin/third.rs", "fn main() { let a = Admitted::new(); }"),
        ]);
        assert_eq!(
            d,
            ["bin/third.rs:1 `Admitted::new` called outside its authorized call sites"],
            "{d:#?}"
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
