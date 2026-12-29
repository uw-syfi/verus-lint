//! `crate_hygiene`: size caps and small structural rules for the crates an instance includes.
//!
//! ```toml
//! [ast.rules.size]
//! kind = "crate_hygiene"
//! tests = true                       # count test code toward the caps
//! max_crate_lines = 8000             # all lines of the crate's included files
//! max_crate_non_test_lines = 3500    # lines outside test code
//! max_file_lines = 1000
//! max_file_lines_verus = 1250          # instead of it, for a file with a `verus!` block (its formatter lays code out in more lines)
//!
//! [ast.rules.hygiene]
//! kind = "crate_hygiene"
//! include = ["lib/**", "spec/**"]
//! forbid_macros = ["println", "eprintln", "dbg"]
//! forbid_identifiers = { pattern = "(?i)foo|bar", strings = true }   # identifiers and string contents
//! # also a call, in a judged file, of a function whose body tests a forbidden name (see below):
//! forbid_identifiers = { pattern = "Foo|Bar", alias_sources = ["shared/**"] }
//! forbid_crate_names = "(?i)(^|[-_])tmp([-_]|$)"
//! forbid_item_names = { pattern = "(?i)(^|_)legacy(_|$)" }   # file, module, type and trait names
//! const_true_predicates = ["wf"]     # an exec `fn wf(..) -> bool { true }` checks nothing
//! test_modules_gated = true          # `mod tests;` needs `#[cfg(test)]`
//! forbid_verus = true                # no `verus!` and no `proof fn` (a data-only layer)
//! max_rlimit = 10                    # no `#[verifier::rlimit(N)]` above N (or `infinity`)
//! verified_needs_verus = true         # a crate with `[package.metadata.verus] verify = true` verifies something
//! ```
//!
//! `forbid_identifiers.alias_sources`: a predicate (a spec or exec function returning `bool`) defined
//! in a file these globs match (any file of the workspace, judged or not) whose body tests a forbidden
//! name (`x is Foo`, a path `E::Foo` in a
//! match arm or `matches!`; the name starts with a capital letter, so it is a variant, not a module)
//! is an alias of that test, whatever its own name, and so is a predicate there whose body calls an
//! alias. Every call of an alias in a judged file is a finding, so a test the identifier check
//! refuses cannot return under a neutral name. A call counts only where it can reach the alias: in
//! the alias's crate (in a file with no function of that name), or in a file that imports it from
//! that crate (a `use` path or glob, or a call path naming the crate). `alias_allow = ["name", ..]` is
//! a baseline that only shrinks: a listed predicate is not an alias (nor does it make its callers
//! ones), and a listed name that is no longer an alias is itself a finding. Findings then depend on other files: the instance's
//! scope is the workspace.
//!
//! `forbid_item_names`: the names a file gives things, matched against `pattern`: the file's own name
//! (its stem, `old_bridge` for `src/old_bridge.rs`), every `mod` it declares, and every `struct`,
//! `enum`, `type` alias and `trait` it defines. Function names, fields, locals and uses are not
//! judged (`fn new` stays free). Write the pattern for the name's shape: a `snake_case` word is
//! `(^|_)word(_|$)`, a `CamelCase` word `Word([A-Z0-9]|$)`. `help` replaces the default advice.
//!
//! `verified_needs_verus`: a crate whose manifest sets `[package.metadata.verus] verify = true` must
//! hold something Verus sees, outside test code: a `verus!` block, or an item compiled only for
//! Verus (`#[cfg(verus_keep_ghost)]`, such as a facade's ghost re-exports). A crate with neither is
//! counted as verified while `cargo verus` checks nothing in it, so it is a finding, named by
//! crate. The planted-control guard `#[cfg(all(feature = "mutant", not(verus_keep_ghost)))]` names
//! the flag only negatively and does not count.

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnMode, ParsedFile, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{CrateInfo, WorkspaceCtx};
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "crate_hygiene";
/// One-line summary.
pub const SUMMARY: &str = "crate and file size caps, forbidden macros/identifiers/crate names, constant wf, gated test modules";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("forbid_identifiers.pattern", NameKind::Alternatives),
    NameParam::new("forbid_identifiers.help", NameKind::Prose),
    NameParam::new("forbid_item_names.help", NameKind::Prose),
    NameParam::new("const_true_predicates", NameKind::Fn),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct IdentCfg {
    pattern: String,
    #[serde(default = "yes")]
    strings: bool,
    help: Option<String>,
    #[serde(default)]
    alias_sources: Vec<String>,
    #[serde(default)]
    alias_allow: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct NamesCfg {
    pattern: String,
    help: Option<String>,
}

const fn yes() -> bool {
    true
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    max_crate_lines: Option<u64>,
    max_crate_non_test_lines: Option<u64>,
    max_file_lines: Option<u32>,
    /// The cap of a file that holds a `verus!` block; without it `max_file_lines` is every file's.
    max_file_lines_verus: Option<u32>,
    #[serde(default)]
    forbid_macros: Vec<String>,
    forbid_identifiers: Option<IdentCfg>,
    forbid_crate_names: Option<String>,
    forbid_item_names: Option<NamesCfg>,
    #[serde(default)]
    const_true_predicates: Vec<String>,
    #[serde(default)]
    test_modules_gated: bool,
    #[serde(default)]
    forbid_verus: bool,
    max_rlimit: Option<f64>,
    #[serde(default)]
    verified_needs_verus: bool,
}

/// An alias of a forbidden-name test: (defining file, its crate, line, why).
type Alias = (String, Option<usize>, u32, String);

struct Rule {
    p: Params,
    ident: Option<regex::Regex>,
    crate_name: Option<regex::Regex>,
    item_name: Option<regex::Regex>,
    alias_sources: Option<globset::GlobSet>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or a bad regular expression.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let ident = p
        .forbid_identifiers
        .as_ref()
        .map(|c| regex::Regex::new(&c.pattern))
        .transpose()?;
    let crate_name = p
        .forbid_crate_names
        .as_deref()
        .map(regex::Regex::new)
        .transpose()?;
    let item_name = p
        .forbid_item_names
        .as_ref()
        .map(|c| regex::Regex::new(&c.pattern))
        .transpose()?;
    let alias_sources = match &p.forbid_identifiers {
        Some(c) if !c.alias_sources.is_empty() => {
            Some(crate::workspace::globset(&c.alias_sources)?)
        }
        _ => None,
    };
    Ok(Box::new(Rule {
        p,
        ident,
        crate_name,
        item_name,
        alias_sources,
    }))
}

/// `f` holds something Verus sees, outside test code (test code too when `in_tests`): a `verus!`
/// block, or an attribute that names `verus_keep_ghost` other than as `not(verus_keep_ghost)` (an
/// item compiled only for Verus).
fn checks_something(f: &ParsedFile, in_tests: bool) -> bool {
    let judged = |line: u32| in_tests || !f.is_test_line(line);
    let ghost_only = |a: &str| {
        a.replace(' ', "")
            .replace("not(verus_keep_ghost)", "")
            .contains("verus_keep_ghost")
    };
    (in_tests || !f.is_test_file)
        && (f.macros.iter().any(|m| m.name == "verus" && judged(m.line))
            || f.attrs.iter().any(|a| {
                !f.is_test_line(a.line)
                    && (a.path == "cfg" || a.path == "cfg_attr")
                    && ghost_only(&a.args)
            }))
}

/// The contents of a string literal token (`"..."`, `r#".."#`, `b".."`); `None` for other literals.
fn string_body(lit: &str) -> Option<&str> {
    let s = lit.trim_start_matches(['b', 'c']);
    let s = s.strip_prefix('r').map_or(s, |r| r.trim_matches('#'));
    s.strip_prefix('"')?.strip_suffix('"')
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        let p = &self.p;
        if self.alias_sources.is_some() {
            Scope::Workspace
        } else if p.max_crate_lines.is_some()
            || p.max_crate_non_test_lines.is_some()
            || p.forbid_crate_names.is_some()
            || p.verified_needs_verus
        {
            Scope::Crate
        } else {
            Scope::File
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let cap = match self.p.max_file_lines_verus {
            Some(max) if f.macros.iter().any(|m| m.name == "verus") => Some(max),
            _ => self.p.max_file_lines,
        };
        if let Some(max) = cap
            && f.lines > max
        {
            out.push(
                Diagnostic::at(
                    &f.path,
                    0,
                    0,
                    format!("file has {} lines (cap {max})", f.lines),
                )
                .help("split the file by concern"),
            );
        }
        for m in f
            .macros
            .iter()
            .filter(|m| self.p.forbid_macros.contains(&m.name))
        {
            out.push(
                Diagnostic::at(
                    &f.path,
                    m.line,
                    m.col,
                    format!("`{}!` in library code", m.name),
                )
                .help(
                    "return the information to the caller, or log through the engine's own channel",
                ),
            );
        }
        self.identifiers(f, out);
        self.item_names(f, out);
        self.wf_const(f, out);
        self.test_gate(f, ctx, out);
        self.verus(f, out);
        self.rlimit(f, out);
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        self.crates(ctx, out);
        self.aliases(ctx, out);
    }
}

impl Rule {
    /// `forbid_item_names`: the file's stem, its `mod` declarations, and its type and trait definitions.
    fn item_names(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        let Some(re) = &self.item_name else { return };
        let help = self
            .p
            .forbid_item_names
            .as_ref()
            .and_then(|c| c.help.as_deref())
            .unwrap_or("name it for the permanent role it plays");
        let stem = f
            .path
            .rsplit('/')
            .next()
            .unwrap_or(&f.path)
            .trim_end_matches(".rs");
        let mut found: Vec<(u32, u32, &str, &str)> = Vec::new();
        if re.is_match(stem) {
            found.push((0, 0, "file", stem));
        }
        found.extend(
            f.mods
                .iter()
                .filter(|m| re.is_match(&m.name))
                .map(|m| (m.line, m.col, "module", m.name.as_str())),
        );
        found.extend(
            f.types
                .iter()
                .filter(|t| re.is_match(&t.name))
                .map(|t| (t.line, t.col, t.kind.keyword(), t.name.as_str())),
        );
        found.extend(
            f.traits
                .iter()
                .filter(|t| re.is_match(&t.name))
                .map(|t| (t.line, t.col, "trait", t.name.as_str())),
        );
        for (line, col, what, name) in found {
            let m = re.find(name).map_or(name, |m| m.as_str());
            out.push(
                Diagnostic::at(
                    &f.path,
                    line,
                    col,
                    format!("forbidden name `{m}` in {what} `{name}`"),
                )
                .help(help),
            );
        }
    }

    fn identifiers(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        if let (Some(re), Some(cfg)) = (&self.ident, &self.p.forbid_identifiers) {
            let help = cfg
                .help
                .as_deref()
                .unwrap_or("take the value as data or a parameter instead of naming it here");
            for t in &f.tokens {
                let text = match t.kind {
                    TokKind::Ident => t.text.as_str(),
                    TokKind::Literal if cfg.strings => match string_body(&t.text) {
                        Some(s) => s,
                        None => continue,
                    },
                    _ => continue,
                };
                if let Some(m) = re.find(text) {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!("forbidden name `{}` in `{}`", m.as_str(), t.text),
                        )
                        .help(help),
                    );
                }
            }
        }
    }

    /// The tokens of `func`'s body.
    fn body<'f>(f: &'f ParsedFile, func: &crate::parse::FnInfo) -> &'f [crate::parse::Tok] {
        let Some((start, end)) = func.body_span else {
            return &[];
        };
        let a = f.tokens.partition_point(|t| (t.line, t.col) < start);
        let b = f.tokens.partition_point(|t| (t.line, t.col) <= end);
        &f.tokens[a..b.max(a)]
    }

    /// The first test of a forbidden name in `body`: `is Foo`, or a path segment `::Foo` (a variant
    /// in a match arm, `matches!` or a constructor), the name starting with a capital letter.
    fn family_test(re: &regex::Regex, body: &[crate::parse::Tok]) -> Option<String> {
        let colon =
            |t: &crate::parse::Tok| matches!(t.kind, TokKind::Punct { .. }) && t.text == ":";
        body.windows(3).find_map(|w| {
            let (a, b) = (&w[1], &w[2]);
            let variant = b.kind == TokKind::Ident
                && b.text.starts_with(|c: char| c.is_ascii_uppercase())
                && re.is_match(&b.text);
            if !variant {
                None
            } else if a.kind == TokKind::Ident && a.text == "is" {
                Some(format!("is {}", b.text))
            } else if colon(&w[0]) && colon(a) {
                Some(format!("::{}", b.text))
            } else {
                None
            }
        })
    }

    /// A function an alias can be: a spec or exec predicate (it returns `bool`, `(r: bool)`) with a
    /// body. A function of another type that dispatches on every kind (a per-kind table) is not a
    /// test of one family.
    fn predicate(x: &crate::parse::FnInfo) -> bool {
        let out = x.output.trim_start_matches('(').trim_end_matches(')');
        x.has_body && x.mode != FnMode::Proof && out.rsplit(':').next() == Some("bool")
    }

    /// Does a call of `name` in `f` reach the function of that name in crate `home` (its index)? Only a
    /// call the file can resolve to it counts, so a function of the same name elsewhere is not taken
    /// for it: `f` is in `home` and defines no function of that name itself, or `f` imports it from
    /// `home` (a `use` path, a glob of one of `home`'s modules, or a call path naming `home`).
    fn reaches(ctx: &WorkspaceCtx<'_>, f: &ParsedFile, name: &str, home: Option<usize>) -> bool {
        let Some(home) = home else {
            return false;
        };
        if f.crate_index == Some(home) {
            return !f.fns.iter().any(|x| x.name == name);
        }
        let lib = ctx.ws.crates[home].name.replace('-', "_");
        let from_home = |p: &str| p == lib || p.starts_with(&format!("{lib}::"));
        f.use_paths.iter().any(|u| {
            from_home(&u.path)
                && (u.path.ends_with(&format!("::{name}")) || u.path.ends_with("::*"))
        }) || f
            .expr_paths
            .iter()
            .any(|e| from_home(&e.path) && e.path.ends_with(&format!("::{name}")))
    }

    /// Each `alias_allow` entry that tests no forbidden name (directly or through an alias): stale.
    fn stale_allow(
        ctx: &WorkspaceCtx<'_>,
        re: &regex::Regex,
        cfg: &IdentCfg,
        sources: &[&ParsedFile],
        alias: &std::collections::BTreeMap<String, Alias>,
        out: &mut Vec<Diagnostic>,
    ) {
        // A listed name that tests no forbidden name (directly or through an alias) is a stale entry.
        for name in &cfg.alias_allow {
            let live = sources.iter().any(|f| {
                f.fns
                    .iter()
                    .filter(|x| Self::predicate(x) && x.name == *name)
                    .any(|x| {
                        let body = Self::body(f, x);
                        Self::family_test(re, body).is_some()
                            || body.windows(2).any(|w| {
                                w[0].kind == TokKind::Ident
                                    && w[1].kind == TokKind::Open
                                    && w[1].text == "("
                                    && alias.get(w[0].text.as_str()).is_some_and(
                                        |(at, home, _, _)| {
                                            *at == f.path
                                                || Self::reaches(ctx, f, &w[0].text, *home)
                                        },
                                    )
                            })
                    })
            });
            if !live {
                out.push(Diagnostic::workspace(format!(
                    "alias_allow lists `{name}`, which is no longer a test of a forbidden name: delete the entry"
                )));
            }
        }
    }

    /// Calls of a function whose body tests a forbidden name (`alias_sources`), in judged files.
    fn aliases(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let (Some(re), Some(src), Some(cfg)) =
            (&self.ident, &self.alias_sources, &self.p.forbid_identifiers)
        else {
            return;
        };
        // Each alias: its name -> (defining file, its crate, line, why).
        let mut alias: std::collections::BTreeMap<String, Alias> =
            std::collections::BTreeMap::new();
        let sources: Vec<&ParsedFile> = ctx
            .ws
            .files
            .iter()
            .filter(|f| src.is_match(&f.path))
            .collect();
        for f in &sources {
            for func in f.fns.iter().filter(|x| Self::predicate(x)) {
                if cfg.alias_allow.contains(&func.name) {
                    continue;
                }
                if let Some(why) = Self::family_test(re, Self::body(f, func)) {
                    alias
                        .entry(func.name.clone())
                        .or_insert_with(|| (f.path.clone(), f.crate_index, func.line, why));
                }
            }
        }
        // A function there whose body calls an alias it reaches is one too (three rounds reach a
        // chain of three).
        for _ in 0..3 {
            let mut more = Vec::new();
            for f in &sources {
                for func in f.fns.iter().filter(|x| {
                    Self::predicate(x)
                        && !alias.contains_key(&x.name)
                        && !cfg.alias_allow.contains(&x.name)
                }) {
                    let calls = Self::body(f, func).windows(2).find(|w| {
                        w[0].kind == TokKind::Ident
                            && w[1].kind == TokKind::Open
                            && w[1].text == "("
                            && alias
                                .get(w[0].text.as_str())
                                .is_some_and(|(at, home, _, _)| {
                                    *at == f.path || Self::reaches(ctx, f, &w[0].text, *home)
                                })
                    });
                    if let Some(w) = calls {
                        let why = format!("calls `{}`", w[0].text);
                        more.push((
                            func.name.clone(),
                            (f.path.clone(), f.crate_index, func.line, why),
                        ));
                    }
                }
            }
            if more.is_empty() {
                break;
            }
            alias.extend(more);
        }
        Self::stale_allow(ctx, re, cfg, &sources, &alias, out);
        if alias.is_empty() {
            return;
        }
        let help = cfg
            .help
            .as_deref()
            .unwrap_or("take the value as data or a parameter instead of naming it here");
        for f in ctx.files() {
            for w in f.tokens.windows(2) {
                let (t, next) = (&w[0], &w[1]);
                if t.kind != TokKind::Ident || next.kind != TokKind::Open || next.text != "(" {
                    continue;
                }
                let Some((at, home, line, why)) = alias.get(t.text.as_str()) else {
                    continue;
                };
                if *at != f.path && Self::reaches(ctx, f, &t.text, *home) {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!(
                                "`{}` is a test of a forbidden name ({why}, {at}:{line})",
                                t.text
                            ),
                        )
                        .help(help),
                    );
                }
            }
        }
    }

    fn wf_const(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        for func in f.fns.iter().filter(|x| {
            x.mode == FnMode::Exec
                && x.body_is_true
                && self.p.const_true_predicates.contains(&x.name)
        }) {
            if func.output == "bool" || func.output.ends_with(":bool)") {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        func.line,
                        func.col,
                        format!("exec `fn {}` returns the constant `true`", func.name),
                    )
                    .help("state the real predicate (a spec fn) or delete it"),
                );
            }
        }
    }

    fn test_gate(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if self.p.test_modules_gated && !f.is_test_file {
            let parent = f.path.rsplit_once('/').map_or("", |(d, _)| d);
            for m in f.mods.iter().filter(|m| m.external && !m.cfg_test) {
                let target = m.path_attr.as_ref().map_or_else(
                    || format!("{parent}/{}.rs", m.name),
                    |p| format!("{parent}/{p}"),
                );
                let target = target.trim_start_matches('/');
                if (m.path_attr.is_none() && (m.name == "tests" || m.name == "test"))
                    || ctx.is_test_path(target)
                {
                    out.push(
                        Diagnostic::at(&f.path, m.line, m.col, format!("`mod {};` declares a test-only file without `#[cfg(test)]`", m.name))
                            .help("add `#[cfg(test)]`: rules skip test files, which is sound only if they compile for tests alone"),
                    );
                }
            }
        }
    }

    fn verus(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        if self.p.forbid_verus {
            for m in f.macros.iter().filter(|m| m.name == "verus") {
                out.push(
                    Diagnostic::at(&f.path, m.line, m.col, "`verus!` in a data-only layer")
                        .help("move proofs and specifications to a verified layer"),
                );
            }
            for func in f.fns.iter().filter(|x| x.mode == FnMode::Proof) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        func.line,
                        func.col,
                        format!("`proof fn {}` in a data-only layer", func.name),
                    )
                    .help("move proofs and specifications to a verified layer"),
                );
            }
        }
    }

    fn rlimit(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        let Some(max) = self.p.max_rlimit else { return };
        for a in &f.attrs {
            let value = match a.path.as_str() {
                "verifier::rlimit" => a.args.as_str(),
                "verifier" => match a
                    .args
                    .strip_prefix("rlimit(")
                    .and_then(|r| r.strip_suffix(')'))
                {
                    Some(v) => v,
                    None => continue,
                },
                _ => continue,
            };
            let over = value
                .replace('_', "")
                .parse::<f64>()
                .map_or(true, |n| n > max);
            if over {
                out.push(
                    Diagnostic::at(&f.path, a.line, a.col, format!("`rlimit({value})` is above the cap {max}"))
                        .help("an attribute may lower a function's solver budget, never raise it: split the proof instead"),
                );
            }
        }
    }

    /// `verified_needs_verus` for the verified crate `c`, over every file of the crate (the whole
    /// crate is what `cargo verus` verifies, so `include`, `exclude` and `tests` do not narrow it).
    /// A crate of test files only (an integration-test crate) is judged on its test code.
    fn verified_crate(c: &CrateInfo, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let files: Vec<&ParsedFile> = c.files.iter().map(|&i| &ctx.ws.files[i]).collect();
        let test_crate = files.iter().all(|f| f.is_test_file);
        if files.iter().any(|f| checks_something(f, test_crate)) {
            return;
        }
        let at = if c.dir.is_empty() {
            "Cargo.toml".to_string()
        } else {
            format!("{}/Cargo.toml", c.dir)
        };
        out.push(
            Diagnostic::workspace(format!(
                "{at}: crate `{}` sets [package.metadata.verus] verify = true but has no `verus!` block and no \
                 `cfg(verus_keep_ghost)` item (Verus checks nothing in it)",
                c.name
            ))
            .help("prove something in it, or set verify = false so its files count as trusted plain Rust"),
        );
    }

    fn crates(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for c in ctx.crates() {
            if self.p.verified_needs_verus && c.verified {
                Self::verified_crate(c, ctx, out);
            }
            let mut files = ctx.crate_files(c).peekable();
            if files.peek().is_none() {
                continue;
            }
            let (all, prod) = files.fold((0u64, 0u64), |a, f| {
                (a.0 + u64::from(f.lines), a.1 + u64::from(f.non_test_lines))
            });
            let at = if c.dir.is_empty() {
                "Cargo.toml".to_string()
            } else {
                format!("{}/Cargo.toml", c.dir)
            };
            if let Some(m) = self.p.max_crate_lines
                && all > m
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "{at}: crate `{}` has {all} lines (cap {m})",
                        c.name
                    ))
                    .help("split the crate by concern"),
                );
            }
            if let Some(m) = self.p.max_crate_non_test_lines
                && prod > m
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "{at}: crate `{}` has {prod} non-test lines (cap {m})",
                        c.name
                    ))
                    .help("split the crate by concern"),
                );
            }
            if let Some(re) = &self.crate_name
                && let Some(m) = re.find(&c.name)
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "{at}: crate name `{}` contains the forbidden name `{}`",
                        c.name,
                        m.as_str()
                    ))
                    .help("name the crate for what it does, not for a milestone or a model"),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const VERIFIED: &str = "[package]\nname = \"a\"\n[package.metadata.verus]\nverify = true\n";

    const ERA: &str = "forbid_item_names = { pattern = '(^|_)(?i:legacy|new)(_|$)|(Legacy|New)([A-Z0-9]|$)|(bridge|adapter|compat)$' }";

    #[test]
    fn forbidden_item_names_cover_files_modules_types_and_traits() {
        let src = "pub mod legacy_store;\nmod new_engine;\npub struct LegacyPlan;\npub enum NewMode { A }\n\
                   pub type LegacyId = u8;\npub trait NewBackend {}\n";
        let d = check_snippet(
            "crate_hygiene",
            ERA,
            &[
                ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
                ("a/src/lib.rs", src),
            ],
        )
        .unwrap();
        let got: Vec<&str> = d.iter().map(|x| x.message.as_str()).collect();
        assert_eq!(got.len(), 6, "{got:#?}");
        for (what, name) in [
            ("module", "legacy_store"),
            ("module", "new_engine"),
            ("struct", "LegacyPlan"),
            ("enum", "NewMode"),
            ("type", "LegacyId"),
            ("trait", "NewBackend"),
        ] {
            assert!(
                got.iter()
                    .any(|m| m.contains(&format!("in {what} `{name}`"))),
                "{what} {name}: {got:#?}"
            );
        }
    }

    #[test]
    fn a_file_named_for_a_bridge_is_refused_and_functions_stay_free() {
        let d = check_snippet(
            "crate_hygiene",
            ERA,
            &[
                ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
                ("a/src/lib.rs", "mod plan_bridge;\n"),
                (
                    "a/src/plan_bridge.rs",
                    "pub fn new() -> u8 { 0 }\npub fn legacy_count(newest: u8) -> u8 { newest }\n",
                ),
            ],
        )
        .unwrap();
        let got: Vec<&str> = d.iter().map(|x| x.message.as_str()).collect();
        assert_eq!(got.len(), 2, "{got:#?}");
        assert!(
            got.iter().any(|m| m.contains("in module `plan_bridge`")),
            "{got:#?}"
        );
        assert!(
            got.iter().any(|m| m.contains("in file `plan_bridge`")),
            "{got:#?}"
        );
    }

    #[test]
    fn a_word_inside_another_word_passes() {
        let src =
            "pub struct Newton;\npub mod renewal;\npub trait Bridging {}\npub enum Newest { A }\n";
        let d = check_snippet(
            "crate_hygiene",
            ERA,
            &[
                ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
                ("a/src/lib.rs", src),
            ],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_verified_crate_verus_never_sees_is_refused() {
        let cfg = "verified_needs_verus = true";
        let plain = "pub fn f() -> u8 { 1 }\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", plain)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("crate `a` sets [package.metadata.verus] verify = true"),
            "{d:#?}"
        );
        // Verus code only in test code, and the planted-control guard (the flag named only negatively): still
        // nothing Verus sees.
        let empty = "#[cfg(all(feature = \"mutant\", not(verus_keep_ghost)))]\n::core::compile_error!(\"x\");\n\
                     #[cfg(test)]\nmod t {\nverus! {\nfn k() {}\n}\n}\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", empty)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    #[test]
    fn a_verified_crate_with_verus_code_a_facade_or_an_unverified_crate_passes() {
        let cfg = "verified_needs_verus = true";
        let one = "verus! {\npub fn f() -> (r: u8) ensures r == 1 { 1 }\n}\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", one)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // A facade: no `verus!` of its own, but ghost re-exports compiled only for Verus.
        let facade = "pub use b::f;\n#[cfg(verus_keep_ghost)]\npub use b::spec_f;\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", facade)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // An integration-test crate (test files only) is judged on its test code: with `verus!` it passes,
        // without it is refused.
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/tests/t.rs", one)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/tests/t.rs", "fn t() {}\n")],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        let unverified = "[package]\nname = \"a\"\n";
        let plain = "pub fn f() -> u8 { 1 }\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", unverified), ("a/src/lib.rs", plain)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        let d = check_snippet(
            "crate_hygiene",
            "max_file_lines = 100",
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", plain)],
        )
        .unwrap();
        assert!(d.is_empty(), "off unless asked: {d:#?}");
    }

    #[test]
    fn rlimit_cap() {
        let src = "verus! {\n#[verifier::rlimit(20)]\nproof fn a() {}\n#[verifier(rlimit(infinity))]\nproof fn b() {}\n\
                   #[verifier::rlimit(5)]\nproof fn c() {}\n#[verifier::rlimit(10)]\nproof fn d() {}\n}\n";
        let d =
            check_snippet("crate_hygiene", "max_rlimit = 10", &[("a/src/lib.rs", src)]).unwrap();
        let lines: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(lines, [2, 4], "{d:#?}");
    }

    #[test]
    fn sizes() {
        let big = "fn f() {}\n".repeat(12);
        let cfg = "tests = true\nmax_file_lines = 10\nmax_crate_lines = 20\nmax_crate_non_test_lines = 12";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/src/lib.rs", &big), ("a/src/tests.rs", &big)],
        )
        .unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert_eq!(m.len(), 3, "{m:#?}"); // two files over 10, crate over 20 lines; non-test 12 is at the cap
    }

    #[test]
    fn a_file_with_a_verus_block_has_a_cap_of_its_own() {
        let plain = |n: usize| "fn f() {}\n".repeat(n);
        let block = |n: usize| format!("verus! {{\n{}}}\n", "proof fn f() {}\n".repeat(n - 2));
        // The word alone, in a comment and in a string, is no block.
        let named = format!(
            "// verus! {{ }}\nconst S: &str = \"verus! {{ }}\";\n{}",
            plain(9)
        );
        let files = [
            ("a/src/plain_at.rs", plain(10)),
            ("a/src/plain_over.rs", plain(11)),
            ("a/src/named_over.rs", named),
            ("a/src/block_at.rs", block(13)),
            ("a/src/block_over.rs", block(14)),
            (
                "a/src/in_module_over.rs",
                format!("mod m {{\n{}}}\n", block(12)),
            ),
        ];
        let files: Vec<_> = files.iter().map(|(p, t)| (*p, t.as_str())).collect();
        let judged = |cfg: &str| {
            let d = check_snippet("crate_hygiene", cfg, &files).unwrap();
            let mut m: Vec<_> = d
                .iter()
                .map(|d| format!("{}: {}", d.file.as_deref().unwrap_or("?"), d.message))
                .collect();
            m.sort();
            m
        };
        assert_eq!(
            judged("max_file_lines = 10\nmax_file_lines_verus = 13"),
            [
                "a/src/block_over.rs: file has 14 lines (cap 13)",
                "a/src/in_module_over.rs: file has 14 lines (cap 13)",
                "a/src/named_over.rs: file has 11 lines (cap 10)",
                "a/src/plain_over.rs: file has 11 lines (cap 10)",
            ]
        );
        assert_eq!(judged("max_file_lines = 10").len(), 5); // without it, one cap for every file
        assert_eq!(judged("max_file_lines_verus = 13").len(), 2); // alone, no other file has a cap
    }

    #[test]
    fn a_family_test_under_a_neutral_name_is_refused_where_it_is_called() {
        let shared = "verus! {\npub open spec fn latent_kind(k: Op) -> bool { k is Mla }\n\
                      pub fn latent_kind_exec(k: &OpX) -> bool { match k { OpX::Mla { .. } => true, _ => false } }\n\
                      pub fn wrapped(k: &OpX) -> bool { latent_kind_exec(k) && true }\n\
                      pub fn neutral(k: &OpX) -> bool { k.width() > 0 }\n\
                      proof fn lemma_mla_only(k: Op) { assert(k is Mla); }\n\
                      pub fn module_path() -> u8 { crate::mla::rows() }\n\
                      pub fn parts(k: &OpX) -> u8 { match k { OpX::Mla { .. } => 3, _ => 1 } }\n}\n";
        let user = "verus! {\nfn f(k: &OpX, s: Op) -> bool { latent_kind(s) || wrapped(k) || neutral(k) || module_path() > 0 || parts(k) > 0 }\n\
                    spec fn g(s: Op) -> bool { latent_kind_exec(s) }\nproof fn h(s: Op) { lemma_mla_only(s); }\n}\n";
        let cfg = "forbid_identifiers = { pattern = \"(^|_)(?i:mla)(_|$)|Mla([A-Z0-9_]|$)\", alias_sources = [\"shared/src/mla.rs\"] }";
        // `user2` imports the alias from `shared`; `other` calls a function of the same name it cannot
        // reach (no import), which is not taken for it.
        let user2 = "use shared::latent_kind;\nfn u(s: Op) -> bool { latent_kind(s) }\n";
        let other = "fn latent_kind(s: u8) -> bool { s > 0 }\nfn o() -> bool { latent_kind(1) }\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[
                ("shared/Cargo.toml", "[package]\nname = \"shared\"\n"),
                ("shared/src/mla.rs", shared),
                ("shared/src/user.rs", user),
                ("user2/Cargo.toml", "[package]\nname = \"user2\"\n"),
                ("user2/src/lib.rs", user2),
                ("other/Cargo.toml", "[package]\nname = \"other\"\n"),
                ("other/src/lib.rs", other),
            ],
        )
        .unwrap();
        let mut m: Vec<_> = d
            .iter()
            .filter(|d| d.message.contains("is a test of a forbidden name"))
            .map(|d| format!("{}: {}", d.file.as_deref().unwrap_or("?"), d.message))
            .collect();
        m.sort();
        // latent_kind (`is Mla`), latent_kind_exec (`::Mla` in a match arm) and wrapped (calls one) are
        // aliases; neutral, the module path `crate::mla`, the proof fn and the per-kind table `parts` (not a
        // predicate) are not.
        assert_eq!(m.len(), 4, "{m:#?}");
        assert_eq!(
            m.iter()
                .filter(|x| x.starts_with("shared/src/user.rs"))
                .count(),
            3,
            "{m:#?}"
        );
        assert!(
            m.iter().any(|x| x.starts_with("user2/src/lib.rs")
                && x.contains(
                    "`latent_kind` is a test of a forbidden name (is Mla, shared/src/mla.rs:2)"
                )),
            "{m:#?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("`latent_kind_exec`") && x.contains("::Mla")),
            "{m:#?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("`wrapped`") && x.contains("calls `latent_kind_exec`")),
            "{m:#?}"
        );
    }

    #[test]
    fn alias_allow_is_a_baseline_that_only_shrinks() {
        let shared = "pub fn latent_kind(k: &OpX) -> bool { matches!(k, OpX::Mla { .. }) }\n\
                      pub fn routed(k: &OpX) -> bool { latent_kind(k) }\n\
                      pub fn plain(k: &OpX) -> bool { k.width() > 0 }\n";
        let user = "fn f(k: &OpX) -> bool { latent_kind(k) || routed(k) || plain(k) }\n";
        let cfg = "forbid_identifiers = { pattern = \"Mla([A-Z0-9_]|$)\", alias_sources = [\"a/src/mla.rs\"], \
                   alias_allow = [\"latent_kind\", \"plain\"] }";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[
                ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
                ("a/src/mla.rs", shared),
                ("a/src/user.rs", user),
            ],
        )
        .unwrap();
        let m: Vec<_> = d
            .iter()
            .filter(|d| {
                d.message.contains("forbidden name") && !d.message.starts_with("forbidden name")
            })
            .map(|d| d.message.clone())
            .collect();
        // The listed latent_kind is no alias, so neither is routed (it reached the test only through it);
        // plain tests nothing, so its entry is stale.
        assert_eq!(m.len(), 1, "{m:#?}");
        assert!(m[0].contains("alias_allow lists `plain`"), "{m:#?}");
    }

    #[test]
    fn macros_identifiers_and_names() {
        let src = "// qwen in a comment is fine\n/// so is Qwen here\npub struct Qwen36Dims;\nfn f() { println!(\"deepseek\"); dbg!(1); }\n";
        let cfg = "forbid_macros = [\"println\", \"dbg\"]\nforbid_identifiers = { pattern = \"(?i)qwen|deep[-_.]?seek\" }\nforbid_crate_names = \"(?i)(^|[-_])g1([-_]|$)\"";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[
                ("lib/x-g1/Cargo.toml", "[package]\nname = \"x-g1\""),
                ("lib/x-g1/src/lib.rs", src),
            ],
        )
        .unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert_eq!(m.len(), 5, "{m:#?}");
        assert!(m.iter().any(|x| x.contains("`Qwen36Dims`")), "{m:#?}");
        assert!(m.iter().any(|x| x.contains("deepseek")), "{m:#?}");
        assert!(m.iter().any(|x| x.contains("crate name `x-g1`")), "{m:#?}");
    }

    #[test]
    fn wf_const_and_test_gate_and_verus() {
        let src = "fn wf(&self) -> bool { true }\nverus! { spec fn wf(&self) -> bool { true } fn wf2() -> (r: bool) { true } }\n\
                   mod tests;\n#[cfg(test)]\nmod test;\n#[path = \"tests/x.rs\"]\nmod x;\nmod real;\n";
        let cfg = "const_true_predicates = [\"wf\"]\ntest_modules_gated = true";
        let d = check_snippet("crate_hygiene", cfg, &[("a/src/lib.rs", src)]).unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert_eq!(m.len(), 3, "{m:#?}");
        let d = check_snippet(
            "crate_hygiene",
            "forbid_verus = true",
            &[("models/m/src/lib.rs", "verus! { proof fn p() {} }")],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }
}
