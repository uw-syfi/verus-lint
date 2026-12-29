//! `rule_names`: every name another rule instance uses resolves to something in the workspace.
//!
//! A rule that names a function or a type stops guarding anything when that item is renamed or deleted, and no other
//! rule notices: `trusted-ensures` with four names of deleted predicates refuses nothing. This rule reads the names
//! of every enabled instance the way that instance's rule reads them ([`crate::names`]): a type of `tracked_types` is
//! a struct, enum, alias or trait; a constructor's `function` is a function; a token pattern's identifiers are code
//! somewhere in the workspace; a feature glob matches a declared feature. Findings, each at the name in its config
//! file:
//!
//! * a name that resolves to nothing, with how many names of that key are live;
//! * the same when no name of the key is live: the rule guards nothing with it;
//! * a name of the instance's own `absent` list that something now defines, or that the instance does not use;
//! * an instance of a rule that never said which of its parameters hold names (a project rule registered without
//!   [`crate::RuleRegistry::register_with_names`]).
//!
//! `absent` is a key of every instance: the names it uses that no item of the workspace defines on purpose (a design
//! that must not come back, a word of Verus or of a library that the workspace never uses). A definition in test code
//! makes a name live only for an instance that judges test code. A name with a `*`, `?` or `[` is a class of names
//! and is resolved only for features. File globs (`include`, `exclude`) are not names; neither are the items of
//! `allow` lists, whose own rules report an entry that keeps out no finding.
//!
//! The rule has no parameters, and `include`/`exclude` do not narrow it.
//!
//! ```toml
//! [ast.rules.rule-names]
//! kind = "rule_names"
//!
//! [ast.rules.no-slices]
//! kind = "quarantined_syntax"
//! patterns = ["fn as_slice_mut", "OnceLock"]
//! absent = ["as_slice_mut"]      # must not come back; `OnceLock` is code somewhere, so it needs no entry
//! ```

use crate::diag::Diagnostic;
use crate::names::{InstanceNames, NameKind, NameUse};
use crate::parse::{ItemKind, ParsedFile, SiteKind, TokKind};
use crate::pattern::after_placeholder;
use crate::registry::{AstRule, Scope};
use crate::runner::{config_path_shown, entry_line};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Rule id.
pub const ID: &str = "rule_names";
/// One-line summary.
pub const SUMMARY: &str = "every name a rule instance uses resolves in the workspace, or is listed as one that stays absent";

struct Rule;

/// Build the rule.
///
/// # Errors
/// Any parameter.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    if let Some(k) = t.keys().next() {
        bail!("rule `{ID}` has no parameters, so `{k}` is none");
    }
    Ok(Box::new(Rule))
}

/// Words of a pattern that are the language's own: they need no definition.
const LANGUAGE: &str = "Self _ as async auto axiom bool box break broadcast char checked closed const continue crate \
    decreases dyn else ensures enum exec exists extern f32 f64 false fn for forall ghost i128 i16 i32 i64 i8 if impl \
    in int invariant isize let loop match mod move mut nat open proof pub real recommends ref requires return self \
    spec static str struct super tracked trait true type u128 u16 u32 u64 u8 uninterp union unsafe use usize verus \
    where while";

/// The identifiers of `text` that are not the language's.
fn words(text: &str) -> impl Iterator<Item = &str> {
    // A pattern's own placeholders (`$NONZERO`) name nothing of the code.
    text.split('$')
        .enumerate()
        .map(
            |(n, part)| {
                if n > 0 { after_placeholder(part) } else { part }
            },
        )
        .flat_map(|part| part.split(|c: char| !(c.is_alphanumeric() || c == '_')))
        .filter(|w| is_ident(w) && !LANGUAGE.split_ascii_whitespace().any(|l| l == *w))
}

fn is_ident(s: &str) -> bool {
    !s.is_empty()
        && !s.starts_with(|c: char| c.is_ascii_digit())
        && s.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// The names a `^(a|b)$` regex lists; none when it is any other regex.
fn alternatives(re: &str) -> Vec<&str> {
    let inner = re.strip_prefix("^(").and_then(|r| r.strip_suffix(")$"));
    let all: Vec<&str> = inner
        .map(|r| r.strip_prefix("?:").unwrap_or(r).split('|').collect())
        .unwrap_or_default();
    if all.iter().all(|a| is_ident(a)) {
        all
    } else {
        Vec::new()
    }
}

/// The code a sentence names: `a::b` paths, and whole backticked paths or calls (`` `f` ``, `` `a::f()` ``).
fn prose(text: &str) -> Vec<&str> {
    let path = |s: &str| s.split("::").all(is_ident);
    let mut out: Vec<&str> = text
        .split('`')
        .skip(1)
        .step_by(2)
        .map(|s| s.strip_suffix("()").unwrap_or(s))
        .filter(|s| path(s))
        .collect();
    out.extend(
        text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
            .map(|s| s.trim_matches(':'))
            .filter(|s| s.contains("::") && path(s)),
    );
    out
}

/// A definition: where it is, and whether it is in test code.
#[derive(Clone, Copy)]
struct Def<'a> {
    file: &'a str,
    line: u32,
    test: bool,
}

/// What a definition defines, as [`NameKind`] asks for it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Class {
    Fn,
    Type,
    Const,
    Module,
    Variant,
    Field,
    /// A parameter, a field or a `type` alias.
    Site,
}

/// The classes an item of any kind is in.
const ITEMS: [Class; 5] = [
    Class::Fn,
    Class::Type,
    Class::Const,
    Class::Module,
    Class::Variant,
];
/// Every class.
const ALL: [Class; 7] = [
    Class::Fn,
    Class::Type,
    Class::Const,
    Class::Module,
    Class::Variant,
    Class::Field,
    Class::Site,
];

/// What the workspace defines and uses.
struct Tree<'a> {
    defs: HashMap<(Class, &'a str), Def<'a>>,
    /// Functions by `(owner, name)`: the owner is the impl's type, the impl's trait or the trait.
    owned: HashMap<(&'a str, &'a str), Def<'a>>,
    /// The last segment of each `use`, and whether shipped code has it.
    imports: HashMap<&'a str, bool>,
    /// Of the words asked for, those that are code somewhere, and whether shipped code has them.
    used: HashMap<&'a str, bool>,
    /// `x` and `<crate>/x` for every feature a crate declares.
    features: BTreeSet<String>,
    instances: HashSet<&'a str>,
}

/// Every definition of `f`: class, name, line.
fn definitions(f: &ParsedFile) -> Vec<(Class, &str, u32)> {
    let mut out: Vec<(Class, &str, u32)> = Vec::new();
    out.extend(f.fns.iter().map(|x| (Class::Fn, x.name.as_str(), x.line)));
    out.extend(
        f.types
            .iter()
            .map(|x| (Class::Type, x.name.as_str(), x.line)),
    );
    out.extend(
        f.traits
            .iter()
            .map(|x| (Class::Type, x.name.as_str(), x.line)),
    );
    out.extend(
        f.variants
            .iter()
            .map(|x| (Class::Variant, x.name.as_str(), x.enum_line)),
    );
    out.extend(f.items.iter().filter_map(|x| {
        let c = match x.kind {
            ItemKind::Const | ItemKind::Static => Class::Const,
            ItemKind::Mod => Class::Module,
            _ => return None,
        };
        Some((c, x.name.as_str(), x.line))
    }));
    for s in &f.type_sites {
        match (s.kind, &s.name) {
            (SiteKind::Param, Some(n)) => out.push((Class::Site, n, s.line)),
            (SiteKind::Field, Some(n)) => {
                out.push((Class::Site, n, s.line));
                out.push((Class::Field, n, s.line));
            }
            (SiteKind::Alias, _) => out.push((Class::Site, &s.owner, s.line)),
            _ => {}
        }
    }
    out
}

/// Add `d` under `k`, keeping a definition in shipped code over one in test code.
fn keep<'a, K: std::hash::Hash + Eq>(m: &mut HashMap<K, Def<'a>>, k: K, d: Def<'a>) {
    m.entry(k)
        .and_modify(|e| {
            if e.test && !d.test {
                *e = d;
            }
        })
        .or_insert(d);
}

/// The trait a function declared in a `trait` body belongs to: the last trait that starts above it.
fn trait_of(f: &ParsedFile, line: u32) -> Option<&str> {
    f.traits
        .iter()
        .filter(|t| t.line <= line)
        .max_by_key(|t| t.line)
        .map(|t| t.name.as_str())
}

/// The words of `asked` that are code of `f`, and whether shipped code has them.
fn used_in<'a>(f: &'a ParsedFile, asked: &HashSet<&str>) -> HashMap<&'a str, bool> {
    let mut m: HashMap<&str, bool> = HashMap::new();
    for k in f.tokens.iter().filter(|k| k.kind == TokKind::Ident) {
        let w = k.text.strip_prefix("r#").unwrap_or(&k.text);
        if asked.contains(w) && m.get(w) != Some(&true) {
            m.insert(w, !f.is_test_line(k.line));
        }
    }
    m
}

/// `x` and `<crate>/x` for every feature a crate's manifest declares.
fn declared_features(ctx: &WorkspaceCtx<'_>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for c in ctx.crates() {
        let manifest = if c.dir.is_empty() {
            "Cargo.toml".to_string()
        } else {
            format!("{}/Cargo.toml", c.dir)
        };
        let doc = ctx
            .read(&manifest)
            .and_then(|m| m.parse::<toml::Table>().ok());
        let declared = doc
            .as_ref()
            .and_then(|d| d.get("features"))
            .and_then(toml::Value::as_table);
        for x in declared.into_iter().flat_map(|t| t.keys()) {
            out.insert(x.clone());
            out.insert(format!("{}/{x}", c.name));
        }
    }
    out
}

impl<'a> Tree<'a> {
    fn of(ctx: &WorkspaceCtx<'a>, asked: &HashSet<&str>) -> Self {
        let files = &ctx.ws.files;
        let mut t = Self {
            defs: HashMap::new(),
            owned: HashMap::new(),
            imports: HashMap::new(),
            used: HashMap::new(),
            features: declared_features(ctx),
            instances: ctx
                .instances
                .iter()
                .flat_map(|i| [i.id.as_str(), i.kind.as_str()])
                .collect(),
        };
        let found: Vec<HashMap<&str, bool>> = files.par_iter().map(|f| used_in(f, asked)).collect();
        for (w, shipped) in found.into_iter().flatten() {
            *t.used.entry(w).or_default() |= shipped;
        }
        for f in files {
            let def = |line| Def {
                file: &f.path,
                line,
                test: f.is_test_line(line),
            };
            for (c, name, line) in definitions(f) {
                keep(&mut t.defs, (c, name), def(line));
            }
            for x in &f.fns {
                let declared = x.in_trait.then(|| trait_of(f, x.line)).flatten();
                let owners = [x.impl_self.as_deref(), x.impl_trait.as_deref(), declared];
                for o in owners.into_iter().flatten() {
                    keep(&mut t.owned, (o, x.name.as_str()), def(x.line));
                }
            }
            for u in &f.use_paths {
                let last = u.path.rsplit("::").next().unwrap_or(&u.path);
                *t.imports.entry(last).or_default() |= !f.is_test_line(u.line);
            }
        }
        t
    }

    fn def(&self, classes: &[Class], name: &str, tests: bool) -> Option<Def<'a>> {
        classes
            .iter()
            .filter_map(|c| self.defs.get(&(*c, name)))
            .find(|d| tests || !d.test)
            .copied()
    }

    /// The definition of `name`, read as `kind`; `None` too for a kind that names no item.
    fn definition(&self, kind: NameKind, name: &str, tests: bool) -> Option<Def<'a>> {
        let mut segs = name.rsplit("::");
        let last = segs.next().unwrap_or(name);
        let classes: &[Class] = match kind {
            NameKind::Fn => {
                if let Some(owner) = segs.next() {
                    let d = self.owned.get(&(owner, last)).copied();
                    return d.filter(|d| tests || !d.test);
                }
                &[Class::Fn]
            }
            NameKind::Type => &[Class::Type],
            NameKind::Item => &ITEMS,
            NameKind::Const => &[Class::Const],
            NameKind::Module => &[Class::Module],
            NameKind::Field => &[Class::Field],
            NameKind::Site => &[Class::Site],
            NameKind::Words | NameKind::Alternatives | NameKind::Prose => &ALL,
            NameKind::Feature | NameKind::Instance | NameKind::Path => &[],
        };
        self.def(classes, last, tests)
    }

    /// Does `name`, read as `kind`, resolve to something?
    fn resolves(&self, ctx: &WorkspaceCtx<'_>, kind: NameKind, name: &str, tests: bool) -> bool {
        let shipped = |m: &HashMap<&str, bool>| m.get(name).is_some_and(|s| tests || *s);
        match kind {
            NameKind::Words | NameKind::Alternatives | NameKind::Prose => shipped(&self.used),
            NameKind::Feature => globset::Glob::new(name).is_ok_and(|g| {
                let g = g.compile_matcher();
                self.features.iter().any(|f| g.is_match(f))
            }),
            NameKind::Instance => self.instances.contains(name),
            NameKind::Path => exists(ctx, name),
            NameKind::Type if shipped(&self.imports) => true,
            _ => self.definition(kind, name, tests).is_some(),
        }
    }
}

/// Is `path` a file or directory of the workspace (on disk, or in memory)?
fn exists(ctx: &WorkspaceCtx<'_>, path: &str) -> bool {
    let below = format!("{path}/");
    (!ctx.ws.root.as_os_str().is_empty() && ctx.ws.root.join(path).exists())
        || ctx
            .ws
            .virtual_files
            .keys()
            .any(|f| f == path || f.starts_with(&below))
}

/// The separate names one entry holds: the words of a pattern, else the entry itself.
fn parts(u: &NameUse) -> Vec<&str> {
    match u.kind {
        NameKind::Words => words(&u.text).collect(),
        NameKind::Alternatives => alternatives(&u.text),
        NameKind::Prose => prose(&u.text).into_iter().flat_map(words).collect(),
        // A glob is a class of names, which may well be empty.
        _ if u.kind != NameKind::Feature && u.text.contains(['*', '?', '[']) => Vec::new(),
        _ => vec![&u.text],
    }
}

/// How many entries of one key hold names, how many are live, and how many must stay absent.
#[derive(Default)]
struct Count {
    all: usize,
    live: usize,
    absent: usize,
}

/// One instance's findings, each placed at the config entry it is about.
struct Report<'a> {
    id: &'a str,
    file: Option<String>,
    text: Option<String>,
    out: &'a mut Vec<Diagnostic>,
}

impl<'a> Report<'a> {
    fn of(ctx: &WorkspaceCtx<'_>, i: &'a InstanceNames, out: &'a mut Vec<Diagnostic>) -> Self {
        Self {
            id: &i.id,
            file: i.file.as_ref().map(|p| config_path_shown(&ctx.ws.root, p)),
            text: i
                .file
                .as_ref()
                .and_then(|p| std::fs::read_to_string(p).ok()),
            out,
        }
    }

    fn push(&mut self, entry: &str, message: &str, help: &str) {
        let message = format!("`{}`: {message}", self.id);
        let d = match &self.file {
            Some(f) => {
                let line = self
                    .text
                    .as_deref()
                    .map_or(0, |t| entry_line(t, self.id, entry));
                Diagnostic::at(f, line, 0, message)
            }
            None => Diagnostic::workspace(message),
        };
        self.out.push(d.help(help));
    }
}

/// Why the listed name `name`, read as `kind`, is not absent; `None` when it is.
fn present(
    ctx: &WorkspaceCtx<'_>,
    tree: &Tree<'_>,
    kind: NameKind,
    name: &str,
    tests: bool,
) -> Option<String> {
    match tree.definition(kind, name, tests) {
        Some(d) => Some(format!("{}:{} defines it", d.file, d.line)),
        None if kind == NameKind::Feature && tree.resolves(ctx, kind, name, tests) => {
            Some("a crate declares that feature".to_string())
        }
        None => None,
    }
}

fn judge(ctx: &WorkspaceCtx<'_>, tree: &Tree<'_>, i: &InstanceNames, out: &mut Vec<Diagnostic>) {
    let mut r = Report::of(ctx, i, out);
    let Some(uses) = &i.uses else {
        r.push(
            &i.kind,
            &format!(
                "rule `{}` never said which of its parameters hold names",
                i.kind
            ),
            "register it with `RuleRegistry::register_with_names`",
        );
        return;
    };
    let absent: BTreeSet<&str> = i.absent.iter().map(String::as_str).collect();
    let mut hit: BTreeSet<&str> = BTreeSet::new();
    let mut counts: BTreeMap<&str, Count> = BTreeMap::new();
    let mut dead: Vec<(&NameUse, &str)> = Vec::new();
    for u in uses {
        let ps = parts(u);
        if ps.is_empty() {
            continue;
        }
        let (mut gone, mut banned) = (false, false);
        for p in ps {
            if let Some(a) = absent.get(p).or_else(|| absent.get(u.text.as_str())) {
                banned = true;
                if hit.insert(a)
                    && let Some(why) = present(ctx, tree, u.kind, p, i.tests)
                {
                    r.push(
                        a,
                        &format!("`{p}` must stay absent (`absent`), and {why}"),
                        "delete the new item, or, when it belongs in the workspace, delete the `absent` entry",
                    );
                }
            } else if !tree.resolves(ctx, u.kind, p, i.tests) {
                gone = true;
                if !dead.iter().any(|(v, q)| v.key == u.key && *q == p) {
                    dead.push((u, p));
                }
            }
        }
        let c = counts.entry(u.key).or_default();
        c.all += 1;
        match (gone, banned) {
            (true, _) => {}
            (false, true) => c.absent += 1,
            (false, false) => c.live += 1,
        }
    }
    for (u, p) in dead {
        let c = &counts[u.key];
        let nothing = if c.live + c.absent == 0 && u.kind != NameKind::Prose {
            ", so the rule guards nothing with this key"
        } else {
            ""
        };
        r.push(
            &u.text,
            &format!(
                "`{}` names `{p}`, which {} ({} of {} names of this key live{nothing})",
                u.key,
                missing(u.kind),
                c.live,
                c.all,
            ),
            "write the name that took its place, or delete the entry (the whole instance, when nothing is left to \
             guard); a name no item may define goes into the instance's `absent` list",
        );
    }
    for a in absent.difference(&hit) {
        r.push(
            a,
            &format!("its `absent` list names `{a}`, which the instance does not use"),
            "delete the entry",
        );
    }
}

/// What a dead name of kind `k` lacks.
const fn missing(k: NameKind) -> &'static str {
    match k {
        NameKind::Fn => "no function defines",
        NameKind::Type => "is no type of the workspace",
        NameKind::Item => "no item defines",
        NameKind::Const => "no const defines",
        NameKind::Module => "is no module",
        NameKind::Field => "is no field",
        NameKind::Site => "no parameter, field or alias has",
        NameKind::Feature => "no crate declares as a feature",
        NameKind::Instance => "is no enabled rule instance or kind of one",
        NameKind::Path => "is no file or directory",
        NameKind::Words | NameKind::Alternatives | NameKind::Prose => "is nowhere in the code",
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
        let asked: HashSet<&str> = ctx
            .instances
            .iter()
            .flat_map(|i| i.uses.iter().flatten())
            .flat_map(parts)
            .collect();
        let tree = Tree::of(ctx, &asked);
        for i in ctx.instances {
            judge(ctx, &tree, i, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{AstConfig, AstRule, RuleRegistry, RunOptions, Workspace, run};

    const LIB: &str = "a/src/lib.rs";
    const NONE: [&str; 0] = [];
    const SRC: &str = "verus! {\n\
        pub spec fn served(x: u64) -> bool { x > 0 }\n\
        pub struct Token { n: u64 }\n\
        impl Token { pub fn mint(slot: u64) -> Token { Token { n: slot } } }\n\
        pub trait Backend { fn fill(&self); }\n\
        const PROOF: u64 = 1;\n}\n\
        #[cfg(test)]\nmod tests { fn only_here() {} struct Fake; }\n";

    /// The messages of a `rule_names` instance beside the instances in `rules`.
    fn found(rules: &str, src: &str) -> Vec<String> {
        found_in(&RuleRegistry::with_builtins(), rules, src)
    }

    fn found_in(registry: &RuleRegistry, rules: &str, src: &str) -> Vec<String> {
        let cfg = AstConfig::from_toml(&format!(
            "{rules}\n[ast.rules.rule-names]\nkind = \"rule_names\"\n"
        ))
        .unwrap();
        let manifest = "[package]\nname = \"a\"\n[features]\nmutant = []\nmut-one = []\n";
        let ws = Workspace::from_memory(&[(LIB, src), ("a/Cargo.toml", manifest)], &cfg.test_files)
            .unwrap();
        let opts = RunOptions {
            rules: vec!["rule-names".to_string()],
            ..RunOptions::default()
        };
        let d = run(&ws, &cfg, registry, &opts).unwrap().diagnostics;
        d.into_iter().map(|d| d.message).collect()
    }

    fn ensures(forbid: &str, more: &str) -> String {
        format!(
            "[ast.rules.trusted-ensures]\nkind = \"forbid_path_in_external_body_ensures\"\nforbid = {forbid}\n{more}\n"
        )
    }

    #[test]
    fn a_placeholder_of_a_pattern_is_no_name_of_the_code() {
        let of = |text| super::words(text).collect::<Vec<_>>();
        assert_eq!(of("gpus == $NONZERO"), ["gpus"]);
        assert_eq!(of("f($CONST, SIZE)"), ["f", "SIZE"]);
        assert_eq!(of("$t::assume_new"), ["t", "assume_new"]);
    }

    #[test]
    fn a_live_rule_passes() {
        let rules = "[ast]\ntest_features = [\"a/mutant\"]\n".to_string()
            + &ensures("[\"served\", \"claims::served\"]", "")
            + "[ast.rules.caps]\nkind = \"capability_hygiene\"\ntracked_types = [\"Token\"]\n\
               [ast.rules.mint]\nkind = \"restricted_constructors\"\nconstructors = [\n\
               { name = \"Token::mint\", type = \"Token\", function = \"mint\" }, { name = \"Backend::fill\", function = \"fill\" }]\n\
               [ast.rules.words]\nkind = \"tcb_boundary\"\nforbid = [\"Backend for\"]\nreason = \"see `served` and Token::mint\"\n\
               [ast.rules.order]\nkind = \"crate_hygiene\"\nforbid_identifiers = { pattern = '^(served|mint)$' }\n\
               [ast.rules.vocabulary]\nkind = \"crate_hygiene\"\nforbid_identifiers = { pattern = '(^|_)(vendor|model)(_|$)' }\n\
               [ast.rules.ids]\nkind = \"forbid_type_pattern\"\npatterns = [\"u64\"]\nnames = [\"slot\", \"*_id\"]\n\
               [ast.rules.reasons]\nkind = \"allow_reason_items\"\nrules = [\"caps\", \"tcb_boundary\"]\nnames = [\"hole_*\"]\n\
               [ast.rules.cfgs]\nkind = \"ghost_cfg_allowlist\"\nguard_features = [\"mut-*\", \"mutant\"]\n\
               [ast.rules.premises]\nkind = \"declared_premises\"\nname = \"PROOF\"\nledger = [\"L.md\"]\nrow_patterns = [\"(x)\"]\n";
        assert_eq!(found(&rules, SRC), NONE);
    }

    #[test]
    fn a_dead_name_is_named_with_the_live_count() {
        let got = found(&ensures("[\"served\", \"step_done\"]", ""), SRC);
        assert_eq!(
            got,
            [
                "`trusted-ensures`: `forbid` names `step_done`, which no item defines (1 of 2 names of this key live)"
            ]
        );
    }

    #[test]
    fn a_rule_with_only_dead_names_guards_nothing() {
        let got = found(&ensures("[\"served_ok\", \"step_done\"]", ""), SRC);
        assert_eq!(got.len(), 2, "{got:?}");
        assert!(
            got.iter().all(|m| m.ends_with(
                "(0 of 2 names of this key live, so the rule guards nothing with this key)"
            )),
            "{got:?}"
        );
    }

    #[test]
    fn each_kind_of_name_is_read_as_its_rule_reads_it() {
        // A function's name is no type, an owner without the function is no constructor, a definition in test code is
        // none for a rule that skips test code.
        let rules = "[ast]\ntest_features = [\"b/mutant\"]\n\
             [ast.rules.caps]\nkind = \"capability_hygiene\"\ntracked_types = [\"mint\", \"Fake\"]\n\
             [ast.rules.mint]\nkind = \"restricted_constructors\"\nconstructors = [{ name = \"Backend::mint\", function = \"only_here\" }]\n\
             [ast.rules.words]\nkind = \"tcb_boundary\"\nforbid = [\"MappedStore for\"]\nreason = \"use `Gone` or Token::lost\"\n\
             [ast.rules.order]\nkind = \"crate_hygiene\"\nforbid_identifiers = { pattern = '^(served|lost_a)$' }\n\
             [ast.rules.ids]\nkind = \"forbid_type_pattern\"\npatterns = [\"u64\"]\nnames = [\"slot\", \"rank\"]\n\
             [ast.rules.reasons]\nkind = \"allow_reason_items\"\nrules = [\"proof-reachable\"]\nnames = [\"hole_*\"]\n\
             [ast.rules.cfgs]\nkind = \"ghost_cfg_allowlist\"\nguard_features = [\"planted-*\", \"mutant\"]\n\
             [ast.rules.premises]\nkind = \"declared_premises\"\nname = \"Token\"\nledger = [\"L.md\"]\nrow_patterns = [\"(x)\"]\n";
        let got = found(rules, SRC);
        let has = |a: &str, b: &str| {
            assert!(
                got.iter()
                    .any(|m| m.starts_with(&format!("`{a}`: ")) && m.contains(b)),
                "{a} {b}: {got:#?}"
            );
        };
        has(
            "ast",
            "names `b/mutant`, which no crate declares as a feature",
        );
        has("caps", "names `mint`, which is no type");
        has("caps", "names `Fake`, which is no type");
        has("mint", "`constructors[].name` names `Backend::mint`");
        has("mint", "`constructors[].function` names `only_here`");
        has("words", "names `MappedStore`");
        has("words", "`reason` names `Gone`");
        has("words", "`reason` names `lost`");
        has(
            "order",
            "names `lost_a`, which is nowhere in the code (0 of 1",
        );
        has(
            "ids",
            "names `rank`, which no parameter, field or alias has (1 of 2",
        );
        has(
            "reasons",
            "names `proof-reachable`, which is no enabled rule instance",
        );
        has("cfgs", "names `planted-*`");
        has("premises", "names `Token`, which no const defines");
        assert_eq!(got.len(), 13, "{got:#?}");
    }

    #[test]
    fn a_rule_that_judges_test_code_may_name_what_only_tests_define() {
        assert_eq!(
            found(&ensures("[\"only_here\"]", "tests = true"), SRC),
            NONE
        );
        assert_eq!(found(&ensures("[\"only_here\"]", ""), SRC).len(), 1);
    }

    #[test]
    fn an_absent_name_passes_and_is_refused_once_it_appears() {
        let rules = ensures("[\"served\", \"step_done\"]", "absent = [\"step_done\"]");
        assert!(found(&rules, SRC).is_empty(), "{:?}", found(&rules, SRC));
        let back = format!("{SRC}\nverus! {{ spec fn step_done() -> bool {{ true }} }}\n");
        assert_eq!(
            found(&rules, &back),
            [
                "`trusted-ensures`: `step_done` must stay absent (`absent`), and a/src/lib.rs:11 defines it"
            ]
        );
        // A word of a pattern, and a rule that names only absent things, count the same.
        let word = "[ast.rules.old]\nkind = \"quarantined_syntax\"\npatterns = [\"fn as_slice\"]\nabsent = [\"as_slice\"]\n";
        assert_eq!(found(word, SRC), NONE);
        assert_eq!(found(word, "impl T { fn as_slice(&self) {} }").len(), 1);
    }

    #[test]
    fn the_cfg_of_planted_controls_must_be_code() {
        let rules = "[ast.rules.run]\nkind = \"planted_controls_reached\"\ncfg_key = \"coral_mut\"\nfeatures = []\ndev_features = [\"mutant\"]\n\
                     [ast.rules.form]\nkind = \"paired_cfg\"\nkey = \"coral_mut\"\nwith = 'feature = \"mutant\"'\nvalues = \"mut-[a-z]+\"\n";
        let src = format!(
            "{SRC}#[cfg(all(feature = \"mutant\", coral_mut = \"mut-a\"))]\nfn planted() {{}}\n"
        );
        assert_eq!(found(rules, &src), NONE);
        let got = found(&rules.replace("coral_mut", "coral_mutt"), &src);
        assert!(
            got.len() == 2
                && got[0].contains("`key` names `coral_mutt`, which is nowhere in the code")
                && got[1].contains("`cfg_key` names `coral_mutt`, which is nowhere in the code"),
            "{got:#?}"
        );
    }

    #[test]
    fn an_absent_entry_the_rule_does_not_use_is_refused() {
        let got = found(&ensures("[\"served\"]", "absent = [\"step_done\"]"), SRC);
        assert_eq!(
            got,
            [
                "`trusted-ensures`: its `absent` list names `step_done`, which the instance does not use"
            ]
        );
    }

    #[test]
    fn a_type_from_a_library_is_live_where_it_is_imported() {
        let rules =
            "[ast.rules.caps]\nkind = \"capability_hygiene\"\ntracked_types = [\"GhostVarAuth\"]\n";
        assert_eq!(found(rules, SRC).len(), 1);
        let with = format!("use vstd::resource::ghost_var::{{GhostVar, GhostVarAuth}};\n{SRC}");
        assert_eq!(found(rules, &with), NONE);
    }

    #[test]
    fn a_rule_that_never_declared_its_names_is_refused() {
        struct Quiet;
        impl AstRule for Quiet {
            fn id(&self) -> &'static str {
                "quiet"
            }
        }
        let mut r = RuleRegistry::with_builtins();
        r.register("quiet", "says nothing", |_| Ok(Box::new(Quiet)));
        let got = found_in(&r, "[ast.rules.quiet]\n", SRC);
        assert_eq!(
            got,
            ["`quiet`: rule `quiet` never said which of its parameters hold names"]
        );
        r.register_with_names("quiet", "says so", |_| Ok(Box::new(Quiet)), &[]);
        assert_eq!(found_in(&r, "[ast.rules.quiet]\n", SRC), NONE);
    }

    /// A key misspelled in a rule's `NAMES` would read nothing: each key's last segment is a parameter in its source.
    #[test]
    fn every_declared_key_is_a_parameter_of_its_rule() {
        let r = RuleRegistry::with_builtins();
        for (id, _) in r.list() {
            let dir = format!("{}/src/rules/{id}", env!("CARGO_MANIFEST_DIR"));
            let src = std::fs::read_to_string(format!("{dir}.rs"))
                .or_else(|_| std::fs::read_to_string(format!("{dir}/mod.rs")))
                .unwrap();
            for n in r
                .names(id)
                .expect("every built-in rule says which parameters hold names")
            {
                for seg in n
                    .key
                    .split('.')
                    .map(|s| s.trim_end_matches("[]").trim_end_matches("{}"))
                {
                    let ok = src.contains(&format!("{seg}: "))
                        || src.contains(&format!("rename = \"{seg}\""));
                    assert!(ok, "{id}: `{seg}` of `{}` is no parameter", n.key);
                }
            }
        }
    }
}
