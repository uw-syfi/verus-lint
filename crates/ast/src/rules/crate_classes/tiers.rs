//! The `tiers` table of `crate_classes`: which crate may use which, and what a verified crate may not hold.

use crate::diag::Diagnostic;
use crate::manifest::{Source, dependencies, read, resolve, under};
use crate::modules::Place;
use crate::parse::FnMode;
use crate::pattern::Pattern;
use crate::rules::data_only_crates;
use crate::rules::planted_controls_reached::plain_code;
use crate::rules::tcb_boundary::owner;
use crate::workspace::{CrateInfo, WorkspaceCtx};
use anyhow::{Result, bail};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use toml::{Table, Value};

/// What no verified crate holds.
const TRUSTED_WORDS: [&str; 2] = ["external_body", "unsafe"];

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Tiers {
    /// Packages and crate directories that every crate may use.
    #[serde(default)]
    ground: Vec<String>,
    /// The config file with the `data_only_crates` instance; every crate may use the crates it judges.
    data: Option<String>,
    /// Directories of the verified crates that pick a trusted one.
    #[serde(default)]
    assembly: Vec<String>,
    /// By directory, the outside packages a trusted or an assembly crate may use.
    #[serde(default)]
    outside: BTreeMap<String, Vec<String>>,
    /// What breaks the rule today.
    #[serde(default)]
    exceptions: Vec<Exception>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Exception {
    #[serde(rename = "crate")]
    krate: Option<String>,
    uses: Option<String>,
    item: Option<String>,
    has: Option<String>,
    /// The code lines that an excepted `external_body` function is trusted with ([`plain_code`]): this many, neither more nor fewer.
    lines: Option<usize>,
    until: String,
}

/// A breach, and what an entry of `exceptions` names: a crate's directory with what it uses, or an item
/// (`<file>::<item>`) with the word it holds.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Breach {
    Edge(String, String),
    Item(String, String),
}

impl Breach {
    fn name(&self) -> String {
        match self {
            Self::Edge(c, u) => format!("`{c}` uses `{u}`"),
            Self::Item(i, w) => format!("`{i}` has `{w}`"),
        }
    }
}

impl Exception {
    fn breach(&self) -> Result<Breach> {
        let what = match (&self.krate, &self.uses, &self.item, &self.has) {
            (Some(c), Some(u), None, None) => Breach::Edge(c.clone(), u.clone()),
            (None, None, Some(i), Some(w)) => Breach::Item(i.clone(), w.clone()),
            _ => bail!("an exception holds `crate` and `uses`, or `item` and `has`: {self:?}"),
        };
        if self.lines.is_some() && !matches!(&what, Breach::Item(_, w) if w == TRUSTED_WORDS[0]) {
            bail!(
                "exception {}: `lines` counts the code of an `external_body` function",
                what.name()
            );
        }
        if self.until.trim().is_empty() {
            bail!(
                "exception {}: `until` names no task that removes it",
                what.name()
            );
        }
        Ok(what)
    }
}

/// What a crate may do, and who may use it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tier {
    Ground,
    Data,
    Verified,
    Assembly,
    Trusted,
    Proposer,
    Shell,
}

impl Tier {
    /// With its article.
    const fn word(self) -> &'static str {
        match self {
            Self::Ground => "a ground crate",
            Self::Data => "a data crate",
            Self::Verified => "a verified crate",
            Self::Assembly => "an assembly crate",
            Self::Trusted => "a trusted crate",
            Self::Proposer => "a proposer",
            Self::Shell => "a shell",
        }
    }

    /// May a crate of this tier use one of tier `to`?
    const fn may_use(self, to: Self) -> bool {
        match to {
            Self::Ground | Self::Data | Self::Verified => true,
            Self::Assembly | Self::Trusted => matches!(self, Self::Assembly | Self::Trusted),
            Self::Proposer | Self::Shell => false,
        }
    }
}

/// `entry` is a glob, so it names no one crate.
fn is_glob(entry: &str) -> bool {
    entry.contains(['*', '?', '[', ']', '{', '}'])
}

/// `path` of a target's table.
fn path(target: &Value) -> Option<&str> {
    target.get("path").and_then(Value::as_str)
}

/// The files the manifest `doc` names as the root of a library, a program or the build script, each with its key.
fn targets(doc: &Table) -> Vec<(&'static str, &str)> {
    let lib = doc.get("lib").and_then(path).map(|p| ("[lib] path", p));
    let bins = doc.get("bin").and_then(Value::as_array);
    let bins = bins.into_iter().flatten().filter_map(path);
    let build = doc.get("package").and_then(|p| p.get("build"));
    let build = build.and_then(Value::as_str).map(|p| ("package.build", p));
    let bins = bins.map(|p| ("[[bin]] path", p));
    lib.into_iter().chain(bins).chain(build).collect()
}

/// One run over a workspace.
struct Run<'a> {
    t: &'a Tiers,
    ctx: &'a WorkspaceCtx<'a>,
    class: &'a dyn Fn(&CrateInfo) -> Option<&'static str>,
    data: GlobSet,
    /// Files that only a test build compiles.
    tests: BTreeSet<&'a str>,
    /// Each breach with its message, in the order found.
    breaches: Vec<(Breach, String)>,
    /// Entries of `ground` a crate uses.
    ground: BTreeSet<&'a str>,
    /// The assembly crates that use a trusted or another assembly crate.
    picks: BTreeSet<&'a str>,
    /// Entries of `outside` that are used: crate and package.
    outside: BTreeSet<(&'a str, &'a str)>,
    /// What else is wrong, each with its fix.
    other: Vec<(String, &'static str)>,
}

const EDGE_HELP: &str = "a verified crate uses verified, ground and data crates only; a trusted or an assembly crate \
    also trusted and assembly ones and the outside packages `outside` lists for it; none of them uses a proposer or a \
    shell. Move the code to the side it belongs on";
const ITEM_HELP: &str =
    "a verified crate holds no trusted item: prove it, or move it into a trusted crate";
const STALE_HELP: &str = "delete the entry, or correct it";
const MORE_HELP: &str = "nothing checks this code, so it only shrinks until the task that removes it: move what is new behind a check, or take \
    as much out";
const LOWER_HELP: &str = "write this number into the entry's `lines`: it only falls";

impl Tiers {
    /// Refuse a config whose exceptions say nothing definite.
    pub(super) fn validate(&self) -> Result<()> {
        self.exceptions
            .iter()
            .try_for_each(|e| e.breach().map(drop))
    }

    /// Judge every crate; `class` gives the one class of a crate.
    pub(super) fn check(
        &self,
        ctx: &WorkspaceCtx<'_>,
        class: &dyn Fn(&CrateInfo) -> Option<&'static str>,
        out: &mut Vec<Diagnostic>,
    ) {
        let mut other = Vec::new();
        let data = self.data.as_ref().map_or_else(
            || Ok(GlobSet::empty()),
            |f| data_only_crates::crates_of(ctx, f),
        );
        let data = data.unwrap_or_else(|e| {
            other.push((format!("tiers.data: {e}"), STALE_HELP));
            GlobSet::empty()
        });
        let mut run = Run {
            t: self,
            ctx,
            class,
            data,
            tests: ctx.ws.cfg_test_module_files(),
            breaches: Vec::new(),
            ground: BTreeSet::new(),
            picks: BTreeSet::new(),
            outside: BTreeSet::new(),
            other,
        };
        for c in ctx.crates() {
            run.judge(c);
        }
        run.entries();
        run.exceptions();
        let Run {
            breaches, other, ..
        } = run;
        out.extend(breaches.into_iter().map(|(b, m)| {
            Diagnostic::workspace(m).help(match b {
                Breach::Edge(..) => EDGE_HELP,
                Breach::Item(..) => ITEM_HELP,
            })
        }));
        out.extend(
            other
                .into_iter()
                .map(|(m, h)| Diagnostic::workspace(m).help(h)),
        );
    }
}

impl<'a> Run<'a> {
    /// The tier of `c`; `None` for a crate that is in no class or in several.
    fn tier(&self, c: &CrateInfo) -> Option<Tier> {
        if self.t.ground.contains(&c.dir) {
            return Some(Tier::Ground);
        }
        if self.data.is_match(&c.dir) {
            return Some(Tier::Data);
        }
        Some(match (self.class)(c)? {
            "verified" if self.t.assembly.contains(&c.dir) => Tier::Assembly,
            "verified" => Tier::Verified,
            "trusted" => Tier::Trusted,
            "proposer" => Tier::Proposer,
            _ => Tier::Shell,
        })
    }

    fn judge(&mut self, c: &'a CrateInfo) {
        let Some(tier) = self.tier(c) else {
            return; // the class's own finding
        };
        match tier {
            // A data crate has a rule of its own.
            Tier::Data | Tier::Proposer | Tier::Shell => return,
            Tier::Ground => self.no_code(c),
            Tier::Verified | Tier::Assembly | Tier::Trusted => {}
        }
        if (self.class)(c) == Some("verified") {
            self.items(c, tier);
        }
        self.edges(c, tier);
    }

    /// The dependencies of `c`: one breach for each crate or package it may not use, however often it names it.
    fn edges(&mut self, c: &'a CrateInfo, tier: Tier) {
        let ctx = self.ctx;
        let file = under(&c.dir, "Cargo.toml");
        let (doc, root) = match (read(ctx, &file), read(ctx, "Cargo.toml")) {
            (Ok(d), Ok(r)) => (d, r),
            (Err(e), _) | (_, Err(e)) => return self.other.push((e, "repair the manifest")),
        };
        let mut found: BTreeMap<String, (String, Vec<String>)> = BTreeMap::new();
        for d in dependencies(c, &doc, &root).into_iter().filter(|d| !d.dev) {
            let (uses, what) = match &d.source {
                Source::Path(p) => match self.used(c, tier, p) {
                    Some(what) => (p.clone(), what),
                    None => continue,
                },
                Source::Outside => {
                    if let Some(g) = self.t.ground.iter().find(|g| **g == d.package) {
                        self.ground.insert(g);
                        continue;
                    }
                    let listed = self.t.outside.get_key_value(&c.dir);
                    let listed =
                        listed.and_then(|(k, v)| Some((k, v.iter().find(|p| **p == d.package)?)));
                    if let Some((k, p)) = listed
                        && matches!(tier, Tier::Trusted | Tier::Assembly)
                    {
                        self.outside.insert((k, p));
                        continue;
                    }
                    let what = if matches!(tier, Tier::Trusted | Tier::Assembly) {
                        "an outside package that `outside` does not list for it"
                    } else {
                        "an outside package"
                    };
                    (d.package.clone(), what)
                }
                Source::Unknown => (
                    d.package.clone(),
                    "a package from a place that is not known",
                ),
            };
            let at = format!("[{}] `{}`", d.table, d.name);
            let (_, places) = found
                .entry(uses)
                .or_insert_with(|| (what.to_string(), vec![]));
            places.push(at);
        }
        for (dir, at) in self.mounted(c, &doc) {
            if let Some(what) = self.used(c, tier, &dir) {
                let (_, places) = found
                    .entry(dir)
                    .or_insert_with(|| (what.to_string(), vec![]));
                places.push(at);
            }
        }
        for (uses, (what, places)) in found {
            let m = format!(
                "{file}: `{}` is {} and uses `{uses}`, {what} ({})",
                c.name,
                tier.word(),
                places.join(", ")
            );
            self.breaches.push((Breach::Edge(c.dir.clone(), uses), m));
        }
    }

    /// `c` uses the crate at `dir`: what that is, when it may not.
    fn used(&mut self, c: &'a CrateInfo, tier: Tier, dir: &str) -> Option<&'static str> {
        let Some(to) = self.ctx.crates().iter().find(|c| c.dir == dir) else {
            return Some("a directory that is no crate of the workspace");
        };
        let Some(to) = self.tier(to) else {
            return Some("a crate with no single class");
        };
        match to {
            Tier::Ground => {
                let entry = self.t.ground.iter().find(|g| *g == dir);
                self.ground.extend(entry.map(String::as_str));
            }
            Tier::Trusted | Tier::Assembly => {
                self.picks.insert(&c.dir);
            }
            _ => {}
        }
        (!tier.may_use(to)).then(|| to.word())
    }

    /// The crates whose files `c` compiles as its own, outside test code, each with the place that says so: the `path` of a
    /// library or a program in its manifest `doc`, its build script, or a `#[path]`. No dependency line names them.
    fn mounted(&self, c: &CrateInfo, doc: &Table) -> Vec<(String, String)> {
        let named = targets(doc)
            .into_iter()
            .filter_map(|(key, path)| Some((resolve(&c.dir, path)?, format!("`{key}`"))));
        let mut places = Vec::new();
        let files = self.ctx.crate_files_all(c);
        for f in files.filter(|f| !f.is_test_file && !self.tests.contains(f.path.as_str())) {
            for m in f.mods.iter().filter(|m| m.external && !m.cfg_test) {
                if f.is_test_line(m.line) {
                    continue;
                }
                let files = Place::by_name(&f.path).candidates(m).unwrap_or_default();
                let at = format!("`#[path]` at {}:{}", f.path, m.line);
                places.extend(files.into_iter().map(|file| (file.path, at.clone())));
            }
        }
        let home = |path: &str| {
            let holds = |c: &&CrateInfo| {
                let rest = path.strip_prefix(&c.dir);
                c.dir.is_empty() || rest.is_some_and(|r| r.starts_with('/'))
            };
            let crates = self.ctx.crates().iter().filter(holds);
            crates.max_by_key(|c| c.dir.len()).map(|c| c.dir.clone())
        };
        named
            .chain(places)
            .filter_map(|(path, at)| Some((home(&path)?, at)))
            .filter(|(dir, _)| *dir != c.dir)
            .collect()
    }

    /// Every trusted word in any file of `c`, tests included.
    fn items(&mut self, c: &CrateInfo, tier: Tier) {
        for f in self.ctx.crate_files_all(c) {
            for word in TRUSTED_WORDS {
                let Some(p) = Pattern::new(word) else {
                    continue;
                };
                for i in p.find_in(f, self.ctx.ws.aliases(f)) {
                    let t = &f.tokens[i];
                    let item = owner(f, t).map_or_else(
                        || "(no item)".to_string(),
                        |(name, ty, of)| match ty.or(of) {
                            Some(o) => format!("{o}::{name}"),
                            None => name,
                        },
                    );
                    let m = format!(
                        "{}:{}:{}: `{word}` at `{item}`, in `{}`, {}",
                        f.path,
                        t.line,
                        t.col,
                        c.name,
                        tier.word()
                    );
                    self.breaches.push((
                        Breach::Item(format!("{}::{item}", f.path), word.to_string()),
                        m,
                    ));
                }
            }
        }
    }

    /// A ground crate has no executable function: checked code may call one only by a specification it brings.
    fn no_code(&mut self, c: &CrateInfo) {
        if !matches!((self.class)(c), Some("verified" | "trusted")) {
            self.other.push((
                format!(
                    "ground entry `{}`: neither a verified nor a trusted crate",
                    c.dir
                ),
                STALE_HELP,
            ));
        }
        for f in self.ctx.crate_files_all(c) {
            let code = f.fns.iter().filter(|g| {
                g.mode == FnMode::Exec && g.has_body && !f.is_test_file && !f.is_test_line(g.line)
            });
            for g in code {
                self.other.push((
                    format!(
                        "{}:{}:{}: ground crate `{}` has the executable function `{}`",
                        f.path, g.line, g.col, c.name, g.name
                    ),
                    "a ground crate states facts and runs nothing: move the function to a verified crate",
                ));
            }
        }
    }

    /// The entries of `ground`, `assembly` and `outside` that decide nothing.
    fn entries(&mut self) {
        let mut say = |m: String| self.other.push((m, STALE_HELP));
        for g in &self.t.ground {
            if !self.ground.contains(g.as_str()) {
                say(format!(
                    "ground entry `{g}`: no crate this rule judges uses it"
                ));
            }
        }
        let find = |d: &str| self.ctx.crates().iter().find(|c| c.dir == d);
        for (i, a) in self.t.assembly.iter().enumerate() {
            let why = if self.t.assembly[..i].contains(a) {
                "listed twice"
            } else if find(a).and_then(|c| (self.class)(c)) != Some("verified") {
                "not one crate that its manifest makes verified"
            } else if !self.picks.contains(a.as_str()) {
                "uses no trusted crate, so it is a verified crate as any other"
            } else {
                continue;
            };
            say(format!("assembly entry `{a}`: {why}"));
        }
        for (d, packages) in &self.t.outside {
            for p in packages {
                if !self.outside.contains(&(d.as_str(), p.as_str())) {
                    say(format!(
                        "outside entry `{d}`: no trusted or assembly crate there uses the package `{p}`"
                    ));
                }
            }
            if packages.is_empty() {
                say(format!("outside entry `{d}`: lists no package"));
            }
        }
    }

    /// The plain code behind the excepted `external_body` function `item` is as long as its entry `e` says: more lets what nobody checks grow,
    /// and fewer would let it grow back. An item that is no function has none.
    fn lines(&mut self, e: &Exception, item: &str) {
        let place = item.split_once(".rs::");
        let code = place.and_then(|(f, i)| plain_code(self.ctx, &format!("{f}.rs"), i));
        let code = code.unwrap_or_default();
        let n: usize = code.iter().map(|(_, n)| n).sum();
        if e.lines.unwrap_or(0) == n {
            return;
        }
        let said = e
            .lines
            .map_or_else(|| "no `lines`".into(), |l| format!("`lines = {l}`"));
        let each: Vec<String> = code.iter().map(|(f, n)| format!("{f} {n}")).collect();
        let more = e.lines.is_some_and(|l| l < n);
        self.other.push((
            format!(
                "exception `{item}` has {said}, and {n} code lines are trusted there: {}",
                each.join(", ")
            ),
            if more { MORE_HELP } else { LOWER_HELP },
        ));
    }

    /// Take out each breach that an entry of `exceptions` names (one entry, one breach) and report the entries left over.
    fn exceptions(&mut self) {
        for e in &self.t.exceptions {
            let Ok(b) = e.breach() else { continue }; // validate refused it
            if let Some(i) = self.breaches.iter().position(|(x, _)| *x == b) {
                self.breaches.remove(i);
                if let Breach::Item(i, w) = &b
                    && w == TRUSTED_WORDS[0]
                {
                    self.lines(e, i);
                }
                continue;
            }
            let (Breach::Edge(x, y) | Breach::Item(x, y)) = &b;
            let why = if is_glob(x) || is_glob(y) {
                "a glob: an entry names one crate and what it uses, or one item"
            } else {
                "breaks the rule no longer"
            };
            self.other
                .push((format!("exception {}: {why}", b.name()), STALE_HELP));
        }
    }
}
