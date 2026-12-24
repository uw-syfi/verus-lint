//! `unread_mod`: every `mod x;` names a file the lint has read, and every file of a crate is one a `mod` or target names.
//!
//! The lint finds source files by walking each crate's directory; the compiler finds them by following
//! `mod`. A file only the compiler finds is built and verified, and no rule ever looks at it. This rule
//! starts at each crate's root files (its library, binaries, tests, examples, benches and build script),
//! follows every `mod` as rustc does ([`crate::modules`]) and refuses:
//! * a `mod` whose file exists and was not read: it is in a directory the walk does not enter (`target`, `.git`,
//!   a name of `skip_dirs`), behind a symlink, in a crate that is no member of the workspace, outside the
//!   workspace, in no crate's directory, or not named `.rs`;
//! * a `mod` whose file was read and does not parse, or could not be read: rules see at most its tokens;
//! * a `mod` with no file: what a later step writes there is not read either;
//! * a `mod` that a macro writes, or whose `path` attribute the lint cannot settle: its file is not known;
//! * a root file of a crate that was not read;
//! * an `include!`, which brings in a file's code the same way, an import of it and the word inside
//!   a macro, which may call it. An entry of `includes`
//!   lets one `include!` of the file it names pass (repeat it for a second); one that lets none pass is a finding.
//!
//! The other way round it refuses a file of a crate that none of those steps reaches (nor an `include!` with its path
//! written out): the compiler never reads it, so its tests do not run and its proofs are not checked, and neither
//! rustc nor Verus says so. A merge that loses a `mod` line leaves such a file. The finding names the file that should
//! declare it.
//!
//! What it does not see: a `mod` under a `cfg` that is never on counts as reached. A lost `mod` line is silent while another
//! crate root still leads to the file: a test, an example or a second binary may read it with `#[path]`, though the library
//! lacks it now. A file outside every member of the workspace, or in a directory the walk does not enter,
//! was not read and is not judged.
//!
//! It starts from the members of the workspace: that every crate a build uses is one is not this rule's to say.
//! It names no crate, so a new crate is judged like the rest. Set `tests = true`: a test file is compiled as well.
//!
//! ```toml
//! [ast.rules.unread-mod]
//! kind = "unread_mod"
//! tests = true
//! includes = ["server/src/table.rs"]   # its table is written by the build script
//! ```

use crate::diag::Diagnostic;
use crate::modules::{Candidate, Place, in_macros, normal, parent};
use crate::parse::{ExemptReason, ModDecl, ParsedFile, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{CrateInfo, WorkspaceCtx, is_rs};
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "unread_mod";
/// One-line summary.
pub const SUMMARY: &str = "every `mod x;` names a file the lint has read, and no file is left out";

const HELP: &str =
    "no rule sees that file: put it where the crate's other source files are, as a plain file";
const HELP_DEAD: &str = "neither rustc nor Verus reads this file, so its tests do not run and its proofs are not checked: \
     put the `mod` line back, or delete the file";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    includes: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule { p: params(ID, t)? }))
}

/// The root files of crate `c`: each path the manifest gives, with its key, then what Cargo finds by name.
fn roots(ctx: &WorkspaceCtx<'_>, c: &CrateInfo) -> Vec<(String, String)> {
    let at = |p: &str| {
        if c.dir.is_empty() {
            p.to_string()
        } else {
            format!("{}/{p}", c.dir)
        }
    };
    let mut out = Vec::new();
    let doc: toml::Table = ctx
        .read(&at("Cargo.toml"))
        .and_then(|t| toml::from_str(&t).ok())
        .unwrap_or_default();
    let path = |t: &toml::Value| t.get("path").and_then(toml::Value::as_str).map(&at);
    if let Some(p) = doc.get("lib").and_then(path) {
        out.push((p, "`[lib]`".to_string()));
    }
    let package = |k: &str| doc.get("package").and_then(|p| p.get(k));
    // Cargo looks for a target by name unless `auto..` is off; then only for one the manifest lists.
    let auto = |k: &str| package(k).and_then(toml::Value::as_bool) != Some(false);
    let mut found: Vec<String> = Vec::new();
    let lib = doc.get("lib");
    if lib.map_or_else(|| auto("autolib"), |l| l.get("path").is_none()) {
        found.push("src/lib.rs".into());
    }
    match package("build") {
        Some(toml::Value::String(p)) => out.push((at(p), "`build`".to_string())),
        Some(toml::Value::Boolean(false)) => {}
        _ => found.push("build.rs".into()),
    }
    for (kind, key, dir) in [
        ("bin", "autobins", "src/bin"),
        ("test", "autotests", "tests"),
        ("example", "autoexamples", "examples"),
        ("bench", "autobenches", "benches"),
    ] {
        let all = doc.get(kind).and_then(toml::Value::as_array);
        let all: Vec<&toml::Value> = all.into_iter().flatten().collect();
        let paths = all.iter().copied().filter_map(path);
        out.extend(paths.map(|p| (p, format!("`[[{kind}]]`"))));
        let listed = |name: &str| {
            let named =
                |t: &&toml::Value| t.get("name").and_then(toml::Value::as_str) == Some(name);
            auto(key) || all.iter().any(|t| named(t) && t.get("path").is_none())
        };
        if kind == "bin" && listed(&c.name) {
            found.push("src/main.rs".into());
        }
        for name in ctx.ws.names_in(&at(dir)) {
            if listed(name.trim_end_matches(".rs")) {
                found.push(if is_rs(&name) {
                    format!("{dir}/{name}")
                } else {
                    format!("{dir}/{name}/main.rs")
                });
            }
        }
    }
    let found = found.into_iter().map(|p| at(&p));
    out.extend(
        found
            .filter(|p| ctx.ws.is_file(p))
            .map(|p| (p, "by its place a crate root".into())),
    );
    out
}

const INCLUDE: &str = "`include!` brings in code that no rule reads";
const INCLUDE_WORD: &str =
    "`include` inside a macro, which may call it as `include!`: give another thing another name";

/// Each `include` of `f` that may be the macro, with what is wrong: a call, an import of anything of that name, and
/// the word inside a macro other than `verus!`. A field or method of that name (`x.include`) is none.
fn includes(f: &ParsedFile) -> BTreeMap<(u32, u32), &'static str> {
    let imported = f
        .use_paths
        .iter()
        .filter(|u| u.path.rsplit("::").next() == Some("include"));
    let in_macro = |at: (u32, u32)| {
        f.literal_exempt.iter().any(|x| match &x.why {
            ExemptReason::MacroBody(name) => name != "verus" && x.from < at && at < x.to,
            _ => false,
        })
    };
    let mut out: BTreeMap<_, _> = imported.map(|u| ((u.line, u.col), INCLUDE)).collect();
    let t = &f.tokens;
    for i in (0..t.len()).filter(|&i| t[i].is_ident("include")) {
        let at = (t[i].line, t[i].col);
        let member = i > 0 && t[i - 1].is_punct(".");
        if t.get(i + 1).is_some_and(|x| x.is_punct("!")) {
            out.insert(at, INCLUDE);
        } else if !member && in_macro(at) {
            out.insert(at, INCLUDE_WORD);
        }
    }
    out
}

/// The paths `f` hands to `include!` as one string: rustc reads each from the directory of `f`, and the modules of
/// that file from its own.
fn included(f: &ParsedFile) -> Vec<String> {
    let t = &f.tokens;
    let path = |w: &[crate::parse::Tok]| {
        let call = w[0].is_ident("include") && w[1].is_punct("!") && w[2].kind == TokKind::Open;
        let text = w[3].text.trim_start_matches('r').trim_matches('#');
        let text = text.strip_prefix('"')?.strip_suffix('"')?;
        (call && w[3].kind == TokKind::Literal).then(|| match parent(&f.path) {
            "" => text.to_string(),
            d => format!("{d}/{text}"),
        })
    };
    t.windows(4).filter_map(path).collect()
}

struct Walk<'a, 'c> {
    ctx: &'c WorkspaceCtx<'a>,
    index: BTreeMap<&'a str, usize>,
    seen: BTreeSet<(usize, Place)>,
    out: &'c mut Vec<Diagnostic>,
}

impl<'a> Walk<'a, '_> {
    /// Judge every `mod` that file `i`, reached as `place`, leads to.
    fn follow(&mut self, i: usize, place: Place) {
        let ws = self.ctx.ws;
        let mut todo = vec![(i, place)];
        while let Some((i, place)) = todo.pop() {
            if !self.seen.insert((i, place.clone())) {
                continue;
            }
            let f = &ws.files[i];
            for m in f.mods.iter().filter(|m| m.external && !m.in_macro) {
                for (g, place) in self.files_of(f, m, &place) {
                    todo.push((self.index[g.path.as_str()], place));
                }
            }
            for opened in included(f) {
                let path = normal(&opened);
                if let Some(g) = ws.file_opened(&opened, &path) {
                    todo.push((self.index[g.path.as_str()], Place::root(&path)));
                }
            }
        }
    }

    /// The files of `mod m;` that were read; a finding for each that was not.
    fn files_of(
        &mut self,
        f: &ParsedFile,
        m: &ModDecl,
        place: &Place,
    ) -> Vec<(&'a ParsedFile, Place)> {
        let ws = self.ctx.ws;
        let Some(all) = place.candidates(m) else {
            self.say(f, m, "its `path` attribute is no plain string, or depends on a `cfg` of the module around it");
            return Vec::new();
        };
        // Each file a `path` attribute names must be there; of `x.rs` and `x/mod.rs`, one.
        let named = m.cfg_paths.len() + usize::from(m.path_attr.is_some());
        let mut read = Vec::new();
        let mut found = named > 0;
        let mut missing = Vec::new();
        for (
            n,
            Candidate {
                opened,
                path,
                place,
            },
        ) in all.into_iter().enumerate()
        {
            if let Some(g) = ws.file_opened(&opened, &path) {
                if let Some(e) = &g.parse_error {
                    self.say(f, m, &format!("its file `{path}` does not parse ({e})"));
                }
                read.push((g, place));
                found = true;
            } else if ws.is_file(&opened) {
                let why = ws.why_unread(&opened, &path);
                self.say(
                    f,
                    m,
                    &format!("the lint did not read its file `{path}`: {why}"),
                );
                found = true;
            } else if n < named {
                self.say(f, m, &format!("no file at `{path}`"));
            } else {
                missing.push(format!("`{path}`"));
            }
        }
        if !found {
            self.say(f, m, &format!("no file at {}", missing.join(" or ")));
        }
        read
    }

    /// Where file `path`, which nothing reaches, should have been named.
    fn missing(&self, path: &str) -> String {
        let files = &self.ctx.ws.files;
        let at = path.strip_suffix("/mod.rs");
        let at = at.unwrap_or_else(|| path.trim_end_matches(".rs"));
        let (dir, name) = at.rsplit_once('/').unwrap_or(("", at));
        let holds = |f: &ParsedFile, p: &Place| {
            let inner = f.mods.iter().filter(|m| !m.external && !m.in_macro);
            let mut inner = inner.map(|m| {
                let own = (
                    m.name.trim_start_matches("r#").to_string(),
                    m.path_attr.clone(),
                );
                p.home(&[&m.inline[..], &[own]].concat())
            });
            p.home(&[]) == dir || inner.any(|d| d == dir)
        };
        let named = |f: &ParsedFile| format!("`{}`", f.path);
        // A file whose name says its modules are here comes before one reached from elsewhere by `#[path]`.
        let here: BTreeSet<usize> = self
            .seen
            .iter()
            .filter(|(i, p)| holds(&files[*i], p))
            .map(|(i, _)| *i)
            .collect();
        let usual = |i: &usize| holds(&files[*i], &Place::by_name(&files[*i].path));
        let (usual, other): (Vec<usize>, Vec<usize>) = here.into_iter().partition(usual);
        let owners = if usual.is_empty() { other } else { usual };
        if !owners.is_empty() {
            let owners: Vec<String> = owners.iter().map(|&i| named(&files[i])).collect();
            return format!("no `mod {name};` in {}", owners.join(" or "));
        }
        let looks = files
            .iter()
            .enumerate()
            .find(|(_, f)| f.path != path && holds(f, &Place::by_name(&f.path)));
        match looks {
            None => format!(
                "its parent module has no file: neither `{dir}.rs` nor `{dir}/mod.rs` is there"
            ),
            Some((i, f)) if self.seen.iter().any(|(j, _)| *j == i) => format!(
                "{} is a crate root or named by `#[path]`, so its modules are beside it and not in `{dir}`",
                named(f)
            ),
            Some((_, f)) => format!("its parent module {} is not reached either", named(f)),
        }
    }

    fn say(&mut self, f: &ParsedFile, m: &ModDecl, why: &str) {
        if self.ctx.in_scope(f) {
            let around = m.inline.iter().map(|(n, _)| n.as_str());
            let name: Vec<&str> = around.chain([m.name.as_str()]).collect();
            let what = format!("`mod {}`: {why}", name.join("::"));
            self.out.push(Diagnostic::at(&f.path, m.line, m.col, what));
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_file(&self, f: &ParsedFile, _ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if f.parse_error.is_some() {
            return; // an error of its own, and its `mod`s are not known
        }
        let help = self.p.help.as_deref().unwrap_or(HELP);
        out.extend(in_macros(f).into_iter().map(|(line, col)| {
            let what = "`mod` inside a macro: its file is known only once the macro is expanded";
            Diagnostic::at(&f.path, line, col, what).help(help)
        }));
        let free = self.p.includes.iter().filter(|p| **p == f.path).count();
        out.extend(
            includes(f)
                .into_iter()
                .skip(free)
                .map(|((line, col), what)| Diagnostic::at(&f.path, line, col, what).help(help)),
        );
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let files = &ctx.ws.files;
        let start = out.len();
        let mut w = Walk {
            ctx,
            index: files
                .iter()
                .enumerate()
                .map(|(i, f)| (f.path.as_str(), i))
                .collect(),
            seen: BTreeSet::new(),
            out,
        };
        for c in ctx.crates() {
            // A crate the instance judges no file of is walked all the same: it may name another crate's file.
            let judged = c.files.is_empty() || ctx.crate_files(c).next().is_some();
            for (opened, what) in roots(ctx, c) {
                let path = normal(&opened);
                if let Some(f) = ctx.ws.file_opened(&opened, &path) {
                    w.follow(w.index[f.path.as_str()], Place::root(&path));
                } else if judged {
                    let why = if ctx.ws.is_file(&opened) {
                        ctx.ws.why_unread(&opened, &path)
                    } else {
                        "there is no such file".into()
                    };
                    let manifest = normal(&format!("{}/Cargo.toml", c.dir))
                        .trim_start_matches('/')
                        .to_string();
                    let what = format!(
                        "the lint did not read `{path}` ({what} of `{}`): {why}",
                        c.name
                    );
                    w.out.push(Diagnostic::at(&manifest, 0, 0, what));
                }
            }
        }
        let reached: BTreeSet<usize> = w.seen.iter().map(|(i, _)| *i).collect();
        let dead = (0..files.len()).filter(|i| !reached.contains(i));
        let dead: Vec<Diagnostic> = dead
            .filter(|&i| ctx.in_scope(&files[i]))
            .map(|i| {
                let why = w.missing(&files[i].path);
                let what =
                    format!("no crate root leads to this file, so it is not compiled: {why}");
                Diagnostic::at(&files[i].path, 1, 1, what).help(HELP_DEAD)
            })
            .collect();
        let unused = self.p.includes.iter().filter(|p| {
            let used = ctx
                .files()
                .find(|f| f.path == **p)
                .map_or(0, |f| includes(f).len());
            used < self.p.includes.iter().filter(|q| q == p).count()
        });
        out.extend(unused.map(|p| {
            Diagnostic::workspace(format!(
                "`includes` entry `{p}` lets no `include!` pass: delete it"
            ))
        }));
        let help = self.p.help.as_deref().unwrap_or(HELP);
        for d in &mut out[start..] {
            d.help = Some(help.to_string());
        }
        out.extend(dead);
    }
}
