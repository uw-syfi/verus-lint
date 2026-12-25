//! `no_feature_cfg_in_verus`: no cargo feature selects verified code, inside a `verus!` body or around one.
//!
//! Verus checks one feature set per run. A `#[cfg(..)]`, `#[cfg_attr(..)]` or `cfg!(..)` whose predicate names a cargo
//! feature makes the verified code take another form under that feature: the run that is checked (usually the default
//! features) and the build that ships (for example a release feature, without default features) can then compile
//! different bodies, branches, items or names, and the shipped one may never have been verified. Build modes belong in
//! a value the verified code takes.
//!
//! Two kinds of site are judged, each against its own allow list (`*` at either end of an entry matches any prefix or
//! suffix):
//!
//! * inside a `verus!` body (also spelled by path, `::vstd::prelude::verus!`), every `#[cfg(..)]` and
//!   `#[cfg_attr(..)]` (inner or outer) and `cfg!(..)`: each `feature = "<f>"` its predicate names (inside `not`, `any`
//!   and `all` too; for `cfg_attr`, its predicate and any `cfg` it applies) must match `allow_features` (for example
//!   the planted negative controls' `mut-*`);
//! * around verified code, against `outer_allow_features` (default: `allow_features`; the features the shipped build is
//!   refused, such as a project's development and parked features):
//!   * in a file holding verified code (a `verus!` invocation, or an `include!` of a file holding one), every such site
//!     outside the `verus!` bodies;
//!   * in any other file of a compilation unit holding verified code (a crate root's module tree: `src/lib.rs`,
//!     `src/main.rs`, each `tests/*.rs` and so on; an integration test is its own unit), every `cfg` or `cfg_attr` on a
//!     module holding verified code
//!     (inline, or out of line through `name.rs`, `name/mod.rs`, `#[path]` or a `cfg_attr(.., path = ..)`, nested
//!     modules followed), a module file's own `#![cfg]` when it holds verified code, and every one on a `use`, `type`,
//!     `extern crate` or macro invocation item (an `include!` or a macro expanding to verified code; not
//!     `compile_error!`, which emits nothing), and every site inside a `macro_rules!` body. These choose the names and
//!     modules verified code sees: a `use` swapped under a feature makes a verified caller call another function.
//!
//! A crate's default features (its manifest's `[features] default`, with the features they turn on) are on in the run
//! that is checked and off in a build without default features, so a default feature never selects verified code by
//! its absence: one named under `not(..)` is refused at every site even when allowed, and one named inside a `verus!`
//! body at all.
//!
//! Predicates with no feature (`test`, `verus_keep_ghost`, a build script's custom cfg) are judged only when
//! `allow_cfgs` is set: each cfg name a judged predicate reads must then match it. A feature spelled by a macro
//! variable (`feature = $f`) cannot be read and is not judged.
//!
//! ```toml
//! [ast.rules.feature-cfg-in-verus]
//! kind = "no_feature_cfg_in_verus"
//! tests = true
//! allow_features = ["mut-*", "mutant"]
//! outer_allow_features = ["mut-*", "mutant", "dev-*", "parked-*"]
//! allow_cfgs = ["test", "verus_keep_ghost"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::rules::forbid_type_pattern::name_matches;
use crate::workspace::{Workspace, WorkspaceCtx};
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "no_feature_cfg_in_verus";
/// One-line summary.
pub const SUMMARY: &str = "no `cfg`, `cfg_attr` or `cfg!` inside or around verified code names a cargo feature outside \
                           its allow list, or a default feature by its absence";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("allow_features", NameKind::Feature),
    NameParam::new("outer_allow_features", NameKind::Feature),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    allow_features: Vec<String>,
    outer_allow_features: Option<Vec<String>>,
    allow_cfgs: Option<Vec<String>>,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

/// Index of the delimiter closing the group opened at `start`, or `None`.
pub(crate) fn match_delim(toks: &[Tok], start: usize) -> Option<usize> {
    if toks.get(start)?.kind != TokKind::Open {
        return None;
    }
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(start) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Index of the delimiter opening the group closed at `close`, or `None`.
pub(crate) fn match_open(toks: &[Tok], close: usize) -> Option<usize> {
    if toks.get(close)?.kind != TokKind::Close {
        return None;
    }
    let mut depth = 0usize;
    for i in (0..=close).rev() {
        match toks[i].kind {
            TokKind::Close => depth += 1,
            TokKind::Open => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Is `toks[i..]` a `verus!` invocation (the macro's last path segment)?
fn is_verus_at(toks: &[Tok], i: usize) -> bool {
    toks[i].is_ident("verus") && toks.get(i + 1).is_some_and(|t| t.is_punct("!"))
}

/// The token ranges `(open, close)` of every `verus! { .. }` body (any delimiter, any path spelling).
pub(crate) fn verus_bodies(toks: &[Tok]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 2 < toks.len() {
        if is_verus_at(toks, i)
            && let Some(close) = match_delim(toks, i + 2)
        {
            out.push((i + 2, close));
            i = close;
        }
        i += 1;
    }
    out
}

/// Does `toks` hold a `verus!` invocation?
fn holds_verus(toks: &[Tok]) -> bool {
    (0..toks.len()).any(|i| is_verus_at(toks, i))
}

/// The first token of the macro path ending at the identifier at `k` (`::a::b::verus` starts at its leading `::`).
fn path_start(toks: &[Tok], k: usize) -> usize {
    let mut k = k;
    while k >= 2 && toks[k - 1].is_punct(":") && toks[k - 2].is_punct(":") {
        if k >= 3 && toks[k - 3].kind == TokKind::Ident && !toks[k - 3].is_ident("pub") {
            k -= 3;
        } else {
            k -= 2;
            break;
        }
    }
    k
}

/// `toks` split at its top-level commas (empty pieces dropped).
pub(crate) fn split_commas(toks: &[Tok]) -> Vec<&[Tok]> {
    let mut out = Vec::new();
    let (mut depth, mut from) = (0usize, 0usize);
    for (i, t) in toks.iter().enumerate() {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => depth = depth.saturating_sub(1),
            _ if depth == 0 && t.is_punct(",") => {
                if i > from {
                    out.push(&toks[from..i]);
                }
                from = i + 1;
            }
            _ => {}
        }
    }
    if toks.len() > from {
        out.push(&toks[from..]);
    }
    out
}

/// One configuration option a predicate reads: `name` or `name = "value"`, and whether an odd number of `not`s
/// encloses it. `value` is `None` for a bare name or a value that is not a string literal (a macro variable).
struct Atom {
    name: String,
    value: Option<String>,
    negated: bool,
}

/// The atoms of the predicate `toks`, its polarity `negated` so far.
fn pred_atoms(toks: &[Tok], negated: bool, out: &mut Vec<Atom>) {
    let Some(first) = toks.first() else {
        return;
    };
    if first.kind != TokKind::Ident {
        return;
    }
    if (first.is_ident("not") || first.is_ident("any") || first.is_ident("all"))
        && toks.get(1).is_some_and(|t| t.is_punct("("))
        && let Some(close) = match_delim(toks, 1)
    {
        let neg = negated ^ first.is_ident("not");
        for piece in split_commas(&toks[2..close]) {
            pred_atoms(piece, neg, out);
        }
        return;
    }
    let value = (toks.len() >= 3 && toks[1].is_punct("="))
        .then(|| toks[2].str_value().map(str::to_string))
        .flatten();
    out.push(Atom {
        name: first.text.to_string(),
        value,
        negated,
    });
}

/// One feature-selecting site: where it starts, how it is spelled, the atoms its predicate reads (for `cfg_attr`, its
/// predicate's and those of each `cfg` it applies), and the module paths a `cfg_attr` applies (`path = ".."`).
struct Site<'a> {
    at: &'a Tok,
    shape: &'static str,
    atoms: Vec<Atom>,
    paths: Vec<String>,
}

/// The atoms and `path` values of a `cfg_attr`'s arguments `args` (a predicate, then attributes).
fn cfg_attr_args(args: &[Tok], atoms: &mut Vec<Atom>, paths: &mut Vec<String>) {
    let pieces = split_commas(args);
    let Some((pred, attrs)) = pieces.split_first() else {
        return;
    };
    pred_atoms(pred, false, atoms);
    for a in attrs {
        let open = a.get(1).filter(|t| t.is_punct("("));
        let close = open.and_then(|_| match_delim(a, 1));
        match (a.first(), close) {
            (Some(n), Some(c)) if n.is_ident("cfg") => pred_atoms(&a[2..c], false, atoms),
            (Some(n), Some(c)) if n.is_ident("cfg_attr") => cfg_attr_args(&a[2..c], atoms, paths),
            (Some(n), None) if n.is_ident("path") && a.get(1).is_some_and(|t| t.is_punct("=")) => {
                paths.extend(a.get(2).and_then(Tok::str_value).map(str::to_string));
            }
            _ => {}
        }
    }
}

/// The site of a `cfg` (`attr = false`: `cfg!`) or `cfg_attr` whose arguments are `args`.
fn site_of<'a>(at: &'a Tok, shape: &'static str, args: &'a [Tok]) -> Site<'a> {
    let (mut atoms, mut paths) = (Vec::new(), Vec::new());
    if shape == "#[cfg_attr(..)]" {
        cfg_attr_args(args, &mut atoms, &mut paths);
    } else {
        pred_atoms(args, false, &mut atoms);
    }
    Site {
        at,
        shape,
        atoms,
        paths,
    }
}

/// The `cfg` or `cfg_attr` site of the attribute whose `#` is at `h` (outer `#[..]` or inner `#![..]`), if it is one.
fn attr_site(toks: &[Tok], h: usize) -> Option<Site<'_>> {
    let open = if toks.get(h + 1)?.is_punct("!") {
        h + 2
    } else {
        h + 1
    };
    let end = match_delim(toks, open).filter(|_| toks[open].is_punct("["))?;
    let shape = match toks.get(open + 1)? {
        n if n.is_ident("cfg") => "#[cfg(..)]",
        n if n.is_ident("cfg_attr") => "#[cfg_attr(..)]",
        _ => return None,
    };
    let close = match_delim(toks, open + 2).filter(|&c| c < end)?;
    Some(site_of(&toks[h], shape, &toks[open + 3..close]))
}

/// The `#` of each attribute (outer or inner) in `toks[from..to]` that is not inside another attribute, and each
/// `cfg!(..)`'s `cfg`.
fn attr_and_macro_heads(toks: &[Tok], from: usize, to: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = from;
    while i < to {
        let t = &toks[i];
        if t.is_ident("cfg")
            && toks.get(i + 1).is_some_and(|n| n.is_punct("!"))
            && toks.get(i + 2).is_some_and(|n| n.is_punct("("))
        {
            out.push(i);
        } else if t.is_punct("#") {
            let open = if toks.get(i + 1).is_some_and(|n| n.is_punct("!")) {
                i + 2
            } else {
                i + 1
            };
            if toks.get(open).is_some_and(|o| o.is_punct("["))
                && let Some(end) = match_delim(toks, open)
            {
                out.push(i);
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// The site at head `h` ([`attr_and_macro_heads`]).
fn site_at(toks: &[Tok], h: usize) -> Option<Site<'_>> {
    if toks[h].is_ident("cfg") {
        let close = match_delim(toks, h + 2)?;
        return Some(site_of(&toks[h], "cfg!(..)", &toks[h + 3..close]));
    }
    attr_site(toks, h)
}

/// The `#` of each outer attribute right before the item whose first token is at `k`.
fn attrs_before(toks: &[Tok], k: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut k = k;
    while k >= 2 && toks[k - 1].is_punct("]") {
        let Some(open) = match_open(toks, k - 1) else {
            break;
        };
        if open == 0 || !toks[open - 1].is_punct("#") {
            break;
        }
        out.push(open - 1);
        k = open - 1;
    }
    out
}

/// The first token after the run of outer attributes starting at `h`.
fn after_attrs(toks: &[Tok], h: usize) -> usize {
    let mut k = h;
    while toks.get(k).is_some_and(|t| t.is_punct("#"))
        && toks.get(k + 1).is_some_and(|t| t.is_punct("["))
        && let Some(end) = match_delim(toks, k + 1)
    {
        k = end + 1;
    }
    k
}

/// The first token of the item whose keyword is at `k`, its visibility (`pub`, `pub(..)`) included.
fn item_start(toks: &[Tok], k: usize) -> usize {
    if k >= 1 && toks[k - 1].is_ident("pub") {
        return k - 1;
    }
    if k >= 1
        && toks[k - 1].is_punct(")")
        && let Some(o) = match_open(toks, k - 1)
        && o >= 1
        && toks[o - 1].is_ident("pub")
    {
        return o - 1;
    }
    k
}

/// Past the visibility (`pub`, `pub(..)`) at `k`.
fn skip_vis(toks: &[Tok], k: usize) -> usize {
    if !toks.get(k).is_some_and(|t| t.is_ident("pub")) {
        return k;
    }
    if toks.get(k + 1).is_some_and(|t| t.is_punct("("))
        && let Some(c) = match_delim(toks, k + 1)
    {
        return c + 1;
    }
    k + 1
}

/// The `#` of each inner attribute at `toks[from..]` (`#![..]`: a file's or a module body's own).
fn inner_attrs(toks: &[Tok], from: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = from;
    while i + 2 < toks.len()
        && toks[i].is_punct("#")
        && toks[i + 1].is_punct("!")
        && toks[i + 2].is_punct("[")
    {
        let Some(end) = match_delim(toks, i + 2) else {
            break;
        };
        out.push(i);
        i = end + 1;
    }
    out
}

/// `a` joined to `b` with `/` (`b` alone when `a` is empty), `.` and `..` segments resolved.
fn join(a: &str, b: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    for seg in a.split('/').chain(b.split('/')) {
        match seg {
            "" | "." => {}
            ".." => {
                out.pop();
            }
            s => out.push(s),
        }
    }
    out.join("/")
}

/// The directory a file's out-of-line child modules live in: beside a `lib.rs`, `main.rs` or `mod.rs`, else under the
/// file's stem.
fn child_dir(path: &str) -> String {
    let (parent, file) = path.rsplit_once('/').unwrap_or(("", path));
    if matches!(file, "lib.rs" | "main.rs" | "mod.rs") {
        parent.to_string()
    } else {
        join(parent, file.trim_end_matches(".rs"))
    }
}

/// The value of a `#[path = ".."]` among the attributes at `hashes`.
fn path_value(toks: &[Tok], hashes: &[usize]) -> Option<String> {
    hashes.iter().find_map(|&h| {
        let w = toks.get(h + 2..h + 5)?;
        (toks[h + 1].is_punct("[") && w[0].is_ident("path") && w[1].is_punct("="))
            .then(|| w[2].str_value().map(str::to_string))
            .flatten()
    })
}

/// One `mod` item of a file: its keyword, name, attributes, body (inline) or candidate files (out of line).
struct ModItem {
    kw: usize,
    name: String,
    hashes: Vec<usize>,
    body: Option<(usize, usize)>,
    files: Vec<String>,
}

/// The `mod` items of file `f`. An out-of-line module's candidates: its `#[path]` (else `name.rs` and `name/mod.rs`
/// in its directory, nested inline modules included), plus every `cfg_attr(.., path = ..)` it carries.
fn mod_items(f: &ParsedFile) -> Vec<ModItem> {
    let toks = &f.tokens;
    let base = child_dir(&f.path);
    let parent = f.path.rsplit_once('/').map_or("", |(p, _)| p);
    let mut out: Vec<ModItem> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        let (Some(name), Some(next)) = (toks.get(i + 1), toks.get(i + 2)) else {
            break;
        };
        if !t.is_ident("mod") || name.kind != TokKind::Ident {
            continue;
        }
        let hashes = attrs_before(toks, item_start(toks, i));
        let enclosing: Vec<&str> = out
            .iter()
            .filter(|m| m.body.is_some_and(|(a, b)| a < i && i < b))
            .map(|m| m.name.as_str())
            .collect();
        let dir = enclosing.iter().fold(base.clone(), |d, n| join(&d, n));
        let (body, files) = if next.is_punct("{") {
            (match_delim(toks, i + 2).map(|e| (i + 2, e)), Vec::new())
        } else if next.is_punct(";") {
            let rel_base = if enclosing.is_empty() {
                parent.to_string()
            } else {
                dir.clone()
            };
            let mut files: Vec<String> = path_value(toks, &hashes).map_or_else(
                || {
                    vec![
                        join(&dir, &format!("{}.rs", name.text)),
                        join(&dir, &format!("{}/mod.rs", name.text)),
                    ]
                },
                |p| vec![join(&rel_base, &p)],
            );
            for &h in &hashes {
                if let Some(s) = attr_site(toks, h) {
                    files.extend(s.paths.iter().map(|p| join(&rel_base, p)));
                }
            }
            (None, files)
        } else {
            continue;
        };
        out.push(ModItem {
            kw: i,
            name: name.text.to_string(),
            hashes,
            body,
            files,
        });
    }
    out
}

/// The `include!("..")` invocations of `f`: their `include` token and the workspace-relative file each names.
fn includes(f: &ParsedFile) -> Vec<(usize, String)> {
    let toks = &f.tokens;
    let parent = f.path.rsplit_once('/').map_or("", |(p, _)| p);
    (0..toks.len())
        .filter(|&i| {
            toks[i].is_ident("include")
                && toks.get(i + 1).is_some_and(|t| t.is_punct("!"))
                && toks.get(i + 2).is_some_and(|t| t.kind == TokKind::Open)
        })
        .filter_map(|i| {
            let p = toks.get(i + 3)?.str_value()?;
            Some((i, join(parent, p)))
        })
        .collect()
}

/// Is `rel`, a path inside a crate's directory, the root of one of its compilation units: `src/lib.rs`,
/// `src/main.rs`, `build.rs`, or a file (or a directory's `main.rs`) right under `src/bin`, `tests`, `benches` or
/// `examples`?
fn is_root(rel: &str) -> bool {
    if matches!(rel, "src/lib.rs" | "src/main.rs" | "build.rs") {
        return true;
    }
    ["src/bin/", "tests/", "benches/", "examples/"]
        .iter()
        .find_map(|d| rel.strip_prefix(d))
        .is_some_and(|rest| match rest.split_once('/') {
            None => true,
            Some((_, f)) => f == "main.rs",
        })
}

/// What the workspace knows about verified code: per file, its `verus!` bodies, `mod` items and `include!`s, whether
/// it holds verified code directly (a `verus!` invocation or an `include!` of a file holding verified code) or at all
/// (through its modules too), and the compilation units it is part of (the crate roots whose module tree reaches it;
/// a file no root reaches is in its crate's catch-all unit), of which `verified` lists those holding verified code.
struct Facts<'a> {
    bodies: BTreeMap<&'a str, Vec<(usize, usize)>>,
    mods: BTreeMap<&'a str, Vec<ModItem>>,
    incs: BTreeMap<&'a str, Vec<(usize, String)>>,
    direct: BTreeSet<String>,
    holds: BTreeSet<String>,
    units: BTreeMap<&'a str, BTreeSet<String>>,
    verified: BTreeSet<String>,
}

impl<'a> Facts<'a> {
    fn of(ws: &'a Workspace) -> Self {
        let files = &ws.files;
        let mut facts = Facts {
            bodies: BTreeMap::new(),
            mods: BTreeMap::new(),
            incs: BTreeMap::new(),
            direct: BTreeSet::new(),
            holds: BTreeSet::new(),
            units: BTreeMap::new(),
            verified: BTreeSet::new(),
        };
        for f in files {
            let p = f.path.as_str();
            facts.bodies.insert(p, verus_bodies(&f.tokens));
            facts.mods.insert(p, mod_items(f));
            facts.incs.insert(p, includes(f));
            if holds_verus(&f.tokens) {
                facts.direct.insert(p.to_string());
            }
        }
        // An `include!` pastes its file's tokens in place: the including file holds what it holds.
        loop {
            let more: Vec<String> = facts
                .incs
                .iter()
                .filter(|(p, inc)| {
                    !facts.direct.contains(**p) && inc.iter().any(|(_, c)| facts.direct.contains(c))
                })
                .map(|(p, _)| (*p).to_string())
                .collect();
            if more.is_empty() {
                break;
            }
            facts.direct.extend(more);
        }
        facts.holds.clone_from(&facts.direct);
        loop {
            let more: Vec<String> = facts
                .mods
                .iter()
                .filter(|(p, ms)| {
                    !facts.holds.contains(**p)
                        && ms
                            .iter()
                            .any(|m| m.files.iter().any(|c| facts.holds.contains(c)))
                })
                .map(|(p, _)| (*p).to_string())
                .collect();
            if more.is_empty() {
                break;
            }
            facts.holds.extend(more);
        }
        // Compilation units: each crate root's module tree (out-of-line modules and `include!`s followed).
        let paths: BTreeSet<&str> = files.iter().map(|f| f.path.as_str()).collect();
        let dir_of = |f: &ParsedFile| f.crate_index.map_or("", |i| ws.crates[i].dir.as_str());
        for f in files {
            let d = dir_of(f);
            let rel = if d.is_empty() {
                f.path.as_str()
            } else {
                f.path
                    .strip_prefix(d)
                    .and_then(|r| r.strip_prefix('/'))
                    .unwrap_or("")
            };
            if !is_root(rel) {
                continue;
            }
            let mut todo = vec![f.path.as_str()];
            while let Some(p) = todo.pop() {
                if !facts.units.entry(p).or_default().insert(f.path.clone()) {
                    continue;
                }
                let next = facts.mods[p]
                    .iter()
                    .flat_map(|m| m.files.iter())
                    .chain(facts.incs[p].iter().map(|(_, c)| c));
                todo.extend(next.filter_map(|c| paths.get(c.as_str()).copied()));
            }
        }
        for f in files {
            let catch_all = format!("{}/*", dir_of(f));
            facts
                .units
                .entry(f.path.as_str())
                .or_insert_with(|| BTreeSet::from([catch_all]));
        }
        for p in &facts.direct {
            facts
                .verified
                .extend(facts.units[p.as_str()].iter().cloned());
        }
        facts
    }

    /// Is file `p` part of a compilation unit holding verified code?
    fn in_verified_unit(&self, p: &str) -> bool {
        self.units
            .get(p)
            .is_some_and(|us| us.iter().any(|u| self.verified.contains(u)))
    }

    /// Does module `m` of file `path` hold verified code (its body, or one of its candidate files)?
    fn mod_holds(&self, file: &ParsedFile, m: &ModItem) -> bool {
        if m.files.iter().any(|c| self.holds.contains(c)) {
            return true;
        }
        let Some((open, close)) = m.body else {
            return false;
        };
        let within = |k: usize| open < k && k < close;
        let path = file.path.as_str();
        holds_verus(&file.tokens[open..close])
            || self.mods[path]
                .iter()
                .any(|n| within(n.kw) && n.files.iter().any(|c| self.holds.contains(c)))
            || self.incs[path]
                .iter()
                .any(|(k, c)| within(*k) && self.direct.contains(c))
    }
}

/// The features `defaults` turns on, read from a manifest's `[features]` table: `default`, then every same-crate
/// feature a turned-on feature lists.
fn default_features(manifest: &str) -> BTreeSet<String> {
    let Ok(doc) = toml::from_str::<toml::Table>(manifest) else {
        return BTreeSet::new();
    };
    let Some(table) = doc.get("features").and_then(toml::Value::as_table) else {
        return BTreeSet::new();
    };
    let mut on: BTreeSet<String> = BTreeSet::new();
    let mut todo = vec!["default".to_string()];
    while let Some(f) = todo.pop() {
        for v in table
            .get(&f)
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(toml::Value::as_str)
        {
            if !v.contains('/') && !v.starts_with("dep:") && on.insert(v.to_string()) {
                todo.push(v.to_string());
            }
        }
    }
    on
}

/// Where a site is: inside a `verus!` body, or around verified code (`what` it gates).
enum Place {
    Inner,
    Outer(String),
}

impl Rule {
    fn outer_allow(&self) -> &[String] {
        self.0
            .outer_allow_features
            .as_deref()
            .unwrap_or(&self.0.allow_features)
    }

    /// Judge site `s` at place `place` in file `f` (`krate`: its crate's name and default features).
    fn judge(
        &self,
        f: &ParsedFile,
        s: &Site<'_>,
        place: &Place,
        krate: (&str, &BTreeSet<String>),
        out: &mut Vec<Diagnostic>,
    ) {
        let (inner, allow) = match place {
            Place::Inner => (true, self.0.allow_features.as_slice()),
            Place::Outer(_) => (false, self.outer_allow()),
        };
        let allowed = |v: &str, list: &[String]| list.iter().any(|a| name_matches(v, a));
        let (mut not_allowed, mut default, mut cfgs) = (Vec::new(), Vec::new(), Vec::new());
        for a in &s.atoms {
            if a.name == "feature" {
                let Some(v) = a.value.as_deref() else {
                    continue;
                };
                if !allowed(v, allow) {
                    not_allowed.push(v.to_string());
                } else if krate.1.contains(v) && (inner || a.negated) {
                    default.push(v.to_string());
                }
            } else if let Some(list) = &self.0.allow_cfgs
                && !allowed(&a.name, list)
            {
                cfgs.push(a.name.clone());
            }
        }
        let at = |msg: String, help: String| {
            Diagnostic::at(&f.path, s.at.line, s.at.col, msg)
                .help(self.0.help.clone().unwrap_or(help))
        };
        let shape = s.shape;
        let place_text = match place {
            Place::Inner => "inside `verus!`".to_string(),
            Place::Outer(what) => format!("on {what}"),
        };
        if !not_allowed.is_empty() {
            out.push(match place {
                Place::Inner => at(
                    format!(
                        "`{shape}` inside `verus!` names feature {}: the verified code takes another form under it, \
                         which a run without it never checks",
                        list(&not_allowed)
                    ),
                    "take the build mode as a value the verified code reads; gate an optional item's whole `verus!` \
                     block or module on a feature the shipped build is refused"
                        .into(),
                ),
                Place::Outer(what) => at(
                    format!(
                        "`{shape}` on {what} names feature {}, which the shipped build may turn on: the verified code \
                         under it takes another form in a build no run without it checks",
                        list(&not_allowed)
                    ),
                    "gate optional verified code only on a feature the shipped build is refused \
                     (`outer_allow_features`), or take the choice as a value the verified code reads"
                        .into(),
                ),
            });
        }
        if !default.is_empty() {
            let how = if inner { "" } else { " under `not(..)`" };
            out.push(at(
                format!(
                    "`{shape}` {place_text} names default feature {} of crate `{}`{how}: the checked run has it on and a \
                     build without default features has it off, so the code it selects there is never checked",
                    list(&default),
                    krate.0
                ),
                "select optional code with a feature that is off by default, or take the choice as a value the \
                 verified code reads"
                    .into(),
            ));
        }
        if !cfgs.is_empty() {
            cfgs.dedup();
            out.push(at(
                format!(
                    "`{shape}` {place_text} reads cfg {}, which `allow_cfgs` does not list: a build that sets it \
                     differently compiles code no verified run checked",
                    list(&cfgs)
                ),
                "list a cfg in `allow_cfgs` only when the checked run and the shipped build agree on it; else take \
                 the choice as a value the verified code reads"
                    .into(),
            ));
        }
    }
}

/// Every judged site of `f`, with its place.
fn file_sites<'f>(
    f: &'f ParsedFile,
    facts: &Facts<'_>,
    unit_verified: bool,
) -> Vec<(Site<'f>, Place)> {
    let toks = &f.tokens;
    let p = f.path.as_str();
    let bodies = &facts.bodies[p];
    let inside = |k: usize| bodies.iter().any(|&(a, b)| a < k && k < b);
    let macros: Vec<(String, usize, usize)> = (0..toks.len())
        .filter(|&i| {
            toks[i].is_ident("macro_rules") && toks.get(i + 1).is_some_and(|t| t.is_punct("!"))
        })
        .filter_map(|i| {
            let name = toks.get(i + 2)?.text.to_string();
            let close = match_delim(toks, i + 3)?;
            Some((name, i + 3, close))
        })
        .collect();
    let in_macro = |k: usize| {
        macros
            .iter()
            .find(|&&(_, a, b)| a < k && k < b)
            .map(|m| m.0.clone())
    };
    let direct = facts.direct.contains(p);
    let unit_verified = unit_verified || direct;
    let mut out = Vec::new();
    // Labels for the attributes that gate something specific: `verus!` blocks and modules holding verified code.
    let mut gated: BTreeMap<usize, String> = BTreeMap::new();
    if facts.holds.contains(p) {
        for h in inner_attrs(toks, 0) {
            gated.insert(h, "this module, which holds verified code".into());
        }
    }
    for &(open, _) in bodies {
        for h in attrs_before(toks, path_start(toks, open - 2)) {
            gated.insert(h, "a `verus!` block".into());
        }
    }
    for m in &facts.mods[p] {
        if facts.mod_holds(f, m) {
            let what = format!("module `{}`, which holds verified code", m.name);
            for &h in &m.hashes {
                gated.insert(h, what.clone());
            }
            if let Some((a, _)) = m.body {
                for h in inner_attrs(toks, a + 1) {
                    gated.insert(h, what.clone());
                }
            }
        }
    }
    for h in attr_and_macro_heads(toks, 0, toks.len()) {
        if inside(h) {
            continue;
        }
        let Some(s) = site_at(toks, h) else {
            continue;
        };
        let outer_attr = toks[h].is_punct("#") && !toks[h + 1].is_punct("!");
        let what = gated
            .get(&h)
            .cloned()
            .or_else(|| {
                in_macro(h).map(|m| {
                    format!("code inside `macro_rules! {m}`, which may expand to verified code")
                })
            })
            .or_else(|| {
                outer_attr
                    .then(|| item_kind(toks, after_attrs(toks, h)))
                    .flatten()
                    .map(|k| format!("{k} in a compilation unit holding verified code"))
            });
        match what {
            Some(w) if unit_verified => out.push((s, Place::Outer(w))),
            _ if direct => out.push((
                s,
                Place::Outer("code outside `verus!` in a file holding verified code".into()),
            )),
            _ => {}
        }
    }
    for &(open, close) in bodies {
        for h in attr_and_macro_heads(toks, open + 1, close) {
            if let Some(s) = site_at(toks, h) {
                out.push((s, Place::Inner));
            }
        }
    }
    out
}

/// The kind of the item at `k` when a `cfg` on it can change what verified code names: a `use`, a `type` alias, an
/// `extern crate`, a `macro_rules!` or a macro invocation (not `compile_error!`, which emits nothing).
fn item_kind(toks: &[Tok], k: usize) -> Option<String> {
    let k = skip_vis(toks, k);
    let t = toks.get(k)?;
    if t.is_ident("use") {
        return Some("a `use` item".into());
    }
    if t.is_ident("type") {
        return Some("a `type` alias".into());
    }
    if t.is_ident("extern") && toks.get(k + 1).is_some_and(|n| n.is_ident("crate")) {
        return Some("an `extern crate` item".into());
    }
    if t.is_ident("macro_rules") {
        return Some("a `macro_rules!` definition".into());
    }
    // A macro invocation: a path (`::a::b::m`) then `!`.
    let mut j = k;
    if toks.get(j).is_some_and(|x| x.is_punct(":")) {
        j += 2;
    }
    loop {
        let x = toks.get(j)?;
        if x.kind != TokKind::Ident {
            return None;
        }
        if toks.get(j + 1).is_some_and(|n| n.is_punct("!")) {
            return (!x.is_ident("compile_error")).then(|| format!("a `{}!` invocation", x.text));
        }
        if toks.get(j + 1).is_some_and(|n| n.is_punct(":"))
            && toks.get(j + 2).is_some_and(|n| n.is_punct(":"))
        {
            j += 3;
        } else {
            return None;
        }
    }
}

/// `a`, `b` as backticked names.
fn list(named: &[String]) -> String {
    named
        .iter()
        .map(|v| format!("`{v}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let facts = Facts::of(ctx.ws);
        let mut defaults: BTreeMap<Option<usize>, (String, BTreeSet<String>)> = BTreeMap::new();
        for f in ctx.files() {
            let ci = f.crate_index;
            let krate = defaults.entry(ci).or_insert_with(|| {
                ctx.crate_of(f).map_or_else(
                    || (String::new(), BTreeSet::new()),
                    |c| {
                        let manifest = ctx.read(&join(&c.dir, "Cargo.toml")).unwrap_or_default();
                        (c.name.clone(), default_features(&manifest))
                    },
                )
            });
            let unit_verified = facts.in_verified_unit(&f.path);
            let mut found = Vec::new();
            for (s, place) in file_sites(f, &facts, unit_verified) {
                self.judge(f, &s, &place, (&krate.0, &krate.1), &mut found);
            }
            found.sort_by_key(|d| (d.line, d.col));
            out.extend(found);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const ALLOW: &str = "allow_features = [\"mut-*\", \"mutant\"]";

    fn check_with(instance: &str, src: &str) -> Vec<crate::diag::Diagnostic> {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", src),
        ];
        check_snippet("no_feature_cfg_in_verus", instance, &files).unwrap()
    }

    fn check(src: &str) -> Vec<crate::diag::Diagnostic> {
        check_with(ALLOW, src)
    }

    fn at(d: &[crate::diag::Diagnostic]) -> Vec<(&str, u32)> {
        d.iter()
            .map(|d| (d.file.as_deref().unwrap_or(""), d.line))
            .collect()
    }

    #[test]
    fn a_feature_cfg_inside_verus_is_refused() {
        let d = check(
            "verus! {\n#[cfg(feature = \"dev-serve\")]\nfn f() {}\n\
             fn g(x: u64) {\n    #[cfg(not(any(feature = \"dev-serve\", feature = \"hw-smoke\")))]\n    let y = x;\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(2, 1), (5, 5)], "{d:#?}");
        assert!(
            d[0].message
                .contains("`#[cfg(..)]` inside `verus!` names feature `dev-serve`"),
            "{d:#?}"
        );
        assert!(d[1].message.contains("`dev-serve`, `hw-smoke`"), "{d:#?}");
        assert!(
            d[0].help.as_deref().unwrap().contains("as a value"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_cfg_attr_an_inner_cfg_and_a_cfg_macro_inside_verus_are_refused() {
        let d = check(
            "verus! {\n#[cfg_attr(feature = \"release\", allow(unused))]\nfn f() {}\n\
             #[cfg_attr(verus_keep_ghost, cfg(all(feature = \"x\", feature = \"mut-y\")))]\nfn g() {}\n\
             mod m {\n    #![cfg(feature = \"image\")]\n}\n\
             fn h() -> bool {\n    cfg!(feature = \"release\")\n}\n}\n",
        );
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.line, d.col, d.message.clone()))
            .collect();
        assert_eq!(got.len(), 4, "{d:#?}");
        assert_eq!((got[0].0, got[0].1), (2, 1));
        assert!(
            got[0].2.contains("`#[cfg_attr(..)]`") && got[0].2.contains("`release`"),
            "{d:#?}"
        );
        assert_eq!((got[1].0, got[1].1), (4, 1));
        assert!(
            got[1].2.contains("`x`") && !got[1].2.contains("mut-y"),
            "only the feature not allowed: {d:#?}"
        );
        assert_eq!((got[2].0, got[2].1), (7, 5));
        assert!(got[2].2.contains("`image`"), "{d:#?}");
        assert_eq!((got[3].0, got[3].1), (10, 5));
        assert!(got[3].2.contains("`cfg!(..)`"), "{d:#?}");
    }

    #[test]
    fn allowed_features_featureless_predicates_and_cfg_outside_verified_crates_pass() {
        let d = check(
            "#[cfg(feature = \"mut-y\")]\nfn outside() {}\n\
             #[cfg(feature = \"mut-y\")]\nverus! {\nfn gated_block() {}\n}\n\
             verus! {\n#[cfg(not(feature = \"mut-x\"))]\nfn f() {}\n#[cfg(feature = \"mut-x\")]\nfn f() {}\n\
             #[cfg(all(feature = \"mutant\", not(verus_keep_ghost)))]\nfn g() {}\n\
             #[cfg(verus_keep_ghost)]\nuse a::b;\n#[cfg(test)]\nmod t {}\n\
             #[verifier::external_body]\nfn e() { let s = \"feature = \\\"x\\\"\"; }\n}\n",
        );
        assert!(d.is_empty(), "{d:#?}");
        let plain = check_files(
            OUTER,
            &[(
                "a/src/lib.rs",
                "#[cfg(feature = \"release\")]\nuse b::c;\nfn f() {}\n",
            )],
        );
        assert!(
            plain.is_empty(),
            "a crate holding no verified code: {plain:#?}"
        );
    }

    #[test]
    fn with_no_allow_list_every_feature_is_refused_and_a_custom_help_is_shown() {
        let d = check_with(
            "help = \"use BuildMode\"",
            "verus! {\n#[cfg(feature = \"mut-x\")]\nfn f() {}\n}\n",
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].help.as_deref(), Some("use BuildMode"));
    }

    fn check_files(instance: &str, files: &[(&str, &str)]) -> Vec<crate::diag::Diagnostic> {
        let mut all = vec![("a/Cargo.toml", "[package]\nname = \"a\"\n")];
        all.extend_from_slice(files);
        check_snippet("no_feature_cfg_in_verus", instance, &all).unwrap()
    }

    const OUTER: &str =
        "allow_features = [\"mut-*\"]\nouter_allow_features = [\"mut-*\", \"parked-*\", \"dev\"]";

    #[test]
    fn a_gated_verus_block_or_module_needs_an_outer_allowed_feature() {
        let lib = "#[cfg(feature = \"release-claim\")]\nverus! { pub const RC: bool = true; }\n\
                   #[cfg(not(feature = \"release-claim\"))]\nverus! { pub const RC: bool = false; }\n\
                   #[cfg(feature = \"rel\")]\npub mod inline { verus! { fn f() {} } }\n\
                   #[cfg(feature = \"rel\")]\npub(crate) mod outfile;\n\
                   #[cfg(feature = \"rel\")]\nmod plain;\n\
                   #[cfg(feature = \"dev\")]\npub mod inline_plain { fn p() {} }\n\
                   #[cfg(feature = \"parked-x\")]\nverus! { fn g() {} }\n\
                   #[cfg(feature = \"parked-x\")]\nmod parkedmod;\n\
                   #[cfg_attr(feature = \"rel\", allow(dead_code))]\nverus! { fn k() {} }\n";
        let d = check_files(
            OUTER,
            &[
                ("a/src/lib.rs", lib),
                ("a/src/outfile.rs", "verus! { fn h() {} }\n"),
                ("a/src/plain.rs", "fn p() {}\n"),
                ("a/src/parkedmod.rs", "verus! { fn q() {} }\n"),
            ],
        );
        // `mod plain` holds no verified code, but its file `lib.rs` does: every cfg there is judged.
        assert_eq!(
            at(&d),
            [
                ("a/src/lib.rs", 1),
                ("a/src/lib.rs", 3),
                ("a/src/lib.rs", 5),
                ("a/src/lib.rs", 7),
                ("a/src/lib.rs", 9),
                ("a/src/lib.rs", 17)
            ],
            "{d:#?}"
        );
        assert!(
            d[0].message
                .contains("on a `verus!` block names feature `release-claim`"),
            "{d:#?}"
        );
        assert!(
            d[2].message
                .contains("on module `inline`, which holds verified code"),
            "{d:#?}"
        );
        assert!(d[3].message.contains("on module `outfile`"), "{d:#?}");
        assert!(
            d[4].message
                .contains("on code outside `verus!` in a file holding verified code"),
            "{d:#?}"
        );
        assert!(
            d[0].help
                .as_deref()
                .unwrap()
                .contains("outer_allow_features"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_module_files_own_cfg_and_a_path_attribute_are_followed() {
        let d = check_files(
            OUTER,
            &[
                (
                    "a/src/lib.rs",
                    "mod m;\n#[cfg(feature = \"rel\")]\n#[path = \"other/x.rs\"]\nmod y;\n",
                ),
                (
                    "a/src/m.rs",
                    "#![cfg(feature = \"rel\")]\nverus! { fn f() {} }\n",
                ),
                ("a/src/other/x.rs", "verus! { fn g() {} }\n"),
            ],
        );
        assert_eq!(at(&d), [("a/src/lib.rs", 2), ("a/src/m.rs", 1)], "{d:#?}");
        assert!(
            d[1].message
                .contains("on this module, which holds verified code"),
            "{d:#?}"
        );
    }

    #[test]
    fn without_an_outer_list_the_inner_list_judges_a_gated_block() {
        let d = check(
            "#[cfg(feature = \"mut-x\")]\nverus! { fn f() {} }\n#[cfg(feature = \"dev\")]\nverus! { fn g() {} }\n",
        );
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [3], "{d:#?}");
    }

    const DEFAULTS: &str = "[package]\nname = \"a\"\n[features]\ndefault = [\"std-dev\"]\nstd-dev = [\"dev\", \"dep:x\", \"b/y\"]\n";

    #[test]
    fn a_default_feature_never_selects_verified_code_by_its_absence() {
        let instance =
            "allow_features = [\"mut-*\", \"dev\"]\nouter_allow_features = [\"mut-*\", \"dev\"]";
        let files = [
            ("a/Cargo.toml", DEFAULTS),
            (
                "a/src/lib.rs",
                "#[cfg(not(feature = \"dev\"))]\nverus! { pub const ENFORCE: bool = true; }\n\
                 #[cfg(feature = \"dev\")]\nverus! { pub const ENFORCE: bool = false; }\n\
                 #[cfg(not(feature = \"mut-x\"))]\nverus! { fn f() {} }\n\
                 verus! {\nfn g() {\n    #[cfg(feature = \"dev\")]\n    let x = 1;\n}\n}\n",
            ),
        ];
        let d = check_snippet("no_feature_cfg_in_verus", instance, &files).unwrap();
        // The `not(dev)` twin (dev is turned on by `default` through `std-dev`) and the default feature inside a body;
        // the positive twin gates whole items, and `not(mut-x)` names a feature off by default.
        assert_eq!(at(&d), [("a/src/lib.rs", 1), ("a/src/lib.rs", 9)], "{d:#?}");
        assert!(
            d[0].message
                .contains("names default feature `dev` of crate `a` under `not(..)`"),
            "{d:#?}"
        );
        assert!(
            d[1].message
                .contains("inside `verus!` names default feature `dev` of crate `a`:"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_cfg_on_a_use_type_extern_crate_or_macro_item_in_a_verified_crate_is_judged() {
        let other = "#[cfg(feature = \"rel\")]\nuse crate::strict::f;\n\
                     #[cfg(not(feature = \"rel\"))]\npub use crate::lax::f;\n\
                     #[cfg(feature = \"rel\")]\ntype T = u8;\n\
                     #[cfg(feature = \"rel\")]\nextern crate core as c;\n\
                     #[cfg(feature = \"rel\")]\ninclude!(\"plain.rs\");\n\
                     #[cfg(feature = \"rel\")]\nmy_mac! { x }\n\
                     #[cfg(feature = \"rel\")]\n::core::compile_error!(\"no\");\n\
                     #[cfg(feature = \"rel\")]\nfn plain() {}\n\
                     macro_rules! m {\n    () => {\n        #[cfg(feature = \"rel\")]\n        fn q() {}\n    };\n}\n\
                     #[cfg(feature = \"dev\")]\nuse crate::devonly::g;\n";
        let d = check_files(
            OUTER,
            &[
                ("a/src/lib.rs", "mod v;\nmod other;\n"),
                ("a/src/v.rs", "verus! { fn f() {} }\n"),
                ("a/src/other.rs", other),
                ("a/src/plain.rs", "fn z() {}\n"),
            ],
        );
        assert_eq!(
            at(&d),
            [
                ("a/src/other.rs", 1),
                ("a/src/other.rs", 3),
                ("a/src/other.rs", 5),
                ("a/src/other.rs", 7),
                ("a/src/other.rs", 9),
                ("a/src/other.rs", 11),
                ("a/src/other.rs", 19)
            ],
            "{d:#?}"
        );
        assert!(
            d[0].message.contains(
                "on a `use` item in a compilation unit holding verified code names feature `rel`"
            ),
            "{d:#?}"
        );
        assert!(d[4].message.contains("a `include!` invocation"), "{d:#?}");
        assert!(d[6].message.contains("inside `macro_rules! m`"), "{d:#?}");
        // An integration test and a binary whose module tree holds no verified code are their own units.
        let own = check_files(
            OUTER,
            &[
                ("a/src/lib.rs", "mod v;\n"),
                ("a/src/v.rs", "verus! { fn f() {} }\n"),
                ("a/tests/it.rs", "#[cfg(feature = \"rel\")]\nuse a::f;\n"),
                (
                    "a/src/main.rs",
                    "mod cli;\n#[cfg(feature = \"rel\")]\nuse a::f;\n",
                ),
                ("a/src/cli.rs", "#[cfg(feature = \"rel\")]\nuse a::g;\n"),
                (
                    "a/src/bin/tool.rs",
                    "#[path = \"../v.rs\"]\nmod shared;\n#[cfg(feature = \"rel\")]\nuse a::h;\n",
                ),
            ],
        );
        assert_eq!(
            at(&own),
            [("a/src/bin/tool.rs", 3)],
            "only the binary whose tree reaches `v.rs`: {own:#?}"
        );
    }

    #[test]
    fn nested_modules_cfg_attr_paths_path_spelled_verus_and_includes_are_followed() {
        let d = check_files(
            OUTER,
            &[
                (
                    "a/src/lib.rs",
                    "#[cfg(feature = \"rel\")]\nmod rel;\n\
                     #[cfg_attr(feature = \"rel\", path = \"strict.rs\")]\nmod imp;\n\
                     #[cfg(feature = \"rel\")]\nmod outer { mod deep; }\n\
                     #[cfg(feature = \"rel\")]\n::vstd::prelude::verus! { fn p() {} }\n\
                     vstd::prelude::verus! {\n#[cfg(feature = \"rel\")]\nfn i() {}\n}\n\
                     mod inc;\n",
                ),
                ("a/src/rel.rs", "#![cfg(feature = \"rel\")]\npub mod imp;\n"),
                ("a/src/rel/imp.rs", "verus! { fn f() {} }\n"),
                ("a/src/imp.rs", "fn lax() {}\n"),
                ("a/src/strict.rs", "verus! { fn strict() {} }\n"),
                ("a/src/outer/deep.rs", "verus! { fn d() {} }\n"),
                (
                    "a/src/inc.rs",
                    "#[cfg(feature = \"rel\")]\nfn x() {}\ninclude!(\"inc_body.rs\");\n",
                ),
                ("a/src/inc_body.rs", "verus! { fn b() {} }\n"),
            ],
        );
        assert_eq!(
            at(&d),
            [
                ("a/src/inc.rs", 1),
                ("a/src/lib.rs", 1),
                ("a/src/lib.rs", 3),
                ("a/src/lib.rs", 5),
                ("a/src/lib.rs", 7),
                ("a/src/lib.rs", 10),
                ("a/src/rel.rs", 1)
            ],
            "{d:#?}"
        );
        assert!(
            d[2].message.contains("`#[cfg_attr(..)]` on module `imp`"),
            "{d:#?}"
        );
        assert!(d[4].message.contains("on a `verus!` block"), "{d:#?}");
        assert!(d[5].message.contains("inside `verus!`"), "{d:#?}");
    }

    #[test]
    fn allow_cfgs_judges_cfgs_with_no_feature() {
        let instance =
            "allow_features = [\"mut-*\"]\nallow_cfgs = [\"test\", \"verus_keep_ghost\"]";
        let src = "verus! {\n#[cfg(build_rs_custom)]\nfn f() {}\n#[cfg(verus_keep_ghost)]\nfn g() {}\n\
                   #[cfg(all(test, not(debug_assertions)))]\nfn h() {}\n}\n\
                   #[cfg(target_os = \"linux\")]\nfn t() {}\n";
        let d = check_with(instance, src);
        assert_eq!(
            d.iter().map(|d| d.line).collect::<Vec<_>>(),
            [2, 6, 9],
            "{d:#?}"
        );
        assert!(
            d[0].message
                .contains("reads cfg `build_rs_custom`, which `allow_cfgs` does not list"),
            "{d:#?}"
        );
        assert!(
            d[1].message.contains("`debug_assertions`") && !d[1].message.contains("`test`"),
            "{d:#?}"
        );
        assert!(d[2].message.contains("`target_os`"), "{d:#?}");
        let unjudged = check(src);
        assert!(
            unjudged.is_empty(),
            "without `allow_cfgs` no cfg name is judged: {unjudged:#?}"
        );
    }

    #[test]
    fn a_feature_spelled_by_a_macro_variable_is_not_judged() {
        let src = "verus! { fn f() {} }\nmacro_rules! m {\n    ($own:literal) => {\n        \
                   #[cfg(any(not(feature = \"mut-scoped\"), feature = $own))]\n        pub mod x;\n    };\n}\n";
        let d = check_files(OUTER, &[("a/src/lib.rs", src)]);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn an_unknown_parameter_is_refused() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", ""),
        ];
        assert!(check_snippet("no_feature_cfg_in_verus", "allow = []", &files).is_err());
    }
}
