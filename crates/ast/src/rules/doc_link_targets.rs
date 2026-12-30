//! `doc_link_targets`: an intra-doc link names an item rustdoc can see.
//!
//! Plain `cargo doc` builds a Verus crate with its ghost code erased, so a doc link to a `spec fn`
//! or `proof fn` is a broken link there (`rustdoc::broken_intra_doc_links`), and so is a link to an
//! item that no longer exists, a link to an item compiled only under a feature `cargo doc
//! --workspace` leaves off, and a bare name nothing defines. Rustdoc finds them only when it runs,
//! which is a slow build. This rule finds the common cases from the parsed source,
//! conservatively: it refuses a link only when it is sure, and passes every link it cannot judge.
//!
//! A link is a `[`path`]` (a code span in brackets, not followed by `(`, `[` or `:`), the target of
//! `[text](path)`, or the target of a reference definition `[label]: path`, in a `///` or `//!`
//! comment outside fenced or indented code and outside test code, on a doc rustdoc renders: the
//! file's inner doc, or the outer doc of a public item (a `broadcast group` too: erasure keeps a
//! stub of it), a variant of a public enum, a public field of a public struct, or an impl of a
//! public type or trait. The target loses its
//! disambiguator (`fn@`), a trailing `()` or `!`, generic arguments and a leading `crate`, `self`,
//! `super` or `Self`; a target that is not a path (a URL, prose) is skipped, and so is a path
//! whose first segment is in `external_roots`. With `name` its last segment:
//!
//! * **ghost**: `name` has a `spec fn` or `proof fn` definition in the workspace and no plain one
//!   the link may resolve to (a `pub` plain `fn` anywhere, or a non-`pub` one in the linking crate; a
//!   `struct`, `enum`, `union`, `trait`, `type`, `const`, `static`, `mod`, a
//!   `macro_rules!`, a named field, an enum variant, or a `use .. as name`); or, for `Owner::name`,
//!   every function `name` of an `impl` of `Owner` is ghost (or `name` is a ghost item of trait
//!   `Owner`, the only trait or type of that name) and no plain function, field or variant `name`
//!   belongs to `Owner`;
//! * **feature-off**: `name` (or, for `Owner::name`, `Owner`) is defined only under
//!   `#[cfg(feature = "f")]` (or `cfg(any(test, feature = ..))`, or in a module so gated) for
//!   features `cargo doc --workspace` leaves off: not reached from any member's `default` through
//!   `[features]` lists and the built (not dev-) dependency edges between members, the way cargo
//!   resolves them (a non-default feature forwarding to it, or `required-features`, turns nothing
//!   on; a manifest that does not parse leaves every feature of its crate judged on);
//! * **gone**: the path starts with `crate`, `self`, `super` or a workspace crate's name, and
//!   `name` occurs nowhere in the workspace's code (no definition and no identifier token), as after
//!   the item was deleted or renamed;
//! * **undefined**: the path is the single segment `name`, which occurs nowhere in the workspace's
//!   code, is no primitive type, standard-prelude item or macro, and no dependency's crate name, and
//!   the linking file has no glob import from outside the workspace other than the
//!   `closed_globs` (rustdoc resolves a bare name only in scope: a definition or import, which is
//!   an identifier token, or the preludes).
//!
//! * **private**: the doc is of a public item and the target resolves to one that is not `pub` (rustdoc's
//!   `private_intra_doc_links`). In a module that is not public this alone is asked, of the items and the methods of the types
//!   that a `pub use` of one of the crate's public modules names.
//!
//! Every other link passes, including a qualified path whose name the workspace never defines (a
//! standard or external item). Definitions are read from every file of the workspace; links from
//! the instance's files.
//!
//! * `external_roots`: first path segments never judged (default `std`, `core`, `alloc`, `vstd`).
//! * `closed_globs`: glob imports from outside the workspace whose names the rule takes as
//!   identifier tokens of the workspace (default `vstd::prelude`: a Verus workspace uses the plain
//!   items it links from there); any other external glob turns off **undefined** for its file.
//!
//! ```toml
//! [ast.rules.doc-links]
//! kind = "doc_link_targets"
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnMode, ItemKind, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "doc_link_targets";
/// One-line summary.
pub const SUMMARY: &str = "an intra-doc link names no ghost-only (spec/proof fn) item, no item under a feature cargo doc leaves off, and no item the workspace does not have";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    external_roots: Option<Vec<String>>,
    closed_globs: Option<Vec<String>>,
}

struct Rule {
    external_roots: BTreeSet<String>,
    closed_globs: BTreeSet<String>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let external_roots = p
        .external_roots
        .unwrap_or_else(|| ["std", "core", "alloc", "vstd"].map(String::from).to_vec())
        .into_iter()
        .collect();
    let closed_globs = p
        .closed_globs
        .unwrap_or_else(|| vec!["vstd::prelude".to_string()])
        .into_iter()
        .collect();
    Ok(Box::new(Rule {
        external_roots,
        closed_globs,
    }))
}

/// One intra-doc link: its 1-based line and column and its target as written.
#[derive(Debug, PartialEq, Eq)]
struct Link {
    line: u32,
    col: u32,
    target: String,
}

/// The doc text of a source line (`///` or `//!`, not `////`), with the column where it starts.
fn doc_body(line: &str) -> Option<(usize, &str)> {
    let lead = line.len() - line.trim_start().len();
    let rest = &line[lead..];
    let body = rest
        .strip_prefix("///")
        .or_else(|| rest.strip_prefix("//!"))?;
    if body.starts_with('/') || body.starts_with('!') {
        return None;
    }
    let body_start = lead + 3 + usize::from(body.starts_with(' '));
    Some((body_start, &line[body_start..]))
}

/// Every intra-doc link of a source text, outside fenced and indented code; reference-style
/// links resolve through the file's reference definitions.
fn doc_links(source: &str) -> Vec<Link> {
    let mut out = Vec::new();
    let mut refs: BTreeMap<String, String> = BTreeMap::new();
    let mut labels: Vec<(u32, u32, String)> = Vec::new();
    let mut fence = false;
    for (no, line) in source.lines().enumerate() {
        let no = u32::try_from(no + 1).unwrap_or(u32::MAX);
        let Some((start, body)) = doc_body(line) else {
            fence = false;
            continue;
        };
        if body.trim_start().starts_with("```") || body.trim_start().starts_with("~~~") {
            fence = !fence;
            continue;
        }
        if fence || body.starts_with("    ") || body.starts_with('\t') {
            continue;
        }
        let col = |i: usize| u32::try_from(start + i + 1).unwrap_or(u32::MAX);
        // A reference definition: `[label]: target`.
        if let Some(rest) = body.trim_start().strip_prefix('[')
            && let Some(close) = rest.find("]:")
            && !rest[..close].contains('[')
            && may_define(&rest[close + 2..])
        {
            let label = rest[..close].trim_matches('`').trim().to_string();
            let target = rest[close + 2..].split_whitespace().next().unwrap_or("");
            if !target.is_empty() {
                refs.insert(label, target.to_string());
                out.push(Link {
                    line: no,
                    col: col(body.len() - body.trim_start().len()),
                    target: target.to_string(),
                });
            }
            continue;
        }
        scan_line(body, &mut |i, kind, text| match kind {
            Kind::Label => labels.push((no, col(i), text.to_string())),
            Kind::Target => out.push(Link {
                line: no,
                col: col(i),
                target: text.to_string(),
            }),
        });
    }
    for (line, col, label) in labels {
        let target = refs.get(&label).cloned().unwrap_or(label);
        out.push(Link { line, col, target });
    }
    out.sort_by_key(|l| (l.line, l.col));
    out
}

/// What [`scan_line`] found.
#[derive(Clone, Copy)]
enum Kind {
    /// A shortcut `[`x`]` or a reference label `[text][x]`: a target, unless a reference
    /// definition names it.
    Label,
    /// The target of `[text](x)`.
    Target,
}

/// Scan one line of doc text for link labels and targets; code spans outside a link are skipped,
/// and so is anything after a backslash-escaped `[`.
fn scan_line(body: &str, found: &mut impl FnMut(usize, Kind, &str)) {
    let b = body.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'\\' => i += 2,
            b'`' => {
                // A code span: skip to the run of backticks that closes it.
                let run = b[i..].iter().take_while(|&&c| c == b'`').count();
                let fence = &body[i..i + run];
                i = body[i + run..]
                    .find(fence)
                    .map_or(b.len(), |j| i + run + j + run);
            }
            b'[' => {
                let Some(close) = matching_bracket(b, i) else {
                    i += 1;
                    continue;
                };
                let inner = &body[i + 1..close];
                let after = b.get(close + 1).copied();
                if after == Some(b'(') {
                    if let Some(end) = body[close + 2..].find(')') {
                        let t = body[close + 2..close + 2 + end].trim().trim_matches('`');
                        found(i, Kind::Target, t);
                        i = close + 3 + end;
                        continue;
                    }
                } else if after == Some(b'[') {
                    if let Some(end) = body[close + 2..].find(']') {
                        let l = body[close + 2..close + 2 + end].trim().trim_matches('`');
                        found(i, Kind::Label, if l.is_empty() { inner } else { l });
                        i = close + 3 + end;
                        continue;
                    }
                } else if (after != Some(b':') || !may_define_at(body, i, close))
                    && inner.len() >= 2
                    && inner.starts_with('`')
                    && inner.ends_with('`')
                    && !inner[1..inner.len() - 1].contains('`')
                {
                    found(i, Kind::Label, &inner[1..inner.len() - 1]);
                    i = close + 1;
                    continue;
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
}

/// Can the text after a `[label]:` be a reference definition's destination (one token, then
/// nothing or a quoted or parenthesized title)? Else the `[label]` is a shortcut link (the Markdown rule).
fn may_define(rest: &str) -> bool {
    let rest = rest.trim();
    let Some(dest) = rest.split_whitespace().next() else {
        // The destination may follow on the next line.
        return true;
    };
    let title = rest[dest.len()..].trim_start();
    title.is_empty() || title.starts_with(['"', '\'', '('])
}

/// Can the `[label]:` with `[` at `open` and `]` at `close` start a reference definition: only
/// whitespace or a list marker before it, and a destination after it.
fn may_define_at(body: &str, open: usize, close: usize) -> bool {
    let before = body[..open].trim();
    let marker = before.is_empty()
        || matches!(before, "-" | "*" | "+")
        || before
            .strip_suffix(['.', ')'])
            .is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()));
    marker && may_define(&body[close + 2..])
}

/// The index of the `]` closing the `[` at `open`, skipping code spans; nested brackets end it.
const fn matching_bracket(b: &[u8], open: usize) -> Option<usize> {
    let mut i = open + 1;
    let mut in_code = false;
    while i < b.len() {
        match b[i] {
            b'`' => in_code = !in_code,
            b']' if !in_code => return Some(i),
            b'[' if !in_code => return None,
            _ => {}
        }
        i += 1;
    }
    None
}

/// The path segments of a link target, or `None` when it is not an item path.
fn segments(target: &str) -> Option<Vec<String>> {
    let mut t = target.trim().trim_matches('`').trim();
    if let Some((kind, rest)) = t.split_once('@')
        && kind.chars().all(|c| c.is_ascii_lowercase())
    {
        t = rest;
    }
    let t = t.split('#').next().unwrap_or(t);
    let t = t.strip_suffix("()").unwrap_or(t);
    let t = t.strip_suffix('!').unwrap_or(t);
    // Generic arguments: drop every `<..>`, nested or not.
    let mut path = String::new();
    let mut depth = 0u32;
    for c in t.chars() {
        match c {
            '<' => depth += 1,
            '>' if depth > 0 => depth -= 1,
            _ if depth == 0 => path.push(c),
            _ => {}
        }
    }
    let ident = |s: &str| {
        let mut cs = s.chars();
        cs.next().is_some_and(|c| c == '_' || c.is_alphabetic())
            && cs.all(|c| c == '_' || c.is_alphanumeric())
    };
    let segs: Vec<String> = path.split("::").map(String::from).collect();
    if segs.iter().any(|s| !ident(s)) {
        return None;
    }
    Some(segs)
}

/// Names rustdoc resolves with no definition or import in the workspace: primitive types, the
/// standard prelude's items and the standard macros, and the path keywords.
const PRELUDE: &str = "\
    bool char str u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize f16 f32 f64 f128 never unit \
    tuple array slice pointer reference fn crate self super Self Copy Send Sized Sync Unpin Drop Fn \
    FnMut FnOnce AsyncFn AsyncFnMut AsyncFnOnce drop Box ToOwned Clone PartialEq PartialOrd Eq Ord \
    AsRef AsMut Into From Default Iterator Extend IntoIterator DoubleEndedIterator \
    ExactSizeIterator Option Some None Result Ok Err String ToString Vec TryFrom TryInto \
    FromIterator size_of size_of_val align_of align_of_val assert assert_eq assert_ne debug_assert \
    debug_assert_eq debug_assert_ne cfg column compile_error concat dbg env eprint eprintln file \
    format format_args include include_bytes include_str line matches module_path option_env panic \
    print println stringify thread_local todo unimplemented unreachable vec write writeln try";

/// What the workspace defines, by name.
#[derive(Default)]
struct Defs {
    /// Names with a plain definition rustdoc sees from any crate (every plain definition but a
    /// function not declared `pub`).
    plain: BTreeSet<String>,
    /// Names of plain functions not declared `pub`, with the crates that define them: such a
    /// function is in scope only inside its own crate, so it never resolves another crate's link.
    crate_plain: BTreeMap<String, BTreeSet<usize>>,
    /// Names with a `spec fn` or `proof fn` definition.
    ghost: BTreeSet<String>,
    /// Names with a definition under features `cargo doc` leaves off, with one such feature.
    gated: BTreeMap<String, String>,
    /// Every identifier token of the workspace's code.
    idents: BTreeSet<String>,
    /// `(owner, name)` of a plain function of an impl of `owner`, a named field or a variant.
    owner_plain: BTreeSet<(String, String)>,
    /// `(owner, name)` of a ghost function of an impl of `owner`, or a ghost item of trait `owner`.
    owner_ghost: BTreeSet<(String, String)>,
    /// How many traits and types each name has.
    owners: BTreeMap<String, usize>,
    /// Names of public types and traits, and of every type and trait.
    public_types: BTreeSet<String>,
    all_types: BTreeSet<String>,
    /// Crate names of every manifest's dependencies (`-` as `_`).
    dep_crates: BTreeSet<String>,
}

impl Defs {
    /// Does `name` have a plain definition a link in crate `krate` may resolve to (`None`: any)?
    fn plain_in(&self, name: &str, krate: Option<usize>) -> bool {
        self.plain.contains(name)
            || self
                .crate_plain
                .get(name)
                .is_some_and(|cs| krate.is_none_or(|k| cs.contains(&k)))
    }

    /// Record one definition of `name` at `line`: plain or ghost, unless the line is gated off.
    fn def(&mut self, name: &str, ghost: bool, off: Option<&str>) {
        if let Some(feat) = off {
            self.gated
                .entry(name.to_string())
                .or_insert_with(|| feat.to_string());
        } else if ghost {
            self.ghost.insert(name.to_string());
        } else {
            self.plain.insert(name.to_string());
        }
    }

    fn add(&mut self, f: &ParsedFile, gate: &Gate<'_>) {
        let off = |line: u32| gate.off_line(f, line);
        for func in &f.fns {
            let ghost = func.mode != FnMode::Exec;
            let o = off(func.line);
            match f.crate_index {
                Some(c) if !ghost && !func.public && o.is_none() => {
                    self.crate_plain
                        .entry(func.name.clone())
                        .or_default()
                        .insert(c);
                }
                _ => self.def(&func.name, ghost, o.as_deref()),
            }
            if o.is_some() {
                continue;
            }
            let owners = [func.impl_self.as_ref(), func.impl_trait.as_ref()];
            for o in owners.into_iter().flatten() {
                let key = (o.clone(), func.name.clone());
                if ghost {
                    self.owner_ghost.insert(key);
                } else {
                    self.owner_plain.insert(key);
                }
            }
        }
        for item in f.items.iter().filter(|i| i.kind != ItemKind::Fn) {
            self.def(&item.name, false, off(item.line).as_deref());
            if item.kind == ItemKind::Trait {
                self.all_types.insert(item.name.clone());
                if item.public {
                    self.public_types.insert(item.name.clone());
                }
            }
        }
        for t in &f.types {
            self.def(&t.name, false, off(t.line).as_deref());
            *self.owners.entry(t.name.clone()).or_default() += 1;
            self.all_types.insert(t.name.clone());
            if t.public {
                self.public_types.insert(t.name.clone());
            }
        }
        for t in &f.traits {
            *self.owners.entry(t.name.clone()).or_default() += 1;
            for g in &t.ghost_required {
                self.owner_ghost.insert((t.name.clone(), g.clone()));
            }
        }
        for field in &f.fields {
            let o = off(field.line);
            self.def(&field.name, false, o.as_deref());
            if o.is_none() {
                self.owner_plain
                    .insert((field.strukt.clone(), field.name.clone()));
            }
        }
        for r in &f.use_renames {
            self.def(&r.rename, false, off(r.line).as_deref());
        }
        for m in &f.mods {
            self.def(&m.name, false, off(m.line).as_deref());
        }
        self.tokens(&f.tokens, &off);
    }

    /// Identifier tokens, `macro_rules!` names and enum variants.
    fn tokens(&mut self, toks: &[Tok], off: &impl Fn(u32) -> Option<String>) {
        for (i, t) in toks.iter().enumerate() {
            if t.kind != TokKind::Ident {
                continue;
            }
            self.idents.insert(t.text.to_string());
            if t.text == "macro_rules"
                && toks.get(i + 1).is_some_and(|n| n.is_punct("!"))
                && let Some(n) = toks.get(i + 2).filter(|n| n.kind == TokKind::Ident)
            {
                self.def(&n.text, false, off(n.line).as_deref());
            }
            if t.text == "enum"
                && let Some(name) = toks.get(i + 1).filter(|n| n.kind == TokKind::Ident)
            {
                let o = off(name.line);
                for v in variants(&toks[i + 2..]) {
                    self.def(&v, false, o.as_deref());
                    if o.is_none() {
                        self.owner_plain.insert((name.text.to_string(), v));
                    }
                }
            }
        }
    }
}

/// The variant names of an enum body: `toks` starts after the enum's name; the identifiers at
/// depth one of the first `{ }` group that follow its `{` or a `,` (after any attributes).
fn variants(toks: &[Tok]) -> Vec<String> {
    let Some(open) = toks
        .iter()
        .position(|t| t.kind == TokKind::Open && t.text == "{")
    else {
        return Vec::new();
    };
    if toks[..open].iter().any(|t| t.is_punct(";")) {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut depth = 0u32;
    let mut expect = true;
    for t in &toks[open..] {
        match t.kind {
            TokKind::Open => {
                depth += 1;
                if depth == 2 && t.text == "[" {
                    // An attribute's `[..]`: the variant still follows.
                    continue;
                }
                if depth == 2 {
                    expect = false;
                }
            }
            TokKind::Close => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    break;
                }
            }
            TokKind::Punct { .. } if depth == 1 => {
                if t.is_punct(",") {
                    expect = true;
                } else if !t.is_punct("#") {
                    expect = false;
                }
            }
            TokKind::Ident if depth == 1 && expect => {
                out.push(t.text.to_string());
                expect = false;
            }
            _ => {}
        }
    }
    out
}

/// Which features plain `cargo doc --workspace` builds, read from the manifests, and which files
/// and lines it therefore compiles out.
struct Gate<'a> {
    /// Per crate name: the features that may be on, or `None` when its manifest could not be read
    /// (every feature judged on).
    on: BTreeMap<&'a str, Option<BTreeSet<String>>>,
    /// The crate name of each file path.
    crate_of: BTreeMap<&'a str, &'a str>,
    /// Files compiled only under a `mod` gated on features that are off, with one such feature.
    off_files: BTreeMap<&'a str, String>,
}

/// Every string of a manifest value outside `dev-dependencies` tables; and every dependency's name.
fn manifest_strings(v: &toml::Value, out: &mut BTreeSet<String>, deps: &mut BTreeSet<String>) {
    match v {
        toml::Value::String(s) => {
            out.insert(s.clone());
        }
        toml::Value::Array(a) => {
            for x in a {
                manifest_strings(x, out, deps);
            }
        }
        toml::Value::Table(t) => {
            for (k, x) in t {
                if k.ends_with("dependencies")
                    && let Some(d) = x.as_table()
                {
                    deps.extend(d.keys().map(|n| n.replace('-', "_")));
                }
                if k != "dev-dependencies" {
                    manifest_strings(x, out, deps);
                }
            }
        }
        _ => {}
    }
}

/// One built dependency of a member, `workspace = true` filled in from `[workspace.dependencies]`.
struct Dep {
    /// The member it names (`None`: not a workspace member).
    member: Option<usize>,
    /// Its `default` feature is on (no `default-features = false`).
    default: bool,
    /// The features it lists.
    features: Vec<String>,
    /// `optional = true`: built only once a feature enables it.
    optional: bool,
}

/// A dependency spec of a manifest, with `workspace = true` filled in from the root's
/// `[workspace.dependencies]`: (package name, default features on, listed features, optional).
fn dep_spec(
    key: &str,
    v: &toml::Value,
    ws_deps: Option<&toml::Table>,
) -> (String, bool, Vec<String>, bool) {
    let t = v.as_table();
    let get = |k: &str| t.and_then(|t| t.get(k));
    let inherited = get("workspace").and_then(toml::Value::as_bool) == Some(true);
    let base = inherited
        .then(|| {
            ws_deps
                .and_then(|w| w.get(key))
                .and_then(toml::Value::as_table)
        })
        .flatten();
    let from = |k: &str| get(k).or_else(|| base.and_then(|b| b.get(k)));
    let package = from("package")
        .and_then(toml::Value::as_str)
        .unwrap_or(key)
        .to_string();
    let default = from("default-features")
        .or_else(|| from("default_features"))
        .and_then(toml::Value::as_bool)
        != Some(false);
    let mut features: Vec<String> = Vec::new();
    for src in [get("features"), base.and_then(|b| b.get("features"))] {
        if let Some(a) = src.and_then(toml::Value::as_array) {
            features.extend(a.iter().filter_map(toml::Value::as_str).map(str::to_string));
        }
    }
    let optional = get("optional").and_then(toml::Value::as_bool) == Some(true);
    (package, default, features, optional)
}

/// The dependency tables of a manifest that plain `cargo doc` builds: `[dependencies]` and
/// `[build-dependencies]`, top level and per `[target.*]` (never `[dev-dependencies]`), as
/// (key, spec) pairs.
fn built_deps(doc: &toml::Table) -> Vec<(&str, &toml::Value)> {
    fn take<'t>(t: &'t toml::Table, tables: &mut Vec<&'t toml::Table>) {
        for k in ["dependencies", "build-dependencies", "build_dependencies"] {
            if let Some(d) = t.get(k).and_then(toml::Value::as_table) {
                tables.push(d);
            }
        }
    }
    let mut tables: Vec<&toml::Table> = Vec::new();
    take(doc, &mut tables);
    if let Some(ts) = doc.get("target").and_then(toml::Value::as_table) {
        for t in ts.values().filter_map(toml::Value::as_table) {
            take(t, &mut tables);
        }
    }
    tables
        .into_iter()
        .flat_map(|d| d.iter().map(|(k, v)| (k.as_str(), v)))
        .collect()
}

/// Per member (in `docs` order): the features plain `cargo doc --workspace` turns on. Every
/// member's `default`, closed under `[features]` lists and the built dependency edges between
/// members (an optional one only once a turned-on feature enables it). A non-default feature that
/// forwards to another member's feature turns nothing on by itself, and neither do
/// dev-dependencies or `required-features`.
fn features_on(
    names: &[&str],
    docs: &[Option<toml::Table>],
    ws_deps: Option<&toml::Table>,
) -> Vec<BTreeSet<String>> {
    type Todo = Vec<(usize, String)>;
    let norm = |n: &str| n.replace('-', "_");
    let member: BTreeMap<String, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (norm(n), i))
        .collect();
    // Per member: dependency key -> its spec (a key listed in several tables: merged).
    let deps: Vec<BTreeMap<String, Dep>> = docs
        .iter()
        .map(|d| {
            let mut m = BTreeMap::new();
            for (k, v) in d.iter().flat_map(built_deps) {
                let (pkg, default, feats, optional) = dep_spec(k, v, ws_deps);
                let e = m.entry(k.to_string()).or_insert_with(|| Dep {
                    member: member.get(&norm(&pkg)).copied(),
                    default: false,
                    features: Vec::new(),
                    optional: true,
                });
                e.default |= default;
                e.features.extend(feats);
                e.optional &= optional;
            }
            m
        })
        .collect();
    let mut on: Vec<BTreeSet<String>> = vec![BTreeSet::new(); names.len()];
    let mut enabled: BTreeSet<(usize, String)> = BTreeSet::new();
    let mut todo: Todo = Vec::new();
    // Turning on dependency `key` of member `i`: the target member's default and listed features.
    let enable = |i: usize, key: &str, todo: &mut Todo, enabled: &mut BTreeSet<(usize, String)>| {
        let Some(d) = deps[i].get(key) else {
            return;
        };
        let Some(j) = d.member else {
            return;
        };
        if !enabled.insert((i, key.to_string())) {
            return;
        }
        if d.default {
            todo.push((j, "default".to_string()));
        }
        todo.extend(d.features.iter().map(|f| (j, f.clone())));
    };
    for (i, ds) in deps.iter().enumerate() {
        if docs[i].is_none() {
            continue;
        }
        todo.push((i, "default".to_string()));
        for (k, d) in ds {
            if !d.optional {
                enable(i, k, &mut todo, &mut enabled);
            }
        }
    }
    while let Some((i, f)) = todo.pop() {
        if !on[i].insert(f.clone()) {
            continue;
        }
        let feats = docs[i]
            .as_ref()
            .and_then(|d| d.get("features"))
            .and_then(toml::Value::as_table);
        let Some(list) = feats
            .and_then(|fs| fs.get(&f))
            .and_then(toml::Value::as_array)
        else {
            // No such feature: an optional dependency's implicit feature, if one.
            enable(i, &f, &mut todo, &mut enabled);
            continue;
        };
        for x in list.iter().filter_map(toml::Value::as_str) {
            if let Some(d) = x.strip_prefix("dep:") {
                enable(i, d, &mut todo, &mut enabled);
            } else if let Some((d, g)) = x.split_once('/') {
                let (d, weak) = d.strip_suffix('?').map_or((d, false), |d| (d, true));
                if !weak {
                    enable(i, d, &mut todo, &mut enabled);
                }
                // `d?/g` turns g on only when d is on some other way; judged on (conservative).
                if let Some(j) = deps[i].get(d).and_then(|d| d.member) {
                    todo.push((j, g.to_string()));
                }
            } else {
                todo.push((i, x.to_string()));
            }
        }
    }
    on
}

impl<'a> Gate<'a> {
    fn new(ctx: &WorkspaceCtx<'a>, deps: &mut BTreeSet<String>) -> Self {
        let manifest = |dir: &str| {
            let rel = if dir.is_empty() {
                "Cargo.toml".to_string()
            } else {
                format!("{dir}/Cargo.toml")
            };
            ctx.read(&rel)
                .and_then(|t| toml::from_str::<toml::Table>(&t).ok())
        };
        let crates = ctx.crates();
        let docs: Vec<Option<toml::Table>> = crates.iter().map(|c| manifest(&c.dir)).collect();
        for d in docs.iter().flatten() {
            manifest_strings(&toml::Value::Table(d.clone()), &mut BTreeSet::new(), deps);
        }
        // The root manifest (`[workspace.dependencies]`), when it is no member's.
        let root = manifest("");
        if !crates.iter().any(|c| c.dir.is_empty())
            && let Some(d) = &root
        {
            manifest_strings(&toml::Value::Table(d.clone()), &mut BTreeSet::new(), deps);
        }
        let ws_deps = root
            .as_ref()
            .and_then(|r| r.get("workspace"))
            .and_then(toml::Value::as_table)
            .and_then(|w| w.get("dependencies"))
            .and_then(toml::Value::as_table);
        let names: Vec<&str> = crates.iter().map(|c| c.name.as_str()).collect();
        let sets = features_on(&names, &docs, ws_deps);
        let on = crates
            .iter()
            .zip(sets)
            .zip(&docs)
            .map(|((c, s), d)| (c.name.as_str(), d.is_some().then_some(s)))
            .collect();
        let crate_of: BTreeMap<&str, &str> = ctx
            .ws
            .files
            .iter()
            .filter_map(|f| Some((f.path.as_str(), crates.get(f.crate_index?)?.name.as_str())))
            .collect();
        let mut gate = Gate {
            on,
            crate_of,
            off_files: BTreeMap::new(),
        };
        gate.off_files = gate.gated_files(&ctx.ws.files);
        gate
    }

    /// Files compiled only under a `mod` gated on features that are off, with one such feature.
    fn gated_files(&self, files: &'a [ParsedFile]) -> BTreeMap<&'a str, String> {
        let mut off_files = BTreeMap::new();
        for f in files {
            for m in f.mods.iter().filter(|m| m.path_attr.is_none()) {
                let Some(feat) = self.all_off(f.path.as_str(), &m.cfg_features) else {
                    continue;
                };
                let base = f.path.strip_suffix(".rs").unwrap_or(&f.path);
                let dir = match base.rsplit_once('/') {
                    Some((d, "lib" | "main" | "mod")) => d.to_string(),
                    _ => base.to_string(),
                };
                let child = format!("{dir}/{}", m.name);
                for g in files {
                    let p = g.path.as_str();
                    if p == format!("{child}.rs") || p.starts_with(&format!("{child}/")) {
                        off_files.insert(p, feat.clone());
                    }
                }
            }
        }
        off_files
    }

    /// One of `features` when every one is off for the crate of file `path` (`None` for none).
    fn all_off(&self, path: &str, features: &[String]) -> Option<String> {
        let krate = self.crate_of.get(path)?;
        let on = self.on.get(krate)?.as_ref()?;
        (!features.is_empty() && features.iter().all(|f| !on.contains(f)))
            .then(|| features[0].clone())
    }

    /// The feature that compiles `line` of `f` out of plain `cargo doc`, if one does.
    fn off_line(&self, f: &ParsedFile, line: u32) -> Option<String> {
        if let Some(feat) = self.off_files.get(f.path.as_str()) {
            return Some(feat.clone());
        }
        f.feature_spans
            .iter()
            .filter(|(a, b, _)| *a <= line && line <= *b)
            .find(|(_, _, fs)| self.all_off(&f.path, fs).is_some())
            .map(|(_, _, fs)| fs[0].clone())
    }
}

impl Rule {
    /// Why the link with these segments is broken, if the rule is sure it is. `open_glob`: the
    /// linking file imports a glob whose names the rule cannot list. `krate`: the linking file's
    /// crate (a function not declared `pub` in another crate is never in scope there).
    fn fault(
        &self,
        segs: &[String],
        defs: &Defs,
        crates: &BTreeSet<String>,
        open_glob: bool,
        krate: Option<usize>,
    ) -> Option<String> {
        let explicit_local = matches!(segs[0].as_str(), "crate" | "self" | "super" | "Self");
        let single = segs.len() == 1;
        let mut segs = segs;
        while segs.len() > 1 && matches!(segs[0].as_str(), "crate" | "self" | "super" | "Self") {
            segs = &segs[1..];
        }
        if self.external_roots.contains(&segs[0]) {
            return None;
        }
        let name = segs.last()?;
        if matches!(name.as_str(), "crate" | "self" | "super" | "Self") {
            return None;
        }
        let local = explicit_local || (segs.len() > 1 && crates.contains(&segs[0]));
        if segs.len() >= 2 {
            let owner = &segs[segs.len() - 2];
            let key = (owner.clone(), name.clone());
            if defs.owner_ghost.contains(&key)
                && !defs.owner_plain.contains(&key)
                && defs.owners.get(owner).copied().unwrap_or(0) <= 1
            {
                return Some(format!(
                    "`{owner}::{name}` is a Verus ghost item (spec/proof fn), which plain `cargo doc` \
                     erases: the link is broken there"
                ));
            }
            if !defs.plain_in(owner, krate)
                && !defs.ghost.contains(owner)
                && let Some(feat) = defs.gated.get(owner)
            {
                return Some(gated_msg(owner, feat));
            }
        }
        if defs.plain_in(name, krate) {
            return None;
        }
        if defs.ghost.contains(name) {
            return Some(format!(
                "`{name}` is defined only as a Verus ghost item (spec/proof fn), which plain `cargo doc` \
                 erases: the link is broken there"
            ));
        }
        if let Some(feat) = defs.gated.get(name) {
            return Some(gated_msg(name, feat));
        }
        if local && !defs.idents.contains(name) {
            return Some(format!(
                "`{name}` occurs nowhere in the workspace's code (deleted or renamed?): the link is broken"
            ));
        }
        if single
            && !open_glob
            && !defs.idents.contains(name)
            && !defs.dep_crates.contains(name)
            && !crates.contains(name)
            && !PRELUDE.split_whitespace().any(|p| p == name)
        {
            return Some(format!(
                "`{name}` is defined nowhere: no item, import or identifier of the workspace has that \
                 name, so rustdoc cannot resolve it"
            ));
        }
        None
    }

    /// Does the file import a glob from outside the workspace that is not a `closed_globs` entry.
    fn open_glob(&self, f: &ParsedFile, crates: &BTreeSet<String>) -> bool {
        f.use_paths.iter().any(|u| {
            let Some(base) = u.path.strip_suffix("::*") else {
                return false;
            };
            let root = base.split("::").next().unwrap_or(base);
            !matches!(root, "crate" | "self" | "super")
                && !crates.contains(root)
                && !self.closed_globs.contains(base)
        })
    }
}

fn gated_msg(name: &str, feat: &str) -> String {
    format!(
        "`{name}` is defined only under feature `{feat}` (or features like it), which plain \
         `cargo doc --workspace` leaves off: the link is broken there"
    )
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut defs = Defs::default();
        let gate = Gate::new(ctx, &mut defs.dep_crates);
        for f in &ctx.ws.files {
            defs.add(f, &gate);
        }
        let crates: BTreeSet<String> = ctx
            .crates()
            .iter()
            .map(|c| c.name.replace('-', "_"))
            .collect();
        let by_path: BTreeMap<&str, &ParsedFile> =
            ctx.ws.files.iter().map(|f| (f.path.as_str(), f)).collect();
        let mut reexports: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
        for f in ctx.files() {
            let Some(c) = ctx.crate_of(f) else { continue };
            if gate.off_files.contains_key(f.path.as_str()) {
                continue;
            }
            // In a module that is not public only what a `pub use` of its crate names is judged, and only by **private**.
            let shown_by_use = (!file_public(&c.dir, &f.path, &by_path)).then(|| {
                reexports
                    .entry(c.dir.as_str())
                    .or_insert_with(|| reexported(&c.dir, &by_path))
            });
            if shown_by_use.as_ref().is_some_and(|n| n.is_empty()) {
                continue;
            }
            let lines: Vec<&str> = f.source.lines().collect();
            let in_string = string_lines(&f.tokens);
            let open_glob = self.open_glob(f, &crates);
            let inline_mods = inline_mod_spans(&f.tokens);
            for link in doc_links(&f.source) {
                if shown_by_use
                    .as_ref()
                    .is_some_and(|names| !named(f, &lines, link.line, names))
                {
                    continue;
                }
                if f.is_test_line(link.line) || in_string.contains(&link.line) {
                    continue;
                }
                let Some(exported) = documented(f, &lines, link.line, &gate, &defs) else {
                    continue;
                };
                let Some(segs) = segments(&link.target) else {
                    continue;
                };
                let k = f.crate_index;
                let first = match shown_by_use {
                    None => self.fault(&segs, &defs, &crates, open_glob, k),
                    Some(_) => None,
                };
                let fault = first.or_else(|| {
                    let private = Private {
                        file: f,
                        dir: &c.dir,
                        files: &by_path,
                        gate: &gate,
                        defs: &defs,
                    };
                    (exported
                        && !inline_mods
                            .iter()
                            .any(|&(a, b)| a <= link.line && link.line <= b))
                    .then(|| private.fault(&segs))
                    .flatten()
                });
                if let Some(msg) = fault {
                    out.push(
                        Diagnostic::at(&f.path, link.line, link.col, format!("doc link [`{}`]: {msg}", link.target))
                            .help("link a plain item, or write the name as a plain code span (`name`) without brackets"),
                    );
                }
            }
        }
    }
}

/// The line spans of inline `mod name { .. }` bodies: a link there resolves in that module's
/// scope, which the file's top-level items do not describe.
fn inline_mod_spans(toks: &[Tok]) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        if !t.is_ident("mod")
            || !toks.get(i + 1).is_some_and(|n| n.kind == TokKind::Ident)
            || !toks
                .get(i + 2)
                .is_some_and(|n| n.kind == TokKind::Open && n.text == "{")
        {
            continue;
        }
        let mut depth = 0u32;
        let mut end = u32::MAX;
        for u in &toks[i + 2..] {
            match u.kind {
                TokKind::Open => depth += 1,
                TokKind::Close => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        end = u.line;
                        break;
                    }
                }
                _ => {}
            }
        }
        out.push((t.line, end));
    }
    out
}

/// The **private** check: a link in the doc of an exported item whose target resolves to an item
/// that is not `pub` (rustdoc's `private_intra_doc_links`, an error under `-D warnings`).
struct Private<'a, 'b> {
    /// The linking file.
    file: &'a ParsedFile,
    /// Its crate's directory.
    dir: &'a str,
    files: &'b BTreeMap<&'a str, &'a ParsedFile>,
    gate: &'b Gate<'a>,
    defs: &'b Defs,
}

impl<'a> Private<'a, '_> {
    /// Why the link with these segments names a non-`pub` item, if the rule is sure. It resolves
    /// `name`, `self::name` and `crate::m::name` (`m` a module file of the crate) among the
    /// module's top-level items, and `Owner::name` among the members of a type `Owner` that the
    /// workspace defines once, at the top level of the linking file.
    fn fault(&self, segs: &[String]) -> Option<String> {
        let segs = if segs[0] == "self" { &segs[1..] } else { segs };
        match segs {
            [name] => self.in_module(self.file, name),
            [first, rest @ ..] if first == "crate" && !rest.is_empty() => {
                let (name, mods) = rest.split_last()?;
                self.in_module(self.module_file(mods)?, name)
            }
            [owner, name] if !matches!(owner.as_str(), "crate" | "super" | "Self") => {
                self.member(owner, name)
            }
            _ => None,
        }
    }

    /// The file of module `crate::mods` in the linking file's crate.
    fn module_file(&self, mods: &[String]) -> Option<&'a ParsedFile> {
        let src = if self.dir.is_empty() {
            "src".to_string()
        } else {
            format!("{}/src", self.dir)
        };
        if mods.is_empty() {
            return self.files.get(format!("{src}/lib.rs").as_str()).copied();
        }
        let join = mods.join("/");
        self.files
            .get(format!("{src}/{join}.rs").as_str())
            .or_else(|| self.files.get(format!("{src}/{join}/mod.rs").as_str()))
            .copied()
    }

    /// `name` resolved among the top-level items of module file `g`: refused when some item
    /// defines it, every such item is a live non-`pub` one, and no import or macro binds it.
    fn in_module(&self, g: &ParsedFile, name: &str) -> Option<String> {
        let mut found = false;
        for s in &g.surface {
            if s.keyword == "use" {
                let bound = s
                    .rename
                    .as_deref()
                    .unwrap_or_else(|| s.name.rsplit("::").next().unwrap_or(&s.name));
                // A glob never shadows a top-level item, so only a named import counts.
                if bound == name {
                    return None;
                }
                continue;
            }
            if s.name != name {
                continue;
            }
            if s.public || !self.live(g, s.keyword, name, s.line) {
                return None;
            }
            found = true;
        }
        let macro_def = g
            .tokens
            .windows(3)
            .any(|w| w[0].is_ident("macro_rules") && w[1].is_punct("!") && w[2].text == name);
        (found && !macro_def).then(|| private_msg(name, "an item"))
    }

    /// Is the top-level item of `g` named `name` on `line` compiled into plain `cargo doc`: not
    /// test code, not under an off feature, not ghost-only, and (a `fn`) an exec function.
    fn live(&self, g: &ParsedFile, keyword: &str, name: &str, line: u32) -> bool {
        if g.is_test_line(line) || self.gate.off_line(g, line).is_some() {
            return false;
        }
        match keyword {
            "fn" => g.fns.iter().any(|f| {
                f.name == name
                    && f.line == line
                    && f.mode == FnMode::Exec
                    && f.impl_self.is_none()
                    && !f.in_trait
            }),
            "mod" => g.mods.iter().any(|m| {
                m.name == name
                    && m.line == line
                    && !m.cfg_test
                    && m.cfg_features.is_empty()
                    && m.path_attr.is_none()
                    && !m
                        .attr_lines
                        .iter()
                        .any(|&l| ghost_only_attr(g.line_text(l)))
            }),
            _ => !g
                .line_text(line.saturating_sub(1))
                .contains("verus_keep_ghost"),
        }
    }

    /// `Owner::name`: refused when `Owner` is a type the workspace defines once, at the top level
    /// of the linking file, and every member `name` of it is a non-`pub` inherent exec method or a
    /// non-`pub` field: no trait method, variant or public member of that name.
    fn member(&self, owner: &str, name: &str) -> Option<String> {
        let local = self
            .file
            .surface
            .iter()
            .any(|s| s.name == owner && matches!(s.keyword, "struct" | "enum" | "union"));
        if !local || self.defs.owners.get(owner).copied().unwrap_or(0) != 1 {
            return None;
        }
        let mut found = false;
        for g in self.files.values() {
            for f in g.fns.iter().filter(|f| f.name == name) {
                if f.in_trait || f.impl_trait.is_some() {
                    // A trait method of that name may be the target.
                    return None;
                }
                if f.impl_self.as_deref() != Some(owner) {
                    continue;
                }
                if f.public
                    || f.mode != FnMode::Exec
                    || g.is_test_line(f.line)
                    || self.gate.off_line(g, f.line).is_some()
                {
                    return None;
                }
                found = true;
            }
            for x in g
                .fields
                .iter()
                .filter(|x| x.strukt == owner && x.name == name)
            {
                if x.public || g.is_test_line(x.line) || self.gate.off_line(g, x.line).is_some() {
                    return None;
                }
                found = true;
            }
        }
        // A variant of that name is public with its enum.
        let variant = self
            .defs
            .owner_plain
            .contains(&(owner.to_string(), name.to_string()))
            && !found;
        (found && !variant).then(|| private_msg(&format!("{owner}::{name}"), "a member"))
    }
}

fn private_msg(name: &str, what: &str) -> String {
    format!(
        "`{name}` resolves to {what} that is not `pub` (private, `pub(crate)` or restricted), and \
         this item's doc is public: rustdoc refuses the link (`private_intra_doc_links`)"
    )
}

/// The lines inside multi-line string literals (a `//!` line in a raw string is text, not a doc).
fn string_lines(toks: &[Tok]) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    for t in toks.iter().filter(|t| t.kind == TokKind::Literal) {
        let n = u32::try_from(t.text.matches('\n').count()).unwrap_or(0);
        out.extend(t.line + 1..=t.line + n);
    }
    out
}

/// An attribute line that keeps its item only in a Verus build (`cfg(verus_keep_ghost)`, not under `not`).
fn ghost_only_attr(line: &str) -> bool {
    line.contains("verus_keep_ghost") && !line.contains("not(")
}

/// Does plain `cargo doc` document the file: a library crate's `src/lib.rs`, or a module file every
/// declaration on whose path is a `pub mod` not gated on `cfg(verus_keep_ghost)`. Binaries, tests,
/// `#[path]` modules and anything else it cannot place are not judged.
fn file_public(dir: &str, path: &str, files: &BTreeMap<&str, &ParsedFile>) -> bool {
    let src = if dir.is_empty() {
        "src".to_string()
    } else {
        format!("{dir}/src")
    };
    let Some(rel) = path.strip_prefix(&format!("{src}/")) else {
        return false;
    };
    if rel == "lib.rs" {
        return true;
    }
    let Some(stem) = rel.strip_suffix(".rs") else {
        return false;
    };
    let mut mods: Vec<&str> = stem.split('/').collect();
    if mods.last() == Some(&"mod") {
        mods.pop();
    }
    if mods.is_empty() || mods[0] == "main" || mods[0] == "bin" || mods[0] == "lib" {
        return false;
    }
    for k in 0..mods.len() {
        let parent = if k == 0 {
            files.get(format!("{src}/lib.rs").as_str()).copied()
        } else {
            let join = mods[..k].join("/");
            files
                .get(format!("{src}/{join}.rs").as_str())
                .or_else(|| files.get(format!("{src}/{join}/mod.rs").as_str()))
                .copied()
        };
        let Some(parent) = parent else { return false };
        let declared = parent
            .surface
            .iter()
            .any(|s| s.keyword == "mod" && s.name == mods[k]);
        let public = parent
            .surface
            .iter()
            .any(|s| s.keyword == "mod" && s.name == mods[k] && s.public)
            || (!declared && macro_pub_mod(&parent.tokens, mods[k]));
        let ghost = parent.mods.iter().any(|m| {
            m.name == mods[k]
                && (m.path_attr.is_some()
                    || m.cfg_test
                    || m.attr_lines
                        .iter()
                        .any(|&l| ghost_only_attr(parent.line_text(l))))
        });
        if !public || ghost {
            return false;
        }
    }
    true
}

/// The names that the `pub use` lines of the crate's public modules give, each of a path that begins in the crate itself (`crate`, `self`, `super` or a module that the file declares) and under
/// its own name. A glob gives none, and neither does a path into another crate.
fn reexported(dir: &str, files: &BTreeMap<&str, &ParsedFile>) -> BTreeSet<String> {
    let src = if dir.is_empty() {
        "src/".to_string()
    } else {
        format!("{dir}/src/")
    };
    let mut out = BTreeSet::new();
    for (path, f) in files.range(src.as_str()..) {
        if !path.starts_with(&src) {
            break;
        }
        if !file_public(dir, path, files) {
            continue;
        }
        for s in f.surface.iter().filter(|s| s.keyword == "use" && s.public) {
            let mut path = s.name.split("::").collect::<Vec<_>>().into_iter();
            let first = path.next().unwrap_or_default();
            let own = matches!(first, "crate" | "self" | "super")
                || f.mods.iter().any(|m| m.name == first && !m.cfg_test);
            let Some(name) = path.next_back().filter(|n| own && *n != "*") else {
                continue;
            };
            if s.rename.as_deref().is_none_or(|r| r == name) && !f.is_test_line(s.line) {
                out.insert(name.to_string());
            }
        }
    }
    out
}

/// Is the outer doc that holds `line` one of a top-level item of `names`, or of a method of an inherent impl of a type of `names`.
fn named(f: &ParsedFile, lines: &[&str], line: u32, names: &BTreeSet<String>) -> bool {
    let at = |n: u32| lines.get(n as usize - 1).copied().unwrap_or("");
    if at(line).trim_start().starts_with("//!") {
        return false;
    }
    let mut end = line;
    while (end as usize) < lines.len() && doc_body(at(end + 1)).is_some() {
        end += 1;
    }
    // The first item behind the doc.
    let Some(item) = f
        .items
        .iter()
        .filter(|i| i.line > end)
        .min_by_key(|i| i.line)
    else {
        return false;
    };
    if item.kind == ItemKind::Fn
        && let Some(func) = f
            .fns
            .iter()
            .find(|g| g.line == item.line && g.name == item.name)
    {
        // A method is shown with its type, a function by its own name.
        let owner = func.impl_self.as_ref().unwrap_or(&item.name);
        return func.impl_trait.is_none() && !func.in_trait && names.contains(owner);
    }
    names.contains(&item.name)
}

/// Does a `macro_rules!` of the file declare module `name` as `pub`: some macro body emits
/// `pub mod $x`, no macro body emits a non-`pub` `mod $x` or mentions `verus_keep_ghost` or
/// `test`, and `name` is an identifier of the file outside the macro bodies (the invocation).
fn macro_pub_mod(toks: &[Tok], name: &str) -> bool {
    let mut emits = false;
    let mut outside = false;
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        if t.is_ident("macro_rules")
            && toks.get(i + 1).is_some_and(|n| n.is_punct("!"))
            && toks.get(i + 3).is_some_and(|n| n.kind == TokKind::Open)
        {
            let mut depth = 0u32;
            let mut j = i + 3;
            while j < toks.len() {
                match toks[j].kind {
                    TokKind::Open => depth += 1,
                    TokKind::Close => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
                if toks[j].is_ident("verus_keep_ghost") || toks[j].is_ident("test") {
                    return false;
                }
                if toks[j].is_ident("mod") && toks.get(j + 1).is_some_and(|n| n.is_punct("$")) {
                    let vis = j.checked_sub(1).map(|p| &toks[p]);
                    if !vis.is_some_and(|v| v.is_ident("pub")) {
                        return false;
                    }
                    emits = true;
                }
                j += 1;
            }
            i = j + 1;
            continue;
        }
        if t.kind == TokKind::Ident && t.text == name {
            outside = true;
        }
        i += 1;
    }
    emits && outside
}

/// The self type of an inherent `impl` whose keyword is on `line`: the last identifier outside
/// `<..>` before the body or `where` (`None` for a trait impl or when it cannot tell).
fn inherent_self(toks: &[Tok], line: u32) -> Option<String> {
    let at = toks
        .iter()
        .position(|t| t.line == line && t.is_ident("impl"))?;
    let mut depth = 0u32;
    let mut last = None;
    for t in &toks[at + 1..] {
        if t.is_punct("<") {
            depth += 1;
        } else if t.is_punct(">") {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && (t.is_ident("for") || t.is_punct(";")) {
            return None;
        } else if depth == 0 && (t.is_ident("where") || (t.kind == TokKind::Open && t.text == "{"))
        {
            break;
        } else if depth == 0 && t.kind == TokKind::Ident {
            last = Some(t.text.to_string());
        }
    }
    last
}

/// Does plain `cargo doc` see the doc comment holding `line`: an inner (`//!`) doc of the file, or
/// the outer doc of a public item that survives erasure (not a `spec fn` or `proof fn`, not gated
/// on `cfg(verus_keep_ghost)` or on features that are off), of a public `broadcast group` (erasure
/// keeps a stub of it), of a variant of a public enum, of a public field of a public struct, or of
/// an impl of a public type or trait. Docs of a variant's fields and other places are not judged.
/// `Some(exported)`: rendered, and `exported` when the rule is sure the item is public API too
/// (rustdoc's `private_intra_doc_links` judges only those): a top-level item, a method of a
/// public type, or a field or impl as above. A method of a non-public type, a trait's own
/// method and a nested item are rendered or not, but never `exported`.
fn documented(
    f: &ParsedFile,
    lines: &[&str],
    line: u32,
    gate: &Gate<'_>,
    defs: &Defs,
) -> Option<bool> {
    let at = |n: u32| lines.get(n as usize - 1).copied().unwrap_or("");
    if at(line).trim_start().starts_with("//!") {
        return Some(true);
    }
    // The end of the doc block, then the attributes up to the item's first code line.
    let mut n = line;
    while (n as usize) < lines.len() && doc_body(at(n + 1)).is_some() {
        n += 1;
    }
    let first = n + 1;
    let mut code = first;
    while (code as usize) <= lines.len() {
        let t = at(code).trim_start();
        if t.is_empty() || t.starts_with("//") {
            code += 1;
        } else if t.starts_with("#[") || t.starts_with("#!") {
            if ghost_only_attr(t) {
                return None;
            }
            // A multi-line attribute ends at its closing `]`.
            while (code as usize) < lines.len() && !at(code).trim_end().ends_with(']') {
                code += 1;
                if ghost_only_attr(at(code)) {
                    return None;
                }
            }
            code += 1;
        } else {
            break;
        }
    }
    if gate.off_line(f, first).is_some() || gate.off_line(f, code).is_some() {
        return None;
    }
    let shown = |name: &str| defs.public_types.contains(name) || !defs.all_types.contains(name);
    let text = at(code).trim_start();
    if (text.starts_with("impl") && text[4..].starts_with(['<', ' ']))
        || text.starts_with("unsafe impl ")
    {
        let ok = f.trait_impls.iter().find(|t| t.line == code).map_or_else(
            || inherent_self(&f.tokens, code).is_some_and(|s| defs.public_types.contains(&s)),
            |ti| ti.self_type.as_deref().is_some_and(shown) && shown(ti.trait_name.as_str()),
        );
        return ok.then_some(true);
    }
    if let Some(field) = f.fields.iter().find(|x| x.line == code) {
        let ok = field.public && f.types.iter().any(|t| t.name == field.strukt && t.public);
        return ok.then_some(true);
    }
    if let Some(g) = f
        .broadcast_groups
        .iter()
        .find(|g| g.line >= first && g.line <= code)
    {
        // Erasure keeps a stub of a `broadcast group` (unlike a spec or proof fn), so its doc renders.
        return (g.public && !g.ghost_only).then_some(true);
    }
    let Some(item) = f.items.iter().find(|i| i.line >= first && i.line <= code) else {
        // A variant of a public enum: rustdoc renders its doc on the enum's page.
        let v = f
            .variants
            .iter()
            .find(|v| v.line >= first && v.line <= code)?;
        let exported = f
            .surface
            .iter()
            .any(|s| s.public && s.name == v.enum_name && s.line == v.enum_line);
        return (v.public && !v.ghost_only).then_some(exported);
    };
    let top = f
        .surface
        .iter()
        .any(|s| s.public && s.name == item.name && s.line == item.line);
    if item.kind == ItemKind::Fn {
        let func = f
            .fns
            .iter()
            .find(|g| g.line == item.line && g.name == item.name)
            .filter(|g| g.mode == FnMode::Exec && g.public)?;
        let exported = match (&func.impl_self, &func.impl_trait) {
            _ if func.in_trait => false,
            (None, None) => top,
            (Some(ty), None) => defs.public_types.contains(ty),
            (Some(ty), Some(tr)) => shown(ty) && shown(tr),
            (None, Some(_)) => false,
        };
        return Some(exported);
    }
    item.public.then_some(top)
}

#[cfg(test)]
mod tests {
    use super::{Link, doc_links, segments};
    use crate::check_snippet;

    /// No finding.
    const NONE: [(String, u32); 0] = [];

    fn found(files: &[(&str, &str)]) -> Vec<(String, u32)> {
        check_snippet("doc_link_targets", "", files)
            .unwrap()
            .iter()
            .map(|d| (d.file.clone().unwrap_or_default(), d.line))
            .collect()
    }

    fn one(src: &str) -> Vec<u32> {
        found(&[("a/src/lib.rs", src)])
            .into_iter()
            .map(|(_, l)| l)
            .collect()
    }

    #[test]
    fn a_link_to_a_spec_fn_is_refused() {
        let src = "verus! {\n/// See [`inv`].\npub fn f() {}\npub open spec fn inv() -> bool { true }\n}\n";
        assert_eq!(one(src), [2]);
    }

    #[test]
    fn a_link_to_a_proof_fn_is_refused_in_every_link_form() {
        let src = "verus! {\n/// [`lemma_a`], [the lemma](lemma_a), [it][x], [`crate::m::lemma_a()`].\n///\n\
                   /// [x]: lemma_a\npub fn f() {}\nproof fn lemma_a() {}\n}\n";
        assert_eq!(one(src), [2, 2, 2, 2, 4]);
    }

    #[test]
    fn a_trait_spec_fn_is_refused_even_when_another_owner_has_a_plain_fn_of_that_name() {
        let src = "verus! {\npub trait Runner {\n    spec fn chains(&self) -> bool;\n    \
                   /// Exec form of [`Runner::chains`].\n    fn takes_chains(&self) -> bool;\n}\n\
                   pub struct Other;\nimpl Other { pub fn chains(&self) -> bool { true } }\n}\n";
        assert_eq!(one(src), [4]);
        // The unqualified name has a plain definition (Other::chains), so it passes.
        let unq = src.replace("[`Runner::chains`]", "[`chains`]");
        assert_eq!(one(&unq), Vec::<u32>::new());
    }

    #[test]
    fn links_to_plain_items_pass() {
        let src = "#[macro_export]\nmacro_rules! mk { () => {} }\npub mod m {}\npub const C: u8 = 1;\n\
                   pub struct S { pub fld: u8 }\npub enum E { A, #[doc(hidden)] B(u8), C { x: u8 } }\n\
                   pub trait T { fn t(&self); }\nimpl S { pub fn go(&self) {} }\n\
                   /// [`mk!`], [`m`], [`C`], [`S`], [`S::fld`], [`E::A`], [`E::B`], [`E::C`], [`T::t`], [`S::go`], [`go()`]\n\
                   pub fn f() {}\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn a_plain_and_a_ghost_definition_of_one_name_pass() {
        // A plain fn of the name exists, so rustdoc may well resolve the link: never refused.
        let src = "verus! {\n/// [`view`]\npub fn f() {}\nspec fn view() -> int { 0 }\n}\npub fn view() {}\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn external_and_unknown_names_pass() {
        let src = "/// [`std::vec::Vec::len`], [`Vec`], [`vstd::seq::Seq::len`], [`HashMap::get`], [`u32`], [`vec!`]\n\
                   pub fn f() {}\nverus! { spec fn len() -> int { 0 } }\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn a_bare_name_nothing_defines_is_refused() {
        // #15940's [`rec_table`]: a concept named in prose, with no item (only `rec_table_len`).
        let src = "use vstd::prelude::*;\n/// [`rec_table`], [`rec_table_len`], [`serde`], [`a`], [`self`]\n\
                   pub fn f() -> u32 { rec_table_len() }\npub fn rec_table_len() -> u32 { 0 }\n";
        let manifest = "[package]\nname = \"a\"\n[dependencies]\nserde = \"1\"\n";
        let got = found(&[("a/Cargo.toml", manifest), ("a/src/lib.rs", src)]);
        assert_eq!(got, [("a/src/lib.rs".to_string(), 2)]);
        // A glob import from outside the workspace may bring the name: not judged.
        let open = src.replace("use vstd::prelude::*;", "use other::*;");
        assert_eq!(
            found(&[("a/Cargo.toml", manifest), ("a/src/lib.rs", &open)]),
            NONE
        );
    }

    #[test]
    fn a_link_to_an_item_under_an_off_feature_is_refused() {
        // #15871's [`BigramPin`]: the type is compiled only with feature dev-serve, which cargo doc leaves off.
        let src = "//! [`BigramPin`], [`BigramPin::certify`], [`m::Inner`]\n\
                   /// [`BigramPin::certify`] (the gated item's own doc is never rendered)\n\
                   #[cfg(feature = \"dev-serve\")]\npub struct BigramPin;\n\
                   #[cfg(feature = \"dev-serve\")]\nimpl BigramPin { pub fn certify() {} }\n\
                   #[cfg(any(test, feature = \"dev-serve\"))]\npub mod m;\n";
        let m = "pub struct Inner;\n";
        let manifest = |feats: &str| format!("[package]\nname = \"a\"\n[features]\n{feats}\n");
        let run = |feats: &str, other: Option<&str>| {
            let man = manifest(feats);
            let mut files = vec![
                ("a/Cargo.toml", man.as_str()),
                ("a/src/lib.rs", src),
                ("a/src/m.rs", m),
            ];
            if let Some(o) = other {
                files.push(("b/Cargo.toml", o));
                files.push(("b/src/lib.rs", "pub fn g() {}\n"));
            }
            found(&files)
                .into_iter()
                .map(|(_, l)| l)
                .collect::<Vec<u32>>()
        };
        assert_eq!(run("default = []\ndev-serve = []", None), [1, 1, 1]);
        // On by default (directly or through another default feature): passes.
        assert_eq!(
            run(
                "default = [\"dev\"]\ndev = [\"dev-serve\"]\ndev-serve = []",
                None
            ),
            Vec::<u32>::new()
        );
        // Another member turns it on (unified in `cargo doc --workspace`): passes; a dev-dependency does not.
        let dep = "[package]\nname = \"b\"\n[dependencies]\na = { path = \"../a\", features = [\"dev-serve\"] }\n";
        assert_eq!(run("dev-serve = []", Some(dep)), Vec::<u32>::new());
        let dev = dep.replace("[dependencies]", "[dev-dependencies]");
        assert_eq!(run("dev-serve = []", Some(dev.as_str())), [1, 1, 1]);
        // #16100's shape: another member's non-default feature forwards to it (and a test requires
        // that feature). Plain cargo doc leaves both off: refused. The same forward from its default
        // turns it on: passes.
        let fwd = "[package]\nname = \"b\"\n[dependencies]\na = { path = \"../a\" }\n\
                   [features]\nfwd = [\"a/dev-serve\"]\n[[test]]\nname = \"t\"\nrequired-features = [\"fwd\"]\n";
        assert_eq!(run("dev-serve = []", Some(fwd)), [1, 1, 1]);
        let fwd_default = fwd.replace("[features]\n", "[features]\ndefault = [\"fwd\"]\n");
        assert_eq!(
            run("dev-serve = []", Some(fwd_default.as_str())),
            Vec::<u32>::new()
        );
        // An optional dependency's features count only once a turned-on feature enables it.
        let opt = "[package]\nname = \"b\"\n[dependencies]\na = { path = \"../a\", optional = true, features = [\"dev-serve\"] }\n\
                   [features]\nwith-a = [\"dep:a\"]\n";
        assert_eq!(run("dev-serve = []", Some(opt)), [1, 1, 1]);
        let opt_default = opt.replace("[features]\n", "[features]\ndefault = [\"with-a\"]\n");
        assert_eq!(
            run("dev-serve = []", Some(opt_default.as_str())),
            Vec::<u32>::new()
        );
        // No readable manifest: every feature is judged on.
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn a_link_followed_by_a_colon_and_prose_is_a_link() {
        // #15871's list item `- [`BigramPin`]: the CPU toy's ..`: not a reference definition, a link.
        // `[y]: inv "title"` is a definition (its target is judged); `- [x]: inv` defines x (never used).
        let src = "//! - [`inv`]: the invariant.\n//! [`inv`]: then prose\n//! See [`inv`]: it holds.\n\
                   //!\n//! - [x]: inv\n//! [y]: inv \"title\"\nverus! {\nspec fn inv() -> bool { true }\n}\n";
        assert_eq!(one(src), [1, 2, 3, 6]);
    }

    #[test]
    fn field_and_impl_docs_are_judged() {
        // #15926's impl doc naming a proof fn, and a public field's doc naming a spec fn.
        let src = "verus! {\npub trait T { fn t(&self); }\npub struct S {\n    /// [`inv`]\n    pub a: u8,\n    \
                   /// [`inv`]\n    b: u8,\n}\n/// [`lemma_l`]\nimpl T for S { fn t(&self) {} }\n/// [`lemma_l`]\n\
                   impl S { pub fn go(&self) {} }\nstruct P;\n/// [`lemma_l`]\nimpl P { fn go(&self) {} }\n\
                   spec fn inv() -> bool { true }\nproof fn lemma_l() {}\n}\n";
        assert_eq!(one(src), [4, 9, 11]);
    }

    #[test]
    fn a_local_path_to_a_name_the_code_never_mentions_is_refused() {
        // `Gone3` is bare and nothing defines it: refused as undefined.
        let src = "/// [`crate::gone`], [`self::Gone`], [`b::Gone2`], [`crate::here`], [`Gone3`]\npub fn f() { here(); }\n";
        let b = "pub fn g() {}\n";
        assert_eq!(
            found(&[("a/src/lib.rs", src), ("b/src/lib.rs", b)]),
            vec![("a/src/lib.rs".to_string(), 1); 4]
        );
    }

    #[test]
    fn code_is_not_a_link() {
        let src = "verus! {\n/// `[`inv`]` and \\[`inv`] and [`inv`](https://x.y/inv) and [x](#inv)\n///\n\
                   /// ```\n/// [`inv`]\n/// ```\n///\n///     [`inv`]\npub fn f() {}\n// [`inv`]\n\
                   //// [`inv`]\nspec fn inv() -> bool { true }\n}\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn test_code_links_are_not_judged() {
        let src = "#[cfg(test)]\nmod tests {\n    /// [`inv`]\n    fn t() {}\n}\nverus! { spec fn inv() -> bool { true } }\n";
        assert_eq!(one(src), Vec::<u32>::new());
        assert_eq!(
            found(&[
                ("a/tests/t.rs", "/// [`inv`]\nfn t() {}\n"),
                (
                    "a/src/lib.rs",
                    "verus! { spec fn inv() -> bool { true } }\n"
                )
            ]),
            NONE
        );
    }

    #[test]
    fn docs_rustdoc_never_renders_are_not_judged() {
        // The doc of a ghost item (erased), of a private item, of a cfg(verus_keep_ghost) item.
        let src = "verus! {\n/// [`inv`]\npub open spec fn other() -> bool { true }\n/// [`inv`]\nfn private() {}\n\
                   /// [`inv`]\n#[cfg(verus_keep_ghost)]\npub fn kept() {}\n/// [`inv`]\n#[inline]\npub fn shown() {}\n\
                   spec fn inv() -> bool { true }\n}\n";
        assert_eq!(one(src), [9]);
    }

    #[test]
    fn a_public_broadcast_group_doc_is_judged() {
        // A broadcast group survives erasure as a stub whose doc rustdoc renders (its member
        // lemmas' docs do not): the group's link to the closed spec fn is refused, the lemma's is
        // not. A `pub(crate)` or cfg(verus_keep_ghost) group is not rendered.
        let src = "verus! {\npub closed spec fn args_of() -> int { 0 }\n/// [`args_of`]\n\
                   pub broadcast proof fn lemma_a()\n    ensures args_of() == 0,\n{\n}\n\
                   /// **What [`args_of`] holds**.\n#[allow(clippy::panic)]\npub broadcast group group_a {\n    lemma_a,\n}\n\
                   /// [`args_of`]\npub(crate) broadcast group group_b {\n    lemma_a,\n}\n\
                   /// [`args_of`]\n#[cfg(verus_keep_ghost)]\npub broadcast group group_c {\n    lemma_a,\n}\n}\n";
        assert_eq!(one(src), [8]);
    }

    #[test]
    fn a_non_pub_plain_fn_of_another_crate_does_not_hide_a_ghost_link() {
        // A plain fn not declared `pub` is in scope only in its own crate: another crate's private
        // or `pub(crate)` `args_of` leaves crate a's link to its spec fn broken; a `pub` one
        // anywhere, or a private one in crate a itself, may be what the link means (passes).
        let a = "verus! {\npub closed spec fn args_of() -> int { 0 }\npub broadcast proof fn lemma_a()\n    \
                 ensures args_of() == 0,\n{\n}\n/// [`args_of`]\npub broadcast group group_a {\n    lemma_a,\n}\n}\n";
        let at = |other: &str| found(&[("a/src/lib.rs", a), ("b/src/lib.rs", other)]);
        let hit = vec![("a/src/lib.rs".to_string(), 7)];
        assert_eq!(
            at("fn args_of() {}\npub(crate) fn g() { args_of() }\n"),
            hit
        );
        assert_eq!(at("pub(crate) fn args_of() {}\n"), hit);
        assert_eq!(at("pub fn args_of() {}\n"), NONE);
        let own = format!("{a}fn args_of_x() {{}}\nmod m {{ fn args_of() {{}} }}\n");
        assert_eq!(found(&[("a/src/lib.rs", own.as_str())]), NONE);
    }

    #[test]
    fn a_public_enum_variant_doc_is_judged() {
        // A variant's doc renders on its public enum's page: its link to the closed spec fn is
        // refused; the spec fn's own doc (erased) and a private enum's variant are not judged.
        let src = "verus! {\npub enum RunnerErr {\n    /// Device.\n    Device,\n    /// Refused ([`no_row_picks`]).\n\
                   NoDecodeNode,\n    /// [`no_row_picks`]\n    #[allow(dead_code)]\n    Tuple(u8),\n}\n\
                   enum Hidden {\n    /// [`no_row_picks`]\n    A,\n}\n\
                   /// Closed: [`no_row_picks`].\npub closed spec fn no_row_picks() -> bool { true }\n}\n";
        assert_eq!(one(src), [5, 7]);
    }

    #[test]
    fn a_variant_doc_link_to_a_plain_item_passes() {
        let src = "pub enum E {\n    /// [`f`] and [`E::B`]\n    A,\n    B,\n}\npub fn f() {}\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn only_public_module_files_are_judged() {
        let m = "//! [`inv`]\nverus! { spec fn inv() -> bool { true } }\n";
        let lib = "pub mod shown;\nmod hidden;\n#[cfg(verus_keep_ghost)]\npub mod ghost;\n";
        let got = found(&[
            ("a/src/lib.rs", lib),
            ("a/src/shown.rs", m),
            ("a/src/hidden.rs", m),
            ("a/src/ghost.rs", m),
        ]);
        assert_eq!(got, [("a/src/shown.rs".to_string(), 1)]);
    }

    #[test]
    fn doc_text_in_a_string_literal_is_not_a_doc() {
        let src = "pub fn f() -> &'static str {\n    r\"x\n/// [`inv`]\n//! [`inv`]\n\"\n}\nverus! { spec fn inv() -> bool { true } }\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn inner_docs_are_read() {
        let src = "//! The crate; see [`inv`].\nverus! { spec fn inv() -> bool { true } }\n";
        assert_eq!(one(src), [1]);
    }

    #[test]
    fn a_public_doc_linking_a_non_pub_item_is_refused() {
        // #15985's [`group_judged`]: a `pub fn`'s doc links a private fn of its module.
        let src = "verus! {\nfn group_judged() -> bool { true }\n/// Uses [`group_judged`].\npub fn row_match() {}\n\
                   pub(crate) fn a() {}\npub(super) const B: u8 = 0;\npub(in crate) struct C;\npub fn d() {}\n\
                   /// [`a`], [`B`], [`C`], [`d`], [`self::a`], [`crate::a`]\npub fn f() {}\n}\n";
        assert_eq!(one(src), [3, 9, 9, 9, 9, 9]);
        // The doc of a non-pub item is not public: no private link fault.
        let private = src.replace("pub fn row_match", "pub(crate) fn row_match");
        assert_eq!(one(&private), [9, 9, 9, 9, 9]);
    }

    #[test]
    fn inner_field_and_impl_docs_linking_non_pub_items_are_refused() {
        let src = "//! See [`helper`].\nfn helper() {}\npub struct S {\n    /// [`helper`]\n    pub a: u8,\n}\n\
                   /// [`helper`]\nimpl S {}\n";
        assert_eq!(one(src), [1, 4, 7]);
    }

    #[test]
    fn a_non_pub_target_the_rule_cannot_resolve_passes() {
        // An import binds the name; a test-only or ghost item; a link inside an inline module; a
        // method of a private type (never documented); a trait's own method doc; a `super::` path.
        let src = "use crate::m::helper;\n#[cfg(test)]\nfn t_only() {}\nfn h() {}\npub mod m { pub fn helper() {} }\n\
                   pub mod inner {\n    /// [`h`]\n    pub fn x() {}\n}\nstruct P;\nimpl P {\n    /// [`h`]\n    pub fn y() {}\n}\n\
                   pub trait T {\n    /// [`h`]\n    fn z(&self);\n}\n\
                   /// [`helper`], [`t_only`], [`super::h`], [`m::h`]\npub fn f() {}\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn a_crate_path_to_a_non_pub_item_of_a_module_file_is_refused() {
        let lib = "pub mod m;\n/// [`crate::m::hidden`], [`crate::m::shown`], [`crate::gone::x`]\npub fn f() { x(); }\n";
        let m = "fn hidden() {}\npub fn shown() {}\n";
        assert_eq!(
            found(&[("a/src/lib.rs", lib), ("a/src/m.rs", m)]),
            [("a/src/lib.rs".to_string(), 2)]
        );
    }

    #[test]
    fn a_link_to_a_non_pub_member_of_a_local_type_is_refused() {
        let src = "pub struct S {\n    a: u8,\n    pub b: u8,\n}\nimpl S {\n    fn p(&self) {}\n    pub fn q(&self) {}\n    \
                   fn shared(&self) {}\n}\npub trait Tr { fn shared(&self); }\npub enum E { V }\n\
                   /// [`S::a`], [`S::b`], [`S::p`], [`S::q`], [`S::shared`], [`E::V`], [`Tr::shared`]\npub fn f() {}\n\
                   /// [`S::p`]\nimpl S {\n    /// [`Self::p`], [`S::p`]\n    pub fn r(&self) {}\n}\n";
        assert_eq!(one(src), [12, 12, 14, 16]);
        // A type of that name elsewhere in the workspace: which one the link means is not judged.
        assert_eq!(
            found(&[("a/src/lib.rs", src), ("b/src/lib.rs", "pub struct S;\n")]),
            NONE
        );
    }

    #[test]
    fn a_module_a_macro_declares_pub_is_judged() {
        // #15990's checker/shape.rs: lib.rs declares `pub mod checker` through a macro, and the
        // module doc links two `pub open spec fn`s.
        let lib = "macro_rules! plan_mod {\n    ($name:ident) => {\n        #[cfg(not(feature = \"x\"))]\n        \
                   pub mod $name;\n    };\n}\nplan_mod!(checker);\n";
        let checker = "pub mod shape;\n";
        let shape =
            "//! ([`node_width`])\nverus! {\npub open spec fn node_width() -> nat { 0 }\n}\n";
        let run = |lib: &str| {
            found(&[
                ("a/src/lib.rs", lib),
                ("a/src/checker/mod.rs", checker),
                ("a/src/checker/shape.rs", shape),
            ])
        };
        assert_eq!(run(lib), [("a/src/checker/shape.rs".to_string(), 1)]);
        // A macro emitting a private or ghost-only module, or not invoked for this name: not judged.
        assert_eq!(run(&lib.replace("pub mod $name", "mod $name")), NONE);
        assert_eq!(
            run(&lib.replace("not(feature = \"x\")", "verus_keep_ghost")),
            NONE
        );
        assert_eq!(
            run(&lib.replace("plan_mod!(checker)", "plan_mod!(other)")),
            NONE
        );
    }

    #[test]
    fn targets_normalize() {
        assert_eq!(segments("fn@a::b").unwrap(), ["a", "b"]);
        assert_eq!(segments("Vec<u8>::len()").unwrap(), ["Vec", "len"]);
        assert_eq!(segments("mk!").unwrap(), ["mk"]);
        assert!(segments("https://x").is_none());
        assert!(segments("0, n)").is_none());
        assert!(segments("a b").is_none());
    }

    #[test]
    fn link_columns() {
        assert_eq!(
            doc_links("    /// x [`a::b`]\n"),
            [Link {
                line: 1,
                col: 11,
                target: "a::b".to_string()
            }]
        );
    }

    #[test]
    fn a_doc_in_a_private_module_is_judged_when_a_pub_use_shows_its_item() {
        let lib = "mod server;\nmod passes;\nmod hidden;\npub use server::{Server, PINS};\npub use other::Far;\n";
        let server = "pub struct Server;\nconst FORM: u8 = 1;\n/// As [`FORM`] says.\npub const PINS: u8 = FORM;\n\
                      /// As [`FORM`] says.\npub const ALONE: u8 = FORM;\n/// [`Gone`] and [`FORM`].\npub struct Far;\n";
        let passes = "use crate::server::Server;\nimpl Server {\n    /// As [`crate::hidden`] does.\n    pub fn go(&self) {}\n    \
                      /// As [`crate::hidden`] does.\n    fn own(&self) {}\n    /// As [`crate::hidden::shown`] does.\n    pub fn on(&self) {}\n}\n\
                      pub struct Inner;\nimpl Inner {\n    /// As [`crate::hidden`] does.\n    pub fn go(&self) {}\n}\n";
        let files = [
            ("a/src/lib.rs", lib),
            ("a/src/server.rs", server),
            ("a/src/passes.rs", passes),
            ("a/src/hidden.rs", "pub fn shown() {}\n"),
        ];
        // `PINS` and `Server::go`; not `ALONE`, which no `pub use` names, nor `Far`, which names another crate's.
        assert_eq!(
            found(&files),
            [
                ("a/src/passes.rs".to_string(), 3),
                ("a/src/server.rs".to_string(), 3)
            ]
        );
        // The same without the `pub use`: nothing is public, nothing is judged.
        let mut none = files;
        none[0].1 = "mod server;\nmod passes;\nmod hidden;\n";
        assert_eq!(found(&none), []);
    }
}
