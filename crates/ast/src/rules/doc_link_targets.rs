//! `doc_link_targets`: an intra-doc link names an item rustdoc can see.
//!
//! Plain `cargo doc` builds a Verus crate with its ghost code erased, so a doc link to a `spec fn`
//! or `proof fn` is a broken link there (`rustdoc::broken_intra_doc_links`), and so is a link to an
//! item that no longer exists. Rustdoc finds both only when it runs, which is a slow build. This
//! rule finds the common cases from the parsed source, conservatively: it refuses a link only when
//! it is sure, and passes every link it cannot judge.
//!
//! A link is a `[`path`]` (a code span in brackets, not followed by `(`, `[` or `:`), the target of
//! `[text](path)`, or the target of a reference definition `[label]: path`, in a `///` or `//!`
//! comment outside fenced or indented code and outside test code. The target loses its
//! disambiguator (`fn@`), a trailing `()` or `!`, generic arguments and a leading `crate`, `self`,
//! `super` or `Self`; a target that is not a path (a URL, prose) is skipped, and so is a path
//! whose first segment is in `external_roots`. With `name` its last segment:
//!
//! * **ghost**: `name` has a `spec fn` or `proof fn` definition in the workspace and no plain one (a
//!   plain `fn`, a `struct`, `enum`, `union`, `trait`, `type`, `const`, `static`, `mod`, a
//!   `macro_rules!`, a named field, an enum variant, or a `use .. as name`); or, for `Owner::name`,
//!   every function `name` of an `impl` of `Owner` is ghost (or `name` is a ghost item of trait
//!   `Owner`, the only trait or type of that name) and no plain function, field or variant `name`
//!   belongs to `Owner`;
//! * **gone**: the path starts with `crate`, `self`, `super` or a workspace crate's name, and
//!   `name` occurs nowhere in the workspace's code (no definition and no identifier token), as after
//!   the item was deleted or renamed.
//!
//! Every other link passes, including one whose name the workspace never defines (a standard or
//! external item). Definitions are read from every file of the workspace; links from the
//! instance's files.
//!
//! * `external_roots`: first path segments never judged (default `std`, `core`, `alloc`, `vstd`).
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
pub const SUMMARY: &str = "an intra-doc link names no ghost-only (spec/proof fn) item and no item the workspace no longer has";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    external_roots: Option<Vec<String>>,
}

struct Rule {
    external_roots: BTreeSet<String>,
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
    Ok(Box::new(Rule { external_roots }))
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
        {
            let label = rest[..close].trim_matches('`').trim().to_string();
            let target = rest[close + 2..].trim();
            if !target.is_empty() && !target.contains(char::is_whitespace) {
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
                } else if after != Some(b':')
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

/// What the workspace defines, by name.
#[derive(Default)]
struct Defs {
    /// Names with a plain definition rustdoc sees.
    plain: BTreeSet<String>,
    /// Names with a `spec fn` or `proof fn` definition.
    ghost: BTreeSet<String>,
    /// Every identifier token of the workspace's code.
    idents: BTreeSet<String>,
    /// `(owner, name)` of a plain function of an impl of `owner`, a named field or a variant.
    owner_plain: BTreeSet<(String, String)>,
    /// `(owner, name)` of a ghost function of an impl of `owner`, or a ghost item of trait `owner`.
    owner_ghost: BTreeSet<(String, String)>,
    /// How many traits and types each name has.
    owners: BTreeMap<String, usize>,
}

impl Defs {
    fn add(&mut self, f: &ParsedFile) {
        for func in &f.fns {
            let ghost = func.mode != FnMode::Exec;
            let owners = [func.impl_self.as_ref(), func.impl_trait.as_ref()];
            if ghost {
                self.ghost.insert(func.name.clone());
            } else {
                self.plain.insert(func.name.clone());
            }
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
            self.plain.insert(item.name.clone());
        }
        for t in &f.types {
            self.plain.insert(t.name.clone());
            *self.owners.entry(t.name.clone()).or_default() += 1;
        }
        for t in &f.traits {
            *self.owners.entry(t.name.clone()).or_default() += 1;
            for g in &t.ghost_required {
                self.owner_ghost.insert((t.name.clone(), g.clone()));
            }
        }
        for field in &f.fields {
            self.plain.insert(field.name.clone());
            self.owner_plain
                .insert((field.strukt.clone(), field.name.clone()));
        }
        for r in &f.use_renames {
            self.plain.insert(r.rename.clone());
        }
        for m in &f.mods {
            self.plain.insert(m.name.clone());
        }
        self.tokens(&f.tokens);
    }

    /// Identifier tokens, `macro_rules!` names and enum variants.
    fn tokens(&mut self, toks: &[Tok]) {
        for (i, t) in toks.iter().enumerate() {
            if t.kind != TokKind::Ident {
                continue;
            }
            self.idents.insert(t.text.clone());
            if t.text == "macro_rules"
                && toks.get(i + 1).is_some_and(|n| n.is_punct("!"))
                && let Some(n) = toks.get(i + 2).filter(|n| n.kind == TokKind::Ident)
            {
                self.plain.insert(n.text.clone());
            }
            if t.text == "enum"
                && let Some(name) = toks.get(i + 1).filter(|n| n.kind == TokKind::Ident)
            {
                for v in variants(&toks[i + 2..]) {
                    self.plain.insert(v.clone());
                    self.owner_plain.insert((name.text.clone(), v));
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
                out.push(t.text.clone());
                expect = false;
            }
            _ => {}
        }
    }
    out
}

impl Rule {
    /// Why the link with these segments is broken, if the rule is sure it is.
    fn fault(&self, segs: &[String], defs: &Defs, crates: &BTreeSet<String>) -> Option<String> {
        let explicit_local = matches!(segs[0].as_str(), "crate" | "self" | "super" | "Self");
        let mut segs = segs;
        while segs.len() > 1 && matches!(segs[0].as_str(), "crate" | "self" | "super" | "Self") {
            segs = &segs[1..];
        }
        if self.external_roots.contains(&segs[0]) {
            return None;
        }
        let name = segs.last()?;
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
        }
        if defs.plain.contains(name) {
            return None;
        }
        if defs.ghost.contains(name) {
            return Some(format!(
                "`{name}` is defined only as a Verus ghost item (spec/proof fn), which plain `cargo doc` \
                 erases: the link is broken there"
            ));
        }
        if local && !defs.idents.contains(name) {
            return Some(format!(
                "`{name}` occurs nowhere in the workspace's code (deleted or renamed?): the link is broken"
            ));
        }
        None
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
        let mut defs = Defs::default();
        for f in &ctx.ws.files {
            defs.add(f);
        }
        let crates: BTreeSet<String> = ctx
            .crates()
            .iter()
            .map(|c| c.name.replace('-', "_"))
            .collect();
        let by_path: BTreeMap<&str, &ParsedFile> =
            ctx.ws.files.iter().map(|f| (f.path.as_str(), f)).collect();
        for f in ctx.files() {
            let Some(c) = ctx.crate_of(f) else { continue };
            if !file_public(&c.dir, &f.path, &by_path) {
                continue;
            }
            let lines: Vec<&str> = f.source.lines().collect();
            let in_string = string_lines(&f.tokens);
            for link in doc_links(&f.source) {
                if f.is_test_line(link.line)
                    || in_string.contains(&link.line)
                    || !documented(f, &lines, link.line)
                {
                    continue;
                }
                let Some(segs) = segments(&link.target) else {
                    continue;
                };
                if let Some(msg) = self.fault(&segs, &defs, &crates) {
                    out.push(
                        Diagnostic::at(&f.path, link.line, link.col, format!("doc link [`{}`]: {msg}", link.target))
                            .help("link a plain item, or write the name as a plain code span (`name`) without brackets"),
                    );
                }
            }
        }
    }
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
        let public = parent
            .surface
            .iter()
            .any(|s| s.keyword == "mod" && s.name == mods[k] && s.public);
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

/// Does plain `cargo doc` see the doc comment holding `line`: an inner (`//!`) doc of the file, or
/// the outer doc of a public item that survives erasure (not a `spec fn` or `proof fn`, not gated
/// on `cfg(verus_keep_ghost)`). Docs of fields, variants, impls and other places are not judged.
fn documented(f: &ParsedFile, lines: &[&str], line: u32) -> bool {
    let at = |n: u32| lines.get(n as usize - 1).copied().unwrap_or("");
    if at(line).trim_start().starts_with("//!") {
        return true;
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
                return false;
            }
            // A multi-line attribute ends at its closing `]`.
            while (code as usize) < lines.len() && !at(code).trim_end().ends_with(']') {
                code += 1;
                if ghost_only_attr(at(code)) {
                    return false;
                }
            }
            code += 1;
        } else {
            break;
        }
    }
    let Some(item) = f.items.iter().find(|i| i.line >= first && i.line <= code) else {
        return false;
    };
    if item.kind == ItemKind::Fn {
        return f
            .fns
            .iter()
            .find(|g| g.line == item.line && g.name == item.name)
            .is_some_and(|g| g.mode == FnMode::Exec && g.public);
    }
    item.public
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
        let src = "/// [`std::vec::Vec::len`], [`Vec`], [`vstd::seq::Seq::len`], [`HashMap::get`], [`unknown_thing`]\n\
                   pub fn f() {}\nverus! { spec fn len() -> int { 0 } }\n";
        assert_eq!(one(src), Vec::<u32>::new());
    }

    #[test]
    fn a_local_path_to_a_name_the_code_never_mentions_is_refused() {
        let src = "/// [`crate::gone`], [`self::Gone`], [`b::Gone2`], [`crate::here`], [`Gone3`]\npub fn f() { here(); }\n";
        let b = "pub fn g() {}\n";
        assert_eq!(
            found(&[("a/src/lib.rs", src), ("b/src/lib.rs", b)]),
            vec![("a/src/lib.rs".to_string(), 1); 3]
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
}
