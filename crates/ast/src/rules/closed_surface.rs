//! `closed_surface`: a facade crate shows functions and closed types, and lets no code of its
//! caller in.
//!
//! For the crate between checked code and plain Rust: a caller sees functions on concrete types and
//! holds values it cannot look into. Every file the instance sees is judged; an item counts as shown
//! when it is written `pub` (alone, not `pub(crate)`), in a private module too, since a signature can
//! still hand its values out.
//!
//! Refused:
//! * a `pub trait`: a caller could implement it, and its default bodies are the caller's to call;
//! * a generic parameter, lifetimes included, on a `pub` struct, enum, `type` or executable
//!   function, or on an `impl` block with one: a type parameter brings the caller's own code in;
//! * in the interface of a `pub` item (parameters, returns, fields, constants, statics) and in the target
//!   of every `type` alias, private ones too, any type but these: a number, `bool`, `char`, `str`, `Self`, a name of
//!   `types`, a struct, enum or alias of this crate, a type of a `reexport` crate, and references, slices, arrays and tuples of
//!   them. So `dyn`, `impl Trait`, a function or raw pointer, a projection (`<T as Tr>::Out`) and any other crate's type
//!   (`std::task::Waker` runs its maker's code) are refused by what they are not, wherever they are nested. Specification
//!   and proof functions are not judged: a build erases them;
//! * an import, a module or an `extern crate` that gives a name of `types` or of `reexport` to something else, and a glob import
//!   from any place but this crate, a `reexport` crate and the modules of `globs`: it may do so without a word;
//! * a `pub` field, ghost ones included; a `pub struct` without a private field, since anyone can make one; a `pub enum`,
//!   whose variants are always open; a `union`. Data that both sides read belongs in a plain crate;
//! * `async`: its type is not written;
//! * an impl, derived or written, of a trait that is not in `traits` (`Deref` hands out what the type
//!   closes over);
//! * a `pub use`, in an inline module too, whose path does not start with a crate of `reexport`, `crate`, `self`, `super` or a
//!   module of the crate, or goes through a name that the crate does not have or that some file of it imports from any other
//!   crate; a `pub extern crate`. The same holds for a path in an interface. What a glob of `globs` brings is not known: a type
//!   of it that is written by one word, or a module of it in a path, passes if this crate has one of that name;
//! * a module with the name of a crate that the manifest's `[dependencies]` give, or `std`, `core`, `alloc`;
//! * a `cfg` or `cfg_attr` that names anything but `not`, `all`, `any` and the names in `cfg`: the build
//!   that is checked is the build that ships. `cfg_attr` may apply lint levels alone;
//! * a macro call whose name is not in `macros`, and every `macro_rules!`: an item a macro writes is
//!   not seen here;
//! * a `mod x;` whose file counts as test code, which this rule does not judge; a `#[path = ..]`, but to a file
//!   that this instance judges, in another crate too, and that has no `mod x;` of its own: that is a module of the crate as well. Its
//!   interfaces are judged once more with this crate's names, since `super::T` is another type here. That the lint read the file of
//!   every `mod` is rule `unread_mod`'s to say: enable it beside this one;
//! * an attribute that is not one of Rust's or Verus's own: a macro can write items.
//!
//! Parameters: `traits`, `types`, `reexport`, `globs`, `cfg` (default none), `macros` (default `verus`), `help`.
//!
//! ```toml
//! [ast.rules.serving-surface]
//! kind = "closed_surface"
//! include = ["std/engine/serving/src/**"]
//! types = ["Option", "Result", "String", "Vec"]
//! reexport = ["coral_wire"]
//! globs = ["vstd::prelude"]
//! cfg = ["verus_keep_ghost", "test"]
//! macros = ["verus", "assert", "proof"]
//! ```

use crate::diag::Diagnostic;
use crate::manifest;
use crate::modules::Place;
use crate::parse::{
    AttrInfo, FnMode, ItemKind, ModDecl, ParsedFile, SiteKind, Tok, TokKind, TypeKind,
};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "closed_surface";
/// One-line summary.
pub const SUMMARY: &str = "a facade crate shows only functions and closed types: no trait, generic, `dyn`, open field or feature";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    traits: Vec<String>,
    #[serde(default)]
    types: Vec<String>,
    #[serde(default)]
    reexport: Vec<String>,
    #[serde(default)]
    globs: Vec<String>,
    #[serde(default)]
    cfg: Vec<String>,
    #[serde(default = "verus_only")]
    macros: Vec<String>,
    help: Option<String>,
}

fn verus_only() -> Vec<String> {
    vec!["verus".to_string()]
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule { p: params(ID, t)? }))
}

const HELP: &str = "show a function on a concrete type; keep the rest `pub(crate)`";
/// The attributes a `cfg_attr` may apply: levels of lints change no code.
const LEVELS: [&str; 5] = ["allow", "expect", "warn", "deny", "forbid"];

/// Attributes of Rust and Verus that write no item.
const ATTRS: [&str; 13] = [
    "allow",
    "deny",
    "derive",
    "doc",
    "expect",
    "forbid",
    "inline",
    "must_use",
    "test",
    "trigger",
    "verus_spec",
    "verus_verify",
    "warn",
];
/// The types every build knows and nothing hides behind.
const PLAIN: [&str; 18] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32",
    "f64", "bool", "char", "str", "Self",
];

/// The segments of a type written as a path, generic arguments dropped (`a::B<C>` gives `a`, `B`); `None` for any other type.
/// The type's tokens are joined without spaces.
fn path_segments(node: &str) -> Option<Vec<&str>> {
    let mut segs = Vec::new();
    let (mut depth, mut from, mut end) = (0_i32, 0, None);
    let bytes = node.as_bytes();
    for (i, c) in node.char_indices() {
        match c {
            '<' if i == 0 => return None,
            '<' => {
                if depth == 0 {
                    end = Some(i);
                }
                depth += 1;
            }
            '>' if bytes[i - 1] != b'-' => depth -= 1,
            _ if depth > 0 => {}
            ':' => {
                if bytes.get(i + 1) == Some(&b':') {
                    segs.push(&node[from..end.take().unwrap_or(i)]);
                }
                from = i + 1;
            }
            c if c.is_alphanumeric() || c == '_' || c == '#' => {}
            _ => return None,
        }
    }
    segs.push(&node[from..end.unwrap_or(node.len())]);
    let segs: Vec<&str> = segs
        .into_iter()
        .map(|s| s.trim_start_matches("r#"))
        .collect();
    // The text has lost its spaces: `dyn Own` reads `dynOwn`, `impl a::Own` reads `impla::Own`. So a type's name starts with a
    // capital letter, or is a plain one, and no path starts with a keyword.
    let last = segs[segs.len() - 1];
    let named = PLAIN.contains(&last) || last.starts_with(char::is_uppercase);
    let keyword = segs.len() > 1 && ["dyn", "impl"].iter().any(|k| segs[0].starts_with(k));
    (named && !keyword).then_some(segs)
}

/// The files that `mod`s of `f` name by `#[path]` and that this instance judges, where they stand: each is a module of
/// this crate as well. Not one that a `cfg` picks, that is test code, or that declares module files of its own.
fn shared<'a>(f: &'a ParsedFile, ctx: &WorkspaceCtx<'a>) -> Vec<(&'a ModDecl, &'a ParsedFile)> {
    let named = f.mods.iter().filter(|m| {
        m.external && m.path_attr.is_some() && m.cfg_paths.is_empty() && !m.in_macro && !m.cfg_test
    });
    named
        .filter_map(|m| {
            let at = Place::by_name(&f.path).candidates(m)?.pop()?;
            let g = ctx.ws.file_opened(&at.opened, &at.path)?;
            let whole = g.parse_error.is_none() && !g.mods.iter().any(|x| x.external);
            (whole && !g.is_test_file && ctx.in_scope(g)).then_some((m, g))
        })
        .collect()
}

/// A name without the mark of a raw one: `r#e` is `e`.
fn word(name: &str) -> &str {
    name.trim_start_matches("r#")
}

/// The words of a path.
fn words(path: &str) -> Vec<&str> {
    path.split("::").map(word).collect()
}

/// The names by which the code of `f`'s crate that ships can use another crate.
fn other_crates(f: &ParsedFile, ctx: &WorkspaceCtx<'_>) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = STD.map(String::from).into();
    let root = manifest::read(ctx, "Cargo.toml").unwrap_or_default();
    if let Some(c) = ctx.crate_of(f)
        && let Ok(doc) = manifest::read(ctx, &manifest::under(&c.dir, "Cargo.toml"))
    {
        let deps = manifest::dependencies(c, &doc, &root).into_iter();
        for d in deps.filter(|d| !d.dev) {
            // The key of a renamed one, else the name of its library.
            let member = ctx.crates().iter().find(|c| c.name == d.name);
            let library = member.filter(|_| d.package == d.name);
            out.insert(library.map_or_else(|| d.name.replace('-', "_"), |c| c.library.clone()));
        }
    }
    out
}

/// What one file may name in an interface, and what its imports make of a name.
struct Names<'a> {
    own: BTreeSet<&'a str>,
    mods: BTreeSet<&'a str>,
    imports: BTreeMap<&'a str, &'a str>,
    /// The types and modules of this crate and what its files import: what a path of this crate may go through.
    ways: BTreeSet<&'a str>,
    /// What a file of this crate imports from a crate that is neither this one nor in `reexport`: `super::x` may be that.
    foreign: BTreeSet<&'a str>,
    /// The names of plain types that an import gives from elsewhere than the standard library. `use std::str;` names a module, and `str`
    /// alone stays the type beside it.
    replaced: BTreeSet<&'a str>,
    /// See [`other_crates`].
    crates: &'a BTreeSet<String>,
}

/// The crates that every crate can use.
const STD: [&str; 3] = ["std", "core", "alloc"];

/// What the imports of `f` name, and each one's path; what a glob names is not known.
fn imported(f: &ParsedFile) -> impl Iterator<Item = (&str, &str)> {
    f.use_paths.iter().filter_map(|u| {
        let new = (f.use_renames.iter()).find(|r| (r.line, r.col) == (u.line, u.col));
        // `a::b::{self}` names `b`.
        let last = u.path.rsplit("::").find(|s| *s != "self").unwrap_or("");
        let name = word(new.map_or(last, |r| r.rename.as_str()));
        (name != "*").then_some((name, u.path.as_str()))
    })
}

impl<'a> Names<'a> {
    /// The names in `f`, a file of the crate of `files`.
    fn of(
        f: &'a ParsedFile,
        files: &[&'a ParsedFile],
        crates: &'a BTreeSet<String>,
        reexport: &[String],
    ) -> Self {
        let types = files.iter().flat_map(|x| x.types.iter());
        let mods = files.iter().flat_map(|x| x.mods.iter());
        let own: BTreeSet<&str> = types.map(|t| word(&t.name)).collect();
        let mods: BTreeSet<&str> = mods.map(|m| word(&m.name)).collect();
        let all = || files.iter().flat_map(|x| imported(x));
        let mut names = Names {
            ways: (own.iter().chain(&mods).copied())
                .chain(all().map(|(name, _)| name))
                .collect(),
            own,
            mods,
            // A renamed type of this crate is written by its own name; one of a `reexport` crate may have any.
            imports: imported(f).collect(),
            foreign: BTreeSet::new(),
            replaced: all()
                .filter(|(name, path)| PLAIN.contains(name) && !STD.contains(&words(path)[0]))
                .map(|(name, _)| name)
                .collect(),
            crates,
        };
        // An import may go through the name that another one gives, so until nothing is added.
        loop {
            let away = all().filter(|(name, path)| {
                let segs = words(path);
                let shown = reexport.iter().any(|r| r == segs[0]);
                !names.foreign.contains(name) && !shown && !names.stays(&segs)
            });
            let away: Vec<&str> = away.map(|(name, _)| name).collect();
            if away.is_empty() {
                return names;
            }
            names.foreign.extend(away);
        }
    }

    /// The path `segs` starts in this crate, goes through names that this crate has, and through none that a file of it imports
    /// from another.
    fn stays(&self, segs: &[&str]) -> bool {
        let through = &segs[1..segs.len().max(2) - 1];
        let start = |x: &&str| ["self", "super", "crate"].contains(x);
        self.is_ours(segs[0])
            && through.iter().all(|x| start(x) || self.ways.contains(x))
            && !segs.iter().any(|x| self.foreign.contains(x))
    }

    /// A path that starts with `head` stays in this crate.
    fn is_ours(&self, head: &str) -> bool {
        ["crate", "self", "super"].contains(&head) || self.mods.contains(head)
    }
}

fn is_word(t: &Tok, w: &str) -> bool {
    t.kind == TokKind::Ident && t.text == w
}

impl Rule {
    fn cfg_ok(&self, names: &[String]) -> Option<String> {
        names
            .iter()
            .find(|n| {
                !["not", "all", "any"].contains(&n.as_str()) && !self.p.cfg.iter().any(|c| c == *n)
            })
            .cloned()
    }

    fn types(&self, f: &ParsedFile, say: &mut dyn FnMut(u32, u32, String)) {
        for t in f.items.iter().filter(|t| t.public) {
            match t.kind {
                ItemKind::Trait => {
                    say(
                        t.line,
                        t.col,
                        format!("`pub trait {}`: a caller could implement it", t.name),
                    );
                }
                ItemKind::Enum => {
                    say(
                        t.line,
                        t.col,
                        format!("`pub enum {}`: its variants are open data", t.name),
                    );
                }
                _ => {}
            }
        }
        for t in &f.types {
            for d in t.derives.iter().chain(&t.cfg_derives) {
                if !self.p.traits.contains(&d.name) {
                    say(
                        d.line,
                        d.col,
                        format!(
                            "`{}` derives `{}`, which is not in `traits`",
                            t.name, d.name
                        ),
                    );
                }
            }
            if !t.public {
                continue;
            }
            if t.type_params.as_ref().is_none_or(|p| !p.is_empty()) {
                say(
                    t.line,
                    t.col,
                    format!("`{}` has a generic parameter", t.name),
                );
            }
            if t.kind == TypeKind::Struct {
                for x in t.fields.iter().filter(|x| x.public) {
                    let name = x.name.as_deref().unwrap_or("a positional one");
                    say(
                        x.line,
                        x.col,
                        format!("`{}` has a public field, {name}", t.name),
                    );
                }
                if t.fields.iter().all(|x| x.public) {
                    say(
                        t.line,
                        t.col,
                        format!("`{}` has no private field, so anyone can make one", t.name),
                    );
                }
            }
        }
        for i in &f.trait_impls {
            if !self.p.traits.contains(&i.trait_name) {
                let to = i.self_type.as_deref().unwrap_or("a type");
                say(
                    i.line,
                    i.col,
                    format!(
                        "`impl {} for {to}`: the trait is not in `traits`",
                        i.trait_path
                    ),
                );
            }
        }
    }

    /// The first type in `nodes` (a written type and those nested in it) that an interface may not name.
    fn foreign<'n>(&self, nodes: &'n [String], names: &Names<'_>) -> Option<&'n str> {
        let mut i = 0;
        while let Some(node) = nodes.get(i) {
            i += 1;
            // A reference, slice, array or tuple: what it holds comes next in `nodes`.
            if node.starts_with(['&', '[', '(']) {
                continue;
            }
            let Some(segs) = path_segments(node) else {
                return Some(node);
            };
            i += segs.len() - 1; // the same path without its first segments
            if !self.known(&segs, names) {
                return Some(node);
            }
        }
        None
    }

    fn known(&self, segs: &[&str], names: &Names<'_>) -> bool {
        let shown = |head: &str| self.p.reexport.iter().any(|r| r == head);
        let (head, last) = (segs[0], segs[segs.len() - 1]);
        if segs.len() > 1 {
            return shown(head) || (names.own.contains(last) && names.stays(segs));
        }
        if PLAIN.contains(&last) && !names.replaced.contains(last) {
            return true;
        }
        // Another file's import too: a glob import may bring it here.
        if names.foreign.contains(last) {
            return false;
        }
        if let Some(path) = names.imports.get(last) {
            let path = words(path);
            return shown(path[0]) || (names.own.contains(last) && names.stays(&path));
        }
        names.own.contains(last) || PLAIN.contains(&last) || self.p.types.iter().any(|t| t == last)
    }

    fn interfaces(&self, f: &ParsedFile, names: &Names<'_>, say: &mut dyn FnMut(u32, u32, String)) {
        // The function a parameter or a return type is of: the last one that starts before it.
        let erased = |at: (u32, u32)| {
            f.fns
                .iter()
                .filter(|x| (x.line, x.col) <= at)
                .max_by_key(|x| (x.line, x.col))
                .is_some_and(|x| matches!(x.mode, FnMode::Spec | FnMode::Proof))
        };
        for s in &f.type_sites {
            let judged = s.kind == SiteKind::Alias || (s.public && s.of_trait.is_none());
            let of_fn = matches!(s.kind, SiteKind::Param | SiteKind::Return);
            if !judged || (of_fn && erased((s.line, s.col))) {
                continue;
            }
            if let Some(t) = self.foreign(&s.nodes, names) {
                say(
                    s.line,
                    s.col,
                    format!(
                        "`{}` is written with `{t}`, which is neither data nor a type of this crate",
                        s.owner
                    ),
                );
            }
        }
        self.meanings(f, names, say);
    }

    /// The names the interfaces rest on keep their meaning.
    fn meanings(&self, f: &ParsedFile, names: &Names<'_>, say: &mut dyn FnMut(u32, u32, String)) {
        let has = |list: &[String], name: &str| list.iter().any(|x| x == name);
        for u in &f.use_paths {
            let (from, last) = u.path.rsplit_once("::").unwrap_or(("", &u.path));
            let (head, last) = (words(&u.path)[0], word(last));
            if last == "*" {
                if !(names.is_ours(head) || has(&self.p.reexport, head) || has(&self.p.globs, from))
                {
                    say(
                        u.line,
                        u.col,
                        format!("`use {}` may give a name another meaning", u.path),
                    );
                }
            } else if has(&self.p.types, last) || (!from.is_empty() && has(&self.p.reexport, last))
            {
                say(
                    u.line,
                    u.col,
                    format!("`use {}` gives another meaning to `{last}`", u.path),
                );
            }
        }
        for u in &f.use_renames {
            let name = word(&u.rename);
            if has(&self.p.types, name) || has(&self.p.reexport, name) || PLAIN.contains(&name) {
                say(
                    u.line,
                    u.col,
                    format!(
                        "`use .. as {}` gives another meaning to that name",
                        u.rename
                    ),
                );
            }
        }
        for m in &f.mods {
            let name = word(&m.name);
            if has(&self.p.reexport, name) || names.crates.contains(name) {
                say(
                    m.line,
                    m.col,
                    format!("`mod {}` has the name of another crate", m.name),
                );
            }
        }
    }

    /// No `mod x;` of shipped code names a file that counts as test code, which this rule does not judge.
    fn files(f: &ParsedFile, of_crate: &[&ParsedFile], say: &mut dyn FnMut(u32, u32, String)) {
        for m in f.mods.iter().filter(|m| m.external) {
            let at = Place::by_name(&f.path).candidates(m).unwrap_or_default();
            let mut tests = of_crate.iter().filter(|g| g.is_test_file);
            if tests.any(|g| at.iter().any(|c| c.path == g.path)) {
                say(
                    m.line,
                    m.col,
                    format!(
                        "`mod {}`: its file counts as test code, so nothing here was judged",
                        m.name
                    ),
                );
            }
        }
    }

    /// A `pub use` shows an item of this crate or of one in `reexport`.
    fn shows(&self, f: &ParsedFile, names: &Names<'_>, say: &mut dyn FnMut(u32, u32, String)) {
        for u in f.use_paths.iter().filter(|u| u.public) {
            let segs = words(&u.path);
            if !(names.stays(&segs) || self.p.reexport.iter().any(|r| r == segs[0])) {
                say(
                    u.line,
                    u.col,
                    format!("`pub use {}` shows another crate's item", u.path),
                );
            }
        }
    }

    fn functions(f: &ParsedFile, say: &mut dyn FnMut(u32, u32, String)) {
        for x in f.fns.iter().filter(|x| x.declared_pub) {
            if matches!(x.mode, FnMode::Spec | FnMode::Proof) {
                continue;
            }
            if x.signature.starts_with(&format!("fn{}<", x.name)) {
                say(
                    x.line,
                    x.col,
                    format!("`{}` has a generic parameter", x.name),
                );
            }
        }
        // `impl<` opens a block whose methods all have the parameter.
        for w in f.tokens.windows(2) {
            if is_word(&w[0], "impl") && w[1].text == "<" {
                say(
                    w[0].line,
                    w[0].col,
                    "an `impl` block with a generic parameter".to_string(),
                );
            }
            if is_word(&w[0], "async") {
                say(
                    w[0].line,
                    w[0].col,
                    "`async` returns a type nobody wrote".to_string(),
                );
            }
            if is_word(&w[0], "union") && w[1].kind == TokKind::Ident {
                say(
                    w[0].line,
                    w[0].col,
                    format!("`union {}`: its fields are open to unsafe code", w[1].text),
                );
            }
            if is_word(&w[0], "extern") && is_word(&w[1], "crate") {
                say(
                    w[0].line,
                    w[0].col,
                    "`extern crate` gives a crate a name of its own".to_string(),
                );
            }
            if is_word(&w[0], "pub") && is_word(&w[1], "extern") {
                say(
                    w[0].line,
                    w[0].col,
                    "`pub extern` shows another crate or a foreign function".to_string(),
                );
            }
        }
    }

    fn builds(
        &self,
        f: &ParsedFile,
        judged: &[(&ModDecl, &ParsedFile)],
        say: &mut dyn FnMut(u32, u32, String),
    ) {
        let on = |m: &ModDecl, a: &AttrInfo| m.attr_lines.contains(&a.line);
        for a in &f.attrs {
            match a.path.as_str() {
                "path"
                    if judged.iter().any(|(m, _)| on(m, a))
                        && f.mods.iter().filter(|m| on(m, a)).count() == 1 => {}
                "path" => say(
                    a.line,
                    a.col,
                    "`#[path]` names a file this rule may not see".to_string(),
                ),
                "cfg" => {
                    if let Some(n) = self.cfg_ok(&a.arg_idents) {
                        say(
                            a.line,
                            a.col,
                            format!("`cfg({})` names `{n}`, which is not in `cfg`", a.args),
                        );
                    }
                }
                "cfg_attr" => {
                    if let Some(x) = a
                        .cfg_attr
                        .iter()
                        .find(|x| !LEVELS.contains(&x.path.as_str()))
                    {
                        say(
                            a.line,
                            a.col,
                            format!(
                                "`cfg_attr` applies `{}`; only a lint level may depend on the build",
                                x.path
                            ),
                        );
                    }
                }
                x if ATTRS.contains(&x) || x.starts_with("verifier") => {}
                x => say(
                    a.line,
                    a.col,
                    format!(
                        "`#[{x}]` is not an attribute of Rust or Verus: a macro may write items"
                    ),
                ),
            }
        }
        for m in &f.macros {
            if !self.p.macros.contains(&m.name) {
                say(
                    m.line,
                    m.col,
                    format!(
                        "`{}!` is not in `macros`: what it writes is not seen",
                        m.name
                    ),
                );
            }
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let help = self.p.help.as_deref().unwrap_or(HELP);
        let mut say = |line: u32, col: u32, what: String| {
            out.push(Diagnostic::at(&f.path, line, col, what).help(help));
        };
        let files: Vec<&ParsedFile> = ctx
            .crate_of(f)
            .map_or_else(Vec::new, |c| ctx.crate_files(c).collect());
        let here = shared(f, ctx);
        // A file that several crates compile is a module of each, whichever file of the crate names it.
        let of_others = files.iter().flat_map(|x| shared(x, ctx)).map(|(_, g)| g);
        let files: Vec<&ParsedFile> = files.iter().copied().chain(of_others).collect();
        let crates = other_crates(f, ctx);
        let names = Names::of(f, &files, &crates, &self.p.reexport);
        // It is judged where it stands, but for its names: `super::T` is another type in this crate.
        for (m, g) in here.iter().filter(|(_, g)| g.crate_index != f.crate_index) {
            let names = Names::of(g, &files, &crates, &self.p.reexport);
            let mut there = |_, _, what: String| {
                say(
                    m.line,
                    m.col,
                    format!("`mod {}`, as this crate compiles it: {what}", m.name),
                );
            };
            self.interfaces(g, &names, &mut there);
            self.shows(g, &names, &mut there);
        }
        self.types(f, &mut say);
        self.interfaces(f, &names, &mut say);
        let all = ctx
            .crate_of(f)
            .map_or_else(Vec::new, |c| ctx.crate_files_all(c).collect());
        Self::files(f, &all, &mut say);
        Self::functions(f, &mut say);
        self.builds(f, &here, &mut say);
        self.shows(f, &names, &mut say);
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const PARAMS: &str = "traits = [\"Debug\"]\ntypes = [\"Option\", \"Result\", \"Vec\", \"Box\"]\nreexport = [\"plain\"]\nglobs = [\"vstd::prelude\"]\ncfg = [\"verus_keep_ghost\", \"test\"]";

    fn found(src: &str) -> Vec<String> {
        let files = [
            (
                "s/Cargo.toml",
                "[package]\nname = \"s\"\n[dependencies]\nthe-engine = \"1\"",
            ),
            ("s/src/lib.rs", src),
            ("s/src/inner.rs", "mod deep;"),
            ("s/src/inner/deep.rs", ""),
            ("s/src/both/mod.rs", "mod low;"),
            ("s/src/both/low.rs", ""),
            ("s/src/m.rs", ""),
            ("s/src/test.rs", ""),
        ];
        check_snippet("closed_surface", PARAMS, &files)
            .unwrap()
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    #[test]
    fn a_closed_crate_passes() {
        let src = "#![forbid(unsafe_code)]\nmod inner;\nmod both;\nmod open { pub(crate) fn f() {} }\nuse vstd::prelude::*;\nuse plain::*;\npub use inner::Door;\npub use plain::Request;\nuse plain::deep::{Answer, Kind as Sort};\n\
                   #[cfg(verus_keep_ghost)]\nuse x::Spec;\nuse engine::Held;\n\
                   verus! {\n#[derive(Debug)] pub struct Door { inner: Engine<u8>, call: Box<dyn Own> }\n\
                   pub(crate) trait Own { fn f(&self); }\npub(crate) struct Open<T> { pub(crate) t: T, h: Held }\n\
                   type Pair = (Door, Option<Answer>);\npub const MOST: [u32; 2] = [1, 2];\n\
                   impl Door { pub fn ask(&mut self, r: Request, w: &[u8]) -> (a: Option<Result<Self, Vec<Answer>>>) { None }\n\
                   pub fn pair(self, s: Sort, d: &crate::Door, t: plain::tensor::Data) -> Pair { x() }\n\
                   pub closed spec fn serves(&self) -> spec_fn(Held) -> bool { |x: Held| true }\n\
                   pub proof fn told(tracked h: &Held) { }\n\
                   fn own<T>(t: T, d: &dyn Own) -> impl Own { t } }\n}\n\
                   #[cfg(test)] mod tests { pub trait T {} }\n";
        assert_eq!(found(src), Vec::<String>::new());
    }

    /// A source, and words of the one message that refuses it.
    const SHAPES: &[(&str, &str)] = &[
        ("pub trait T {}", "`pub trait T`"),
        ("mod m { pub trait T {} }", "`pub trait T`"),
        (
            "verus! { pub trait T { spec fn s() -> bool; } }",
            "`pub trait T`",
        ),
        ("pub struct S<T> { t: T }", "`S` has a generic parameter"),
        (
            "pub struct S<'a> { t: &'a u8 }",
            "`S` has a generic parameter",
        ),
        (
            "pub struct S<const N: usize> { t: [u8; N] }",
            "`S` has a generic parameter",
        ),
        ("pub type A<T> = Vec<T>;", "`A` has a generic parameter"),
        ("pub fn f<T>(t: T) {}", "`f` has a generic parameter"),
        (
            "verus! { impl S { pub fn f<T: Into<u8>>(&self, t: T) {} } }",
            "`f` has a generic parameter",
        ),
        (
            "struct S<T>(T); impl<T> S<T> { fn f() {} }",
            "an `impl` block with a generic parameter",
        ),
        ("pub fn f(t: impl Fn(u8)) {}", "is written with `impl"),
        (
            "pub fn f() -> Option<impl Copy> { None::<u8> }",
            "is written with `impl",
        ),
        (
            "pub fn f() -> Box<dyn std::any::Any> { x() }",
            "is written with `dyn",
        ),
        (
            "pub fn f(t: &(dyn Send + 'static)) {}",
            "is written with `dyn",
        ),
        ("pub type A = Box<dyn Send>;", "is written with `dyn"),
        ("pub const F: &dyn Send = &1u8;", "is written with `dyn"),
        ("pub struct S { pub x: u8 }", "a public field, x"),
        ("pub struct S(pub u8);", "a public field, a positional one"),
        (
            "verus! { pub struct S { pub ghost x: int } }",
            "a public field, x",
        ),
        ("pub struct S { pub x: Ghost<int> }", "a public field, x"),
        ("pub enum E { A(u8) }", "`pub enum E`"),
        // behind a private alias, by another name of the trait, and inside other types
        (
            "type C = Box<dyn core::fmt::Debug>; pub fn take(f: C) {}",
            "`C` is written with `dyn",
        ),
        ("type C<'a> = &'a dyn Own;", "`C` is written with `dyn"),
        (
            "verus! { type C = Vec<(u8, Box<dyn Own>)>; }",
            "`C` is written with `dyn",
        ),
        (
            "use std::any::Any as any; pub fn f() -> Box<dyn any> { x() }",
            "`f` is written with `dynany`",
        ),
        (
            "pub fn f() -> Box<dyn r#Any> { x() }",
            "`f` is written with `dyn",
        ),
        (
            "pub fn give() -> fn(u8) { engine::needs }",
            "`give` is written with `fn(u8)`",
        ),
        (
            "verus! { pub fn take(f: fn(u8) -> u8) -> u8 { f(1) } }",
            "`take` is written with `fn(u8)->u8`",
        ),
        (
            "pub const F: fn(u8) = engine::needs;",
            "`F` is written with `fn(u8)`",
        ),
        (
            "pub static F: Option<unsafe fn(u8)> = None;",
            "`F` is written with `unsafefn(u8)`",
        ),
        ("type F = fn(u8);", "`F` is written with `fn(u8)`"),
        (
            "pub fn f(p: *const u8) {}",
            "`f` is written with `*constu8`",
        ),
        (
            "pub fn f() -> Option<<u8 as engine::Codec>::Out> { None }",
            "`f` is written with `<u8asengine::Codec>::Out`",
        ),
        // another crate's types: by path, by import, by a glob, by another name, and under a name of the list
        (
            "pub fn f(w: std::task::Waker) {}",
            "`f` is written with `std::task::Waker`",
        ),
        (
            "use std::task::Waker; pub fn f(w: &Waker) {}",
            "`f` is written with `Waker`",
        ),
        (
            "use engine::*; pub fn f(w: Option<Token>) {}",
            "`f` is written with `Token`",
        ),
        (
            "use engine::Token as Door; struct Door; pub fn f(w: Door) {}",
            "`f` is written with `Door`",
        ),
        (
            "use crate::m::Token; pub fn f(w: Token) {}",
            "`f` is written with `Token`",
        ),
        (
            "pub fn f(w: std::io::Result<u8>) {}",
            "`f` is written with `std::io::Result<u8>`",
        ),
        (
            "use std::io::Result; pub fn f() {}",
            "`use std::io::Result` gives another meaning to `Result`",
        ),
        (
            "use std::task::Waker as Vec; pub fn f() {}",
            "`use .. as Vec`",
        ),
        (
            "use std::io::*; pub fn f() {}",
            "`use std::io::*` may give a name another meaning",
        ),
        ("use std as plain;", "`use .. as plain`"),
        (
            "use other::plain;",
            "`use other::plain` gives another meaning to `plain`",
        ),
        (
            "mod plain { pub use engine::Token; }",
            "`mod plain` has the name of another crate",
        ),
        ("extern crate core as plain;", "`extern crate`"),
        // the type's text without its spaces
        (
            "struct implDebug { x: u8 } pub fn take(t: impl Debug) {}",
            "`take` is written with `implDebug`",
        ),
        (
            "struct dynOwn { x: u8 } pub fn take(t: &dyn Own) {}",
            "`take` is written with `dynOwn`",
        ),
        (
            "mod implplain { pub struct Own { x: u8 } } pub fn take(t: impl plain::Own) {}",
            "`take` is written with `implplain::Own`",
        ),
        (
            "verus! { impl A { pub closed spec fn go() -> bool { true } } impl B { pub fn go(f: Box<dyn Debug>) {} } }",
            "`go` is written with `dynDebug`",
        ),
        ("mod test;", "`mod test`: its file counts as test code"),
        ("#[plain::open] fn f() {}", "`#[plain::open]`"),
        ("pub async fn go() -> u8 { 1 }", "`async`"),
        ("pub union U { a: u8 }", "`union U`"),
        ("pub struct Checked;", "`Checked` has no private field"),
        ("pub struct Open {}", "`Open` has no private field"),
        ("pub struct Tup();", "`Tup` has no private field"),
        (
            "struct S; impl std::ops::Deref for S { type Target = u8; fn deref(&self) -> &u8 { &0 } }",
            "`impl std::ops::Deref for S`",
        ),
        (
            "#[derive(Debug, Clone)] pub struct S { x: u8 }",
            "derives `Clone`",
        ),
        (
            "#[cfg_attr(test, derive(Clone))] struct S;",
            "derives `Clone`",
        ),
        ("pub use engine::Token;", "`pub use engine::Token`"),
        ("pub use ::engine::*;", "shows another crate's item"),
        ("pub extern crate engine;", "`pub extern`"),
        ("#[cfg(feature = \"x\")] fn f() {}", "names `feature`"),
        (
            "#[cfg(any(test, debug_assertions))] fn f() {}",
            "names `debug_assertions`",
        ),
        (
            "#[cfg_attr(verus_keep_ghost, inline)] fn f() {}",
            "`cfg_attr` applies `inline`",
        ),
        ("macro_rules! m { () => {} }", "`macro_rules!`"),
        ("include!(\"x.rs\");", "`include!`"),
        ("#[path = \"../x.rs\"] mod m;", "`#[path]`"),
    ];

    #[test]
    fn each_open_shape_is_refused_once() {
        let mut wrong = Vec::new();
        for (src, needle) in SHAPES {
            let got = found(src);
            if got.iter().filter(|m| m.contains(needle)).count() != 1 {
                wrong.push(format!("{src}: {got:#?}"));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    /// What crate `t` is told, whose `lib.rs` is `lib`, beside crate `s` with `s/src/shared.rs`.
    fn beside(lib: &str, shared: &str) -> Vec<String> {
        beside_lib("mod shared;\nstruct Own { x: u8 }", lib, shared)
    }

    /// So, with `own` as the `lib.rs` of `s`.
    fn beside_lib(own: &str, lib: &str, shared: &str) -> Vec<String> {
        let files = [
            ("s/Cargo.toml", "[package]\nname = \"s\""),
            ("s/src/lib.rs", own),
            ("s/src/shared.rs", shared),
            ("s/src/test.rs", ""),
            ("t/Cargo.toml", "[package]\nname = \"t\""),
            ("t/src/lib.rs", lib),
        ];
        let got = check_snippet("closed_surface", PARAMS, &files).unwrap();
        got.into_iter()
            .map(|d| format!("{}: {}", d.file.unwrap_or_default(), d.message))
            .collect()
    }

    const SHARED: &str = "use super::Own;\npub struct Door { x: u8 }\nimpl Door { pub fn own(&self) -> Own { x() } }";
    const NAMED: &str = "#[path = \"../../s/src/shared.rs\"]\nmod shared;\n";

    #[test]
    fn a_judged_file_named_by_path_is_a_module_of_the_crate() {
        let own = "struct Own { x: u8 }\npub use shared::Door;\npub fn open() -> Door { x() }";
        assert_eq!(
            beside(&format!("{NAMED}{own}"), SHARED),
            Vec::<String>::new()
        );
        // It is judged where it stands, once.
        let open = format!("{SHARED}\npub trait T {{}}");
        let got = beside(&format!("{NAMED}{own}"), &open);
        assert!(
            got.len() == 1 && got[0].contains("s/src/shared.rs: `pub trait T`"),
            "{got:#?}"
        );
    }

    #[test]
    fn a_shared_file_is_judged_with_each_crates_names() {
        let got = beside(&format!("{NAMED}use engine::Token as Own;"), SHARED);
        assert!(
            got.len() == 1 && got[0].contains("t/src/lib.rs: `mod shared`, as this crate compiles it: `own` is written with `Own`"),
            "{got:#?}"
        );
    }

    #[test]
    fn any_other_path_stays_refused() {
        let own = "struct Own { x: u8 }";
        for (lib, shared) in [
            (NAMED.replace("shared.rs", "none.rs"), SHARED),
            (NAMED.replace("shared.rs", "test.rs"), SHARED),
            (NAMED.to_string(), "mod deep;"),
        ] {
            let got = beside(&format!("{lib}{own}"), shared);
            let hits = got.iter().filter(|m| m.contains("t/src/lib.rs: `#[path]`"));
            assert_eq!(hits.count(), 1, "{lib}: {got:#?}");
        }
        // Named under `cfg(test)`, the file counts as test code for its own crate too, which then says so.
        let got = beside(&format!("#[cfg(test)]\n{NAMED}{own}"), SHARED);
        assert!(
            got.len() == 1
                && got[0].contains("s/src/lib.rs: `mod shared`: its file counts as test code"),
            "{got:#?}"
        );
    }

    #[test]
    fn a_name_that_a_file_imports_from_another_crate_is_not_ours() {
        let inner = "mod shared;\nmod inner { pub struct Door { x: u8 } }";
        let own = "mod shared;\nstruct Own { x: u8 }";
        let shows = "`pub use ";
        let written = "`own` is written with";
        // The files of `s`, what `t` adds to the shared text, that text, and where and how it is refused.
        let cases = [
            (
                inner,
                "use engine as inner;",
                "use super::inner;\npub use inner::Door;",
                "t/src/lib.rs",
                shows,
            ),
            (
                inner,
                "use engine as inner;",
                "pub use super::inner::Door;",
                "t/src/lib.rs",
                shows,
            ),
            (
                inner,
                "use engine as inner;",
                "pub use super::inner::*;",
                "t/src/lib.rs",
                shows,
            ),
            (
                own,
                "use engine::Token as Own;\nmod hidden { struct Own { x: u8 } }",
                SHARED,
                "t/src/lib.rs",
                written,
            ),
            // In one crate too.
            (
                "use engine as e;\npub use self::e::Door;",
                "",
                "",
                "s/src/lib.rs",
                shows,
            ),
            (
                "mod shared;\nuse engine::Token as Own;\nmod hidden { struct Own { x: u8 } }",
                "",
                SHARED,
                "s/src/shared.rs",
                written,
            ),
        ];
        for (s, t, shared, at, what) in cases {
            let lib = if t.is_empty() {
                String::new()
            } else {
                format!("{NAMED}{t}")
            };
            let got = beside_lib(s, &lib, shared);
            assert!(
                got.len() == 1 && got[0].starts_with(at) && got[0].contains(what),
                "{t} {shared}: {got:#?}"
            );
        }
        let good = beside_lib(
            inner,
            &format!("{NAMED}mod inner {{ pub struct Door {{ x: u8 }} }}"),
            "pub use super::inner::Door;",
        );
        assert_eq!(good, Vec::<String>::new());
    }

    #[test]
    fn a_pub_use_is_judged_in_every_module_and_through_every_import() {
        let door = "mod low { pub struct Door { x: u8 } }\n";
        let (shows, written) = ("shows another crate's", "is written with");
        let named = "has the name of another crate";
        for (bad, what) in [
            ("mod m { pub use engine::Token; }", shows),
            (
                "verus! { mod m { mod n { pub use ::engine::{plain::Kind}; } } }",
                shows,
            ),
            ("use engine::Token; mod m { pub use super::Token; }", shows),
            (
                "use engine::deep::{self}; pub use self::deep::Token;",
                shows,
            ),
            (
                "use engine as e; use self::e::deep as d; pub use crate::d::Token;",
                shows,
            ),
            // A raw name is the same name.
            ("use engine as r#e; pub use self::e::Token;", shows),
            ("use engine as e; pub use self::r#e::Token;", shows),
            // `seq` comes from the glob.
            ("use vstd::prelude::*; pub use self::seq::Seq;", shows),
            // A type written by one word, which another module imports or a glob brings.
            (
                "use engine::Door; mod m { use super::*; pub fn f() -> Door { x() } }",
                written,
            ),
            (
                "mod a { use engine::Kind; pub fn f() -> Kind { x() } } mod b { use plain::Kind; }",
                written,
            ),
            // A module with a crate's name, at any depth: `the_engine::Door` may be either's.
            ("mod h { mod the_engine {} }", named),
            ("mod r#std {}", named),
            ("use engine::u64; pub fn f() -> u64 { x() }", written),
            ("pub use std::str;", shows),
            // `str` alone is the type; in a path it is the module.
            (
                "use std::str; mod h { mod str {} } pub use self::str::Utf8Error;",
                shows,
            ),
            (
                "mod a { pub(crate) use std::str; } mod h { mod str {} } pub use a::str::Chars;",
                shows,
            ),
            (
                "use std::str; mod h { mod str {} struct Chars { x: u8 } } pub fn f() -> self::str::Chars { x() }",
                written,
            ),
        ] {
            let got = found(&format!("{door}{bad}"));
            assert!(got.len() == 1 && got[0].contains(what), "{bad}: {got:#?}");
        }
        for good in [
            "use vstd::prelude::*; pub use low::*;",
            "use engine::{self}; pub use self::low::Door;",
            "use engine::Door as Held; mod m { pub use super::low::Door; }",
            "use engine::Door as Held; pub fn f() -> low::Door { x() }",
            "mod m { pub use plain::Request; pub(crate) use engine::Token; }",
            "use std::{str, u64}; pub fn f(s: &str) -> u64 { x() } mod m { pub fn g(s: &str) {} }",
            "mod r#in { pub(crate) mod deep { pub struct Key { x: u8 } } } pub use r#in::deep::Key;",
            "use self::low as l; pub use self::l::Door; use plain::deep; pub use self::deep::Answer;",
        ] {
            let got = found(&format!("{door}{good}"));
            assert_eq!(got, Vec::<String>::new(), "{good}");
        }
    }

    #[test]
    fn unknown_keys_are_refused() {
        assert!(check_snippet("closed_surface", "allow = [\"x\"]", &[]).is_err());
    }
}
