//! Names of a workspace: which item a path means, across files, re-exports and crates.

use crate::modules::Place;
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind, TypeKind, TypeTree};
use crate::rules::no_feature_cfg_in_verus::match_delim;
use crate::workspace::WorkspaceCtx;
use std::collections::{BTreeSet, HashMap, HashSet};

/// How deep a chain of `use` items is followed.
const MAX_USES: usize = 12;

/// The names being looked up, innermost first: `name` as module `at` calls it, `depth` imports deep.
struct Asked<'t> {
    at: &'t ModId,
    name: &'t str,
    depth: usize,
    by: Option<&'t Self>,
}

/// The imports that led to a name.
type Trail<'t> = Option<&'t Asked<'t>>;

/// Is this name of this module what is being looked up already? An import that leads back to itself adds nothing.
fn asked(trail: Trail<'_>, at: &ModId, name: &str) -> bool {
    let mut t = trail;
    while let Some(a) = t {
        if a.name == name && a.at == at {
            return true;
        }
        t = a.by;
    }
    false
}

/// What a path means.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Def {
    /// A free function.
    Fn(usize),
    /// A struct, enum or alias.
    Type(usize),
    /// A trait.
    Trait(usize),
    /// A `const` or `static`: the text of its type.
    Const(usize),
    /// An item of a type (`T::new`, `E::V`).
    OfType(usize, String),
    /// An item of a trait (`Tr::f`).
    OfTrait(usize, String),
    /// A module.
    Mod(ModId),
    /// Something outside the workspace, by its last segment.
    Ext(String),
}

/// A module: its crate and its path in it (`a::b`, empty for the root).
pub type ModId = (usize, String);

/// Where a function may be named from.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Vis {
    /// `pub`, or a trait's method.
    Open,
    /// `pub(crate)` and other restricted forms, or no visibility: within this module.
    In(String),
}

/// A function of the workspace.
pub struct FnItem<'a> {
    /// Its file.
    pub file: &'a ParsedFile,
    /// The parser's facts.
    pub info: &'a FnInfo,
    /// Its module.
    pub module: ModId,
    /// The type its `impl` is for.
    pub of_type: Option<usize>,
    /// The trait that declares it, or that its `impl` implements.
    pub of_trait: Option<usize>,
    /// Takes `self`.
    pub method: bool,
    /// Parameters, `self` included.
    pub arity: usize,
    vis: Vis,
}

impl FnItem<'_> {
    /// `Type::f`, `Trait::f` or `f`.
    pub fn label(&self, names: &Names<'_>) -> String {
        let owner = if self.info.in_trait {
            self.of_trait.map(|t| names.traits[t].name)
        } else {
            self.info.impl_self.as_deref()
        };
        owner.map_or_else(
            || self.info.name.clone(),
            |o| format!("{o}::{}", self.info.name),
        )
    }
}

/// A type of the workspace.
pub struct TypeItem<'a> {
    /// Its file.
    pub file: &'a ParsedFile,
    /// Its facts.
    pub def: &'a crate::parse::TypeDef,
    /// Its module.
    pub module: ModId,
    /// An alias's target.
    pub target: Option<TypeTree>,
    /// Its type and const parameters, lifetimes left out.
    pub params: Vec<String>,
}

/// A trait of the workspace.
pub struct TraitItem<'a> {
    /// Its name.
    pub name: &'a str,
    /// Its module.
    pub module: ModId,
    /// Traits of the workspace it extends.
    pub supers: Vec<usize>,
    /// It extends a trait outside the workspace too.
    pub outside: bool,
    /// Associated types with the text of their bounds.
    pub assoc: HashMap<String, Vec<String>>,
}

/// Who implements a trait.
#[derive(Default)]
pub struct Impls {
    /// Types of the workspace.
    pub types: HashSet<usize>,
    /// Types outside it, by name.
    pub outside: HashSet<String>,
    /// An impl for a type parameter.
    pub blanket: bool,
}

#[derive(Default)]
struct Module<'a> {
    fns: HashMap<&'a str, Vec<usize>>,
    types: HashMap<&'a str, Vec<usize>>,
    traits: HashMap<&'a str, Vec<usize>>,
    consts: HashMap<&'a str, usize>,
    subs: HashSet<String>,
    /// The name a `use` binds and its path.
    uses: HashMap<&'a str, Vec<String>>,
    globs: Vec<&'a str>,
    /// What the globs bring in: modules and enums.
    through: Vec<Def>,
}

/// Every name of the workspace.
pub struct Names<'a> {
    /// Its functions of one mode.
    pub fns: Vec<FnItem<'a>>,
    /// Types.
    pub types: Vec<TypeItem<'a>>,
    /// Traits.
    pub traits: Vec<TraitItem<'a>>,
    /// The type of each `const` and `static`, with its module.
    pub consts: Vec<(TypeTree, ModId)>,
    /// Per trait, who implements it.
    pub impls: Vec<Impls>,
    /// Methods and associated functions by type and name.
    pub of_type: HashMap<(usize, &'a str), Vec<usize>>,
    /// Functions a trait declares, by trait and name.
    pub of_trait: HashMap<(usize, &'a str), Vec<usize>>,
    /// The functions of the impls of a trait, by trait and name.
    pub of_impls: HashMap<(usize, &'a str), Vec<usize>>,
    /// Traits that declare a function of this name.
    pub traits_with: HashMap<&'a str, Vec<usize>>,
    /// `type Name = ..` of trait impls, by implementing type and name, with the impl's module.
    pub assoc: HashMap<(usize, String), (TypeTree, ModId)>,
    modules: HashMap<ModId, Module<'a>>,
    /// Per crate, the crates it can name, by the name it names them.
    deps: Vec<HashMap<String, usize>>,
    /// Per crate, every crate it reaches.
    reach: Vec<BTreeSet<usize>>,
    /// The mode of `fns`.
    mode: FnMode,
    /// Test code counts: its functions, and what only tests depend on.
    tests: bool,
    /// Per file, its parts that are not in the build asked about.
    hidden: Hidden<'a>,
    /// Names of methods whose type is not known.
    unowned: HashSet<&'a str>,
    /// Per crate, the crates outside the workspace that its code can name. `None`: not asked for, and a path that starts with
    /// a name nothing explains is taken to start in one.
    outside: Option<Vec<HashSet<String>>>,
    /// The module path of each file.
    homes: HashMap<&'a str, String>,
    /// Files that only some builds compile, by the `cfg` on their `mod`.
    gated: HashSet<String>,
}

/// The module path of a file, from its place in its crate.
fn file_module(dir: &str, path: &str) -> String {
    let rel = path.strip_prefix(dir).unwrap_or(path);
    let rel = rel.trim_start_matches('/');
    if rel == "build.rs" {
        return String::new(); // the build script; `src/build.rs` is a module
    }
    let rel = rel.strip_prefix("src/").unwrap_or(rel);
    let rel = rel.strip_suffix(".rs").unwrap_or(rel);
    let mut segs: Vec<&str> = rel.split('/').collect();
    if segs.first() == Some(&"bin") {
        segs.remove(0);
        return if segs.len() > 1 {
            segs[1..].join("::")
        } else {
            String::new()
        };
    }
    if matches!(segs.last(), Some(&("mod" | "lib" | "main"))) {
        segs.pop();
    }
    segs.join("::")
}

/// The module path of each file, by the `mod` items that lead to it from a file with none: `#[path]` gives a file another
/// name than its own. One that no `mod` leads to has the path its place suggests.
fn homes<'a>(ctx: &WorkspaceCtx<'a>) -> HashMap<&'a str, String> {
    let files: HashMap<&str, &'a ParsedFile> =
        ctx.ws.files.iter().map(|f| (f.path.as_str(), f)).collect();
    let mut out: HashMap<&'a str, String> = HashMap::new();
    let mut todo: Vec<(&'a ParsedFile, Place)> = Vec::new();
    for f in &ctx.ws.files {
        let Some(c) = f.crate_index else { continue };
        if file_module(&ctx.crates()[c].dir, &f.path).is_empty() {
            out.insert(&f.path, String::new());
            todo.push((f, Place::root(&f.path)));
        }
    }
    // A file that two `mod`s lead to is where the one without a `#[path]` puts it.
    let mut late: Vec<(&'a ParsedFile, Place, String)> = Vec::new();
    loop {
        let Some((f, place)) = todo.pop() else {
            let Some((g, place, module)) = late.pop() else {
                break;
            };
            if !out.contains_key(g.path.as_str()) {
                out.insert(&g.path, module);
                todo.push((g, place));
            }
            continue;
        };
        for m in f.mods.iter().filter(|m| m.external) {
            let mut inside = out[f.path.as_str()].clone();
            for (name, _) in &m.inline {
                inside = join(&inside, name);
            }
            let module = join(&inside, m.name.trim_start_matches("r#"));
            for to in place.candidates(m).into_iter().flatten() {
                if let Some(&g) = files.get(to.path.as_str())
                    && g.crate_index == f.crate_index
                    && !out.contains_key(g.path.as_str())
                {
                    if m.path_attr.is_some() || !m.cfg_paths.is_empty() {
                        late.push((g, to.place, module.clone()));
                    } else {
                        out.insert(&g.path, module.clone());
                        todo.push((g, to.place));
                    }
                }
            }
        }
    }
    for f in &ctx.ws.files {
        if let Some(c) = f.crate_index {
            out.entry(&f.path)
                .or_insert_with(|| file_module(&ctx.crates()[c].dir, &f.path));
        }
    }
    out
}

/// A part of a file: from a line and column up to another, that one left out.
pub type Span = ((u32, u32), (u32, u32));

/// Parts of files, by the file's path; each file's in order.
pub type Hidden<'a> = HashMap<&'a str, Vec<Span>>;

/// A file's inline modules: first line, last line, name.
type Inline<'a> = Vec<(u32, u32, &'a str)>;

/// The line spans of a file's inline modules, outermost first.
fn inline_modules(f: &ParsedFile) -> Inline<'_> {
    f.mods
        .iter()
        .filter(|m| !m.external)
        .filter_map(|m| {
            let at = f.token_index((m.line, m.col));
            let open = (at..f.tokens.len().min(at + 4)).find(|&i| f.tokens[i].is_punct("{"))?;
            let close = match_delim(&f.tokens, open)?;
            Some((m.line, f.tokens[close].line, m.name.as_str()))
        })
        .collect()
}

/// `a::b` joined with `c`.
fn join(m: &str, name: &str) -> String {
    if m.is_empty() {
        name.to_string()
    } else {
        format!("{m}::{name}")
    }
}

fn parent(m: &str) -> String {
    m.rsplit_once("::")
        .map_or_else(String::new, |(p, _)| p.to_string())
}

/// Is module `inner` the module `outer` or below it?
fn within(inner: &str, outer: &str) -> bool {
    outer.is_empty()
        || inner == outer
        || inner
            .strip_prefix(outer)
            .is_some_and(|r| r.starts_with("::"))
}

/// The tokens' text, spaced so that it parses again.
fn spaced(toks: &[Tok]) -> String {
    let mut s = String::new();
    for t in toks {
        s.push_str(&t.text);
        if !matches!(t.kind, TokKind::Punct { joint: true }) {
            s.push(' ');
        }
    }
    s
}

/// A type written as `toks`.
fn tree_of(toks: &[Tok]) -> Option<TypeTree> {
    let ty: verus_syn::Type = verus_syn::parse_str(&spaced(toks)).ok()?;
    Some(crate::parse::type_tree(&ty))
}

/// The first token from `from` that is one of `ends` outside groups and generic arguments.
fn type_end(toks: &[Tok], from: usize, ends: &[&str]) -> usize {
    let (mut angle, mut i) = (0i32, from);
    while i < toks.len() {
        let t = &toks[i];
        if t.kind == TokKind::Close || angle <= 0 && ends.iter().any(|e| t.is_punct(e)) {
            return i;
        }
        if t.kind == TokKind::Open {
            i = match_delim(toks, i).unwrap_or(toks.len());
        } else if t.is_punct("<") {
            angle += 1;
        } else if t.is_punct(">") && !(i > 0 && toks[i - 1].is_punct("-")) {
            angle -= 1;
        }
        i += 1;
    }
    toks.len()
}

/// The type written at an interface position: after the name and `:` when it has a name.
pub fn site_type(f: &ParsedFile, s: &crate::parse::TypeSite) -> Option<TypeTree> {
    let mut at = f.token_index((s.line, s.col));
    if s.index.is_none() {
        at = (at..f.tokens.len()).find(|&i| f.tokens[i].is_punct(":"))? + 1;
    }
    // A site's line and column may be the type's own (a tuple field) or its `pub`'s.
    if f.tokens.get(at)?.is_ident("pub") {
        at += 1;
        if f.tokens.get(at)?.is_punct("(") {
            at = match_delim(&f.tokens, at)? + 1;
        }
    }
    let end = type_end(&f.tokens, at, &[",", ";", "="]);
    tree_of(&f.tokens[at..end])
}

/// The target of the alias whose name is `toks[0]`.
fn alias_target(toks: &[Tok]) -> Option<TypeTree> {
    let eq = type_end(toks, 1, &["=", ";"]);
    let end = type_end(toks, eq + 1, &[";"]);
    toks.get(eq)?
        .is_punct("=")
        .then(|| tree_of(&toks[eq + 1..end]))
        .flatten()
}

/// The type and const parameters of the type whose name is `toks[0]`.
fn type_parameters(toks: &[Tok]) -> Vec<String> {
    let mut out = Vec::new();
    if !toks.get(1).is_some_and(|t| t.is_punct("<")) {
        return out;
    }
    let mut at = 2;
    loop {
        let end = type_end(toks, at, &[",", ">"]);
        let p = &toks[at..end];
        match p {
            [k, n, ..] if k.is_ident("const") => out.push(n.text.clone()),
            [n, ..] if n.kind == TokKind::Ident => out.push(n.text.clone()),
            _ => {}
        }
        if !toks.get(end).is_some_and(|t| t.is_punct(",")) {
            return out;
        }
        at = end + 1;
    }
}

/// The visibility of the function whose name is at `at`, read from the tokens before it.
/// Is `info` written in the body of another function of its own `impl` or trait? The parser's facts give it their type, but
/// it is a free function.
fn nested(f: &ParsedFile, info: &FnInfo) -> bool {
    if info.impl_self.is_none() && !info.in_trait {
        return false;
    }
    let at = (info.line, info.col);
    let around = f.fns.iter().filter(|g| {
        g.body_span
            .is_some_and(|(open, close)| open < at && at < close)
    });
    let of = |g: &FnInfo| (g.impl_self.clone(), g.impl_trait.clone(), g.in_trait);
    around
        .max_by_key(|g| (g.line, g.col))
        .is_some_and(|g| of(g) == of(info))
}

fn visibility(f: &ParsedFile, info: &FnInfo, module: &str) -> Vis {
    if info.in_trait || info.impl_trait.is_some() || info.declared_pub {
        return Vis::Open;
    }
    let mut i = f.token_index((info.line, info.col));
    // Back over the modifiers to the visibility, if any.
    while i > 0 {
        let t = &f.tokens[i - 1];
        let modifier = [
            "fn", "exec", "const", "unsafe", "async", "spec", "open", "closed", "uninterp",
        ]
        .iter()
        .any(|m| t.is_ident(m));
        if modifier {
            i -= 1;
            continue;
        }
        // `open(crate)`, `spec(checked)`.
        if t.is_punct(")")
            && let Some(open) = crate::rules::no_feature_cfg_in_verus::match_open(&f.tokens, i - 1)
            && open > 0
            && (f.tokens[open - 1].is_ident("open") || f.tokens[open - 1].is_ident("spec"))
        {
            i = open - 1;
            continue;
        }
        if t.is_punct(")")
            && let Some(open) = crate::rules::no_feature_cfg_in_verus::match_open(&f.tokens, i - 1)
            && open > 0
            && f.tokens[open - 1].is_ident("pub")
        {
            let inside = &f.tokens[open + 1..i - 1];
            if inside.iter().any(|t| t.is_ident("crate")) && inside.len() == 1 {
                return Vis::In(String::new());
            }
            if inside.iter().any(|t| t.is_ident("super")) && inside.len() == 1 {
                return Vis::In(parent(module));
            }
            if inside.iter().any(|t| t.is_ident("self")) && inside.len() == 1 {
                return Vis::In(module.to_string());
            }
            return Vis::In(String::new());
        }
        break;
    }
    Vis::In(module.to_string())
}

/// Dependencies of each crate by the name code uses; with `tests`, those of its tests too.
fn dep_names(ctx: &WorkspaceCtx<'_>, tests: bool) -> Vec<HashMap<String, usize>> {
    let crates = ctx.crates();
    let by_name: HashMap<&str, usize> = crates
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let root: Option<toml::Table> = ctx.read("Cargo.toml").and_then(|t| toml::from_str(&t).ok());
    let ws = root
        .as_ref()
        .and_then(|r| r.get("workspace")?.get("dependencies")?.as_table());
    let mut out: Vec<HashMap<String, usize>> = Vec::with_capacity(crates.len());
    for (i, c) in crates.iter().enumerate() {
        let path = if c.dir.is_empty() {
            "Cargo.toml".to_string()
        } else {
            format!("{}/Cargo.toml", c.dir)
        };
        let doc: toml::Table = ctx
            .read(&path)
            .and_then(|t| toml::from_str(&t).ok())
            .unwrap_or_default();
        let mut tables: Vec<&toml::Table> = Vec::new();
        let mut kinds = vec!["dependencies", "build-dependencies"];
        if tests {
            kinds.push("dev-dependencies");
        }
        for k in &kinds {
            tables.extend(doc.get(*k).and_then(toml::Value::as_table));
        }
        if let Some(targets) = doc.get("target").and_then(toml::Value::as_table) {
            for t in targets.values() {
                tables.extend(t.get("dependencies").and_then(toml::Value::as_table));
                if tests {
                    tables.extend(t.get("dev-dependencies").and_then(toml::Value::as_table));
                }
            }
        }
        // The crate itself: a binary names its own library.
        let mut m = HashMap::from([(c.name.replace('-', "_"), i)]);
        for (key, v) in tables.into_iter().flatten() {
            let own = v.get("package").and_then(toml::Value::as_str);
            let shared = || ws?.get(key)?.get("package")?.as_str();
            let package = own.or_else(shared).unwrap_or(key);
            if let Some(&j) = by_name.get(package) {
                m.insert(key.replace('-', "_"), j);
            }
        }
        out.push(m);
    }
    out
}

/// Per crate, the crates outside the workspace that its code can name: the libraries and its manifest's dependencies.
fn outside_crates(ctx: &WorkspaceCtx<'_>) -> Vec<HashSet<String>> {
    let of = |c: &crate::workspace::CrateInfo| {
        let path = format!("{}/Cargo.toml", c.dir);
        let text = ctx.read(path.trim_start_matches('/'));
        let doc: toml::Table = text
            .and_then(|t| toml::from_str(&t).ok())
            .unwrap_or_default();
        let mut out: HashSet<String> = LIBRARIES.map(String::from).into();
        out.extend(["proc_macro".to_string(), "test".to_string()]);
        let targets = doc.get("target").and_then(toml::Value::as_table);
        let tables = targets.into_iter().flat_map(|t| t.values());
        for t in std::iter::once(&doc).chain(tables.filter_map(toml::Value::as_table)) {
            for kind in ["dependencies", "build-dependencies", "dev-dependencies"] {
                let names = t.get(kind).and_then(toml::Value::as_table);
                out.extend(
                    names
                        .into_iter()
                        .flat_map(|n| n.keys())
                        .map(|k| k.replace('-', "_")),
                );
            }
        }
        out
    };
    ctx.crates().iter().map(of).collect()
}

fn closure_of(deps: &[HashMap<String, usize>]) -> Vec<BTreeSet<usize>> {
    (0..deps.len())
        .map(|start| {
            let mut seen = BTreeSet::from([start]);
            let mut stack = vec![start];
            while let Some(i) = stack.pop() {
                for &j in deps[i].values() {
                    if seen.insert(j) {
                        stack.push(j);
                    }
                }
            }
            seen
        })
        .collect()
}

/// The module of `line` in a file of module `base`.
fn module_at(base: &str, inline: &[(u32, u32, &str)], line: u32) -> String {
    inline
        .iter()
        .filter(|&&(a, b, _)| a <= line && line <= b)
        .fold(base.to_string(), |m, &(_, _, name)| join(&m, name))
}

/// Names outside the workspace that need no `use`, and that an `impl` may be for.
const PRELUDE: &[&str] = &[
    "Vec", "String", "Option", "Result", "Box", "str", "bool", "char", "u8", "u16", "u32", "u64",
    "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64",
];

/// Is `name` one of the standard prelude's types?
pub fn is_plain(name: &str) -> bool {
    PRELUDE.contains(&name)
}

/// The crates that are always there and never of the workspace.
const LIBRARIES: [&str; 4] = ["std", "core", "alloc", "vstd"];

/// Ghost types of vstd's prelude.
const VSTD_TYPES: [&str; 6] = ["IMap", "ISet", "Map", "Multiset", "Seq", "Set"];

impl<'a> Names<'a> {
    /// Index the workspace's shipped code and its exec functions.
    pub fn new(ctx: &WorkspaceCtx<'a>) -> Self {
        Self::of_mode(ctx, FnMode::Exec, false)
    }

    /// As [`Self::new`], without what is declared in the parts `hidden` lists for a file. A path starts outside the workspace only
    /// when its first name is a library's or a crate its manifest depends on.
    pub fn without(ctx: &WorkspaceCtx<'a>, hidden: Hidden<'a>) -> Self {
        Self::index(ctx, FnMode::Exec, false, hidden, true)
    }

    /// Index the workspace with its functions of `mode`; with `tests`, test code too.
    pub fn of_mode(ctx: &WorkspaceCtx<'a>, mode: FnMode, tests: bool) -> Self {
        Self::index(ctx, mode, tests, HashMap::new(), false)
    }

    fn index(
        ctx: &WorkspaceCtx<'a>,
        mode: FnMode,
        tests: bool,
        hidden: Hidden<'a>,
        strict: bool,
    ) -> Self {
        let deps = dep_names(ctx, tests);
        let reach = closure_of(&deps);
        let mut n = Names {
            fns: Vec::new(),
            types: Vec::new(),
            traits: Vec::new(),
            consts: Vec::new(),
            impls: Vec::new(),
            of_type: HashMap::new(),
            of_trait: HashMap::new(),
            of_impls: HashMap::new(),
            traits_with: HashMap::new(),
            assoc: HashMap::new(),
            modules: HashMap::new(),
            deps,
            reach,
            mode,
            tests,
            hidden,
            homes: homes(ctx),
            unowned: HashSet::new(),
            outside: strict.then(|| outside_crates(ctx)),
            gated: (ctx.ws)
                .gated_module_files(&|_, m| !m.cfg_features.is_empty())
                .into_iter()
                .map(|(path, ..)| path.to_string())
                .collect(),
        };
        let files: Vec<&'a ParsedFile> = ctx
            .ws
            .files
            .iter()
            .filter(|f| f.crate_index.is_some())
            .collect();
        let places: Vec<(usize, String, Inline<'a>)> = files
            .iter()
            .map(|f| {
                let c = f.crate_index.unwrap_or(0);
                (
                    c,
                    n.homes.get(f.path.as_str()).cloned().unwrap_or_default(),
                    inline_modules(f),
                )
            })
            .collect();
        let mut trait_lines: Vec<Vec<(u32, usize)>> = Vec::new();
        for (f, (c, base, inline)) in files.iter().zip(&places) {
            trait_lines.push(n.declare(f, *c, base, inline));
        }
        n.settle_globs();
        n.supertraits(&files, &trait_lines);
        n.impls = n.traits.iter().map(|_| Impls::default()).collect();
        for ((f, (c, base, inline)), traits) in files.iter().zip(&places).zip(&trait_lines) {
            n.functions(f, *c, base, inline, traits);
            n.implementations(f, *c, base, inline);
        }
        n
    }

    /// Types, traits, constants, modules and `use` items of one file: `(line, trait)` of its traits.
    fn declare(
        &mut self,
        f: &'a ParsedFile,
        c: usize,
        base: &str,
        inline: &[(u32, u32, &'a str)],
    ) -> Vec<(u32, usize)> {
        let at = |line: u32| (c, module_at(base, inline, line));
        self.modules.entry((c, base.to_string())).or_default();
        // A file's module is known to its parent even when the `mod` item is not read (a macro).
        if !base.is_empty() {
            let mut m = base.to_string();
            while !m.is_empty() {
                let p = parent(&m);
                let name = m.rsplit("::").next().unwrap_or(&m).to_string();
                self.modules
                    .entry((c, p.clone()))
                    .or_default()
                    .subs
                    .insert(name);
                m = p;
            }
        }
        for &(a, _, name) in inline {
            let outer: Vec<_> = inline
                .iter()
                .copied()
                .filter(|&(first, last, other)| {
                    (first < a || other != name) && first <= a && a <= last
                })
                .collect();
            let m = (c, module_at(base, &outer, a));
            self.modules
                .entry(m)
                .or_default()
                .subs
                .insert(name.to_string());
        }
        for t in &f.types {
            if !self.there(f, t.line, t.col) {
                continue;
            }
            let module = at(t.line);
            let k = self.types.len();
            let name_at = f.token_index((t.line, t.col));
            let target = (t.kind == TypeKind::Alias)
                .then(|| alias_target(&f.tokens[name_at..]))
                .flatten();
            let params = type_parameters(&f.tokens[name_at..]);
            self.modules
                .entry(module.clone())
                .or_default()
                .types
                .entry(&t.name)
                .or_default()
                .push(k);
            self.types.push(TypeItem {
                file: f,
                def: t,
                module,
                target,
                params,
            });
        }
        let mut lines = Vec::new();
        for t in &f.traits {
            let module = at(t.line);
            let k = self.traits.len();
            self.modules
                .entry(module.clone())
                .or_default()
                .traits
                .entry(&t.name)
                .or_default()
                .push(k);
            self.traits.push(TraitItem {
                name: &t.name,
                module,
                supers: Vec::new(),
                outside: false,
                assoc: HashMap::new(),
            });
            lines.push((t.line, k));
        }
        for s in &f.type_sites {
            if matches!(
                s.kind,
                crate::parse::SiteKind::Const | crate::parse::SiteKind::Static
            ) && self.there(f, s.line, s.col)
                && let Some(tree) = site_type(f, s)
            {
                let module = at(s.line);
                let k = self.consts.len();
                self.modules
                    .entry(module.clone())
                    .or_default()
                    .consts
                    .insert(&s.owner, k);
                self.consts.push((tree, module));
            }
        }
        self.imports(f, &at);
        lines
    }

    /// The `use` items of one file; `at`: the module of a line.
    fn imports(&mut self, f: &'a ParsedFile, at: &impl Fn(u32) -> ModId) {
        let renamed: HashSet<(u32, u32)> = f.use_renames.iter().map(|r| (r.line, r.col)).collect();
        for u in &f.use_paths {
            if renamed.contains(&(u.line, u.col)) || !self.there(f, u.line, u.col) {
                continue;
            }
            let m = self.modules.entry(at(u.line)).or_default();
            if let Some(p) = u.path.strip_suffix("::*") {
                m.globs.push(p);
                continue;
            }
            let path = u.path.strip_suffix("::self").unwrap_or(&u.path);
            let name = path.rsplit("::").next().unwrap_or(path);
            m.uses.entry(name).or_default().push(path.to_string());
        }
        for r in &f.use_renames {
            if !self.there(f, r.line, r.col) {
                continue;
            }
            let m = self.modules.entry(at(r.line)).or_default();
            let mut path = r.path.clone();
            if r.name != "self" {
                path.push(r.name.clone());
            }
            m.uses.entry(&r.rename).or_default().push(path.join("::"));
        }
    }

    /// Each trait's supertraits and associated types, from the tokens of its declaration.
    fn supertraits(&mut self, files: &[&'a ParsedFile], lines: &[Vec<(u32, usize)>]) {
        for (f, traits) in files.iter().zip(lines) {
            for (info, &(_, k)) in f.traits.iter().zip(traits) {
                let at = f.token_index((info.line, info.col));
                let Some(open) = (at..f.tokens.len()).find(|&i| f.tokens[i].is_punct("{")) else {
                    continue;
                };
                let head = &f.tokens[at + 1..open];
                let mut depth = 0i32;
                let from = head.iter().position(|t| {
                    if t.is_punct("<") {
                        depth += 1;
                    } else if t.is_punct(">") {
                        depth -= 1;
                    }
                    depth == 0 && t.is_punct(":")
                });
                let bounds = from.map_or(&[][..], |i| &head[i + 1..]);
                let module = self.traits[k].module.clone();
                let (supers, outside) = self.bounds_in(&module, bounds);
                let close = match_delim(&f.tokens, open).unwrap_or(open);
                let mut assoc = HashMap::new();
                let mut i = open + 1;
                while i < close {
                    if f.tokens[i].kind == TokKind::Open {
                        i = match_delim(&f.tokens, i).unwrap_or(close) + 1;
                        continue;
                    }
                    if f.tokens[i].is_ident("type") && i + 1 < close {
                        let end = (i..close)
                            .find(|&j| f.tokens[j].is_punct(";"))
                            .unwrap_or(close);
                        let bounds = f.tokens[i + 2..end]
                            .iter()
                            .filter(|t| t.kind == TokKind::Ident);
                        assoc.insert(
                            f.tokens[i + 1].text.clone(),
                            bounds.map(|t| t.text.clone()).collect(),
                        );
                        i = end;
                    }
                    i += 1;
                }
                let t = &mut self.traits[k];
                t.supers = supers;
                t.outside = outside;
                t.assoc = assoc;
            }
        }
    }

    /// The workspace traits among the bounds `toks`, and whether one is not of the workspace.
    fn bounds_in(&self, module: &ModId, toks: &[Tok]) -> (Vec<usize>, bool) {
        let (mut found, mut outside, mut depth) = (Vec::new(), false, 0i32);
        let mut path: Vec<String> = Vec::new();
        let mut paths = Vec::new();
        for (i, t) in toks.iter().enumerate() {
            if t.is_ident("where") {
                break;
            }
            if t.is_punct("<") {
                depth += 1;
            } else if t.is_punct(">") {
                depth -= 1;
            } else if depth == 0
                && t.kind == TokKind::Ident
                && !(i > 0 && toks[i - 1].is_punct("'"))
            {
                path.push(t.text.clone());
            } else if depth == 0 && t.is_punct("+") && !path.is_empty() {
                paths.push(std::mem::take(&mut path));
            }
        }
        if !path.is_empty() {
            paths.push(path);
        }
        for p in paths {
            let k = self.trait_named(module, &p.join("::"));
            outside |= k.is_none();
            found.extend(k);
        }
        (found, outside)
    }

    /// The workspace trait `path` (generic arguments allowed) means in `module`.
    pub fn trait_named(&self, module: &ModId, path: &str) -> Option<usize> {
        let path = path.split('<').next().unwrap_or(path);
        self.path(module, path).into_iter().find_map(|d| match d {
            Def::Trait(k) => Some(k),
            _ => None,
        })
    }

    /// The type an `impl` for the bare name `name` in `module` is for: a type of the workspace, a name
    /// outside it, or neither (a type parameter).
    pub fn self_type(&self, module: &ModId, name: &str) -> (Option<usize>, Option<String>) {
        for d in self.path(module, name) {
            match d {
                Def::Type(k) => return (Some(self.unalias(k)), None),
                Def::Ext(n) => return (None, Some(n)),
                _ => {}
            }
        }
        if PRELUDE.contains(&name) {
            return (None, Some(name.to_string()));
        }
        // `impl a::b::T`: the facts keep the last segment; the one type of that name in reach.
        let hits: Vec<usize> = (0..self.types.len())
            .filter(|&k| {
                self.types[k].def.name == name
                    && self.reach[module.0].contains(&self.types[k].module.0)
            })
            .collect();
        match hits.as_slice() {
            [k] => (Some(self.unalias(*k)), None),
            _ => (None, None),
        }
    }

    /// The type an alias ends at.
    pub fn unalias(&self, k: usize) -> usize {
        let mut k = k;
        for _ in 0..MAX_USES {
            let Some(name) = self.types[k]
                .target
                .as_ref()
                .and_then(|t| t.ident.as_ref().map(|_| &t.text))
            else {
                break;
            };
            let path = name.split('<').next().unwrap_or(name);
            match self
                .path(&self.types[k].module, path)
                .into_iter()
                .find_map(|d| match d {
                    Def::Type(j) if j != k => Some(j),
                    _ => None,
                }) {
                Some(j) => k = j,
                None => break,
            }
        }
        k
    }

    fn functions(
        &mut self,
        f: &'a ParsedFile,
        c: usize,
        base: &str,
        inline: &[(u32, u32, &'a str)],
        traits: &[(u32, usize)],
    ) {
        // The functions of one `impl` ask for the same names.
        let mut selves: HashMap<(ModId, &str), Option<usize>> = HashMap::new();
        let mut impls: HashMap<(ModId, &str), Option<usize>> = HashMap::new();
        let (mode, tests) = (self.mode, self.tests);
        for info in f
            .fns
            .iter()
            .filter(|g| g.mode == mode && (tests || !f.is_test_line(g.line)))
        {
            if !self.there(f, info.line, info.col) {
                continue;
            }
            let module = (c, module_at(base, inline, info.line));
            let nested = nested(f, info);
            let of_type = info.impl_self.as_deref().filter(|_| !nested).and_then(|t| {
                let me = selves.entry((module.clone(), t));
                *me.or_insert_with(|| self.self_type(&module, t).0)
            });
            let of_trait = if nested {
                None
            } else if info.in_trait {
                let above = traits.iter().filter(|(l, _)| *l <= info.line);
                above.max().map(|&(_, k)| k)
            } else {
                info.impl_trait.as_deref().and_then(|t| {
                    let known = impls.entry((module.clone(), t));
                    *known.or_insert_with(|| self.trait_named(&module, t))
                })
            };
            let sig = &f.tokens[f.token_index((info.line, info.col))..];
            let method = takes_self(sig);
            let vis = visibility(f, info, &module.1);
            if method && of_type.is_none() && of_trait.is_none() {
                self.unowned.insert(&info.name);
            }
            let k = self.fns.len();
            if let Some(t) = of_type {
                self.of_type.entry((t, &info.name)).or_default().push(k);
            }
            if info.in_trait
                && let Some(t) = of_trait
            {
                self.of_trait.entry((t, &info.name)).or_default().push(k);
                let with = self.traits_with.entry(&info.name).or_default();
                if !with.contains(&t) {
                    with.push(t);
                }
            }
            if !info.in_trait
                && let Some(t) = of_trait
            {
                self.of_impls.entry((t, &info.name)).or_default().push(k);
            }
            let owned = info.in_trait || info.impl_self.is_some() || info.impl_trait.is_some();
            if nested || !owned {
                self.modules
                    .entry(module.clone())
                    .or_default()
                    .fns
                    .entry(&info.name)
                    .or_default()
                    .push(k);
            }
            self.fns.push(FnItem {
                file: f,
                info,
                module,
                of_type,
                of_trait,
                method,
                arity: info.params.len() + usize::from(method),
                vis,
            });
        }
    }

    fn implementations(
        &mut self,
        f: &'a ParsedFile,
        c: usize,
        base: &str,
        inline: &[(u32, u32, &'a str)],
    ) {
        for i in f.trait_impls.iter().filter(|i| !f.is_test_line(i.line)) {
            if !self.there(f, i.line, i.col) {
                continue;
            }
            let module = (c, module_at(base, inline, i.line));
            let (ty, ext) = i
                .self_type
                .as_deref()
                .map_or((None, None), |s| self.self_type(&module, s));
            if let Some(k) = self.trait_named(&module, &i.trait_path) {
                let who = &mut self.impls[k];
                match (ty, ext) {
                    (Some(t), _) => {
                        who.types.insert(t);
                    }
                    (None, Some(n)) => {
                        who.outside.insert(n);
                    }
                    (None, None) => who.blanket = true,
                }
            }
            let Some(t) = ty else { continue };
            // `type Name = ..;` directly in the impl's body.
            let at = f.token_index((i.line, i.col));
            let Some(open) = (at..f.tokens.len()).find(|&j| f.tokens[j].is_punct("{")) else {
                continue;
            };
            let close = match_delim(&f.tokens, open).unwrap_or(open);
            let mut j = open + 1;
            while j < close {
                if f.tokens[j].kind == TokKind::Open {
                    j = match_delim(&f.tokens, j).unwrap_or(close) + 1;
                    continue;
                }
                if f.tokens[j].is_ident("type") && j + 2 < close {
                    let end = (j..close)
                        .find(|&e| f.tokens[e].is_punct(";"))
                        .unwrap_or(close);
                    if f.tokens[j + 2].is_punct("=")
                        && let Some(tree) = tree_of(&f.tokens[j + 3..end])
                    {
                        self.assoc
                            .insert((t, f.tokens[j + 1].text.clone()), (tree, module.clone()));
                    }
                    j = end;
                }
                j += 1;
            }
        }
    }

    /// Enter an impl that a macro called in `module` writes: of the trait `path`, for the type whose name is `ty`; `every`: the
    /// name is a parameter of the impl. A type the macro makes itself is in no list, and a value of it has no known type.
    pub fn enter_impl(&mut self, module: &ModId, path: &str, ty: Option<&str>, every: bool) {
        let Some(t) = self.trait_named(module, path) else {
            return;
        };
        let (own, outside) = match ty {
            Some(ty) if !every => self.self_type(module, ty),
            _ => (None, None),
        };
        let who = &mut self.impls[t];
        who.types.extend(own);
        who.outside.extend(outside);
        who.blanket |= every;
    }

    /// The module of file `f`.
    pub fn module_of(&self, f: &ParsedFile) -> ModId {
        let c = f.crate_index.unwrap_or(0);
        let home = self.homes.get(f.path.as_str());
        (c, home.cloned().unwrap_or_default())
    }

    /// The module of each line of file `f`, its inline modules counted.
    pub fn module_by_line<'f>(&self, f: &'f ParsedFile) -> impl Fn(u32) -> ModId + use<'f> {
        let (c, base) = self.module_of(f);
        let inline = inline_modules(f);
        move |line| (c, module_at(&base, &inline, line))
    }

    /// The inline modules of file `f` of module `base`.
    pub fn inline_of(&self, f: &ParsedFile, base: &ModId) -> Vec<ModId> {
        let inline = inline_modules(f);
        let at = |line: u32| (base.0, module_at(&base.1, &inline, line));
        let all = inline.iter().map(|&(first, ..)| at(first));
        all.filter(|m| self.modules.contains_key(m)).collect()
    }

    /// How method `k` takes its receiver: `self`, `&self`, `&mutself`, or another form as written.
    pub fn receiver(&self, k: usize) -> &str {
        let sig = self.fns[k].info.signature.as_str();
        let end = sig.find("self").map_or(0, |i| i + 4);
        let from = sig[..end].rfind(['(', ',']).map_or(0, |i| i + 1);
        let form = &sig[from..end];
        if sig[end..].starts_with(':') {
            sig // `self: Box<Self>`: like no other
        } else {
            form.trim_start_matches("mut")
        }
    }

    /// Do only some builds have function `k`?
    pub fn in_some_builds(&self, k: usize) -> bool {
        let f = &self.fns[k];
        let line = f.info.line;
        f.info.attrs.iter().any(|a| a == "cfg")
            || (f.file.feature_spans.iter()).any(|(a, b, _)| *a <= line && line <= *b)
            || f.file.attrs.iter().any(|a| a.inner && a.path == "cfg")
            || self.gated.contains(&f.file.path)
    }

    /// Is this place of `f` in the build asked about?
    pub fn there(&self, f: &ParsedFile, line: u32, col: u32) -> bool {
        let at = (line, col);
        let spans = self.hidden.get(f.path.as_str());
        !spans.is_some_and(|s| s.iter().any(|&(from, to)| from <= at && at < to))
    }

    /// Does a path start outside the workspace only when a manifest says so ([`Self::without`])?
    pub const fn strict(&self) -> bool {
        self.outside.is_some()
    }

    /// Is there a method `name` whose `impl` is for something the lint has no name of (`impl dyn Tr`, a type a macro makes)?
    pub fn unowned(&self, name: &str) -> bool {
        self.unowned.contains(name)
    }

    /// May code in `module` name function `k`?
    pub fn visible(&self, k: usize, module: &ModId) -> bool {
        let f = &self.fns[k];
        match &f.vis {
            Vis::Open => self.reaches(module.0, f.module.0),
            Vis::In(m) => f.module.0 == module.0 && within(&module.1, m),
        }
    }

    /// May some code of crate `c` name function `k`?
    pub fn visible_in(&self, k: usize, c: usize) -> bool {
        let f = &self.fns[k];
        f.module.0 == c || f.vis == Vis::Open && self.reaches(c, f.module.0)
    }

    /// Is `name` a crate of the workspace, as crate `c` writes it?
    pub fn names_crate(&self, c: usize, name: &str) -> bool {
        self.deps[c].contains_key(name)
    }

    /// Does crate `c` depend on crate `on` (or is it the same)?
    pub fn reaches(&self, c: usize, on: usize) -> bool {
        self.reach[c].contains(&on)
    }

    /// What `path` (segments joined by `::`, no generic arguments) means in `module`. Empty: nothing
    /// known answers to it. Several: the name is declared more than once (`cfg` twins).
    pub fn path(&self, module: &ModId, path: &str) -> Vec<Def> {
        self.follow(module, path, None)
    }

    fn follow(&self, module: &ModId, path: &str, trail: Trail<'_>) -> Vec<Def> {
        let mut segs = path
            .split("::")
            .filter(|s| !s.is_empty())
            .map(|s| s.strip_prefix("r#").unwrap_or(s));
        let Some(first) = segs.next() else {
            return Vec::new();
        };
        let mut segs = segs.peekable();
        // Every glob counts for a ghost function's own name; the modules before it are the nearest ones.
        let ghost = self.mode != FnMode::Exec;
        let mut here = match first {
            "crate" | "$crate" => vec![Def::Mod((module.0, String::new()))],
            "self" => vec![Def::Mod(module.clone())],
            "super" => vec![Def::Mod((module.0, parent(&module.1)))],
            _ => {
                let mut d = self.lookup(module, first, trail, ghost && segs.peek().is_none());
                if d.is_empty() {
                    d.extend(
                        self.deps[module.0]
                            .get(first)
                            .map(|&c| Def::Mod((c, String::new()))),
                    );
                }
                if d.is_empty() && LIBRARIES.contains(&first) {
                    d.push(Def::Ext(first.to_string()));
                }
                d
            }
        };
        while let Some(s) = segs.next() {
            let every = ghost && segs.peek().is_none();
            let mut next = Vec::new();
            for d in here {
                match d {
                    Def::Mod(m) if s == "super" => next.push(Def::Mod((m.0, parent(&m.1)))),
                    Def::Mod(m) => next.extend(self.lookup(&m, s, trail, every)),
                    Def::Type(k) => next.push(Def::OfType(k, s.to_string())),
                    Def::Trait(k) => next.push(Def::OfTrait(k, s.to_string())),
                    Def::Ext(_) => next.push(Def::Ext(s.to_string())),
                    Def::Fn(_) | Def::Const(_) | Def::OfType(..) | Def::OfTrait(..) => {}
                }
            }
            here = next;
        }
        here
    }

    /// What module `m` itself calls `name`: its items and its imports by name.
    fn own(&self, m: &ModId, name: &str, trail: Trail<'_>) -> Vec<Def> {
        let Some(module) = self.modules.get(m) else {
            return Vec::new();
        };
        let mut out: Vec<Def> = Vec::new();
        let all = |v: Option<&Vec<usize>>| v.cloned().unwrap_or_default();
        out.extend(all(module.fns.get(name)).into_iter().map(Def::Fn));
        out.extend(all(module.types.get(name)).into_iter().map(Def::Type));
        out.extend(all(module.traits.get(name)).into_iter().map(Def::Trait));
        out.extend(module.consts.get(name).map(|&k| Def::Const(k)));
        if module.subs.contains(name) {
            out.push(Def::Mod((m.0, join(&m.1, name))));
        }
        let here = Asked {
            at: m,
            name,
            depth: trail.map_or(0, |t| t.depth) + 1,
            by: trail,
        };
        let again = here.depth > MAX_USES || asked(trail, m, name);
        for p in (module.uses.get(name).into_iter().flatten()).filter(|_| !again) {
            // `use name;` or `use name::{self}` of a crate: not this same import again.
            let found = if p == name {
                self.deps[m.0]
                    .get(name)
                    .map(|&c| Def::Mod((c, String::new())))
                    .into_iter()
                    .collect()
            } else {
                self.import(m, p, Some(&here))
            };
            // An import that leads nowhere is outside only when its path starts outside: one of the workspace is an item
            // the rule cannot see (a macro writes it), and stays unexplained.
            let head = p.split("::").next().unwrap_or(p);
            let ours = ["crate", "self", "super"].contains(&head)
                || self.deps[m.0].contains_key(head)
                || module.subs.contains(head)
                || self
                    .outside
                    .as_ref()
                    .is_some_and(|o| !o[m.0].contains(head));
            if found.is_empty() && !ours {
                out.push(Def::Ext(p.rsplit("::").next().unwrap_or(p).to_string()));
            }
            out.extend(found);
        }
        out.dedup();
        out
    }

    /// What `name` means in module `m`: its own items and imports, else what its globs bring in, nearest first. With `every`,
    /// what all of them bring in that `m` may name: only one can be meant, and the nearest may be private.
    fn lookup(&self, m: &ModId, name: &str, trail: Trail<'_>, every: bool) -> Vec<Def> {
        let mut out = self.own(m, name, trail);
        if !out.is_empty() {
            return out;
        }
        let mut seen: HashSet<&ModId> = HashSet::from([m]);
        let mut level: Vec<&ModId> = vec![m];
        while (every || out.is_empty()) && !level.is_empty() {
            let mut next: Vec<&ModId> = Vec::new();
            for d in level
                .iter()
                .filter_map(|m| self.modules.get(*m))
                .flat_map(|m| &m.through)
            {
                match d {
                    Def::Mod(t) if seen.insert(t) => {
                        let own = self.own(t, name, trail);
                        // What a module itself calls by this name hides what its globs bring in.
                        if own.is_empty() || !every {
                            next.push(t);
                        }
                        let named =
                            |d: &Def| !matches!(d, Def::Fn(k) if every && !self.visible(*k, m));
                        out.extend(own.into_iter().filter(named));
                    }
                    Def::Type(k) if self.is_variant(*k, name) => {
                        out.push(Def::OfType(*k, name.to_string()));
                    }
                    _ => {}
                }
            }
            level = next;
        }
        out.dedup();
        out
    }

    /// Does `path` in `module` start in the standard library or in vstd? By its own first name, by the import of it, or as
    /// a function of a type vstd's prelude brings in.
    pub fn of_library(&self, module: &ModId, path: &str) -> bool {
        let first = |p: &str| {
            p.split("::")
                .find(|s| !s.is_empty())
                .unwrap_or(p)
                .to_string()
        };
        let library = |p: &str| {
            let head = first(p);
            LIBRARIES.contains(&head.as_str()) && !self.deps[module.0].contains_key(&head)
        };
        let head = first(path);
        let uses = self
            .modules
            .get(module)
            .and_then(|m| m.uses.get(head.as_str()));
        if let Some(uses) = uses {
            return uses.iter().all(|p| library(p));
        }
        let meant = self.lookup(module, &head, None, false);
        if library(path) {
            return meant.is_empty();
        }
        VSTD_TYPES.contains(&head.as_str())
            && path != head
            && meant.iter().all(|d| *d == Def::Ext(head.clone()))
    }

    /// Settle what each glob brings in. A glob's path may itself go through a glob: a few rounds.
    fn settle_globs(&mut self) {
        for _ in 0..3 {
            let found: Vec<(ModId, Vec<Def>)> = self
                .modules
                .iter()
                .filter(|(_, m)| !m.globs.is_empty())
                .map(|(id, m)| {
                    let mut to: Vec<Def> = m
                        .globs
                        .iter()
                        .flat_map(|g| self.import(id, g, None))
                        .collect();
                    to.retain(|d| matches!(d, Def::Mod(t) if t != id) || matches!(d, Def::Type(_)));
                    (id.clone(), to)
                })
                .collect();
            for (id, to) in found {
                if let Some(m) = self.modules.get_mut(&id) {
                    m.through = to;
                }
            }
        }
    }

    /// The path of a `use` item: its first segment is a crate, `crate`/`self`/`super`, or a local name.
    fn import(&self, m: &ModId, path: &str, trail: Trail<'_>) -> Vec<Def> {
        let first = path.split("::").next().unwrap_or(path);
        // A local import bound to the same name as the path's own first segment would loop: go by the crate.
        if let Some(&c) = self.deps[m.0].get(first) {
            let rest = path.split_once("::").map_or("", |(_, r)| r);
            let root = (c, String::new());
            return if rest.is_empty() {
                vec![Def::Mod(root)]
            } else {
                self.follow(&root, &format!("self::{rest}"), trail)
            };
        }
        self.follow(m, path, trail)
    }

    /// Is `name` a variant of enum `k`?
    pub fn is_variant(&self, k: usize, name: &str) -> bool {
        self.types[k].def.kind == TypeKind::Enum
            && name.chars().next().is_some_and(char::is_uppercase)
    }
}

/// Does the function whose name token is `sig[0]` take `self`? Its first parameter then holds `self` before any `:`.
fn takes_self(sig: &[Tok]) -> bool {
    let mut depth = 0i32;
    let open = sig.iter().enumerate().skip(1).position(|(i, t)| {
        if t.is_punct("<") {
            depth += 1;
        } else if t.is_punct(">") && !sig[i - 1].is_punct("-") && !sig[i - 1].is_punct("=") {
            depth -= 1;
        }
        depth <= 0 && t.is_punct("(")
    });
    let Some(open) = open else { return false };
    sig[open + 2..]
        .iter()
        .take_while(|t| !t.is_punct(":") && !t.is_punct(","))
        .any(|t| t.is_ident("self"))
}
