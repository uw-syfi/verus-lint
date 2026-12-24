//! What a data crate's source may hold.

use super::manifest::under;
use crate::workspace::{CrateInfo, WorkspaceCtx};
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::collections::{BTreeMap, BTreeSet};
use verus_syn::spanned::Spanned;
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Attribute, File, GenericArgument, GenericParam, Generics, ImplItem, Item, ItemImpl, ItemUse,
    Meta, Path, PathArguments, TraitItem, Type, UseTree, Visibility,
};

/// Built-in types whose values are data.
const BUILT_IN: [&str; 18] = [
    "bool", "char", "f32", "f64", "i128", "i16", "i32", "i64", "i8", "isize", "str", "u128", "u16",
    "u32", "u64", "u8", "usize", "Self",
];

/// Crates every crate can name without a dependency.
const OUTSIDE: [&str; 5] = ["alloc", "core", "proc_macro", "std", "test"];

/// Attributes that add no code the source does not show.
const ATTRIBUTES: [&str; 18] = [
    "allow",
    "cfg",
    "cfg_attr",
    "cold",
    "default",
    "deny",
    "deprecated",
    "derive",
    "doc",
    "expect",
    "forbid",
    "inline",
    "must_use",
    "non_exhaustive",
    "repr",
    "rustfmt::skip",
    "track_caller",
    "warn",
];

/// Standard macros that expand to an expression of their arguments.
const MACROS: [&str; 17] = [
    "assert",
    "assert_eq",
    "assert_ne",
    "concat",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "format",
    "matches",
    "panic",
    "stringify",
    "todo",
    "unimplemented",
    "unreachable",
    "vec",
    "write",
    "writeln",
];

/// Words that start an item.
const ITEM_WORDS: [&str; 10] = [
    "enum",
    "extern",
    "impl",
    "macro",
    "macro_rules",
    "mod",
    "struct",
    "trait",
    "union",
    "use",
];

/// Words after which `! (..)` is a negation, not a macro call.
const NOT_MACROS: [&str; 6] = ["else", "if", "in", "match", "return", "while"];

/// Methods a derive writes, or that its trait gives: an inherent one of the same name is called instead.
const DERIVED_METHODS: [&str; 17] = [
    "clamp",
    "clone",
    "clone_from",
    "cmp",
    "default",
    "eq",
    "fmt",
    "ge",
    "gt",
    "hash",
    "hash_slice",
    "le",
    "lt",
    "max",
    "min",
    "ne",
    "partial_cmp",
];

/// The findings in the source of `judged`.
pub(super) fn check(
    ctx: &WorkspaceCtx<'_>,
    judged: &[&CrateInfo],
    derives: &BTreeSet<String>,
    types: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let mut shipped: BTreeMap<String, File> = BTreeMap::new();
    let mut names = Names::default();
    for c in judged {
        names.mods.insert(c.name.replace('-', "_"));
        shipped.extend(shipped_files(ctx, c, out));
    }
    for f in shipped.values() {
        names.visit_file(f);
    }
    for (path, f) in &shipped {
        let mut j = Judge {
            path,
            derives,
            types,
            names: &names,
            out,
        };
        j.visit_file(f);
    }
}

/// The files of `c`'s library that a build other than its tests compiles or may compile, parsed.
fn shipped_files(
    ctx: &WorkspaceCtx<'_>,
    c: &CrateInfo,
    out: &mut Vec<String>,
) -> BTreeMap<String, File> {
    let src = under(&c.dir, "src");
    let root = format!("{src}/lib.rs");
    let mut files = BTreeMap::new();
    for f in ctx.crate_files_all(c) {
        for t in f.tokens.iter().filter(|t| t.is_ident("unsafe")) {
            out.push(format!("{}:{}: `unsafe`", f.path, t.line));
        }
        let Some(rest) = f.path.strip_prefix(&format!("{src}/")) else {
            continue;
        };
        if rest == "main.rs" || rest.starts_with("bin/") {
            out.push(format!("{}: a binary: a data crate is a library", f.path));
        }
        match verus_syn::parse_file(&f.source) {
            Ok(p) => {
                files.insert(f.path.clone(), p);
            }
            Err(e) => out.push(format!(
                "{}:{}: cannot be parsed: {e}",
                f.path,
                e.span().start().line
            )),
        }
    }
    let Some(lib) = files.get(&root) else {
        out.push(format!("{root}: no library root that parses"));
        return files;
    };
    let forbids = |a: &Attribute| {
        let Meta::List(l) = &a.meta else { return false };
        l.path.is_ident("forbid")
            && l.tokens
                .clone()
                .into_iter()
                .any(|t| matches!(t, TokenTree::Ident(i) if i == "unsafe_code"))
    };
    if !lib.attrs.iter().any(forbids) {
        out.push(format!("{root}: no `#![forbid(unsafe_code)]`"));
    }
    let mut w = Walk {
        files: &files,
        shipped: BTreeSet::new(),
        tests: BTreeSet::new(),
        out,
    };
    w.file(&root, &src, false);
    let only_tests: Vec<String> = w.tests.difference(&w.shipped).cloned().collect();
    // A file no `mod` reaches stays: it is judged like the rest.
    for f in only_tests {
        files.remove(&f);
    }
    files
}

/// Which files the library compiles, and which only its tests do.
struct Walk<'a> {
    files: &'a BTreeMap<String, File>,
    shipped: BTreeSet<String>,
    tests: BTreeSet<String>,
    out: &'a mut Vec<String>,
}

impl Walk<'_> {
    fn file(&mut self, path: &str, dir: &str, test: bool) {
        let seen = if test {
            &mut self.tests
        } else {
            &mut self.shipped
        };
        if !seen.insert(path.to_string()) {
            return;
        }
        let files = self.files;
        if let Some(f) = files.get(path) {
            self.items(&f.items, path, dir, test);
        }
    }

    fn items(&mut self, items: &[Item], path: &str, dir: &str, test: bool) {
        for i in items {
            let Item::Mod(m) = i else { continue };
            let test = test || only_tests(&m.attrs);
            let name = bare(&m.ident.to_string());
            let sub = format!("{dir}/{name}");
            if let Some((_, items)) = &m.content {
                self.items(items, path, &sub, test);
                continue;
            }
            let found = [format!("{sub}.rs"), format!("{sub}/mod.rs")]
                .into_iter()
                .find(|p| self.files.contains_key(p));
            match found {
                Some(p) => self.file(&p, &sub, test),
                None if test => {}
                None => self.out.push(format!(
                    "{path}:{}: `mod {name}`: its file is not among the crate's",
                    m.span().start().line
                )),
            }
        }
    }
}

/// An identifier without `r#`.
fn bare(ident: &str) -> String {
    ident.trim_start_matches("r#").to_string()
}

/// Is one of `attrs` exactly `#[cfg(test)]`?
fn only_tests(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        matches!(&a.meta, Meta::List(l) if l.path.is_ident("cfg") && l.tokens.to_string() == "test")
    })
}

fn attrs(i: &Item) -> &[Attribute] {
    match i {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// What the judged crates declare; a crate's own name counts as a module.
#[derive(Default)]
struct Names {
    types: BTreeSet<String>,
    /// In an edition before 2021 a bare trait name is a type too: a trait object.
    traits: BTreeSet<String>,
    mods: BTreeSet<String>,
}

/// `path` without its first segment, when that is one of the standard library's crates.
fn in_std(path: &str) -> Option<&str> {
    let (first, rest) = path.split_once("::")?;
    OUTSIDE.contains(&first).then_some(rest)
}

impl<'ast> Visit<'ast> for Names {
    fn visit_item(&mut self, i: &'ast Item) {
        if only_tests(attrs(i)) {
            return;
        }
        match i {
            Item::Struct(s) => self.types.insert(bare(&s.ident.to_string())),
            Item::Enum(e) => self.types.insert(bare(&e.ident.to_string())),
            Item::Type(t) => self.types.insert(bare(&t.ident.to_string())),
            Item::Trait(t) => self.traits.insert(bare(&t.ident.to_string())),
            Item::Mod(m) => self.mods.insert(bare(&m.ident.to_string())),
            _ => false,
        };
        visit::visit_item(self, i);
    }
}

fn path_text(p: &Path) -> String {
    let segs: Vec<String> = p.segments.iter().map(|s| s.ident.to_string()).collect();
    segs.join("::")
}

/// Judges one shipped file.
struct Judge<'a> {
    path: &'a str,
    derives: &'a BTreeSet<String>,
    types: &'a BTreeSet<String>,
    names: &'a Names,
    out: &'a mut Vec<String>,
}

impl Judge<'_> {
    fn say(&mut self, at: &impl Spanned, what: &str) {
        let line = at.span().start().line;
        self.out.push(format!("{}:{line}: {what}", self.path));
    }

    /// The entry of `types` whose last segment is `name`.
    fn std_type(&self, name: &str) -> Option<&str> {
        let last = |t: &&String| t.rsplit("::").next() == Some(name);
        self.types.iter().find(last).map(String::as_str)
    }

    /// Is `path`, which starts in the standard library, one of `types`? `core` and `alloc` read as `std`.
    fn is_std_type(&self, path: &str) -> bool {
        in_std(path).is_some_and(|p| self.types.iter().any(|t| in_std(t) == Some(p)))
    }

    fn meta(&mut self, m: &Meta) {
        let name = path_text(m.path());
        if !ATTRIBUTES.contains(&name.as_str()) {
            return self.say(m, &format!("attribute `{name}` is not one the rule knows"));
        }
        let Meta::List(l) = m else { return };
        let nested = |l: &verus_syn::MetaList| {
            l.parse_args_with(
                verus_syn::punctuated::Punctuated::<Meta, verus_syn::Token![,]>::parse_terminated,
            )
        };
        match name.as_str() {
            "derive" => match nested(l) {
                Ok(ds) => {
                    for d in &ds {
                        let d = path_text(d.path());
                        if !self.derives.contains(&d) {
                            self.say(l, &format!("`derive({d})` is not in `derives`"));
                        }
                    }
                }
                Err(_) => self.say(l, "a `derive` the rule cannot read"),
            },
            "cfg_attr" => {
                // The condition is everything up to the first comma outside brackets.
                let mut rest = l.tokens.clone().into_iter();
                let comma = |t: &TokenTree| matches!(t, TokenTree::Punct(p) if p.as_char() == ',');
                let _ = rest.by_ref().find(comma);
                let rest: TokenStream = rest.collect();
                let read = verus_syn::punctuated::Punctuated::<Meta, verus_syn::Token![,]>::parse_terminated;
                match verus_syn::parse::Parser::parse2(read, rest) {
                    Ok(ms) => ms.iter().for_each(|m| self.meta(m)),
                    Err(_) => self.say(l, "a `cfg_attr` the rule cannot read"),
                }
            }
            _ => {}
        }
    }

    /// The tokens of a macro's arguments.
    fn arguments(&mut self, ts: TokenStream) {
        let ts: Vec<TokenTree> = ts.into_iter().collect();
        for (k, t) in ts.iter().enumerate() {
            match t {
                TokenTree::Group(g) => self.arguments(g.stream()),
                TokenTree::Ident(i) => {
                    let name = i.to_string();
                    if ITEM_WORDS.contains(&name.as_str()) {
                        self.say(i, &format!("`{name}` inside a macro's arguments"));
                    }
                    let called = matches!(ts.get(k + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                        && matches!(ts.get(k + 2), Some(TokenTree::Group(g)) if g.delimiter() != Delimiter::None);
                    if called
                        && !MACROS.contains(&name.as_str())
                        && !NOT_MACROS.contains(&name.as_str())
                    {
                        self.say(i, &format!("macro `{name}!` is not one the rule knows"));
                    }
                }
                _ => {}
            }
        }
    }

    fn no_type_parameter(&mut self, name: &str, g: &Generics) {
        for p in &g.params {
            if let GenericParam::Type(t) = p {
                self.say(
                    t,
                    &format!(
                        "`{name}` has type parameter `{}`: its user chooses what runs on drop",
                        t.ident
                    ),
                );
            }
        }
    }

    /// `t` is the type of `what`; `params` are the type parameters of an alias.
    fn data(&mut self, t: &Type, what: &str, params: &BTreeSet<String>) {
        match t {
            Type::Array(a) => self.data(&a.elem, what, params),
            Type::Slice(s) => self.data(&s.elem, what, params),
            Type::Group(g) => self.data(&g.elem, what, params),
            Type::Paren(p) => self.data(&p.elem, what, params),
            Type::Tuple(ts) => ts.elems.iter().for_each(|t| self.data(t, what, params)),
            Type::Reference(r) if r.mutability.is_none() => self.data(&r.elem, what, params),
            Type::BareFn(_) => {}
            Type::Path(p) if p.qself.is_none() => self.data_path(&p.path, what, params),
            _ => self.say(
                t,
                &format!("{what} is not data (`dyn`, `impl`, a raw pointer, `&mut` or a type the rule cannot read)"),
            ),
        }
    }

    fn data_path(&mut self, p: &Path, what: &str, params: &BTreeSet<String>) {
        let segs: Vec<String> = p
            .segments
            .iter()
            .map(|s| bare(&s.ident.to_string()))
            .collect();
        let Some((last, before)) = segs.split_last() else {
            return;
        };
        // A trait of that name: the path may mean its trait object.
        let object = self.names.traits.contains(last);
        let std = self.std_type(last).is_some() && !object;
        let own = self.names.types.contains(last) && !object;
        let known = match before.first() {
            None => {
                std || own
                    || !object && BUILT_IN.contains(&last.as_str())
                    || params.contains(last.as_str())
            }
            Some(f) if OUTSIDE.contains(&f.as_str()) => self.is_std_type(&segs.join("::")),
            Some(_) => {
                own && before.iter().all(|s| {
                    ["crate", "self", "super"].contains(&s.as_str()) || self.names.mods.contains(s)
                })
            }
        };
        if !known {
            self.say(
                p,
                &format!(
                    "{what} has type `{}`, which is neither in `types` nor declared by a data crate",
                    segs.join("::")
                ),
            );
        }
        for s in &p.segments {
            match &s.arguments {
                PathArguments::None => {}
                PathArguments::AngleBracketed(a) => {
                    for a in &a.args {
                        match a {
                            GenericArgument::Type(t) => self.data(t, what, params),
                            GenericArgument::Lifetime(_) | GenericArgument::Const(_) => {}
                            _ => self.say(a, &format!("{what}: an argument the rule cannot read")),
                        }
                    }
                }
                PathArguments::Parenthesized(_) => {
                    self.say(s, &format!("{what}: an argument the rule cannot read"));
                }
            }
        }
    }

    fn fields(&mut self, owner: &str, fields: &verus_syn::Fields) {
        for (k, f) in fields.iter().enumerate() {
            let name = f
                .ident
                .as_ref()
                .map_or_else(|| k.to_string(), ToString::to_string);
            self.data(&f.ty, &format!("field `{owner}.{name}`"), &BTreeSet::new());
        }
    }

    fn an_impl(&mut self, i: &ItemImpl) {
        if let Some((_, t, _)) = &i.trait_ {
            let t = path_text(t);
            return self.say(
                i,
                &format!("`impl {t}` by hand: a data crate only derives traits"),
            );
        }
        for m in &i.items {
            match m {
                ImplItem::Fn(f)
                    if DERIVED_METHODS.contains(&bare(&f.sig.ident.to_string()).as_str()) =>
                {
                    self.say(
                        &f.sig,
                        &format!(
                            "method `{}` would be called instead of the derived one",
                            f.sig.ident
                        ),
                    );
                }
                ImplItem::Macro(_) | ImplItem::Verbatim(_) => {
                    self.say(m, "a macro or an unknown form inside an `impl`");
                }
                _ => {}
            }
        }
    }

    fn uses(&mut self, u: &ItemUse) {
        let public = !matches!(u.vis, Visibility::Inherited);
        self.use_tree(&u.tree, "", public);
    }

    /// `before` is the path up to `t`, with its `::`.
    fn use_tree(&mut self, t: &UseTree, before: &str, public: bool) {
        let from_std = in_std(before).is_some();
        match t {
            UseTree::Path(p) => {
                let seg = bare(&p.ident.to_string());
                self.use_tree(&p.tree, &format!("{before}{seg}::"), public);
            }
            UseTree::Group(g) => {
                for t in &g.items {
                    self.use_tree(t, before, public);
                }
            }
            UseTree::Rename(r) if r.rename != "_" => self.say(
                r,
                &format!(
                    "`{} as {}`: a renaming import hides what a name means",
                    r.ident, r.rename
                ),
            ),
            UseTree::Glob(g) if from_std => {
                self.say(
                    g,
                    "a glob import from the standard library hides what a name means",
                );
            }
            UseTree::Rename(_) | UseTree::Glob(_) => {}
            UseTree::Name(n) => {
                let name = bare(&n.ident.to_string());
                let path = if name == "self" {
                    before.trim_end_matches("::").to_string()
                } else {
                    format!("{before}{name}")
                };
                if !OUTSIDE.contains(&path.split("::").next().unwrap_or_default()) {
                    return;
                }
                if public {
                    self.say(
                        n,
                        &format!("`pub use` of `{path}`, which no data crate declares"),
                    );
                }
                let name = path.rsplit("::").next().unwrap_or_default();
                let own = self.names.types.contains(name) || self.names.mods.contains(name);
                if (own || self.std_type(name).is_some()) && !self.is_std_type(&path) {
                    self.say(
                        n,
                        &format!(
                            "`{path}` has the name of another type or module a field may name"
                        ),
                    );
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for Judge<'_> {
    fn visit_item(&mut self, i: &'ast Item) {
        if only_tests(attrs(i)) {
            return;
        }
        match i {
            Item::Const(_) | Item::Fn(_) | Item::Mod(_) | Item::Static(_) => {}
            Item::Struct(s) => {
                let name = s.ident.to_string();
                self.no_type_parameter(&name, &s.generics);
                self.fields(&name, &s.fields);
            }
            Item::Enum(e) => {
                let name = e.ident.to_string();
                self.no_type_parameter(&name, &e.generics);
                for v in &e.variants {
                    self.fields(&format!("{name}::{}", v.ident), &v.fields);
                }
            }
            Item::Type(t) => {
                let params = t.generics.type_params();
                let params = params.map(|p| p.ident.to_string()).collect();
                self.data(&t.ty, &format!("alias `{}`", t.ident), &params);
            }
            Item::Trait(t) => {
                for m in &t.items {
                    if matches!(m, TraitItem::Macro(_) | TraitItem::Verbatim(_)) {
                        self.say(m, "a macro or an unknown form inside a `trait`");
                    }
                }
            }
            Item::Impl(i) => self.an_impl(i),
            Item::Use(u) => self.uses(u),
            Item::Macro(m) => {
                let name = path_text(&m.mac.path);
                return self.say(
                    m,
                    &format!("`{name}!` where an item stands: it can write an impl out of sight"),
                );
            }
            _ => {
                return self.say(
                    i,
                    "an item a data crate does not hold (`union`, `extern` or an unknown form)",
                );
            }
        }
        visit::visit_item(self, i);
    }

    fn visit_attribute(&mut self, a: &'ast Attribute) {
        self.meta(&a.meta);
        visit::visit_attribute(self, a);
    }

    fn visit_macro(&mut self, m: &'ast verus_syn::Macro) {
        let name = path_text(&m.path);
        let name = name
            .trim_start_matches("std::")
            .trim_start_matches("core::");
        if !MACROS.contains(&name) {
            self.say(m, &format!("macro `{name}!` is not one the rule knows"));
        }
        self.arguments(m.tokens.clone());
    }

    fn visit_expr(&mut self, e: &'ast verus_syn::Expr) {
        if matches!(e, verus_syn::Expr::Verbatim(_)) {
            self.say(e, "an expression the rule cannot read");
        }
        visit::visit_expr(self, e);
    }

    fn visit_pat(&mut self, p: &'ast verus_syn::Pat) {
        if matches!(p, verus_syn::Pat::Verbatim(_)) {
            self.say(p, "a pattern the rule cannot read");
        }
        visit::visit_pat(self, p);
    }

    fn visit_type(&mut self, t: &'ast Type) {
        if matches!(t, Type::Verbatim(_)) {
            self.say(t, "a type the rule cannot read");
        }
        visit::visit_type(self, t);
    }
}
