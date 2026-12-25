//! `closed_construction`: a value of a listed type is made or changed only outside the files this instance judges.
//!
//! For plain data that a generator writes, or one module checks: any file may take such a value, hand it on, read
//! it and name its type; it may not build one or change one it got. The instance's `include` says where that holds.
//! The types are declared anywhere in the workspace, usually in another crate, with `pub` fields.
//!
//! Names are resolved over the whole workspace: a `use .. as` rename and a `type` alias of a listed type, transitively,
//! a private one in its own crate and an exported one everywhere. A finding, in an included file:
//!
//! * **a construction** of a listed type `T`: `T { .. }`, `T(..)`, `Self { .. }` in a function of an `impl` of `T`, and
//!   for an enum a variant used as a value (`T::V { .. }`, `T::V(..)`, `T::V`);
//! * **an import of an enum's variants** (`use a::T::V`, `use a::T::*`), which would hide their constructions;
//! * **an associated function** of a listed type, `T::default()`, `<T>::new(..)`, unless it is one of the read-only names;
//! * **a call told to make one**: a turbofish whose type is `T` (`from_str::<T>(..)`, `x.parse::<T>()`), and `Default::default()` in a
//!   function that returns `T` or as the value of a `let x: T`;
//! * **a field write**: an assignment to a place through a field of a listed struct, a `&mut` borrow of one, or a method
//!   call on one (`x.events.clear()`, `x.events.iter_mut()`) unless the method is read-only. The rule sees no types, so any
//!   value's field of that name counts, but for one directly on `self` in an `impl` of another type, or on a parameter or
//!   a local whose written type is another; that type has a field of the name itself, or it leads to a listed one. What is
//!   reached from a parameter or a local that is written as `&T` is only read. A crate that reaches no crate of the listed types through its manifest cannot hold such a
//!   value: its own fields of the same names are its own. `fields` names the fields to watch in place of all of them;
//! * **a pattern that binds into one**: a struct or variant pattern naming `T` matched against a `&mut` borrow, a `&mut`
//!   parameter or a name out of one (`for e in v.iter_mut()`), or with a `ref mut` binding;
//! * **a macro the rule cannot read** (a `macro_rules!` body, a macro with its own syntax) that names a listed type, and
//!   a `macro_rules!` body, in any crate, that reaches a watched field, or one its caller names (`$c.$f`).
//!
//! Not a finding: the type's name in a `use`, a signature, a field, an alias, or a pattern that only reads; code that is not
//! compiled (a `spec` or `proof` function, a clause, a `proof { }` block), whose values no program holds.
//!
//! Not seen: a value made by a function of a file this instance does not judge, or by a macro defined in one when the
//! call names only fields; one made for a type that is inferred, or taken by `mem::take` or `unwrap_or_default` (no name
//! is written: hold that the types have no `Default` and no parse); a positional field; a write through a `&mut` that a
//! function returned; a value inside another type's own field of a watched name; what an attribute macro
//! writes, which is the point where the values come from one; an alias whose type is chosen by a parameter (`type G = Id<T>`).
//!
//! Parameters: `types` (required), `fields`, `read_methods` (added to the built-in read-only list), `reason`, `help`, and
//! `also`: a list of places, each with its `include` globs and `types`, where these are listed too, all their fields watched.
//!
//! ```toml
//! [ast.rules.plan-literal]
//! kind = "closed_construction"
//! include = ["std/kernels/**"]
//! types = ["PlanWire", "ArgWire"]
//! reason = "is a plan written by hand: the macro writes it"
//! ```

use crate::diag::Diagnostic;
use crate::manifest::{Source, dependencies, read, under};
use crate::modules::{normal, parent};
use crate::names::{NameKind, NameParam};
use crate::parse::{
    FieldUse, FieldUseInfo, FnInfo, LocalInfo, ParsedFile, PatternBindInfo, Scrutinee, TypeKind,
    TypeTree,
};
use crate::registry::{AstRule, Scope, params};
use crate::rules::type_invariant_construction::{builtin_read_methods, enclosing, is_mut_ref};
use crate::workspace::{CrateInfo, WorkspaceCtx, globset};
use anyhow::{Result, bail};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "closed_construction";
/// One-line summary.
pub const SUMMARY: &str = "a value of a listed type is built and changed only outside the judged files; naming it is free";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("types", NameKind::Type),
    NameParam::new("also[].types", NameKind::Type),
    NameParam::new("fields", NameKind::Field),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    types: Vec<String>,
    #[serde(default)]
    fields: Vec<String>,
    #[serde(default)]
    read_methods: Vec<String>,
    reason: Option<String>,
    help: Option<String>,
    #[serde(default)]
    also: Vec<Also>,
}

/// More listed types in some of the judged files.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Also {
    include: Vec<String>,
    types: Vec<String>,
}

/// The parameters, and the files of each entry of `also`.
struct Rule(Params, Vec<GlobSet>);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or no type.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let mut p: Params = params(ID, t)?;
    if p.types.is_empty() {
        bail!("rule `{ID}`: `types` names no type");
    }
    if (p.also.iter()).any(|a| a.types.is_empty() || a.include.is_empty()) {
        bail!("rule `{ID}`: an entry of `also` names no type or no file");
    }
    p.read_methods.extend(builtin_read_methods());
    let places = (p.also.iter().map(|a| globset(&a.include))).collect::<Result<Vec<_>>>()?;
    Ok(Box::new(Rule(p, places)))
}

/// A name and the names it stands for: `use a::T as U`, `type U = T`.
type Aliases<'a> = BTreeMap<&'a str, BTreeSet<&'a str>>;

/// What the rule knows of the workspace.
struct Index<'a> {
    /// The aliases that other crates see.
    exported: Aliases<'a>,
    /// Per crate, the ones that only it sees.
    private: BTreeMap<Option<usize>, Aliases<'a>>,
    /// The fields of each listed type.
    fields: BTreeMap<&'a str, BTreeSet<&'a str>>,
    /// Every struct and enum of the workspace, with its fields.
    defined: BTreeMap<&'a str, BTreeSet<&'a str>>,
    /// The directories of the crates that can hold a value of a listed type.
    holders: BTreeSet<&'a str>,
}

/// `name` as it is without `r#`, which any name may be written with.
fn plain(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

/// Starts with an uppercase letter: how a type or a variant is spelled.
fn capital(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_uppercase())
}

/// The type a written type names, through references: `T` of `&mut a::T`.
fn base_name(t: &TypeTree) -> Option<&str> {
    match t.ident.as_deref() {
        Some(i) => Some(i),
        None if t.children.len() == 1 => base_name(&t.children[0]),
        None => None,
    }
}

/// One finding: where, which type, and what is done to it.
type Site<'a> = (u32, u32, &'a str, String);

/// The file at hand.
struct FileCtx<'a, 'i> {
    idx: &'i Index<'a>,
    /// The types listed for this file.
    types: BTreeSet<&'a str>,
    /// The fields whose writes count in it.
    fields: BTreeSet<&'a str>,
    f: &'a ParsedFile,
    read_methods: &'i [String],
}

impl<'a> FileCtx<'a, '_> {
    fn func(&self, at: (u32, u32)) -> Option<&'a FnInfo> {
        enclosing(self.f, at)
    }

    /// The listed type that `name` stands for in this file: itself, or what its aliases reach.
    fn listed(&self, name: &str) -> Option<&'a str> {
        let own = self.idx.private.get(&self.f.crate_index);
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut todo = vec![name];
        while let Some(n) = todo.pop() {
            let n = plain(n);
            if let Some(t) = self.types.get(n) {
                return Some(t);
            }
            if seen.insert(n) {
                let names = [Some(&self.idx.exported), own];
                let of = names.into_iter().flatten().filter_map(|a| a.get(n));
                todo.extend(of.flatten().copied());
            }
        }
        None
    }

    /// [`Self::listed`], with `Self` read as the type whose `impl` holds `func`.
    fn of(&self, name: &str, func: Option<&FnInfo>) -> Option<&'a str> {
        if name == "Self" {
            func.and_then(|g| g.impl_self.as_deref())
                .and_then(|s| self.listed(s))
        } else {
            self.listed(name)
        }
    }

    /// Constructions, and associated functions of a listed type.
    fn made(&self, out: &mut Vec<Site<'a>>) {
        let values = (self.f.expr_paths.iter()).filter(|p| !p.in_pattern && !p.ghost);
        let paths = (self.f.constructions.iter().filter(|c| !c.ghost))
            .map(|c| (c.path.as_str(), c.line, c.col))
            .chain(values.map(|p| (p.path.as_str(), p.line, p.col)));
        for (path, line, col) in paths {
            let func = self.func((line, col));
            let mut segs = path.rsplit("::");
            let last = segs.next().unwrap_or(path);
            if let Some(t) = self.of(last, func) {
                out.push((line, col, t, "is built".into()));
                continue;
            }
            let Some(t) = segs.next().and_then(|s| self.of(s, func)) else {
                continue;
            };
            if capital(plain(last)) {
                out.push((line, col, t, format!("is built (`{last}`)")));
            } else if !self.read_methods.iter().any(|m| m == last) {
                out.push((line, col, t, format!("is made by its function `{last}`")));
            }
        }
    }

    /// Calls told by a written type to make a value of a listed one.
    fn told(&self, out: &mut Vec<Site<'a>>) {
        let calls = (self.f.expr_paths.iter()).chain(&self.f.turbofish_methods);
        for p in calls.filter(|p| !p.in_pattern && !p.ghost) {
            let named = |t: &TypeTree| self.listed(t.ident.as_deref()?);
            // The type before `::` stands among the written types too, `<T>::clone`: `made` judges that one.
            let owner = p.path.rsplit("::").nth(1).and_then(|s| self.listed(s));
            if let Some(t) = p
                .generic_args
                .iter()
                .find_map(named)
                .filter(|t| owner != Some(*t))
            {
                let call = p.path.rsplit("::").next().unwrap_or(&p.path);
                out.push((
                    p.line,
                    p.col,
                    t,
                    format!("is made by `{call}`, whose turbofish names it"),
                ));
            }
            if p.path != "Default::default" && p.path != "default" {
                continue;
            }
            let at = (p.line, p.col);
            let before = |l: &&crate::parse::LetTypeInfo| (l.line, l.col) < at;
            let bound = (self.f.let_types.iter().filter(before))
                .max_by_key(|l| (l.line, l.col))
                .filter(|l| {
                    !self
                        .f
                        .expr_paths
                        .iter()
                        .any(|q| (l.line, l.col) < (q.line, q.col) && (q.line, q.col) < at)
                })
                .and_then(|l| named(&l.tree));
            let returned = || self.func(at)?.output_tree.as_ref().and_then(named);
            if let Some(t) = bound.or_else(returned) {
                out.push((p.line, p.col, t, "is made by `Default::default()`".into()));
            }
        }
    }

    /// Whether a place changes no listed value by the types written here: it starts at a shared reference, or it is one
    /// field of another type that has a field of that name. Asked of the parameter `base` and of each name of a body that
    /// hides it.
    fn elsewhere(&self, u: &FieldUseInfo, func: Option<&FnInfo>) -> bool {
        let Some(g) = func else {
            return false;
        };
        let own = |t: &str| {
            let fields = self.idx.defined.get(t);
            fields.is_some_and(|f| u.fields.len() == 1 && f.contains(plain(&u.fields[0])))
                && self.listed(t).is_none()
        };
        if u.on_self {
            return g.impl_self.as_deref().is_some_and(own);
        }
        let Some(base) = u.base.as_deref() else {
            return false;
        };
        // A box or an alias of a listed type leads to it, and what a type parameter is, is not known.
        let safe = |t: &TypeTree| {
            let named = |t: &TypeTree| t.ident.as_deref().is_some_and(|i| self.listed(i).is_some());
            let shared = t.text.starts_with('&') && !is_mut_ref(&t.text);
            let param = |b: &str| g.type_params.iter().any(|p| p == b);
            shared || base_name(t).is_some_and(|b| own(b) && !param(b)) && !t.any_below(&named)
        };
        let param = (g.params.iter())
            .find(|p| p.name.as_deref() == Some(base))
            .map(|p| safe(&p.tree));
        let locals =
            (self.locals(g, base, (u.line, u.col))).map(|l| l.ty.as_ref().is_some_and(safe));
        let mut all = param.into_iter().chain(locals).peekable();
        all.peek().is_some() && all.all(|safe| safe)
    }

    /// The bindings of `name` in the body of `g` before `at`.
    fn locals<'s>(
        &'s self,
        g: &'s FnInfo,
        name: &'s str,
        at: (u32, u32),
    ) -> impl Iterator<Item = &'a LocalInfo> + 's {
        let from = g.body_span.map_or((u32::MAX, 0), |(from, _)| from);
        (self.f.locals.iter())
            .filter(move |l| l.name == name && from < (l.line, l.col) && (l.line, l.col) < at)
    }

    /// Writes into a watched field.
    fn changed(&self, out: &mut Vec<Site<'a>>) {
        for u in self.f.field_uses.iter().filter(|u| !u.ghost) {
            let how = match &u.how {
                FieldUse::Method(m) if self.read_methods.contains(m) => continue,
                FieldUse::Method(m) => format!("may be changed by `.{m}()` on"),
                FieldUse::Assign => "is changed: an assignment to".into(),
                FieldUse::MutRef => "is changed: a `&mut` borrow of".into(),
            };
            if self.elsewhere(u, self.func((u.line, u.col))) {
                continue;
            }
            if let Some(field) = u.fields.iter().find_map(|x| self.fields.get(plain(x))) {
                out.push((u.line, u.col, "", format!("{how} its field `{field}`")));
            }
        }
    }

    /// Patterns that bind into a value of a listed type.
    fn bound(&self, out: &mut Vec<Site<'a>>) {
        for b in &self.f.pattern_binds {
            let func = self.func((b.line, b.col));
            if !(b.ref_mut || self.writable(b, func)) {
                continue;
            }
            let of = |p: &String| p.rsplit("::").take(2).find_map(|s| self.of(s, func));
            if let Some(t) = b.paths.iter().find_map(of) {
                out.push((
                    b.line,
                    b.col,
                    t,
                    "is taken apart from a place that can change".into(),
                ));
            }
        }
    }

    /// Can the pattern bind into a live value: a `&mut` borrow, a `&mut` parameter, or a name out of one?
    fn writable(&self, b: &PatternBindInfo, func: Option<&FnInfo>) -> bool {
        match &b.scrutinee {
            Scrutinee::MutRef => true,
            Scrutinee::Deref(x) | Scrutinee::Path(x) => func.is_some_and(|g| {
                (g.params.iter()).any(|p| p.name.as_deref() == Some(x) && is_mut_ref(&p.ty))
                    || self.locals(g, x, (b.line, b.col)).any(|l| l.by_mut)
            }),
            Scrutinee::SelfValue | Scrutinee::Field { .. } | Scrutinee::Other => false,
        }
    }

    /// Imports that hide a variant, and macros that name what the rule cannot follow.
    fn hidden(&self, out: &mut Vec<Site<'a>>) {
        for u in &self.f.use_paths {
            let mut segs = u.path.rsplit("::");
            let last = segs.next().unwrap_or_default();
            if (last == "*" || capital(plain(last)))
                && let Some(t) = segs.next().and_then(|s| self.listed(s))
            {
                out.push((
                    u.line,
                    u.col,
                    t,
                    format!("has `{last}` imported, which hides its constructions"),
                ));
            }
        }
        for m in &self.f.unparsed_macros {
            let func = self.func((m.line, m.col));
            let named = m.idents.iter().find_map(|i| self.of(i, func));
            let field = || {
                m.fields.iter().find_map(|d| match d.as_str() {
                    "$" => Some("$"),
                    d => self.fields.get(plain(d)).copied(),
                })
            };
            if let Some(t) = named {
                out.push((
                    m.line,
                    m.col,
                    t,
                    format!(
                        "is named in `{}!`, whose text this rule cannot read",
                        m.name
                    ),
                ));
            } else if m.name == "macro_rules"
                && let Some(field) = field()
            {
                out.push((
                    m.line,
                    m.col,
                    "",
                    format!("has its field `{field}` reached in a `macro_rules!` body"),
                ));
            }
        }
    }
}

/// Does the crate compile text the manifest does not tell of: an `include!`, or a module outside its directory?
fn borrows(ctx: &WorkspaceCtx<'_>, c: &CrateInfo) -> bool {
    let own = under(&c.dir, "");
    ctx.crate_files_all(c).any(|f| {
        let code = |line: u32| !f.is_test_line(line);
        let include = (f.tokens.windows(2))
            .any(|t| t[0].is_ident("include") && t[1].is_punct("!") && code(t[0].line));
        let away = |p: &String| !normal(&under(parent(&f.path), p)).starts_with(&own);
        include
            || (f.mods.iter().filter(|m| code(m.line)))
                .any(|m| m.path_unclear || m.path_attr.iter().chain(&m.cfg_paths).any(away))
    })
}

/// The crates that can hold a value of a type that one of `homes` declares: those, and each that reaches one through
/// its manifest, for its tests too. A crate whose manifest does not say is one of them, and so is every crate when
/// `homes` is empty.
fn holders<'a>(ctx: &WorkspaceCtx<'a>, homes: &BTreeSet<&str>) -> BTreeSet<&'a str> {
    let root = read(ctx, "Cargo.toml");
    let mut held: BTreeSet<&str> = BTreeSet::new();
    let mut uses: Vec<(&str, BTreeSet<String>)> = Vec::new();
    for c in ctx.crates() {
        let mut known = !homes.is_empty() && !homes.contains(c.dir.as_str()) && !borrows(ctx, c);
        let mut paths = BTreeSet::new();
        if let (Ok(root), Ok(doc)) = (&root, read(ctx, &under(&c.dir, "Cargo.toml"))) {
            for d in dependencies(c, &doc, root) {
                match d.source {
                    Source::Path(p) => _ = paths.insert(p),
                    Source::Unknown => known = false,
                    Source::Outside => {}
                }
            }
        } else {
            known = false;
        }
        if !known {
            held.insert(&c.dir);
        }
        uses.push((c.dir.as_str(), paths));
    }
    loop {
        let reach = |(c, paths): &&(&'a str, BTreeSet<String>)| {
            !held.contains(c) && paths.iter().any(|p| held.contains(p.as_str()))
        };
        let more: Vec<&str> = uses.iter().filter(reach).map(|(c, _)| *c).collect();
        if more.is_empty() {
            return held;
        }
        held.extend(more);
    }
}

impl Rule {
    fn index<'a>(&'a self, ctx: &WorkspaceCtx<'a>) -> Index<'a> {
        let more = self.0.also.iter().flat_map(|a| &a.types);
        let types: BTreeSet<&str> = self
            .0
            .types
            .iter()
            .chain(more)
            .map(String::as_str)
            .collect();
        let mut exported = Aliases::new();
        let mut private: BTreeMap<Option<usize>, Aliases<'a>> = BTreeMap::new();
        let mut fields: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        let mut defined: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        let mut homes: BTreeSet<&str> = BTreeSet::new();
        for f in &ctx.ws.files {
            let renames = (f.use_renames.iter())
                .map(|r| (r.exported, r.rename.as_str(), Some(r.name.as_str())));
            let aliases = (f.type_aliases.iter()).map(|a| {
                (
                    a.exported,
                    a.name.as_str(),
                    a.head.last().map(String::as_str),
                )
            });
            for (out, name, target) in renames.chain(aliases) {
                let seen = if out {
                    &mut exported
                } else {
                    private.entry(f.crate_index).or_default()
                };
                seen.entry(plain(name)).or_default().extend(target);
            }
            for t in f.types.iter().filter(|t| t.kind != TypeKind::Alias) {
                let names = t.fields.iter().filter_map(|x| x.name.as_deref());
                defined.entry(&t.name).or_default().extend(names);
            }
            for t in (f.types.iter()).filter(|t| types.contains(t.name.as_str())) {
                homes.extend(ctx.crate_of(f).map(|c| c.dir.as_str()));
                if t.kind == TypeKind::Struct {
                    let names = t.fields.iter().filter_map(|x| x.name.as_deref());
                    fields.entry(&t.name).or_default().extend(names);
                }
            }
        }
        Index {
            exported,
            private,
            fields,
            defined,
            holders: holders(ctx, &homes),
        }
    }

    /// The types listed for the file at `path`, and the fields whose writes count in it.
    fn listed_at<'a>(
        &'a self,
        idx: &Index<'a>,
        path: &str,
    ) -> (BTreeSet<&'a str>, BTreeSet<&'a str>) {
        let here = self.0.also.iter().zip(&self.1);
        let here = here.filter(|(_, place)| place.is_match(path));
        let more: Vec<&str> = (here.flat_map(|(a, _)| &a.types))
            .map(String::as_str)
            .collect();
        let of = |types: &[&str]| -> BTreeSet<&'a str> {
            let known = types.iter().filter_map(|t| idx.fields.get(*t));
            known.flatten().copied().collect()
        };
        let types: Vec<&str> = self.0.types.iter().map(String::as_str).collect();
        let mut fields = if self.0.fields.is_empty() {
            of(&types)
        } else {
            self.0.fields.iter().map(String::as_str).collect()
        };
        fields.extend(of(&more));
        (types.into_iter().chain(more).collect(), fields)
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
        let idx = self.index(ctx);
        let reason = self
            .0
            .reason
            .as_deref()
            .unwrap_or("only other files make or change it");
        let help = self
            .0
            .help
            .as_deref()
            .unwrap_or("take the value from the code that makes it");
        for f in ctx.files() {
            let (types, fields) = self.listed_at(&idx, &f.path);
            let cx = FileCtx {
                idx: &idx,
                types,
                fields,
                f,
                read_methods: &self.0.read_methods,
            };
            let mut sites = Vec::new();
            cx.made(&mut sites);
            cx.told(&mut sites);
            if ctx
                .crate_of(f)
                .is_none_or(|c| idx.holders.contains(c.dir.as_str()))
            {
                cx.changed(&mut sites);
            }
            cx.bound(&mut sites);
            cx.hidden(&mut sites);
            // One finding a place: a construction stands in two of the parser's lists.
            sites.sort();
            sites.dedup_by_key(|s| (s.0, s.1));
            for (line, col, ty, what) in sites {
                let ty = if ty.is_empty() {
                    "a value of a listed type".into()
                } else {
                    format!("`{ty}`")
                };
                out.push(
                    Diagnostic::at(&f.path, line, col, format!("{ty} {what}: {reason}")).help(help),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "include = [\"user/**\"]\ntypes = [\"Plan\", \"Step\", \"Arg\"]";
    const WIRE: &str = "#[derive(Default)] pub struct Plan { pub steps: Vec<Step>, pub items: u64 }\n\
                        #[derive(Default)] pub struct Step { pub args: Vec<Arg>, pub rank: u64 }\n\
                        pub enum Arg { Null, Word(u64), At { byte: u64 } }\n\
                        pub struct Need { pub rank: u64 }\n\
                        pub fn made() -> Plan { Plan { steps: vec![], items: 1 } }\n";

    /// The findings in `user/src/lib.rs`, whose text is `src`, beside the crate that declares the types.
    fn found(cfg: &str, src: &str) -> Vec<(u32, String)> {
        let files = [("wire/src/lib.rs", WIRE), ("user/src/lib.rs", src)];
        let d = check_snippet("closed_construction", cfg, &files).unwrap();
        assert!(
            d.iter()
                .all(|d| d.file.as_deref() == Some("user/src/lib.rs")),
            "{d:#?}"
        );
        d.iter().map(|d| (d.line, d.message.clone())).collect()
    }

    fn refused(src: &str, words: &str) {
        let got = found(CFG, src);
        assert_eq!(got.len(), 1, "{src}\n{got:#?}");
        assert!(got[0].1.contains(words), "{src}\nwanted {words}\n{got:#?}");
    }

    #[test]
    fn a_construction_is_refused_in_every_spelling() {
        for (src, words) in [
            (
                "fn f() { let c = Plan { steps: s, items: i }; }",
                "`Plan` is built",
            ),
            (
                "fn f() { g(wire::Plan { steps: s, ..p }) }",
                "`Plan` is built",
            ),
            (
                "use wire::Plan as P;\nfn f() { let c = P { steps: s, items: i }; }",
                "`Plan` is built",
            ),
            (
                "type W = wire::Plan;\ntype V = W;\nfn f() { let c = V { steps: s, items: i }; }",
                "`Plan` is built",
            ),
            (
                "fn f() -> Plan { Plan { steps: s, items: 0 } }",
                "`Plan` is built",
            ),
            (
                "trait T { fn g() -> Self; }\nimpl T for Plan { fn g() -> Self { Self { steps: s, items: 0 } } }",
                "`Plan` is built",
            ),
            ("fn f() { g(Arg::Word(1)) }", "`Arg` is built (`Word`)"),
            ("fn f() { g(Arg::Null) }", "`Arg` is built (`Null`)"),
            (
                "fn f() { g(wire::r#Plan { steps: s, items: i }) }",
                "`Plan` is built",
            ),
            (
                "use wire::r#Plan as r#P;\nfn f() { g(P { steps: s, items: i }) }",
                "`Plan` is built",
            ),
            ("fn f() { g(Arg::r#Null) }", "`Arg` is built (`r#Null`)"),
            (
                "fn f() { g(wire::Arg::At { byte: 1 }) }",
                "`Arg` is built (`At`)",
            ),
            (
                "fn f() { let v = vec![Arg::Null; 3]; }",
                "`Arg` is built (`Null`)",
            ),
            (
                "use wire::Arg::Word;\nfn f() { g(Word(1)) }",
                "has `Word` imported",
            ),
            (
                "use wire::Arg::*;\nfn f() { g(Word(1)) }",
                "has `*` imported",
            ),
        ] {
            refused(src, words);
        }
    }

    #[test]
    fn a_rename_exported_by_another_file_is_followed() {
        let files = [
            ("wire/src/lib.rs", WIRE),
            (
                "other/src/lib.rs",
                "pub use wire::Plan as Shape;\npub type Whole = Shape;",
            ),
            (
                "user/src/lib.rs",
                "fn f() { let c = Whole { steps: s, items: i }; }",
            ),
        ];
        let d = check_snippet("closed_construction", CFG, &files).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("`Plan` is built"), "{d:#?}");
    }

    #[test]
    fn a_call_that_makes_one_is_refused() {
        for (src, words) in [
            (
                "fn f() { let c = Plan::default(); }",
                "made by its function `default`",
            ),
            (
                "fn f() { let c = <Plan>::default(); }",
                "made by its function `default`",
            ),
            (
                "fn f() { let c: Plan = Default::default(); }",
                "made by `Default::default()`",
            ),
            (
                "fn f() -> Step { Default::default() }",
                "made by `Default::default()`",
            ),
            (
                "fn f(s: &str) { let c = json::from_str::<wire::Plan>(s); }",
                "made by `from_str`",
            ),
            (
                "fn f(s: &str) { let c = s.parse::<wire::Plan>(); }",
                "made by `parse`",
            ),
        ] {
            refused(src, words);
        }
        // A default of another type beside one that is only named, and a list whose elements are listed.
        let other = "fn f(p: &Plan) { let n: Need = Default::default(); let v: Vec<u8> = Default::default(); }\n\
                     fn g(p: &Plan) -> Vec<&Step> { p.steps.iter().collect::<Vec<&Step>>() }\n\
                     fn h(p: &Plan) -> Plan { Plan::clone(p) }\n\
                     fn i(p: &Plan) -> Plan { <Plan>::clone(p) }";
        assert_eq!(found(CFG, other), []);
    }

    #[test]
    fn a_change_is_refused_whatever_the_value_is_called() {
        for (src, words) in [
            (
                "fn f(mut c: Plan) { c.steps = vec![]; }",
                "an assignment to its field `steps`",
            ),
            (
                "fn f() { let mut c = wire::made(); c.steps.clear(); }",
                "`.clear()` on its field `steps`",
            ),
            (
                "fn f() { let mut c = wire::made(); c.steps[0].rank += 1; }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(c: &mut Plan) { for s in c.steps.iter_mut() { g(s) } }",
                "`.iter_mut()` on its field `steps`",
            ),
            (
                "fn f(c: &mut Plan) { g(&mut c.steps) }",
                "a `&mut` borrow of its field `steps`",
            ),
            (
                "struct H { p: Plan }\nimpl H { fn f(&mut self) { self.p.steps.clear() } }",
                "on its field `steps`",
            ),
            (
                "fn f(c: &mut Plan) { let n; (n, c.steps) = g(); }",
                "an assignment to its field `steps`",
            ),
            (
                "fn f() { let mut c = wire::made(); [_, (c.steps[0].rank)] = [0, 1]; }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(c: &mut Plan) { let Plan { steps, .. } = c; steps.clear(); }",
                "is taken apart",
            ),
            (
                "fn f(mut a: Arg) { if let Arg::Word(ref mut n) = a { *n = 1 } }",
                "is taken apart",
            ),
            (
                "fn f(mut q: Plan) { let p = &mut q; let Plan { items, .. } = p; *items = 1; }",
                "is taken apart",
            ),
            (
                "fn f(v: &mut Vec<Arg>) { for a in v.iter_mut() { if let Arg::Word(n) = a { *n = 1 } } }",
                "is taken apart",
            ),
            (
                "fn f(v: &mut Vec<Arg>) { if let Some(Arg::Word(n)) = v.first_mut() { *n = 1 } }",
                "is taken apart",
            ),
            (
                "fn f(v: &mut Vec<Arg>) { v.iter_mut().for_each(|a| if let Arg::Word(n) = a { *n = 1 }) }",
                "is taken apart",
            ),
            (
                "fn f(v: &mut Vec<Step>) { for Step { args, .. } in v.iter_mut() { args.clear() } }",
                "is taken apart",
            ),
            (
                "fn f(Step { args, .. }: &mut Step) { args.clear() }",
                "is taken apart",
            ),
            (
                "fn f() { let g = |Step { args, .. }: &mut Step| args.clear(); }",
                "is taken apart",
            ),
            (
                "fn f() { let mut c = wire::made(); c.r#steps.clear(); }",
                "on its field `steps`",
            ),
        ] {
            refused(src, words);
        }
    }

    #[test]
    fn a_name_that_hides_another_types_is_judged_by_its_own() {
        for (src, words) in [
            (
                "fn f(x: &Step, q: &mut Step) { let mut g = |x: &mut Step| x.rank = 1; g(q); }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(x: &Step, q: &mut Step) { apply(|x| x.rank = 1, q); }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(x: &mut Need, q: &mut Step) { apply(|x| x.rank = 1, q); }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(x: &Step, q: &mut Step) { let v = vec![apply(|x| x.rank = 1, q)]; }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(x: &Step, q: &mut Step) { let v = vec![{ let x = q; x.rank = 1; }]; }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(n: &Step, q: &mut Step) { let n = q; n.rank = 1; }",
                "an assignment to its field `rank`",
            ),
            (
                "fn f(c: &mut Plan) { c.steps.words(); }",
                "may be changed by `.words()` on its field `steps`",
            ),
            (
                "fn f(n: &mut Need, q: &mut Step) { let n = q; n.rank = 1; }",
                "an assignment to its field `rank`",
            ),
        ] {
            refused(src, words);
        }
    }

    #[test]
    fn a_field_of_the_same_name_on_another_type_is_no_change() {
        let src = "struct Mine { rank: u64 }\n\
                   impl Mine { fn f(&mut self) { self.rank = 1; } }\n\
                   fn g(n: &mut Need) { n.rank = 1; }\n\
                   fn h(n: &mut wire::Need) { n.rank += 1; }\n\
                   fn j(v: &mut Vec<Need>) { v.iter_mut().for_each(|n: &mut Need| n.rank = 1); }\n\
                   fn i() { let mut n = Need { rank: 1 }; n.rank = 2; let m: &mut Need = &mut n; m.rank = 3; }\n";
        assert_eq!(found(CFG, src), []);
        // Written at the `let`, a type silences the name of a field.
        let told = "fn mk() -> Need { x() }\nfn f() { let mut n: Need = mk(); n.rank = 1; }";
        assert_eq!(found(CFG, told), []);
        // A type parameter may be a listed type, and a local's type is not written.
        assert_eq!(
            found(CFG, "fn f<T: Ranked>(n: &mut T) { n.rank = 1; }").len(),
            1
        );
        assert_eq!(
            found(CFG, "fn f() { let mut n = get(); n.rank = 1; }").len(),
            1
        );
        // A list, a box or an alias leads to what it holds.
        for ty in ["Vec<Step>", "Box<wire::Step>", "[Step]", "Rows"] {
            let src =
                format!("pub type Rows = Vec<Step>;\nfn f(n: &mut {ty}) {{ n[0].rank = 1; }}");
            assert_eq!(found(CFG, &src).len(), 1, "{ty}");
        }
        // A type of the workspace without the field reaches it in what it holds, through `DerefMut`.
        let held = "struct Held { inner: Plan }\n\
                    fn f(w: &mut Held) { w.steps.clear(); }\n\
                    impl Held { fn g(&mut self) { self.steps.clear(); } }\n\
                    fn h() { let mut w: Held = get(); w.steps.clear(); }";
        let lines: Vec<u32> = found(CFG, held).iter().map(|(line, _)| *line).collect();
        assert_eq!(lines, [2, 3, 4]);
        // `fields` watches the named ones alone.
        let one = format!("{CFG}\nfields = [\"steps\"]");
        assert_eq!(found(&one, "fn f() { let mut n = get(); n.rank = 1; }"), []);
        assert_eq!(
            found(&one, "fn f() { let mut n = get(); n.steps.push(1); }").len(),
            1
        );
    }

    #[test]
    fn a_private_alias_is_its_crates_own_and_a_type_that_only_holds_one_is_none() {
        let other = |alias: &str, src: &str| {
            let alias = format!("{alias}\n");
            let files = [
                ("wire/src/lib.rs", WIRE),
                ("other/src/lib.rs", alias.as_str()),
                ("user/src/lib.rs", src),
            ];
            let d = check_snippet("closed_construction", CFG, &files).unwrap();
            d.iter().map(|d| d.line).collect::<Vec<u32>>()
        };
        let user = "fn f() { g(Fault { x: 1 }) }";
        assert_eq!(other("type Fault = wire::Plan;", user), [0; 0]);
        assert_eq!(other("use wire::Plan as Fault;", user), [0; 0]);
        assert_eq!(other("pub type Fault = wire::Plan;", user), [1]);
        assert_eq!(other("pub(crate) use wire::Plan as Fault;", user), [1]);
        // A pair, a function and a list that name one are other types.
        for held in [
            "(fn(&mut wire::Plan), u8)",
            "fn(wire::Plan) -> u8",
            "Vec<wire::Plan>",
        ] {
            assert_eq!(other(&format!("pub type Fault = {held};"), user), [0; 0]);
        }
        // Another file of the same crate sees a private one, through `super::*` or a path.
        let files = [
            ("wire/src/lib.rs", WIRE),
            ("user/src/lib.rs", "mod low;\nuse wire::Plan as Fault;"),
            ("user/src/low.rs", "fn f() { g(super::Fault { x: 1 }) }"),
        ];
        let d = check_snippet("closed_construction", CFG, &files).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    #[test]
    fn a_place_may_list_more_types() {
        let cfg = "include = [\"user/**\", \"low/**\"]\ntypes = [\"Step\"]\n\
                   also = [{ include = [\"low/**\"], types = [\"Plan\", \"Arg\"] }]";
        let src = "fn a() { g(Step { rank: 1, args: v }) }\n\
                   fn b() { g(Plan { steps: s, items: 1 }) }\n\
                   fn c() { g(Arg::Null) }\n\
                   fn d() { let mut c = get(); c.rank = 1; }\n\
                   fn e() { let mut c = get(); c.items = 1; }\n";
        let files = [
            ("wire/src/lib.rs", WIRE),
            ("user/src/lib.rs", src),
            ("low/src/lib.rs", src),
        ];
        let lines = |cfg: &str| {
            let d = check_snippet("closed_construction", cfg, &files).unwrap();
            let of = |file: &str| -> Vec<u32> {
                let here = d.iter().filter(|d| d.file.as_deref() == Some(file));
                here.map(|d| d.line).collect()
            };
            (of("user/src/lib.rs"), of("low/src/lib.rs"))
        };
        assert_eq!(lines(cfg), (vec![1, 4], vec![1, 2, 3, 4, 5]));
        // `fields` stands for the fields of `types`; a place watches all of its own.
        let few = format!("fields = [\"args\"]\n{cfg}");
        assert_eq!(lines(&few), (vec![1], vec![1, 2, 3, 5]));
        for bad in [
            "{ include = [], types = [\"Plan\"] }",
            "{ include = [\"low/**\"], types = [] }",
        ] {
            let cfg = format!("types = [\"Step\"]\nalso = [{bad}]");
            assert!(check_snippet("closed_construction", &cfg, &files).is_err());
        }
    }

    #[test]
    fn code_that_is_not_compiled_changes_nothing() {
        let src = "verus! {\n\
                   spec fn a(c: Plan) -> bool { c.steps.den() == 1 && c.steps.map(Plan::den) == b(Plan { steps: s, items: 1 }) }\n\
                   proof fn b(c: Plan) requires c.steps.den() == 1, ensures c.items.den() == 1, { assert(c.steps.den() == 1); }\n\
                   fn d(c: &Plan) requires c.steps.den() == 1, c.steps.subset_of(s), {\n\
                   proof { lemma(c.steps.den(), Arg::Null, make::<Plan>()); }\n\
                   let ghost g = c.steps.den();\n\
                   assert(c.steps.den() == g);\n\
                   while i < n invariant c.steps.den() == g, decreases c.steps.den(), { i += 1; }\n\
                   } }\n";
        assert_eq!(found(CFG, src), []);
        // The compiled code beside it is judged, in `verus!` too.
        let src = "verus! {\n\
                   fn d(c: &mut Plan) requires c.steps.den() == 1, {\n\
                   proof { lemma(c.steps.den()); }\n\
                   while i < n invariant c.steps.den() == g, { c.steps.clear(); }\n\
                   c.items = 1;\n\
                   g(Plan::den, Arg::Null);\n\
                   } }\n";
        let lines: Vec<u32> = found(CFG, src).iter().map(|(line, _)| *line).collect();
        assert_eq!(lines, [4, 5, 6, 6]);
    }

    /// The lines found in `user`, whose manifest has `deps`, beside a crate `mid` that depends on the types' crate.
    fn lines_with(deps: &str, src: &str) -> Vec<u32> {
        let user = format!("[package]\nname = \"user\"\n{deps}");
        let files = [
            ("Cargo.toml", "[workspace]\nmembers = [\"*\"]\n"),
            ("wire/Cargo.toml", "[package]\nname = \"wire\"\n"),
            ("wire/src/lib.rs", WIRE),
            (
                "mid/Cargo.toml",
                "[package]\nname = \"mid\"\n[dependencies]\nwire = { path = \"../wire\" }\n",
            ),
            (
                "mid/src/lib.rs",
                "pub fn start() -> wire::Plan { wire::made() }",
            ),
            ("user/Cargo.toml", &user),
            ("user/src/lib.rs", src),
        ];
        let d = check_snippet("closed_construction", CFG, &files).unwrap();
        d.iter().map(|d| d.line).collect()
    }

    #[test]
    fn a_crate_that_cannot_hold_one_has_its_own_fields() {
        let change = "fn f() { let mut c = start(); c.steps.clear(); }";
        assert_eq!(lines_with("", change), [0; 0]);
        assert_eq!(
            lines_with("[dependencies]\nserde = \"1\"\n", change),
            [0; 0]
        );
        // Straight, through another crate, for its tests, or in a way the manifests do not say.
        for deps in [
            "[dependencies]\nwire = { path = \"../wire\" }\n",
            "[dependencies]\nmid = { path = \"../mid\" }\n",
            "[target.'cfg(unix)'.dependencies]\nmid = { path = \"../mid\" }\n",
            "[dev-dependencies]\nmid = { path = \"../mid\" }\n",
            "[dependencies]\nmid.workspace = true\n",
        ] {
            assert_eq!(lines_with(deps, change), [1], "{deps}");
        }
        for borrowed in [
            "#[path = \"../../wire/src/lib.rs\"]\nmod wire;",
            "include!(\"../../wire/src/lib.rs\");\n",
        ] {
            let src = format!("{borrowed}\n{change}");
            assert_eq!(lines_with("", &src), [3], "{borrowed}");
        }
        // Only its field writes are its own: a macro of it runs in the crate that calls it.
        let makes = "macro_rules! m { ($c:expr) => { $c.steps.clear() } }\n\
                     fn f() { let c = Plan { steps: s, items: 1 }; }";
        assert_eq!(lines_with("", makes), [1, 2]);
    }

    #[test]
    fn a_macro_that_names_one_is_refused() {
        refused(
            "macro_rules! m { () => { Plan { steps: vec![], items: 0 } } }",
            "is named in `macro_rules!`",
        );
        refused(
            "macro_rules! m { ($c:expr) => { $c.steps.clear() } }",
            "field `steps` reached in a `macro_rules!`",
        );
        refused(
            "fn f() { let c = make!(Plan { steps => 1 }); }",
            "is named in `make!`",
        );
        refused(
            "fn f() { let c = make!(Plan { steps: vec![], items: 0 }); }",
            "`Plan` is built",
        );
        refused(
            "macro_rules! m { ($c:expr, $f:ident) => { $c.$f.clear() } }",
            "field `$` reached in a `macro_rules!`",
        );
        // A method with the name of a field is no field.
        for free in [
            "macro_rules! m { ($c:expr) => { $c.name.len() } }",
            "macro_rules! m { ($c:expr) => { $c.steps(1) + $c.rank::<u8>() } }",
        ] {
            assert_eq!(found(CFG, free), []);
        }
    }

    #[test]
    fn naming_taking_and_reading_one_is_free() {
        let src = "use wire::{Arg, Plan as P, Step};\n\
                   pub use wire::Plan;\n\
                   type Shown = Vec<Step>;\n\
                   struct Given { plan: Plan, step: fn(&Step) -> P }\n\
                   fn f(c: Plan) -> Result<Plan, String> { let n = c.steps.len() + c.items; Ok(c) }\n\
                   fn g(c: &Plan) -> bool { c.steps.iter().flat_map(|s| &s.args).any(|a| matches!(a, Arg::Word(_))) }\n\
                   fn h(a: &Arg) -> u64 { match a { Arg::Null => 0, Arg::Word(n) => *n, Arg::At { byte } => *byte } }\n\
                   fn l(Step { args, rank }: &Step) -> u64 { *rank }\n\
                   fn m(s: &Step, o: &other::Opts) -> u64 { s.args[0].words() + s.rank.pow(2) + o.rank.index() }\n\
                   fn n(c: &Plan) -> bool { let s: &[Step] = &c.steps; s[0].rank.is_one() }\n\
                   fn i(c: Plan) -> u64 { let Plan { steps, items } = c; items }\n\
                   fn k(v: &[Arg]) -> u64 { for a in v { if let Arg::Word(n) = a { return *n } } 0 }\n\
                   fn j() -> P { let c: Plan = wire::made(); let d = c.clone(); d }\n";
        assert_eq!(found(CFG, src), []);
    }

    #[test]
    fn only_included_files_are_judged_and_an_excluded_one_may_build() {
        let src = "fn f() { let c = Plan { steps: s, items: i }; }";
        assert_eq!(
            found(&format!("{CFG}\nexclude = [\"user/src/lib.rs\"]"), src),
            []
        );
        assert!(check_snippet("closed_construction", "types = []", &[("a.rs", "")]).is_err());
    }
}
