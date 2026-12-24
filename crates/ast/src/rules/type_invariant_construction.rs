//! `type_invariant_construction`: a value of a type with a type invariant is built and changed only where Verus
//! checks the invariant.
//!
//! Verus checks a `#[verifier::type_invariant]` at each construction of the type, and at each change to its fields,
//! inside a `verus!` body it verifies. Plain Rust in the same module, outside `verus!` or in the body of a function
//! Verus does not check (one marked with an `unchecked_fn_attrs` attribute, default `verifier::external_body` and
//! `verifier::external`, also when a `cfg_attr` applies it, or nested in one), can build the type from its private
//! fields, or change them, and skip the invariant: an unverified mint of every fact the invariant states.
//!
//! The rule finds the types by their own declarations: every type `T` with an inherent `impl T` holding a function
//! marked with one of `type_invariant_attrs` (default `verifier::type_invariant`), in any file of the workspace, not
//! only the included ones. Names that stand for `T` are resolved over `T`'s whole crate: a `use .. as` rename and a
//! `type` alias whose target names `T`, in any file, transitively, and in the file at hand a single variant imported
//! by `use E::V`. In an included file of `T`'s crate, each of these is a finding where it is unchecked:
//!
//! * **a construction**: a struct expression `T { .. }`, or `Self { .. }` inside a function of an `impl T`; a tuple-
//!   or unit-struct path used as a callee or value, `T(..)`, `T`, `Self(..)`; for an enum `T`, a variant `T::V { .. }`,
//!   `T::V(..)`, `T::V` or `Self::V` with `V` capitalized, or an imported variant `V`;
//! * **a field write**, in `T`'s module or a module below it (where its private fields are visible): an assignment,
//!   plain or compound, to a place through one of `T`'s fields, a `&mut` borrow of one, or a method call on one
//!   (`self.v.clear()`) unless the method is a read-only one: a built-in list (`len`, `iter`, `get`, `clone`, ..)
//!   plus `read_methods`. Any value's field of that name counts, since the rule sees no types; a positional field
//!   (`.0`) counts on `self` and on a parameter whose type names `T`;
//! * **a pattern that binds into it**, in the same places: a `ref mut` binding of a place through one of its fields
//!   (`let ref mut r = self.n;`, `if let Some(ref mut x) = self.opt`), or a struct, tuple-struct or variant pattern
//!   naming `T` (or `Self`) that binds a field, matched against `self` in a `&mut self` method (`&'a mut self`
//!   too), a `&mut` borrow or a
//!   `&mut` parameter, or binding by `ref mut` (`let T { decls, .. } = self;`, `match self { T::V(n) => .. }`);
//! * **a macro the rule cannot read**: a macro call whose arguments are not comma- or `;`-separated expressions (a
//!   `macro_rules!` body, a macro with its own syntax) and that names `T`, one of its names, or `Self` inside
//!   `impl T`; or, in `T`'s module or below, `Self`, a field of `T` after a `.` (positional ones too), or a field
//!   a macro argument names (`$s.$f`). A `macro_rules!` body is judged
//!   even inside `verus!`, since it expands elsewhere. Readable macro arguments are judged like other code; a
//!   pattern-taking macro's (`matches!`) scrutinee and guard are, its pattern builds nothing;
//! * **a derive of one of `forbid_derives`** (default `Default`, `Deserialize`) on `T`, also inside a `cfg_attr`:
//!   each builds `T` with no check;
//! * **a field visible outside `T`'s module** (`pub`, `pub(crate)`, `pub(super)`, `pub(in ..)`): code there can
//!   build or change `T` with no check;
//! * **a glob import of an enum `T`'s variants** (`use T::*`): it would hide their constructions.
//!
//! Fields are private to their module, so another crate cannot build or change `T`; a type of the same name in
//! another crate is a different type and is not judged. Not seen: a construction or write through a generic
//! (`Default::default()`, `From`, a `&mut T` handed to a function outside the module), a destructuring of a `&mut T`
//! a call returns, and interior mutability.
//!
//! * `guarded_fields`: also judge, for constructions only, every struct declared inside `verus!` with a ghost field
//!   (declared `ghost` or `tracked`, or of type `Ghost<..>` or `Tracked<..>`) or a field that is not `pub` (private
//!   or restricted), and no type invariant. Verified code relies on what the field holds (a ghost value it states, a
//!   private field only its constructors set): a construction outside `verus!` or in an unchecked function builds it
//!   with no proof. Only constructions in the declaring crate are judged. That is every one when a field is not
//!   `pub`; a struct whose fields are all `pub` can be built by another crate too, and that is not seen. Default
//!   false. The other kinds of finding above stay for types with a type invariant.
//! * **a judged name declared twice**: the rule sees names, not paths, so when a crate declares a judged type's name
//!   more than once outside test code (two modules, or two `cfg` forms), it cannot tell which type a path names or
//!   whose fields to read. Each such declaration in an included file is a finding, and no `allow` entry covers it:
//!   rename one. The name stays judged meanwhile.
//! * `allow`: `[{ file, item, count }]`, a downward-only ratchet. Function `item` (`name`, or `Type::name` for a
//!   method) of `file` may hold exactly `count` findings. More is a finding at each of them, so the ratchet never
//!   grows; fewer, or an entry whose function holds none, is a finding at the file's first line (lower `count`, or
//!   delete the entry).
//!
//! ```toml
//! [ast.rules.type-invariant-construction]
//! kind = "type_invariant_construction"
//! exclude = ["core/tcb/**"]
//! read_methods = ["offset", "length"]
//! guarded_fields = true
//! allow = [{ file = "src/reader.rs", item = "Table::read", count = 1 }]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{
    FieldUse, FnInfo, ParsedFile, PatternBindInfo, Scrutinee, SiteKind, TypeDef, TypeKind,
};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "type_invariant_construction";
/// One-line summary.
pub const SUMMARY: &str = "a type with a type invariant is built and changed only inside verus! code Verus checks (downward-only per-function ratchet)";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("read_methods", NameKind::Words)];

fn strings(v: &[&str]) -> Vec<String> {
    v.iter().map(ToString::to_string).collect()
}
fn default_inv() -> Vec<String> {
    strings(&["verifier::type_invariant"])
}
fn default_unchecked() -> Vec<String> {
    strings(&["verifier::external_body", "verifier::external"])
}
fn default_derives() -> Vec<String> {
    strings(&["Default", "Deserialize"])
}
/// The method names the rule takes as read-only without configuration; `read_methods` adds to them.
pub(super) fn builtin_read_methods() -> Vec<String> {
    strings(&[
        "len",
        "is_empty",
        "iter",
        "get",
        "first",
        "last",
        "contains",
        "contains_key",
        "as_slice",
        "as_ref",
        "as_deref",
        "as_str",
        "as_bytes",
        "clone",
        "cloned",
        "copied",
        "to_vec",
        "to_owned",
        "to_string",
        "eq",
        "ne",
        "cmp",
        "partial_cmp",
        "starts_with",
        "ends_with",
        "binary_search",
        "chunks",
        "windows",
        "keys",
        "values",
        "is_some",
        "is_none",
        "is_ok",
        "is_err",
        "hash",
        "fmt",
        "map",
        "unwrap",
        "expect",
        "unwrap_or",
        "ok_or",
        "and_then",
        "count",
        "min",
        "max",
    ])
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Allow {
    file: String,
    item: String,
    count: usize,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_inv")]
    type_invariant_attrs: Vec<String>,
    #[serde(default = "default_unchecked")]
    unchecked_fn_attrs: Vec<String>,
    #[serde(default)]
    read_methods: Vec<String>,
    #[serde(default = "default_derives")]
    forbid_derives: Vec<String>,
    #[serde(default)]
    guarded_fields: bool,
    #[serde(default)]
    allow: Vec<Allow>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let mut p: Params = params(ID, t)?;
    p.read_methods.extend(builtin_read_methods());
    Ok(Box::new(Rule(p)))
}

/// A crate (its index) and a name in it.
type Key<'a> = (Option<usize>, &'a str);

/// A type with a type invariant, or (with `guarded_fields`) a struct declared inside `verus!` with a ghost or
/// non-`pub` field.
struct Inv<'a> {
    name: &'a str,
    enum_: bool,
    /// For a struct judged only for constructions (no type invariant): what makes it guarded, said in a finding
    /// (`a ghost field `g``, `a private field `x``).
    guard: Option<String>,
    /// The file that declares it, and its definition there (`None` when no file of its crate defines the name).
    file: &'a str,
    def: Option<&'a TypeDef>,
}

impl Inv<'_> {
    /// Its field names (a positional field by its index); none for an enum.
    fn fields(&self) -> BTreeSet<String> {
        self.def
            .filter(|_| !self.enum_)
            .map_or_else(BTreeSet::new, |d| {
                d.fields
                    .iter()
                    .enumerate()
                    .map(|(i, x)| x.name.clone().unwrap_or_else(|| i.to_string()))
                    .collect()
            })
    }

    /// Is `path` in its module or a module below it (where its private fields are visible)?
    fn sees_fields(&self, path: &str) -> bool {
        let (dir, name) = self.file.rsplit_once('/').unwrap_or(("", self.file));
        let below = if matches!(name, "lib.rs" | "main.rs" | "mod.rs") {
            dir.to_string()
        } else {
            self.file.trim_end_matches(".rs").to_string()
        };
        path == self.file || below.is_empty() || path.starts_with(&format!("{below}/"))
    }
}

/// The guard of a struct declared inside `verus!` ([`Inv::guard`]): its first ghost field, else its first field that
/// is not `pub`.
fn guard_of(t: &TypeDef) -> Option<String> {
    if t.kind != TypeKind::Struct || !t.in_verus {
        return None;
    }
    let shown =
        |i: usize, x: &crate::parse::StructField| x.name.clone().unwrap_or_else(|| i.to_string());
    let fields = || t.fields.iter().enumerate();
    fields()
        .find(|(_, x)| x.ghost)
        .map(|(i, x)| format!("a ghost field `{}`", shown(i, x)))
        .or_else(|| {
            fields()
                .find(|(_, x)| !x.public)
                .map(|(i, x)| format!("a field `{}` that is not `pub`", shown(i, x)))
        })
}

/// What the rule knows of the workspace: the types with a type invariant, and the names that stand for others.
struct Index<'a> {
    invs: BTreeMap<Key<'a>, Inv<'a>>,
    /// Per crate, a local name and the names it stands for: `use a::T as U`, `type U = .. T ..`.
    aliases: BTreeMap<Key<'a>, BTreeSet<&'a str>>,
    /// The judged names their crate declares more than once outside test code, with every such declaration.
    repeated: Vec<Vec<(&'a str, &'a TypeDef)>>,
}

impl<'a> Index<'a> {
    /// The types with a type invariant that `name` stands for in crate `k`: itself, and what its aliases reach.
    fn resolve(&self, k: Option<usize>, name: &'a str) -> Vec<&Inv<'a>> {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut todo = vec![name];
        let mut out = Vec::new();
        while let Some(n) = todo.pop() {
            if !seen.insert(n) {
                continue;
            }
            out.extend(self.invs.get(&(k, n)));
            todo.extend(self.aliases.get(&(k, n)).into_iter().flatten().copied());
        }
        out
    }
}

/// The innermost function whose body holds `at`.
pub(super) fn enclosing(f: &ParsedFile, at: (u32, u32)) -> Option<&FnInfo> {
    f.fns
        .iter()
        .filter(|g| g.body_span.is_some_and(|(a, b)| a <= at && at <= b))
        .max_by_key(|g| g.body_span.map(|(a, _)| a))
}

/// The item key of a function: `Type::name` for a method, else `name`.
fn item_key(func: Option<&FnInfo>) -> String {
    func.map_or_else(String::new, |g| {
        g.impl_self
            .as_ref()
            .map_or_else(|| g.name.clone(), |s| format!("{s}::{}", g.name))
    })
}

/// A `&mut` reference type, written without spaces (`&mutT`, `&'amutT`).
pub(super) fn is_mut_ref(ty: &str) -> bool {
    // With spaces gone a lifetime runs into `mut` (`&'amutT`): the lifetime is the identifier before the first `mut`.
    ty.strip_prefix("&'").map_or_else(
        || ty.starts_with("&mut"),
        |rest| {
            rest.find("mut").is_some_and(|i| {
                i > 0 && rest[..i].chars().all(|c| c.is_alphanumeric() || c == '_')
            })
        },
    )
}

/// A `&mut self` receiver in a signature written without spaces: `&mutself`, `&'amutself`, `self:&mutSelf`,
/// `self:&'amutSelf` (an owned `mut self` is not one).
fn mut_self_receiver(sig: &str) -> bool {
    sig.match_indices("mutself").any(|(i, _)| {
        let before = sig[..i].trim_end_matches(|c: char| c.is_alphanumeric() || c == '_');
        before.ends_with('&') || before.ends_with("&'")
    }) || sig
        .match_indices("self:")
        .any(|(i, _)| is_mut_ref(&sig[i + 5..]))
}

/// Capitalized, or `Self`: how a type or variant name is spelled.
fn typeish(s: &str) -> bool {
    s == "Self" || s.starts_with(|c: char| c.is_ascii_uppercase())
}

/// One finding: the function it is in, where, what, and what to do.
struct Site {
    item: String,
    line: u32,
    col: u32,
    what: String,
    /// The finding is about code in a function: its message names the function and says it is unchecked.
    in_code: bool,
    help: &'static str,
}

const BUILT_HELP: &str = "build it inside `verus!` in a function Verus checks (a constructor whose ensures the \
                          invariant holds), so Verus proves the invariant at the construction";
const FIELD_HELP: &str = "change the field inside `verus!` in a function Verus checks, so Verus proves the invariant \
                          after the change (or add the method to `read_methods` if it only reads)";
const GUARD_HELP: &str = "build it inside `verus!` in a function Verus checks (a constructor whose ensures say what \
                          the field holds), so the value verified code relies on comes from a proof";
const TWICE_HELP: &str =
    "rename one of them, so each name stands for one type (no `allow` entry covers this)";
const MACRO_HELP: &str = "a construction or field write inside it would go unseen: write it outside the macro, inside \
                          `verus!`, or give the macro expression arguments";
const DERIVE_HELP: &str = "drop the derive and write the constructor inside `verus!`";
const VIS_HELP: &str = "make the field private; read it through a getter inside `verus!`";
const GLOB_HELP: &str = "import the enum and name each variant through it";

/// The file at hand: the index, the file, and its variant imports.
struct FileCtx<'a, 'i> {
    idx: &'i Index<'a>,
    f: &'a ParsedFile,
    /// `use E::V`: variant `V` of enum `E` (a type with a type invariant) under the name `V`.
    variants: BTreeMap<&'a str, &'a str>,
}

impl<'a> FileCtx<'a, '_> {
    /// `name`, with `Self` read as `func`'s impl type (`None` outside one).
    fn unself(name: &'a str, func: Option<&'a FnInfo>) -> Option<&'a str> {
        if name == "Self" {
            func.and_then(|g| g.impl_self.as_deref())
        } else {
            Some(name)
        }
    }

    /// The type with a type invariant that type name `name` stands for (an enum, a struct, or either).
    fn inv_of(&self, name: &'a str, enum_: Option<bool>) -> Option<&'a str> {
        self.idx
            .resolve(self.f.crate_index, name)
            .into_iter()
            .find(|t| enum_.is_none_or(|e| t.enum_ == e))
            .map(|t| t.name)
    }

    /// The guard of type `ty` of this crate when it is judged only for constructions ([`Inv::guard`]).
    fn guard(&self, ty: &str) -> Option<String> {
        self.idx
            .invs
            .get(&(self.f.crate_index, ty))
            .and_then(|t| t.guard.clone())
    }

    /// The enum with a type invariant whose variant `name` (or a name it stands for) was imported here.
    fn variant_of(&self, name: &'a str) -> Option<&'a str> {
        std::iter::once(name)
            .chain(
                self.idx
                    .aliases
                    .get(&(self.f.crate_index, name))
                    .into_iter()
                    .flatten()
                    .copied(),
            )
            .find_map(|n| self.variants.get(n).copied())
    }

    /// The type a construction path builds, if it is one with a type invariant: a struct by the last segment, an
    /// imported variant by its one segment, an enum by the segment before a capitalized variant.
    fn built(&self, path: &'a str, func: Option<&'a FnInfo>) -> Option<&'a str> {
        let segs: Vec<&'a str> = path.split("::").collect();
        let n = segs.len();
        let last = *segs.last()?;
        if let Some(t) = Self::unself(last, func).and_then(|s| self.inv_of(s, Some(false))) {
            return Some(t);
        }
        if n == 1 {
            return self.variant_of(last);
        }
        if !last.starts_with(|c: char| c.is_ascii_uppercase()) {
            return None;
        }
        Self::unself(segs[n - 2], func).and_then(|s| self.inv_of(s, Some(true)))
    }

    /// The type with a type invariant an identifier names, if any (a type, a name for one, `Self`, a variant).
    fn mentioned(&self, ident: &'a str, func: Option<&'a FnInfo>) -> Option<&'a str> {
        Self::unself(ident, func)
            .and_then(|s| self.inv_of(s, None))
            .or_else(|| self.variant_of(ident))
    }

    /// Does parameter `name` of `func` have a type that names `ty` (or a name for it)? With `mut_ref`, only a
    /// `&mut` one counts.
    fn param_names(&self, func: Option<&'a FnInfo>, name: &str, ty: &str, mut_ref: bool) -> bool {
        let Some(g) = func else {
            return false;
        };
        let typed = g
            .params
            .iter()
            .any(|p| p.name.as_deref() == Some(name) && (!mut_ref || is_mut_ref(&p.ty)));
        if !typed {
            return false;
        }
        // The parameter's written type and every type inside it (`&mut Pos`, `Pos`): one names `ty` by its last
        // segment, generic arguments dropped.
        ty.is_empty()
            || self.f.type_sites.iter().any(|t| {
                t.kind == SiteKind::Param
                    && t.owner == g.name
                    && t.name.as_deref() == Some(name)
                    && (g.line..=g.params_end.0).contains(&t.line)
                    && t.nodes.iter().any(|n| {
                        let head = n.split('<').next().unwrap_or(n);
                        let last = head.rsplit("::").next().unwrap_or(head);
                        self.inv_of(last, None) == Some(ty)
                    })
            })
    }

    /// Can a pattern matched against `s` in `func` bind into a live value by default binding modes: `self` in a
    /// `&mut self` method, a `&mut` borrow, or a `&mut` parameter (dereferenced or not)?
    fn writable(&self, s: &Scrutinee, func: Option<&'a FnInfo>) -> bool {
        let mut_self = || func.is_some_and(|g| mut_self_receiver(&g.signature));
        match s {
            Scrutinee::MutRef => true,
            Scrutinee::SelfValue => mut_self(),
            Scrutinee::Deref(x) | Scrutinee::Path(x) if x == "self" => mut_self(),
            Scrutinee::Deref(x) | Scrutinee::Path(x) => self.param_names(func, x, "", true),
            Scrutinee::Field { .. } | Scrutinee::Other => false,
        }
    }

    /// Is the site at `at`, written inside `verus!` or not, unchecked: outside `verus!`, or in (or nested in) a
    /// function Verus does not check?
    fn unchecked(&self, in_verus: bool, at: (u32, u32), unchecked_attrs: &[String]) -> bool {
        !in_verus
            || self.f.fns.iter().any(|g| {
                g.body_span.is_some_and(|(a, b)| a <= at && at <= b)
                    && g.attrs
                        .iter()
                        .chain(&g.cfg_attrs)
                        .any(|x| unchecked_attrs.contains(x))
            })
    }
}

impl Rule {
    /// The finding of a pattern that binds into a value of a type with a type invariant, if any: a `ref mut`
    /// binding of a place through one of its fields, or a destructuring of it (or of a variant) by name from a
    /// mutable place or with a `ref mut` binding. `structs` are the struct types whose fields this file sees.
    fn bind_finding<'a>(
        cx: &FileCtx<'a, '_>,
        structs: &[(&Inv<'a>, BTreeSet<String>)],
        b: &'a PatternBindInfo,
    ) -> Option<String> {
        let func = enclosing(cx.f, (b.line, b.col));
        if b.ref_mut
            && let Scrutinee::Field { fields, base } = &b.scrutinee
            && let Some((ty, field)) = structs.iter().find_map(|(t, names)| {
                fields
                    .iter()
                    .find(|x| {
                        names.contains(*x)
                            && (!x.starts_with(|c: char| c.is_ascii_digit())
                                || base.as_deref().is_some_and(|bb| {
                                    bb == "self" || cx.param_names(func, bb, t.name, false)
                                }))
                    })
                    .map(|x| (t.name, x))
            })
        {
            return Some(format!(
                "field `{field}` of `{ty}` (which has a type invariant) is bound `ref mut`"
            ));
        }
        if !(b.ref_mut || cx.writable(&b.scrutinee, func)) {
            return None;
        }
        b.paths
            .iter()
            .find_map(|p| cx.built(p, func))
            .filter(|ty| {
                structs.iter().any(|(t, _)| t.name == *ty) || cx.inv_of(ty, Some(true)).is_some()
            })
            .map(|ty| {
                format!("`{ty}` (which has a type invariant) is destructured from a mutable place")
            })
    }

    /// The types with a type invariant and the names that stand for others, over the whole workspace.
    fn index<'a>(&self, ctx: &WorkspaceCtx<'a>) -> Index<'a> {
        let ws = ctx.ws;
        // Every declaration of a name outside test code; and in test code, for a name declared only there.
        let mut decl: BTreeMap<Key<'a>, Vec<(&'a str, &'a TypeDef)>> = BTreeMap::new();
        let mut test_decl: BTreeMap<Key<'a>, Vec<(&'a str, &'a TypeDef)>> = BTreeMap::new();
        let mut inv: BTreeSet<Key<'a>> = BTreeSet::new();
        let mut aliases: BTreeMap<Key<'a>, BTreeSet<&'a str>> = BTreeMap::new();
        for f in &ws.files {
            let k = f.crate_index;
            for func in &f.fns {
                if func.impl_trait.is_none()
                    && let Some(s) = &func.impl_self
                    && func
                        .attrs
                        .iter()
                        .any(|a| self.0.type_invariant_attrs.contains(a))
                {
                    inv.insert((k, s));
                }
            }
            for t in f.types.iter().filter(|t| t.kind != TypeKind::Alias) {
                let of = if f.is_test_line(t.line) {
                    &mut test_decl
                } else {
                    &mut decl
                };
                of.entry((k, &t.name)).or_default().push((&f.path, t));
            }
            for r in &f.use_renames {
                aliases.entry((k, &r.rename)).or_default().insert(&r.name);
            }
            for a in &f.type_aliases {
                aliases
                    .entry((k, &a.name))
                    .or_default()
                    .extend(a.target_idents.iter().map(String::as_str));
            }
        }
        for (key, all) in test_decl {
            decl.entry(key).or_insert_with(|| vec![all[0]]);
        }
        let mut invs: BTreeMap<Key<'a>, Inv<'a>> = inv
            .into_iter()
            .map(|(k, name)| {
                let d = decl.get(&(k, name)).map(|all| all[0]);
                let t = Inv {
                    name,
                    enum_: d.is_some_and(|(_, t)| t.kind == TypeKind::Enum),
                    guard: None,
                    file: d.map_or("", |(p, _)| p),
                    def: d.map(|(_, t)| t),
                };
                ((k, name), t)
            })
            .collect();
        if self.0.guarded_fields {
            for (key, all) in &decl {
                if invs.contains_key(key) {
                    continue;
                }
                let guarded = all.iter().find_map(|(p, t)| Some((p, t, guard_of(t)?)));
                if let Some((file, t, guard)) = guarded {
                    let inv = Inv {
                        name: key.1,
                        enum_: false,
                        guard: Some(guard),
                        file,
                        def: Some(*t),
                    };
                    invs.insert(*key, inv);
                }
            }
        }
        let repeated = decl
            .into_iter()
            .filter(|(key, all)| all.len() > 1 && invs.contains_key(key))
            .map(|(_, all)| all)
            .collect();
        Index {
            invs,
            aliases,
            repeated,
        }
    }

    /// The findings of one file, each with the function it is in.
    #[allow(
        clippy::too_many_lines,
        reason = "one pass per kind of finding, each a few lines"
    )]
    fn sites<'a>(&self, f: &'a ParsedFile, idx: &Index<'a>) -> Vec<Site> {
        let k = f.crate_index;
        let mut out = Vec::new();
        let mut variants: BTreeMap<&'a str, &'a str> = BTreeMap::new();
        let mut cx = FileCtx {
            idx,
            f,
            variants: BTreeMap::new(),
        };
        for u in &f.use_paths {
            let segs: Vec<&'a str> = u.path.split("::").collect();
            let n = segs.len();
            if n < 2 {
                continue;
            }
            let Some(e) = cx.inv_of(segs[n - 2], Some(true)) else {
                continue;
            };
            if segs[n - 1] == "*" {
                out.push(Site {
                    item: String::new(),
                    line: u.line,
                    col: u.col,
                    what: format!(
                        "`use {}` imports the variants of `{e}` (which has a type invariant) by glob, which hides \
                         their constructions from this rule",
                        u.path
                    ),
                    in_code: false,
                    help: GLOB_HELP,
                });
            } else if segs[n - 1].starts_with(|c: char| c.is_ascii_uppercase()) {
                variants.insert(segs[n - 1], e);
            }
        }
        cx.variants = variants;
        let unchecked = &self.0.unchecked_fn_attrs;
        // Constructions: struct expressions and capitalized paths, and every path inside macro arguments; plus
        // lowercase paths (a lowercase name for a type), which only `expr_paths` holds.
        let lower = f.expr_paths.iter().filter(|p| !p.in_pattern).filter(|p| {
            let segs: Vec<&str> = p.path.split("::").collect();
            let n = segs.len();
            !(segs.last().is_some_and(|s| typeish(s)) || (n >= 2 && typeish(segs[n - 2])))
        });
        let paths = f
            .constructions
            .iter()
            .map(|c| (c.path.as_str(), c.in_verus, c.line, c.col))
            .chain(lower.map(|p| (p.path.as_str(), p.in_verus, p.line, p.col)));
        for (path, in_verus, line, col) in paths {
            if !cx.unchecked(in_verus, (line, col), unchecked) {
                continue;
            }
            let func = enclosing(f, (line, col));
            if let Some(ty) = cx.built(path, func) {
                let (what, help) = cx.guard(ty).map_or_else(
                    || {
                        (
                            format!("`{ty}` has a type invariant and is built"),
                            BUILT_HELP,
                        )
                    },
                    |g| {
                        (
                            format!("`{ty}` is declared inside `verus!` with {g} and is built"),
                            GUARD_HELP,
                        )
                    },
                );
                out.push(Site {
                    item: item_key(func),
                    line,
                    col,
                    what,
                    in_code: true,
                    help,
                });
            }
        }
        // Field writes, in the module of a struct with a type invariant or below it.
        let structs: Vec<(&Inv<'a>, BTreeSet<String>)> = idx
            .invs
            .iter()
            .filter(|((kk, _), t)| {
                *kk == k && !t.enum_ && t.guard.is_none() && t.sees_fields(&f.path)
            })
            .map(|(_, t)| (t, t.fields()))
            .collect();
        for u in &f.field_uses {
            if structs.is_empty() || !cx.unchecked(u.in_verus, (u.line, u.col), unchecked) {
                continue;
            }
            let how = match &u.how {
                FieldUse::Method(m) if self.0.read_methods.contains(m) => continue,
                FieldUse::Method(m) => format!("the receiver of `.{m}()`"),
                FieldUse::Assign => "assigned".to_string(),
                FieldUse::MutRef => "borrowed `&mut`".to_string(),
            };
            let func = enclosing(f, (u.line, u.col));
            let hit = structs.iter().find_map(|(t, names)| {
                u.fields
                    .iter()
                    .find(|x| {
                        names.contains(*x)
                            && (u.on_self
                                || !x.starts_with(|c: char| c.is_ascii_digit())
                                || u.base
                                    .as_deref()
                                    .is_some_and(|b| cx.param_names(func, b, t.name, false)))
                    })
                    .map(|x| (t.name, x))
            });
            if let Some((ty, field)) = hit {
                out.push(Site {
                    item: item_key(func),
                    line: u.line,
                    col: u.col,
                    what: format!(
                        "field `{field}` of `{ty}` (which has a type invariant) is {how}"
                    ),
                    in_code: true,
                    help: FIELD_HELP,
                });
            }
        }
        // Patterns that bind into a value of such a type: `ref mut` of one of its fields, or destructuring it by name
        // from a mutable place.
        for b in &f.pattern_binds {
            if !cx.unchecked(b.in_verus, (b.line, b.col), unchecked) {
                continue;
            }
            if let Some(what) = Self::bind_finding(&cx, &structs, b) {
                let func = enclosing(f, (b.line, b.col));
                out.push(Site {
                    item: item_key(func),
                    line: b.line,
                    col: b.col,
                    what,
                    in_code: true,
                    help: FIELD_HELP,
                });
            }
        }
        // Macros the rule cannot read that name such a type, or, in its module or below, `Self` or one of its fields.
        // A `macro_rules!` definition is never checked: where it expands is not where it is written.
        for m in &f.unparsed_macros {
            if m.name != "macro_rules" && !cx.unchecked(m.in_verus, (m.line, m.col), unchecked) {
                continue;
            }
            let func = enclosing(f, (m.line, m.col));
            let named = m
                .idents
                .iter()
                .filter_map(|i| cx.mentioned(i, func))
                .find(|ty| cx.guard(ty).is_none())
                .map(|ty| format!("names `{ty}`"));
            let selfish = || {
                m.idents
                    .iter()
                    .any(|i| i == "Self")
                    .then(|| {
                        structs
                            .first()
                            .map(|(t, _)| format!("uses `Self` in the module of `{}`", t.name))
                    })
                    .flatten()
            };
            let field = || {
                structs.iter().find_map(|(t, names)| {
                    m.dotted
                        .iter()
                        .find(|d| names.contains(*d))
                        .map(|d| format!("names field `{d}` of `{}`", t.name))
                })
            };
            let any_field = || {
                m.dotted
                    .iter()
                    .any(|d| d == "$")
                    .then(|| {
                        structs.first().map(|(t, _)| {
                            format!("reaches a field a macro argument names (`.$f`) in the module of `{}`", t.name)
                        })
                    })
                    .flatten()
            };
            if let Some(why) = named.or_else(selfish).or_else(field).or_else(any_field) {
                out.push(Site {
                    item: item_key(func),
                    line: m.line,
                    col: m.col,
                    what: format!(
                        "macro `{}!` {why} (which has a type invariant) in arguments this rule cannot read",
                        m.name
                    ),
                    in_code: true,
                    help: MACRO_HELP,
                });
            }
        }
        // Fields visible outside the type's module: code there can build or change the type.
        for t in &f.types {
            if t.kind != TypeKind::Struct
                || idx
                    .invs
                    .get(&(k, t.name.as_str()))
                    .is_none_or(|i| i.file != f.path || i.guard.is_some())
            {
                continue;
            }
            for (i, x) in t
                .fields
                .iter()
                .enumerate()
                .filter(|(_, x)| x.public || x.restricted)
            {
                let shown = x.name.clone().unwrap_or_else(|| i.to_string());
                out.push(Site {
                    item: String::new(),
                    line: x.line,
                    col: x.col,
                    what: format!(
                        "`{}` has a type invariant and its field `{shown}` is visible outside its module, where \
                         code can build or change it unchecked",
                        t.name
                    ),
                    in_code: false,
                    help: VIS_HELP,
                });
            }
        }
        // Derives that build the type unchecked.
        for t in &f.types {
            if idx
                .invs
                .get(&(k, t.name.as_str()))
                .is_none_or(|i| i.file != f.path || i.guard.is_some())
            {
                continue;
            }
            for d in t
                .derives
                .iter()
                .chain(&t.cfg_derives)
                .filter(|d| self.0.forbid_derives.contains(&d.name))
            {
                out.push(Site {
                    item: String::new(),
                    line: d.line,
                    col: d.col,
                    what: format!(
                        "`{}` has a type invariant and derives `{}`, which builds it without the invariant",
                        t.name, d.name
                    ),
                    in_code: false,
                    help: DERIVE_HELP,
                });
            }
        }
        out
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
        if idx.invs.is_empty() {
            return;
        }
        for f in ctx.files() {
            // Outside the ratchet: no `allow` entry covers a name the rule cannot judge.
            for all in &idx.repeated {
                for (_, t) in all.iter().filter(|(p, _)| *p == f.path) {
                    let places: Vec<String> =
                        all.iter().map(|(p, d)| format!("{p}:{}", d.line)).collect();
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!(
                                "`{}` is declared {} times in its crate ({}), and one of them is judged by this \
                                 rule, which sees names, not paths: it cannot tell which one a construction builds",
                                t.name,
                                all.len(),
                                places.join(", ")
                            ),
                        )
                        .help(TWICE_HELP),
                    );
                }
            }
            let sites = self.sites(f, &idx);
            let mut by_item: BTreeMap<&str, Vec<&Site>> = BTreeMap::new();
            for s in &sites {
                by_item.entry(&s.item).or_default().push(s);
            }
            for a in self.0.allow.iter().filter(|a| a.file == f.path) {
                let n = by_item.get(a.item.as_str()).map_or(0, Vec::len);
                if n < a.count {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            1,
                            1,
                            format!(
                                "allow entry `{}` allows {} finding(s), but the function holds {n}",
                                a.item, a.count
                            ),
                        )
                        .help(if n == 0 {
                            "delete the entry: the ratchet only shrinks"
                        } else {
                            "lower the entry's count to what the function holds: the ratchet only shrinks"
                        }),
                    );
                }
            }
            for (item, list) in by_item {
                let allowed = self
                    .0
                    .allow
                    .iter()
                    .find(|a| a.file == f.path && a.item == item)
                    .map_or(0, |a| a.count);
                if list.len() <= allowed {
                    continue;
                }
                let at = if item.is_empty() {
                    String::new()
                } else {
                    format!(" in `{item}`")
                };
                let over = if allowed == 0 {
                    String::new()
                } else {
                    format!(
                        " ({} such findings{at}, its allow entry allows {allowed})",
                        list.len()
                    )
                };
                for s in list {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            s.line,
                            s.col,
                            if s.in_code {
                                format!("{}{at} where Verus does not check it{over}", s.what)
                            } else {
                                format!("{}{over}", s.what)
                            },
                        )
                        .help(s.help),
                    );
                }
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const FILE: &str = "engine/src/table.rs";

    /// A type with a type invariant and a verified constructor.
    const TYPE: &str = "verus! {\n\
        pub struct Table { n: u64 }\n\
        impl Table {\n\
            #[verifier::type_invariant]\n\
            spec fn inv(self) -> bool { self.n > 0 }\n\
            pub fn one() -> Table { Table { n: 1 } }\n\
        }\n\
        }\n";

    fn run_with(cfg: &str, files: &[(&str, &str)]) -> Vec<String> {
        check_snippet("type_invariant_construction", cfg, files)
            .unwrap()
            .into_iter()
            .map(|d| format!("{}:{}: {}", d.file.unwrap_or_default(), d.line, d.message))
            .collect()
    }

    fn run(src: &str) -> Vec<String> {
        run_with("", &[(FILE, src)])
    }

    #[test]
    fn construction_inside_verus_passes() {
        let m = run(TYPE);
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn plain_rust_struct_expression_is_refused() {
        let src = format!(
            "{TYPE}impl Table {{\n    pub fn forge() -> Table {{ Table {{ n: 0 }} }}\n}}\n"
        );
        let m = run(&src);
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("`Table` has a type invariant and is built in `Table::forge`"),
            "{m:?}"
        );
    }

    #[test]
    fn self_and_tuple_and_macro_constructions_are_refused() {
        let src = "verus! {\n\
            pub struct Pos(u64);\n\
            impl Pos { #[verifier::type_invariant] spec fn inv(self) -> bool { self.0 > 0 } }\n\
            pub struct Table { n: u64 }\n\
            impl Table { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n\
            }\n\
            impl Table { fn a() -> Self { Self { n: 0 } } }\n\
            impl Pos { fn b() -> Self { Self(0) } }\n\
            fn c() -> Vec<Pos> { vec![Pos(0)] }\n\
            fn d() -> Option<Pos> { [0u64].iter().map(|x| *x).map(Pos).next() }\n\
            fn e() -> bool { matches!(Some(1), Some(Pos)) }\n";
        let m = run(src);
        assert_eq!(m.len(), 4, "{m:#?}");
        for item in ["Table::a", "Pos::b", "`c`", "`d`"] {
            assert!(m.iter().any(|x| x.contains(item)), "{item}: {m:#?}");
        }
    }

    #[test]
    fn external_body_inside_verus_is_unchecked() {
        let src = format!(
            "{TYPE}verus! {{\n#[verifier::external_body]\npub fn mint() -> Table {{ Table {{ n: 0 }} }}\n}}\n"
        );
        let m = run(&src);
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("in `mint`"), "{m:?}");
    }

    #[test]
    fn test_code_passes_unless_tests_are_judged() {
        let src = format!(
            "{TYPE}#[cfg(test)]\nmod tests {{\n    use super::*;\n    fn forge() -> Table {{ Table {{ n: 0 }} }}\n}}\n"
        );
        assert!(run(&src).is_empty(), "{:?}", run(&src));
        assert_eq!(run_with("tests = true", &[(FILE, &src)]).len(), 1);
    }

    #[test]
    fn excluded_paths_pass_and_types_are_found_outside_the_included_files() {
        let forge = "impl Table { pub fn forge() -> Table { Table { n: 0 } } }\n";
        let files = [("tcb/src/table.rs", TYPE), ("tcb/src/forge.rs", forge)];
        let m = run_with("exclude = [\"tcb/**\"]", &files);
        assert!(m.is_empty(), "{m:?}");
        // The declaration is outside `include`, the construction inside: still refused.
        let m = run_with("include = [\"tcb/src/forge.rs\"]", &files);
        assert_eq!(m.len(), 1, "{m:?}");
    }

    #[test]
    fn another_crate_type_of_the_same_name_is_not_judged() {
        let other = "pub struct Table { pub n: u64 }\npub fn make() -> Table { Table { n: 0 } }\n";
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", TYPE),
            ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
            ("b/src/lib.rs", other),
        ];
        let m = run_with("", &files);
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn renames_aliases_and_enum_variants_are_refused() {
        let src = "verus! {\n\
            pub enum Kind { Leaf(u64), Node { n: u64 }, Empty }\n\
            impl Kind { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n\
            pub struct Table { n: u64 }\n\
            impl Table { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n\
            }\n\
            use self::Table as T2;\n\
            type T3 = Table;\n\
            fn a() -> T2 { T2 { n: 0 } }\n\
            fn b() -> T3 { T3 { n: 0 } }\n\
            fn c() -> Kind { Kind::Leaf(0) }\n\
            fn d() -> Kind { Kind::Node { n: 0 } }\n\
            fn e() -> Kind { Kind::Empty }\n\
            impl Kind { fn f() -> Self { Self::Empty } fn g() -> u64 { Self::size() } fn size() -> u64 { 0 } }\n";
        let m = run(src);
        assert_eq!(m.len(), 6, "{m:#?}");
    }

    #[test]
    fn the_ratchet_keeps_out_exactly_its_count_and_only_shrinks() {
        let one = "impl Table { pub fn read() -> Table { Table { n: 0 } } }\n";
        let two =
            "impl Table { pub fn read() -> Table { let _t = Table { n: 0 }; Table { n: 0 } } }\n";
        let cfg = format!("allow = [{{ file = \"{FILE}\", item = \"Table::read\", count = 1 }}]");
        // Exactly the count: kept out.
        let m = run_with(&cfg, &[(FILE, &format!("{TYPE}{one}"))]);
        assert!(m.is_empty(), "{m:?}");
        // A second construction next to the ratcheted one: both refused, the ratchet does not grow.
        let m = run_with(&cfg, &[(FILE, &format!("{TYPE}{two}"))]);
        assert_eq!(m.len(), 2, "{m:?}");
        assert!(m[0].contains("its allow entry allows 1"), "{m:?}");
        // A new bypass in another function of the same file: refused.
        let other = format!("{TYPE}{one}fn more() -> Table {{ Table {{ n: 0 }} }}\n");
        let m = run_with(&cfg, &[(FILE, &other)]);
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("in `more`"), "{m:?}");
        // The bypass is gone: the entry itself is a finding.
        let m = run_with(&cfg, &[(FILE, TYPE)]);
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("but the function holds 0"), "{m:?}");
    }

    /// Two types with a type invariant, a tuple struct and an enum, beside `TYPE`'s `Table`.
    const MORE: &str = "verus! {\n\
        pub struct Pos(u64);\n\
        impl Pos { #[verifier::type_invariant] spec fn inv(self) -> bool { self.0 > 0 } }\n\
        pub enum Kind { Leaf(u64), Empty }\n\
        impl Kind { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n\
        }\n";

    fn run_more(extra: &str) -> Vec<String> {
        run(&format!("{TYPE}{MORE}{extra}"))
    }

    #[test]
    fn semicolon_macro_arguments_are_read() {
        let m = run_more("fn a() -> Vec<Pos> { vec![Pos(0); 3] }\n");
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("`Pos` has a type invariant and is built in `a`"),
            "{m:?}"
        );
    }

    #[test]
    fn an_unreadable_macro_naming_the_type_fails_closed() {
        let m = run_more(
            "macro_rules! forge { () => { Table { n: 0 } } }\n\
             macro_rules! plain { () => { 1 } }\n\
             fn b() -> u64 { plain!() }\n",
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("macro `macro_rules!` names `Table`") && m[0].contains("cannot read"),
            "{m:?}"
        );
    }

    #[test]
    fn a_pattern_macro_judges_its_scrutinee_and_guard_not_its_pattern() {
        let m = run_more(
            "fn c(x: Option<Pos>) -> bool { matches!(x, Some(Pos(_))) }\n\
             fn d(x: u64) -> bool { matches!(x, 1 if Some(Pos(0)).is_some()) }\n",
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("in `d`"), "{m:?}");
    }

    #[test]
    fn crate_wide_aliases_are_resolved() {
        let parent = format!("{TYPE}pub(crate) type A = Table;\nmod child;\n");
        let child = "impl super::A { fn f() -> Self { Self { n: 0 } } }\n\
                     fn g() -> super::A { super::A { n: 0 } }\n";
        let files = [
            ("engine/src/lib.rs", parent.as_str()),
            ("engine/src/child.rs", child),
        ];
        let m = run_with("", &files);
        assert_eq!(m.len(), 2, "{m:#?}");
        assert!(
            m.iter().all(|x| x.starts_with("engine/src/child.rs")),
            "{m:#?}"
        );
    }

    #[test]
    fn lowercase_renames_and_imported_variants_are_resolved() {
        let m = run_more(
            "use self::Pos as pos;\n\
             use self::Kind::Leaf;\n\
             fn e() -> Pos { pos(0) }\n\
             fn f() -> Kind { Leaf(0) }\n",
        );
        assert_eq!(m.len(), 2, "{m:#?}");
        assert!(
            m.iter()
                .any(|x| x.contains("`Pos`") && x.contains("in `e`")),
            "{m:#?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("`Kind`") && x.contains("in `f`")),
            "{m:#?}"
        );
    }

    #[test]
    fn a_glob_import_of_the_variants_is_refused() {
        let m = run_more("use self::Kind::*;\n");
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("imports the variants of `Kind`"), "{m:?}");
    }

    #[test]
    fn a_function_nested_in_an_external_body_is_unchecked() {
        let src = format!(
            "{TYPE}verus! {{\n#[verifier::external_body]\npub fn outer() -> u64 {{\n    fn inner() -> Table {{ Table {{ n: 0 }} }}\n    0\n}}\n}}\n"
        );
        let m = run(&src);
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("in `inner`"), "{m:?}");
    }

    #[test]
    fn a_default_or_deserialize_derive_is_refused() {
        let src = "verus! {\n#[derive(Default, Clone, Deserialize)]\npub struct Table { n: u64 }\n\
                   impl Table { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n}\n";
        let m = run(src);
        assert_eq!(m.len(), 2, "{m:?}");
        assert!(m.iter().any(|x| x.contains("derives `Default`")), "{m:?}");
        assert!(
            m.iter().any(|x| x.contains("derives `Deserialize`")),
            "{m:?}"
        );
    }

    #[test]
    fn plain_rust_field_writes_are_refused_and_reads_pass() {
        let src = "verus! {\n\
            pub struct Log { n: u64, out: Vec<u64>, text: String }\n\
            impl Log { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n\
            }\n\
            impl Log {\n\
                fn set(&mut self) { self.n = 0; }\n\
                fn bump(&mut self) { self.n += 1; }\n\
                fn lend(&mut self) -> &mut u64 { &mut self.n }\n\
                fn clear(&mut self) { self.out.clear(); }\n\
                fn swap(x: &mut Log) -> u64 { std::mem::replace(&mut x.n, 0) }\n\
                fn note(&mut self) { let _ = write!(self.text, \"x\"); }\n\
                fn read(&self) -> usize { self.out.len() + self.out.iter().count() }\n\
            }\n";
        let m = run(src);
        assert_eq!(m.len(), 6, "{m:#?}");
        for (item, how) in [
            ("Log::set", "is assigned"),
            ("Log::bump", "is assigned"),
            ("Log::lend", "borrowed `&mut`"),
            ("Log::clear", "the receiver of `.clear()`"),
            ("Log::swap", "borrowed `&mut`"),
            ("Log::note", "the receiver of `.write_fmt()`"),
        ] {
            assert!(
                m.iter().any(|x| x.contains(item) && x.contains(how)),
                "{item}: {m:#?}"
            );
        }
    }

    #[test]
    fn field_writes_outside_the_module_or_on_other_tuples_pass() {
        // Another module (not below the type's) and a positional field of a value that is not `self`.
        let other = "pub struct Other { n: u64 }\nfn z(o: &mut Other) { o.n = 0; }\n";
        let files = [
            ("engine/src/table.rs", TYPE),
            ("engine/src/other.rs", other),
        ];
        let m = run_with("", &files);
        assert!(m.is_empty(), "{m:?}");
        let m = run_more(
            "fn y(mut p: (u64, u64)) -> u64 { p.0 = 1; p.0 }\nimpl Pos { fn w(&mut self) { self.0 = 0; } }\n",
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("field `0` of `Pos`") && m[0].contains("Pos::w"),
            "{m:?}"
        );
    }

    #[test]
    fn configured_read_methods_pass() {
        let src = format!("{TYPE}impl Table {{ fn show(&self) -> u64 {{ self.n.offset() }} }}\n");
        assert_eq!(run(&src).len(), 1);
        let m = run_with("read_methods = [\"offset\"]", &[(FILE, &src)]);
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn ref_mut_and_destructuring_writes_are_refused() {
        let src = "verus! {\n\
            pub struct Log { n: u64, opt: Option<u64>, out: Vec<u64> }\n\
            impl Log { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n\
            }\n\
            impl Log {\n\
                fn a(&mut self) { let ref mut r = self.n; *r = 0; }\n\
                fn b(&mut self) { if let Some(ref mut x) = self.opt { *x = 1; } }\n\
                fn c(&mut self) { let Log { out, .. } = self; out.clear(); }\n\
                fn d(x: &mut Log) { let Log { out, .. } = x; out.clear(); }\n\
                fn e(&self) -> usize { let Log { out, .. } = self; out.len() }\n\
                fn f(l: Log) -> Vec<u64> { let Log { out, .. } = l; out }\n\
            }\n";
        let m = run(src);
        assert_eq!(m.len(), 4, "{m:#?}");
        for (item, what) in [
            ("Log::a", "field `n` of `Log`"),
            ("Log::b", "field `opt` of `Log`"),
            ("Log::c", "destructured from a mutable place"),
            ("Log::d", "destructured from a mutable place"),
        ] {
            assert!(
                m.iter().any(|x| x.contains(item) && x.contains(what)),
                "{item}: {m:#?}"
            );
        }
    }

    #[test]
    fn enum_variant_writes_through_match_are_refused() {
        let m = run_more(
            "impl Kind { fn zero(&mut self) { match self { Kind::Leaf(n) => *n = 0, Kind::Empty => {} } } }\n\
             fn peek(k: &Kind) -> u64 { match k { Kind::Leaf(n) => *n, Kind::Empty => 0 } }\n",
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("`Kind` (which has a type invariant) is destructured")
                && m[0].contains("Kind::zero"),
            "{m:?}"
        );
    }

    #[test]
    fn positional_fields_on_a_parameter_of_the_type_are_refused() {
        let m = run_more("fn v(p: &mut Pos) { p.0 = 0; }\nfn u(mut q: (u64, u64)) { q.0 = 1; }\n");
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].contains("field `0` of `Pos`") && m[0].contains("in `v`"),
            "{m:?}"
        );
    }

    #[test]
    fn macro_bodies_using_self_or_a_field_fail_closed() {
        let m = run(&format!(
            "{TYPE}macro_rules! lit {{ () => {{ Self {{ n: 0 }} }} }}\n\
             macro_rules! zap {{ ($s:expr) => {{ $s.n = 0 }} }}\n\
             macro_rules! fine {{ ($s:expr) => {{ $s + 1 }} }}\n\
             verus! {{\nmacro_rules! inside {{ () => {{ Table {{ n: 0 }} }} }}\n}}\n"
        ));
        assert_eq!(m.len(), 3, "{m:#?}");
        assert!(
            m.iter()
                .any(|x| x.contains("uses `Self` in the module of `Table`")),
            "{m:#?}"
        );
        assert!(
            m.iter().any(|x| x.contains("names field `n` of `Table`")),
            "{m:#?}"
        );
        assert!(m.iter().any(|x| x.contains("names `Table`")), "{m:#?}");
    }

    #[test]
    fn cfg_attr_derives_and_external_bodies_count() {
        let src = "verus! {\n#[cfg_attr(feature = \"x\", derive(Default))]\npub struct Table { n: u64 }\n\
                   impl Table { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n\
                   #[cfg_attr(verus_keep_ghost, verifier::external_body)]\n\
                   pub fn mint() -> Table { Table { n: 0 } }\n}\n";
        let m = run(src);
        assert_eq!(m.len(), 2, "{m:#?}");
        assert!(m.iter().any(|x| x.contains("derives `Default`")), "{m:#?}");
        assert!(m.iter().any(|x| x.contains("built in `mint`")), "{m:#?}");
    }

    #[test]
    fn visible_fields_are_refused() {
        let src = "verus! {\npub struct Table { pub(crate) n: u64, pub(super) m: u64, k: u64 }\n\
                   impl Table { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n}\n";
        let m = run(src);
        assert_eq!(m.len(), 2, "{m:#?}");
        assert!(
            m.iter()
                .all(|x| x.contains("is visible outside its module")),
            "{m:#?}"
        );
    }

    #[test]
    fn into_iter_on_a_field_is_not_read_only() {
        let m = run_more(
            "impl Table { fn drain(&mut self) { for x in self.n.into_iter() { let _ = x; } } }\n",
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("the receiver of `.into_iter()`"), "{m:?}");
    }

    #[test]
    fn generic_field_macros_and_lifetime_receivers_are_refused() {
        let m = run_more(
            "macro_rules! set { ($s:expr, $f:ident, $v:expr) => { $s.$f = $v } }\n\
             macro_rules! zero0 { ($s:expr) => { $s.0 = 0 } }\n\
             macro_rules! span { ($n:expr) => { for i in 0..$n { let _ = i; } } }\n\
             impl Table { fn r<'a>(&'a mut self) { let Table { n } = self; *n = 0; } }\n\
             impl Table { fn s(&'a self) -> u64 { let Table { n } = self; *n } }\n",
        );
        assert_eq!(m.len(), 3, "{m:#?}");
        assert!(
            m.iter()
                .any(|x| x.contains("macro `macro_rules!` reaches a field a macro argument names")),
            "{m:#?}"
        );
        assert!(
            m.iter().any(|x| x.contains("names field `0` of `Pos`")),
            "{m:#?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("destructured from a mutable place") && x.contains("Table::r")),
            "{m:#?}"
        );
    }

    #[test]
    fn mut_self_receivers_are_read_from_the_signature() {
        use super::mut_self_receiver;
        for s in [
            "fnf(&mutself)",
            "fnf<'a>(&'amutself)",
            "fnf(self:&mutSelf)",
            "fnf(self:&'amutSelf,x:u8)",
        ] {
            assert!(mut_self_receiver(s), "{s}");
        }
        for s in [
            "fnf(&self)",
            "fnf(mutself)",
            "fnf(self)",
            "fnf(&'aself)",
            "fnf(self:&Self)",
        ] {
            assert!(!mut_self_receiver(s), "{s}");
        }
    }

    /// Structs declared inside `verus!` with no type invariant: a ghost field, a private field, all fields `pub`.
    const GUARDED: &str = "verus! {\n\
        pub struct Sealed { pub n: u64, pub g: Ghost<int> }\n\
        pub struct Tok { pub id: u64, tracked t: u64 }\n\
        pub struct Keyed { pub n: u64, key: u64 }\n\
        pub struct Open { pub n: u64 }\n\
        impl Keyed { pub fn new(n: u64) -> Keyed { Keyed { n, key: 0 } } }\n\
        }\n";

    #[test]
    fn guarded_fields_judges_plain_constructions_only() {
        let src = format!(
            "{GUARDED}fn a() -> Sealed {{ Sealed {{ n: 0, g: Ghost(0) }} }}\n\
             fn b(t: u64) -> Tok {{ Tok {{ id: 0, t }} }}\n\
             impl Keyed {{ fn c() -> Self {{ Self {{ n: 0, key: 1 }} }} fn d(&mut self) {{ self.key = 2; }} }}\n\
             fn e() -> Open {{ Open {{ n: 0 }} }}\n"
        );
        // Off by default.
        assert!(run(&src).is_empty(), "{:?}", run(&src));
        let m = run_with("guarded_fields = true", &[(FILE, &src)]);
        assert_eq!(m.len(), 3, "{m:#?}");
        assert!(
            m[0].contains(
                "`Sealed` is declared inside `verus!` with a ghost field `g` and is built in `a`"
            ),
            "{m:?}"
        );
        assert!(
            m[1].contains("`Tok` is declared inside `verus!` with a ghost field `t`"),
            "{m:?}"
        );
        assert!(
            m[2].contains(
                "`Keyed` is declared inside `verus!` with a field `key` that is not `pub`"
            ) && m[2].contains("Keyed::c"),
            "{m:?}"
        );
        // The field write `self.key = 2` and the all-`pub` `Open` are not findings.
        assert!(
            !m.iter()
                .any(|x| x.contains("Open") || x.contains("assigned")),
            "{m:?}"
        );
    }

    #[test]
    fn guarded_fields_skips_plain_types() {
        // Declared outside `verus!`: not guarded, whatever its fields.
        let plain = "pub struct Raw { key: u64 }\nfn a() -> Raw { Raw { key: 0 } }\n";
        let m = run_with("guarded_fields = true", &[(FILE, plain)]);
        assert!(m.is_empty(), "{m:?}");
        // Two plain types of one name: neither is judged, so the name is no finding.
        let m = run_with(
            "guarded_fields = true",
            &[(FILE, plain), ("engine/src/other.rs", plain)],
        );
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn a_guarded_name_declared_twice_is_an_error_and_stays_judged() {
        const OTHER: &str = "engine/src/other.rs";
        let twice = "pub struct Keyed { key: u64 }\nfn a() -> Keyed { Keyed { key: 0 } }\n";
        // Whichever declaration comes first, plain or guarded: both are named, and the construction is judged.
        for files in [
            [(FILE, GUARDED), (OTHER, twice)],
            [(FILE, twice), (OTHER, GUARDED)],
        ] {
            let m = run_with("guarded_fields = true", &files);
            assert_eq!(m.len(), 3, "{m:#?}");
            for file in [FILE, OTHER] {
                assert!(
                    m.iter().any(|x| x.starts_with(file)
                        && x.contains("`Keyed` is declared 2 times in its crate")
                        && x.contains(FILE)
                        && x.contains(OTHER)),
                    "{file}: {m:#?}"
                );
            }
            assert!(m.iter().any(|x| x.contains("is built in `a`")), "{m:#?}");
        }
        // Without the option no such struct is judged.
        let m = run_with("", &[(FILE, GUARDED), (OTHER, twice)]);
        assert!(m.is_empty(), "{m:?}");
        // No `allow` entry covers the name: neither one for the function nor one for code outside a function.
        let cfg = format!(
            "guarded_fields = true\nallow = [{{ file = \"{OTHER}\", item = \"a\", count = 1 }}, \
             {{ file = \"{OTHER}\", item = \"\", count = 1 }}]"
        );
        let m = run_with(&cfg, &[(FILE, GUARDED), (OTHER, twice)]);
        let named = m.iter().filter(|x| x.contains("declared 2 times"));
        assert_eq!(named.count(), 2, "{m:#?}");
    }

    #[test]
    fn a_type_with_an_invariant_declared_twice_is_an_error() {
        let other = "pub struct Table { m: u64 }\n";
        let m = run_with("", &[(FILE, TYPE), ("engine/src/other.rs", other)]);
        assert_eq!(m.len(), 2, "{m:#?}");
        assert!(
            m.iter()
                .all(|x| x.contains("`Table` is declared 2 times in its crate")),
            "{m:#?}"
        );
    }

    #[test]
    fn a_name_repeated_in_test_code_or_another_crate_is_not_a_repeat() {
        let test = "#[cfg(test)]\nmod tests { struct Keyed { key: u64 } }\n";
        let plain = "pub struct Keyed { key: u64 }\n";
        let m = run_with(
            "guarded_fields = true",
            &[
                ("engine/src/a_first.rs", test),
                (FILE, GUARDED),
                ("other/src/table.rs", plain),
            ],
        );
        assert!(m.is_empty(), "{m:#?}");
    }

    #[test]
    fn guarded_fields_counts_unchecked_functions_and_the_ratchet() {
        let src = format!(
            "{GUARDED}verus! {{\n\
             #[verifier::external_body]\n\
             fn a() -> Keyed {{ Keyed {{ n: 0, key: 1 }} }}\n\
             fn b() -> Keyed {{ Keyed {{ n: 0, key: 1 }} }}\n\
             }}\n"
        );
        let m = run_with("guarded_fields = true", &[(FILE, &src)]);
        assert_eq!(m.len(), 1, "{m:#?}");
        assert!(m[0].contains("in `a`"), "{m:?}");
        let cfg = format!(
            "guarded_fields = true\nallow = [{{ file = \"{FILE}\", item = \"a\", count = 1 }}]"
        );
        let m = run_with(&cfg, &[(FILE, &src)]);
        assert!(m.is_empty(), "{m:?}");
    }
}
