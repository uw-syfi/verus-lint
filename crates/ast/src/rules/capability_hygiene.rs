//! `capability_hygiene`: a capability can be neither forged nor duplicated.
//!
//! A struct is a *capability* when an inherent `impl` of it in the same crate has a function
//! with one of `type_invariant_attrs` (default `verifier::type_invariant`), or when one of its
//! fields holds a `tracked_types` type inside one of `tracked_wrappers` (default `Tracked`):
//! `Tracked<DevWritePerm>`, `Tracked<Option<HostPerm>>`, or a field declared `tracked p: HostPerm`. A `tracked_types` type of the workspace (a struct or an enum)
//! is itself a capability, whatever it holds. A capability has no `pub` field (a caller could build or edit one
//! without the invariant) and neither derives nor implements any of `forbid_traits` (default `Copy`, `Clone`,
//! `Default`: a copy duplicates the authority, a default forges it). `exempt` names shared-read tokens that may be
//! copied by design.
//!
//! With `open_carriers = true` (default false) a struct that only carries a listed type, and has no type invariant,
//! may have `pub` fields: a caller must hold the capability it carries to build one. It is still never copied.
//!
//! Two kinds of struct carry no authority, so copying one keeps its invariant and grants
//! nothing:
//!
//! * a *plain value*: every field is one of `scalars` (the primitive integers, `bool`, `char`,
//!   `f32`, `f64`), the struct's own type parameter, one of `ghost_wrappers` (default `Ghost`)
//!   of any type, an array `[T; N]` whose element is itself one of these (recursively: nested
//!   arrays and arrays of `Ghost<_>` follow the same rule), or a plain value. It may also implement `value_traits` (default `Copy`,
//!   `Clone`). A ghost field is spec-only and erased, so copying it copies no authority; a
//!   tracked permission inside it (`Ghost<Tracked<DevWritePerm>>`) still makes a capability.
//! * an *owned value*: every field is a plain item, an owned value, or one of `owned_containers`
//!   (default `Vec`) of such an item. It may also implement `owned_traits` (default `Clone`).
//!
//! A field of any other shape (a reference, a pointer, a path, an array of anything else, a
//! tuple, `Option`, `Tracked`) makes neither. Plainness is decided over every included file, by struct
//! name; a name defined twice with different fields, a struct with no field and a struct with a
//! lifetime or const parameter are not plain. A struct holding a tracked capability field is
//! never plain or owned, and neither is a listed type.
//!
//! `ghost_state_listed` globs files in which nothing that holds ghost state goes unlisted: a `pub` struct there with a
//! `ghost` or `tracked` field (or one of type `Ghost<..>` or `Tracked<..>`) that is not `pub` is named in
//! `tracked_types` or `exempt`. Such a type is how a trusted crate hands out authority, so a new one is a decision,
//! not an omission.
//!
//! ```toml
//! [ast.rules.capability-hygiene]
//! kind = "capability_hygiene"
//! tracked_types = ["DevWritePerm", "HostPerm"]
//! exempt = ["DevReadShare"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{TypeDef, TypeKind, TypeTree};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::Result;
use globset::GlobSet;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "capability_hygiene";
/// One-line summary.
pub const SUMMARY: &str = "capability structs (type invariant or tracked permission) have no pub fields and are not Copy, Clone or Default";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("tracked_types", NameKind::Type),
    NameParam::new("exempt", NameKind::Type),
];

fn strings(v: &[&str]) -> Vec<String> {
    v.iter().map(ToString::to_string).collect()
}
fn default_inv() -> Vec<String> {
    strings(&["verifier::type_invariant"])
}
fn default_wrappers() -> Vec<String> {
    strings(&["Tracked"])
}
fn default_forbid() -> Vec<String> {
    strings(&["Copy", "Clone", "Default"])
}
fn default_value() -> Vec<String> {
    strings(&["Copy", "Clone"])
}
fn default_owned() -> Vec<String> {
    strings(&["Clone"])
}
fn default_ghost() -> Vec<String> {
    strings(&["Ghost"])
}
fn default_containers() -> Vec<String> {
    strings(&["Vec"])
}
fn default_scalars() -> Vec<String> {
    strings(&[
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
        "bool", "char", "f32", "f64",
    ])
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_inv")]
    type_invariant_attrs: Vec<String>,
    #[serde(default = "default_wrappers")]
    tracked_wrappers: Vec<String>,
    #[serde(default)]
    tracked_types: Vec<String>,
    #[serde(default)]
    exempt: Vec<String>,
    #[serde(default)]
    ghost_state_listed: Vec<String>,
    #[serde(default)]
    open_carriers: bool,
    #[serde(default = "default_forbid")]
    forbid_traits: Vec<String>,
    #[serde(default = "default_value")]
    value_traits: Vec<String>,
    #[serde(default = "default_owned")]
    owned_traits: Vec<String>,
    #[serde(default = "default_containers")]
    owned_containers: Vec<String>,
    #[serde(default = "default_ghost")]
    ghost_wrappers: Vec<String>,
    #[serde(default = "default_scalars")]
    scalars: Vec<String>,
}

struct Rule(Params, GlobSet);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let listed = globset(&p.ghost_state_listed)?;
    Ok(Box::new(Rule(p, listed)))
}

/// One field's shape, as plainness reads it.
/// A trait derived or implemented for a struct: trait, line, column, file.
type TraitAt<'a> = (&'a str, u32, u32, &'a str);

#[derive(Debug, Clone, PartialEq, Eq)]
enum Shape {
    /// The struct's own type parameter.
    Param,
    /// One identifier (a scalar or a struct name).
    Ident(String),
    /// An owned container of a parameter or one identifier.
    Container(Box<Self>),
    /// A ghost wrapper of any type (erased: no runtime data, no authority).
    Ghost,
    /// An array `[T; N]` whose element is a parameter, one identifier, a ghost wrapper or an array
    /// of those (copied element by element: plain exactly when its element is).
    Array(Box<Self>),
    /// Anything else.
    Other,
}

/// Is `s` a plain item: a parameter, a ghost wrapper, a scalar, a struct in `base` or `found`,
/// or an array of a plain item (recursively)?
fn plain_item(
    s: &Shape,
    scalars: &[String],
    base: &BTreeSet<String>,
    found: &BTreeSet<String>,
) -> bool {
    match s {
        Shape::Param | Shape::Ghost => true,
        Shape::Ident(n) => scalars.contains(n) || base.contains(n) || found.contains(n),
        Shape::Array(inner) => plain_item(inner, scalars, base, found),
        _ => false,
    }
}

impl Rule {
    fn shape(&self, ty: &TypeTree, params: &[String]) -> Shape {
        let item = |t: &TypeTree| match &t.ident {
            Some(n) if t.bare && params.contains(n) => Shape::Param,
            Some(n) if t.bare => Shape::Ident(n.clone()),
            _ => Shape::Other,
        };
        if let Some(g) = &ty.ident
            && self.0.ghost_wrappers.contains(g)
            && ty.text.starts_with(&format!("{g}<"))
        {
            return Shape::Ghost;
        }
        if ty.ident.is_none()
            && ty.text.starts_with('[')
            && ty.text.contains(';')
            && let [elem] = ty.children.as_slice()
        {
            return match self.shape(elem, params) {
                Shape::Other | Shape::Container(_) => Shape::Other,
                s => Shape::Array(Box::new(s)),
            };
        }
        if let (Some(c), [arg]) = (&ty.ident, ty.children.as_slice())
            && self.0.owned_containers.contains(c)
            && ty.text.starts_with(&format!("{c}<"))
        {
            return match item(arg) {
                Shape::Other => Shape::Other,
                s => Shape::Container(Box::new(s)),
            };
        }
        item(ty)
    }

    /// Does the type name a tracked capability type?
    fn names_perm(&self, ty: &TypeTree) -> bool {
        let perm = |t: &TypeTree| {
            t.ident
                .as_ref()
                .is_some_and(|p| self.0.tracked_types.contains(p))
        };
        perm(ty) || ty.any_below(&perm)
    }

    /// Does the type hold a tracked capability type inside a tracked wrapper?
    fn tracked_perm(&self, ty: &TypeTree) -> bool {
        let wrapper = |t: &TypeTree| {
            t.ident
                .as_ref()
                .is_some_and(|w| self.0.tracked_wrappers.contains(w))
        };
        let perm = |t: &TypeTree| {
            t.ident
                .as_ref()
                .is_some_and(|p| self.0.tracked_types.contains(p))
        };
        (wrapper(ty) && ty.any_below(&perm))
            || ty.any_below(&|t: &TypeTree| wrapper(t) && t.any_below(&perm))
    }

    /// A `pub` type of a `ghost_state_listed` file with ghost state no caller can name, on neither list.
    fn unlisted(&self, path: &str, t: &TypeDef) -> Option<Diagnostic> {
        let named = |l: &[String]| l.contains(&t.name);
        let field = t.fields.iter().find(|x| x.ghost && !x.public)?;
        if !t.public
            || !self.1.is_match(path)
            || named(&self.0.tracked_types)
            || named(&self.0.exempt)
        {
            return None;
        }
        let shown = field.name.as_deref().unwrap_or("0");
        Some(
            Diagnostic::at(
                path,
                t.line,
                t.col,
                format!(
                    "`{}` holds ghost state (`{shown}`) and is in neither `tracked_types` nor `exempt`",
                    t.name
                ),
            )
            .help("add it to `tracked_types` when it grants something (it is then never copied), else to `exempt`"),
        )
    }

    /// The least fixpoint of structs whose every field is an item (a parameter, a scalar, a
    /// struct in `base` or found so far) or, with `containers`, an owned container of an item.
    fn fixpoint(
        &self,
        defs: &BTreeMap<&str, Option<Vec<Shape>>>,
        base: &BTreeSet<String>,
        containers: bool,
    ) -> BTreeSet<String> {
        let mut found: BTreeSet<String> = BTreeSet::new();
        loop {
            let mut changed = false;
            for (name, fields) in defs {
                let Some(fields) = fields else { continue };
                if fields.is_empty() || found.contains(*name) {
                    continue;
                }
                let item = |s: &Shape| plain_item(s, &self.0.scalars, base, &found);
                let ok = fields.iter().all(|f| match f {
                    Shape::Container(inner) => containers && item(inner),
                    s => item(s),
                });
                if ok {
                    found.insert((*name).to_string());
                    changed = true;
                }
            }
            if !changed {
                return found;
            }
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

    #[allow(
        clippy::too_many_lines,
        reason = "one pass: collect, decide plainness, judge"
    )]
    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        // Struct shapes by name over every included file; a name defined twice differently is
        // not plain.
        let mut defs: BTreeMap<&str, Option<Vec<Shape>>> = BTreeMap::new();
        let mut structs: Vec<(&str, Option<usize>, &TypeDef)> = Vec::new();
        let mut inv: BTreeSet<(Option<usize>, &str)> = BTreeSet::new();
        let mut impls: BTreeMap<(Option<usize>, &str), Vec<TraitAt<'_>>> = BTreeMap::new();
        for f in ctx.files() {
            for t in f.types.iter().filter(|t| t.kind == TypeKind::Enum) {
                if self.0.tracked_types.contains(&t.name) {
                    structs.push((&f.path, f.crate_index, t));
                }
            }
            for t in f.types.iter().filter(|t| t.kind == TypeKind::Struct) {
                out.extend(self.unlisted(&f.path, t));
                let shapes = t.type_params.as_ref().and_then(|ps| {
                    (!t.fields.is_empty())
                        .then(|| t.fields.iter().map(|x| self.shape(&x.tree, ps)).collect())
                });
                defs.entry(&t.name)
                    .and_modify(|d| {
                        if *d != shapes {
                            *d = None;
                        }
                    })
                    .or_insert(shapes);
                structs.push((&f.path, f.crate_index, t));
            }
            for func in &f.fns {
                if func.impl_trait.is_none()
                    && let Some(s) = &func.impl_self
                    && func
                        .attrs
                        .iter()
                        .any(|a| self.0.type_invariant_attrs.contains(a))
                {
                    inv.insert((f.crate_index, s));
                }
            }
            for i in &f.trait_impls {
                if let Some(s) = &i.self_type
                    && self.0.forbid_traits.contains(&i.trait_name)
                {
                    impls.entry((f.crate_index, s)).or_default().push((
                        &i.trait_name,
                        i.line,
                        i.col,
                        &f.path,
                    ));
                }
            }
        }
        let plain = self.fixpoint(&defs, &BTreeSet::new(), false);
        let owned: BTreeSet<String> = plain
            .union(&self.fixpoint(&defs, &plain, true))
            .cloned()
            .collect();
        let help = "a capability is moved, never copied or built from parts: keep fields private, \
                    drop the derive or impl (or make every field a plain value)";
        for (path, krate, t) in structs {
            let carries = t
                .fields
                .iter()
                .any(|x| self.tracked_perm(&x.tree) || (x.tracked && self.names_perm(&x.tree)));
            let listed = self.0.tracked_types.contains(&t.name);
            let tracked = carries || listed;
            let invariant = inv.contains(&(krate, t.name.as_str()));
            if !(tracked || invariant) || self.0.exempt.contains(&t.name) {
                continue;
            }
            let open = self.0.open_carriers && carries && !invariant;
            for (k, fl) in t
                .fields
                .iter()
                .enumerate()
                .filter(|(_, x)| !open && x.public)
            {
                let shown = fl.name.clone().unwrap_or_else(|| k.to_string());
                out.push(
                    Diagnostic::at(
                        path,
                        fl.line,
                        fl.col,
                        format!(
                            "capability struct `{}` must not expose `pub` field `{shown}`",
                            t.name
                        ),
                    )
                    .help(help),
                );
            }
            let copyable = !tracked && plain.contains(&t.name);
            let cloneable = !tracked && owned.contains(&t.name);
            let derived = t
                .derives
                .iter()
                .map(|d| (d.name.as_str(), d.line, d.col, path));
            let explicit = impls
                .get(&(krate, t.name.as_str()))
                .into_iter()
                .flatten()
                .copied();
            for (tr, line, col, at) in derived.chain(explicit) {
                let allowed = (copyable && self.0.value_traits.iter().any(|v| v == tr))
                    || (cloneable && self.0.owned_traits.iter().any(|v| v == tr));
                if self.0.forbid_traits.iter().any(|v| v == tr) && !allowed {
                    out.push(
                        Diagnostic::at(
                            at,
                            line,
                            col,
                            format!(
                                "capability {} `{}` must not implement `{tr}`",
                                t.kind.keyword(),
                                t.name
                            ),
                        )
                        .help(help),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const INST: &str = "tracked_types = [\"DevWritePerm\", \"HostPerm\", \"LaunchPerms\"]\n\
                        exempt = [\"DevReadShare\"]";

    fn run(src: &str) -> Vec<String> {
        check_snippet(
            "capability_hygiene",
            INST,
            &[("core/runtime/src/a.rs", src)],
        )
        .unwrap()
        .into_iter()
        .map(|d| d.message)
        .collect()
    }

    #[test]
    fn clean_capability_struct_passes() {
        let src = "verus! {\npub struct Sealed { inner: u64, pub(crate) meta: u32 }\n\
                   impl Sealed { #[verifier::type_invariant] spec fn inv(self) -> bool { self.inner > 0 } }\n}\n";
        let m = run(src);
        assert!(m.is_empty(), "{m:?}");
    }

    #[test]
    fn a_listed_type_is_itself_a_capability() {
        let src = "verus! {\n#[derive(Clone)]\npub tracked struct LaunchPerms { ghost n: nat }\n\
                   #[derive(Copy)]\npub enum HostPerm { A }\npub struct DevWritePerm { pub n: u64 }\n\
                   #[derive(Clone)]\npub tracked struct DevReadShare { ghost n: nat }\n}\n";
        let m = run(src);
        assert_eq!(m.len(), 3, "{m:?}");
        assert!(
            m.iter()
                .any(|x| x == "capability struct `LaunchPerms` must not implement `Clone`"),
            "{m:?}"
        );
        assert!(
            m.iter()
                .any(|x| x == "capability enum `HostPerm` must not implement `Copy`"),
            "{m:?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("`DevWritePerm` must not expose `pub` field `n`")),
            "{m:?}"
        );
    }

    #[test]
    fn an_open_carrier_may_have_pub_fields_and_is_never_copied() {
        let src = "verus! {\n#[derive(Clone)]\npub struct Held { pub p: Tracked<Seq<&HostPerm>> }\n\
                   pub struct Bound { pub p: Tracked<HostPerm> }\n\
                   impl Bound { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n\
                   #[derive(Copy)]\npub tracked struct Evidence { pub tracked p: HostPerm }\n\
                   pub tracked struct HostPerm { pub ghost n: nat }\n}\n";
        let at = |open: &str| {
            let inst = format!("{INST}\n{open}");
            let d =
                check_snippet("capability_hygiene", &inst, &[("core/a/src/a.rs", src)]).unwrap();
            d.into_iter().map(|d| d.message).collect::<Vec<_>>()
        };
        assert_eq!(at("").len(), 6, "{:?}", at(""));
        assert_eq!(
            at("open_carriers = true"),
            [
                "capability struct `Held` must not implement `Clone`",
                "capability struct `Bound` must not expose `pub` field `p`",
                "capability struct `Evidence` must not implement `Copy`",
                "capability struct `HostPerm` must not expose `pub` field `n`",
            ]
        );
    }

    #[test]
    fn private_ghost_state_is_on_a_list_where_the_rule_asks() {
        let src = "verus! {\npub struct Log { entries: Ghost<nat> }\npub tracked struct Seat { ghost n: nat }\n\
                   pub struct Row { pub n: Ghost<nat> }\nstruct Own { n: Ghost<nat> }\npub struct Plain { n: u64 }\n\
                   pub tracked struct LaunchPerms { ghost n: nat }\npub struct DevReadShare { n: Ghost<nat> }\n}\n";
        let at = |dir: &str| {
            let inst = format!("{INST}\nghost_state_listed = [\"core/tcb/**\"]");
            let file = format!("{dir}/src/lib.rs");
            let d = check_snippet("capability_hygiene", &inst, &[(&file, src)]).unwrap();
            d.into_iter().map(|d| d.message).collect::<Vec<_>>()
        };
        let m = at("core/tcb/a");
        assert_eq!(m.len(), 2, "{m:?}");
        assert!(
            m[0].starts_with("`Log` holds ghost state (`entries`)"),
            "{m:?}"
        );
        assert!(m[1].starts_with("`Seat` holds ghost state (`n`)"), "{m:?}");
        assert_eq!(at("core/runtime"), [""; 0]);
    }

    #[test]
    fn nested_plain_value_may_be_copy() {
        let src = "verus! {\n#[derive(Clone, Copy)]\npub struct PosUsize { n: usize }\n\
                   impl PosUsize { #[verifier::type_invariant] spec fn inv(self) -> bool { self.n > 0 } }\n\
                   #[derive(Clone, Copy)]\npub struct Limits { slots: PosUsize, pages: u64, ratio: f64 }\n\
                   impl Limits { #[verifier::type_invariant] spec fn inv(self) -> bool { self.pages >= 1 } }\n}\n";
        assert!(run(src).is_empty(), "{:?}", run(src));
    }

    #[test]
    fn generic_vec_container_may_be_clone() {
        let src = "verus! {\npub struct Rows<T> { offsets: Vec<usize>, data: Vec<T> }\n\
                   impl<T> Rows<T> { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n\
                   impl<T: Clone> Clone for Rows<T> { fn clone(&self) -> Self { todo!() } }\n";
        assert!(run(src).is_empty(), "{:?}", run(src));
    }

    #[test]
    fn owned_container_is_not_copy() {
        let src = "verus! {\n#[derive(Clone, Copy)]\npub struct Rows<T> { data: Vec<T>, n: usize }\n\
                   impl<T> Rows<T> { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n";
        let m = run(src);
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(m[0].contains("`Copy`"), "{m:?}");
    }

    #[test]
    fn container_of_option_or_tracked_or_borrow_is_not_clone() {
        for body in [
            "cells: Vec<Option<T>>, rows: usize",
            "data: Vec<T>, perm: Tracked<HostPerm>",
            "data: &'a [T]",
        ] {
            let g = if body.contains("'a") {
                "<'a, T>"
            } else {
                "<T>"
            };
            let src = format!(
                "verus! {{\n#[derive(Clone)]\npub struct Cells{g} {{ {body} }}\n\
                 impl{g} Cells{g} {{ #[verifier::type_invariant] spec fn inv(self) -> bool {{ true }} }}\n}}\n"
            );
            let m = run(&src);
            assert!(
                m.iter().any(|x| x.contains("must not implement `Clone`")),
                "{body}: {m:?}"
            );
        }
    }

    #[test]
    fn plain_value_across_files() {
        let d = check_snippet(
            "capability_hygiene",
            INST,
            &[
                ("core/a/count.rs", "pub struct Count { n: usize }\n"),
                (
                    "core/a/lim.rs",
                    "#[derive(Clone, Copy)]\npub struct Lim { c: Count }\n\
                     impl Lim { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n",
                ),
            ],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn array_of_a_capability_struct_is_not_plain() {
        // Nesting does not launder a capability: an array of a struct that holds a tracked
        // permission is not a plain item, so its holder may not be `Copy`.
        let src = "verus! {\npub struct Holder { p: Tracked<HostPerm> }\n\
                   #[derive(Clone, Copy)]\npub struct Table { rows: [Holder; 2], n: u64 }\n\
                   impl Table { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n";
        let m = run(src);
        assert!(
            m.iter().any(|x| x.contains("must not implement `Copy`")),
            "{m:?}"
        );
    }

    #[test]
    fn shared_read_token_exempt() {
        let src = "verus! {\n#[derive(Clone)]\npub tracked struct DevReadShare { r: u64 }\n\
                   impl DevReadShare { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n";
        assert!(run(src).is_empty(), "{:?}", run(src));
    }

    #[test]
    fn scalar_value_type_may_be_copy() {
        let src = "verus! {\n#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]\n\
                   pub struct ByteRange { start: u64, len: u64 }\n\
                   impl ByteRange { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n";
        assert!(run(src).is_empty(), "{:?}", run(src));
        let tuple = src.replace(
            "pub struct ByteRange { start: u64, len: u64 }",
            "pub struct ByteRange(u64, pub(crate) u64);",
        );
        assert!(run(&tuple).is_empty(), "{:?}", run(&tuple));
        // A ghost field is erased: the struct stays a plain value.
        for field in ["start: Ghost<int>", "start: Ghost<Seq<u8>>"] {
            let m = run(&src.replace("len: u64", &format!("len: u64, {field}")));
            assert!(m.is_empty(), "{field}: {m:?}");
        }
        // An array of a scalar is copied element by element: the struct stays a plain value.
        for field in [
            "start: [u64; 2]",
            "start: [u64; 64]",
            "start: [[u64; 2]; 2]",
            "start: [Ghost<int>; 2]",
        ] {
            let m = run(&src.replace("start: u64", field));
            assert!(m.is_empty(), "{field}: {m:?}");
        }
        for field in [
            "start: DevAddr",
            "start: Tracked<DevWritePerm>",
            "start: Ghost<Tracked<DevWritePerm>>",
            "start: Tracked<int>",
            "start: [Tracked<DevWritePerm>; 2]",
            "start: [Tracked<HostPerm>; 4]",
            "start: [[Tracked<HostPerm>; 2]; 2]",
            "start: [DevAddr; 2]",
            "start: [&'static u64; 2]",
        ] {
            let m = run(&src.replace("start: u64", field));
            assert!(
                m.iter().any(|x| x.contains("must not implement `Copy`")),
                "{field}: {m:?}"
            );
        }
        let bad = src
            .replace("Clone, Copy,", "Clone, Copy, Default,")
            .replace("start: u64", "pub start: u64");
        let m = run(&bad);
        assert!(
            m.iter().any(|x| x.contains("must not implement `Default`")),
            "{m:?}"
        );
        assert!(
            m.iter()
                .any(|x| x.contains("must not expose `pub` field `start`")),
            "{m:?}"
        );
    }

    #[test]
    fn rejects_pub_fields_and_forbidden_traits() {
        let cases = [
            (
                "verus! {\npub struct Bad { pub inner: u64 }\nimpl Bad { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n",
                "must not expose `pub` field `inner`",
            ),
            (
                "verus! {\n#[derive(Debug, Clone)]\npub struct Bad { inner: DevAddr }\nimpl Bad { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n",
                "must not implement `Clone`",
            ),
            (
                "verus! {\npub struct Bad { inner: DevAddr }\nimpl Copy for Bad {}\nimpl Bad { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n",
                "must not implement `Copy`",
            ),
            (
                "verus! {\npub struct Inner { v: Vec<u64> }\n#[derive(Clone, Copy)]\npub struct Bad { inner: Inner }\n\
                 impl Bad { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n",
                "must not implement `Copy`",
            ),
            (
                "verus! {\n#[derive(Clone, Copy)]\npub struct Bad<'a> { r: &'a u64 }\n\
                 impl<'a> Bad<'a> { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n}\n",
                "must not implement `Clone`",
            ),
            (
                "verus! {\npub struct Holder { pub p: Tracked<DevWritePerm> }\n}\n",
                "must not expose `pub` field `p`",
            ),
            (
                "verus! {\n#[derive(Default)]\npub struct Holder { p: Tracked<LaunchPerms> }\n}\n",
                "must not implement `Default`",
            ),
            (
                "verus! {\npub struct Holder(pub Tracked<Option<HostPerm>>);\n}\n",
                "must not expose `pub` field `0`",
            ),
        ];
        for (src, want) in cases {
            let m = run(src);
            assert!(m.iter().any(|x| x.contains(want)), "{want}: {m:?}");
        }
    }

    #[test]
    fn invariant_in_another_crate_does_not_count() {
        let d = check_snippet(
            "capability_hygiene",
            INST,
            &[
                (
                    "a/src/lib.rs",
                    "#[derive(Clone)]\npub struct S { v: Vec<Option<u8>> }\n",
                ),
                (
                    "b/src/lib.rs",
                    "impl S { #[verifier::type_invariant] spec fn inv(self) -> bool { true } }\n",
                ),
            ],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
