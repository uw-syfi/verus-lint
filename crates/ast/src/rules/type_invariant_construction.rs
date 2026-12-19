//! `type_invariant_construction`: a value of a type with a type invariant is built only where Verus checks the
//! invariant.
//!
//! Verus checks a `#[verifier::type_invariant]` at each construction of the type inside a `verus!` body it verifies.
//! Plain Rust in the same module, outside `verus!` or in the body of a function Verus does not check (one marked
//! with an `unchecked_fn_attrs` attribute, default `verifier::external_body` and `verifier::external`), can build the
//! type from its private fields and skip the invariant: an unverified mint of every fact the invariant states.
//!
//! The rule finds the types by their own declarations: every type `T` with an inherent `impl T` holding a function
//! marked with one of `type_invariant_attrs` (default `verifier::type_invariant`), in any file of the workspace, not
//! only the included ones. A construction of `T` in an included file of the same crate is a finding when it is
//! unchecked:
//!
//! * a struct expression `T { .. }` (also through a `use .. as` rename or a `type` alias whose target names `T`),
//!   or `Self { .. }` inside a function of an `impl T`;
//! * a tuple-struct or unit-struct path used as a callee or value, `T(..)`, `T`, `Self(..)`;
//! * for an enum `T`, a variant `T::V { .. }`, `T::V(..)`, `T::V` or `Self::V`, with `V` capitalized.
//!
//! The comma-separated expression arguments of a macro call count (`vec![T { .. }]`). Fields are private to their
//! module, so a construction in another crate does not compile; a type of the same name in another crate is a
//! different type and is not judged. Not seen: a variant imported by a glob (`use E::*; V(..)`), a construction
//! written inside a `macro_rules!` body, and a construction through a generic `Default` or `From`.
//!
//! * `allow`: `[{ file, item, count }]`, a downward-only ratchet. Function `item` (`name`, or `Type::name` for a
//!   method) of `file` may hold exactly `count` unchecked constructions. More is a finding at each of them, so the
//!   ratchet never grows; fewer, or an entry whose function holds none, is a finding at the file's first line
//!   (lower `count`, or delete the entry).
//!
//! ```toml
//! [ast.rules.type-invariant-construction]
//! kind = "type_invariant_construction"
//! exclude = ["core/tcb/**"]
//! allow = [{ file = "src/reader.rs", item = "Table::read", count = 1 }]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ConstructionInfo, FnInfo, ParsedFile, TypeKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "type_invariant_construction";
/// One-line summary.
pub const SUMMARY: &str = "a type with a type invariant is built only inside verus! code Verus checks (downward-only per-function ratchet)";

fn default_inv() -> Vec<String> {
    vec!["verifier::type_invariant".to_string()]
}
fn default_unchecked() -> Vec<String> {
    vec![
        "verifier::external_body".to_string(),
        "verifier::external".to_string(),
    ]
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
    allow: Vec<Allow>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

/// A type with a type invariant: its crate and its name.
type InvType<'a> = (Option<usize>, &'a str);

/// The innermost function whose body holds `(line, col)`.
fn enclosing(f: &ParsedFile, at: (u32, u32)) -> Option<&FnInfo> {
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

/// One unchecked construction: the function it is in, the type and where.
struct Site<'a> {
    item: String,
    ty: &'a str,
    c: &'a ConstructionInfo,
}

impl Rule {
    /// Every type with a type invariant, over the whole workspace; for each, whether it is an enum.
    fn types<'a>(&self, ctx: &WorkspaceCtx<'a>) -> BTreeMap<InvType<'a>, bool> {
        let mut inv: BTreeSet<InvType<'a>> = BTreeSet::new();
        let mut enums: BTreeSet<InvType<'a>> = BTreeSet::new();
        let ws = ctx.ws;
        for f in &ws.files {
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
            for t in f.types.iter().filter(|t| t.kind == TypeKind::Enum) {
                enums.insert((f.crate_index, &t.name));
            }
        }
        inv.into_iter().map(|k| (k, enums.contains(&k))).collect()
    }

    /// The unchecked constructions of a type with a type invariant in `f`.
    fn sites<'a>(&self, f: &'a ParsedFile, types: &BTreeMap<InvType<'a>, bool>) -> Vec<Site<'a>> {
        // Local names that stand for another type: `use a::T as U` and `type U = .. T ..`.
        let mut names: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for r in &f.use_renames {
            names.entry(&r.rename).or_default().push(&r.name);
        }
        for a in &f.type_aliases {
            names
                .entry(&a.name)
                .or_default()
                .extend(a.target_idents.iter().map(String::as_str));
        }
        let lookup = |name: &'a str, enum_: bool| -> Option<&'a str> {
            std::iter::once(name)
                .chain(names.get(name).into_iter().flatten().copied())
                .find_map(|n| {
                    types
                        .get_key_value(&(f.crate_index, n))
                        .filter(|(_, e)| **e == enum_)
                        .map(|((_, t), _)| *t)
                })
        };
        let mut out = Vec::new();
        for c in &f.constructions {
            let func = enclosing(f, (c.line, c.col));
            let checked = c.in_verus
                && !func.is_some_and(|g| {
                    g.attrs
                        .iter()
                        .any(|a| self.0.unchecked_fn_attrs.contains(a))
                });
            if checked {
                continue;
            }
            let segs: Vec<&'a str> = c.path.split("::").collect();
            let resolve = |s: &'a str| -> Option<&'a str> {
                if s == "Self" {
                    func.and_then(|g| g.impl_self.as_deref())
                } else {
                    Some(s)
                }
            };
            let n = segs.len();
            // A struct: the last segment names it. An enum: the one before a capitalized variant.
            let as_struct = segs
                .last()
                .copied()
                .and_then(resolve)
                .and_then(|s| lookup(s, false));
            let as_enum = (n >= 2 && segs[n - 1].starts_with(|ch: char| ch.is_ascii_uppercase()))
                .then(|| resolve(segs[n - 2]))
                .flatten()
                .and_then(|s| lookup(s, true));
            if let Some(ty) = as_struct.or(as_enum) {
                out.push(Site {
                    item: item_key(func),
                    ty,
                    c,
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
        let types = self.types(ctx);
        if types.is_empty() {
            return;
        }
        let help = "build it inside `verus!` in a function Verus checks (a constructor whose ensures the invariant \
                    holds), so Verus proves the invariant at the construction";
        for f in ctx.files() {
            let sites = self.sites(f, &types);
            let mut by_item: BTreeMap<&str, Vec<&Site<'_>>> = BTreeMap::new();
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
                                "allow entry `{}` allows {} unchecked construction(s), but the function holds {n}",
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
                        " ({} such constructions{at}, its allow entry allows {allowed})",
                        list.len()
                    )
                };
                for s in list {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            s.c.line,
                            s.c.col,
                            format!(
                                "`{}` has a type invariant and is built{at} where Verus does not check it{over}",
                                s.ty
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
}
