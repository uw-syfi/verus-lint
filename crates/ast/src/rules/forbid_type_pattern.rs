//! `forbid_type_pattern`: configured types may not appear in public signatures or public struct
//! fields. Use it to require semantic newtypes (`DevAddr`) instead of raw ones (`Map<int, _>`).
//!
//! Judged positions: function parameters and return types (free functions, inherent and trait impl
//! methods, trait method declarations with or without a default body), struct fields (named and
//! positional), enum variant fields, `type` alias targets, and `const`/`static` types. A pattern
//! matches a written type or any type nested in it, through references (`&mut T`), slices, arrays,
//! raw pointers, tuples, generic arguments, `impl`/`dyn` bounds and function pointers.
//!
//! * `patterns`: types, where `_` stands for any one type argument (`ISet<int>`, `Map<int, _>`).
//! * `public_only`: only public functions and fields (default true).
//! * `fields`: also judge struct and enum variant fields (default true).
//! * `names`: judge only parameters and fields with one of these names (default: every one). A name may start
//!   or end with `*` to match any prefix or suffix (`*_id`). Use it for a raw type that is wrong only in some roles,
//!   such as an integer that names an id (`slot: usize`) while an integer length stays fine.
//!   For a `type` alias, `const` or `static` (which have no parameter name), `names` matches the
//!   item's own name.
//! * `positions`: the positions judged, any of `param`, `return`, `field`, `alias`, `const`,
//!   `static` (default: all).
//! * `nested`: also match types nested inside the written type (default true). With `false` only
//!   the whole written type is compared: `u32` then matches `x: u32` but not `x: Vec<u32>`.
//! * `trait_signatures`: a type a trait method's declaration writes is part of that trait's
//!   contract, so its implementers cannot avoid it. With `true`, a matching parameter or return
//!   type is accepted in a method declared in a `trait` body, and in an impl of that trait's method
//!   of the same name whose declaration (in any file of the workspace) has a matching type in the
//!   same position kind (parameter or return). A free function, an inherent method, an impl of a
//!   trait that does not write the type, a field, alias, const or static stays judged (default false).
//! * `accept`: types that match a pattern but are accepted wherever they are written, each one
//!   exact type (`Seq<Seq<Tensor>>`, an interface's own type); a type with an accepted one nested
//!   inside a refused shape (`Seq<Seq<Seq<Tensor>>>`) is still found (default none).
//! * `repeats`: with `N`, a pattern matches only a tuple that has at least `N` members of its type: positions of one
//!   type have no names, and two that change places are no type error. `patterns = ["u64"]`, `repeats = 4` finds
//!   `(u64, u64, bool, u64, u64)` at any depth and passes `(u64, u64)`, `Vec<u64>` and `(u64, u32, u64, u32)`.
//!   `accept` then names whole tuples (default: no count, a pattern matches a type).
//! * `help`: what to use instead.
//!
//! ```toml
//! [ast.rules.semantic-newtypes]
//! kind = "forbid_type_pattern"
//! patterns = ["Map<int, _>"]
//! help = "use the address newtype"
//!
//! [ast.rules.raw-id-param]
//! kind = "forbid_type_pattern"
//! patterns = ["u32", "u64", "usize"]
//! names = ["slot", "group", "*_id"]
//! fields = false
//! help = "use the id newtype"
//!
//! [ast.rules.no-scalar-id-alias]
//! kind = "forbid_type_pattern"
//! patterns = ["u32", "u64", "usize"]
//! names = ["*Id", "*Handle"]
//! positions = ["alias"]
//! nested = false
//! help = "declare a newtype, not an alias"
//!
//! [ast.rules.long-tuple]
//! kind = "forbid_type_pattern"
//! patterns = ["u32", "u64", "usize"]
//! positions = ["field", "alias"]
//! public_only = false
//! repeats = 4
//! help = "declare a struct whose fields say what each number is"
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, SiteKind, TypeSite};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "forbid_type_pattern";
/// One-line summary.
pub const SUMMARY: &str = "configured types may not appear in public signatures";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("patterns", NameKind::Words),
    NameParam::new("accept", NameKind::Words),
    NameParam::new("names", NameKind::Site),
];

const fn yes() -> bool {
    true
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent on/off config keys, read once"
)]
struct Params {
    patterns: Vec<String>,
    /// Types that match a pattern but are accepted wherever they are written (one exact type each,
    /// `_` allowed as in `patterns`): a matching node that is one of these is not a finding.
    #[serde(default)]
    accept: Vec<String>,
    #[serde(default = "yes")]
    public_only: bool,
    #[serde(default = "yes")]
    fields: bool,
    #[serde(default)]
    names: Vec<String>,
    positions: Option<Vec<String>>,
    #[serde(default = "yes")]
    nested: bool,
    #[serde(default)]
    trait_signatures: bool,
    repeats: Option<usize>,
    help: Option<String>,
}

/// A trait method position whose declaration writes pattern `.3`: (trait, method, kind, pattern).
type DeclKey = (String, String, SiteKind, usize);

struct Rule {
    p: Params,
    pats: Vec<String>,
    accepts: Vec<String>,
    positions: Vec<SiteKind>,
    /// With `trait_signatures`: the declared positions of the workspace, built once.
    declared: std::sync::OnceLock<std::collections::BTreeSet<DeclKey>>,
}

const POSITIONS: [(&str, SiteKind); 6] = [
    ("param", SiteKind::Param),
    ("return", SiteKind::Return),
    ("field", SiteKind::Field),
    ("alias", SiteKind::Alias),
    ("const", SiteKind::Const),
    ("static", SiteKind::Static),
];

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or no pattern.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.patterns.is_empty() {
        bail!("rule `{ID}`: `patterns` is empty");
    }
    if p.repeats.is_some_and(|n| n < 2) {
        bail!("rule `{ID}`: `repeats` counts the members of a tuple and is at least 2");
    }
    let pats = p
        .patterns
        .iter()
        .map(|s| s.split_whitespace().collect())
        .collect();
    let positions = match &p.positions {
        None => POSITIONS.iter().map(|x| x.1).collect(),
        Some(v) => v
            .iter()
            .map(|n| {
                POSITIONS
                    .iter()
                    .find(|x| x.0 == n)
                    .map(|x| x.1)
                    .ok_or_else(|| anyhow::anyhow!("rule `{ID}`: unknown position `{n}` (positions: param, return, field, alias, const, static)"))
            })
            .collect::<Result<_>>()?,
    };
    let accepts = p
        .accept
        .iter()
        .map(|s| s.split_whitespace().collect())
        .collect();
    Ok(Box::new(Rule {
        p,
        pats,
        accepts,
        positions,
        declared: std::sync::OnceLock::new(),
    }))
}

/// Does `name` match name pattern `pat` (exact, or `*` at either end standing for any prefix or suffix)?
#[must_use]
pub fn name_matches(name: &str, pat: &str) -> bool {
    match (pat.strip_prefix('*'), pat.strip_suffix('*')) {
        (Some(rest), _) if rest.ends_with('*') => name.contains(&rest[..rest.len() - 1]),
        (Some(suffix), _) => name.ends_with(suffix),
        (None, Some(prefix)) => name.starts_with(prefix),
        (None, None) => name == pat,
    }
}

impl Rule {
    /// Is a parameter or field named `name` (`None`: not a plain identifier) judged?
    fn judges(&self, name: Option<&str>) -> bool {
        self.p.names.is_empty()
            || name.is_some_and(|n| self.p.names.iter().any(|p| name_matches(n, p)))
    }
}

/// Is compact type text `ty` (one whole type, see [`crate::parse::type_nodes`]) exactly the
/// compact pattern `pat`, `_` matching one balanced type?
#[must_use]
pub fn type_matches(ty: &str, pat: &str) -> bool {
    match_at(ty.as_bytes(), 0, pat.as_bytes()) == Some(ty.len())
}

/// The members of the compact type text `ty` when it is a tuple, none otherwise.
fn tuple_members(ty: &str) -> Vec<&str> {
    let Some(inner) = ty.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else {
        return Vec::new();
    };
    let (mut depth, mut start, mut out) = (0i32, 0, Vec::new());
    let mut before = ' ';
    for (i, c) in inner.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' if before == '-' => {} // the arrow of a function type closes nothing
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        before = c;
    }
    out.push(&inner[start..]);
    out.retain(|m| !m.is_empty());
    out
}

const fn match_at(t: &[u8], mut i: usize, p: &[u8]) -> Option<usize> {
    let mut j = 0;
    while j < p.len() {
        let wild = p[j] == b'_'
            && (j == 0 || !(p[j - 1].is_ascii_alphanumeric() || p[j - 1] == b'_'))
            && (j + 1 == p.len() || !(p[j + 1].is_ascii_alphanumeric() || p[j + 1] == b'_'));
        if wild {
            // one balanced type: up to a `,` or closing bracket at depth 0
            let mut depth = 0i32;
            let start = i;
            while i < t.len() {
                match t[i] {
                    b'<' | b'(' | b'[' => depth += 1,
                    b'>' | b')' | b']' | b',' if depth == 0 => break,
                    b'>' | b')' | b']' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            if i == start {
                return None;
            }
        } else {
            if i >= t.len() || t[i] != p[j] {
                return None;
            }
            i += 1;
        }
        j += 1;
    }
    Some(i)
}

impl Rule {
    /// The nodes of `site` the rule compares.
    fn nodes<'s>(&self, site: &'s TypeSite) -> &'s [String] {
        if self.p.nested {
            &site.nodes[..]
        } else {
            &site.nodes[..site.nodes.len().min(1)]
        }
    }

    /// Does the type `node` match the compact pattern `pat`: itself, or with `repeats` as a tuple with that many
    /// members that do?
    fn hits(&self, node: &str, pat: &str) -> bool {
        self.p.repeats.map_or_else(
            || type_matches(node, pat),
            |n| {
                tuple_members(node)
                    .iter()
                    .filter(|m| type_matches(m, pat))
                    .count()
                    >= n
            },
        )
    }

    /// With `trait_signatures`: `site` writes pattern `k` as part of a trait method's contract.
    fn trait_contract(&self, site: &TypeSite, k: usize, ctx: &WorkspaceCtx<'_>) -> bool {
        let Some(tr) = &site.of_trait else {
            return false;
        };
        if site.in_trait_decl {
            return true;
        }
        let declared = self.declared.get_or_init(|| {
            ctx.ws
                .files
                .iter()
                .flat_map(|f| &f.type_sites)
                .filter(|d| d.in_trait_decl)
                .flat_map(|d| {
                    self.pats
                        .iter()
                        .enumerate()
                        .filter(|(_, pat)| self.nodes(d).iter().any(|n| self.hits(n, pat)))
                        .map(|(j, _)| {
                            (
                                d.of_trait.clone().unwrap_or_default(),
                                d.owner.clone(),
                                d.kind,
                                j,
                            )
                        })
                })
                .collect()
        });
        declared.contains(&(tr.clone(), site.owner.clone(), site.kind, k))
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> crate::registry::Scope {
        if self.p.trait_signatures {
            crate::registry::Scope::Workspace
        } else {
            crate::registry::Scope::File
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let help = self
            .p
            .help
            .as_deref()
            .unwrap_or("use a named type that says what the value means");
        for site in &f.type_sites {
            // An alias, const or static has no parameter name: `names` matches the item.
            let name = match site.kind {
                SiteKind::Alias | SiteKind::Const | SiteKind::Static => Some(site.owner.as_str()),
                _ => site.name.as_deref(),
            };
            let judged = (!self.p.public_only || site.public)
                && (self.p.fields || site.kind != SiteKind::Field)
                && self.positions.contains(&site.kind)
                && self.judges(name);
            if !judged {
                continue;
            }
            let nodes = self.nodes(site);
            for (k, (pat, shown)) in self.pats.iter().zip(&self.p.patterns).enumerate() {
                if nodes
                    .iter()
                    .any(|n| self.hits(n, pat) && !self.accepts.iter().any(|a| type_matches(n, a)))
                    && !(self.p.trait_signatures && self.trait_contract(site, k, ctx))
                {
                    let msg = self.p.repeats.map_or_else(
                        || format!("`{shown}` in {}", what(site)),
                        |n| {
                            format!(
                                "a tuple with {n} or more members `{shown}` in {}",
                                what(site)
                            )
                        },
                    );
                    out.push(Diagnostic::at(&f.path, site.line, site.col, msg).help(help));
                }
            }
        }
    }
}

/// Where a site is, for the message.
fn what(s: &TypeSite) -> String {
    let o = &s.owner;
    match s.kind {
        SiteKind::Param => format!("the signature of `{o}`"),
        SiteKind::Return => format!("the return type of `{o}`"),
        SiteKind::Field => match (&s.name, s.index) {
            (Some(n), _) => format!("field `{o}::{n}`"),
            (None, Some(i)) => format!("field `{o}::{i}`"),
            (None, None) => format!("a field of `{o}`"),
        },
        SiteKind::Alias => format!("type alias `{o}`"),
        SiteKind::Const => format!("const `{o}`"),
        SiteKind::Static => format!("static `{o}`"),
    }
}

#[cfg(test)]
mod tests {
    use super::{name_matches, type_matches};
    use crate::check_snippet;
    use crate::parse::type_nodes;

    fn nodes(ty: &str) -> Vec<String> {
        type_nodes(&verus_syn::parse_str(ty).unwrap())
    }

    const NESTED: &str =
        "patterns = [\"Seq<Seq<_>>\"]\npublic_only = false\ntrait_signatures = true";

    fn lines(files: &[(&str, &str)]) -> Vec<String> {
        check_snippet("forbid_type_pattern", NESTED, files)
            .unwrap()
            .into_iter()
            .map(|d| format!("{}:{}", d.file.unwrap_or_default(), d.line))
            .collect()
    }

    /// A trait's own signature writes the nested type: the declaration and an impl of the same
    /// method in another file pass; a helper in the impl's crate, an inherent method, an impl of
    /// another trait's method and a field stay refused.
    #[test]
    fn trait_signatures_accept_only_the_trait_contract() {
        let decl = "verus! {\npub trait OpSpec {\n    spec fn exact(inputs: Seq<Seq<int>>) -> Seq<int>;\n}\n}\n";
        let imp = "verus! {\nstruct Dense;\nimpl OpSpec for Dense {\n    spec fn exact(inputs: Seq<Seq<int>>) -> Seq<int> { inputs[0] }\n}\n\
                   spec fn helper(xs: Seq<Seq<int>>) -> int { 0 }\n\
                   impl Dense {\n    spec fn own(xs: Seq<Seq<int>>) -> int { 0 }\n}\n\
                   trait Other {\n    spec fn g(x: int) -> int;\n}\n\
                   impl Other for Dense {\n    spec fn g(x: int) -> int { 0 }\n}\n\
                   impl OpSpec for Seq<int> {\n    spec fn exact(inputs: Seq<Seq<int>>) -> Seq<int> { inputs[0] }\n}\n\
                   struct Rows {\n    rows: Seq<Seq<int>>,\n}\n}\n";
        let d = lines(&[("core/src/lib.rs", decl), ("ops/src/lib.rs", imp)]);
        // helper (line 6), the inherent method (line 8) and the field (line 20) are refused
        assert_eq!(
            d,
            ["ops/src/lib.rs:6", "ops/src/lib.rs:8", "ops/src/lib.rs:20"],
            "{d:?}"
        );
    }

    #[test]
    fn an_accepted_type_passes_anywhere_and_others_stay_found() {
        let cfg =
            "patterns = [\"Seq<Seq<_>>\"]\npublic_only = false\naccept = [\"Seq<Seq<Tensor>>\"]";
        let src = "verus! {\nspec fn a(x: Seq<Seq<Tensor>>) -> int { 0 }\nspec fn b(x: Seq<Seq<u32>>) -> int { 0 }\n\
                   spec fn c(x: Seq<Seq<Seq<Tensor>>>) -> int { 0 }\nspec fn d(x: Ghost<Seq<Seq<Tensor>>>) -> int { 0 }\n}\n";
        let d: Vec<u32> = check_snippet("forbid_type_pattern", cfg, &[("a/src/lib.rs", src)])
            .unwrap()
            .into_iter()
            .map(|d| d.line)
            .collect();
        assert_eq!(
            d,
            [3, 4],
            "b (Seq<Seq<u32>>) and c (a refused shape around the accepted one) are found"
        );
    }

    #[test]
    fn an_impl_of_a_method_whose_declaration_lacks_the_type_is_refused() {
        let decl = "verus! {\npub trait Codec {\n    spec fn decode(b: Seq<int>) -> int;\n}\n}\n";
        let imp = "verus! {\nstruct C;\nimpl Codec for C {\n    spec fn decode(b: Seq<Seq<int>>) -> int { 0 }\n}\n}\n";
        assert_eq!(
            lines(&[("core/src/lib.rs", decl), ("f/src/lib.rs", imp)]),
            ["f/src/lib.rs:4"]
        );
    }

    #[test]
    fn without_trait_signatures_the_declaration_and_impl_are_refused() {
        let src = "verus! {\npub trait OpSpec {\n    spec fn exact(i: Seq<Seq<int>>) -> int;\n}\nstruct D;\nimpl OpSpec for D {\n    spec fn exact(i: Seq<Seq<int>>) -> int { 0 }\n}\n}\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"Seq<Seq<_>>\"]\npublic_only = false",
            &[("a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn repeats_counts_the_members_of_one_type_in_one_tuple() {
        let inst = "patterns = [\"u64\", \"int\", \"Option<_>\"]\npublic_only = false\nrepeats = 4";
        let src = "type Use = (u64, u64, Option<u64>, u64, u64);\n\
                   verus! { spec fn at(w: Seq<(int, int, int, int)>) -> bool { true } }\n\
                   struct S { inner: (bool, (u64, u64, u64, u64)) }\n\
                   fn four() -> (Option<u8>, Option<u16>, Option<u8>, Option<u8>) { todo!() }\n\
                   type Three = (u64, u64, u64);\n\
                   type Mixed = (u64, u32, u64, u32, u64);\n\
                   type Apart = ((u64, u64), (u64, u64));\n\
                   type Call = (fn(u64, u64) -> u64, u64, u64, u64);\n\
                   type After = (fn(u8) -> u64, u64, u64, u64, u64);\n\
                   type Listed = Vec<u64>;\n\
                   fn many(a: u64, b: u64, c: u64, d: u64) {}\n";
        let files = [("a/src/lib.rs", src)];
        let d = check_snippet("forbid_type_pattern", inst, &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 3, 4, 9], "{d:#?}");
        assert!(
            d[0].message
                .contains("4 or more members `u64` in type alias `Use`"),
            "{d:#?}"
        );
        let accepted = format!("{inst}\naccept = [\"(int,int,int,int)\"]");
        let d = check_snippet("forbid_type_pattern", &accepted, &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 3, 4, 9], "an accepted tuple passes: {d:#?}");
        let one = inst.replace("repeats = 4", "repeats = 1");
        assert!(check_snippet("forbid_type_pattern", &one, &files).is_err());
    }

    /// Ported from coral's `no-scalar-id-alias` check: a `pub type` alias whose name says it is
    /// an id and whose whole target is a bare integer is refused; private, restricted,
    /// container-wrapped and differently named aliases pass, and so do parameters and fields.
    #[test]
    fn scalar_id_aliases() {
        let inst = "patterns = [\"u8\", \"u16\", \"u32\", \"u64\", \"usize\", \"i64\"]\n\
                    names = [\"*Id\", \"*Handle\", \"*Ptr\", \"*Rank\", \"*Slot\"]\n\
                    positions = [\"alias\"]\nnested = false";
        let src = "pub type FooId = u64;\n\
                   pub type DevPtr = usize;\n\
                   verus! { pub type PeerRank = u32; }\n\
                   type PrivateId = u64;\n\
                   pub(crate) type CrateId = u64;\n\
                   pub type ListId = Vec<u64>;\n\
                   pub type Count = u64;\n\
                   pub type NewId = SegId;\n\
                   pub fn f(SegId: u64) -> u64 { 0 }\n\
                   pub struct S { pub SlotId: u32 }\n\
                   pub const MaxId: u64 = 0;\n";
        let d = check_snippet(
            "forbid_type_pattern",
            inst,
            &[("engines/demo/src/ids.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 3], "{d:#?}");
        assert!(d[0].message.contains("type alias `FooId`"), "{d:#?}");
        // Negative controls: nested types match without `nested = false`; every position is
        // judged without `positions`, and `names` matches a const by its own name.
        let d = check_snippet(
            "forbid_type_pattern",
            &inst.replace("nested = false", "nested = true"),
            &[("engines/demo/src/ids.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 3, 6], "{d:#?}");
        let d = check_snippet(
            "forbid_type_pattern",
            &inst.replace("positions = [\"alias\"]", ""),
            &[("engines/demo/src/ids.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 3, 9, 10, 11], "{d:#?}");
        assert!(
            check_snippet(
                "forbid_type_pattern",
                "patterns = [\"u8\"]\npositions = [\"arg\"]",
                &[]
            )
            .is_err()
        );
    }

    /// The walk reaches the type behind every wrapper; the whole-node match keeps `&mut Vec` from
    /// reading as one word `&mutVec`.
    #[test]
    fn walk_reaches_nested_types() {
        let hit = |ty: &str, pat: &str| nodes(ty).iter().any(|n| type_matches(n, pat));
        assert!(hit("Option<Map<int, bool>>", "Map<int,_>"));
        for ty in [
            "&mut Vec<Vec<u8>>",
            "&'a mut Vec<Vec<u8>>",
            "*const Vec<Vec<u8>>",
            "*mut Vec<Vec<u8>>",
            "[Vec<Vec<u8>>]",
            "[Vec<Vec<u8>>; 4]",
            "(u8, Vec<Vec<u8>>)",
            "impl Iterator<Item = Vec<Vec<u8>>>",
            "Box<dyn Fn(&mut Vec<Vec<u8>>) -> u8>",
            "fn(u8) -> Vec<Vec<u8>>",
            "std::vec::Vec<Vec<u8>>",
        ] {
            assert!(hit(ty, "Vec<Vec<_>>"), "{ty}: {:?}", nodes(ty));
        }
        assert!(!hit("&mut Vec<u8>", "Vec<Vec<_>>"));
        assert!(!hit("&mut MyVec<Vec<u8>>", "Vec<Vec<_>>"));
        assert!(!hit("&mut Vec<MyVec<u8>>", "Vec<Vec<_>>"));
    }

    /// Negative controls: one per position and wrapper, each must be flagged exactly once.
    /// Positive controls: a non-matching type behind `&mut` and a private function stay quiet.
    #[test]
    fn every_position_and_wrapper() {
        let src = "\
pub fn by_value(x: Vec<Vec<u64>>) {}
pub fn by_ref(x: &Vec<Vec<u64>>) {}
pub fn by_mut(x: &mut Vec<Vec<u64>>) {}
pub fn slice(x: &[Vec<Vec<u64>>]) {}
pub fn array(x: [Vec<Vec<u64>>; 2]) {}
pub fn raw_const(x: *const Vec<Vec<u64>>) {}
pub fn raw_mut(x: *mut Vec<Vec<u64>>) {}
pub fn tuple(x: (u8, &mut Vec<Vec<u64>>)) {}
pub fn imp(x: impl Into<Vec<Vec<u64>>>) {}
pub fn dy(x: &dyn Fn(&mut Vec<Vec<u64>>) -> u8) {}
pub fn fp(x: fn(u8) -> std::vec::Vec<Vec<u64>>) {}
pub fn ret() -> &'static mut Vec<Vec<u64>> { todo!() }
pub trait T {
    fn decl(&mut self, out: &mut Vec<Vec<i64>>);
    fn with_default(&mut self, out: &mut Vec<Vec<i64>>) {}
}
pub struct S;
impl T for S { fn decl(&mut self, out: &mut Vec<Vec<i64>>) {} }
impl S { pub fn inherent(&mut self, out: &mut Vec<Vec<i64>>) {} }
pub struct Named { pub f: &'static mut Vec<Vec<u8>> }
pub struct Tup(pub Box<[Vec<Vec<u8>>]>);
pub enum E {
    A(*mut Vec<Vec<u8>>),
    B { x: Option<&'static Vec<Vec<u8>>> },
}
pub type Alias = &'static mut Vec<Vec<u8>>;
pub const C: &[Vec<Vec<u8>>] = &[];
pub static ST: &[Vec<Vec<u8>>] = &[];
pub fn nested_once(x: &mut Vec<Vec<Vec<u8>>>) {}
pub fn ok(x: &mut Vec<u64>, y: &mut MyVec<Vec<u8>>, z: &mut [u8]) {}
fn private(x: &mut Vec<Vec<u64>>) {}
";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"Vec<Vec<_>>\"]",
            &[("src/lib.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| (d.line, d.message.clone())).collect();
        let want: Vec<(u32, &str)> = vec![
            (1, "signature of `by_value`"),
            (2, "signature of `by_ref`"),
            (3, "signature of `by_mut`"),
            (4, "signature of `slice`"),
            (5, "signature of `array`"),
            (6, "signature of `raw_const`"),
            (7, "signature of `raw_mut`"),
            (8, "signature of `tuple`"),
            (9, "signature of `imp`"),
            (10, "signature of `dy`"),
            (11, "signature of `fp`"),
            (12, "return type of `ret`"),
            (14, "signature of `decl`"),
            (15, "signature of `with_default`"),
            (18, "signature of `decl`"),
            (19, "signature of `inherent`"),
            (20, "field `Named::f`"),
            (21, "field `Tup::0`"),
            (23, "field `E::A::0`"),
            (24, "field `E::B::x`"),
            (26, "type alias `Alias`"),
            (27, "const `C`"),
            (28, "static `ST`"),
            (29, "signature of `nested_once`"),
        ];
        assert_eq!(got.len(), want.len(), "{got:#?}");
        for ((gl, gm), (wl, wm)) in got.iter().zip(&want) {
            assert_eq!(gl, wl, "{got:#?}");
            assert!(gm.contains(wm), "line {gl}: {gm} lacks {wm}");
        }
    }

    /// `fields = false` turns off struct and enum fields only.
    #[test]
    fn fields_false_skips_every_field_kind() {
        let src = "pub struct Tup(pub Vec<Vec<u8>>);\npub enum E { A(Vec<Vec<u8>>) }\n\
                   pub type A = Vec<Vec<u8>>;\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"Vec<Vec<_>>\"]\nfields = false",
            &[("src/lib.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [3], "{d:#?}");
    }

    #[test]
    fn matcher() {
        assert!(type_matches("ISet<int>", "ISet<int>"));
        assert!(type_matches("Map<int,Seq<u8>>", "Map<int,_>"));
        assert!(!type_matches("Option<Map<int,bool>>", "Map<int,_>"));
        assert!(!type_matches("Map<nat,bool>", "Map<int,_>"));
        assert!(!type_matches("MyMap<int,bool>", "Map<int,_>"));
        assert!(!type_matches("ISet<integer>", "ISet<int>"));
    }

    #[test]
    fn names() {
        assert!(name_matches("slot", "slot"));
        assert!(!name_matches("slots", "slot"));
        assert!(name_matches("seg_id", "*_id"));
        assert!(!name_matches("id_of", "*_id"));
        assert!(name_matches("slot_ix", "slot*"));
        assert!(name_matches("my_slot_ix", "*slot*"));
    }

    /// A file reached only through `#[cfg(test)] mod name;` is test code: skipped like a
    /// `test_files` match. Negative control: the same shape in a non-test file of the same
    /// crate still fires.
    #[test]
    fn out_of_line_cfg_test_module_is_test_code() {
        let lib = "#[cfg(test)]\nmod live_tests;\nmod live;\n";
        let live = "pub fn run() -> Vec<Vec<f32>> { Vec::new() }\n";
        let tests = "pub fn run() -> Vec<Vec<f32>> { Vec::new() }\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"Vec<Vec<_>>\"]",
            &[
                ("src/lib.rs", lib),
                ("src/live.rs", live),
                ("src/live_tests.rs", tests),
            ],
        )
        .unwrap();
        let files: Vec<_> = d
            .iter()
            .map(|d| d.file.clone().unwrap_or_default())
            .collect();
        assert_eq!(files, vec!["src/live.rs".to_string()], "{d:#?}");
    }

    #[test]
    fn names_select_the_judged_parameters_and_fields() {
        let src = "verus! {\n\
            pub fn begin(slot: usize, len: usize, req_id: u64) {}\n\
            pub fn ok(slot: SlotIx, n: usize) -> usize { n }\n\
            pub struct S {\n  pub group: u32,\n  pub count: u32,\n}\n}\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"u32\", \"u64\", \"usize\"]\nnames = [\"slot\", \"group\", \"*_id\"]",
            &[("src/lib.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| (d.line, d.message.clone())).collect();
        assert_eq!(got.len(), 3, "{d:#?}");
        assert!(
            got[0].1.contains("`usize` in the signature of `begin`"),
            "{d:#?}"
        );
        assert!(
            got[1].1.contains("`u64` in the signature of `begin`"),
            "{d:#?}"
        );
        assert!(got[2].1.contains("field `S::group`"), "{d:#?}");
    }

    #[test]
    fn public_signatures_and_fields() {
        let src = "verus! {\n\
            pub open spec fn a(m: Map<int, bool>) -> bool { true }\n\
            pub open spec fn b() -> ISet<int> { ISet::empty() }\n\
            spec fn private(m: Map<int, bool>) -> bool { true }\n\
            pub struct S {\n  pub f: Map<int, u8>,\n  g: Map<int, u8>,\n}\n\
            pub open spec fn ok(m: Map<DevAddr, bool>) -> bool { true }\n}\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"ISet<int>\", \"Map<int, _>\"]",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [2, 3, 6], "{d:#?}");
    }
}
