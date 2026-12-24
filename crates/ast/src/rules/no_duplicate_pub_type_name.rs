//! `no_duplicate_pub_type_name`: one public name, one type.
//!
//! A `pub struct`, `pub enum` or `pub type` name defined in two or more crates (test code
//! excluded) is reported at each definition: two types with one name drift apart, and readers
//! cannot tell which one a signature means.
//!
//! * `allow`: names that may repeat (`Error`, `Config`).
//! * `traits`: also count `pub trait` definitions (default `false`), so a trait cannot take the name of a type
//!   or another trait defined in another crate (one name, one meaning, whatever the kind of item).
//! * `reserved`: name globs (`Planted*`) that no `pub struct`, `enum`, `type`, `trait` or
//!   top-level `union` may take, even in one crate: names kept free for code that a lint's own
//!   negative controls plant into a copy of the workspace, so a real type can never collide
//!   with a planted one.
//!
//! ```toml
//! [ast.rules.one-name-one-type]
//! kind = "no_duplicate_pub_type_name"
//! allow = ["Error"]
//! reserved = ["Planted*"]
//! traits = true
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::ItemKind;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Result, anyhow};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "no_duplicate_pub_type_name";
/// One-line summary.
pub const SUMMARY: &str = "a public type name is defined in one crate only";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("allow", NameKind::Type)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    allow: Vec<String>,
    #[serde(default)]
    reserved: Vec<String>,
    #[serde(default)]
    traits: bool,
}

struct Rule {
    p: Params,
    reserved: GlobSet,
}

/// One definition: crate, file, keyword, line, column.
type Site<'a> = (&'a str, &'a str, &'static str, u32, u32);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let reserved = globset(&p.reserved).map_err(|e| anyhow!("{ID} reserved: {e}"))?;
    Ok(Box::new(Rule { p, reserved }))
}

impl Rule {
    /// Report each public type, trait or union whose name matches a `reserved` glob.
    fn check_reserved(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if self.p.reserved.is_empty() {
            return;
        }
        for f in ctx.files() {
            if ctx.crate_of(f).is_none() {
                continue;
            }
            let types = f
                .types
                .iter()
                .map(|t| (t.kind.keyword(), &t.name, t.public, t.line, t.col));
            let traits = f
                .items
                .iter()
                .filter(|i| i.kind == ItemKind::Trait)
                .map(|i| ("trait", &i.name, i.public, i.line, i.col));
            let unions = f
                .surface
                .iter()
                .filter(|i| i.keyword == "union")
                .map(|i| ("union", &i.name, i.public, i.line, i.col));
            for (kw, name, public, line, col) in types.chain(traits).chain(unions) {
                if !public || f.is_test_line(line) {
                    continue;
                }
                let Some(&k) = self.reserved.matches(name.as_str()).first() else {
                    continue;
                };
                out.push(
                    Diagnostic::at(
                        &f.path,
                        line,
                        col,
                        format!(
                            "`pub {kw} {name}` matches reserved pattern `{}`: the name is reserved for planted lint controls",
                            self.p.reserved[k]
                        ),
                    )
                    .help("rename the type; reserved names are kept free so a planted control never collides with a real type"),
                );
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

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut defs: BTreeMap<&str, Vec<Site<'_>>> = BTreeMap::new();
        for f in ctx.files() {
            let Some(c) = ctx.crate_of(f) else { continue };
            let types = f
                .types
                .iter()
                .map(|t| (t.kind.keyword(), &t.name, t.public, t.line, t.col));
            let traits = f
                .items
                .iter()
                .filter(|i| self.p.traits && i.kind == ItemKind::Trait)
                .map(|i| ("trait", &i.name, i.public, i.line, i.col));
            for (kw, name, public, line, col) in types.chain(traits) {
                if !public || f.is_test_line(line) || self.p.allow.iter().any(|a| a == name) {
                    continue;
                }
                defs.entry(name)
                    .or_default()
                    .push((&c.name, &f.path, kw, line, col));
            }
        }
        self.check_reserved(ctx, out);
        for (name, sites) in defs {
            let crates: BTreeSet<&str> = sites.iter().map(|s| s.0).collect();
            if crates.len() < 2 {
                continue;
            }
            for (krate, file, kw, line, col) in &sites {
                let others: Vec<&str> = crates.iter().copied().filter(|c| c != krate).collect();
                out.push(
                    Diagnostic::at(file, *line, *col, format!("`pub {kw} {name}` is also defined in {}", others.join(", ")))
                        .help("keep one definition and import it, or rename one of them for what it means"),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn duplicates_across_crates() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            (
                "a/src/lib.rs",
                "pub struct RankId(u32);\npub enum Error { X }\npub type Bytes = Vec<u8>;\nstruct Private;\n",
            ),
            ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
            (
                "b/src/lib.rs",
                "pub struct RankId(pub u32);\npub enum Error { Y }\nstruct Private;\npub(crate) type Bytes = u8;\n#[cfg(test)]\nmod tests { pub struct RankIdT; }\n",
            ),
            ("b/src/more.rs", "pub type Same = u8;\n"),
            ("b/src/other.rs", "pub type Same = u16;\n"),
        ];
        let d = check_snippet("no_duplicate_pub_type_name", "allow = [\"Error\"]", &files).unwrap();
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.file.clone().unwrap(), d.line))
            .collect();
        assert_eq!(
            got,
            [
                ("a/src/lib.rs".to_string(), 1),
                ("b/src/lib.rs".to_string(), 1)
            ],
            "{d:#?}"
        );
        assert!(d[0].message.contains("also defined in b"), "{d:#?}");
    }

    /// With `traits = true` a public trait counts like a type: a trait named like a (ghost) struct of another
    /// crate is reported at both definitions; without it (the default) traits are not counted. A private trait and a
    /// trait in test code never count.
    #[test]
    fn traits_count_when_enabled() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            (
                "a/src/lib.rs",
                "verus! {\npub ghost struct ByteSpan { pub base: int }\n}\npub struct Clean;\n",
            ),
            ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
            (
                "b/src/lib.rs",
                "pub trait ByteSpan {}\ntrait Clean {}\n#[cfg(test)]\nmod tests { pub trait Other {} }\n",
            ),
            ("c/Cargo.toml", "[package]\nname = \"c\"\n"),
            ("c/src/lib.rs", "pub trait Other {}\npub trait Shared {}\n"),
            ("d/Cargo.toml", "[package]\nname = \"d\"\n"),
            ("d/src/lib.rs", "pub trait Shared {}\n"),
        ];
        let d = check_snippet("no_duplicate_pub_type_name", "traits = true", &files).unwrap();
        let mut got: Vec<_> = d
            .iter()
            .map(|d| (d.file.clone().unwrap(), d.line))
            .collect();
        got.sort();
        assert_eq!(
            got,
            [
                ("a/src/lib.rs".to_string(), 2),
                ("b/src/lib.rs".to_string(), 1),
                ("c/src/lib.rs".to_string(), 2),
                ("d/src/lib.rs".to_string(), 1)
            ],
            "{d:#?}"
        );
        let off = check_snippet("no_duplicate_pub_type_name", "", &files).unwrap();
        assert!(
            off.is_empty(),
            "traits are not counted by default: {off:#?}"
        );
    }

    #[test]
    fn reserved_name_is_refused_even_when_unique() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            (
                "a/src/lib.rs",
                "pub struct PlantedRank(u32);\npub trait PlantedLaw {}\npub union PlantedBits { a: u32 }\nmod m { pub type PlantedAlias = u8; }\n",
            ),
        ];
        let d = check_snippet(
            "no_duplicate_pub_type_name",
            "reserved = [\"Planted*\"]",
            &files,
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 3, 4], "{d:#?}");
        assert!(
            d[0].message
                .contains("`pub struct PlantedRank` matches reserved pattern `Planted*`")
                && d[0].message.contains("reserved for planted lint controls"),
            "{d:#?}"
        );
    }

    #[test]
    fn unreserved_private_and_test_names_pass() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            (
                "a/src/lib.rs",
                "pub struct Plant;\npub struct XPlanted;\nstruct PlantedPrivate;\npub(crate) enum PlantedCrate { A }\n#[cfg(test)]\nmod tests { pub struct PlantedT; }\n",
            ),
        ];
        let d = check_snippet(
            "no_duplicate_pub_type_name",
            "reserved = [\"Planted*\"]",
            &files,
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
