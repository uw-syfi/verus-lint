//! `no_duplicate_pub_type_name`: one public name, one type.
//!
//! A `pub struct`, `pub enum` or `pub type` name defined in two or more crates (test code
//! excluded) is reported at each definition: two types with one name drift apart, and readers
//! cannot tell which one a signature means.
//!
//! * `allow`: names that may repeat (`Error`, `Config`).
//!
//! ```toml
//! [ast.rules.one-name-one-type]
//! kind = "no_duplicate_pub_type_name"
//! allow = ["Error"]
//! ```

use crate::diag::Diagnostic;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "no_duplicate_pub_type_name";
/// One-line summary.
pub const SUMMARY: &str = "a public type name is defined in one crate only";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    allow: Vec<String>,
}

struct Rule(Params);

/// One definition: crate, file, keyword, line, column.
type Site<'a> = (&'a str, &'a str, &'static str, u32, u32);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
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
            for t in f
                .types
                .iter()
                .filter(|t| t.public && !f.is_test_line(t.line))
            {
                if self.0.allow.iter().any(|a| a == &t.name) {
                    continue;
                }
                defs.entry(&t.name).or_default().push((
                    &c.name,
                    &f.path,
                    t.kind.keyword(),
                    t.line,
                    t.col,
                ));
            }
        }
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
}
