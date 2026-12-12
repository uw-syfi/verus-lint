//! `ghost_trait_impl`: an impl of a trait with ghost items compiles under Verus.
//!
//! `cargo verus` compiles a crate with Verus only when its `Cargo.toml` sets
//! `[package.metadata.verus] verify = true`; every other crate, `verify = false` included, is
//! plain `rustc`. A trait in a verified crate keeps its ghost items (`spec fn` and `proof fn`
//! declarations, and items under `cfg(verus_keep_ghost)`) in that build, so an impl of it must
//! supply them. Plain Rust never sees those items: `cargo check`, clippy and tests pass, and the
//! impl breaks (E0046, missing trait items) only when a Verus build compiles its crate, for
//! example as a dependency of a crate that verifies.
//!
//! The rule indexes every trait with ghost items and no default for them in a verified crate,
//! then judges each `impl Trait for Type` in the in-scope files whose crate is that crate or
//! depends on it (directly or transitively, through `[dependencies]` and
//! `[target.*.dependencies]`; a trait is matched by its last path identifier, and an impl path
//! that is a bare name, or starts with `crate::`, `self::` or `super::`, names the crate's own
//! trait when the crate declares one of that name):
//!
//! * in a crate that is not verified, the impl is refused: its crate compiles as plain Rust, so
//!   none of the ghost items can be supplied, `verus!` erases them too;
//! * in a verified crate, the impl is refused when it does not define every ghost item (an impl
//!   written outside `verus!`).
//!
//! `cargo verus build` compiles no test code. Test files and `#[cfg(test)]` items follow the
//! runner's `tests` key as usual; files declared by a parent's `#[cfg(test)] mod name;`
//! ([`crate::Workspace::cfg_test_module_files`]) are always skipped.
//!
//! No parameters. Use `exclude` for an allowlist.
//!
//! ```toml
//! [ast.rules.ghost-trait-impls-verify]
//! kind = "ghost_trait_impl"
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, TraitImplInfo};
use crate::registry::{AstRule, Scope};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "ghost_trait_impl";
/// One-line summary.
pub const SUMMARY: &str =
    "an impl of a trait with ghost items is in a verified crate and supplies them";

struct Rule;

/// Build the rule. It takes no parameters.
///
/// # Errors
/// Any parameter.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    if let Some(k) = t.keys().next() {
        anyhow::bail!("rule `{ID}`: unknown parameter `{k}` (the rule takes none)");
    }
    Ok(Box::new(Rule))
}

/// What a crate's manifest says: verified, and the package names it depends on.
struct Manifest {
    verified: bool,
    deps: Vec<String>,
}

fn manifest_path(dir: &str) -> String {
    if dir.is_empty() {
        "Cargo.toml".into()
    } else {
        format!("{dir}/Cargo.toml")
    }
}

/// The package names a dependency table names: its keys, or `package = ".."` when renamed (also
/// a rename in the root `[workspace.dependencies]` for `workspace = true`).
fn dep_names(table: Option<&toml::Value>, ws_deps: Option<&toml::Table>, out: &mut Vec<String>) {
    let Some(t) = table.and_then(toml::Value::as_table) else {
        return;
    };
    for (key, v) in t {
        let renamed = v.get("package").and_then(toml::Value::as_str);
        let from_ws = v
            .get("workspace")
            .and_then(toml::Value::as_bool)
            .unwrap_or(false)
            .then(|| ws_deps?.get(key)?.get("package")?.as_str())
            .flatten();
        out.push(renamed.or(from_ws).unwrap_or(key).to_string());
    }
}

fn read_manifest(text: &str, ws_deps: Option<&toml::Table>) -> Manifest {
    let doc: toml::Table = toml::from_str(text).unwrap_or_default();
    let verified = doc
        .get("package")
        .and_then(|p| p.get("metadata"))
        .and_then(|m| m.get("verus"))
        .and_then(|v| v.get("verify"))
        .and_then(toml::Value::as_bool)
        .unwrap_or(false);
    let mut deps = Vec::new();
    dep_names(doc.get("dependencies"), ws_deps, &mut deps);
    if let Some(targets) = doc.get("target").and_then(toml::Value::as_table) {
        for t in targets.values() {
            dep_names(t.get("dependencies"), ws_deps, &mut deps);
        }
    }
    Manifest { verified, deps }
}

/// A trait with ghost items: crate index, file, line, the ghost items.
type GhostTrait<'a> = (usize, &'a str, u32, &'a [String]);

/// Per crate: verified, and the crates it reaches through its dependencies (itself included).
fn crate_graph(ctx: &WorkspaceCtx<'_>) -> (Vec<bool>, Vec<BTreeSet<usize>>) {
    let crates = ctx.crates();
    let root: Option<toml::Table> = ctx.read("Cargo.toml").and_then(|t| toml::from_str(&t).ok());
    let ws_deps = root
        .as_ref()
        .and_then(|r| r.get("workspace")?.get("dependencies")?.as_table());
    let manifests: Vec<Manifest> = crates
        .iter()
        .map(|c| {
            ctx.read(&manifest_path(&c.dir)).map_or(
                Manifest {
                    verified: false,
                    deps: Vec::new(),
                },
                |t| read_manifest(&t, ws_deps),
            )
        })
        .collect();
    let by_name: BTreeMap<&str, usize> = crates
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let reach = (0..crates.len())
        .map(|start| {
            let mut seen = BTreeSet::from([start]);
            let mut stack = vec![start];
            while let Some(i) = stack.pop() {
                for d in &manifests[i].deps {
                    if let Some(&j) = by_name.get(d.as_str())
                        && seen.insert(j)
                    {
                        stack.push(j);
                    }
                }
            }
            seen
        })
        .collect();
    (manifests.iter().map(|m| m.verified).collect(), reach)
}

/// The finding for an impl in crate `krate` (`verified` or not) of the trait at `trait_at`
/// that lacks the ghost items `missing`.
fn finding(
    f: &ParsedFile,
    imp: &TraitImplInfo,
    krate: &str,
    verified: bool,
    trait_at: &str,
    missing: &[&str],
) -> Diagnostic {
    let what = format!(
        "`impl {} for {}`",
        imp.trait_path,
        imp.self_type.as_deref().unwrap_or("..")
    );
    let items = missing
        .iter()
        .map(|m| format!("`{m}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let t = &imp.trait_name;
    let (msg, help) = if verified {
        (
            format!(
                "{what} does not define the ghost items {items} of `{t}` ({trait_at}); Verus \
                 refuses it with E0046 (missing trait items), plain cargo does not"
            ),
            "write the impl inside `verus!` and define every ghost item",
        )
    } else {
        (
            format!(
                "{what} is in crate `{krate}`, which Verus does not compile (no \
                 `[package.metadata.verus] verify = true`), but `{t}` ({trait_at}) has ghost items \
                 {items}: any Verus build that compiles `{krate}` fails with E0046 (missing trait \
                 items), while plain cargo passes"
            ),
            "set `verify = true` and write the impl inside `verus!` (an `external_body` function \
             where its contract is trusted), or move the impl into a verified crate",
        )
    };
    Diagnostic::at(&f.path, imp.line, imp.col, msg).help(help)
}

/// Does the impl's trait path start with another crate's name (`dep::Trait`), not `crate::`,
/// `self::` or `super::` or a bare name? A bare name may be shadowed by the crate's own trait.
fn names_other_crate(path: &str) -> bool {
    path.split_once("::")
        .is_some_and(|(first, _)| !matches!(first, "crate" | "self" | "super" | ""))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let crates = ctx.crates();
        let (verified, reach) = crate_graph(ctx);
        let mut ghost: BTreeMap<&str, Vec<GhostTrait<'_>>> = BTreeMap::new();
        for f in &ctx.ws.files {
            let Some(ci) = f.crate_index else { continue };
            if !verified[ci] {
                continue;
            }
            for t in f
                .traits
                .iter()
                .filter(|t| !t.ghost_required.is_empty() && !f.is_test_line(t.line))
            {
                ghost
                    .entry(&t.name)
                    .or_default()
                    .push((ci, &f.path, t.line, &t.ghost_required));
            }
        }
        // Every trait name each crate declares: an unqualified impl path names the crate's own trait.
        let mut local: BTreeSet<(usize, &str)> = BTreeSet::new();
        for f in &ctx.ws.files {
            if let Some(ci) = f.crate_index {
                local.extend(
                    f.traits
                        .iter()
                        .filter(|t| !f.is_test_line(t.line))
                        .map(|t| (ci, t.name.as_str())),
                );
            }
        }
        // `cargo verus build` compiles no test code: skip modules a parent gates on `cfg(test)`.
        let test_modules = ctx.ws.cfg_test_module_files();
        for f in ctx.files() {
            let Some(ci) = f.crate_index else { continue };
            if test_modules.contains(f.path.as_str()) {
                continue;
            }
            for imp in &f.trait_impls {
                let Some(traits) = ghost.get(imp.trait_name.as_str()) else {
                    continue;
                };
                let own_only = local.contains(&(ci, imp.trait_name.as_str()))
                    && !names_other_crate(&imp.trait_path);
                let found = traits.iter().find_map(|&(tc, tf, tl, req)| {
                    if !reach[ci].contains(&tc) || (own_only && tc != ci) {
                        return None;
                    }
                    let missing: Vec<&str> = req
                        .iter()
                        .filter(|r| !verified[ci] || !imp.items.contains(r))
                        .map(String::as_str)
                        .collect();
                    (!missing.is_empty()).then_some((tc, tf, tl, missing))
                });
                if let Some((tc, tf, tl, missing)) = found {
                    let trait_at = format!("{tf}:{tl}, crate `{}`", crates[tc].name);
                    out.push(finding(
                        f,
                        imp,
                        &crates[ci].name,
                        verified[ci],
                        &trait_at,
                        &missing,
                    ));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const TRAIT_CRATE: (&str, &str) = (
        "t/Cargo.toml",
        "[package]\nname = \"t\"\n[package.metadata.verus]\nverify = true\n",
    );
    const TRAIT_SRC: (&str, &str) = (
        "t/src/lib.rs",
        "verus! {\npub trait Dev {\n    spec fn code(&self) -> int;\n    fn run(&mut self) -> (r: u64)\n        ensures r == old(self).code();\n}\n\
         pub trait Plain {\n    fn run(&self);\n    spec fn d(&self) -> int { 0 }\n}\n}\n\
         pub trait CfgGhost {\n    #[cfg(verus_keep_ghost)]\n    fn ghost_only(&self);\n    #[cfg(not(verus_keep_ghost))]\n    fn plain_only(&self);\n}\n",
    );

    fn lines(files: &[(&str, &str)]) -> Vec<(String, u32)> {
        check_snippet("ghost_trait_impl", "", files)
            .unwrap()
            .iter()
            .map(|d| (d.file.clone().unwrap(), d.line))
            .collect()
    }

    #[test]
    fn unverified_crate_impl_is_refused() {
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            (
                "u/Cargo.toml",
                "[package]\nname = \"u\"\n[dependencies]\nt = { path = \"../t\" }\n",
            ),
            (
                "u/src/lib.rs",
                "use t::Dev;\nstruct D;\nimpl t::Dev for D {\n    fn run(&mut self) -> u64 { 0 }\n}\n\
                 impl t::Plain for D { fn run(&self) {} }\n\
                 impl t::CfgGhost for D { fn plain_only(&self) {} }\n\
                 trait Dev {}\nimpl t::Dev for u8 { fn run(&mut self) -> u64 { 0 } }\n",
            ),
        ];
        let d = check_snippet("ghost_trait_impl", "", &files).unwrap();
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.file.clone().unwrap(), d.line))
            .collect();
        assert_eq!(
            got,
            [
                ("u/src/lib.rs".to_string(), 3),
                ("u/src/lib.rs".to_string(), 7),
                ("u/src/lib.rs".to_string(), 9)
            ],
            "{d:#?}"
        );
        assert!(
            d[0].message.contains("`code`") && d[0].message.contains("crate `u`"),
            "{d:#?}"
        );
        assert!(
            d[1].message.contains("`ghost_only`") && !d[1].message.contains("plain_only"),
            "{d:#?}"
        );
    }

    #[test]
    fn verify_false_counts_as_unverified() {
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            (
                "u/Cargo.toml",
                "[package]\nname = \"u\"\n[package.metadata.verus]\nverify = false\n[dependencies]\nt.workspace = true\n",
            ),
            (
                "u/src/lib.rs",
                "verus! {\nstruct D;\nimpl t::Dev for D {\n    spec fn code(&self) -> int { 0 }\n    fn run(&mut self) -> u64 { 0 }\n}\n}\n",
            ),
        ];
        assert_eq!(lines(&files), [("u/src/lib.rs".to_string(), 3)]);
    }

    #[test]
    fn transitive_dependency_through_renamed_workspace_dep() {
        let files = [
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"t\", \"f\", \"u\"]\n[workspace.dependencies]\nfacade = { path = \"f\", package = \"f\" }\n",
            ),
            TRAIT_CRATE,
            TRAIT_SRC,
            (
                "f/Cargo.toml",
                "[package]\nname = \"f\"\n[target.'cfg(unix)'.dependencies]\nt = { path = \"../t\" }\n",
            ),
            ("f/src/lib.rs", "pub use t::*;\n"),
            (
                "u/Cargo.toml",
                "[package]\nname = \"u\"\n[dependencies]\nfacade.workspace = true\n",
            ),
            (
                "u/src/lib.rs",
                "struct D;\nimpl facade::Dev for D { fn run(&mut self) -> u64 { 0 } }\n",
            ),
        ];
        assert_eq!(lines(&files), [("u/src/lib.rs".to_string(), 2)]);
    }

    #[test]
    fn passing_cases() {
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            // A verified crate that defines every ghost item inside `verus!`.
            (
                "v/Cargo.toml",
                "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n[dependencies]\nt = { path = \"../t\" }\n",
            ),
            (
                "v/src/lib.rs",
                "verus! {\nstruct D;\nimpl t::Dev for D {\n    spec fn code(&self) -> int { 0 }\n    fn run(&mut self) -> (r: u64) { 0 }\n}\n}\n\
                 impl t::CfgGhost for D {\n    #[cfg(verus_keep_ghost)]\n    fn ghost_only(&self) {}\n    fn plain_only(&self) {}\n}\n",
            ),
            // A crate that depends on `t` but implements its own `Dev` (a bare or `crate::` path).
            (
                "s/Cargo.toml",
                "[package]\nname = \"s\"\n[dependencies]\nt = { path = \"../t\" }\n",
            ),
            (
                "s/src/lib.rs",
                "pub trait Dev { fn run(&mut self) -> u64; }\nstruct D;\nimpl Dev for D { fn run(&mut self) -> u64 { 0 } }\n\
                 impl crate::Dev for u8 { fn run(&mut self) -> u64 { 0 } }\n",
            ),
            // A crate that does not depend on `t`: its `Dev` is another trait.
            ("w/Cargo.toml", "[package]\nname = \"w\"\n"),
            (
                "w/src/lib.rs",
                "pub trait Dev { fn run(&mut self) -> u64; }\nstruct D;\nimpl Dev for D { fn run(&mut self) -> u64 { 0 } }\n",
            ),
            // An unverified crate whose trait has ghost items: plain Rust drops them for both sides.
            (
                "x/Cargo.toml",
                "[package]\nname = \"x\"\n[dependencies]\nt = { path = \"../t\" }\n",
            ),
            // A test module declared `#[cfg(test)] mod name;` in its parent, and a file under it.
            ("x/src/sub.rs", "#[cfg(test)]\nmod fixtures;\n"),
            (
                "x/src/sub/fixtures.rs",
                "mod deep;\nstruct F;\nimpl t::Dev for F { fn run(&mut self) -> u64 { 0 } }\n",
            ),
            (
                "x/src/sub/fixtures/deep.rs",
                "struct G;\nimpl t::Dev for G { fn run(&mut self) -> u64 { 0 } }\n",
            ),
            (
                "x/src/lib.rs",
                "verus! {\npub trait G { spec fn s(&self) -> int; }\nstruct D;\nimpl G for D {}\n}\n\
                 #[cfg(test)]\nmod tests { struct E; impl t::Dev for E { fn run(&mut self) -> u64 { 0 } } }\n",
            ),
        ];
        assert_eq!(lines(&files), Vec::<(String, u32)>::new());
    }

    #[test]
    fn parameters_are_refused() {
        let files = [TRAIT_CRATE, TRAIT_SRC];
        let e = check_snippet("ghost_trait_impl", "allow = []", &files).unwrap_err();
        assert!(e.to_string().contains("unknown parameter `allow`"), "{e}");
    }

    #[test]
    fn verified_crate_impl_outside_verus_is_refused() {
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            (
                "v/Cargo.toml",
                "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n[dependencies]\nt = { path = \"../t\" }\n",
            ),
            (
                "v/src/lib.rs",
                "struct D;\nimpl t::Dev for D { fn run(&mut self) -> u64 { 0 } }\nimpl t::CfgGhost for D { fn plain_only(&self) {} }\n",
            ),
        ];
        let d = check_snippet("ghost_trait_impl", "", &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [2, 3], "{d:#?}");
        assert!(
            d[0].message
                .contains("does not define the ghost items `code`"),
            "{d:#?}"
        );
    }
}
