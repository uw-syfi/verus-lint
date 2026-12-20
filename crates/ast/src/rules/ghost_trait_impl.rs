//! `ghost_trait_impl`: an impl of a trait with ghost items compiles under Verus; with
//! `contracts = true`, an impl of a trait method with a contract is checked by Verus.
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
//! `contracts = true` (default false) also indexes a verified crate's trait that declares an
//! exec method (`exec fn` or no mode) with a `requires`, `ensures`, `returns` or `no_unwind`
//! clause. Verified code calling the method through the trait assumes that contract of whatever
//! impl runs, so every impl that defines the method must be code Verus checks. An impl that
//! defines one (a required method, or an override of a default) is refused when its crate is
//! not verified, or when it is written outside `verus!` in a verified crate: both are plain
//! Rust, nothing checks the contract, and plain cargo passes, so the assumption is trusted
//! without being listed anywhere. A method with a default body counts too, since an override
//! replaces the verified default; an impl that keeps the default defines nothing unchecked and
//! passes. A `requires`-only method counts: Verus checks an impl's body under it (callee
//! preconditions, arithmetic bounds), and an impl it never compiles has no such check. The
//! finding names the trait, where it is defined and the first such method the impl defines;
//! the fix is the impl inside `verus!` in a verified crate, where Verus proves it or a method
//! marked `#[verifier::external_body]` lists the trust (a project confines `external_body`
//! with its own rule). An impl with ghost items missing gets the E0046 finding instead.
//!
//! `cargo verus build` compiles no test code. Test files and `#[cfg(test)]` items follow the
//! runner's `tests` key as usual; files declared by a parent's `#[cfg(test)] mod name;`
//! ([`crate::Workspace::cfg_test_module_files`]) are always skipped.
//!
//! `allow = [{ file, impl }]` (default none) is a per-impl baseline: the finding of an impl in
//! `file` whose `impl` is `<Trait> for <Type>` (the trait's last path identifier and the self
//! type's last identifier, `..` when it has none, as for a tuple: what the finding prints, less
//! the trait's path) is kept out. An entry of a judged file that keeps out no finding is itself
//! a finding, so the list only shrinks. `exclude` keeps out whole files.
//!
//! ```toml
//! [ast.rules.ghost-trait-impls-verify]
//! kind = "ghost_trait_impl"
//! contracts = true   # default false: only ghost items count
//! allow = [{ file = "src/ffi.rs", impl = "Device for FfiDevice" }]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, TraitImplInfo};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "ghost_trait_impl";
/// One-line summary.
pub const SUMMARY: &str = "an impl of a trait with ghost items is in a verified crate and supplies them \
     (`contracts`: an impl of a method with a contract is code Verus checks)";

/// One baseline entry: the impl `<Trait> for <Type>` in `file`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Allow {
    file: String,
    #[serde(rename = "impl")]
    imp: String,
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    /// Also judge impls of exec methods with a contract clause.
    #[serde(default)]
    contracts: bool,
    /// Impls whose finding is kept out.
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

/// A judged trait of a verified crate.
struct Indexed<'a> {
    /// Crate index.
    krate: usize,
    file: &'a str,
    line: u32,
    /// Ghost items an impl must supply.
    ghost: &'a [String],
    /// Exec methods with a contract (empty unless `contracts`).
    contracts: &'a [String],
}

/// What is wrong with one impl of an indexed trait.
enum Defect<'a> {
    /// Ghost items it does not (or, unverified, cannot) supply.
    Ghost(Vec<&'a str>),
    /// Contract methods it defines in code Verus does not check.
    Contract(Vec<&'a str>),
}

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

/// The finding for an impl in crate `krate` (`verified` or not) of the trait at `trait_at`.
fn finding(
    f: &ParsedFile,
    imp: &TraitImplInfo,
    krate: &str,
    verified: bool,
    trait_at: &str,
    defect: &Defect<'_>,
) -> Diagnostic {
    let what = format!(
        "`impl {} for {}`",
        imp.trait_path,
        imp.self_type.as_deref().unwrap_or("..")
    );
    let t = &imp.trait_name;
    let unverified = format!(
        "{what} is in crate `{krate}`, which Verus does not compile (no \
         `[package.metadata.verus] verify = true`)"
    );
    let (msg, help) = match defect {
        Defect::Ghost(missing) => {
            let items = missing
                .iter()
                .map(|m| format!("`{m}`"))
                .collect::<Vec<_>>()
                .join(", ");
            if verified {
                (
                    format!(
                        "{what} does not define the ghost items {items} of `{t}` ({trait_at}); \
                         Verus refuses it with E0046 (missing trait items), plain cargo does not"
                    ),
                    "write the impl inside `verus!` and define every ghost item",
                )
            } else {
                (
                    format!(
                        "{unverified}, but `{t}` ({trait_at}) has ghost items {items}: any Verus \
                         build that compiles `{krate}` fails with E0046 (missing trait items), \
                         while plain cargo passes"
                    ),
                    "set `verify = true` and write the impl inside `verus!` (an `external_body` \
                     function where its contract is trusted), or move the impl into a verified \
                     crate",
                )
            }
        }
        Defect::Contract(defined) => {
            let first = defined.first().copied().unwrap_or_default();
            let more = match defined.len() {
                0 | 1 => String::new(),
                n => format!(" (and {} more)", n - 1),
            };
            let tail = format!(
                "`{t}` ({trait_at}) states a contract for `{first}`{more}, which this impl \
                 defines: verified callers of `{t}` assume that contract, and nothing checks it"
            );
            if verified {
                (
                    format!("{what} is outside `verus!`, so Verus does not check it, but {tail}"),
                    "write the impl inside `verus!`, so Verus proves the contract (an \
                     `external_body` method, with its trust row, where the contract is trusted)",
                )
            } else {
                (
                    format!("{unverified}, but {tail}"),
                    "set `verify = true` and write the impl inside `verus!`, so Verus proves the \
                     contract (an `external_body` method, with its trust row, where the contract \
                     is trusted), or move the impl into a verified crate",
                )
            }
        }
    };
    Diagnostic::at(&f.path, imp.line, imp.col, msg).help(help)
}

/// Does the impl's trait path start with another crate's name (`dep::Trait`), not `crate::`,
/// `self::` or `super::` or a bare name? A bare name may be shadowed by the crate's own trait.
fn names_other_crate(path: &str) -> bool {
    path.split_once("::")
        .is_some_and(|(first, _)| !matches!(first, "crate" | "self" | "super" | ""))
}

/// What is wrong with `imp` (in a `verified` crate or not) as an impl of `t`, if anything.
fn defect<'a>(t: &Indexed<'a>, imp: &TraitImplInfo, verified: bool) -> Option<Defect<'a>> {
    let missing: Vec<&str> = t
        .ghost
        .iter()
        .filter(|r| !verified || !imp.items.contains(r))
        .map(String::as_str)
        .collect();
    if !missing.is_empty() {
        return Some(Defect::Ghost(missing));
    }
    if verified && imp.in_verus {
        return None;
    }
    let defined: Vec<&str> = t
        .contracts
        .iter()
        .filter(|c| imp.items.contains(c))
        .map(String::as_str)
        .collect();
    (!defined.is_empty()).then_some(Defect::Contract(defined))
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
        let mut index: BTreeMap<&str, Vec<Indexed<'_>>> = BTreeMap::new();
        for f in &ctx.ws.files {
            let Some(ci) = f.crate_index else { continue };
            if !verified[ci] {
                continue;
            }
            for t in f.traits.iter().filter(|t| !f.is_test_line(t.line)) {
                let contracts: &[String] = if self.0.contracts {
                    &t.contract_fns
                } else {
                    &[]
                };
                if t.ghost_required.is_empty() && contracts.is_empty() {
                    continue;
                }
                index.entry(&t.name).or_default().push(Indexed {
                    krate: ci,
                    file: &f.path,
                    line: t.line,
                    ghost: &t.ghost_required,
                    contracts,
                });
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
            let allows: Vec<&Allow> = self.0.allow.iter().filter(|a| a.file == f.path).collect();
            let mut used = vec![false; allows.len()];
            for imp in &f.trait_impls {
                let Some(traits) = index.get(imp.trait_name.as_str()) else {
                    continue;
                };
                let own_only = local.contains(&(ci, imp.trait_name.as_str()))
                    && !names_other_crate(&imp.trait_path);
                let found = traits.iter().find_map(|t| {
                    if !reach[ci].contains(&t.krate) || (own_only && t.krate != ci) {
                        return None;
                    }
                    defect(t, imp, verified[ci]).map(|d| (t, d))
                });
                if let Some((t, d)) = found {
                    let key = format!(
                        "{} for {}",
                        imp.trait_name,
                        imp.self_type.as_deref().unwrap_or("..")
                    );
                    if let Some(k) = allows.iter().position(|a| a.imp == key) {
                        used[k] = true;
                        continue;
                    }
                    let trait_at =
                        format!("{}:{}, crate `{}`", t.file, t.line, crates[t.krate].name);
                    out.push(finding(
                        f,
                        imp,
                        &crates[ci].name,
                        verified[ci],
                        &trait_at,
                        &d,
                    ));
                }
            }
            for (a, _) in allows.iter().zip(&used).filter(|(_, u)| !**u) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        1,
                        1,
                        format!("allow entry `{}` keeps out no finding", a.imp),
                    )
                    .help("remove the entry: the impl is fixed or gone"),
                );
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
    fn unknown_parameters_are_refused() {
        let files = [TRAIT_CRATE, TRAIT_SRC];
        let e = check_snippet("ghost_trait_impl", "exempt = []", &files).unwrap_err();
        assert!(e.to_string().contains("unknown field `exempt`"), "{e}");
        let e =
            check_snippet("ghost_trait_impl", "allow = [{ file = \"a.rs\" }]", &files).unwrap_err();
        assert!(e.to_string().contains("impl"), "{e}");
        let e = check_snippet("ghost_trait_impl", "contracts = \"yes\"", &files).unwrap_err();
        assert!(e.to_string().contains("contracts"), "{e}");
    }

    /// A verified crate's traits whose exec methods state contracts, and one that states none.
    const CONTRACT_SRC: (&str, &str) = (
        "t/src/lib.rs",
        "verus! {\npub trait Port {\n    fn name(&self) -> u64;\n    fn put(&mut self, x: u64)\n        requires x < 10;\n    \
         fn get(&self) -> (r: u64)\n        ensures r < 10;\n}\n\
         pub trait Defaulted {\n    fn plain(&self);\n    fn d(&self) -> (r: u64)\n        ensures r == 0,\n    { 0 }\n}\n\
         pub trait Quiet {\n    fn q(&self)\n        no_unwind;\n    fn h(&self) -> u64\n        returns 0u64;\n}\n\
         pub trait Free {\n    fn f(&self) -> u64;\n    proof fn p(&self) {}\n}\n}\n",
    );

    /// Plain-Rust impls of every [`CONTRACT_SRC`] trait, as a crate `name` would hold them.
    const PLAIN_IMPLS: &str = "struct A;\n\
         impl t::Port for A {\n    fn name(&self) -> u64 { 0 }\n    fn put(&mut self, x: u64) {}\n    fn get(&self) -> u64 { 0 }\n}\n\
         impl t::Defaulted for A { fn plain(&self) {} }\n\
         impl t::Defaulted for u8 { fn plain(&self) {} fn d(&self) -> u64 { 1 } }\n\
         impl t::Quiet for A { fn q(&self) {} fn h(&self) -> u64 { 0 } }\n\
         impl t::Free for A { fn f(&self) -> u64 { 0 } }\n";

    fn unverified_crate(name: &str) -> String {
        format!("[package]\nname = \"{name}\"\n[dependencies]\nt = {{ path = \"../t\" }}\n")
    }

    #[test]
    fn contracts_refuse_an_unverified_impl() {
        let manifest = unverified_crate("u");
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            ("u/src/lib.rs", PLAIN_IMPLS),
        ];
        let d = check_snippet("ghost_trait_impl", "contracts = true", &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        // Port (put first, get too), the Defaulted override, Quiet; not the kept default or Free.
        assert_eq!(got, [2, 8, 9], "{d:#?}");
        let m = &d[0].message;
        assert!(
            m.contains("crate `u`")
                && m.contains("`Port` (t/src/lib.rs:2, crate `t`)")
                && m.contains("contract for `put` (and 1 more)"),
            "{d:#?}"
        );
        assert!(d[1].message.contains("contract for `d`,"), "{d:#?}");
        assert!(
            d[2].message.contains("contract for `q` (and 1 more)"),
            "{d:#?}"
        );
        let help = d[0].help.as_deref().unwrap_or_default();
        assert!(
            help.contains("verify = true") && help.contains("external_body"),
            "{d:#?}"
        );
        // `verify = false` is the same as no metadata.
        let manifest = format!("{manifest}[package.metadata.verus]\nverify = false\n");
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            ("u/src/lib.rs", PLAIN_IMPLS),
        ];
        let got: Vec<_> = check_snippet("ghost_trait_impl", "contracts = true", &files)
            .unwrap()
            .iter()
            .map(|d| d.line)
            .collect();
        assert_eq!(got, [2, 8, 9]);
    }

    #[test]
    fn contracts_accept_a_verified_impl_inside_verus() {
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            (
                "v/Cargo.toml",
                "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n[dependencies]\nt = { path = \"../t\" }\n",
            ),
            (
                "v/src/lib.rs",
                "verus! {\nstruct A;\nimpl t::Port for A {\n    fn name(&self) -> u64 { 0 }\n    fn put(&mut self, x: u64) {}\n    \
                 #[verifier::external_body]\n    fn get(&self) -> (r: u64) { 0 }\n}\n\
                 impl t::Quiet for A { fn q(&self) {} fn h(&self) -> u64 { 0 } }\n}\n\
                 impl t::Defaulted for A { fn plain(&self) {} }\n\
                 impl t::Free for A { fn f(&self) -> u64 { 0 } }\n\
                 impl t::Defaulted for u8 { fn plain(&self) {} fn d(&self) -> u64 { 1 } }\n",
            ),
        ];
        let d = check_snippet("ghost_trait_impl", "contracts = true", &files).unwrap();
        // Only the override written outside `verus!`: plain Rust in a verified crate too.
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [13], "{d:#?}");
        assert!(
            d[0].message.contains("is outside `verus!`") && d[0].message.contains("`d`"),
            "{d:#?}"
        );
    }

    #[test]
    fn contracts_off_judges_only_ghost_items() {
        let manifest = unverified_crate("u");
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            ("u/src/lib.rs", PLAIN_IMPLS),
        ];
        assert_eq!(lines(&files), Vec::<(String, u32)>::new());
        let d = check_snippet("ghost_trait_impl", "contracts = false", &files).unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn contracts_ghost_items_take_the_finding() {
        // `Dev` has a ghost item and a contract method: the impl gets the E0046 finding.
        let manifest = unverified_crate("u");
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            (
                "u/src/lib.rs",
                "struct D;\nimpl t::Dev for D { fn run(&mut self) -> u64 { 0 } }\n",
            ),
        ];
        let d = check_snippet("ghost_trait_impl", "contracts = true", &files).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("ghost items `code`"), "{d:#?}");
    }

    #[test]
    fn allow_keeps_out_one_impl_and_reports_an_unused_entry() {
        let manifest = unverified_crate("u");
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            ("u/src/lib.rs", PLAIN_IMPLS),
        ];
        let cfg = "contracts = true\nallow = [\
                   { file = \"u/src/lib.rs\", impl = \"Port for A\" },\
                   { file = \"u/src/lib.rs\", impl = \"Defaulted for u8\" },\
                   { file = \"u/src/lib.rs\", impl = \"Defaulted for A\" },\
                   { file = \"u/src/other.rs\", impl = \"Quiet for A\" }]";
        let d = check_snippet("ghost_trait_impl", cfg, &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| (d.line, d.message.as_str())).collect();
        // Quiet stays (its entry names another file); `Defaulted for A` keeps out nothing.
        assert_eq!(got.len(), 2, "{d:#?}");
        assert_eq!(
            got[0],
            (1, "allow entry `Defaulted for A` keeps out no finding"),
            "{d:#?}"
        );
        assert_eq!(got[1].0, 9, "{d:#?}");
        // A tuple self type is spelled `..`.
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            (
                "u/src/lib.rs",
                "impl t::Quiet for (Vec<u8>, u64) { fn q(&self) {} fn h(&self) -> u64 { 0 } }\n",
            ),
        ];
        let cfg =
            "contracts = true\nallow = [{ file = \"u/src/lib.rs\", impl = \"Quiet for ..\" }]";
        let d = check_snippet("ghost_trait_impl", cfg, &files).unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn contracts_test_code_follows_the_tests_key() {
        let manifest = unverified_crate("u");
        let fixture = format!("#[cfg(test)]\nmod tests {{\n{PLAIN_IMPLS}}}\n");
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            ("u/src/lib.rs", fixture.as_str()),
            ("u/tests/rig.rs", PLAIN_IMPLS),
        ];
        let d = check_snippet("ghost_trait_impl", "contracts = true", &files).unwrap();
        assert!(d.is_empty(), "{d:#?}");
        let got: Vec<_> =
            check_snippet("ghost_trait_impl", "contracts = true\ntests = true", &files)
                .unwrap()
                .iter()
                .map(|d| (d.file.clone().unwrap(), d.line))
                .collect();
        let expect: Vec<(String, u32)> = [4, 10, 11]
            .into_iter()
            .map(|l| ("u/src/lib.rs".to_string(), l))
            .chain(
                [2, 8, 9]
                    .into_iter()
                    .map(|l| ("u/tests/rig.rs".to_string(), l)),
            )
            .collect();
        assert_eq!(got, expect);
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
