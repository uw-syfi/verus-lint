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
//! the trait's path) is kept out. Only the contract finding can be kept out: the E0046 finding
//! is a build break, never a baseline. An entry of a judged file that keeps out no finding, or
//! more than one impl, is itself a finding, so the list only shrinks and names one impl per
//! entry. `exclude` keeps out whole files.
//!
//! `verus_traits = true` (default false) indexes every trait a verified crate declares inside
//! `verus!`, whatever it holds: an impl of one must itself be inside `verus!` in a verified crate,
//! so the trait's promises (and any it gains later) are always checked by Verus. An impl elsewhere
//! is refused even when it defines nothing with a contract.
//!
//! An impl whose trait came through a renaming import (`use t::Port as P; impl P for X`) is
//! judged as an impl of the original (`Port`); a rename of a path outside the workspace (`core::`,
//! `std::`, `alloc::`) names no workspace trait.
//!
//! An impl of a judged trait that a macro writes is judged by the text Verus sees, not by the place
//! of the call. `verus!` hands a macro call inside it on unexpanded, so Verus skips an impl that
//! `m!` writes there without a `verus!` of its own: with an `ensures` that is false,
//! `verus! { m!(S); }` verifies with 0 errors, and so does checked code that reaches the impl through
//! a type parameter and relies on the `ensures`. Verus reads an impl whose innermost macro is
//! `verus!`, in a verified crate, and the same false `ensures` is then an error. So:
//!
//! * an impl in a `macro_rules!` body whose innermost macro is not `verus!` is refused when code
//!   outside tests mentions the macro's name anywhere but in its own definition: a call, a call
//!   through another macro, a name handed to a macro, an import under another name;
//! * an impl in a `macro_rules!` body whose innermost macro is `verus!` is refused when a crate
//!   without `verify = true` calls the macro (`name!`), directly or through another macro;
//! * an impl in the argument of a macro call (`m! { impl Trait for S { .. } }`) is refused by the
//!   same measure: its innermost macro is `verus!`, and the crate is verified.
//!
//! A call in test code does not count, as an impl by hand there does not. A trait written as a macro
//! variable (`impl $tr for ..`) counts as a judged trait. Not seen: an impl that a procedural macro
//! writes, one put together from pieces no text shows as `impl .. for`, and, for a macro with its
//! own `verus!`, a call under another name or by a name handed on in a crate that is not verified.
//!
//! With `verus_traits`, the forms that would let an impl name a judged trait by another name are
//! refused rather than resolved: a renaming import of a trait declared inside `verus!`, or of
//! anything to such a trait's name (`use` or `pub use`, any module, any crate), and a second trait
//! anywhere in the workspace with the name of one. So every impl names such a trait by its one name, and the name match is exact. Methods or impls gated on `cfg(verus_keep_ghost)` are a
//! Verus-only shape a project refuses with its own `cfg` rule.
//!
//! ```toml
//! [ast.rules.ghost-trait-impls-verify]
//! kind = "ghost_trait_impl"
//! contracts = true   # default false: only ghost items count
//! allow = [{ file = "src/ffi.rs", impl = "Device for FfiDevice" }]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, Tok, TokKind, TraitImplInfo};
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
    /// Judge every impl of a trait declared inside `verus!` in a verified crate.
    #[serde(default)]
    verus_traits: bool,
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
    /// Declared inside `verus!` and `verus_traits` is on: every impl must be checked by Verus.
    verus_decl: bool,
}

/// What is wrong with one impl of an indexed trait.
enum Defect<'a> {
    /// Ghost items it does not (or, unverified, cannot) supply.
    Ghost(Vec<&'a str>),
    /// Contract methods it defines in code Verus does not check.
    Contract(Vec<&'a str>),
    /// An impl of a trait declared inside `verus!` that Verus does not check.
    Outside,
}

/// Per crate: verified, and the crates it reaches through its dependencies (itself included).
pub(crate) fn crate_graph(ctx: &WorkspaceCtx<'_>) -> (Vec<bool>, Vec<BTreeSet<usize>>) {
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
        Defect::Outside => {
            let tail = format!(
                "`{t}` ({trait_at}) is declared inside `verus!`, so verified code may rely on what \
                 it promises, and nothing checks this impl"
            );
            if verified {
                (
                    format!("{what} is outside `verus!`, but {tail}"),
                    "write the impl inside `verus!`, so Verus checks it",
                )
            } else {
                (
                    format!("{unverified}, but {tail}"),
                    "set `verify = true` and write the impl inside `verus!`, or move it into a \
                     verified crate",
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
                 defines, and nothing checks this impl against it"
            );
            if verified {
                (
                    format!("{what} is outside `verus!`, so Verus does not check it, but {tail}"),
                    "write the impl inside `verus!`, so Verus proves the contract (an \
                     `external_body` method where the contract is trusted)",
                )
            } else {
                (
                    format!("{unverified}, but {tail}"),
                    "set `verify = true` and write the impl inside `verus!`, so Verus proves the \
                     contract (an `external_body` method where the contract is trusted), or move \
                     the impl into a verified crate",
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
    if t.verus_decl {
        return Some(Defect::Outside);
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
                let verus_decl = self.0.verus_traits && t.in_verus;
                if t.ghost_required.is_empty() && contracts.is_empty() && !verus_decl {
                    continue;
                }
                index.entry(&t.name).or_default().push(Indexed {
                    krate: ci,
                    file: &f.path,
                    line: t.line,
                    ghost: &t.ghost_required,
                    contracts,
                    verus_decl,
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
            let mut used = vec![0usize; allows.len()];
            for imp in &f.trait_impls {
                // A bare name a renaming import binds stands for the original trait.
                let renamed = (!imp.trait_path.contains("::"))
                    .then(|| f.use_renames.iter().find(|r| r.rename == imp.trait_name))
                    .flatten();
                if renamed.is_some_and(|r| {
                    r.path
                        .first()
                        .is_some_and(|p| matches!(p.as_str(), "core" | "std" | "alloc"))
                }) {
                    continue;
                }
                let name = renamed.map_or(imp.trait_name.as_str(), |r| r.name.as_str());
                let Some(traits) = index.get(name) else {
                    continue;
                };
                let own_only = renamed.is_none()
                    && local.contains(&(ci, imp.trait_name.as_str()))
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
                    // An entry keeps out only the contract finding: the E0046 finding (ghost items
                    // missing) is a build break, never a baseline.
                    if matches!(d, Defect::Contract(_))
                        && let Some(k) = allows.iter().position(|a| a.imp == key)
                    {
                        used[k] += 1;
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
            report_allows(&f.path, &allows, &used, out);
        }
        macro_impls(ctx, &index, &verified, &reach, out);
        confusing_forms(ctx, &index, out);
    }
}

/// With `verus_traits`, the forms that would let an impl name a judged trait by another name are
/// refused instead of resolved: a renaming import (`use .. as ..` or `pub use .. as ..`) whose
/// original is a trait declared inside `verus!`, and a second trait anywhere in the workspace with
/// the name of one.
fn confusing_forms(
    ctx: &WorkspaceCtx<'_>,
    index: &BTreeMap<&str, Vec<Indexed<'_>>>,
    out: &mut Vec<Diagnostic>,
) {
    let judged = |n: &str| {
        index
            .get(n)
            .is_some_and(|ts| ts.iter().any(|t| t.verus_decl))
    };
    for f in ctx.files() {
        for r in f.use_renames.iter().filter(|r| !f.is_test_line(r.line)) {
            let renames_judged = judged(&r.name)
                && !r
                    .path
                    .first()
                    .is_some_and(|p| matches!(p.as_str(), "core" | "std" | "alloc"));
            // `use T as _;` binds no name, so no impl can name the trait through it.
            if r.rename != "_" && (renames_judged || judged(&r.rename)) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        r.line,
                        r.col,
                        format!(
                            "`{}` is imported as `{}`: a renaming import of, or to the name of, a trait declared \
                             inside `verus!` lets an impl name it by another name",
                            r.name, r.rename
                        ),
                    )
                    .help("import the trait under its own name"),
                );
            }
        }
    }
    let mut decls: BTreeMap<&str, Vec<(&str, u32, u32)>> = BTreeMap::new();
    for f in &ctx.ws.files {
        for t in f.traits.iter().filter(|t| !f.is_test_line(t.line)) {
            decls
                .entry(&t.name)
                .or_default()
                .push((&f.path, t.line, t.col));
        }
    }
    for (name, at) in decls.iter().filter(|(n, at)| at.len() > 1 && judged(n)) {
        for &(path, line, col) in at {
            if !ctx.files().any(|f| f.path == path) {
                continue;
            }
            let others: Vec<String> = at
                .iter()
                .filter(|o| o.0 != path || o.1 != line)
                .map(|o| format!("{}:{}", o.0, o.1))
                .collect();
            out.push(
                Diagnostic::at(
                    path,
                    line,
                    col,
                    format!(
                        "trait `{name}` is declared {} times in the workspace (also {}); one of them is declared \
                         inside `verus!`, and impls are matched to it by name",
                        at.len(),
                        others.join(", ")
                    ),
                )
                .help("give the traits distinct names"),
            );
        }
    }
}

/// Token index ranges `[open, close]` of the `verus! { .. }` bodies of `toks`.
pub(crate) fn verus_spans(toks: &[Tok]) -> Vec<(usize, usize)> {
    (0..toks.len().saturating_sub(2))
        .filter(|&i| {
            toks[i].is_ident("verus")
                && toks[i + 1].text == "!"
                && toks[i + 2].kind == TokKind::Open
        })
        .map(|i| (i + 2, group_end(toks, i + 2)))
        .collect()
}

/// Index of the token closing the group opened at `open` (`toks.len()` when unclosed).
pub(crate) fn group_end(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0i32;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
    }
    toks.len()
}

/// The trait names `impl .. for` blocks inside `toks[from..to]` implement (the last plain
/// identifier before `for`, outside `<..>`; a `$var` trait is reported as `$var`), with the
/// index of each `impl` token.
fn impls_in(toks: &[Tok], from: usize, to: usize) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    for i in from..to {
        if !toks[i].is_ident("impl") {
            continue;
        }
        let (mut angle, mut last) = (0i32, None);
        let mut j = i + 1;
        while j < to {
            let t = &toks[j];
            match t.kind {
                TokKind::Punct { .. } if t.text == "<" => angle += 1,
                TokKind::Punct { .. } if t.text == ">" => angle -= 1,
                TokKind::Punct { .. } if t.text == "$" && angle == 0 => {
                    last = toks.get(j + 1).map(|n| format!("${}", n.text));
                    j += 1;
                }
                TokKind::Ident if angle == 0 && t.is_ident("for") => break,
                TokKind::Ident if angle == 0 => last = Some(t.text.to_string()),
                TokKind::Open if t.text == "{" => {
                    last = None;
                    break;
                }
                _ => {}
            }
            j += 1;
        }
        if j < to
            && toks[j].is_ident("for")
            && let Some(name) = last
        {
            out.push((i, name));
        }
    }
    out
}

/// One call of a macro outside test code.
#[derive(Clone, Copy)]
struct MacroUse<'a> {
    /// The crate of the call.
    krate: Option<usize>,
    path: &'a str,
    line: u32,
    /// The macro whose body holds the call.
    within: Option<&'a str>,
}

/// The `macro_rules!` items of a file: the name, and the first group's tokens (the body of
/// `name { .. }`).
fn macro_bodies(toks: &[Tok]) -> Vec<(&str, usize, usize)> {
    (0..toks.len().saturating_sub(3))
        .filter(|&i| toks[i].is_ident("macro_rules") && toks[i + 1].text == "!")
        .filter_map(|i| {
            let open = (i + 3..toks.len()).find(|&j| toks[j].kind == TokKind::Open)?;
            Some((toks[i + 2].text.as_str(), open, group_end(toks, open)))
        })
        .collect()
}

/// Every call of each macro name outside test code.
fn macro_uses<'a>(ctx: &WorkspaceCtx<'a>) -> BTreeMap<&'a str, Vec<MacroUse<'a>>> {
    let test_modules = ctx.ws.cfg_test_module_files();
    let mut uses: BTreeMap<&str, Vec<MacroUse<'_>>> = BTreeMap::new();
    for f in &ctx.ws.files {
        if f.is_test_file || test_modules.contains(f.path.as_str()) {
            continue;
        }
        let bodies = macro_bodies(&f.tokens);
        for (i, pair) in f.tokens.windows(2).enumerate() {
            let t = &pair[0];
            if t.kind != TokKind::Ident || pair[1].text != "!" || f.is_test_line(t.line) {
                continue;
            }
            uses.entry(&t.text).or_default().push(MacroUse {
                krate: f.crate_index,
                path: &f.path,
                line: t.line,
                within: bodies
                    .iter()
                    .find(|&&(_, a, b)| a < i && i < b)
                    .map(|&(n, _, _)| n),
            });
        }
    }
    uses
}

/// The first mention of the macro `name` outside test code and its own definition.
fn mention<'a>(ctx: &WorkspaceCtx<'a>, name: &str) -> Option<(&'a str, u32)> {
    let test_modules = ctx.ws.cfg_test_module_files();
    ctx.ws.files.iter().find_map(|f| {
        if f.is_test_file || test_modules.contains(f.path.as_str()) {
            return None;
        }
        let own: Vec<_> = macro_bodies(&f.tokens)
            .into_iter()
            .filter(|&(n, _, _)| n == name)
            .collect();
        f.tokens.iter().enumerate().find_map(|(i, t)| {
            // The name stands just before the body's first token.
            let defined = own.iter().any(|&(_, a, b)| a <= i + 1 && i < b);
            (t.is_ident(name) && !defined && !f.is_test_line(t.line))
                .then_some((f.path.as_str(), t.line))
        })
    })
}

/// The macros around token `at`, outermost first: `name!` of each call whose argument holds it, and
/// `macro_rules` for a definition.
fn macros_around(toks: &[Tok], at: usize) -> Vec<&str> {
    (0..at)
        .filter(|&i| toks[i].kind == TokKind::Ident && toks[i + 1].text == "!")
        .filter_map(|i| {
            let open = if toks[i].is_ident("macro_rules") {
                (i + 2..at).find(|&j| toks[j].kind == TokKind::Open)?
            } else {
                i + 2
            };
            (open < at && toks[open].kind == TokKind::Open && at < group_end(toks, open))
                .then_some(toks[i].text.as_str())
        })
        .collect()
}

/// Every call that expands the macro `name`: its own, and those of each macro whose body calls it.
fn expansions<'a>(uses: &BTreeMap<&'a str, Vec<MacroUse<'a>>>, name: &'a str) -> Vec<MacroUse<'a>> {
    let (mut out, mut seen, mut todo) = (Vec::new(), BTreeSet::from([name]), vec![name]);
    while let Some(n) = todo.pop() {
        for u in uses.get(n).into_iter().flatten() {
            out.push(*u);
            if let Some(w) = u.within
                && seen.insert(w)
            {
                todo.push(w);
            }
        }
    }
    out
}

/// An impl of an indexed trait written in a `macro_rules!` body is code Verus checks only where its
/// innermost macro is `verus!`, in a verified crate: refuse it when code outside tests uses the macro
/// otherwise (a `$var` trait counts as any indexed trait).
fn macro_impls(
    ctx: &WorkspaceCtx<'_>,
    index: &BTreeMap<&str, Vec<Indexed<'_>>>,
    verified: &[bool],
    reach: &[BTreeSet<usize>],
    out: &mut Vec<Diagnostic>,
) {
    let uses = macro_uses(ctx);
    let judged = |ci: usize, tr: &str| {
        if tr.starts_with('$') {
            return !index.is_empty();
        }
        index.get(tr).is_some_and(|ts| {
            ts.iter().any(|t| {
                reach[ci].contains(&t.krate)
                    && (t.verus_decl || !t.contracts.is_empty() || !t.ghost.is_empty())
            })
        })
    };
    let test_modules = ctx.ws.cfg_test_module_files();
    for f in ctx.files() {
        let Some(ci) = f.crate_index else { continue };
        let toks = &f.tokens;
        for (name, open, close) in macro_bodies(toks) {
            // A renaming import a macro writes is not seen as one (`use $p as X;`): in a crate that reaches a
            // trait declared inside `verus!`, a `use .. as Name` in a macro body is refused.
            let reaches_judged = index
                .values()
                .flatten()
                .any(|t| t.verus_decl && reach[ci].contains(&t.krate));
            if reaches_judged {
                for u in (open..close).filter(|&j| toks[j].is_ident("use")) {
                    let end = (u..close).find(|&j| toks[j].text == ";").unwrap_or(close);
                    if let Some(a) = (u..end).find(|&j| {
                        toks[j].is_ident("as") && toks.get(j + 1).is_some_and(|n| n.text != "_")
                    }) {
                        let t = &toks[a];
                        out.push(
                            Diagnostic::at(
                                &f.path,
                                t.line,
                                t.col,
                                format!(
                                    "macro `{name}!` writes a renaming import (`use .. as ..`) in a crate that \
                                     reaches a trait declared inside `verus!`: an impl could name that trait \
                                     through it"
                                ),
                            )
                            .help("write the import outside the macro, under the trait's own name"),
                        );
                    }
                }
            }
            for (at, tr) in impls_in(toks, open, close) {
                if !judged(ci, &tr) {
                    continue;
                }
                let own = macros_around(toks, at).last() == Some(&"verus");
                let bad = if own {
                    expansions(&uses, name)
                        .into_iter()
                        .find(|u| !u.krate.is_some_and(|c| verified[c]))
                        .map(|u| (u.path, u.line))
                } else {
                    mention(ctx, name)
                };
                if let Some((path, line)) = bad {
                    let t = &toks[at];
                    let (why, help) = if own {
                        (
                            "a crate without `verify = true`, which Verus does not compile",
                            "use the macro only in a verified crate, or write the impl there by hand",
                        )
                    } else {
                        (
                            "but the innermost macro around the impl is not `verus!`: Verus skips it, also when the call \
                             is inside `verus!`",
                            "put the impl directly inside `verus!` in the macro's own body, or write it by hand",
                        )
                    };
                    let place = if own { "in " } else { "" };
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!(
                                "macro `{name}!` writes an impl of `{tr}`, a trait verified code relies on, and \
                                 is used at {path}:{line}, {place}{why}"
                            ),
                        )
                        .help(help),
                    );
                }
            }
        }
        if !f.is_test_file && !test_modules.contains(f.path.as_str()) {
            argument_impls(f, verified[ci], &|tr| judged(ci, tr), out);
        }
    }
}

/// An impl of a judged trait written in the argument of a macro call: `verus!` hands the call on
/// unexpanded, so Verus reads the impl only where its innermost macro is `verus!`.
fn argument_impls(
    f: &ParsedFile,
    verified: bool,
    judged: &dyn Fn(&str) -> bool,
    out: &mut Vec<Diagnostic>,
) {
    let toks = &f.tokens;
    let bodies = macro_bodies(toks);
    for (at, tr) in impls_in(toks, 0, toks.len()) {
        let t = &toks[at];
        if !judged(&tr)
            || f.is_test_line(t.line)
            || bodies.iter().any(|&(_, a, b)| a < at && at < b)
        {
            continue;
        }
        let around = macros_around(toks, at);
        // An impl by hand, inside `verus!` or in no macro, is judged with the file's other impls.
        let Some(call) = around.iter().rev().find(|&&n| n != "verus") else {
            continue;
        };
        if verified && around.last() == Some(&"verus") {
            continue;
        }
        // The file's other impls came first: one finding an impl.
        let told = |d: &Diagnostic| {
            d.file.as_deref() == Some(f.path.as_str()) && (d.line, d.col) == (t.line, t.col)
        };
        if out.iter().any(told) {
            continue;
        }
        out.push(
            Diagnostic::at(
                &f.path,
                t.line,
                t.col,
                format!(
                    "an impl of `{tr}`, a trait verified code relies on, is written in the argument of \
                     `{call}!`: Verus skips it, also when the call is inside `verus!`"
                ),
            )
            .help("write the impl directly inside `verus!` in a verified crate"),
        );
    }
}

/// The allow entries of one file that keep out no impl, or more than one (`used[k]` the impls entry `k` kept out).
fn report_allows(path: &str, allows: &[&Allow], used: &[usize], out: &mut Vec<Diagnostic>) {
    for (a, &n) in allows.iter().zip(used) {
        let (msg, help) = match n {
            0 => (
                format!("allow entry `{}` keeps out no finding", a.imp),
                "remove the entry: the impl is fixed or gone",
            ),
            1 => continue,
            _ => (
                format!("allow entry `{}` keeps out more than one impl", a.imp),
                "an entry names one impl: split the file, or give the impls distinct self types",
            ),
        };
        out.push(Diagnostic::at(path, 1, 1, msg).help(help));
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

    /// `verus_traits`: `Plain` (declared inside `verus!`, no ghost item an impl must give, no
    /// contract) is judged too. Inside `verus!` in a verified crate passes; outside `verus!`, in an
    /// unverified crate, or through a renaming import is refused; a rename of a `core::` trait is
    /// not a workspace trait.
    #[test]
    fn verus_traits_judge_every_impl_of_a_trait_declared_inside_verus() {
        let v = "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n[dependencies]\nt = { path = \"../t\" }\n";
        let src = "verus! {\nstruct A;\nimpl t::Plain for A {\n    fn run(&self) {}\n}\n}\n\
                   struct B;\nimpl t::Plain for B {\n    fn run(&self) {}\n}\n\
                   use t::Plain as P;\nstruct C;\nimpl P for C {\n    fn run(&self) {}\n}\n\
                   use core::marker::Send as Plain;\nstruct D;\nunsafe impl Plain for D {}\n";
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            ("v/Cargo.toml", v),
            ("v/src/lib.rs", src),
        ];
        let d = check_snippet("ghost_trait_impl", "verus_traits = true", &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        // B outside verus! (8), C through the rename (13), and the two renames themselves (11, 16: a
        // rename of a judged trait and a rename of core's Send to a judged name).
        assert_eq!(got, [8, 11, 13, 16], "{d:#?}");
        assert!(
            d[0].message.contains("is declared inside `verus!`"),
            "{d:#?}"
        );
        // Without the option `Plain` has nothing an impl must define, so nothing is refused.
        assert_eq!(check_snippet("ghost_trait_impl", "", &files).unwrap(), []);
        // In an unverified crate even an impl written inside `verus!` is refused.
        let u = unverified_crate("v");
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            ("v/Cargo.toml", u.as_str()),
            ("v/src/lib.rs", src),
        ];
        let got: Vec<_> = check_snippet("ghost_trait_impl", "verus_traits = true", &files)
            .unwrap()
            .iter()
            .map(|d| d.line)
            .collect();
        assert_eq!(got, [3, 8, 11, 13, 16]);
    }

    /// A `macro_rules!` body that writes an impl of a judged trait is judged by the text Verus sees:
    /// the impl inside `verus!` in the body, and each call in a verified crate.
    #[test]
    fn macro_rules_impls_are_judged_by_their_own_text() {
        const V: &str = "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n[dependencies]\nt = { path = \"../t\" }\n";
        const U: &str = "[package]\nname = \"u\"\n[dependencies]\nt = { path = \"../t\" }\nv = { path = \"../v\" }\n";
        // The impl is on line 3 of each body.
        let plain = "macro_rules! m {\n    ($x:ident) => {\n        impl t::Plain for $x {\n            fn run(&self) {}\n        }\n    };\n}\n";
        let own = "macro_rules! m {\n    ($x:ident) => { $crate::verus! {\n        impl t::Plain for $x {\n            fn run(&self) {}\n        }\n    } };\n}\n";
        let run = |v: &str, more: &[(&str, &str)]| -> Vec<(String, u32)> {
            let mut files = vec![
                TRAIT_CRATE,
                TRAIT_SRC,
                ("v/Cargo.toml", V),
                ("v/src/lib.rs", v),
                ("u/Cargo.toml", U),
            ];
            files.extend_from_slice(more);
            check_snippet("ghost_trait_impl", "verus_traits = true", &files)
                .unwrap()
                .iter()
                .map(|d| (d.file.clone().unwrap(), d.line))
                .collect()
        };
        let at_impl = [("v/src/lib.rs".to_string(), 3)];
        let (outside, inside) = ("struct A;\nm!(A);\n", "verus! {\nstruct A;\nm!(A);\n}\n");
        // Without a `verus!` of its own Verus skips the impl, wherever the call stands.
        assert_eq!(run(&format!("{plain}{outside}"), &[]), at_impl);
        assert_eq!(run(&format!("{plain}{inside}"), &[]), at_impl);
        // With it Verus checks the impl, wherever the call stands in a verified crate.
        assert_eq!(run(&format!("{own}{outside}"), &[]), []);
        assert_eq!(run(&format!("{own}{inside}"), &[]), []);
        // A `verus!` beside the impl is none around it.
        let beside = "macro_rules! m {\n    ($x:ident) => { $crate::verus! {}\n        impl t::Plain for $x { fn run(&self) {} }\n    };\n}\n";
        assert_eq!(run(&format!("{beside}{outside}"), &[]), at_impl);
        // A crate that Verus does not compile, called there directly or through another macro.
        let shipped = [("u/src/lib.rs", "struct B;\nv::m!(B);\n")];
        assert_eq!(run(own, &shipped), at_impl);
        let through =
            format!("{own}macro_rules! wrap {{\n    ($x:ident) => {{ $crate::m!($x); }};\n}}\n");
        assert_eq!(
            run(&through, &[("u/src/lib.rs", "struct B;\nv::wrap!(B);\n")]),
            at_impl
        );
        assert_eq!(run(&through, &[]), []);
        // Test code is out of scope, as it is for an impl by hand: both forms, a test file and a test module.
        let test_file = [("u/tests/a.rs", "struct B;\nv::m!(B);\n")];
        let test_mod = [(
            "u/src/lib.rs",
            "#[cfg(test)]\nmod tests {\n    struct B;\n    v::m!(B);\n}\n",
        )];
        for body in [plain, own] {
            assert_eq!(run(body, &test_file), []);
            assert_eq!(run(body, &test_mod), []);
        }
        // A macro that nobody calls writes no impl.
        assert_eq!(run(plain, &[]), []);
        // An impl handed to a macro as its argument (line 3): read only inside a `verus!` of the argument.
        let handed = "struct A;\npass! {\n    impl t::Plain for A { fn run(&self) {} }\n}\n";
        assert_eq!(run(handed, &[]), at_impl);
        assert_eq!(
            run(&format!("verus! {{ {} }}\n", handed.trim_end()), &[]),
            at_impl
        );
        assert_eq!(
            run(
                "struct A;\npass! { verus! {\n    impl t::Plain for A { fn run(&self) {} }\n} }\n",
                &[]
            ),
            []
        );
        assert_eq!(
            run(&format!("#[cfg(test)]\nmod tests {{\n{handed}}}\n"), &[]),
            []
        );
        assert_eq!(
            run(
                "struct A;\npass! { verus! { id! {\n    impl t::Plain for A { fn run(&self) {} }\n} } }\n",
                &[]
            ),
            at_impl
        );
        // The innermost macro counts: `verus!` hands `id!` on unexpanded, and a macro defined inside it too.
        let inner = "macro_rules! m {\n    ($x:ident) => { $crate::verus! { id! {\n        impl t::Plain for $x { fn run(&self) {} }\n    } } };\n}\n";
        assert_eq!(run(&format!("{inner}{outside}"), &[]), at_impl);
        let made = "macro_rules! m {\n    ($n:ident) => { $crate::verus! { macro_rules! $n { () => {\n        impl t::Plain for A { fn run(&self) {} }\n    } } } };\n}\n";
        assert_eq!(run(&format!("{made}m!(z);\nz!();\n"), &[]), at_impl);
        // A macro without its own `verus!`, called by a name handed on, or under another name.
        let each = "macro_rules! each {\n    ($c:ident) => { verus! { $c!(A); } };\n}\neach!(m);\n";
        assert_eq!(run(&format!("{plain}{each}"), &[]), at_impl);
        assert_eq!(run(&format!("{own}{each}"), &[]), []);
        assert_eq!(
            run(
                &format!("{plain}pub(crate) use m as n;\nverus! {{ n!(A); }}\n"),
                &[]
            ),
            at_impl
        );
        // A macro that calls itself and that nobody else calls writes no impl.
        let recursive = plain.replace("fn run(&self) {}", "fn run(&self) { m!(B); }");
        assert_eq!(run(&recursive, &[]), []);
        // Another trait, or the words in a string, are none of the rule's business.
        assert_eq!(
            run(
                "struct A;\npass! {\n    impl Clone for A {}\n}\nfn f() { say!(\"impl t::Plain for A {}\"); }\n",
                &[]
            ),
            []
        );
    }

    /// `verus_traits` refuses a rename of a judged trait (any module, `pub use` too) and a second
    /// trait of its name; a rename of a `core::` trait and a second name of an unjudged trait pass.
    #[test]
    fn verus_traits_refuse_renames_and_duplicate_names() {
        let v = "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n[dependencies]\nt = { path = \"../t\" }\n";
        let src = "mod m {\n    pub use t::Plain as Other;\n}\nuse core::marker::Send as Plain2;\npub trait Plain {\n    fn x(&self);\n}\npub trait CfgGhost {}\nmod n {\n    use core::marker::Send as Dev;\n}\n";
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            ("v/Cargo.toml", v),
            ("v/src/lib.rs", src),
        ];
        let d = check_snippet("ghost_trait_impl", "verus_traits = true", &files).unwrap();
        let got: Vec<(String, u32)> = d
            .iter()
            .map(|d| (d.file.clone().unwrap(), d.line))
            .collect();
        // the rename in `m` (v:2), core's Send renamed to the judged name `Dev` (v:10), and both declarations of `Plain` (t:7 and v:5); not the core rename,
        // not the second `CfgGhost` (declared outside `verus!`).
        assert_eq!(
            got,
            [
                ("t/src/lib.rs".to_string(), 7),
                ("v/src/lib.rs".to_string(), 2),
                ("v/src/lib.rs".to_string(), 5),
                ("v/src/lib.rs".to_string(), 10)
            ],
            "{d:#?}"
        );
    }

    /// A renaming import a macro writes is refused in a crate that reaches a judged trait; `as _`
    /// binds no name and passes, in a macro or not.
    #[test]
    fn a_rename_written_by_a_macro_is_refused_and_as_underscore_passes() {
        let v = "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n[dependencies]\nt = { path = \"../t\" }\n";
        let src = "macro_rules! by_macro {\n    ($p:path) => {\n        use $p as ByMacro;\n    };\n}\nby_macro!(t::Plain);\n\
                   use t::Plain as _;\nmacro_rules! scope {\n    () => {\n        use t::Plain as _;\n    };\n}\n";
        let d = check_snippet(
            "ghost_trait_impl",
            "verus_traits = true",
            &[
                TRAIT_CRATE,
                TRAIT_SRC,
                ("v/Cargo.toml", v),
                ("v/src/lib.rs", src),
            ],
        )
        .unwrap();
        let got: Vec<u32> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [3], "{d:#?}");
        assert!(
            d[0].message
                .contains("macro `by_macro!` writes a renaming import"),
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
    fn allow_never_hides_a_missing_ghost_item_and_names_one_impl() {
        let manifest = unverified_crate("u");
        // `Dev` has a ghost item: its E0046 finding stays whatever the allow list says.
        let files = [
            TRAIT_CRATE,
            TRAIT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            (
                "u/src/lib.rs",
                "struct A;\nimpl t::Dev for A { fn run(&mut self) -> u64 { 0 } }\n",
            ),
        ];
        let cfg = "contracts = true\nallow = [{ file = \"u/src/lib.rs\", impl = \"Dev for A\" }]";
        let d = check_snippet("ghost_trait_impl", cfg, &files).unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d.iter().any(|d| d.message.contains("ghost items `code`")),
            "{d:#?}"
        );
        assert!(
            d.iter().any(|d| d.message.contains("keeps out no finding")),
            "{d:#?}"
        );
        // One entry that matches two impls (same trait, same self type name) is a finding.
        let files = [
            TRAIT_CRATE,
            CONTRACT_SRC,
            ("u/Cargo.toml", manifest.as_str()),
            (
                "u/src/lib.rs",
                "mod a { pub struct A; impl t::Quiet for A { fn q(&self) {} fn h(&self) -> u64 { 0 } } }\n\
                 mod b { pub struct A; impl t::Quiet for A { fn q(&self) {} fn h(&self) -> u64 { 0 } } }\n",
            ),
        ];
        let cfg = "contracts = true\nallow = [{ file = \"u/src/lib.rs\", impl = \"Quiet for A\" }]";
        let d = check_snippet("ghost_trait_impl", cfg, &files).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.contains("keeps out more than one impl"),
            "{d:#?}"
        );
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
