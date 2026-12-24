//! `data_only_crates`: a crate that holds data, and nothing that runs behind its user's back.
//!
//! Verified code may take values of a crate Verus does not check, as long as those values are only data. Dropping,
//! cloning, comparing, ordering, hashing or printing a value runs code its user never names, so in a data crate that
//! code is what the compiler derives, over fields for which the same holds. The rule judges every workspace crate
//! whose directory matches one of the `crates` globs; with none, it passes.
//!
//! For each such crate, a finding is:
//!
//! * **its manifest**: `verify = true` under `[package.metadata.verus]`, a dependency that is not a crate the rule
//!   judges (normal, dev, build or target-only, optional, renamed or inherited from the workspace), a build script, a
//!   binary, a procedural macro library, or a library root other than `src/lib.rs`;
//! * **unsafe code**: a root without a plain `#![forbid(unsafe_code)]`, or the word `unsafe` in any of its files;
//! * **an impl of a trait**, whatever the trait, and a derive that `derives` does not list;
//! * **an inherent method** with the name of one of those traits' methods (`x.clone()` would call it);
//! * **a field that is not data**: a type that is neither built in, nor in `types`, nor declared by a judged crate; a
//!   `dyn`, `impl`, raw pointer or `&mut` type; a type parameter on a struct or enum. An alias is judged as a field is;
//! * **code out of sight**: `macro_rules!`, a macro that is not one of the standard library's common ones or that
//!   stands where an item does, an item inside a macro's arguments, an attribute the rule does not know (`path` and
//!   `automatically_derived` among them). That the lint read the file of every `mod` is rule `unread_mod`'s to say: enable it beside this one;
//! * **an import that hides a name**: a re-export from the standard library, a glob of it, a renaming `use`, and an
//!   import from it with the name of a judged crate's type or module, or of another type of `types`;
//! * **a crate the workspace does not list**: a `Cargo.toml` under one of the globs whose directory `members` leaves out.
//!   Cargo still builds it when a member depends on it by path.
//!
//! What the rule cannot parse or settle is a finding. Free functions, inherent methods and trait declarations are
//! free. Code under exactly `#[cfg(test)]`, and the crate's `tests/`, `benches/` and `examples/`, never reach a user:
//! only the manifest and the word `unsafe` are judged there. `include`, `exclude` and `tests` do not narrow the rule.
//!
//! ```toml
//! [ast.rules.wire-data-only]
//! kind = "data_only_crates"
//! crates = ["wire/**"]                                # globs of crate directories
//! derives = ["Clone", "Copy", "Debug", "PartialEq"]   # the derives they may use
//! # the standard library's types a field may have, by full path: `std::io::Result` is not `std::result::Result`
//! types = ["std::boxed::Box", "std::option::Option", "std::string::String", "std::vec::Vec"]
//! ```

mod manifest;
mod source;
#[cfg(test)]
mod tests;

use crate::diag::Diagnostic;
use crate::registry::{AstRule, Scope, params, sole_instance};
use crate::workspace::{CrateInfo, WorkspaceCtx, globset};
use anyhow::{Result, anyhow, bail};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "data_only_crates";
/// One-line summary.
pub const SUMMARY: &str = "a data crate holds data and derives: no trait impl, no unsafe, no dependency outside its kind, no field that runs code";

const HELP: &str = "a data crate holds plain data, derives, functions and trait declarations; put anything else in the crate that uses it";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    crates: Vec<String>,
    derives: BTreeSet<String>,
    types: BTreeSet<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    crates: GlobSet,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, a bad glob, or no glob at all.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.crates.is_empty() {
        bail!("rule `{ID}`: `crates` names no directory");
    }
    if let Some(t) = p.types.iter().find(|t| !t.starts_with("std::")) {
        bail!("rule `{ID}`: `types` entry `{t}` is not a full path from `std::`");
    }
    let crates = globset(&p.crates).map_err(|e| anyhow!("rule `{ID}`: crates: {e}"))?;
    Ok(Box::new(Rule { p, crates }))
}

/// The crates that the one instance of this rule in config file `file` judges.
///
/// # Errors
/// The file cannot be read, or holds no single such instance.
pub(crate) fn crates_of(ctx: &WorkspaceCtx<'_>, file: &str) -> Result<GlobSet> {
    let own = sole_instance(ctx, file, ID, &["crates", "derives", "types"])?;
    let p: Params = params(ID, &own)?;
    globset(&p.crates).map_err(|e| anyhow!("`{file}`: crates: {e}"))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let judged: Vec<&CrateInfo> = ctx
            .crates()
            .iter()
            .filter(|c| self.crates.is_match(&c.dir))
            .collect();
        let mut found = Vec::new();
        for g in &self.p.crates {
            // The directory the glob starts from: its segments before the first with a wildcard.
            let fixed = g
                .split('/')
                .take_while(|s| !s.contains(['*', '?', '[', '{']));
            for f in ctx.ws.list(&fixed.collect::<Vec<_>>().join("/"), "toml") {
                let Some(dir) = f.strip_suffix("/Cargo.toml") else {
                    continue;
                };
                if self.crates.is_match(dir) && !judged.iter().any(|c| c.dir == dir) {
                    found.push(format!("{f}: a crate the workspace's `members` leave out"));
                }
            }
        }
        found.dedup();
        for c in &judged {
            manifest::check(ctx, c, &judged, &mut found);
        }
        source::check(ctx, &judged, &self.p.derives, &self.p.types, &mut found);
        let help = self.p.help.as_deref().unwrap_or(HELP);
        out.extend(
            found
                .into_iter()
                .map(|m| Diagnostic::workspace(m).help(help)),
        );
    }
}
