//! `crate_classes`: every crate of the workspace is in exactly one class.
//!
//! A workspace that mixes verified and plain Rust has four kinds of crate, and which one a crate is decides what may
//! be believed about its code:
//!
//! * **verified**: Verus checks it. Read from the manifest (`[package.metadata.verus] verify = true`), so it is
//!   written once, and a new verified crate is in the class from its first commit;
//! * **proposer** (`proposer`, globs of crate directories): plain Rust whose output is data a verified check judges;
//! * **trusted** (`trusted`, globs of crate directories): plain Rust that is taken on trust;
//! * **shell** (`shell`, globs of crate directories): plain Rust that runs outside what is claimed (a server's front, a
//!   tool, a test harness).
//!
//! A trusted crate may hold verified files too: name it in `trusted_verified` (exact directories), and its class stays
//! trusted although its manifest says `verify = true`.
//!
//! Findings: a crate in no class, a crate in two, and an entry that decides nothing (a glob that matches no crate, a
//! `trusted_verified` directory that is not both). Every crate of the workspace is judged: `include`, `exclude` and
//! `tests` do not narrow it, so no crate is left out unsaid.
//!
//! With a `tiers` table the rule also judges what each crate uses, by its normal and build dependencies (every spelling
//! Cargo reads: renamed, `workspace = true`, `[target.*]`, optional). A file of another crate that it compiles as its own is
//! such a use too: by `#[path]`, or as the `path` of `[lib]` or `[[bin]]` or the build script. Test dependencies are not
//! judged.
//!
//! | A crate that is | may use |
//! | --- | --- |
//! | verified | verified, `ground` and `data` crates |
//! | trusted or `assembly` | these, trusted and `assembly` crates, and the packages `outside` lists for it |
//! | a proposer or a shell | anything; no crate above may use it |
//!
//! * `ground`: packages (`vstd`), and directories of verified or trusted crates that have no executable function; a
//!   ground crate uses what a verified one may;
//! * `data`: the config file that holds the `data_only_crates` instance, whose crates these are;
//! * `assembly`: verified crates that pick a trusted one, and use at least one;
//! * `outside`: by crate, the packages from outside the workspace;
//! * `exceptions`: what breaks the rule today, each with the task that removes it in `until`: an edge
//!   (`crate`, `uses`), or an item (`item = "<file>::<item>"`, `has`). One entry covers one breach.
//!
//! An excepted `external_body` function calls plain Rust that nothing checks. `lines` holds that down: the code lines of the function and of
//! each function of its crate outside `verus!` that it reaches through such functions (tests, comments and blank lines are none). More than
//! `lines` is a finding, and so is fewer, until the entry has the smaller number, or an entry without it.
//!
//! A verified or an assembly crate also holds no `external_body` and no `unsafe`, tests included. Every entry names one
//! crate, package or item, never a glob, and an entry that decides nothing is a finding, so the exceptions only shrink.
//!
//! These two words are all it looks for: that a crate is verified says no more here. Other rules judge the rest:
//! `tcb_boundary` (`assume`, `admit`, `assume_specification`, `axiom fn`, `verifier::external`), `unread_mod` and
//! `declared_reads` (`include!` and other files a build reads). No rule judges where a package comes from (a fork,
//! `[patch]`).
//!
//! ```toml
//! [ast.rules.crate-classes]
//! kind = "crate_classes"
//! proposer = ["models/*"]
//! trusted = ["tcb/*"]
//! shell = ["server"]
//! trusted_verified = ["tcb/records"]
//!
//! [ast.rules.crate-classes.tiers]
//! ground = ["vstd"]
//! data = "lint.d/data.toml"
//! assembly = ["roots/gpu"]
//! outside = { "tcb/codec" = ["serde"] }
//! exceptions = [
//!   { crate = "engine", uses = "tcb/records", until = "TASK-1" },
//!   { item = "engine/src/files.rs::Store::read", has = "external_body", lines = 41, until = "TASK-2" },
//! ]
//! ```

mod tiers;

use crate::diag::Diagnostic;
use crate::registry::{AstRule, Scope, params, sole_instance};
use crate::workspace::{CrateInfo, WorkspaceCtx, globset};
use anyhow::{Result, anyhow};
use globset::GlobSet;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "crate_classes";
/// One-line summary.
pub const SUMMARY: &str = "every crate is verified, a proposer, trusted or shell (exactly one), and uses only what its tier may";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    proposer: Vec<String>,
    #[serde(default)]
    trusted: Vec<String>,
    #[serde(default)]
    shell: Vec<String>,
    #[serde(default)]
    trusted_verified: Vec<String>,
    tiers: Option<tiers::Tiers>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    proposer: GlobSet,
    trusted: GlobSet,
    shell: GlobSet,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or a bad glob.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(build(t)?))
}

fn build(t: &toml::Table) -> Result<Rule> {
    let p: Params = params(ID, t)?;
    if let Some(t) = &p.tiers {
        t.validate()
            .map_err(|e| anyhow!("rule `{ID}`: tiers: {e}"))?;
    }
    let proposer = globset(&p.proposer).map_err(|e| anyhow!("rule `{ID}`: proposer: {e}"))?;
    let trusted = globset(&p.trusted).map_err(|e| anyhow!("rule `{ID}`: trusted: {e}"))?;
    let shell = globset(&p.shell).map_err(|e| anyhow!("rule `{ID}`: shell: {e}"))?;
    Ok(Rule {
        p,
        proposer,
        trusted,
        shell,
    })
}

/// The classes a config file gives, for a rule that judges by class: the file's one instance of this rule.
pub(crate) struct Classes(Rule);

impl Classes {
    /// The names a crate's class can have.
    pub const ALL: [&'static str; 4] = ["verified", "proposer", "trusted", "shell"];

    /// Read `file` (workspace-relative).
    pub fn read(ctx: &WorkspaceCtx<'_>, file: &str) -> Result<Self> {
        // Only the lists: the other keys are the runner's.
        let lists = ["proposer", "trusted", "shell", "trusted_verified"];
        let own = sole_instance(ctx, file, ID, &lists)?;
        Ok(Self(build(&own)?))
    }

    /// The one class of `c`; `None` when it is in none or in several.
    pub fn of(&self, c: &CrateInfo) -> Option<&'static str> {
        self.0.class(c)
    }
}

impl Rule {
    /// The one class of `c`, by its name in [`Classes::ALL`]; `None` when it is in none or in several.
    fn class(&self, c: &CrateInfo) -> Option<&'static str> {
        let [one] = self.classes(c)[..] else {
            return None;
        };
        Classes::ALL.into_iter().find(|n| one.starts_with(n))
    }

    /// The classes `c` is in, as the config and its manifest say.
    fn classes(&self, c: &CrateInfo) -> Vec<&'static str> {
        let trusted = self.trusted.is_match(&c.dir);
        let mut out = Vec::new();
        if c.verified && !(trusted && self.p.trusted_verified.contains(&c.dir)) {
            out.push("verified (its manifest sets verify = true)");
        }
        if self.proposer.is_match(&c.dir) {
            out.push("proposer");
        }
        if trusted {
            out.push("trusted");
        }
        if self.shell.is_match(&c.dir) {
            out.push("shell");
        }
        out
    }

    /// One finding per config entry that decides nothing.
    fn stale(&self, crates: &[CrateInfo], out: &mut Vec<Diagnostic>) {
        for (key, set, globs) in [
            ("proposer", &self.proposer, &self.p.proposer),
            ("trusted", &self.trusted, &self.p.trusted),
            ("shell", &self.shell, &self.p.shell),
        ] {
            let mut live = vec![false; globs.len()];
            for i in crates.iter().flat_map(|c| set.matches(&c.dir)) {
                live[i] = true;
            }
            for (g, _) in globs.iter().zip(live).filter(|(_, live)| !live) {
                out.push(
                    Diagnostic::workspace(format!("{key} entry `{g}`: matches no crate"))
                        .help("delete the entry, or correct the directory"),
                );
            }
        }
        for d in &self.p.trusted_verified {
            let live = crates
                .iter()
                .any(|c| c.dir == *d && c.verified && self.trusted.is_match(d));
            if !live {
                out.push(
                    Diagnostic::workspace(format!(
                        "trusted_verified entry `{d}`: not a crate that is both in `trusted` and verified by its manifest"
                    ))
                    .help("delete the entry, or correct the directory"),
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
        for c in ctx.crates() {
            let classes = self.classes(c);
            let wrong = match classes.len() {
                0 => "in no class (verified, proposer, trusted or shell)".to_string(),
                1 => continue,
                _ => format!("in {} classes: {}", classes.len(), classes.join(", ")),
            };
            out.push(
                Diagnostic::workspace(format!("{}: crate `{}` is {wrong}", c.dir, c.name)).help(
                    self.p.help.clone().unwrap_or_else(|| {
                        "give the crate exactly one: verify = true in its manifest, or one entry in `proposer`, \
                         `trusted` or `shell` (a trusted crate with verified files also goes in `trusted_verified`)"
                            .into()
                    }),
                ),
            );
        }
        self.stale(ctx.crates(), out);
        if let Some(t) = &self.p.tiers {
            t.check(ctx, &|c| self.class(c), out);
        }
    }
}

#[cfg(test)]
mod tests;
