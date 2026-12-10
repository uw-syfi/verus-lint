//! The rule interface and the registry built-in and project rules share.

use crate::config::Level;
use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use std::collections::BTreeMap;

/// A rule's blast radius: what a change to one file can change in its findings. The runner
/// uses it for `--changed`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scope {
    /// Findings in a file depend on that file alone.
    File,
    /// Findings depend on every file of the crate (a crate size cap).
    Crate,
    /// Findings depend on the whole workspace or on non-source files (a ledger).
    Workspace,
}

impl Scope {
    /// Lower-case name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::File => "file",
            Self::Crate => "crate",
            Self::Workspace => "workspace",
        }
    }
}

/// A source-level rule. Built-in and project rules implement the same trait.
///
/// A rule reads the facts of [`ParsedFile`] and [`WorkspaceCtx`] and pushes [`Diagnostic`]s. The
/// runner decides which files it sees (the instance's `include`/`exclude`), whether test code is
/// judged, its level, and which findings `--changed` keeps; a rule never filters paths itself.
pub trait AstRule: Send + Sync {
    /// The rule's id (the `kind` of an `[ast.rules.<id>]` instance).
    fn id(&self) -> &'static str;
    /// Level when the instance sets none.
    fn default_level(&self) -> Level {
        Level::Deny
    }
    /// Blast radius, for `--changed`.
    fn scope(&self) -> Scope {
        Scope::File
    }
    /// Check one in-scope file.
    fn check_file(&self, _file: &ParsedFile, _ctx: &WorkspaceCtx<'_>, _out: &mut Vec<Diagnostic>) {}
    /// Check the workspace as a whole (crate caps, ledgers), after every file.
    fn check_workspace(&self, _ctx: &WorkspaceCtx<'_>, _out: &mut Vec<Diagnostic>) {}
}

/// Builds a rule from its instance parameters (the keys of `[ast.rules.<id>]` the runner does
/// not own). Unknown or malformed parameters are errors.
pub type Factory = fn(&toml::Table) -> Result<Box<dyn AstRule>>;

/// Rules by id: the built-ins, plus any a project registers.
#[derive(Clone, Default)]
pub struct RuleRegistry {
    kinds: BTreeMap<&'static str, (Factory, &'static str)>,
}

impl RuleRegistry {
    /// An empty registry.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// The built-in rules ([`crate::rules`]).
    #[must_use]
    pub fn with_builtins() -> Self {
        let mut r = Self::new();
        crate::rules::register_builtins(&mut r);
        r
    }

    /// Register a rule under `id` with a one-line summary. A later registration of the same id
    /// replaces the earlier one.
    pub fn register(
        &mut self,
        id: &'static str,
        summary: &'static str,
        factory: Factory,
    ) -> &mut Self {
        self.kinds.insert(id, (factory, summary));
        self
    }

    /// The factory for `id`.
    #[must_use]
    pub fn get(&self, id: &str) -> Option<Factory> {
        self.kinds.get(id).map(|(f, _)| *f)
    }

    /// `(id, summary)` of every registered rule.
    pub fn list(&self) -> impl Iterator<Item = (&'static str, &'static str)> + '_ {
        self.kinds.iter().map(|(k, (_, s))| (*k, *s))
    }
}

/// Deserialize a rule's parameters into its typed config, refusing unknown keys when the type
/// says so (`#[serde(deny_unknown_fields)]`).
///
/// # Errors
/// Parameters that do not match the type.
pub fn params<T: serde::de::DeserializeOwned>(rule: &str, t: &toml::Table) -> Result<T> {
    toml::Value::Table(t.clone())
        .try_into()
        .map_err(|e| anyhow::anyhow!("rule `{rule}`: {e}"))
}
