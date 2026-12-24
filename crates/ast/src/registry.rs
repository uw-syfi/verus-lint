//! The rule interface and the registry built-in and project rules share.

use crate::config::Level;
use crate::diag::Diagnostic;
use crate::names::NameParam;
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

/// One registered rule.
#[derive(Clone, Copy)]
struct Registered {
    factory: Factory,
    summary: &'static str,
    names: Option<&'static [NameParam]>,
}

/// Rules by id: the built-ins, plus any a project registers.
#[derive(Clone, Default)]
pub struct RuleRegistry {
    kinds: BTreeMap<&'static str, Registered>,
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
    /// replaces the earlier one. The `rule_names` rule refuses an instance of a rule registered this way, since it
    /// cannot know which of its names to resolve: use [`Self::register_with_names`].
    pub fn register(
        &mut self,
        id: &'static str,
        summary: &'static str,
        factory: Factory,
    ) -> &mut Self {
        self.kinds.insert(
            id,
            Registered {
                factory,
                summary,
                names: None,
            },
        );
        self
    }

    /// [`Self::register`], saying which of the rule's parameters hold names of the workspace (none: `&[]`).
    pub fn register_with_names(
        &mut self,
        id: &'static str,
        summary: &'static str,
        factory: Factory,
        names: &'static [NameParam],
    ) -> &mut Self {
        self.kinds.insert(
            id,
            Registered {
                factory,
                summary,
                names: Some(names),
            },
        );
        self
    }

    /// Which parameters of rule `id` hold names; `None` when it is unknown or never said.
    #[must_use]
    pub fn names(&self, id: &str) -> Option<&'static [NameParam]> {
        self.kinds.get(id).and_then(|r| r.names)
    }

    /// The factory for `id`.
    #[must_use]
    pub fn get(&self, id: &str) -> Option<Factory> {
        self.kinds.get(id).map(|r| r.factory)
    }

    /// `(id, summary)` of every registered rule.
    pub fn list(&self) -> impl Iterator<Item = (&'static str, &'static str)> + '_ {
        self.kinds.iter().map(|(k, r)| (*k, r.summary))
    }
}

/// The parameters `keys` of the one instance of rule `kind` in config file `file` (workspace-relative), for a rule that
/// reads another rule's lists instead of repeating them.
///
/// # Errors
/// The file cannot be read, or holds no single instance of the rule.
pub(crate) fn sole_instance(
    ctx: &WorkspaceCtx<'_>,
    file: &str,
    kind: &str,
    keys: &[&str],
) -> Result<toml::Table> {
    let text = ctx
        .read(file)
        .ok_or_else(|| anyhow::anyhow!("`{file}` cannot be read"))?;
    let doc: toml::Table = toml::from_str(&text).map_err(|e| anyhow::anyhow!("`{file}`: {e}"))?;
    let rules = doc
        .get("ast")
        .and_then(|a| a.get("rules")?.as_table())
        .into_iter()
        .flatten();
    let mut found = rules.filter(|(id, t)| {
        let given = t.get("kind").and_then(toml::Value::as_str);
        given.unwrap_or(id) == kind
    });
    let (Some((_, t)), None) = (found.next(), found.next()) else {
        anyhow::bail!("`{file}` holds no single instance of rule `{kind}`");
    };
    Ok(t.as_table()
        .into_iter()
        .flatten()
        .filter(|(k, _)| keys.contains(&k.as_str()))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect())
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
