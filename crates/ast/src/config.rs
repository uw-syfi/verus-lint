//! The `[ast]` section of `verus-lint.toml`: which rule instances run, where, and how loudly.
//!
//! ```toml
//! [ast]
//! test_files = ["**/tests/**", "**/tests.rs", "**/test.rs"]   # the default
//!
//! [ast.rules.no-exec-in-spec]          # an instance id of your choosing
//! kind = "no_exec_layers"              # the rule; defaults to the instance id
//! level = "deny"                       # deny | warn | allow; default: the rule's own
//! include = ["spec/**"]                # files the instance sees (default: all)
//! exclude = []                         # files it never sees
//! tests = false                        # also judge test code (default false)
//! overridable = false                  # honor `// verus-lint: allow(<id>): <reason>` (default false)
//! # any other key is the rule's own parameter
//! ```

use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

/// How a rule instance's findings count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Level {
    /// The instance does not run.
    Allow,
    /// Findings are printed and never fail the run.
    Warn,
    /// Findings fail the run (exit status 1).
    Deny,
}

impl Level {
    /// The word printed before a finding.
    #[must_use]
    pub const fn word(self) -> &'static str {
        match self {
            Self::Allow => "allow",
            Self::Warn => "warning",
            Self::Deny => "error",
        }
    }
}

/// One `[ast.rules.<id>]` table.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct RuleInstanceCfg {
    /// The rule (a registered id); defaults to the instance id.
    pub kind: Option<String>,
    /// Overrides the rule's default level.
    pub level: Option<Level>,
    /// Workspace-relative file globs the instance sees; empty means every file.
    #[serde(default)]
    pub include: Vec<String>,
    /// Workspace-relative file globs the instance never sees.
    #[serde(default)]
    pub exclude: Vec<String>,
    /// Judge test code too (test files and `#[cfg(test)]` items). Default: skip it.
    #[serde(default)]
    pub tests: bool,
    /// Findings may be kept out with a comment on the line or just above it:
    /// `// verus-lint: allow(<instance id or rule>): <reason>`. Default: no override.
    #[serde(default)]
    pub overridable: bool,
    /// Every other key: the rule's own parameters.
    #[serde(flatten)]
    pub params: toml::Table,
}

fn default_test_files() -> Vec<String> {
    vec![
        "**/tests/**".into(),
        "**/tests.rs".into(),
        "**/test.rs".into(),
    ]
}

/// The `[ast]` section.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AstConfig {
    /// Workspace root, relative to the config file's directory (default: that directory).
    #[serde(default)]
    pub root: Option<String>,
    /// Globs of files that are test code as a whole.
    #[serde(default = "default_test_files")]
    pub test_files: Vec<String>,
    /// Directory names never walked (besides `target` and hidden directories).
    #[serde(default)]
    pub skip_dirs: Vec<String>,
    /// Rule instances by id.
    #[serde(default)]
    pub rules: BTreeMap<String, RuleInstanceCfg>,
}

impl Default for AstConfig {
    fn default() -> Self {
        Self {
            root: None,
            test_files: default_test_files(),
            skip_dirs: Vec::new(),
            rules: BTreeMap::new(),
        }
    }
}

impl AstConfig {
    /// Parse the `[ast]` section of a whole `verus-lint.toml` text (other sections are ignored).
    ///
    /// # Errors
    /// Malformed TOML or an `[ast]` section that does not match the schema.
    pub fn from_toml(text: &str) -> Result<Self> {
        let mut doc: toml::Table = toml::from_str(text).context("parsing the config")?;
        match doc.remove("ast") {
            None => Ok(Self::default()),
            Some(toml::Value::Table(t)) => t.try_into().context("the [ast] section"),
            Some(_) => bail!("`ast` must be a table"),
        }
    }

    /// Read and parse a config file.
    ///
    /// # Errors
    /// Unreadable file, or as [`Self::from_toml`].
    pub fn load(path: &Path) -> Result<Self> {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        Self::from_toml(&text).with_context(|| format!("in {}", path.display()))
    }
}
