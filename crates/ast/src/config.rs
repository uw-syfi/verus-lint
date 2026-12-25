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
//! report_unused_exclude = false        # report each `exclude` entry that keeps out no finding (default false)
//! report_unused_allow = false          # report each allow comment that keeps out no finding (needs overridable)
//! counts = {}                          # files that hold exactly so many findings, kept out: a list that only shrinks
//! absent = []                          # names it uses that no item may define (read by the rule_names rule)
//! # any other key is the rule's own parameter
//! ```
//!
//! Rule instances may also live in other files, one per instance if you like, so parallel
//! changes to different instances never touch the same file. A top-level `include` in the main
//! config lists paths relative to the config file's directory; each is a directory (every
//! `*.toml` in it, sorted by name, not recursive) or one file:
//!
//! ```toml
//! include = ["verus-lint.d"]   # top level: before any [table] header
//!
//! [ast]
//! test_files = ["**/tests/**"]
//! ```
//!
//! An included file holds only `[ast.rules.<id>]` tables. An instance id defined in two files
//! (the main file counts) is an error naming both files.

use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// How a rule instance's findings count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Level {
    /// The instance does not run.
    Allow,
    /// Findings are printed as lines of a report: nothing to fix, and they never fail the run.
    Note,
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
            Self::Note => "note",
            Self::Warn => "warning",
            Self::Deny => "error",
        }
    }
}

/// One `[ast.rules.<id>]` table.
#[derive(Debug, Clone, Default, Deserialize)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "each flag is one TOML key of the instance table"
)]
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
    /// Report each `exclude` entry that keeps out no finding: an allowlist that only shrinks.
    /// An entry counts as used when the instance, run with `exclude` ignored, reports at least one
    /// finding (after allow comments and the test-code policy) in a file the entry matches; a glob
    /// is used when it keeps out a finding in at least one file. Skipped on `--changed` runs, which
    /// see only some files. Default: off.
    #[serde(default)]
    pub report_unused_exclude: bool,
    /// Report each allow comment naming the instance (or its rule) that keeps out no finding, so
    /// a baseline kept as comments beside the code only shrinks, as an `exclude` list does with
    /// `report_unused_exclude`. Needs `overridable`. A comment with no reason counts as used: the
    /// finding it fails to keep out already names it. Skipped on `--changed` runs. Default: off.
    #[serde(default)]
    pub report_unused_allow: bool,
    /// Files whose findings are kept out while they are exactly so many, by workspace-relative path: `{ "a/b.rs" = 4 }`. With
    /// more, every finding of the file is reported; with fewer, the entry is, until its number is lowered (or its line deleted
    /// at none). So the numbers say what is left of a clean-up. A `--changed` run does not report fewer. Default: none.
    #[serde(default)]
    pub counts: BTreeMap<String, usize>,
    /// Names the instance uses that no item of the workspace defines, on purpose: a design that must not come back, or
    /// a word of the language or a library. The `rule_names` rule refuses any other name that resolves to nothing, and
    /// refuses an entry here once something defines it. Default: none.
    #[serde(default)]
    pub absent: Vec<String>,
    /// The file this table came from, set by [`AstConfig::load`] when the config has an
    /// `include`; `None` otherwise. Errors about the instance name it.
    #[serde(skip)]
    pub source: Option<PathBuf>,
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
    /// Directory names never walked (besides `target` and `.git`).
    #[serde(default)]
    pub skip_dirs: Vec<String>,
    /// Cargo features whose gated code is test code (`#[cfg(feature = "x")]` or
    /// `#[cfg(any(test, feature = "x"))]`): development-only test support, never enabled by a normal
    /// build. Each entry is `<crate>/<feature>` (that crate's feature only) or `<feature>` (every
    /// crate's). Default: none.
    #[serde(default)]
    pub test_features: Vec<String>,
    /// Rule instances by id.
    #[serde(default)]
    pub rules: BTreeMap<String, RuleInstanceCfg>,
    /// The main config file, set by [`Self::load`]; `None` for a config parsed from text.
    #[serde(skip)]
    pub path: Option<PathBuf>,
}

impl Default for AstConfig {
    fn default() -> Self {
        Self {
            root: None,
            test_files: default_test_files(),
            skip_dirs: Vec::new(),
            test_features: Vec::new(),
            rules: BTreeMap::new(),
            path: None,
        }
    }
}

impl RuleInstanceCfg {
    /// The config file this table is in: its `source`, else the main config `main`.
    #[must_use]
    pub fn file<'a>(&'a self, main: Option<&'a Path>) -> Option<&'a Path> {
        self.source.as_deref().or(main)
    }

    /// `[ast.rules.<id>]`, preceded by the file it came from when that is known.
    #[must_use]
    pub fn location(&self, id: &str) -> String {
        self.source.as_ref().map_or_else(
            || format!("[ast.rules.{id}]"),
            |p| format!("{}: [ast.rules.{id}]", p.display()),
        )
    }
}

/// The main config's top-level `include` list.
fn include_list(doc: &mut toml::Table) -> Result<Vec<String>> {
    doc.remove("include").map_or_else(
        || Ok(Vec::new()),
        |v| {
            v.try_into()
                .context("`include` must be an array of path strings")
        },
    )
}

/// The config files one `include` entry names: the file itself, or every `*.toml` directly in
/// the directory, sorted by name.
fn include_files(base: &Path, entry: &str, main: &Path) -> Result<Vec<PathBuf>> {
    let p = base.join(entry);
    if p.is_file() {
        return Ok(vec![p]);
    }
    if !p.is_dir() {
        bail!(
            "include `{entry}` in {}: {} is neither a file nor a directory",
            main.display(),
            p.display()
        );
    }
    let mut files = Vec::new();
    for e in std::fs::read_dir(&p).with_context(|| format!("reading {}", p.display()))? {
        let path = e
            .with_context(|| format!("reading {}", p.display()))?
            .path();
        if path.extension().is_some_and(|x| x == "toml") && path.is_file() {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

/// The `[ast.rules.<id>]` tables of one included file; any other content is an error.
fn included_rules(path: &Path) -> Result<BTreeMap<String, RuleInstanceCfg>> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let mut doc: toml::Table =
        toml::from_str(&text).with_context(|| format!("parsing {}", path.display()))?;
    let only = "an included config file may hold only [ast.rules.<id>] tables";
    let ast = match doc.remove("ast") {
        None => toml::Table::new(),
        Some(toml::Value::Table(t)) => t,
        Some(_) => bail!("{}: `ast` must be a table ({only})", path.display()),
    };
    if let Some(k) = doc.keys().next() {
        bail!(
            "{}: top-level key `{k}` is not allowed ({only})",
            path.display()
        );
    }
    let mut rules = toml::Table::new();
    for (k, v) in ast {
        match (k.as_str(), v) {
            ("rules", toml::Value::Table(t)) => rules = t,
            ("rules", _) => bail!("{}: `ast.rules` must be a table", path.display()),
            (k, _) => bail!("{}: key `ast.{k}` is not allowed ({only})", path.display()),
        }
    }
    let mut out = BTreeMap::new();
    for (id, v) in rules {
        let toml::Value::Table(t) = v else {
            bail!("{}: `ast.rules.{id}` must be a table", path.display());
        };
        let mut icfg: RuleInstanceCfg = t
            .try_into()
            .with_context(|| format!("{}: [ast.rules.{id}]", path.display()))?;
        icfg.source = Some(path.to_path_buf());
        out.insert(id, icfg);
    }
    Ok(out)
}

impl AstConfig {
    /// Parse the `[ast]` section of a whole `verus-lint.toml` text (other sections are ignored).
    ///
    /// # Errors
    /// Malformed TOML, an `[ast]` section that does not match the schema, or a top-level
    /// `include` (resolving it needs the file's path: use [`Self::load`]).
    pub fn from_toml(text: &str) -> Result<Self> {
        let mut doc: toml::Table = toml::from_str(text).context("parsing the config")?;
        if !include_list(&mut doc)?.is_empty() {
            bail!("`include` paths are relative to the config file; load it with AstConfig::load");
        }
        Self::from_doc(doc)
    }

    fn from_doc(mut doc: toml::Table) -> Result<Self> {
        match doc.remove("ast") {
            None => Ok(Self::default()),
            Some(toml::Value::Table(t)) => t.try_into().context("the [ast] section"),
            Some(_) => bail!("`ast` must be a table"),
        }
    }

    /// Read and parse a config file, merging the rule instances of the files its top-level
    /// `include` names.
    ///
    /// # Errors
    /// Unreadable file, as [`Self::from_toml`], a missing include path, an included file with
    /// anything besides `[ast.rules.<id>]` tables, or an instance id defined in two files.
    pub fn load(path: &Path) -> Result<Self> {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let mut doc: toml::Table = toml::from_str(&text)
            .context("parsing the config")
            .with_context(|| format!("in {}", path.display()))?;
        let include = include_list(&mut doc).with_context(|| format!("in {}", path.display()))?;
        let mut cfg = Self::from_doc(doc).with_context(|| format!("in {}", path.display()))?;
        cfg.path = Some(path.to_path_buf());
        if include.is_empty() {
            return Ok(cfg);
        }
        for icfg in cfg.rules.values_mut() {
            icfg.source = Some(path.to_path_buf());
        }
        let base = path.parent().unwrap_or_else(|| Path::new("."));
        for entry in &include {
            for file in include_files(base, entry, path)? {
                for (id, icfg) in included_rules(&file)? {
                    if let Some(prev) = cfg.rules.get(&id) {
                        bail!(
                            "rule instance `{id}` is defined twice: in {} and in {}",
                            prev.source.as_deref().unwrap_or(path).display(),
                            file.display()
                        );
                    }
                    cfg.rules.insert(id, icfg);
                }
            }
        }
        Ok(cfg)
    }
}
