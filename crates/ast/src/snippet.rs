//! In-memory checks for unit tests and negative controls.

use crate::config::{AstConfig, RuleInstanceCfg};
use crate::diag::Diagnostic;
use crate::registry::RuleRegistry;
use crate::runner::{RunOptions, run};
use crate::workspace::Workspace;
use anyhow::{Context, Result};

/// Run one built-in rule over in-memory files and return its findings (plus any parse errors).
///
/// `instance` is the body of an `[ast.rules.<id>]` table in TOML: the rule's parameters and,
/// optionally, `include`, `exclude`, `tests` and `level`. `files` are `(path, contents)`; see
/// [`Workspace::from_memory`] for how crates are inferred. A project rule is checked with
/// [`check_snippet_with`] and its own registry.
///
/// ```
/// let d = verus_lint_ast::check_snippet(
///     "no_exec_layers",
///     "",
///     &[("spec/a/src/lib.rs", "verus! { exec fn e() {} }")],
/// )?;
/// assert_eq!(d.len(), 1);
/// # Ok::<(), anyhow::Error>(())
/// ```
///
/// # Errors
/// An unknown rule, or parameters the rule refuses.
pub fn check_snippet(
    rule: &str,
    instance: &str,
    files: &[(&str, &str)],
) -> Result<Vec<Diagnostic>> {
    check_snippet_with(&RuleRegistry::with_builtins(), rule, instance, files)
}

/// [`check_snippet`] with a given registry (for a project's own rules).
///
/// # Errors
/// As [`check_snippet`].
pub fn check_snippet_with(
    registry: &RuleRegistry,
    rule: &str,
    instance: &str,
    files: &[(&str, &str)],
) -> Result<Vec<Diagnostic>> {
    let mut icfg: RuleInstanceCfg = toml::from_str(instance).context("instance table")?;
    icfg.kind = Some(rule.to_string());
    let mut cfg = AstConfig::default();
    cfg.rules.insert(rule.to_string(), icfg);
    let ws = Workspace::from_memory(files, &cfg.test_files)?;
    Ok(run(&ws, &cfg, registry, &RunOptions::default())?.diagnostics)
}
