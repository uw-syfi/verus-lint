//! `--within` and `--not-asked`: a workspace judged for one folder of it, such as crates of another author that stand
//! beside the ones the rules were written for.

use crate::config::AstConfig;
use crate::runner::Report;
use crate::workspace::Workspace;
use anyhow::{Context, Result, bail};
use std::collections::BTreeMap;
use std::path::Path;

/// The rule instances a `--not-asked` file names: `<instance id> = "<reason>"`, one a line, and nothing else.
///
/// # Errors
/// An unreadable or malformed file, an id that the config does not have, or a blank reason.
pub fn not_asked(path: &Path, cfg: &AstConfig) -> Result<BTreeMap<String, String>> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let out: BTreeMap<String, String> = toml::from_str(&text)
        .with_context(|| format!("{}: a line is `<rule> = \"<reason>\"`", path.display()))?;
    for (id, reason) in &out {
        if !cfg.rules.contains_key(id) {
            bail!("{}: no rule instance is named `{id}`", path.display());
        }
        if reason.trim().is_empty() {
            bail!("{}: `{id}` has no reason", path.display());
        }
    }
    Ok(out)
}

/// Keep the findings in files below the folder `dir` (workspace-relative), but for those of the instances `left_out`.
/// A finding without a file is about the workspace and is not kept.
///
/// # Errors
/// No file of the workspace is below `dir`: a run that looked at nothing is no verdict.
pub fn keep(
    report: &mut Report,
    ws: &Workspace,
    dir: &str,
    left_out: &BTreeMap<String, String>,
) -> Result<()> {
    let below = format!("{}/", dir.trim_start_matches("./").trim_end_matches('/'));
    if !ws.files.iter().any(|f| f.path.starts_with(&below)) {
        bail!(
            "--within {dir}: no file of the workspace is in that folder (it is named from the workspace root)"
        );
    }
    report.diagnostics.retain(|d| {
        d.file.as_ref().is_some_and(|f| f.starts_with(&below)) && !left_out.contains_key(&d.rule)
    });
    Ok(())
}
