//! The `ast` command line: `verus-lint ast` and the standalone `verus-lint-ast`.

#![allow(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "the CLI's output is its stdout and stderr"
)]

use crate::cache::ParseCache;
use crate::config::AstConfig;
use crate::registry::RuleRegistry;
use crate::runner::{RunOptions, instances, run};
use crate::within;
use crate::workspace::Workspace;
use anyhow::{Context, Result};
use clap::{Args, Parser, ValueEnum};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

/// Output format.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum Format {
    /// One line per finding, with a help line.
    Text,
    /// A JSON array of findings.
    Json,
}

/// Arguments of the `ast` command.
#[derive(Debug, Clone, Args)]
pub struct AstArgs {
    /// Config file with an `[ast]` section (default: `verus-lint.toml` in the workspace).
    #[arg(long)]
    pub config: Option<PathBuf>,
    /// Workspace root (default: the config's `[ast] root`, else the config file's directory, else `.`).
    #[arg(long)]
    pub workspace: Option<PathBuf>,
    /// Run only this rule instance or rule id (repeatable).
    #[arg(long = "rule")]
    pub rules: Vec<String>,
    /// Report only findings these files can affect (workspace-relative or absolute paths).
    #[arg(long, num_args = 1.., value_delimiter = ',')]
    pub changed: Option<Vec<String>>,
    /// Report only findings in files below this folder (workspace-relative); the whole workspace
    /// is judged. A folder without a file of the workspace is an error.
    #[arg(long, value_name = "FOLDER", conflicts_with = "changed")]
    pub within: Option<String>,
    /// With `--within`: a TOML file of rule instances whose findings there are left out, each line
    /// `<instance id> = "<reason>"`. An id the config lacks and a blank reason are errors.
    #[arg(long, value_name = "FILE", requires = "within")]
    pub not_asked: Option<PathBuf>,
    /// Output format.
    #[arg(long, value_enum, default_value_t = Format::Text)]
    pub format: Format,
    /// List the registered rules and the configured instances, then exit.
    #[arg(long)]
    pub list_rules: bool,
    /// Read and store parsed files in this directory, keyed by each file's path, test-file flag
    /// and content and by this executable's own hash, so runs over near-identical trees parse
    /// each distinct file once. Findings are the same with or without it.
    #[arg(long, value_name = "DIR")]
    pub parse_cache: Option<PathBuf>,
    /// Also print each finding an allow comment keeps out, at level `allow` (never failing the
    /// run), with the comment's line and reason: an `overridable` instance's baseline, listed.
    #[arg(long)]
    pub allowed: bool,
}

#[derive(Parser)]
#[command(
    name = "verus-lint-ast",
    version,
    about = "Fast source-level lints for Verus workspaces (one verus_syn parse, no Verus run)",
    after_help = "Exit status: 0 clean, 1 findings at level deny, 2 config or runtime error."
)]
struct Cli {
    #[command(flatten)]
    args: AstArgs,
}

/// Parse the process arguments and run with `registry`.
pub fn main_with(registry: &RuleRegistry) -> ExitCode {
    run_args(&Cli::parse().args, registry)
}

fn resolve(a: &AstArgs) -> Result<(AstConfig, PathBuf)> {
    let base = a.workspace.clone().unwrap_or_else(|| PathBuf::from("."));
    let cfg_path = a
        .config
        .clone()
        .unwrap_or_else(|| base.join("verus-lint.toml"));
    let cfg = if cfg_path.exists() || a.config.is_some() {
        AstConfig::load(&cfg_path)?
    } else {
        AstConfig::default()
    };
    let root = match (&a.workspace, &cfg.root) {
        (Some(w), _) => w.clone(),
        (None, Some(r)) => cfg_path.parent().unwrap_or_else(|| Path::new(".")).join(r),
        (None, None) => cfg_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf),
    };
    Ok((cfg, root))
}

/// Run the `ast` command.
pub fn run_args(a: &AstArgs, registry: &RuleRegistry) -> ExitCode {
    match run_inner(a, registry) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("verus-lint ast: error: {e:#}");
            ExitCode::from(2)
        }
    }
}

fn run_inner(a: &AstArgs, registry: &RuleRegistry) -> Result<ExitCode> {
    let t0 = Instant::now();
    let (cfg, root) = resolve(a)?;
    let cache = a
        .parse_cache
        .as_deref()
        .map(ParseCache::open)
        .transpose()
        .context("--parse-cache")?
        .map(std::sync::Arc::new);
    let mut ws = Workspace::load_with(&root, &cfg.test_files, &cfg.skip_dirs, cache.as_deref())
        .with_context(|| format!("loading {}", root.display()))?;
    ws.apply_test_features(&cfg.test_features);
    if a.list_rules {
        println!("rules:");
        for (id, summary) in registry.list() {
            println!("  {id:<26} {summary}");
        }
        println!("instances:");
        for inst in instances(&ws, &cfg, registry, &[])? {
            let n = inst.in_scope.iter().filter(|b| **b).count();
            println!(
                "  {:<26} {} ({}, scope {}, {n} files)",
                inst.id,
                inst.rule.id(),
                inst.level.word(),
                inst.rule.scope().as_str()
            );
        }
        return Ok(ExitCode::SUCCESS);
    }
    let t_parse = t0.elapsed();
    let left_out = a
        .not_asked
        .as_deref()
        .map(|p| within::not_asked(p, &cfg))
        .transpose()?
        .unwrap_or_default();
    let mut report = run(
        &ws,
        &cfg,
        registry,
        &RunOptions {
            rules: a.rules.clone(),
            changed: a.changed.clone(),
            cache: cache.clone(),
            allowed: a.allowed,
        },
    )?;
    if let Some(dir) = &a.within {
        within::keep(&mut report, &ws, dir, &left_out)?;
    }
    match a.format {
        Format::Json => println!("{}", serde_json::to_string_pretty(&report.diagnostics)?),
        Format::Text => {
            for d in &report.diagnostics {
                println!("{}", d.render());
            }
        }
    }
    let denied = report.denied();
    let cached = cache.as_ref().map_or_else(String::new, |c| {
        format!(
            "; parse cache {} hit(s), {} miss(es); findings cache {} hit(s), {} miss(es)",
            c.hits(),
            c.misses(),
            c.finding_hits(),
            c.finding_misses()
        )
    });
    eprintln!(
        "verus-lint ast: {} finding(s), {denied} at deny; {} files, {} crates, {} rule instances; parse {} ms, total {} ms{cached}",
        report.diagnostics.len(),
        ws.files.len(),
        ws.crates.len(),
        report.instances,
        t_parse.as_millis(),
        t0.elapsed().as_millis()
    );
    Ok(if denied > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    })
}
