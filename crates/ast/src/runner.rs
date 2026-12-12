//! The runner: builds rule instances from the config and applies everything rules do not own
//! (level, `include`/`exclude`, test code, `--rule`, `--changed`).

use crate::config::{AstConfig, Level};
use crate::diag::Diagnostic;
use crate::registry::{AstRule, RuleRegistry, Scope};
use crate::workspace::{Workspace, WorkspaceCtx, globset};
use anyhow::{Result, anyhow};
use rayon::prelude::*;
use std::collections::{BTreeSet, HashMap};

/// Run options from the command line.
#[derive(Debug, Clone, Default)]
pub struct RunOptions {
    /// Run only instances whose id or rule id is listed (empty: all).
    pub rules: Vec<String>,
    /// Keep only findings a change to these workspace-relative files can affect (`None`: all).
    pub changed: Option<Vec<String>>,
}

/// The result of a run.
#[derive(Debug, Default)]
pub struct Report {
    /// Findings, sorted by file, line, column and rule.
    pub diagnostics: Vec<Diagnostic>,
    /// Rule instances that ran.
    pub instances: usize,
}

impl Report {
    /// Findings at `deny`.
    #[must_use]
    pub fn denied(&self) -> usize {
        self.diagnostics
            .iter()
            .filter(|d| d.level == Level::Deny)
            .count()
    }
}

/// One configured, runnable rule instance.
pub struct Instance {
    /// Instance id.
    pub id: String,
    /// The rule.
    pub rule: Box<dyn AstRule>,
    /// Effective level.
    pub level: Level,
    /// Judge test code.
    pub tests: bool,
    /// Per file of the workspace: in the instance's scope.
    pub in_scope: Vec<bool>,
    /// Honors allow comments.
    pub overridable: bool,
}

/// The allow comment covering `line` of `f` for instance `id` or rule `kind`: `Some(reason)`,
/// where the reason may be empty. The comment sits on the line itself or in the run of
/// comment and attribute lines just above it.
fn allow_comment(f: &crate::parse::ParsedFile, line: u32, id: &str, kind: &str) -> Option<String> {
    let parse = |text: &str| -> Option<String> {
        let at = text.find("verus-lint:")?;
        let rest = text[at + "verus-lint:".len()..]
            .trim_start()
            .strip_prefix("allow(")?;
        let (names, reason) = rest.split_once(')')?;
        names
            .split(',')
            .any(|n| n.trim() == id || n.trim() == kind)
            .then(|| {
                reason
                    .trim_start_matches([':', ' ', '-'])
                    .trim()
                    .to_string()
            })
    };
    if let Some(r) = parse(f.line_text(line)) {
        return Some(r);
    }
    let mut l = line;
    while l > 1 {
        l -= 1;
        let t = f.line_text(l).trim_start();
        if !(t.starts_with("//") || t.starts_with("#[")) {
            break;
        }
        if let Some(r) = parse(t) {
            return Some(r);
        }
    }
    None
}

/// Build the enabled instances of `cfg` over `ws`.
///
/// # Errors
/// An unknown rule id, a bad glob, or parameters the rule refuses.
pub fn instances(
    ws: &Workspace,
    cfg: &AstConfig,
    registry: &RuleRegistry,
    only: &[String],
) -> Result<Vec<Instance>> {
    let mut out = Vec::new();
    for (id, icfg) in &cfg.rules {
        let kind = icfg.kind.clone().unwrap_or_else(|| id.clone());
        let factory = registry.get(&kind).ok_or_else(|| {
            anyhow!(
                "{}: unknown rule `{kind}` (registered: {})",
                icfg.location(id),
                registry
                    .list()
                    .map(|(k, _)| k)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })?;
        let rule = factory(&icfg.params).map_err(|e| anyhow!("{}: {e}", icfg.location(id)))?;
        let level = icfg.level.unwrap_or_else(|| rule.default_level());
        if level == Level::Allow || !(only.is_empty() || only.iter().any(|o| o == id || o == &kind))
        {
            continue;
        }
        let inc =
            globset(&icfg.include).map_err(|e| anyhow!("{} include: {e}", icfg.location(id)))?;
        let exc =
            globset(&icfg.exclude).map_err(|e| anyhow!("{} exclude: {e}", icfg.location(id)))?;
        let in_scope = ws
            .files
            .iter()
            .map(|f| {
                (icfg.include.is_empty() || inc.is_match(&f.path))
                    && !exc.is_match(&f.path)
                    && (icfg.tests || !f.is_test_file)
            })
            .collect();
        out.push(Instance {
            id: id.clone(),
            rule,
            level,
            tests: icfg.tests,
            in_scope,
            overridable: icfg.overridable,
        });
    }
    if let Some(missing) = only.iter().find(|o| {
        !cfg.rules
            .iter()
            .any(|(id, c)| id == *o || c.kind.as_deref().unwrap_or(id) == o.as_str())
    }) {
        return Err(anyhow!(
            "--rule {missing}: no such instance or rule in [ast.rules]"
        ));
    }
    Ok(out)
}

fn normalize(root: &std::path::Path, p: &str) -> String {
    let p = p.replace('\\', "/");
    let path = std::path::Path::new(&p);
    let rel = if path.is_absolute() && !root.as_os_str().is_empty() {
        path.canonicalize().ok().and_then(|c| {
            c.strip_prefix(root)
                .ok()
                .map(|r| r.to_string_lossy().replace('\\', "/"))
        })
    } else {
        None
    };
    rel.unwrap_or_else(|| p.trim_start_matches("./").to_string())
}

/// Run every enabled instance of `cfg` over `ws`.
///
/// # Errors
/// As [`instances`].
pub fn run(
    ws: &Workspace,
    cfg: &AstConfig,
    registry: &RuleRegistry,
    opts: &RunOptions,
) -> Result<Report> {
    let insts = instances(ws, cfg, registry, &opts.rules)?;
    let index: HashMap<&str, usize> = ws
        .files
        .iter()
        .enumerate()
        .map(|(i, f)| (f.path.as_str(), i))
        .collect();
    let changed: Option<BTreeSet<String>> = opts
        .changed
        .as_ref()
        .map(|c| c.iter().map(|p| normalize(&ws.root, p)).collect());
    let changed_crates: BTreeSet<usize> = changed
        .iter()
        .flatten()
        .filter_map(|p| index.get(p.as_str()).and_then(|&i| ws.files[i].crate_index))
        .collect();
    let keep_file = |p: &str| changed.as_ref().is_none_or(|c| c.contains(p));

    let mut diags: Vec<Diagnostic> = insts
        .par_iter()
        .flat_map(|inst| {
            let ctx = WorkspaceCtx {
                ws,
                in_scope: &inst.in_scope,
            };
            let mut out: Vec<Diagnostic> = ws
                .files
                .par_iter()
                .enumerate()
                .filter(|(i, f)| {
                    inst.in_scope[*i] && (inst.rule.scope() != Scope::File || keep_file(&f.path))
                })
                .flat_map_iter(|(_, f)| {
                    let mut v = Vec::new();
                    inst.rule.check_file(f, &ctx, &mut v);
                    v
                })
                .collect();
            inst.rule.check_workspace(&ctx, &mut out);
            let kind = inst.rule.id();
            out.retain_mut(|d| {
                let file = d
                    .file
                    .as_deref()
                    .and_then(|p| index.get(p).map(|&i| &ws.files[i]));
                if inst.overridable
                    && let Some(f) = file
                    && d.line > 0
                    && let Some(reason) = allow_comment(f, d.line, &inst.id, kind)
                {
                    if !reason.is_empty() {
                        return false;
                    }
                    d.message
                        .push_str(" (the allow comment above gives no reason)");
                }
                if !inst.tests && file.is_some_and(|f| d.line > 0 && f.is_test_line(d.line)) {
                    return false;
                }
                match (inst.rule.scope(), &changed) {
                    (_, None) | (Scope::Workspace, _) => true,
                    (Scope::File, Some(_)) => d.file.as_deref().is_none_or(keep_file),
                    (Scope::Crate, Some(_)) => file
                        .is_none_or(|f| f.crate_index.is_some_and(|c| changed_crates.contains(&c))),
                }
            });
            for d in &mut out {
                d.rule.clone_from(&inst.id);
                d.kind = inst.rule.id().to_string();
                d.level = inst.level;
            }
            out
        })
        .collect();
    // A file the parser rejects hides its facts from every rule: always an error.
    for f in &ws.files {
        if let Some(e) = &f.parse_error
            && keep_file(&f.path)
        {
            let (line, msg) = e
                .split_once(':')
                .map_or((0, e.as_str()), |(l, rest)| (l.parse().unwrap_or(0), rest));
            let mut d = Diagnostic::at(&f.path, line, 0, format!("verus_syn cannot parse this file:{msg}"))
                .help("rules see only the tokens of a file that does not parse; fix the syntax or report a verus_syn gap");
            d.rule = "parse".into();
            d.kind = "parse".into();
            diags.push(d);
        }
    }
    diags.sort();
    diags.dedup();
    Ok(Report {
        diagnostics: diags,
        instances: insts.len(),
    })
}
