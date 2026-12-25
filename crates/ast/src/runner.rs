//! The runner: builds rule instances from the config and applies everything rules do not own
//! (level, `include`/`exclude`, test code, `--rule`, `--changed`).

use crate::cache::ParseCache;
use crate::config::{AstConfig, Level};
use crate::diag::Diagnostic;
use crate::names::InstanceNames;
use crate::registry::{AstRule, RuleRegistry, Scope};
use crate::workspace::{Workspace, WorkspaceCtx, globset};
use anyhow::{Result, anyhow};
use globset::GlobSet;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// Run options from the command line.
#[derive(Debug, Clone, Default)]
pub struct RunOptions {
    /// Run only instances whose id or rule id is listed (empty: all).
    pub rules: Vec<String>,
    /// Keep only findings a change to these workspace-relative files can affect (`None`: all).
    pub changed: Option<Vec<String>>,
    /// Read and store the findings of file-scope rule instances per file here
    /// ([`ParseCache::findings_key`]); findings are the same with or without it.
    pub cache: Option<Arc<ParseCache>>,
    /// Also report each finding an allow comment keeps out, at level `allow` (it never fails a
    /// run), its message naming the comment's line and reason: the baseline an `overridable`
    /// instance keeps beside the code, listed (a gate compares it across revisions).
    pub allowed: bool,
}

/// A finding an allow comment covered: its file (index in the workspace), the comment's line,
/// the comment's reason (empty: the finding stays) and the finding.
struct Kept {
    file: usize,
    line: u32,
    reason: String,
    finding: Diagnostic,
}

/// One file's cached file-scope findings: those read from the cache, and those computed in
/// this run (stored at the end).
struct FileFindings {
    key: [u8; 32],
    cached: BTreeMap<String, Vec<Diagnostic>>,
    fresh: Mutex<BTreeMap<String, Vec<Diagnostic>>>,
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
    /// Reports allow comments that keep out no finding (`report_unused_allow`).
    pub report_unused_allow: bool,
    /// For a `rule_names` instance, the names every enabled instance uses (else empty).
    pub names: Vec<InstanceNames>,
    /// Set when the instance reports `exclude` entries that keep out no finding.
    pub unused_exclude: Option<UnusedExclude>,
    /// Files that may hold exactly so many findings (`counts`).
    pub counts: BTreeMap<String, usize>,
    /// The config file holding the instance, when known.
    pub file: Option<PathBuf>,
}

/// What an instance with `report_unused_exclude` needs to judge its `exclude` entries.
pub struct UnusedExclude {
    /// The entries, in config order.
    pub entries: Vec<String>,
    /// The entries as one set ([`GlobSet::matches`] gives entry indices).
    pub set: GlobSet,
    /// Per file of the workspace: in scope with `exclude` ignored.
    pub scope_without_exclude: Vec<bool>,
}

/// The reason of the allow comment in line `text` that names instance `id` or rule `kind`
/// (`// verus-lint: allow(<names>): <reason>`), possibly empty; `None` when the line has none.
fn allow_in(text: &str, id: &str, kind: &str) -> Option<String> {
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
}

/// The allow comment covering `line` of `f` for instance `id` or rule `kind`: `Some((its line,
/// reason))`, where the reason may be empty. The comment sits on the line itself or in the run
/// of comment and attribute lines just above it.
fn allow_comment(
    f: &crate::parse::ParsedFile,
    line: u32,
    id: &str,
    kind: &str,
) -> Option<(u32, String)> {
    let parse = |l: u32, text: &str| allow_in(text, id, kind).map(|r| (l, r));
    if let Some(r) = parse(line, f.line_text(line)) {
        return Some(r);
    }
    let mut l = line;
    while l > 1 {
        l -= 1;
        let t = f.line_text(l).trim_start();
        if !(t.starts_with("//") || t.starts_with("#[")) {
            break;
        }
        if let Some(r) = parse(l, t) {
            return Some(r);
        }
    }
    None
}

/// The names every enabled instance of `cfg` uses, and those of the `[ast]` table.
fn enabled_names(cfg: &AstConfig, registry: &RuleRegistry) -> Vec<InstanceNames> {
    let mut out = vec![InstanceNames::of_table(cfg)];
    for (id, icfg) in &cfg.rules {
        if icfg.level != Some(Level::Allow) {
            let kind = icfg.kind.as_deref().unwrap_or(id);
            out.push(InstanceNames::of(id, kind, icfg, cfg, registry.names(kind)));
        }
    }
    out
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
        if icfg.report_unused_allow && !icfg.overridable {
            return Err(anyhow!(
                "{}: `report_unused_allow` needs `overridable` (no allow comment is honored without it)",
                icfg.location(id)
            ));
        }
        let level = icfg.level.unwrap_or_else(|| rule.default_level());
        if level == Level::Allow || !(only.is_empty() || only.iter().any(|o| o == id || o == &kind))
        {
            continue;
        }
        let inc =
            globset(&icfg.include).map_err(|e| anyhow!("{} include: {e}", icfg.location(id)))?;
        let exc =
            globset(&icfg.exclude).map_err(|e| anyhow!("{} exclude: {e}", icfg.location(id)))?;
        let base = |f: &crate::parse::ParsedFile| {
            (icfg.include.is_empty() || inc.is_match(&f.path)) && (icfg.tests || !f.is_test_file)
        };
        let in_scope = ws
            .files
            .iter()
            .map(|f| base(f) && !exc.is_match(&f.path))
            .collect();
        let unused_exclude = icfg.report_unused_exclude.then(|| UnusedExclude {
            entries: icfg.exclude.clone(),
            set: exc.clone(),
            scope_without_exclude: ws.files.iter().map(base).collect(),
        });
        out.push(Instance {
            id: id.clone(),
            rule,
            level,
            tests: icfg.tests,
            in_scope,
            overridable: icfg.overridable,
            report_unused_allow: icfg.report_unused_allow,
            unused_exclude,
            counts: icfg.counts.clone(),
            file: icfg.file(cfg.path.as_deref()).map(Path::to_path_buf),
            names: if kind == crate::rules::rule_names::ID {
                enabled_names(cfg, registry)
            } else {
                Vec::new()
            },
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

/// The findings of `inst` over the files `in_scope` selects, after allow comments and the
/// test-code policy (not yet filtered by `--changed`, except that file-scope rules skip files
/// `keep_file` rejects). Each finding an allow comment covers is added to `kept` when given.
fn findings(
    ws: &Workspace,
    index: &HashMap<&str, usize>,
    inst: &Instance,
    in_scope: &[bool],
    keep_file: &(dyn Fn(&str) -> bool + Sync),
    cache: Option<&[FileFindings]>,
    mut kept: Option<&mut Vec<Kept>>,
) -> Vec<Diagnostic> {
    let ctx = WorkspaceCtx {
        ws,
        in_scope,
        instances: &inst.names,
    };
    // A file-scope rule's findings in a file depend on that file alone (and on the instance's
    // config and the file's crate, which the cache key covers).
    let cache = cache.filter(|_| inst.rule.scope() == Scope::File);
    let mut out: Vec<Diagnostic> = ws
        .files
        .par_iter()
        .enumerate()
        .filter(|(i, f)| in_scope[*i] && (inst.rule.scope() != Scope::File || keep_file(&f.path)))
        .flat_map_iter(|(i, f)| {
            if let Some(v) = cache.and_then(|c| c[i].cached.get(&inst.id)) {
                return v.clone();
            }
            let mut v = Vec::new();
            inst.rule.check_file(f, &ctx, &mut v);
            if let Some(c) = cache {
                c[i].fresh
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .insert(inst.id.clone(), v.clone());
            }
            v
        })
        .collect();
    inst.rule.check_workspace(&ctx, &mut out);
    let kind = inst.rule.id();
    out.retain_mut(|d| {
        let at = d.file.as_deref().and_then(|p| index.get(p).copied());
        let file = at.map(|i| &ws.files[i]);
        if inst.overridable
            && let Some(f) = file
            && d.line > 0
            && let Some((line, reason)) = allow_comment(f, d.line, &inst.id, kind)
        {
            if let (Some(k), Some(i)) = (kept.as_deref_mut(), at) {
                k.push(Kept {
                    file: i,
                    line,
                    reason: reason.clone(),
                    finding: d.clone(),
                });
            }
            if !reason.is_empty() {
                return false;
            }
            d.message
                .push_str(" (the allow comment above gives no reason)");
        }
        inst.tests || !file.is_some_and(|f| d.line > 0 && f.is_test_line(d.line))
    });
    out
}

/// Apply `counts` to the findings `out`: a file with as many as its entry says has none, one with more keeps them all, each
/// with both numbers, and, on a `full` run, an entry whose file has fewer is a finding itself.
fn counted(ws: &Workspace, inst: &Instance, out: &mut Vec<Diagnostic>, full: bool) {
    let mut stale = Vec::new();
    for (path, &most) in &inst.counts {
        let of = |d: &Diagnostic| d.file.as_deref() == Some(path.as_str());
        let found = out.iter().filter(|d| of(d)).count();
        if found > most {
            for d in out.iter_mut().filter(|d| of(d)) {
                let _ = write!(
                    d.message,
                    " (the file holds {found} findings, `counts` allows {most})"
                );
            }
            continue;
        }
        out.retain(|d| !of(d));
        if !full || found == most && most > 0 {
            continue;
        }
        let message = format!(
            "`counts` allows `{path}` {most} finding(s) of `{}`, and it holds {found}",
            inst.id
        );
        let d = config_finding(ws, inst.file.as_deref(), &inst.id, path, message);
        stale.push(d.help(if found == 0 {
            "delete the line: the file is clean"
        } else {
            "lower the number: it only falls"
        }));
    }
    out.extend(stale);
}

/// A finding on `entry`, a string in the table of instance `id` in config `file`.
fn config_finding(
    ws: &Workspace,
    file: Option<&Path>,
    id: &str,
    entry: &str,
    message: String,
) -> Diagnostic {
    let Some(p) = file else {
        return Diagnostic::workspace(message);
    };
    let line = std::fs::read_to_string(p).map_or(0, |t| entry_line(&t, id, entry));
    Diagnostic::at(&config_path_shown(&ws.root, p), line, 0, message)
}

/// One finding per `exclude` entry of `inst` that keeps out no finding: run the instance with
/// `exclude` ignored and credit each entry matching the file of a finding outside the normal scope.
fn unused_excludes(
    ws: &Workspace,
    index: &HashMap<&str, usize>,
    inst: &Instance,
    u: &UnusedExclude,
    cache: Option<&[FileFindings]>,
) -> Vec<Diagnostic> {
    let mut used = vec![false; u.entries.len()];
    for d in findings(
        ws,
        index,
        inst,
        &u.scope_without_exclude,
        &|_: &str| true,
        cache,
        None,
    ) {
        if let Some(p) = d.file.as_deref()
            && index.get(p).is_some_and(|&i| !inst.in_scope[i])
        {
            for k in u.set.matches(p) {
                used[k] = true;
            }
        }
    }
    u.entries
        .iter()
        .zip(used)
        .filter(|(_, used)| !used)
        .map(|(entry, _)| {
            let message = format!(
                "exclude entry `{entry}` keeps out no finding of `{}`",
                inst.id
            );
            config_finding(ws, inst.file.as_deref(), &inst.id, entry, message)
                .help("delete the entry: the files it names are clean (report_unused_exclude)")
        })
        .collect()
}

/// One finding per allow comment naming `inst` (its id or rule) in its scope that covered no
/// finding (`used`, from [`findings`]): the baseline it kept is gone, so the comment goes too. A
/// comment in test code counts only when the instance judges test code.
fn unused_allows(ws: &Workspace, inst: &Instance, used: &HashSet<(usize, u32)>) -> Vec<Diagnostic> {
    let kind = inst.rule.id();
    let mut out = Vec::new();
    for (i, f) in ws
        .files
        .iter()
        .enumerate()
        .filter(|(i, _)| inst.in_scope[*i])
    {
        // One pass over the text: `line_text` reads it from its start for each line.
        for (line, text) in (1..=f.lines).zip(f.source.lines()) {
            let is_comment = text
                .find("verus-lint:")
                .is_some_and(|at| text[..at].contains("//"));
            if is_comment
                && allow_in(text, &inst.id, kind).is_some()
                && (inst.tests || !f.is_test_line(line))
                && !used.contains(&(i, line))
            {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        line,
                        0,
                        format!("allow comment for `{}` keeps out no finding", inst.id),
                    )
                    .help(
                        "delete the comment: the finding it kept out is gone (report_unused_allow)",
                    ),
                );
            }
        }
    }
    out
}

/// `p` relative to the workspace `root` when it lies inside it, else as given.
pub(crate) fn config_path_shown(root: &Path, p: &Path) -> String {
    let rel = p
        .canonicalize()
        .ok()
        .zip(root.canonicalize().ok())
        .and_then(|(p, r)| p.strip_prefix(r).ok().map(Path::to_path_buf));
    rel.unwrap_or_else(|| p.to_path_buf())
        .to_string_lossy()
        .replace('\\', "/")
}

/// The 1-based line of `"entry"` inside the `[ast.rules.<id>]` table of config `text`, or a table below it (0: not found).
pub(crate) fn entry_line(text: &str, id: &str, entry: &str) -> u32 {
    let header = format!("[ast.rules.{id}]");
    let below = format!("[ast.rules.{id}.");
    let quoted = format!("\"{entry}\"");
    let mut inside = false;
    for (n, line) in text.lines().enumerate() {
        let t = line.trim_start();
        if t.starts_with('[')
            && !t.starts_with("[[")
            && t.trim_end().ends_with(']')
            && !t.contains('"')
        {
            inside = t.trim_end() == header || t.starts_with(&below);
            continue;
        }
        if inside && line.contains(&quoted) {
            return u32::try_from(n + 1).unwrap_or(0);
        }
    }
    0
}

/// The findings of one instance in a run: its own (after allow comments and the test-code
/// policy, narrowed to what `changed` can affect), its stale `exclude` entries and allow comments
/// on a full run, each with the instance's id, rule and capped level.
fn instance_findings(
    ws: &Workspace,
    index: &HashMap<&str, usize>,
    inst: &Instance,
    changed: Option<(&BTreeSet<String>, &BTreeSet<usize>)>,
    keep_file: &(dyn Fn(&str) -> bool + Sync),
    file_cache: Option<&[FileFindings]>,
    allowed: bool,
) -> Vec<Diagnostic> {
    let mut kept = Vec::new();
    let mut out = findings(
        ws,
        index,
        inst,
        &inst.in_scope,
        keep_file,
        file_cache,
        Some(&mut kept),
    );
    out.retain(|d| {
        let file = d
            .file
            .as_deref()
            .and_then(|p| index.get(p).map(|&i| &ws.files[i]));
        match (inst.rule.scope(), changed) {
            (_, None) | (Scope::Workspace, _) => true,
            (Scope::File, Some(_)) => d.file.as_deref().is_none_or(keep_file),
            (Scope::Crate, Some((_, crates))) => {
                file.is_none_or(|f| f.crate_index.is_some_and(|c| crates.contains(&c)))
            }
        }
    });
    counted(ws, inst, &mut out, changed.is_none());
    if changed.is_none()
        && let Some(u) = &inst.unused_exclude
    {
        out.extend(unused_excludes(ws, index, inst, u, file_cache));
    }
    if changed.is_none() && inst.report_unused_allow {
        let used: HashSet<(usize, u32)> = kept.iter().map(|k| (k.file, k.line)).collect();
        out.extend(unused_allows(ws, inst, &used));
    }
    if allowed {
        out.extend(kept.into_iter().filter(|k| !k.reason.is_empty()).map(|k| {
            let mut d = k.finding;
            d.level = Level::Allow;
            let _ = write!(
                d.message,
                " (kept out by the allow comment on line {}: {})",
                k.line, k.reason
            );
            d
        }));
    }
    for d in &mut out {
        d.rule.clone_from(&inst.id);
        d.kind = inst.rule.id().to_string();
        // The instance's level caps the finding's: a rule may print a line at warning level
        // that never fails a deny instance (proof_reachable's accepted premise intros).
        d.level = inst.level.min(d.level);
    }
    out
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
    // Only a workspace loaded through the cache has the parse keys the findings keys build on.
    let cached: Option<Vec<FileFindings>> = opts
        .cache
        .as_ref()
        .filter(|_| ws.parse_keys.len() == ws.files.len())
        .map(|c| {
            let config = config_key(cfg, &insts, ws);
            ws.files
                .par_iter()
                .zip(&ws.parse_keys)
                .map(|(f, parse_key)| {
                    let krate = f.crate_index.map(|i| &ws.crates[i]);
                    let key = c.findings_key(&config, parse_key, f, krate);
                    FileFindings {
                        key,
                        cached: c.read_findings(&key),
                        fresh: Mutex::default(),
                    }
                })
                .collect()
        });
    let file_cache = cached.as_deref();

    let mut diags: Vec<Diagnostic> = insts
        .par_iter()
        .flat_map(|inst| {
            instance_findings(
                ws,
                &index,
                inst,
                changed.as_ref().map(|c| (c, &changed_crates)),
                &keep_file,
                file_cache,
                opts.allowed,
            )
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
    if let (Some(c), Some(files)) = (&opts.cache, cached) {
        files.into_par_iter().for_each(|f| {
            let fresh = f
                .fresh
                .into_inner()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if !fresh.is_empty() {
                let mut all = f.cached;
                all.extend(fresh);
                c.write_findings(&f.key, &all);
            }
        });
    }
    diags.sort();
    diags.dedup();
    Ok(Report {
        diagnostics: diags,
        instances: insts.len(),
    })
}

/// What every file-scope finding of this run depends on besides the file and its crate: the
/// `test_files` globs and `test_features`, and each enabled instance's id and config (the file it came from aside).
fn config_key(cfg: &AstConfig, insts: &[Instance], ws: &Workspace) -> Vec<u8> {
    // A file's path-pattern findings also read the workspace's exported renames and aliases.
    let mut out = format!(
        "{:?} {:?}\n{}\n",
        cfg.test_files,
        cfg.test_features,
        ws.exported_aliases.digest()
    );
    for inst in insts {
        if let Some(c) = cfg.rules.get(&inst.id) {
            let _ = writeln!(
                out,
                "{:?}",
                (
                    &inst.id,
                    &c.kind,
                    &c.level,
                    &c.include,
                    &c.exclude,
                    c.tests,
                    c.overridable,
                    c.report_unused_exclude,
                    &c.params
                )
            );
        }
    }
    out.into_bytes()
}
