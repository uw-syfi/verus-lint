//! Extraction driver: one Verus `--no-verify --log vir` run per workspace crate.
//!
//! Verus names the log `crate.vir` and deletes the log directory first, so
//! each crate gets its own log directory under `<out>/cache/<crate>/log`.

use crate::adapters::{self, Adapter};
use crate::config::glob_match;
use crate::db::{CrateInfo, Db};
use crate::facts::CrateFacts;
use crate::version::{self, VerusVersion};
use anyhow::{Context, Result, anyhow, bail};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

/// Settings of one extraction run.
pub struct Options {
    /// Cargo workspace root.
    pub workspace: PathBuf,
    /// Output directory (database and per-crate logs), relative to the workspace.
    pub out: PathBuf,
    /// Command prefix for `cargo verus` (a container wrapper), may be empty.
    pub toolchain: Vec<String>,
    /// Restrict to these crates (package names); empty means all verified members.
    pub crates: Vec<String>,
    /// Skip these members (package names or manifest-directory globs), for example a
    /// `verify = true` crate Verus cannot build.
    pub exclude: Vec<String>,
    /// Dead-code roots from the config.
    pub roots: crate::config::RootsCfg,
    /// Cargo target directory for the extraction builds (default: the toolchain's own).
    pub target_dir: Option<PathBuf>,
    /// Reuse an existing log instead of running Verus.
    pub reuse_logs: bool,
}

#[derive(Debug, Clone)]
/// A verified workspace member.
pub struct Member {
    /// Package name.
    pub name: String,
    /// Path of the member's `Cargo.toml`.
    pub manifest: PathBuf,
    /// Names of the verified workspace members it depends on.
    pub deps: Vec<String>,
}

impl Member {
    /// Package name used to name the member's log directory.
    #[must_use]
    pub fn ident(&self) -> String {
        self.name.replace('-', "_")
    }
}

/// Verified workspace members (`[package.metadata.verus] verify = true`) in dependency order.
///
/// # Errors
/// Fails when the operation's I/O, parsing or database step fails; the error says which.
pub fn members_from_metadata(json: &str) -> Result<Vec<Member>> {
    let v: serde_json::Value = serde_json::from_str(json).context("parsing cargo metadata")?;
    let pkgs = v["packages"]
        .as_array()
        .ok_or_else(|| anyhow!("no packages in cargo metadata"))?;
    let mut all: BTreeMap<String, Member> = BTreeMap::new();
    for p in pkgs {
        if p["metadata"]["verus"]["verify"].as_bool() != Some(true) {
            continue;
        }
        let name = p["name"].as_str().unwrap_or_default().to_string();
        let deps = p["dependencies"]
            .as_array()
            .map(|d| {
                d.iter()
                    .filter_map(|x| x["name"].as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default();
        all.insert(
            name.clone(),
            Member {
                name,
                manifest: PathBuf::from(p["manifest_path"].as_str().unwrap_or_default()),
                deps,
            },
        );
    }
    // Topological order over verified members; ties by name.
    let names: BTreeSet<String> = all.keys().cloned().collect();
    let mut done: BTreeSet<String> = BTreeSet::new();
    let mut order = Vec::new();
    while order.len() < all.len() {
        let next = all
            .values()
            .find(|m| {
                !done.contains(&m.name)
                    && m.deps
                        .iter()
                        .all(|d| !names.contains(d) || done.contains(d) || *d == m.name)
            })
            .ok_or_else(|| anyhow!("dependency cycle among verified crates"))?;
        done.insert(next.name.clone());
        order.push(next.clone());
    }
    Ok(order)
}

fn matches_member(m: &Member, ws: &Path, pats: &[String]) -> bool {
    let dir = m
        .manifest
        .parent()
        .map(|d| d.strip_prefix(ws).unwrap_or(d).display().to_string())
        .unwrap_or_default();
    pats.iter()
        .any(|p| glob_match(p, &m.name) || glob_match(p, &dir))
}

/// Apply the include list (empty means all) and the exclude list to the verified members.
///
/// # Errors
/// Fails when the operation's I/O, parsing or database step fails; the error says which.
pub fn select_members(
    mut members: Vec<Member>,
    ws: &Path,
    include: &[String],
    exclude: &[String],
) -> Result<Vec<Member>> {
    if !include.is_empty() {
        members.retain(|m| matches_member(m, ws, include));
    }
    members.retain(|m| !matches_member(m, ws, exclude));
    if members.is_empty() {
        bail!(
            "no verified workspace member left after --crate {include:?} and --exclude {exclude:?}"
        );
    }
    Ok(members)
}

pub(crate) fn cargo_metadata(ws: &Path) -> Result<String> {
    let out = Command::new("cargo")
        .args(["metadata", "--format-version", "1", "--no-deps"])
        .current_dir(ws)
        .output()
        .context("running cargo metadata")?;
    if !out.status.success() {
        bail!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// `cargo verus build` arguments for one crate's extraction run (after the toolchain prefix).
#[must_use]
pub fn verus_args(krate: &str, log_dir: &Path, target_dir: Option<&Path>) -> Vec<String> {
    let mut a: Vec<String> = ["cargo", "verus", "build", "-p", krate]
        .iter()
        .map(std::string::ToString::to_string)
        .collect();
    if let Some(t) = target_dir {
        a.extend(["--target-dir".to_string(), t.display().to_string()]);
    }
    a.extend(
        ["--fwd-verus-args-to", "roots", "--"]
            .iter()
            .map(std::string::ToString::to_string),
    );
    a.extend(
        [
            "--no-verify",
            "--log",
            "vir",
            "--log",
            "impl-names",
            "--log-dir",
        ]
        .iter()
        .map(std::string::ToString::to_string),
    );
    a.push(log_dir.display().to_string());
    a
}

/// Arguments for the `cargo clean -p` step that forces a fresh Verus run for one crate.
#[must_use]
pub fn clean_args(krate: &str, target_dir: Option<&Path>) -> Vec<String> {
    let mut a: Vec<String> = ["cargo", "clean", "-p", krate]
        .iter()
        .map(std::string::ToString::to_string)
        .collect();
    if let Some(t) = target_dir {
        a.extend(["--target-dir".to_string(), t.display().to_string()]);
    }
    a
}

/// `<toolchain prefix> <args>`; without a prefix the first argument is the program.
pub(crate) fn toolchain_command(toolchain: &[String], args: Vec<String>) -> Command {
    let mut all: Vec<String> = toolchain.to_vec();
    all.extend(args);
    let mut c = Command::new(&all[0]);
    c.args(&all[1..]);
    c
}

pub(crate) fn git(ws: &Path, args: &[&str]) -> Option<String> {
    let o = Command::new("git")
        .args(args)
        .current_dir(ws)
        .output()
        .ok()?;
    o.status
        .success()
        .then(|| String::from_utf8_lossy(&o.stdout).trim().to_string())
}

/// Current UTC time as `YYYY-MM-DDThh:mm:ssZ` (empty when `date` is unavailable).
pub(crate) fn now_utc() -> String {
    Command::new("date")
        .args(["-u", "+%Y-%m-%dT%H:%M:%SZ"])
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default()
}

/// What an extraction run produced.
pub struct Summary {
    /// Crates extracted.
    pub crates: usize,
    /// Function rows loaded.
    pub functions: usize,
    /// Use rows loaded.
    pub uses: usize,
    /// Path of the database file.
    pub db: PathBuf,
    /// Seconds spent in Verus.
    pub verus_seconds: f64,
    /// Seconds spent parsing logs and loading the database.
    pub parse_load_seconds: f64,
    /// Total size of the VIR logs in bytes.
    pub log_bytes: u64,
}

/// Run Verus on the selected workspace members and load the facts into the database.
///
/// # Errors
/// Fails when workspace metadata, Verus, log parsing or database loading fails.
#[allow(
    clippy::too_many_lines,
    reason = "linear pipeline: select, run Verus, parse, load, resolve"
)]
pub fn extract(o: &Options) -> Result<Summary> {
    let ws = o.workspace.canonicalize().context("workspace path")?;
    let out = if o.out.is_absolute() {
        o.out.clone()
    } else {
        ws.join(&o.out)
    };
    let verus: VerusVersion = version::query(&o.toolchain, &ws)?;
    let adapter = adapters::select(&verus)?;

    let mut members = members_from_metadata(&cargo_metadata(&ws)?)?;
    members = select_members(members, &ws, &o.crates, &o.exclude)?;
    std::fs::create_dir_all(&out)?;
    let db_path = out.join("facts.duckdb");
    let mut db = Db::create(&db_path)?;
    db.set_meta("verus_version", &verus.version)?;
    db.set_meta("verus_commit", &verus.commit)?;
    db.set_meta("rust_toolchain", &verus.toolchain)?;
    db.set_meta("tool_version", env!("CARGO_PKG_VERSION"))?;
    db.set_meta(
        "source_commit",
        &git(&ws, &["rev-parse", "HEAD"]).unwrap_or_default(),
    )?;
    db.set_meta(
        "source_dirty",
        &git(&ws, &["status", "--porcelain"])
            .is_some_and(|s| !s.is_empty())
            .to_string(),
    )?;
    db.set_meta("extracted_at", &now_utc())?;

    let (mut verus_s, mut parse_s, mut log_bytes) = (0.0, 0.0, 0u64);
    let (mut n_fn, mut n_use) = (0, 0);
    for m in &members {
        let log_dir = out.join("cache").join(&m.name).join("log");
        let vir = log_dir.join("crate.vir");
        if !(o.reuse_logs && vir.exists()) {
            let t = Instant::now();
            // Cargo treats a root crate as fresh when only the forwarded Verus
            // arguments changed, which would leave no log; clean it first.
            let mut clean =
                toolchain_command(&o.toolchain, clean_args(&m.name, o.target_dir.as_deref()));
            eprintln!("extract {}: cargo clean -p {}", m.name, m.name);
            let st = clean
                .current_dir(&ws)
                .status()
                .with_context(|| format!("cleaning {}", m.name))?;
            if !st.success() {
                bail!("cargo clean failed for crate {} ({st})", m.name);
            }
            let mut cmd = toolchain_command(
                &o.toolchain,
                verus_args(&m.name, &log_dir, o.target_dir.as_deref()),
            );
            eprintln!("extract {}: running Verus --no-verify", m.name);
            let st = cmd
                .current_dir(&ws)
                .status()
                .with_context(|| format!("running Verus for {}", m.name))?;
            if !st.success() {
                bail!("Verus failed for crate {} ({st})", m.name);
            }
            verus_s += t.elapsed().as_secs_f64();
            if !vir.exists() {
                bail!("Verus wrote no {} for crate {}", vir.display(), m.name);
            }
            std::fs::write(
                log_dir.join("version.json"),
                format!(
                    "{{\"version\":\"{}\",\"commit\":\"{}\"}}\n",
                    verus.version, verus.commit
                ),
            )?;
        }
        let t = Instant::now();
        let text =
            std::fs::read_to_string(&vir).with_context(|| format!("reading {}", vir.display()))?;
        let impl_text =
            std::fs::read_to_string(log_dir.join("crate.impl_names")).unwrap_or_default();
        let manifest = m
            .manifest
            .strip_prefix(&ws)
            .unwrap_or(&m.manifest)
            .display()
            .to_string();
        let facts = load_crate_logs(
            &mut db,
            &ws,
            adapter,
            &m.ident(),
            &manifest,
            &text,
            &impl_text,
        )
        .map_err(|e| anyhow!("{}: {e}", m.name))?;
        n_fn += facts.functions.len();
        n_use += facts.uses.len();
        log_bytes += text.len() as u64;
        parse_s += t.elapsed().as_secs_f64();
        eprintln!(
            "extract {}: {} functions, {} uses",
            m.name,
            facts.functions.len(),
            facts.uses.len()
        );
    }
    db.resolve()?;
    crate::analysis::store_roots(&db, &ws, &o.roots)?;
    crate::analysis::store_dead_sccs(&db)?;
    Ok(Summary {
        crates: members.len(),
        functions: n_fn,
        uses: n_use,
        db: db_path,
        verus_seconds: verus_s,
        parse_load_seconds: parse_s,
        log_bytes,
    })
}

/// `.rs` files under the crate's `src` directory, as workspace-relative paths.
fn crate_sources(ws: &Path, manifest: &str) -> Vec<String> {
    let dir = ws.join(manifest).parent().map(|d| d.join("src"));
    let mut out = Vec::new();
    let mut stack: Vec<PathBuf> = dir.into_iter().collect();
    while let Some(p) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&p) else {
            continue;
        };
        for e in rd.filter_map(std::result::Result::ok) {
            let q = e.path();
            if q.is_dir() {
                stack.push(q);
            } else if q.extension().is_some_and(|x| x == "rs")
                && let Ok(rel) = q.strip_prefix(ws)
            {
                out.push(rel.display().to_string());
            }
        }
    }
    out.sort();
    out
}

/// Module-level `broadcast use` and `broadcast group` items, and feature gates, from a scan of
/// the crate's source files, including files that hold no function (their groups and gates
/// matter; a module-level `broadcast use` there has no known module and is only noted).
fn scan_module_uses(db: &Db, ws: &Path, manifest: &str, facts: &CrateFacts) -> Result<()> {
    use crate::scan::{candidates, scan_cfg_features, scan_file, unique_suffix_match};
    let with_fns: BTreeSet<&str> = facts.functions.iter().map(|f| f.file.as_str()).collect();
    let mut files: BTreeSet<String> = with_fns.iter().map(|f| (*f).to_string()).collect();
    files.extend(crate_sources(ws, manifest));
    let fn_paths: BTreeSet<&str> = facts.functions.iter().map(|f| f.path.as_str()).collect();
    for file in &files {
        let file = file.as_str();
        let p = ws.join(file);
        let Ok(src) = std::fs::read_to_string(&p) else {
            db.warn(&facts.krate, "scan_unreadable_file", file)?;
            continue;
        };
        for (line, text) in scan_cfg_features(&src) {
            db.warn(
                &facts.krate,
                "feature_gated_item",
                &format!("{file}:{line}: {text}"),
            )?;
        }
        scan_group_members(db, file, &src, facts, &fn_paths)?;
        let uses = scan_file(&src, file, facts);
        if !with_fns.contains(file) {
            for u in uses {
                db.warn(
                    &facts.krate,
                    "module_use_in_function_less_file",
                    &format!("{file}:{}: {}", u.line, u.path),
                )?;
            }
            continue;
        }
        for u in uses {
            let cands = candidates(&u.path, &u.module, &facts.krate);
            let own = |c: &String| fn_paths.contains(c.as_str()) || facts.groups.contains(c);
            let by_suffix = || {
                unique_suffix_match(
                    &u.path,
                    facts
                        .functions
                        .iter()
                        .map(|f| (f.friendly.as_str(), f.path.as_str()))
                        .chain(facts.groups.iter().map(|g| (g.as_str(), g.as_str()))),
                )
            };
            let callee = if let Some(c) = cands.iter().find(|c| own(c)) {
                c.clone()
            } else if let Some(c) = by_suffix() {
                c
            } else {
                // Not an item of this crate: keep the path as written (`crate::` expanded).
                let root = u.path.split("::").next().unwrap_or("");
                if !matches!(root, "vstd" | "core" | "alloc" | "std" | "builtin") {
                    db.warn(
                        &facts.krate,
                        "unresolved_broadcast_use",
                        &format!("{file}:{}: {}", u.line, u.path),
                    )?;
                }
                u.path
                    .strip_prefix("crate::")
                    .map_or_else(|| u.path.clone(), |r| format!("{}::{r}", facts.krate))
            };
            db.conn.execute(
                "INSERT INTO module_uses VALUES (?, ?, NULL, 'broadcast_use', ?, ?)",
                duckdb::params![u.module, callee, file, u.line],
            )?;
        }
    }
    Ok(())
}

/// Parse one crate's logs and load its facts, including the source scans for
/// module-level `broadcast use` and `broadcast group` members.
///
/// # Errors
/// Fails when the operation's I/O, parsing or database step fails; the error says which.
pub fn load_crate_logs(
    db: &mut Db,
    ws: &Path,
    adapter: &dyn Adapter,
    ident: &str,
    manifest: &str,
    vir_text: &str,
    impl_text: &str,
) -> Result<CrateFacts> {
    let facts = adapter
        .parse_crate(vir_text, impl_text, ident)
        .map_err(|e| anyhow!("{e}"))?;
    db.load_crate(
        &facts,
        &CrateInfo {
            manifest,
            log_bytes: vir_text.len() as u64,
        },
    )?;
    scan_module_uses(db, ws, manifest, &facts)?;
    Ok(facts)
}

/// `broadcast group` members of one source file into `group_members`.
fn scan_group_members(
    db: &Db,
    file: &str,
    src: &str,
    facts: &CrateFacts,
    fn_paths: &BTreeSet<&str>,
) -> Result<()> {
    use crate::scan::{candidates, scan_groups};
    let file_modules: BTreeSet<&str> = facts
        .functions
        .iter()
        .filter(|f| f.file == file)
        .map(|f| f.module.as_str())
        .collect();
    for g in scan_groups(src) {
        let suffix = format!("::{}", g.name);
        let mut paths: Vec<&String> = facts
            .groups
            .iter()
            .filter(|p| p.ends_with(&suffix))
            .collect();
        if paths.len() > 1 {
            paths.retain(|p| {
                p.rsplit_once("::")
                    .is_some_and(|(m, _)| file_modules.contains(m))
            });
        }
        let Some(gp) = paths.first().map(|p| (*p).clone()) else {
            continue; // a group of an imported crate, or not extracted
        };
        if paths.len() > 1 {
            db.warn(
                &facts.krate,
                "ambiguous_broadcast_group",
                &format!("{file}:{}: {}", g.line, g.name),
            )?;
        }
        let module = gp.rsplit_once("::").map_or(&facts.krate[..], |x| x.0);
        for mem in &g.members {
            let cands = candidates(mem, module, &facts.krate);
            let callee = cands
                .iter()
                .find(|c| fn_paths.contains(c.as_str()) || facts.groups.contains(c))
                .cloned()
                .or_else(|| {
                    crate::scan::unique_suffix_match(
                        mem,
                        facts
                            .functions
                            .iter()
                            .map(|f| (f.friendly.as_str(), f.path.as_str())),
                    )
                })
                .unwrap_or_else(|| {
                    mem.strip_prefix("crate::")
                        .map_or_else(|| mem.clone(), |r| format!("{}::{r}", facts.krate))
                });
            db.conn.execute(
                "INSERT INTO group_members VALUES (?, ?, NULL, ?, ?)",
                duckdb::params![gp, callee, file, g.line],
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const META: &str = r#"{"packages":[
      {"name":"top","manifest_path":"/w/top/Cargo.toml","metadata":{"verus":{"verify":true}},
       "dependencies":[{"name":"mid"},{"name":"serde"}]},
      {"name":"mid","manifest_path":"/w/mid/Cargo.toml","metadata":{"verus":{"verify":true}},
       "dependencies":[{"name":"leaf-c"}]},
      {"name":"leaf-c","manifest_path":"/w/leaf/Cargo.toml","metadata":{"verus":{"verify":true}},"dependencies":[]},
      {"name":"plain","manifest_path":"/w/plain/Cargo.toml","metadata":null,"dependencies":[]}]}"#;

    #[test]
    fn dependency_order_and_filter() {
        let m = members_from_metadata(META).unwrap();
        assert_eq!(
            m.iter().map(|x| x.name.as_str()).collect::<Vec<_>>(),
            ["leaf-c", "mid", "top"]
        );
        assert_eq!(m[0].ident(), "leaf_c");
    }

    #[test]
    fn include_and_exclude() {
        let ws = Path::new("/w");
        let all = || members_from_metadata(META).unwrap();
        let names = |v: Vec<Member>| v.into_iter().map(|m| m.name).collect::<Vec<_>>();
        let keep = select_members(all(), ws, &[], &["mid".into()]).unwrap();
        assert_eq!(names(keep), ["leaf-c", "top"]);
        let keep = select_members(
            all(),
            ws,
            &["top".into(), "leaf*".into()],
            &["leaf-c".into()],
        )
        .unwrap();
        assert_eq!(names(keep), ["top"]);
        let by_dir = select_members(all(), ws, &["mid".into()], &[]).unwrap();
        assert_eq!(names(by_dir), ["mid"]);
        assert!(select_members(all(), ws, &[], &["*".into()]).is_err());
    }

    #[test]
    fn scan_notes_feature_gates_in_files_without_functions() {
        let ws = std::env::temp_dir().join(format!("vl-scan-{}", std::process::id()));
        std::fs::create_dir_all(ws.join("src")).unwrap();
        std::fs::write(
            ws.join("src/gated.rs"),
            "// no functions here\n#[cfg(feature = \"neg_x\")]\nmod hidden;\nbroadcast use group_z;\n",
        )
        .unwrap();
        let mut db = Db::in_memory().unwrap();
        let vir = include_str!("../tests/fixtures/mini.vir");
        load_crate_logs(
            &mut db,
            &ws,
            crate::adapters::newest(),
            "mini",
            "Cargo.toml",
            vir,
            "",
        )
        .unwrap();
        let rows = db
            .query_rows("SELECT what, detail FROM warnings WHERE crate = 'mini' AND what <> 'scan_unreadable_file' ORDER BY what")
            .unwrap();
        std::fs::remove_dir_all(&ws).unwrap();
        let what: Vec<&str> = rows.iter().skip(1).map(|r| r[0].as_str()).collect();
        assert_eq!(
            what,
            ["feature_gated_item", "module_use_in_function_less_file"]
        );
        assert_eq!(rows[1][1], "src/gated.rs:2: #[cfg(feature = \"neg_x\")]");
    }

    #[test]
    fn per_crate_log_dir_args() {
        let a = verus_args("c", Path::new("/o/c/log"), None);
        let s = a.join(" ");
        assert!(s.contains("-p c --fwd-verus-args-to roots -- --no-verify --log vir --log impl-names --log-dir /o/c/log"));
    }
}
