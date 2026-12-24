//! What a data crate's manifest may say.

use crate::workspace::{CrateInfo, WorkspaceCtx};
use toml::{Table, Value};

/// The dependency tables of a manifest, in both spellings Cargo reads.
const TABLES: [&str; 5] = [
    "dependencies",
    "dev-dependencies",
    "dev_dependencies",
    "build-dependencies",
    "build_dependencies",
];

/// `path` under crate directory `dir`, workspace-relative.
pub(super) fn under(dir: &str, path: &str) -> String {
    if dir.is_empty() {
        path.to_string()
    } else {
        format!("{dir}/{path}")
    }
}

/// `path` from directory `dir`, with `.` and `..` taken out; `None` when it leaves the workspace.
fn resolve(dir: &str, path: &str) -> Option<String> {
    if path.starts_with('/') {
        return None;
    }
    let mut parts: Vec<&str> = Vec::new();
    for s in dir.split('/').chain(path.split('/')) {
        match s {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            s => parts.push(s),
        }
    }
    Some(parts.join("/"))
}

/// The findings of `c`'s manifest; `judged` holds every data crate.
pub(super) fn check(
    ctx: &WorkspaceCtx<'_>,
    c: &CrateInfo,
    judged: &[&CrateInfo],
    out: &mut Vec<String>,
) {
    let file = under(&c.dir, "Cargo.toml");
    let read = |f: &str| {
        ctx.read(f)
            .and_then(|t| toml::from_str::<Table>(&t).ok())
            .ok_or_else(|| format!("{f}: cannot be read"))
    };
    let (doc, root) = match (read(&file), read("Cargo.toml")) {
        (Ok(d), Ok(r)) => (d, r),
        (Err(e), _) | (_, Err(e)) => return out.push(e),
    };
    let mut say = |m: String| out.push(format!("{file}: {m}"));

    if c.verified {
        say("`verify = true`: a data crate is plain Rust".into());
    }
    let build = doc.get("package").and_then(|p| p.get("build"));
    let script = under(&c.dir, "build.rs");
    if build.is_some_and(|b| b.as_bool() != Some(false))
        || ctx.crate_files_all(c).any(|f| f.path == script)
    {
        say("a build script: it can write code nobody reads".into());
    }
    let lib = doc.get("lib");
    let lib_path = lib.and_then(|l| l.get("path")).and_then(Value::as_str);
    if lib_path.is_some_and(|p| p != "src/lib.rs") {
        say("`[lib] path` is not src/lib.rs".into());
    }
    let is_true = |k: &str| lib.and_then(|l| l.get(k)).and_then(Value::as_bool) == Some(true);
    if is_true("proc-macro") || is_true("proc_macro") {
        say("a procedural macro library: its macros write code nobody reads".into());
    }
    if doc.contains_key("bin") {
        say("a binary: a data crate is a library".into());
    }

    let targets = doc.get("target").and_then(Value::as_table);
    let targets = targets.into_iter().flatten().filter_map(|(cfg, t)| {
        t.as_table()
            .map(|t| (format!("target.{cfg}.").replace('\'', ""), t))
    });
    for (place, table) in std::iter::once((String::new(), &doc)).chain(targets) {
        for key in TABLES {
            let deps = table.get(key).and_then(Value::as_table);
            for (name, dep) in deps.into_iter().flatten() {
                if !is_judged(name, dep, &c.dir, &root, judged) {
                    let package = dep.get("package").and_then(Value::as_str).unwrap_or(name);
                    say(format!(
                        "[{place}{key}] `{name}` (package `{package}`) is not a data crate of this workspace"
                    ));
                }
            }
        }
    }
}

/// Is dependency `name = dep` of the crate at `dir` a path to one of `judged`?
fn is_judged(name: &str, dep: &Value, dir: &str, root: &Table, judged: &[&CrateInfo]) -> bool {
    let inherited = dep.get("workspace").and_then(Value::as_bool) == Some(true);
    let (dep, dir) = if inherited {
        let shared = root
            .get("workspace")
            .and_then(|w| w.get("dependencies"))
            .and_then(|d| d.get(name));
        let Some(shared) = shared else { return false };
        (shared, "")
    } else {
        (dep, dir)
    };
    dep.get("path")
        .and_then(Value::as_str)
        .and_then(|p| resolve(dir, p))
        .is_some_and(|d| judged.iter().any(|c| c.dir == d))
}
