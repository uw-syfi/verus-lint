//! The dependencies a crate's manifest names, in every form Cargo reads.

use crate::workspace::{CrateInfo, WorkspaceCtx};
use toml::{Table, Value};

/// The dependency tables of a manifest, in both spellings Cargo reads, and whether only tests use what one names.
const TABLES: [(&str, bool); 5] = [
    ("dependencies", false),
    ("dev-dependencies", true),
    ("dev_dependencies", true),
    ("build-dependencies", false),
    ("build_dependencies", false),
];

/// Where a dependency comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Source {
    /// A path to this directory of the workspace (a crate may or may not be there).
    Path(String),
    /// A registry or a git repository.
    Outside,
    /// Not known: a path that leaves the workspace, or `workspace = true` for a name the workspace does not declare.
    Unknown,
}

/// One entry of a dependency table.
#[derive(Debug, Clone)]
pub(crate) struct Dependency {
    /// The table: `dependencies`, `target.cfg(unix).build-dependencies`.
    pub table: String,
    /// The name the crate uses it by.
    pub name: String,
    /// The package (`package = ".."`, else the name).
    pub package: String,
    /// Where it comes from, `workspace = true` followed.
    pub source: Source,
    /// Only the crate's tests use it.
    pub dev: bool,
}

/// `path` under crate directory `dir`, workspace-relative.
pub(crate) fn under(dir: &str, path: &str) -> String {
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

/// The manifest at workspace-relative `file`.
///
/// # Errors
/// It is not there, or is no TOML.
pub(crate) fn read(ctx: &WorkspaceCtx<'_>, file: &str) -> Result<Table, String> {
    ctx.read(file)
        .and_then(|t| toml::from_str(&t).ok())
        .ok_or_else(|| format!("{file}: cannot be read"))
}

/// Every dependency the manifest `doc` of `c` names, for any target; `root` is the workspace's manifest.
pub(crate) fn dependencies(c: &CrateInfo, doc: &Table, root: &Table) -> Vec<Dependency> {
    let targets = doc.get("target").and_then(Value::as_table);
    let targets = targets.into_iter().flatten().filter_map(|(cfg, t)| {
        t.as_table()
            .map(|t| (format!("target.{cfg}.").replace('\'', ""), t))
    });
    let mut out = Vec::new();
    for (place, table) in std::iter::once((String::new(), doc)).chain(targets) {
        for (key, dev) in TABLES {
            let deps = table.get(key).and_then(Value::as_table);
            for (name, dep) in deps.into_iter().flatten() {
                let (package, source) = entry(name, dep, &c.dir, root);
                out.push(Dependency {
                    table: format!("{place}{key}"),
                    name: name.clone(),
                    package,
                    source,
                    dev,
                });
            }
        }
    }
    out
}

/// The package and the source of `name = dep` in the manifest of the crate at `dir`.
fn entry(name: &str, dep: &Value, dir: &str, root: &Table) -> (String, Source) {
    let inherited = dep.get("workspace").and_then(Value::as_bool) == Some(true);
    let (dep, dir) = if inherited {
        let shared = root
            .get("workspace")
            .and_then(|w| w.get("dependencies"))
            .and_then(|d| d.get(name));
        let Some(shared) = shared else {
            return (name.to_string(), Source::Unknown);
        };
        (shared, "")
    } else {
        (dep, dir)
    };
    let package = dep.get("package").and_then(Value::as_str).unwrap_or(name);
    let source = match dep.get("path") {
        None => Source::Outside,
        Some(p) => p
            .as_str()
            .and_then(|p| resolve(dir, p))
            .map_or(Source::Unknown, Source::Path),
    };
    (package.to_string(), source)
}
