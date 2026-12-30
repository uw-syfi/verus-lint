//! The workspace: its crates and parsed files, and the per-rule view rules read.

use crate::cache::ParseCache;
use crate::ledger::Ledger;
use crate::modules::Place;
use crate::parse::ParsedFile;
use crate::pattern::Aliases;
use crate::texts::{Prose, prose};
use anyhow::{Context, Result};
use globset::{GlobSet, GlobSetBuilder};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

/// One crate of the workspace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrateInfo {
    /// Package name.
    pub name: String,
    /// The name its library has in code: `[lib] name`, else the package's with `_` for `-`.
    pub library: String,
    /// Directory relative to the workspace root, `/`-separated (`""` for the root package).
    pub dir: String,
    /// Indices into [`Workspace::files`] of the crate's `.rs` files.
    pub files: Vec<usize>,
    /// Its manifest sets `[package.metadata.verus] verify = true`: `cargo verus` verifies it.
    pub verified: bool,
}

/// The text of a file: held by the workspace, or read from the disk for whoever asks.
#[derive(Debug, Clone)]
pub enum Text<'a> {
    /// The workspace holds it.
    Here(&'a str),
    /// It was read.
    Read(Arc<str>),
}

impl std::ops::Deref for Text<'_> {
    type Target = str;

    fn deref(&self) -> &str {
        match self {
            Text::Here(t) => t,
            Text::Read(t) => t,
        }
    }
}

/// Every crate and parsed file, plus the non-Rust files rules read (ledgers).
#[derive(Debug, Default)]
pub struct Workspace {
    /// Root directory (empty for an in-memory workspace).
    pub root: PathBuf,
    /// Crates, sorted by directory.
    pub crates: Vec<CrateInfo>,
    /// Parsed files, sorted by path.
    pub files: Vec<ParsedFile>,
    /// In-memory non-Rust files by workspace-relative path (snippets); read before the disk.
    pub virtual_files: BTreeMap<String, String>,
    /// The `test_files` globs: paths that are test code as a whole.
    pub test_files: GlobSet,
    /// The `skip_dirs`: names of directories no file was read from.
    pub skip_dirs: Vec<String>,
    /// Ledgers read so far, by configured path (each is read once per run).
    ledgers: Mutex<BTreeMap<String, Option<Arc<Ledger>>>>,
    /// The files of the workspace directory, listed once per run.
    listed: OnceLock<Vec<String>>,
    /// The files that are no parsed source and were read, by path: rules over texts read the same ones.
    texts: Mutex<HashMap<String, Option<Arc<str>>>>,
    /// What a file says to a reader, by path ([`crate::texts::prose`]): rules over texts ask for the same files.
    prose: Mutex<HashMap<String, Arc<Prose>>>,
    /// Per file, its [`ParseCache`] key when loaded through one (empty otherwise).
    pub(crate) parse_keys: Vec<[u8; 32]>,
    /// The `[ast] test_features` (`<crate>/<feature>` or `<feature>`): an item or `mod` gated only
    /// by them (with or without `test`) is test code ([`Workspace::apply_test_features`]).
    pub test_features: BTreeSet<String>,
    /// Every exported rename and type alias of the workspace ([`Workspace::index_aliases`]).
    pub(crate) exported_aliases: Aliases,
    /// Per file, its own renames and aliases joined with `exported_aliases`, when it has any.
    file_aliases: Vec<Option<Aliases>>,
}

/// Whether feature `x` of the crate named `krate` is in `[ast] test_features`: listed as
/// `<krate>/<x>`, or as `<x>` for every crate. A file in no crate matches only the bare form.
pub(crate) fn listed(set: &BTreeSet<String>, krate: Option<&str>, x: &str) -> bool {
    set.contains(x) || krate.is_some_and(|k| set.contains(&format!("{k}/{x}")))
}

/// Compile workspace-relative globs: `*` stays inside one directory, `**` crosses them.
///
/// # Errors
/// A malformed glob.
pub fn globset(globs: &[String]) -> Result<GlobSet> {
    let mut b = GlobSetBuilder::new();
    for g in globs {
        b.add(
            globset::GlobBuilder::new(g)
                .literal_separator(true)
                .build()
                .with_context(|| format!("bad glob `{g}`"))?,
        );
    }
    Ok(b.build()?)
}

/// Is `name` a Rust source file's?
pub(crate) fn is_rs(name: &str) -> bool {
    Path::new(name)
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("rs"))
}

fn rel(root: &Path, p: &Path) -> String {
    p.strip_prefix(root)
        .unwrap_or(p)
        .to_string_lossy()
        .replace('\\', "/")
}

/// A manifest's package name, the name of its library in code, and whether it sets `[package.metadata.verus] verify = true`.
fn package(manifest: &Path) -> Option<(String, String, bool)> {
    let text = std::fs::read_to_string(manifest).ok()?;
    let doc: toml::Table = toml::from_str(&text).ok()?;
    let name = doc.get("package")?.get("name")?.as_str()?.to_string();
    let library = lib_name(&doc).unwrap_or_else(|| in_code(&name));
    Some((name, library, verified(&doc)))
}

/// `name` as code writes it.
fn in_code(name: &str) -> String {
    name.replace('-', "_")
}

/// The `[lib] name` of a manifest.
fn lib_name(doc: &toml::Table) -> Option<String> {
    Some(in_code(doc.get("lib")?.get("name")?.as_str()?))
}

/// `[package.metadata.verus] verify = true` in a parsed manifest.
fn verified(doc: &toml::Table) -> bool {
    doc.get("package")
        .and_then(|p| p.get("metadata"))
        .and_then(|m| m.get("verus"))
        .and_then(|v| v.get("verify"))
        .and_then(toml::Value::as_bool)
        == Some(true)
}

/// The workspace's crate directories: the root when it is a package, then each `members` glob
/// match holding a `Cargo.toml` that no `exclude` glob names.
fn member_dirs(root: &Path, doc: &toml::Table) -> Result<Vec<PathBuf>> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    if doc.contains_key("package") {
        dirs.push(root.to_path_buf());
    }
    let ws = doc.get("workspace");
    let list = |k: &str| -> Vec<String> {
        ws.and_then(|w| w.get(k))
            .and_then(toml::Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default()
    };
    let excluded = globset(&list("exclude"))?;
    for m in list("members") {
        let pat = root.join(&m).to_string_lossy().into_owned();
        for p in glob::glob(&pat)
            .with_context(|| format!("bad member glob `{m}`"))?
            .flatten()
        {
            if p.join("Cargo.toml").is_file()
                && !excluded.is_match(rel(root, &p))
                && !dirs.contains(&p)
            {
                dirs.push(p);
            }
        }
    }
    Ok(dirs)
}

/// Is `name` a directory no source file is read from?
fn not_walked(name: &str, skip: &[String]) -> bool {
    name == "target" || name == ".git" || skip.iter().any(|s| s == name)
}

fn walk_rs(dir: &Path, crate_dir: &Path, skip: &[String], out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = rd.filter_map(Result::ok).collect();
    entries.sort_by_key(std::fs::DirEntry::file_name);
    for e in entries {
        let p = e.path();
        let name = e.file_name().to_string_lossy().into_owned();
        let Ok(ft) = e.file_type() else { continue };
        if ft.is_dir() {
            // Dot-directories are walked: a `#[path]` module may live in one, and the compiler
            // reads it. Only `.git` (never source) is skipped.
            if not_walked(&name, skip) {
                continue;
            }
            if p != crate_dir && p.join("Cargo.toml").exists() {
                continue; // a nested crate owns its own files
            }
            walk_rs(&p, crate_dir, skip, out);
        } else if ft.is_file() && is_rs(&name) {
            out.push(p);
        }
    }
}

impl Workspace {
    /// Discover the crates of the Cargo workspace at `root` (its `[workspace] members` globs and
    /// a root `[package]`), and parse every `.rs` file under them in parallel.
    ///
    /// # Errors
    /// No readable `Cargo.toml` at `root`, or a bad glob.
    pub fn load(root: &Path, test_files: &[String], skip_dirs: &[String]) -> Result<Self> {
        Self::load_with(root, test_files, skip_dirs, None)
    }

    /// [`Workspace::load`], reading and storing parsed files in `cache` when given.
    ///
    /// # Errors
    /// As [`Workspace::load`].
    pub fn load_with(
        root: &Path,
        test_files: &[String],
        skip_dirs: &[String],
        cache: Option<&ParseCache>,
    ) -> Result<Self> {
        let root = root
            .canonicalize()
            .with_context(|| format!("workspace root {}", root.display()))?;
        let manifest = root.join("Cargo.toml");
        let text = std::fs::read_to_string(&manifest)
            .with_context(|| format!("reading {}", manifest.display()))?;
        let doc: toml::Table =
            toml::from_str(&text).with_context(|| format!("parsing {}", manifest.display()))?;
        let dirs = member_dirs(&root, &doc)?;
        let mut crates: Vec<(CrateInfo, Vec<PathBuf>)> = dirs
            .iter()
            .filter_map(|d| {
                let (name, library, verified) = package(&d.join("Cargo.toml"))?;
                let mut files = Vec::new();
                walk_rs(d, d, skip_dirs, &mut files);
                Some((
                    CrateInfo {
                        name,
                        library,
                        dir: rel(&root, d),
                        files: Vec::new(),
                        verified,
                    },
                    files,
                ))
            })
            .collect();
        crates.sort_by(|a, b| a.0.dir.cmp(&b.0.dir));
        let tests = globset(test_files)?;
        let mut jobs: Vec<(usize, String, PathBuf)> = Vec::new();
        for (ci, (_, files)) in crates.iter().enumerate() {
            for f in files {
                jobs.push((ci, rel(&root, f), f.clone()));
            }
        }
        jobs.sort_by(|a, b| a.1.cmp(&b.1));
        let files: Vec<(ParsedFile, Option<[u8; 32]>)> = jobs
            .par_iter()
            .map(|(ci, r, p)| {
                let (src, unread) = match std::fs::read_to_string(p) {
                    Ok(s) => (s, None),
                    Err(e) => (String::new(), Some(format!("0:0: cannot read it: {e}"))),
                };
                let is_test = tests.is_match(r);
                let (mut f, key) = match cache {
                    Some(c) => {
                        let (f, key) = c.parse(r, src, is_test);
                        (f, Some(key))
                    }
                    None => (ParsedFile::parse(r, src, is_test), None),
                };
                f.crate_index = Some(*ci);
                if unread.is_some() {
                    f.parse_error = unread;
                }
                (f, key)
            })
            .collect();
        let (files, parse_keys): (Vec<ParsedFile>, Vec<Option<[u8; 32]>>) =
            files.into_iter().unzip();
        let parse_keys = parse_keys.into_iter().flatten().collect();
        let mut crates: Vec<CrateInfo> = crates.into_iter().map(|(c, _)| c).collect();
        for (i, f) in files.iter().enumerate() {
            if let Some(ci) = f.crate_index {
                crates[ci].files.push(i);
            }
        }
        let mut ws = Self {
            root,
            crates,
            files,
            virtual_files: BTreeMap::new(),
            test_files: tests,
            skip_dirs: skip_dirs.to_vec(),
            ledgers: Mutex::default(),
            listed: OnceLock::new(),
            texts: Mutex::default(),
            prose: Mutex::default(),
            parse_keys,
            test_features: BTreeSet::new(),
            exported_aliases: Aliases::default(),
            file_aliases: Vec::new(),
        };
        ws.mark_cfg_test_module_files();
        ws.index_aliases();
        Ok(ws)
    }

    /// Build an in-memory workspace from `(path, contents)` pairs. `.rs` files are parsed; a
    /// `Cargo.toml` names the crate of its directory (and is a virtual file too); any other file
    /// is a virtual file. A `.rs` file under no `Cargo.toml` belongs to the crate whose directory is
    /// the part of its path before `/src/` (or its parent directory), named after that directory.
    ///
    /// # Errors
    /// A bad `test_files` glob.
    pub fn from_memory(files: &[(&str, &str)], test_files: &[String]) -> Result<Self> {
        let tests = globset(test_files)?;
        let mut named: BTreeMap<String, String> = BTreeMap::new();
        let mut verified_dirs: BTreeSet<String> = BTreeSet::new();
        let mut libraries: BTreeMap<String, String> = BTreeMap::new();
        let mut virtual_files = BTreeMap::new();
        for (p, text) in files {
            if let Some(dir) = p.strip_suffix("Cargo.toml") {
                let dir = dir.trim_end_matches('/').to_string();
                let doc = toml::from_str::<toml::Table>(text).ok();
                if let Some(l) = doc.as_ref().and_then(lib_name) {
                    libraries.insert(dir.clone(), l);
                }
                if doc.as_ref().is_some_and(verified) {
                    verified_dirs.insert(dir.clone());
                }
                let name = doc
                    .and_then(|d| d.get("package")?.get("name")?.as_str().map(String::from))
                    .unwrap_or_else(|| dir.replace('/', "-"));
                named.insert(dir, name);
                // Kept readable too, so rules that read manifests (`WorkspaceCtx::read`) see it.
                virtual_files.insert((*p).to_string(), (*text).to_string());
            } else if !is_rs(p) {
                virtual_files.insert((*p).to_string(), (*text).to_string());
            }
        }
        let mut rs: Vec<(&str, &str)> = files.iter().copied().filter(|(p, _)| is_rs(p)).collect();
        rs.sort_unstable();
        let mut crate_dirs: BTreeMap<String, String> = named.clone();
        let owner = |p: &str, named: &BTreeMap<String, String>| -> String {
            if let Some(d) = named
                .keys()
                .filter(|d| d.is_empty() || p.starts_with(&format!("{d}/")))
                .max_by_key(|d| d.len())
            {
                return d.clone();
            }
            p.find("/src/").map_or_else(
                || {
                    p.rsplit_once('/')
                        .map_or(String::new(), |(d, _)| d.to_string())
                },
                |i| p[..i].to_string(),
            )
        };
        for (p, _) in &rs {
            let d = owner(p, &named);
            crate_dirs.entry(d.clone()).or_insert_with(|| {
                if d.is_empty() {
                    "root".into()
                } else {
                    d.replace('/', "-")
                }
            });
        }
        let mut crates: Vec<CrateInfo> = crate_dirs
            .into_iter()
            .map(|(dir, name)| CrateInfo {
                library: libraries.remove(&dir).unwrap_or_else(|| in_code(&name)),
                name,
                verified: verified_dirs.contains(&dir),
                dir,
                files: Vec::new(),
            })
            .collect();
        crates.sort_by(|a, b| a.dir.cmp(&b.dir));
        let mut parsed = Vec::new();
        for (i, (p, text)) in rs.iter().enumerate() {
            let d = owner(p, &named);
            let ci = crates.iter().position(|c| c.dir == d);
            let mut f = ParsedFile::parse(p, (*text).to_string(), tests.is_match(p));
            f.crate_index = ci;
            if let Some(ci) = ci {
                crates[ci].files.push(i);
            }
            parsed.push(f);
        }
        let mut ws = Self {
            root: PathBuf::new(),
            crates,
            files: parsed,
            virtual_files,
            test_files: tests,
            skip_dirs: Vec::new(),
            ledgers: Mutex::default(),
            listed: OnceLock::new(),
            texts: Mutex::default(),
            prose: Mutex::default(),
            parse_keys: Vec::new(),
            test_features: BTreeSet::new(),
            exported_aliases: Aliases::default(),
            file_aliases: Vec::new(),
        };
        ws.mark_cfg_test_module_files();
        ws.index_aliases();
        Ok(ws)
    }

    /// Index the renames and type aliases path patterns resolve ([`crate::pattern::Aliases`]):
    /// every exported one of the workspace, and per file its own on top of those.
    fn index_aliases(&mut self) {
        let mut exported = Aliases::default();
        for f in &self.files {
            exported.extend(&Aliases::of_file(f, true));
        }
        let mut closed = exported.clone();
        closed.close();
        self.file_aliases = self
            .files
            .iter()
            .map(|f| {
                let own = Aliases::of_file(f, false);
                (!own.is_empty()).then(|| {
                    let mut a = exported.clone();
                    a.extend(&own);
                    a.close();
                    a
                })
            })
            .collect();
        self.exported_aliases = closed;
    }

    /// The renames and aliases a path pattern resolves in `file`.
    #[must_use]
    pub fn aliases(&self, file: &ParsedFile) -> &Aliases {
        self.files
            .binary_search_by(|f| f.path.as_str().cmp(&file.path))
            .ok()
            .and_then(|i| self.file_aliases.get(i)?.as_ref())
            .unwrap_or(&self.exported_aliases)
    }

    /// Treat code gated only by these features (each `<crate>/<feature>`, that crate's feature, or
    /// `<feature>`, the feature of every crate) (`#[cfg(feature = "x")]`, `#[cfg(any(test, feature =
    /// "x"))]`) as test code: such items join their file's test spans, and a file declared by such a
    /// `mod` (and every file under its directory) is a test file. Features a build never enables
    /// outside tests (development-only test support) belong here; listing any other makes its code
    /// uncounted.
    pub fn apply_test_features(&mut self, features: &[String]) {
        self.test_features = features.iter().cloned().collect();
        if self.test_features.is_empty() {
            return;
        }
        let set = self.test_features.clone();
        let names: Vec<Option<String>> = self
            .files
            .iter()
            .map(|f| f.crate_index.map(|i| self.crates[i].name.clone()))
            .collect();
        for (f, name) in self.files.iter_mut().zip(&names) {
            let moved: Vec<(u32, u32)> = f
                .feature_spans
                .iter()
                .filter(|(_, _, fs)| fs.iter().all(|x| listed(&set, name.as_deref(), x)))
                .map(|&(a, b, _)| (a, b))
                .collect();
            if moved.is_empty() || f.is_test_file {
                continue;
            }
            f.test_spans.extend(moved);
            f.test_spans.sort_unstable();
            f.non_test_lines = f
                .lines
                .saturating_sub(crate::parse::span_lines(&f.test_spans));
        }
        self.mark_cfg_test_module_files();
    }

    /// A file compiled only under `#[cfg(test)] mod name;` is test code as a whole, exactly like a
    /// `test_files` match: every rule that skips test code skips it, and its lines are not counted
    /// as non-test lines.
    fn mark_cfg_test_module_files(&mut self) {
        let tests: BTreeSet<String> = self
            .cfg_test_module_files()
            .into_iter()
            .map(String::from)
            .collect();
        for f in &mut self.files {
            if tests.contains(&f.path) {
                f.is_test_file = true;
                f.non_test_lines = 0;
            }
        }
    }

    /// Files compiled only for tests because a parent file declares them with
    /// `#[cfg(test)] mod name;`, plus every file under that module's directory. Neither the
    /// `test_files` globs nor the `#[cfg(test)]` item spans of one file cover them.
    #[must_use]
    pub fn cfg_test_module_files(&self) -> BTreeSet<&str> {
        let test_mod = |f: &ParsedFile, m: &crate::parse::ModDecl| {
            let name = f.crate_index.map(|i| self.crates[i].name.as_str());
            m.cfg_test
                || (!m.cfg_features.is_empty()
                    && m.cfg_features
                        .iter()
                        .all(|x| listed(&self.test_features, name, x)))
        };
        self.gated_module_files(&test_mod)
            .into_iter()
            .map(|(p, _, _)| p)
            .collect()
    }

    /// Files an out-of-line `mod name;` compiles when `gated` (given the declaring file and the
    /// declaration) holds for it, plus every file under that module's directory, each with the
    /// declaring file and the declaration.
    #[must_use]
    pub fn gated_module_files(
        &self,
        gated: &dyn Fn(&ParsedFile, &crate::parse::ModDecl) -> bool,
    ) -> Vec<(&str, &ParsedFile, &crate::parse::ModDecl)> {
        type Gated<'w> = (String, &'w ParsedFile, &'w crate::parse::ModDecl);
        let mut roots: Vec<Gated<'_>> = Vec::new();
        let mut prefixes: Vec<Gated<'_>> = Vec::new();
        for f in &self.files {
            let (parent, file) = f.path.rsplit_once('/').unwrap_or(("", f.path.as_str()));
            let join = |a: &str, b: &str| {
                if a.is_empty() {
                    b.to_string()
                } else {
                    format!("{a}/{b}")
                }
            };
            // `mod x;` in lib.rs, main.rs or mod.rs is a sibling; in `a.rs` it is under `a/`.
            let dir = if matches!(file, "lib.rs" | "main.rs" | "mod.rs") {
                parent.to_string()
            } else {
                join(parent, file.trim_end_matches(".rs"))
            };
            for m in f.mods.iter().filter(|m| m.external && gated(f, m)) {
                for c in Place::by_name(&f.path).candidates(m).unwrap_or_default() {
                    roots.push((c.path, f, m));
                }
                prefixes.push((join(&dir, &format!("{}/", m.name)), f, m));
            }
        }
        self.files
            .iter()
            .filter_map(|f| {
                let p = f.path.as_str();
                roots
                    .iter()
                    .find(|(r, _, _)| r == p)
                    .or_else(|| prefixes.iter().find(|(x, _, _)| p.starts_with(x.as_str())))
                    .map(|(_, d, m)| (p, *d, *m))
            })
            .collect()
    }

    /// Files that compile only when one of the cfgs `names` is set: an out-of-line `mod name;` that needs
    /// one ([`crate::parse::ModDecl::cfg_names`]) declares them, or a file under such a module's directory
    /// is one. A file that another declaration compiles without them is not one.
    #[must_use]
    pub fn cfg_module_files(&self, names: &BTreeSet<String>) -> BTreeSet<&str> {
        let needs = |_: &ParsedFile, m: &crate::parse::ModDecl| {
            !m.cfg_names.is_empty() && m.cfg_names.iter().all(|n| names.contains(n))
        };
        let gated: BTreeSet<&str> = self
            .gated_module_files(&needs)
            .into_iter()
            .map(|(p, _, _)| p)
            .collect();
        // Every file that a declaration without the cfgs reaches, from the files that are open anyway.
        let mut open: BTreeSet<(&str, Place)> = BTreeSet::new();
        let mut todo: Vec<(&ParsedFile, Place)> = self
            .files
            .iter()
            .filter(|f| !gated.contains(f.path.as_str()))
            .map(|f| (f, Place::by_name(&f.path)))
            .collect();
        while let Some((f, place)) = todo.pop() {
            if !open.insert((f.path.as_str(), place.clone())) {
                continue;
            }
            for m in f.mods.iter().filter(|m| m.external && !needs(f, m)) {
                for c in place.candidates(m).unwrap_or_default() {
                    if let Some(g) = self.file_opened(&c.opened, &c.path) {
                        todo.push((g, c.place));
                    }
                }
            }
        }
        let also: BTreeSet<&str> = open.into_iter().map(|(p, _)| p).collect();
        gated.difference(&also).copied().collect()
    }

    /// The file at workspace-relative `path` (`..` resolved), if it was read. `opened`: the same path as
    /// the compiler opens it, which a symlink before a `..` leads elsewhere.
    #[must_use]
    pub fn file_opened(&self, opened: &str, path: &str) -> Option<&ParsedFile> {
        // An absolute path into the workspace names one of its files.
        let root = self.root.to_string_lossy();
        let path = path
            .strip_prefix(&*root)
            .filter(|_| !root.is_empty())
            .and_then(|p| p.strip_prefix('/'))
            .unwrap_or(path);
        let at = self
            .files
            .binary_search_by(|f| f.path.as_str().cmp(path))
            .ok()?;
        let real = |p: &str| self.root.join(p).canonicalize().ok();
        let same = root.is_empty()
            || !opened.split('/').any(|p| p == "..")
            || real(opened).is_some_and(|p| Some(p) == real(path));
        same.then(|| &self.files[at])
    }

    /// Does the compiler find a file at workspace-relative `path`?
    #[must_use]
    pub fn is_file(&self, path: &str) -> bool {
        if self.root.as_os_str().is_empty() {
            return self.file_opened(path, path).is_some();
        }
        self.root.join(path).is_file()
    }

    /// The names in directory `dir`, sorted (in memory: of what holds a source file).
    #[must_use]
    pub fn names_in(&self, dir: &str) -> Vec<String> {
        let mut out: Vec<String> = if self.root.as_os_str().is_empty() {
            let below = |f: &ParsedFile| {
                let rest = f.path.strip_prefix(dir)?.strip_prefix('/')?;
                rest.split('/').next().map(String::from)
            };
            self.files.iter().filter_map(below).collect()
        } else {
            let entries = std::fs::read_dir(self.root.join(dir)).into_iter().flatten();
            entries
                .flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect()
        };
        out.sort();
        out.dedup();
        out
    }

    /// Why the walk that finds the source files missed `path` (workspace-relative, `..` resolved), a
    /// file the compiler opens as `opened`.
    #[must_use]
    pub fn why_unread(&self, opened: &str, path: &str) -> String {
        if path.starts_with('/') || path.split('/').next() == Some("..") {
            return "it is outside the workspace".into();
        }
        let holds = |c: &&CrateInfo| {
            c.dir.is_empty()
                || path
                    .strip_prefix(c.dir.as_str())
                    .is_some_and(|r| r.starts_with('/'))
        };
        let home = self
            .crates
            .iter()
            .filter(holds)
            .max_by_key(|c| c.dir.len())
            .map(|c| c.dir.as_str());
        let known = home.unwrap_or("").len();
        // Before a `..`, a symlink leads elsewhere than the names say.
        let link = opened
            .match_indices("/..")
            .map(|(i, _)| &opened[..i])
            .find(|p| self.root.join(p).is_symlink());
        if let Some(p) = link {
            return format!("`{p}` is a symlink, which the lint does not follow");
        }
        let ends = path
            .match_indices('/')
            .map(|(i, _)| i)
            .chain([path.len()])
            .filter(|&i| i > known);
        for end in ends {
            let at = &path[..end];
            let name = at.rsplit('/').next().unwrap_or(at);
            let disk = self.root.join(at);
            if disk.is_symlink() {
                return format!("`{at}` is a symlink, which the lint does not follow");
            }
            if end < path.len() && not_walked(name, &self.skip_dirs) {
                return format!("`{at}` is a directory the lint does not enter");
            }
            if end < path.len() && disk.join("Cargo.toml").exists() {
                return format!(
                    "`{at}` has a `Cargo.toml` of its own and is no member of the workspace"
                );
            }
        }
        if home.is_none() {
            "no crate of the workspace holds it".into()
        } else if is_rs(path) {
            "the lint did not find it".into()
        } else {
            "its name does not end in `.rs`".into()
        }
    }

    /// Read a workspace-relative non-source file (a ledger): the in-memory copy, else the disk.
    #[must_use]
    pub fn read(&self, rel: &str) -> Option<String> {
        if let Some(t) = self.virtual_files.get(rel) {
            return Some(t.clone());
        }
        if self.root.as_os_str().is_empty() {
            return None;
        }
        std::fs::read_to_string(self.root.join(rel)).ok()
    }

    /// Every file of the workspace directory, in a crate or not, workspace-relative and sorted. The directories that the
    /// search for source files does not enter are left out here too, and so are symbolic links.
    #[must_use]
    pub fn all_files(&self) -> Vec<String> {
        self.listed.get_or_init(|| self.list_files()).clone()
    }

    fn list_files(&self) -> Vec<String> {
        fn walk(root: &Path, dir: &Path, skip: &[String], out: &mut Vec<String>) {
            for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
                let Ok(kind) = e.file_type() else { continue };
                if kind.is_file() {
                    out.push(rel(root, &e.path()));
                } else if kind.is_dir() && !not_walked(&e.file_name().to_string_lossy(), skip) {
                    walk(root, &e.path(), skip, out);
                }
            }
        }
        let mut out: Vec<String> = Vec::new();
        if self.root.as_os_str().is_empty() {
            out.extend(self.virtual_files.keys().cloned());
            out.extend(self.files.iter().map(|f| f.path.clone()));
        } else {
            walk(&self.root, &self.root, &self.skip_dirs, &mut out);
        }
        out.sort();
        out
    }

    /// Every file below `dir`, a directory beside the workspace (`../docs`), written from the workspace (`../docs/a.md`); none
    /// when it is not there. What [`Workspace::all_files`] leaves out is left out here.
    #[must_use]
    pub fn files_beside(&self, dir: &str) -> Vec<String> {
        fn walk(at: &Path, shown: &str, skip: &[String], out: &mut Vec<String>) {
            for e in std::fs::read_dir(at).into_iter().flatten().flatten() {
                let name = e.file_name().to_string_lossy().into_owned();
                let shown = format!("{shown}/{name}");
                let Ok(kind) = e.file_type() else { continue };
                if kind.is_file() {
                    out.push(shown);
                } else if kind.is_dir() && !not_walked(&name, skip) {
                    walk(&e.path(), &shown, skip, out);
                }
            }
        }
        let dir = dir.trim_end_matches('/');
        let mut out = Vec::new();
        if self.root.as_os_str().is_empty() {
            let below = format!("{dir}/");
            out.extend(
                self.virtual_files
                    .keys()
                    .filter(|p| p.starts_with(&below))
                    .cloned(),
            );
        } else {
            walk(&self.root.join(dir), dir, &self.skip_dirs, &mut out);
        }
        out.sort();
        out
    }

    /// The text of the file at workspace-relative `path`: a source file as it was read, any other from
    /// memory or the disk. Bytes that are no UTF-8 are replaced.
    #[must_use]
    pub fn source(&self, path: &str) -> Option<Text<'_>> {
        if let Ok(i) = self.files.binary_search_by(|f| f.path.as_str().cmp(path)) {
            return Some(Text::Here(&self.files[i].source));
        }
        if let Some(t) = self.virtual_files.get(path) {
            return Some(Text::Here(t));
        }
        if self.root.as_os_str().is_empty() {
            return None;
        }
        let held = || {
            self.texts
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        };
        if let Some(t) = held().get(path) {
            return t.clone().map(Text::Read);
        }
        // Read outside the lock: many files are read at once.
        let bytes = std::fs::read(self.root.join(path)).ok();
        let text = bytes.map(|b| Arc::<str>::from(String::from_utf8_lossy(&b)));
        held().insert(path.to_string(), text.clone());
        text.map(Text::Read)
    }

    /// The paragraphs that the file at `path` says to a reader, read once per run; `None` for a file of another kind and
    /// for one that cannot be read.
    pub(crate) fn prose(&self, path: &str) -> Option<Arc<Prose>> {
        let held = || {
            self.prose
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        };
        if let Some(p) = held().get(path) {
            return Some(p.clone());
        }
        let p = Arc::new(prose(path, &self.source(path)?)?);
        held().insert(path.to_string(), p.clone());
        Some(p)
    }

    /// Every workspace-relative file under directory `dir` (at any depth) with extension `ext`, in-memory files first,
    /// else the disk; sorted.
    #[must_use]
    pub fn list(&self, dir: &str, ext: &str) -> Vec<String> {
        let dir = dir.trim_end_matches('/');
        let prefix = format!("{dir}/");
        let has_ext = |p: &str| {
            Path::new(p)
                .extension()
                .is_some_and(|x| x.eq_ignore_ascii_case(ext))
        };
        let virt: Vec<String> = self
            .virtual_files
            .keys()
            .filter(|p| p.starts_with(&prefix) && has_ext(p))
            .cloned()
            .collect();
        if !virt.is_empty() || self.root.as_os_str().is_empty() {
            return virt;
        }
        let mut out = Vec::new();
        let mut stack = vec![self.root.join(dir)];
        while let Some(d) = stack.pop() {
            let Ok(rd) = std::fs::read_dir(&d) else {
                continue;
            };
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x.eq_ignore_ascii_case(ext)) {
                    out.push(rel(&self.root, &p));
                }
            }
        }
        out.sort();
        out
    }

    /// The ledger at a workspace-relative path: a file, or a directory whose `.md` files (at any
    /// depth) each hold one row (see [`crate::ledger`]). In-memory files are read before the
    /// disk; `None` when neither has it. Read once per run.
    #[must_use]
    pub fn ledger(&self, rel: &str) -> Option<Arc<Ledger>> {
        let mut cache = self
            .ledgers
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        cache
            .entry(rel.to_string())
            .or_insert_with(|| self.read_ledger(rel).map(Arc::new))
            .clone()
    }

    fn read_ledger(&self, at: &str) -> Option<Ledger> {
        let at = at.trim_end_matches('/');
        if let Some(t) = self.virtual_files.get(at) {
            return Some(Ledger::new(at, false, vec![(at.to_string(), t.clone())]));
        }
        let prefix = format!("{at}/");
        let virt: Vec<(String, String)> = self
            .virtual_files
            .iter()
            .filter(|(p, _)| {
                p.starts_with(&prefix)
                    && Path::new(p)
                        .extension()
                        .is_some_and(|x| x.eq_ignore_ascii_case("md"))
            })
            .map(|(p, t)| (p.clone(), t.clone()))
            .collect();
        if !virt.is_empty() {
            return Some(Ledger::new(at, true, virt));
        }
        if self.root.as_os_str().is_empty() {
            return None;
        }
        let path = self.root.join(at);
        if !path.is_dir() {
            let t = std::fs::read_to_string(&path).ok()?;
            return Some(Ledger::new(at, false, vec![(at.to_string(), t)]));
        }
        let mut files = Vec::new();
        let mut stack = vec![path];
        while let Some(d) = stack.pop() {
            let Ok(rd) = std::fs::read_dir(&d) else {
                continue;
            };
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x.eq_ignore_ascii_case("md"))
                    && let Ok(t) = std::fs::read_to_string(&p)
                {
                    files.push((rel(&self.root, &p), t));
                }
            }
        }
        Some(Ledger::new(at, true, files))
    }
}

/// What one rule instance sees: the workspace, restricted by the runner to the files the
/// instance's `include`/`exclude` globs select. Rules never filter paths themselves.
#[derive(Clone, Copy)]
pub struct WorkspaceCtx<'a> {
    /// The whole workspace.
    pub ws: &'a Workspace,
    pub(crate) in_scope: &'a [bool],
    /// Every enabled instance's names, for a `rule_names` instance (else empty).
    pub(crate) instances: &'a [crate::names::InstanceNames],
}

impl<'a> WorkspaceCtx<'a> {
    /// The files this instance judges.
    pub fn files(&self) -> impl Iterator<Item = &'a ParsedFile> + 'a {
        let scope = self.in_scope;
        self.ws
            .files
            .iter()
            .enumerate()
            .filter(move |(i, _)| scope[*i])
            .map(|(_, f)| f)
    }

    /// Does this instance judge the file?
    #[must_use]
    pub fn in_scope(&self, file: &ParsedFile) -> bool {
        self.ws
            .files
            .binary_search_by(|f| f.path.as_str().cmp(&file.path))
            .is_ok_and(|i| self.in_scope[i])
    }

    /// Every crate.
    #[must_use]
    pub fn crates(&self) -> &'a [CrateInfo] {
        &self.ws.crates
    }

    /// The crate owning a file.
    #[must_use]
    pub fn crate_of(&self, file: &ParsedFile) -> Option<&'a CrateInfo> {
        file.crate_index.map(|i| &self.ws.crates[i])
    }

    /// The in-scope files of one crate.
    pub fn crate_files(&self, c: &'a CrateInfo) -> impl Iterator<Item = &'a ParsedFile> + 'a {
        let scope = self.in_scope;
        let ws = self.ws;
        c.files
            .iter()
            .filter(move |&&i| scope[i])
            .map(move |&i| &ws.files[i])
    }

    /// Every file of one crate, in this instance's scope or not.
    pub fn crate_files_all(&self, c: &'a CrateInfo) -> impl Iterator<Item = &'a ParsedFile> + 'a {
        let ws = self.ws;
        c.files.iter().map(move |&i| &ws.files[i])
    }

    /// Read a workspace-relative non-source file.
    #[must_use]
    pub fn read(&self, rel: &str) -> Option<String> {
        self.ws.read(rel)
    }

    /// The ledger at a workspace-relative file or directory ([`Workspace::ledger`]).
    #[must_use]
    pub fn ledger(&self, rel: &str) -> Option<Arc<Ledger>> {
        self.ws.ledger(rel)
    }

    /// Is a workspace-relative path test code as a whole (`[ast] test_files`)?
    #[must_use]
    pub fn is_test_path(&self, rel: &str) -> bool {
        self.ws.test_files.is_match(rel)
    }
}
