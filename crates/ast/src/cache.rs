//! A content-addressed cache of parsed files (`--parse-cache DIR`).
//!
//! Parsing is most of a run's time. A caller that lints many near-identical copies of one tree
//! (a suite of negative controls, each planting one change) can share one cache directory: each
//! run then parses only the files whose content it has not seen before.
//!
//! An entry's name is the SHA-256 of everything [`ParsedFile::parse`] reads: the file's
//! workspace-relative path, its test-file flag and its bytes, plus the SHA-256 of the running
//! executable, so a rebuilt binary (a changed parser or fact format) never reads an entry another
//! build wrote. A stale entry is therefore impossible by construction; there is no expiry. An
//! entry repeats its key in a header and is written to a temporary file and renamed into place,
//! so readers never see a partial entry; an entry that does not read back (a missing, truncated
//! or foreign file) is a miss, and the file is parsed and the entry rewritten.

use crate::diag::Diagnostic;
use crate::parse::{CfgGhostStmt, ParsedFile, SurfaceItem};
use crate::workspace::CrateInfo;
use anyhow::{Context, Result};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Header of every entry, before its 32-byte key.
const MAGIC: &[u8] = b"verus-lint-ast parse cache 4\n";
/// Header of every file-scope findings entry, before its 32-byte key.
const FINDINGS_MAGIC: &[u8] = b"verus-lint-ast findings cache 1\n";

/// A parse cache rooted at a directory.
#[derive(Debug)]
pub struct ParseCache {
    dir: PathBuf,
    /// SHA-256 of the running executable.
    build: [u8; 32],
    hits: AtomicUsize,
    misses: AtomicUsize,
    finding_hits: AtomicUsize,
    finding_misses: AtomicUsize,
}

impl ParseCache {
    /// Open (creating it if needed) the cache at `dir`, keyed to the running executable.
    ///
    /// # Errors
    /// The directory cannot be created, or the running executable cannot be read.
    pub fn open(dir: &Path) -> Result<Self> {
        let exe = std::env::current_exe().context("locating the running executable")?;
        let bytes = std::fs::read(&exe).with_context(|| format!("reading {}", exe.display()))?;
        Self::with_build(dir, Sha256::digest(&bytes).into())
    }

    /// Open the cache at `dir` with an explicit build key (tests use it to stand for two builds).
    ///
    /// # Errors
    /// The directory cannot be created.
    pub fn with_build(dir: &Path, build: [u8; 32]) -> Result<Self> {
        std::fs::create_dir_all(dir).with_context(|| format!("creating {}", dir.display()))?;
        Ok(Self {
            dir: dir.to_path_buf(),
            build,
            hits: AtomicUsize::new(0),
            misses: AtomicUsize::new(0),
            finding_hits: AtomicUsize::new(0),
            finding_misses: AtomicUsize::new(0),
        })
    }

    fn key(&self, path: &str, source: &str, is_test_file: bool) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(MAGIC);
        h.update(self.build);
        h.update((path.len() as u64).to_le_bytes());
        h.update(path.as_bytes());
        h.update([u8::from(is_test_file)]);
        h.update(source.as_bytes());
        h.finalize().into()
    }

    fn entry(&self, key: &[u8; 32]) -> PathBuf {
        let hex: String = key.iter().fold(String::with_capacity(64), |mut s, b| {
            let _ = write!(s, "{b:02x}");
            s
        });
        self.dir.join(&hex[..2]).join(hex)
    }

    /// [`ParsedFile::parse`] of `(path, source, is_test_file)`, read from the cache when an entry
    /// for exactly these inputs exists, else parsed and stored; with the entry's key.
    pub fn parse(&self, path: &str, source: String, is_test_file: bool) -> (ParsedFile, [u8; 32]) {
        let key = self.key(path, &source, is_test_file);
        let entry = self.entry(&key);
        if let Some(mut f) = Self::read(&entry, &key) {
            self.hits.fetch_add(1, Ordering::Relaxed);
            f.source = source;
            return (f, key);
        }
        self.misses.fetch_add(1, Ordering::Relaxed);
        let f = ParsedFile::parse(path, source, is_test_file);
        // A failed write only costs a later parse; the run's result does not depend on it.
        let _ = Self::write(&entry, &key, &f);
        (f, key)
    }

    fn read(entry: &Path, key: &[u8; 32]) -> Option<ParsedFile> {
        let bytes = std::fs::read(entry).ok()?;
        let body = bytes.strip_prefix(MAGIC)?.strip_prefix(key.as_slice())?;
        postcard::from_bytes(body).ok()
    }

    fn write(entry: &Path, key: &[u8; 32], f: &ParsedFile) -> Result<()> {
        Self::put(entry, &[MAGIC, key, &postcard::to_stdvec(f)?])
    }

    /// Write `parts` to `entry` atomically: a temporary file in the same directory, renamed.
    fn put(entry: &Path, parts: &[&[u8]]) -> Result<()> {
        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let dir = entry.parent().context("entry has a parent")?;
        std::fs::create_dir_all(dir)?;
        let tmp = dir.join(format!(
            ".tmp-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut out = std::fs::File::create(&tmp)?;
        for p in parts {
            out.write_all(p)?;
        }
        drop(out);
        std::fs::rename(&tmp, entry).inspect_err(|_| {
            let _ = std::fs::remove_file(&tmp);
        })?;
        Ok(())
    }

    /// The key of a file's file-scope findings: `parse_key` (its path, content and test-file
    /// flag as parsed, and this executable's hash), its final test-file flag (a file only a
    /// `#[cfg(test)] mod` includes becomes test code after parsing), its crate's name and
    /// directory, and `config` (the run's `test_files` and enabled instances).
    #[must_use]
    pub fn findings_key(
        &self,
        config: &[u8],
        parse_key: &[u8; 32],
        f: &ParsedFile,
        krate: Option<&CrateInfo>,
    ) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(FINDINGS_MAGIC);
        h.update(self.build);
        for part in [
            config,
            parse_key.as_slice(),
            krate.map_or(&b""[..], |c| c.name.as_bytes()),
            krate.map_or(&b""[..], |c| c.dir.as_bytes()),
        ] {
            h.update((part.len() as u64).to_le_bytes());
            h.update(part);
        }
        h.update([u8::from(f.is_test_file), u8::from(krate.is_some())]);
        h.finalize().into()
    }

    /// The file-scope findings stored under `key`, by instance id (empty when none are).
    #[must_use]
    pub fn read_findings(&self, key: &[u8; 32]) -> BTreeMap<String, Vec<Diagnostic>> {
        let got = std::fs::read(self.entry(key)).ok().and_then(|bytes| {
            let body = bytes
                .strip_prefix(FINDINGS_MAGIC)?
                .strip_prefix(key.as_slice())?;
            postcard::from_bytes(body).ok()
        });
        got.map_or_else(
            || {
                self.finding_misses.fetch_add(1, Ordering::Relaxed);
                BTreeMap::new()
            },
            |m| {
                self.finding_hits.fetch_add(1, Ordering::Relaxed);
                m
            },
        )
    }

    /// Store `findings` under `key`. A failed write only costs a later recomputation.
    pub fn write_findings(&self, key: &[u8; 32], findings: &BTreeMap<String, Vec<Diagnostic>>) {
        if let Ok(body) = postcard::to_stdvec(findings) {
            let _ = Self::put(&self.entry(key), &[FINDINGS_MAGIC, key, &body]);
        }
    }

    /// Files whose file-scope findings were read from the cache (some instances may still
    /// have run on them, if the entry lacked them).
    #[must_use]
    pub fn finding_hits(&self) -> usize {
        self.finding_hits.load(Ordering::Relaxed)
    }

    /// Files with no stored file-scope findings.
    #[must_use]
    pub fn finding_misses(&self) -> usize {
        self.finding_misses.load(Ordering::Relaxed)
    }

    /// Files read from the cache so far.
    #[must_use]
    pub fn hits(&self) -> usize {
        self.hits.load(Ordering::Relaxed)
    }

    /// Files parsed (and stored) so far.
    #[must_use]
    pub fn misses(&self) -> usize {
        self.misses.load(Ordering::Relaxed)
    }
}

/// The words a ghost statement's [`CfgGhostStmt::stmt`] can be.
const GHOST_STMTS: &[&str] = &["proof { }", "let ghost", "let tracked"];
/// The words a [`SurfaceItem::keyword`] can be.
const SURFACE_KEYWORDS: &[&str] = &[
    "mod", "fn", "struct", "enum", "union", "type", "trait", "const", "static", "use",
];

/// The one of `known` that `s` equals (the facts keep `&'static str` for a closed set of
/// words); any other string is an error, so the entry is a miss.
fn intern(s: &str, known: &[&'static str]) -> Result<&'static str, String> {
    known
        .iter()
        .copied()
        .find(|k| *k == s)
        .ok_or_else(|| format!("unknown word `{s}`"))
}

/// [`CfgGhostStmt`] as stored: the same fields in the same order, `stmt` owned.
#[derive(Deserialize)]
struct CfgGhostStmtRepr {
    stmt: String,
    attr: String,
    line: u32,
    col: u32,
}

impl<'de> Deserialize<'de> for CfgGhostStmt {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        CfgGhostStmtRepr::deserialize(d)?
            .try_into()
            .map_err(serde::de::Error::custom)
    }
}

impl TryFrom<CfgGhostStmtRepr> for CfgGhostStmt {
    type Error = String;
    fn try_from(r: CfgGhostStmtRepr) -> Result<Self, String> {
        Ok(Self {
            stmt: intern(&r.stmt, GHOST_STMTS)?,
            attr: r.attr,
            line: r.line,
            col: r.col,
        })
    }
}

/// [`SurfaceItem`] as stored: the same fields in the same order, `keyword` owned.
#[derive(Deserialize)]
struct SurfaceItemRepr {
    keyword: String,
    name: String,
    rename: Option<String>,
    public: bool,
    line: u32,
    col: u32,
}

impl<'de> Deserialize<'de> for SurfaceItem {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        SurfaceItemRepr::deserialize(d)?
            .try_into()
            .map_err(serde::de::Error::custom)
    }
}

impl TryFrom<SurfaceItemRepr> for SurfaceItem {
    type Error = String;
    fn try_from(r: SurfaceItemRepr) -> Result<Self, String> {
        Ok(Self {
            keyword: intern(&r.keyword, SURFACE_KEYWORDS)?,
            name: r.name,
            rename: r.rename,
            public: r.public,
            line: r.line,
            col: r.col,
        })
    }
}
