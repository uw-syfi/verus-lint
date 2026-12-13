//! `declared_reads`: a crate declares every file outside its directory that it reads by a
//! literal path.
//!
//! Cargo records a dependency edge only for crates. A test that reads another crate's files at
//! run time through a path built from `CARGO_MANIFEST_DIR`, or that includes them at compile
//! time with `include_str!`, `include_bytes!` or `include!`, has no edge to them, so a tool that
//! picks the crates to rebuild from the dependency graph misses the reader when those files
//! change. This rule makes such reads visible: each one must be covered by an entry of the crate
//! manifest's `reads` list (`[package.metadata.coral] reads = ["../../data"]` by default),
//! relative to the crate directory, naming the directory read or a parent of it.
//!
//! What the rule sees, per statement (the tokens between `;`, `{` and `}`):
//!
//! * a use of `CARGO_MANIFEST_DIR` (`env!`, `option_env!`, `std::env::var` or `var_os`) together
//!   with the path-like string literals of the same statement: a literal containing `/`, the
//!   literal `".."`, or the argument of `.join(..)`/`.push(..)`. They are joined in order onto
//!   the crate directory (a leading `{..}` format placeholder is the base and dropped, any other
//!   placeholder is one unknown component), and `..` is resolved;
//! * the literal argument of `include_str!`, `include_bytes!` or `include!`, resolved relative to
//!   the source file.
//!
//! What it cannot see: a path assembled across statements (`let d = env!(..); d.join("..")`),
//! one held in a variable or constant, or one computed at run time. Those stay invisible.
//!
//! ```toml
//! [ast.rules.declared-reads]
//! kind = "declared_reads"
//! tests = true
//! # defaults:
//! table = "package.metadata.coral"
//! key = "reads"
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{CrateInfo, WorkspaceCtx};
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::BTreeMap;

/// Rule id.
pub const ID: &str = "declared_reads";
/// One-line summary.
pub const SUMMARY: &str = "every literal path a crate reads outside its directory (CARGO_MANIFEST_DIR, include_str!) is declared in its manifest's `reads`";

const VAR: &str = "CARGO_MANIFEST_DIR";
const INCLUDES: [&str; 3] = ["include_str", "include_bytes", "include"];

fn default_table() -> String {
    "package.metadata.coral".into()
}

fn default_key() -> String {
    "reads".into()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_table")]
    table: String,
    #[serde(default = "default_key")]
    key: String,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or an empty `table` or `key`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.table.split('.').any(str::is_empty) || p.key.is_empty() {
        bail!("rule `{ID}`: `table` and `key` must be non-empty");
    }
    Ok(Box::new(Rule { p }))
}

/// A `/`-separated path split into components, `.` and empty parts dropped and `..` resolved
/// (a `..` past the start stays as a leading `..`).
fn normalize<'a>(parts: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for p in parts {
        match p {
            "" | "." => {}
            ".." => {
                if out.last().is_some_and(|l| l != "..") {
                    out.pop();
                } else {
                    out.push("..".into());
                }
            }
            x => out.push(x.to_string()),
        }
    }
    out
}

fn components(dir: &str) -> Vec<&str> {
    dir.split('/').filter(|s| !s.is_empty()).collect()
}

/// Is `path` equal to `dir` or under it?
fn under(path: &[String], dir: &[String]) -> bool {
    path.len() >= dir.len() && path[..dir.len()] == *dir
}

/// `to` relative to `from` (both normalized workspace paths), `/`-separated.
fn relative(from: &[String], to: &[String]) -> String {
    let common = from.iter().zip(to).take_while(|(a, b)| a == b).count();
    let mut parts: Vec<&str> = vec![".."; from.len() - common];
    parts.extend(to[common..].iter().map(String::as_str));
    if parts.is_empty() {
        ".".into()
    } else {
        parts.join("/")
    }
}

/// The path components a string literal adds, or `None` when it does not look like a path. A
/// format placeholder (`{}`, `{name}`) at the start is the base directory and dropped; any other
/// component holding one is unknown and kept as written.
fn literal_parts(v: &str, joined: bool) -> Option<Vec<String>> {
    if v.is_empty()
        || v.chars()
            .any(|c| c.is_whitespace() || c == '"' || c == '\\')
    {
        return None;
    }
    if !(joined || v.contains('/') || v == "..") {
        return None;
    }
    let mut parts: Vec<&str> = v.split('/').collect();
    if parts
        .first()
        .is_some_and(|f| f.starts_with('{') && f.ends_with('}') && f.matches('{').count() == 1)
    {
        parts.remove(0);
    }
    let parts: Vec<String> = parts
        .into_iter()
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();
    (!parts.is_empty()).then_some(parts)
}

/// Is token `i` the `"CARGO_MANIFEST_DIR"` argument of `env!`, `option_env!`, `var` or `var_os`?
fn is_manifest_dir(t: &[Tok], i: usize) -> bool {
    if t[i].str_value() != Some(VAR) || i < 2 || !t[i - 1].is_punct("(") {
        return false;
    }
    let call = &t[i - 2];
    if call.is_ident("var") || call.is_ident("var_os") {
        return true;
    }
    call.is_punct("!") && i >= 3 && (t[i - 3].is_ident("env") || t[i - 3].is_ident("option_env"))
}

/// Is the literal at `i` the argument of `.join(` or `.push(`?
fn is_joined(t: &[Tok], i: usize) -> bool {
    i >= 3
        && t[i - 1].is_punct("(")
        && (t[i - 2].is_ident("join") || t[i - 2].is_ident("push"))
        && t[i - 3].is_punct(".")
}

fn is_boundary(t: &Tok) -> bool {
    t.is_punct(";") || t.is_punct("{") || t.is_punct("}")
}

/// One out-of-crate read: where it is written, how, and the workspace path it reaches.
struct Read {
    line: u32,
    col: u32,
    via: &'static str,
    target: Vec<String>,
}

/// The literal paths `f` reads, each normalized to a workspace path.
fn reads_of(f: &ParsedFile, crate_dir: &[String]) -> Vec<Read> {
    let t = &f.tokens;
    let mut out = Vec::new();
    // CARGO_MANIFEST_DIR, per statement.
    let mut start = 0;
    while start < t.len() {
        let end = (start..t.len())
            .find(|&k| is_boundary(&t[k]))
            .unwrap_or(t.len());
        let seg = start..end;
        if let Some(hit) = seg.clone().find(|&k| is_manifest_dir(t, k)) {
            let mut path: Vec<String> = crate_dir.to_vec();
            let mut any = false;
            for k in seg {
                if is_manifest_dir(t, k) {
                    continue;
                }
                if let Some(parts) = t[k]
                    .str_value()
                    .and_then(|v| literal_parts(v, is_joined(t, k)))
                {
                    any = true;
                    path.extend(parts);
                }
            }
            if any {
                out.push(Read {
                    line: t[hit].line,
                    col: t[hit].col,
                    via: "a path built from `CARGO_MANIFEST_DIR`",
                    target: normalize(path.iter().map(String::as_str)),
                });
            }
        }
        start = end + 1;
    }
    // include_str!("..") and friends, relative to the source file.
    let file_dir: Vec<&str> = f
        .path
        .rsplit_once('/')
        .map_or_else(Vec::new, |(d, _)| components(d));
    for i in 0..t.len().saturating_sub(3) {
        if t[i].kind == TokKind::Ident
            && INCLUDES.iter().any(|m| t[i].is_ident(m))
            && t[i + 1].is_punct("!")
            && t[i + 2].is_punct("(")
            && let Some(v) = t[i + 3].str_value()
        {
            let mut path = file_dir.clone();
            path.extend(v.split('/'));
            out.push(Read {
                line: t[i].line,
                col: t[i].col,
                via: if t[i].text == "include" {
                    "`include!`"
                } else if t[i].text == "include_str" {
                    "`include_str!`"
                } else {
                    "`include_bytes!`"
                },
                target: normalize(path),
            });
        }
    }
    out
}

/// The directory to declare for a target: the target itself when it is a directory on disk,
/// else its parent when it is a file on disk or its last component looks like a file name
/// (`x.json`).
fn declared_dir(ctx: &WorkspaceCtx<'_>, target: &[String]) -> Vec<String> {
    let root = &ctx.ws.root;
    let rel = target.join("/");
    if !root.as_os_str().is_empty() {
        let p = root.join(&rel);
        if p.is_dir() {
            return target.to_vec();
        }
        if p.is_file() {
            return target[..target.len().saturating_sub(1)].to_vec();
        }
    }
    if ctx.ws.virtual_files.contains_key(&rel)
        || target
            .last()
            .is_some_and(|l| l != ".." && l.trim_start_matches('.').contains('.'))
    {
        return target[..target.len().saturating_sub(1)].to_vec();
    }
    target.to_vec()
}

impl Rule {
    /// The crate's declared reads as normalized workspace paths, or an error message.
    fn declared(&self, c: &CrateInfo, ctx: &WorkspaceCtx<'_>) -> Result<Vec<Vec<String>>, String> {
        let manifest = manifest_path(c);
        let Some(text) = ctx.read(&manifest) else {
            return Ok(Vec::new());
        };
        let doc: toml::Table =
            toml::from_str(&text).map_err(|e| format!("{manifest} does not parse: {e}"))?;
        let mut v: Option<&toml::Value> = None;
        for (n, part) in self.p.table.split('.').enumerate() {
            let next = if n == 0 {
                doc.get(part)
            } else {
                v.and_then(|x| x.get(part))
            };
            let Some(next) = next else {
                return Ok(Vec::new());
            };
            v = Some(next);
        }
        let Some(list) = v.and_then(|x| x.get(&self.p.key)) else {
            return Ok(Vec::new());
        };
        let key = format!("[{}] {}", self.p.table, self.p.key);
        let arr = list
            .as_array()
            .ok_or_else(|| format!("`{key}` in {manifest} is not an array of strings"))?;
        arr.iter()
            .map(|e| {
                let s = e
                    .as_str()
                    .ok_or_else(|| format!("`{key}` in {manifest} has a non-string entry `{e}`"))?;
                let mut path = components(&c.dir);
                path.extend(s.split('/'));
                Ok(normalize(path))
            })
            .collect()
    }
}

fn manifest_path(c: &CrateInfo) -> String {
    if c.dir.is_empty() {
        "Cargo.toml".into()
    } else {
        format!("{}/Cargo.toml", c.dir)
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut declared: BTreeMap<&str, Result<Vec<Vec<String>>, String>> = BTreeMap::new();
        for f in ctx.files() {
            let Some(c) = ctx.crate_of(f) else { continue };
            let crate_dir = normalize(components(&c.dir));
            let reads: Vec<Read> = reads_of(f, &crate_dir)
                .into_iter()
                .filter(|r| !under(&r.target, &crate_dir))
                .collect();
            if reads.is_empty() {
                continue;
            }
            let decl = declared
                .entry(c.dir.as_str())
                .or_insert_with(|| self.declared(c, ctx));
            let decl = match decl {
                Ok(d) => d,
                Err(e) => {
                    out.push(Diagnostic::at(&manifest_path(c), 0, 0, e.clone()));
                    continue;
                }
            };
            for r in reads {
                if decl.iter().any(|d| under(&r.target, d)) {
                    continue;
                }
                let dir = declared_dir(ctx, &r.target);
                let rel_dir = relative(&crate_dir, &dir);
                out.push(
                    Diagnostic::at(
                        &f.path,
                        r.line,
                        r.col,
                        format!(
                            "crate `{}` reads `{}` outside its directory through {}; Cargo records no dependency on it",
                            c.name,
                            if r.target.is_empty() {
                                ".".to_string()
                            } else {
                                r.target.join("/")
                            },
                            r.via
                        ),
                    )
                    .help(format!(
                        "add \"{rel_dir}\" to `{}` under `[{}]` in {}, or read data inside the crate",
                        self.p.key,
                        self.p.table,
                        manifest_path(c)
                    )),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const INST: &str = "tests = true\n";
    const PROBES: &str = "tests/verify/probes";

    fn manifest(reads: &str) -> String {
        format!("[package]\nname = \"probes\"\n[package.metadata.coral]\nreads = [{reads}]\n")
    }

    fn run_with(inst: &str, files: &[(&str, &str)]) -> Vec<(u32, String, String)> {
        check_snippet("declared_reads", inst, files)
            .unwrap()
            .into_iter()
            .map(|d| (d.line, d.message, d.help.unwrap_or_default()))
            .collect()
    }

    fn run(m: &str, src: &str) -> Vec<(u32, String, String)> {
        run_with(
            INST,
            &[
                (&format!("{PROBES}/Cargo.toml"), m),
                (&format!("{PROBES}/tests/t.rs"), src),
            ],
        )
    }

    const READ_DIR: &str = "fn f() {\n    let dir = std::path::Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"../../../std/kernels/manifests\");\n}\n";

    #[test]
    fn undeclared_read_dir_is_refused() {
        let m = run(&manifest(""), READ_DIR);
        assert_eq!(m.len(), 1, "{m:?}");
        assert_eq!(m[0].0, 2);
        assert!(
            m[0].1.contains("crate `probes` reads `std/kernels/manifests` outside its directory through a path built from `CARGO_MANIFEST_DIR`"),
            "{m:?}"
        );
        assert!(
            m[0].2.contains(
                "add \"../../../std/kernels/manifests\" to `reads` under `[package.metadata.coral]` in tests/verify/probes/Cargo.toml"
            ),
            "{m:?}"
        );
    }

    #[test]
    fn declared_dir_or_parent_passes() {
        for d in [
            "\"../../../std/kernels/manifests\"",
            "\"../../../std/kernels/\"",
            "\"../../../std\"",
            "\"./../../../std/kernels/x/../manifests\"",
        ] {
            let m = run(&manifest(d), READ_DIR);
            assert!(m.is_empty(), "{d}: {m:?}");
        }
        // a sibling of the declared directory is not covered
        let m = run(&manifest("\"../../../std/kern\""), READ_DIR);
        assert_eq!(m.len(), 1, "{m:?}");
    }

    #[test]
    fn in_crate_reads_pass() {
        for src in [
            "fn f() { std::fs::read(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/tests/fixtures/x.safetensors\")).unwrap(); }",
            "fn f() { PathBuf::from(env!(\"CARGO_MANIFEST_DIR\")).join(\"tests/data\").join(name); }",
            "fn f() { Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"../probes/tests\"); }",
            "const A: &str = include_str!(\"../fixtures/a.json\");",
            "const A: &str = include_str!(\"data/a.txt\");",
            // a message is not a path
            "fn f() { std::fs::read(Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"x\")).expect(\"read ../../y\"); }",
        ] {
            let m = run(&manifest(""), src);
            assert!(m.is_empty(), "{src}: {m:?}");
        }
    }

    #[test]
    fn every_spelling_is_seen() {
        for src in [
            // format! with a leading placeholder and unknown components
            "fn f() { let p = format!(\"{}/../../../std/quant/data/{case}.{ext}\", env!(\"CARGO_MANIFEST_DIR\")); }",
            // chained joins
            "fn f() { Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"..\").join(\"..\").join(\"..\").join(\"std\"); }",
            "fn f() { let r = PathBuf::from(std::env::var(\"CARGO_MANIFEST_DIR\").unwrap()).join(\"../../../std\"); }",
            "fn f() { let r = option_env!(\"CARGO_MANIFEST_DIR\").map(|d| format!(\"{d}/../../../std\")); }",
            "const A: &str = include_str!(\"../../../../std/a.json\");",
            "const A: &[u8] = include_bytes!(\n    \"../../../../std/a.bin\"\n);",
            "include!(\"../../../../std/gen.rs\");",
        ] {
            let m = run(&manifest(""), src);
            assert_eq!(m.len(), 1, "{src}: {m:?}");
            assert!(m[0].1.contains("reads `std"), "{src}: {m:?}");
            let m = run(&manifest("\"../../../std\""), src);
            assert!(m.is_empty(), "{src}: {m:?}");
        }
        // the parent of a file is what to declare
        let m = run(
            &manifest(""),
            "const A: &str = include_str!(\"../../../../std/kernels/a.manifest\");",
        );
        assert!(m[0].2.contains("add \"../../../std/kernels\""), "{m:?}");
        assert!(m[0].1.contains("through `include_str!`"), "{m:?}");
        // the workspace root itself
        let m = run(
            &manifest(""),
            "fn f() { Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"../../..\"); }",
        );
        assert!(m[0].1.contains("reads `.` outside"), "{m:?}");
        assert!(m[0].2.contains("add \"../../..\""), "{m:?}");
    }

    #[test]
    fn what_it_cannot_see() {
        // across statements, or through a variable: documented blind spots
        for src in [
            "fn f() { let d = Path::new(env!(\"CARGO_MANIFEST_DIR\")); d.join(\"../../../std\"); }",
            "fn f() { Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(rel); }",
            // OUT_DIR is not the crate directory
            "include!(concat!(env!(\"OUT_DIR\"), \"/cases.rs\"));",
            // a comment
            "// Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"../../../std\")\nfn f() {}",
        ] {
            let m = run(&manifest(""), src);
            assert!(m.is_empty(), "{src}: {m:?}");
        }
    }

    #[test]
    fn configurable_table_and_key() {
        let inst = "tests = true\ntable = \"package.metadata.acme\"\nkey = \"data_dirs\"\n";
        let files = |m: &'static str| {
            vec![
                ("tests/verify/probes/Cargo.toml", m),
                ("tests/verify/probes/tests/t.rs", READ_DIR),
            ]
        };
        let m = run_with(
            inst,
            &files(
                "[package]\nname = \"probes\"\n[package.metadata.coral]\nreads = [\"../../../std\"]\n",
            ),
        );
        assert_eq!(m.len(), 1, "{m:?}");
        assert!(
            m[0].2
                .contains("to `data_dirs` under `[package.metadata.acme]`"),
            "{m:?}"
        );
        let m = run_with(
            inst,
            &files(
                "[package]\nname = \"probes\"\n[package.metadata.acme]\ndata_dirs = [\"../../../std\"]\n",
            ),
        );
        assert!(m.is_empty(), "{m:?}");
        // a malformed list is reported on the manifest
        let m = run_with(
            INST,
            &files(
                "[package]\nname = \"probes\"\n[package.metadata.coral]\nreads = \"../../../std\"\n",
            ),
        );
        assert!(m[0].1.contains("is not an array of strings"), "{m:?}");
        assert!(check_snippet("declared_reads", "key = \"\"", &[]).is_err());
        assert!(check_snippet("declared_reads", "table = \"a..b\"", &[]).is_err());
        assert!(check_snippet("declared_reads", "nope = 1", &[]).is_err());
    }

    #[test]
    fn test_code_needs_tests_true() {
        let files = [
            (
                "tests/verify/probes/Cargo.toml",
                "[package]\nname = \"probes\"\n",
            ),
            (
                "tests/verify/probes/src/lib.rs",
                "#[cfg(test)]\nmod t {\n    fn f() { let d = Path::new(env!(\"CARGO_MANIFEST_DIR\")).join(\"../../../std\"); }\n}\n",
            ),
        ];
        assert_eq!(run_with("tests = true\n", &files).len(), 1);
        let m = run_with("", &files);
        assert!(m.is_empty(), "{m:?}");
    }
}
