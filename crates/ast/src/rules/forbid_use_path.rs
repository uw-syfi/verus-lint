//! `forbid_use_path`: configured module paths may not be used: neither imported (`use std::net::TcpListener;`,
//! `use std::{net, io};`) nor named inline (`std::net::TcpStream::connect(..)`).
//!
//! A path is followed through the file's own imports: after `use std::net as n;` and after `use hyper::body;` the paths
//! `n::TcpStream` and `body::Frame` are `std::net::TcpStream` and `hyper::body::Frame`, inline and in a further `use`. A
//! leading `::` names the crate. `a::std::net` names a module of `a`, not the crate; `self::`, `super::` and
//! `crate::std::net` do so only where the crate declares a `mod std`, and name what was brought in there otherwise.
//!
//! * `paths`: module or item paths (`std::net`); a path also forbids everything under it.
//! * `help`: what to use instead.
//!
//! ```toml
//! [ast.rules.no-raw-sockets]
//! kind = "forbid_use_path"
//! include = ["engines/**"]
//! paths = ["std::net"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::pattern::Pattern;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "forbid_use_path";
/// One-line summary.
pub const SUMMARY: &str = "configured module paths may not be imported or named";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("paths", NameKind::Words)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    paths: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    pats: Vec<Pattern>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or no path.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.paths.is_empty() {
        bail!("rule `{ID}`: `paths` is empty");
    }
    let pats = p
        .paths
        .iter()
        .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty path")))
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, pats }))
}

fn under(path: &str, banned: &str) -> bool {
    path == banned || path.starts_with(&format!("{banned}::"))
}

/// How many imports a path is followed through.
const HOPS: usize = 8;

/// The words before a `::` that are no segment of the path behind it (`use ::std::net`, `return ::std::net::X`).
const NO_SEGMENT: &[&str] = &[
    "as", "await", "break", "const", "dyn", "else", "extern", "for", "if", "impl", "in", "let",
    "loop", "match", "move", "mut", "pub", "ref", "return", "static", "type", "unsafe", "use",
    "where", "while", "yield",
];

fn is_local_prefix(s: &str) -> bool {
    matches!(s, "self" | "super" | "crate")
}

/// What stands before the identifier at `i`.
#[derive(PartialEq)]
enum Before {
    /// No `::`: the path starts here.
    Nothing,
    /// A leading `::`: the path starts here and names a crate.
    Root,
    /// `self::`, `super::` or `crate::`.
    Local,
    /// Another segment.
    Segment,
}

fn before(toks: &[Tok], i: usize) -> Before {
    if i < 2 || !toks[i - 1].is_punct(":") || !toks[i - 2].is_punct(":") {
        return Before::Nothing;
    }
    match i.checked_sub(3).map(|k| &toks[k]) {
        Some(t) if t.kind == TokKind::Ident && is_local_prefix(&t.text) => Before::Local,
        Some(t) if t.kind == TokKind::Ident && !NO_SEGMENT.contains(&t.text.as_str()) => {
            Before::Segment
        }
        _ => Before::Root,
    }
}

/// The segments of the path that starts at `i`, up to generic arguments or its end.
fn segments(toks: &[Tok], mut i: usize) -> Vec<&str> {
    let mut out = vec![toks[i].text.as_str()];
    while toks.len() > i + 3
        && toks[i + 1].is_punct(":")
        && toks[i + 2].is_punct(":")
        && toks[i + 3].kind == TokKind::Ident
    {
        i += 3;
        out.push(&toks[i].text);
    }
    out
}

/// The names that the file's imports bind to other paths. An import that is itself refused binds none here: it has its finding, and each
/// use of its name would only repeat it.
struct Imports(BTreeMap<String, BTreeSet<String>>);

impl Imports {
    fn of(f: &ParsedFile, banned: &[String]) -> Self {
        let mut map = BTreeMap::<String, BTreeSet<String>>::new();
        let mut bind = |name: &str, path: &str| {
            let path = path.strip_suffix("::self").unwrap_or(path);
            if name != "_" && name != path && !banned.iter().any(|b| under(path, b)) {
                map.entry(name.into()).or_default().insert(path.into());
            }
        };
        for r in &f.use_renames {
            let path = [r.path.as_slice(), std::slice::from_ref(&r.name)].concat();
            bind(&r.rename, &path.join("::"));
        }
        let renamed: BTreeSet<_> = f.use_renames.iter().map(|r| (r.line, &r.name)).collect();
        for u in &f.use_paths {
            let path = u.path.strip_suffix("::self").unwrap_or(&u.path);
            let last = path.rsplit("::").next().unwrap_or(path).to_string();
            let written = u.path.rsplit("::").next().unwrap_or(path).to_string();
            if last != "*" && !renamed.contains(&(u.line, &written)) {
                bind(&last, path);
            }
        }
        Self(map)
    }

    /// The paths that `path` stands for, itself left out.
    fn follow(&self, path: &str) -> BTreeSet<String> {
        let mut all = BTreeSet::new();
        let mut last = vec![path.to_string()];
        for _ in 0..HOPS {
            let mut next = Vec::new();
            for p in &last {
                let p = bare(p);
                let (first, rest) = p.split_once("::").map_or((p, None), |(a, b)| (a, Some(b)));
                for to in self.0.get(first).into_iter().flatten() {
                    let full = rest.map_or_else(|| to.clone(), |r| format!("{to}::{r}"));
                    if all.insert(full.clone()) {
                        next.push(full);
                    }
                }
            }
            last = next;
        }
        all
    }
}

/// `path` without its leading `self::`, `super::` and `crate::`.
fn bare(mut path: &str) -> &str {
    while let Some((first, rest)) = path.split_once("::") {
        if !is_local_prefix(first) {
            break;
        }
        path = rest;
    }
    path
}

/// Whether the crate of `f` declares a module `name`.
fn declares(f: &ParsedFile, ctx: &WorkspaceCtx<'_>, name: &str) -> bool {
    let has = |f: &ParsedFile| f.mods.iter().any(|m| m.name == name);
    has(f)
        || f.crate_index.is_some()
            && (ctx.ws.files.iter()).any(|g| g.crate_index == f.crate_index && has(g))
}

impl Rule {
    /// The path of `paths` that `path`, written in `f`, falls under.
    fn banned(
        &self,
        f: &ParsedFile,
        ctx: &WorkspaceCtx<'_>,
        imports: &Imports,
        path: &str,
    ) -> Option<&String> {
        let hit = |p: &str| {
            let b = self.p.paths.iter().find(|b| under(bare(p), b))?;
            let first = b.split("::").next().unwrap_or(b);
            (bare(p) == p || !declares(f, ctx, first)).then_some(b)
        };
        hit(path).or_else(|| imports.follow(path).iter().find_map(|p| hit(p)))
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let aliases = ctx.ws.aliases(f);
        let help = self
            .p
            .help
            .as_deref()
            .unwrap_or("go through the layer that owns this capability");
        let imports = Imports::of(f, &self.p.paths);
        let mut lines = BTreeSet::new();
        for u in &f.use_paths {
            if let Some(b) = self.banned(f, ctx, &imports, &u.path) {
                lines.insert(u.line);
                out.push(
                    Diagnostic::at(
                        &f.path,
                        u.line,
                        u.col,
                        format!("`use {}` imports from `{b}`", u.path),
                    )
                    .help(help),
                );
            }
        }
        let mut named = |t: &Tok, b: &str| {
            if !lines.contains(&t.line) {
                out.push(
                    Diagnostic::at(&f.path, t.line, t.col, format!("`{b}` named here")).help(help),
                );
            }
        };
        let mut found = BTreeSet::new();
        for (pat, b) in self.pats.iter().zip(&self.p.paths) {
            for i in pat.find_in(f, aliases) {
                let other = match before(&f.tokens, i) {
                    Before::Nothing | Before::Root => false,
                    Before::Local => declares(f, ctx, b.split("::").next().unwrap_or(b)),
                    Before::Segment => true,
                };
                if !other {
                    found.insert(i);
                    named(&f.tokens[i], b);
                }
            }
        }
        // What the patterns do not see: a name that a plain `use` brought in.
        for (i, t) in f.tokens.iter().enumerate() {
            let starts = t.kind == TokKind::Ident && before(&f.tokens, i) == Before::Nothing;
            if !starts || (!is_local_prefix(&t.text) && !imports.0.contains_key(t.text.as_str())) {
                continue;
            }
            let path = segments(&f.tokens, i);
            let skip = path.iter().take_while(|s| is_local_prefix(s)).count();
            if path.len() < skip + 2 || found.contains(&i) || found.contains(&(i + 3 * skip)) {
                continue;
            }
            if let Some(b) = self.banned(f, ctx, &imports, &path.join("::")) {
                named(t, b);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn imports_and_inline_paths() {
        let src = "use std::net::TcpListener;\nuse std::{io, net::{TcpStream, UdpSocket}};\nuse std::netx::A;\n\
                   fn f() { let s = ::std::net::TcpStream::connect(\"x\"); }\nfn g() { let a = my::std::net::X; }\n";
        let d = check_snippet(
            "forbid_use_path",
            "paths = [\"std::net\"]",
            &[("engines/a/src/main.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 2, 4], "{d:#?}");
    }
    /// The lines with a finding in one file, for `paths` of `hyper`.
    fn hyper(files: &[(&str, &str)]) -> Vec<u32> {
        let paths = r#"paths = ["hyper::Response", "hyper::body::Frame", "hyper::http", "hyper::*", "hyper as", "hyper::body::*", "hyper::body as"]"#;
        let d = check_snippet("forbid_use_path", paths, files).unwrap();
        d.iter().map(|d| d.line).collect()
    }

    #[test]
    fn a_leading_colon_pair_names_the_crate_behind_any_word() {
        for src in [
            "use ::hyper::Response;\n",
            "use ::hyper as planted;\n",
            "use ::hyper::*;\n",
            "fn f() -> u8 { return ::hyper::Response::new(0); }\n",
            "fn f() { let x = if a { 1 } else { ::hyper::Response::new(0) }; }\n",
            "fn f(x: &dyn ::hyper::http::T) {}\n",
            "impl ::hyper::http::T for X {}\n",
            "fn f() { match ::hyper::Response::new(0) { _ => {} } }\n",
        ] {
            assert_eq!(hyper(&[("a/src/lib.rs", src)]), [1], "{src}");
        }
    }

    #[test]
    fn a_local_prefix_names_what_was_brought_in_there() {
        for src in [
            "fn f() { self::hyper::Response::new(0); }\n",
            "fn f() { crate::hyper::Response::new(0); }\n",
            "fn f() { super::super::hyper::http::x(); }\n",
            "use self::hyper::Response;\n",
            "use crate::hyper::{Request, Response as R};\n",
        ] {
            assert_eq!(hyper(&[("a/src/lib.rs", src)]), [1], "{src}");
            // A module of that name is another thing.
            let own = format!("{src}mod hyper {{}}\n");
            assert_eq!(hyper(&[("a/src/lib.rs", &own)]), [0; 0], "{own}");
        }
    }

    #[test]
    fn an_import_is_followed() {
        for src in [
            "use hyper::body;\nuse body::*;\n",
            "use hyper::body;\nuse body::Frame;\n",
            "use hyper::body;\nuse self::body::{Bytes, Frame as F};\n",
            "use hyper::body;\nfn f() { body::Frame::data(0); }\n",
            "use hyper::body;\nfn f() { self::body::Frame::data(0); }\n",
            "use hyper::{Request, body::{self, Bytes}};\nfn f() -> body::Frame<u8> { g() }\n",
            "use a::hyper2;\nuse hyper::Response;\n",
        ] {
            assert_eq!(hyper(&[("a/src/lib.rs", src)]), [2], "{src}");
        }
        // Two hops, and a refused import has one finding, not one for each use.
        let two = "use ::hyper;\nuse hyper::body;\nuse body as b;\nfn f() { b::Frame::data(0); }\n";
        assert_eq!(hyper(&[("a/src/lib.rs", two)]), [4]);
        let once = "use hyper::Response;\nfn f() { Response::new(0); Response::builder(); }\n";
        assert_eq!(hyper(&[("a/src/lib.rs", once)]), [1]);
    }

    #[test]
    fn honest_names_pass() {
        let src = "use hyper::body::{Body, Bytes, Incoming};\nuse hyper::{Request, StatusCode};\nuse ::hyper::Method;\n\
                   use crate::body;\nuse super::http;\nuse hyper::server::conn::http1;\n\
                   fn f(r: hyper::Request<Incoming>, response: u8) -> Bytes {\n    let body = r.into_body();\n\
                   \x20   body.frame();\n    body::Frame::x();\n    http::Response::y();\n    my::hyper::Response::z();\n\
                   \x20   return ::hyper::StatusCode::OK;\n}\n";
        assert_eq!(hyper(&[("a/src/lib.rs", src)]), [0; 0]);
    }
}
