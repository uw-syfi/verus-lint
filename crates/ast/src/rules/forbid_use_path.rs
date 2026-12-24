//! `forbid_use_path`: configured module paths may not be used: neither imported (`use std::net::TcpListener;`,
//! `use std::{net, io};`) nor named inline (`std::net::TcpStream::connect(..)`).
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
use crate::parse::{ParsedFile, TokKind};
use crate::pattern::Pattern;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;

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
        let mut lines = std::collections::BTreeSet::new();
        for u in &f.use_paths {
            if let Some(b) = self.p.paths.iter().find(|b| under(&u.path, b)) {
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
        for (pat, b) in self.pats.iter().zip(&self.p.paths) {
            for i in pat.find_in(f, aliases) {
                let t = &f.tokens[i];
                // `a::std::net` names a local module `a::std`, not the crate.
                let qualified = i >= 3
                    && f.tokens[i - 1].is_punct(":")
                    && f.tokens[i - 2].is_punct(":")
                    && f.tokens[i - 3].kind == TokKind::Ident;
                if lines.contains(&t.line) || qualified {
                    continue;
                }
                out.push(
                    Diagnostic::at(&f.path, t.line, t.col, format!("`{b}` named here")).help(help),
                );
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
}
