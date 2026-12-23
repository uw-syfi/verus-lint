//! `plain_beside_trusted`: plain Rust in a crate with trusted calls is counted.
//!
//! An `external_body` function is trusted: Verus takes its specification on faith. The plain Rust beside it, the
//! code it calls or the code that builds what it returns, is as trusted and nothing verifies it either. In a crate
//! where some function carries one of `trusted_attrs` (default `verifier::external_body`, also applied through a
//! `cfg_attr`), each judged file that holds plain code must be counted: match one of `counted` (globs) and not be one
//! of `uncounted` (exact paths). Plain code is a function with a body outside `verus!`, or one Verus skips inside it
//! (marked with one of `skipped_attrs`, default `verifier::external`). Test code is not judged (a test file, and
//! functions inside `#[cfg(test)]` items). One finding per file, at its first plain function.
//!
//! Give `counted` and `uncounted` the trusted-code inventory's own lists (rule `tcb_boundary` with a `loc` or
//! `ledger`), so the inventory counts every file this rule asks for.
//!
//! ```toml
//! [ast.rules.plain-counted]
//! kind = "plain_beside_trusted"
//! include = ["**/src/**"]
//! counted = ["tcb/**", "backends/x/src/**"]
//! uncounted = ["backends/x/src/verified.rs"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Result, anyhow};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "plain_beside_trusted";
/// One-line summary.
pub const SUMMARY: &str =
    "plain Rust in a crate with external_body functions is counted as trusted code";

fn default_trusted() -> Vec<String> {
    vec!["verifier::external_body".into()]
}

fn default_skipped() -> Vec<String> {
    vec!["verifier::external".into()]
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    counted: Vec<String>,
    #[serde(default)]
    uncounted: Vec<String>,
    #[serde(default = "default_trusted")]
    trusted_attrs: Vec<String>,
    #[serde(default = "default_skipped")]
    skipped_attrs: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    counted: GlobSet,
    uncounted: BTreeSet<String>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or a bad glob in `counted`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let counted = globset(&p.counted).map_err(|e| anyhow!("rule `{ID}`: counted: {e}"))?;
    let uncounted = p.uncounted.iter().cloned().collect();
    Ok(Box::new(Rule {
        p,
        counted,
        uncounted,
    }))
}

/// An attribute's name in one spelling: `verifier(external_body)` as `verifier::external_body`.
fn norm(a: &str) -> String {
    let a: String = a.chars().filter(|c| !c.is_whitespace()).collect();
    match a.split_once('(') {
        Some((head, rest)) if rest.ends_with(')') => format!("{head}::{}", &rest[..rest.len() - 1]),
        _ => a,
    }
}

fn marked(f: &crate::parse::FnInfo, names: &[String]) -> bool {
    f.attrs
        .iter()
        .chain(&f.cfg_attrs)
        .any(|a| names.contains(&norm(a)))
}

fn in_test(f: &ParsedFile, line: u32) -> bool {
    f.is_test_file || f.test_spans.iter().any(|&(a, b)| a <= line && line <= b)
}

impl Rule {
    /// The first plain function of `f` outside test code: (line, name).
    fn first_plain<'a>(&self, f: &'a ParsedFile) -> Option<(u32, &'a str)> {
        f.fns
            .iter()
            .filter(|g| g.has_body && !in_test(f, g.line))
            .filter(|g| !g.in_verus || marked(g, &self.p.skipped_attrs))
            .map(|g| (g.line, g.name.as_str()))
            .min()
    }

    fn counted(&self, path: &str) -> bool {
        !self.uncounted.contains(path) && self.counted.is_match(path)
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_file(&self, _: &ParsedFile, _: &WorkspaceCtx<'_>, _: &mut Vec<Diagnostic>) {}

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut by_crate: BTreeMap<usize, Vec<&ParsedFile>> = BTreeMap::new();
        for f in ctx.files() {
            if let Some(c) = f.crate_index {
                by_crate.entry(c).or_default().push(f);
            }
        }
        for files in by_crate.values() {
            let trusted = files
                .iter()
                .any(|f| f.fns.iter().any(|g| marked(g, &self.p.trusted_attrs)));
            if !trusted {
                continue;
            }
            for f in files {
                if self.counted(&f.path) {
                    continue;
                }
                if let Some((line, name)) = self.first_plain(f) {
                    let mut d = Diagnostic::at(
                        &f.path,
                        line,
                        1,
                        format!(
                            "plain Rust (`{name}`, outside `verus!` or skipped by Verus) in a crate with \
                             external_body functions, and the trusted-code inventory does not count this file"
                        ),
                    );
                    d = d.help(self.p.help.clone().unwrap_or_else(|| {
                        "count the file in the inventory (and this rule's `counted`), or move the code into \
                         verified code"
                            .into()
                    }));
                    out.push(d);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "counted = [\"b/src/counted.rs\"]\nuncounted = [\"b/src/verified.rs\"]\n";
    const MANIFEST: (&str, &str) = ("b/Cargo.toml", "[package]\nname = \"b\"\n");

    fn run(files: &[(&str, &str)]) -> Vec<String> {
        check_snippet("plain_beside_trusted", CFG, files)
            .unwrap()
            .into_iter()
            .map(|d| format!("{}:{}: {}", d.file.unwrap_or_default(), d.line, d.message))
            .collect()
    }

    #[test]
    fn plain_code_beside_external_body_must_be_counted() {
        let verified = "verus! {\n#[verifier::external_body]\nfn raw() {}\nfn ok() {}\n}\n";
        let files = [
            MANIFEST,
            ("b/src/verified.rs", verified),
            ("b/src/counted.rs", "pub fn plain() {}\n"),
            (
                "b/src/lib.rs",
                "mod verified;\nmod counted;\n#[cfg(test)]\nmod tests {\n    fn t() {}\n}\n",
            ),
            ("c/Cargo.toml", "[package]\nname = \"c\"\n"),
            ("c/src/lib.rs", "pub fn f() {}\n"), // no external_body in its crate
        ];
        assert_eq!(run(&files), Vec::<String>::new());
        let mut more = files.to_vec();
        more.push(("b/src/extra.rs", "use x::y;\n\npub fn sneak() {}\n"));
        more.push((
            "b/src/skip.rs",
            "verus! {\n#[verifier(external)]\nfn hidden() {}\n}\n",
        ));
        let d = run(&more);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d[0].starts_with("b/src/extra.rs:3: plain Rust (`sneak`"),
            "{d:#?}"
        );
        assert!(
            d[1].starts_with("b/src/skip.rs:3: plain Rust (`hidden`"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_cfg_attr_external_body_makes_the_crate_trusted() {
        let files = [
            MANIFEST,
            (
                "b/src/verified.rs",
                "verus! {\n#[cfg_attr(verus_keep_ghost, verifier::external_body)]\nfn raw() {}\n}\n",
            ),
            ("b/src/lib.rs", "pub fn plain() {}\n"),
        ];
        let d = run(&files);
        assert!(
            d.len() == 1 && d[0].starts_with("b/src/lib.rs:1:"),
            "{d:#?}"
        );
    }
}
