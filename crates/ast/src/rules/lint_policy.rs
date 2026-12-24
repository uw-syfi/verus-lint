//! `lint_policy`: compiler lint levels a layer may not relax.
//!
//! `root_lints` names lints each included crate's root (`src/lib.rs`) must set to `deny` (or
//! `forbid`) with an inner attribute; `locked_lints` names lints no other attribute in the
//! included files may set to any level (`allow`, `warn`, `expect`, `deny`, `forbid`, or through
//! `cfg_attr`), except a `cfg_attr(.., allow(..))` on a module listed in `exempt_modules`.
//!
//! ```toml
//! [ast.rules.spec-docs]
//! kind = "lint_policy"
//! include = ["spec/**"]
//! root_lints = ["missing_docs"]
//! locked_lints = ["missing_docs"]
//! exempt_modules = ["enums"]   # e.g. generated accessors only one build configuration has
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::ParsedFile;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "lint_policy";
/// One-line summary.
pub const SUMMARY: &str = "crate roots deny the listed lints; nothing else relaxes them";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("exempt_modules", NameKind::Module)];

const LEVELS: [&str; 5] = ["allow", "warn", "expect", "deny", "forbid"];

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    root_lints: Vec<String>,
    #[serde(default)]
    locked_lints: Vec<String>,
    #[serde(default)]
    exempt_modules: Vec<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

fn is_root(f: &ParsedFile, ctx: &WorkspaceCtx<'_>) -> bool {
    ctx.crate_of(f).is_some_and(|c| {
        let root = if c.dir.is_empty() {
            "src/lib.rs".to_string()
        } else {
            format!("{}/src/lib.rs", c.dir)
        };
        f.path == root
    })
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        if self.0.root_lints.is_empty() {
            Scope::File
        } else {
            Scope::Crate
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let root = is_root(f, ctx);
        let exempt_lines: Vec<u32> = f
            .mods
            .iter()
            .filter(|m| self.0.exempt_modules.contains(&m.name))
            .flat_map(|m| m.attr_lines.iter().copied())
            .collect();
        for a in &f.attrs {
            let level = LEVELS.contains(&a.path.as_str());
            if !(level || a.path == "cfg_attr") {
                continue;
            }
            for lint in self
                .0
                .locked_lints
                .iter()
                .filter(|l| a.arg_idents.contains(l))
            {
                if root && a.inner && (a.path == "deny" || a.path == "forbid") {
                    continue; // the crate root's own deny
                }
                if a.path == "cfg_attr"
                    && exempt_lines.contains(&a.line)
                    && a.arg_idents.iter().any(|i| i == "allow")
                {
                    continue;
                }
                out.push(
                    Diagnostic::at(&f.path, a.line, a.col, format!("a lint level for `{lint}` (`#[{}({})]`)", a.path, a.args))
                        .help(format!("`{lint}` is set once, at the crate root; fix the code instead of relaxing it here")),
                );
            }
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if self.0.root_lints.is_empty() {
            return;
        }
        for c in ctx.crates() {
            let Some(root) = ctx.crate_files(c).find(|f| is_root(f, ctx)) else {
                continue;
            };
            for lint in &self.0.root_lints {
                let ok = root.attrs.iter().any(|a| {
                    a.inner
                        && (a.path == "deny" || a.path == "forbid")
                        && a.arg_idents.contains(lint)
                });
                if !ok {
                    out.push(
                        Diagnostic::at(
                            &root.path,
                            1,
                            1,
                            format!("crate root lacks `#![deny({lint})]`"),
                        )
                        .help(format!("add `#![deny({lint})]` to {}", root.path)),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "root_lints = [\"missing_docs\"]\nlocked_lints = [\"missing_docs\"]\nexempt_modules = [\"enums\"]";

    #[test]
    fn root_must_deny() {
        let d = check_snippet(
            "lint_policy",
            CFG,
            &[("spec/a/src/lib.rs", "//! A.\npub fn f() {}\n")],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        let d = check_snippet(
            "lint_policy",
            CFG,
            &[("spec/a/src/lib.rs", "//! A.\n#![deny(missing_docs)]\n")],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn no_other_level_but_the_exempt_module() {
        let src = "#![deny(missing_docs)]\n#[allow(missing_docs)]\npub struct S;\n\
                   #[cfg_attr(verus_keep_ghost, allow(missing_docs, reason = \"accessors\"))]\nmod enums {}\n\
                   #[cfg_attr(verus_keep_ghost, allow(missing_docs))]\nmod other {}\n";
        let d = check_snippet(
            "lint_policy",
            CFG,
            &[
                ("spec/a/src/lib.rs", src),
                ("spec/a/src/x.rs", "#![allow(missing_docs)]\n"),
            ],
        )
        .unwrap();
        let lines: Vec<_> = d
            .iter()
            .map(|d| (d.file.clone().unwrap_or_default(), d.line))
            .collect();
        assert_eq!(
            lines,
            [
                ("spec/a/src/lib.rs".to_string(), 2),
                ("spec/a/src/lib.rs".to_string(), 6),
                ("spec/a/src/x.rs".to_string(), 1)
            ],
            "{d:#?}"
        );
    }
}
