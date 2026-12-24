//! `allow_reason_items`: an allow comment's reason may not name an item that is gone.
//!
//! A baseline kept as allow comments beside the code often says what will retire an entry:
//! `// verus-lint: allow(proof-reachable): reached by hole_flow's discharge`. When the change that
//! closes or renames `hole_flow` deletes it, nothing will retire the entry and its reason hides
//! that. One finding per name in a reason that matches `names` and that no function of the
//! workspace defines, so a ratchet over the count keeps new ones out.
//!
//! * `rules`: the instance ids or rule kinds whose allow comments are read;
//! * `names`: globs over whole identifiers in the reason (`hole_*`).
//!
//! The reason is the text after `allow(..)` and the plain comment lines right below it, up to the
//! first line that is code, an attribute, a doc comment or another `verus-lint:` comment. Functions
//! count wherever they are defined, test code included. A reason in test code is not judged.
//!
//! ```toml
//! [ast.rules.allow-reasons]
//! kind = "allow_reason_items"
//! rules = ["proof-reachable"]
//! names = ["hole_*", "open_*"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::ParsedFile;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result, bail};
use globset::{Glob, GlobSet, GlobSetBuilder};
use serde::Deserialize;
use std::collections::{BTreeSet, HashSet};

/// Rule id.
pub const ID: &str = "allow_reason_items";
/// One-line summary.
pub const SUMMARY: &str =
    "an allow comment's reason names no function that is gone (chosen rules and name globs)";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("rules", NameKind::Instance),
    NameParam::new("names", NameKind::Fn),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    rules: Vec<String>,
    names: Vec<String>,
    help: Option<String>,
}

struct Rule {
    rules: Vec<String>,
    names: GlobSet,
    help: String,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty `rules` or `names`, or a bad glob.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.rules.is_empty() || p.names.is_empty() {
        bail!("rule `{ID}`: `rules` and `names` must each name something");
    }
    let mut b = GlobSetBuilder::new();
    for n in &p.names {
        b.add(Glob::new(n).with_context(|| format!("rule `{ID}`: bad glob `{n}`"))?);
    }
    Ok(Box::new(Rule {
        rules: p.rules,
        names: b.build()?,
        help: p.help.unwrap_or_else(|| {
            "delete the item the comment keeps, use it, or name what will use it now".to_string()
        }),
    }))
}

/// The reason in comment line `text` when it is an allow comment for one of `rules`.
fn reason_in<'a>(text: &'a str, rules: &[String]) -> Option<&'a str> {
    let at = text.find("verus-lint:")?;
    if !text[..at].contains("//") {
        return None;
    }
    let rest = text[at + "verus-lint:".len()..]
        .trim_start()
        .strip_prefix("allow(")?;
    let (names, reason) = rest.split_once(')')?;
    names
        .split(',')
        .any(|n| rules.iter().any(|r| r == n.trim()))
        .then_some(reason)
}

/// Whether `text` is a plain comment line that goes on with the reason above it.
fn goes_on(text: &str) -> bool {
    let t = text.trim_start();
    t.starts_with("//")
        && !t.starts_with("///")
        && !t.starts_with("//!")
        && !t.contains("verus-lint:")
}

impl Rule {
    /// The identifiers of `text` that match `names`.
    fn named<'a>(&self, text: &'a str) -> impl Iterator<Item = &'a str> {
        text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .filter(|w| !w.is_empty() && self.names.is_match(w))
    }

    fn check(&self, f: &ParsedFile, defined: &HashSet<&str>, out: &mut Vec<Diagnostic>) {
        if !f.source.contains("verus-lint:") {
            return;
        }
        // The lines once: `line_text` scans the file for each.
        let lines: Vec<&str> = f.source.lines().collect();
        for ((i, text), line) in lines.iter().enumerate().zip(1u32..) {
            let Some(reason) = reason_in(text, &self.rules) else {
                continue;
            };
            if f.is_test_line(line) {
                continue;
            }
            let mut names: BTreeSet<&str> = self.named(reason).collect();
            for more in lines[i + 1..].iter().take_while(|t| goes_on(t)) {
                names.extend(self.named(more));
            }
            for n in names.into_iter().filter(|n| !defined.contains(n)) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        line,
                        0,
                        format!("allow reason names `{n}`, which no function defines"),
                    )
                    .help(self.help.clone()),
                );
            }
        }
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
        let defined: HashSet<&str> = ctx
            .ws
            .files
            .iter()
            .flat_map(|f| f.fns.iter().map(|x| x.name.as_str()))
            .collect();
        for f in ctx.files() {
            self.check(f, &defined, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "rules = [\"reach\"]\nnames = [\"hole_*\", \"open_*\"]";

    fn found(files: &[(&str, &str)]) -> Vec<(String, u32, String)> {
        let d = check_snippet("allow_reason_items", CFG, files).unwrap();
        d.iter()
            .map(|d| {
                (
                    d.file.clone().unwrap_or_default(),
                    d.line,
                    d.message.clone(),
                )
            })
            .collect()
    }

    #[test]
    fn a_reason_naming_a_deleted_function_is_found() {
        let uses = "// verus-lint: allow(reach): used by hole_flow's discharge (open_val next)\nfn a() {}\n\
                    // verus-lint: allow(other, reach): its caller\n// is hole_gone\nfn b() {}\n";
        let got = found(&[
            ("a/src/gap.rs", "proof fn hole_flow() {}\n"),
            ("a/src/uses.rs", uses),
        ]);
        let msg = |n: &str| format!("allow reason names `{n}`, which no function defines");
        assert_eq!(
            got,
            [
                ("a/src/uses.rs".to_string(), 1, msg("open_val")),
                ("a/src/uses.rs".to_string(), 3, msg("hole_gone")),
            ]
        );
    }

    #[test]
    fn live_names_docs_code_and_other_rules_pass() {
        let src = "proof fn hole_flow() {}\n\
                   // verus-lint: allow(reach): used by hole_flow and not_a_hole_x\n/// hole_doc\n#[inline]\nfn a() {}\n\
                   // verus-lint: allow(other): hole_other\nfn b() {}\n\
                   // hole_comment\nfn c() { let s = \"verus-lint: allow(reach): hole_text\"; }\n\
                   // verus-lint: allow(reach): fine\n// verus-lint: allow(other): hole_next\nfn d() {}\n\
                   #[cfg(test)]\nmod t {\n    // verus-lint: allow(reach): hole_test\n    fn e() {}\n}\n";
        let got = found(&[("a/src/lib.rs", src)]);
        assert!(got.is_empty(), "{got:#?}");
    }

    #[test]
    fn an_empty_list_is_refused() {
        for cfg in ["rules = []\nnames = [\"a\"]", "rules = [\"a\"]\nnames = []"] {
            assert!(check_snippet("allow_reason_items", cfg, &[("a.rs", "")]).is_err());
        }
    }
}
