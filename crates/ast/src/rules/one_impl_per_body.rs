//! `one_impl_per_body`: no two types give a trait's function the same body.
//!
//! Each `impl` of `trait_name` in the judged files gives its function `function` a body. Two impls with the same body say the
//! same thing under two names: each is a finding that names the others. Where a trait's function is what the type means (an
//! operator's exact value), this refuses a copy of the type that differs in something else, such as a tolerance.
//!
//! The bodies are compared as code tokens: comments and layout do not count, and a parameter counts by its place, so another
//! name for it is no difference. The rule reads text and follows no call: the same meaning written in other words passes, and so
//! does a helper copied under another name. It keeps an honest copy out, and does not prove two functions different.
//!
//! * `trait_name`, `function`: the trait, by the last word of its path, and the function of it.
//! * `ignore`: bodies that say nothing and may repeat (`["None"]`), written as code.
//! * `help`: replaces the default advice.
//!
//! An impl in test code is not judged. When no judged impl gives the function a body, that is a finding: the names are stale.
//!
//! ```toml
//! [ast.rules.one-exact-one-op]
//! kind = "one_impl_per_body"
//! include = ["std/ops/**"]
//! trait_name = "OpSpec"
//! function = "exact"
//! ignore = ["None"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, ParsedFile, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::BTreeMap;

/// Rule id.
pub const ID: &str = "one_impl_per_body";
/// One-line summary.
pub const SUMMARY: &str = "no two impls of a trait give a chosen function the same body";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("trait_name", NameKind::Type),
    NameParam::new("function", NameKind::Fn),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    trait_name: String,
    function: String,
    #[serde(default)]
    ignore: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    /// `p.ignore` without white space.
    ignore: Vec<String>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or an empty name.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.trait_name.is_empty() || p.function.is_empty() {
        bail!("rule `{ID}`: `trait_name` and `function` name the function to compare");
    }
    let ignore = p
        .ignore
        .iter()
        .map(|b| b.split_whitespace().collect())
        .collect();
    Ok(Box::new(Rule { p, ignore }))
}

/// The body's tokens without its braces, one space between two, each parameter as `$` and its place. `None` without a body.
fn body(f: &ParsedFile, func: &FnInfo) -> Option<String> {
    let (open, close) = func.body_span?;
    let toks = f.tokens_between(open, close);
    let mut out = String::new();
    let mut after = "";
    for t in toks {
        if !out.is_empty() {
            out.push(' ');
        }
        // After a `.` a name is a field or a method, never the parameter.
        let place = (t.kind == TokKind::Ident && after != ".")
            .then(|| {
                func.params
                    .iter()
                    .position(|p| p.name.as_deref() == Some(t.text.as_str()))
            })
            .flatten();
        match place {
            Some(k) => {
                out.push('$');
                out.push_str(&k.to_string());
            }
            None => out.push_str(&t.text),
        }
        after = &t.text;
    }
    Some(out)
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut bodies: BTreeMap<String, Vec<(&ParsedFile, &FnInfo)>> = BTreeMap::new();
        for f in ctx.files() {
            for func in &f.fns {
                if func.name == self.p.function
                    && func.impl_trait.as_deref() == Some(self.p.trait_name.as_str())
                    && !f.is_test_line(func.line)
                    && let Some(b) = body(f, func)
                {
                    bodies.entry(b).or_default().push((f, func));
                }
            }
        }
        let (tr, name) = (&self.p.trait_name, &self.p.function);
        if bodies.is_empty() {
            out.push(Diagnostic::workspace(format!(
                "no judged impl of `{tr}` gives `{name}` a body: this rule compares nothing"
            )));
            return;
        }
        let owner = |func: &FnInfo| func.impl_self.clone().unwrap_or_else(|| "?".to_string());
        for (b, sites) in &bodies {
            let bare: String = b.split_whitespace().collect();
            if sites.len() < 2 || self.ignore.contains(&bare) {
                continue;
            }
            for (k, (f, func)) in sites.iter().enumerate() {
                let others: Vec<String> = sites
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != k)
                    .map(|(_, (g, o))| format!("`{}` ({}:{})", owner(o), g.path, o.line))
                    .collect();
                out.push(
                    Diagnostic::at(
                        &f.path,
                        func.line,
                        func.col,
                        format!("`{tr}::{name}` of `{}` has the same body as that of {}", owner(func), others.join(", ")),
                    )
                    .help(self.p.help.as_deref().unwrap_or(
                        "keep one type; the rule compares text, so another wording of the same body passes and is no cure",
                    )),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const PARAMS: &str = "trait_name = \"OpSpec\"\nfunction = \"exact\"\nignore = [\"None\"]";

    fn op(name: &str, args: &str, body: &str) -> String {
        format!(
            "impl OpSpec for {name} {{\n    open spec fn exact({args}) -> Option<Tensor> {{ {body} }}\n}}\n"
        )
    }

    const ARGS: &str = "w: Seq<nat>, ins: Seq<Seq<Tensor>>";

    /// The findings of these op files, as `file:line message`.
    fn found(files: &[(&str, String)]) -> Vec<String> {
        let mut all = vec![(
            "ops/Cargo.toml".to_string(),
            "[package]\nname = \"ops\"\n".to_string(),
        )];
        all.extend(
            files
                .iter()
                .map(|(p, t)| ((*p).to_string(), format!("verus! {{\n{t}}}\n"))),
        );
        let all: Vec<(&str, &str)> = all.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
        check_snippet("one_impl_per_body", PARAMS, &all)
            .unwrap()
            .iter()
            .map(|d| {
                format!(
                    "{}:{} {}",
                    d.file.clone().unwrap_or_default(),
                    d.line,
                    d.message
                )
            })
            .collect()
    }

    /// Planted: a copy in another file, a second copy, and one that renames the parameters and moves a comment.
    #[test]
    fn a_copy_is_found_at_each_of_its_places() {
        let got = found(&[
            (
                "ops/src/a.rs",
                op("Attend", ARGS, "attention_exact(w, ins)"),
            ),
            (
                "ops/src/b.rs",
                op(
                    "AttendWide",
                    "words: Seq<nat>, xs: Seq<Seq<Tensor>>",
                    "/* wide */ attention_exact(\n words,  xs)",
                ),
            ),
            (
                "ops/src/c.rs",
                op("Scale", ARGS, "scale_exact(w, ins)")
                    + &op("AttendSized", ARGS, "attention_exact(w, ins)"),
            ),
        ]);
        assert_eq!(
            got,
            [
                "ops/src/a.rs:3 `OpSpec::exact` of `Attend` has the same body as that of `AttendWide` (ops/src/b.rs:3), `AttendSized` (ops/src/c.rs:6)",
                "ops/src/b.rs:3 `OpSpec::exact` of `AttendWide` has the same body as that of `Attend` (ops/src/a.rs:3), `AttendSized` (ops/src/c.rs:6)",
                "ops/src/c.rs:6 `OpSpec::exact` of `AttendSized` has the same body as that of `Attend` (ops/src/a.rs:3), `AttendWide` (ops/src/b.rs:3)",
            ]
        );
    }

    #[test]
    fn what_differs_or_says_nothing_passes() {
        let got = found(&[(
            "ops/src/a.rs",
            op("Cos", ARGS, "angles_exact(w, ins, |x: real| cos(x))")
                + &op("Sin", ARGS, "angles_exact(w, ins, |x: real| sin(x))")
                + &op("Swapped", ARGS, "angles_exact(ins, w, |x: real| sin(x))")
                + &op("Choice", ARGS, "None")
                + &op("Weight", ARGS, "None")
                + &op("Field", ARGS, "at(w.ins)")
                + &op("FieldToo", "w: Seq<nat>, xs: Seq<Seq<Tensor>>", "at(w.xs)")
                + "impl Other for Cos {\n open spec fn exact(w: Seq<nat>) -> Option<Tensor> { angles_exact(w, w, |x: real| cos(x)) }\n}\n"
                + "#[cfg(test)]\nmod tests {\n"
                + &op("Planted", ARGS, "angles_exact(w, ins, |x: real| cos(x))")
                + "}\n",
        )]);
        assert_eq!(got, [""; 0], "{got:#?}");
    }

    /// A rule whose names are stale compares nothing, and says so.
    #[test]
    fn no_impl_at_all_is_a_finding() {
        let got = found(&[(
            "ops/src/a.rs",
            "impl Renamed for A { open spec fn exact(w: nat) -> nat { w } }\n".to_string(),
        )]);
        assert_eq!(got.len(), 1, "{got:#?}");
        assert!(got[0].contains("this rule compares nothing"), "{got:#?}");
    }

    #[test]
    fn an_empty_name_is_a_config_error() {
        assert!(
            check_snippet(
                "one_impl_per_body",
                "trait_name = \"\"\nfunction = \"exact\"",
                &[("a/src/lib.rs", "")]
            )
            .is_err()
        );
    }
}
