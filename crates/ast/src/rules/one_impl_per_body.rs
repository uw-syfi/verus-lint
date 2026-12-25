//! `one_impl_per_body`: no two types give a trait's function the same body.
//!
//! Each `impl` of `trait_name` in the judged files gives its function `function` a body. Two impls with the same body say the
//! same thing under two names: each is a finding that names the others. Where a trait's function is what the type means (an
//! operator's exact value), this refuses a copy of the type that differs in something else, such as a tolerance.
//!
//! The bodies are compared as code tokens. Comments, layout and a last comma do not count, a parameter counts by its place, so
//! another name for it is no difference, and a path is the same as its tail: `dense::attention_exact(w, ins)` in one crate is
//! `attention_exact(w, ins)` in another, while `attention::exact` and `norm::exact` differ. The rule reads text and follows no
//! call: the same meaning written in other words passes, such as one with a guard around it, and so does a helper copied under
//! another name. It keeps an honest copy out, and does not prove two functions different.
//!
//! * `trait_name`, `function`: the trait, by the last word of its path, and the function of it.
//! * `ignore`: bodies that say nothing and may repeat (`["None"]`), written as code that names no parameter.
//! * `help`: replaces the default advice.
//!
//! An impl in test code is not judged. When fewer than two judged impls give the function a body, that is a finding: the names or
//! the `include` are stale, and the rule compares nothing.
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

/// One body to compare.
struct Body<'a> {
    file: &'a ParsedFile,
    func: &'a FnInfo,
    /// The words before the last one of each path in the body, in order; `crate`, `self` and `super` left out.
    paths: Vec<Vec<&'a str>>,
}

/// `func`'s body as its tokens without the braces, one space between two, each parameter as `$` and its place, each path as its
/// last word; and what stood before that word. `None` without a body.
fn body<'a>(file: &'a ParsedFile, func: &'a FnInfo) -> Option<(String, Body<'a>)> {
    let (open, close) = func.body_span?;
    let toks = file.tokens_between(open, close);
    let is = |k: usize, s: &str| toks.get(k).is_some_and(|t| t.is_punct(s));
    let mut words: Vec<String> = Vec::new();
    let (mut paths, mut path) = (Vec::new(), Vec::new());
    let mut k = 0;
    while let Some(t) = toks.get(k) {
        k += 1;
        if t.kind != TokKind::Ident {
            // A comma before a closing bracket says nothing.
            if !(t.is_punct(",") && toks.get(k).is_none_or(|n| n.kind == TokKind::Close)) {
                words.push(t.text.to_string());
            }
            continue;
        }
        if is(k, ":") && is(k + 1, ":") && toks.get(k + 2).is_some_and(|n| n.kind == TokKind::Ident)
        {
            if !["crate", "self", "super"].contains(&t.text.as_str()) {
                path.push(t.text.as_str());
            }
            k += 2;
            continue;
        }
        // After a `.` a name is a field or a method, never the parameter.
        let place = func
            .params
            .iter()
            .position(|p| p.name.as_deref() == Some(t.text.as_str()))
            .filter(|_| path.is_empty() && words.last().is_none_or(|w| w != "."));
        words.push(place.map_or_else(|| t.text.to_string(), |p| format!("${p}")));
        paths.push(std::mem::take(&mut path));
    }
    Some((words.join(" "), Body { file, func, paths }))
}

/// Whether two bodies with the same words name the same paths, as far as each says them: one is the other's tail.
fn same_paths(a: &Body<'_>, b: &Body<'_>) -> bool {
    a.paths
        .iter()
        .zip(&b.paths)
        .all(|(x, y)| x.ends_with(y) || y.ends_with(x))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut bodies: BTreeMap<String, Vec<Body<'_>>> = BTreeMap::new();
        for f in ctx.files() {
            for func in &f.fns {
                if func.name == self.p.function
                    && func.impl_trait.as_deref() == Some(self.p.trait_name.as_str())
                    && !f.is_test_line(func.line)
                    && let Some((words, b)) = body(f, func)
                {
                    bodies.entry(words).or_default().push(b);
                }
            }
        }
        let (tr, name) = (&self.p.trait_name, &self.p.function);
        let judged = bodies.values().map(Vec::len).sum::<usize>();
        if judged < 2 {
            out.push(Diagnostic::workspace(format!(
                "{judged} judged impl(s) of `{tr}` give `{name}` a body: this rule compares nothing"
            )));
            return;
        }
        let owner = |func: &FnInfo| func.impl_self.clone().unwrap_or_else(|| "?".to_string());
        for (words, sites) in &bodies {
            let bare: String = words.split_whitespace().collect();
            if self.ignore.contains(&bare) {
                continue;
            }
            for (k, b) in sites.iter().enumerate() {
                let others: Vec<String> = sites
                    .iter()
                    .enumerate()
                    .filter(|(j, o)| *j != k && same_paths(b, o))
                    .map(|(_, o)| format!("`{}` ({}:{})", owner(o.func), o.file.path, o.func.line))
                    .collect();
                if others.is_empty() {
                    continue;
                }
                out.push(
                    Diagnostic::at(
                        &b.file.path,
                        b.func.line,
                        b.func.col,
                        format!("`{tr}::{name}` of `{}` has the same body as that of {}", owner(b.func), others.join(", ")),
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

    /// Planted: a copy in another crate names the function by its path, and one has a last comma.
    #[test]
    fn a_path_is_the_same_as_its_tail() {
        let got = found(&[
            (
                "ops/src/a.rs",
                op("Attend", ARGS, "attention_exact(w, ins)"),
            ),
            (
                "ops/src/b.rs",
                op("Pathed", ARGS, "dense::attention::attention_exact(w, ins,)"),
            ),
            (
                "ops/src/c.rs",
                op("Crated", ARGS, "crate::attention::attention_exact(w, ins)"),
            ),
        ]);
        assert_eq!(got.len(), 3, "{got:#?}");
        // Two modules, each with its own `exact`; a type's constant is no parameter.
        let got = found(&[
            (
                "ops/src/a.rs",
                op("Attend", ARGS, "attention::exact(w, ins)"),
            ),
            ("ops/src/b.rs", op("Norm", ARGS, "norm::exact(w, ins)")),
            (
                "ops/src/c.rs",
                op("TurnA", ARGS, "turn::<A>(w, ins)") + &op("TurnB", ARGS, "turn::<B>(w, ins)"),
            ),
        ]);
        assert_eq!(got, [""; 0], "{got:#?}");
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

    /// A rule whose names or paths are stale compares nothing, and says so: with no impl, and with one.
    #[test]
    fn fewer_than_two_impls_are_a_finding() {
        let other = "impl Renamed for A { open spec fn exact(w: nat) -> nat { w } }\n".to_string();
        for (text, n) in [
            (other.clone(), 0),
            (other + &op("Alone", ARGS, "alone_exact(w, ins)"), 1),
        ] {
            let got = found(&[("ops/src/a.rs", text)]);
            assert_eq!(got.len(), 1, "{got:#?}");
            assert!(
                got[0].contains(&format!("{n} judged impl(s)"))
                    && got[0].contains("this rule compares nothing"),
                "{got:#?}"
            );
        }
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
