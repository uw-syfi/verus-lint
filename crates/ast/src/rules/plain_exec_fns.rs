//! `plain_exec_fns`: the executable functions of verified crates that Verus does not check.
//!
//! In a verified crate (`[package.metadata.verus] verify = true`) a reader takes the code as checked. A function with a
//! body outside `verus!` is not checked, and neither is one inside it marked with one of `skipped_attrs` (default
//! `verifier::external`). Each such function is a finding, unless its file is counted as trusted: it matches one of
//! `counted` (globs) and is not one of `uncounted` (exact paths). Give both the trusted-code inventory's own lists
//! (rule `tcb_boundary` with a `loc` or `ledger`). The message starts with `<file>::[<Type>::]<fn>: `, so a gate can
//! compare two revisions by function.
//!
//! One line per verified crate is printed as well, always at level `note` (it never fails a run): how many plain
//! functions its judged files hold, how many of them are in counted files, and what the number leaves out; then one line
//! for all of them, which names the crates that hold none.
//!
//! The number counts functions this parser sees in the source. It leaves out, and the lines say so:
//!
//! * functions a macro writes: each `macro_rules!` whose body has a `fn` outside a `verus!` of its own is given with
//!   its place, and `#[derive(..)]` attributes are counted (a derive writes a trait's functions). A call of a macro
//!   defined in another crate is not seen;
//! * build scripts (`build.rs`, or the manifest's `package.build`): never judged, only named.
//!
//! Files outside the instance's `include` and test code are not judged.
//!
//! ```toml
//! [ast.rules.plain-exec-fns]
//! kind = "plain_exec_fns"
//! level = "note"
//! include = ["**/src/**"]
//! counted = ["tcb/**", "backends/x/src/**"]
//! uncounted = ["backends/x/src/verified.rs"]
//! ```

use super::ghost_trait_impl::{group_end, verus_spans};
use crate::config::Level;
use crate::diag::Diagnostic;
use crate::parse::{FnInfo, FnMode, ParsedFile, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{CrateInfo, WorkspaceCtx, globset};
use anyhow::{Result, anyhow};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "plain_exec_fns";
/// One-line summary.
pub const SUMMARY: &str =
    "executable functions of a verified crate outside verus!, by crate and by function";

fn default_skipped() -> Vec<String> {
    vec!["verifier::external".into()]
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    counted: Vec<String>,
    #[serde(default)]
    uncounted: Vec<String>,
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

/// What one crate's judged files hold.
#[derive(Default)]
struct Tally {
    plain: usize,
    counted: usize,
    derives: usize,
    /// `file:line` of each `macro_rules!` that writes a `fn`.
    macros: Vec<String>,
    /// The build script's path, if the crate has one.
    build: Option<String>,
}

impl Tally {
    /// What the number leaves out, or an empty text.
    fn left_out(&self) -> String {
        let mut parts = Vec::new();
        if !self.macros.is_empty() {
            parts.push(format!(
                "{} macro_rules! that write a fn ({})",
                self.macros.len(),
                self.macros.join(", ")
            ));
        }
        if self.derives > 0 {
            parts.push(format!("{} #[derive]", self.derives));
        }
        if let Some(b) = &self.build {
            parts.push(format!("the build script {b}"));
        }
        if parts.is_empty() {
            String::new()
        } else {
            format!("; left out: {}", parts.join(", "))
        }
    }
}

fn numbers(plain: usize, counted: usize) -> String {
    format!(
        "{plain} executable function(s) outside `verus!`, {counted} in files the trusted-code inventory counts, {} not",
        plain - counted
    )
}

/// `[<Type>::]<fn>`.
fn item(g: &FnInfo) -> String {
    g.impl_self
        .as_ref()
        .map_or_else(|| g.name.clone(), |t| format!("{t}::{}", g.name))
}

/// The crate's build script: the manifest's `package.build`, else `build.rs` when the file is there.
fn build_script(c: &CrateInfo, ctx: &WorkspaceCtx<'_>) -> Option<String> {
    let at = |p: &str| {
        if c.dir.is_empty() {
            p.to_string()
        } else {
            format!("{}/{p}", c.dir)
        }
    };
    let declared = ctx
        .read(&at("Cargo.toml"))
        .and_then(|t| toml::from_str::<toml::Table>(&t).ok())
        .and_then(|d| d.get("package")?.get("build").cloned());
    match declared {
        Some(toml::Value::String(p)) => Some(at(&p)),
        Some(toml::Value::Boolean(false)) => None,
        _ => {
            let p = at("build.rs");
            c.files
                .iter()
                .any(|&i| ctx.ws.files[i].path == p)
                .then_some(p)
        }
    }
}

/// `file:line` of each `macro_rules!` of `f` outside test code whose body has a `fn` it does not put in `verus!`.
fn fn_macros(f: &ParsedFile, out: &mut Vec<String>) {
    let toks = &f.tokens;
    let spans = verus_spans(toks);
    for i in 0..toks.len().saturating_sub(3) {
        if !toks[i].is_ident("macro_rules")
            || toks[i + 1].text != "!"
            || f.is_test_line(toks[i].line)
        {
            continue;
        }
        let Some(open) = (i + 3..toks.len()).find(|&j| toks[j].kind == TokKind::Open) else {
            continue;
        };
        let checked = |j: usize| spans.iter().any(|&(a, b)| open < a && a < j && j < b);
        if (open..group_end(toks, open)).any(|j| toks[j].is_ident("fn") && !checked(j)) {
            out.push(format!("{}:{}", f.path, toks[i].line));
        }
    }
}

impl Rule {
    fn counted(&self, path: &str) -> bool {
        !self.uncounted.contains(path) && self.counted.is_match(path)
    }

    /// An executable function with a body that Verus does not check, outside test code.
    fn plain(&self, f: &ParsedFile, g: &FnInfo) -> bool {
        g.has_body
            && g.mode == FnMode::Exec
            && !f.is_test_line(g.line)
            && (!g.in_verus
                || g.attrs
                    .iter()
                    .chain(&g.cfg_attrs)
                    .any(|a| self.p.skipped_attrs.contains(a)))
    }

    fn finding(&self, f: &ParsedFile, g: &FnInfo) -> Diagnostic {
        let of = g
            .impl_trait
            .as_ref()
            .map_or_else(String::new, |t| format!(" (impl of {t})"));
        Diagnostic::at(
            &f.path,
            g.line,
            g.col,
            format!(
                "{}::{}: executable function{of} Verus does not check, in a verified crate, in a file the \
                 trusted-code inventory does not count",
                f.path,
                item(g)
            ),
        )
        .help(self.p.help.clone().unwrap_or_else(|| {
            "move the function into `verus!`, or into a crate that is not verified; or count its file as trusted code"
                .into()
        }))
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
        let row = |text: String| {
            let mut d = Diagnostic::workspace(text);
            d.level = Level::Note; // a line of the report, never a finding
            d
        };
        let (mut all, mut crates) = (Tally::default(), 0);
        let mut none: Vec<&str> = Vec::new();
        for c in ctx.crates().iter().filter(|c| c.verified) {
            if ctx.crate_files(c).next().is_none() {
                continue; // outside the instance's scope
            }
            let mut t = Tally {
                build: build_script(c, ctx),
                ..Tally::default()
            };
            for f in ctx.crate_files(c) {
                if t.build.as_ref() == Some(&f.path) {
                    continue;
                }
                let counted = self.counted(&f.path);
                for g in f.fns.iter().filter(|g| self.plain(f, g)) {
                    t.plain += 1;
                    if counted {
                        t.counted += 1;
                    } else {
                        out.push(self.finding(f, g));
                    }
                }
                fn_macros(f, &mut t.macros);
                t.derives += f
                    .attrs
                    .iter()
                    .filter(|a| {
                        !f.is_test_line(a.line)
                            && (a.path == "derive" || a.cfg_attr.iter().any(|n| n.path == "derive"))
                    })
                    .count();
            }
            crates += 1;
            all.plain += t.plain;
            all.counted += t.counted;
            if t.plain == 0 {
                none.push(&c.dir);
            }
            if t.plain > 0 || !t.macros.is_empty() || t.build.is_some() {
                out.push(row(format!(
                    "{}: {}{}",
                    c.dir,
                    numbers(t.plain, t.counted),
                    t.left_out()
                )));
            }
        }
        if crates > 0 {
            let none = if none.is_empty() {
                String::new()
            } else {
                format!("; none in {}", none.join(", "))
            };
            out.push(row(format!(
                "{crates} verified crate(s): {}{none}. Left out of every number: functions written by macros and \
                 derives, and build scripts",
                numbers(all.plain, all.counted)
            )));
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;
    use crate::config::Level;

    const VERIFY: &str = "[package]\nname = \"b\"\n[package.metadata.verus]\nverify = true\n";
    const CFG: &str = "counted = [\"b/src/counted.rs\", \"b/src/checked.rs\"]\n\
                       uncounted = [\"b/src/checked.rs\"]\n";

    /// (the functions named, the report's lines)
    fn run(files: &[(&str, &str)]) -> (Vec<String>, Vec<String>) {
        let all = check_snippet("plain_exec_fns", CFG, files).unwrap();
        let (fns, rows): (Vec<_>, Vec<_>) = all.into_iter().partition(|d| d.file.is_some());
        assert!(fns.iter().all(|d| d.level == Level::Deny));
        assert!(rows.iter().all(|d| d.level == Level::Note), "{rows:#?}");
        (
            fns.into_iter()
                .map(|d| format!("{}:{}", d.line, d.message))
                .collect(),
            rows.into_iter().map(|d| d.message).collect(),
        )
    }

    #[test]
    fn a_plain_function_is_named_and_a_checked_one_is_not() {
        let src = "verus! {\nfn checked() {}\nproof fn lemma() {}\n#[verifier::external]\nfn skipped() {}\n}\n\
                   struct S;\nimpl Clone for S {\n    fn clone(&self) -> S {\n        S\n    }\n}\n\
                   trait T {\n    fn declared();\n}\n\
                   #[cfg(test)]\nmod tests {\n    fn helper() {}\n    #[test]\n    fn t() {}\n}\n";
        let (fns, rows) = run(&[("b/Cargo.toml", VERIFY), ("b/src/lib.rs", src)]);
        assert_eq!(fns.len(), 2, "{fns:#?}");
        assert!(
            fns[0].starts_with("5:b/src/lib.rs::skipped: executable function Verus"),
            "{fns:#?}"
        );
        assert!(
            fns[1].starts_with("9:b/src/lib.rs::S::clone: executable function (impl of Clone) "),
            "{fns:#?}"
        );
        assert_eq!(rows.len(), 2, "{rows:#?}");
        assert!(rows.contains(
            &"b: 2 executable function(s) outside `verus!`, 0 in files the trusted-code inventory counts, 2 not"
                .to_string()
        ));
    }

    #[test]
    fn a_counted_file_is_in_the_numbers_and_an_excluded_one_is_named() {
        let (fns, rows) = run(&[
            ("b/Cargo.toml", VERIFY),
            ("b/src/lib.rs", "verus! {\nfn ok() {}\n}\n"),
            (
                "b/src/counted.rs",
                "pub fn trusted() {}\npub fn more() {}\n",
            ),
            ("b/src/checked.rs", "pub fn sneak() {}\n"),
        ]);
        assert_eq!(fns.len(), 1, "{fns:#?}");
        assert!(
            fns[0].starts_with("1:b/src/checked.rs::sneak: "),
            "{fns:#?}"
        );
        assert!(
            rows.iter()
                .any(|r| r.starts_with("b: 3 executable function(s)")
                    && r.contains(" 2 in files the trusted-code inventory counts, 1 not")),
            "{rows:#?}"
        );
    }

    #[test]
    fn only_verified_crates_are_judged() {
        let (fns, rows) = run(&[
            ("p/Cargo.toml", "[package]\nname = \"p\"\n"),
            ("p/src/lib.rs", "pub fn plain() {}\n"),
            ("b/Cargo.toml", VERIFY),
            ("b/src/lib.rs", "verus! {\nfn ok() {}\n}\n"),
        ]);
        assert_eq!(fns, Vec::<String>::new());
        assert_eq!(rows.len(), 1, "{rows:#?}");
        assert!(rows[0].starts_with("1 verified crate(s): 0 "), "{rows:#?}");
        assert!(rows[0].contains("; none in b. Left out"), "{rows:#?}");
    }

    #[test]
    fn what_the_number_leaves_out_is_said() {
        let src = "verus! {\nfn ok() {}\n}\n#[derive(Clone, Debug)]\nstruct S;\n\
                   macro_rules! writes {\n    ($n:ident) => {\n        fn $n() {}\n    };\n}\nwrites!(hidden);\n\
                   macro_rules! value {\n    () => {\n        1\n    };\n}\n\
                   macro_rules! checks {\n    ($n:ident) => {\n        verus! {\n            fn $n() {}\n        }\n    };\n}\n";
        let (fns, rows) = run(&[
            ("b/Cargo.toml", VERIFY),
            ("b/src/lib.rs", src),
            ("b/build.rs", "fn main() {}\n"),
        ]);
        assert_eq!(fns, Vec::<String>::new());
        assert!(
            rows.iter().any(|r| r.ends_with(
                "0 not; left out: 1 macro_rules! that write a fn (b/src/lib.rs:6), 1 #[derive], \
                 the build script b/build.rs"
            )),
            "{rows:#?}"
        );
        let named = VERIFY.replace("name = \"b\"", "name = \"b\"\nbuild = \"gen/make.rs\"");
        let (fns, rows) = run(&[
            ("b/Cargo.toml", &named),
            ("b/src/lib.rs", "verus! {\nfn ok() {}\n}\n"),
            ("b/gen/make.rs", "fn main() {}\n"),
        ]);
        assert_eq!(fns, Vec::<String>::new());
        assert!(
            rows.iter()
                .any(|r| r.ends_with("left out: the build script b/gen/make.rs")),
            "{rows:#?}"
        );
    }
}
