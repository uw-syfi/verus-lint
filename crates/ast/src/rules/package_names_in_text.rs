//! `package_names_in_text`: a text that names a package of the workspace, or an item by its package, names one that is there.
//!
//! A package is named far from its code: in the scripts that build it, in pages, in comments and in strings. After it is
//! renamed or taken away, the compiler finds the uses in code alone. This rule reads every file that `files` names, in a
//! crate or not (the parameters are those of [`super::names_in_text`]), for names that begin with `prefix`, and judges
//!
//! * a path, `<prefix>_x::Item`, anywhere: the workspace has a package `<prefix>-x`, and its sources define, import or export
//!   `Item`. What follows the first item is not read, and neither is a crate that exports by a glob (`pub use other::*`);
//! * the package of a cargo command, `-p <prefix>-x` or `--package <prefix>-x`, also as two strings of a list;
//! * in comments and pages, a whole quote `` `<prefix>-x` `` and any word `<prefix>_x`: a package, else a name that code has:
//!   a file, a job, a word of a string.
//!
//! `known` holds the names that a text may say though nothing has them, with a reason each.
//!
//! ```toml
//! [ast.rules.packages-in-text]
//! kind = "package_names_in_text"
//! tests = true
//! prefix = "acme"
//! files = ["**/*.rs", "**/*.md", "**/*.py", "**/*.sh"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::texts::{Places, Prose, Read, Strings, quotes};
use crate::workspace::{CrateInfo, WorkspaceCtx};
use anyhow::{Result, bail};
use rayon::prelude::*;
use regex::Regex;
use std::collections::{HashMap, HashSet};

/// Rule id.
pub const ID: &str = "package_names_in_text";
/// One-line summary.
pub const SUMMARY: &str =
    "a package of the workspace, or an item by its package, that a text names is there";

#[derive(Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    prefix: String,
}

struct Rule {
    path: Regex,
    package: Regex,
    quote: Regex,
    word: Regex,
    read: Read,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty `files`, a `prefix` that is no name of letters and digits.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let (places, own) = Places::split(ID, t)?;
    let p: Params = params(ID, &own)?;
    let x = p.prefix.as_str();
    if x.is_empty() || !x.chars().all(|c| c.is_ascii_alphanumeric()) {
        bail!("rule `{ID}`: `prefix` is a name of letters and digits, not `{x}`");
    }
    Ok(Box::new(Rule {
        path: Regex::new(&format!(r"({x}_\w*[^\W_])::(?:([A-Za-z_]\w*)([*{{])?)?"))?,
        package: Regex::new(&format!(
            r#"(?:-p|--package)(?:[ =]|["'],\s*["'])["']?({x}-[\w-]*\w)([*{{$<])?"#
        ))?,
        quote: Regex::new(&format!(r"^{x}[_-][\w-]*\w$"))?,
        word: Regex::new(&format!(r"{x}_\w*[^\W_]"))?,
        read: Read::of(ID, &places)?,
    }))
}

/// What a text says.
enum Said {
    /// A path: the crate as code writes it, and the item after it.
    Path(String, Option<String>),
    /// The package of a cargo command.
    Package(String),
    /// A quote.
    Quote(String),
}

/// The names that the sources of a crate have for their items; `None` when it exports by a glob.
fn items<'a>(ctx: &WorkspaceCtx<'a>, c: &'a CrateInfo) -> Option<HashSet<&'a str>> {
    // `as` gives a name in an import; what else follows it does no harm.
    const BEFORE: [&str; 12] = [
        "as",
        "const",
        "enum",
        "extern",
        "fn",
        "macro_rules",
        "mod",
        "static",
        "struct",
        "trait",
        "type",
        "union",
    ];
    let mut out = HashSet::new();
    for f in ctx.crate_files_all(c) {
        let f: &ParsedFile = f;
        if f.use_paths
            .iter()
            .any(|u| u.public && u.path.ends_with("::*"))
        {
            return None;
        }
        let public = f.use_paths.iter().filter(|u| u.public);
        out.extend(public.filter_map(|u| u.path.rsplit("::").next()));
        let mut after = false;
        for t in &f.tokens {
            match t.kind {
                TokKind::Ident => {
                    let w = t.text.strip_prefix("r#").unwrap_or(&t.text);
                    if after {
                        out.insert(w);
                    }
                    after = BEFORE.contains(&w);
                }
                // `macro_rules! name`
                _ => after &= t.is_punct("!"),
            }
        }
    }
    Some(out)
}

/// Whether what stands before `at` makes a longer word of what begins there, or a form for several.
fn goes_on(text: &str, at: usize) -> bool {
    text[..at].ends_with(|c: char| c.is_alphanumeric() || "_$*}-".contains(c))
}

impl Rule {
    fn said(&self, prose: Option<&Prose>, source: &str) -> Vec<(u32, Said)> {
        let mut out = Vec::new();
        let line_at = |i: usize| {
            let above = source.as_bytes()[..i].iter().filter(|b| **b == b'\n');
            u32::try_from(above.count() + 1).unwrap_or(u32::MAX)
        };
        for m in self.path.captures_iter(source) {
            let (Some(krate), item) = (m.get(1), m.get(2)) else {
                continue;
            };
            if goes_on(source, krate.start()) {
                continue;
            }
            let item = item.filter(|w| m.get(3).is_none() && !w.as_str().ends_with('_'));
            let item = item.map(|w| w.as_str().to_string());
            out.push((
                line_at(krate.start()),
                Said::Path(krate.as_str().to_string(), item),
            ));
        }
        for m in self.package.captures_iter(source) {
            let at = m.get(0).map_or(0, |m| m.start());
            if let Some(p) = m
                .get(1)
                .filter(|_| m.get(2).is_none() && !goes_on(source, at))
            {
                out.push((line_at(p.start()), Said::Package(p.as_str().to_string())));
            }
        }
        for (c, _) in prose.into_iter().flatten() {
            for q in quotes(&c.text) {
                let text = &c.text[q.clone()];
                if self.quote.is_match(text) {
                    out.push((c.line_at(q.start), Said::Quote(text.to_string())));
                }
            }
            for m in self.word.find_iter(&c.text) {
                let rest = &c.text[m.end()..];
                if !goes_on(&c.text, m.start())
                    && !rest.starts_with(['_', '*', '{', '-', ':', '<', '$'])
                {
                    out.push((c.line_at(m.start()), Said::Quote(m.as_str().to_string())));
                }
            }
        }
        out.sort_by_key(|(line, _)| *line);
        out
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
        let (all, judged) = self.read.files(ctx, out);
        let said: Vec<(&String, u32, Said)> = judged
            .par_iter()
            .flat_map_iter(|p| {
                let text = ctx.ws.source(p);
                let prose = ctx.ws.prose(p);
                let of = text
                    .map(|t| self.said(prose.as_deref(), &t))
                    .unwrap_or_default();
                of.into_iter().map(move |(line, s)| (p, line, s))
            })
            .collect();
        let packages: HashMap<String, &CrateInfo> = ctx
            .crates()
            .iter()
            .map(|c| (c.name.replace('_', "-"), c))
            .collect();
        let wanted: HashSet<String> = said
            .iter()
            .filter_map(|(_, _, s)| match s {
                Said::Path(c, Some(_)) => Some(c.replace('_', "-")),
                _ => None,
            })
            .collect();
        let has: HashMap<String, Option<HashSet<&str>>> = wanted
            .into_par_iter()
            .filter_map(|n| packages.get(&n).map(|c| (n, items(ctx, c))))
            .collect();
        let quoted: HashSet<&str> = said
            .iter()
            .filter_map(|(_, _, s)| match s {
                Said::Quote(q) if !packages.contains_key(&q.replace('_', "-")) => Some(q.as_str()),
                _ => None,
            })
            .collect();
        let missing = self.read.missing(ctx, &all, quoted, Strings::Words, true);
        for (file, line, s) in &said {
            let (name, message) = match s {
                Said::Path(c, item) => {
                    let package = c.replace('_', "-");
                    match (packages.contains_key(&package), item) {
                        (false, _) => (
                            c.clone(),
                            format!(
                                "it names the crate `{c}`, and the workspace has no package `{package}`"
                            ),
                        ),
                        (true, Some(i)) => {
                            let there = has.get(&package).and_then(Option::as_ref);
                            if there.is_none_or(|h| h.contains(i.as_str())) {
                                continue;
                            }
                            (
                                format!("{c}::{i}"),
                                format!(
                                    "it names `{c}::{i}`, and the package `{package}` has no `{i}`"
                                ),
                            )
                        }
                        (true, None) => continue,
                    }
                }
                Said::Package(p) if !packages.contains_key(&p.replace('_', "-")) => (
                    p.clone(),
                    format!("it asks cargo for `{p}`, which is no package of the workspace"),
                ),
                Said::Quote(q) if missing.contains(q.as_str()) => (
                    q.clone(),
                    format!("the text says `{q}`, which is no package, and no code has that name"),
                ),
                _ => continue,
            };
            if !self.read.known.lets(file, &name) {
                out.push(Diagnostic::at(file, *line, 0, message).help(
                    "write the package or the item that is there now; a name that is none on purpose goes into `known`, with its reason",
                ));
            }
        }
        self.read.known.unused(out);
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = r#"
tests = true
prefix = "acme"
files = ["**/*.rs", "**/*.py", "**/*.sh", "**/*.md"]
beside = ["../ci"]
not_code = ["tests/**"]
"#;

    fn found_by(cfg: &str, files: &[(&str, &str)]) -> Vec<String> {
        let store = (
            "store/Cargo.toml",
            "[package]\nname = \"acme-store\"\nversion = \"1.0.0\"\n",
        );
        let source = (
            "store/src/lib.rs",
            "pub struct Shelf;\npub mod rows {}\nmacro_rules! put { () => {} }\npub use other::Taken as Took;\npub use other::{Given, deep::Deep};\nuse other::hidden::Own;\nfn f(count: u8) {}\n",
        );
        let all: Vec<_> = [store, source]
            .into_iter()
            .chain(files.iter().copied())
            .collect();
        let d = check_snippet("package_names_in_text", cfg, &all).unwrap();
        d.iter()
            .map(|d| {
                format!(
                    "{}:{} {}",
                    d.file.as_deref().unwrap_or(""),
                    d.line,
                    d.message
                )
            })
            .collect()
    }

    #[test]
    fn a_path_through_a_crate_that_is_gone_is_found_in_every_text() {
        let gone = "it names the crate `acme_old`, and the workspace has no package `acme-old`";
        let got = found_by(
            CFG,
            &[
                ("../ci/t.py", "X = 'acme_old::Shelf'\n"),
                ("a.md", "one\n`acme_old::rows::x`, acme_old::{A, B}\n"),
                ("t.sh", "# acme_old::Shelf\n"),
            ],
        );
        // One line that says it twice is one finding.
        let want: Vec<String> = ["../ci/t.py:1", "a.md:2", "t.sh:1"]
            .iter()
            .map(|at| format!("{at} {gone}"))
            .collect();
        assert_eq!(got, want);
    }

    #[test]
    fn an_item_that_the_crate_does_not_have_is_found() {
        let got = found_by(
            CFG,
            &[(
                "a.md",
                "acme_store::Shelf acme_store::rows::x acme_store::put! acme_store::Took acme_store::Given acme_store::Deep acme_store::{A} acme_store::lemma_* acme_store::*\n\
                 acme_store::Gone\nacme_store::count\nacme_store::hidden\n",
            )],
        );
        let gone = |line: u32, i: &str| {
            format!(
                "a.md:{line} it names `acme_store::{i}`, and the package `acme-store` has no `{i}`"
            )
        };
        assert_eq!(got, [gone(2, "Gone"), gone(3, "count"), gone(4, "hidden")]);
    }

    #[test]
    fn a_crate_that_exports_by_a_glob_is_judged_by_its_name_alone() {
        let got = found_by(
            CFG,
            &[
                (
                    "all/Cargo.toml",
                    "[package]\nname = \"acme-all\"\nversion = \"1.0.0\"\n",
                ),
                ("all/src/lib.rs", "pub use acme_store::*;\n"),
                ("a.md", "acme_all::Shelf\n"),
            ],
        );
        assert_eq!(got, Vec::<String>::new());
    }

    #[test]
    fn a_package_that_cargo_is_asked_for_is_there() {
        let got = found_by(
            CFG,
            &[
                (
                    "t.sh",
                    "cargo test -p acme-store -p acme-gone\ncargo build --package=acme-gone\ncargo build -p acme-$x -p acme-st*\n",
                ),
                (
                    "t.py",
                    "run(['cargo', '-p', 'acme-store', \"-p\", \"acme-gone\"])\nmkdir('acme-gone')\n",
                ),
            ],
        );
        let gone = "it asks cargo for `acme-gone`, which is no package of the workspace";
        let want: Vec<String> = ["t.py:1", "t.sh:1", "t.sh:2"]
            .iter()
            .map(|at| format!("{at} {gone}"))
            .collect();
        assert_eq!(got, want);
    }

    #[test]
    fn a_quoted_name_is_a_package_or_a_name_of_the_code() {
        let got = found_by(
            CFG,
            &[
                (
                    "a.md",
                    "`acme-store` `acme-job` `acme-page` acme-any `acme-gone` `acme-planted` `see acme-gone`\n",
                ),
                ("t.py", "JOB = 'the acme-job'\n"),
                ("tests/t.py", "JOB = 'acme-planted'\n"),
                ("docs/acme-page.md", ""),
            ],
        );
        let gone = |n: &str| {
            format!("a.md:1 the text says `{n}`, which is no package, and no code has that name")
        };
        assert_eq!(got, [gone("acme-gone"), gone("acme-planted")]);
    }

    #[test]
    fn a_crate_by_its_name_alone_is_a_package_or_a_name_of_the_code() {
        let got = found_by(
            CFG,
            &[
                (
                    "a.md",
                    "acme_store, acme_gone; my_acme_gone acme_gone_* acme_gone- acme_job\n",
                ),
                ("t.py", "acme_job = 1\n"),
                ("b.py", "x = 'acme_gone'  # `acme_lost`\n"),
            ],
        );
        let gone =
            "b.py:1 the text says `acme_lost`, which is no package, and no code has that name";
        // A string that holds the name keeps it, as a job's or a file's name is kept.
        assert_eq!(got, [gone]);
    }

    #[test]
    fn a_known_name_passes_and_bad_parameters_are_errors() {
        let cfg = format!("{CFG}known = [{{ names = [\"acme_a\"], reason = \"an example\" }}]\n");
        assert_eq!(
            found_by(&cfg, &[("a.md", "acme_a::B\n")]),
            Vec::<String>::new()
        );
        for cfg in [
            "files = [\"*.rs\"]",
            "files = [\"*.rs\"]\nprefix = \"\"",
            "files = [\"*.rs\"]\nprefix = \"a-b\"",
            "files = []\nprefix = \"a\"",
        ] {
            assert!(
                check_snippet("package_names_in_text", cfg, &[]).is_err(),
                "{cfg}"
            );
        }
    }
}
