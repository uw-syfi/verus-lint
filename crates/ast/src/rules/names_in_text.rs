//! `names_in_text`: a name of the code that a comment or a page writes is a name that the code has.
//!
//! A type is renamed, and the compiler finds every use of the old name but the ones in comments, in pages and in the comments
//! of scripts. This rule reads those: each word that has one of the forms of `names` has to be a word of the code, whatever it
//! names there. It keeps no list of old names, so a rename adds nothing to it.
//!
//! Every file of the workspace directory that `files` matches and `skip` does not is read, in a crate or not: the comments of
//! a source file ([`crate::comments`]) but for the examples that rustdoc compiles, the whole of a Markdown page. `beside` adds directories beside the workspace, whose
//! files are written `../dir/file` in globs and findings. `vendored` names the manifests that list other people's files,
//! which are not judged but whose code counts. A text of the workspace is judged by the workspace's own code, so a copy of it
//! alone gets the same answer; a text beside it by both.
//!
//! A word is code when a source file of any of these languages, judged or not, has it outside comments and strings, when it
//! is the whole of a string there (a key, a field of a wire format), when it is part of a file's path, or when a file of
//! `data` has it. Files of `not_code` count for nothing: tests that plant names that are to be refused.
//!
//! * `names`: regexes, each for a whole word. A word beside a `*`, a `{` or a `}`, or that ends in `_`, is a form for several names and is
//!   not judged, and neither is a word of a URL;
//! * `quoted`: only words between backticks and in the code blocks of a page are judged;
//! * `known`: tables `{ names, files, reason }`, names of others that a text may say: globs, in all files or in those of `files`.
//!   An entry that keeps out no finding is a finding, unless a directory of `beside` is missing: then nobody can tell.
//!
//! The instance's `include` and `exclude` say nothing here. Test code of a crate is judged with `tests = true`.
//!
//! ```toml
//! [ast.rules.type-names-in-text]
//! kind = "names_in_text"
//! tests = true
//! files = ["**/*.rs", "**/*.md", "**/*.py"]
//! beside = ["../ci"]
//! not_code = ["tools/lint_tests/**"]
//! names = ['[A-Z][a-z0-9]+[A-Z]\w*']
//! known = [{ names = ["InfiniBand"], reason = "the network's name" }]
//! ```

use crate::diag::Diagnostic;
use crate::registry::{AstRule, Scope, params};
use crate::texts::{Places, Prose, Read, Strings, prose, quotes};
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result, bail};
use rayon::prelude::*;
use regex::Regex;
use std::collections::HashSet;

/// Rule id.
pub const ID: &str = "names_in_text";
/// One-line summary.
pub const SUMMARY: &str =
    "a name of the given forms that a comment or a page writes is a name that the code has";

#[derive(Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    names: Vec<String>,
    #[serde(default)]
    quoted: bool,
    help: Option<String>,
}

struct Rule {
    names: Regex,
    quoted: bool,
    help: String,
    read: Read,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty `files` or `names`, a bad glob or regex, an entry of `known` without a reason.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let (places, own) = Places::split(ID, t)?;
    let p: Params = params(ID, &own)?;
    if p.names.is_empty() {
        bail!("rule `{ID}`: `names` must name something");
    }
    for n in &p.names {
        Regex::new(n).with_context(|| format!("rule `{ID}`: bad regex `{n}`"))?;
    }
    Ok(Box::new(Rule {
        names: Regex::new(&format!("^(?:{})$", p.names.join("|")))?,
        quoted: p.quoted,
        help: p.help.unwrap_or_else(|| {
            "write the name that the code has now; a name of somebody else's code goes into `known`, with its reason".into()
        }),
        read: Read::of(ID, &places)?,
    }))
}

/// A word that a text says.
struct Said {
    file: String,
    line: u32,
    word: String,
}

impl Rule {
    fn said(&self, path: &str, prose: &Prose) -> Vec<Said> {
        let mut out = Vec::new();
        for (c, block) in prose {
            let whole = std::iter::once(0..c.text.len());
            let spans = if self.quoted && !*block {
                quotes(&c.text)
            } else {
                whole.collect()
            };
            for s in spans {
                let mut at = s.start;
                for part in c.text[s].split_inclusive(char::is_whitespace) {
                    if !part.contains("://") {
                        out.extend(self.names_of(part).map(|(i, w)| Said {
                            file: path.to_string(),
                            line: c.line_at(at + i),
                            word: w.to_string(),
                        }));
                    }
                    at += part.len();
                }
            }
        }
        out
    }

    /// The words of `text` that have a form of `names`, each with its place.
    fn names_of<'t>(&'t self, text: &'t str) -> impl Iterator<Item = (usize, &'t str)> + 't {
        let is_word = |c: char| c.is_alphanumeric() || c == '_';
        let mut at = 0;
        std::iter::from_fn(move || {
            let from = at + text[at..].find(is_word)?;
            let rest = &text[from..];
            at = from + rest.find(|c| !is_word(c)).unwrap_or(rest.len());
            Some((from, at))
        })
        .filter_map(move |(from, to)| {
            let w = &text[from..to];
            let class = text[..from].ends_with(['*', '}', '$'])
                || text[to..].starts_with(['*', '{'])
                || w.ends_with('_');
            (!class && self.names.is_match(w)).then_some((from, w))
        })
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
        let mut said: Vec<Said> = judged
            .par_iter()
            .flat_map_iter(|p| {
                let of = ctx.ws.prose(p);
                of.map(|t| self.said(p, &t)).unwrap_or_default()
            })
            .collect();
        for p in judged.iter().filter(|p| prose(p, "").is_none()) {
            out.push(Diagnostic::at(
                p,
                0,
                0,
                "`files` names it, and the rule knows no text of this kind of file",
            ));
        }
        said.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
        let asked: HashSet<&str> = said.iter().map(|s| s.word.as_str()).collect();
        let missing = self.read.missing(ctx, &all, asked, Strings::Whole, false);
        for s in &said {
            if missing.has(&s.file, &s.word) && !self.read.known.lets(&s.file, &s.word) {
                let message = format!("the text says `{}`, and no code has that name", s.word);
                out.push(Diagnostic::at(&s.file, s.line, 0, message).help(self.help.clone()));
            }
        }
        self.read.unused(ctx, out);
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = r#"
tests = true
files = ["**/*.rs", "**/*.py", "**/*.sh", "**/*.toml", "**/*.md"]
beside = ["../ci"]
not_code = ["tools/tests/**"]
data = ["**/*.json"]
vendored = "UPSTREAM.toml"
names = ['[A-Z][a-z0-9]+[A-Z]\w*', 'lemma_\w+']
"#;

    fn found_by(cfg: &str, files: &[(&str, &str)]) -> Vec<String> {
        let d = check_snippet("names_in_text", cfg, files).unwrap();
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

    fn says(at: &str, name: &str) -> String {
        format!("{at} the text says `{name}`, and no code has that name")
    }

    const CODE: (&str, &str) = (
        "a/src/lib.rs",
        "pub struct NewName;\nproof fn lemma_new() {}\n",
    );

    #[test]
    fn a_name_that_is_gone_is_found_in_every_kind_of_text() {
        let got = found_by(
            CFG,
            &[
                (
                    "a/src/lib.rs",
                    "/// Not OldName.\npub struct NewName; // `Vec<OldName>`\n",
                ),
                ("a/src/tests.rs", "// OldName::new()\n"),
                (
                    "docs/a.md",
                    "one\ntwo `OldName`\n```\nlet x = OldName;\n```\nsee lemma_old\n",
                ),
                ("t.py", "\"\"\"OldName\"\"\"\n"),
                ("t.sh", "x=1 # OldName/NewName\n"),
                ("../ci/t.toml", "a = 1 # OldName\n"),
            ],
        );
        let want = [
            says("../ci/t.toml:1", "OldName"),
            says("a/src/lib.rs:1", "OldName"),
            says("a/src/lib.rs:2", "OldName"),
            says("a/src/tests.rs:1", "OldName"),
            says("docs/a.md:2", "OldName"),
            says("docs/a.md:4", "OldName"),
            says("docs/a.md:6", "lemma_old"),
            says("t.py:1", "OldName"),
            says("t.sh:1", "OldName"),
        ];
        assert_eq!(got, want);
    }

    #[test]
    fn a_name_that_code_of_any_language_has_passes() {
        let got = found_by(
            CFG,
            &[
                CODE,
                ("b.py", "class PyName: pass\nX = {'JsonKey': 1}\n"),
                ("k/k.cu", "struct KernelName {};\n"),
                ("s.json", "{\"DataName\": 1}"),
                ("w/FileName.txt", ""),
                (
                    "a.md",
                    "NewName, lemma_new, PyName, JsonKey, KernelName, DataName and FileName\n",
                ),
            ],
        );
        assert_eq!(got, Vec::<String>::new());
    }

    #[test]
    fn a_text_of_the_workspace_asks_its_own_code_and_one_beside_it_both() {
        let got = found_by(
            CFG,
            &[
                CODE,
                ("a.md", "CiName\n"),
                ("../ci/a.py", "class CiName: pass  # CiName, NewName\n"),
            ],
        );
        assert_eq!(got, [says("a.md:1", "CiName")]);
    }

    #[test]
    fn a_comment_a_sentence_and_a_planted_file_are_no_code() {
        let got = found_by(
            CFG,
            &[
                CODE,
                ("b.py", "X = 'the OldName of it'  # OldName\n"),
                ("tools/tests/t.py", "OldName = 1\n"),
                ("a.md", "OldName\n"),
            ],
        );
        assert_eq!(got, [says("a.md:1", "OldName"), says("b.py:1", "OldName")]);
    }

    #[test]
    fn forms_urls_and_vendored_files_are_not_judged() {
        let got = found_by(
            CFG,
            &[
                CODE,
                (
                    "a.md",
                    "lemma_old_* lemma_{a,b} OldName* $OldName lemma_old_ https://x.org/OldName plain Word\n",
                ),
                ("v/UPSTREAM.toml", "[[file]]\npath = \"k.py\"\n"),
                ("v/k.py", "# OldName\n"),
            ],
        );
        assert_eq!(got, Vec::<String>::new());
    }

    #[test]
    fn quoted_reads_backticks_and_code_blocks_alone() {
        let cfg = format!("quoted = true\n{CFG}");
        let got = found_by(
            &cfg,
            &[
                CODE,
                (
                    "a.md",
                    "OldName `NewName` and `a\nOldName`\n```\nOldName\n```\n",
                ),
                ("b.py", "# OldName, `OldName`\n"),
            ],
        );
        let want = [
            says("a.md:2", "OldName"),
            says("a.md:4", "OldName"),
            says("b.py:1", "OldName"),
        ];
        assert_eq!(got, want);
    }

    #[test]
    fn a_known_name_passes_where_it_may_and_an_entry_without_use_is_found() {
        let cfg = format!(
            "{CFG}known = [{{ names = [\"Infini*\"], reason = \"a network\" }}, {{ names = [\"OldName\"], files = [\"b.md\"], reason = \"a record\" }}, {{ names = [\"NewName\"], reason = \"none\" }}]\n"
        );
        let got = found_by(
            &cfg,
            &[
                CODE,
                ("a.md", "InfiniBand OldName\n"),
                ("b.md", "OldName\n"),
                ("../ci/a.py", ""),
            ],
        );
        let want = [
            ":0 `known` names `NewName`, which keeps out no finding".to_string(),
            says("a.md:1", "OldName"),
        ];
        let mut got = got;
        got.sort();
        assert_eq!(got, want);
        // Without `../ci` the name may be said there.
        let got = found_by(&cfg, &[CODE, ("b.md", "OldName\n")]);
        assert_eq!(got, Vec::<String>::new());
    }

    #[test]
    fn bad_parameters_and_globs_without_a_file_are_errors() {
        for cfg in [
            "files = []\nnames = [\"x\"]",
            "files = [\"*.rs\"]\nnames = []",
            "files = [\"*.rs\"]\nnames = [\"(\"]",
            "files = [\"*.rs\"]\nnames = [\"x\"]\nbeside = [\"ci\"]",
            "files = [\"*.rs\"]\nnames = [\"x\"]\nknown = [{ names = [\"y\"], reason = \"\" }]",
            "files = [\"*.rs\"]\nnames = [\"x\"]\nother = 1",
        ] {
            assert!(check_snippet("names_in_text", cfg, &[]).is_err(), "{cfg}");
        }
        let cfg = "files = [\"*.txt\"]\nnames = [\"x\"]";
        assert_eq!(found_by(cfg, &[("a.txt", "")]).len(), 1);
        assert_eq!(found_by(cfg, &[]), [":0 `files` names no file to read"]);
    }
}
