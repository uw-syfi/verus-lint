//! `comment_text`: comments hold no text of the given forms, in source files of any language.
//!
//! A comment explains the code to somebody who has only the code. A number of a work list or of a paper that the reader does
//! not have explains nothing, and nothing says when it goes stale. Each entry of `forbid` is one such form.
//!
//! Every file of the workspace directory that `files` matches and `skip` does not is read, in a crate or not, by the comment
//! syntax of its extension ([`crate::comments`]). A file of an extension with none is an error of the globs, reported once a
//! file. `vendored` names the manifests that list other people's files: beside each, the `path` of every `[[file]]` is not
//! read. Lines of one comment are joined by a blank before a pattern is tried, so a form broken over two lines is found.
//!
//! * `forbid`: tables `{ pattern, allow, help }`. A finding is a match of the regex `pattern` (its first group, when it has
//!   one) that lies in no match of an `allow` regex over the same comment; text that two entries match is one finding, of the
//!   first;
//! * `counts`, as for every rule, holds a file at so many findings, a number that only falls.
//!
//! The instance's `include` and `exclude` choose Rust files of crates and say nothing here. Test code of a crate is judged
//! with `tests = true`; a file of no crate is always judged.
//!
//! ```toml
//! [ast.rules.comments-name-no-work-record]
//! kind = "comment_text"
//! tests = true
//! files = ["**/*.rs", "**/*.py", "**/*.sh"]
//! vendored = "UPSTREAM.toml"
//! [[ast.rules.comments-name-no-work-record.forbid]]
//! pattern = '(?:^|[^\w/&])(#\d{4,5})\b'
//! allow = ['\bvLLM #\d+']
//! help = "say the reason itself"
//! ```

use crate::comments::{CommentLine, comment_lines};
use crate::diag::Diagnostic;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Context, Result, bail};
use globset::GlobSet;
use rayon::prelude::*;
use regex::Regex;
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "comment_text";
/// One-line summary.
pub const SUMMARY: &str =
    "comments of source files in any language hold no text of the given forms";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    files: Vec<String>,
    #[serde(default)]
    skip: Vec<String>,
    vendored: Option<String>,
    forbid: Vec<FormCfg>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FormCfg {
    pattern: String,
    #[serde(default)]
    allow: Vec<String>,
    help: String,
}

struct Form {
    pattern: Regex,
    allow: Vec<Regex>,
    help: String,
}

struct Rule {
    files: GlobSet,
    skip: GlobSet,
    vendored: Option<String>,
    forbid: Vec<Form>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty `files` or `forbid`, a bad glob or regex, or a `pattern` that matches nothing
/// at all as text.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.files.is_empty() || p.forbid.is_empty() {
        bail!("rule `{ID}`: `files` and `forbid` must each name something");
    }
    let regex = |r: &String| Regex::new(r).with_context(|| format!("rule `{ID}`: bad regex `{r}`"));
    let form = |f: FormCfg| -> Result<Form> {
        let pattern = regex(&f.pattern)?;
        if pattern.is_match("") {
            bail!("rule `{ID}`: `{}` matches the empty text", f.pattern);
        }
        Ok(Form {
            pattern,
            allow: f.allow.iter().map(regex).collect::<Result<_>>()?,
            help: f.help,
        })
    };
    Ok(Box::new(Rule {
        files: globset(&p.files)?,
        skip: globset(&p.skip)?,
        vendored: p.vendored,
        forbid: p.forbid.into_iter().map(form).collect::<Result<_>>()?,
    }))
}

/// Comment lines on consecutive lines, joined by blanks, with each one's offset in the text.
struct Comment {
    text: String,
    starts: Vec<(usize, u32)>,
}

impl Comment {
    fn line_at(&self, offset: usize) -> u32 {
        let i = self.starts.partition_point(|(s, _)| *s <= offset);
        self.starts[i.saturating_sub(1)].1
    }
}

/// The comments of a file; an empty line of a comment ends a paragraph, and nothing is joined over it.
fn paragraphs(lines: Vec<CommentLine>) -> Vec<Comment> {
    let mut out: Vec<Comment> = Vec::new();
    let mut last = 0;
    for l in lines.into_iter().filter(|l| !l.text.is_empty()) {
        match out.last_mut().filter(|_| l.line <= last + 1) {
            Some(c) => {
                c.text.push(' ');
                c.starts.push((c.text.len(), l.line));
                c.text.push_str(&l.text);
            }
            None => out.push(Comment {
                starts: vec![(0, l.line)],
                text: l.text,
            }),
        }
        last = l.line;
    }
    out
}

/// The files that the manifest at `at` lists as other people's, workspace-relative.
fn listed(ctx: &WorkspaceCtx<'_>, at: &str) -> Result<Vec<String>> {
    let text = ctx.read(at).context("cannot be read")?;
    let doc: toml::Table = toml::from_str(&text)?;
    let dir = at.rsplit_once('/').map_or("", |(d, _)| d);
    let files = doc.get("file").and_then(toml::Value::as_array);
    files
        .into_iter()
        .flatten()
        .map(|f| {
            let path = f.get("path").and_then(toml::Value::as_str);
            let path = path.context("a `[[file]]` has no `path`")?;
            Ok(if dir.is_empty() {
                path.to_string()
            } else {
                format!("{dir}/{path}")
            })
        })
        .collect()
}

impl Rule {
    fn check(&self, path: &str, source: &str) -> Vec<Diagnostic> {
        let Some(lines) = comment_lines(path, source) else {
            let message = "`files` names it, and the rule knows no comments of this kind of file";
            return vec![Diagnostic::at(path, 0, 0, message)];
        };
        let mut out = Vec::new();
        for c in paragraphs(lines) {
            let mut said: Vec<std::ops::Range<usize>> = Vec::new();
            for form in &self.forbid {
                let mut allowed: Option<Vec<regex::Match<'_>>> = None;
                for m in form.pattern.captures_iter(&c.text) {
                    let Some(m) = m.get(1).or_else(|| m.get(0)) else {
                        continue;
                    };
                    let spans = allowed.get_or_insert_with(|| {
                        form.allow
                            .iter()
                            .flat_map(|a| a.find_iter(&c.text))
                            .collect()
                    });
                    if spans
                        .iter()
                        .any(|a| a.start() <= m.start() && m.end() <= a.end())
                    {
                        continue;
                    }
                    if said.iter().any(|s| s.start < m.end() && m.start() < s.end) {
                        continue;
                    }
                    said.push(m.range());
                    let message = format!("a comment says `{}`", m.as_str());
                    out.push(
                        Diagnostic::at(path, c.line_at(m.start()), 0, message)
                            .help(form.help.clone()),
                    );
                }
            }
        }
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
        let all = ctx.ws.all_files();
        let mut vendored = BTreeSet::new();
        if let Some(name) = &self.vendored {
            for at in all.iter().filter(|p| p.rsplit('/').next() == Some(name)) {
                match listed(ctx, at) {
                    Ok(files) => vendored.extend(files),
                    Err(e) => out.push(Diagnostic::at(at, 0, 0, format!("vendored files: {e}"))),
                }
            }
        }
        let read: Vec<&String> = all
            .iter()
            .filter(|p| self.files.is_match(p) && !self.skip.is_match(p) && !vendored.contains(*p))
            .collect();
        if read.is_empty() {
            out.push(Diagnostic::workspace("`files` names no file to read"));
        }
        out.par_extend(
            read.into_par_iter()
                .flat_map_iter(|p| match ctx.ws.source(p) {
                    Some(text) => self.check(p, &text),
                    None => vec![Diagnostic::at(p, 0, 0, "cannot read it")],
                }),
        );
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = r#"
tests = true
files = ["**/*.rs", "**/*.py", "**/*.cu", "**/*.toml"]
skip = ["made/**"]
vendored = "UPSTREAM.toml"
[[forbid]]
pattern = '(?:^|[^\w/&])(#\d{4,5})\b'
allow = ['\bvLLM #\d+']
help = "say the reason"
[[forbid]]
pattern = '\bsection \d+'
help = "name the page"
"#;

    fn found(files: &[(&str, &str)]) -> Vec<String> {
        let d = check_snippet("comment_text", CFG, files).unwrap();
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
    fn each_form_in_each_language_in_a_crate_or_not() {
        let got = found(&[
            ("a/src/lib.rs", "// since #12345\nfn f() {}\n"),
            ("a/src/tests.rs", "/* x */ // (#12345)\n"),
            ("tools/t.py", "\"\"\"As #12345 did.\"\"\"\n"),
            ("k/a.cu", "int a; // see section 3\n"),
            ("c.toml", "# #12345, #12346\n"),
        ]);
        let want = [
            "a/src/lib.rs:1 a comment says `#12345`",
            "a/src/tests.rs:1 a comment says `#12345`",
            "c.toml:1 a comment says `#12345`",
            "c.toml:1 a comment says `#12346`",
            "k/a.cu:1 a comment says `section 3`",
            "tools/t.py:1 a comment says `#12345`",
        ];
        assert_eq!(got, want);
    }

    #[test]
    fn text_that_two_forms_match_is_one_finding() {
        let cfg = "files = [\"*.py\"]\nforbid = [{ pattern = \"a b\", help = \"1\" }, { pattern = \"b\", help = \"2\" }]";
        let d = check_snippet("comment_text", cfg, &[("a.py", "# a b, b\n")]).unwrap();
        let helps: Vec<_> = d.iter().filter_map(|d| d.help.as_deref()).collect();
        assert_eq!(helps, ["1", "2"]);
    }

    #[test]
    fn a_form_over_two_lines_is_found_on_its_first() {
        let got = found(&[(
            "a.py",
            "x = 1\n# the page, section\n# 3 says so\n# section\n\n# 4 more\n",
        )]);
        assert_eq!(got, ["a.py:2 a comment says `section 3`"]);
    }

    #[test]
    fn what_is_no_comment_or_allowed_or_not_ours_passes() {
        let got = found(&[
            (
                "a/src/lib.rs",
                "const A: &str = \"#12345\"; // vLLM #12345, a/b#12345, #12 and #123456\n",
            ),
            ("a.py", "X = '''\n# #12345\n'''\n"),
            ("made/a.py", "# #12345\n"),
            ("v/UPSTREAM.toml", "[[file]]\npath = \"b/k.cu\"\n"),
            ("v/b/k.cu", "// #12345\n"),
            ("notes.md", "# #12345\n"),
        ]);
        assert_eq!(got, Vec::<String>::new());
    }

    #[test]
    fn a_vendored_list_that_does_not_read_is_found() {
        let got = found(&[("v/UPSTREAM.toml", "[[file]]\nname = 1\n")]);
        assert_eq!(
            got,
            ["v/UPSTREAM.toml:0 vendored files: a `[[file]]` has no `path`"]
        );
    }

    #[test]
    fn globs_that_name_nothing_or_an_unknown_kind_of_file_are_found() {
        assert_eq!(found(&[("a.md", "")]), [":0 `files` names no file to read"]);
        let cfg = "files = [\"*.md\"]\nforbid = [{ pattern = \"x\", help = \"\" }]";
        let d = check_snippet("comment_text", cfg, &[("a.md", "")]).unwrap();
        assert_eq!(d.len(), 1);
    }

    #[test]
    fn counts_hold_a_file_of_any_language() {
        let cfg = format!("{}\n[counts]\n\"a.py\" = 1\n", CFG);
        let run = |t: &str| {
            check_snippet("comment_text", &cfg, &[("a.py", t)])
                .unwrap()
                .len()
        };
        assert_eq!(
            (run("# #12345\n"), run("# #12345 #12346\n"), run("# x\n")),
            (0, 2, 1)
        );
    }

    #[test]
    fn bad_parameters_are_errors() {
        for cfg in [
            "files = []\nforbid = [{ pattern = \"x\", help = \"\" }]",
            "files = [\"*.rs\"]\nforbid = []",
            "files = [\"*.rs\"]\nforbid = [{ pattern = \"(\", help = \"\" }]",
            "files = [\"*.rs\"]\nforbid = [{ pattern = \"x*\", help = \"\" }]",
        ] {
            assert!(check_snippet("comment_text", cfg, &[]).is_err(), "{cfg}");
        }
    }
}
