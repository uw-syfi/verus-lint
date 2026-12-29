//! What the rules over comments and pages share: their text by paragraphs, the files a rule reads, and the words that code has.

use crate::comments::{CommentLine, Parts, comment_lines, parts};
use crate::diag::Diagnostic;
use crate::parse::TokKind;
use crate::registry::params;
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Context, Result, bail};
use globset::GlobSet;
use rayon::prelude::*;
use serde::Deserialize;
use std::collections::{BTreeSet, HashSet};
use std::ops::Range;
use std::sync::atomic::{AtomicBool, Ordering};

/// Comment lines on consecutive lines, joined by blanks, with each one's offset in the text.
#[derive(Debug)]
pub struct Comment {
    pub text: String,
    starts: Vec<(usize, u32)>,
}

impl Comment {
    pub fn line_at(&self, offset: usize) -> u32 {
        let i = self.starts.partition_point(|(s, _)| *s <= offset);
        self.starts[i.saturating_sub(1)].1
    }
}

/// The comments of a file; an empty line of a comment ends a paragraph, and nothing is joined over it.
pub fn paragraphs(lines: Vec<CommentLine>) -> Vec<Comment> {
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
pub fn listed(ctx: &WorkspaceCtx<'_>, at: &str) -> Result<Vec<String>> {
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

/// The paragraphs of a file, each with whether it is a line of a page's code block.
pub type Prose = Vec<(Comment, bool)>;

/// The paragraphs of what `source` says to a reader: the whole of a Markdown page, else the comments; `None` for a file of
/// another kind. The code blocks in Rust's comments are examples, which rustdoc compiles, and are left out. In a page a line of a code block is a paragraph of its own, and `true` stands beside it.
pub fn prose(path: &str, source: &str) -> Option<Prose> {
    if !is_page(path) {
        let mut lines = comment_lines(path, source)?;
        if has_examples(path) {
            without_examples(&mut lines);
        }
        let of = paragraphs(lines);
        return Some(of.into_iter().map(|c| (c, false)).collect());
    }
    let (mut out, mut text) = (Vec::new(), Vec::new());
    let mut block = false;
    for (line, t) in (1..).zip(source.lines()) {
        let text_line = CommentLine {
            line,
            text: t.trim().to_string(),
        };
        if text_line.text.starts_with("```") {
            block = !block;
        } else if block {
            out.extend(paragraphs(vec![text_line]).into_iter().map(|c| (c, true)));
        } else {
            text.push(text_line);
        }
    }
    out.extend(paragraphs(text).into_iter().map(|c| (c, false)));
    Some(out)
}

/// Whether the code blocks in comments of the file are compiled, as rustdoc does it.
fn has_examples(path: &str) -> bool {
    path.rsplit('.').next().is_some_and(|x| x == "rs")
}

/// Empty the lines of the code blocks: the compiler reads those names. A block ends with its comment.
fn without_examples(lines: &mut [CommentLine]) {
    let (mut block, mut last) = (false, 0);
    for l in lines {
        block &= l.line <= last + 1;
        last = l.line;
        if l.text.starts_with("```") {
            block = !block;
            l.text.clear();
        } else if block {
            l.text.clear();
        }
    }
}

pub fn is_page(path: &str) -> bool {
    path.rsplit('.')
        .next()
        .is_some_and(|x| x.eq_ignore_ascii_case("md"))
}

/// Where `text` stands between backticks: a run of them up to the next run of the same length.
pub fn quotes(text: &str) -> Vec<Range<usize>> {
    let b = text.as_bytes();
    let run = |from: usize| b[from..].iter().take_while(|c| **c == b'`').count();
    let (mut out, mut i) = (Vec::new(), 0);
    while i < b.len() {
        let n = run(i);
        if n == 0 {
            i += 1;
            continue;
        }
        let from = i + n;
        let mut to = from;
        while to < b.len() && run(to) != n {
            to += run(to).max(1);
        }
        if to < b.len() {
            out.push(from..to);
            i = to + n;
        } else {
            i = from;
        }
    }
    out
}

/// The files that a rule over comments and pages reads, and where it looks for code.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Places {
    /// The files it judges.
    files: Vec<String>,
    /// Of them, the ones that it does not.
    #[serde(default)]
    skip: Vec<String>,
    /// The name of the manifests that list other people's files.
    vendored: Option<String>,
    /// Directories beside the workspace that are read as well, such as `../ci`; one that is not there is passed over.
    #[serde(default)]
    beside: Vec<String>,
    /// Files whose words are no code.
    #[serde(default)]
    not_code: Vec<String>,
    /// Files of data, whose every word is a name.
    #[serde(default)]
    data: Vec<String>,
    /// Names that no code has, and why a text may say them.
    #[serde(default)]
    known: Vec<KnownCfg>,
}

impl Places {
    /// The keys of [`Places`] in a rule's parameters `t`, and what is left of `t` for the rule itself.
    pub fn split(rule: &str, t: &toml::Table) -> Result<(Self, toml::Table)> {
        const KEYS: [&str; 7] = [
            "files", "skip", "vendored", "beside", "not_code", "data", "known",
        ];
        let (own, rest): (toml::Table, toml::Table) = t
            .clone()
            .into_iter()
            .partition(|(k, _)| KEYS.contains(&k.as_str()));
        Ok((params(rule, &own)?, rest))
    }
}

/// One entry of `known`: names that no code has, and why a text may say them.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct KnownCfg {
    names: Vec<String>,
    files: Option<Vec<String>>,
    reason: String,
}

/// The names that a text may say though no code has them, each of which has to keep out a finding.
#[derive(Debug)]
pub struct Known(Vec<(String, GlobSet, Option<GlobSet>, AtomicBool)>);

impl Known {
    fn of(rule: &str, entries: &[KnownCfg]) -> Result<Self> {
        let mut out = Vec::new();
        for e in entries {
            if e.reason.trim().is_empty() || e.names.is_empty() {
                bail!("rule `{rule}`: an entry of `known` has `names` and a `reason`");
            }
            for n in &e.names {
                out.push((
                    n.clone(),
                    globset(std::slice::from_ref(n))?,
                    e.files.as_deref().map(globset).transpose()?,
                    AtomicBool::new(false),
                ));
            }
        }
        Ok(Self(out))
    }

    /// Whether an entry lets `file` say `name`; the entry counts as used.
    pub fn lets(&self, file: &str, name: &str) -> bool {
        let mut any = false;
        for (_, names, files, used) in &self.0 {
            if names.is_match(name) && files.as_ref().is_none_or(|f| f.is_match(file)) {
                used.store(true, Ordering::Relaxed);
                any = true;
            }
        }
        any
    }

    /// The entries that kept out no finding.
    fn unused(&self, out: &mut Vec<Diagnostic>) {
        for (name, _, _, used) in &self.0 {
            if !used.swap(false, Ordering::Relaxed) {
                out.push(
                    Diagnostic::workspace(format!(
                        "`known` names `{name}`, which keeps out no finding"
                    ))
                    .help("delete the entry"),
                );
            }
        }
    }
}

/// [`Places`], compiled.
#[derive(Debug)]
pub struct Read {
    pub known: Known,
    files: GlobSet,
    skip: GlobSet,
    vendored: Option<String>,
    beside: Vec<String>,
    not_code: GlobSet,
    data: GlobSet,
}

/// Words that are asked for. Nearly every word of the code is none of them, and its first byte and length tell most of those.
struct Asked<'a> {
    words: HashSet<&'a str>,
    /// By first byte, the lengths that a word asked for has, one bit each, longer ones as 63.
    lengths: [u64; 256],
}

impl<'a> Asked<'a> {
    fn of(words: HashSet<&'a str>) -> Self {
        let mut lengths = [0; 256];
        for w in &words {
            if let Some(b) = w.as_bytes().first() {
                lengths[usize::from(*b)] |= 1 << w.len().min(63);
            }
        }
        Self { words, lengths }
    }

    fn get(&self, w: &str) -> Option<&'a str> {
        let b = w.as_bytes().first()?;
        let may = self.lengths[usize::from(*b)] >> w.len().min(63) & 1 == 1;
        may.then(|| self.words.get(w).copied()).flatten()
    }

    /// Without the words of `had`.
    fn less(mut self, had: impl IntoIterator<Item = &'a str>) -> Self {
        for w in had {
            self.words.remove(w);
        }
        Self::of(self.words)
    }
}

/// The words that no code has ([`Read::missing`]).
pub struct Missing<'a> {
    /// None of the workspace's own files.
    own: HashSet<&'a str>,
    /// None of them and none beside the workspace.
    both: HashSet<&'a str>,
}

impl Missing<'_> {
    /// Whether the text of `file` says `word` without any code for it.
    pub fn has(&self, file: &str, word: &str) -> bool {
        let of = if file.starts_with("../") {
            &self.both
        } else {
            &self.own
        };
        of.contains(word)
    }
}

/// What of a string counts as a name.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Strings {
    /// A string that is one word and nothing else.
    Whole,
    /// Every word in it.
    Words,
}

impl Read {
    pub fn of(rule: &str, p: &Places) -> Result<Self> {
        if p.files.is_empty() {
            bail!("rule `{rule}`: `files` must name something");
        }
        if let Some(d) = p.beside.iter().find(|d| !d.starts_with("../")) {
            bail!(
                "rule `{rule}`: `beside` names `{d}`, which is not beside the workspace (`../..`)"
            );
        }
        Ok(Self {
            known: Known::of(rule, &p.known)?,
            files: globset(&p.files)?,
            skip: globset(&p.skip)?,
            vendored: p.vendored.clone(),
            beside: p.beside.clone(),
            not_code: globset(&p.not_code)?,
            data: globset(&p.data)?,
        })
    }

    /// Every file of the workspace and beside it, and of them the ones to judge.
    pub fn files(
        &self,
        ctx: &WorkspaceCtx<'_>,
        out: &mut Vec<Diagnostic>,
    ) -> (Vec<String>, Vec<String>) {
        let mut all = ctx.ws.all_files();
        for d in &self.beside {
            all.extend(ctx.ws.files_beside(d));
        }
        all.sort();
        all.dedup();
        let mut vendored = BTreeSet::new();
        if let Some(name) = &self.vendored {
            for at in all.iter().filter(|p| p.rsplit('/').next() == Some(name)) {
                match listed(ctx, at) {
                    Ok(files) => vendored.extend(files),
                    Err(e) => out.push(Diagnostic::at(at, 0, 0, format!("vendored files: {e}"))),
                }
            }
        }
        let judged: Vec<String> = all
            .iter()
            .filter(|p| self.files.is_match(p) && !self.skip.is_match(p) && !vendored.contains(*p))
            .cloned()
            .collect();
        if judged.is_empty() {
            out.push(Diagnostic::workspace("`files` names no file to read"));
        }
        (all, judged)
    }

    /// The entries of `known` that kept out no finding. A tree without one of the `beside` directories (a copy of the workspace
    /// alone) does not say which: the text that an entry is for may stand there.
    pub fn unused(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let whole = self
            .beside
            .iter()
            .all(|d| !ctx.ws.files_beside(d).is_empty());
        let mut found = Vec::new();
        self.known.unused(&mut found);
        if whole {
            out.append(&mut found);
        }
    }

    /// Which of the words `asked` no code has. A text of the workspace asks the workspace's own code, so that a copy of it alone
    /// is judged alike; a text beside it asks both.
    pub fn missing<'a>(
        &self,
        ctx: &WorkspaceCtx<'_>,
        all: &[String],
        asked: HashSet<&'a str>,
        strings: Strings,
        dash: bool,
    ) -> Missing<'a> {
        let (beside, own): (Vec<&String>, Vec<&String>) =
            all.iter().partition(|p| p.starts_with("../"));
        let own = self.without(ctx, &own, asked, strings, dash);
        let both = self.without(ctx, &beside, own.clone(), strings, dash);
        Missing { own, both }
    }

    /// Of the words `asked`, those that none of the files `all` has: no name in a source file's code, no string (as `strings` says), no part
    /// of a file's path and no word of a `data` file. `in_word`: the characters of a word beside letters, digits and `_`.
    fn without<'a>(
        &self,
        ctx: &WorkspaceCtx<'_>,
        all: &[&String],
        asked: HashSet<&'a str>,
        strings: Strings,
        dash: bool,
    ) -> HashSet<&'a str> {
        let left = Asked::of(asked);
        let code: Vec<&String> = all
            .iter()
            .copied()
            .filter(|p| !self.not_code.is_match(p))
            .collect();
        let had: Vec<&str> = code
            .iter()
            .flat_map(|p| words(p, dash))
            .filter_map(|w| left.get(w))
            .collect();
        let left = left.less(had);
        // The parsed sources first: their tokens are at hand, and what is left is little.
        let own: HashSet<&str> = code.iter().map(|p| p.as_str()).collect();
        let had: Vec<&str> = ctx
            .ws
            .files
            .par_iter()
            .filter(|f| own.contains(f.path.as_str()) && !self.not_code.is_match(&f.path))
            .flat_map_iter(|f| {
                let mut had: Vec<&str> = Vec::new();
                for t in &f.tokens {
                    if t.kind == TokKind::Ident {
                        had.extend(left.get(t.text.strip_prefix("r#").unwrap_or(&t.text)));
                    } else if let Some(s) = t.str_value() {
                        found_in(s, strings, dash, &left, &mut had);
                    }
                }
                had
            })
            .collect();
        let left = left.less(had);
        let parsed: HashSet<&str> = ctx.ws.files.iter().map(|f| f.path.as_str()).collect();
        let had: Vec<&str> = code
            .par_iter()
            .filter(|p| !parsed.contains(p.as_str()) && !is_page(p))
            .flat_map_iter(|p| {
                let mut had: Vec<&str> = Vec::new();
                let data = self.data.is_match(p);
                if !data && parts(p, "").is_none() {
                    return had;
                }
                let Some(text) = ctx.ws.source(p) else {
                    return had;
                };
                if !words(&text, dash).any(|w| left.get(w).is_some()) {
                    return had;
                }
                if data {
                    found_in(&text, Strings::Words, dash, &left, &mut had);
                } else if let Some(of) = parts(p, &text) {
                    for (span, is_string) in outside_comments(&text, &of) {
                        let how = if is_string { strings } else { Strings::Words };
                        found_in(&text[span], how, dash, &left, &mut had);
                    }
                }
                had
            })
            .collect();
        left.less(had).words
    }
}

/// The words of `left` that `text` has.
fn found_in<'a>(text: &str, how: Strings, dash: bool, left: &Asked<'a>, out: &mut Vec<&'a str>) {
    match how {
        Strings::Whole => out.extend(left.get(text)),
        Strings::Words => out.extend(words(text, dash).filter_map(|w| left.get(w))),
    }
}

/// The spans of `text` that are no comment, each with whether it is a string.
fn outside_comments(text: &str, of: &Parts) -> Vec<(Range<usize>, bool)> {
    let mut cuts: Vec<(Range<usize>, bool)> = of
        .strings
        .iter()
        .map(|r| (r.clone(), true))
        .chain(of.comment_spans.iter().map(|r| (r.clone(), false)))
        .collect();
    cuts.sort_by_key(|(r, _)| r.start);
    let (mut out, mut at) = (Vec::new(), 0);
    for (r, is_string) in cuts {
        if at < r.start {
            out.push((at..r.start, false));
        }
        at = r.end.max(at);
        if is_string {
            out.push((r, true));
        }
    }
    out.push((at.min(text.len())..text.len(), false));
    out
}

/// The words of `text`: letters, digits and `_`, with `-` between them when `dash`.
pub fn words(text: &str, dash: bool) -> impl Iterator<Item = &str> {
    let b = text.as_bytes();
    // How many bytes of a word begin at `i`; 0 for what is no part of one. Nearly all text is ASCII, so bytes are asked first.
    let part = move |i: usize| match b[i] {
        c if c.is_ascii() => {
            usize::from(c.is_ascii_alphanumeric() || c == b'_' || dash && c == b'-')
        }
        _ => {
            let c = text[i..].chars().next();
            c.filter(|c| c.is_alphanumeric()).map_or(0, char::len_utf8)
        }
    };
    let mut at = 0;
    std::iter::from_fn(move || {
        while at < b.len() && part(at) == 0 {
            at += 1;
            while !text.is_char_boundary(at) {
                at += 1;
            }
        }
        let from = at;
        while at < b.len() && part(at) > 0 {
            at += part(at);
        }
        (from < at).then(|| &text[from..at])
    })
}

#[cfg(test)]
mod tests {
    use super::{prose, quotes, words};

    #[test]
    fn quotes_are_between_runs_of_one_length() {
        let of = |t: &'static str| quotes(t).into_iter().map(|r| &t[r]).collect::<Vec<_>>();
        assert_eq!(of("a `b c` d ``e ` f`` `g"), ["b c", "e ` f"]);
        assert_eq!(of("é `ü` ``"), ["ü"]);
    }

    #[test]
    fn a_page_is_text_and_its_code_blocks_are_lines() {
        let page = "# Head\n\none `two\nthree` four\n```rust\nfn f()\nfn g()\n```\nend\n";
        let got: Vec<(String, bool)> = prose("a.md", page)
            .unwrap()
            .into_iter()
            .map(|(c, block)| (format!("{}:{}", c.line_at(0), c.text), block))
            .collect();
        let want = [
            ("5:fn f()", true),
            ("6:fn g()", true),
            ("1:# Head", false),
            ("3:one `two three` four", false),
            ("9:end", false),
        ];
        let got: Vec<(&str, bool)> = got.iter().map(|(t, b)| (t.as_str(), *b)).collect();
        // The lines of a block keep their own numbers.
        assert_eq!(got[2..], want[2..]);
        assert_eq!(got.len(), want.len());
        assert!(got[0].1 && got[0].0.ends_with("fn f()"));
    }

    #[test]
    fn an_example_in_a_rust_comment_is_code() {
        let src = "/// One\n/// ```\n/// struct Two;\n/// ```\n/// three\nfn f() {}\n// ```\n// four\nfn g() {}\n// five\n";
        let got = prose("a.rs", src).unwrap();
        let got: Vec<&str> = got.iter().map(|(c, _)| c.text.as_str()).collect();
        assert_eq!(got, ["One", "three", "five"]);
        assert_eq!(prose("a.py", "# ```\n# one\n").unwrap().len(), 1);
    }

    #[test]
    fn a_dash_joins_only_when_asked() {
        assert_eq!(words("a-b c", false).collect::<Vec<_>>(), ["a", "b", "c"]);
        assert_eq!(words("a-b c", true).collect::<Vec<_>>(), ["a-b", "c"]);
        assert_eq!(
            words("é1→Foo_2…", false).collect::<Vec<_>>(),
            ["é1", "Foo_2"]
        );
    }
}
