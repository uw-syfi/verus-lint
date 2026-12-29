//! The comments of a source file, by the comment syntax of its language: Rust, C and C++ (kernel sources too), Python,
//! TOML, shell and YAML.
//!
//! It reads text, not a syntax tree, so it takes files no parser of this crate knows. A string is no comment, whatever it
//! holds. Two simplifications: in shell and YAML a string over several lines is not followed, and a line there that begins
//! with `#` is a comment even in a here-document; a Python string that stands alone as a statement is a comment, for that is
//! what a docstring is.

use std::ops::Range;

/// A line of comment text without its marker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommentLine {
    /// 1-based line.
    pub line: u32,
    /// What the comment says there, trimmed.
    pub text: String,
}

/// A source file taken apart: its comments, and the byte ranges of what is not code.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Parts {
    /// The comment lines, top to bottom.
    pub comments: Vec<CommentLine>,
    /// Where the comments stand in the text.
    pub comment_spans: Vec<Range<usize>>,
    /// Where the strings stand, without their quotes. In shell and YAML a string is not told from code.
    pub strings: Vec<Range<usize>>,
}

/// How a language writes comments.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Syntax {
    /// `//` and nested `/* */`.
    Rust,
    /// `//` and `/* */`.
    C,
    /// `#` and docstrings.
    Python,
    /// `#`.
    Toml,
    /// `#` at the start of a word, line by line.
    Shell,
}

fn syntax(path: &str) -> Option<Syntax> {
    let name = path.rsplit('/').next().unwrap_or(path);
    // A Rust source kept under another name, so that no crate compiles it.
    let name = name.strip_suffix(".rs.txt").map_or(name, |_| "x.rs");
    Some(match name.rsplit_once('.')?.1 {
        "rs" => Syntax::Rust,
        "c" | "cc" | "cpp" | "cu" | "cuh" | "h" | "hip" | "hpp" | "inl" => Syntax::C,
        "py" => Syntax::Python,
        "toml" => Syntax::Toml,
        "sh" | "yaml" | "yml" => Syntax::Shell,
        _ => return None,
    })
}

/// The comment lines of `source`, top to bottom, by the extension of `path`; `None` for a file of another kind.
#[must_use]
pub fn comment_lines(path: &str, source: &str) -> Option<Vec<CommentLine>> {
    Some(parts(path, source)?.comments)
}

/// The comments and the strings of `source`, by the extension of `path`; `None` for a file of another kind.
#[must_use]
pub fn parts(path: &str, source: &str) -> Option<Parts> {
    let mut r = Reader {
        src: source,
        at: 0,
        line: 1,
        out: Parts::default(),
    };
    match syntax(path)? {
        Syntax::Rust => r.slashes(true),
        Syntax::C => r.slashes(false),
        Syntax::Python => r.hashes(true),
        Syntax::Toml => r.hashes(false),
        Syntax::Shell => r.shell(),
    }
    Some(r.out)
}

struct Reader<'a> {
    src: &'a str,
    /// Byte offset, always at a character's start.
    at: usize,
    line: u32,
    out: Parts,
}

const fn in_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

impl<'a> Reader<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.at..]
    }

    fn byte(&self) -> Option<u8> {
        self.src.as_bytes().get(self.at).copied()
    }

    fn before(&self) -> Option<u8> {
        self.at.checked_sub(1).map(|i| self.src.as_bytes()[i])
    }

    /// Go past `n` bytes (up to a character's start), counting lines.
    fn skip(&mut self, n: usize) {
        let mut to = (self.at + n).min(self.src.len());
        while !self.src.is_char_boundary(to) {
            to += 1;
        }
        for b in &self.src.as_bytes()[self.at..to] {
            self.line += u32::from(*b == b'\n');
        }
        self.at = to;
    }

    /// Go past the next `end`, or to the file's end.
    fn skip_past(&mut self, end: &str) {
        let n = self.rest().find(end).unwrap_or_else(|| self.rest().len());
        self.out.strings.push(self.at..self.at + n);
        self.skip(n + end.len());
    }

    /// Go past a string that began before `at` and ends at `end`; `escapes`: a backslash hides the next character;
    /// `lines`: it may hold a line end.
    fn skip_string(&mut self, end: &str, escapes: bool, lines: bool) {
        let from = self.at;
        self.find_end(end, escapes, lines);
        let closed = self.src[from..self.at].ends_with(end);
        let to = self.at - if closed { end.len() } else { 0 };
        self.out.strings.push(from..to);
    }

    /// Go past the `end` of a string or character, as [`Self::skip_string`] says.
    fn find_end(&mut self, end: &str, escapes: bool, lines: bool) {
        while let Some(b) = self.byte() {
            if self.rest().starts_with(end) {
                self.skip(end.len());
                return;
            }
            if b == b'\\' && escapes {
                self.skip(2);
            } else if b == b'\n' && !lines {
                return;
            } else {
                self.skip(1);
            }
        }
    }

    /// Take the `n` bytes at `at` as comment text, line by line, without the characters of `marks` a line begins with.
    fn take(&mut self, n: usize, marks: &[char]) {
        let start = self.at;
        for (i, text) in (0..).zip(self.src[start..start + n].split('\n')) {
            let text = text.trim_start().trim_start_matches(marks).trim();
            self.out.comments.push(CommentLine {
                line: self.line + i,
                text: text.to_string(),
            });
        }
        self.out.comment_spans.push(start..start + n);
        self.skip(n);
    }

    fn to_line_end(&self) -> usize {
        self.rest().find('\n').unwrap_or_else(|| self.rest().len())
    }

    fn slashes(&mut self, is_rust: bool) {
        while let Some(b) = self.byte() {
            let rest = self.rest();
            if rest.starts_with("//") {
                let n = self.to_line_end();
                self.take(n, &['/', '!']);
            } else if rest.starts_with("/*") {
                let n = block_len(rest, is_rust);
                self.take(n, &['/', '*', '!']);
            } else if let Some((open, close)) = raw_string(rest, self.before(), is_rust) {
                self.skip(open);
                self.skip_past(&close);
            } else if b == b'"' {
                self.skip(1);
                self.skip_string("\"", true, is_rust);
            } else if b == b'\'' {
                // A character, else a lifetime or a digit separator.
                let mut next = rest[1..].chars();
                match next.next() {
                    Some('\\') => {
                        self.skip(3);
                        self.find_end("'", false, false);
                    }
                    Some(c) if next.next() == Some('\'') => self.skip(c.len_utf8() + 2),
                    _ => self.skip(1),
                }
            } else {
                self.skip(1);
            }
        }
    }

    fn hashes(&mut self, python: bool) {
        let mut open = 0usize; // brackets
        let mut starts = true; // only blanks before `at` on this line
        while let Some(b) = self.byte() {
            let rest = self.rest();
            match b {
                b'#' => {
                    let n = self.to_line_end();
                    self.take(n, &['#']);
                }
                b'"' | b'\'' => {
                    let one = if b == b'"' { "\"" } else { "'" };
                    let three = one.repeat(3);
                    let long = rest.starts_with(&three);
                    let quote = if long { three.as_str() } else { one };
                    let from = (self.at + quote.len(), self.line);
                    self.skip(quote.len());
                    self.skip_string(quote, python || b == b'"', long);
                    if python && starts && open == 0 {
                        let end = self.at.saturating_sub(quote.len()).max(from.0);
                        (self.at, self.line) = from;
                        self.out.strings.pop();
                        self.take(end - from.0, &[]);
                        self.skip(quote.len());
                    }
                    starts = false;
                }
                b'\n' => {
                    self.skip(1);
                    starts = true;
                }
                b' ' | b'\t' | b'\r' => self.skip(1),
                _ => {
                    match b {
                        b'(' | b'[' | b'{' => open += 1,
                        b')' | b']' | b'}' => open = open.saturating_sub(1),
                        _ => {}
                    }
                    // `r"""` at a line's start is a docstring as well.
                    let prefix = matches!(b, b'r' | b'R' | b'u' | b'U')
                        && rest[1..].starts_with(['"', '\'']);
                    starts &= prefix;
                    self.skip(1);
                }
            }
        }
    }

    fn shell(&mut self) {
        let mut next = 0;
        for (line, text) in (1..).zip(self.src.split('\n')) {
            let start = next;
            next += text.len() + 1;
            let at = if text.trim_start().starts_with('#') {
                text.find('#')
                    .filter(|_| !(line == 1 && text.starts_with("#!")))
            } else {
                let open = |t: &str| t.matches('"').count() % 2 + t.matches('\'').count() % 2 > 0;
                let marks = text.match_indices(" #").map(|(i, _)| i + 1);
                marks.into_iter().find(|&i| !open(&text[..i]))
            };
            if let Some(i) = at {
                self.out.comment_spans.push(start + i..start + text.len());
                self.out.comments.push(CommentLine {
                    line,
                    text: text[i..].trim_start_matches('#').trim().to_string(),
                });
            }
        }
    }
}

/// The length of the block comment `rest` begins with; an open one goes to the end.
fn block_len(rest: &str, nested: bool) -> usize {
    let mut depth = 1;
    let mut i = 2;
    let b = rest.as_bytes();
    while i < b.len() {
        if b[i..].starts_with(b"*/") {
            depth -= 1;
            i += 2;
            if depth == 0 {
                return i;
            }
        } else if nested && b[i..].starts_with(b"/*") {
            depth += 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    b.len()
}

/// Whether a raw string begins at `rest`: the length of its opening and what closes it.
fn raw_string(rest: &str, before: Option<u8>, is_rust: bool) -> Option<(usize, String)> {
    let b = rest.as_bytes();
    if is_rust {
        // `r"`, `r#"`, `br"`, `cr"`: the letter before may belong to the prefix.
        if b.first() != Some(&b'r')
            || before.is_some_and(|p| in_word(p) && !matches!(p, b'b' | b'c'))
        {
            return None;
        }
        let marks = b[1..].iter().take_while(|&&c| c == b'#').count();
        return (b.get(1 + marks) == Some(&b'"'))
            .then(|| (marks + 2, format!("\"{}", "#".repeat(marks))));
    }
    // C++: `R"name(` .. `)name"`.
    let name = rest.strip_prefix("R\"")?.split_once('(')?.0;
    (name.len() <= 16 && !name.contains([' ', '"', '\\', '\n']))
        .then(|| (name.len() + 3, format!("){name}\"")))
}

#[cfg(test)]
mod tests {
    use super::{comment_lines, parts};

    /// The comments and the strings of `src`, each list as one text.
    fn no_code(path: &str, src: &str) -> (String, String) {
        let got = parts(path, src).unwrap();
        let cut = |v: &[std::ops::Range<usize>]| {
            let all: Vec<&str> = v.iter().map(|r| &src[r.clone()]).collect();
            all.join("|")
        };
        (cut(&got.comment_spans), cut(&got.strings))
    }

    #[test]
    fn what_is_no_code_has_its_place() {
        for (path, src, comments, strings) in [
            (
                "a.rs",
                "f(\"a\\\"b\", r#\"c\"#, '\\n'); // d\n/* e */ g(\"\")",
                "// d|/* e */",
                "a\\\"b|c|",
            ),
            (
                "a.py",
                "\"\"\"doc\"\"\"\nx = 'a'  # b\ny = '''c\nd'''\n",
                "doc|# b",
                "a|c\nd",
            ),
            ("a.sh", "#!/bin/sh\nx=1 # é\n  # b", "# é|# b", ""),
            ("a.py", "x = 'open", "", "open"),
        ] {
            let want = (comments.to_string(), strings.to_string());
            assert_eq!(no_code(path, src), want, "{path}");
        }
    }

    fn read(path: &str, src: &str) -> Vec<(u32, String)> {
        let lines = comment_lines(path, src).unwrap();
        lines.into_iter().map(|c| (c.line, c.text)).collect()
    }

    fn want(lines: &[(u32, &str)]) -> Vec<(u32, String)> {
        lines.iter().map(|(l, t)| (*l, (*t).to_string())).collect()
    }

    #[test]
    fn rust() {
        let src = "//! top\nfn f<'a>(c: &'a u8) { // one\n let s = \"// no\\\" // no\"; let r = r#\"// \" no\"#;\n\
                   let q = ['\"', '\\'', '/', 'é']; /* two\n * /* deep */ three */ let b = br\"// no\\\"; /// four\n}\n";
        let all = want(&[
            (1, "top"),
            (2, "one"),
            (4, "two"),
            (5, "deep */ three */"),
            (5, "four"),
        ]);
        let got = read("a.rs", src);
        assert_eq!(got.len(), all.len(), "{got:?}");
        assert_eq!((&got[..3], &got[4]), (&all[..3], &all[4]));
        assert!(got[3].1.contains("three"));
        assert_eq!(read("a.rs.txt", src), got);
    }

    #[test]
    fn c_and_kernel_sources() {
        let src = "#include \"a//b.h\"\nint n = 1'000; // one\nauto s = R\"x(// no \" )\" // no)x\"; /* two /* */ int m; // three\n";
        for p in ["a.cu", "a.cuh", "a.h", "a.hpp", "a.hip", "a.c", "a.cpp"] {
            let got = read(p, src);
            assert_eq!(got[0], (2, "one".to_string()), "{p}");
            assert_eq!((got.len(), got[2].1.as_str()), (3, "three"), "{p}");
        }
    }

    #[test]
    fn python() {
        let src = "#!/usr/bin/env python3\n\"\"\"Doc\nmore\"\"\"\nX = \"\"\"\n# no\n\"\"\"\ndef f():\n    r'''raw doc'''\n    \
                   return g(\n        '''no doc''', '# no')  # yes\n    'one line'\n";
        let got = read("a.py", src);
        let all = want(&[
            (1, "!/usr/bin/env python3"),
            (2, "Doc"),
            (3, "more"),
            (8, "raw doc"),
            (10, "yes"),
            (11, "one line"),
        ]);
        assert_eq!(got, all);
    }

    #[test]
    fn toml_and_shell() {
        let toml = "# one\na = \"# no\"  # two\nb = '''\n# no\n'''\nc = 'C:\\' # three\n";
        assert_eq!(
            read("a.toml", toml),
            want(&[(1, "one"), (2, "two"), (6, "three")])
        );
        let shell = "#!/bin/sh\n# it's one\nx=${y#z}; n=$# # two\necho \"a # no\" 'b # no'\n";
        assert_eq!(read("a.sh", shell), want(&[(2, "it's one"), (3, "two")]));
        assert_eq!(read("a.yml", "a: 1 # one\n"), want(&[(1, "one")]));
        assert_eq!(comment_lines("a.md", "# head\n"), None);
    }

    #[test]
    fn an_open_string_or_comment_ends_with_the_file() {
        for (p, s) in [
            ("a.rs", "\"é"),
            ("a.rs", "/* é"),
            ("a.rs", "'\\"),
            ("a.py", "\"\"\"é"),
            ("a.py", "\""),
            ("a.c", "R\"x(é"),
        ] {
            assert!(comment_lines(p, s).is_some());
        }
    }
}
