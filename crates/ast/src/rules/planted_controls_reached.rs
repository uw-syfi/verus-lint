//! `planted_controls_reached`: an exec function a planted negative control guards is run by code
//! outside tests.
//!
//! A planted control (a cargo feature such as `mut-<name>` that plants a defect, run by
//! uw-syfi/verus-mutants) shows that a check refuses the defect. It does not show that the program
//! ever runs the check: a verified check whose control passes can have no caller outside its tests,
//! and then the program never refuses anything with it. This rule finds such checks.
//!
//! **Judged functions.** An exec function (`fn` or `exec fn`; never `spec` or `proof`, which do not
//! run) outside test code that carries a planted control:
//! * a `#[cfg(..)]` or `#[cfg_attr(..)]` on it, or on an item holding it (an `impl`, a `mod`),
//!   naming a control feature (`features`, globs with `*` at either end; default `mut-*`), as on the
//!   shipped twin `#[cfg(not(feature = "mut-x"))] fn check(..)`;
//! * such a `cfg`, `cfg_attr` or `cfg!(..)` in its signature or body (a statement, an expression or
//!   an item it switches), unless it sits in a nested function, which carries it instead; or
//! * with `sites`, being an expected refusal site: verus-mutants files (each path a `.toml` file or
//!   a directory of them) whose `[planted_features.expect]` table maps a control id to
//!   `"path.rs::f"` or `"path.rs::Type::f"`, or to `{ site = "..", by = ".." }`. A site with
//!   `by = "compiler"` does not count: the compiler refuses it, and it is often a function that
//!   exists only in the planted build.
//!
//! A function that exists only in a planted build (its own `cfg` is false with every control
//! feature off, as on `#[cfg(feature = "mut-x")] fn check(..)`, or an enclosing item's is) is
//! neither judged nor a caller.
//!
//! **Run.** By name, not by path: a function is run when an identifier token equal to its name (a
//! call `f(..)`, `a::f(..)`, a method call `.f(..)`, `f` passed as a value) appears in code outside
//! tests that runs:
//! * outside every function: a `const` or `static`, a `macro_rules!` body, an attribute (a string
//!   literal in an attribute counts by its identifiers: `#[serde(default = "f")]`); a `use` item
//!   calls nothing and does not count, nor does the name of a `mod`; or
//! * in the signature, clauses or body of a function that is itself run or is an entry point: a
//!   function named `main` or matching `roots` (globs), an `extern` function, one with an attribute
//!   naming `no_mangle`, `export_name`, `proc_macro`, `proc_macro_derive` or `proc_macro_attribute`,
//!   and a method of an impl of a trait the workspace does not define (the compiler or a dependency
//!   calls `drop`, `fmt`, `next` or `from` without naming them). A method of a workspace trait's
//!   impl is run like any function: by a mention of its name.
//!
//! A `use path::f as g` rename makes a mention of `g` count for `f`. Test code never runs a
//! function: files matching `[ast] test_files`, `#[cfg(test)]` items, `[ast] test_features` code,
//! functions with a `test` attribute (`#[test]`, `#[tokio::test]`), and files matching
//! `test_callers` (test-only crates whose files the test globs do not match).
//!
//! **Limits.** Matching by name is lenient, so the rule misses some unrun checks and never refuses a
//! check whose name a run function mentions: a run function, field or variable sharing the check's
//! name hides it, and so do a call written only under a planted feature (a `#[cfg(feature = "mut-x")]`
//! statement), a mention in a `const` that nothing reads, and a mention in a spec clause of a run
//! function. A check that is a method of an impl of a trait outside the workspace is an entry point
//! and never judged. A name assembled by a macro (`paste!`) is invisible: a check called only that
//! way is refused; list it in `roots` or `allow`. A `cfg` on an out-of-line `mod name;` is not followed
//! into the module's file: a control so gated is not seen, and the module's code counts as shipped.
//!
//! * `allow`: `[{ file, item, reason }]`, the per-function baseline (`item` is `f` or `Type::f`;
//!   `reason` says why, non-empty). An entry that keeps out no finding is itself a finding, so the
//!   list only shrinks.
//! * `help`: replaces the help line.
//!
//! ```toml
//! [ast.rules.planted-checks-run]
//! kind = "planted_controls_reached"
//! features = ["mut-*"]
//! sites = [".verus-mutants.d"]
//! test_callers = ["crates/*-tests/**"]
//! allow = [{ file = "boot/src/limits.rs", item = "window_region_ok", reason = "boot does not size windows yet" }]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::rules::forbid_type_pattern::name_matches;
use crate::rules::no_feature_cfg_in_verus::{match_delim, match_open, split_commas};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Result, bail};
use globset::GlobSet;
use rayon::prelude::*;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Rule id.
pub const ID: &str = "planted_controls_reached";
/// One-line summary.
pub const SUMMARY: &str = "an exec function a planted control guards is run by code outside tests (reached from an entry point by name)";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Allow {
    file: String,
    item: String,
    reason: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_features")]
    features: Vec<String>,
    #[serde(default)]
    sites: Vec<String>,
    #[serde(default)]
    roots: Vec<String>,
    #[serde(default)]
    test_callers: Vec<String>,
    #[serde(default)]
    allow: Vec<Allow>,
    help: Option<String>,
}

fn default_features() -> Vec<String> {
    vec!["mut-*".to_string()]
}

struct Rule {
    p: Params,
    test_callers: GlobSet,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty `features`, a bad `test_callers` glob, or an `allow`
/// entry without a reason.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.features.is_empty() {
        bail!("rule `{ID}`: `features` must be non-empty");
    }
    if let Some(a) = p.allow.iter().find(|a| a.reason.trim().is_empty()) {
        bail!(
            "rule `{ID}`: allow entry `{}` in {} has an empty `reason`",
            a.item,
            a.file
        );
    }
    let test_callers = globset(&p.test_callers)?;
    Ok(Box::new(Rule { p, test_callers }))
}

/// A `cfg` predicate's value in a shipped build: every control feature off and `test` off; any
/// other option unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tri {
    False,
    True,
    Unknown,
}

impl Tri {
    const fn not(self) -> Self {
        match self {
            Self::False => Self::True,
            Self::True => Self::False,
            Self::Unknown => Self::Unknown,
        }
    }
}

/// `item` names `func` (its bare name, or `Type::name`).
fn names(item: &str, func: &FnInfo) -> bool {
    item == func.name
        || func
            .impl_self
            .as_ref()
            .is_some_and(|s| item == format!("{s}::{}", func.name))
}

/// The name `func` is reported by: `Type::name` in an impl, else `name`.
fn qualified(func: &FnInfo) -> String {
    func.impl_self
        .as_ref()
        .map_or_else(|| func.name.clone(), |s| format!("{s}::{}", func.name))
}

/// An identifier's name, `r#` dropped.
fn ident(tok: &Tok) -> &str {
    tok.text.strip_prefix("r#").unwrap_or(&tok.text)
}

/// Identifier-like words of a string (the segments of `"a::b::f"`).
fn words(s: &str) -> impl Iterator<Item = &str> {
    s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|w| {
            w.chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        })
}

/// One attribute ([`Rule::attr`]).
struct Attr {
    /// Index of its closing `]`.
    end: usize,
    /// An inner attribute (`#![..]`).
    inner: bool,
    /// Its value as a `cfg` in a shipped build; `None` for any other attribute.
    cfg: Option<Tri>,
    /// The control features it names (a `cfg_attr`'s whole arguments).
    controls: BTreeSet<String>,
}

impl Rule {
    fn is_control(&self, feature: &str) -> bool {
        self.p.features.iter().any(|g| name_matches(feature, g))
    }

    /// The value of the predicate `toks` in a shipped build, and the control features it names.
    fn eval(&self, toks: &[Tok], named: &mut BTreeSet<String>) -> Tri {
        let Some(first) = toks.first() else {
            return Tri::Unknown;
        };
        if first.kind != TokKind::Ident {
            return Tri::Unknown;
        }
        if (first.is_ident("not") || first.is_ident("any") || first.is_ident("all"))
            && toks.get(1).is_some_and(|t| t.is_punct("("))
            && let Some(close) = match_delim(toks, 1)
        {
            let vals: Vec<Tri> = split_commas(&toks[2..close])
                .into_iter()
                .map(|p| self.eval(p, named))
                .collect();
            return match first.text.as_str() {
                "not" => vals.first().map_or(Tri::Unknown, |v| v.not()),
                "all" if vals.contains(&Tri::False) => Tri::False,
                "all" if vals.iter().all(|v| *v == Tri::True) => Tri::True,
                "any" if vals.contains(&Tri::True) => Tri::True,
                "any" if vals.iter().all(|v| *v == Tri::False) => Tri::False,
                _ => Tri::Unknown,
            };
        }
        if first.is_ident("test") && toks.len() == 1 {
            return Tri::False;
        }
        if first.is_ident("feature")
            && toks.get(1).is_some_and(|t| t.is_punct("="))
            && let Some(v) = toks.get(2).and_then(Tok::str_value)
            && self.is_control(v)
        {
            named.insert(v.to_string());
            return Tri::False;
        }
        Tri::Unknown
    }

    /// The attribute whose `#` is at `hash` (outer `#[..]` or inner `#![..]`), if one starts there.
    fn attr(&self, toks: &[Tok], hash: usize) -> Option<Attr> {
        let inner = toks.get(hash + 1).is_some_and(|t| t.is_punct("!"));
        let open = if inner { hash + 2 } else { hash + 1 };
        if !toks.get(open).is_some_and(|t| t.is_punct("[")) {
            return None;
        }
        let end = match_delim(toks, open)?;
        let mut attr = Attr {
            end,
            inner,
            cfg: None,
            controls: BTreeSet::new(),
        };
        let path = toks.get(open + 1);
        let args = toks
            .get(open + 2)
            .filter(|t| t.is_punct("("))
            .and_then(|_| match_delim(toks, open + 2))
            .filter(|&close| close < end)
            .map(|close| &toks[open + 3..close]);
        match (path, args) {
            (Some(p), Some(args)) if p.is_ident("cfg") => {
                attr.cfg = Some(self.eval(args, &mut attr.controls));
            }
            (Some(p), Some(args)) if p.is_ident("cfg_attr") => {
                for piece in split_commas(args) {
                    for (at, tok) in piece.iter().enumerate() {
                        if tok.is_ident("feature") {
                            self.eval(&piece[at..], &mut attr.controls);
                        }
                    }
                }
            }
            _ => {}
        }
        Some(attr)
    }
}

/// Is the attribute whose `#` is at `hash` and closing `]` at `end` an entry-point marker, a test
/// marker? `(entry, test)`.
fn marker(toks: &[Tok], hash: usize, end: usize) -> (bool, bool) {
    let entry = toks[hash..=end].iter().any(|t| {
        t.kind == TokKind::Ident
            && matches!(
                ident(t),
                "no_mangle"
                    | "export_name"
                    | "proc_macro"
                    | "proc_macro_derive"
                    | "proc_macro_attribute"
            )
    });
    // The attribute's path: its identifiers up to the first token other than `::`.
    let open = if toks[hash + 1].is_punct("!") {
        hash + 2
    } else {
        hash + 1
    };
    let mut last = None;
    for tok in &toks[open + 1..end] {
        if tok.kind == TokKind::Ident {
            last = Some(ident(tok));
        } else if !tok.is_punct(":") {
            break;
        }
    }
    (entry, last == Some("test"))
}

/// Modifiers that may stand between a function's attributes and its `fn` keyword (a visibility's
/// or `spec(checked)`'s parenthesized part and an ABI string are skipped as groups and literals).
const MODIFIERS: &[&str] = &[
    "pub",
    "const",
    "async",
    "unsafe",
    "extern",
    "default",
    "open",
    "closed",
    "spec",
    "proof",
    "exec",
    "broadcast",
    "axiom",
    "uninterp",
];

/// One function, its token range and what the rule knows of it.
struct Node<'a> {
    file: &'a ParsedFile,
    info: &'a FnInfo,
    /// Index of its `fn` keyword.
    start: usize,
    /// Index of the first of its outer attributes and modifiers (`start` without any).
    head: usize,
    /// Index of its last token.
    end: usize,
    /// Test code: it runs nothing.
    test: bool,
    /// Exists only in a planted build: it runs nothing and is not judged.
    planted: bool,
    /// An entry point.
    entry: bool,
    /// Its planted controls (features, or the ids of the expected sites naming it).
    controls: BTreeSet<String>,
    /// Names its own tokens mention (a nested function's are its own).
    mentions: HashSet<&'a str>,
}

impl Node<'_> {
    /// Code outside tests that a shipped build compiles.
    const fn shipped(&self) -> bool {
        !self.test && !self.planted
    }
}

/// What the token pass gathers, from one file or merged from all.
#[derive(Default)]
struct Graph<'a> {
    nodes: Vec<Node<'a>>,
    /// Names mentioned outside every function in shipped code.
    top: HashSet<&'a str>,
    /// Names mentioned in test code.
    in_tests: HashSet<&'a str>,
    /// `use .. as rename`: rename -> original names.
    renames: HashMap<&'a str, BTreeSet<&'a str>>,
    /// Trait names the workspace defines.
    traits: HashSet<&'a str>,
}

impl Graph<'_> {
    fn merge(mut self, other: Self) -> Self {
        self.nodes.extend(other.nodes);
        self.top.extend(other.top);
        self.in_tests.extend(other.in_tests);
        for (rename, names) in other.renames {
            self.renames.entry(rename).or_default().extend(names);
        }
        self.traits.extend(other.traits);
        self
    }
}

/// Per line of one file: test code, and code of items gated on control features only.
struct LineFlags {
    test: Vec<bool>,
    planted: Vec<bool>,
    file_test: bool,
}

impl LineFlags {
    fn test(&self, line: u32) -> bool {
        self.test
            .get(line as usize)
            .copied()
            .unwrap_or(self.file_test)
    }

    fn planted(&self, line: u32) -> bool {
        self.planted.get(line as usize).copied().unwrap_or(false)
    }
}

impl Rule {
    fn line_flags(&self, file: &ParsedFile, file_test: bool) -> LineFlags {
        let len = file.lines as usize + 2;
        let mut test = vec![file_test; len];
        for &(first, last) in &file.test_spans {
            test[first as usize..=(last as usize).min(len - 1)].fill(true);
        }
        let mut planted = vec![false; len];
        for (first, last, features) in &file.feature_spans {
            if !features.is_empty() && features.iter().all(|x| self.is_control(x)) {
                planted[*first as usize..=(*last as usize).min(len - 1)].fill(true);
            }
        }
        LineFlags {
            test,
            planted,
            file_test,
        }
    }

    /// The nodes of one file, sorted by start: their token ranges, outer attributes and modifiers.
    fn file_nodes<'a>(&self, file: &'a ParsedFile, file_test: bool) -> Vec<Node<'a>> {
        let toks = &file.tokens;
        let mut out = Vec::new();
        for info in &file.fns {
            let mut start = file.token_index((info.line, 1));
            while start + 1 < toks.len()
                && !(toks[start].is_ident("fn") && ident(&toks[start + 1]) == info.name)
            {
                start += 1;
            }
            if start + 1 >= toks.len() {
                continue;
            }
            let end = match info.body_span {
                Some((_, close)) => file.token_index(close).min(toks.len() - 1),
                None => file
                    .token_index((info.end_line + 1, 1))
                    .saturating_sub(1)
                    .max(start + 1),
            };
            let mut node = Node {
                file,
                info,
                start,
                head: start,
                end,
                test: file_test || file.is_test_line(info.line),
                planted: false,
                entry: info.name == "main"
                    || self.p.roots.iter().any(|r| name_matches(&info.name, r)),
                controls: BTreeSet::new(),
                mentions: HashSet::new(),
            };
            // Back over modifiers (`pub(crate)`, `extern "C"`) and outer attributes.
            let mut head = start;
            while head > 0 {
                let tok = &toks[head - 1];
                if tok.kind == TokKind::Ident && MODIFIERS.contains(&ident(tok)) {
                    node.entry |= tok.is_ident("extern");
                    head -= 1;
                } else if tok.kind == TokKind::Literal {
                    head -= 1;
                } else if tok.is_punct(")") {
                    match match_open(toks, head - 1) {
                        Some(open) => head = open,
                        None => break,
                    }
                } else if tok.is_punct("]")
                    && let Some(open) = match_open(toks, head - 1)
                    && open > 0
                    && toks[open - 1].is_punct("#")
                {
                    head = open - 1;
                    if let Some(attr) = self.attr(toks, head) {
                        let (entry, test) = marker(toks, head, attr.end);
                        node.entry |= entry;
                        node.test |= test;
                        node.planted |= attr.cfg == Some(Tri::False);
                        node.controls.extend(attr.controls);
                    }
                } else {
                    break;
                }
            }
            node.head = head;
            out.push(node);
        }
        out.sort_by_key(|n| (n.start, std::cmp::Reverse(n.end)));
        out
    }

    /// One file's nodes, mentions, renames and traits.
    #[allow(clippy::too_many_lines, reason = "one pass over the tokens")]
    /// `known`: the names a mention can run (functions and `use .. as` renames); others are not recorded.
    fn gather<'a>(&self, file: &'a ParsedFile, known: &HashSet<&str>) -> Graph<'a> {
        let mut graph = Graph::default();
        let toks = &file.tokens;
        let file_test = file.is_test_file || self.test_callers.is_match(&file.path);
        let lines = self.line_flags(file, file_test);
        let mut nodes = self.file_nodes(file, file_test);
        // Outer attributes of functions belong to the function, not to the code around it.
        let mut fn_attr = vec![false; toks.len()];
        for node in &nodes {
            fn_attr[node.head..node.start].fill(true);
        }
        // Items (not functions) a control `cfg` switches: (first token, last token, controls, value).
        let mut gated: Vec<(usize, usize, BTreeSet<String>, Option<Tri>)> = Vec::new();
        let mut file_planted = false;
        // The last token of the outermost item (not a function) only a planted build compiles, so far.
        let mut planted_until = None;
        let mut stack: Vec<usize> = Vec::new();
        let mut next = 0usize;
        let mut attr_end = 0usize;
        let mut at = 0usize;
        while at < toks.len() {
            while stack.last().is_some_and(|&s| nodes[s].end < at) {
                stack.pop();
            }
            while next < nodes.len() && nodes[next].start <= at {
                if nodes[next].end >= at {
                    stack.push(next);
                }
                next += 1;
            }
            let owner = stack.last().copied();
            let tok = &toks[at];
            let prev = at.checked_sub(1).map(|p| &toks[p]);
            // A `use` item calls nothing.
            if tok.is_ident("use")
                && prev.is_none_or(|p| {
                    p.is_punct(";")
                        || p.is_punct("{")
                        || p.is_punct("}")
                        || p.is_punct("]")
                        || p.is_punct(")")
                        || p.is_ident("pub")
                        || p.is_ident("broadcast")
                })
            {
                let mut depth = 0usize;
                while at < toks.len() {
                    match toks[at].kind {
                        TokKind::Open => depth += 1,
                        TokKind::Close if depth == 0 => break,
                        TokKind::Close => depth -= 1,
                        _ if depth == 0 && toks[at].is_punct(";") => break,
                        _ => {}
                    }
                    at += 1;
                }
                at += 1;
                continue;
            }
            // Attributes and `cfg!`: planted controls.
            if tok.is_punct("#")
                && at >= attr_end
                && let Some(attr) = self.attr(toks, at)
            {
                attr_end = attr.end;
                if !fn_attr[at] && (!attr.controls.is_empty() || attr.cfg == Some(Tri::False)) {
                    let range = if attr.inner {
                        // A file's or a module body's own `#![cfg]`: the whole enclosing group.
                        let range = enclosing_group(toks, at);
                        file_planted |= range.is_none() && attr.cfg == Some(Tri::False);
                        Some(range.unwrap_or((0, toks.len())))
                    } else {
                        item_end(toks, attr.end + 1).map(|last| (at, last))
                    };
                    if let Some((first, last)) = range {
                        if attr.cfg == Some(Tri::False) && planted_until.is_none_or(|u| u < at) {
                            planted_until = Some(last);
                        }
                        gated.push((first, last, attr.controls.clone(), attr.cfg));
                    }
                    if let Some(o) = owner {
                        nodes[o].controls.extend(attr.controls);
                    }
                }
            } else if tok.is_ident("cfg")
                && toks.get(at + 1).is_some_and(|n| n.is_punct("!"))
                && toks.get(at + 2).is_some_and(|n| n.is_punct("("))
                && let Some(close) = match_delim(toks, at + 2)
                && let Some(o) = owner
            {
                let mut named = BTreeSet::new();
                self.eval(&toks[at + 3..close], &mut named);
                nodes[o].controls.extend(named);
            }
            // Mentions.
            let mut names: Vec<&'a str> = Vec::new();
            if tok.kind == TokKind::Ident
                && !prev.is_some_and(|p| p.is_ident("fn") || p.is_ident("mod"))
            {
                names.push(ident(tok));
            } else if tok.kind == TokKind::Literal
                && at < attr_end
                && let Some(text) = tok.str_value()
            {
                names.extend(words(text));
            }
            names.retain(|n| known.contains(n));
            if !names.is_empty() {
                let test = lines.test(tok.line) || owner.is_some_and(|o| nodes[o].test);
                let planted = file_planted
                    || planted_until.is_some_and(|u| at <= u)
                    || lines.planted(tok.line)
                    || owner.is_some_and(|o| nodes[o].planted);
                for name in names {
                    if test {
                        graph.in_tests.insert(name);
                    } else if !planted {
                        match owner {
                            Some(o) => nodes[o].mentions.insert(name),
                            None => graph.top.insert(name),
                        };
                    }
                }
            }
            at += 1;
        }
        // Controls and planted-only gates of enclosing items; a test or planted function's nested ones.
        for k in 0..nodes.len() {
            let (start, end, head) = (nodes[k].start, nodes[k].end, nodes[k].head);
            for (first, last, controls, cfg) in &gated {
                if *first <= head && end <= *last {
                    nodes[k].controls.extend(controls.iter().cloned());
                    nodes[k].planted |= *cfg == Some(Tri::False);
                }
            }
            nodes[k].planted |= file_planted || lines.planted(nodes[k].info.line);
            let (planted, test) = (nodes[k].planted, nodes[k].test);
            if planted || test {
                for inner in nodes.iter_mut().skip(k + 1).take_while(|m| m.start <= end) {
                    if inner.start >= start {
                        inner.planted |= planted;
                        inner.test |= test;
                    }
                }
            }
        }
        for node in &mut nodes {
            if !node.shipped() {
                if node.test {
                    graph.in_tests.extend(node.mentions.iter().copied());
                }
                node.mentions.clear();
            }
        }
        if !file_test {
            for r in &file.use_renames {
                graph
                    .renames
                    .entry(r.rename.as_str())
                    .or_default()
                    .insert(r.name.as_str());
            }
        }
        graph
            .traits
            .extend(file.traits.iter().map(|t| t.name.as_str()));
        graph.nodes = nodes;
        graph
    }

    /// Expected refusal sites: file -> (item, control id).
    fn sites(
        &self,
        ctx: &WorkspaceCtx<'_>,
    ) -> Result<BTreeMap<String, Vec<(String, String)>>, String> {
        let mut out: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
        for entry in &self.p.sites {
            let files = if std::path::Path::new(entry)
                .extension()
                .is_some_and(|x| x.eq_ignore_ascii_case("toml"))
            {
                vec![entry.clone()]
            } else {
                ctx.ws.list(entry, "toml")
            };
            if files.is_empty() {
                return Err(format!("`sites` entry `{entry}` names no TOML file"));
            }
            for file in files {
                let text = ctx
                    .read(&file)
                    .ok_or_else(|| format!("cannot read `sites` file `{file}`"))?;
                let doc: toml::Table = text
                    .parse()
                    .map_err(|e| format!("`sites` file `{file}`: {e}"))?;
                let Some(expect) = doc
                    .get("planted_features")
                    .and_then(|p| p.get("expect"))
                    .and_then(toml::Value::as_table)
                else {
                    continue;
                };
                for (id, value) in expect {
                    let site = match value {
                        toml::Value::String(s) => Some(s.as_str()),
                        toml::Value::Table(t)
                            if t.get("by").and_then(toml::Value::as_str) != Some("compiler") =>
                        {
                            t.get("site").and_then(toml::Value::as_str)
                        }
                        _ => None,
                    };
                    if let Some((path, item)) = site.and_then(|s| s.split_once(".rs::")) {
                        out.entry(format!("{path}.rs"))
                            .or_default()
                            .push((item.to_string(), id.clone()));
                    }
                }
            }
        }
        Ok(out)
    }
}

/// The token range `(open, close)` of the innermost group holding the token at `at`, or `None` at
/// the top of the file.
fn enclosing_group(toks: &[Tok], at: usize) -> Option<(usize, usize)> {
    let mut depth = 0usize;
    let open = (0..at).rev().find(|&k| match toks[k].kind {
        TokKind::Close => {
            depth += 1;
            false
        }
        TokKind::Open if depth > 0 => {
            depth -= 1;
            false
        }
        TokKind::Open => true,
        _ => false,
    })?;
    match_delim(toks, open).map(|close| (open, close))
}

/// The last token of the item starting at `from` (past its outer attributes): the brace group closing
/// its first `{` at depth 0, or its `;` or `,`. `None` when it is a function (a function's attributes
/// are its own) or nothing closes it.
fn item_end(toks: &[Tok], from: usize) -> Option<usize> {
    let mut at = from;
    while toks.get(at).is_some_and(|t| t.is_punct("#"))
        && toks.get(at + 1).is_some_and(|t| t.is_punct("["))
    {
        at = match_delim(toks, at + 1)? + 1;
    }
    while at < toks.len() {
        let tok = &toks[at];
        if tok.is_ident("fn") && toks.get(at + 1).is_some_and(|t| t.kind == TokKind::Ident) {
            return None;
        }
        match tok.kind {
            TokKind::Open if tok.is_punct("{") => return match_delim(toks, at),
            TokKind::Open => at = match_delim(toks, at)?,
            TokKind::Close => return Some(at.saturating_sub(1)),
            _ if tok.is_punct(";") || tok.is_punct(",") => return Some(at),
            _ => {}
        }
        at += 1;
    }
    None
}

impl<'a> Graph<'a> {
    /// A method of an impl of a trait the workspace does not define is an entry point.
    fn trait_entries(&mut self) {
        for node in &mut self.nodes {
            if let Some(tr) = &node.info.impl_trait
                && !self.traits.contains(tr.as_str())
            {
                node.entry = true;
            }
        }
    }

    /// Names reached from the entry points and from mentions outside every function.
    fn reached(&self) -> HashSet<&'a str> {
        let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
        for (k, node) in self.nodes.iter().enumerate() {
            if node.shipped() {
                by_name.entry(node.info.name.as_str()).or_default().push(k);
            }
        }
        let mut reached: HashSet<&'a str> = HashSet::new();
        let mut queue: Vec<&'a str> = Vec::new();
        let mut done = vec![false; self.nodes.len()];
        let mut push = |name: &'a str, queue: &mut Vec<&'a str>| {
            let mut todo = vec![name];
            while let Some(x) = todo.pop() {
                if reached.insert(x) {
                    queue.push(x);
                    if let Some(originals) = self.renames.get(x) {
                        todo.extend(originals.iter().copied());
                    }
                }
            }
        };
        for &name in &self.top {
            push(name, &mut queue);
        }
        for (k, node) in self.nodes.iter().enumerate() {
            if node.shipped() && node.entry {
                done[k] = true;
                for &m in &node.mentions {
                    push(m, &mut queue);
                }
            }
        }
        while let Some(name) = queue.pop() {
            for &k in by_name.get(name).into_iter().flatten() {
                if !done[k] {
                    done[k] = true;
                    for &m in &self.nodes[k].mentions {
                        push(m, &mut queue);
                    }
                }
            }
        }
        drop(push);
        reached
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
        let sites = match self.sites(ctx) {
            Ok(s) => s,
            Err(e) => {
                out.push(Diagnostic::workspace(format!("rule `{ID}`: {e}")));
                return;
            }
        };
        let known: HashSet<&str> = ctx
            .ws
            .files
            .iter()
            .flat_map(|f| {
                let fns = f.fns.iter().map(|x| x.name.as_str());
                fns.chain(f.use_renames.iter().map(|r| r.rename.as_str()))
            })
            .collect();
        let mut graph = ctx
            .ws
            .files
            .par_iter()
            .map(|f| self.gather(f, &known))
            .reduce(Graph::default, Graph::merge);
        graph.trait_entries();
        for node in &mut graph.nodes {
            for (item, id) in sites.get(&node.file.path).into_iter().flatten() {
                if names(item, node.info) {
                    node.controls.insert(id.clone());
                }
            }
        }
        let reached = graph.reached();
        let mut used = vec![false; self.p.allow.len()];
        let mut found: Vec<&Node<'_>> = Vec::new();
        for node in &graph.nodes {
            if node.info.mode != FnMode::Exec
                || !node.shipped()
                || node.controls.is_empty()
                || node.entry
                || reached.contains(node.info.name.as_str())
                || !ctx.in_scope(node.file)
            {
                continue;
            }
            if let Some(k) = self
                .p
                .allow
                .iter()
                .position(|a| a.file == node.file.path && names(&a.item, node.info))
            {
                used[k] = true;
                continue;
            }
            found.push(node);
        }
        found.sort_by_key(|n| (&n.file.path, n.info.line));
        self.report(&graph, &found, out);
        for (a, _) in self.p.allow.iter().zip(&used).filter(|(_, u)| !**u) {
            out.push(
                Diagnostic::at(
                    &a.file,
                    0,
                    0,
                    format!("allow entry `{}` keeps out no finding", a.item),
                )
                .help("remove the entry: the function runs now, carries no planted control, or is gone"),
            );
        }
    }
}

impl Rule {
    /// One finding per unrun judged function.
    fn report(&self, graph: &Graph<'_>, found: &[&Node<'_>], out: &mut Vec<Diagnostic>) {
        if found.is_empty() {
            return;
        }
        // Shipped callers of each name (a function's mention of its own name aside), for the message.
        let mut callers: HashMap<&str, Vec<usize>> = HashMap::new();
        for (k, node) in graph.nodes.iter().enumerate() {
            if node.shipped() {
                for m in &node.mentions {
                    if *m != node.info.name {
                        callers.entry(m).or_default().push(k);
                    }
                }
            }
        }
        let help = self.p.help.clone().unwrap_or_else(|| {
            "call the check where the program needs it, or delete it with its control; until then list it in \
             `allow` with a reason"
                .to_string()
        });
        for node in found {
            // A site id `PF-<package>.<feature>` whose feature is listed too says nothing more.
            let controls: Vec<String> = node
                .controls
                .iter()
                .filter(|c| {
                    c.rsplit_once('.')
                        .is_none_or(|(_, f)| !node.controls.contains(f))
                })
                .map(|c| format!("`{c}`"))
                .collect();
            out.push(
                Diagnostic::at(
                    &node.file.path,
                    node.info.line,
                    node.info.col,
                    format!(
                        "{}::{}: exec function guarded by planted control {} never runs outside tests: {}",
                        node.file.path,
                        qualified(node.info),
                        controls.join(", "),
                        unrun_why(graph, &callers, node)
                    ),
                )
                .help(help.clone()),
            );
        }
    }
}

/// `(file, line, Type::name)` of a node, for a message.
fn place(node: &Node<'_>) -> (String, u32, String) {
    (node.file.path.clone(), node.info.line, qualified(node.info))
}

/// Up to three places, then how many more.
fn list(places: &BTreeSet<(String, u32, String)>) -> String {
    let shown: Vec<String> = places
        .iter()
        .take(3)
        .map(|(path, line, name)| format!("`{name}` ({path}:{line})"))
        .collect();
    match places.len().saturating_sub(3) {
        0 => shown.join(", "),
        more => format!("{} and {more} more", shown.join(", ")),
    }
}

/// Why `node` never runs: no caller at all, test callers only, or the unrun functions its callers'
/// chains stop at (functions with no shipped caller).
fn unrun_why(graph: &Graph<'_>, callers: &HashMap<&str, Vec<usize>>, node: &Node<'_>) -> String {
    let name = node.info.name.as_str();
    let direct = callers.get(name).map_or(&[][..], Vec::as_slice);
    if direct.is_empty() {
        return if graph.in_tests.contains(name) {
            "only test code calls it".to_string()
        } else {
            "nothing calls it".to_string()
        };
    }
    // Walk up the unrun callers to the ones nothing shipped calls.
    let mut seen: HashSet<usize> = HashSet::new();
    let mut heads = BTreeSet::new();
    let mut todo: Vec<usize> = direct.to_vec();
    while let Some(k) = todo.pop() {
        if !seen.insert(k) {
            continue;
        }
        let caller = &graph.nodes[k];
        match callers.get(caller.info.name.as_str()) {
            Some(up) if !up.is_empty() => todo.extend_from_slice(up),
            _ => {
                heads.insert(place(caller));
            }
        }
    }
    if heads.is_empty() {
        let direct: BTreeSet<_> = direct.iter().map(|&k| place(&graph.nodes[k])).collect();
        return format!("its callers only call each other: {}", list(&direct));
    }
    format!(
        "its callers run only from {}, which nothing outside tests calls",
        list(&heads)
    )
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const LIB: &str = "boot/src/limits.rs";
    const MAIN: &str = "boot/src/main.rs";
    /// A check with a planted control in its body.
    const CHECK: &str = "pub fn window_ok(units: u64) -> bool {\n    \
                         #[cfg(not(feature = \"mut-window\"))]\n    let r = units > 4;\n    \
                         #[cfg(feature = \"mut-window\")]\n    let r = true;\n    r\n}\n";

    fn run(files: &[(&str, &str)], cfg: &str) -> Vec<String> {
        check_snippet("planted_controls_reached", cfg, files)
            .unwrap()
            .into_iter()
            .map(|d| format!("{}:{}: {}", d.file.unwrap_or_default(), d.line, d.message))
            .collect()
    }

    #[test]
    fn an_uncalled_check_is_refused() {
        let d = run(&[(LIB, CHECK), (MAIN, "fn main() {}\n")], "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].starts_with("boot/src/limits.rs:1: ")
                && d[0].contains(
                    "::window_ok: exec function guarded by planted control `mut-window` never runs outside tests: \
                     nothing calls it"
                ),
            "{d:#?}"
        );
    }

    #[test]
    fn one_shipped_caller_passes() {
        let main = "fn main() {\n    let _ = coral::limits::window_ok(5);\n}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
        // A method call and a function passed as a value count too.
        let main = "fn main() {\n    let v: Vec<bool> = [1u64].iter().copied().map(window_ok).collect();\n}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
        let lib = CHECK.replace(
            "pub fn window_ok(units",
            "impl W {\n pub fn window_ok(&self, units",
        ) + "}\n";
        let main = "fn main() {\n    W.window_ok(5);\n}\n";
        assert_eq!(run(&[(LIB, &lib), (MAIN, main)], ""), Vec::<String>::new());
    }

    #[test]
    fn test_callers_do_not_count() {
        let tests =
            "use coral::limits::window_ok;\n#[test]\nfn t() {\n    assert!(window_ok(5));\n}\n";
        let unit = format!(
            "{CHECK}#[cfg(test)]\nmod tests {{\n    #[test]\n    fn t() {{ assert!(super::window_ok(5)); }}\n}}\n"
        );
        let d = run(
            &[
                (LIB, &unit),
                ("boot/tests/limits.rs", tests),
                (
                    "boot-tests/src/kv.rs",
                    "pub fn helper() -> bool { window_ok(7) }\n",
                ),
                (MAIN, "fn main() {}\n"),
            ],
            "test_callers = [\"boot-tests/**\"]\n",
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].contains("only test code calls it"), "{d:#?}");
        // A `#[test]` function outside a test file, and a `use` item alone, run nothing.
        let lib =
            format!("{CHECK}pub use self::window_ok as w;\n#[test]\nfn t() {{ window_ok(1); }}\n");
        let d = run(&[(LIB, &lib), (MAIN, "fn main() {}\n")], "");
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    #[test]
    fn a_check_run_only_through_an_uncalled_function_is_refused() {
        let lib = format!(
            "{CHECK}pub fn check_record(u: u64) -> bool {{ helper(u) }}\nfn helper(u: u64) -> bool {{ window_ok(u) }}\n"
        );
        let d = run(&[(LIB, &lib), (MAIN, "fn main() {}\n")], "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("its callers run only from `check_record` (boot/src/limits.rs:8), which nothing outside tests calls"),
            "{d:#?}"
        );
        let main = "fn main() {\n    check_record(3);\n}\n";
        assert_eq!(run(&[(LIB, &lib), (MAIN, main)], ""), Vec::<String>::new());
        // A cycle with no entry point.
        let lib = format!(
            "{CHECK}fn a(u: u64) -> bool {{ b(u) && window_ok(u) }}\nfn b(u: u64) -> bool {{ a(u) }}\n"
        );
        let d = run(&[(LIB, &lib), (MAIN, "fn main() {}\n")], "");
        assert!(
            d.len() == 1 && d[0].contains("its callers only call each other: `a`"),
            "{d:#?}"
        );
    }

    #[test]
    fn twins_judge_the_shipped_one_and_planted_code_calls_nothing() {
        let lib = "#[cfg(not(feature = \"mut-window\"))]\npub fn window_ok(u: u64) -> bool { u > 4 }\n\
                   #[cfg(feature = \"mut-window\")]\npub fn window_ok(u: u64) -> bool { true }\n\
                   #[cfg(feature = \"mut-forge\")]\nfn planted_forge() { window_ok(1); }\n\
                   #[cfg(all(feature = \"mut-forge\", not(test)))]\nfn planted_two() { window_ok(1); }\n";
        let d = run(&[(LIB, lib), (MAIN, "fn main() {}\n")], "");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].starts_with("boot/src/limits.rs:2: ")
                && d[0].contains("planted control `mut-window`"),
            "{d:#?}"
        );
        // A control on the enclosing impl.
        let lib = "#[cfg(not(feature = \"mut-impl\"))]\nimpl W {\n    pub fn check(&self) -> bool { true }\n}\n";
        let d = run(&[(LIB, lib), (MAIN, "fn main() {}\n")], "");
        assert!(
            d.len() == 1 && d[0].contains("::W::check: ") && d[0].contains("`mut-impl`"),
            "{d:#?}"
        );
    }

    #[test]
    fn cfg_macros_nested_functions_and_planted_files() {
        let lib = "pub fn outer() -> bool {\n    fn inner() -> bool { cfg!(feature = \"mut-in\") }\n    true\n}\n\
                   pub fn by_macro() -> bool { cfg!(not(feature = \"mut-m\")) }\n";
        let d = run(&[(LIB, lib), (MAIN, "fn main() { outer(); }\n")], "");
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d[0].contains("::inner: ") && d[0].contains("`mut-in`"),
            "{d:#?}"
        );
        assert!(
            d[1].contains("::by_macro: ") && d[1].contains("`mut-m`"),
            "{d:#?}"
        );
        // A file only a planted build compiles: neither judged nor a caller.
        let planted = "#![cfg(feature = \"mut-file\")]\npub fn planted_check() -> bool { cfg!(feature = \"mut-x\") }\n\
                       pub fn calls() { window_ok(1); }\n";
        let d = run(
            &[
                (LIB, CHECK),
                ("boot/src/planted.rs", planted),
                (MAIN, "fn main() {}\n"),
            ],
            "",
        );
        assert!(
            d.len() == 1 && d[0].contains("::window_ok: ") && d[0].contains("nothing calls it"),
            "{d:#?}"
        );
    }

    #[test]
    fn only_exec_functions_are_judged() {
        let lib = "verus! {\n#[cfg(not(feature = \"mut-a\"))]\npub open spec fn ok_spec(u: u64) -> bool { u > 4 }\n\
                   proof fn lemma_ok() {\n    #[cfg(feature = \"mut-b\")]\n    let x = 1;\n}\n}\n";
        assert_eq!(
            run(&[(LIB, lib), (MAIN, "fn main() {}\n")], ""),
            Vec::<String>::new()
        );
        // Controls named by another pattern are not planted controls.
        let lib = CHECK.replace("mut-window", "cuda");
        assert_eq!(
            run(&[(LIB, &lib), (MAIN, "fn main() {}\n")], ""),
            Vec::<String>::new()
        );
        let d = run(
            &[(LIB, &lib), (MAIN, "fn main() {}\n")],
            "features = [\"cu*\"]\n",
        );
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    #[test]
    fn entry_points_and_top_level_mentions_run() {
        // A method of an impl of a trait outside the workspace runs (drop, fmt).
        let lib = "impl Drop for G {\n    fn drop(&mut self) { check_drop(self); }\n}\n\
                   fn check_drop(g: &G) {\n    #[cfg(feature = \"mut-d\")]\n    return;\n}\n";
        assert_eq!(run(&[(LIB, lib)], ""), Vec::<String>::new());
        // A workspace trait's impl method runs only when its name is mentioned.
        let lib = "pub trait Certify { fn certify(&self) -> bool; }\nimpl Certify for P {\n    \
                   fn certify(&self) -> bool {\n        #[cfg(feature = \"mut-c\")]\n        return true;\n        \
                   false\n    }\n}\n";
        let d = run(&[(LIB, lib), (MAIN, "fn main() {}\n")], "");
        assert!(d.len() == 1 && d[0].contains("::P::certify: "), "{d:#?}");
        let main = "fn main() {\n    let ok = P.certify();\n}\n";
        assert_eq!(run(&[(LIB, lib), (MAIN, main)], ""), Vec::<String>::new());
        // A `static`, an attribute string and `roots`.
        let main = "static CHECKS: &[fn(u64) -> bool] = &[window_ok];\nfn main() {}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
        let main = "#[derive(Deserialize)]\nstruct C {\n    #[serde(deserialize_with = \"limits::window_ok\")]\n    u: u64,\n}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
        let lib = format!("{CHECK}pub fn handler() {{ window_ok(1); }}\n");
        assert_eq!(
            run(&[(LIB, &lib)], "roots = [\"hand*\"]\n"),
            Vec::<String>::new()
        );
        let lib = format!(
            "{CHECK}#[unsafe(no_mangle)]\npub extern \"C\" fn coral_check() {{ window_ok(1); }}\n"
        );
        assert_eq!(run(&[(LIB, &lib)], ""), Vec::<String>::new());
        // A rename: the new name's mention runs the original.
        let main = "use coral::limits::window_ok as fits;\nfn main() { fits(3); }\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
    }

    #[test]
    fn expected_sites_are_judged() {
        let lib = "pub fn check_rows(u: u64) -> bool { u > 4 }\nfn lemma_rows() {}\nfn planted_site() {}\n\
                   pub fn shipped(u: u64) -> bool { u > 1 }\n";
        let site = "[planted_features.expect]\n\
                    \"PF-boot.mut-rows\" = \"boot/src/limits.rs::check_rows\"\n\
                    \"PF-boot.mut-forge\" = { site = \"boot/src/limits.rs::planted_site\", by = \"compiler\" }\n\
                    \"PF-boot.mut-ship\" = { site = \"boot/src/limits.rs::shipped\" }\n";
        let main = "fn main() { shipped(2); }\n";
        let d = run(
            &[
                (LIB, lib),
                (MAIN, main),
                (".verus-mutants.d/PF-boot.mut-rows.toml", site),
            ],
            "sites = [\".verus-mutants.d\"]\n",
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains(
                "::check_rows: exec function guarded by planted control `PF-boot.mut-rows`"
            ),
            "{d:#?}"
        );
        let e = run(&[(LIB, lib), (MAIN, main)], "sites = [\"gone.d\"]\n");
        assert!(
            e.len() == 1 && e[0].contains("`sites` entry `gone.d` names no TOML file"),
            "{e:#?}"
        );
    }

    #[test]
    fn allow_keeps_one_out_and_an_unused_entry_is_a_finding() {
        let lib = format!("{CHECK}{}", CHECK.replace("window_ok", "pages_ok"));
        let d = run(
            &[(LIB, &lib), (MAIN, "fn main() {}\n")],
            &format!(
                "allow = [{{ file = \"{LIB}\", item = \"window_ok\", reason = \"boot does not size windows yet\" }}, \
                 {{ file = \"{LIB}\", item = \"gone\", reason = \"was uncalled\" }}]\n"
            ),
        );
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(d.iter().any(|m| m.contains("::pages_ok: ")), "{d:#?}");
        assert!(
            d.iter()
                .any(|m| m
                    .starts_with("boot/src/limits.rs:0: allow entry `gone` keeps out no finding")),
            "{d:#?}"
        );
        assert!(
            check_snippet(
                "planted_controls_reached",
                &format!(
                    "allow = [{{ file = \"{LIB}\", item = \"window_ok\", reason = \" \" }}]\n"
                ),
                &[(LIB, CHECK)]
            )
            .is_err()
        );
        assert!(
            check_snippet(
                "planted_controls_reached",
                "features = []\n",
                &[(LIB, CHECK)]
            )
            .is_err()
        );
    }
}
