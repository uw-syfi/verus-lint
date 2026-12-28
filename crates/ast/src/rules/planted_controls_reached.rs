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
//!   naming a control feature (a `cfg_attr` that applies only lint levels or docs changes no code and
//!   does not count) (`features`, globs with `*` at either end; default `mut-*`), as on the
//!   shipped twin `#[cfg(not(feature = "mut-x"))] fn check(..)`, or a control by the compiler cfg
//!   `cfg_key`, whose value is the control's name: `all(feature = "mutant", <cfg_key> = "mut-x")`;
//! * such a `cfg`, `cfg_attr` or `cfg!(..)` in its signature or body (a statement, an expression or
//!   an item it switches), unless it sits in a nested function, which carries it instead; or
//! * with `sites`, being an expected refusal site: verus-mutants files (each path a `.toml` file or
//!   a directory of them) whose `[planted_features.expect]` table maps a control id to
//!   `"path.rs::f"`, `"path.rs::Type::f"` or `"path.rs::Trait::f"` (the trait's own method and the
//!   methods of its impls in that file), to `{ site = "..", by = ".." }`, or to an array of these.
//!   A site with `by = "compiler"` does not count: the compiler refuses it, and it is often a
//!   function only the planted build has. A site that names no function of its file is a finding.
//!   An entry with `edit` tables is a control kept outside the source: the function each edit names
//!   (`file` and `fn`) carries the control, whatever refuses it, and a site that the planted text
//!   itself declares is no function of the clean file. An edit that names no function of its file
//!   is a finding like a site.
//!
//! **Code that runs.** A `cfg` is read with every control feature and `cfg_key` predicate, `test`, every `[ast]
//! test_features` feature and every `dev_features` feature (globs: features only development builds
//! turn on) off. Code it removes then is test code when turning the test and development options on
//! keeps it (`#[cfg(test)]`, `any(feature = "test-support", feature = "mut-x")`), and planted code
//! otherwise (`#[cfg(feature = "mut-x")]`). It applies to the item, statement, match arm or element
//! it is on, as Rust's grammar delimits it (a `let` to its `;`, an `if`/`else` chain or other
//! block-like expression to its last `}`, an arm to its body's `}` or `,`), to a whole file, or to
//! the files an out-of-line `mod name;` compiles. Planted code is neither judged nor a caller. Test code never calls: files matching `[ast] test_files` or
//! `test_callers` (test-only crates whose files the test globs do not match), `#[cfg(test)]` items
//! and statements, `[ast] test_features` code, and functions with a `test` attribute (`#[test]`,
//! `#[tokio::test]`). Ghost code never calls exec code: spec and proof functions, and inside a
//! `verus!` body the clauses (`requires`, `ensures`, `invariant`, `decreases` ...), `proof { }`
//! blocks, `assert`/`assume` statements, `let ghost`/`let tracked` with any pattern, and
//! `Ghost(..)`/`Tracked(..)`.
//!
//! **Run.** A shipped exec function runs when it is an entry point or a mention in run code
//! resolves to it. Entry points: a function named `main` or matching `roots` (globs), an `extern`
//! function, one with an attribute naming `no_mangle`, `export_name`, `proc_macro`,
//! `proc_macro_derive` or `proc_macro_attribute`, and a method of an impl of a trait the workspace
//! does not define (the compiler or a dependency calls `drop`, `fmt`, `next` or `from` unnamed).
//! Run code is the body, signature and own outer attributes of a function that runs, and code
//! outside every function (a `const`, `static`, an attribute of a non-function
//! item: any identifier there, not only calls; a `use` item and a `mod` name do not count). A
//! `macro_rules!` body outside every function is read where the macro is used: its words count once
//! run code names the macro (`m!` or `m` handed to another macro), and a function written in it is
//! run code once run code also mentions a function of its name. In an impl of a trait the workspace
//! does not define, as an entry point above, or with a name the macro is given (`fn $f`), it is run
//! code as soon as the macro is used. A
//! mention is an identifier token, resolved by how it is written:
//! * `f` alone (a call, or `f` passed as a value): the file's own free functions `f` and the
//!   functions its `use` items import as `f` (resolved as `Q::f` by the import's path); with neither,
//!   every free function `f` when the file has a glob import or the mention is in a `macro_rules!`
//!   body, and nothing otherwise (a local variable, a standard library function);
//! * `.f`: every method `f` (a function nested in another function's body is free, never a method),
//!   except an inherent method (`impl Type { fn f }`, no trait) of a crate the calling function's
//!   crate does not reach through its dependencies (code names a type's own methods only through a
//!   dependency on its crate; a trait's method stays matched, for a generic or `dyn` call);
//! * `Q::f`: the functions `f` whose impl type, impl trait, trait, module (the file's or an inline
//!   `mod`'s, or a `#[path]` name) or crate (for its root module) is `Q` or a `type` alias target of
//!   `Q`; `Self::f`: every method `f`; and every function `f` when no function `f` answers to `Q`, or
//!   a module or crate `Q` re-exports `f` or a glob (a `pub` or `pub(..)` `use`);
//! * every function `f` for a path through a macro variable (`$m::f`), `self::`, `super::`,
//!   `crate::`, a qualified type (`<T as Tr>::f`), and for each word of a string attribute value that
//!   names a function (`default`, `with`, `deserialize_with`, `serialize_with`,
//!   `skip_serializing_if`: serde's).
//!
//! A `use path::f as g` rename makes a mention of `g` in that file (outside its test and planted
//! code) count for `f`, and a `pub use path::f as g` (or `pub(..)`) makes a mention of `g` anywhere
//! count for every function `f` (and a path `g::f` for `path::f`). A bare name a parameter or a
//! `let` pattern binds (not a struct pattern's field name), from the end of the `let` to the end of
//! its block (an `if let`/`while let`: in its body), names the binding when it is not called; a call
//! `name(..)` still counts as a mention of the function, since a local closure and the function are
//! not told apart.
//!
//! **Limits.** Resolution is by name and coarse path and errs toward running, so it misses some unrun
//! checks: a run function's `.check` runs every trait method `check` and every inherent `check` its
//! crate can name; a free `check` named under a glob
//! import or in a macro body runs every free `check`; `Q::check` runs every `check` of a module named
//! `Q`; a function written in a used macro runs with any mention of its name, whatever type it is
//! called on, and a macro is used by any mention of its name; any identifier outside every function
//! counts (a struct field, a constant nothing reads), and so does a closure parameter, `for` or `match` binding named like a function; a call under
//! `if cfg!(feature = "mut-x") { .. }` counts; a method of an impl of a trait outside the workspace is
//! an entry point and never judged; a `main` in `examples/`, `benches/`, `build.rs` or a `.rs` file
//! no module declares is an entry point.
//!
//! It can refuse a check that a run function does call in these cases: the call is in code the rule
//! cannot see (names a macro assembles, `paste!`; a file brought in by `include!`, from `OUT_DIR` or
//! not); or a shipped call shares a line with a test- or planted-gated item (the parser's item
//! spans are whole lines; rustfmt puts no two items on a line). List such a check in `roots` or
//! `allow`.
//!
//! * `allow`: `[{ file, item, reason }]`, the per-function baseline (`item` is `f` for a free
//!   function, `Type::f` or `Trait::f` for a method; `reason` says why, non-empty). An entry that
//!   keeps out no finding is itself a finding, so an entry goes once its function runs or is gone.
//! * `cfg_key`: the name of a compiler cfg (`--cfg 'planted="mut-x"'`). A predicate `<cfg_key> =
//!   ".."` is a planted control named by its value, off in a shipped and in a test build. With it,
//!   `features` may be empty; the feature written beside it belongs in `dev_features`.
//! * `dev_features`: globs of features only development builds turn on (`dev-*`, `hw-smoke`): code
//!   gated on them alone is read like test code.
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

use crate::config::Level;
use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::rules::forbid_type_pattern::name_matches;
use crate::rules::no_feature_cfg_in_verus::{match_delim, match_open, split_commas, verus_bodies};
use crate::rules::paired_cfg::is_name;
use crate::rules::premise_intro;
use crate::workspace::{WorkspaceCtx, globset, listed};
use anyhow::{Result, bail};
use globset::GlobSet;
use rayon::prelude::*;
use serde::Deserialize;
use std::collections::{BTreeSet, HashMap, HashSet};

/// Rule id.
pub const ID: &str = "planted_controls_reached";
/// Rule id of `proof_reachable` (see that module), which shares this rule's call graph.
pub(crate) const PROOF_ID: &str = "proof_reachable";
/// One-line summary.
pub const SUMMARY: &str = "an exec function a planted control guards is run by code outside tests (reached from an entry point)";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("features", NameKind::Feature),
    NameParam::new("cfg_key", NameKind::Words),
    NameParam::new("dev_features", NameKind::Feature),
    NameParam::new("sites", NameKind::Path),
    NameParam::new("roots", NameKind::Fn),
    NameParam::new("witness_config", NameKind::Path),
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Allow {
    file: String,
    item: String,
    reason: String,
}

/// Rule `proof_reachable`: a non-vacuity witness whose own files' lemmas it may reach.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    root: String,
    files: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_features")]
    features: Vec<String>,
    cfg_key: Option<String>,
    #[serde(default)]
    sites: Vec<String>,
    #[serde(default)]
    roots: Vec<String>,
    #[serde(default)]
    test_callers: Vec<String>,
    #[serde(default)]
    dev_features: Vec<String>,
    #[serde(default)]
    allow: Vec<Allow>,
    #[serde(default)]
    witnesses: Vec<Witness>,
    #[serde(default)]
    witness_config: Vec<String>,
    #[serde(default)]
    premise_intros: bool,
    help: Option<String>,
}

fn default_features() -> Vec<String> {
    vec!["mut-*".to_string()]
}

/// The question the rule answers: rule `planted_controls_reached` (does a guarded exec check run?)
/// or rule `proof_reachable` (does a root reach the proof function?).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    Planted,
    Proof,
}

struct Rule {
    p: Params,
    test_callers: GlobSet,
    mode: Mode,
    /// Each witness's `files`, compiled.
    witness_files: Vec<GlobSet>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty `features` without a `cfg_key`, a bad `test_callers` glob, or an `allow`
/// entry without a reason.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    build(ID, t, Mode::Planted)
}

/// Build either rule (`id` names it in errors).
pub(crate) fn build(id: &str, t: &toml::Table, mode: Mode) -> Result<Box<dyn AstRule>> {
    let p: Params = params(id, t)?;
    match &p.cfg_key {
        None if p.features.is_empty() => {
            bail!("rule `{id}`: `features` must be non-empty, or `cfg_key` set");
        }
        Some(k) if !is_name(k) || k == "feature" || k == "test" => {
            bail!("rule `{id}`: `cfg_key` must name a compiler cfg, not `{k}`");
        }
        _ => {}
    }
    if let Some(a) = p.allow.iter().find(|a| a.reason.trim().is_empty()) {
        bail!(
            "rule `{id}`: allow entry `{}` in {} has an empty `reason`",
            a.item,
            a.file
        );
    }
    if mode == Mode::Proof {
        if p.roots.is_empty() {
            bail!("rule `{id}`: `roots` must be non-empty");
        }
        if !p.sites.is_empty() {
            bail!("rule `{id}`: `sites` is a parameter of `{ID}` only");
        }
        if !p.witnesses.is_empty() && p.witness_config.is_empty() {
            bail!(
                "rule `{id}`: `witnesses` needs `witness_config` (the require_witness rule files)"
            );
        }
        if let Some(w) = p.witnesses.iter().find(|w| w.files.is_empty()) {
            bail!("rule `{id}`: witness `{}` has no `files`", w.root);
        }
        if p.premise_intros && p.witnesses.is_empty() {
            bail!(
                "rule `{id}`: `premise_intros` needs `witnesses` (the premises are their require_witness rules')"
            );
        }
    } else if !p.witnesses.is_empty() || !p.witness_config.is_empty() || p.premise_intros {
        bail!(
            "rule `{id}`: `witnesses`, `witness_config` and `premise_intros` are parameters of `{PROOF_ID}` only"
        );
    }
    let test_callers = globset(&p.test_callers)?;
    let witness_files = p
        .witnesses
        .iter()
        .map(|w| globset(&w.files))
        .collect::<Result<Vec<_>>>()?;
    Ok(Box::new(Rule {
        p,
        test_callers,
        mode,
        witness_files,
    }))
}

/// A predicate's value when some options are known off (or on) and the rest unknown.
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

    fn all(vals: &[Self]) -> Self {
        if vals.contains(&Self::False) {
            Self::False
        } else if vals.iter().all(|v| *v == Self::True) {
            Self::True
        } else {
            Self::Unknown
        }
    }

    fn any(vals: &[Self]) -> Self {
        if vals.contains(&Self::True) {
            Self::True
        } else if vals.iter().all(|v| *v == Self::False) {
            Self::False
        } else {
            Self::Unknown
        }
    }
}

/// What a `cfg` keeps: code a shipped build compiles, test code, or planted code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Gate {
    Shipped,
    Test,
    Planted,
}

/// A predicate's value in a shipped build (control and test options off) and in a test build (test
/// options on, controls off).
#[derive(Debug, Clone, Copy)]
struct Value {
    shipped: Tri,
    test: Tri,
}

impl Value {
    const UNKNOWN: Self = Self {
        shipped: Tri::Unknown,
        test: Tri::Unknown,
    };

    const fn gate(self) -> Gate {
        match (self.shipped, self.test) {
            (Tri::False, Tri::False) => Gate::Planted,
            (Tri::False, _) => Gate::Test,
            _ => Gate::Shipped,
        }
    }
}

/// How an identifier mentions a function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Mention<'a> {
    /// `f` alone: a free function.
    Bare(&'a str),
    /// `.f`: a method.
    Method(&'a str),
    /// `Q::f`.
    Path(&'a str, &'a str),
    /// Any function `f`.
    Any(&'a str),
    /// `f` alone, defined in the file at the path: that file's free functions `f`.
    InFile(&'a str, &'a str),
}

impl<'a> Mention<'a> {
    const fn name(self) -> &'a str {
        match self {
            Self::Bare(n)
            | Self::Method(n)
            | Self::Path(_, n)
            | Self::Any(n)
            | Self::InFile(_, n) => n,
        }
    }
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

/// Attribute keys whose string value names a function (serde's).
const FN_KEYS: &[&str] = &[
    "default",
    "with",
    "deserialize_with",
    "serialize_with",
    "skip_serializing_if",
];

/// Clause keywords inside `verus!` whose text up to the next `{` or `;` is ghost code.
const CLAUSES: &[&str] = &[
    "requires",
    "recommends",
    "ensures",
    "invariant",
    "invariant_except_break",
    "decreases",
    "opens_invariants",
];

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

/// One attribute ([`Rule::attr`]).
struct Attr {
    /// Index of its closing `]`.
    end: usize,
    /// An inner attribute (`#![..]`).
    inner: bool,
    /// Its value as a `cfg`; `None` for any other attribute.
    cfg: Option<Value>,
    /// The control features it names (a `cfg_attr`'s whole arguments).
    controls: BTreeSet<String>,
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

/// Keywords that start an item ending at the `}` of its body (or at its `;` when it has none).
const BRACE_ITEMS: &[&str] = &[
    "struct",
    "enum",
    "union",
    "trait",
    "impl",
    "mod",
    "extern",
    "macro_rules",
];

/// Keywords that start an item ending at its `;`.
const SEMI_ITEMS: &[&str] = &["use", "const", "static", "type"];

/// Keywords that start a block-like expression: as a statement or a match arm's body it ends at its
/// block's `}` (`if` continues through `else`).
const BLOCK_LIKE: &[&str] = &["if", "match", "loop", "while", "for", "unsafe", "async"];

/// The `;` at depth 0 from `from` (groups skipped), or the last token before the enclosing group
/// closes.
fn semi_end(toks: &[Tok], from: usize) -> Option<usize> {
    let mut at = from;
    while at < toks.len() {
        match toks[at].kind {
            TokKind::Open => at = match_delim(toks, at)?,
            TokKind::Close => return Some(at.saturating_sub(1)),
            _ if toks[at].is_punct(";") => return Some(at),
            _ => {}
        }
        at += 1;
    }
    None
}

/// The last token of the block-like expression starting at `from` (a label, `if`/`match`/`loop`/
/// `while`/`for` and its head, `unsafe`/`async [move]`, or a bare `{`): its block's `}`, and an
/// `if`'s `else if`/`else` blocks after it. Nothing else carries on past a `}`. A pattern in the head
/// (`if let P = e`, `while let P = e`, a let-chain's `&& let P = e`, `for P in e`) may hold braces
/// (`E::A { .. }`): it runs to its `=` or `in` at depth 0, and only then can a `{` open the body
/// (Rust allows no struct literal in the expression after it).
fn block_like_end(toks: &[Tok], from: usize) -> Option<usize> {
    let mut at = from;
    if toks.get(at).is_some_and(|t| t.is_punct("'")) {
        at += 3; // `'label :`
    }
    let head = at;
    let is_if = toks.get(at).is_some_and(|t| t.is_ident("if"));
    // Inside a pattern: until its `=` (after `let`) or `in` (after `for`).
    let mut pattern_ends_at: Option<&str> = None;
    while at < toks.len() {
        let t = &toks[at];
        if t.is_ident("let") {
            pattern_ends_at = Some("=");
        } else if t.is_ident("for") && at == head {
            pattern_ends_at = Some("in");
        } else if pattern_ends_at.is_some_and(|end| {
            (end == "=" && t.is_punct("=") && !is_fat_arrow(toks, at))
                || (end == "in" && t.is_ident("in"))
        }) {
            pattern_ends_at = None;
        }
        match toks[at].kind {
            TokKind::Open if pattern_ends_at.is_some() => at = match_delim(toks, at)?,
            TokKind::Open if toks[at].is_punct("{") => {
                let close = match_delim(toks, at)?;
                if is_if && toks.get(close + 1).is_some_and(|t| t.is_ident("else")) {
                    return match toks.get(close + 2) {
                        Some(t) if t.is_ident("if") => block_like_end(toks, close + 2),
                        Some(t) if t.is_punct("{") => match_delim(toks, close + 2),
                        _ => Some(close),
                    };
                }
                return Some(close);
            }
            TokKind::Open => at = match_delim(toks, at)?,
            TokKind::Close => return Some(at.saturating_sub(1)),
            _ if toks[at].is_punct(";") => return Some(at),
            _ => {}
        }
        at += 1;
    }
    None
}

/// Is the `=` at `at` the start of `=>`?
fn is_fat_arrow(toks: &[Tok], at: usize) -> bool {
    toks[at].kind == (TokKind::Punct { joint: true })
        && toks[at].text == "="
        && toks.get(at + 1).is_some_and(|t| t.is_punct(">"))
}

/// The `>` closing the generic arguments whose `<` is at `open`, nested `<..>` and groups skipped
/// (`->` is no closer); `None` when a `;`, `=>` or the enclosing group's end comes first.
fn angle_end(toks: &[Tok], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut at = open;
    while at < toks.len() {
        let t = &toks[at];
        match t.kind {
            TokKind::Open => at = match_delim(toks, at)?,
            TokKind::Close => return None,
            _ if t.is_punct(";") || is_fat_arrow(toks, at) => return None,
            _ if t.is_punct("<") => depth += 1,
            _ if t.is_punct(">") && !(at > 0 && toks[at - 1].is_punct("-")) => {
                depth -= 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
        at += 1;
    }
    None
}

/// The last token of the comma-separated element starting at `from` (a match arm's non-block body, a
/// field, a list element): its `,` at depth 0, or the last token before the enclosing group closes.
/// Depth counts groups, a closure's `|..|` parameters (a `|` where an expression starts) and
/// generic arguments (`<..>` after `::`, `as` or `->`); `stop_at_arrow` also ends it before `=>`.
fn element_end(toks: &[Tok], from: usize, stop_at_arrow: bool) -> Option<(usize, bool)> {
    let mut at = from;
    while at < toks.len() {
        let t = &toks[at];
        let prev = at.checked_sub(1).map(|p| &toks[p]);
        match t.kind {
            TokKind::Open => at = match_delim(toks, at)?,
            TokKind::Close => return Some((at.saturating_sub(1), false)),
            _ if t.is_punct(",") || t.is_punct(";") => return Some((at, false)),
            _ if stop_at_arrow && is_fat_arrow(toks, at) => return Some((at, true)),
            _ if t.is_punct("|")
                && !toks.get(at + 1).is_some_and(|n| n.is_punct("|"))
                && ((at == from && !stop_at_arrow)
                    || prev.is_some_and(|p| p.is_ident("move") || p.is_ident("return"))
                    || (prev.is_some_and(|p| p.is_punct("="))
                        && !(at >= 2
                            && matches!(toks[at - 2].kind, TokKind::Punct { .. })
                            && matches!(
                                toks[at - 2].text.as_str(),
                                "=" | "<"
                                    | ">"
                                    | "!"
                                    | "+"
                                    | "-"
                                    | "*"
                                    | "/"
                                    | "%"
                                    | "&"
                                    | "|"
                                    | "^"
                            )))) =>
            {
                // A closure's parameters: to the next `|` at depth 0.
                let mut k = at + 1;
                while k < toks.len() && !toks[k].is_punct("|") {
                    k = if toks[k].kind == TokKind::Open {
                        match_delim(toks, k)? + 1
                    } else {
                        k + 1
                    };
                }
                at = k;
            }
            _ if t.is_punct("<")
                && (prev.is_some_and(|p| p.is_punct(":") || p.is_ident("as"))
                    || (at >= 2 && toks[at - 2].is_ident("as"))
                    || (at >= 3 && toks[at - 2].is_punct(">") && toks[at - 3].is_punct("-"))) =>
            {
                if let Some(close) = angle_end(toks, at) {
                    at = close;
                }
            }
            _ => {}
        }
        at += 1;
    }
    None
}

/// Past the visibility (`pub`, `pub(..)`) and item modifiers (`unsafe`, `async`, `const`, `default`,
/// `extern` and its ABI) at `at`: the next token, and whether there was a visibility, a modifier. An
/// `unsafe {`/`async {` block or an `extern { }` block is no modifier.
fn item_head(toks: &[Tok], mut at: usize) -> Option<(usize, bool, bool)> {
    let start = at;
    if toks.get(at).is_some_and(|t| t.is_ident("pub")) {
        at += 1;
        if toks.get(at).is_some_and(|t| t.is_punct("(")) {
            at = match_delim(toks, at)? + 1;
        }
    }
    let visibility = at > start;
    let mut modifiers = false;
    while let Some(t) = toks.get(at) {
        let next = toks.get(at + 1);
        let extern_block = t.is_ident("extern")
            && (next.is_some_and(|n| n.is_punct("{"))
                || (next.is_some_and(|n| n.kind == TokKind::Literal)
                    && toks.get(at + 2).is_some_and(|n| n.is_punct("{"))));
        let modifier = t.kind == TokKind::Ident
            && matches!(
                ident(t),
                "unsafe" | "async" | "const" | "default" | "extern"
            )
            && !next.is_some_and(|n| n.is_punct("{") || n.is_ident("move"))
            && !extern_block;
        if !modifier {
            break;
        }
        modifiers = true;
        at += 1;
        // An ABI string after `extern`.
        if t.is_ident("extern") && toks.get(at).is_some_and(|n| n.kind == TokKind::Literal) {
            at += 1;
        }
    }
    Some((at, visibility, modifiers))
}

/// The last token of the item, statement, match arm or element an outer attribute at `from` (past
/// its outer attributes) applies to, by Rust's grammar: a `let` statement ends at its `;`; a
/// brace item (`struct`, `impl`, `mod` ..) at its body's `}` (or its `;`), another item at its
/// `;`; a block-like expression (`if`/`else`, `match`, `loop`, `while`, `for`, `unsafe`, a block)
/// at its last `}`; a macro call at its `{..}` group or its `;`; a match arm (a pattern before
/// `=>`) at its block body's `}` and an optional `,`, or at the `,` ending its body; anything else
/// at its `;` or `,`. `None` for a function (its attributes are its own) or an unclosed one.
fn item_end(toks: &[Tok], from: usize) -> Option<usize> {
    let mut at = from;
    while toks.get(at).is_some_and(|t| t.is_punct("#"))
        && toks.get(at + 1).is_some_and(|t| t.is_punct("["))
    {
        at = match_delim(toks, at + 1)? + 1;
    }
    let (at, visibility, modifiers) = item_head(toks, at)?;
    let item = visibility || modifiers;
    let tok = toks.get(at)?;
    let word = if tok.kind == TokKind::Ident {
        ident(tok)
    } else {
        ""
    };
    if word == "fn" {
        return None;
    }
    if word == "let" {
        return semi_end(toks, at);
    }
    if BRACE_ITEMS.contains(&word) || (word == "crate" && item) {
        // `extern crate x;` ends at its `;`, an `extern { }` block at its `}`.
        let mut k = at;
        while k < toks.len() {
            match toks[k].kind {
                TokKind::Open if toks[k].is_punct("{") => return match_delim(toks, k),
                TokKind::Open => k = match_delim(toks, k)?,
                TokKind::Close => return Some(k.saturating_sub(1)),
                _ if toks[k].is_punct(";") => return Some(k),
                _ => {}
            }
            k += 1;
        }
        return None;
    }
    if SEMI_ITEMS.contains(&word) || modifiers {
        return semi_end(toks, at);
    }
    if visibility {
        // A field (`pub x: T,`, a tuple field `pub T`).
        return element_end(toks, at, false).map(|(e, _)| e);
    }
    if BLOCK_LIKE.contains(&word) || tok.is_punct("{") || tok.is_punct("'") {
        return block_like_end(toks, at);
    }
    // A macro call: `path!{..}` ends at its group; `path!(..)` / `path![..]` at its `;`.
    if tok.kind == TokKind::Ident {
        let mut k = at;
        while toks.get(k + 1).is_some_and(|t| t.is_punct(":"))
            && toks.get(k + 3).is_some_and(|t| t.kind == TokKind::Ident)
        {
            k += 3;
        }
        if toks.get(k + 1).is_some_and(|t| t.is_punct("!"))
            && toks.get(k + 2).is_some_and(|t| t.kind == TokKind::Open)
        {
            if toks[k + 2].is_punct("{") {
                return match_delim(toks, k + 2);
            }
            return element_end(toks, at, false).map(|(e, _)| e);
        }
    }
    // A match arm (a pattern, then `=>`), or a statement or element.
    let (end, arm) = element_end(toks, at, true)?;
    if !arm {
        return Some(end);
    }
    let body = end + 2;
    let body_end = match toks.get(body) {
        Some(t) if t.is_punct("{") => match_delim(toks, body)?,
        Some(t) if t.kind == TokKind::Ident && BLOCK_LIKE.contains(&ident(t)) => {
            block_like_end(toks, body)?
        }
        Some(_) => return element_end(toks, body, false).map(|(e, _)| e),
        None => return None,
    };
    Some(if toks.get(body_end + 1).is_some_and(|t| t.is_punct(",")) {
        body_end + 1
    } else {
        body_end
    })
}

/// Does a clause go on at `at`, right behind a brace group: was that group part of an expression (`match r { .. },`,
/// `if a { .. } else { .. }`, `match r { .. } == s`), or does the body follow it (`ensures match r { .. } { .. }`)? Behind a body
/// stands the next item, and behind a loop's body the next statement: that may begin with `*`, `-` or one `&`, so these
/// three do not count, and a clause that goes on with one of them is read as if it ended.
fn clause_goes_on(toks: &[Tok], at: usize) -> bool {
    let Some(t) = toks.get(at) else { return false };
    let twice = |p: &str| t.is_punct(p) && toks.get(at + 1).is_some_and(|n| n.is_punct(p));
    t.is_ident("else")
        || twice("&")
        || twice("|")
        || [",", ".", "=", "+", "/", ">", "{"]
            .iter()
            .any(|p| t.is_punct(p))
}

/// From `from`, the last token of a ghost statement (`clause = false`: through its `;`, past every
/// group, or through the brace group after a `by`, as in `assert(p) by { .. }`) or clause (up to,
/// not including, the `{` of the body, or through the next `;`); never past the enclosing group.
fn ghost_end(toks: &[Tok], from: usize, clause: bool) -> usize {
    let mut at = from;
    let mut by = false;
    while at < toks.len() {
        let tok = &toks[at];
        match tok.kind {
            TokKind::Open if tok.is_punct("{") && clause => match match_delim(toks, at) {
                Some(close) if clause_goes_on(toks, close + 1) => at = close,
                _ => return at - 1,
            },
            TokKind::Open => match match_delim(toks, at) {
                Some(close) if tok.is_punct("{") && by => return close,
                Some(close) => at = close,
                None => return toks.len() - 1,
            },
            TokKind::Close => return at - 1,
            _ if tok.is_punct(";") => return at,
            _ if tok.is_ident("by") => by = true,
            _ => {}
        }
        at += 1;
    }
    toks.len().saturating_sub(1)
}

/// Per token of a file: inside ghost code of a `verus!` body (see the module docs).
fn ghost_tokens(toks: &[Tok]) -> Vec<bool> {
    let mut ghost = vec![false; toks.len()];
    for (open, close) in verus_bodies(toks) {
        let mut at = open + 1;
        while at < close {
            let tok = &toks[at];
            let next = toks.get(at + 1);
            let span = if tok.is_ident("proof") && next.is_some_and(|n| n.is_punct("{")) {
                match_delim(toks, at + 1).map(|c| (at, c))
            } else if (tok.is_ident("Ghost") || tok.is_ident("Tracked"))
                && next.is_some_and(|n| n.is_punct("("))
            {
                match_delim(toks, at + 1).map(|c| (at, c))
            } else if (tok.is_ident("assert") || tok.is_ident("assume"))
                && next.is_some_and(|n| !n.is_punct("!"))
            {
                Some((at, ghost_end(toks, at + 1, false)))
            } else if tok.is_ident("let")
                && next.is_some_and(|n| n.is_ident("ghost") || n.is_ident("tracked"))
                && toks
                    .get(at + 2)
                    .is_some_and(|n| !(n.is_punct("=") || n.is_punct(":") || n.is_punct(";")))
            {
                Some((at, ghost_end(toks, at + 2, false)))
            } else if tok.kind == TokKind::Ident && CLAUSES.contains(&ident(tok)) {
                Some((at, ghost_end(toks, at + 1, true)))
            } else {
                None
            };
            match span {
                Some((first, last)) if last >= first => {
                    ghost[first..=last.min(close)].fill(true);
                    at = last + 1;
                }
                _ => at += 1,
            }
        }
    }
    ghost
}

/// One function, its token range and what the rule knows of it.
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts about one function"
)]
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
    /// Read by rule `proof_reachable`: every shipped function's mentions count, ghost code's too.
    proof: bool,
    /// Exists only in a planted build: it runs nothing and is not judged.
    planted: bool,
    /// An entry point.
    entry: bool,
    /// Its planted controls (features, or the ids of the expected sites naming it).
    controls: BTreeSet<String>,
    /// Mentions its own tokens make (a nested function's are its own).
    mentions: HashSet<Mention<'a>>,
    /// The workspace's macros its own tokens name.
    macros: HashSet<&'a str>,
    /// The trait whose body holds it.
    trait_name: Option<&'a str>,
    /// The module names it lives under (its inline `mod`'s, else its file's), and its crate's name
    /// at a crate root.
    modules: Vec<String>,
    /// Defined in another function's body (not in an `impl` there): a free function whatever the
    /// parser's impl facts say.
    nested: bool,
    /// Names its parameters and `let` patterns bind, each with the first and last token where the
    /// binding is in force: a bare mention of one there that is not a call names the binding.
    bound: Vec<(&'a str, usize, usize)>,
}

impl Node<'_> {
    /// Code outside tests that a shipped build compiles.
    const fn shipped(&self) -> bool {
        !self.test && !self.planted
    }

    /// Exec code outside tests that a shipped build compiles: it can run and call. For rule
    /// `proof_reachable`, any function outside tests that a shipped build compiles: it can call.
    fn runs(&self) -> bool {
        self.shipped() && (self.proof || self.info.mode == FnMode::Exec)
    }

    /// Does a `proof_reachable` root (`f` glob, or `path.rs::f` / `path.rs::Type::f`) name it?
    fn named_by_root(&self, root: &str) -> bool {
        match root.split_once(".rs::") {
            Some((file, item)) => {
                self.file.path.strip_suffix(".rs") == Some(file)
                    && (item == self.info.name || item == self.qualified())
            }
            None => name_matches(&self.info.name, root),
        }
    }

    /// Its impl's self type (`None` for a free function, a nested one included).
    fn impl_self(&self) -> Option<&str> {
        self.info.impl_self.as_deref().filter(|_| !self.nested)
    }

    /// The trait its impl implements (`None` for a free function, a nested one included).
    fn impl_trait(&self) -> Option<&str> {
        self.info.impl_trait.as_deref().filter(|_| !self.nested)
    }

    const fn is_method(&self) -> bool {
        !self.nested
            && (self.info.impl_self.is_some()
                || self.info.impl_trait.is_some()
                || self.info.in_trait)
    }

    /// The name it is reported by: `Type::name` or `Trait::name` for a method, else `name`.
    fn qualified(&self) -> String {
        self.impl_self().or(self.trait_name).map_or_else(
            || self.info.name.clone(),
            |owner| format!("{owner}::{}", self.info.name),
        )
    }

    /// Does path qualifier `q` name its impl type, impl trait, trait, module or crate?
    fn answers_to(&self, q: &str) -> bool {
        self.impl_self() == Some(q)
            || self.impl_trait() == Some(q)
            || self.trait_name == Some(q)
            || self.modules.iter().any(|m| m == q)
    }

    /// Does expected site item `item` (`f`, `Type::f`, `Trait::f`) name it?
    fn named_by_site(&self, item: &str) -> bool {
        match item.rsplit_once("::") {
            Some((owner, name)) => {
                name == self.info.name
                    && (self.impl_self() == Some(owner)
                        || self.impl_trait() == Some(owner)
                        || self.trait_name == Some(owner))
            }
            None => item == self.info.name,
        }
    }

    /// Does allow entry item `item` name it exactly (`Type::f` or `Trait::f` for a method)?
    fn named_by_allow(&self, item: &str) -> bool {
        if self.is_method() {
            item == self.qualified()
        } else {
            item == self.info.name
        }
    }
}

/// What stands in front of a function's `fn`.
#[derive(Default)]
struct FnFront {
    /// Index of the first token of its outer attributes and modifiers (its `fn` without any).
    head: usize,
    entry: bool,
    test: bool,
    planted: bool,
    controls: BTreeSet<String>,
}

/// What the impl around a function implements.
#[derive(Default, Clone, Copy)]
enum ImplOf<'a> {
    /// No trait, or there is no impl.
    #[default]
    Nothing,
    Trait(&'a str),
    /// A trait the macro is given.
    Given,
}

/// A function written in a `macro_rules!` body.
#[derive(Default)]
struct MacroFn<'a> {
    /// Its name; `None` when the macro is given it (`fn $f`).
    name: Option<&'a str>,
    /// An entry point by its own attributes or modifiers, or `main`.
    entry: bool,
    of: ImplOf<'a>,
    /// Test or planted code: it runs nothing.
    skip: bool,
    mentions: HashSet<Mention<'a>>,
    macros: HashSet<&'a str>,
}

/// A `macro_rules!` body outside every function, read where the macro is used (rule
/// `planted_controls_reached`).
#[derive(Default)]
struct MacroBody<'a> {
    /// What it mentions outside its functions.
    mentions: HashSet<Mention<'a>>,
    macros: HashSet<&'a str>,
    fns: Vec<MacroFn<'a>>,
}

/// Where a function of a macro body stands: its first and last token.
struct MacroFnSpan<'a> {
    first: usize,
    last: usize,
    found: MacroFn<'a>,
}

/// Facts of the whole workspace the per-file pass reads.
struct Pre<'a> {
    /// Names of the `macro_rules!` macros (rule `planted_controls_reached`).
    macros: HashSet<&'a str>,
    /// Names of the functions written in their bodies.
    macro_fns: HashSet<&'a str>,
    /// Names of exec functions and of re-export renames: the only names worth recording.
    known: HashSet<&'a str>,
    /// Per file path: its module names (its file's, `#[path]` names, its crate's at a crate root).
    modules: HashMap<&'a str, Vec<String>>,
    /// `pub use path::f as g` anywhere outside test code: `g` -> the names it renames.
    reexport_renames: HashMap<&'a str, Vec<&'a str>>,
    /// Files an out-of-line `mod name;` gated on control features compiles: planted code, or test
    /// code when a test feature gates it too.
    gated_files: HashMap<&'a str, Gate>,
}

/// What the per-file pass gathers, from one file or merged from all.
#[derive(Default)]
struct Graph<'a> {
    nodes: Vec<Node<'a>>,
    /// Mentions outside every function in shipped code.
    top: HashSet<Mention<'a>>,
    /// The workspace's macros that shipped code outside every function names.
    top_macros: HashSet<&'a str>,
    /// Name -> the bodies of the shipped macros so named.
    macros: HashMap<&'a str, Vec<MacroBody<'a>>>,
    /// Names mentioned in test code.
    in_tests: HashSet<&'a str>,
    /// Trait names the workspace defines.
    traits: HashSet<&'a str>,
    /// Module or crate name -> names its visible `use` items re-export, and whether one is a glob.
    imports: HashMap<String, (HashSet<&'a str>, bool)>,
    /// `type` alias -> the identifiers of its target.
    aliases: HashMap<&'a str, Vec<&'a str>>,
    /// Rule `proof_reachable`: the mentions of each `broadcast group NAME { .. }` and
    /// `macro_rules! NAME { .. }` outside every function, by `NAME`; a mention of `NAME` from a
    /// reached function reaches them.
    groups: HashMap<&'a str, HashSet<Mention<'a>>>,
    /// Rule `proof_reachable`: the mentions of each file's `broadcast use` items outside every
    /// function, by file path; any reached function of the file reaches them.
    file_uses: HashMap<&'a str, HashSet<Mention<'a>>>,
}

impl Graph<'_> {
    fn merge(mut self, other: Self) -> Self {
        self.nodes.extend(other.nodes);
        self.top.extend(other.top);
        self.top_macros.extend(other.top_macros);
        for (name, bodies) in other.macros {
            self.macros.entry(name).or_default().extend(bodies);
        }
        for (name, ms) in other.groups {
            self.groups.entry(name).or_default().extend(ms);
        }
        for (file, ms) in other.file_uses {
            self.file_uses.entry(file).or_default().extend(ms);
        }
        self.in_tests.extend(other.in_tests);
        self.traits.extend(other.traits);
        for (module, (names, glob)) in other.imports {
            let e = self.imports.entry(module).or_default();
            e.0.extend(names);
            e.1 |= glob;
        }
        for (alias, targets) in other.aliases {
            self.aliases.entry(alias).or_default().extend(targets);
        }
        self
    }
}

/// Per line of one file, what its items' `cfg`s keep (the parser's spans of gated items).
struct LineGates {
    gates: Vec<Gate>,
    default: Gate,
}

impl LineGates {
    fn at(&self, line: u32) -> Gate {
        self.gates
            .get(line as usize)
            .copied()
            .unwrap_or(self.default)
    }
}

/// The module name of a file from its path in its crate (`src/a/b.rs` and `src/a/b/mod.rs`: `b`);
/// `None` for a crate root (`src/lib.rs`, `src/main.rs`, `src/bin/*.rs`, `build.rs`, `tests/x.rs`).
fn file_module(rel: &str) -> Option<String> {
    let stem = rel.strip_suffix(".rs")?;
    let in_src = stem.strip_prefix("src/");
    if matches!(stem, "src/lib" | "src/main" | "build")
        || in_src.is_some_and(|s| s.strip_prefix("bin/").is_some_and(|b| !b.contains('/')))
        || ["tests/", "examples/", "benches/"]
            .iter()
            .any(|d| stem.strip_prefix(d).is_some_and(|s| !s.contains('/')))
    {
        return None;
    }
    let stem = stem.strip_suffix("/mod").unwrap_or(stem);
    Some(stem.rsplit('/').next().unwrap_or(stem).to_string())
}

/// `a/b/../c` -> `a/c`.
fn normalize(path: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    for seg in path.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                out.pop();
            }
            s => out.push(s),
        }
    }
    out.join("/")
}

/// The mention the identifier at `at` makes, by how it is written ([`Mention`]).
fn mention(toks: &[Tok], at: usize) -> Mention<'_> {
    let name = ident(&toks[at]);
    let is = |k: usize, s: &str| toks.get(k).is_some_and(|t| t.is_punct(s));
    if at >= 1 && is(at - 1, ".") && !(at >= 2 && is(at - 2, ".")) {
        return Mention::Method(name);
    }
    if at >= 2 && is(at - 1, ":") && is(at - 2, ":") {
        let Some(q) = at.checked_sub(3).map(|k| &toks[k]) else {
            return Mention::Any(name);
        };
        if q.kind != TokKind::Ident
            || (at >= 4 && is(at - 4, "$"))
            || matches!(ident(q), "crate" | "self" | "super")
        {
            return Mention::Any(name);
        }
        return Mention::Path(ident(q), name);
    }
    Mention::Bare(name)
}

/// The names of the `macro_rules!` macros, and of the functions written in their bodies.
fn macro_names(files: &[ParsedFile]) -> (HashSet<&str>, HashSet<&str>) {
    let (mut macros, mut fns) = (HashSet::new(), HashSet::new());
    for f in files {
        let toks = &f.tokens;
        for (open, close) in macro_bodies(toks) {
            macros.insert(ident(&toks[open - 1]));
            fns.extend(
                (open..close)
                    .filter(|&k| toks[k].is_ident("fn") && toks[k + 1].kind == TokKind::Ident)
                    .map(|k| ident(&toks[k + 1])),
            );
        }
    }
    (macros, fns)
}

/// The last token of the function whose `fn` is at `from`, in a macro body: the `}` of its body, or its `;`. A brace
/// group that an expression of its clauses goes on after (`requires match x { .. } == y`), or that the body follows
/// (`ensures match x { .. } { .. }`), is no body.
fn macro_fn_end(toks: &[Tok], from: usize) -> Option<usize> {
    let mut k = from + 1;
    while k < toks.len() {
        match toks[k].kind {
            TokKind::Open => {
                let close = match_delim(toks, k)?;
                let goes_on = toks.get(close + 1).is_some_and(|t| {
                    [
                        ",", ".", "&", "|", "=", "+", "-", "*", "/", "<", ">", "?", ")", "{",
                    ]
                    .iter()
                    .any(|p| t.is_punct(p))
                });
                if toks[k].is_punct("{") && !goes_on {
                    return Some(close);
                }
                k = close;
            }
            TokKind::Close => return Some(k.saturating_sub(1)),
            _ if toks[k].is_punct(";") => return Some(k),
            _ => {}
        }
        k += 1;
    }
    None
}

/// What the impl whose `{` is at `open` implements, `impl` at `from`.
fn impl_of(toks: &[Tok], from: usize, open: usize) -> ImplOf<'_> {
    let mut depth = 0usize;
    let mut last: Option<usize> = None;
    for k in from + 1..open {
        let t = &toks[k];
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => depth = depth.saturating_sub(1),
            _ if t.is_punct("<") => depth += 1,
            _ if t.is_punct(">") && !toks[k - 1].is_punct("-") => depth = depth.saturating_sub(1),
            _ if depth > 0 => {}
            // `for<'a>` is a bound, not the end of the trait.
            _ if t.is_ident("for") && !toks.get(k + 1).is_some_and(|n| n.is_punct("<")) => {
                return last
                    .filter(|&l| !toks[l - 1].is_punct("$"))
                    .map_or(ImplOf::Given, |l| ImplOf::Trait(ident(&toks[l])));
            }
            TokKind::Ident => last = Some(k),
            _ => {}
        }
    }
    ImplOf::Nothing
}

/// The token ranges `(open, close)` of every `macro_rules!` body.
fn macro_bodies(toks: &[Tok]) -> Vec<(usize, usize)> {
    (0..toks.len().saturating_sub(3))
        .filter(|&k| {
            toks[k].is_ident("macro_rules")
                && toks[k + 1].is_punct("!")
                && toks[k + 2].kind == TokKind::Ident
        })
        .filter_map(|k| match_delim(toks, k + 3).map(|close| (k + 3, close)))
        .collect()
}

/// `pub use path::f as g` (or `pub(..)`) outside test code, from the parser's renames: `g` stands
/// for `f` in every file.
fn reexport_renames(files: &[ParsedFile]) -> HashMap<&str, Vec<&str>> {
    let mut out: HashMap<&str, Vec<&str>> = HashMap::new();
    for f in files.iter().filter(|f| !f.is_test_file) {
        let toks = &f.tokens;
        for r in f.use_renames.iter().filter(|r| !f.is_test_line(r.line)) {
            // Back to the item's `use` keyword, then its visibility.
            let at = f
                .token_index((r.line, r.col))
                .min(toks.len().saturating_sub(1));
            let Some(k) = (0..=at)
                .rev()
                .take_while(|&k| !toks[k].is_punct(";"))
                .find(|&k| toks[k].is_ident("use"))
            else {
                continue;
            };
            let visible = k >= 1
                && (toks[k - 1].is_ident("pub")
                    || (toks[k - 1].is_punct(")")
                        && match_open(toks, k - 1)
                            .is_some_and(|o| o > 0 && toks[o - 1].is_ident("pub"))));
            if visible {
                out.entry(r.rename.as_str())
                    .or_default()
                    .push(r.name.as_str());
            }
        }
    }
    out
}

/// A file's facts the per-file pass needs besides the file.
struct FileCtx<'p, 'a> {
    krate: Option<&'p str>,
    pre: &'p Pre<'a>,
    test_features: &'p BTreeSet<String>,
}

impl Rule {
    fn is_control(&self, feature: &str) -> bool {
        self.p.features.iter().any(|g| name_matches(feature, g))
    }

    /// A feature only development builds turn on (`dev_features`), read like a test feature.
    fn is_dev(&self, feature: &str) -> bool {
        self.p.dev_features.iter().any(|g| name_matches(feature, g))
    }

    /// Is the token the name of the compiler cfg whose value names a control?
    fn is_cfg_key(&self, t: &Tok) -> bool {
        self.p.cfg_key.as_deref().is_some_and(|k| t.is_ident(k))
    }

    /// The line spans of what a predicate on `cfg_key` keeps out of the shipped build. The parser records such spans
    /// only for predicates on features alone ([`ParsedFile::feature_spans`]); a `use` item is judged by its line.
    fn key_spans(
        &self,
        file: &ParsedFile,
        nodes: &[Node<'_>],
        test_feature: &dyn Fn(&str) -> bool,
    ) -> Vec<(u32, u32)> {
        let toks = &file.tokens;
        if !toks.iter().any(|t| self.is_cfg_key(t)) {
            return Vec::new();
        }
        let mut out: Vec<(u32, u32)> = nodes
            .iter()
            .filter(|n| {
                (n.planted || n.test) && toks[n.head..n.start].iter().any(|t| self.is_cfg_key(t))
            })
            .map(|n| (toks[n.head].line, toks[n.end].line))
            .collect();
        for at in (0..toks.len()).filter(|&k| toks[k].is_punct("#")) {
            let Some(attr) = self.attr(toks, at, test_feature) else {
                continue;
            };
            let shipped = attr.cfg.is_none_or(|v| Value::gate(v) == Gate::Shipped);
            if attr.inner || shipped || !toks[at..attr.end].iter().any(|t| self.is_cfg_key(t)) {
                continue;
            }
            if let Some(last) = item_end(toks, attr.end + 1) {
                out.push((toks[at].line, toks[last].line));
            }
        }
        out
    }

    /// The value of the predicate `toks`, and the control features it names. `test_feature`: is a
    /// feature in `[ast] test_features` for this file's crate?
    fn eval(
        &self,
        toks: &[Tok],
        test_feature: &dyn Fn(&str) -> bool,
        named: &mut BTreeSet<String>,
    ) -> Value {
        let Some(first) = toks.first() else {
            return Value::UNKNOWN;
        };
        if first.kind != TokKind::Ident {
            return Value::UNKNOWN;
        }
        if (first.is_ident("not") || first.is_ident("any") || first.is_ident("all"))
            && toks.get(1).is_some_and(|t| t.is_punct("("))
            && let Some(close) = match_delim(toks, 1)
        {
            let vals: Vec<Value> = split_commas(&toks[2..close])
                .into_iter()
                .map(|p| self.eval(p, test_feature, named))
                .collect();
            let shipped: Vec<Tri> = vals.iter().map(|v| v.shipped).collect();
            let test: Vec<Tri> = vals.iter().map(|v| v.test).collect();
            return match first.text.as_str() {
                "not" => vals.first().map_or(Value::UNKNOWN, |v| Value {
                    shipped: v.shipped.not(),
                    test: v.test.not(),
                }),
                "all" => Value {
                    shipped: Tri::all(&shipped),
                    test: Tri::all(&test),
                },
                _ => Value {
                    shipped: Tri::any(&shipped),
                    test: Tri::any(&test),
                },
            };
        }
        if first.is_ident("test") && toks.len() == 1 {
            return Value {
                shipped: Tri::False,
                test: Tri::True,
            };
        }
        if self.is_cfg_key(first)
            && toks.get(1).is_some_and(|t| t.is_punct("="))
            && let Some(v) = toks.get(2).and_then(Tok::str_value)
        {
            named.insert(v.to_string());
            return Value {
                shipped: Tri::False,
                test: Tri::False,
            };
        }
        if first.is_ident("feature")
            && toks.get(1).is_some_and(|t| t.is_punct("="))
            && let Some(v) = toks.get(2).and_then(Tok::str_value)
        {
            if self.is_control(v) {
                named.insert(v.to_string());
                return Value {
                    shipped: Tri::False,
                    test: Tri::False,
                };
            }
            if test_feature(v) {
                return Value {
                    shipped: Tri::False,
                    test: Tri::True,
                };
            }
        }
        Value::UNKNOWN
    }

    /// The attribute whose `#` is at `hash` (outer `#[..]` or inner `#![..]`), if one starts there.
    fn attr(&self, toks: &[Tok], hash: usize, test_feature: &dyn Fn(&str) -> bool) -> Option<Attr> {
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
                attr.cfg = Some(self.eval(args, test_feature, &mut attr.controls));
            }
            (Some(p), Some(args)) if p.is_ident("cfg_attr") => {
                // A `cfg_attr` that applies only lint levels or docs (`allow(dead_code)` on a planted
                // control's helper) changes no code: it names no control.
                let pieces = split_commas(args);
                let lint_only = pieces.iter().skip(1).all(|a| {
                    a.first().is_some_and(|t| {
                        matches!(
                            ident(t),
                            "allow" | "warn" | "deny" | "forbid" | "expect" | "doc"
                        )
                    })
                });
                for piece in pieces.into_iter().filter(|_| !lint_only) {
                    for (at, tok) in piece.iter().enumerate() {
                        if tok.is_ident("feature") || self.is_cfg_key(tok) {
                            self.eval(&piece[at..], test_feature, &mut attr.controls);
                        }
                    }
                }
            }
            _ => {}
        }
        Some(attr)
    }

    fn line_gates(
        &self,
        file: &ParsedFile,
        file_test: bool,
        test_feature: &dyn Fn(&str) -> bool,
    ) -> LineGates {
        let default = if file_test { Gate::Test } else { Gate::Shipped };
        let len = file.lines as usize + 2;
        let mut gates = vec![default; len];
        for (first, last, features) in &file.feature_spans {
            let ours = |x: &String| self.is_control(x) || test_feature(x);
            if !features.is_empty() && features.iter().all(ours) {
                let gate = if features.iter().any(|x| test_feature(x)) {
                    Gate::Test
                } else {
                    Gate::Planted
                };
                for g in &mut gates[*first as usize..=(*last as usize).min(len - 1)] {
                    if *g == Gate::Shipped {
                        *g = gate;
                    }
                }
            }
        }
        for &(first, last) in &file.test_spans {
            gates[first as usize..=(last as usize).min(len - 1)].fill(Gate::Test);
        }
        LineGates { gates, default }
    }

    /// The nodes of one file, sorted by head: their token ranges, outer attributes and modifiers.
    fn file_nodes<'a>(
        &self,
        file: &'a ParsedFile,
        file_test: bool,
        test_feature: &dyn Fn(&str) -> bool,
    ) -> Vec<Node<'a>> {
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
                proof: self.mode == Mode::Proof,
                planted: false,
                // Rule `proof_reachable` marks its roots once the whole graph is known.
                entry: self.mode == Mode::Planted
                    && (info.name == "main"
                        || self.p.roots.iter().any(|r| name_matches(&info.name, r))),
                controls: BTreeSet::new(),
                mentions: HashSet::new(),
                macros: HashSet::new(),
                trait_name: None,
                modules: Vec::new(),
                nested: false,
                bound: info
                    .params
                    .iter()
                    .filter_map(|p| p.name.as_deref())
                    .map(|n| (n, start, end))
                    .collect(),
            };
            let front = self.fn_front(toks, start, test_feature);
            node.head = front.head;
            node.entry |= self.mode == Mode::Planted && front.entry;
            node.test |= front.test;
            node.planted |= front.planted;
            node.controls.extend(front.controls);
            out.push(node);
        }
        out.sort_by_key(|n| (n.head, std::cmp::Reverse(n.end)));
        out
    }

    /// What stands in front of the `fn` at `start`: modifiers (`pub(crate)`, `extern "C"`) and outer attributes.
    fn fn_front(&self, toks: &[Tok], start: usize, test_feature: &dyn Fn(&str) -> bool) -> FnFront {
        let mut front = FnFront {
            head: start,
            ..FnFront::default()
        };
        while front.head > 0 {
            let head = front.head;
            let tok = &toks[head - 1];
            if tok.kind == TokKind::Ident && MODIFIERS.contains(&ident(tok)) {
                front.entry |= tok.is_ident("extern");
                front.head -= 1;
            } else if tok.kind == TokKind::Literal {
                front.head -= 1;
            } else if tok.is_punct(")") {
                match match_open(toks, head - 1) {
                    Some(open) => front.head = open,
                    None => break,
                }
            } else if tok.is_punct("]")
                && let Some(open) = match_open(toks, head - 1)
                && open > 0
                && toks[open - 1].is_punct("#")
            {
                front.head = open - 1;
                if let Some(attr) = self.attr(toks, front.head, test_feature) {
                    let (entry, test) = marker(toks, front.head, attr.end);
                    front.entry |= entry;
                    front.test |= test;
                    match attr.cfg.map(Value::gate) {
                        Some(Gate::Test) => front.test = true,
                        Some(Gate::Planted) => front.planted = true,
                        _ => {}
                    }
                    front.controls.extend(attr.controls);
                }
            } else {
                break;
            }
        }
        front
    }

    /// The functions written in the macro body between tokens `open` and `close`, by position.
    fn macro_fns<'a>(
        &self,
        toks: &'a [Tok],
        (open, close): (usize, usize),
        test_feature: &dyn Fn(&str) -> bool,
    ) -> Vec<MacroFnSpan<'a>> {
        let mut out: Vec<MacroFnSpan<'a>> = Vec::new();
        let mut impls: Vec<(usize, usize, ImplOf<'a>)> = Vec::new();
        let mut k = open + 1;
        while k < close {
            if toks[k].is_ident("impl")
                && (toks[k - 1].kind != TokKind::Ident
                    || toks[k - 1].is_ident("unsafe")
                    || toks[k - 1].is_ident("default"))
                && !toks[k - 1].is_punct(">")
                && !toks[k - 1].is_punct(":")
                && let Some(body) = (k + 1..close)
                    .find(|&b| toks[b].is_punct("{") || toks[b].is_punct(";"))
                    .filter(|&b| toks[b].is_punct("{"))
                && let Some(end) = match_delim(toks, body)
            {
                impls.push((body, end, impl_of(toks, k, body)));
            }
            let given = toks[k + 1].is_punct("$");
            if toks[k].is_ident("fn")
                && (given || toks[k + 1].kind == TokKind::Ident)
                && let Some(last) = macro_fn_end(toks, k).filter(|&e| e < close)
            {
                let front = self.fn_front(toks, k, test_feature);
                let name = (!given).then(|| ident(&toks[k + 1]));
                out.push(MacroFnSpan {
                    first: front.head.max(open + 1),
                    last,
                    found: MacroFn {
                        name,
                        entry: front.entry || name == Some("main"),
                        of: impls
                            .iter()
                            .filter(|i| i.0 < k && last <= i.1)
                            .max_by_key(|i| i.0)
                            .map_or(ImplOf::Nothing, |i| i.2),
                        skip: front.test || front.planted,
                        ..MacroFn::default()
                    },
                });
                k = last;
            }
            k += 1;
        }
        out
    }

    /// One file's nodes, mentions and facts.
    #[allow(clippy::too_many_lines, reason = "one pass over the tokens")]
    fn gather<'a>(&self, file: &'a ParsedFile, fc: &FileCtx<'_, 'a>) -> Graph<'a> {
        let mut graph = Graph::default();
        let toks = &file.tokens;
        let test_feature = |x: &str| listed(fc.test_features, fc.krate, x) || self.is_dev(x);
        let module_gate = fc.pre.gated_files.get(file.path.as_str()).copied();
        let file_test = file.is_test_file
            || self.test_callers.is_match(&file.path)
            || module_gate == Some(Gate::Test);
        let lines = self.line_gates(file, file_test, &test_feature);
        let mut nodes = self.file_nodes(file, file_test, &test_feature);
        let key_spans = self.key_spans(file, &nodes, &test_feature);
        // Is the `use` item at the line in the shipped build?
        let shipped_use = |line: u32| {
            lines.at(line) == Gate::Shipped
                && !key_spans.iter().any(|&(a, b)| a <= line && line <= b)
        };
        let ghost = ghost_tokens(toks);
        // The closing token of each opening one, and the groups open at the walk's token.
        let mut close_of = vec![usize::MAX; toks.len()];
        let mut opens: Vec<usize> = Vec::new();
        for (k, t) in toks.iter().enumerate() {
            match t.kind {
                TokKind::Open => opens.push(k),
                TokKind::Close => {
                    if let Some(o) = opens.pop() {
                        close_of[o] = k;
                    }
                }
                _ => {}
            }
        }
        let mut groups: Vec<usize> = Vec::new();
        // The tokens of the `let` pattern being read: its names are definitions, not mentions.
        let mut pattern: (usize, usize) = (0, 0);
        // Outer attributes of functions are read by `file_nodes`.
        let mut fn_attr = vec![false; toks.len()];
        for node in &nodes {
            fn_attr[node.head..node.start].fill(true);
        }
        // `use .. as`: rename -> original, outside test and planted code.
        let renames: HashMap<&'a str, &'a str> = file
            .use_renames
            .iter()
            .filter(|r| shipped_use(r.line))
            .map(|r| (r.rename.as_str(), r.name.as_str()))
            .collect();
        // What a bare `f` can name here: the file's free functions, its `use` imports, a glob.
        let local_free: HashSet<&'a str> = file.fns.iter().map(|x| x.name.as_str()).collect();
        let mut imported: HashMap<&'a str, Vec<Option<&'a str>>> = HashMap::new();
        let mut glob = false;
        for u in file.use_paths.iter().filter(|u| shipped_use(u.line)) {
            let segs: Vec<&'a str> = u.path.split("::").collect();
            match segs.as_slice() {
                [.., "*"] => glob = true,
                [.., q, last] => imported.entry(last).or_default().push(Some(q)),
                [last] => imported.entry(last).or_default().push(None),
                [] => {}
            }
        }
        let macro_bodies = macro_bodies(toks);
        // Rule `planted_controls_reached`: the bodies outside every function, each with its functions.
        let mut bodies: Vec<(usize, usize, MacroBody<'a>, Vec<MacroFnSpan<'a>>)> = Vec::new();
        if self.mode == Mode::Planted {
            for &(open, close) in &macro_bodies {
                if !nodes.iter().any(|n| n.head <= open && close <= n.end) {
                    let fns = self.macro_fns(toks, (open, close), &test_feature);
                    bodies.push((open, close, MacroBody::default(), fns));
                }
            }
        }
        // Names this file's visible `use` items re-export, and whether one is a glob.
        let mut reexports: (HashSet<&'a str>, bool) = (HashSet::new(), false);
        // Items (not functions) a control `cfg` switches: (first token, last token, controls, gate).
        let mut gated: Vec<(usize, usize, BTreeSet<String>, Gate)> = Vec::new();
        let mut file_gate = if module_gate == Some(Gate::Planted) {
            Gate::Planted
        } else {
            Gate::Shipped
        };
        // The last token of the outermost test or planted region (not a function) open so far.
        let mut region: Option<(usize, Gate)> = None;
        // Inline `mod name { }`, `trait Name { }` and `impl .. { }` bodies: (open, close, name).
        let mut mods: Vec<(usize, usize, &'a str)> = Vec::new();
        let mut traits: Vec<(usize, usize, &'a str)> = Vec::new();
        let mut impls: Vec<(usize, usize)> = Vec::new();
        let mut stack: Vec<usize> = Vec::new();
        let mut next = 0usize;
        let mut attr_end = 0usize;
        // Rule `proof_reachable`: the last token of the `broadcast use` item being read, and of
        // the named group or macro body being read with its name.
        let mut bcast: Option<usize> = None;
        let mut group: Option<(usize, &'a str)> = None;
        let mut at = 0usize;
        while at < toks.len() {
            while stack.last().is_some_and(|&s| nodes[s].end < at) {
                stack.pop();
            }
            while next < nodes.len() && nodes[next].head <= at {
                if nodes[next].end >= at {
                    stack.push(next);
                }
                next += 1;
            }
            let owner = stack.last().copied();
            let tok = &toks[at];
            let prev = at.checked_sub(1).map(|p| &toks[p]);
            match tok.kind {
                TokKind::Open => groups.push(at),
                TokKind::Close => {
                    groups.pop();
                }
                _ => {}
            }
            // Rule `proof_reachable`: a `broadcast use` item mentions the lemmas and groups it names.
            if self.mode == Mode::Proof
                && tok.is_ident("use")
                && prev.is_some_and(|p| p.is_ident("broadcast"))
            {
                bcast = Some(semi_end(toks, at).unwrap_or(at));
            }
            // Rule `proof_reachable`: a `broadcast group NAME { .. }` or `macro_rules! NAME { .. }`
            // outside every function holds the mentions a use of `NAME` makes.
            if self.mode == Mode::Proof && owner.is_none() && group.is_none_or(|(e, _)| e < at) {
                let named =
                    if tok.is_ident("group") && prev.is_some_and(|p| p.is_ident("broadcast")) {
                        toks.get(at + 1)
                            .filter(|t| t.kind == TokKind::Ident)
                            .map(|t| (ident(t), at + 2))
                    } else if tok.is_ident("macro_rules")
                        && toks.get(at + 1).is_some_and(|t| t.is_punct("!"))
                    {
                        toks.get(at + 2)
                            .filter(|t| t.kind == TokKind::Ident)
                            .map(|t| (ident(t), at + 3))
                    } else {
                        None
                    };
                if let Some((name, open)) = named
                    && let Some(close) = match_delim(toks, open)
                {
                    group = Some((close, name));
                }
            }
            // A `use` item calls nothing.
            if bcast.is_none_or(|e| at > e)
                && tok.is_ident("use")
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
                // A visible `use` (`pub`, `pub(crate)`) is a re-export: record the names it exports.
                let visible = prev.is_some_and(|p| p.is_ident("pub"))
                    || (prev.is_some_and(|p| p.is_punct(")"))
                        && match_open(toks, at - 1)
                            .is_some_and(|o| o > 0 && toks[o - 1].is_ident("pub")));
                let from = at;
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
                if visible && shipped_use(tok.line) {
                    let item = &toks[from + 1..at.min(toks.len())];
                    for (k, t) in item.iter().enumerate() {
                        let next = item.get(k + 1);
                        if t.is_punct("*") {
                            reexports.1 = true;
                        } else if t.kind == TokKind::Ident
                            && next.is_none_or(|n| {
                                n.is_punct(",") || n.is_punct("}") || n.is_ident("as")
                            })
                        {
                            reexports.0.insert(ident(t));
                        }
                    }
                }
                at += 1;
                continue;
            }
            // `impl` item bodies (not `-> impl Trait`), to tell a method from a nested function.
            if tok.is_ident("impl")
                && prev.is_none_or(|p| {
                    p.is_punct(";")
                        || p.is_punct("{")
                        || p.is_punct("}")
                        || p.is_punct("]")
                        || p.is_ident("unsafe")
                        || p.is_ident("default")
                })
                && let Some(open) = (at + 1..toks.len())
                    .find(|&k| toks[k].is_punct("{") || toks[k].is_punct(";"))
                    .filter(|&k| toks[k].is_punct("{"))
            {
                impls.push((open, close_of[open]));
            }
            // A `let` binds its pattern's names from the end of the statement to the end of its block;
            // an `if let`/`while let` binds them in its body. A struct pattern's field name (`f: pat`)
            // and a path (`Some(..)`, `E::V { .. }`) bind nothing.
            if tok.is_ident("let")
                && let Some(o) = owner
            {
                let mut names: Vec<&'a str> = Vec::new();
                let mut depth = 0usize;
                let mut k = at + 1;
                while k < toks.len() {
                    let t = &toks[k];
                    match t.kind {
                        TokKind::Open => depth += 1,
                        TokKind::Close if depth == 0 => break,
                        TokKind::Close => depth -= 1,
                        _ if depth == 0
                            && (t.is_punct("=") || t.is_punct(":") || t.is_punct(";")) =>
                        {
                            break;
                        }
                        TokKind::Ident
                            if !matches!(ident(t), "mut" | "ref" | "ghost" | "tracked" | "box") =>
                        {
                            let next = toks.get(k + 1);
                            let path_next = next.is_some_and(|n| n.kind == TokKind::Open)
                                || (next.is_some_and(|n| n.is_punct(":"))
                                    && toks.get(k + 2).is_some_and(|n| n.is_punct(":")));
                            let field = depth > 0
                                && next.is_some_and(|n| n.is_punct(":"))
                                && !toks.get(k + 2).is_some_and(|n| n.is_punct(":"));
                            let path_prev =
                                k >= 2 && toks[k - 1].is_punct(":") && toks[k - 2].is_punct(":");
                            if !(path_next || field || path_prev) {
                                names.push(ident(t));
                            }
                        }
                        _ => {}
                    }
                    k += 1;
                }
                pattern = (at + 1, k);
                let conditional = prev
                    .is_some_and(|p| p.is_ident("if") || p.is_ident("while") || p.is_punct("&"));
                let span = if conditional {
                    (k..toks.len())
                        .find(|&b| toks[b].is_punct("{"))
                        .map(|b| (b, close_of[b]))
                } else {
                    semi_end(toks, at)
                        .map(|semi| (semi, groups.last().map_or(nodes[o].end, |&g| close_of[g])))
                };
                if let Some((first, last)) = span {
                    nodes[o]
                        .bound
                        .extend(names.into_iter().map(|n| (n, first, last)));
                }
            }
            // Inline modules and trait bodies, for qualifiers and site names.
            if (tok.is_ident("mod") || tok.is_ident("trait"))
                && let Some(name) = toks.get(at + 1).filter(|t| t.kind == TokKind::Ident)
                && let Some(open) = (at + 2..toks.len())
                    .find(|&k| toks[k].is_punct("{") || toks[k].is_punct(";"))
                    .filter(|&k| toks[k].is_punct("{"))
                && let Some(close) = match_delim(toks, open)
            {
                let list = if tok.is_ident("mod") {
                    &mut mods
                } else {
                    &mut traits
                };
                list.push((open, close, ident(name)));
            }
            // Attributes and `cfg!`: planted controls, test and planted regions.
            if tok.is_punct("#")
                && at >= attr_end
                && let Some(attr) = self.attr(toks, at, &test_feature)
            {
                attr_end = attr.end;
                let gate = attr.cfg.map_or(Gate::Shipped, Value::gate);
                if !fn_attr[at] && (!attr.controls.is_empty() || gate != Gate::Shipped) {
                    let range = if attr.inner {
                        // A file's or a module body's own `#![cfg]`: the whole enclosing group.
                        let range = enclosing_group(toks, at);
                        if range.is_none() && gate != Gate::Shipped {
                            file_gate = gate;
                        }
                        Some(range.unwrap_or((0, toks.len())))
                    } else {
                        item_end(toks, attr.end + 1).map(|last| (at, last))
                    };
                    if let Some((first, last)) = range {
                        if gate != Gate::Shipped && region.is_none_or(|(u, _)| u < at) {
                            region = Some((last, gate));
                        }
                        gated.push((first, last, attr.controls.clone(), gate));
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
                self.eval(&toks[at + 3..close], &test_feature, &mut named);
                nodes[o].controls.extend(named);
            }
            // Mentions.
            let mut found: Vec<Mention<'a>> = Vec::new();
            let in_pattern = pattern.0 <= at && at < pattern.1;
            if tok.kind == TokKind::Ident
                && (self.mode == Mode::Proof || !ghost[at])
                && !in_pattern
                && !prev.is_some_and(|p| p.is_ident("fn") || p.is_ident("mod"))
            {
                found.push(mention(toks, at));
            } else if tok.kind == TokKind::Literal
                && at < attr_end
                && at >= 2
                && toks[at - 1].is_punct("=")
                && FN_KEYS.contains(&ident(&toks[at - 2]))
                && let Some(text) = tok.str_value()
            {
                found.extend(words(text).map(Mention::Any));
            }
            // A bare name a parameter or `let` binds, not called, names the binding.
            if let (Some(Mention::Bare(n)), Some(o)) = (found.first().copied(), owner)
                && !toks.get(at + 1).is_some_and(|t| t.is_punct("("))
                && !(toks.get(at + 1).is_some_and(|t| t.is_punct(":"))
                    && toks.get(at + 2).is_some_and(|t| t.is_punct(":")))
                && nodes[o]
                    .bound
                    .iter()
                    .any(|&(b, first, last)| b == n && first <= at && at <= last)
            {
                found.clear();
            }
            // A re-export rename anywhere stands for its original: a name for any function so named,
            // a path qualifier for the item it renames.
            let mut reexported: Vec<Mention<'a>> = found
                .iter()
                .flat_map(|m| fc.pre.reexport_renames.get(m.name()).into_iter().flatten())
                .map(|&o| Mention::Any(o))
                .collect();
            for m in &found {
                if let Mention::Path(q, n) = *m {
                    reexported.extend(
                        fc.pre
                            .reexport_renames
                            .get(q)
                            .into_iter()
                            .flatten()
                            .map(|&o| Mention::Path(o, n)),
                    );
                }
            }
            found.extend(reexported);
            // A rename in this file stands for its original.
            let translated: Vec<Mention<'a>> = found
                .iter()
                .filter_map(|&m| match m {
                    Mention::Bare(n) => renames.get(n).map(|&o| Mention::Bare(o)),
                    Mention::Method(_) | Mention::InFile(..) => None,
                    Mention::Path(q, n) => renames
                        .get(q)
                        .map(|&o| Mention::Path(o, n))
                        .or_else(|| renames.get(n).map(|&o| Mention::Path(q, o))),
                    Mention::Any(n) => renames.get(n).map(|&o| Mention::Any(o)),
                })
                .collect();
            found.extend(translated);
            found.retain(|m| fc.pre.known.contains(m.name()));
            // The macros it names: any mention, since a macro can be handed to another one.
            let mut macros: Vec<&'a str> = Vec::new();
            let defined =
                at >= 2 && toks[at - 1].is_punct("!") && toks[at - 2].is_ident("macro_rules");
            if tok.kind == TokKind::Ident && !(ghost[at] || in_pattern || defined) {
                let name = ident(tok);
                macros.extend(
                    std::iter::once(name)
                        .chain(renames.get(name).copied())
                        .chain(
                            fc.pre
                                .reexport_renames
                                .get(name)
                                .into_iter()
                                .flatten()
                                .copied(),
                        )
                        .filter(|n| fc.pre.macros.contains(n)),
                );
            }
            if !found.is_empty() || !macros.is_empty() {
                let in_region = region.filter(|(u, _)| at <= *u).map(|(_, g)| g);
                let gate = [
                    file_gate,
                    in_region.unwrap_or(Gate::Shipped),
                    lines.at(tok.line),
                ]
                .into_iter()
                .find(|g| *g != Gate::Shipped)
                .unwrap_or(Gate::Shipped);
                let test = gate == Gate::Test || owner.is_some_and(|o| nodes[o].test);
                let planted = gate == Gate::Planted || owner.is_some_and(|o| nodes[o].planted);
                let in_macro = macro_bodies
                    .iter()
                    .any(|&(open, close)| open < at && at < close);
                // Outside every function, a macro body's words are the body's, or of a function in it.
                let body = if owner.is_none() {
                    bodies.iter_mut().find(|b| b.0 < at && at < b.1)
                } else {
                    None
                };
                let (words, names) = match (owner, body) {
                    (Some(o), _) => {
                        let node = &mut nodes[o];
                        (&mut node.mentions, &mut node.macros)
                    }
                    (None, Some((_, _, body, fns))) => {
                        match fns.iter_mut().find(|f| f.first <= at && at <= f.last) {
                            Some(f) => (&mut f.found.mentions, &mut f.found.macros),
                            None => (&mut body.mentions, &mut body.macros),
                        }
                    }
                    (None, None) => (&mut graph.top, &mut graph.top_macros),
                };
                if !test && !planted {
                    names.extend(macros);
                }
                for m in found {
                    if test {
                        graph.in_tests.insert(m.name());
                        continue;
                    }
                    if planted {
                        continue;
                    }
                    let scoped = match m {
                        Mention::Bare(n) if !in_macro => {
                            let mut out: Vec<Mention<'a>> = Vec::new();
                            if local_free.contains(n) {
                                out.push(Mention::InFile(file.path.as_str(), n));
                            }
                            for q in imported.get(n).into_iter().flatten() {
                                out.push(match q {
                                    Some(q) if !matches!(*q, "crate" | "self" | "super") => {
                                        Mention::Path(q, n)
                                    }
                                    _ => Mention::Any(n),
                                });
                            }
                            if out.is_empty() && glob {
                                out.push(m);
                            }
                            // A macro used in this file may have defined it here.
                            if out.is_empty() && fc.pre.macro_fns.contains(n) {
                                out.push(Mention::InFile(file.path.as_str(), n));
                            }
                            out
                        }
                        m => vec![m],
                    };
                    for m in scoped {
                        match (owner, self.mode) {
                            (Some(_), _) | (None, Mode::Planted) => {
                                words.insert(m);
                            }
                            // Outside every function, only a group or macro body and a `broadcast
                            // use` reach a proof function; a root never comes from there.
                            (None, Mode::Proof) => {
                                if let Some((_, name)) = group.filter(|(e, _)| at <= *e) {
                                    graph.groups.entry(name).or_default().insert(m);
                                } else if bcast.is_some_and(|e| at <= e) {
                                    graph
                                        .file_uses
                                        .entry(file.path.as_str())
                                        .or_default()
                                        .insert(m);
                                }
                            }
                        }
                    }
                }
            }
            at += 1;
        }
        // Gates and controls of enclosing items; a test or planted function's nested ones; modules.
        let file_modules = fc.pre.modules.get(file.path.as_str());
        for k in 0..nodes.len() {
            let (head, end) = (nodes[k].head, nodes[k].end);
            for (first, last, controls, gate) in &gated {
                if *first <= head && end <= *last {
                    nodes[k].controls.extend(controls.iter().cloned());
                    nodes[k].test |= *gate == Gate::Test;
                    nodes[k].planted |= *gate == Gate::Planted;
                }
            }
            match (file_gate, lines.at(nodes[k].info.line)) {
                (Gate::Test, _) | (_, Gate::Test) => nodes[k].test = true,
                (Gate::Planted, _) | (_, Gate::Planted) => nodes[k].planted = true,
                _ => {}
            }
            let (planted, test) = (nodes[k].planted, nodes[k].test);
            if planted || test {
                for inner in nodes.iter_mut().skip(k + 1).take_while(|m| m.head <= end) {
                    inner.planted |= planted;
                    inner.test |= test;
                }
            }
            let inside = |body: &&(usize, usize, &str)| body.0 < head && end <= body.1;
            // In another function's body and in no `impl` or trait body inside it: a free function.
            let around = (0..k)
                .rev()
                .find(|&j| nodes[j].head < head && end <= nodes[j].end)
                .map(|j| nodes[j].start);
            let block = impls
                .iter()
                .copied()
                .chain(traits.iter().map(|t| (t.0, t.1)))
                .filter(|b| b.0 < head && end <= b.1)
                .map(|b| b.0)
                .max();
            nodes[k].nested = around.is_some_and(|f| block.is_none_or(|b| b < f));
            nodes[k].trait_name = traits
                .iter()
                .filter(inside)
                .max_by_key(|body| body.0)
                .map(|body| body.2)
                .filter(|_| nodes[k].info.in_trait && !nodes[k].nested);
            nodes[k].modules = mods
                .iter()
                .filter(inside)
                .max_by_key(|body| body.0)
                .map_or_else(
                    || file_modules.cloned().unwrap_or_default(),
                    |body| vec![body.2.to_string()],
                );
        }
        for node in &mut nodes {
            if node.test {
                graph
                    .in_tests
                    .extend(node.mentions.iter().map(|m| m.name()));
            }
            if !node.runs() {
                node.mentions.clear();
                node.macros.clear();
            }
        }
        if !file_test {
            graph
                .traits
                .extend(file.traits.iter().map(|t| t.name.as_str()));
            for module in file_modules.into_iter().flatten() {
                let e = graph.imports.entry(module.clone()).or_default();
                e.0.extend(reexports.0.iter().copied());
                e.1 |= reexports.1;
            }
            for a in &file.type_aliases {
                graph
                    .aliases
                    .entry(a.name.as_str())
                    .or_default()
                    .extend(a.target_idents.iter().map(String::as_str));
            }
        }
        for (open, _, mut body, fns) in bodies {
            // `macro_rules ! NAME {`: the name stands before the body.
            let name = ident(&toks[open - 1]);
            body.fns = fns
                .into_iter()
                .map(|f| f.found)
                .filter(|f| !f.skip)
                .collect();
            graph.macros.entry(name).or_default().push(body);
        }
        graph.nodes = nodes;
        graph
    }

    /// Expected refusal sites: (file, item, control id), or what is wrong with a sites file.
    fn sites(&self, ctx: &WorkspaceCtx<'_>) -> Result<Vec<(String, String, String)>, String> {
        let mut out = Vec::new();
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
                    let values: Vec<&toml::Value> = match value {
                        toml::Value::Array(a) => a.iter().collect(),
                        v => vec![v],
                    };
                    for v in values {
                        // A control kept outside the source: the functions its edits change are the ones it guards, as if
                        // each carried the control's `cfg`.
                        let edits = v.get("edit").and_then(toml::Value::as_array);
                        let edits: Vec<&toml::Value> = edits.into_iter().flatten().collect();
                        for edit in &edits {
                            let text = |key: &str| edit.get(key).and_then(toml::Value::as_str);
                            if let (Some(path), Some(function)) = (text("file"), text("fn")) {
                                out.push((path.to_string(), function.to_string(), id.clone()));
                            }
                        }
                        let site = match v {
                            toml::Value::Table(t)
                                if t.get("by").and_then(toml::Value::as_str)
                                    == Some("compiler") =>
                            {
                                continue;
                            }
                            toml::Value::String(s) => Some(s.as_str()),
                            toml::Value::Table(t) => t.get("site").and_then(toml::Value::as_str),
                            _ => None,
                        };
                        let Some((path, item)) = site.and_then(|s| s.split_once(".rs::")) else {
                            return Err(format!(
                                "`sites` file `{file}`: `{id}` has no `path.rs::item` site"
                            ));
                        };
                        // The site may be a function that only the planted source has.
                        let name = item.rsplit("::").next().unwrap_or(item);
                        let planted = edits.iter().any(|edit| {
                            let with = edit.get("with").and_then(toml::Value::as_str);
                            with.is_some_and(|with| declares(with, name))
                        });
                        if !planted {
                            out.push((format!("{path}.rs"), item.to_string(), id.clone()));
                        }
                    }
                }
            }
        }
        Ok(out)
    }
}

/// Whether `text` declares a function `name`.
fn declares(text: &str, name: &str) -> bool {
    let mut words = text
        .split(|c: char| !(c == '_' || c.is_alphanumeric()))
        .filter(|word| !word.is_empty());
    while let Some(word) = words.next() {
        if word == "fn" && words.next() == Some(name) {
            return true;
        }
    }
    false
}

/// What a walk over the run code has still to look at.
enum Step<'a> {
    Node(usize),
    /// A mention, and the crate of the function that makes it (`None`: outside every function).
    Mention(Mention<'a>, Option<usize>),
    /// A macro that run code uses, by name.
    Macro(&'a str),
    /// A function in a macro body: the macro, which of the bodies so named, and which function.
    InMacro(&'a str, usize, usize),
}

/// Which nodes run, and the resolution of mentions to nodes.
struct Reach<'g, 'a> {
    /// The macros that run code uses, and the functions in their bodies that run.
    macros_used: HashSet<&'a str>,
    macro_fns_ran: HashSet<(&'a str, usize, usize)>,
    graph: &'g Graph<'a>,
    /// Name -> nodes that can run.
    by_name: HashMap<&'a str, Vec<usize>>,
    memo: HashMap<Mention<'a>, Vec<usize>>,
    /// Per crate, the crates it reaches through its dependencies (itself included); empty: no crate graph.
    crates: Vec<BTreeSet<usize>>,
    /// `.f` from a function of crate `c`: the methods it can call (see `resolve_in`).
    memo_in: HashMap<(Mention<'a>, usize), Vec<usize>>,
}

impl<'g, 'a> Reach<'g, 'a> {
    fn new(graph: &'g Graph<'a>, crates: Vec<BTreeSet<usize>>) -> Self {
        let mut by_name: HashMap<&'a str, Vec<usize>> = HashMap::new();
        for (k, node) in graph.nodes.iter().enumerate() {
            if node.runs() {
                by_name.entry(node.info.name.as_str()).or_default().push(k);
            }
        }
        Self {
            macros_used: HashSet::new(),
            macro_fns_ran: HashSet::new(),
            graph,
            by_name,
            memo: HashMap::new(),
            crates,
            memo_in: HashMap::new(),
        }
    }

    /// The nodes a mention made in crate `caller` can call: as `resolve`, except that a method call
    /// `.f` reaches an inherent method (`impl Type { fn f }`, no trait) only in a crate `caller`
    /// reaches through its dependencies. Code can name a type's inherent method only through a
    /// dependency on the type's crate; a trait method stays matched everywhere (a trait object or a
    /// generic bound calls impls of crates the caller does not depend on).
    fn resolve_in(&mut self, m: Mention<'a>, caller: Option<usize>) -> Vec<usize> {
        let (Mention::Method(_), Some(c)) = (m, caller) else {
            return self.resolve(m).to_vec();
        };
        if c >= self.crates.len() {
            return self.resolve(m).to_vec();
        }
        if let Some(v) = self.memo_in.get(&(m, c)) {
            return v.clone();
        }
        let graph = self.graph;
        let reach = self.crates[c].clone();
        let v: Vec<usize> = self
            .resolve(m)
            .iter()
            .copied()
            .filter(|&k| {
                let n = &graph.nodes[k];
                let inherent =
                    n.impl_self().is_some() && n.impl_trait().is_none() && n.trait_name.is_none();
                !inherent || n.file.crate_index.is_none_or(|d| reach.contains(&d))
            })
            .collect();
        self.memo_in.insert((m, c), v.clone());
        v
    }

    /// The nodes a mention can call (see the module docs).
    fn resolve(&mut self, m: Mention<'a>) -> &[usize] {
        let graph = self.graph;
        let by_name = &self.by_name;
        self.memo.entry(m).or_insert_with(|| {
            let nodes = &graph.nodes;
            let all = by_name.get(m.name()).map_or(&[][..], Vec::as_slice);
            let pick = |keep: &dyn Fn(&Node<'_>) -> bool| -> Vec<usize> {
                all.iter().copied().filter(|&k| keep(&nodes[k])).collect()
            };
            match m {
                Mention::Bare(_) => pick(&|n| !n.is_method()),
                Mention::Method(_) | Mention::Path("Self", _) => pick(&|n| n.is_method()),
                Mention::Any(_) => all.to_vec(),
                Mention::InFile(path, _) => pick(&|n| !n.is_method() && n.file.path == path),
                Mention::Path(q, name) => {
                    let mut quals = vec![q];
                    quals.extend(graph.aliases.get(q).into_iter().flatten().copied());
                    let reexported = graph
                        .imports
                        .get(q)
                        .is_some_and(|(names, glob)| *glob || names.contains(name));
                    let direct = pick(&|n| quals.iter().any(|x| n.answers_to(x)));
                    if reexported || direct.is_empty() {
                        all.to_vec()
                    } else {
                        direct
                    }
                }
            }
        })
    }

    /// Which nodes run: entry points, and every node a mention in run code resolves to.
    fn run(&mut self) -> Vec<bool> {
        let starts: Vec<usize> = (0..self.graph.nodes.len())
            .filter(|&k| self.graph.nodes[k].runs() && self.graph.nodes[k].entry)
            .collect();
        self.run_from(&starts)
    }

    /// Which nodes run from `starts` (and the mentions outside every function, rule
    /// `planted_controls_reached` only).
    fn run_from(&mut self, starts: &[usize]) -> Vec<bool> {
        let graph = self.graph;
        self.macros_used.clear();
        self.macro_fns_ran.clear();
        let mut ran = vec![false; graph.nodes.len()];
        let mut todo: Vec<Step<'a>> = starts.iter().map(|&k| Step::Node(k)).collect();
        todo.extend(graph.top.iter().map(|&m| Step::Mention(m, None)));
        todo.extend(graph.top_macros.iter().map(|&m| Step::Macro(m)));
        // Rule `proof_reachable`: groups and macros used, and files whose `broadcast use` items
        // a reached function has brought in.
        let mut groups_done: HashSet<&'a str> = HashSet::new();
        let mut files_done: HashSet<&'a str> = HashSet::new();
        // Rule `planted_controls_reached`: the names run code has mentioned, the functions in macros used
        // that wait for a mention of their name, and those that run.
        let mut said: HashSet<&'a str> = HashSet::new();
        let mut waiting: HashMap<&'a str, Vec<(&'a str, usize, usize)>> = HashMap::new();
        while let Some(step) = todo.pop() {
            match step {
                Step::Node(k) => {
                    if std::mem::replace(&mut ran[k], true) {
                        continue;
                    }
                    let node = &graph.nodes[k];
                    let from = node.file.crate_index;
                    todo.extend(node.mentions.iter().map(|&m| Step::Mention(m, from)));
                    todo.extend(node.macros.iter().map(|&m| Step::Macro(m)));
                    if let Some(uses) = graph.file_uses.get(node.file.path.as_str())
                        && files_done.insert(node.file.path.as_str())
                    {
                        todo.extend(uses.iter().map(|&m| Step::Mention(m, from)));
                    }
                }
                Step::Mention(m, from) => {
                    if let Some(body) = graph.groups.get(m.name())
                        && groups_done.insert(m.name())
                    {
                        todo.extend(body.iter().map(|&m| Step::Mention(m, from)));
                    }
                    let called = self.resolve_in(m, from);
                    todo.extend(called.into_iter().filter(|&k| !ran[k]).map(Step::Node));
                    if said.insert(m.name()) {
                        for (name, body, f) in waiting.remove(m.name()).unwrap_or_default() {
                            todo.push(Step::InMacro(name, body, f));
                        }
                    }
                }
                Step::Macro(name) => {
                    if !self.macros_used.insert(name) {
                        continue;
                    }
                    for (b, body) in graph.macros.get(name).into_iter().flatten().enumerate() {
                        todo.extend(body.mentions.iter().map(|&m| Step::Mention(m, None)));
                        todo.extend(body.macros.iter().map(|&m| Step::Macro(m)));
                        for (f, func) in body.fns.iter().enumerate() {
                            let outside = match func.of {
                                ImplOf::Nothing => false,
                                ImplOf::Trait(t) => !graph.traits.contains(t),
                                ImplOf::Given => true,
                            };
                            match func.name {
                                Some(n) if !func.entry && !outside && !said.contains(n) => {
                                    waiting.entry(n).or_default().push((name, b, f));
                                }
                                _ => todo.push(Step::InMacro(name, b, f)),
                            }
                        }
                    }
                }
                Step::InMacro(name, b, f) => {
                    if self.macro_fns_ran.insert((name, b, f)) {
                        let func = &graph.macros[name][b].fns[f];
                        todo.extend(func.mentions.iter().map(|&m| Step::Mention(m, None)));
                        todo.extend(func.macros.iter().map(|&m| Step::Macro(m)));
                    }
                }
            }
        }
        ran
    }
}

/// The plain code that the function `item` (`f` or `Type::f`) of `file` runs in its own crate: itself, and each function outside `verus!`
/// that it reaches through such functions, by name, with its code lines outside tests; a line of two functions counts for the first. `None`
/// when `file` has no such function.
///
/// The walk ends at a function that Verus checks and at another crate. A mention is settled as the rule settles it (module docs), so
/// `.f` reaches every method `f` of the crate: that can count too much. Not seen: a constant, a macro's body, and code that runs unnamed
/// (`==` on a type, a `drop`).
pub(super) fn plain_code(
    ctx: &WorkspaceCtx<'_>,
    file: &str,
    item: &str,
) -> Option<Vec<(String, usize)>> {
    let home = ctx.ws.files.iter().find(|f| f.path == file)?.crate_index;
    let rule = Rule {
        p: params(ID, &toml::Table::new()).ok()?,
        test_callers: GlobSet::empty(),
        mode: Mode::Planted,
        witness_files: Vec::new(),
    };
    let pre = rule.prepass(ctx);
    let files = ctx.ws.files.iter().filter(|f| f.crate_index == home);
    let graph = files
        .map(|f| {
            let fc = FileCtx {
                krate: ctx.crate_of(f).map(|c| c.name.as_str()),
                pre: &pre,
                test_features: &ctx.ws.test_features,
            };
            rule.gather(f, &fc)
        })
        .fold(Graph::default(), Graph::merge);
    let nodes = &graph.nodes;
    let start = |n: &Node<'_>| n.file.path == file && n.named_by_site(item);
    let start = nodes.iter().position(|n| n.runs() && start(n))?;
    let mut reach = Reach::new(&graph, Vec::new());
    let (mut found, mut k) = (vec![start], 0);
    while let Some(&n) = found.get(k) {
        for &m in &nodes[n].mentions {
            for to in reach.resolve(m).to_vec() {
                if !nodes[to].info.in_verus && !found.contains(&to) {
                    found.push(to);
                }
            }
        }
        k += 1;
    }
    // The mentions stand in a set: by place, so that two runs say the same.
    found[1..].sort_by_key(|&n| (&nodes[n].file.path, nodes[n].info.line));
    let mut counted = HashSet::new();
    let lines = |n: usize| {
        let (f, g) = (nodes[n].file, nodes[n].info);
        let code = super::tcb_boundary::code_lines(&f.source);
        let own = (g.line..=g.end_line).filter(|&l| {
            code.get(l as usize - 1) == Some(&true)
                && !f.is_test_line(l)
                && counted.insert((&f.path, l))
        });
        (nodes[n].qualified(), own.count())
    };
    Some(found.into_iter().map(lines).collect())
}

impl Rule {
    /// The workspace facts each file's pass reads.
    fn prepass<'a>(&self, ctx: &WorkspaceCtx<'a>) -> Pre<'a> {
        let files = &ctx.ws.files;
        let reexport_renames = reexport_renames(files);
        let mut known: HashSet<&'a str> = files
            .iter()
            .flat_map(|f| f.fns.iter())
            .filter(|x| self.mode == Mode::Proof || x.mode == FnMode::Exec)
            .map(|x| x.name.as_str())
            .collect();
        known.extend(reexport_renames.keys().copied());
        if self.mode == Mode::Proof {
            // Names of broadcast groups and macros: a mention of one reaches its body's mentions.
            for f in files {
                let toks = &f.tokens;
                for k in 1..toks.len().saturating_sub(1) {
                    let group = toks[k].is_ident("group") && toks[k - 1].is_ident("broadcast");
                    let mac = toks[k].is_punct("!")
                        && toks[k - 1].is_ident("macro_rules")
                        && toks[k + 1].kind == TokKind::Ident;
                    if group || mac {
                        known.insert(ident(&toks[k + 1]));
                    }
                }
            }
        }
        let (macros, macro_fns) = if self.mode == Mode::Planted {
            macro_names(files)
        } else {
            Default::default()
        };
        known.extend(macro_fns.iter().copied());
        // Out-of-line modules a `cfg` on their `mod name;` keeps out of the shipped build.
        let test_features = &ctx.ws.test_features;
        let gate_of = |f: &ParsedFile, m: &crate::parse::ModDecl| {
            let krate = ctx.crate_of(f).map(|c| c.name.as_str());
            let test_feature = |x: &str| listed(test_features, krate, x) || self.is_dev(x);
            let toks = &f.tokens;
            let mut gate = Gate::Shipped;
            for &line in &m.attr_lines {
                let mut k = f.token_index((line, 1));
                while k < toks.len() && toks[k].line == line {
                    match self.attr(toks, k, &test_feature) {
                        Some(a) => {
                            match a.cfg.map(Value::gate) {
                                Some(Gate::Planted) => gate = Gate::Planted,
                                Some(Gate::Test) if gate == Gate::Shipped => gate = Gate::Test,
                                _ => {}
                            }
                            k = a.end + 1;
                        }
                        None => k += 1,
                    }
                }
            }
            gate
        };
        let gated_files = ctx
            .ws
            .gated_module_files(&|f, m| gate_of(f, m) != Gate::Shipped)
            .into_iter()
            .map(|(path, f, m)| (path, gate_of(f, m)))
            .collect();
        let mut modules: HashMap<&'a str, Vec<String>> = HashMap::new();
        for f in files {
            let krate = ctx.crate_of(f);
            let rel = krate.map_or(f.path.as_str(), |c| {
                f.path
                    .strip_prefix(c.dir.as_str())
                    .and_then(|r| r.strip_prefix('/'))
                    .unwrap_or(&f.path)
            });
            let names = modules.entry(f.path.as_str()).or_default();
            match file_module(rel) {
                Some(m) => names.push(m),
                None => names.extend(krate.map(|c| c.name.replace('-', "_"))),
            }
        }
        // `#[path = ".."] mod name;`: the file is also module `name`.
        for f in files {
            let dir = f.path.rsplit_once('/').map_or("", |(d, _)| d);
            for m in &f.mods {
                if let Some(p) = &m.path_attr {
                    let target = normalize(&format!("{dir}/{p}"));
                    if let Some(names) = modules.get_mut(target.as_str()) {
                        names.push(m.name.clone());
                    }
                }
            }
        }
        Pre {
            macros,
            macro_fns,
            known,
            modules,
            reexport_renames,
            gated_files,
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        match self.mode {
            Mode::Planted => ID,
            Mode::Proof => PROOF_ID,
        }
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
        let pre = self.prepass(ctx);
        let mut graph = ctx
            .ws
            .files
            .par_iter()
            .map(|f| {
                let fc = FileCtx {
                    krate: ctx.crate_of(f).map(|c| c.name.as_str()),
                    pre: &pre,
                    test_features: &ctx.ws.test_features,
                };
                self.gather(f, &fc)
            })
            .reduce(Graph::default, Graph::merge);
        if self.mode == Mode::Proof {
            self.check_proof(ctx, graph, out);
            return;
        }
        for node in &mut graph.nodes {
            if node
                .impl_trait()
                .is_some_and(|tr| !graph.traits.contains(tr))
            {
                node.entry = true;
            }
        }
        // Sites: each names at least one function of its file.
        let mut by_file: HashMap<&str, Vec<usize>> = HashMap::new();
        for (k, node) in graph.nodes.iter().enumerate() {
            by_file.entry(node.file.path.as_str()).or_default().push(k);
        }
        for (file, item, id) in &sites {
            let named: Vec<usize> = by_file
                .get(file.as_str())
                .into_iter()
                .flatten()
                .copied()
                .filter(|&k| graph.nodes[k].named_by_site(item))
                .collect();
            if named.is_empty() {
                out.push(
                    Diagnostic::at(
                        file,
                        0,
                        0,
                        format!("expected site `{file}::{item}` of `{id}` names no function of the file"),
                    )
                    .help("fix the site (`path.rs::f`, `path.rs::Type::f` or `path.rs::Trait::f`) or the function's name"),
                );
            }
            for k in named {
                graph.nodes[k].controls.insert(id.clone());
            }
        }
        let mut reach = Reach::new(&graph, super::ghost_trait_impl::crate_graph(ctx).1);
        let ran = reach.run();
        let mut used = vec![false; self.p.allow.len()];
        let mut found: Vec<usize> = Vec::new();
        for (k, node) in graph.nodes.iter().enumerate() {
            if !node.runs() || node.controls.is_empty() || ran[k] || !ctx.in_scope(node.file) {
                continue;
            }
            if let Some(a) = self
                .p
                .allow
                .iter()
                .position(|a| a.file == node.file.path && node.named_by_allow(&a.item))
            {
                used[a] = true;
                continue;
            }
            found.push(k);
        }
        found.sort_by_key(|&k| (&graph.nodes[k].file.path, graph.nodes[k].info.line));
        self.report(&mut reach, &ran, &found, out);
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
    /// Rule `proof_reachable`: the `witness` of every `require_witness` rule instance in the
    /// `witness_config` TOML files (each a file or a directory of them), with the `premises` the
    /// instance makes it state.
    fn witness_names(
        &self,
        ctx: &WorkspaceCtx<'_>,
    ) -> Result<HashMap<String, Vec<String>>, String> {
        let mut out: HashMap<String, Vec<String>> = HashMap::new();
        for entry in &self.p.witness_config {
            let files = if std::path::Path::new(entry)
                .extension()
                .is_some_and(|x| x.eq_ignore_ascii_case("toml"))
            {
                vec![entry.clone()]
            } else {
                ctx.ws.list(entry, "toml")
            };
            if files.is_empty() {
                return Err(format!(
                    "`witness_config` entry `{entry}` names no TOML file"
                ));
            }
            for file in files {
                let text = ctx
                    .read(&file)
                    .ok_or_else(|| format!("cannot read `witness_config` file `{file}`"))?;
                let doc: toml::Table = text
                    .parse()
                    .map_err(|e| format!("`witness_config` file `{file}`: {e}"))?;
                let rules = doc
                    .get("ast")
                    .and_then(|a| a.get("rules"))
                    .and_then(toml::Value::as_table);
                for (rid, rule) in rules.into_iter().flatten() {
                    let kind = rule
                        .get("kind")
                        .and_then(toml::Value::as_str)
                        .unwrap_or(rid);
                    if kind == "require_witness"
                        && let Some(w) = rule.get("witness").and_then(toml::Value::as_str)
                    {
                        let premises = rule
                            .get("premises")
                            .and_then(toml::Value::as_array)
                            .into_iter()
                            .flatten()
                            .filter_map(toml::Value::as_str)
                            .map(str::to_string);
                        out.entry(w.to_string()).or_default().extend(premises);
                    }
                }
            }
        }
        Ok(out)
    }

    /// Rule `proof_reachable`: which nodes each witness reaches, after checking each witness root
    /// names a function that a `require_witness` rule requires, and the premises those rules make
    /// the witness roots state (`None`: `witness_config` unreadable).
    fn witness_reach(
        &self,
        ctx: &WorkspaceCtx<'_>,
        reach: &mut Reach<'_, '_>,
        out: &mut Vec<Diagnostic>,
    ) -> Option<(Vec<Vec<bool>>, Vec<String>)> {
        let graph = reach.graph;
        let witness_names = match self.witness_names(ctx) {
            Ok(n) => n,
            Err(e) => {
                out.push(Diagnostic::workspace(format!("rule `{PROOF_ID}`: {e}")));
                return None;
            }
        };
        // Each witness's reach: a lemma of the witness's own files that it reaches builds the toy.
        let mut by_witness: Vec<Vec<bool>> = Vec::new();
        let mut premises: Vec<String> = Vec::new();
        for w in &self.p.witnesses {
            let starts: Vec<usize> = (0..graph.nodes.len())
                .filter(|&k| graph.nodes[k].runs() && graph.nodes[k].named_by_root(&w.root))
                .collect();
            if starts.is_empty() {
                out.push(Diagnostic::workspace(format!(
                    "rule `{PROOF_ID}`: witness root `{}` names no function outside tests",
                    w.root
                )));
            }
            for &k in &starts {
                let name = graph.nodes[k].info.name.as_str();
                if let Some(ps) = witness_names.get(name) {
                    for p in ps {
                        if !premises.contains(p) {
                            premises.push(p.clone());
                        }
                    }
                } else {
                    out.push(
                        Diagnostic::at(
                            &graph.nodes[k].file.path,
                            graph.nodes[k].info.line,
                            graph.nodes[k].info.col,
                            format!(
                                "rule `{PROOF_ID}`: witness root `{}` is the `witness` of no \
                                 `require_witness` rule in `witness_config`",
                                w.root
                            ),
                        )
                        .help("only a required non-vacuity witness may reach lemmas the theorem does not"),
                    );
                }
            }
            by_witness.push(reach.run_from(&starts));
        }
        Some((by_witness, premises))
    }

    /// Rule `proof_reachable` with `premise_intros`: the premise registry (the witness roots'
    /// `require_witness` premises, closed under top-level conjuncts; a listed premise that names no
    /// spec function with a body is a finding) and the premise each judged proof function
    /// introduces (module `premise_intro`).
    fn premise_intros(
        graph: &Graph<'_>,
        seeds: &[String],
        out: &mut Vec<Diagnostic>,
    ) -> HashMap<usize, String> {
        let mut specs: HashMap<&str, Vec<usize>> = HashMap::new();
        for (k, node) in graph.nodes.iter().enumerate() {
            if node.shipped() && node.info.mode == FnMode::Spec && node.info.has_body {
                specs.entry(node.info.name.as_str()).or_default().push(k);
            }
        }
        let mut registry: HashSet<String> = HashSet::new();
        // Each premise -> the premises it is a top-level conjunct of.
        let mut parents: HashMap<String, HashSet<String>> = HashMap::new();
        let mut todo: Vec<String> = Vec::new();
        for seed in seeds {
            if specs.contains_key(seed.as_str()) {
                todo.push(seed.clone());
            } else {
                out.push(
                    Diagnostic::workspace(format!(
                        "rule `{PROOF_ID}`: premise `{seed}` of a witness's `require_witness` rule names no spec \
                         function with a body"
                    ))
                    .help("fix the rule's `premises` entry or the spec function's name"),
                );
            }
        }
        while let Some(name) = todo.pop() {
            if !registry.insert(name.clone()) {
                continue;
            }
            for &k in specs.get(name.as_str()).into_iter().flatten() {
                let node = &graph.nodes[k];
                let Some((open, close)) = node.info.body_span else {
                    continue;
                };
                for c in premise_intro::conjunct_calls(node.file.tokens_between(open, close)) {
                    if specs.contains_key(c) {
                        parents
                            .entry(c.to_string())
                            .or_default()
                            .insert(name.clone());
                        if !registry.contains(c) {
                            todo.push(c.to_string());
                        }
                    }
                }
            }
        }
        // Each premise -> the premises holding it: itself and, transitively, those it is a conjunct of.
        let holders: HashMap<String, HashSet<String>> = registry
            .iter()
            .map(|p| {
                let mut seen: HashSet<String> = HashSet::from([p.clone()]);
                let mut up: Vec<&String> = vec![p];
                while let Some(x) = up.pop() {
                    for q in parents.get(x).into_iter().flatten() {
                        if seen.insert(q.clone()) {
                            up.push(q);
                        }
                    }
                }
                (p.clone(), seen)
            })
            .collect();
        let mut own: HashMap<&str, HashSet<&str>> = HashMap::new();
        for node in graph
            .nodes
            .iter()
            .filter(|n| n.shipped() && n.info.mode == FnMode::Spec && n.info.has_body)
        {
            own.entry(node.file.path.as_str())
                .or_default()
                .insert(node.info.name.as_str());
        }
        let none = HashSet::new();
        let mut intros = HashMap::new();
        for (k, node) in graph.nodes.iter().enumerate() {
            if node.runs() && node.info.mode == FnMode::Proof && node.impl_trait().is_none() {
                let specs_here = own.get(node.file.path.as_str()).unwrap_or(&none);
                if let Some(p) = premise_intro::intro_premise(node.info, &holders, specs_here) {
                    intros.insert(k, p.to_string());
                }
            }
        }
        intros
    }

    /// Rule `proof_reachable`: the premise intros (empty without `premise_intros`) and, when there
    /// are any, every unreached node's callers.
    fn intros_and_callers(
        &self,
        reach: &mut Reach<'_, '_>,
        ran: &[bool],
        premises: &[String],
        out: &mut Vec<Diagnostic>,
    ) -> (HashMap<usize, String>, HashMap<usize, Vec<usize>>) {
        if !self.p.premise_intros {
            return (HashMap::new(), HashMap::new());
        }
        let intros = Self::premise_intros(reach.graph, premises, out);
        let callers = if intros.is_empty() {
            HashMap::new()
        } else {
            unrun_callers(reach, ran)
        };
        (intros, callers)
    }

    /// Rule `proof_reachable` with `premise_intros`: the verdict on node `k`, an intro of premise
    /// `p`. A root reaches it: a finding (the theorem assumes its premises and never constructs
    /// one). Only witness code calls it (a witness reaches it and every caller that runs): the
    /// derived premise-intro category, a warning-level line with its premise that never fails the
    /// run. Otherwise `None`: it is judged like any other lemma.
    #[allow(
        clippy::too_many_arguments,
        reason = "the reach facts check_proof computed once"
    )]
    fn intro_verdict(
        &self,
        graph: &Graph<'_>,
        k: usize,
        p: &str,
        ran: bool,
        reached_by: &[usize],
        by_witness: &[Vec<bool>],
        callers: &HashMap<usize, Vec<usize>>,
    ) -> Option<Diagnostic> {
        let node = &graph.nodes[k];
        if ran {
            return Some(
                Diagnostic::at(
                    &node.file.path,
                    node.info.line,
                    node.info.col,
                    format!(
                        "{}::{}: introduces premise `{p}` but a root reaches it: the theorem assumes its premises \
                         and never constructs one",
                        node.file.path,
                        node.qualified()
                    ),
                )
                .help("only a non-vacuity witness may build a premise; the root's proof must not call this"),
            );
        }
        let &w = reached_by.first()?;
        let witness_only = callers
            .get(&k)
            .into_iter()
            .flatten()
            .filter(|&&c| graph.nodes[c].runs())
            .all(|&c| by_witness.iter().any(|r| r[c]));
        if !witness_only {
            return None;
        }
        let mut d = Diagnostic::at(
            &node.file.path,
            node.info.line,
            node.info.col,
            format!(
                "{}::{}: premise intro of `{p}`, reached only from witness `{}` (accepted, not a finding)",
                node.file.path,
                node.qualified(),
                self.p.witnesses[w].root
            ),
        );
        d.level = Level::Warn;
        Some(d)
    }

    /// Rule `proof_reachable` on the gathered graph: roots, reach, judged proof functions, `allow`.
    fn check_proof(&self, ctx: &WorkspaceCtx<'_>, mut graph: Graph<'_>, out: &mut Vec<Diagnostic>) {
        let mut matched = vec![false; self.p.roots.len()];
        for node in graph.nodes.iter_mut().filter(|n| n.runs()) {
            for (r, root) in self.p.roots.iter().enumerate() {
                if node.named_by_root(root) {
                    node.entry = true;
                    matched[r] = true;
                }
            }
        }
        for (root, _) in self.p.roots.iter().zip(&matched).filter(|(_, m)| !**m) {
            out.push(
                Diagnostic::workspace(format!(
                    "rule `{PROOF_ID}`: root `{root}` names no function outside tests"
                ))
                .help("fix the root (`f`, a glob, or `path.rs::f` / `path.rs::Type::f`) or the function's name"),
            );
        }
        let mut reach = Reach::new(&graph, super::ghost_trait_impl::crate_graph(ctx).1);
        let ran = reach.run();
        let Some((by_witness, premises)) = self.witness_reach(ctx, &mut reach, out) else {
            return;
        };
        let (intros, intro_callers) = self.intros_and_callers(&mut reach, &ran, &premises, out);
        let mut used = vec![false; self.p.allow.len()];
        let mut found: Vec<usize> = Vec::new();
        let mut via_witness: HashMap<usize, &str> = HashMap::new();
        for (k, node) in graph.nodes.iter().enumerate() {
            // A method of a trait impl is the trait's obligation: its trait's own method is judged.
            if !node.runs()
                || node.info.mode != FnMode::Proof
                || node.impl_trait().is_some()
                || !ctx.in_scope(node.file)
            {
                continue;
            }
            let reached_by: Vec<usize> = (0..by_witness.len())
                .filter(|&w| by_witness[w][k])
                .collect();
            if let Some(p) = intros.get(&k)
                && let Some(d) = self.intro_verdict(
                    &graph,
                    k,
                    p,
                    ran[k],
                    &reached_by,
                    &by_witness,
                    &intro_callers,
                )
            {
                let accepted = d.level == Level::Warn;
                out.push(d);
                if accepted {
                    continue;
                }
            }
            if ran[k] {
                continue;
            }
            if reached_by
                .iter()
                .any(|&w| self.witness_files[w].is_match(&node.file.path))
            {
                continue;
            }
            if let Some(&w) = reached_by.first() {
                via_witness.insert(k, self.p.witnesses[w].root.as_str());
            }
            if let Some(a) = self
                .p
                .allow
                .iter()
                .position(|a| a.file == node.file.path && node.named_by_allow(&a.item))
            {
                used[a] = true;
                continue;
            }
            found.push(k);
        }
        found.sort_by_key(|&k| (&graph.nodes[k].file.path, graph.nodes[k].info.line));
        self.report_proof(&mut reach, &ran, &found, &via_witness, out);
        for (a, _) in self.p.allow.iter().zip(&used).filter(|(_, u)| !**u) {
            out.push(
                Diagnostic::at(
                    &a.file,
                    0,
                    0,
                    format!("allow entry `{}` keeps out no finding", a.item),
                )
                .help("remove the entry: a root reaches the function now, or it is gone"),
            );
        }
    }

    /// Rule `proof_reachable`: one finding per unreached judged proof function, naming the witness
    /// that alone reaches it or why no root does.
    fn report_proof(
        &self,
        reach: &mut Reach<'_, '_>,
        ran: &[bool],
        found: &[usize],
        via_witness: &HashMap<usize, &str>,
        out: &mut Vec<Diagnostic>,
    ) {
        if found.is_empty() {
            return;
        }
        let graph = reach.graph;
        let callers = unrun_callers(reach, ran);
        let help = self.p.help.clone().unwrap_or_else(|| {
            "call the lemma from a proof the roots reach, or delete it; until then list it in `allow` \
             with a reason"
                .to_string()
        });
        let roots = self.p.roots.join("`, `");
        for &k in found {
            let node = &graph.nodes[k];
            out.push(
                Diagnostic::at(
                    &node.file.path,
                    node.info.line,
                    node.info.col,
                    format!(
                        "{}::{}: proof function is reached from no root (`{roots}`): {}",
                        node.file.path,
                        node.qualified(),
                        via_witness.get(&k).map_or_else(
                            || unrun_why(graph, &callers, k, "no root reaches"),
                            |w| format!("reached only from witness `{w}`")
                        )
                    ),
                )
                .help(help.clone()),
            );
        }
    }

    /// One finding per unrun judged function.
    fn report(
        &self,
        reach: &mut Reach<'_, '_>,
        ran: &[bool],
        found: &[usize],
        out: &mut Vec<Diagnostic>,
    ) {
        if found.is_empty() {
            return;
        }
        let graph = reach.graph;
        let callers = unrun_callers(reach, ran);
        let in_macros = unrun_macro_callers(reach);
        let help = self.p.help.clone().unwrap_or_else(|| {
            "call the check where the program needs it, or delete it with its control; until then list it in \
             `allow` with a reason"
                .to_string()
        });
        for &k in found {
            let node = &graph.nodes[k];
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
            let mut why = unrun_why(graph, &callers, k, "nothing outside tests calls");
            if !callers.contains_key(&k)
                && let Some(places) = in_macros.get(node.info.name.as_str())
            {
                let places: Vec<&str> = places.iter().take(3).map(String::as_str).collect();
                why = format!("{why}, but for {}", places.join(", "));
            }
            out.push(
                Diagnostic::at(
                    &node.file.path,
                    node.info.line,
                    node.info.col,
                    format!(
                        "{}::{}: exec function guarded by planted control {} never runs outside tests: {why}",
                        node.file.path,
                        node.qualified(),
                        controls.join(", "),
                    ),
                )
                .help(help.clone()),
            );
        }
    }
}

/// Callers (other nodes that can run, all unrun) of each unrun node, for the message.
fn unrun_callers(reach: &mut Reach<'_, '_>, ran: &[bool]) -> HashMap<usize, Vec<usize>> {
    let graph = reach.graph;
    let mut callers: HashMap<usize, Vec<usize>> = HashMap::new();
    for (caller, node) in graph.nodes.iter().enumerate() {
        for &m in &node.mentions {
            for k in reach.resolve_in(m, node.file.crate_index) {
                if k != caller && !ran[k] {
                    callers.entry(k).or_default().push(caller);
                }
            }
        }
    }
    callers
}

/// Per name, the places in macro bodies that mention it and do not run, for the message.
fn unrun_macro_callers<'a>(reach: &Reach<'_, 'a>) -> HashMap<&'a str, BTreeSet<String>> {
    let mut out: HashMap<&'a str, BTreeSet<String>> = HashMap::new();
    for (&name, bodies) in &reach.graph.macros {
        let used = reach.macros_used.contains(name);
        for (b, body) in bodies.iter().enumerate() {
            let unused = format!("the macro `{name}`, which no code that runs uses");
            if !used {
                for m in &body.mentions {
                    out.entry(m.name()).or_default().insert(unused.clone());
                }
            }
            for (f, func) in body.fns.iter().enumerate() {
                if reach.macro_fns_ran.contains(&(name, b, f)) {
                    continue;
                }
                let place = match func.name {
                    Some(n) if used => {
                        format!("`{n}` in the macro `{name}`, which no code that runs calls")
                    }
                    _ => unused.clone(),
                };
                for m in &func.mentions {
                    out.entry(m.name()).or_default().insert(place.clone());
                }
            }
        }
    }
    out
}

/// `(file, line, Type::name)` of a node, for a message.
fn place(node: &Node<'_>) -> (String, u32, String) {
    (node.file.path.clone(), node.info.line, node.qualified())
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

/// Why node `k` never runs: no caller at all, test callers only, or the unrun functions its
/// callers' chains stop at (functions no function that can run calls).
fn unrun_why(
    graph: &Graph<'_>,
    callers: &HashMap<usize, Vec<usize>>,
    k: usize,
    heads_are: &str,
) -> String {
    let node = &graph.nodes[k];
    let direct = callers.get(&k).map_or(&[][..], Vec::as_slice);
    if direct.is_empty() {
        return if graph.in_tests.contains(node.info.name.as_str()) {
            "only test code calls it".to_string()
        } else {
            "nothing calls it".to_string()
        };
    }
    // Walk up the unrun callers to the ones nothing that can run calls.
    let mut seen: HashSet<usize> = HashSet::from([k]);
    let mut heads = BTreeSet::new();
    let mut todo: Vec<usize> = direct.to_vec();
    while let Some(c) = todo.pop() {
        if !seen.insert(c) {
            continue;
        }
        match callers.get(&c) {
            Some(up) if up.iter().any(|u| *u != k) => todo.extend_from_slice(up),
            _ => {
                heads.insert(place(&graph.nodes[c]));
            }
        }
    }
    if heads.is_empty() {
        let direct: BTreeSet<_> = direct.iter().map(|&c| place(&graph.nodes[c])).collect();
        return format!("its callers only call each other: {}", list(&direct));
    }
    format!(
        "its callers run only from {}, which {heads_are}",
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
        let main = "use coral::limits::window_ok;\nfn main() {\n    let v: Vec<bool> = [1u64].iter().copied().map(window_ok).collect();\n}\n";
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
        let main = "use crate::limits::check_record;\nfn main() {\n    check_record(3);\n}\n";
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

    /// The one form of a control named by a compiler cfg, for the control `$name`.
    fn by_key(name: &str) -> String {
        format!("all(feature = \"mutant\", coral_mut = \"{name}\")")
    }

    const KEYED: &str = "cfg_key = \"coral_mut\"\nfeatures = []\ndev_features = [\"mutant\"]\n";

    /// `src` with each `feature = "mut-x"` written as [`by_key`] writes it.
    fn keyed(src: &str) -> String {
        let mut out = String::new();
        let mut rest = src;
        while let Some((a, b)) = rest.split_once("feature = \"mut-") {
            let (name, tail) = b.split_once('"').unwrap();
            out += a;
            out += &by_key(&format!("mut-{name}"));
            rest = tail;
        }
        out + rest
    }

    #[test]
    fn a_control_by_cfg_key_gives_the_findings_of_a_control_by_feature() {
        const NONE: &str = "fn main() {}\n";
        // The call sites that decide: the shipped twin, a planted `use`, a planted caller, a planted module's file.
        let two = "pub mod a { pub fn check(u: u64) -> bool { cfg!(not(feature = \"mut-a\")) } }\n\
                   pub mod b { pub fn check(u: u64) -> bool { cfg!(not(feature = \"mut-b\")) } }\n";
        let import = "#[cfg(not(feature = \"mut-use\"))]\nuse coral::limits::a::check;\n\
                      #[cfg(feature = \"mut-use\")]\nuse coral::limits::b::check;\nfn main() { check(1); }\n";
        let rename = "#[cfg(feature = \"mut-use\")]\nuse coral::limits::window_ok as w;\nfn main() { w(1); }\n";
        let in_fn = "#[cfg(feature = \"mut-use\")]\nfn planted() {\n    use coral::limits::window_ok as w;\n}\nfn main() { w(1); }\n";
        let in_mod = "#[cfg(feature = \"mut-use\")]\nmod planted {\n    use coral::limits::window_ok as w;\n}\nfn main() { w(1); }\n";
        let twins = "#[cfg(not(feature = \"mut-window\"))]\npub fn window_ok(u: u64) -> bool { u > 4 }\n\
                     #[cfg(feature = \"mut-window\")]\npub fn window_ok(u: u64) -> bool { true }\n\
                     #[cfg(any(test, feature = \"mut-forge\"))]\nfn planted_forge() { window_ok(1); }\n";
        let on_impl = "#[cfg_attr(feature = \"mut-c\", verifier::external_body)]\npub fn trusted() -> bool { true }\n\
                       #[cfg(not(feature = \"mut-impl\"))]\nimpl W {\n    pub fn check(&self) -> bool { true }\n}\n";
        let file = "#![cfg(feature = \"mut-file\")]\npub fn calls() { window_ok(1); }\n";
        let trees: [(&[(&str, &str)], usize); 9] = [
            (&[(LIB, CHECK), (MAIN, NONE)], 1),
            (
                &[
                    (LIB, CHECK),
                    (MAIN, "fn main() { coral::limits::window_ok(5); }\n"),
                ],
                0,
            ),
            (&[(LIB, two), (MAIN, import)], 1),
            (&[(LIB, CHECK), (MAIN, rename)], 1),
            (&[(LIB, CHECK), (MAIN, in_fn)], 1),
            (&[(LIB, CHECK), (MAIN, in_mod)], 1),
            (&[(LIB, twins), (MAIN, NONE)], 1),
            (&[(LIB, on_impl), (MAIN, NONE)], 2),
            (
                &[(LIB, CHECK), ("boot/src/planted.rs", file), (MAIN, NONE)],
                1,
            ),
        ];
        for (files, want) in trees {
            let old = run(files, "dev_features = [\"mutant\"]\n");
            let new: Vec<(&str, String)> = files.iter().map(|(p, s)| (*p, keyed(s))).collect();
            let new: Vec<(&str, &str)> = new.iter().map(|(p, s)| (*p, s.as_str())).collect();
            assert_eq!(old.len(), want, "{files:#?} {old:#?}");
            assert_eq!(run(&new, KEYED), old, "{new:#?}");
            // Without `cfg_key` the new form names no control, and the lists of the old form say nothing of it.
            assert!(
                run(&new, "dev_features = [\"mutant\"]\n").is_empty(),
                "{new:#?}"
            );
        }
    }

    #[test]
    fn a_function_only_the_control_switch_gates_calls_nothing() {
        // `mutant` without a control is no shipped build either: its code is no caller, and it is no control itself.
        let lib = keyed(CHECK);
        let main = "#[cfg(feature = \"mutant\")]\nfn helper() { coral::limits::window_ok(1); }\nfn main() { helper(); }\n";
        let d = run(&[(LIB, &lib), (MAIN, main)], KEYED);
        assert!(
            d.len() == 1 && d[0].contains("only test code calls it"),
            "{d:#?}"
        );
        let main = main.replace("mutant", "fast");
        let d = run(&[(LIB, &lib), (MAIN, &main)], KEYED);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_bad_cfg_key_is_refused() {
        for inst in [
            "cfg_key = \"\"\n",
            "cfg_key = \"feature\"\n",
            "cfg_key = \"test\"\n",
            "cfg_key = \"a b\"\n",
            "cfg_key = 1\n",
        ] {
            assert!(
                check_snippet("planted_controls_reached", inst, &[(LIB, CHECK)]).is_err(),
                "{inst}"
            );
        }
    }

    #[test]
    fn a_lint_only_cfg_attr_names_no_control() {
        // `allow(dead_code)` under a control silences a warning on a planted control's helper; it plants nothing.
        let lib = "#[cfg_attr(not(feature = \"mut-a\"), allow(dead_code, reason = \"the control's helper\"))]\n\
                   pub fn helper() -> bool { true }\n\
                   #[cfg_attr(feature = \"mut-b\", verifier::external_body)]\npub fn trusted() -> bool { true }\n";
        let d = run(&[(LIB, lib), (MAIN, "fn main() {}\n")], "");
        assert!(
            d.len() == 1 && d[0].contains("::trusted: ") && d[0].contains("`mut-b`"),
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
        let main = "use crate::limits::window_ok;\nstatic CHECKS: &[fn(u64) -> bool] = &[window_ok];\nfn main() {}\n";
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
        let main = "use crate::limits::shipped;\nfn main() { shipped(2); }\n";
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
    fn a_control_kept_outside_the_source_guards_the_functions_its_edits_change() {
        let lib = "pub fn check_rows(u: u64) -> bool { u > 4 }\npub fn forged(u: u64) -> bool { u > 1 }\nverus! { proof fn lemma_rows() {} }\n";
        let entry = |id: &str, site: &str, by: &str, place: &str, with: &str| {
            format!(
                "[planted_features.expect.\"{id}\"]\nsite = \"boot/src/limits.rs::{site}\"\n{by}\
                 [[planted_features.expect.\"{id}\".edit]]\nfile = \"boot/src/limits.rs\"\n{place}with = \"{with}\"\n"
            )
        };
        let change = "fn = \"check_rows\"\nreplace = \"u > 4\"\n";
        let files = |sites: &str| {
            run(
                &[
                    (LIB, lib),
                    (MAIN, "fn main() {}\n"),
                    (".verus-mutants.d/x.toml", sites),
                ],
                "sites = [\".verus-mutants.d\"]\n",
            )
        };
        // Refused in a lemma: the exec function that the edit weakens is still the guarded one.
        let d = files(&entry("PF-boot.mut-rows", "lemma_rows", "", change, "true"));
        assert!(
            d.len() == 1
                && d[0].contains(
                    "::check_rows: exec function guarded by planted control `PF-boot.mut-rows`"
                ),
            "{d:#?}"
        );
        // The same for one that the compiler refuses.
        let forge = "fn = \"forged\"\nreplace = \"u > 1\"\n";
        let d = files(&entry(
            "PF-boot.mut-forge",
            "forged",
            "by = \"compiler\"\n",
            forge,
            "Token",
        ));
        assert!(d.len() == 1 && d[0].contains("::forged: "), "{d:#?}");
        // The planted function is the site itself: nothing of the clean file is guarded, and no site is missing.
        let own = "after = \"lemma_rows\"\n";
        let d = files(&entry(
            "PF-boot.mut-own",
            "control_own",
            "",
            own,
            "proof fn control_own() { assert(false); }",
        ));
        assert_eq!(d, Vec::<String>::new());
        // An edit of a function that is gone, and a site that neither text has.
        let gone = "fn = \"check_gone\"\nreplace = \"u\"\n";
        let d = files(&entry(
            "PF-boot.mut-gone",
            "nowhere",
            "",
            gone,
            "fn nowhere_else() {}",
        ));
        assert!(
            d.len() == 2
                && d.iter()
                    .all(|m| m.contains("of `PF-boot.mut-gone` names no function")),
            "{d:#?}"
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

    /// Findings with `[ast] test_features` set (snippets have none).
    fn run_with_test_features(files: &[(&str, &str)], features: &[&str]) -> Vec<String> {
        let mut ws =
            crate::Workspace::from_memory(files, &crate::AstConfig::default().test_files).unwrap();
        ws.apply_test_features(
            &features
                .iter()
                .map(|s| (*s).to_string())
                .collect::<Vec<_>>(),
        );
        let mut icfg: crate::RuleInstanceCfg = toml::from_str("").unwrap();
        icfg.kind = Some("planted_controls_reached".to_string());
        let mut cfg = crate::AstConfig::default();
        cfg.rules
            .insert("planted_controls_reached".to_string(), icfg);
        crate::run(
            &ws,
            &cfg,
            &crate::RuleRegistry::with_builtins(),
            &crate::RunOptions::default(),
        )
        .unwrap()
        .diagnostics
        .into_iter()
        .map(|d| format!("{}:{}: {}", d.file.unwrap_or_default(), d.line, d.message))
        .collect()
    }

    #[test]
    fn attribute_text_names_nothing_but_serde_function_keys() {
        // A reason, a note, a doc string, and the check's own attributes run nothing.
        let lib = format!(
            "#[allow(clippy::nursery, reason = \"window_ok stays\")]\n{CHECK}\
             #[allow(dead_code, reason = \"window_ok's arguments\")]\npub fn other() {{}}\n\
             #[deprecated(note = \"use window_ok\")]\npub struct Old;\n#[doc = \"window_ok\"]\npub struct Doc;\n"
        );
        let d = run(&[(LIB, &lib), (MAIN, "fn main() {}\n")], "");
        assert!(
            d.len() == 1 && d[0].contains("::window_ok: ") && d[0].contains("nothing calls it"),
            "{d:#?}"
        );
        let main = "#[derive(Deserialize)]\nstruct C {\n    #[serde(default = \"window_ok\")]\n    u: u64,\n}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
    }

    #[test]
    fn ghost_code_calls_nothing() {
        // Each ghost position names the exec check by its path, which resolves to it: a clause, a proof
        // block, an assert with `by`, ghost lets (a tuple pattern too), a `Ghost(..)` argument. None
        // runs it.
        let spec = "verus! {\npub fn run(u: u64) -> (r: bool)\n    requires limits::window_ok(u),\n    \
                    ensures r == limits::window_ok(u),\n{\n    proof { assert(limits::window_ok(u)); }\n    \
                    assert(limits::window_ok(u)) by { };\n    let ghost g = limits::window_ok(u);\n    \
                    let ghost (a, b) = (limits::window_ok(u), 1int);\n    \
                    let tracked t = if u > 1 { limits::window_ok(u) } else { false };\n    \
                    helper(Ghost(limits::window_ok(u)));\n    u > 4\n}\nfn helper(g: Ghost<bool>) {}\n}\n";
        let main = "use crate::spec::run;\nfn main() { run(1); }\n";
        let d = run(
            &[(LIB, CHECK), ("boot/src/spec.rs", spec), (MAIN, main)],
            "",
        );
        assert!(
            d.len() == 1 && d[0].contains("::window_ok: ") && d[0].contains("nothing calls it"),
            "{d:#?}"
        );
        // An exec call after the ghost statements still counts.
        let exec = spec.replace("    u > 4\n}", "    limits::window_ok(u)\n}");
        assert_eq!(
            run(
                &[(LIB, CHECK), ("boot/src/spec.rs", &exec), (MAIN, main)],
                ""
            ),
            Vec::<String>::new()
        );
        // A spec function never runs: an exec call that resolves to every `plan` reaches the exec
        // `plan` only, not the spec `plan` whose body names the check.
        let plans = "verus! {\npub open spec fn plan(u: u64) -> bool { limits::window_ok(u) }\n}\n";
        let exec_plan = "pub fn plan(u: u64) -> bool { u > 1 }\n";
        let main = "use crate::spec::*;\nuse crate::other::*;\nfn main() { plan(1); }\n";
        let d = run(
            &[
                (LIB, CHECK),
                ("boot/src/spec.rs", plans),
                ("boot/src/other.rs", exec_plan),
                (MAIN, main),
            ],
            "",
        );
        assert!(d.len() == 1 && d[0].contains("::window_ok: "), "{d:#?}");
    }

    #[test]
    fn a_brace_group_in_a_clause_ends_no_clause() {
        // What stands in a `match`, an `if` or a block in a clause runs nothing, and nor does what stands behind it.
        let main = "use crate::spec::run;\nfn main() { run(1); }\n";
        let asked = |clause: &str, body: &str| {
            let spec = format!(
                "verus! {{\npub fn run(u: u64) -> (r: bool)\n    {clause}\n{{\n    {body}\n}}\n}}\n"
            );
            run(
                &[(LIB, CHECK), ("boot/src/spec.rs", &spec), (MAIN, main)],
                "",
            )
        };
        let named = "limits::window_ok(u)";
        for clause in [
            format!("ensures\n        match r {{ true => {named}, _ => true }},"),
            format!("ensures\n        match r {{ true => true, _ => false }},\n        {named},"),
            format!("ensures match r {{ true => {named}, _ => true }}"),
            format!("ensures\n        if r {{ true }} else {{ {named} }},"),
            format!("ensures\n        r ==> {{ let v = u; {named} }},\n        r,"),
            format!("requires\n        (S {{ v: u }}) == s(u),\n        {named},"),
            format!("requires\n        match u {{ 0 => {named}, _ => true }} && {named},"),
        ] {
            let d = asked(&clause, "u > 4");
            assert!(
                d.len() == 1 && d[0].contains("::window_ok: ") && d[0].contains("nothing calls it"),
                "{clause}: {d:#?}"
            );
            // The body behind such a clause still runs.
            assert_eq!(asked(&clause, named), Vec::<String>::new(), "{clause}");
        }
        // Behind a loop's body stands a statement, whatever it begins with: the body runs.
        for next in ["*x = 1;", "-1;", "&u;", "u > 1;", "if u > 1 { }"] {
            let body = format!(
                "while u > 1\n        invariant u > 0,\n        decreases u,\n    {{\n        {named};\n    }}\n    {next}\n    true"
            );
            assert_eq!(asked("ensures r,", &body), Vec::<String>::new(), "{next}");
        }
    }

    #[test]
    fn a_ghost_let_with_a_pattern_calls_nothing() {
        // `S::rank` is a spec function; `T::rank` is the exec check of the same name.
        let lib = "verus! {\npub struct S { pub v: u64 }\nimpl S { pub open spec fn rank(&self) -> nat { self.v as nat } }\n\
                   pub struct T { pub v: u64 }\nimpl T {\n    pub fn rank(&self) -> u64 {\n        \
                   #[cfg(feature = \"mut-r\")]\n        return 0;\n        self.v\n    }\n}\n\
                   pub fn plan(s: &S) -> u64 {\n    let ghost (a, b) = (s.rank(), 1int);\n    s.v\n}\n}\n";
        let main = "fn main() { boot::limits::plan(&boot::limits::S { v: 1 }); }\n";
        let d = run(&[(LIB, lib), (MAIN, main)], "");
        assert!(
            d.len() == 1 && d[0].contains("::T::rank: ") && d[0].contains("nothing calls it"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_gated_statement_runs_through_its_last_branch() {
        // A planted `let .. = if .. { } else { .. };` and a `#[cfg(test)]` match arm with a struct
        // pattern are planted and test code to their end.
        let main = "use crate::limits::window_ok;\nfn main() {\n    let c = true;\n    \
                    #[cfg(feature = \"mut-skip\")]\n    let r = if c { false } else { window_ok(1) };\n}\n";
        let d = run(&[(LIB, CHECK), (MAIN, main)], "");
        assert!(d.len() == 1 && d[0].contains("nothing calls it"), "{d:#?}");
        let main = "use crate::limits::window_ok;\npub enum Op { A { n: u64 }, B }\nfn main() {\n    match Op::B {\n        \
                    #[cfg(test)]\n        Op::A { n } => { let _ = window_ok(n); }\n        _ => {}\n    }\n}\n";
        let d = run(&[(LIB, CHECK), (MAIN, main)], "");
        assert!(
            d.len() == 1 && d[0].contains("only test code calls it"),
            "{d:#?}"
        );
        // The statement after a gated one is shipped.
        let main = "use crate::limits::window_ok;\nfn main() {\n    let c = true;\n    \
                    #[cfg(feature = \"mut-skip\")]\n    let r = if c { false } else { true };\n    window_ok(1);\n}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
    }

    /// `body` in `main`, with `pick` and `window_ok` in scope: the check must stay unrun (planted code)
    /// or run (shipped code).
    fn gated(body: &str, shipped: bool) {
        let main = format!(
            "use crate::limits::window_ok;\nfn pick<A, B>(x: bool) -> bool {{ x }}\nfn main() {{\n{body}}}\n"
        );
        let d = run(&[(LIB, CHECK), (MAIN, &main)], "");
        if shipped {
            assert_eq!(d, Vec::<String>::new(), "{body}");
        } else {
            assert!(
                d.len() == 1 && d[0].contains("nothing calls it"),
                "{body}: {d:#?}"
            );
        }
    }

    #[test]
    fn a_gated_let_or_arm_ends_by_the_grammar_not_at_a_comma() {
        // Commas inside generic arguments, a type and closure parameters stay inside the planted code.
        gated(
            "    #[cfg(feature = \"mut-skip\")]\n    let r = pick::<u8, u8>(window_ok(1));\n",
            false,
        );
        gated(
            "    #[cfg(feature = \"mut-skip\")]\n    let r: Result<bool, ()> = Ok(window_ok(1));\n",
            false,
        );
        gated(
            "    #[cfg(feature = \"mut-skip\")]\n    let f = |a: u64, b: u64| window_ok(a + b);\n",
            false,
        );
        gated(
            "    let _ = match 1u8 {\n        #[cfg(feature = \"mut-skip\")]\n        0 => pick::<u8, u8>(window_ok(1)),\n        \
             _ => false,\n    };\n",
            false,
        );
        gated(
            "    let _ = match 1u8 {\n        #[cfg(feature = \"mut-skip\")]\n        0 => |a: u64, b: u64| window_ok(a + b),\n        \
             _ => |a: u64, b: u64| false,\n    };\n",
            false,
        );
    }

    #[test]
    fn nothing_carries_on_past_a_gated_block() {
        // The statement or arm after a gated block is shipped, whatever operator it starts with.
        gated(
            "    let mut x = false;\n    #[cfg(feature = \"mut-skip\")]\n    if x { x = true; }\n    *(&mut x) = window_ok(1);\n",
            true,
        );
        gated(
            "    match 1i32 {\n        #[cfg(feature = \"mut-skip\")]\n        0 => { return; }\n        -1 => { window_ok(1); }\n        _ => {}\n    }\n",
            true,
        );
        gated(
            "    match &Some(1u64) {\n        #[cfg(feature = \"mut-skip\")]\n        None => { return; }\n        &Some(n) => { window_ok(n); }\n        _ => {}\n    }\n",
            true,
        );
        gated(
            "    #[cfg(feature = \"mut-skip\")]\n    { return; }\n    window_ok(1);\n",
            true,
        );
        // An `if` runs through its `else if` and `else`; a leading `|` of an arm pattern is no closure.
        gated(
            "    let c = true;\n    #[cfg(feature = \"mut-skip\")]\n    if c { } else if !c { } else { window_ok(1); }\n",
            false,
        );
        gated(
            "    match 1u8 {\n        #[cfg(feature = \"mut-skip\")]\n        | 0 => {}\n        1 | 2 => { window_ok(1); }\n        _ => {}\n    }\n",
            true,
        );
    }

    #[test]
    fn a_brace_pattern_in_a_head_is_not_the_body() {
        // `if let`, `while let`, a let-chain and `for` patterns may hold braces; the body is the block after `=`
        // or `in`, and it is planted code too.
        let items = "    enum E { A { n: u64 }, B }\n    struct P { n: u64 }\n    let e = E::B;\n    let ps: Vec<P> = Vec::new();\n";
        for stmt in [
            "if let E::A { .. } = e { window_ok(1); }",
            "while let E::A { n } = e { window_ok(n); }",
            "if true && let E::A { n } = e { window_ok(n); }",
            "for P { n } in ps { window_ok(n); }",
            "'outer: for P { n } in ps { window_ok(n); }",
        ] {
            gated(
                &format!("{items}    #[cfg(feature = \"mut-skip\")]\n    {stmt}\n"),
                false,
            );
        }
        gated(
            &format!(
                "{items}    match 1u8 {{\n        #[cfg(feature = \"mut-skip\")]\n        0 => if let E::A {{ .. }} = e {{ window_ok(1); }},\n        \
                 _ => {{}}\n    }}\n"
            ),
            false,
        );
        // The statement after it is shipped.
        gated(
            &format!(
                "{items}    #[cfg(feature = \"mut-skip\")]\n    if let E::A {{ .. }} = e {{ }}\n    window_ok(1);\n"
            ),
            true,
        );
    }

    #[test]
    fn a_binding_starts_after_its_let_and_a_field_name_binds_nothing() {
        // A struct pattern's field name is not a binding; the shorthand is.
        let c = "pub struct C { pub window_ok: u64 }\nimpl C { pub fn new(v: u64) -> Self { Self { window_ok: v } } }\n";
        let main = "use crate::limits::window_ok;\nuse crate::c::C;\nfn main() {\n    let C { window_ok: w } = C::new(3);\n    \
                    let _ = [w].map(window_ok);\n}\n";
        assert_eq!(
            run(&[(LIB, CHECK), ("boot/src/c.rs", c), (MAIN, main)], ""),
            Vec::<String>::new()
        );
        let main = main
            .replace("let C { window_ok: w }", "let C { window_ok }")
            .replace("[w]", "[window_ok]");
        assert_eq!(
            run(&[(LIB, CHECK), ("boot/src/c.rs", c), (MAIN, &main)], "").len(),
            1
        );
        // The `let`'s own initializer still names the function; an `if let` binds only in its body.
        let main = "use crate::limits::window_ok;\nfn main() {\n    let window_ok = [3u64].map(window_ok)[0];\n}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
        let main = "use crate::limits::window_ok;\nfn main() {\n    if let Some(window_ok) = Some(1) { }\n    \
                    let a = 1;\n    let _ = [3u64].map(window_ok);\n}\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
    }

    #[test]
    fn a_call_of_a_bound_name_still_counts() {
        // A local closure and the function are not told apart: the call is taken as a call.
        let lib = format!(
            "{CHECK}pub fn plan(u: u64) -> bool {{\n    let window_ok = |x: u64| x > 2;\n    window_ok(u)\n}}\n"
        );
        let main = "fn main() { boot::limits::plan(3); }\n";
        assert_eq!(run(&[(LIB, &lib), (MAIN, main)], ""), Vec::<String>::new());
    }

    #[test]
    fn dev_features_gate_like_test_features() {
        let main = "use crate::limits::window_ok;\n#[cfg(feature = \"dev-serve\")]\nfn dev() { window_ok(1); }\n\
                    fn main() {\n    #[cfg(feature = \"hw-smoke\")]\n    window_ok(2);\n    #[cfg(feature = \"dev-serve\")]\n    dev();\n}\n";
        let d = run(
            &[(LIB, CHECK), (MAIN, main)],
            "dev_features = [\"dev-*\", \"hw-smoke\"]\n",
        );
        assert!(
            d.len() == 1 && d[0].contains("only test code calls it"),
            "{d:#?}"
        );
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], ""), Vec::<String>::new());
    }

    #[test]
    fn a_function_nested_in_a_method_is_free() {
        let main = "pub struct W;\nimpl W {\n    pub fn run(&self) -> bool {\n        fn helper(u: u64) -> bool {\n            \
                    #[cfg(feature = \"mut-h\")]\n            return true;\n            u > 4\n        }\n        helper(5)\n    }\n}\n\
                    fn main() { W.run(); }\n";
        assert_eq!(run(&[(MAIN, main)], ""), Vec::<String>::new());
        // An impl inside a function body still holds methods.
        let main = "fn main() {\n    struct V;\n    impl V {\n        fn check(&self) -> bool {\n            \
                    #[cfg(feature = \"mut-v\")]\n            return true;\n            false\n        }\n    }\n}\n";
        let d = run(&[(MAIN, main)], "");
        assert!(d.len() == 1 && d[0].contains("::V::check: "), "{d:#?}");
    }

    #[test]
    fn a_reexport_rename_counts_everywhere() {
        let lib = "pub mod limits;\npub use limits::window_ok as wok;\n";
        let main = "use boot::wok;\nfn main() { wok(1); }\n";
        let files = [("boot/src/lib.rs", lib), (LIB, CHECK), (MAIN, main)];
        assert_eq!(run(&files, ""), Vec::<String>::new());
        // A private rename does not leave its file.
        let lib = "pub mod limits;\nuse limits::window_ok as wok;\n";
        let main = "fn wok(u: u64) {}\nfn main() { wok(1); }\n";
        let files = [("boot/src/lib.rs", lib), (LIB, CHECK), (MAIN, main)];
        assert_eq!(run(&files, "").len(), 1);
    }

    #[test]
    fn a_binding_named_like_the_check_is_not_the_check() {
        let lib =
            format!("{CHECK}pub fn plan(u: u64) -> bool {{ let window_ok = u > 2; window_ok }}\n");
        let main = "fn main() { boot::limits::plan(3); }\n";
        let d = run(&[(LIB, &lib), (MAIN, main)], "");
        assert!(d.len() == 1 && d[0].contains("::window_ok: "), "{d:#?}");
        // A parameter too; a call of the name still counts, and so does a use after the binding's block.
        let lib = format!("{CHECK}pub fn plan(window_ok: bool) -> bool {{ window_ok }}\n");
        assert_eq!(run(&[(LIB, &lib), (MAIN, main)], "").len(), 1);
        let lib = format!(
            "{CHECK}pub fn plan(u: u64) -> bool {{\n    {{ let window_ok = 1; }}\n    [u].map(window_ok)[0]\n}}\n"
        );
        assert_eq!(run(&[(LIB, &lib), (MAIN, main)], ""), Vec::<String>::new());
    }

    #[test]
    fn a_control_gated_module_file_is_planted() {
        let lib = "pub mod limits;\n#[cfg(feature = \"mut-forge\")]\nmod forge;\n#[cfg(any(test, feature = \"mut-y\"))]\nmod fixtures;\n";
        let forge = "pub fn planted() -> bool { crate::limits::window_ok(1) }\n";
        let fixtures = "pub fn cases() -> bool { crate::limits::window_ok(2) }\n";
        let files = [
            ("boot/src/lib.rs", lib),
            (LIB, CHECK),
            ("boot/src/forge.rs", forge),
            ("boot/src/fixtures.rs", fixtures),
            (
                MAIN,
                "fn main() { boot::forge::planted(); boot::fixtures::cases(); }\n",
            ),
        ];
        let d = run(&files, "");
        assert!(
            d.len() == 1
                && d[0].contains("::window_ok: ")
                && d[0].contains("only test code calls it"),
            "{d:#?}"
        );
    }

    #[test]
    fn trait_sites_and_unresolved_sites() {
        let lib = "pub trait Backend {\n    fn poll(&self) -> bool;\n}\nimpl Backend for S {\n    fn poll(&self) -> bool { true }\n}\n\
                   pub fn check_a() -> bool { true }\npub fn check_b() -> bool { true }\n";
        let site = "[planted_features.expect]\n\"PF-b.mut-poll\" = \"boot/src/limits.rs::Backend::poll\"\n\
                    \"PF-b.mut-two\" = [\"boot/src/limits.rs::check_a\", { site = \"boot/src/limits.rs::check_b\" }]\n\
                    \"PF-b.mut-gone\" = \"boot/src/limits.rs::Backend::gone\"\n";
        let d = run(
            &[
                (LIB, lib),
                (MAIN, "fn main() {}\n"),
                (".verus-mutants.d/PF-b.toml", site),
            ],
            "sites = [\".verus-mutants.d\"]\n",
        );
        assert_eq!(d.len(), 5, "{d:#?}");
        for needle in [
            "::Backend::poll: ",
            "::S::poll: ",
            "::check_a: ",
            "::check_b: ",
        ] {
            assert!(d.iter().any(|m| m.contains(needle)), "{needle}: {d:#?}");
        }
        assert!(
            d.iter().any(|m| m.contains("expected site `boot/src/limits.rs::Backend::gone` of `PF-b.mut-gone` names no function")),
            "{d:#?}"
        );
    }

    #[test]
    fn paths_methods_and_bare_names_narrow_the_callee() {
        // `$crate::bind::check_bindings` names the `bind` module's function, not another crate's.
        let kernels = "pub const fn check_bindings() -> bool { true }\n\
                       macro_rules! bind { () => { $crate::bind::check_bindings() } }\n";
        let layout = CHECK.replace("window_ok", "check_bindings");
        let d = run(
            &[
                ("kernels/src/bind.rs", kernels),
                ("layout/src/bind_check.rs", &layout),
            ],
            "",
        );
        assert!(
            d.len() == 1 && d[0].starts_with("layout/src/bind_check.rs:1: "),
            "{d:#?}"
        );
        // A re-exporting module, or an unknown qualifier, reaches every function of the name.
        let facade = "pub use layout::bind_check::check_bindings;\n";
        let main = "fn main() { facade::check_bindings(); }\n";
        let files = [
            ("kernels/src/bind.rs", kernels),
            ("layout/src/bind_check.rs", &layout),
            ("facade/src/lib.rs", facade),
            (MAIN, main),
        ];
        assert_eq!(run(&files, ""), Vec::<String>::new());
        let main = "fn main() { T::check_bindings(); }\n";
        assert_eq!(
            run(&[("layout/src/bind_check.rs", &layout), (MAIN, main)], ""),
            Vec::<String>::new()
        );
        // `.f()` runs methods only; `f()` runs free functions only.
        let main = "fn main() { x.window_ok(1); }\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, main)], "").len(), 1);
        let method = CHECK.replace(
            "pub fn window_ok(units",
            "impl W {\n pub fn window_ok(&self, units",
        ) + "}\n";
        let main = "fn main() { window_ok(1); }\n";
        let d = run(&[(LIB, &method), (MAIN, main)], "");
        assert!(d.len() == 1 && d[0].contains("::W::window_ok: "), "{d:#?}");
    }

    #[test]
    fn a_bare_name_resolves_in_its_file() {
        // `f()` names the file's own function or an import; a glob or a macro body names any.
        let other = "pub fn window_ok(u: u64) -> bool { u > 1 }\npub fn caller() -> bool { window_ok(2) }\n";
        let main = "fn main() { other::caller(); }\n";
        let files = [(LIB, CHECK), ("boot/src/other.rs", other), (MAIN, main)];
        assert_eq!(run(&files, "").len(), 1);
        let glob = format!(
            "use crate::limits::*;\n{}",
            other.replace("pub fn window_ok(u: u64) -> bool { u > 1 }\n", "")
        );
        let files = [
            (LIB, CHECK),
            ("boot/src/other.rs", glob.as_str()),
            (MAIN, main),
        ];
        assert_eq!(run(&files, ""), Vec::<String>::new());
        let mac = "macro_rules! m { () => { window_ok(1) } }\nfn main() { m!(); }\n";
        assert_eq!(run(&[(LIB, CHECK), (MAIN, mac)], ""), Vec::<String>::new());
    }

    #[test]
    fn a_macro_body_is_read_where_the_macro_is_used() {
        const GLUE: &str = "boot/src/glue.rs";
        let none = Vec::<String>::new();
        let mac = "#[macro_export]\nmacro_rules! m { () => { window_ok(1) } }\n";
        // No code uses it, or only a test does.
        let d = run(&[(LIB, CHECK), (GLUE, mac), (MAIN, "fn main() {}\n")], "");
        assert!(
            d.len() == 1
                && d[0].contains(
                    "nothing calls it, but for the macro `m`, which no code that runs uses"
                ),
            "{d:#?}"
        );
        for main in [
            "fn main() {}\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn t() { m!(); }\n}\n",
            "fn idle() { m!(); }\nfn main() {}\n",
            "macro_rules! n { () => { m!() } }\nfn main() {}\n",
        ] {
            let d = run(&[(LIB, CHECK), (GLUE, mac), (MAIN, main)], "");
            assert_eq!(d.len(), 1, "{main}: {d:#?}");
        }
        for main in [
            "fn idle() { m!(); }\nfn main() { idle(); }\n",
            "fn main() { boot::m! {} }\n",
            "static OK: bool = m!();\nfn main() {}\n",
            // Through another macro, handed to another macro, and under another name.
            "macro_rules! n { () => { m!() } }\nfn main() { n!(); }\n",
            "macro_rules! each { ($f:ident) => { $f!() } }\nfn main() { each!(m); }\n",
            "use boot::m as fits;\nfn main() { fits!(); }\n",
        ] {
            let d = run(&[(LIB, CHECK), (GLUE, mac), (MAIN, main)], "");
            assert_eq!(d, none, "{main}");
        }
    }

    /// The glue macro's text, with `sig` for its function's signature, in an impl of `of`.
    fn glue(of: &str, sig: &str) -> String {
        format!(
            "macro_rules! glue {{ ($s:ident) => {{\n    pub struct $s;\n    impl {of} for $s {{\n        \
             {sig} -> bool {{ window_ok(1) }}\n    }}\n}} }}\n"
        )
    }

    fn with_glue(glue: &str, main: &str) -> Vec<String> {
        let lib = format!("{CHECK}pub trait Hosted {{\n    fn submit(&self) -> bool;\n}}\n");
        run(&[(LIB, &lib), ("boot/src/glue.rs", glue), (MAIN, main)], "")
    }

    #[test]
    fn a_function_in_a_macro_runs_when_run_code_mentions_its_name() {
        let none = Vec::<String>::new();
        let hosted = glue("$crate::Hosted", "fn submit(&self)");
        // The macro is used, and nothing that runs calls `submit`: the server lost its call.
        let d = with_glue(&hosted, "glue! { Session }\nfn main() {}\n");
        assert!(
            d.len() == 1
                && d[0].contains(
                    "but for `submit` in the macro `glue`, which no code that runs calls"
                ),
            "{d:#?}"
        );
        for main in [
            "glue! { Session }\nfn idle() { s.submit(); }\nfn main() {}\n",
            // The call is there, and the macro is not used.
            "fn main() { s.submit(); }\n",
        ] {
            assert_eq!(with_glue(&hosted, main).len(), 1, "{main}");
        }
        for main in [
            "glue! { Session }\nfn main() { s.submit(); }\n",
            "fn main() { s.submit(); }\nglue! { Session }\n",
            "glue! { Session }\nfn main() { step(); }\nfn step() { s.submit(); }\n",
        ] {
            assert_eq!(with_glue(&hosted, main), none, "{main}");
        }
    }

    #[test]
    fn a_function_in_a_macro_that_others_call_runs_with_the_macro() {
        let main = "glue! { Session }\nfn main() {}\n";
        let none = Vec::<String>::new();
        // The compiler calls a method of a trait that the workspace does not define; one that the macro is given may be such.
        for of in ["Drop", "std::fmt::Display", "Iterator<Item = u8>", "$t"] {
            let d = with_glue(&glue(of, "fn submit(&self)"), main);
            assert_eq!(d, none, "{of}");
        }
        for sig in [
            "fn $f(&self)",
            "fn main()",
            "extern \"C\" fn submit()",
            "#[no_mangle]\n        fn submit()",
        ] {
            let d = with_glue(&glue("$crate::Hosted", sig), main);
            assert_eq!(d, none, "{sig}");
        }
        // Test and planted functions in it call nothing.
        for attr in [
            "#[test]",
            "#[cfg(test)]",
            "#[cfg(feature = \"mut-window\")]",
        ] {
            let text = glue(
                "$crate::Hosted",
                &format!("{attr}\n        fn submit(&self)"),
            );
            let d = with_glue(&text, "glue! { Session }\nfn main() { s.submit(); }\n");
            assert_eq!(d.len(), 1, "{attr}: {d:#?}");
        }
    }

    #[test]
    fn the_words_of_a_macro_are_its_own_or_of_one_function_in_it() {
        let none = Vec::<String>::new();
        // A brace group in a clause is not the body.
        let text = "macro_rules! glue { () => {\n    fn a(x: u64) -> bool\n        requires match x { 0 => true, _ => false } == true,\n    \
                    { window_ok(x) }\n    fn b() { a(1); }\n} }\n";
        assert_eq!(with_glue(text, "glue!();\nfn main() {}\n").len(), 1);
        assert_eq!(with_glue(text, "glue!();\nfn main() { b(); }\n"), none);
        // Nor is one right before the body.
        let text = "macro_rules! glue { () => {\n    fn a(x: u64) -> bool\n        ensures match x { 0 => true, _ => false }\n    \
                    { window_ok(x) }\n    fn b() { a(1); }\n} }\n";
        assert_eq!(with_glue(text, "glue!();\nfn main() {}\n").len(), 1);
        assert_eq!(with_glue(text, "glue!();\nfn main() { b(); }\n"), none);
        // What stands outside its functions runs with the macro.
        let text =
            "macro_rules! glue { () => {\n    fn b() {}\n    static T: bool = window_ok(1);\n} }\n";
        assert_eq!(with_glue(text, "glue!();\nfn main() {}\n"), none);
        assert_eq!(with_glue(text, "fn main() {}\n").len(), 1);
    }

    #[test]
    fn a_rename_counts_in_its_own_file_only() {
        let lib =
            format!("{CHECK}#[cfg(test)]\nmod tests {{\n    use super::window_ok as w;\n}}\n");
        let main = "fn w() {}\nfn main() { w(); }\n";
        let d = run(&[(LIB, &lib), (MAIN, main)], "");
        assert!(d.len() == 1 && d[0].contains("::window_ok: "), "{d:#?}");
    }

    #[test]
    fn an_allow_entry_names_a_method_by_its_type() {
        let lib = CHECK.replace(
            "pub fn window_ok(units",
            "impl W {\n pub fn window_ok(&self, units",
        ) + "}\n";
        let bare =
            format!("allow = [{{ file = \"{LIB}\", item = \"window_ok\", reason = \"r\" }}]\n");
        let d = run(&[(LIB, &lib)], &bare);
        assert!(
            d.len() == 2
                && d.iter()
                    .any(|m| m.contains("allow entry `window_ok` keeps out no finding")),
            "{d:#?}"
        );
        let typed =
            format!("allow = [{{ file = \"{LIB}\", item = \"W::window_ok\", reason = \"r\" }}]\n");
        assert_eq!(run(&[(LIB, &lib)], &typed), Vec::<String>::new());
    }

    #[test]
    fn a_method_call_reaches_inherent_methods_only_in_crates_it_depends_on() {
        let emit = "pub struct Emit;\nimpl Emit {\n    pub fn admit(&self) -> bool {\n        \
                    #[cfg(feature = \"mut-admit\")]\n        return true;\n        false\n    }\n}\n";
        let a = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", emit),
        ];
        // `b` does not depend on `a`: its `.admit()` calls some other type's method.
        let main = "fn main() { let t = Other; t.admit(); }\n";
        let mut files = a.to_vec();
        files.extend([
            ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
            ("b/src/main.rs", main),
        ]);
        let d = run(&files, "");
        assert!(
            d.len() == 1 && d[0].starts_with("a/src/lib.rs:") && d[0].contains("::Emit::admit: "),
            "{d:#?}"
        );
        // A crate that depends on `a` reaches it.
        let mut files = a.to_vec();
        files.extend([
            (
                "b/Cargo.toml",
                "[package]\nname = \"b\"\n[dependencies]\na = { path = \"../a\" }\n",
            ),
            ("b/src/main.rs", main),
        ]);
        assert_eq!(run(&files, ""), Vec::<String>::new());
        // A trait method stays matched across crates (a generic or `dyn` call).
        let tr = emit
            .replace(
                "impl Emit {",
                "pub trait Admit { fn admit(&self) -> bool; }\nimpl Admit for Emit {",
            )
            .replace("pub fn admit", "fn admit");
        let mut files = vec![
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", tr.as_str()),
        ];
        files.extend([
            ("b/Cargo.toml", "[package]\nname = \"b\"\n"),
            ("b/src/main.rs", main),
        ]);
        assert_eq!(run(&files, ""), Vec::<String>::new());
    }

    #[test]
    fn same_name_callers_and_test_gated_callers_are_named() {
        // A forwarding method of another type is a caller, named as the chain's head.
        let lib = "impl Hip {\n    fn poll_copy(&self) -> bool { self.inner.poll_copy() }\n}\n\
                   impl Stream {\n    fn poll_copy(&self) -> bool {\n        #[cfg(feature = \"mut-poll\")]\n        \
                   return true;\n        false\n    }\n}\n";
        let d = run(&[(LIB, lib), (MAIN, "fn main() {}\n")], "");
        assert!(
            d.len() == 1
                && d[0].contains("::Stream::poll_copy: ")
                && d[0].contains("its callers run only from `Hip::poll_copy`"),
            "{d:#?}"
        );
        // A `#[cfg(test)]` or `any(test, mut-x)` statement is test code.
        let main = "fn main() {\n    #[cfg(test)]\n    window_ok(1);\n    #[cfg(any(test, feature = \"mut-y\"))]\n    window_ok(2);\n}\n";
        let d = run(&[(LIB, CHECK), (MAIN, main)], "");
        assert!(
            d.len() == 1 && d[0].contains("only test code calls it"),
            "{d:#?}"
        );
        // Code gated on a test feature and a control is not shipped.
        let main = "use crate::limits::window_ok;\n#[cfg(any(feature = \"test-support\", feature = \"mut-y\"))]\npub fn fake() { window_ok(1); }\n\
                    fn main() { fake(); }\n";
        let d = run_with_test_features(
            &[
                ("boot/Cargo.toml", "[package]\nname = \"boot\"\n"),
                (LIB, CHECK),
                (MAIN, main),
            ],
            &["test-support"],
        );
        assert!(
            d.len() == 1 && d[0].contains("only test code calls it"),
            "{d:#?}"
        );
        assert_eq!(
            run_with_test_features(&[(LIB, CHECK), (MAIN, main)], &[]),
            Vec::<String>::new()
        );
    }
}
