//! `shown_names`: what a crate shows of chosen other crates is a list, each line with its reason.
//!
//! For a crate that others build on, over one that is no interface of its own: a name of that crate in a public item is a promise
//! to every user all the same. The rule reads the public items of the one crate that `include` names, and finds each name of
//! `crates` in
//!
//! * `signature`: parameters, return type and generics of a function; the generics and the `pub` fields of a struct; the head of an
//!   enum or a trait; a `type`, `const` or `static`;
//! * `contract`: the clauses of a function (`requires`, `ensures`, `returns`, ..);
//! * `body`: the body of an `open` spec function, the variants of an enum, and what a trait declares;
//! * `impl`: the head of an `impl` block (`impl From<Inner> for Outer`);
//! * `associated`: a type that a trait impl gives (`type Item = ..`);
//! * `reexport`: a `pub use`.
//!
//! An item counts when users reach it: the crate root, or a module that they reach, hands on its name by `pub use`, or its impl's type;
//! it is in a file below a `pub mod` of the root, or in a module that is handed on by a glob; or it is a public type that the signature
//! of such an item names, since its methods can be called. A `pub mod` further down is not asked for, so an item of a private module
//! below a public one counts too. A function of a trait impl counts without a `pub`, by its contract and its body: its signature is the trait's,
//! and the types in it stand in the head of the impl or among those that it gives.
//!
//! `shown` is the list: `"<where> <item> <name>" = "<reason>"`, with a method as `Type::method` and the name as its own crate has it,
//! whatever an import calls it here. What is shown and not listed is a finding at the item, and a line that shows nothing any more is
//! one too. A blank reason is an error.
//!
//! A name is followed through imports of names, modules and whole crates, renames, and aliases that users do not see (one that they see
//! has a line of its own). Not seen: a name that a macro writes, and one that comes only through a type of a third crate or a trait that
//! is declared elsewhere. Two items of one name in two modules share their lines. A glob import from one of `crates` is a finding, since
//! nobody can tell from one file what it brings. Test code is not judged.
//!
//! * `crates`: the other crates, as code names them (`inner_session`).
//! * `shown`: the list, a table.
//! * `help`: replaces the default advice.
//!
//! ```toml
//! [ast.rules.session-shows]
//! kind = "shown_names"
//! include = ["runtime/session/src/**"]
//! crates = ["inner_session"]
//! [ast.rules.session-shows.shown]
//! "signature Session::step StepName" = "names a request to its caller"
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, ItemKind, ParsedFile, Tok, TokKind, TypeDef, TypeKind, UsePath};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "shown_names";
/// One-line summary.
pub const SUMMARY: &str =
    "what a crate's public items show of chosen other crates is a list, each line with its reason";
/// The parameters that hold names of the workspace. A stale line of `shown` is this rule's own finding.
pub const NAMES: &[NameParam] = &[NameParam::new("crates", NameKind::Words)];

const HELP: &str = "say it by a name of this crate's own, or make the item `pub(crate)`; if it has to show, list it with who needs it";
const PLACES: [&str; 6] = [
    "signature",
    "contract",
    "body",
    "impl",
    "associated",
    "reexport",
];
/// The words that begin a clause of a function's contract.
const CLAUSES: [&str; 8] = [
    "requires",
    "recommends",
    "ensures",
    "default_ensures",
    "returns",
    "decreases",
    "opens_invariants",
    "no_unwind",
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    crates: Vec<String>,
    #[serde(default)]
    shown: BTreeMap<String, String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, no crate, a line of `shown` that is not `<where> <item> <name>`, or one without a reason.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.crates.is_empty() {
        bail!("rule `{ID}`: `crates` is empty");
    }
    for (line, reason) in &p.shown {
        let words: Vec<&str> = line.split(' ').collect();
        if words.len() != 3 || !PLACES.contains(&words[0]) || words.contains(&"") {
            bail!(
                "rule `{ID}`: `{line}` is not `<where> <item> <name>` (where: {})",
                PLACES.join(", ")
            );
        }
        if reason.trim().is_empty() {
            bail!("rule `{ID}`: `{line}` has no reason");
        }
    }
    Ok(Box::new(Rule { p }))
}

/// A name in a file, and what the other crates call it: several for an alias of several.
type Names = BTreeMap<String, BTreeSet<String>>;

/// A name without the mark of a raw one: `r#e` is `e`.
fn word(name: &str) -> &str {
    name.trim_start_matches("r#")
}

/// The name that a path gives: its first type, or its last word when it has none (`session::Held::new` gives `Held`).
fn given<'s>(path: &[&'s str]) -> &'s str {
    let typed = path.iter().find(|w| w.starts_with(char::is_uppercase));
    typed.or_else(|| path.last()).copied().unwrap_or("")
}

/// One import: the path, the name it has here (`*` for a glob), whether it is `pub`, and its place.
struct Import<'a> {
    path: Vec<&'a str>,
    here: &'a str,
    public: bool,
    at: (u32, u32),
}

/// What `f` imports, test code aside. A path that ends in `self` names its module.
fn imports<'a>(f: &'a ParsedFile) -> Vec<Import<'a>> {
    let shipped = f.use_paths.iter().filter(|u| !f.is_test_line(u.line));
    let one = |u: &'a UsePath| {
        let mut path: Vec<&str> = u.path.split("::").map(word).collect();
        if path.len() > 1 && path.last() == Some(&"self") {
            path.pop();
        }
        let last = path.last().copied().unwrap_or("");
        // `use a::B as C` stands in both lists.
        let renamed = f.use_renames.iter().find(|r| {
            let before = path[..path.len() - 1].iter().copied();
            word(&r.name) == last && r.line == u.line && r.path.iter().map(|s| word(s)).eq(before)
        });
        let here = renamed.map_or(last, |r| word(&r.rename));
        Import {
            path,
            here,
            public: u.public,
            at: (u.line, u.col),
        }
    };
    shipped.map(one).collect()
}

/// The names that `extern crate x as y;` gives, with the crate of each: known in every file when it stands in the root.
fn externs(f: &ParsedFile) -> Vec<(&str, &str)> {
    let ident = |k: usize| {
        f.tokens
            .get(k)
            .filter(|t| t.kind == TokKind::Ident)
            .map(|t| word(&t.text))
    };
    let one = |k: &usize| {
        let named = ident(k + 1) == Some("crate") && ident(k + 3) == Some("as");
        Some((ident(k + 4).filter(|_| named)?, ident(k + 2)?))
    };
    f.positions("extern").iter().filter_map(one).collect()
}

/// The words of the language that may stand before a path that starts with `::`.
const BEFORE_A_PATH: [&str; 12] = [
    "as", "const", "dyn", "for", "ghost", "impl", "in", "mut", "return", "tracked", "type", "where",
];
/// The words by which a path starts inside its own crate.
const INSIDE: [&str; 3] = ["crate", "self", "super"];

/// The files of one crate, by their paths below its `src/`.
type Files<'a> = BTreeMap<&'a str, &'a ParsedFile>;

/// What of a crate its users see: the names that they reach, and the modules whose public items they all reach.
#[derive(Default)]
struct Reach<'a> {
    names: BTreeSet<&'a str>,
    modules: BTreeSet<&'a str>,
}

impl Reach<'_> {
    /// Whether users see the public item `name` of the file `at`.
    fn sees(&self, at: &str, name: &str) -> bool {
        self.modules.contains(top(at)) || self.names.contains(word(name))
    }
}

/// The first folder or file below `src/`: the module of the root that holds the file.
fn top(at: &str) -> &str {
    at.split('/').next().unwrap_or(at).trim_end_matches(".rs")
}

/// The file of the module above the one in `at`.
fn above<'a>(files: &Files<'a>, at: &str) -> Option<&'a str> {
    let at = at.strip_suffix("/mod.rs").unwrap_or(at);
    let up = at.rsplit_once('/').map(|(dir, _)| dir);
    let near = up.map_or_else(
        || vec!["lib.rs".to_string()],
        |dir| vec![format!("{dir}.rs"), format!("{dir}/mod.rs")],
    );
    near.iter()
        .find_map(|n| files.get_key_value(n.as_str()).map(|(k, _)| *k))
}

/// The file of the module named `module`.
fn home<'a>(files: &Files<'a>, module: &str) -> Option<&'a str> {
    files.keys().copied().find(|k| {
        let bare = k.trim_end_matches("/mod.rs").trim_end_matches(".rs");
        bare.rsplit('/').next() == Some(module)
    })
}

/// The tokens from `from` to the end of the item: a `;`, or the brace that closes its body.
fn statement(f: &ParsedFile, from: (u32, u32)) -> &[Tok] {
    let start = f.token_index(from);
    let mut depth = 0_i32;
    for (k, t) in f.tokens[start..].iter().enumerate() {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth < 0 {
                    return &f.tokens[start..start + k];
                }
                if depth == 0 && t.text == "}" {
                    return &f.tokens[start..=start + k];
                }
            }
            _ if depth == 0 && t.is_punct(";") => return &f.tokens[start..start + k],
            _ => {}
        }
    }
    &f.tokens[start..]
}

/// How the token at `k` changes the depth of groups. With `angles`, `<..>` is a group too; the `>` of `->` and `=>` closes nothing.
fn step(toks: &[Tok], k: usize, angles: bool) -> i32 {
    let t = &toks[k];
    let arrow = k > 0 && (toks[k - 1].is_punct("-") || toks[k - 1].is_punct("="));
    match t.kind {
        TokKind::Open => 1,
        TokKind::Close => -1,
        _ if angles && t.is_punct("<") => 1,
        _ if angles && t.is_punct(">") && !arrow => -1,
        _ => 0,
    }
}

/// `toks` before the first one that `end` takes and that stands in no group, and the rest. `angles` is for text that holds types and no
/// comparison.
fn cut(toks: &[Tok], angles: bool, end: impl Fn(&Tok) -> bool) -> (&[Tok], &[Tok]) {
    let mut depth = 0;
    for (k, t) in toks.iter().enumerate() {
        if depth <= 0 && end(t) {
            return toks.split_at(k);
        }
        depth += step(toks, k, angles);
    }
    (toks, &[])
}

/// The tokens behind the group that `toks` begins with; all of them when they begin with none.
fn behind(toks: &[Tok]) -> &[Tok] {
    let mut depth = 0;
    for k in 0..toks.len() {
        depth += step(toks, k, true);
        if depth == 0 {
            return if k == 0 { toks } else { &toks[k + 1..] };
        }
    }
    &[]
}

/// The signature, the contract and the body of a function.
fn parts<'a>(f: &'a ParsedFile, func: &FnInfo) -> [&'a [Tok]; 3] {
    let start = (func.line, func.col);
    let (head, body) = func.body_span.map_or_else(
        || {
            let from = &f.tokens[f.token_index(start)..];
            (cut(from, false, |t| t.is_punct(";")).0, &[][..])
        },
        |(open, close)| (f.tokens_between(start, open), f.tokens_between(open, close)),
    );
    let (signature, contract) = cut(head, false, |t| CLAUSES.iter().any(|c| t.is_ident(c)));
    [signature, contract, body]
}

/// An `impl` block: its head, its body, the last word of its self type, and whether it is of a trait.
struct Block<'a> {
    head: &'a [Tok],
    body: &'a [Tok],
    of: &'a str,
    of_trait: bool,
}

/// The `impl` blocks of `f`, by its tokens. In a type, `impl` stands behind other tokens than an item's does.
fn blocks(f: &ParsedFile) -> Vec<Block<'_>> {
    let begins = |k: usize| {
        k == 0 || {
            let before = &f.tokens[k - 1];
            let ends = ["}", "{", ";", "]"].contains(&before.text.as_str());
            ends || before.is_ident("unsafe") || before.is_ident("default")
        }
    };
    let block = |k: usize| -> Option<Block<'_>> {
        let whole = statement(f, (f.tokens[k].line, f.tokens[k].col));
        let (head, body) = cut(whole, true, |t| t.text == "{");
        // Behind the generics of the impl itself.
        let rest = head.get(1..).filter(|r| !r.is_empty())?;
        let rest = if rest[0].is_punct("<") {
            behind(rest)
        } else {
            rest
        };
        // A `for<'a>` of a bound stands behind `where` or in angles.
        let (before, from) = cut(rest, true, |t| t.is_ident("for") || t.is_ident("where"));
        let of_trait = from.first().is_some_and(|t| t.is_ident("for"));
        let own = if of_trait { &from[1..] } else { before };
        let path = cut(own, false, |t| t.is_punct("<") || t.is_ident("where")).0;
        let of = path.iter().rev().find(|t| t.kind == TokKind::Ident)?;
        Some(Block {
            head,
            body,
            of: word(&of.text),
            of_trait,
        })
    };
    let at = f.positions("impl").iter().copied();
    at.filter(|k| begins(*k) && !f.is_test_line(f.tokens[*k].line))
        .filter_map(block)
        .collect()
}

/// A piece of what users see: where it stands in its item, the item, its tokens, and the item's place.
struct Piece<'a> {
    place: &'static str,
    item: String,
    toks: &'a [Tok],
    at: (u32, u32),
}

impl<'a> Piece<'a> {
    fn new(place: &'static str, item: &str, toks: &'a [Tok], at: (u32, u32)) -> Self {
        Self {
            place,
            item: item.to_string(),
            toks,
            at,
        }
    }
}

/// What users see of one file, its `pub use` aside.
fn pieces<'a>(files: &Files<'a>, at: &str, reach: &Reach<'_>) -> Vec<Piece<'a>> {
    let f = files[at];
    let sees = |name: &str, line: u32| !f.is_test_line(line) && reach.sees(at, name);
    let mut out = Vec::new();
    for func in f
        .fns
        .iter()
        .filter(|x| !x.in_trait && (x.declared_pub || x.impl_trait.is_some()))
    {
        let of = func.impl_self.as_deref();
        if !sees(of.unwrap_or(&func.name), func.line) {
            continue;
        }
        let item = of.map_or_else(|| func.name.clone(), |o| format!("{o}::{}", func.name));
        let [signature, contract, body] = parts(f, func);
        let line = (func.line, func.col);
        // In a trait impl the signature is the trait's: a type there is the trait's own, an argument of it, or one the impl gives.
        if func.impl_trait.is_none() {
            out.push(Piece::new("signature", &item, signature, line));
        }
        out.push(Piece::new("contract", &item, contract, line));
        if func.open {
            out.push(Piece::new("body", &item, body, line));
        }
    }
    for t in f.types.iter().filter(|t| t.public && sees(&t.name, t.line)) {
        out.extend(of_type(f, t));
    }
    for i in f.items.iter().filter(|i| i.public && sees(&i.name, i.line)) {
        let line = (i.line, i.col);
        if matches!(i.kind, ItemKind::Const | ItemKind::Static) {
            out.push(Piece::new("signature", &i.name, statement(f, line), line));
        } else if i.kind == ItemKind::Trait {
            let (head, body) = cut(statement(f, line), false, |x| x.text == "{");
            out.push(Piece::new("signature", &i.name, head, line));
            out.push(Piece::new("body", &i.name, body, line));
        }
    }
    for b in blocks(f).into_iter().filter(|b| reach.sees(at, b.of)) {
        out.push(Piece::new(
            "impl",
            b.of,
            b.head,
            (b.head[0].line, b.head[0].col),
        ));
        let mut rest = b.body.get(1..).filter(|_| b.of_trait).unwrap_or(&[]);
        while !rest.is_empty() {
            let from = cut(rest, false, |x| x.is_ident("type")).1;
            let (one, after) = cut(from, false, |x| x.is_punct(";"));
            if let Some(name) = one.get(1) {
                let item = format!("{}::{}", b.of, name.text);
                out.push(Piece::new(
                    "associated",
                    &item,
                    &one[1..],
                    (name.line, name.col),
                ));
            }
            rest = after;
        }
    }
    out
}

/// The pieces of a struct, an enum or an alias.
fn of_type<'a>(f: &'a ParsedFile, t: &TypeDef) -> Vec<Piece<'a>> {
    let at = (t.line, t.col);
    let whole = statement(f, at);
    if t.kind == TypeKind::Alias {
        return vec![Piece::new("signature", &t.name, whole, at)];
    }
    let (head, rest) = cut(whole, true, |x| x.kind == TokKind::Open);
    let mut out = vec![Piece::new("signature", &t.name, head, at)];
    if t.kind == TypeKind::Enum {
        out.push(Piece::new("body", &t.name, rest, at));
        return out;
    }
    // The `where` of a tuple struct.
    out.push(Piece::new("signature", &t.name, behind(rest), at));
    for field in t.fields.iter().filter(|x| x.public) {
        let from = &f.tokens[f.token_index((field.line, field.col))..];
        let toks = cut(from, true, |x| x.is_punct(",") || x.kind == TokKind::Close).0;
        out.push(Piece::new("signature", &t.name, toks, at));
    }
    out
}

/// What users see: from the root's `pub mod`, each `pub use` of the root and of a module that they reach, and each public type of the crate that something they see names, its
/// contract aside, since they can call its methods.
fn reached<'a>(files: &Files<'a>) -> Reach<'a> {
    let root = files["lib.rs"];
    let mut reach = Reach::default();
    let open = root
        .surface
        .iter()
        .filter(|i| i.public && i.keyword == "mod");
    reach
        .modules
        .extend(open.map(|i| word(&i.name)).chain(["lib"]));
    let types = files.values().flat_map(|f| &f.types).filter(|t| t.public);
    let own: BTreeSet<&str> = types.map(|t| word(&t.name)).collect();
    loop {
        let mut more: BTreeSet<&str> = BTreeSet::new();
        for at in files.keys() {
            let seen = pieces(files, at, &reach);
            for p in seen
                .iter()
                .filter(|p| !["contract", "body", "impl"].contains(&p.place))
            {
                let words = p.toks.iter().filter(|t| t.kind == TokKind::Ident);
                more.extend(words.filter_map(|t| own.get(word(&t.text))));
            }
        }
        let mut modules: BTreeSet<&str> = BTreeSet::new();
        for (at, f) in files {
            let open = reach.modules.contains(top(at));
            for i in imports(f) {
                let last = i.path[i.path.len() - 1];
                if open && i.public && i.here == "*" {
                    modules.extend(i.path.iter().find(|s| !INSIDE.contains(s)));
                } else if open && i.public {
                    // The item stands under its own name in its file, whatever this one calls it.
                    more.extend([i.here, last]);
                } else if i.here != "*" && reach.names.contains(i.here) {
                    more.insert(last);
                }
            }
        }
        let before = (reach.names.len(), reach.modules.len());
        reach.names.extend(more);
        reach.modules.extend(modules);
        if (reach.names.len(), reach.modules.len()) == before {
            return reach;
        }
    }
}

/// What a name means in one file: the file's own names, those of the whole crate, and its modules.
struct Meaning<'c> {
    names: &'c Names,
    every: &'c Names,
    mods: &'c BTreeSet<&'c str>,
}

/// The lines of the list that the crate needs, and where each item stands.
type Shown<'a> = BTreeMap<String, (&'a str, u32, u32)>;

impl Rule {
    fn is_other(&self, w: &str) -> bool {
        self.p.crates.iter().any(|c| c == w)
    }

    /// What a path gives of the other crates.
    fn meant(&self, path: &[&str], m: &Meaning<'_>) -> BTreeSet<String> {
        let Some((first, rest)) = path.split_first() else {
            return BTreeSet::new();
        };
        if self.is_other(first) {
            let name = if rest.is_empty() { first } else { given(rest) };
            return BTreeSet::from([name.to_string()]);
        }
        if let Some(known) = m.names.get(*first) {
            // A type's own item is the type's; what stands behind a module or a crate has a name of its own.
            let whole = rest.is_empty() || first.starts_with(char::is_uppercase);
            return if whole {
                known.clone()
            } else {
                BTreeSet::from([given(rest).to_string()])
            };
        }
        let inside = INSIDE.contains(first) || m.mods.contains(first);
        let known = m
            .every
            .get(given(rest))
            .filter(|_| inside && !rest.is_empty());
        known.cloned().unwrap_or_default()
    }

    /// What `toks` name of the other crates, each as its own crate calls it.
    fn said(&self, toks: &[Tok], m: &Meaning<'_>) -> BTreeSet<String> {
        let colon = |k: usize| toks.get(k).is_some_and(|t| t.is_punct(":"));
        let ident = |k: usize| toks.get(k).filter(|t| t.kind == TokKind::Ident);
        let mut out = BTreeSet::new();
        for (k, t) in toks
            .iter()
            .enumerate()
            .filter(|(_, t)| t.kind == TokKind::Ident)
        {
            // In the middle of a path, or a field or a method. A path may start with `::`.
            let joined = k > 2 && colon(k - 1) && colon(k - 2);
            let in_path = joined && {
                let arrow = k > 3 && (toks[k - 4].is_punct("-") || toks[k - 4].is_punct("="));
                let word_before =
                    ident(k - 3).is_some_and(|t| !BEFORE_A_PATH.contains(&t.text.as_str()));
                word_before || toks[k - 3].is_punct(">") && !arrow
            };
            if in_path || k > 0 && toks[k - 1].is_punct(".") {
                continue;
            }
            let (mut path, mut at) = (vec![word(&t.text)], k);
            while let Some(n) = ident(at + 3).filter(|_| colon(at + 1) && colon(at + 2)) {
                path.push(word(&n.text));
                at += 3;
            }
            out.extend(self.meant(&path, m));
        }
        out
    }

    /// What each file calls by a name of its own, and all of them together: from its imports, and through what other files of the crate
    /// took in, renamed or gave an alias. An alias that users see is an item with a line of its own, and is not looked through.
    fn names<'a>(
        &self,
        files: &Files<'a>,
        mods: &BTreeSet<&str>,
        reach: &Reach<'_>,
    ) -> (BTreeMap<&'a str, Names>, Names) {
        let mut names: BTreeMap<&str, Names> = BTreeMap::new();
        for (at, f) in files {
            let known = names.entry(at).or_default();
            for (here, of) in externs(f).into_iter().chain(externs(files["lib.rs"])) {
                if self.is_other(of) {
                    known.insert(here.to_string(), BTreeSet::from([of.to_string()]));
                }
            }
        }
        loop {
            let mut every = Names::new();
            for (name, of) in names.values().flatten() {
                every
                    .entry(name.clone())
                    .or_default()
                    .extend(of.iter().cloned());
            }
            let mut more: Vec<(&str, String, BTreeSet<String>)> = Vec::new();
            for (&at, &f) in files {
                let m = Meaning {
                    names: &names[at],
                    every: &every,
                    mods,
                };
                for i in imports(f) {
                    if i.here != "*" {
                        more.push((at, i.here.to_string(), self.meant(&i.path, &m)));
                    } else if INSIDE.contains(&i.path[0]) || mods.contains(i.path[0]) {
                        let from = if i.path == ["super", "*"] {
                            above(files, at)
                        } else {
                            home(files, i.path[i.path.len().saturating_sub(2)])
                        };
                        let theirs = from.map(|k| &names[k]).into_iter().flatten();
                        more.extend(theirs.map(|(name, of)| (at, name.clone(), of.clone())));
                    }
                }
                let aliases = f.types.iter().filter(|t| t.kind == TypeKind::Alias);
                for t in aliases.filter(|t| !f.is_test_line(t.line)) {
                    if !(t.public && reach.sees(at, &t.name)) {
                        // The alias's own name is no use of it.
                        let target = statement(f, (t.line, t.col)).get(1..).unwrap_or(&[]);
                        more.push((at, t.name.clone(), self.said(target, &m)));
                    }
                }
            }
            let mut grew = false;
            for (at, name, of) in more.into_iter().filter(|(_, _, of)| !of.is_empty()) {
                let known = names.entry(at).or_default().entry(name).or_default();
                let before = known.len();
                known.extend(of);
                grew |= known.len() > before;
            }
            if !grew {
                return (names, every);
            }
        }
    }

    /// Everything that the crate shows of the others.
    fn shown<'a>(&self, files: &Files<'a>) -> Shown<'a> {
        let all_mods = files
            .values()
            .flat_map(|f| f.mods.iter().map(|m| word(&m.name)));
        let mods: BTreeSet<&str> = all_mods.collect();
        let reach = reached(files);
        let (names, every) = self.names(files, &mods, &reach);
        let mut out: Shown<'a> = BTreeMap::new();
        for (&at, &f) in files {
            let m = Meaning {
                names: &names[at],
                every: &every,
                mods: &mods,
            };
            let mut add = |place: &str, item: &str, said: BTreeSet<String>, line: (u32, u32)| {
                for name in said {
                    let key = format!("{place} {item} {name}");
                    out.entry(key).or_insert((at, line.0, line.1));
                }
            };
            if reach.modules.contains(top(at)) {
                for i in imports(f).iter().filter(|i| i.public && i.here != "*") {
                    add("reexport", i.here, self.meant(&i.path, &m), i.at);
                }
            }
            for p in pieces(files, at, &reach) {
                add(p.place, &p.item, self.said(p.toks, &m), p.at);
            }
        }
        out
    }

    /// The glob imports in `f` that bring in names of the other crates.
    fn globs(&self, f: &ParsedFile) -> Vec<(String, (u32, u32))> {
        let all = imports(f);
        // The names here that stand for one of the crates or for a module of it, step by step.
        let mut from: BTreeSet<&str> = BTreeSet::new();
        loop {
            let known = from.len();
            for i in all.iter().filter(|i| i.here != "*") {
                if self.is_other(i.path[0]) || from.contains(i.path[0]) {
                    from.insert(i.here);
                }
            }
            if from.len() == known {
                break;
            }
        }
        let brings = |i: &&Import<'_>| {
            i.here == "*" && (self.is_other(i.path[0]) || from.contains(i.path[0]))
        };
        all.iter()
            .filter(brings)
            .map(|i| (i.path.join("::"), i.at))
            .collect()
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
        let mut dirs: BTreeSet<&str> = BTreeSet::new();
        let mut files: BTreeMap<&str, &ParsedFile> = BTreeMap::new();
        for f in ctx.files().filter(|f| !f.is_test_file) {
            let Some(c) = ctx.crate_of(f) else { continue };
            let src = if c.dir.is_empty() {
                "src/".to_string()
            } else {
                format!("{}/src/", c.dir)
            };
            if let Some(at) = f.path.strip_prefix(&src) {
                dirs.insert(&c.dir);
                files.insert(at, f);
            }
        }
        if dirs.len() != 1 || !files.contains_key("lib.rs") {
            out.push(Diagnostic::workspace(format!(
                "`include` has to name the files below `src/` of one library, its `lib.rs` too, and names those of {}: nothing is compared",
                dirs.len()
            )));
            return;
        }
        for f in files.values() {
            for (path, at) in self.globs(f) {
                let said = format!("`{path}` takes in names that nobody can tell from this file");
                out.push(
                    Diagnostic::at(&f.path, at.0, at.1, said).help("import each name that is used"),
                );
            }
        }
        let named = files
            .values()
            .any(|f| self.p.crates.iter().any(|c| !f.positions(c).is_empty()));
        if !named {
            out.push(Diagnostic::workspace(format!(
                "no file here names {}: nothing is compared",
                self.p.crates.join(" or ")
            )));
        }
        let shown = self.shown(&files);
        for (line, (file, at, col)) in &shown {
            if self.p.shown.contains_key(line) {
                continue;
            }
            let words: Vec<&str> = line.split(' ').collect();
            let how = match words[0] {
                "reexport" => "in a `pub use`".to_string(),
                "associated" => "as a type of a trait impl".to_string(),
                "impl" => "in the head of an `impl`".to_string(),
                place => format!("in its {place}"),
            };
            out.push(
                Diagnostic::at(
                    &files[file].path,
                    *at,
                    *col,
                    format!(
                        "`{}` shows `{}` {how}, and the list has no line `{line}`",
                        words[1], words[2]
                    ),
                )
                .help(self.p.help.as_deref().unwrap_or(HELP)),
            );
        }
        for line in self.p.shown.keys().filter(|l| !shown.contains_key(*l)) {
            out.push(
                Diagnostic::workspace(format!("the line `{line}` shows nothing any more"))
                    .help("take it out of the list"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const LIB: &str = "mod a;\nmod b;\npub use a::{Shut, f};\n";
    const USE: &str = "use inner::session::{Held, names::{StepName as Step}};\n";

    /// The findings over crate `facade`, as `file:line message`, with these lines in the list.
    fn found(shown: &str, files: &[(&str, &str)]) -> Vec<String> {
        let mut all = vec![(
            "facade/Cargo.toml".to_string(),
            "[package]\nname = \"facade\"\n",
        )];
        all.extend(files.iter().map(|(p, t)| (format!("facade/src/{p}"), *t)));
        let all: Vec<(&str, &str)> = all.iter().map(|(p, t)| (p.as_str(), *t)).collect();
        let instance =
            format!("include = [\"facade/src/**\"]\ncrates = [\"inner\"]\n[shown]\n{shown}");
        check_snippet("shown_names", &instance, &all)
            .unwrap()
            .iter()
            .map(|d| {
                d.file.as_ref().map_or_else(
                    || d.message.clone(),
                    |f| {
                        format!(
                            "{}:{} {}",
                            f.trim_start_matches("facade/src/"),
                            d.line,
                            d.message
                        )
                    },
                )
            })
            .collect()
    }

    /// `text` in `a.rs`, behind the two imports, under the root `LIB`.
    fn of(shown: &str, text: &str) -> Vec<String> {
        found(
            shown,
            &[
                ("lib.rs", LIB),
                ("b.rs", ""),
                ("a.rs", &format!("{USE}verus! {{\n{text}\n}}\n")),
            ],
        )
    }

    /// Each way to show a name is one finding that says the line which the list lacks, and none once the list has it.
    #[test]
    fn each_way_to_show_a_name_is_found() {
        for (text, line) in [
            ("pub fn f(s: &Held) {}", "signature f Held"),
            ("pub fn f<T: Fn(&Held)>(t: T) {}", "signature f Held"),
            (
                "pub fn f() -> Option<Step> { None }",
                "signature f StepName",
            ),
            ("pub fn f(s: &inner::session::Held) {}", "signature f Held"),
            (
                "type Mine = Held;\npub fn f(s: Mine) {}",
                "signature f Held",
            ),
            (
                "pub fn f(x: u8)\n    requires g::<Held>(x),\n{}",
                "contract f Held",
            ),
            (
                "pub proof fn f(x: int)\n    ensures match x { 0 => true, _ => false }, g::<Step>(x),\n{ }",
                "contract f StepName",
            ),
            (
                "pub uninterp spec fn f(x: int) -> Held;",
                "signature f Held",
            ),
            (
                "pub open spec fn f(x: int) -> bool { exists|s: Held| s.has(x) }",
                "body f Held",
            ),
            (
                "pub struct Shut { a: u8, pub b: Held }",
                "signature Shut Held",
            ),
            ("pub struct Shut(pub Held);", "signature Shut Held"),
            (
                "pub struct Shut(pub Vec<Option<inner::session::Held>>);",
                "signature Shut Held",
            ),
            (
                "pub struct Shut(u8);\nimpl<T: Fn(u8) -> u8> Shut {\n    pub fn g(&self) -> Held { todo() }\n}",
                "signature Shut::g Held",
            ),
            ("pub enum Shut { A(Held), B }", "body Shut Held"),
            ("pub trait Shut { fn g(&self) -> Held; }", "body Shut Held"),
            ("pub trait Shut: Held { }", "signature Shut Held"),
            ("pub type Shut = Held;", "signature Shut Held"),
            ("pub const f: Held = todo();", "signature f Held"),
            (
                "pub struct Shut(u8);\nimpl Runs for Shut {\n    fn g() {}\n    type Of = Held;\n}",
                "associated Shut::Of Held",
            ),
        ] {
            one(text, line);
        }
    }

    /// `text` shows one name, which the list lacks, and nothing is left once it has the line.
    fn one(text: &str, line: &str) {
        let got = of("", text);
        assert_eq!(got.len(), 1, "{text}: {got:#?}");
        assert!(
            got[0].ends_with(&format!("has no line `{line}`")),
            "{text}: {got:#?}"
        );
        assert_eq!(
            of(&format!("\"{line}\" = \"planted\""), text),
            Vec::<String>::new(),
            "{text}"
        );
    }

    /// The same of whole paths, aliases, generics and `where`, the head and the functions of an impl, and a type that a function gives.
    #[test]
    fn each_roundabout_way_to_show_a_name_is_found() {
        for (text, line) in [
            ("pub fn f(s: ::inner::session::Held) {}", "signature f Held"),
            (
                "pub fn f() -> ::inner::session::Held { todo() }",
                "signature f Held",
            ),
            (
                "pub fn f(s: &dyn ::inner::session::Held) {}",
                "signature f Held",
            ),
            (
                "pub type Mine = Held;\npub fn f(s: Mine) {}",
                "signature Mine Held",
            ),
            (
                "pub struct Shut<T: Fn(Held)> { t: T }",
                "signature Shut Held",
            ),
            (
                "pub struct Shut<T>(T) where T: Fn(Held);",
                "signature Shut Held",
            ),
            (
                "pub struct Shut(u8);\nimpl From<Held> for Shut {\n    fn from(s: u8) -> Shut { todo() }\n}",
                "impl Shut Held",
            ),
            (
                "pub struct Shut<T>(T);\nimpl<T: Fn(Held)> Shut<T> {}",
                "impl Shut Held",
            ),
            (
                "pub struct Shut(u8);\nimpl View for Shut {\n    type V = int;\n    open spec fn view(&self) -> int { g::<Held>(self) }\n}",
                "body Shut::view Held",
            ),
            (
                "pub struct Shut(u8);\nimpl Runs for Shut {\n    fn run(&self)\n        ensures g::<Held>(self),\n    {}\n}",
                "contract Shut::run Held",
            ),
            (
                "pub struct Other(u8);\nimpl Other {\n    pub fn g(&self) -> Held { todo() }\n}\npub fn f() -> Other { todo() }",
                "signature Other::g Held",
            ),
        ] {
            one(text, line);
        }
    }

    /// Control: what nobody outside sees is no finding.
    #[test]
    fn what_stays_inside_is_no_finding() {
        for text in [
            "pub fn g(s: &Held) {}", // the root does not hand it on
            "pub(crate) fn f(s: &Held) {}",
            "fn f(s: &Held) {}",
            "pub fn f(x: u8) { Held::new(x) }",
            "pub closed spec fn f(x: int) -> bool { exists|s: Held| s.has(x) }",
            "pub open(crate) spec fn f(x: int) -> bool { exists|s: Held| s.has(x) }",
            "pub struct Shut { b: Held, pub(crate) c: Step, pub d: u8 }",
            "pub struct Shut(Held);",
            "// Held\npub fn f() {}",
            "struct Closed;\nimpl Closed {\n    pub fn g(&self) -> Held { todo() }\n}",
            "pub fn f() -> &'static str { \"Held\" }",
            "pub fn f(x: u8) -> u8 { x.Held }",
            // Behind a path of another crate's: a name of its own.
            "pub fn f(x: std::Held) {}",
            "#[cfg(test)]\nmod t {\n    pub fn f(s: &Held) {}\n}",
        ] {
            assert_eq!(of("", text), Vec::<String>::new(), "{text}");
        }
    }

    /// A name is the same behind another file of the crate, a renaming import, `super::*` and a `pub mod`.
    #[test]
    fn a_name_is_followed_from_file_to_file() {
        let b = "use inner::session::Held as Kept;\npub(crate) type Own = Kept;\n";
        let got = found(
            "",
            &[
                ("lib.rs", LIB),
                ("b.rs", b),
                ("a.rs", "use crate::b::Own as Mine;\npub fn f(s: Mine) {}\n"),
            ],
        );
        assert_eq!(
            got,
            [
                "a.rs:2 `f` shows `Held` in its signature, and the list has no line `signature f Held`"
            ]
        );
        let got = found(
            "",
            &[
                ("lib.rs", "pub mod open;\n"),
                ("open.rs", "mod deep;\nuse inner::Held;\n"),
                ("open/deep.rs", "use super::*;\npub fn g(s: Held) {}\n"),
            ],
        );
        assert_eq!(
            got,
            [
                "open/deep.rs:2 `g` shows `Held` in its signature, and the list has no line `signature g Held`"
            ]
        );
        // A glob of the root hands on all of a module.
        let got = found(
            "",
            &[
                ("lib.rs", "mod a;\npub use a::*;\n"),
                ("a.rs", "use inner::Held;\npub fn g(s: Held) {}\n"),
            ],
        );
        assert_eq!(
            got,
            [
                "a.rs:2 `g` shows `Held` in its signature, and the list has no line `signature g Held`"
            ]
        );
    }

    /// A trait's method has the trait's signature: the type that the impl gives is one line, not one for each method.
    #[test]
    fn a_trait_impl_shows_a_type_once() {
        let text = "pub struct Shut(u8);\nimpl Runs for Shut {\n    type Of = Held;\n    fn a(&self, s: Held) {}\n    fn b(&self) -> Held { todo() }\n}";
        one(text, "associated Shut::Of Held");
    }

    /// A module or a whole crate that a file imports is no name shown: what stands behind it is.
    #[test]
    fn a_name_behind_an_imported_module_is_found() {
        for uses in [
            "use inner::session;\n",
            "use inner as session;\n",
            "use inner::session::{self, Step};\n",
            "use inner::deep as session;\n",
        ] {
            let a = format!("{uses}pub fn f(s: session::Held) {{}}\n");
            let got = found("", &[("lib.rs", LIB), ("b.rs", ""), ("a.rs", &a)]);
            assert_eq!(
                got,
                [
                    "a.rs:2 `f` shows `Held` in its signature, and the list has no line `signature f Held`"
                ],
                "{uses}"
            );
        }
    }

    /// An alias of two names shows both, and one that users do not see is looked through whatever its `pub` says.
    #[test]
    fn an_alias_is_looked_through() {
        let got = of(
            "\"signature f Held\" = \"planted\"",
            "type Both = (Held, Step);\npub fn f(s: Both) {}",
        );
        assert_eq!(got.len(), 1, "{got:#?}");
        assert!(
            got[0].ends_with("has no line `signature f StepName`"),
            "{got:#?}"
        );
        let b = "use inner::Held;\npub(crate) type Own = Held;\n";
        let got = found(
            "",
            &[
                ("lib.rs", LIB),
                ("b.rs", b),
                ("a.rs", "use crate::b;\npub fn f(s: b::Own) {}\n"),
            ],
        );
        assert_eq!(
            got,
            [
                "a.rs:2 `f` shows `Held` in its signature, and the list has no line `signature f Held`"
            ]
        );
    }

    /// Each way to hand on a name of the other crate, or an item that shows one, from the root.
    #[test]
    fn each_way_through_the_root_is_found() {
        for (lib, a, line) in [
            (
                "mod a;\npub use a::Held;\n",
                "pub use inner::Held;\n",
                "reexport Held Held",
            ),
            (
                "pub mod a;\n",
                "pub use inner::Held;\n",
                "reexport Held Held",
            ),
            (
                "mod a;\npub use a::*;\n",
                "pub use inner::Held;\n",
                "reexport Held Held",
            ),
            (
                "mod a;\nuse inner::session;\npub use session::Held;\n",
                "",
                "reexport Held Held",
            ),
            (
                "mod a;\npub use a::Shut as Open;\n",
                "use inner::Held;\npub struct Shut(pub Held);\n",
                "signature Shut Held",
            ),
            (
                "mod a;\npub use a::Shut as Open;\n",
                "use inner::Held;\npub struct Shut(u8);\nimpl Shut {\n    pub fn g(&self) -> Held { todo() }\n}\n",
                "signature Shut::g Held",
            ),
        ] {
            let got = found("", &[("lib.rs", lib), ("a.rs", a)]);
            assert_eq!(got.len(), 1, "{lib}{a}: {got:#?}");
            assert!(
                got[0].ends_with(&format!("has no line `{line}`")),
                "{lib}{a}: {got:#?}"
            );
        }
        let got = found(
            "",
            &[("lib.rs", "use inner::session;\npub use session::*;\n")],
        );
        assert_eq!(
            got,
            ["lib.rs:2 `session::*` takes in names that nobody can tell from this file"]
        );
    }

    /// A public module that hands on an item of a private one, two renames in a row, and a crate under a name of the root's.
    #[test]
    fn an_item_of_a_private_module_is_found_where_it_is_handed_on() {
        let deep = "use inner::Held;\npub struct Shut(u8);\nimpl Shut {\n    pub fn g(&self) -> Held { todo() }\n}\n";
        for (lib, name, text) in [
            (
                "mod deep;\npub mod api;\n",
                "api.rs",
                "pub use crate::deep::Shut;\n",
            ),
            (
                "mod deep;\npub mod api;\n",
                "api.rs",
                "pub use crate::deep::*;\n",
            ),
            (
                "mod deep;\nmod a;\npub use a::Open;\n",
                "a.rs",
                "pub use crate::deep::Shut as Open;\n",
            ),
        ] {
            let got = found("", &[("lib.rs", lib), (name, text), ("deep.rs", deep)]);
            assert_eq!(
                got,
                [
                    "deep.rs:4 `Shut::g` shows `Held` in its signature, and the list has no line `signature Shut::g Held`"
                ],
                "{lib}{text}"
            );
            let shut = found(
                "",
                &[
                    ("lib.rs", "mod deep;\nmod api;\n"),
                    (name, text),
                    ("deep.rs", deep),
                ],
            );
            assert_eq!(
                shut,
                Vec::<String>::new(),
                "{text}: nobody outside reaches it"
            );
        }
        let got = found(
            "",
            &[
                (
                    "lib.rs",
                    "extern crate inner as i;\nmod a;\npub use a::f;\n",
                ),
                ("a.rs", "pub fn f(s: i::Held) {}\n"),
            ],
        );
        assert_eq!(
            got,
            [
                "a.rs:1 `f` shows `Held` in its signature, and the list has no line `signature f Held`"
            ]
        );
    }

    #[test]
    fn a_re_export_is_found_by_its_name_here() {
        let got = found(
            "\"reexport Kept Held\" = \"planted\"",
            &[("lib.rs", "pub use inner::session::{Held as Kept, Step};\n")],
        );
        assert_eq!(
            got,
            [
                "lib.rs:1 `Step` shows `Step` in a `pub use`, and the list has no line `reexport Step Step`"
            ]
        );
    }

    /// Planted: a line that shows nothing any more, a glob import, a crate that names none of the others, and an `include` without a root.
    #[test]
    fn a_list_or_a_scope_that_fits_nothing_is_found() {
        assert_eq!(
            of("\"signature f Gone\" = \"planted\"", "fn f() {}"),
            ["the line `signature f Gone` shows nothing any more"]
        );
        let got = found("", &[("lib.rs", "use inner::session::*;\n")]);
        assert_eq!(
            got,
            ["lib.rs:1 `inner::session::*` takes in names that nobody can tell from this file"]
        );
        assert_eq!(
            found("", &[("lib.rs", "pub fn f() {}\n")]),
            ["no file here names inner: nothing is compared"]
        );
        let got = found("", &[("a.rs", "use inner::Held;\n")]);
        assert_eq!(got.len(), 1);
        assert!(
            got[0].starts_with("`include` has to name the files below `src/` of one library"),
            "{got:#?}"
        );
    }

    #[test]
    fn a_line_of_the_list_has_three_words_and_a_reason() {
        for (instance, said) in [
            ("crates = []", "`crates` is empty"),
            (
                "crates = [\"inner\"]\n[shown]\n\"signature f\" = \"x\"",
                "is not `<where> <item> <name>`",
            ),
            (
                "crates = [\"inner\"]\n[shown]\n\"somewhere f Held\" = \"x\"",
                "is not `<where> <item> <name>`",
            ),
            (
                "crates = [\"inner\"]\n[shown]\n\"signature f Held\" = \" \"",
                "has no reason",
            ),
        ] {
            let e = check_snippet("shown_names", instance, &[]).unwrap_err();
            assert!(format!("{e:#}").contains(said), "{e:#}");
        }
    }
}
