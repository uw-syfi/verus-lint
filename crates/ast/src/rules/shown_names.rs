//! `shown_names`: what a crate shows of chosen other crates is a list, each line with its reason.
//!
//! For a crate that others build on, over one that is no interface of its own: a name of that crate in a public item is a promise
//! to every user all the same. The rule reads the public items of the one crate that `include` names, and finds each name of
//! `crates` in
//!
//! * `signature`: parameters, return type and generics of a `pub fn`; the generics and the `pub` fields of a `pub struct`; the
//!   generics of a `pub enum` or `pub trait`; a `pub type`, `pub const` or `pub static`;
//! * `contract`: the clauses of a `pub fn` (`requires`, `ensures`, `returns`, ..);
//! * `body`: the body of a `pub open spec fn`, the variants of a `pub enum`, and what a `pub trait` declares;
//! * `associated`: a type that a trait impl gives (`type Item = ..`);
//! * `reexport`: a `pub use` in the crate root.
//!
//! An item counts as public when the crate root hands on its name, or its impl's type, by `pub use`, or when it is in a file below a
//! `pub mod` of the root. A `pub mod` further down is not asked for, so an item of a private module below a public one counts too.
//!
//! `shown` is the list: `"<where> <item> <name>" = "<reason>"`, with a method as `Type::method` and the name as its own crate has it,
//! whatever an import calls it here. What is shown and not listed is a finding at the item, and a line that shows nothing any more is
//! one too. A blank reason is an error.
//!
//! A name is followed through imports, renames and private aliases inside the crate. Not seen: a name that a macro writes, and one
//! that comes only through a type of a third crate or a trait that is declared elsewhere. A glob import from one of `crates` is a
//! finding, since nobody can tell from one file what it brings. Test code is not judged.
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
use crate::parse::{FnInfo, ItemKind, ParsedFile, Tok, TokKind, TypeKind, TypeTree};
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
const PLACES: [&str; 5] = ["signature", "contract", "body", "associated", "reexport"];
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

/// A name in this file, and what the other crate calls it.
type Names = BTreeMap<String, String>;

/// A name without the mark of a raw one: `r#e` is `e`.
fn word(name: &str) -> &str {
    name.trim_start_matches("r#")
}

/// Each path that `f` imports, with the name it has here; whether it is `pub`. A path that ends in `self` names its module.
fn imports(f: &ParsedFile) -> impl Iterator<Item = (Vec<&str>, &str, bool)> {
    f.use_paths.iter().map(|u| {
        let mut path: Vec<&str> = u.path.split("::").map(word).collect();
        if path.len() > 1 && path.last() == Some(&"self") {
            path.pop();
        }
        let last = path.last().copied().unwrap_or("");
        // `use a::B as C` stands in both lists.
        let here = f.use_renames.iter().find(|r| {
            (r.line, word(&r.name)) == (u.line, last)
                && r.path
                    .iter()
                    .map(|s| word(s))
                    .eq(path[..path.len() - 1].iter().copied())
        });
        (path, here.map_or(last, |r| word(&r.rename)), u.public)
    })
}

/// The files of one crate, by their paths below its `src/`, and what each one's names mean.
struct Crate<'a> {
    files: BTreeMap<&'a str, &'a ParsedFile>,
    names: BTreeMap<&'a str, Names>,
}

/// The first folder or file below `src/`: the module of the root that holds the file.
fn top(at: &str) -> &str {
    at.split('/').next().unwrap_or(at).trim_end_matches(".rs")
}

/// The file of the module above the one in `at`.
fn above<'a>(files: &BTreeMap<&'a str, &'a ParsedFile>, at: &str) -> Option<&'a str> {
    let at = at.strip_suffix("/mod.rs").unwrap_or(at);
    let up = at.rsplit_once('/').map(|(dir, _)| dir);
    let near = up.map_or_else(
        || vec!["lib.rs".to_string()],
        |dir| vec![format!("{dir}.rs"), format!("{dir}/mod.rs")],
    );
    near.iter()
        .find_map(|n| files.get_key_value(n.as_str()).map(|(k, _)| *k))
}

impl Rule {
    /// Whether `path` starts at one of `crates`.
    fn other(&self, path: &[&str]) -> bool {
        path.first()
            .is_some_and(|s| self.p.crates.iter().any(|c| c == s))
    }

    /// What each file calls by a name of its own: from its imports, and through what other files of the crate took in, renamed or gave
    /// a private alias.
    fn names<'a>(&self, files: BTreeMap<&'a str, &'a ParsedFile>) -> Crate<'a> {
        let mut names: BTreeMap<&str, Names> = BTreeMap::new();
        let mods: BTreeSet<&str> = files
            .values()
            .flat_map(|f| f.mods.iter().map(|m| word(&m.name)))
            .collect();
        for (at, f) in &files {
            let own = names.entry(*at).or_default();
            for (path, here, _) in
                imports(f).filter(|(p, h, _)| p.len() > 1 && self.other(p) && *h != "*")
            {
                own.insert(here.to_string(), path[path.len() - 1].to_string());
            }
        }
        // Each round follows one more step from file to file; it ends when none adds a name.
        loop {
            let every: Names = names
                .values()
                .flatten()
                .map(|(a, b)| (a.clone(), b.clone()))
                .collect();
            let mut more: Vec<(&str, String, String)> = Vec::new();
            for (at, f) in &files {
                for (path, here, _) in imports(f) {
                    let inside =
                        ["crate", "super", "self"].contains(&path[0]) || mods.contains(path[0]);
                    if !inside || self.other(&path) {
                        continue;
                    }
                    if here == "*" {
                        let from = if path == ["super", "*"] {
                            above(&files, at)
                        } else {
                            let module = path[path.len().saturating_sub(2)];
                            files.keys().copied().find(|k| {
                                k.trim_end_matches("/mod.rs")
                                    .trim_end_matches(".rs")
                                    .rsplit('/')
                                    .next()
                                    == Some(module)
                            })
                        };
                        for (a, b) in from.and_then(|k| names.get(k)).into_iter().flatten() {
                            more.push((at, a.clone(), b.clone()));
                        }
                    } else if let Some(b) = path.last().and_then(|n| every.get(*n)) {
                        more.push((at, here.to_string(), b.clone()));
                    }
                }
                for t in f
                    .types
                    .iter()
                    .filter(|t| t.kind == TypeKind::Alias && !t.public)
                {
                    if let Some(b) = self
                        .said(statement(f, (t.line, t.col)), &names[at])
                        .pop_first()
                    {
                        more.push((at, t.name.clone(), b));
                    }
                }
            }
            let mut grew = false;
            for (at, a, b) in more {
                let own = names.entry(at).or_default();
                if let std::collections::btree_map::Entry::Vacant(e) = own.entry(a) {
                    e.insert(b);
                    grew = true;
                }
            }
            if !grew {
                return Crate { files, names };
            }
        }
    }

    /// What `toks` name of the other crates, each as its own crate calls it: by a name of the file, or by a whole path.
    fn said(&self, toks: &[Tok], names: &Names) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let next = |k: usize| -> Option<&str> {
            let joined = toks.get(k + 1)?.is_punct(":") && toks.get(k + 2)?.is_punct(":");
            let t = toks
                .get(k + 3)
                .filter(|t| joined && t.kind == TokKind::Ident)?;
            Some(word(&t.text))
        };
        for (k, t) in toks
            .iter()
            .enumerate()
            .filter(|(_, t)| t.kind == TokKind::Ident)
        {
            let after_dot = k > 0 && toks[k - 1].is_punct(".");
            let in_path = k > 1 && toks[k - 1].is_punct(":") && toks[k - 2].is_punct(":");
            let w = word(&t.text);
            if !in_path && self.p.crates.iter().any(|c| c == w) {
                let (mut at, mut last) = (k, None);
                while let Some(n) = next(at) {
                    (at, last) = (at + 3, Some(n));
                }
                out.extend(last.map(str::to_string));
            } else if !after_dot && let Some(name) = names.get(w) {
                out.insert(name.clone());
            }
        }
        out
    }

    /// The names in a written type.
    fn in_type(&self, t: &TypeTree, names: &Names) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let path: Vec<&str> = t
            .text
            .split('<')
            .next()
            .unwrap_or("")
            .split("::")
            .map(word)
            .collect();
        if path.len() > 1 && self.other(&path) {
            out.insert(path[path.len() - 1].to_string());
        } else if let Some(name) = t.ident.as_deref().and_then(|i| names.get(word(i))) {
            out.insert(name.clone());
        }
        for c in &t.children {
            out.extend(self.in_type(c, names));
        }
        out
    }
}

/// The tokens from the name of an item to the end of its statement: a `;`, or the brace that closes its body.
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

/// `toks` before the first one that `end` takes and that stands in no group, and the rest.
fn cut(toks: &[Tok], end: impl Fn(&Tok) -> bool) -> (&[Tok], &[Tok]) {
    let mut depth = 0_i32;
    for (k, t) in toks.iter().enumerate() {
        if depth == 0 && end(t) {
            return toks.split_at(k);
        }
        depth += i32::from(t.kind == TokKind::Open) - i32::from(t.kind == TokKind::Close);
    }
    (toks, &[])
}

/// The signature, the contract and the body of a function.
fn parts<'a>(f: &'a ParsedFile, func: &FnInfo) -> [&'a [Tok]; 3] {
    let start = (func.line, func.col);
    let (head, body) = func.body_span.map_or_else(
        || {
            (
                cut(&f.tokens[f.token_index(start)..], |t| t.is_punct(";")).0,
                &[][..],
            )
        },
        |(open, close)| (f.tokens_between(start, open), f.tokens_between(open, close)),
    );
    let (signature, contract) = cut(head, |t| CLAUSES.iter().any(|c| t.is_ident(c)));
    [signature, contract, body]
}

/// One thing shown: the line of the list, and where the item stands.
type Shown<'a> = BTreeMap<String, (&'a ParsedFile, u32, u32)>;

impl Rule {
    /// Everything that the crate shows of the others.
    fn shown<'a>(&self, c: &Crate<'a>) -> Shown<'a> {
        let mut out: Shown<'a> = BTreeMap::new();
        let Some(root) = c.files.get("lib.rs") else {
            return out;
        };
        let mut modules: BTreeSet<&str> = BTreeSet::from(["lib"]);
        modules.extend(
            root.surface
                .iter()
                .filter(|i| i.public && i.keyword == "mod")
                .map(|i| word(&i.name)),
        );
        let mut handed: BTreeSet<&str> = BTreeSet::new();
        for (path, here, _) in imports(root).filter(|(_, _, public)| *public) {
            if self.other(&path) {
                let u = root
                    .use_paths
                    .iter()
                    .find(|u| u.public && u.path.ends_with(path[path.len() - 1]));
                let (line, col) = u.map_or((1, 1), |u| (u.line, u.col));
                out.insert(
                    format!("reexport {here} {}", path[path.len() - 1]),
                    (root, line, col),
                );
            }
            if here == "*" {
                let own = path
                    .iter()
                    .find(|s| !["crate", "self", "super"].contains(s));
                modules.extend(own);
            }
            handed.insert(here);
        }
        for (at, f) in &c.files {
            let (names, all) = (&c.names[at], modules.contains(top(at)));
            let seen = |name: &str| all || handed.contains(word(name));
            let mut add = |place: &str, item: &str, said: BTreeSet<String>, line: u32, col: u32| {
                for name in said {
                    out.entry(format!("{place} {item} {name}"))
                        .or_insert((f, line, col));
                }
            };
            for func in &f.fns {
                let of = func.impl_self.as_deref();
                if !func.declared_pub
                    || func.in_trait
                    || f.is_test_line(func.line)
                    || !seen(of.unwrap_or(&func.name))
                {
                    continue;
                }
                let item = of.map_or_else(|| func.name.clone(), |o| format!("{o}::{}", func.name));
                let [signature, contract, body] = parts(f, func);
                add(
                    "signature",
                    &item,
                    self.said(signature, names),
                    func.line,
                    func.col,
                );
                add(
                    "contract",
                    &item,
                    self.said(contract, names),
                    func.line,
                    func.col,
                );
                if func.open {
                    add("body", &item, self.said(body, names), func.line, func.col);
                }
            }
            for t in f
                .types
                .iter()
                .filter(|t| t.public && !f.is_test_line(t.line) && seen(&t.name))
            {
                let whole = statement(f, (t.line, t.col));
                let (head, rest) = match t.kind {
                    TypeKind::Alias => (whole, &[][..]),
                    TypeKind::Struct | TypeKind::Enum => {
                        cut(whole, |x| x.text == "{" || x.text == "(")
                    }
                };
                add("signature", &t.name, self.said(head, names), t.line, t.col);
                for field in t.fields.iter().filter(|x| x.public) {
                    add(
                        "signature",
                        &t.name,
                        self.in_type(&field.tree, names),
                        t.line,
                        t.col,
                    );
                }
                if t.kind == TypeKind::Enum {
                    add("body", &t.name, self.said(rest, names), t.line, t.col);
                }
            }
            for i in f
                .items
                .iter()
                .filter(|i| i.public && !f.is_test_line(i.line) && seen(&i.name))
            {
                let whole = statement(f, (i.line, i.col));
                match i.kind {
                    ItemKind::Const | ItemKind::Static => {
                        add("signature", &i.name, self.said(whole, names), i.line, i.col);
                    }
                    ItemKind::Trait => {
                        let (head, body) = cut(whole, |x| x.text == "{");
                        add("signature", &i.name, self.said(head, names), i.line, i.col);
                        add("body", &i.name, self.said(body, names), i.line, i.col);
                    }
                    _ => {}
                }
            }
            for im in f.trait_impls.iter().filter(|i| !f.is_test_line(i.line)) {
                let Some(of) = im.self_type.as_deref().filter(|n| seen(n)) else {
                    continue;
                };
                let body = cut(statement(f, (im.line, im.col)), |x| x.text == "{").1;
                let mut rest = body.get(1..).unwrap_or(&[]);
                while !rest.is_empty() {
                    let (before, from) = cut(rest, |x| x.is_ident("type"));
                    // The brace that closes the impl ends the group count: nothing stands behind it.
                    let (given, after) = cut(from, |x| x.is_punct(";"));
                    if let Some(name) = given.get(1).filter(|_| before.len() < rest.len()) {
                        add(
                            "associated",
                            &format!("{of}::{}", name.text),
                            self.said(&given[1..], names),
                            name.line,
                            name.col,
                        );
                    }
                    rest = after;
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
            for u in f.use_paths.iter().filter(|u| u.path.ends_with("::*")) {
                let path: Vec<&str> = u.path.split("::").map(word).collect();
                if self.other(&path) && !f.is_test_line(u.line) {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            u.line,
                            u.col,
                            format!(
                                "`{}` takes in names that nobody can tell from this file",
                                u.path
                            ),
                        )
                        .help("import each name that is used"),
                    );
                }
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
        let shown = self.shown(&self.names(files));
        for (line, (f, at, col)) in &shown {
            if self.p.shown.contains_key(line) {
                continue;
            }
            let words: Vec<&str> = line.split(' ').collect();
            let how = match words[0] {
                "reexport" => "in a `pub use`".to_string(),
                "associated" => "as a type of a trait impl".to_string(),
                place => format!("in its {place}"),
            };
            out.push(
                Diagnostic::at(
                    &f.path,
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
