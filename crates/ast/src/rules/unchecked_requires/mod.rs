//! `unchecked_requires`: code Verus does not check calls no function that has a `requires`.
//!
//! Verus checks a `requires` only at the calls it verifies. A call from plain Rust, or from the body of an
//! `external_body` function, is checked by nobody: `rustc` erases the clause, and the callee's proof then rests on
//! something no one shows. This rule finds each such place.
//!
//! **The functions with a `requires`.** An exec function inside `verus!`, in a crate Verus compiles
//! (`[package.metadata.verus] verify = true`), outside test code, whose `requires` says something: a conjunct `true`
//! says nothing, and neither does a type's own `#[verifier::type_invariant]` function applied to `self` or a
//! parameter (every value of the type has it). An impl's method has the `requires` of the trait that declares it.
//!
//! **The callers.** The body of a function (and the value of a `const` or `static`) outside `verus!`; one marked
//! `verifier::external_body` or `verifier::external` (or inside an item marked so), or compiled only without Verus
//! (`cfg(not(verus_keep_ghost))`); and every exec function of a crate Verus does not compile. Test code is judged only
//! with `tests = true`.
//!
//! **What a call means.** The rule reads syntax and has no compiler. It resolves a path through imports, renames,
//! globs, re-exports, aliases and crates, and finds a receiver's type from what is written: parameters, `self`, fields,
//! annotated `let`s, the declared return types of the workspace's functions, and a table of standard methods. Three ends:
//!
//! * the call reaches a function with a `requires`: a finding, with the clause;
//! * it reaches something else: nothing;
//! * it is not settled, and a function with a `requires` that this code can name has its name, its number of arguments
//!   and its form: a finding that says so and lists those functions. A last finding counts these. Writing the
//!   receiver's type (`let x: T = ..`) settles one.
//!
//! A message starts with `<file>::[<Type>::]<fn> calls <function>: `, so a gate can compare two revisions by it.
//!
//! A function that is named without being called (passed on as a value) counts at the place that names it.
//!
//! **Not seen.** A call whose callee's name is not in the source (`paste!`, `include!`); a `requires` a crate outside
//! the workspace, or an `assume_specification`, puts on a function; whether the caller in fact meets the clause: a
//! correct plain caller is a finding too, since nobody checks it. Fix: check the condition inside `verus!` and return
//! a refusal by name, so that the function plain Rust calls has no `requires`.
//!
//! `classes` names the config file with the workspace's `crate_classes` instance. The rule then prints one line, at
//! level `note`, with the number of these calls by the class of the caller's crate. With `callers`, a list of classes,
//! only a call from a crate of one of them has the instance's level; any other stays a `note`, still listed and
//! counted. A crate in no class, or in several, is judged as if listed.
//!
//! `pending` turns the rule on crate by crate: calls from a crate it names (by directory) stay at `note` too. An entry
//! that keeps no call back, or names no crate, is a finding: a crate leaves the list with its last call, and any new
//! call from it is then refused.
//!
//! ```toml
//! [ast.rules.unchecked-requires]
//! kind = "unchecked_requires"
//! level = "warn"
//! classes = "lints/crate-classes.toml"
//! callers = ["verified", "proposer", "shell"]
//! pending = ["app/legacy"]
//! ```

pub(crate) mod calls;
mod expand;
pub(crate) mod names;
mod types;
mod walk;

use crate::config::Level;
use crate::diag::Diagnostic;
use crate::parse::{FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::rules::crate_classes::Classes;
use crate::rules::no_feature_cfg_in_verus::{match_delim, verus_bodies};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use names::{Def, ModId, Names};
use rayon::prelude::*;
use serde::Deserialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use types::{Env, Ty};
use walk::{Place, Walk};

/// Rule id.
pub const ID: &str = "unchecked_requires";
/// One-line summary.
pub const SUMMARY: &str = "code Verus does not check (plain Rust, external_body) calls no verified function that has a requires";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    classes: Option<String>,
    callers: Option<Vec<String>>,
    #[serde(default)]
    pending: Vec<String>,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, `callers` without `classes`, or a name in it that is no class.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if let Some(callers) = &p.callers {
        if p.classes.is_none() {
            bail!(
                "rule `{ID}`: `callers` lists classes, so it needs `classes`, the file that gives them"
            );
        }
        if let Some(c) = callers.iter().find(|c| !Classes::ALL.contains(&c.as_str())) {
            bail!(
                "rule `{ID}`: callers: `{c}` is no class ({})",
                Classes::ALL.join(", ")
            );
        }
    }
    Ok(Box::new(Rule(p)))
}

/// What functions require.
pub struct Needs<'a> {
    /// Per function, the clause that counts.
    of: Vec<Option<String>>,
    /// Functions with such a clause, by name.
    by_name: HashMap<&'a str, Vec<usize>>,
    /// Per crate: those of functions its code can name, and every name a `use .. as` gives one of them.
    spoken: Vec<HashSet<&'a str>>,
}

impl<'a> Needs<'a> {
    fn new(names: &Names<'a>, files: &'a [ParsedFile], verified: &[bool]) -> Self {
        // Type invariants: `(type, function)`, by the names in their files.
        let mut invariants: HashSet<(&str, &str)> = HashSet::new();
        for f in files {
            for g in &f.fns {
                if g.attrs.iter().any(|a| a == "verifier::type_invariant")
                    && let Some(t) = &g.impl_self
                {
                    invariants.insert((t, &g.name));
                }
            }
        }
        let of: Vec<Option<String>> = names
            .fns
            .iter()
            .map(|f| {
                let counts = f.info.in_verus && verified[f.module.0] && f.info.mode == FnMode::Exec;
                counts.then(|| clause(f.info, &invariants)).flatten()
            })
            .collect();
        let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
        for (k, f) in names.fns.iter().enumerate() {
            if of[k].is_some() {
                by_name.entry(f.info.name.as_str()).or_default().push(k);
            }
        }
        let renames: Vec<_> = files
            .iter()
            .filter_map(|f| Some((f.crate_index?, &f.use_renames)))
            .flat_map(|(c, r)| r.iter().map(move |r| (c, r)))
            .collect();
        let spoken = (0..verified.len()).map(|c| {
            let mut set: HashSet<&str> = by_name
                .iter()
                .filter(|(_, fns)| fns.iter().any(|&k| names.visible_in(k, c)))
                .map(|(n, _)| *n)
                .collect();
            // A rename of a rename: until nothing is added.
            let mut more = true;
            while more {
                more = false;
                for (at, r) in &renames {
                    more |= names.reaches(c, *at)
                        && set.contains(r.name.as_str())
                        && set.insert(&r.rename);
                }
            }
            set
        });
        let spoken = spoken.collect();
        Self {
            of,
            by_name,
            spoken,
        }
    }

    /// Every function counts, as if each had a clause: what [`calls`] asks for.
    fn every(names: &Names<'a>) -> Self {
        let mut by_name: HashMap<&str, Vec<usize>> = HashMap::new();
        for (k, f) in names.fns.iter().enumerate() {
            by_name.entry(f.info.name.as_str()).or_default().push(k);
        }
        Self {
            of: vec![Some(String::new()); names.fns.len()],
            by_name,
            spoken: Vec::new(),
        }
    }

    /// What function `k` requires: its own clause, or the one its trait declares.
    #[must_use]
    pub fn of(&self, names: &Names<'_>, k: usize) -> Option<&str> {
        self.of[k].as_deref().or_else(|| {
            let f = &names.fns[k];
            f.info.impl_trait.as_ref()?;
            names
                .of_trait
                .get(&(f.of_trait?, f.info.name.as_str()))?
                .iter()
                .find_map(|&t| self.of[t].as_deref())
        })
    }

    /// The functions called `name` with a clause.
    #[must_use]
    pub fn named(&self, name: &str) -> &[usize] {
        self.by_name.get(name).map_or(&[], Vec::as_slice)
    }
}

/// `toks` as text a person reads, triggers left out.
fn show(toks: &[Tok]) -> String {
    let word = |t: &Tok| matches!(t.kind, TokKind::Ident | TokKind::Literal);
    let mut kept: Vec<&Tok> = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let trigger = toks[i].is_punct("#") && toks.get(i + 1).is_some_and(|t| t.is_punct("["));
        if trigger && let Some(end) = match_delim(toks, i + 1) {
            i = end + 1;
            continue;
        }
        kept.push(&toks[i]);
        i += 1;
    }
    let mut s = String::new();
    for (i, t) in kept.iter().enumerate() {
        let before = i.checked_sub(1).map(|j| kept[j]);
        let glued = before.is_none_or(|p| {
            // `*x`, `&x`, `!x`: an operator with no left side.
            let unary = ["*", "&", "!", "-"].iter().any(|o| p.is_punct(o))
                && !matches!(p.kind, TokKind::Punct { joint: true })
                && i.checked_sub(2).is_none_or(|j| {
                    !word(kept[j])
                        && kept[j].kind != TokKind::Close
                        && !kept[j].is_punct("@")
                        && !kept[j].is_punct("&")
                });
            let path = i >= 2
                && p.is_punct(":")
                && matches!(kept[i - 2].kind, TokKind::Punct { joint: true });
            matches!(p.kind, TokKind::Punct { joint: true } | TokKind::Open)
                || p.is_punct(".")
                || unary
                || path
                || t.kind == TokKind::Close
                || [",", ".", "@", "'"].iter().any(|o| t.is_punct(o))
                || t.is_punct(":")
                || (t.is_punct("(") || t.is_punct("["))
                    && (word(p) || p.kind == TokKind::Close || p.is_punct("@") || p.is_punct(">"))
        });
        if !glued {
            s.push(' ');
        }
        s.push_str(&t.text);
    }
    s
}

/// The clauses of a `requires`: `toks` split at its commas outside groups and `::<..>` arguments.
fn clauses(toks: &[Tok]) -> Vec<&[Tok]> {
    let (mut out, mut depth, mut angle, mut from) = (Vec::new(), 0usize, 0usize, 0usize);
    for (i, t) in toks.iter().enumerate() {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => depth = depth.saturating_sub(1),
            _ if depth > 0 => {}
            _ if t.is_punct("<") && (angle > 0 || i > 0 && toks[i - 1].is_punct(":")) => angle += 1,
            _ if t.is_punct(">") && !toks[i - 1].is_punct("-") => angle = angle.saturating_sub(1),
            _ if angle == 0 && t.is_punct(",") => {
                out.push(&toks[from..i]);
                from = i + 1;
            }
            _ => {}
        }
    }
    out.push(&toks[from..]);
    out.retain(|c| !c.is_empty());
    out
}

/// The conjuncts of a `requires` that say more than a type invariant, joined by `; `.
fn clause(f: &crate::parse::FnInfo, invariants: &HashSet<(&str, &str)>) -> Option<String> {
    let mut left = Vec::new();
    for c in clauses(&f.requires).into_iter().flat_map(conjuncts) {
        if !(matches!(c, [t] if t.is_ident("true")) || is_invariant(c, f, invariants)) {
            left.push(show(c));
        }
    }
    (!left.is_empty()).then(|| left.join("; "))
}

/// `toks` split at its top-level `&&` and `&&&`; not when it also holds a weaker connective there.
fn conjuncts(toks: &[Tok]) -> Vec<&[Tok]> {
    let (mut out, mut depth, mut from) = (Vec::new(), 0usize, 0usize);
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        let pair =
            |a: &str, b: &str| t.is_punct(a) && toks.get(i + 1).is_some_and(|n| n.is_punct(b));
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => depth = depth.saturating_sub(1),
            _ if depth > 0 => {}
            _ if pair("=", "=") && toks.get(i + 2).is_some_and(|n| n.is_punct(">"))
                || pair("|", "|") =>
            {
                return vec![toks];
            }
            _ if ["forall", "exists", "matches", "let", "if", "match"]
                .iter()
                .any(|k| t.is_ident(k)) =>
            {
                return vec![toks];
            }
            _ if pair("&", "&") => {
                if i > from {
                    out.push(&toks[from..i]);
                }
                while toks.get(i).is_some_and(|n| n.is_punct("&")) {
                    i += 1;
                }
                from = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if toks.len() > from {
        out.push(&toks[from..]);
    }
    out
}

/// Is `toks` exactly a type invariant of `self` or a parameter: `x.inv()`, `old(x).inv()`?
fn is_invariant(
    toks: &[Tok],
    f: &crate::parse::FnInfo,
    invariants: &HashSet<(&str, &str)>,
) -> bool {
    let (who, rest) = match toks {
        [old, open, x, close, rest @ ..]
            if old.is_ident("old") && open.is_punct("(") && close.is_punct(")") =>
        {
            (x, rest)
        }
        [x, rest @ ..] => (x, rest),
        [] => return false,
    };
    let [dot, name, open, close] = rest else {
        return false;
    };
    if !(dot.is_punct(".") && open.is_punct("(") && close.is_punct(")")) {
        return false;
    }
    let ty = if who.is_ident("self") {
        f.impl_self.as_deref()
    } else {
        f.params
            .iter()
            .find(|p| p.name.as_deref() == Some(&who.text))
            .map(|p| {
                let t = p.ty.trim_start_matches('&').trim_start_matches("mut");
                let t = t.split('<').next().unwrap_or(t);
                t.rsplit("::").next().unwrap_or(t)
            })
    };
    ty.is_some_and(|t| invariants.contains(&(t, name.text.as_str())))
}

impl Rule {
    /// Has a call from a crate of `class` the instance's level? One of a crate with no single class has.
    fn refuses(&self, class: Option<&str>) -> bool {
        let Some(judged) = &self.0.callers else {
            return true;
        };
        class.is_none_or(|c| judged.iter().any(|j| j == c))
    }

    /// The report's line: how many calls each class makes.
    fn class_row(&self, by_class: &BTreeMap<&str, usize>) -> Diagnostic {
        let count = |c: &&str| format!("{c} {}", by_class.get(*c).copied().unwrap_or(0));
        let mut row: Vec<String> = Classes::ALL.iter().map(count).collect();
        row.extend(by_class.get("no class").map(|n| format!("no class {n}")));
        let judged = self.0.callers.as_ref().map_or_else(String::new, |c| {
            format!("; judged: {}, the others are notes", c.join(", "))
        });
        let mut d = Diagnostic::workspace(format!(
            "calls Verus does not check, by the class of the calling crate: {}{judged}",
            row.join(", ")
        ));
        d.level = Level::Note; // a line of the report, never a finding
        d
    }

    /// One finding per `pending` entry that keeps no call back.
    fn stale_pending(
        &self,
        ctx: &WorkspaceCtx<'_>,
        kept: &BTreeMap<&str, usize>,
        out: &mut Vec<Diagnostic>,
    ) {
        for p in self
            .0
            .pending
            .iter()
            .filter(|p| !kept.contains_key(p.as_str()))
        {
            let why = if ctx.crates().iter().any(|c| c.dir == *p) {
                "keeps no call back"
            } else {
                "is no crate"
            };
            out.push(
                Diagnostic::workspace(format!("pending entry `{p}` {why}")).help(
                    "delete the entry: from then on the rule refuses such a call from this crate",
                ),
            );
        }
    }

    fn finding(
        &self,
        names: &Names<'_>,
        needs: &Needs<'_>,
        f: &ParsedFile,
        p: &Place,
    ) -> Diagnostic {
        // The part before the first `: ` names no line, so a gate can compare two revisions by it.
        let mut labels: Vec<String> = Vec::new();
        for &k in &p.fns {
            let label = format!("`{}`", names.fns[k].label(names));
            if !labels.contains(&label) {
                labels.push(label);
            }
        }
        let labels = labels.join(", ");
        let at = |&k: &usize| {
            let g = &names.fns[k];
            let trusted = g.info.attrs.iter().any(|a| a == "verifier::external_body");
            let trusted = if trusted { ", an external_body" } else { "" };
            format!("{}:{}{trusted}", g.file.path, g.info.line)
        };
        let at = p.fns.iter().map(at).collect::<Vec<_>>().join(", ");
        let (does, may) = if p.value {
            ("names", "name")
        } else {
            ("calls", "call")
        };
        let head = format!("{}::{}", f.path, p.caller);
        let message = p.open.as_ref().map_or_else(
            || {
                let clause = needs.of(names, p.fns[0]).unwrap_or_default();
                format!("{head} {does} {labels}: Verus does not check its requires here (declared at {at}): {clause}")
            },
            |why| format!("{head} may {may} {labels}: not settled, {why} (declared at {at})"),
        );
        let help = self.0.help.clone().unwrap_or_else(|| match p.open {
            None => "check the condition inside `verus!` and return a refusal by name, so that this code calls a function without a requires".into(),
            Some(_) => "write the receiver's type (`let x: T = ..`) or a full path, so that the rule can tell which function this is".into(),
        });
        Diagnostic::at(&f.path, p.at.0, p.at.1, message).help(help)
    }
}

/// Can `f` hold code inside `verus!` that Verus does not check? Its crate is not compiled by Verus, or an attribute says
/// `external..` or keeps code for builds without Verus (`not(verus_keep_ghost)`).
fn takes_code_from_verus(f: &ParsedFile, verified: bool) -> bool {
    !verified
        || f.attrs.iter().any(|a| {
            let nested = || {
                a.cfg_attr.iter().any(|n| {
                    n.path.contains("external")
                        || n.arg_idents.iter().any(|i| i.contains("external"))
                })
            };
            a.path.starts_with("cfg") && (a.args.contains("not(verus_") || nested())
                || a.path.starts_with("verifier")
                    && (a.path.contains("external") || a.args.contains("external"))
        })
}

/// Where unverified code of a file may call or name one of the functions with a clause: each use of a name outside
/// `verus!` (anywhere, in a file with an attribute that may take code from Verus, or in a crate it does not compile)
/// that means such a function, or that nothing in reach explains. A test on the tokens: only the function bodies that
/// hold one are parsed again.
fn uses(
    file: &ParsedFile,
    names: &Names<'_>,
    needs: &Needs<'_>,
    module: &ModId,
    verified: bool,
) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    let toks = &file.tokens;
    let krate = module.0;
    let checked = if takes_code_from_verus(file, verified) {
        Vec::new()
    } else {
        verus_bodies(toks)
    };
    let mut modules = vec![module.clone()];
    modules.extend(names.inline_of(file, module));
    let mut settled: HashMap<String, bool> = HashMap::new();
    let mut spans = checked.iter().peekable();
    let mut i = 0;
    while i < toks.len() {
        if let Some(&&(open, close)) = spans.peek()
            && i >= open
        {
            spans.next();
            i = close.max(i) + 1;
            continue;
        }
        let tok = &toks[i];
        // An import names, it does not use. (`impl Tr + use<'a>` is no import.)
        if tok.is_ident("use") && !toks.get(i + 1).is_some_and(|n| n.is_punct("<")) {
            i = (i..toks.len())
                .find(|&j| toks[j].is_punct(";"))
                .unwrap_or(toks.len());
        } else if tok.kind == TokKind::Ident
            && needs.spoken[krate].contains(tok.text.as_str())
            && !file.is_test_line(tok.line)
        {
            let called = toks.get(i + 1).is_some_and(|n| n.is_punct("("));
            let used = match i.checked_sub(1).map(|j| &toks[j]) {
                Some(prev) if prev.is_ident("fn") => false,
                Some(prev) if prev.is_punct(".") => {
                    let turbofish = toks.get(i + 1).is_some_and(|n| n.is_punct(":"));
                    let bare = called && toks.get(i + 2).is_some_and(|n| n.is_punct(")"));
                    turbofish
                        || called
                            && needs.named(&tok.text).iter().any(|&k| {
                                let g = &names.fns[k];
                                g.method && (g.arity == 1) == bare && names.visible_in(k, krate)
                            })
                }
                Some(prev) if prev.is_punct(":") && i >= 2 && toks[i - 2].is_punct(":") => {
                    let path = path_to(toks, i);
                    path.is_none_or(|q| {
                        *settled
                            .entry(q)
                            .or_insert_with_key(|q| means_one(names, needs, &modules, q, true))
                    })
                }
                _ => {
                    let key = if called {
                        format!("{}()", tok.text)
                    } else {
                        tok.text.clone()
                    };
                    *settled
                        .entry(key)
                        .or_insert_with(|| means_one(names, needs, &modules, &tok.text, called))
                }
            };
            if used {
                out.push((tok.line, tok.col));
            }
        }
        i += 1;
    }
    out
}

/// The path ending at the identifier `toks[i]`, when every segment before it is a plain name; `None`: another form
/// (`<T>::f`, `V::<T>::f`, `$t::f`).
fn path_to(toks: &[Tok], i: usize) -> Option<String> {
    let mut segs = vec![toks[i].text.as_str()];
    let mut at = i;
    while at >= 2 && toks[at - 1].is_punct(":") && toks[at - 2].is_punct(":") {
        let before = at.checked_sub(3).map(|j| &toks[j])?;
        if before.kind != TokKind::Ident || at >= 4 && toks[at - 4].is_punct("$") {
            return None;
        }
        segs.push(&before.text);
        at -= 3;
    }
    segs.reverse();
    Some(segs.join("::"))
}

/// Does `path`, in one of `modules`, mean a function with a clause? A path that nothing explains does when `called`.
fn means_one(
    names: &Names<'_>,
    needs: &Needs<'_>,
    modules: &[ModId],
    path: &str,
    called: bool,
) -> bool {
    let any = |fns: Option<&Vec<usize>>| {
        fns.into_iter()
            .flatten()
            .any(|&k| needs.of(names, k).is_some())
    };
    modules.iter().any(|m| {
        let defs = names.path(m, path);
        let std_type = path.split("::").next().is_some_and(names::is_plain);
        defs.is_empty() && called && !std_type
            || defs.iter().any(|d| match d {
                Def::Fn(k) => needs.of(names, *k).is_some(),
                Def::OfType(k, n) => {
                    let ty = names.unalias(*k);
                    let own = names.of_type.get(&(ty, n.as_str()));
                    any(own) || own.is_none() && !names.is_variant(ty, n)
                }
                Def::OfTrait(t, n) => {
                    let own = names.of_trait.get(&(*t, n.as_str()));
                    any(own) || own.is_none()
                }
                _ => false,
            })
    })
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn default_level(&self) -> Level {
        Level::Deny
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let names = Names::new(ctx);
        let verified: Vec<bool> = ctx.crates().iter().map(|c| c.verified).collect();
        let needs = Needs::new(&names, &ctx.ws.files, &verified);
        let files: Vec<&ParsedFile> = ctx.files().filter(|f| f.crate_index.is_some()).collect();
        let none = HashSet::new();
        let found: Vec<(&ParsedFile, Result<Vec<Place>, String>)> = files
            .into_par_iter()
            .filter_map(|f| {
                let c = f.crate_index?;
                let module = names.module_of(f);
                let mut uses = uses(f, &names, &needs, &module, verified[c]);
                // Spec and proof functions run nothing.
                let ghost = f.fns.iter().filter(|g| g.mode != FnMode::Exec);
                let ghost: Vec<_> = ghost
                    .filter_map(|g| Some(((g.line, g.col), g.body_span?.1)))
                    .collect();
                uses.retain(|&u| !ghost.iter().any(|&(from, to)| from < u && u < to));
                if uses.is_empty() {
                    return None;
                }
                let mut w = Walk {
                    names: &names,
                    needs: &needs,
                    file: f,
                    source: &f.source,
                    failed: None,
                    loose: false,
                    verified: verified[c],
                    inside: takes_code_from_verus(f, verified[c]),
                    uses,
                    env: Env {
                        module,
                        self_ty: Ty::Unknown,
                        params: Vec::new(),
                    },
                    every: None,
                    blind: &none,
                    inside_macro: None,
                    locals: Vec::new(),
                    caller: String::new(),
                    out: Vec::new(),
                };
                let r = w.file();
                Some((f, r.map(|()| w.out)))
            })
            .collect();
        let classes = self.0.classes.as_ref().map(|f| Classes::read(ctx, f));
        let classes = match classes.transpose() {
            Ok(c) => c,
            Err(e) => {
                out.push(Diagnostic::workspace(format!(
                    "no class is known, so every call is judged: {e}"
                )));
                None
            }
        };
        let class_of = |f: &ParsedFile| classes.as_ref()?.of(&ctx.crates()[f.crate_index?]);
        let mut by_class: BTreeMap<&str, usize> = BTreeMap::new();
        // Per crate of `pending`: the calls it keeps back.
        let mut kept: BTreeMap<&str, usize> = BTreeMap::new();
        let mut open = 0usize;
        for (f, places) in found {
            match places {
                Ok(places) => {
                    let class = class_of(f);
                    *by_class.entry(class.unwrap_or("no class")).or_default() += places.len();
                    for p in places {
                        open += usize::from(p.open.is_some());
                        let mut d = self.finding(&names, &needs, f, &p);
                        if !self.refuses(class) {
                            d.level = Level::Note;
                        } else if let Some(c) = f.crate_index.map(|c| ctx.crates()[c].dir.as_str())
                            && self.0.pending.iter().any(|p| p == c)
                        {
                            *kept.entry(c).or_default() += 1;
                            d.level = Level::Note;
                        }
                        out.push(d);
                    }
                }
                Err(e) => out.push(Diagnostic::at(
                    &f.path,
                    1,
                    1,
                    format!("not read, so none of its calls is judged: {e}"),
                )),
            }
        }
        if classes.is_some() {
            out.push(self.class_row(&by_class));
        }
        self.stale_pending(ctx, &kept, out);
        if open > 0 {
            out.push(Diagnostic::workspace(format!(
                "{open} call{} of code Verus does not check could not be settled (each is listed)",
                if open == 1 { "" } else { "s" }
            )));
        }
    }
}

#[cfg(test)]
mod tests;
