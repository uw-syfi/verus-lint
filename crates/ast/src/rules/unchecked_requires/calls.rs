//! What each call of the workspace's shipped code means, by the walk of `unchecked_requires`: names through imports,
//! receivers by their written types.

use super::Needs;
use super::expand::{Macros, between};
pub use super::names::Span;
use super::names::{Hidden, Names};
use super::types::{Env, Ty};
use super::walk::{Place, Walk};
use crate::parse::{FnMode, ParsedFile, TokKind, type_tree};
use crate::rules::no_feature_cfg_in_verus::match_delim;
use crate::workspace::WorkspaceCtx;
use rayon::prelude::*;
use std::collections::{HashMap, HashSet};

/// Every call, and every function passed on by name, of the files that are no tests.
pub struct Calls<'a> {
    /// The functions a call may mean.
    pub names: Names<'a>,
    /// The calls.
    pub all: Vec<Place>,
    /// Per file, where each is.
    pub at: HashMap<&'a str, HashMap<(u32, u32), Vec<usize>>>,
    /// Files the walk could not read, and why.
    pub unread: Vec<(&'a str, String)>,
}

impl<'a> Calls<'a> {
    /// Settle the calls of every file of the workspace.
    ///
    /// `hidden`: per file, its parts that are not in the build asked about.
    pub fn new(ctx: &WorkspaceCtx<'a>, hidden: Hidden<'a>) -> Self {
        // The text of each file that has such parts, without them; every other character stays at its place.
        let texts = Texts::new(&ctx.ws.files, &hidden);
        let mut names = Names::without(ctx, hidden);
        let macros = Macros::new(&ctx.ws.files, |c| ctx.crates()[c].name.clone(), &texts);
        let blind = enter_written(ctx, &mut names, &macros, &texts);
        let needs = Needs::every(&names);
        let mut spoken: HashSet<&str> = needs.by_name.keys().copied().collect();
        spoken.extend(macros.names());
        // A rename of a rename: until nothing is added.
        let renames = || ctx.ws.files.iter().flat_map(|f| &f.use_renames);
        while renames().any(|r| spoken.contains(r.name.as_str()) && spoken.insert(&r.rename)) {}
        let read: Vec<(&'a str, Result<Vec<Place>, String>)> = ctx
            .ws
            .files
            .par_iter()
            .filter(|f| f.crate_index.is_some() && !f.is_test_file)
            .filter_map(|f| {
                Some((
                    f.path.as_str(),
                    walk((f, texts.of(f)), &names, &needs, &spoken, (&macros, &blind))?,
                ))
            })
            .collect();
        drop(needs);
        let mut out = Self {
            names,
            all: Vec::new(),
            at: HashMap::new(),
            unread: Vec::new(),
        };
        for (path, places) in read {
            match places {
                Ok(places) => {
                    let here = out.at.entry(path).or_default();
                    for p in places {
                        here.entry(p.at).or_default().push(out.all.len());
                        out.all.push(p);
                    }
                }
                Err(e) => out.unread.push((path, e)),
            }
        }
        out
    }
}

/// The text of each file, without its parts that are not in the build asked about: every other character stays at its place.
pub struct Texts<'a>(HashMap<&'a str, String>);

impl<'a> Texts<'a> {
    fn new(files: &'a [ParsedFile], hidden: &Hidden<'_>) -> Self {
        let of = |f: &'a ParsedFile| {
            let spans = hidden.get(f.path.as_str())?;
            Some((f.path.as_str(), without(&f.source, spans)))
        };
        Self(files.par_iter().filter_map(of).collect())
    }

    /// That of `f`.
    pub fn of<'t>(&'t self, f: &'t ParsedFile) -> &'t str {
        self.0.get(f.path.as_str()).unwrap_or(&f.source)
    }
}

/// `source` with its parts `spans` blank.
fn without(source: &str, spans: &[Span]) -> String {
    let (mut line, mut col) = (1u32, 1u32);
    let mut open = spans.iter().peekable();
    let mut until = (0, 0);
    source
        .chars()
        .map(|c| {
            let at = (line, col);
            while let Some(&&(from, to)) = open.peek()
                && from <= at
            {
                until = until.max(to);
                open.next();
            }
            if c == '\n' {
                (line, col) = (line + 1, 1);
            } else if c != '\u{feff}' || at != (1, 1) {
                col += 1;
            }
            if at < until && c != '\n' { ' ' } else { c }
        })
        .collect()
}

/// Enter the impls that the macros called among items write. Gives the traits of which there may be more: those that the text
/// of a macro may implement whose call cannot be written out.
fn enter_written<'a>(
    ctx: &WorkspaceCtx<'a>,
    names: &mut Names<'a>,
    macros: &Macros<'a>,
    texts: &Texts<'_>,
) -> HashSet<usize> {
    let mut blind = HashSet::new();
    for f in ctx.ws.files.iter().filter(|f| !f.is_test_file) {
        let toks = &f.tokens;
        let mut inside = 0; // the end of the last function's body
        let mut bodies: Vec<_> = f.fns.iter().filter_map(|g| g.body_span).collect();
        bodies.sort_unstable();
        for k in 1..toks.len().saturating_sub(2) {
            let at = (toks[k].line, toks[k].col);
            while bodies.get(inside).is_some_and(|&(_, close)| close < at) {
                inside += 1;
            }
            let called = toks[k + 1].is_punct("!") && toks[k + 2].kind == TokKind::Open;
            if !called
                || !macros.has(&toks[k].text)
                || f.is_test_line(toks[k].line)
                || !names.there(f, toks[k].line, toks[k].col)
                || bodies.get(inside).is_some_and(|&(open, _)| open < at)
            {
                continue;
            }
            let Some(close) = match_delim(toks, k + 2) else {
                continue;
            };
            let module = names.module_of(f);
            let of = macros.named(&toks[k].text, module.0);
            let input = between(texts.of(f), &toks[k + 2], &toks[close])
                .parse()
                .ok();
            let written = match (&of[..], input) {
                ([m], Some(input)) => m.expand(module.0, &input),
                _ => None,
            };
            let file = written.and_then(|t| verus_syn::parse2::<verus_syn::File>(t).ok());
            let whole = file.as_ref().is_some_and(|f| {
                !(f.items.iter())
                    .any(|i| matches!(i, verus_syn::Item::Macro(m) if m.ident.is_none()))
            });
            if !whole {
                let may = (0..names.traits.len())
                    .filter(|&t| of.iter().any(|m| m.implements(names.traits[t].name)));
                blind.extend(may);
            }
            for i in file.into_iter().flat_map(|f| f.items) {
                let verus_syn::Item::Impl(i) = i else {
                    continue;
                };
                let Some((_, path, _)) = &i.trait_ else {
                    continue;
                };
                let path: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
                let ty = type_tree(&i.self_ty).ident;
                let every = i
                    .generics
                    .type_params()
                    .any(|p| Some(p.ident.to_string()) == ty);
                names.enter_impl(&module, &path.join("::"), ty.as_deref(), every);
            }
        }
    }
    blind
}

/// The calls of one file; `None` when it names no function of the workspace.
fn walk<'a>(
    (file, source): (&'a ParsedFile, &str),
    names: &Names<'a>,
    needs: &Needs<'a>,
    spoken: &HashSet<&str>,
    (macros, blind): (&Macros<'a>, &HashSet<usize>),
) -> Option<Result<Vec<Place>, String>> {
    let ghost: Vec<_> = file
        .fns
        .iter()
        .filter(|g| g.mode != FnMode::Exec)
        .filter_map(|g| Some(((g.line, g.col), g.body_span?.1)))
        .collect();
    let uses: Vec<(u32, u32)> = file
        .tokens
        .iter()
        .filter(|t| t.kind == TokKind::Ident && spoken.contains(t.text.trim_start_matches("r#")))
        .map(|t| (t.line, t.col))
        .filter(|&u| !ghost.iter().any(|&(from, to)| from < u && u < to))
        .collect();
    if uses.is_empty() {
        return None;
    }
    let mut w = Walk {
        names,
        needs,
        file,
        source,
        failed: None,
        loose: false,
        verified: false,
        inside: true,
        uses,
        env: Env {
            module: names.module_of(file),
            self_ty: Ty::Unknown,
            params: Vec::new(),
        },
        every: Some(macros),
        blind,
        inside_macro: None,
        locals: Vec::new(),
        caller: String::new(),
        out: Vec::new(),
    };
    let r = w.file();
    Some(r.map(|()| w.out))
}
