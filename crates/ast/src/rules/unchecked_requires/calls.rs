//! What each call of the workspace's shipped code means, by the walk of `unchecked_requires`: names through imports,
//! receivers by their written types.

use super::Needs;
use super::expand::Macros;
use super::names::Names;
use super::types::{Env, Ty};
use super::walk::{Place, Walk};
use crate::parse::{FnMode, ParsedFile, TokKind};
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
    /// `hidden`: per file, the lines of the `use` items that are not in the build asked about.
    pub fn new(ctx: &WorkspaceCtx<'a>, hidden: HashMap<&'a str, HashSet<u32>>) -> Self {
        let names = Names::without(ctx, hidden);
        let needs = Needs::every(&names);
        let mut spoken: HashSet<&str> = needs.by_name.keys().copied().collect();
        // A rename of a rename: until nothing is added.
        let renames = || ctx.ws.files.iter().flat_map(|f| &f.use_renames);
        while renames().any(|r| spoken.contains(r.name.as_str()) && spoken.insert(&r.rename)) {}
        let macros = Macros::new(&ctx.ws.files, |c| ctx.crates()[c].name.clone());
        spoken.extend(macros.names());
        let read: Vec<(&'a str, Result<Vec<Place>, String>)> = ctx
            .ws
            .files
            .par_iter()
            .filter(|f| f.crate_index.is_some() && !f.is_test_file)
            .filter_map(|f| Some((f.path.as_str(), walk(f, &names, &needs, &spoken, &macros)?)))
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

/// The calls of one file; `None` when it names no function of the workspace.
fn walk<'a>(
    file: &'a ParsedFile,
    names: &Names<'a>,
    needs: &Needs<'a>,
    spoken: &HashSet<&str>,
    macros: &Macros<'a>,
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
        verified: false,
        inside: true,
        uses,
        env: Env {
            module: names.module_of(file),
            self_ty: Ty::Unknown,
            params: Vec::new(),
        },
        every: Some(macros),
        inside_macro: None,
        locals: Vec::new(),
        caller: String::new(),
        out: Vec::new(),
    };
    let r = w.file();
    Some(r.map(|()| w.out))
}
