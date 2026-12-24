//! `restrict_reveal`: a definition is opened (`reveal`, `reveal_with_fuel`) only in the files its globs name.
//!
//! Use it to keep an expensive definition, or one that others must not build on, opaque everywhere except where its
//! proofs live. Two ways to say which definitions, alone or together:
//!
//! * `symbols`: symbol (last path segment, or a `::` path suffix) to the workspace-relative globs
//!   of the files allowed to reveal it. The name is compared as it is written.
//! * `defined_in` and `revealed_in`: globs of files. Every `#[verifier::opaque]` spec function that a `defined_in` file
//!   defines is protected, with no list of names: only those files and the `revealed_in` ones may open it.
//!
//! ```toml
//! [ast.rules.reveal-decode]
//! kind = "restrict_reveal"
//! symbols = { decode = ["lib/layout/**"] }
//!
//! [ast.rules.reveal-session-facts]
//! kind = "restrict_reveal"
//! tests = true
//! defined_in = ["engine/src/session/**"]
//! revealed_in = ["tests/witness/**"]
//! ```
//!
//! **What `defined_in` finds.** The name is resolved: through imports, renames, globs, re-exports and crates, so every
//! spelling of a protected function counts and another function of the same name does not. Refused outside the files:
//!
//! * a `reveal` or `reveal_with_fuel` of a protected function, wherever it stands: in a `by` block, a broadcast proof, the
//!   arguments or the body of a macro;
//! * a protected function named in `assert(..) by (compute)` or `by (compute_only)`: Verus computes with the body of an
//!   opaque function as with any other, so this opens it without a `reveal`;
//! * a path that nothing answers to and that ends in a protected function's name;
//! * a `reveal` whose path holds a macro's variable (`reveal($f)`): the macro opens whatever it is given.
//!
//! The last two count only in crates that depend on a protected function's crate. `defined_in` files without any opaque
//! spec function are a finding: the instance would protect nothing.
//!
//! **Not seen.** `by (compute)` over a function whose body names a protected one; a protected function that is not opaque
//! (nothing needs a `reveal`); a lemma or an exported macro of a `defined_in` file that itself gives the body away.

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{FnMode, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::rules::no_feature_cfg_in_verus::match_delim;
use crate::rules::unchecked_requires::names::{Def, ModId, Names};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Result, bail};
use globset::GlobSet;
use rayon::prelude::*;
use serde::Deserialize;
use std::collections::{BTreeMap, HashSet};

/// Rule id.
pub const ID: &str = "restrict_reveal";
/// One-line summary.
pub const SUMMARY: &str =
    "configured symbols, or a folder's opaque ones, are revealed only in their allowed files";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("symbols{}", NameKind::Item)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    symbols: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    defined_in: Vec<String>,
    #[serde(default)]
    revealed_in: Vec<String>,
    help: Option<String>,
}

/// The files that define the protected functions, and all that may open them.
struct Home {
    defined_in: Vec<String>,
    /// `defined_in` and `revealed_in`.
    all: Vec<String>,
    defines: GlobSet,
    opens: GlobSet,
}

struct Rule {
    help: Option<String>,
    symbols: Vec<(String, Vec<String>, GlobSet)>,
    home: Option<Home>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, nothing to protect, `revealed_in` without `defined_in`, or a bad glob.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.defined_in.is_empty() && !p.revealed_in.is_empty() {
        bail!("rule `{ID}`: `revealed_in` needs `defined_in`, the files that define the functions");
    }
    if p.symbols.is_empty() && p.defined_in.is_empty() {
        bail!("rule `{ID}`: `symbols` and `defined_in` are both empty");
    }
    let symbols = p
        .symbols
        .into_iter()
        .map(|(s, g)| {
            let set = globset(&g)?;
            Ok((s, g, set))
        })
        .collect::<Result<_>>()?;
    let home = if p.defined_in.is_empty() {
        None
    } else {
        let all = [p.defined_in.clone(), p.revealed_in].concat();
        Some(Home {
            defines: globset(&p.defined_in)?,
            opens: globset(&all)?,
            defined_in: p.defined_in,
            all,
        })
    };
    Ok(Box::new(Rule {
        help: p.help,
        symbols,
        home,
    }))
}

fn names(path: &str, sym: &str) -> bool {
    path == sym || path.ends_with(&format!("::{sym}"))
}

/// `a::b` as `a::b`, generic arguments dropped; it ends before a `,` or a group.
fn plain(toks: &[Tok]) -> String {
    let (mut segs, mut depth) = (Vec::new(), 0i32);
    for t in toks {
        if t.is_punct("<") {
            depth += 1;
        } else if t.is_punct(">") {
            depth -= 1;
        } else if depth == 0 && (t.is_punct(",") || t.kind == TokKind::Open) {
            break;
        } else if depth == 0 && t.kind == TokKind::Ident {
            segs.push(t.text.strip_prefix("r#").unwrap_or(&t.text));
        }
    }
    segs.join("::")
}

/// The paths that `toks` may mean: `<T as Tr>::f` is `T::f` and `Tr::f`.
fn paths(toks: &[Tok]) -> Vec<String> {
    if !toks.first().is_some_and(|t| t.is_punct("<")) {
        return vec![plain(toks)];
    }
    let (mut depth, mut cast) = (0i32, None);
    for (i, t) in toks.iter().enumerate() {
        if t.is_punct("<") {
            depth += 1;
        } else if t.is_punct(">") {
            depth -= 1;
        } else if depth == 1 && t.is_ident("as") {
            cast = Some(i);
        }
        if depth == 0 {
            let rest = plain(&toks[i + 1..]);
            let owners = [
                plain(&toks[1..cast.unwrap_or(i)]),
                cast.map_or_else(String::new, |c| plain(&toks[c + 1..i])),
            ];
            let owners = owners.iter().filter(|o| !o.is_empty());
            return owners.map(|o| format!("{o}::{rest}")).collect();
        }
    }
    Vec::new()
}

/// Does the path hold a macro's variable (`$f`, `$m::f`)? `$crate` is none.
fn has_variable(toks: &[Tok]) -> bool {
    toks.windows(2)
        .any(|w| w[0].is_punct("$") && !w[1].is_ident("crate"))
}

/// One place that opens a definition.
struct Opening<'a> {
    /// The path's tokens.
    path: &'a [Tok],
    /// `reveal`, `reveal_with_fuel`, `compute` or `compute_only`.
    how: &'a str,
}

impl Opening<'_> {
    /// The place as it is written, short.
    fn shown(&self) -> String {
        let path: String = self
            .path
            .iter()
            .take_while(|t| !t.is_punct(","))
            .map(|t| t.text.as_str())
            .collect();
        if self.how.starts_with("reveal") {
            format!("`{}({path})`", self.how)
        } else {
            format!("`{path}` in an `assert` by `{}`", self.how)
        }
    }
}

/// Every `reveal(..)` and `reveal_with_fuel(..)` of a file, macros included, and every function called inside an
/// `assert(..) by (compute)`.
fn openings(toks: &[Tok]) -> Vec<Opening<'_>> {
    let mut out = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        let called = toks.get(i + 1).is_some_and(|n| n.is_punct("("));
        if t.kind != TokKind::Ident || !called {
            continue;
        }
        let Some(close) = match_delim(toks, i + 1) else {
            continue;
        };
        let inside = &toks[i + 2..close];
        if t.is_ident("reveal") || t.is_ident("reveal_with_fuel") {
            // `x.reveal(..)` and `fn reveal(..)` are somebody's own.
            let own = i > 0 && (toks[i - 1].is_punct(".") || toks[i - 1].is_ident("fn"));
            if !own && !inside.is_empty() {
                out.push(Opening {
                    path: inside,
                    how: &t.text,
                });
            }
        } else if t.is_ident("assert")
            && let [by, open, how, ..] = &toks[close + 1..]
            && by.is_ident("by")
            && open.is_punct("(")
            && (how.is_ident("compute") || how.is_ident("compute_only"))
        {
            out.extend(calls(inside).map(|path| Opening {
                path,
                how: &how.text,
            }));
        }
    }
    out
}

/// The path of each call `a::b::<T>(..)` in `toks`.
fn calls(toks: &[Tok]) -> impl Iterator<Item = &[Tok]> {
    let joins = |i: usize| toks.get(i).is_some_and(|t| t.is_punct(":"));
    (0..toks.len()).filter_map(move |start| {
        let begins = toks[start].kind == TokKind::Ident
            && (start == 0 || !toks[start - 1].is_punct(".") && !joins(start - 1));
        if !begins {
            return None;
        }
        let mut end = start + 1;
        while joins(end) && joins(end + 1) {
            end += 2;
            if toks.get(end).is_some_and(|t| t.is_punct("<")) {
                let mut depth = 0i32;
                while let Some(t) = toks.get(end) {
                    depth += i32::from(t.is_punct("<")) - i32::from(t.is_punct(">"));
                    end += 1;
                    if depth == 0 {
                        break;
                    }
                }
            } else {
                end += 1;
            }
        }
        toks.get(end)?.is_punct("(").then(|| &toks[start..end])
    })
}

/// The protected functions among all spec functions.
struct Protected<'a> {
    names: Names<'a>,
    fns: HashSet<usize>,
}

/// What a path opens.
enum Opens {
    /// This protected function.
    Fn(usize),
    /// Nothing answers to the path, and it ends in this one's name.
    Perhaps(usize),
}

impl<'a> Protected<'a> {
    fn new(ctx: &WorkspaceCtx<'a>, home: &Home) -> Self {
        let names = Names::of_mode(ctx, FnMode::Spec, true);
        let opaque = |a: &String| a == "verifier::opaque" || a == "verifier::opaque_outside_module";
        let fns = names.fns.iter().enumerate();
        let fns = fns
            .filter(|(_, f)| home.defines.is_match(&f.file.path))
            .filter(|(_, f)| f.info.attrs.iter().chain(&f.info.cfg_attrs).any(opaque))
            .map(|(k, _)| k)
            .collect();
        Self { names, fns }
    }

    /// The type or trait function `rest` of the type `Self` is at `line`.
    fn of_self(&self, f: &ParsedFile, module: &ModId, line: u32, rest: &str) -> Vec<usize> {
        let around = f
            .fns
            .iter()
            .filter(|g| g.impl_self.is_some() && g.line <= line && line <= g.end_line);
        let owner = around.max_by_key(|g| g.line);
        let ty = owner
            .and_then(|g| g.impl_self.as_deref())
            .and_then(|t| self.names.self_type(module, t).0);
        ty.and_then(|t| self.names.of_type.get(&(t, rest)))
            .cloned()
            .unwrap_or_default()
    }

    /// The protected function that one of `paths`, the readings of one written path at `line` of `f`, opens.
    fn opened(&self, f: &ParsedFile, module: &ModId, line: u32, paths: &[String]) -> Option<Opens> {
        let mut settled = false;
        let mut found: Vec<usize> = Vec::new();
        for path in paths {
            if let Some(rest) = path.strip_prefix("Self::") {
                found.extend(self.of_self(f, module, line, rest));
                continue;
            }
            for d in self.names.path(module, path) {
                let owned = match &d {
                    Def::Fn(k) => Some(vec![*k]),
                    Def::OfType(t, n) => {
                        let key = (self.names.unalias(*t), n.as_str());
                        self.names.of_type.get(&key).cloned()
                    }
                    Def::OfTrait(t, n) => self.names.of_trait.get(&(*t, n.as_str())).cloned(),
                    Def::Type(_) | Def::Trait(_) | Def::Const(_) | Def::Mod(_) | Def::Ext(_) => {
                        settled = true;
                        None
                    }
                };
                found.extend(owned.into_iter().flatten());
            }
        }
        if let Some(&k) = found.iter().find(|k| self.fns.contains(k)) {
            return Some(Opens::Fn(k));
        }
        if settled || !found.is_empty() {
            return None;
        }
        let last = |p: &String| p.rsplit("::").next().unwrap_or(p).to_string();
        let ends: Vec<String> = paths.iter().map(last).collect();
        let named = |k: &&usize| {
            let g = &self.names.fns[**k];
            ends.contains(&g.info.name) && self.names.reaches(module.0, g.module.0)
        };
        let k = self.fns.iter().filter(named).min();
        k.map(|&k| Opens::Perhaps(k))
    }

    /// `f` of its file and line, for a message.
    fn at(&self, k: usize) -> String {
        let g = &self.names.fns[k];
        format!(
            "`{}` ({}:{})",
            g.label(&self.names),
            g.file.path,
            g.info.line
        )
    }

    /// May code of crate `c` name a protected function?
    fn within_reach(&self, c: usize) -> bool {
        let mut crates = self.fns.iter().map(|&k| self.names.fns[k].module.0);
        crates.any(|on| self.names.reaches(c, on))
    }

    fn check(&self, ctx: &WorkspaceCtx<'_>, f: &ParsedFile) -> Vec<(u32, u32, String)> {
        let module_at = Names::module_by_line(ctx, f);
        let mut out = Vec::new();
        for o in openings(&f.tokens) {
            let Some(first) = o.path.first() else {
                continue;
            };
            let shown = o.shown();
            let mut found = |message| out.push((first.line, first.col, message));
            if has_variable(o.path) {
                found(format!(
                    "{shown} in a macro opens whatever the macro is given"
                ));
                continue;
            }
            let module = module_at(first.line);
            match self.opened(f, &module, first.line, &paths(o.path)) {
                Some(Opens::Fn(k)) => found(format!("{shown} opens {}", self.at(k))),
                Some(Opens::Perhaps(k)) => found(format!(
                    "{shown}: nothing the lint knows answers to this path, and it may be {}",
                    self.at(k)
                )),
                None => {}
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
        if self.home.is_some() {
            Scope::Workspace
        } else {
            Scope::File
        }
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for r in f.reveal_targets.iter().filter(|r| !r.hide) {
            for (sym, globs, set) in &self.symbols {
                if names(&r.path, sym) && !set.is_match(&f.path) {
                    let help = self.help.clone().unwrap_or_else(|| {
                        format!(
                            "call a lemma proved where `{sym}` may be revealed ({})",
                            globs.join(", ")
                        )
                    });
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            r.line,
                            r.col,
                            format!(
                                "`reveal({})` outside the files allowed to reveal `{sym}`",
                                r.path
                            ),
                        )
                        .help(help),
                    );
                }
            }
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let Some(home) = &self.home else { return };
        let protected = Protected::new(ctx, home);
        if protected.fns.is_empty() {
            out.push(Diagnostic::workspace(format!(
                "rule `{ID}`: no file of `defined_in` ({}) defines an opaque spec function, so the rule protects nothing",
                home.defined_in.join(", ")
            )));
            return;
        }
        let globs = home.all.join(", ");
        let help = self.help.clone().unwrap_or_else(|| {
            format!("call a lemma proved in the files that may open it ({globs})")
        });
        let files: Vec<&ParsedFile> = ctx
            .files()
            .filter(|f| !home.opens.is_match(&f.path))
            .filter(|f| f.crate_index.is_some_and(|c| protected.within_reach(c)))
            .collect();
        let found: Vec<Vec<Diagnostic>> = files
            .par_iter()
            .map(|f| {
                let found = protected.check(ctx, f).into_iter();
                found
                    .map(|(line, col, m)| {
                        let m = format!("{m}, outside the files allowed to open it ({globs})");
                        Diagnostic::at(&f.path, line, col, m).help(help.clone())
                    })
                    .collect()
            })
            .collect();
        out.extend(found.into_iter().flatten());
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn reveal_only_at_home() {
        let src = "verus! { proof fn p() { reveal(decode); reveal(fmt::decode); reveal_with_fuel(decode, 2); hide(decode); reveal(decoder); } }";
        let inst = "symbols = { decode = [\"lib/layout/**\"] }";
        let d = check_snippet("restrict_reveal", inst, &[("lib/user/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 3, "{d:#?}");
        let d = check_snippet("restrict_reveal", inst, &[("lib/layout/src/lib.rs", src)]).unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    const INST: &str =
        "tests = true\ndefined_in = [\"eng/src/path/**\"]\nrevealed_in = [\"wit/**\"]";
    /// The folder: two opaque functions, one of a type, one that is open.
    const GROUPS: &str = "verus! {\n#[verifier::opaque]\npub open spec fn state(x: int) -> bool { x > 0 }\n\
        #[verifier(opaque)]\npub open spec fn rows<T>(x: T) -> bool { true }\npub open spec fn plain(x: int) -> bool { true }\n\
        impl View { #[verifier::opaque]\npub open spec fn whole(self) -> bool { true } }\n}\npub struct View;";

    /// The findings with `text` as `at`, a file of a workspace of four crates: `eng` holds the folder, `wit` and `user`
    /// depend on it, `far` does not.
    fn found(at: &str, text: &str) -> Vec<String> {
        let user = "[package]\nname = \"user\"\n[dependencies]\neng = { path = \"../eng\" }\n";
        let mut files = vec![
            ("eng/Cargo.toml", "[package]\nname = \"eng\"\n"),
            (
                "eng/src/lib.rs",
                "pub mod path;\npub mod held;\npub mod other;\npub mod front { pub use crate::path::groups::state as shown; }",
            ),
            ("eng/src/path.rs", "pub mod groups;\npub mod user;"),
            ("eng/src/path/groups.rs", GROUPS),
            (
                "eng/src/other.rs",
                "verus! {\n#[verifier::opaque]\npub open spec fn state(x: int) -> bool { true }\n}",
            ),
            ("user/Cargo.toml", user),
            (
                "wit/Cargo.toml",
                "[package]\nname = \"wit\"\n[dev-dependencies]\neng = { path = \"../eng\" }\n",
            ),
            ("far/Cargo.toml", "[package]\nname = \"far\"\n"),
        ];
        files.retain(|(p, _)| *p != at);
        files.push((at, text));
        let d = check_snippet("restrict_reveal", INST, &files).unwrap();
        d.iter().map(crate::Diagnostic::render).collect()
    }

    /// `body` in a proof function under `uses`.
    fn proof(uses: &str, body: &str) -> String {
        format!("{uses}\nverus! {{\nproof fn p() {{ {body} }}\n}}")
    }

    fn refused(at: &str, uses: &str, body: &str, says: &str) {
        let d = found(at, &proof(uses, body));
        assert!(
            d.len() == 1 && d[0].contains(says),
            "{at} {uses} {body}: {d:#?}"
        );
        assert!(
            d[0].contains("outside the files allowed to open it (eng/src/path/**, wit/**)"),
            "{d:#?}"
        );
    }

    fn passes(at: &str, uses: &str, body: &str) {
        let d = found(at, &proof(uses, body));
        assert!(d.is_empty(), "{at} {uses} {body}: {d:#?}");
    }

    const HELD: &str = "eng/src/held.rs";
    const USER: &str = "user/src/lib.rs";
    const STATE: &str = "opens `state` (eng/src/path/groups.rs:3)";

    #[test]
    fn every_spelling_of_a_protected_function_is_refused() {
        for (at, uses, name) in [
            (HELD, "use crate::path::groups::state;", "state"),
            (HELD, "use crate::path::groups::{state as s, rows};", "s"),
            (HELD, "use crate::path::groups::*;", "state"),
            (HELD, "use crate::path::groups;", "groups::state"),
            (HELD, "use crate::path::groups as g;", "g::state"),
            (HELD, "", "crate::path::groups::state"),
            (HELD, "", "super::path::groups::state"),
            (HELD, "use crate::front::shown;", "shown"),
            (
                HELD,
                "#[cfg(verus_keep_ghost)]\nuse {crate::path::groups::state};",
                "state",
            ),
            (USER, "use eng::path::groups::state;", "state"),
            (USER, "use eng::path::groups::state as s;", "s"),
            (USER, "use eng::front::*;", "shown"),
            (USER, "", "eng::path::groups::state"),
            (USER, "", "::eng::path::groups::state"),
            ("user/tests/it.rs", "", "eng::path::groups::state"),
        ] {
            refused(at, uses, &format!("reveal({name});"), STATE);
        }
    }

    #[test]
    fn every_form_that_opens_is_refused() {
        let uses = "use crate::path::groups::{rows, state};";
        for body in [
            "reveal_with_fuel(state, 2);",
            "assert(state(1)) by { reveal(state); }",
            "assert forall|x: int| x > 0 implies state(x) by { if x > 1 { reveal(state); } }",
            "calc! { (==) 1; { reveal(state); } 1; }",
            "assert(state(1)) by (compute);",
            "assert(1 < 2 && !state(1)) by (compute_only);",
        ] {
            refused(HELD, uses, body, STATE);
        }
        refused(HELD, uses, "reveal(rows::<int>);", "opens `rows` (");
        refused(
            HELD,
            uses,
            "assert(rows::<Seq<int>>(s)) by (compute);",
            "opens `rows` (",
        );
        let broadcast = format!(
            "{uses}\nverus! {{ broadcast proof fn b(x: int) ensures #[trigger] state(x) {{ reveal(state); }} }}"
        );
        assert_eq!(found(HELD, &broadcast).len(), 1);
        let exec = format!("{uses}\nverus! {{ fn e() {{ proof {{ reveal(state); }} }} }}");
        assert_eq!(found(HELD, &exec).len(), 1);
    }

    #[test]
    fn a_function_of_a_type_is_protected_too() {
        let uses = "use crate::path::groups::View;";
        for path in ["View::whole", "<View>::whole", "<View as Shown>::whole"] {
            refused(
                HELD,
                uses,
                &format!("reveal({path});"),
                "opens `View::whole` (",
            );
        }
        let own = "use crate::path::groups::View;\nverus! { impl View { proof fn p() { reveal(Self::whole); } } }";
        assert_eq!(found(HELD, own).len(), 1);
        let other = "pub struct Own;\nverus! { impl Own { #[verifier::opaque]\nspec fn whole(self) -> bool { true }\nproof fn p() { reveal(Self::whole); } } }";
        assert_eq!(found(HELD, other), Vec::<String>::new());
    }

    #[test]
    fn a_macro_that_reveals_is_refused() {
        let uses = "use crate::path::groups::state;";
        let own = format!("{uses}\nmacro_rules! open {{ () => {{ reveal(state) }}; }}");
        let d = found(HELD, &own);
        assert!(d.len() == 1 && d[0].contains(STATE), "{d:#?}");
        let given = "macro_rules! open { ($f:path) => { reveal($f) }; }";
        let d = found(HELD, given);
        assert!(
            d.len() == 1 && d[0].contains("opens whatever the macro is given"),
            "{d:#?}"
        );
        // A crate that cannot name the folder may have one.
        assert_eq!(found("far/src/lib.rs", given), Vec::<String>::new());
    }

    #[test]
    fn a_path_nothing_answers_to_is_refused_by_its_name() {
        refused(
            HELD,
            "",
            "reveal(state);",
            "it may be `state` (eng/src/path/groups.rs:3)",
        );
        refused(HELD, "", "reveal(T::whole);", "it may be `View::whole` (");
        passes(HELD, "", "reveal(unknown);");
        passes("far/src/lib.rs", "", "reveal(state);");
    }

    #[test]
    fn what_is_allowed_passes() {
        let uses = "use crate::path::groups::state;";
        passes("eng/src/path/user.rs", uses, "reveal(state);");
        passes(
            "eng/src/path/user.rs",
            uses,
            "assert(state(1)) by (compute);",
        );
        passes(
            "wit/src/lib.rs",
            "use eng::path::groups::state as s;",
            "reveal(s);",
        );
        // Another function of the same name: imported, by path, and the module's own beside a glob.
        passes(HELD, "use crate::other::state;", "reveal(state);");
        passes(HELD, "", "reveal(crate::other::state);");
        let own = "use crate::path::groups::*;\nverus! { #[verifier::opaque]\nspec fn state() -> bool { true }\nproof fn p() { reveal(state); } }";
        assert_eq!(found(HELD, own), Vec::<String>::new());
        // Not opaque; hidden; named without being opened; somebody's own `reveal`.
        passes(HELD, "use crate::path::groups::plain;", "reveal(plain);");
        passes(
            HELD,
            uses,
            "hide(state); assert(state(1)); assert(state(1)) by (bit_vector); x.reveal(state);",
        );
    }

    #[test]
    fn a_folder_that_holds_nothing_opaque_is_a_finding() {
        let d = found("eng/src/path/groups.rs", "pub struct View;");
        assert!(d.len() == 1 && d[0].contains("protects nothing"), "{d:#?}");
    }

    #[test]
    fn parameters_that_protect_nothing_are_refused() {
        for (inst, says) in [
            ("", "both empty"),
            ("revealed_in = [\"a/**\"]", "needs `defined_in`"),
        ] {
            let e = check_snippet("restrict_reveal", inst, &[]).unwrap_err();
            assert!(format!("{e:#}").contains(says), "{e:#}");
        }
    }
}
