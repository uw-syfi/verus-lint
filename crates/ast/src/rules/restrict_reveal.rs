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
//! * a path that no function of the workspace, the standard library or vstd answers to, whatever its name: an import a macro
//!   writes, a function a macro defines, a module under another name (`#[path]`, `extern crate .. as`).
//!   Name the function by its path from its crate;
//! * a `reveal` whose path holds a macro's variable (`reveal($f)`): the macro opens whatever it is given.
//!
//! The third counts only in crates that depend on a protected function's crate; a macro counts in every crate, since the
//! crates above it can use it. `defined_in` files without any opaque spec function are a finding: the instance would
//! protect nothing.
//!
//! `assert(..) by (compute)` needs no check of its own: Verus keeps the body of an opaque function only in a module that
//! reveals it.
//!
//! **Not seen.** An open function that is not opaque (nothing needs a `reveal`); a lemma or an exported macro of a
//! `defined_in` file that itself gives the body away; a macro that is given the word `reveal` too.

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

/// What token `i` adds to the depth of generic arguments; the `>` of `->` nothing.
fn angle(toks: &[Tok], i: usize) -> i32 {
    let arrow = i > 0 && toks[i - 1].is_punct("-");
    i32::from(toks[i].is_punct("<")) - i32::from(toks[i].is_punct(">") && !arrow)
}

/// `a::b::<T>` as `a::b`: the names outside generic arguments.
fn plain(toks: &[Tok]) -> String {
    let (mut segs, mut depth) = (Vec::new(), 0i32);
    for (i, t) in toks.iter().enumerate() {
        depth += angle(toks, i);
        if depth == 0 && t.kind == TokKind::Ident {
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
        depth += angle(toks, i);
        if depth == 1 && t.is_ident("as") {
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

/// `args` up to the first `,` outside generic arguments.
fn first_argument(args: &[Tok]) -> &[Tok] {
    let mut depth = 0i32;
    let end = args.iter().enumerate().position(|(i, t)| {
        depth += angle(args, i);
        depth == 0 && t.is_punct(",")
    });
    &args[..end.unwrap_or(args.len())]
}

/// The path in every `reveal(..)` and `reveal_with_fuel(..)` of a file, macros included, with the keyword.
fn reveals(toks: &[Tok]) -> Vec<(&str, &[Tok])> {
    let mut out = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        if !(t.is_ident("reveal") || t.is_ident("reveal_with_fuel"))
            || !toks.get(i + 1).is_some_and(|n| n.is_punct("("))
            // `x.reveal(..)` and `fn reveal(..)` are somebody's own.
            || i > 0 && (toks[i - 1].is_punct(".") || toks[i - 1].is_ident("fn"))
        {
            continue;
        }
        if let Some(close) = match_delim(toks, i + 1) {
            out.push((t.text.as_str(), first_argument(&toks[i + 2..close])));
        }
    }
    out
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
    /// Nothing answers to the path; the protected function it ends in the name of, if any.
    Perhaps(Option<usize>),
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

    /// The functions that the path `T::f` or `<T as Tr>::f`, in its two readings `paths`, or a plain path names. `None`: a
    /// constant.
    fn meant(
        &self,
        f: &ParsedFile,
        module: &ModId,
        line: u32,
        paths: &[String],
    ) -> Option<Vec<usize>> {
        let mut known_type = false;
        for path in paths {
            let mut found: Vec<usize> = Vec::new();
            if let Some(rest) = path.strip_prefix("Self::") {
                found.extend(self.of_self(f, module, line, rest));
            }
            for d in self.names.path(module, path) {
                match &d {
                    Def::Fn(k) => found.push(*k),
                    Def::Const(_) => return None,
                    Def::OfType(t, n) => {
                        known_type = true;
                        let key = (self.names.unalias(*t), n.as_str());
                        found.extend(self.names.of_type.get(&key).into_iter().flatten());
                    }
                    Def::OfTrait(t, n) => {
                        found.extend(
                            self.names
                                .of_trait
                                .get(&(*t, n.as_str()))
                                .into_iter()
                                .flatten(),
                        );
                        // An impl for a type outside the workspace, or for a type parameter, is known by its trait only.
                        let outside = |k: &&usize| {
                            let g = &self.names.fns[**k];
                            !known_type
                                && !g.info.in_trait
                                && g.of_type.is_none()
                                && g.of_trait == Some(*t)
                                && g.info.name == *n
                        };
                        found.extend(self.fns.iter().filter(outside));
                    }
                    // A `reveal` can only mean a function.
                    Def::Type(_) | Def::Trait(_) | Def::Mod(_) | Def::Ext(_) => {}
                }
            }
            if !found.is_empty() {
                return Some(found);
            }
        }
        Some(Vec::new())
    }

    /// The protected function that one of `paths`, the readings of one written path at `line` of `f`, opens.
    fn opened(&self, f: &ParsedFile, module: &ModId, line: u32, paths: &[String]) -> Option<Opens> {
        let found = self.meant(f, module, line, paths)?;
        if !found.is_empty() {
            let mut hits = found.into_iter().filter(|k| self.fns.contains(k));
            return hits.next().map(Opens::Fn);
        }
        let ends = |name: &str| paths.iter().any(|p| p.rsplit("::").next() == Some(name));
        let named = |k: &&usize| {
            let g = &self.names.fns[**k];
            ends(&g.info.name) && self.names.reaches(module.0, g.module.0)
        };
        let named = self.fns.iter().filter(named).min().copied();
        let library = || paths.iter().any(|p| self.names.of_library(module, p));
        (named.is_some() || !library()).then_some(Opens::Perhaps(named))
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
        let near = f.crate_index.is_some_and(|c| self.within_reach(c));
        let mut out = Vec::new();
        for (keyword, path) in reveals(&f.tokens) {
            let Some(first) = path.first() else {
                continue;
            };
            let written: String = path.iter().map(|t| t.text.as_str()).collect();
            let shown = format!("`{keyword}({written})`");
            let mut found = |message| out.push((first.line, first.col, message));
            if has_variable(path) {
                found(format!(
                    "{shown} in a macro opens whatever the macro is given"
                ));
                continue;
            }
            if !near {
                continue;
            }
            let module = module_at(first.line);
            match self.opened(f, &module, first.line, &paths(path)) {
                Some(Opens::Fn(k)) => found(format!("{shown} opens {}", self.at(k))),
                Some(Opens::Perhaps(k)) => {
                    let which =
                        k.map_or_else(|| "a protected function".to_string(), |k| self.at(k));
                    found(format!(
                        "{shown}: no function the lint knows answers to this path, so it may be {which}"
                    ));
                }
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

    /// A crate whose library has another name than its package goes by that name in code, unless the one that depends on it renames it.
    #[test]
    fn a_crate_goes_by_the_name_of_its_library() {
        let found = |dep: &str, path: &str| {
            let user = format!("[package]\nname = \"user\"\n[dependencies]\n{dep}\n");
            let shared = "[workspace]\nmembers = [\"*\"]\n[workspace.dependencies]\nface-sdk = { path = \"face\" }\nf = { package = \"face-sdk\", path = \"face\" }\n";
            let text = proof("", &format!("reveal({path});"));
            let files = [
                ("Cargo.toml", shared),
                ("eng/Cargo.toml", "[package]\nname = \"eng\"\n"),
                ("eng/src/lib.rs", "pub mod path;\npub mod other;"),
                ("eng/src/path.rs", "pub mod groups;"),
                ("eng/src/path/groups.rs", GROUPS),
                (
                    "eng/src/other.rs",
                    "verus! {\n#[verifier::opaque]\npub open spec fn free(x: int) -> bool { true }\n}",
                ),
                (
                    "face/Cargo.toml",
                    "[package]\nname = \"face-sdk\"\n[lib]\nname = \"face\"\n[dependencies]\neng = { path = \"../eng\" }\n",
                ),
                (
                    "face/src/lib.rs",
                    "pub mod proof { pub use eng::other::free; pub use eng::path::groups::state; }",
                ),
                ("user/Cargo.toml", user.as_str()),
                (USER, text.as_str()),
            ];
            let d = check_snippet("restrict_reveal", INST, &files).unwrap();
            d.iter().map(crate::Diagnostic::render).collect::<Vec<_>>()
        };
        let plain = "face-sdk = { path = \"../face\" }";
        let renamed = "f = { package = \"face-sdk\", path = \"../face\" }";
        for (dep, name) in [
            (plain, "face"),
            ("face-sdk.workspace = true", "face"),
            (renamed, "f"),
            ("f.workspace = true", "f"),
        ] {
            let free = found(dep, &format!("{name}::proof::free"));
            assert_eq!(free, Vec::<String>::new(), "{dep}");
            let held = found(dep, &format!("{name}::proof::state"));
            assert!(
                held.len() == 1 && held[0].contains(STATE),
                "{dep}: {held:#?}"
            );
        }
        // Names that no crate has there: the package's, the library's of a crate that was renamed, and one of nothing.
        for (dep, name) in [(plain, "face_sdk"), (renamed, "face"), (plain, "gone")] {
            let d = found(dep, &format!("{name}::proof::free"));
            assert_eq!(d.len(), 1, "{dep} {name}: {d:#?}");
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
        ] {
            refused(HELD, uses, body, STATE);
        }
        for path in ["rows::<int>", "rows::<spec_fn(int, int) -> bool>"] {
            refused(HELD, uses, &format!("reveal({path});"), "opens `rows` (");
        }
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
        for path in [
            "View::whole",
            "<View>::whole",
            "<View as Shown>::whole",
            "<View<int, int> as Shown<int, int>>::whole",
        ] {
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
        // In a crate that cannot name the folder too: the folder's crate may use the macro.
        assert_eq!(found("far/src/lib.rs", given).len(), 1);
        let near = "macro_rules! open { () => { reveal($crate::path::groups::state) }; }";
        let d = found(HELD, near);
        assert!(d.len() == 1 && d[0].contains(STATE), "{d:#?}");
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
        refused(
            HELD,
            "",
            "reveal(unknown);",
            "it may be a protected function",
        );
        // vstd's own pass, by the prelude, an import or a path.
        for (uses, body) in [
            (
                "use vstd::prelude::*;",
                "reveal_with_fuel(Seq::filter, 2); reveal(Seq::<int>::flatten);",
            ),
            ("use vstd::seq::Seq as S;", "reveal(S::filter);"),
            ("", "reveal(vstd::seq::Seq::filter);"),
        ] {
            passes(HELD, uses, body);
        }
        passes("far/src/lib.rs", "", "reveal(state);");
    }

    /// Each opens the function in Verus, and a module, a type or a private function of the name stands beside the glob.
    #[test]
    fn what_shares_the_name_hides_nothing() {
        let glob = "use crate::path::groups::*;";
        for beside in [
            "mod state {}",
            "type state = int;",
            "struct state { x: int }",
            "trait state {}",
        ] {
            refused(
                HELD,
                &format!("{glob}\n{beside}"),
                "reveal(state);",
                "`state` (eng/src/path/groups.rs:3)",
            );
        }
        let near = "mod near { pub mod state {} }\nmod own { spec fn state() -> bool { true } pub(self) open spec fn rows() -> bool { true } }\n\
            mod far { pub use crate::path::groups::*; }\nuse near::*;\nuse own::*;\nuse far::*;";
        refused(HELD, near, "reveal(state);", STATE);
        refused(HELD, near, "reveal(rows);", "opens `rows` (");
        // A module's own function hides what its glob brings in.
        let hides = "mod far { pub use crate::path::groups::*; pub open spec fn state() -> bool { true } }\nuse far::*;";
        passes(HELD, hides, "reveal(state);");
    }

    #[test]
    fn a_path_the_lint_cannot_follow_is_refused() {
        let may = "no function the lint knows answers to this path";
        for (at, uses, name) in [
            (
                HELD,
                "extern crate self as me;\nuse me::path::groups::state as zz;",
                "zz",
            ),
            (
                HELD,
                "macro_rules! u { () => { use crate::path::groups::state as zz; } }\nu!();",
                "zz",
            ),
            (
                HELD,
                "#[path = \"path/groups.rs\"]\nmod facts;\nuse facts::state as zz;",
                "zz",
            ),
            (
                USER,
                "extern crate eng as e;\nuse e::path::groups::state as zz;",
                "zz",
            ),
            ("user/tests/it.rs", "mod common;\nuse common::zz;", "zz"),
            ("user/tests/it.rs", "mod common;", "common::state"),
        ] {
            refused(at, uses, &format!("reveal({name});"), may);
        }
    }

    #[test]
    fn an_impl_in_the_folder_is_protected() {
        let look = "verus! {\npub trait Look { spec fn seen(self) -> bool; }\npub struct View;\n\
            impl Look for View { #[verifier::opaque]\nopen spec fn seen(self) -> bool { true } }\n\
            impl Look for Seq<int> { #[verifier::opaque]\nopen spec fn seen(self) -> bool { true } }\n}";
        let own = "use crate::path::user::*;\nstruct Own;\nverus! { impl Look for Own { #[verifier::opaque]\nopen spec fn seen(self) -> bool { true } } }";
        for (path, hit) in [
            ("<View as Look>::seen", true),
            ("View::seen", true),
            ("<Seq<int> as Look>::seen", true),
            ("Seq::<int>::seen", true),
            ("<Own as Look>::seen", false),
            ("Own::seen", false),
        ] {
            let files = [
                ("eng/Cargo.toml", "[package]\nname = \"eng\"\n"),
                ("eng/src/lib.rs", "pub mod path;\npub mod held;"),
                ("eng/src/path/user.rs", look),
                (HELD, &proof(own, &format!("reveal({path});"))),
            ];
            let d = check_snippet("restrict_reveal", INST, &files).unwrap();
            assert_eq!(d.len(), usize::from(hit), "{path}: {d:#?}");
        }
    }

    #[test]
    fn what_is_allowed_passes() {
        let uses = "use crate::path::groups::state;";
        passes("eng/src/path/user.rs", uses, "reveal(state);");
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
