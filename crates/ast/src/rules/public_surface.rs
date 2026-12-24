//! `public_surface`: what a crate root (`src/lib.rs`) may export, and what no list of its public items would show.
//!
//! Each top-level `pub` item of an included crate root (`pub mod`, `pub fn`, `pub struct`, ...,
//! and each path a `pub use` re-exports, groups expanded) is matched against surface patterns.
//! `pub(crate)` and private items are not exported and never judged. Items of a top-level
//! `verus! { }` body count.
//!
//! A surface pattern is `<keyword> <path>`: the keyword is `mod`, `fn`, `struct`, `enum`,
//! `union`, `type`, `trait`, `const`, `static`, `use` or `*` (any); the path's segments are split
//! on `::`, a `*` inside a segment matches any characters, and a `**` segment matches any number of
//! segments, none included. An item's path is its name; a `pub use` path is the path it imports
//! (`spec::QwenSpec`), and a renamed one (`pub use a::B as C`) also matches as `a::C`.
//!
//! * `allow`: when set, every exported item matches one of these patterns
//!   (`["use spec::*Spec"]`: the crate exports only its spec types).
//! * `forbid`: no exported item matches one of these (`["mod *"]`: no public modules;
//!   `["use **::RawHandle"]`: a sealed type is never re-exported).
//! * `forbid_glob`: no `pub use ..::*` (default false).
//! * `whole_crate`: with `forbid_glob`, no `pub use ..::*` in any file, module or macro of the crate, whatever it names:
//!   a glob of another crate gives out every name that crate adds later, and one of an own module may pass such a glob on.
//!   A `pub use` or a `$vis use` whose path a macro variable writes is a finding, since it may be one. `pub(..) use` is not
//!   an export. Not seen: a `pub use` that a macro of another crate writes.
//! * `manifest_key`: judge only the crates whose `Cargo.toml` sets this key of `[package]` (dotted:
//!   `metadata.acme.facade`) to anything but `false`. A key that no crate sets is a finding.
//! * `listed_impls`: a check that reads a crate's public items from rustdoc's JSON misses the impls rustdoc leaves out.
//!   Every `impl Trait for Type` in the included files, in a macro body or argument too, is one whose header shows that
//!   rustdoc lists it: the trait is this crate's; or the type is `T`, `&T`, `Box<T>`, `Pin<T>` or `&Box<T>` (`T` a struct,
//!   enum or union this crate declares, with any `&` inside the `Box`); or `T` or `&T` is an argument of the trait. Every
//!   other impl is a finding: `Box<Box<T>>`, `&&T`, `Pin<Box<T>>`, `Add<Box<T>> for u8`, `dyn OwnTrait`, and a type
//!   whose name is an alias, a rename or a macro variable, which nothing here resolves. Not seen: an own trait or an
//!   argument that rustdoc hides because it is private, and an impl that a macro of another crate or a derive writes.
//! * `help`: what to do instead.
//!
//! ```toml
//! [ast.rules.models-export-spec-only]
//! kind = "public_surface"
//! include = ["models/*/src/lib.rs"]
//! allow = ["use spec::*Spec"]
//!
//! [ast.rules.facade-exports]
//! kind = "public_surface"
//! include = ["runtime/src/lib.rs"]
//! forbid_glob = true
//! forbid = ["use **::RawHandle"]
//!
//! [ast.rules.facade-no-glob]
//! kind = "public_surface"
//! manifest_key = "metadata.acme.facade"
//! forbid_glob = true
//! whole_crate = true
//!
//! [ast.rules.impls-in-rustdoc]
//! kind = "public_surface"
//! listed_impls = true
//! ```

mod impls;

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, SurfaceItem, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::BTreeSet;
use std::sync::OnceLock;

/// Rule id.
pub const ID: &str = "public_surface";
/// One-line summary.
pub const SUMMARY: &str = "a crate root exports only items matching `allow`, none matching `forbid`, no glob re-export; \
     every trait impl is one rustdoc lists (`listed_impls`)";

const KEYWORDS: [&str; 11] = [
    "*", "mod", "fn", "struct", "enum", "union", "type", "trait", "const", "static", "use",
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    allow: Vec<String>,
    #[serde(default)]
    forbid: Vec<String>,
    #[serde(default)]
    forbid_glob: bool,
    #[serde(default)]
    whole_crate: bool,
    manifest_key: Option<String>,
    #[serde(default)]
    listed_impls: bool,
    help: Option<String>,
}

/// A compiled surface pattern.
struct Pat {
    text: String,
    keyword: String,
    segs: Vec<String>,
}

struct Rule {
    p: Params,
    allow: Vec<Pat>,
    forbid: Vec<Pat>,
    /// The crates `manifest_key` picks, by index (computed once per run).
    picked: OnceLock<BTreeSet<usize>>,
}

fn compile(text: &str) -> Result<Pat> {
    let Some((kw, path)) = text.trim().split_once(char::is_whitespace) else {
        bail!("rule `{ID}`: pattern `{text}` is not `<keyword> <path>`");
    };
    if !KEYWORDS.contains(&kw) {
        bail!("rule `{ID}`: pattern `{text}`: unknown keyword `{kw}` (one of {KEYWORDS:?})");
    }
    Ok(Pat {
        text: text.to_string(),
        keyword: kw.to_string(),
        segs: path.trim().split("::").map(str::to_string).collect(),
    })
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or a pattern that is not `<keyword> <path>`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.allow.is_empty() && p.forbid.is_empty() && !p.forbid_glob && !p.listed_impls {
        bail!("rule `{ID}`: set `allow`, `forbid`, `forbid_glob` or `listed_impls`");
    }
    if p.whole_crate && !p.forbid_glob {
        bail!("rule `{ID}`: `whole_crate` widens `forbid_glob`: set it too");
    }
    let allow = p.allow.iter().map(|s| compile(s)).collect::<Result<_>>()?;
    let forbid = p.forbid.iter().map(|s| compile(s)).collect::<Result<_>>()?;
    Ok(Box::new(Rule {
        p,
        allow,
        forbid,
        picked: OnceLock::new(),
    }))
}

/// Does one path segment match a segment pattern (`*` any characters)?
fn seg_matches(seg: &str, pat: &str) -> bool {
    let parts: Vec<&str> = pat.split('*').collect();
    if parts.len() == 1 {
        return seg == pat;
    }
    let (first, last) = (parts[0], parts[parts.len() - 1]);
    if !seg.starts_with(first) || seg.len() < first.len() + last.len() || !seg.ends_with(last) {
        return false;
    }
    let mut rest = &seg[first.len()..seg.len() - last.len()];
    for mid in &parts[1..parts.len() - 1] {
        match rest.find(mid) {
            Some(i) => rest = &rest[i + mid.len()..],
            None => return false,
        }
    }
    true
}

/// Do path segments match pattern segments (`**` any number of segments)?
fn path_matches(segs: &[&str], pats: &[String]) -> bool {
    match pats.split_first() {
        None => segs.is_empty(),
        Some((p, rest)) if p == "**" => (0..=segs.len()).any(|k| path_matches(&segs[k..], rest)),
        Some((p, rest)) => segs
            .split_first()
            .is_some_and(|(s, tail)| seg_matches(s, p) && path_matches(tail, rest)),
    }
}

impl Pat {
    fn matches(&self, item: &SurfaceItem) -> bool {
        if self.keyword != "*" && self.keyword != item.keyword {
            return false;
        }
        let segs: Vec<&str> = item.name.split("::").collect();
        if path_matches(&segs, &self.segs) {
            return true;
        }
        item.rename.as_deref().is_some_and(|r| {
            let mut renamed = segs.clone();
            if let Some(last) = renamed.last_mut() {
                *last = r;
            }
            path_matches(&renamed, &self.segs)
        })
    }
}

fn is_root(f: &ParsedFile, ctx: &WorkspaceCtx<'_>) -> bool {
    ctx.crate_of(f).is_some_and(|c| {
        let root = if c.dir.is_empty() {
            "src/lib.rs".to_string()
        } else {
            format!("{}/src/lib.rs", c.dir)
        };
        f.path == root
    })
}

/// The `pub use` at token `i` (its `use`) that is a glob, or whose path a macro variable writes: why it is refused.
fn glob_export(toks: &[Tok], i: usize) -> Option<&'static str> {
    let end = (i..toks.len())
        .find(|&j| toks[j].text == ";" || toks[j].kind == TokKind::Close && toks[j].text != "}");
    let tree = &toks[i + 1..end.unwrap_or(toks.len())];
    // `impl Trait + use<'a>` captures lifetimes; `broadcast use` imports no name.
    let first = tree.first()?;
    let before = i.checked_sub(1).map(|j| &toks[j])?;
    if first.text == "<" || before.is_ident("broadcast") {
        return None;
    }
    let var = |t: &Tok| t.is_punct("$");
    let macro_vis = i >= 2 && var(&toks[i - 2]) || matches!(before.text.as_str(), "?" | "*");
    if !before.is_ident("pub") && !macro_vis {
        return None;
    }
    let unread = tree
        .iter()
        .zip(tree.iter().skip(1))
        .any(|(a, b)| var(a) && !b.is_ident("crate"));
    if unread {
        Some("a macro variable writes its path, so it may be a glob")
    } else {
        tree.iter()
            .any(|t| t.is_punct("*"))
            .then_some("a glob re-export")
    }
}

impl Rule {
    /// `manifest_key` picks the file's crate, or is not set.
    fn picks(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>) -> bool {
        self.p.manifest_key.is_none()
            || f.crate_index.is_some_and(|c| self.picked(ctx).contains(&c))
    }

    fn picked(&self, ctx: &WorkspaceCtx<'_>) -> &BTreeSet<usize> {
        self.picked.get_or_init(|| {
            let key = self.p.manifest_key.as_deref().unwrap_or_default();
            let sets = |dir: &str| {
                let at = if dir.is_empty() {
                    "Cargo.toml".into()
                } else {
                    format!("{dir}/Cargo.toml")
                };
                let doc: toml::Table = toml::from_str(&ctx.read(&at)?).ok()?;
                let v = key
                    .split('.')
                    .try_fold(doc.get("package")?, |v, k| v.get(k))?;
                (v.as_bool() != Some(false)).then_some(())
            };
            let crates = ctx.crates().iter().enumerate();
            crates
                .filter(|(_, c)| sets(&c.dir).is_some())
                .map(|(i, _)| i)
                .collect()
        })
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        if self.p.manifest_key.is_some() {
            Scope::Workspace
        } else if self.p.listed_impls {
            Scope::Crate
        } else {
            Scope::File
        }
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if let Some(key) = &self.p.manifest_key
            && self.picked(ctx).is_empty()
        {
            out.push(
                Diagnostic::at(
                    "Cargo.toml",
                    1,
                    1,
                    format!("no crate sets `package.{key}`, so rule `{ID}` judges none"),
                )
                .help("write `manifest_key` as the crates' manifests do, or remove the rule"),
            );
        }
        if !self.p.listed_impls {
            return;
        }
        for (i, c) in ctx.crates().iter().enumerate() {
            if self.p.manifest_key.is_some() && !self.picked(ctx).contains(&i) {
                continue;
            }
            let names = OnceLock::new();
            for f in ctx.crate_files(c) {
                for h in impls::headers(f) {
                    if h.listed(f, names.get_or_init(|| impls::Names::of(ctx, c))) {
                        continue;
                    }
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            h.at.line,
                            h.at.col,
                            format!(
                                "`{}`: nothing in this header shows that rustdoc's JSON lists the impl, so a check that \
                                 reads the public items of `{}` there would miss it",
                                h.shown(),
                                c.name
                            ),
                        )
                        .help(self.p.help.as_deref().unwrap_or(
                            "write it for a struct or enum this crate declares, by its own name, behind at most one `&`, \
                             `Box` or `Pin`",
                        )),
                    );
                }
            }
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if !self.picks(f, ctx) {
            return;
        }
        if self.p.whole_crate {
            for &i in f.positions("use") {
                if let Some(why) = glob_export(&f.tokens, i) {
                    let krate = ctx.crate_of(f).map_or("", |c| c.name.as_str());
                    let t = &f.tokens[i];
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!("`pub use` in `{krate}`: {why}"),
                        )
                        .help(
                            self.p
                                .help
                                .as_deref()
                                .unwrap_or("re-export each item by its name"),
                        ),
                    );
                }
            }
        }
        if !is_root(f, ctx) {
            return;
        }
        let krate = ctx.crate_of(f).map_or("", |c| c.name.as_str());
        let help = self.p.help.as_deref().unwrap_or(
            "keep the item private or `pub(crate)`, or export it from the crate that owns it",
        );
        for it in f.surface.iter().filter(|i| i.public) {
            let shown = it.rename.as_ref().map_or_else(
                || format!("pub {} {}", it.keyword, it.name),
                |r| format!("pub {} {} as {r}", it.keyword, it.name),
            );
            let mut why = Vec::new();
            if self.p.forbid_glob
                && !self.p.whole_crate
                && it.keyword == "use"
                && it.name.ends_with('*')
            {
                why.push("a glob re-export".to_string());
            }
            if let Some(p) = self.forbid.iter().find(|p| p.matches(it)) {
                why.push(format!("forbidden by `{}`", p.text));
            }
            if !self.allow.is_empty() && !self.allow.iter().any(|p| p.matches(it)) {
                why.push(format!(
                    "not in the allowed surface ({})",
                    self.p.allow.join(", ")
                ));
            }
            for w in why {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        it.line,
                        it.col,
                        format!("`{shown}` in the public surface of `{krate}`: {w}"),
                    )
                    .help(help),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{path_matches, seg_matches};
    use crate::check_snippet;

    #[test]
    fn matcher() {
        assert!(seg_matches("QwenSpec", "*Spec"));
        assert!(!seg_matches("QwenSpecs", "*Spec"));
        assert!(seg_matches("a_b_c", "a*c"));
        assert!(seg_matches("abc", "a*b*c"));
        assert!(!seg_matches("ac", "a*b*c"));
        let p = |s: &str| s.split("::").map(str::to_string).collect::<Vec<_>>();
        assert!(path_matches(&["x", "y", "Raw"], &p("**::Raw")));
        assert!(path_matches(&["Raw"], &p("**::Raw")));
        assert!(path_matches(&["a", "Raw", "f"], &p("**::Raw::**")));
        assert!(!path_matches(&["a", "Rawer"], &p("**::Raw")));
    }

    #[test]
    fn forbid_pub_mod_and_allow_only_spec_reexports() {
        let lib = "pub mod hidden;\nmod private;\npub(crate) mod inner;\npub use spec::QwenSpec;\n\
                   pub use spec::{LlamaSpec, Dims};\npub fn build() {}\nverus! { pub struct S; }\nuse other::Thing;\n";
        let files = [
            ("models/qwen/Cargo.toml", "[package]\nname = \"qwen\""),
            ("models/qwen/src/lib.rs", lib),
            ("models/qwen/src/other.rs", "pub mod deep;\n"),
        ];
        let d = check_snippet("public_surface", "forbid = [\"mod *\"]", &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| (d.line, d.message.clone())).collect();
        assert_eq!(got.len(), 1, "{got:#?}");
        assert!(
            got[0]
                .1
                .contains("`pub mod hidden` in the public surface of `qwen`"),
            "{got:#?}"
        );
        let d = check_snippet("public_surface", "allow = [\"use spec::*Spec\"]", &files).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 5, 6, 7], "{d:#?}");
    }

    /// Ported from coral's `published-api-allowlist` check: a published facade has no glob
    /// re-export and re-exports no sealed type, under any path or rename.
    #[test]
    fn facade_forbids_globs_and_sealed_names() {
        let inst = "forbid_glob = true\nforbid = [\"use **::DeviceDomain::**\", \"use **::LiveCudaFfi::**\"]";
        let clean = "// Never export DeviceDomain\nuse internal::DeviceDomain;\npub use internal::DevMem;\n\
                     pub use cuda_ffi::{DeviceBuffer, Runtime};\n";
        let d = check_snippet(
            "public_surface",
            inst,
            &[("core/runtime/src/lib.rs", clean)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        let bad = "pub use internal::*;\npub use internal::{DevMem, DeviceDomain};\npub use cuda_ffi::LiveCudaFfi;\n\
                   pub use x::Y as DeviceDomain;\npub use a::DeviceDomain::new;\n";
        let d = check_snippet("public_surface", inst, &[("core/runtime/src/lib.rs", bad)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 3, 4, 5], "{d:#?}");
        assert!(d[0].message.contains("a glob re-export"), "{d:#?}");
        // Only the crate root is judged.
        let d = check_snippet(
            "public_surface",
            inst,
            &[
                ("core/runtime/src/lib.rs", "mod m;\n"),
                ("core/runtime/src/m.rs", bad),
            ],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        assert!(check_snippet("public_surface", "forbid = [\"module x\"]", &[]).is_err());
        assert!(check_snippet("public_surface", "", &[]).is_err());
    }

    /// `(path, line)` of each finding of an instance over `files`.
    fn at(inst: &str, files: &[(&str, &str)]) -> Vec<(String, u32)> {
        let d = check_snippet("public_surface", inst, files).unwrap();
        d.into_iter()
            .map(|d| (d.file.unwrap_or_default(), d.line))
            .collect()
    }

    /// The headers, one a line, that `listed_impls` refuses in a crate that declares `T`, `E`, `Gen` and `Own`.
    fn refused(headers: &[&str]) -> Vec<String> {
        let mut src = String::from(
            "struct T; enum E { A } struct Gen<X>(X); trait Own {} mod m; type Alias = T; use a::T as Renamed; use dep::Theirs;\n",
        );
        for h in headers {
            src += h;
            src += " {}\n";
        }
        let files = [
            ("a/src/lib.rs", src.as_str()),
            (
                "a/src/m.rs",
                "pub struct Theirs; pub struct Deep; struct Alias2; trait Far {}",
            ),
        ];
        at("listed_impls = true", &files)
            .into_iter()
            .map(|(p, l)| {
                assert_eq!(p, "a/src/lib.rs");
                headers[l as usize - 2].to_string()
            })
            .collect()
    }

    #[test]
    fn an_impl_rustdoc_lists_passes() {
        let ok = [
            "impl From<u8> for T",
            "impl From<u8> for E",
            "impl<X: Fn(u8) -> u8, const N: usize> From<[X; N]> for Gen<X>",
            "impl From<u8> for &T",
            "impl<'a> From<u8> for &'a mut T",
            "impl From<u8> for Box<T>",
            "impl From<u8> for std::pin::Pin<&'static mut T>",
            "impl From<u8> for &Box<T>",
            "impl From<u8> for Box<&&T>",
            "impl From<u8> for (T)",
            "impl From<Box<Box<T>>> for T",
            "unsafe impl Send for crate::m::Deep",
            "impl From<u8> for m::Theirs",
            "impl Add<T> for u8",
            "impl<'a> Add<&'a &'a T> for Vec<T>",
            "impl Add<T> for Box<Box<T>>",
            // A trait of this crate is listed for any type.
            "impl Own for &&T",
            "impl Own for dyn Fn(u8) -> u8",
            "impl<A: Own, B: Own> Own for (A, B)",
            "impl m::Far for Box<Box<T>>",
            // No trait impl.
            "impl T",
            "impl<X> Gen<X>",
            "impl !Send for Box<Box<T>>",
            "fn f(x: impl From<Box<Box<T>>>) -> impl for<'a> Fn(&'a T)",
        ];
        assert_eq!(refused(&ok), Vec::<String>::new());
    }

    #[test]
    fn an_impl_rustdoc_leaves_out_or_that_cannot_be_settled_is_refused() {
        let bad = [
            "impl From<u8> for Box<Box<T>>",
            "impl From<u8> for std::pin::Pin<Box<T>>",
            "impl From<u8> for Pin<Pin<T>>",
            "impl<'a> From<u8> for &'a &'a T",
            "impl From<u8> for &mut &T",
            "impl From<u8> for &(&T)",
            "impl From<u8> for &Box<Box<T>>",
            "impl From<u8> for Box<&Box<T>>",
            "impl Add<Box<T>> for u8",
            "impl Add<&Box<T>> for Vec<T>",
            "impl Add<(T, u8)> for Box<Box<T>>",
            "impl AsRef<u8> for dyn Own",
            "impl From<u8> for Box<dyn Own>",
            "impl From<u8> for <T as Own>::Out",
            // Names that stand for something else, or that this crate does not declare.
            "impl From<u8> for Alias",
            "impl From<u8> for Box<Alias>",
            "impl From<u8> for Renamed",
            "impl Add<Box<T>> for Theirs",
            "impl From<u8> for dep::T",
            "impl From<u8> for ::dep::T",
            "impl dep::Own for &&T",
        ];
        assert_eq!(refused(&bad), bad);
    }

    #[test]
    fn listed_impls_reads_macros_and_every_module() {
        let lib = "verus! { pub struct T; }\nmacro_rules! m { ($t:ty) => { impl From<u8> for $t {} } }\n\
                   macro_rules! n { ($($x:tt)*) => { impl From<u8> for Box<Box<$crate::T>> {} } }\n\
                   p! { impl From<u8> for Box<Box<T>> {} }\n\
                   fn f() { impl From<u8> for &&T {} }\nverus! { impl From<u8> for Pin<Box<T>> {} }\n\
                   macro_rules! ok { () => { impl From<u8> for $crate::T {} struct Made; impl From<u8> for Made {} } }\n\
                   #[cfg(test)]\nmod t { impl From<u8> for &&T {} }\n";
        let got: Vec<_> = at("listed_impls = true", &[("a/src/lib.rs", lib)])
            .into_iter()
            .map(|(_, l)| l)
            .collect();
        assert_eq!(got, [2, 3, 4, 5, 6]);
        let d = check_snippet(
            "public_surface",
            "listed_impls = true",
            &[(
                "a/src/lib.rs",
                "struct T;\nimpl<'a> From<&'a [u8]> for Box<Box<T>> {}\n",
            )],
        )
        .unwrap();
        assert!(
            d[0].message
                .starts_with("`impl From<&'a [u8]> for Box<Box<T>>`: nothing in this header"),
            "{d:#?}"
        );
    }

    #[test]
    fn whole_crate_refuses_every_exported_glob_of_the_crates_the_manifest_key_picks() {
        let inst = "manifest_key = \"metadata.x.facade\"\nforbid_glob = true\nwhole_crate = true";
        let facade = "[package]\nname = \"f\"\n[package.metadata.x]\nfacade = true\n";
        let off = "[package]\nname = \"g\"\n[package.metadata.x]\nfacade = false\n";
        let root = "pub use dep::*;\nuse dep::*;\npub(crate) use dep::*;\npub use dep::{A, b::{C as D}};\npub(in crate::m) use dep::*;\n\
                    verus! {\nbroadcast use dep::g;\npub mod q { pub use {crate::m::*, dep::A}; } }\n";
        let m = "macro_rules! a { ($p:path, $v:vis) => {\npub use $p;\n$v use dep::*;\n$v use dep::A;\npub use $crate::m::A;\npub use $crate::m::*; } }\n\
                 z! {\npub use dep::*;\n}\nfn f() -> impl Fn() + use<> {}\n";
        let files = [
            ("f/Cargo.toml", facade),
            ("f/src/lib.rs", root),
            ("f/src/m.rs", m),
            ("g/Cargo.toml", off),
            ("g/src/lib.rs", root),
            ("h/Cargo.toml", "[package]\nname = \"h\"\n"),
            ("h/src/lib.rs", root),
        ];
        let want: Vec<(String, u32)> = [
            ("lib", 1),
            ("lib", 8),
            ("m", 2),
            ("m", 3),
            ("m", 6),
            ("m", 8),
        ]
        .iter()
        .map(|(f, l)| (format!("f/src/{f}.rs"), *l))
        .collect();
        assert_eq!(at(inst, &files), want);
        // A key no crate sets judges nothing, and says so.
        assert_eq!(at(inst, &files[3..]), [("Cargo.toml".to_string(), 1)]);
        assert!(check_snippet("public_surface", "whole_crate = true", &[]).is_err());
        assert!(
            check_snippet(
                "public_surface",
                "whole_crate = true\nlisted_impls = true",
                &[]
            )
            .is_err()
        );
    }
}
