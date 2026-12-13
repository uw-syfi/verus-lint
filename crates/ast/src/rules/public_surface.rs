//! `public_surface`: what a crate root (`src/lib.rs`) may export.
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
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, SurfaceItem};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "public_surface";
/// One-line summary.
pub const SUMMARY: &str =
    "a crate root exports only items matching `allow`, none matching `forbid`, no glob re-export";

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
    if p.allow.is_empty() && p.forbid.is_empty() && !p.forbid_glob {
        bail!("rule `{ID}`: set `allow`, `forbid` or `forbid_glob`");
    }
    let allow = p.allow.iter().map(|s| compile(s)).collect::<Result<_>>()?;
    let forbid = p.forbid.iter().map(|s| compile(s)).collect::<Result<_>>()?;
    Ok(Box::new(Rule { p, allow, forbid }))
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

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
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
            if self.p.forbid_glob && it.keyword == "use" && it.name.ends_with('*') {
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
}
