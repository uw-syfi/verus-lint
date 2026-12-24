//! `ghost_cfg_allowlist`: the Verus-only cfg flags appear only in the few shapes that keep the
//! verified code and the shipped code the same.
//!
//! `cargo verus` sets `verus_keep_ghost` (and `verus_keep_ghost_body`); plain `cargo build` does
//! not. Any code that selects on the flag can make the verifier and the binary see different
//! programs, so every occurrence of a `flags` identifier must sit in one of these shapes:
//!
//! 1. a ghost-only import: `#[cfg(verus_keep_ghost)]` (or `cfg(all(verus_keep_ghost, <guard>))`,
//!    `cfg(any(verus_keep_ghost, <feature>))`) on a `use` / `pub use` / `pub(..) use` item, with
//!    only `allow(..)`, `expect(..)`, `doc(..)` or allow-only `cfg_attr` attributes in between;
//! 2. a lint relaxation: `#[cfg_attr(verus_keep_ghost, allow(..))]` or
//!    `#[cfg_attr(not(verus_keep_ghost), allow(..), ..)]`, inner or outer, where the `allow`s name
//!    no flag;
//! 3. a planted-control guard: `#[cfg(all(<feature>, not(verus_keep_ghost)))]` directly on
//!    `::core::compile_error!(..)` (the fully qualified path, which no macro can shadow), where
//!    `<feature>` is `feature = "<f>"` or `any(feature = "<f>", ..)`.
//!
//! A `<feature>` names one of `guard_features` (`*` at either end matches any prefix or suffix), alone or with one
//! more cfg that only narrows it: `all(feature = "<f>", <name> = "..")`, how a planted control named by a compiler
//! cfg is written (rule `paired_cfg`);
//! a `<guard>` is a `<feature>` or `not(<feature>)`. A flag inside a macro body (other than
//! `verus!` and `compile_error!`), in `cfg!`, or in any other attribute is refused. A file may not
//! shadow the unshadowable macros (`unshadowable`, default `compile_error`) with `macro_rules!`
//! or a `use .. as` rename.
//!
//! ```toml
//! [ast.rules.ghost-cfg]
//! kind = "ghost_cfg_allowlist"
//! tests = true
//! guard_features = ["mut-*", "mutant"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::rules::forbid_type_pattern::name_matches;
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "ghost_cfg_allowlist";
/// One-line summary.
pub const SUMMARY: &str =
    "Verus-only cfg flags only on ghost imports, lint relaxations and planted-control guards";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("guard_features", NameKind::Feature)];

fn default_flags() -> Vec<String> {
    vec!["verus_keep_ghost".into(), "verus_keep_ghost_body".into()]
}

fn default_unshadowable() -> Vec<String> {
    vec!["compile_error".into()]
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_flags")]
    flags: Vec<String>,
    #[serde(default)]
    guard_features: Vec<String>,
    #[serde(default = "default_unshadowable")]
    unshadowable: Vec<String>,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.flags.is_empty() {
        anyhow::bail!("rule `{ID}`: `flags` is empty");
    }
    Ok(Box::new(Rule(p)))
}

fn ident(t: &Tok, s: &str) -> bool {
    t.kind == TokKind::Ident && t.text == s
}

fn text(t: &Tok, s: &str) -> bool {
    t.text == s
}

const fn is_open(t: &Tok) -> bool {
    matches!(t.kind, TokKind::Open)
}

const fn is_close(t: &Tok) -> bool {
    matches!(t.kind, TokKind::Close)
}

/// Index of the delimiter closing the group opened at `start`, or `None`.
fn match_delim(toks: &[Tok], start: usize) -> Option<usize> {
    if start >= toks.len() || !is_open(&toks[start]) {
        return None;
    }
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(start) {
        if is_open(t) {
            depth += 1;
        } else if is_close(t) {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// Split on top-level commas, a trailing comma allowed; `None` on an empty part.
fn split_top_commas(toks: &[Tok]) -> Option<Vec<&[Tok]>> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0;
    for (i, t) in toks.iter().enumerate() {
        if is_open(t) {
            depth += 1;
        } else if is_close(t) {
            depth = depth.checked_sub(1)?;
        } else if depth == 0 && text(t, ",") {
            if i == start {
                return None;
            }
            parts.push(&toks[start..i]);
            start = i + 1;
        }
    }
    if depth != 0 {
        return None;
    }
    if start < toks.len() {
        parts.push(&toks[start..]);
    }
    Some(parts)
}

impl Rule {
    /// The flag the allowed shapes test: the first of `flags` (`verus_keep_ghost`). The others
    /// (`verus_keep_ghost_body`) have no allowed shape.
    fn ghost(&self) -> &str {
        &self.0.flags[0]
    }

    /// A [`Self::is_guard_feature`], or `all(<it>, <name> = "..")`: true only in a build with that feature.
    fn is_feature(&self, toks: &[Tok]) -> bool {
        let n = toks.len();
        let pair = n >= 9
            && ident(&toks[0], "all")
            && text(&toks[1], "(")
            && text(&toks[n - 1], ")")
            && split_top_commas(&toks[2..n - 1]).is_some_and(|a| match a.as_slice() {
                [guard, [name, eq, value]] => {
                    self.is_guard_feature(guard)
                        && name.kind == TokKind::Ident
                        && !name.is_ident("feature")
                        && !self.0.flags.iter().any(|f| name.is_ident(f))
                        && text(eq, "=")
                        && value.str_value().is_some()
                }
                _ => false,
            });
        pair || self.is_guard_feature(toks)
    }

    /// `feature = "<f>"` with `<f>` in `guard_features`.
    fn is_guard_feature(&self, toks: &[Tok]) -> bool {
        toks.len() == 3
            && ident(&toks[0], "feature")
            && text(&toks[1], "=")
            && toks[2]
                .str_value()
                .is_some_and(|v| self.0.guard_features.iter().any(|g| name_matches(v, g)))
    }

    /// `<feature>` or `any(<feature>, ..)`.
    fn is_feature_or_any(&self, toks: &[Tok]) -> bool {
        if self.is_feature(toks) {
            return true;
        }
        if toks.len() >= 5
            && ident(&toks[0], "any")
            && text(&toks[1], "(")
            && text(&toks[toks.len() - 1], ")")
        {
            return split_top_commas(&toks[2..toks.len() - 1])
                .is_some_and(|a| !a.is_empty() && a.iter().all(|x| self.is_feature(x)));
        }
        false
    }

    /// `<feature>` or `not(<feature>)`.
    fn is_guard(&self, toks: &[Tok]) -> bool {
        if self.is_feature(toks) {
            return true;
        }
        toks.len() >= 5
            && ident(&toks[0], "not")
            && text(&toks[1], "(")
            && text(&toks[toks.len() - 1], ")")
            && self.is_feature(&toks[2..toks.len() - 1])
    }

    /// Offset of the flag in `cfg_attr([not(]FLAG[)], allow(..)[, allow(..)]*)`.
    fn cfg_attr_allow_offset(&self, inner: &[Tok]) -> Option<usize> {
        let g = self.ghost();
        let n = inner.len();
        let (prefix, off) = if n >= 11
            && ident(&inner[0], "cfg_attr")
            && text(&inner[1], "(")
            && ident(&inner[2], "not")
            && text(&inner[3], "(")
            && ident(&inner[4], g)
            && text(&inner[5], ")")
            && text(&inner[6], ",")
        {
            (7, 4)
        } else if n >= 8
            && ident(&inner[0], "cfg_attr")
            && text(&inner[1], "(")
            && ident(&inner[2], g)
            && text(&inner[3], ",")
        {
            (4, 2)
        } else {
            return None;
        };
        if !text(&inner[n - 1], ")") {
            return None;
        }
        let end = n - 1;
        let mut i = prefix;
        let mut found = false;
        while i < end {
            if !ident(&inner[i], "allow") || i + 1 >= end || !text(&inner[i + 1], "(") {
                return None;
            }
            let close = match_delim(inner, i + 1).filter(|&c| c < end)?;
            if inner[i + 2..close]
                .iter()
                .any(|t| text(t, "#") || self.0.flags.iter().any(|f| t.is_ident(f)))
            {
                return None;
            }
            found = true;
            i = close + 1;
            if i < end {
                if !text(&inner[i], ",") {
                    return None;
                }
                i += 1;
            }
        }
        found.then_some(off)
    }

    /// Offset of the flag in an allowed ghost-import `cfg(..)`.
    fn ghost_import_offset(&self, inner: &[Tok]) -> Option<usize> {
        let g = self.ghost();
        let n = inner.len();
        if n == 4
            && ident(&inner[0], "cfg")
            && text(&inner[1], "(")
            && ident(&inner[2], g)
            && text(&inner[3], ")")
        {
            return Some(2);
        }
        if n < 7 || !ident(&inner[0], "cfg") || !text(&inner[1], "(") || !text(&inner[n - 1], ")") {
            return None;
        }
        let all = ident(&inner[2], "all");
        if !(all || ident(&inner[2], "any")) || !text(&inner[3], "(") || !text(&inner[n - 2], ")") {
            return None;
        }
        let args = split_top_commas(&inner[4..n - 2])?;
        let [a0, a1] = args.as_slice() else {
            return None;
        };
        let is_flag = |a: &[Tok]| a.len() == 1 && ident(&a[0], g);
        let (other, at) = if is_flag(a0) {
            (*a1, 4)
        } else if is_flag(a1) {
            (*a0, 4 + a0.len() + 1)
        } else {
            return None;
        };
        let ok = if all {
            self.is_guard(other)
        } else {
            self.is_feature(other)
        };
        ok.then_some(at)
    }

    /// Offset of the flag in `cfg(all(<feature>, not(FLAG)))`.
    fn planted_control_offset(&self, inner: &[Tok]) -> Option<usize> {
        let g = self.ghost();
        let n = inner.len();
        if n < 8
            || !ident(&inner[0], "cfg")
            || !text(&inner[1], "(")
            || !text(&inner[n - 1], ")")
            || !ident(&inner[2], "all")
            || !text(&inner[3], "(")
            || !text(&inner[n - 2], ")")
        {
            return None;
        }
        let args = split_top_commas(&inner[4..n - 2])?;
        let [a0, a1] = args.as_slice() else {
            return None;
        };
        let not_flag = |a: &[Tok]| {
            a.len() == 4
                && ident(&a[0], "not")
                && text(&a[1], "(")
                && ident(&a[2], g)
                && text(&a[3], ")")
        };
        if not_flag(a0) && self.is_feature_or_any(a1) {
            return Some(4 + 2);
        }
        if not_flag(a1) && self.is_feature_or_any(a0) {
            return Some(4 + a0.len() + 1 + 2);
        }
        None
    }

    /// `allow(..)`, `expect(..)`, `doc(..)` or an allow-only `cfg_attr`.
    fn is_inert_attr(&self, inner: &[Tok]) -> bool {
        if inner.is_empty() {
            return false;
        }
        if ["allow", "expect", "doc"]
            .iter()
            .any(|a| ident(&inner[0], a))
        {
            return inner.len() >= 3
                && text(&inner[1], "(")
                && match_delim(inner, 1) == Some(inner.len() - 1);
        }
        self.cfg_attr_allow_offset(inner).is_some()
    }

    /// Skip inert outer attributes starting at `idx`.
    fn skip_inert_attrs(&self, toks: &[Tok], mut idx: usize) -> usize {
        while idx + 1 < toks.len() && text(&toks[idx], "#") && text(&toks[idx + 1], "[") {
            match match_delim(toks, idx + 1) {
                Some(end) if self.is_inert_attr(&toks[idx + 2..end]) => idx = end + 1,
                _ => return idx,
            }
        }
        idx
    }
}

/// `use`, `pub use` or `pub(..) use` starts at `idx`.
fn is_use_item(toks: &[Tok], idx: usize) -> bool {
    let Some(t) = toks.get(idx) else { return false };
    if ident(t, "use") {
        return true;
    }
    if !ident(t, "pub") {
        return false;
    }
    let mut nxt = idx + 1;
    if toks.get(nxt).is_some_and(|t| text(t, "(")) {
        match match_delim(toks, nxt) {
            Some(end) => nxt = end + 1,
            None => return false,
        }
    }
    toks.get(nxt).is_some_and(|t| ident(t, "use"))
}

/// `::core::compile_error!` starts at `idx`.
fn is_compile_error(toks: &[Tok], idx: usize) -> bool {
    let want = [":", ":", "core", ":", ":", "compile_error", "!"];
    toks.len() >= idx + want.len()
        && want.iter().enumerate().all(|(k, w)| {
            let t = &toks[idx + k];
            if w.starts_with(char::is_alphabetic) {
                ident(t, w)
            } else {
                t.text == *w
            }
        })
}

/// Token indices inside `macro_rules!` definitions and macro calls other than `verus!` and
/// `compile_error!`.
fn macro_body_indices(toks: &[Tok]) -> BTreeSet<usize> {
    let mut blocked = BTreeSet::new();
    let n = toks.len();
    let mut i = 0;
    while i < n {
        let t = &toks[i];
        let open = if ident(t, "macro_rules")
            && i + 3 < n
            && text(&toks[i + 1], "!")
            && toks[i + 2].kind == TokKind::Ident
        {
            Some(i + 3)
        } else if t.kind == TokKind::Ident
            && !ident(t, "verus")
            && !ident(t, "compile_error")
            && i + 2 < n
            && text(&toks[i + 1], "!")
            && is_open(&toks[i + 2])
        {
            Some(i + 2)
        } else {
            None
        };
        if let Some(o) = open
            && let Some(end) = match_delim(toks, o)
        {
            blocked.extend(o..=end);
            i = end + 1;
            continue;
        }
        i += 1;
    }
    blocked
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let toks = &f.tokens;
        for name in &self.0.unshadowable {
            let shadow = toks
                .windows(3)
                .find(|w| ident(&w[0], "macro_rules") && text(&w[1], "!") && ident(&w[2], name));
            let shadow = shadow.map(|w| &w[0]).or_else(|| {
                toks.windows(2)
                    .find(|w| ident(&w[0], "as") && ident(&w[1], name))
                    .map(|w| &w[0])
            });
            if let Some(t) = shadow {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        t.line,
                        t.col,
                        format!("shadowing `{name}` is forbidden"),
                    )
                    .help("the planted-control guard relies on the real macro; pick another name"),
                );
            }
        }
        if !toks
            .iter()
            .any(|t| self.0.flags.iter().any(|fl| t.is_ident(fl)))
        {
            return;
        }
        let in_macro = macro_body_indices(toks);
        let mut allowed = BTreeSet::new();
        let mut i = 0;
        while i < toks.len() {
            if !in_macro.contains(&i) && text(&toks[i], "#") {
                let inner_attr = toks.get(i + 1).is_some_and(|t| text(t, "!"));
                let bracket = if inner_attr { i + 2 } else { i + 1 };
                if toks.get(bracket).is_some_and(|t| text(t, "["))
                    && let Some(end) = match_delim(toks, bracket)
                {
                    let inner = &toks[bracket + 1..end];
                    if let Some(off) = (!inner_attr)
                        .then(|| self.ghost_import_offset(inner))
                        .flatten()
                    {
                        if is_use_item(toks, self.skip_inert_attrs(toks, end + 1)) {
                            allowed.insert(bracket + 1 + off);
                        }
                    } else if let Some(off) = self.cfg_attr_allow_offset(inner) {
                        allowed.insert(bracket + 1 + off);
                    } else if let Some(off) = (!inner_attr)
                        .then(|| self.planted_control_offset(inner))
                        .flatten()
                        && is_compile_error(toks, self.skip_inert_attrs(toks, end + 1))
                    {
                        allowed.insert(bracket + 1 + off);
                    }
                    i = end + 1;
                    continue;
                }
            }
            i += 1;
        }
        let help = self.0.help.as_deref().unwrap_or(
            "gate only ghost imports on the flag (`#[cfg(verus_keep_ghost)] use ..`), relax lints with \
             `cfg_attr([not(]verus_keep_ghost[)], allow(..))`, or guard a planted control with \
             `#[cfg(all(feature = \"..\", not(verus_keep_ghost)))] ::core::compile_error!(..)`",
        );
        for (idx, t) in toks.iter().enumerate() {
            if let Some(fl) = self.0.flags.iter().find(|fl| t.is_ident(fl))
                && !allowed.contains(&idx)
            {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        t.line,
                        t.col,
                        format!("`{fl}` outside the allowed shapes: Verus and plain cargo may compile different code"),
                    )
                    .help(help),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const INST: &str = "guard_features = [\"mut-*\", \"mutant\"]";

    fn run(src: &str) -> Vec<crate::Diagnostic> {
        check_snippet(
            "ghost_cfg_allowlist",
            INST,
            &[("engines/demo/src/x.rs", src)],
        )
        .unwrap()
    }

    #[test]
    fn accepts_the_allowed_shapes() {
        let src = "//! doc mentioning verus_keep_ghost\n\
            #![cfg_attr(not(verus_keep_ghost), allow(unused_variables))]\n\
            #[cfg(verus_keep_ghost)]\nuse vstd::prelude::*;\n\
            #[cfg(verus_keep_ghost)]\npub(crate) use vstd::seq::Seq;\n\
            #[cfg(all(verus_keep_ghost, not(feature = \"mut-x\")))]\nuse vstd::set::Set;\n\
            #[cfg(any(feature = \"mutant\", verus_keep_ghost))]\n#[allow(unused_imports)]\npub use vstd::map::Map;\n\
            #[cfg(verus_keep_ghost)]\n#[doc(hidden)]\n/// Text.\n#[doc = \"text\"]\npub use vstd::seq_lib::*;\n\
            #[cfg_attr(verus_keep_ghost, allow(missing_docs))]\nmod enums {}\n\
            #[cfg(all(feature = \"mut-x\", not(verus_keep_ghost)))]\n::core::compile_error!(\"planted\");\n\
            #[cfg(all(any(feature = \"mut-a\", feature = \"mutant\"), not(verus_keep_ghost)))]\n::core::compile_error!(\"planted\");\n\
            const S: &str = \"verus_keep_ghost\";\n";
        let d = run(src);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn refuses_bypasses() {
        let bypasses = [
            ("expr_stmt", "fn f() { #[cfg(verus_keep_ghost)] foo(); }\n"),
            ("not_ghost_fn", "#[cfg(not(verus_keep_ghost))]\nfn f() {}\n"),
            ("cfg_macro", "fn f() -> bool { cfg!(verus_keep_ghost) }\n"),
            (
                "cfg_attr_derive",
                "#[cfg_attr(not(verus_keep_ghost), derive(Debug))]\nstruct S;\n",
            ),
            (
                "planted_non_compile_error",
                "#[cfg(all(feature = \"mut-x\", not(verus_keep_ghost)))]\nfn bad() {}\n",
            ),
            (
                "ghost_body",
                "#[cfg(verus_keep_ghost_body)]\nuse vstd::prelude::*;\n",
            ),
            (
                "inner_cfg_ghost",
                "#![cfg(verus_keep_ghost)]\nuse vstd::prelude::*;\n",
            ),
            (
                "raw_c_string_escape",
                "const A: &core::ffi::CStr = cr#\"\\\"#;\n#[cfg(not(verus_keep_ghost))]\nfn evil() {}\n// \"\n",
            ),
            (
                "not_all_ghost",
                "#[cfg(any(not(all(verus_keep_ghost)), feature = \"mut-x\"))]\nuse evil::f;\n",
            ),
            (
                "non_mut_feature_guard",
                "#[cfg(all(feature = \"default\", not(verus_keep_ghost)))]\ncompile_error!(\"nope\");\n",
            ),
            (
                "proc_macro_attr_chain",
                "#[cfg(verus_keep_ghost)]\n#[some_proc_macro]\nuse foo::bar;\n",
            ),
            (
                "shadow_compile_error",
                "macro_rules! compile_error { ($($t:tt)*) => {}; }\n#[cfg(all(feature = \"mut-x\", not(verus_keep_ghost)))]\n::core::compile_error!(\"x\");\n",
            ),
            (
                "unqualified_compile_error",
                "#[cfg(all(feature = \"mut-x\", not(verus_keep_ghost)))]\ncompile_error!(\"x\");\n",
            ),
            (
                "macro_invocation_ctx",
                "invert! { #[cfg(verus_keep_ghost)] use foo::bar; }\n",
            ),
            (
                "allow_contains_ghost",
                "#[cfg_attr(not(verus_keep_ghost), allow(verus_keep_ghost))]\nfn f() {}\n",
            ),
            (
                "flag_in_a_doc_attribute",
                "m!(#[doc verus_keep_ghost]);\n#[cfg(verus_keep_ghost)]\n#[doc(verus_keep_ghost)]\nuse foo::bar;\n",
            ),
            (
                "rename_compile_error",
                "use core::panic as compile_error;\n",
            ),
        ];
        for (name, src) in bypasses {
            let d = run(src);
            assert!(
                d.iter().any(|x| x.kind == super::ID),
                "{name}: no finding of the rule: {d:#?}"
            );
        }
    }

    /// A control named by a compiler cfg beside the guard feature counts as that feature, with `mutant` alone listed.
    #[test]
    fn a_control_by_cfg_counts_as_its_guard_feature() {
        let run = |src: &str| {
            let files = [("a/src/lib.rs", src)];
            check_snippet(
                "ghost_cfg_allowlist",
                "guard_features = [\"mutant\"]",
                &files,
            )
            .unwrap()
        };
        let good = "all(feature = \"mutant\", coral_mut = \"mut-x\")";
        let wrapped = "all(feature = \"mutant\", coral_mut = \"mut-x\",)";
        for src in [
            format!("#[cfg(all(verus_keep_ghost, not({good})))]\nuse vstd::set::Set;\n"),
            format!("#[cfg(all(verus_keep_ghost, not({wrapped})))]\nuse vstd::set::Set;\n"),
            format!("#[cfg(all(verus_keep_ghost, {good}))]\nuse vstd::set::Set;\n"),
            format!("#[cfg(any({good}, verus_keep_ghost))]\nuse vstd::set::Set;\n"),
            format!("#[cfg(all({good}, not(verus_keep_ghost)))]\n::core::compile_error!(\"x\");\n"),
        ] {
            assert!(run(&src).is_empty(), "{src}: {:#?}", run(&src));
        }
        for guard in [
            "coral_mut = \"mut-x\"",
            "all(coral_mut = \"mut-x\")",
            "all(feature = \"other\", coral_mut = \"mut-x\")",
            "any(feature = \"mutant\", coral_mut = \"mut-x\")",
            "all(feature = \"mutant\", coral_mut)",
            "all(feature = \"mutant\", not(coral_mut = \"mut-x\"))",
            "all(feature = \"mutant\", feature = \"other\")",
            "all(feature = \"mutant\", coral_mut = \"mut-x\", unix)",
        ] {
            let src = format!("#[cfg(all(verus_keep_ghost, not({guard})))]\nuse vstd::set::Set;\n");
            assert_eq!(run(&src).len(), 1, "{src}");
        }
        // The other shapes stay refused around it.
        let src = format!("#[cfg(all(verus_keep_ghost, not({good})))]\nfn f() {{}}\n");
        assert_eq!(run(&src).len(), 1);
    }

    #[test]
    fn guard_features_select_the_planted_controls() {
        let src = "#[cfg(all(feature = \"mut-x\", not(verus_keep_ghost)))]\n::core::compile_error!(\"x\");\n";
        let d = check_snippet("ghost_cfg_allowlist", "", &[("a/src/lib.rs", src)]).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        let d = run(src);
        assert!(d.is_empty(), "{d:#?}");
    }
}
