//! `no_feature_cfg_in_verus`: no cargo feature selects code inside a `verus!` body.
//!
//! Verus checks one feature set per run. A `#[cfg(..)]`, `#[cfg_attr(..)]` or `cfg!(..)` inside a
//! `verus!` body whose predicate names a cargo feature makes the verified code take two forms: the
//! run that is checked (usually no features) and the build that ships (for example a release
//! feature) can then compile different bodies, branches or items, and the shipped one may never
//! have been verified. Build modes belong in a value the verified code takes; an optional item
//! belongs in a `verus!` block or module gated from outside. Every `feature = "<f>"` the
//! predicate names (inside `not`, `any` and `all` too; for `cfg_attr`, anywhere in its
//! arguments, so a nested `cfg` it applies counts) must match `allow_features` (`*` at either end
//! matches any prefix or suffix), for example the planted negative controls' `mut-*`. A `cfg`
//! outside every `verus!` body, or on the `verus!` invocation itself, is not judged; predicates
//! with no feature (`test`, `verus_keep_ghost`) are not judged.
//!
//! ```toml
//! [ast.rules.feature-cfg-in-verus]
//! kind = "no_feature_cfg_in_verus"
//! tests = true
//! allow_features = ["mut-*", "mutant"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::rules::forbid_type_pattern::name_matches;
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "no_feature_cfg_in_verus";
/// One-line summary.
pub const SUMMARY: &str = "no `cfg`, `cfg_attr` or `cfg!` inside a `verus!` body names a cargo feature outside `allow_features`";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    allow_features: Vec<String>,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

/// Index of the delimiter closing the group opened at `start`, or `None`.
fn match_delim(toks: &[Tok], start: usize) -> Option<usize> {
    if toks.get(start)?.kind != TokKind::Open {
        return None;
    }
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(start) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// The token ranges `(open, close)` of every `verus! { .. }` body (any delimiter).
fn verus_bodies(toks: &[Tok]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 2 < toks.len() {
        if toks[i].is_ident("verus")
            && toks[i + 1].is_punct("!")
            && let Some(close) = match_delim(toks, i + 2)
        {
            out.push((i + 2, close));
            i = close;
        }
        i += 1;
    }
    out
}

/// Every feature name `toks` spells as `feature = "<f>"`.
fn features(toks: &[Tok]) -> Vec<String> {
    toks.windows(3)
        .filter(|w| w[0].is_ident("feature") && w[1].is_punct("="))
        .filter_map(|w| w[2].str_value().map(str::to_string))
        .collect()
}

/// One feature-selecting site: where it starts, how it is spelled, and the tokens of its
/// predicate (for `cfg_attr`, all its arguments).
struct Site<'a> {
    at: &'a Tok,
    shape: &'static str,
    pred: &'a [Tok],
}

/// The `cfg`, `cfg_attr` and `cfg!` sites in `toks[from..to]`.
fn sites(toks: &[Tok], from: usize, to: usize) -> Vec<Site<'_>> {
    let mut out = Vec::new();
    let mut i = from;
    while i < to {
        let t = &toks[i];
        // `cfg!(..)`: a macro call naming a feature.
        if t.is_ident("cfg")
            && toks.get(i + 1).is_some_and(|n| n.is_punct("!"))
            && let Some(close) = match_delim(toks, i + 2).filter(|&c| c < to)
        {
            out.push(Site {
                at: t,
                shape: "cfg!(..)",
                pred: &toks[i + 3..close],
            });
            i = close + 1;
            continue;
        }
        // `#[cfg(..)]`, `#[cfg_attr(..)]`, inner (`#![..]`) or outer.
        if t.is_punct("#") {
            let open = if toks.get(i + 1).is_some_and(|n| n.is_punct("!")) {
                i + 2
            } else {
                i + 1
            };
            if toks.get(open).is_some_and(|o| o.is_punct("["))
                && let Some(end) = match_delim(toks, open).filter(|&c| c < to)
            {
                let name = toks.get(open + 1);
                let shape = match name {
                    Some(n) if n.is_ident("cfg") => Some("#[cfg(..)]"),
                    Some(n) if n.is_ident("cfg_attr") => Some("#[cfg_attr(..)]"),
                    _ => None,
                };
                if let Some(shape) = shape
                    && let Some(close) = match_delim(toks, open + 2).filter(|&c| c < end)
                {
                    out.push(Site {
                        at: t,
                        shape,
                        pred: &toks[open + 3..close],
                    });
                }
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let toks = &f.tokens;
        for (open, close) in verus_bodies(toks) {
            for s in sites(toks, open + 1, close) {
                let named: Vec<String> = features(s.pred)
                    .into_iter()
                    .filter(|v| !self.0.allow_features.iter().any(|a| name_matches(v, a)))
                    .collect();
                if named.is_empty() {
                    continue;
                }
                let list = named
                    .iter()
                    .map(|v| format!("`{v}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let help = self.0.help.clone().unwrap_or_else(|| {
                    "take the build mode as a value the verified code reads, or gate a whole `verus!` block or \
                     module from outside it"
                        .to_string()
                });
                out.push(
                    Diagnostic::at(
                        &f.path,
                        s.at.line,
                        s.at.col,
                        format!(
                            "`{}` inside `verus!` names feature {list}: the verified code takes another form under it, \
                             which a run without it never checks",
                            s.shape
                        ),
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

    const ALLOW: &str = "allow_features = [\"mut-*\", \"mutant\"]";

    fn check_with(instance: &str, src: &str) -> Vec<crate::diag::Diagnostic> {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", src),
        ];
        check_snippet("no_feature_cfg_in_verus", instance, &files).unwrap()
    }

    fn check(src: &str) -> Vec<crate::diag::Diagnostic> {
        check_with(ALLOW, src)
    }

    #[test]
    fn a_feature_cfg_inside_verus_is_refused() {
        let d = check(
            "verus! {\n#[cfg(feature = \"dev-serve\")]\nfn f() {}\n\
             fn g(x: u64) {\n    #[cfg(not(any(feature = \"dev-serve\", feature = \"hw-smoke\")))]\n    let y = x;\n}\n}\n",
        );
        let got: Vec<_> = d.iter().map(|d| (d.line, d.col)).collect();
        assert_eq!(got, [(2, 1), (5, 5)], "{d:#?}");
        assert!(
            d[0].message
                .contains("`#[cfg(..)]` inside `verus!` names feature `dev-serve`"),
            "{d:#?}"
        );
        assert!(d[1].message.contains("`dev-serve`, `hw-smoke`"), "{d:#?}");
        assert!(
            d[0].help.as_deref().unwrap().contains("as a value"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_cfg_attr_an_inner_cfg_and_a_cfg_macro_inside_verus_are_refused() {
        let d = check(
            "verus! {\n#[cfg_attr(feature = \"release\", allow(unused))]\nfn f() {}\n\
             #[cfg_attr(verus_keep_ghost, cfg(all(feature = \"x\", feature = \"mut-y\")))]\nfn g() {}\n\
             mod m {\n    #![cfg(feature = \"image\")]\n}\n\
             fn h() -> bool {\n    cfg!(feature = \"release\")\n}\n}\n",
        );
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.line, d.col, d.message.clone()))
            .collect();
        assert_eq!(got.len(), 4, "{d:#?}");
        assert_eq!((got[0].0, got[0].1), (2, 1));
        assert!(
            got[0].2.contains("`#[cfg_attr(..)]`") && got[0].2.contains("`release`"),
            "{d:#?}"
        );
        assert_eq!((got[1].0, got[1].1), (4, 1));
        assert!(
            got[1].2.contains("`x`") && !got[1].2.contains("mut-y"),
            "only the feature not allowed: {d:#?}"
        );
        assert_eq!((got[2].0, got[2].1), (7, 5));
        assert!(got[2].2.contains("`image`"), "{d:#?}");
        assert_eq!((got[3].0, got[3].1), (10, 5));
        assert!(got[3].2.contains("`cfg!(..)`"), "{d:#?}");
    }

    #[test]
    fn allowed_features_featureless_predicates_and_cfg_outside_verus_pass() {
        let d = check(
            "#[cfg(feature = \"dev-serve\")]\nfn outside() {}\n\
             #[cfg(feature = \"image\")]\nverus! {\nfn gated_block() {}\n}\n\
             verus! {\n#[cfg(not(feature = \"mut-x\"))]\nfn f() {}\n#[cfg(feature = \"mut-x\")]\nfn f() {}\n\
             #[cfg(all(feature = \"mutant\", not(verus_keep_ghost)))]\nfn g() {}\n\
             #[cfg(verus_keep_ghost)]\nuse a::b;\n#[cfg(test)]\nmod t {}\n\
             #[verifier::external_body]\nfn e() { let s = \"feature = \\\"x\\\"\"; }\n}\n",
        );
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn with_no_allow_list_every_feature_is_refused_and_a_custom_help_is_shown() {
        let d = check_with(
            "help = \"use BuildMode\"",
            "verus! {\n#[cfg(feature = \"mut-x\")]\nfn f() {}\n}\n",
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].help.as_deref(), Some("use BuildMode"));
    }

    #[test]
    fn an_unknown_parameter_is_refused() {
        let files = [
            ("a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("a/src/lib.rs", ""),
        ];
        assert!(check_snippet("no_feature_cfg_in_verus", "allow = []", &files).is_err());
    }
}
