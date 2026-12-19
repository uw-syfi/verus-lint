//! `no_feature_cfg_in_verus`: no cargo feature selects verified code, inside a `verus!` body or around one.
//!
//! Verus checks one feature set per run. A `#[cfg(..)]`, `#[cfg_attr(..)]` or `cfg!(..)` whose predicate names a cargo
//! feature makes the verified code take another form under that feature: the run that is checked (usually no
//! features) and the build that ships (for example a release feature) can then compile different bodies, branches or
//! items, and the shipped one may never have been verified. Build modes belong in a value the verified code takes.
//!
//! Two kinds of site are judged, each against its own allow list (`*` at either end of an entry matches any prefix or
//! suffix):
//!
//! * inside a `verus!` body, every `#[cfg(..)]` and `#[cfg_attr(..)]` (inner or outer) and `cfg!(..)`: each
//!   `feature = "<f>"` its predicate names (inside `not`, `any` and `all` too; for `cfg_attr`, anywhere in its
//!   arguments, so a nested `cfg` it applies counts) must match `allow_features` (for example the planted negative
//!   controls' `mut-*`);
//! * around verified code, every `#[cfg(..)]` or `#[cfg_attr(..)]` on a `verus!` invocation, on an inline `mod` whose
//!   body holds a `verus!` invocation, or on an out-of-line `mod name;` whose file (`name.rs`, `name/mod.rs` or its
//!   `#[path]`) holds one: each feature must match `outer_allow_features` (default: `allow_features`). Gating a whole
//!   block or module is how optional verified items stay out of a build, so this list names the features the shipped
//!   build is refused (a project's development and parked features).
//!
//! Predicates with no feature (`test`, `verus_keep_ghost`) are not judged.
//!
//! ```toml
//! [ast.rules.feature-cfg-in-verus]
//! kind = "no_feature_cfg_in_verus"
//! tests = true
//! allow_features = ["mut-*", "mutant"]
//! outer_allow_features = ["mut-*", "mutant", "dev-*", "parked-*"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::rules::forbid_type_pattern::name_matches;
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "no_feature_cfg_in_verus";
/// One-line summary.
pub const SUMMARY: &str = "no `cfg`, `cfg_attr` or `cfg!` inside a `verus!` body names a cargo feature outside `allow_features`";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    allow_features: Vec<String>,
    outer_allow_features: Option<Vec<String>>,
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

/// Index of the delimiter opening the group closed at `close`, or `None`.
fn match_open(toks: &[Tok], close: usize) -> Option<usize> {
    if toks.get(close)?.kind != TokKind::Close {
        return None;
    }
    let mut depth = 0usize;
    for i in (0..=close).rev() {
        match toks[i].kind {
            TokKind::Close => depth += 1,
            TokKind::Open => {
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

/// Does `toks` hold a `verus!` invocation?
fn holds_verus(toks: &[Tok]) -> bool {
    toks.windows(2)
        .any(|w| w[0].is_ident("verus") && w[1].is_punct("!"))
}

/// The `cfg` or `cfg_attr` site of the attribute whose `#` is at `h` (outer `#[..]` or inner `#![..]`), if it is one.
fn attr_site(toks: &[Tok], h: usize) -> Option<Site<'_>> {
    let open = if toks.get(h + 1)?.is_punct("!") {
        h + 2
    } else {
        h + 1
    };
    let end = match_delim(toks, open).filter(|_| toks[open].is_punct("["))?;
    let shape = match toks.get(open + 1)? {
        n if n.is_ident("cfg") => "#[cfg(..)]",
        n if n.is_ident("cfg_attr") => "#[cfg_attr(..)]",
        _ => return None,
    };
    let close = match_delim(toks, open + 2).filter(|&c| c < end)?;
    Some(Site {
        at: &toks[h],
        shape,
        pred: &toks[open + 3..close],
    })
}

/// The `#` of each outer attribute right before the item whose first token is at `k`.
fn attrs_before(toks: &[Tok], k: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut k = k;
    while k >= 2 && toks[k - 1].is_punct("]") {
        let Some(open) = match_open(toks, k - 1) else {
            break;
        };
        if open == 0 || !toks[open - 1].is_punct("#") {
            break;
        }
        out.push(open - 1);
        k = open - 1;
    }
    out
}

/// The first token of the item whose keyword is at `k`, its visibility (`pub`, `pub(..)`) included.
fn item_start(toks: &[Tok], k: usize) -> usize {
    if k >= 1 && toks[k - 1].is_ident("pub") {
        return k - 1;
    }
    if k >= 1
        && toks[k - 1].is_punct(")")
        && let Some(o) = match_open(toks, k - 1)
        && o >= 1
        && toks[o - 1].is_ident("pub")
    {
        return o - 1;
    }
    k
}

/// The `#` of each inner attribute at the start of a file (`#![..]`, the module's own).
fn file_attrs(toks: &[Tok]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 2 < toks.len()
        && toks[i].is_punct("#")
        && toks[i + 1].is_punct("!")
        && toks[i + 2].is_punct("[")
    {
        let Some(end) = match_delim(toks, i + 2) else {
            break;
        };
        out.push(i);
        i = end + 1;
    }
    out
}

/// The workspace-relative file of out-of-line module `name` declared in file `path` (its `#[path]` value, if any):
/// the candidates `name.rs` and `name/mod.rs` beside a `lib.rs`, `main.rs` or `mod.rs`, else under the file's stem.
fn child_files(path: &str, name: &str, path_attr: Option<&str>) -> Vec<String> {
    let (parent, file) = path.rsplit_once('/').unwrap_or(("", path));
    let join = |a: &str, b: &str| {
        if a.is_empty() {
            b.to_string()
        } else {
            format!("{a}/{b}")
        }
    };
    if let Some(p) = path_attr {
        return vec![join(parent, p)];
    }
    let dir = if matches!(file, "lib.rs" | "main.rs" | "mod.rs") {
        parent.to_string()
    } else {
        join(parent, file.trim_end_matches(".rs"))
    };
    vec![
        join(&dir, &format!("{name}.rs")),
        join(&dir, &format!("{name}/mod.rs")),
    ]
}

/// The value of a `#[path = ".."]` among the attributes at `hashes`.
fn path_value(toks: &[Tok], hashes: &[usize]) -> Option<String> {
    hashes.iter().find_map(|&h| {
        let w = toks.get(h + 2..h + 5)?;
        (toks[h + 1].is_punct("[") && w[0].is_ident("path") && w[1].is_punct("="))
            .then(|| w[2].str_value().map(str::to_string))
            .flatten()
    })
}

impl Rule {
    fn outer_allow(&self) -> &[String] {
        self.0
            .outer_allow_features
            .as_deref()
            .unwrap_or(&self.0.allow_features)
    }

    /// The features `s` names that `allow` does not list.
    fn named(s: &Site<'_>, allow: &[String]) -> Vec<String> {
        features(s.pred)
            .into_iter()
            .filter(|v| !allow.iter().any(|a| name_matches(v, a)))
            .collect()
    }

    /// Sites inside every `verus!` body of `f`.
    fn inner(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        let toks = &f.tokens;
        for (open, close) in verus_bodies(toks) {
            for s in sites(toks, open + 1, close) {
                let named = Self::named(&s, &self.0.allow_features);
                if named.is_empty() {
                    continue;
                }
                let help = self.0.help.clone().unwrap_or_else(|| {
                    "take the build mode as a value the verified code reads; gate an optional item's whole `verus!` \
                     block or module on a feature the shipped build is refused"
                        .to_string()
                });
                out.push(
                    Diagnostic::at(
                        &f.path,
                        s.at.line,
                        s.at.col,
                        format!(
                            "`{}` inside `verus!` names feature {}: the verified code takes another form under it, \
                             which a run without it never checks",
                            s.shape,
                            list(&named)
                        ),
                    )
                    .help(help),
                );
            }
        }
    }

    /// Attributes gating verified code from outside: on `verus!` blocks, on modules holding one (inline or a file
    /// `has_verus` lists), and a file's own inner attributes when it holds one.
    fn outer(&self, f: &ParsedFile, has_verus: &BTreeSet<&str>, out: &mut Vec<Diagnostic>) {
        let toks = &f.tokens;
        let mut gated: Vec<(usize, String)> = Vec::new();
        if has_verus.contains(f.path.as_str()) {
            gated.extend(
                file_attrs(toks)
                    .into_iter()
                    .map(|h| (h, "this module, which holds `verus!` code".into())),
            );
        }
        for (open, _) in verus_bodies(toks) {
            gated.extend(
                attrs_before(toks, open - 2)
                    .into_iter()
                    .map(|h| (h, "a `verus!` block".into())),
            );
        }
        for (i, t) in toks.iter().enumerate() {
            let (Some(name), Some(next)) = (toks.get(i + 1), toks.get(i + 2)) else {
                break;
            };
            if !t.is_ident("mod") || name.kind != TokKind::Ident {
                continue;
            }
            let hashes = attrs_before(toks, item_start(toks, i));
            let holds = if next.is_punct("{") {
                match_delim(toks, i + 2).is_some_and(|e| holds_verus(&toks[i + 3..e]))
            } else if next.is_punct(";") {
                let p = path_value(toks, &hashes);
                child_files(&f.path, &name.text, p.as_deref())
                    .iter()
                    .any(|c| has_verus.contains(c.as_str()))
            } else {
                false
            };
            if holds {
                let what = format!("module `{}`, which holds `verus!` code", name.text);
                gated.extend(hashes.into_iter().map(|h| (h, what.clone())));
            }
        }
        for (h, what) in gated {
            let Some(s) = attr_site(toks, h) else {
                continue;
            };
            let named = Self::named(&s, self.outer_allow());
            if named.is_empty() {
                continue;
            }
            let help = self.0.help.clone().unwrap_or_else(|| {
                "gate optional verified code only on a feature the shipped build is refused (`outer_allow_features`), \
                 or take the choice as a value the verified code reads"
                    .to_string()
            });
            out.push(
                Diagnostic::at(
                    &f.path,
                    s.at.line,
                    s.at.col,
                    format!(
                        "`{}` on {what} names feature {}, which the shipped build may turn on: the verified code under \
                         it takes another form in a build no run without it checks",
                        s.shape,
                        list(&named)
                    ),
                )
                .help(help),
            );
        }
    }
}

/// `a`, `b` as backticked names.
fn list(named: &[String]) -> String {
    named
        .iter()
        .map(|v| format!("`{v}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let has_verus: BTreeSet<&str> = ctx
            .ws
            .files
            .iter()
            .filter(|f| holds_verus(&f.tokens))
            .map(|f| f.path.as_str())
            .collect();
        for f in ctx.files() {
            self.inner(f, out);
            self.outer(f, &has_verus, out);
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
             #[cfg(feature = \"mut-y\")]\nverus! {\nfn gated_block() {}\n}\n\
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

    fn check_files(instance: &str, files: &[(&str, &str)]) -> Vec<crate::diag::Diagnostic> {
        let mut all = vec![("a/Cargo.toml", "[package]\nname = \"a\"\n")];
        all.extend_from_slice(files);
        check_snippet("no_feature_cfg_in_verus", instance, &all).unwrap()
    }

    const OUTER: &str =
        "allow_features = [\"mut-*\"]\nouter_allow_features = [\"mut-*\", \"parked-*\"]";

    #[test]
    fn a_gated_verus_block_or_module_needs_an_outer_allowed_feature() {
        let lib = "#[cfg(feature = \"release-claim\")]\nverus! { pub const RC: bool = true; }\n\
                   #[cfg(not(feature = \"release-claim\"))]\nverus! { pub const RC: bool = false; }\n\
                   #[cfg(feature = \"dev\")]\npub mod inline { verus! { fn f() {} } }\n\
                   #[cfg(feature = \"dev\")]\npub(crate) mod outfile;\n\
                   #[cfg(feature = \"dev\")]\nmod plain;\n\
                   #[cfg(feature = \"dev\")]\npub mod inline_plain { fn p() {} }\n\
                   #[cfg(feature = \"parked-x\")]\nverus! { fn g() {} }\n\
                   #[cfg(feature = \"parked-x\")]\nmod parkedmod;\n\
                   #[cfg_attr(feature = \"dev\", allow(dead_code))]\nverus! { fn k() {} }\n";
        let d = check_files(
            OUTER,
            &[
                ("a/src/lib.rs", lib),
                ("a/src/outfile.rs", "verus! { fn h() {} }\n"),
                ("a/src/plain.rs", "fn p() {}\n"),
                ("a/src/parkedmod.rs", "verus! { fn q() {} }\n"),
            ],
        );
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.file.as_deref().unwrap_or(""), d.line))
            .collect();
        assert_eq!(
            got,
            [
                ("a/src/lib.rs", 1),
                ("a/src/lib.rs", 3),
                ("a/src/lib.rs", 5),
                ("a/src/lib.rs", 7),
                ("a/src/lib.rs", 17)
            ],
            "{d:#?}"
        );
        assert!(
            d[0].message
                .contains("on a `verus!` block names feature `release-claim`"),
            "{d:#?}"
        );
        assert!(
            d[2].message
                .contains("on module `inline`, which holds `verus!` code"),
            "{d:#?}"
        );
        assert!(d[3].message.contains("on module `outfile`"), "{d:#?}");
        assert!(
            d[0].help
                .as_deref()
                .unwrap()
                .contains("outer_allow_features"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_module_files_own_cfg_and_a_path_attribute_are_followed() {
        let d = check_files(
            OUTER,
            &[
                (
                    "a/src/lib.rs",
                    "mod m;\n#[cfg(feature = \"dev\")]\n#[path = \"other/x.rs\"]\nmod y;\n",
                ),
                (
                    "a/src/m.rs",
                    "#![cfg(feature = \"dev\")]\nverus! { fn f() {} }\n",
                ),
                ("a/src/other/x.rs", "verus! { fn g() {} }\n"),
            ],
        );
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.file.as_deref().unwrap_or(""), d.line))
            .collect();
        assert_eq!(got, [("a/src/lib.rs", 2), ("a/src/m.rs", 1)], "{d:#?}");
        assert!(
            d[1].message
                .contains("on this module, which holds `verus!` code"),
            "{d:#?}"
        );
    }

    #[test]
    fn without_an_outer_list_the_inner_list_judges_a_gated_block() {
        let d = check(
            "#[cfg(feature = \"mut-x\")]\nverus! { fn f() {} }\n#[cfg(feature = \"dev\")]\nverus! { fn g() {} }\n",
        );
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [3], "{d:#?}");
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
