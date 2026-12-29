//! `attributes`: attributes every crate root carries, and attributes no file carries.
//!
//! An attribute spec is written as the attribute's contents: a path (`no_std`,
//! `verifier::external`) optionally followed by arguments (`forbid(unsafe_code)`). An attribute
//! matches a spec when its path equals the spec's (`#[verifier(external)]` counts as
//! `verifier::external`) and every identifier in the spec's arguments appears in its arguments, so
//! `forbid(unsafe_code)` matches `#![forbid(unsafe_code, missing_docs)]`.
//!
//! * `require_root`: specs each included crate root (`src/lib.rs`, `src/main.rs`) carries as an
//!   inner attribute (`#![..]`). (`lint_policy`'s `root_lints` accepts `deny` or `forbid` for a lint;
//!   this checks the exact attribute.)
//! * `forbid`: specs no attribute in the included files matches, inner or outer, including the
//!   attributes a `cfg_attr(.., ..)` applies.
//! * `public_only`: `forbid` judges only the attributes on a `pub` item (`pub` alone, not
//!   `pub(crate)`; a `pub` field or method counts) and on an `impl` block (its `pub` methods are
//!   gated with it), so `forbid = ["doc(hidden)", "cfg(feature)"]` refuses a hidden or
//!   feature-gated public item and leaves private code alone. Test code is judged as `tests` says:
//!   an item gated by a `[ast] test_features` feature is test code.
//! * `unless`: token patterns ([`crate::pattern`]). `forbid` passes over an attribute in a module that also holds one of
//!   them, so `forbid = ["derive(PartialEq)"]` with `unless = ["PartialEq>::ne"]` refuses a derived `PartialEq` where the
//!   module never names `ne`. The module is the innermost inline `mod x { .. }` around the attribute, or the file: what a
//!   module inside or around it holds does not count, nor does test code count for code that is none.
//! * `help`: what to do instead.
//!
//! ```toml
//! [ast.rules.safe-crates]
//! kind = "attributes"
//! include = ["models/**"]
//! require_root = ["forbid(unsafe_code)"]
//! forbid = ["allow(unsafe_code)", "verifier::external"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::pattern::Pattern;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "attributes";
/// One-line summary.
pub const SUMMARY: &str =
    "crate roots carry the required inner attributes; no file carries a forbidden attribute";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    require_root: Vec<String>,
    #[serde(default)]
    forbid: Vec<String>,
    #[serde(default)]
    public_only: bool,
    #[serde(default)]
    unless: Vec<String>,
    help: Option<String>,
}

/// A compiled attribute spec.
struct Spec {
    text: String,
    path: String,
    args: Vec<String>,
}

struct Rule {
    p: Params,
    require: Vec<Spec>,
    forbid: Vec<Spec>,
    unless: Vec<Pattern>,
}

/// `verifier(x, ..)` reads as `verifier::x`, the form the Verus attribute macros accept both ways.
fn normalize(path: &str, args: &[String]) -> (String, Vec<String>) {
    if path == "verifier"
        && let Some((first, rest)) = args.split_first()
    {
        return (format!("verifier::{first}"), rest.to_vec());
    }
    (path.to_string(), args.to_vec())
}

fn compile(text: &str) -> Result<Spec> {
    let meta: verus_syn::Meta = verus_syn::parse_str(text)
        .map_err(|e| anyhow!("rule `{ID}`: attribute spec `{text}`: {e}"))?;
    let path = meta
        .path()
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::");
    let mut args = Vec::new();
    match &meta {
        verus_syn::Meta::List(l) => idents(l.tokens.clone(), &mut args),
        verus_syn::Meta::NameValue(_) => bail!(
            "rule `{ID}`: attribute spec `{text}`: write a path or a path with arguments, not `name = value`"
        ),
        verus_syn::Meta::Path(_) => {}
    }
    let (path, args) = normalize(&path, &args);
    Ok(Spec {
        text: text.to_string(),
        path,
        args,
    })
}

fn idents(ts: proc_macro2::TokenStream, out: &mut Vec<String>) {
    for tt in ts {
        match tt {
            proc_macro2::TokenTree::Ident(i) => out.push(i.to_string()),
            proc_macro2::TokenTree::Group(g) => idents(g.stream(), out),
            _ => {}
        }
    }
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, nothing to check, or a spec that is not an attribute.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.require_root.is_empty() && p.forbid.is_empty() {
        bail!("rule `{ID}`: set `require_root` or `forbid`");
    }
    if !p.unless.is_empty() && p.forbid.is_empty() {
        bail!("rule `{ID}`: `unless` frees what `forbid` refuses: set `forbid`");
    }
    let require = p
        .require_root
        .iter()
        .map(|s| compile(s))
        .collect::<Result<_>>()?;
    let forbid = p.forbid.iter().map(|s| compile(s)).collect::<Result<_>>()?;
    let unless = p
        .unless
        .iter()
        .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty pattern in `unless`")))
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule {
        p,
        require,
        forbid,
        unless,
    }))
}

impl Spec {
    fn matches(&self, path: &str, args: &[String]) -> bool {
        let (path, args) = normalize(path, args);
        path == self.path && self.args.iter().all(|a| args.contains(a))
    }
}

/// The item the outer attribute starting at token `i` (`#`) decorates is `pub` (not `pub(..)`) or
/// an `impl` block: the attributes after it are skipped, then the next token is read.
fn decorates_public(toks: &[Tok], i: usize) -> bool {
    let mut j = i;
    while j + 1 < toks.len() && toks[j].text == "#" && toks[j + 1].text == "[" {
        let mut depth = 0usize;
        let mut k = j + 1;
        while k < toks.len() {
            match toks[k].kind {
                TokKind::Open => depth += 1,
                TokKind::Close => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
            k += 1;
        }
        j = k + 1;
    }
    let Some(t) = toks.get(j) else { return false };
    (t.is_ident("pub") && toks.get(j + 1).is_none_or(|n| n.text != "("))
        || t.is_ident("impl")
        || (t.is_ident("unsafe") && toks.get(j + 1).is_some_and(|n| n.is_ident("impl")))
}

/// The attribute at `(line, col)` decorates a public item or an `impl` block. A doc attribute
/// (`#[doc(hidden)]`) is not in the token list, so the first token after its start is read instead.
fn on_public(f: &ParsedFile, line: u32, col: u32) -> bool {
    let i = f.tokens.partition_point(|t| (t.line, t.col) < (line, col));
    i < f.tokens.len() && decorates_public(&f.tokens, i)
}

/// For each token, the module that holds it: the token of the innermost inline `mod x {`'s brace, or `None` for the file's own.
fn modules(toks: &[Tok]) -> Vec<Option<usize>> {
    let mut around = vec![None];
    toks.iter()
        .enumerate()
        .map(|(i, t)| {
            let here = around.last().copied().flatten();
            match t.kind {
                TokKind::Open => {
                    let of_mod = t.text == "{" && i >= 2 && toks[i - 2].is_ident("mod");
                    around.push(if of_mod { Some(i) } else { here });
                }
                TokKind::Close if around.len() > 1 => {
                    around.pop();
                }
                _ => {}
            }
            here
        })
        .collect()
}

fn is_root(f: &ParsedFile, ctx: &WorkspaceCtx<'_>) -> bool {
    ctx.crate_of(f).is_some_and(|c| {
        let dir = if c.dir.is_empty() {
            String::new()
        } else {
            format!("{}/", c.dir)
        };
        f.path == format!("{dir}src/lib.rs") || f.path == format!("{dir}src/main.rs")
    })
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        if self.require.is_empty() {
            Scope::File
        } else {
            Scope::Crate
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if !self.require.is_empty() && is_root(f, ctx) {
            for s in &self.require {
                let present = f
                    .attrs
                    .iter()
                    .any(|a| a.inner && s.matches(&a.path, &a.arg_idents));
                if !present {
                    out.push(
                        Diagnostic::at(&f.path, 1, 1, format!("crate root lacks `#![{}]`", s.text))
                            .help(
                                self.p
                                    .help
                                    .as_deref()
                                    .unwrap_or("add the attribute at the top of the crate root"),
                            ),
                    );
                }
            }
        }
        // The modules that hold a pattern of `unless`: each with whether it stands in test code.
        let of = if self.unless.is_empty() {
            Vec::new()
        } else {
            modules(&f.tokens)
        };
        let freed: Vec<(Option<usize>, bool)> = self
            .unless
            .iter()
            .flat_map(|p| p.find_in(f, ctx.ws.aliases(f)))
            .map(|i| (of[i], f.is_test_line(f.tokens[i].line)))
            .collect();
        let is_free = |line: u32, col: u32| {
            let i = f.tokens.partition_point(|t| (t.line, t.col) < (line, col));
            let test = f.is_test_line(line);
            of.get(i)
                .is_some_and(|m| freed.iter().any(|(at, t)| at == m && (test || !t)))
        };
        for a in &f.attrs {
            if self.p.public_only && (a.inner || !on_public(f, a.line, a.col)) {
                continue;
            }
            let direct = std::iter::once((a.path.as_str(), a.arg_idents.as_slice()));
            let nested = a
                .cfg_attr
                .iter()
                .map(|n| (n.path.as_str(), n.arg_idents.as_slice()));
            for (path, args) in direct.chain(nested) {
                if let Some(s) = self.forbid.iter().find(|s| s.matches(path, args))
                    && !is_free(a.line, a.col)
                {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            a.line,
                            a.col,
                            if self.p.public_only {
                                format!("forbidden attribute `{}` on a public item", s.text)
                            } else {
                                format!("forbidden attribute `{}`", s.text)
                            },
                        )
                        .help(self.p.help.as_deref().unwrap_or("remove the attribute")),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn required_root_attributes() {
        let inst = "require_root = [\"forbid(unsafe_code)\", \"no_std\"]";
        let ok = "#![no_std]\n#![forbid(unsafe_code, missing_docs)]\nmod a;\n";
        let deny = "#![no_std]\n#![deny(unsafe_code)]\n";
        let d = check_snippet(
            "attributes",
            inst,
            &[
                ("a/src/lib.rs", ok),
                ("a/src/a.rs", "fn f() {}\n"),
                ("b/src/main.rs", deny),
                ("c/src/lib.rs", "#[forbid(unsafe_code)]\nfn f() {}\n"),
            ],
        )
        .unwrap();
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.file.clone().unwrap_or_default(), d.message.clone()))
            .collect();
        assert_eq!(got.len(), 3, "{got:#?}");
        assert!(
            got[0].0 == "b/src/main.rs" && got[0].1.contains("forbid(unsafe_code)"),
            "{got:#?}"
        );
        assert!(
            got[1].0 == "c/src/lib.rs" && got[1].1.contains("forbid(unsafe_code)"),
            "{got:#?}"
        );
        assert!(
            got[2].0 == "c/src/lib.rs" && got[2].1.contains("no_std"),
            "{got:#?}"
        );
    }

    #[test]
    fn public_only_judges_public_items_and_impls() {
        let inst = "forbid = [\"doc(hidden)\", \"cfg(feature)\"]\npublic_only = true";
        let src = "#[doc(hidden)]\npub fn a() {}\n#[cfg(feature = \"x\")]\n#[inline]\npub struct B;\n\
                   #[cfg(feature = \"x\")]\nfn private() {}\n#[doc(hidden)]\npub(crate) fn c() {}\n\
                   #[cfg(feature = \"x\")]\nimpl B { pub fn d() {} }\npub struct E {\n    #[doc(hidden)]\n    pub f: u8,\n}\n\
                   #[cfg_attr(test, doc(hidden))]\npub fn g() {}\n#[inline]\npub fn h() {}\n\
                   #[cfg(any(test, feature = \"y\"))]\npub mod m {}\n";
        let d = check_snippet("attributes", inst, &[("a/src/lib.rs", src)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 3, 10, 13, 16, 20], "{d:#?}");
        assert!(
            d.iter().all(|d| d.message.ends_with("on a public item")),
            "{d:#?}"
        );
    }

    #[test]
    fn forbidden_attributes_anywhere() {
        let inst = "forbid = [\"verifier::external\", \"allow(dead_code)\", \"path\"]";
        let src = "#[verifier::external]\nfn a() {}\n#[verifier(external)]\nfn b() {}\n\
                   #[allow(unused, dead_code)]\nfn c() {}\n#[cfg_attr(test, allow(dead_code))]\nfn d() {}\n\
                   #[path = \"x.rs\"]\nmod x;\n#[allow(unused)]\nfn e() {}\n#[verifier::external_body]\nfn g() {}\n\
                   verus! { #[verifier::external] fn h() {} }\nfn i() { let verifier = 1; }\n";
        let d = check_snippet("attributes", inst, &[("a/src/lib.rs", src)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 3, 5, 7, 9, 15], "{d:#?}");
        assert!(check_snippet("attributes", "forbid = [\"doc = 1\"]", &[]).is_err());
        assert!(check_snippet("attributes", "", &[]).is_err());
    }

    #[test]
    fn a_module_that_holds_what_unless_says_is_free() {
        let inst = "forbid = [\"derive(PartialEq)\"]\nunless = [\"PartialEq>::ne\"]";
        let lines = |src: &str| -> Vec<u32> {
            check_snippet("attributes", inst, &[("a/src/lib.rs", src)])
                .unwrap()
                .iter()
                .map(|d| d.line)
                .collect()
        };
        let ne =
            "proof fn p(a: A) requires call_ensures(<A as PartialEq>::ne, (&a, &a), true) {}\n";
        let a = "#[derive(Debug, PartialEq, Eq)]\npub struct A(u8);\n";
        assert_eq!(lines(&format!("verus! {{\n{a}}}\n")), [2]);
        assert_eq!(lines(&format!("verus! {{\n{a}{ne}}}\n")), [] as [u32; 0]);
        // One name of it is enough for all of a module, in front of them or behind, in another `verus!` too.
        assert_eq!(
            lines(&format!("verus! {{ {ne} }}\n{a}verus! {{ {a} }}\n")),
            [] as [u32; 0]
        );
        // Each module answers for itself: neither what stands around it nor what stands inside it counts.
        assert_eq!(
            lines(&format!("mod m {{\n{a}}}\nverus! {{ {ne} }}\n{a}")),
            [2]
        );
        assert_eq!(
            lines(&format!("{a}mod m {{ verus! {{ {ne} }}\n{a}}}\n")),
            [1]
        );
        assert_eq!(lines(&format!("mod m {{ mod n {{ {ne} }}\n{a}}}\n")), [2]);
        // A comment, a string and another `ne` name nothing; test code counts for test code alone.
        assert_eq!(
            lines(&format!(
                "// <A as PartialEq>::ne\n{a}const S: &str = \"PartialEq>::ne\"; fn f() {{ x.ne(y) }}\n"
            )),
            [2]
        );
        assert_eq!(
            lines(&format!(
                "{a}#[cfg(test)]\nproof fn t() {{ <A as PartialEq>::ne; }}\n"
            )),
            [1]
        );
        // No derive of it, and a `PartialEq` by hand.
        assert_eq!(
            lines(
                "#[derive(Debug, Eq)]\nstruct B;\nimpl PartialEq for B { fn eq(&self, o: &B) -> bool { true } }\n"
            ),
            [] as [u32; 0]
        );
        assert!(check_snippet("attributes", "unless = [\"a\"]", &[]).is_err());
        assert!(
            check_snippet(
                "attributes",
                "require_root = [\"no_std\"]\nunless = [\"a\"]",
                &[]
            )
            .is_err()
        );
        assert!(check_snippet("attributes", "forbid = [\"path\"]\nunless = [\"\"]", &[]).is_err());
    }
}
