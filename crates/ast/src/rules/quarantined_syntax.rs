//! `quarantined_syntax`: confine constructs to the layers allowed to use them. The instance's
//! `exclude` is the allowlist.
//!
//! * `patterns`: token patterns anywhere in code (`choose|`, `nonlinear_arith`, `integer_ring`).
//! * `spec_signature_types`: types that may not appear in a `spec fn` signature (`Seq<u8>`:
//!   raw bytes stay at the byte boundary).
//! * `variants`: enum variants named only where allowed, `[{ type = "Mode", variant = "Dev" }]`, in
//!   every spelling that reaches them: `Mode::Dev` (path-qualified too), `N::Dev` for a name `N`
//!   standing for `Mode` anywhere in the workspace (a `use .. as N` rename or a `type N = ..` alias
//!   naming it, transitively), `Self::Dev` in a function of an `impl` of one of those names, and a
//!   `use` importing the variant by name (`use ..::Mode::Dev`, `use ..::Mode::{Dev}`, with or without
//!   `as`) or all of them (`use ..::Mode::*`), which would hide its later bare uses.
//! * `modes`: judge `patterns` only inside functions of these modes (`spec`, `proof`, `exec`;
//!   default: everywhere, code outside any function included), by the innermost function whose
//!   lines hold the site: `modes = ["exec"]` with `patterns = ["arbitrary()"]` refuses a ghost value
//!   from nothing in executable code (a `proof { }` block or `Ghost(..)` inside an `exec fn`
//!   included) while spec and proof functions keep it.
//! * `allow`: per-item exceptions, `[{ file = "a/src/x.rs", item = "f" }]`: a `patterns` or
//!   `variants` finding inside the item `item` of `file` (the innermost function whose lines hold
//!   it, a method being `Type::name` or its bare name; outside any function, the `const` or `static`
//!   holding it) is kept out. An entry that keeps out no finding of its file is itself a finding, so
//!   the list only shrinks as the sites go.
//!
//! ```toml
//! [ast.rules.bytes]
//! kind = "quarantined_syntax"
//! spec_signature_types = ["Seq<u8>"]
//! exclude = ["spec/**", "lib/plan/reader/**"]
//! reason = "outside the byte-boundary crates"
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::pattern::Pattern;
use crate::registry::{AstRule, Scope, params};
use crate::rules::modes::Modes;
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

/// Rule id.
pub const ID: &str = "quarantined_syntax";
/// One-line summary.
pub const SUMMARY: &str =
    "confine configured constructs and spec-signature types to allowlisted layers";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Allow {
    file: String,
    item: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Variant {
    #[serde(rename = "type")]
    ty: String,
    variant: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    patterns: Vec<String>,
    #[serde(default)]
    modes: Modes,
    #[serde(default)]
    allow: Vec<Allow>,
    #[serde(default)]
    spec_signature_types: Vec<String>,
    #[serde(default)]
    variants: Vec<Variant>,
    reason: Option<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    pats: Vec<Pattern>,
    types: Vec<String>,
    /// Per variant type, every name standing for it across the workspace (computed once per run).
    names: OnceLock<BTreeMap<String, BTreeSet<String>>>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or nothing to quarantine.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.patterns.is_empty() && p.spec_signature_types.is_empty() && p.variants.is_empty() {
        bail!("rule `{ID}`: set `patterns`, `spec_signature_types` or `variants`");
    }
    let pats = p
        .patterns
        .iter()
        .map(|s| Pattern::new(s).ok_or_else(|| anyhow!("rule `{ID}`: empty pattern")))
        .collect::<Result<_>>()?;
    let types = p
        .spec_signature_types
        .iter()
        .map(|t| t.split_whitespace().collect())
        .collect();
    Ok(Box::new(Rule {
        p,
        pats,
        types,
        names: OnceLock::new(),
    }))
}

/// For each type `ty`, the names standing for it in the workspace: itself, each `use .. as` rename
/// of one of them, and each `type` alias whose target names one of them, transitively.
fn type_names(files: &[ParsedFile], tys: &[&str]) -> BTreeMap<String, BTreeSet<String>> {
    let mut out = BTreeMap::new();
    for &ty in tys {
        let mut names = BTreeSet::from([ty.to_string()]);
        loop {
            let mut more = Vec::new();
            for f in files {
                for r in &f.use_renames {
                    if names.contains(&r.name) && !names.contains(&r.rename) {
                        more.push(r.rename.clone());
                    }
                }
                for a in &f.type_aliases {
                    if !names.contains(&a.name) && a.target_idents.iter().any(|t| names.contains(t))
                    {
                        more.push(a.name.clone());
                    }
                }
            }
            if more.is_empty() {
                break;
            }
            names.extend(more);
        }
        out.insert(ty.to_string(), names);
    }
    out
}

/// The name of the `const` or `static` item holding token `i` (outside any function), if any.
fn enclosing_const(toks: &[Tok], i: usize) -> Option<&str> {
    let mut depth = 0i32;
    let mut k = i;
    while k > 0 {
        k -= 1;
        match toks[k].kind {
            TokKind::Close => depth += 1,
            TokKind::Open if depth == 0 => break,
            TokKind::Open => depth -= 1,
            _ if depth == 0 && toks[k].is_punct(";") => break,
            _ => {}
        }
    }
    (k..i).find_map(|j| {
        let named = toks.get(j + 1).filter(|n| n.kind == TokKind::Ident)?;
        (toks[j].is_ident("const") || toks[j].is_ident("static")).then_some(named.text.as_str())
    })
}

/// One variant finding: where, and how the variant is spelled there.
struct VariantSite {
    line: u32,
    col: u32,
    tok: usize,
    spelling: String,
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    /// `variants` resolve the names standing for a type across the workspace.
    fn scope(&self) -> Scope {
        if self.p.variants.is_empty() {
            Scope::File
        } else {
            Scope::Workspace
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let reason = self
            .p
            .reason
            .as_deref()
            .unwrap_or("outside the layers allowed to use it");
        let help = self.p.help.as_deref().unwrap_or(
            "keep this construct in the allowlisted layers; express the code without it here",
        );
        let allows: Vec<&Allow> = self.p.allow.iter().filter(|a| a.file == f.path).collect();
        let mut used = vec![false; allows.len()];
        // The allow entry keeping out a finding at token `i`, if any.
        let allowed_at = |i: usize| -> Option<usize> {
            let t = &f.tokens[i];
            if let Some(func) = enclosing_fn(f, t.line) {
                let qualified = func
                    .impl_self
                    .as_ref()
                    .map(|s| format!("{s}::{}", func.name));
                return allows.iter().position(|a| {
                    a.item == func.name || qualified.as_deref() == Some(a.item.as_str())
                });
            }
            let item = enclosing_const(&f.tokens, i)?;
            allows.iter().position(|a| a.item == item)
        };
        for pat in &self.pats {
            for i in pat.find_all(&f.tokens) {
                let t = &f.tokens[i];
                if !self
                    .p
                    .modes
                    .admits_mode(enclosing_fn(f, t.line).map(|func| func.mode))
                {
                    continue;
                }
                if let Some(k) = allowed_at(i) {
                    used[k] = true;
                    continue;
                }
                out.push(
                    Diagnostic::at(&f.path, t.line, t.col, format!("`{}` {reason}", pat.text))
                        .help(help),
                );
            }
        }
        if !self.p.variants.is_empty() {
            let names = self.names.get_or_init(|| {
                let tys: Vec<&str> = self.p.variants.iter().map(|v| v.ty.as_str()).collect();
                type_names(&ctx.ws.files, &tys)
            });
            for v in &self.p.variants {
                for s in variant_sites(f, &names[&v.ty], v) {
                    if let Some(k) = allowed_at(s.tok) {
                        used[k] = true;
                        continue;
                    }
                    let msg = format!(
                        "`{}::{}`, named as {}, {reason}",
                        v.ty, v.variant, s.spelling
                    );
                    out.push(Diagnostic::at(&f.path, s.line, s.col, msg).help(help));
                }
            }
        }
        for (a, _) in allows.iter().zip(&used).filter(|(_, u)| !**u) {
            out.push(
                Diagnostic::at(
                    &f.path,
                    1,
                    1,
                    format!("allow entry `{}` keeps out no finding", a.item),
                )
                .help("remove the entry: the item has no quarantined construct left (or is gone)"),
            );
        }
        for func in f.fns.iter().filter(|x| x.mode == FnMode::Spec) {
            for (ty, shown) in self.types.iter().zip(&self.p.spec_signature_types) {
                if contains_type(&func.signature, ty) {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            func.line,
                            func.col,
                            format!(
                                "`{shown}` in the signature of `spec fn {}` {reason}",
                                func.name
                            ),
                        )
                        .help(help),
                    );
                }
            }
        }
    }
}

/// Every spelling of variant `v` in `f`, given the names standing for its type.
fn variant_sites(f: &ParsedFile, names: &BTreeSet<String>, v: &Variant) -> Vec<VariantSite> {
    let toks = &f.tokens;
    let mut out = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        let path_to_variant = toks.get(i + 1).is_some_and(|n| n.is_punct(":"))
            && toks.get(i + 2).is_some_and(|n| n.is_punct(":"))
            && toks.get(i + 3).is_some_and(|n| n.is_ident(&v.variant));
        if !path_to_variant || t.kind != TokKind::Ident {
            continue;
        }
        let spelling = if names.contains(&t.text) {
            Some(format!("`{}::{}`", t.text, v.variant))
        } else if t.is_ident("Self") {
            enclosing_fn(f, t.line)
                .and_then(|func| func.impl_self.as_deref())
                .map(|s| s.split(['<', ' ']).next().unwrap_or(s))
                .filter(|s| names.contains(*s))
                .map(|s| format!("`Self::{}` in `impl {s}`", v.variant))
        } else {
            None
        };
        if let Some(spelling) = spelling {
            out.push(VariantSite {
                line: t.line,
                col: t.col,
                tok: i,
                spelling,
            });
        }
    }
    // Imports by name or by glob: `use` paths ending in `<name>::<variant>` or `<name>::*`.
    for u in &f.use_paths {
        let mut segs = u.path.rsplit("::");
        let (Some(last), Some(owner)) = (segs.next(), segs.next()) else {
            continue;
        };
        if !names.contains(owner) || (last != v.variant && last != "*") {
            continue;
        }
        let tok = toks
            .iter()
            .position(|t| t.line == u.line && t.col == u.col)
            .unwrap_or(0);
        let how = if last == "*" {
            "a glob import"
        } else {
            "an import"
        };
        out.push(VariantSite {
            line: u.line,
            col: u.col,
            tok,
            spelling: format!("{how} (`use {}`) that hides its later uses", u.path),
        });
    }
    out.sort_by_key(|s| (s.line, s.col));
    out
}

/// The innermost function of `f` whose lines hold `line`.
fn enclosing_fn(f: &ParsedFile, line: u32) -> Option<&FnInfo> {
    f.fns
        .iter()
        .filter(|x| x.line <= line && line <= x.end_line)
        .min_by_key(|x| x.end_line - x.line)
}

/// `sig` contains the type `ty` as whole tokens (`Seq<u8>` is not in `MySeq<u8>`).
fn contains_type(sig: &str, ty: &str) -> bool {
    sig.match_indices(ty).any(|(i, _)| {
        let before = sig[..i].chars().next_back();
        let after = sig[i + ty.len()..].chars().next();
        !before.is_some_and(|c| c.is_alphanumeric() || c == '_')
            && !after.is_some_and(|c| c.is_alphanumeric() || c == '_')
    })
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn choose_and_nlarith() {
        let src = "// choose| in a comment\nverus! { spec fn f() -> int { choose|x: int| x > 0 }\n\
                   proof fn g(a: int) by (nonlinear_arith) {} }\nconst S: &str = \"choose|integer_ring\";\n";
        let d = check_snippet(
            "quarantined_syntax",
            "patterns = [\"choose|\", \"nonlinear_arith\", \"integer_ring\"]",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn modes_judge_patterns_only_inside_functions_of_those_modes() {
        // `arbitrary()` in an exec fn (in its `proof { }` block and in a `Ghost(..)`, an exec method,
        // and one nested in an exec fn's closure) is refused; in a spec fn, a proof fn and a const
        // outside any function it is not.
        let src = "verus! {\nspec fn s() -> int { arbitrary() }\nproof fn p() { let x: int = arbitrary(); }\n\
                   fn e() {\n    proof { let y: int = arbitrary(); }\n    let g: Ghost<int> = Ghost(arbitrary());\n}\n\
                   impl S {\n    fn m(&self) -> Ghost<int> { Ghost(arbitrary()) }\n}\n\
                   fn c() {\n    let f = || { let _z: Ghost<int> = Ghost(arbitrary()); };\n}\n}\n\
                   const K: u8 = arbitrary();\n";
        let d = check_snippet(
            "quarantined_syntax",
            "patterns = [\"arbitrary()\"]\nmodes = [\"exec\"]",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        let lines: Vec<u32> = d.iter().map(|x| x.line).collect();
        assert_eq!(lines, [5, 6, 9, 12], "{d:#?}");
        // Without `modes`, every site is judged (control).
        let all = check_snippet(
            "quarantined_syntax",
            "patterns = [\"arbitrary()\"]",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(all.len(), 7, "{all:#?}");
        // An unknown mode is a config error.
        assert!(
            check_snippet(
                "quarantined_syntax",
                "patterns = [\"arbitrary()\"]\nmodes = [\"ghost\"]",
                &[("lib/a/src/lib.rs", src)],
            )
            .is_err()
        );
    }

    #[test]
    fn seq_u8_in_spec_signatures_only() {
        let src = "verus! {\nspec fn a(b: Seq<u8>) -> bool { true }\nspec fn r() -> Seq<u8> { seq![] }\n\
                   spec fn ok(b: Seq<u64>, c: MySeq<u8>) -> bool { true }\nfn exec_ok(b: Seq<u8>) {}\n}\n";
        let d = check_snippet(
            "quarantined_syntax",
            "spec_signature_types = [\"Seq<u8>\"]",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }

    #[test]
    fn allow_keeps_out_one_item_and_reports_an_unused_entry() {
        let src = "verus! {\nfn named(x: u8)\n    requires x > 0,\n{\n}\n\nfn other(x: u8)\n    requires x > 0,\n{\n}\n\n\
                   impl S {\nfn m(x: u8)\n    requires x > 0,\n{\n}\n}\n}\n";
        let cfg = "patterns = [\"requires\"]\nallow = [{ file = \"lib/a/src/lib.rs\", item = \"named\" }, \
                   { file = \"lib/a/src/lib.rs\", item = \"S::m\" }, { file = \"lib/a/src/lib.rs\", item = \"gone\" }, \
                   { file = \"lib/b/src/lib.rs\", item = \"other\" }]";
        let d = check_snippet("quarantined_syntax", cfg, &[("lib/a/src/lib.rs", src)]).unwrap();
        let msgs: Vec<&str> = d.iter().map(|x| x.message.as_str()).collect();
        // `other` is allowed only in lib/b, so its site in lib/a stays; `gone` keeps out nothing.
        assert_eq!(msgs.len(), 2, "{d:#?}");
        assert!(msgs.iter().any(|m| m.contains("`requires`")), "{d:#?}");
        assert!(
            msgs.iter()
                .any(|m| m.contains("allow entry `gone` keeps out no finding")),
            "{d:#?}"
        );
        assert!(
            d.iter().any(|x| x.line == 8),
            "the `other` site stays: {d:#?}"
        );
    }

    #[test]
    fn a_variant_is_refused_in_every_spelling_and_allowed_per_item() {
        let mode = "pub enum Mode {\n    Dev,\n    Release,\n}\n\
                    pub fn is_on(m: Mode) -> bool {\n    match m {\n        Mode::Dev => false,\n        Mode::Release => true,\n    }\n}\n\
                    pub fn helper() -> Mode {\n    Mode::Release\n}\n";
        let use_site = "use m::Mode as M;\nuse m::Mode::*;\nuse m::Mode::{Dev as D};\ntype T = m::Mode;\n\
                        pub const PICK: m::Mode = m::Mode::Dev;\n\
                        fn a() { let _ = M::Dev; }\nfn b() { let _ = T::Dev; }\nfn c() { let _ = crate::m::Mode::Dev; }\n\
                        impl Mode {\n    fn d() -> Self {\n        Self::Dev\n    }\n}\n\
                        fn e() { let _ = Other::Dev; }\n";
        let cfg = "variants = [{ type = \"Mode\", variant = \"Dev\" }]\nallow = [\
                   { file = \"a/src/m.rs\", item = \"is_on\" }, { file = \"a/src/user.rs\", item = \"PICK\" }]";
        let d = check_snippet(
            "quarantined_syntax",
            cfg,
            &[("a/src/m.rs", mode), ("a/src/user.rs", use_site)],
        )
        .unwrap();
        let got: Vec<(&str, u32)> = d
            .iter()
            .map(|x| (x.file.as_deref().unwrap_or(""), x.line))
            .collect();
        // `is_on`'s pattern and the `PICK` const are allowed items; `Other::Dev` names another type.
        assert_eq!(
            got,
            [
                ("a/src/user.rs", 2),
                ("a/src/user.rs", 3),
                ("a/src/user.rs", 6),
                ("a/src/user.rs", 7),
                ("a/src/user.rs", 8),
                ("a/src/user.rs", 11)
            ],
            "{d:#?}"
        );
        assert!(
            d[0].message.contains("a glob import (`use m::Mode::*`)"),
            "{d:#?}"
        );
        assert!(
            d[1].message.contains("an import (`use m::Mode::Dev`)"),
            "{d:#?}"
        );
        assert!(d[2].message.contains("named as `M::Dev`"), "{d:#?}");
        assert!(
            d[5].message.contains("`Self::Dev` in `impl Mode`"),
            "{d:#?}"
        );
        let no_allow = check_snippet(
            "quarantined_syntax",
            "variants = [{ type = \"Mode\", variant = \"Dev\" }]",
            &[("a/src/m.rs", mode)],
        )
        .unwrap();
        assert_eq!(
            no_allow.len(),
            1,
            "the match arm, with no allow entry: {no_allow:#?}"
        );
    }

    #[test]
    fn exclude_is_the_allowlist() {
        let src = "verus! { spec fn f() -> int { choose|x: int| x > 0 } }";
        let d = check_snippet(
            "quarantined_syntax",
            "patterns = [\"choose|\"]\nexclude = [\"spec/**\"]",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
