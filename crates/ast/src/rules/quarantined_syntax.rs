//! `quarantined_syntax`: confine constructs to the layers allowed to use them. The instance's
//! `exclude` is the allowlist.
//!
//! * `patterns`: token patterns anywhere in code (`choose|`, `nonlinear_arith`, `integer_ring`).
//! * `modes`: the function modes `patterns` are refused in (`["spec", "exec"]` allows them in proof
//!   functions); default: everywhere. Code outside every function, such as a `spec const`, is always
//!   judged.
//! * `spec_signature_types`: types that may not appear in a `spec fn` signature (`Seq<u8>`:
//!   raw bytes stay at the byte boundary).
//! * `unseen_spec_items = true`: every `spec fn` or `spec const` that is only a name, `uninterp` or with `external_body`, which is
//!   the same thing to the verifier ([`crate::unseen`]). `modes` does not touch it.
//! * `variants`: enum variants named only where allowed, `[{ type = "Mode", variant = "Dev" }]`, in
//!   every spelling that reaches them: `Mode::Dev` (path-qualified too), `N::Dev` for a name `N`
//!   standing for `Mode` anywhere in the workspace (a `use .. as N` rename or a `type N = ..` alias
//!   naming it, transitively), `Self::Dev` in a function of an `impl` of one of those names, and a
//!   `use` importing the variant by name (`use ..::Mode::Dev`, `use ..::Mode::{Dev}`, with or without
//!   `as`) or all of them (`use ..::Mode::*`), which would hide its later bare uses.
//! * `allow`: per-item exceptions, `[{ file = "a/src/x.rs", item = "f" }]`: a `patterns`, `unseen_spec_items` or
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
use crate::names::{NameKind, NameParam};
use crate::parse::{FnInfo, FnMode, ParsedFile, Tok, TokKind};
use crate::pattern::Pattern;
use crate::registry::{AstRule, Scope, params};
use crate::rules::modes::Modes;
use crate::unseen;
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
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("patterns", NameKind::Words),
    NameParam::new("spec_signature_types", NameKind::Words),
    NameParam::new("variants[].type", NameKind::Type),
    NameParam::new("variants[].variant", NameKind::Item),
];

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
    unseen_spec_items: bool,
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
    if p.patterns.is_empty()
        && p.spec_signature_types.is_empty()
        && p.variants.is_empty()
        && !p.unseen_spec_items
    {
        bail!(
            "rule `{ID}`: set `patterns`, `spec_signature_types`, `unseen_spec_items` or `variants`"
        );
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

impl Rule {
    /// The findings of `spec_signature_types`.
    fn check_signatures(
        &self,
        f: &ParsedFile,
        reason: &str,
        help: &str,
        out: &mut Vec<Diagnostic>,
    ) {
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
        let aliases = ctx.ws.aliases(f);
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
            for i in pat.find_in(f, aliases) {
                let t = &f.tokens[i];
                if enclosing_fn(f, t.line).is_some_and(|func| !self.p.modes.has(func.mode)) {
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
        if self.p.unseen_spec_items {
            for s in unseen::sites(f) {
                if let Some(k) = allowed_at(s.name) {
                    used[k] = true;
                    continue;
                }
                let t = &f.tokens[s.name];
                out.push(
                    Diagnostic::at(&f.path, t.line, t.col, format!("{} {reason}", s.shown()))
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
        self.check_signatures(f, reason, help, out);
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
        let spelling = if names.contains(t.text.as_str()) {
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

    /// The lines with a finding of `unseen_spec_items` in `src`, under `more` parameters.
    fn unseen(src: &str, more: &str) -> Vec<(u32, String)> {
        let cfg = format!("unseen_spec_items = true\nreason = \"here\"\n{more}");
        check_snippet("quarantined_syntax", &cfg, &[("lib/a/src/lib.rs", src)])
            .unwrap()
            .into_iter()
            .map(|d| (d.line, d.message))
            .collect()
    }

    #[test]
    fn both_forms_of_an_unseen_specification_are_refused() {
        // Each is one line, and refused.
        let refused = [
            "uninterp spec fn f(x: int) -> int;",
            "pub uninterp spec fn f(x: int) -> int;",
            "#[verifier::external_body] spec fn f() -> int { arbitrary() }",
            "#[verifier::external_body] pub closed spec fn f() -> int { 0 }",
            "#[verifier(external_body)] pub(crate) closed spec fn f() -> int { arbitrary() }",
            "#[external_body] pub(super) open(crate) spec fn f() -> int { arbitrary() }",
            "#[verifier::external_body] pub(in crate::a) spec(checked) fn f() -> int { arbitrary() }",
            "#[verifier::external_body] #[verifier::reject_recursive_types(T)] #[allow(a, reason = \"b]\")] spec fn f<T>() -> T { arbitrary() }",
            "#[allow(dead_code)] #[verifier::external_body] /* a word */ spec fn f() -> int { arbitrary() }",
            "#[cfg_attr(verus_keep_ghost, verifier::external_body)] spec fn f() -> int { arbitrary() }",
            "impl A { #[verifier::external_body] pub closed spec fn f(&self) -> int { arbitrary() } }",
            "trait B { #[verifier::external_body] spec fn f(&self) -> int { arbitrary() } }",
            "#[verifier::external_body] pub spec const F: int = arbitrary();",
            "spec fn f() -> int { #![verifier::external_body] arbitrary() }",
            "pub closed spec fn f() -> int { #![verifier::opaque] #![verifier(external_body)] arbitrary() }",
            "spec fn f(x: int) -> int recommends ({ x > 0 }) { #![verifier::external_body] arbitrary() }",
            "impl A { spec fn f(&self) -> int { #![verifier::external_body] arbitrary() } }",
            "spec fn f() -> int recommends forall|x: int| #[trigger] p(x) { #![verifier::external_body] arbitrary() }",
            "#[verifier::spec] #[verifier::external_body] pub fn f() -> int { arbitrary() }",
            "#[verifier::external_body] #[verifier(spec)] pub fn f() -> int { arbitrary() }",
            "#[verus::internal(spec)] pub fn f() -> int { #![verifier::external_body] arbitrary() }",
        ];
        for src in refused {
            let got = unseen(&format!("verus! {{\n{src}\n}}\n"), "");
            assert!(got.len() == 1 && got[0].0 == 2, "{src}: {got:?}");
            let word = if src.contains("uninterp") {
                "`uninterp spec fn` here"
            } else if src.contains("const F") {
                "`external_body` on a `spec const` here"
            } else {
                "`external_body` on a `spec fn` here"
            };
            assert_eq!(got[0].1, word, "{src}");
        }
        // In the body of a macro, too, whatever its name is there.
        let made = "macro_rules! m { ($n:ident) => { verus! {\n#[verifier::external_body] pub closed spec fn $n() -> int { arbitrary() }\n} } }\n";
        assert_eq!(unseen(made, "").len(), 1);
    }

    #[test]
    fn what_is_defined_or_not_a_specification_passes() {
        for src in [
            "#[verifier::external_body] fn f() -> u8 { 0 }",
            "#[verifier::external_body] pub exec fn f() -> u8 { 0 }",
            "#[verifier::external_body] proof fn f() ensures true { }",
            "#[verifier::external_body] pub broadcast proof fn f() ensures true { }",
            "#[verifier::external_body] struct S(u8); spec fn f() -> int { 0 }",
            "#[verifier::external_body] fn g() { } #[verifier::opaque] pub open spec fn f() -> int { 0 }",
            "#[verifier::external_body] pub const F: u8 = 0;",
            "pub open spec fn f(external_body: int) -> int { external_body }",
            "// #[verifier::external_body]\nspec fn f() -> int { 0 }",
            "/// #[verifier::external_body]\nspec fn f() -> int { 0 }",
            "#[doc = \"external_body\"] spec fn f() -> int { 0 }",
            "#[verifier::when_used_as_spec(spec)] #[verifier::external_body] pub fn f() -> u8 { 0 }",
            "fn f() -> u8 { #![verifier::external_body] 0 }",
            "spec fn f() -> int { 0 } fn g() -> u8 { #![verifier::external_body] 0 }",
            "spec fn f() -> int { 0 } impl A { fn g() -> u8 { #![verifier::external_body] 0 } }",
            "trait B { spec fn f(&self) -> int; fn g() -> u8 { #![verifier::external_body] 0 } }",
            "spec fn f() -> bool { forall|x: int| #![trigger external_body(x)] external_body(x) }",
        ] {
            assert_eq!(unseen(&format!("verus! {{\n{src}\n}}\n"), ""), [], "{src}");
        }
    }

    #[test]
    fn a_pinned_unseen_specification_passes_in_its_own_file_alone() {
        let src = "verus! {\n#[verifier::external_body]\npub closed spec fn f() -> int { arbitrary() }\npub uninterp spec fn g() -> int;\n\
                   impl A {\n#[verifier::external_body]\nspec fn h(&self) -> int { arbitrary() }\n}\n}\n";
        let pin = |file: &str, item: &str| format!("{{ file = \"{file}\", item = \"{item}\" }}");
        let (own, other) = ("lib/a/src/lib.rs", "lib/a/src/b.rs");
        let all = [pin(own, "f"), pin(own, "g"), pin(own, "A::h")].join(", ");
        assert_eq!(unseen(src, &format!("allow = [{all}]")), []);
        let lines = |allow: String| -> Vec<u32> {
            unseen(src, &format!("allow = [{allow}]"))
                .iter()
                .map(|d| d.0)
                .collect()
        };
        assert_eq!(lines([pin(own, "f"), pin(own, "g")].join(", ")), [7]);
        assert_eq!(lines(pin(other, "f")), [3, 4, 7]);
        // A pin whose function is defined by now is a finding.
        let defined = "verus! {\npub open spec fn f() -> int { 0 }\n}\n";
        let got = unseen(defined, &format!("allow = [{}]", pin(own, "f")));
        assert!(
            got.len() == 1 && got[0].1.contains("keeps out no finding"),
            "{got:?}"
        );
    }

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
    fn modes_judge_the_enclosing_function_and_code_outside_one() {
        let src = "verus! {\nspec const K: int = choose|x: int| x > 0;\nspec fn s() -> int { choose|x: int| x > 0 }\n\
                   proof fn p() { let y = choose|x: int| x > 0; }\nfn e() { let ghost y = choose|x: int| x > 0; }\n\
                   fn block() {\n    proof { let y = choose|x: int| x > 0; }\n}\n}\n";
        let lines = |cfg: &str| -> Vec<u32> {
            check_snippet("quarantined_syntax", cfg, &[("lib/a/src/lib.rs", src)])
                .unwrap()
                .iter()
                .map(|d| d.line)
                .collect()
        };
        assert_eq!(lines("patterns = [\"choose|\"]"), [2, 3, 4, 5, 7]);
        // Only the proof function is free: a `proof` block of an exec function is not one.
        assert_eq!(
            lines("patterns = [\"choose|\"]\nmodes = [\"spec\", \"exec\"]"),
            [2, 3, 5, 7]
        );
        assert_eq!(
            lines("patterns = [\"choose|\"]\nmodes = [\"spec\"]"),
            [2, 3]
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
