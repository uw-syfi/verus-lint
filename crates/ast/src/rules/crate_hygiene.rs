//! `crate_hygiene`: size caps and small structural rules for the crates an instance includes.
//!
//! ```toml
//! [ast.rules.size]
//! kind = "crate_hygiene"
//! tests = true                       # count test code toward the caps
//! max_crate_lines = 8000             # all lines of the crate's included files
//! max_crate_non_test_lines = 3500    # lines outside test code
//! max_file_lines = 1000
//!
//! [ast.rules.hygiene]
//! kind = "crate_hygiene"
//! include = ["lib/**", "spec/**"]
//! forbid_macros = ["println", "eprintln", "dbg"]
//! forbid_identifiers = { pattern = "(?i)foo|bar", strings = true }   # identifiers and string contents
//! forbid_crate_names = "(?i)(^|[-_])tmp([-_]|$)"
//! const_true_predicates = ["wf"]     # an exec `fn wf(..) -> bool { true }` checks nothing
//! test_modules_gated = true          # `mod tests;` needs `#[cfg(test)]`
//! forbid_verus = true                # no `verus!` and no `proof fn` (a data-only layer)
//! max_rlimit = 10                    # no `#[verifier::rlimit(N)]` above N (or `infinity`)
//! verified_needs_verus = true         # a crate with `[package.metadata.verus] verify = true` verifies something
//! ```
//!
//! `verified_needs_verus`: a crate whose manifest sets `[package.metadata.verus] verify = true` must
//! hold something Verus sees, outside test code: a `verus!` block, or an item compiled only for
//! Verus (`#[cfg(verus_keep_ghost)]`, such as a facade's ghost re-exports). A crate with neither is
//! counted as verified while `cargo verus` checks nothing in it, so it is a finding, named by
//! crate. The planted-control guard `#[cfg(all(feature = "mutant", not(verus_keep_ghost)))]` names
//! the flag only negatively and does not count.

use crate::diag::Diagnostic;
use crate::parse::{FnMode, ParsedFile, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{CrateInfo, WorkspaceCtx};
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "crate_hygiene";
/// One-line summary.
pub const SUMMARY: &str = "crate and file size caps, forbidden macros/identifiers/crate names, constant wf, gated test modules";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct IdentCfg {
    pattern: String,
    #[serde(default = "yes")]
    strings: bool,
    help: Option<String>,
}

const fn yes() -> bool {
    true
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    max_crate_lines: Option<u64>,
    max_crate_non_test_lines: Option<u64>,
    max_file_lines: Option<u32>,
    #[serde(default)]
    forbid_macros: Vec<String>,
    forbid_identifiers: Option<IdentCfg>,
    forbid_crate_names: Option<String>,
    #[serde(default)]
    const_true_predicates: Vec<String>,
    #[serde(default)]
    test_modules_gated: bool,
    #[serde(default)]
    forbid_verus: bool,
    max_rlimit: Option<f64>,
    #[serde(default)]
    verified_needs_verus: bool,
}

struct Rule {
    p: Params,
    ident: Option<regex::Regex>,
    crate_name: Option<regex::Regex>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or a bad regular expression.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let ident = p
        .forbid_identifiers
        .as_ref()
        .map(|c| regex::Regex::new(&c.pattern))
        .transpose()?;
    let crate_name = p
        .forbid_crate_names
        .as_deref()
        .map(regex::Regex::new)
        .transpose()?;
    Ok(Box::new(Rule {
        p,
        ident,
        crate_name,
    }))
}

/// `f` holds something Verus sees, outside test code (test code too when `in_tests`): a `verus!`
/// block, or an attribute that names `verus_keep_ghost` other than as `not(verus_keep_ghost)` (an
/// item compiled only for Verus).
fn checks_something(f: &ParsedFile, in_tests: bool) -> bool {
    let judged = |line: u32| in_tests || !f.is_test_line(line);
    let ghost_only = |a: &str| {
        a.replace(' ', "")
            .replace("not(verus_keep_ghost)", "")
            .contains("verus_keep_ghost")
    };
    (in_tests || !f.is_test_file)
        && (f.macros.iter().any(|m| m.name == "verus" && judged(m.line))
            || f.attrs.iter().any(|a| {
                !f.is_test_line(a.line)
                    && (a.path == "cfg" || a.path == "cfg_attr")
                    && ghost_only(&a.args)
            }))
}

/// The contents of a string literal token (`"..."`, `r#".."#`, `b".."`); `None` for other literals.
fn string_body(lit: &str) -> Option<&str> {
    let s = lit.trim_start_matches(['b', 'c']);
    let s = s.strip_prefix('r').map_or(s, |r| r.trim_matches('#'));
    s.strip_prefix('"')?.strip_suffix('"')
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        let p = &self.p;
        if p.max_crate_lines.is_some()
            || p.max_crate_non_test_lines.is_some()
            || p.forbid_crate_names.is_some()
            || p.verified_needs_verus
        {
            Scope::Crate
        } else {
            Scope::File
        }
    }

    fn check_file(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if let Some(max) = self.p.max_file_lines
            && f.lines > max
        {
            out.push(
                Diagnostic::at(
                    &f.path,
                    0,
                    0,
                    format!("file has {} lines (cap {max})", f.lines),
                )
                .help("split the file by concern"),
            );
        }
        for m in f
            .macros
            .iter()
            .filter(|m| self.p.forbid_macros.contains(&m.name))
        {
            out.push(
                Diagnostic::at(
                    &f.path,
                    m.line,
                    m.col,
                    format!("`{}!` in library code", m.name),
                )
                .help(
                    "return the information to the caller, or log through the engine's own channel",
                ),
            );
        }
        self.identifiers(f, out);
        self.wf_const(f, out);
        self.test_gate(f, ctx, out);
        self.verus(f, out);
        self.rlimit(f, out);
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        self.crates(ctx, out);
    }
}

impl Rule {
    fn identifiers(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        if let (Some(re), Some(cfg)) = (&self.ident, &self.p.forbid_identifiers) {
            let help = cfg
                .help
                .as_deref()
                .unwrap_or("take the value as data or a parameter instead of naming it here");
            for t in &f.tokens {
                let text = match t.kind {
                    TokKind::Ident => t.text.as_str(),
                    TokKind::Literal if cfg.strings => match string_body(&t.text) {
                        Some(s) => s,
                        None => continue,
                    },
                    _ => continue,
                };
                if let Some(m) = re.find(text) {
                    out.push(
                        Diagnostic::at(
                            &f.path,
                            t.line,
                            t.col,
                            format!("forbidden name `{}` in `{}`", m.as_str(), t.text),
                        )
                        .help(help),
                    );
                }
            }
        }
    }

    fn wf_const(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        for func in f.fns.iter().filter(|x| {
            x.mode == FnMode::Exec
                && x.body_is_true
                && self.p.const_true_predicates.contains(&x.name)
        }) {
            if func.output == "bool" || func.output.ends_with(":bool)") {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        func.line,
                        func.col,
                        format!("exec `fn {}` returns the constant `true`", func.name),
                    )
                    .help("state the real predicate (a spec fn) or delete it"),
                );
            }
        }
    }

    fn test_gate(&self, f: &ParsedFile, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if self.p.test_modules_gated && !f.is_test_file {
            let parent = f.path.rsplit_once('/').map_or("", |(d, _)| d);
            for m in f.mods.iter().filter(|m| m.external && !m.cfg_test) {
                let target = m.path_attr.as_ref().map_or_else(
                    || format!("{parent}/{}.rs", m.name),
                    |p| format!("{parent}/{p}"),
                );
                let target = target.trim_start_matches('/');
                if (m.path_attr.is_none() && (m.name == "tests" || m.name == "test"))
                    || ctx.is_test_path(target)
                {
                    out.push(
                        Diagnostic::at(&f.path, m.line, m.col, format!("`mod {};` declares a test-only file without `#[cfg(test)]`", m.name))
                            .help("add `#[cfg(test)]`: rules skip test files, which is sound only if they compile for tests alone"),
                    );
                }
            }
        }
    }

    fn verus(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        if self.p.forbid_verus {
            for m in f.macros.iter().filter(|m| m.name == "verus") {
                out.push(
                    Diagnostic::at(&f.path, m.line, m.col, "`verus!` in a data-only layer")
                        .help("move proofs and specifications to a verified layer"),
                );
            }
            for func in f.fns.iter().filter(|x| x.mode == FnMode::Proof) {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        func.line,
                        func.col,
                        format!("`proof fn {}` in a data-only layer", func.name),
                    )
                    .help("move proofs and specifications to a verified layer"),
                );
            }
        }
    }

    fn rlimit(&self, f: &ParsedFile, out: &mut Vec<Diagnostic>) {
        let Some(max) = self.p.max_rlimit else { return };
        for a in &f.attrs {
            let value = match a.path.as_str() {
                "verifier::rlimit" => a.args.as_str(),
                "verifier" => match a
                    .args
                    .strip_prefix("rlimit(")
                    .and_then(|r| r.strip_suffix(')'))
                {
                    Some(v) => v,
                    None => continue,
                },
                _ => continue,
            };
            let over = value
                .replace('_', "")
                .parse::<f64>()
                .map_or(true, |n| n > max);
            if over {
                out.push(
                    Diagnostic::at(&f.path, a.line, a.col, format!("`rlimit({value})` is above the cap {max}"))
                        .help("an attribute may lower a function's solver budget, never raise it: split the proof instead"),
                );
            }
        }
    }

    /// `verified_needs_verus` for the verified crate `c`, over every file of the crate (the whole
    /// crate is what `cargo verus` verifies, so `include`, `exclude` and `tests` do not narrow it).
    /// A crate of test files only (an integration-test crate) is judged on its test code.
    fn verified_crate(c: &CrateInfo, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let files: Vec<&ParsedFile> = c.files.iter().map(|&i| &ctx.ws.files[i]).collect();
        let test_crate = files.iter().all(|f| f.is_test_file);
        if files.iter().any(|f| checks_something(f, test_crate)) {
            return;
        }
        let at = if c.dir.is_empty() {
            "Cargo.toml".to_string()
        } else {
            format!("{}/Cargo.toml", c.dir)
        };
        out.push(
            Diagnostic::workspace(format!(
                "{at}: crate `{}` sets [package.metadata.verus] verify = true but has no `verus!` block and no \
                 `cfg(verus_keep_ghost)` item (Verus checks nothing in it)",
                c.name
            ))
            .help("prove something in it, or set verify = false so its files count as trusted plain Rust"),
        );
    }

    fn crates(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for c in ctx.crates() {
            if self.p.verified_needs_verus && c.verified {
                Self::verified_crate(c, ctx, out);
            }
            let mut files = ctx.crate_files(c).peekable();
            if files.peek().is_none() {
                continue;
            }
            let (all, prod) = files.fold((0u64, 0u64), |a, f| {
                (a.0 + u64::from(f.lines), a.1 + u64::from(f.non_test_lines))
            });
            let at = if c.dir.is_empty() {
                "Cargo.toml".to_string()
            } else {
                format!("{}/Cargo.toml", c.dir)
            };
            if let Some(m) = self.p.max_crate_lines
                && all > m
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "{at}: crate `{}` has {all} lines (cap {m})",
                        c.name
                    ))
                    .help("split the crate by concern"),
                );
            }
            if let Some(m) = self.p.max_crate_non_test_lines
                && prod > m
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "{at}: crate `{}` has {prod} non-test lines (cap {m})",
                        c.name
                    ))
                    .help("split the crate by concern"),
                );
            }
            if let Some(re) = &self.crate_name
                && let Some(m) = re.find(&c.name)
            {
                out.push(
                    Diagnostic::workspace(format!(
                        "{at}: crate name `{}` contains the forbidden name `{}`",
                        c.name,
                        m.as_str()
                    ))
                    .help("name the crate for what it does, not for a milestone or a model"),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const VERIFIED: &str = "[package]\nname = \"a\"\n[package.metadata.verus]\nverify = true\n";

    #[test]
    fn a_verified_crate_verus_never_sees_is_refused() {
        let cfg = "verified_needs_verus = true";
        let plain = "pub fn f() -> u8 { 1 }\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", plain)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("crate `a` sets [package.metadata.verus] verify = true"),
            "{d:#?}"
        );
        // Verus code only in test code, and the planted-control guard (the flag named only negatively): still
        // nothing Verus sees.
        let empty = "#[cfg(all(feature = \"mutant\", not(verus_keep_ghost)))]\n::core::compile_error!(\"x\");\n\
                     #[cfg(test)]\nmod t {\nverus! {\nfn k() {}\n}\n}\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", empty)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
    }

    #[test]
    fn a_verified_crate_with_verus_code_a_facade_or_an_unverified_crate_passes() {
        let cfg = "verified_needs_verus = true";
        let one = "verus! {\npub fn f() -> (r: u8) ensures r == 1 { 1 }\n}\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", one)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // A facade: no `verus!` of its own, but ghost re-exports compiled only for Verus.
        let facade = "pub use b::f;\n#[cfg(verus_keep_ghost)]\npub use b::spec_f;\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", facade)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        // An integration-test crate (test files only) is judged on its test code: with `verus!` it passes,
        // without it is refused.
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/tests/t.rs", one)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", VERIFIED), ("a/tests/t.rs", "fn t() {}\n")],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        let unverified = "[package]\nname = \"a\"\n";
        let plain = "pub fn f() -> u8 { 1 }\n";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/Cargo.toml", unverified), ("a/src/lib.rs", plain)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
        let d = check_snippet(
            "crate_hygiene",
            "max_file_lines = 100",
            &[("a/Cargo.toml", VERIFIED), ("a/src/lib.rs", plain)],
        )
        .unwrap();
        assert!(d.is_empty(), "off unless asked: {d:#?}");
    }

    #[test]
    fn rlimit_cap() {
        let src = "verus! {\n#[verifier::rlimit(20)]\nproof fn a() {}\n#[verifier(rlimit(infinity))]\nproof fn b() {}\n\
                   #[verifier::rlimit(5)]\nproof fn c() {}\n#[verifier::rlimit(10)]\nproof fn d() {}\n}\n";
        let d =
            check_snippet("crate_hygiene", "max_rlimit = 10", &[("a/src/lib.rs", src)]).unwrap();
        let lines: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(lines, [2, 4], "{d:#?}");
    }

    #[test]
    fn sizes() {
        let big = "fn f() {}\n".repeat(12);
        let cfg = "tests = true\nmax_file_lines = 10\nmax_crate_lines = 20\nmax_crate_non_test_lines = 12";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[("a/src/lib.rs", &big), ("a/src/tests.rs", &big)],
        )
        .unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert_eq!(m.len(), 3, "{m:#?}"); // two files over 10, crate over 20 lines; non-test 12 is at the cap
    }

    #[test]
    fn macros_identifiers_and_names() {
        let src = "// qwen in a comment is fine\n/// so is Qwen here\npub struct Qwen36Dims;\nfn f() { println!(\"deepseek\"); dbg!(1); }\n";
        let cfg = "forbid_macros = [\"println\", \"dbg\"]\nforbid_identifiers = { pattern = \"(?i)qwen|deep[-_.]?seek\" }\nforbid_crate_names = \"(?i)(^|[-_])g1([-_]|$)\"";
        let d = check_snippet(
            "crate_hygiene",
            cfg,
            &[
                ("lib/x-g1/Cargo.toml", "[package]\nname = \"x-g1\""),
                ("lib/x-g1/src/lib.rs", src),
            ],
        )
        .unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert_eq!(m.len(), 5, "{m:#?}");
        assert!(m.iter().any(|x| x.contains("`Qwen36Dims`")), "{m:#?}");
        assert!(m.iter().any(|x| x.contains("deepseek")), "{m:#?}");
        assert!(m.iter().any(|x| x.contains("crate name `x-g1`")), "{m:#?}");
    }

    #[test]
    fn wf_const_and_test_gate_and_verus() {
        let src = "fn wf(&self) -> bool { true }\nverus! { spec fn wf(&self) -> bool { true } fn wf2() -> (r: bool) { true } }\n\
                   mod tests;\n#[cfg(test)]\nmod test;\n#[path = \"tests/x.rs\"]\nmod x;\nmod real;\n";
        let cfg = "const_true_predicates = [\"wf\"]\ntest_modules_gated = true";
        let d = check_snippet("crate_hygiene", cfg, &[("a/src/lib.rs", src)]).unwrap();
        let m: Vec<_> = d.iter().map(|d| d.message.clone()).collect();
        assert_eq!(m.len(), 3, "{m:#?}");
        let d = check_snippet(
            "crate_hygiene",
            "forbid_verus = true",
            &[("models/m/src/lib.rs", "verus! { proof fn p() {} }")],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
    }
}
