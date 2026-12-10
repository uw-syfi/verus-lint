//! `no_wildcard_match_arm`: no catch-all `_ =>` arm that maps unknown values to a valid result.
//!
//! A decoder of raw codes (an FFI enum, a status word) must fail closed: an unknown code is an
//! error, never silently one of the known variants.
//!
//! * `functions`: a regex; only functions whose name matches (default: every function).
//! * `modes`: function modes judged (default all).
//! * `bindings`: also flag a bare binding arm (`other =>`) (default false).
//! * `fail_closed`: arm bodies that fail closed and are allowed, as token spellings matched at
//!   the start of the body (default `Err(`, `return Err(`, `None`, `return None`, `panic!`,
//!   `unreachable!`).
//!
//! ```toml
//! [ast.rules.ffi-decoders]
//! kind = "no_wildcard_match_arm"
//! include = ["ffi/**"]
//! modes = ["exec"]
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::{AstRule, params};
use crate::rules::modes::Modes;
use crate::workspace::WorkspaceCtx;
use anyhow::{Context, Result};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "no_wildcard_match_arm";
/// One-line summary.
pub const SUMMARY: &str = "no catch-all `_ =>` arm that maps unknown values to a valid result";

fn default_fail_closed() -> Vec<String> {
    [
        "Err(",
        "return Err(",
        "None",
        "return None",
        "panic!",
        "unreachable!",
    ]
    .map(String::from)
    .to_vec()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    functions: Option<String>,
    #[serde(default)]
    modes: Modes,
    #[serde(default)]
    bindings: bool,
    #[serde(default = "default_fail_closed")]
    fail_closed: Vec<String>,
}

struct Rule {
    p: Params,
    functions: Option<regex::Regex>,
    fail_closed: Vec<String>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or a bad `functions` regex.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let functions = p
        .functions
        .as_deref()
        .map(regex::Regex::new)
        .transpose()
        .with_context(|| format!("rule `{ID}`: `functions`"))?;
    let fail_closed = p
        .fail_closed
        .iter()
        .map(|s| s.split_whitespace().collect())
        .collect();
    Ok(Box::new(Rule {
        p,
        functions,
        fail_closed,
    }))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for arm in &f.arms {
            if arm.guarded
                || !(arm.wildcard || (self.p.bindings && arm.binding))
                || !self.p.modes.admits(arm.func.as_ref())
            {
                continue;
            }
            if let Some(re) = &self.functions
                && !arm
                    .func
                    .as_ref()
                    .is_some_and(|func| re.is_match(&func.name))
            {
                continue;
            }
            let body = arm.body.trim_start_matches('{');
            if self
                .fail_closed
                .iter()
                .any(|ok| body.starts_with(ok.as_str()))
            {
                continue;
            }
            let in_fn = arm
                .func
                .as_ref()
                .map_or_else(String::new, |func| format!(" in `{}`", func.name));
            out.push(
                Diagnostic::at(
                    &f.path,
                    arm.line,
                    arm.col,
                    format!(
                        "catch-all match arm{in_fn} maps every other value to `{}`",
                        arm.body
                    ),
                )
                .help("list the known values and fail closed on the rest (return an error)"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const SRC: &str = "fn decode(c: u32) -> Kind {\n  match c {\n    0 => Kind::A,\n    _ => Kind::B,\n  }\n}\n\
        fn decode_ok(c: u32) -> Result<Kind, E> {\n  match c {\n    0 => Ok(Kind::A),\n    _ => Err(E::Unknown(c)),\n  }\n}\n\
        fn other(c: u32) -> u32 {\n  match c {\n    0 => 1,\n    n => n,\n  }\n}\n\
        fn guarded(c: u32) -> u32 { match c { _ if c > 3 => 1, _ => { return Err(E) } } }\n";

    #[test]
    fn catch_all_arms() {
        let d = check_snippet("no_wildcard_match_arm", "", &[("ffi/a/src/lib.rs", SRC)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [4], "{d:#?}");
        let d = check_snippet(
            "no_wildcard_match_arm",
            "bindings = true",
            &[("ffi/a/src/lib.rs", SRC)],
        )
        .unwrap();
        assert_eq!(d.len(), 2, "{d:#?}");
        let d = check_snippet(
            "no_wildcard_match_arm",
            "functions = \"^other$\"",
            &[("ffi/a/src/lib.rs", SRC)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
