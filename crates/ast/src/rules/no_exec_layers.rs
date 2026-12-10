//! `no_exec_layers`: no executable function in the files an instance includes (a specification
//! layer holds only `spec` and `proof` functions).
//!
//! ```toml
//! [ast.rules.no-exec-in-spec]
//! kind = "no_exec_layers"
//! include = ["spec/**"]
//! explicit_only = false   # true: only `exec fn` counts, not a function with no mode
//! ```

use crate::diag::Diagnostic;
use crate::parse::{FnMode, ParsedFile};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "no_exec_layers";
/// One-line summary.
pub const SUMMARY: &str =
    "forbid executable functions (`exec fn`, or `fn` with no mode) in the included layers";

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    explicit_only: bool,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule(params(ID, t)?)))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for func in f
            .fns
            .iter()
            .filter(|x| x.mode == FnMode::Exec && (x.explicit_mode || !self.0.explicit_only))
        {
            let what = if func.explicit_mode {
                "`exec fn`"
            } else {
                "a function with no mode (executable)"
            };
            out.push(
                Diagnostic::at(&f.path, func.line, func.col, format!("{what} `{}` in a specification-only layer", func.name))
                    .help("make it a `spec fn` or `proof fn`, or move the executable code to a library layer"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn flags_exec_and_default_mode() {
        let src = "verus! { spec fn s() -> int { 1 } proof fn p() {} exec fn e() {} fn d() {} }\nfn plain() {}\n";
        let d = check_snippet("no_exec_layers", "", &[("spec/a/src/lib.rs", src)]).unwrap();
        let names: Vec<_> = d
            .iter()
            .map(|d| d.message.split('`').rev().nth(1).unwrap_or("").to_string())
            .collect();
        assert_eq!(names, ["e", "d", "plain"], "{d:#?}");
    }

    #[test]
    fn explicit_only_and_tests_skipped() {
        let src =
            "verus! { exec fn e() {} fn d() {} }\n#[cfg(test)]\nmod tests { exec fn t() {} }\n";
        let d = check_snippet(
            "no_exec_layers",
            "explicit_only = true",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("`e`"));
    }
}
