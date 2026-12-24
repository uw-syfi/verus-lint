//! `require_main_call`: a binary's entry point calls one of the configured functions. Use it so
//! every server binary starts through the one verified serving loop.
//!
//! * `calls`: function names; `main` must call at least one (a path ending in the name counts).
//! * `function`: the entry point's name (default `main`).
//!
//! Only files that define a free function of that name are judged.
//!
//! ```toml
//! [ast.rules.served-by-the-loop]
//! kind = "require_main_call"
//! include = ["engines/*/src/main.rs", "engines/*/src/bin/*.rs"]
//! calls = ["run_server"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::ParsedFile;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "require_main_call";
/// One-line summary.
pub const SUMMARY: &str = "a binary's entry point calls one of the configured functions";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("calls", NameKind::Fn)];

fn default_function() -> String {
    "main".into()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    calls: Vec<String>,
    #[serde(default = "default_function")]
    function: String,
    help: Option<String>,
}

struct Rule(Params);

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or no call.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.calls.is_empty() {
        bail!("rule `{ID}`: `calls` is empty");
    }
    Ok(Box::new(Rule(p)))
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for func in f.fns.iter().filter(|x| {
            x.name == self.0.function
                && x.impl_self.is_none()
                && !x.in_trait
                && x.impl_trait.is_none()
        }) {
            let Some((a, b)) = func.body_span else {
                continue;
            };
            let body = f.tokens_between(a, b);
            let calls = body.windows(2).any(|w| {
                self.0.calls.iter().any(|c| w[0].is_ident(c))
                    && (w[1].is_punct("(") || w[1].is_punct(":"))
            });
            if !calls {
                let help = self.0.help.clone().unwrap_or_else(|| {
                    format!(
                        "start the program through `{}`",
                        self.0.calls.join("` or `")
                    )
                });
                out.push(
                    Diagnostic::at(
                        &f.path,
                        func.line,
                        func.col,
                        format!(
                            "`fn {}` never calls `{}`",
                            func.name,
                            self.0.calls.join("` or `")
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

    #[test]
    fn main_must_call() {
        let inst = "calls = [\"run_server\"]";
        let ok = "fn main() { let e = build(); tcb::http::run_server::<E>(e, cfg); }\n";
        let bad = "fn main() { let l = std::net::TcpListener::bind(\"x\"); serve(l); }\nfn run_server() {}\n";
        let lib = "pub fn helper() {}\n";
        let d = check_snippet(
            "require_main_call",
            inst,
            &[
                ("engines/a/src/main.rs", ok),
                ("engines/b/src/main.rs", bad),
                ("engines/c/src/lib.rs", lib),
            ],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].file.as_deref(), Some("engines/b/src/main.rs"));
    }
}
