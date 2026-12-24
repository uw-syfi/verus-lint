//! `forbid_member_or_str`: configured names may not be read as a member nor spelled as a string.
//!
//! A read is a field or method (`.rms_norm_eps()`, `cfg.rope_theta`) or a string literal
//! (`"rope_theta"`); the instance's `include`/`exclude` say where the names may be read, so one
//! module stays the only reader of a value.
//!
//! * `members`: names read after a `.` (a field or a method call); `rms_norm_eps` matches
//!   `.rms_norm_eps` and `.rms_norm_eps()`, not `.rms_norm_eps_inv` (list that name too).
//! * `strings`: names spelled as a string literal (`"rope_theta"`). A string a `:` follows is a
//!   map key (a JSON fixture's), not a read, and passes.
//! * `pending`: workspace-relative files that still read a name, each to switch in its owner's
//!   change. Their findings are not reported; a pending file with no finding is a finding itself
//!   (drop it from the list), so the list only shrinks.
//! * `help`: where to read the value instead.
//!
//! ```toml
//! [ast.rules.config-numerics]
//! kind = "forbid_member_or_str"
//! exclude = ["core/runtime/model-spec/**"]
//! members = ["rope_theta", "rms_norm_eps"]
//! strings = ["rope_theta", "rms_norm_eps"]
//! pending = ["std/models/live/src/qwen36/dims.rs"]
//! help = "read the value from the model spec"
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "forbid_member_or_str";
/// One-line summary.
pub const SUMMARY: &str = "configured names may not be read as a member or spelled as a string";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("members", NameKind::Words)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    members: Vec<String>,
    #[serde(default)]
    strings: Vec<String>,
    #[serde(default)]
    pending: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, no name at all, or an empty name.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.members.is_empty() && p.strings.is_empty() {
        bail!("rule `{ID}`: neither `members` nor `strings` names anything");
    }
    if p.members
        .iter()
        .chain(&p.strings)
        .chain(&p.pending)
        .any(|s| s.trim().is_empty())
    {
        bail!("rule `{ID}`: an empty name or path");
    }
    Ok(Box::new(Rule { p }))
}

impl Rule {
    /// Every read in `f`: `(line, col, what)`.
    fn reads(&self, f: &ParsedFile) -> Vec<(u32, u32, String)> {
        let mut out = Vec::new();
        let toks = &f.tokens;
        for (i, t) in toks.iter().enumerate() {
            match t.kind {
                TokKind::Ident if i > 0 && toks[i - 1].is_punct(".") => {
                    // `..name` is a range or a struct update, not a member read.
                    let range = i > 1 && toks[i - 2].is_punct(".");
                    if !range && self.p.members.iter().any(|m| t.is_ident(m)) {
                        out.push((t.line, t.col, format!("`.{}`", t.text)));
                    }
                }
                TokKind::Literal => {
                    let Some(s) = t.text.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
                        continue;
                    };
                    let key = toks.get(i + 1).is_some_and(|n| n.is_punct(":"))
                        && !toks.get(i + 2).is_some_and(|n| n.is_punct(":"));
                    if !key && self.p.strings.iter().any(|n| n == s) {
                        out.push((t.line, t.col, format!("`\"{s}\"`")));
                    }
                }
                _ => {}
            }
        }
        out
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let reads = self.reads(f);
        if self.p.pending.contains(&f.path) {
            if reads.is_empty() {
                out.push(
                    Diagnostic::at(
                        &f.path,
                        1,
                        1,
                        "listed in `pending` but reads none of the names",
                    )
                    .help("drop it from the rule's `pending` list"),
                );
            }
            return;
        }
        let help = self
            .p
            .help
            .as_deref()
            .unwrap_or("read the value from the module that owns it");
        for (line, col, what) in reads {
            out.push(Diagnostic::at(&f.path, line, col, format!("{what} read here")).help(help));
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "members = [\"rms_norm_eps\", \"rope_theta\"]\nstrings = [\"rope_theta\"]";

    #[test]
    fn members_and_strings_are_refused() {
        let src = "fn f(c: &C) -> f64 {\n    c.rms_norm_eps()\n}\n\
                   fn g(c: &C) -> f64 { c.rope_theta + c.rms_norm_eps_inv }\n\
                   fn h(j: &J) { j.get(\"rope_theta\"); }\n\
                   const FIXTURE: &str = \"{ \\\"rope_theta\\\": 1 }\";\n\
                   fn k(a: A) -> A { A { rope_theta: 1, ..a } }\n";
        let d = check_snippet(
            "forbid_member_or_str",
            CFG,
            &[("std/models/live/src/a.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| (d.line, d.message.clone())).collect();
        assert_eq!(
            got,
            [
                (2, "`.rms_norm_eps` read here".to_string()),
                (4, "`.rope_theta` read here".to_string()),
                (5, "`\"rope_theta\"` read here".to_string()),
            ],
            "{d:#?}"
        );
    }

    #[test]
    fn a_map_key_string_passes() {
        let src = "fn f() { let m = json!({\"rope_theta\": 1.0}); }\n";
        let d = check_snippet("forbid_member_or_str", CFG, &[("std/a/src/a.rs", src)]).unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_pending_file_passes_until_it_reads_nothing() {
        let cfg = format!("{CFG}\npending = [\"std/a/src/old.rs\"]");
        let reads = "fn f(c: &C) -> f64 { c.rms_norm_eps() }\n";
        let d =
            check_snippet("forbid_member_or_str", &cfg, &[("std/a/src/old.rs", reads)]).unwrap();
        assert!(d.is_empty(), "a pending entry passes: {d:#?}");
        let clean = "fn f() {}\n";
        let d =
            check_snippet("forbid_member_or_str", &cfg, &[("std/a/src/old.rs", clean)]).unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.contains("listed in `pending` but reads none"),
            "{d:#?}"
        );
        let d =
            check_snippet("forbid_member_or_str", &cfg, &[("std/a/src/new.rs", reads)]).unwrap();
        assert_eq!(d.len(), 1, "a file not listed is refused: {d:#?}");
    }

    #[test]
    fn a_rule_naming_nothing_is_refused() {
        assert!(check_snippet("forbid_member_or_str", "help = \"x\"", &[("a.rs", "")]).is_err());
    }
}
