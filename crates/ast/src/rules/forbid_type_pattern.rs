//! `forbid_type_pattern`: configured types may not appear in public signatures or public struct
//! fields. Use it to require semantic newtypes (`DevAddr`) instead of raw ones (`Map<int, _>`).
//!
//! * `patterns`: types, where `_` stands for any one type argument (`ISet<int>`, `Map<int, _>`).
//! * `public_only`: only public functions and fields (default true).
//! * `fields`: also judge named struct fields (default true).
//! * `names`: judge only parameters and fields with one of these names (default: every one). A name may start
//!   or end with `*` to match any prefix or suffix (`*_id`). Use it for a raw type that is wrong only in some roles,
//!   such as an integer that names an id (`slot: usize`) while an integer length stays fine.
//! * `help`: what to use instead.
//!
//! ```toml
//! [ast.rules.semantic-newtypes]
//! kind = "forbid_type_pattern"
//! patterns = ["Map<int, _>"]
//! help = "use the address newtype"
//!
//! [ast.rules.raw-id-param]
//! kind = "forbid_type_pattern"
//! patterns = ["u32", "u64", "usize"]
//! names = ["slot", "group", "*_id"]
//! fields = false
//! help = "use the id newtype"
//! ```

use crate::diag::Diagnostic;
use crate::parse::ParsedFile;
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "forbid_type_pattern";
/// One-line summary.
pub const SUMMARY: &str = "configured types may not appear in public signatures";

const fn yes() -> bool {
    true
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    patterns: Vec<String>,
    #[serde(default = "yes")]
    public_only: bool,
    #[serde(default = "yes")]
    fields: bool,
    #[serde(default)]
    names: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    pats: Vec<String>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or no pattern.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.patterns.is_empty() {
        bail!("rule `{ID}`: `patterns` is empty");
    }
    let pats = p
        .patterns
        .iter()
        .map(|s| s.split_whitespace().collect())
        .collect();
    Ok(Box::new(Rule { p, pats }))
}

/// Does `name` match name pattern `pat` (exact, or `*` at either end standing for any prefix or suffix)?
#[must_use]
pub fn name_matches(name: &str, pat: &str) -> bool {
    match (pat.strip_prefix('*'), pat.strip_suffix('*')) {
        (Some(rest), _) if rest.ends_with('*') => name.contains(&rest[..rest.len() - 1]),
        (Some(suffix), _) => name.ends_with(suffix),
        (None, Some(prefix)) => name.starts_with(prefix),
        (None, None) => name == pat,
    }
}

impl Rule {
    /// Is a parameter or field named `name` (`None`: not a plain identifier) judged?
    fn judges(&self, name: Option<&str>) -> bool {
        self.p.names.is_empty()
            || name.is_some_and(|n| self.p.names.iter().any(|p| name_matches(n, p)))
    }
}

/// Does compact type text `ty` contain compact pattern `pat`, `_` matching one balanced type?
#[must_use]
pub fn type_matches(ty: &str, pat: &str) -> bool {
    let t = ty.as_bytes();
    (0..t.len()).any(|i| {
        let boundary = i == 0 || !(t[i - 1].is_ascii_alphanumeric() || t[i - 1] == b'_');
        boundary
            && match_at(t, i, pat.as_bytes()).is_some_and(|end| {
                end == t.len() || !(t[end].is_ascii_alphanumeric() || t[end] == b'_')
            })
    })
}

const fn match_at(t: &[u8], mut i: usize, p: &[u8]) -> Option<usize> {
    let mut j = 0;
    while j < p.len() {
        let wild = p[j] == b'_'
            && (j == 0 || !(p[j - 1].is_ascii_alphanumeric() || p[j - 1] == b'_'))
            && (j + 1 == p.len() || !(p[j + 1].is_ascii_alphanumeric() || p[j + 1] == b'_'));
        if wild {
            // one balanced type: up to a `,` or closing bracket at depth 0
            let mut depth = 0i32;
            let start = i;
            while i < t.len() {
                match t[i] {
                    b'<' | b'(' | b'[' => depth += 1,
                    b'>' | b')' | b']' | b',' if depth == 0 => break,
                    b'>' | b')' | b']' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            if i == start {
                return None;
            }
        } else {
            if i >= t.len() || t[i] != p[j] {
                return None;
            }
            i += 1;
        }
        j += 1;
    }
    Some(i)
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let help = self
            .p
            .help
            .as_deref()
            .unwrap_or("use a named type that says what the value means");
        let mut hit = |line: u32, col: u32, ty: &str, what: String| {
            for (pat, shown) in self.pats.iter().zip(&self.p.patterns) {
                if type_matches(ty, pat) {
                    out.push(
                        Diagnostic::at(&f.path, line, col, format!("`{shown}` in {what}"))
                            .help(help),
                    );
                }
            }
        };
        for func in f.fns.iter().filter(|x| !self.p.public_only || x.public) {
            for p in func
                .params
                .iter()
                .filter(|p| self.judges(p.name.as_deref()))
            {
                hit(
                    p.line,
                    p.col,
                    &p.ty,
                    format!("the signature of `{}`", func.name),
                );
            }
            if !func.output.is_empty() && self.p.names.is_empty() {
                hit(
                    func.line,
                    func.col,
                    &func.output,
                    format!("the return type of `{}`", func.name),
                );
            }
        }
        if self.p.fields {
            for fl in f
                .fields
                .iter()
                .filter(|x| (!self.p.public_only || x.public) && self.judges(Some(&x.name)))
            {
                hit(
                    fl.line,
                    fl.col,
                    &fl.ty,
                    format!("field `{}::{}`", fl.strukt, fl.name),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{name_matches, type_matches};
    use crate::check_snippet;

    #[test]
    fn matcher() {
        assert!(type_matches("ISet<int>", "ISet<int>"));
        assert!(type_matches("Map<int,Seq<u8>>", "Map<int,_>"));
        assert!(type_matches("Option<Map<int,bool>>", "Map<int,_>"));
        assert!(!type_matches("Map<nat,bool>", "Map<int,_>"));
        assert!(!type_matches("MyMap<int,bool>", "Map<int,_>"));
        assert!(!type_matches("ISet<integer>", "ISet<int>"));
    }

    #[test]
    fn names() {
        assert!(name_matches("slot", "slot"));
        assert!(!name_matches("slots", "slot"));
        assert!(name_matches("seg_id", "*_id"));
        assert!(!name_matches("id_of", "*_id"));
        assert!(name_matches("slot_ix", "slot*"));
        assert!(name_matches("my_slot_ix", "*slot*"));
    }

    /// A file reached only through `#[cfg(test)] mod name;` is test code: skipped like a
    /// `test_files` match. Negative control: the same shape in a non-test file of the same
    /// crate still fires.
    #[test]
    fn out_of_line_cfg_test_module_is_test_code() {
        let lib = "#[cfg(test)]\nmod live_tests;\nmod live;\n";
        let live = "pub fn run() -> Vec<Vec<f32>> { Vec::new() }\n";
        let tests = "pub fn run() -> Vec<Vec<f32>> { Vec::new() }\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"Vec<Vec<_>>\"]",
            &[
                ("src/lib.rs", lib),
                ("src/live.rs", live),
                ("src/live_tests.rs", tests),
            ],
        )
        .unwrap();
        let files: Vec<_> = d
            .iter()
            .map(|d| d.file.clone().unwrap_or_default())
            .collect();
        assert_eq!(files, vec!["src/live.rs".to_string()], "{d:#?}");
    }

    #[test]
    fn names_select_the_judged_parameters_and_fields() {
        let src = "verus! {\n\
            pub fn begin(slot: usize, len: usize, req_id: u64) {}\n\
            pub fn ok(slot: SlotIx, n: usize) -> usize { n }\n\
            pub struct S {\n  pub group: u32,\n  pub count: u32,\n}\n}\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"u32\", \"u64\", \"usize\"]\nnames = [\"slot\", \"group\", \"*_id\"]",
            &[("src/lib.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| (d.line, d.message.clone())).collect();
        assert_eq!(got.len(), 3, "{d:#?}");
        assert!(
            got[0].1.contains("`usize` in the signature of `begin`"),
            "{d:#?}"
        );
        assert!(
            got[1].1.contains("`u64` in the signature of `begin`"),
            "{d:#?}"
        );
        assert!(got[2].1.contains("field `S::group`"), "{d:#?}");
    }

    #[test]
    fn public_signatures_and_fields() {
        let src = "verus! {\n\
            pub open spec fn a(m: Map<int, bool>) -> bool { true }\n\
            pub open spec fn b() -> ISet<int> { ISet::empty() }\n\
            spec fn private(m: Map<int, bool>) -> bool { true }\n\
            pub struct S {\n  pub f: Map<int, u8>,\n  g: Map<int, u8>,\n}\n\
            pub open spec fn ok(m: Map<DevAddr, bool>) -> bool { true }\n}\n";
        let d = check_snippet(
            "forbid_type_pattern",
            "patterns = [\"ISet<int>\", \"Map<int, _>\"]",
            &[("spec/a/src/lib.rs", src)],
        )
        .unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [2, 3, 6], "{d:#?}");
    }
}
