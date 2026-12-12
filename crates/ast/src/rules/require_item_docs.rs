//! `require_item_docs`: every item of the configured kinds says what it is in a doc comment.
//!
//! An item of a listed kind (any visibility, unless `public_only`) is refused when its doc
//! comment is missing, empty (no letter or digit, such as `/// ---`), only repeats the item's name,
//! or matches a configured placeholder.
//! A doc repeats the name when, lower-cased with everything but letters and digits removed, the
//! two are equal: `/// Max pages.` on `MAX_PAGES` repeats it, `/// Max pages per sequence.` does
//! not. Test code follows the instance's `tests` setting, as for every rule.
//!
//! * `items` (required): kinds to judge, from `const`, `static`, `fn`, `struct`, `enum`, `type`,
//!   `trait`, `mod`.
//! * `placeholders`: regular expressions; a doc matching any of them is a placeholder.
//! * `public_only`: judge only `pub` items.
//!
//! ```toml
//! [ast.rules.const-docs]
//! kind = "require_item_docs"
//! items = ["const", "static"]
//! placeholders = ['^Constant `[A-Z0-9_]+` \(.*\)\.?$']
//! ```

use crate::diag::Diagnostic;
use crate::parse::{ItemDoc, ItemKind, ParsedFile};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "require_item_docs";
/// One-line summary.
pub const SUMMARY: &str = "items of the configured kinds carry a doc comment that is not empty, a name echo or a placeholder";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    items: Vec<String>,
    #[serde(default)]
    placeholders: Vec<String>,
    #[serde(default)]
    public_only: bool,
}

struct Rule {
    kinds: Vec<ItemKind>,
    placeholders: Vec<regex::Regex>,
    public_only: bool,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty or unknown item kind, or a bad regular expression.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.items.is_empty() {
        bail!("rule `{ID}`: `items` lists no item kind");
    }
    let mut kinds = Vec::new();
    for k in &p.items {
        let Some(kind) = ItemKind::from_keyword(k) else {
            let known: Vec<_> = ItemKind::ALL.iter().map(|k| k.keyword()).collect();
            bail!(
                "rule `{ID}`: unknown item kind `{k}` (known: {})",
                known.join(", ")
            );
        };
        kinds.push(kind);
    }
    let placeholders = p
        .placeholders
        .iter()
        .map(|r| {
            regex::Regex::new(r).map_err(|e| anyhow::anyhow!("rule `{ID}`: placeholder `{r}`: {e}"))
        })
        .collect::<Result<_>>()?;
    Ok(Box::new(Rule {
        kinds,
        placeholders,
        public_only: p.public_only,
    }))
}

/// Lower-case letters and digits only: what is left of a name or a doc once spelling is gone.
fn normalized(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_alphanumeric())
        .flat_map(char::to_lowercase)
        .collect()
}

impl Rule {
    /// Why `item`'s doc does not say what the item is, if it does not.
    fn fault(&self, item: &ItemDoc) -> Option<String> {
        let what = format!("{} `{}`", item.kind.keyword(), item.name);
        let Some(doc) = &item.doc else {
            return Some(format!("{what} has no doc comment"));
        };
        let text = doc.trim();
        let words = normalized(text);
        if words.is_empty() {
            return Some(format!("{what} has an empty doc comment"));
        }
        if words == normalized(&item.name) {
            return Some(format!("{what}'s doc comment only repeats its name"));
        }
        self.placeholders
            .iter()
            .find(|r| r.is_match(text))
            .map(|r| {
                format!(
                    "{what}'s doc comment is a placeholder (matches `{}`)",
                    r.as_str()
                )
            })
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for item in f
            .items
            .iter()
            .filter(|i| self.kinds.contains(&i.kind) && (i.public || !self.public_only))
        {
            if let Some(msg) = self.fault(item) {
                out.push(
                    Diagnostic::at(&f.path, item.line, item.col, msg)
                        .help("say in a `///` line what the item is for; for a value, also its unit and why this value"),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    /// No finding.
    const NONE: [u32; 0] = [];

    use crate::check_snippet;

    const CONSTS: &str = r#"items = ["const", "static"]"#;

    fn lines(instance: &str, src: &str) -> Vec<u32> {
        check_snippet("require_item_docs", instance, &[("lib/a/src/lib.rs", src)])
            .unwrap()
            .iter()
            .map(|d| d.line)
            .collect()
    }

    #[test]
    fn missing_doc_is_refused() {
        assert_eq!(lines(CONSTS, "const LIMIT: u64 = 4096;\n"), [1]);
    }

    #[test]
    fn empty_doc_is_refused() {
        assert_eq!(
            lines(CONSTS, "///\n///   \nconst LIMIT: u64 = 4096;\n"),
            [3]
        );
        assert_eq!(lines(CONSTS, "/// ---\nconst LIMIT: u64 = 4096;\n"), [2]);
    }

    #[test]
    fn non_ascii_names_and_docs_are_compared_by_letters() {
        assert_eq!(lines(CONSTS, "/// Ölpreis.\nconst ÖLPREIS: u8 = 1;\n"), [2]);
        assert_eq!(
            lines(
                CONSTS,
                "/// Ölpreis je Liter, in Cent.\nconst ÖLPREIS: u8 = 1;\n"
            ),
            NONE
        );
    }

    #[test]
    fn private_trait_items_are_not_public() {
        let src = "trait Private {\n    const A: u8;\n    fn f();\n}\npub trait Public {\n    const B: u8;\n    fn g();\n}\n";
        let inst = r#"items = ["const", "fn"]
public_only = true"#;
        assert_eq!(lines(inst, src), [6, 7]);
    }

    #[test]
    fn name_echo_is_refused() {
        assert_eq!(
            lines(CONSTS, "/// Max pages.\nconst MAX_PAGES: u64 = 4096;\n"),
            [2]
        );
        assert_eq!(
            lines(
                CONSTS,
                "/// `MAX_PAGES`\npub static MAX_PAGES: u64 = 4096;\n"
            ),
            [2]
        );
    }

    #[test]
    fn doc_with_more_than_the_name_passes() {
        assert_eq!(
            lines(
                CONSTS,
                "/// Max pages per sequence.\nconst MAX_PAGES: u64 = 4096;\n"
            ),
            NONE
        );
    }

    #[test]
    fn placeholder_is_refused() {
        let inst = format!("{CONSTS}\nplaceholders = ['^Constant `[A-Z0-9_]+` \\(.*\\)\\.?$']");
        let src = "/// Constant `REFUSED_BASE` (refused base).\nconst REFUSED_BASE: u32 = 0x100;\n\
                   /// First status code of the refusal range.\nconst REFUSED_FIRST: u32 = 0x100;\n";
        assert_eq!(lines(&inst, src), [2]);
    }

    #[test]
    fn every_visibility_and_place_is_judged() {
        let src = "pub const A: u8 = 1;\npub(crate) const B: u8 = 2;\nstatic C: u8 = 3;\n\
                   struct S;\nimpl S {\n    const D: u8 = 4;\n}\ntrait T {\n    const E: u8;\n}\n\
                   const _: () = assert!(true);\nverus! {\n    spec const F: nat = 5;\n}\n";
        assert_eq!(lines(CONSTS, src), [1, 2, 3, 6, 9, 11, 13]);
        // `T` is a private trait, so its items are not public either.
        assert_eq!(lines(&format!("{CONSTS}\npublic_only = true"), src), [1]);
    }

    #[test]
    fn doc_hidden_is_no_text() {
        assert_eq!(lines(CONSTS, "#[doc(hidden)]\npub const A: u8 = 1;\n"), [2]);
        assert_eq!(
            lines(CONSTS, "#[doc = \"The answer.\"]\npub const A: u8 = 1;\n"),
            NONE
        );
    }

    #[test]
    fn unlisted_kinds_are_not_judged() {
        let src = "fn f() {}\nstruct S;\n/// Width of a row, in words.\nconst W: u8 = 1;\n";
        assert_eq!(lines(CONSTS, src), NONE);
        assert_eq!(lines(r#"items = ["fn", "struct"]"#, src), [1, 2]);
    }

    #[test]
    fn test_code_is_not_judged() {
        let src = "#[cfg(test)]\nmod tests {\n    const K: u8 = 1;\n}\n#[cfg(test)]\nconst L: u8 = 2;\n\
                   #[cfg(test)]\nverus! {\n    spec const M: nat = 3;\n}\n#[cfg(test)]\nstruct S;\n\
                   trait T {\n    #[cfg(test)]\n    const N: u8 = 4;\n}\n";
        assert_eq!(lines(r#"items = ["const", "static", "struct"]"#, src), NONE);
    }

    #[test]
    fn bad_params_are_errors() {
        let src = [("lib/a/src/lib.rs", "")];
        assert!(check_snippet("require_item_docs", "items = []", &src).is_err());
        assert!(check_snippet("require_item_docs", r#"items = ["impl"]"#, &src).is_err());
        assert!(
            check_snippet(
                "require_item_docs",
                r#"items = ["const"]
placeholders = ["("]"#,
                &src
            )
            .is_err()
        );
        assert!(check_snippet("require_item_docs", "", &src).is_err());
    }
}
