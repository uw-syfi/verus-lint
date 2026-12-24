//! `single_home_newtype`: public scalar newtypes live in the vocabulary modules.
//!
//! A `pub` struct with exactly one field of a scalar type (`u8`..`u128`, `i8`..`i128`, `usize`,
//! `isize`, `NonZero*`, `int`, `nat`, `real`, `[u8; N]`) is a vocabulary type: an id, an
//! address, a length. Defined here and there, the same meaning gets two types. The instance's
//! `exclude` lists the vocabulary homes (and any code with private handles of its own).
//!
//! * `extra_types`: more field types that count as scalar.
//!
//! ```toml
//! [ast.rules.newtypes-at-home]
//! kind = "single_home_newtype"
//! exclude = ["core/src/ids.rs"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, TypeKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "single_home_newtype";
/// One-line summary.
pub const SUMMARY: &str = "public scalar newtypes are defined only in the vocabulary modules";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("extra_types", NameKind::Type)];

const SCALARS: [&str; 15] = [
    "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128", "usize", "isize", "int",
    "nat", "real",
];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    extra_types: Vec<String>,
}

struct Rule {
    extra: Vec<String>,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let extra = p
        .extra_types
        .iter()
        .map(|s| s.split_whitespace().collect())
        .collect();
    Ok(Box::new(Rule { extra }))
}

/// Is compact type text `ty` a scalar?
fn scalar(ty: &str, extra: &[String]) -> bool {
    let last = ty.rsplit("::").next().unwrap_or(ty);
    SCALARS.contains(&last)
        || last.starts_with("NonZero")
        || ty.starts_with("[u8;")
        || extra.iter().any(|e| e == ty || e == last)
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for t in f
            .types
            .iter()
            .filter(|t| t.kind == TypeKind::Struct && t.public)
        {
            let Some(ty) = &t.single_field else { continue };
            if !scalar(ty, &self.extra) {
                continue;
            }
            out.push(
                Diagnostic::at(&f.path, t.line, t.col, format!("public newtype `{}({ty})` outside the vocabulary modules", t.name))
                    .help("define it once in the shared ids module and import it, or keep it private to its crate"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    #[test]
    fn scalar_newtypes() {
        let src = "pub struct RankId(pub u32);\npub struct Addr { pub v: int }\npub struct Digest(pub [u8; 32]);\n\
                   pub struct Nz(core::num::NonZeroU32);\npub(crate) struct Local(u64);\nstruct Private(u64);\n\
                   pub struct Two(u32, u32);\npub struct Wrap(pub Vec<u8>);\npub struct Ghosty { pub g: Ghost<nat> }\n";
        let d = check_snippet("single_home_newtype", "", &[("lib/a/src/lib.rs", src)]).unwrap();
        let got: Vec<_> = d.iter().map(|d| d.line).collect();
        assert_eq!(got, [1, 2, 3, 4], "{d:#?}");
        let d = check_snippet(
            "single_home_newtype",
            "exclude = [\"lib/a/src/lib.rs\"]",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }
}
