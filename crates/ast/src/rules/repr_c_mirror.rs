//! `repr_c_mirror`: a host struct that mirrors a device table or an FFI struct pins its layout.
//!
//! A mirror struct's bytes are read by code the compiler does not see (a GPU kernel, a C
//! library), so its layout must be fixed and checked at compile time. Each mirror struct needs:
//!
//! * `#[repr(C)]` (`#[repr(C, align(16))]` counts);
//! * a size assertion in the same file, in a `const _` item:
//!   `const _: () = assert!(core::mem::size_of::<Name>() == 64);` (any path to `size_of`; one
//!   `const _: () = { assert!(..); assert!(..); };` may hold several);
//! * with `offsets = true`, an `offset_of!(Name, field)` inside such an `assert!` for every field
//!   (a tuple struct's fields are `0`, `1`, ...).
//!
//! Mirrors are named two ways: `structs` lists `"<workspace-relative file>::<Name>"` entries, and
//! every struct in a file matching a `require_all_in` glob is a mirror. A `structs` entry naming
//! no struct is a finding, so the list stays exact.
//!
//! ```toml
//! [ast.rules.device-mirrors]
//! kind = "repr_c_mirror"
//! structs = ["core/runtime/device/src/table.rs::LaunchRow"]
//! require_all_in = ["std/backends-abi/**/ffi.rs"]
//! offsets = true                       # default false
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind, TypeDef, TypeKind};
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{WorkspaceCtx, globset};
use anyhow::{Result, bail};
use globset::GlobSet;
use serde::Deserialize;
use std::collections::BTreeSet;

/// Rule id.
pub const ID: &str = "repr_c_mirror";
/// One-line summary.
pub const SUMMARY: &str =
    "a mirror struct is #[repr(C)] with a compile-time size (and offset) assertion";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("structs", NameKind::Type)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    structs: Vec<String>,
    #[serde(default)]
    require_all_in: Vec<String>,
    #[serde(default)]
    offsets: bool,
}

struct Rule {
    /// `(file, struct name)` of each `structs` entry.
    listed: Vec<(String, String)>,
    all_in: GlobSet,
    offsets: bool,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an entry not of the form `<file>::<Name>`, or no mirror named.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.structs.is_empty() && p.require_all_in.is_empty() {
        bail!("rule `{ID}`: neither `structs` nor `require_all_in` names a mirror");
    }
    let mut listed = Vec::new();
    for e in &p.structs {
        match e.rsplit_once("::") {
            Some((file, name))
                if std::path::Path::new(file)
                    .extension()
                    .is_some_and(|x| x == "rs")
                    && !name.is_empty()
                    && name.chars().all(|c| c.is_alphanumeric() || c == '_') =>
            {
                listed.push((file.to_string(), name.to_string()));
            }
            _ => bail!("rule `{ID}`: structs entry `{e}` is not `<file>.rs::<Name>`"),
        }
    }
    Ok(Box::new(Rule {
        listed,
        all_in: globset(&p.require_all_in)?,
        offsets: p.offsets,
    }))
}

fn is_punct(t: &Tok, s: &str) -> bool {
    matches!(t.kind, TokKind::Punct { .. }) && t.text == s
}

/// Index of the token closing the group opened at `open`.
fn close_of(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0i32;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t.kind {
            TokKind::Open => depth += 1,
            TokKind::Close => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
    }
    toks.len()
}

/// The argument tokens of every `assert!( .. )` inside a `const _` item of the file.
fn const_asserts(toks: &[Tok]) -> Vec<&[Tok]> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 1 < toks.len() {
        if !(toks[i].is_ident("const") && toks[i + 1].is_ident("_")) {
            i += 1;
            continue;
        }
        // The item runs to the first `;` outside any group.
        let mut end = i + 2;
        while end < toks.len() && !is_punct(&toks[end], ";") {
            end = if toks[end].kind == TokKind::Open {
                close_of(toks, end) + 1
            } else {
                end + 1
            };
        }
        let item = &toks[i..end.min(toks.len())];
        let mut j = 0;
        while j + 2 < item.len() {
            if item[j].is_ident("assert")
                && is_punct(&item[j + 1], "!")
                && item[j + 2].kind == TokKind::Open
            {
                let c = close_of(item, j + 2);
                out.push(&item[j + 3..c.min(item.len())]);
                j = c;
            } else {
                j += 1;
            }
        }
        i = end;
    }
    out
}

/// `size_of::<[path::]name>()` followed or preceded by `==` in `args`.
fn asserts_size(args: &[Tok], name: &str) -> bool {
    let eq = args
        .windows(2)
        .any(|w| is_punct(&w[0], "=") && is_punct(&w[1], "="));
    eq && args.windows(5).enumerate().any(|(k, w)| {
        w[0].is_ident("size_of")
            && is_punct(&w[1], ":")
            && is_punct(&w[2], ":")
            && is_punct(&w[3], "<")
            && {
                // The type path up to `>`: its last identifier is the struct.
                let rest = &args[k + 4..];
                let gt = rest.iter().position(|t| is_punct(t, ">"));
                gt.is_some_and(|g| g > 0 && rest[g - 1].is_ident(name))
            }
    })
}

/// The fields named by `offset_of!([path::]name, field)` in `args`.
fn offsets_asserted(args: &[Tok], name: &str, out: &mut BTreeSet<String>) {
    for k in 0..args.len().saturating_sub(2) {
        if args[k].is_ident("offset_of")
            && is_punct(&args[k + 1], "!")
            && args[k + 2].kind == TokKind::Open
        {
            let c = close_of(args, k + 2).min(args.len());
            let inner = &args[k + 3..c];
            if let Some(comma) = inner.iter().position(|t| is_punct(t, ","))
                && comma > 0
                && inner[comma - 1].is_ident(name)
                && let Some(f) = inner.get(comma + 1)
            {
                out.insert(f.text.to_string());
            }
        }
    }
}

/// The structs `f` defines.
fn structs(f: &ParsedFile) -> impl Iterator<Item = &TypeDef> {
    f.types.iter().filter(|t| t.kind == TypeKind::Struct)
}

impl Rule {
    fn check_struct(&self, f: &ParsedFile, t: &TypeDef, out: &mut Vec<Diagnostic>) {
        let name = &t.name;
        let mut missing = Vec::new();
        if !t.repr.iter().any(|r| r == "C") {
            missing.push("`#[repr(C)]`".to_string());
        }
        let asserts = const_asserts(&f.tokens);
        if !asserts.iter().any(|a| asserts_size(a, name)) {
            missing.push(format!(
                "a size assertion (`const _: () = assert!(core::mem::size_of::<{name}>() == N);`)"
            ));
        }
        if self.offsets {
            let mut seen = BTreeSet::new();
            for a in &asserts {
                offsets_asserted(a, name, &mut seen);
            }
            let unchecked: Vec<String> = t
                .fields
                .iter()
                .enumerate()
                .map(|(i, fd)| fd.name.clone().unwrap_or_else(|| i.to_string()))
                .filter(|n| !seen.contains(n))
                .collect();
            if !unchecked.is_empty() {
                missing.push(format!(
                    "an `offset_of!({name}, ..)` assertion for {}",
                    unchecked.join(", ")
                ));
            }
        }
        if !missing.is_empty() {
            out.push(
                Diagnostic::at(
                    &f.path,
                    t.line,
                    t.col,
                    format!("mirror struct `{name}` lacks {}", missing.join("; ")),
                )
                .help("a struct read by device or foreign code fixes its layout and checks it at compile time"),
            );
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let mut judged: BTreeSet<(String, String, u32)> = BTreeSet::new();
        for f in ctx.files().filter(|f| self.all_in.is_match(&f.path)) {
            for t in structs(f) {
                judged.insert((f.path.clone(), t.name.clone(), t.line));
                self.check_struct(f, t, out);
            }
        }
        for (file, name) in &self.listed {
            let Some(f) = ctx.ws.files.iter().find(|f| &f.path == file) else {
                out.push(Diagnostic::workspace(format!(
                    "structs entry `{file}::{name}`: no such file"
                )));
                continue;
            };
            let found: Vec<&TypeDef> = structs(f).filter(|t| &t.name == name).collect();
            if found.is_empty() {
                out.push(Diagnostic::workspace(format!(
                    "structs entry `{file}::{name}`: {file} defines no struct `{name}`"
                )));
            }
            for t in found {
                if judged.insert((f.path.clone(), t.name.clone(), t.line)) {
                    self.check_struct(f, t, out);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;
    use crate::diag::Diagnostic;

    const P: &str = "std/a/src/ffi.rs";

    fn run(instance: &str, src: &str) -> Vec<Diagnostic> {
        check_snippet("repr_c_mirror", instance, &[(P, src)]).unwrap()
    }

    const LISTED: &str = "structs = [\"std/a/src/ffi.rs::Row\"]";

    #[test]
    fn a_pinned_mirror_passes() {
        let src = "#[repr(C, align(8))]\npub struct Row { pub a: u32, pub b: u64 }\n\
                   const _: () = assert!(core::mem::size_of::<Row>() == 16);\n\
                   const _: () = {\n    assert!(std::mem::offset_of!(Row, a) == 0);\n    \
                   assert!(offset_of!(Row, b) == 8);\n};\n\
                   struct Other { x: u8 }\n";
        let d = run(&format!("{LISTED}\noffsets = true"), src);
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn repr_c_is_required() {
        let src = "#[repr(align(8))]\npub struct Row { a: u32 }\n\
                   const _: () = assert!(size_of::<Row>() == 8);\n";
        let d = run(LISTED, src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].message, "mirror struct `Row` lacks `#[repr(C)]`");
        assert_eq!(d[0].line, 2);
    }

    #[test]
    fn a_size_assertion_is_required() {
        for bad in [
            "",
            "const X: () = assert!(size_of::<Row>() == 4);\n",
            "const _: () = assert!(size_of::<Other>() == 4);\n",
            "const _: () = assert!(size_of::<Row>() > 0);\n",
            "fn f() { assert!(size_of::<Row>() == 4); }\n",
        ] {
            let src = format!("#[repr(C)]\npub struct Row {{ a: u32 }}\n{bad}");
            let d = run(LISTED, &src);
            assert_eq!(d.len(), 1, "{bad}: {d:#?}");
            assert!(d[0].message.contains("a size assertion"), "{d:#?}");
        }
    }

    #[test]
    fn offsets_are_required_when_asked() {
        let src = "#[repr(C)]\npub struct Row { a: u32, b: u32, c: u32 }\n\
                   const _: () = assert!(size_of::<Row>() == 12);\n\
                   const _: () = assert!(offset_of!(Row, b) == 4);\n";
        let d = run(LISTED, src);
        assert!(d.is_empty(), "{d:#?}");
        let d = run(&format!("{LISTED}\noffsets = true"), src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .ends_with("lacks an `offset_of!(Row, ..)` assertion for a, c"),
            "{d:#?}"
        );
        let tuple = "#[repr(C)]\npub struct Row(u32, u32);\n\
                     const _: () = { assert!(size_of::<Row>() == 8); assert!(offset_of!(Row, 0) == 0); };\n";
        let d = run(&format!("{LISTED}\noffsets = true"), tuple);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.ends_with("for 1"), "{d:#?}");
    }

    #[test]
    fn every_struct_in_a_required_file_is_a_mirror() {
        let src = "#[repr(C)]\npub struct A { a: u32 }\nconst _: () = assert!(size_of::<A>() == 4);\n\
                   pub struct B { b: u32 }\n";
        let d = run("require_all_in = [\"**/ffi.rs\"]", src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .starts_with("mirror struct `B` lacks `#[repr(C)]`; a size"),
            "{d:#?}"
        );
        let d = check_snippet(
            "repr_c_mirror",
            "require_all_in = [\"**/ffi.rs\"]",
            &[("std/a/src/other.rs", src)],
        )
        .unwrap();
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_listed_struct_must_exist() {
        let d = run(
            "structs = [\"std/a/src/ffi.rs::Gone\", \"std/a/src/nope.rs::Row\"]",
            "pub struct Row;\n",
        );
        let msgs: Vec<_> = d.iter().map(|d| d.message.as_str()).collect();
        assert_eq!(
            msgs,
            [
                "structs entry `std/a/src/ffi.rs::Gone`: std/a/src/ffi.rs defines no struct `Gone`",
                "structs entry `std/a/src/nope.rs::Row`: no such file",
            ],
            "{d:#?}"
        );
    }

    #[test]
    fn malformed_config_is_refused() {
        assert!(check_snippet("repr_c_mirror", "offsets = true", &[(P, "")]).is_err());
        assert!(check_snippet("repr_c_mirror", "structs = [\"Row\"]", &[(P, "")]).is_err());
    }
}
