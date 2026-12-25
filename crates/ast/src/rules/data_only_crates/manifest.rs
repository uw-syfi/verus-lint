//! What a data crate's manifest may say.

use crate::manifest::{Source, dependencies, read, under};
use crate::workspace::{CrateInfo, WorkspaceCtx};
use toml::Value;

/// The findings of `c`'s manifest; `judged` holds every data crate.
pub(super) fn check(
    ctx: &WorkspaceCtx<'_>,
    c: &CrateInfo,
    judged: &[&CrateInfo],
    out: &mut Vec<String>,
) {
    let file = under(&c.dir, "Cargo.toml");
    let (doc, root) = match (read(ctx, &file), read(ctx, "Cargo.toml")) {
        (Ok(d), Ok(r)) => (d, r),
        (Err(e), _) | (_, Err(e)) => return out.push(e),
    };
    let mut say = |m: String| out.push(format!("{file}: {m}"));

    if c.verified {
        say("`verify = true`: a data crate is plain Rust".into());
    }
    let build = doc.get("package").and_then(|p| p.get("build"));
    let script = under(&c.dir, "build.rs");
    if build.is_some_and(|b| b.as_bool() != Some(false))
        || ctx.crate_files_all(c).any(|f| f.path == script)
    {
        say("a build script: it can write code nobody reads".into());
    }
    let lib = doc.get("lib");
    let lib_path = lib.and_then(|l| l.get("path")).and_then(Value::as_str);
    if lib_path.is_some_and(|p| p != "src/lib.rs") {
        say("`[lib] path` is not src/lib.rs".into());
    }
    let is_true = |k: &str| lib.and_then(|l| l.get(k)).and_then(Value::as_bool) == Some(true);
    if is_true("proc-macro") || is_true("proc_macro") {
        say("a procedural macro library: its macros write code nobody reads".into());
    }
    if doc.contains_key("bin") {
        say("a binary: a data crate is a library".into());
    }

    for d in dependencies(c, &doc, &root) {
        let judged = matches!(&d.source, Source::Path(p) if judged.iter().any(|c| c.dir == *p));
        if !judged {
            say(format!(
                "[{}] `{}` (package `{}`) is not a data crate of this workspace",
                d.table, d.name, d.package
            ));
        }
    }
}
