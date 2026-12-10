//! A project rule registered beside the built-ins runs on the same footing: the runner scopes it,
//! sets its level and tags its findings.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use verus_lint_ast::check_snippet_with_registry as check;
use verus_lint_ast::{AstRule, Diagnostic, ParsedFile, RuleRegistry, Scope, WorkspaceCtx};

struct NoTodo;

impl AstRule for NoTodo {
    fn id(&self) -> &'static str {
        "no_todo"
    }
    fn scope(&self) -> Scope {
        Scope::File
    }
    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for m in f.macros.iter().filter(|m| m.name == "todo") {
            out.push(Diagnostic::at(&f.path, m.line, m.col, "`todo!` left in").help("finish it"));
        }
    }
}

struct Ledger;

impl AstRule for Ledger {
    fn id(&self) -> &'static str {
        "ledger_exists"
    }
    fn scope(&self) -> Scope {
        Scope::Workspace
    }
    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        if ctx.read("LEDGER.md").is_none() {
            out.push(Diagnostic::workspace("LEDGER.md is missing"));
        }
    }
}

fn registry() -> RuleRegistry {
    let mut r = RuleRegistry::with_builtins();
    r.register("no_todo", "no todo! macros", |_| Ok(Box::new(NoTodo)));
    r.register("ledger_exists", "a ledger file exists", |_| {
        Ok(Box::new(Ledger))
    });
    r
}

#[test]
fn project_rule_is_scoped_by_the_runner() {
    let files = [
        ("a/src/lib.rs", "fn f() { todo!() }"),
        ("b/src/lib.rs", "fn g() { todo!() }"),
    ];
    let d = check(&registry(), "no_todo", "exclude = [\"b/**\"]", &files).unwrap();
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].rule, "no_todo");
    assert_eq!(d[0].file.as_deref(), Some("a/src/lib.rs"));
}

#[test]
fn project_workspace_rule() {
    let d = check(&registry(), "ledger_exists", "", &[("a/src/lib.rs", "")]).unwrap();
    assert_eq!(d.len(), 1);
    let d = check(
        &registry(),
        "ledger_exists",
        "level = \"warn\"",
        &[("a/src/lib.rs", ""), ("LEDGER.md", "x")],
    )
    .unwrap();
    assert!(d.is_empty(), "{d:#?}");
}
