//! `verus-lint-ast`: the source-level pass alone, without the `DuckDB` fact store, for a fast install.

fn main() -> std::process::ExitCode {
    verus_lint_ast::cli::main_with(&verus_lint_ast::RuleRegistry::with_builtins())
}
