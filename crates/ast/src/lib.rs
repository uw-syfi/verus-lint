//! verus-lint-ast: fast source-level lints for Verus workspaces.
//!
//! One pass parses every `.rs` file of a Cargo workspace with `verus_syn` (the bodies of
//! `verus! { }` included), in parallel, into an immutable [`ParsedFile`]: its tokens, functions
//! classified by mode, `use` renames, attributes, test spans and line counts. Rules read those
//! facts; adding a rule adds almost no time. No Verus run and no VIR log are needed, so a whole
//! workspace checks in tens of milliseconds.
//!
//! Built-in rules and a project's own rules implement the same [`AstRule`] trait and register in
//! the same [`RuleRegistry`]. The runner, not the rule, applies each rule instance's level,
//! `include`/`exclude` globs, test-code policy, `--rule` and `--changed`. [`check_snippet`] runs
//! one rule over in-memory files for unit tests and negative controls.

pub mod cache;
pub mod cli;
pub mod comments;
pub mod config;
pub mod diag;
pub mod ledger;
mod manifest;
pub mod modules;
pub mod names;
pub mod parse;
pub mod pattern;
pub mod registry;
pub mod rules;
pub mod runner;
pub mod snippet;
mod texts;
pub mod unseen;
pub mod within;
pub mod workspace;

pub use cache::ParseCache;
pub use config::{AstConfig, Level, RuleInstanceCfg};
pub use diag::Diagnostic;
pub use names::{NameKind, NameParam};
pub use parse::{
    ArmInfo, ClosureBody, ClosureInfo, DeriveInfo, FieldInfo, FnCtx, FnInfo, FnMode, NestedAttr,
    Param, ParsedFile, RestPattern, RevealInfo, StructField, SurfaceItem, Tok, TokKind,
    TraitImplInfo, TraitInfo, TypeDef, TypeKind, TypeTree, UsePath,
};
pub use registry::{AstRule, Factory, RuleRegistry, Scope};
pub use runner::{Report, RunOptions, run};
pub use snippet::{check_snippet, check_snippet_with as check_snippet_with_registry};
pub use workspace::{CrateInfo, Workspace, WorkspaceCtx};
