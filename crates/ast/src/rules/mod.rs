//! Built-in rules. Each takes its parameters from its `[ast.rules.<id>]` table; none names a
//! project path or identifier.

use crate::registry::RuleRegistry;

pub mod crate_hygiene;
pub mod lint_policy;
pub mod no_exec_layers;
pub mod quarantined_syntax;
pub mod restricted_constructors;
pub mod spec_readability;
pub mod tcb_boundary;

/// Register every built-in rule.
pub fn register_builtins(r: &mut RuleRegistry) {
    let all: [(&'static str, &'static str, crate::Factory); 7] = [
        (
            no_exec_layers::ID,
            no_exec_layers::SUMMARY,
            no_exec_layers::factory,
        ),
        (
            spec_readability::ID,
            spec_readability::SUMMARY,
            spec_readability::factory,
        ),
        (
            tcb_boundary::ID,
            tcb_boundary::SUMMARY,
            tcb_boundary::factory,
        ),
        (
            restricted_constructors::ID,
            restricted_constructors::SUMMARY,
            restricted_constructors::factory,
        ),
        (
            quarantined_syntax::ID,
            quarantined_syntax::SUMMARY,
            quarantined_syntax::factory,
        ),
        (
            crate_hygiene::ID,
            crate_hygiene::SUMMARY,
            crate_hygiene::factory,
        ),
        (lint_policy::ID, lint_policy::SUMMARY, lint_policy::factory),
    ];
    for (id, summary, factory) in all {
        r.register(id, summary, factory);
    }
}
