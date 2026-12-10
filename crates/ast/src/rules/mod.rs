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
    r.register(
        no_exec_layers::ID,
        no_exec_layers::SUMMARY,
        no_exec_layers::factory,
    );
    r.register(
        spec_readability::ID,
        spec_readability::SUMMARY,
        spec_readability::factory,
    );
    r.register(
        tcb_boundary::ID,
        tcb_boundary::SUMMARY,
        tcb_boundary::factory,
    );
    r.register(
        restricted_constructors::ID,
        restricted_constructors::SUMMARY,
        restricted_constructors::factory,
    );
    r.register(
        quarantined_syntax::ID,
        quarantined_syntax::SUMMARY,
        quarantined_syntax::factory,
    );
    r.register(
        crate_hygiene::ID,
        crate_hygiene::SUMMARY,
        crate_hygiene::factory,
    );
}
