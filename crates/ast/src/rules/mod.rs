//! Built-in rules. Each takes its parameters from its `[ast.rules.<id>]` table; none names a
//! project path or identifier.

use crate::registry::RuleRegistry;

pub mod allow_reason_items;
pub mod asserted_causes;
pub mod attributes;
pub mod capability_hygiene;
pub mod closed_construction;
pub mod closed_surface;
pub mod comment_text;
pub mod crate_classes;
pub mod crate_hygiene;
pub mod data_only_crates;
pub mod declared_premises;
pub mod declared_reads;
pub mod doc_link_targets;
pub mod exec_proof_readability;
pub mod forbid_binder_type;
pub mod forbid_item_names;
pub mod forbid_member_or_str;
pub mod forbid_path_in_external_body_ensures;
pub mod forbid_trusted_producer;
pub mod forbid_type_pattern;
pub mod forbid_use_path;
pub mod ghost_cfg_allowlist;
pub mod ghost_trait_impl;
pub mod heavy_open_spec;
pub mod lint_policy;
pub mod modes;
pub mod named_items;
pub mod names_in_text;
pub mod no_cfg_on_ghost_stmt;
pub mod no_duplicate_pub_type_name;
pub mod no_exec_layers;
pub mod no_feature_cfg_in_verus;
pub mod no_magic_literal;
pub mod no_module_broadcast_use;
pub mod no_trivial_spec_body;
pub mod no_unused_spec_param;
pub mod no_wildcard_match_arm;
pub mod no_wildcard_struct_pattern;
pub mod one_impl_per_body;
pub mod package_names_in_text;
pub mod paired_cfg;
pub mod pinned_uninterp_keys;
pub mod plain_beside_trusted;
pub mod plain_exec_fns;
pub mod planted_controls_reached;
pub mod premise_hygiene;
pub(crate) mod premise_intro;
pub mod proof_reachable;
pub mod public_fns_promise;
pub mod public_surface;
pub mod quarantined_syntax;
pub mod repr_c_mirror;
pub mod require_item_docs;
pub mod require_main_call;
pub mod require_witness;
pub mod restrict_reveal;
pub mod restricted_constructors;
pub mod rule_names;
pub mod same_field_values;
pub mod scoped_calls;
pub mod shown_names;
pub mod single_home_newtype;
pub mod spec_readability;
mod tautology;
pub mod tcb_boundary;
pub mod type_invariant_construction;
pub mod typed_field_reads;
pub mod unchecked_requires;
pub mod unread_mod;
pub mod wall_clock_asserts;

/// A built-in rule: its id, its summary, its factory, and which of its parameters hold names of the workspace
/// ([`crate::names`]).
type BuiltIn = (
    &'static str,
    &'static str,
    crate::Factory,
    &'static [crate::NameParam],
);

/// Register every built-in rule.
#[allow(clippy::too_many_lines, reason = "one table entry per built-in rule")]
pub fn register_builtins(r: &mut RuleRegistry) {
    let all: [BuiltIn; 67] = [
        (
            closed_construction::ID,
            closed_construction::SUMMARY,
            closed_construction::factory,
            closed_construction::NAMES,
        ),
        (
            doc_link_targets::ID,
            doc_link_targets::SUMMARY,
            doc_link_targets::factory,
            &[],
        ),
        (
            no_exec_layers::ID,
            no_exec_layers::SUMMARY,
            no_exec_layers::factory,
            &[],
        ),
        (
            spec_readability::ID,
            spec_readability::SUMMARY,
            spec_readability::factory,
            &[],
        ),
        (
            tcb_boundary::ID,
            tcb_boundary::SUMMARY,
            tcb_boundary::factory,
            tcb_boundary::NAMES,
        ),
        (
            type_invariant_construction::ID,
            type_invariant_construction::SUMMARY,
            type_invariant_construction::factory,
            type_invariant_construction::NAMES,
        ),
        (
            restricted_constructors::ID,
            restricted_constructors::SUMMARY,
            restricted_constructors::factory,
            restricted_constructors::NAMES,
        ),
        (
            named_items::ID,
            named_items::SUMMARY,
            named_items::factory,
            named_items::NAMES,
        ),
        (
            premise_hygiene::ID,
            premise_hygiene::SUMMARY,
            premise_hygiene::factory,
            premise_hygiene::NAMES,
        ),
        (
            scoped_calls::ID,
            scoped_calls::SUMMARY,
            scoped_calls::factory,
            scoped_calls::NAMES,
        ),
        (
            planted_controls_reached::ID,
            planted_controls_reached::SUMMARY,
            planted_controls_reached::factory,
            planted_controls_reached::NAMES,
        ),
        (
            proof_reachable::ID,
            proof_reachable::SUMMARY,
            proof_reachable::factory,
            &[],
        ),
        (
            quarantined_syntax::ID,
            quarantined_syntax::SUMMARY,
            quarantined_syntax::factory,
            quarantined_syntax::NAMES,
        ),
        (
            crate_hygiene::ID,
            crate_hygiene::SUMMARY,
            crate_hygiene::factory,
            crate_hygiene::NAMES,
        ),
        (
            lint_policy::ID,
            lint_policy::SUMMARY,
            lint_policy::factory,
            lint_policy::NAMES,
        ),
        (
            forbid_path_in_external_body_ensures::ID,
            forbid_path_in_external_body_ensures::SUMMARY,
            forbid_path_in_external_body_ensures::factory,
            forbid_path_in_external_body_ensures::NAMES,
        ),
        (
            forbid_trusted_producer::ID,
            forbid_trusted_producer::SUMMARY,
            forbid_trusted_producer::factory,
            forbid_trusted_producer::NAMES,
        ),
        (
            forbid_type_pattern::ID,
            forbid_type_pattern::SUMMARY,
            forbid_type_pattern::factory,
            forbid_type_pattern::NAMES,
        ),
        (
            forbid_use_path::ID,
            forbid_use_path::SUMMARY,
            forbid_use_path::factory,
            forbid_use_path::NAMES,
        ),
        (
            no_trivial_spec_body::ID,
            no_trivial_spec_body::SUMMARY,
            no_trivial_spec_body::factory,
            no_trivial_spec_body::NAMES,
        ),
        (
            no_unused_spec_param::ID,
            no_unused_spec_param::SUMMARY,
            no_unused_spec_param::factory,
            &[],
        ),
        (
            no_wildcard_match_arm::ID,
            no_wildcard_match_arm::SUMMARY,
            no_wildcard_match_arm::factory,
            &[],
        ),
        (
            no_wildcard_struct_pattern::ID,
            no_wildcard_struct_pattern::SUMMARY,
            no_wildcard_struct_pattern::factory,
            &[],
        ),
        (
            exec_proof_readability::ID,
            exec_proof_readability::SUMMARY,
            exec_proof_readability::factory,
            &[],
        ),
        (
            plain_beside_trusted::ID,
            plain_beside_trusted::SUMMARY,
            plain_beside_trusted::factory,
            &[],
        ),
        (
            plain_exec_fns::ID,
            plain_exec_fns::SUMMARY,
            plain_exec_fns::factory,
            &[],
        ),
        (
            crate_classes::ID,
            crate_classes::SUMMARY,
            crate_classes::factory,
            &[],
        ),
        (
            data_only_crates::ID,
            data_only_crates::SUMMARY,
            data_only_crates::factory,
            &[],
        ),
        (
            require_main_call::ID,
            require_main_call::SUMMARY,
            require_main_call::factory,
            require_main_call::NAMES,
        ),
        (
            no_cfg_on_ghost_stmt::ID,
            no_cfg_on_ghost_stmt::SUMMARY,
            no_cfg_on_ghost_stmt::factory,
            &[],
        ),
        (
            no_module_broadcast_use::ID,
            no_module_broadcast_use::SUMMARY,
            no_module_broadcast_use::factory,
            &[],
        ),
        (
            no_feature_cfg_in_verus::ID,
            no_feature_cfg_in_verus::SUMMARY,
            no_feature_cfg_in_verus::factory,
            no_feature_cfg_in_verus::NAMES,
        ),
        (
            no_duplicate_pub_type_name::ID,
            no_duplicate_pub_type_name::SUMMARY,
            no_duplicate_pub_type_name::factory,
            no_duplicate_pub_type_name::NAMES,
        ),
        (
            single_home_newtype::ID,
            single_home_newtype::SUMMARY,
            single_home_newtype::factory,
            single_home_newtype::NAMES,
        ),
        (
            restrict_reveal::ID,
            restrict_reveal::SUMMARY,
            restrict_reveal::factory,
            restrict_reveal::NAMES,
        ),
        (
            forbid_binder_type::ID,
            forbid_binder_type::SUMMARY,
            forbid_binder_type::factory,
            forbid_binder_type::NAMES,
        ),
        (
            forbid_item_names::ID,
            forbid_item_names::SUMMARY,
            forbid_item_names::factory,
            &[],
        ),
        (
            require_item_docs::ID,
            require_item_docs::SUMMARY,
            require_item_docs::factory,
            &[],
        ),
        (
            no_magic_literal::ID,
            no_magic_literal::SUMMARY,
            no_magic_literal::factory,
            no_magic_literal::NAMES,
        ),
        (
            ghost_trait_impl::ID,
            ghost_trait_impl::SUMMARY,
            ghost_trait_impl::factory,
            &[],
        ),
        (
            ghost_cfg_allowlist::ID,
            ghost_cfg_allowlist::SUMMARY,
            ghost_cfg_allowlist::factory,
            ghost_cfg_allowlist::NAMES,
        ),
        (
            public_fns_promise::ID,
            public_fns_promise::SUMMARY,
            public_fns_promise::factory,
            public_fns_promise::NAMES,
        ),
        (
            one_impl_per_body::ID,
            one_impl_per_body::SUMMARY,
            one_impl_per_body::factory,
            one_impl_per_body::NAMES,
        ),
        (
            same_field_values::ID,
            same_field_values::SUMMARY,
            same_field_values::factory,
            same_field_values::NAMES,
        ),
        (
            shown_names::ID,
            shown_names::SUMMARY,
            shown_names::factory,
            shown_names::NAMES,
        ),
        (
            paired_cfg::ID,
            paired_cfg::SUMMARY,
            paired_cfg::factory,
            paired_cfg::NAMES,
        ),
        (
            capability_hygiene::ID,
            capability_hygiene::SUMMARY,
            capability_hygiene::factory,
            capability_hygiene::NAMES,
        ),
        (
            closed_surface::ID,
            closed_surface::SUMMARY,
            closed_surface::factory,
            &[],
        ),
        (
            public_surface::ID,
            public_surface::SUMMARY,
            public_surface::factory,
            &[],
        ),
        (
            attributes::ID,
            attributes::SUMMARY,
            attributes::factory,
            &[],
        ),
        (
            declared_premises::ID,
            declared_premises::SUMMARY,
            declared_premises::factory,
            declared_premises::NAMES,
        ),
        (
            declared_reads::ID,
            declared_reads::SUMMARY,
            declared_reads::factory,
            &[],
        ),
        (
            pinned_uninterp_keys::ID,
            pinned_uninterp_keys::SUMMARY,
            pinned_uninterp_keys::factory,
            &[],
        ),
        (
            forbid_member_or_str::ID,
            forbid_member_or_str::SUMMARY,
            forbid_member_or_str::factory,
            forbid_member_or_str::NAMES,
        ),
        (
            comment_text::ID,
            comment_text::SUMMARY,
            comment_text::factory,
            &[],
        ),
        (
            names_in_text::ID,
            names_in_text::SUMMARY,
            names_in_text::factory,
            &[],
        ),
        (
            package_names_in_text::ID,
            package_names_in_text::SUMMARY,
            package_names_in_text::factory,
            &[],
        ),
        (
            allow_reason_items::ID,
            allow_reason_items::SUMMARY,
            allow_reason_items::factory,
            allow_reason_items::NAMES,
        ),
        (
            typed_field_reads::ID,
            typed_field_reads::SUMMARY,
            typed_field_reads::factory,
            typed_field_reads::NAMES,
        ),
        (
            asserted_causes::ID,
            asserted_causes::SUMMARY,
            asserted_causes::factory,
            asserted_causes::NAMES,
        ),
        (
            unchecked_requires::ID,
            unchecked_requires::SUMMARY,
            unchecked_requires::factory,
            &[],
        ),
        (
            unread_mod::ID,
            unread_mod::SUMMARY,
            unread_mod::factory,
            &[],
        ),
        (
            wall_clock_asserts::ID,
            wall_clock_asserts::SUMMARY,
            wall_clock_asserts::factory,
            &[],
        ),
        (
            heavy_open_spec::ID,
            heavy_open_spec::SUMMARY,
            heavy_open_spec::factory,
            &[],
        ),
        (
            repr_c_mirror::ID,
            repr_c_mirror::SUMMARY,
            repr_c_mirror::factory,
            repr_c_mirror::NAMES,
        ),
        (
            rule_names::ID,
            rule_names::SUMMARY,
            rule_names::factory,
            &[],
        ),
        (
            require_witness::ID,
            require_witness::SUMMARY,
            require_witness::factory,
            &[],
        ),
    ];
    for (id, summary, factory, names) in all {
        r.register_with_names(id, summary, factory, names);
    }
}
