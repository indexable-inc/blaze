//! Consolidated traits, impls, bounds, projections, GATs, aliases, and typing integration tests.

#![feature(variant_count)]

mod front2_adt_paths;
mod front2_alias_opaques;
mod front2_alias_paths;
mod front2_applied_aliases;
mod front2_assoc_forms;
mod front2_auto_atomic;
mod front2_auto_shape;
mod front2_bounds;
mod front2_builtin_clone;
mod front2_cast_infer;
mod front2_clone;
mod front2_coerce_many_lub;
mod front2_copy_fact;
mod front2_core_from_prim;
mod front2_core_from_prim_walk;
mod front2_eb1_inherent_first;
mod front2_eb4_projections;
mod front2_extern_type;
mod front2_f128_routines;
mod front2_false_bounds;
mod front2_gat_clauses;
mod front2_gat_projection;
mod front2_impl_reads;
mod front2_implied_b;
mod front2_impls_seen_from;
mod front2_intrusive_send;
mod front2_opaque_auto;
mod front2_orphan_bounded;
mod front2_own_trait;
mod front2_params;
mod front2_pod;
mod front2_prim_path_fallback;
mod front2_prim_self_foreign_impl;
mod front2_prim_self_ops;
mod front2_project;
mod front2_qualified_no_trait;
mod front2_reveal_trait_fn;
mod front2_rpitit_dep_concrete;
mod front2_rpitit_shown;
mod front2_scope_traits;
mod front2_self_ty;
mod front2_self_where_assoc;
mod front2_selfpaths;
mod front2_strict_relations;
mod front2_trait_fn_item_shim;
mod front2_trait_home_once;
mod front2_trait_self_size;
mod front2_type_name;
mod front2_unlaid_classes;
mod front2_unstable_candidates;
mod front2_variance_a;
mod front2_view_types;
mod front2_w10_coercions;
mod front2_w8_gat_const_arg;
mod front2_written_types;

#[path = "../ladder_rungs/test_assert.rs"]
mod test_assert;
