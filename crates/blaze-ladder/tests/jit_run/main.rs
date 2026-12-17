//! Consolidated execution, ABI, codegen, and D106 runtime integration tests for `blaze-ladder`.

#![feature(allocator_ext)]

mod closure_assign_captured_run;
mod const_block_trait_fn_run;
mod const_fn_pointers;
mod d106_callables;
mod d106_intrinsic_fallback;
mod d106_language_bodies;
mod d106_records;
mod entry_argv;
mod expand_census;
mod f20_read_lists;
mod foreign_abi_everywhere;
mod foreign_census_of_library;
mod front2_array_default_run;
mod front2_auto_drop_with_run;
mod front2_cast_table_run;
mod front2_closure_consts_run;
mod front2_closure_shapes_run;
mod front2_closure_zst_env_run;
mod front2_consts_at_instance_run;
mod front2_field_defaults_run;
mod front2_regions_using_run;
mod front2_reveal_trait_fn_run;
mod front2_specialization_run;
mod front2_zst_transmute_run;
mod hot_meta;
mod intrinsics_of_core;
mod legacy_const_anon_arg_run;
mod local_statics;
mod match_layouts_run;
mod names;
mod names_groups_shelf;
mod niche_layouts_run;
mod panic_strategy;
mod poly_canon_pipeline;
mod run_special;
mod rust_start;
mod shelf_mapped;
mod str_const_pattern_run;
mod stub_run;
mod track_caller;
mod track_caller_expansions;
mod trap_run;

#[path = "../ladder_rungs/test_assert.rs"]
mod test_assert;
