//! Consolidated records, queries, tables, surveys, solver, and diagnostics integration tests.

#[path = "../proc_macro_fixture/mod.rs"]
mod proc_macro_fixture;

mod front2_alloc_shim;
mod front2_buckets_order;
mod front2_by_origin;
mod front2_callee_left_out;
mod front2_capability;
mod front2_check_written_bodies;
mod front2_checks;
mod front2_cost;
mod front2_d111_body_host;
mod front2_fact_unread;
mod front2_head_abi;
mod front2_hello_manifest;
mod front2_hello_manifest_bisect;
mod front2_hosted_entry_shape;
mod front2_internal_symbol;
mod front2_issue_1636_query_data;
mod front2_item_grain;
mod front2_items;
mod front2_kept_item_head;
mod front2_kept_item_heads;
mod front2_lang_rows_per_program;
mod front2_lazy;
mod front2_lazy_data;
mod front2_left_out_detail;
mod front2_lower_made;
mod front2_main;
mod front2_member_gaps;
mod front2_member_records;
mod front2_no_maps;
mod front2_order;
mod front2_panic_entry;
mod front2_panics;
mod front2_reach_instances;
mod front2_reach_statics;
mod front2_reads;
mod front2_reads_freed;
mod front2_records;
mod front2_records_extern_crate_in_module;
mod front2_records_side_scope;
mod front2_refusals_name_items;
mod front2_refused_derive_gap;
mod front2_sight_reads;
mod front2_solved_root_start;
mod front2_solver_cost;
mod front2_stalled_goals;
mod front2_start_rule;
mod front2_std_is_bstd_note;
mod front2_suite;
mod front2_survey;
mod front2_survey_closure_drop;
mod front2_survey_const_scalars;
mod front2_survey_unseen_closure;
mod front2_tables_core;
mod front2_tables_task;
mod front2_unread_impl_path;
mod front2_unsafety;
mod front2_walk_cap;
mod front2_walk_scratch;
mod front2_witness_records;

#[path = "../ladder_rungs/test_assert.rs"]
mod test_assert;
