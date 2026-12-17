//! Consolidated consts, macros, token marks, formatting, and defaults integration tests.

#[path = "../proc_macro_fixture/mod.rs"]
mod proc_macro_fixture;

mod front2_attr_macro_sig;
mod front2_body_const_paths;
mod front2_body_proc_macro;
mod front2_cli_defaults;
mod front2_cli_defaults_cross;
mod front2_cli_defaults_tempo;
mod front2_const_at_instance;
mod front2_const_blocks;
mod front2_const_enum;
mod front2_const_fn_fact;
mod front2_const_inherent;
mod front2_const_open;
mod front2_const_param_adt;
mod front2_const_proc_macro;
mod front2_const_reads_once;
mod front2_consts;
mod front2_eb5_macro_mod_values;
mod front2_expansion_block_macro_path;
mod front2_field_defaults;
mod front2_field_defaults_cross;
mod front2_fmt_count_deref;
mod front2_fmt_template_value;
mod front2_frozen_consts;
mod front2_head_const_marks;
mod front2_head_consts;
mod front2_hex_literal;
mod front2_local_static_bisect;
mod front2_macro_block_mods;
mod front2_macro_member_shown;
mod front2_macro_written_names;
mod front2_promote_member;
mod front2_promoted_value;
mod front2_ret_macro_impls;
mod front2_static_ground;
mod front2_text_marks_once;
mod front2_token_mark;
mod front2_token_mark_bodies;
mod front2_token_mark_heads;
mod front2_tracing_edition;
mod front2_w8_dollar_crate_select;
mod front2_w9_variant_defaults;

#[path = "../ladder_rungs/test_assert.rs"]
mod test_assert;
