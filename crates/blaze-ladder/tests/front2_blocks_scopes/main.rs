//! Consolidated blocks, scopes, locals, modules, visibility, and path integration tests.

#[path = "../support/assertions.rs"]
mod assertions;
#[path = "../proc_macro_fixture/mod.rs"]
mod proc_macro_fixture;

use assertions::{must_err, must_ok, must_some};

mod front2_args_inline;
mod front2_block_extern_crate;
mod front2_block_fn_heads;
mod front2_block_mods;
mod front2_block_tail_edition;
mod front2_block_use_defaults_and_anon_const_ty;
mod front2_block_use_types;
mod front2_body_scope_impls;
mod front2_body_scope_merged;
mod front2_body_scope_projection;
mod front2_body_scope_scratch;
mod front2_body_scope_supplier;
mod front2_body_scope_surface;
mod front2_e0425_values;
mod front2_eb3_block_values;
mod front2_foreign_locals;
mod front2_glob_uses;
mod front2_local_root;
mod front2_local_union;
mod front2_locals;
mod front2_module_facts;
mod front2_nested;
mod front2_nested_export;
mod front2_nested_fn_block_use_match;
mod front2_row_path_forms;
mod front2_row_paths;
mod front2_struct_path_ns;
mod front2_vis_in_path;
mod front2_w9_private_inherent;
