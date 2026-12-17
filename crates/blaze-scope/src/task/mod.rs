//! Lowering, record lookups and driver hooks for name resolution.

#![blaze::sans_io]

mod answer;
mod attr_value;
pub use attr_value::{AttrCall, AttrValueRefusal, attr_string, read_call};
mod exports;
mod fill;
mod host_target;
mod lower;
pub(crate) use lower::{lower_with_copies, skip_attr_trivia};
#[cfg(test)]
mod tool_attr_spaced;

pub use answer::{Held, Lack, Own, Records, Variant, answer};
pub use exports::publish_expanded_exports;
pub use fill::{DecidePlant, ExpandPart, NamesPart, Par, Scratch, ScratchHook, Serial, Stage};
pub use lower::{AttrOrder, Attrs, BodySrc, CallSrc, Cfg, Files, Fragment, FragmentTokens, ImplSrc, ItemText, KNOWN_FALSE, LangSrc, Loc, LowerCx, LowerNote, LowerNoteKind, Lowered, MOST_CFG_DEPTH, MOST_MODULES, MacroBody, MacroSrc, MacroUseImport, Member, ModMade, PROC_MACRO_DECLS, PROC_MACRO_DECLS_FN, PROC_MACRO_DECLS_LEN_FN, ProcAttr, ProcDecls, ProcExport, ProcHarnessEntry, Module, prelude_attr, PreludeImport, RootInput, RootNote, RootPlan, SplitTop, Target, Tree, UseLeaf, WalkNote, WalkRow, Walked, Where, args, crate_root, crate_tools, file_attrs, file_enables_feature, first_line, head, inline_child, inside, is_builtin_attr, item_attrs, key_of, lower, lower_in, lower_in_out, make_key, parse_path, parse_path_marked, proc_macro_decls_fn_key, proc_macro_decls_key, proc_macro_decls_len_fn_key, proc_macro_harness_call, proc_macro_harness_text, root_key, rules_shapes, skip_attr_token_or_comment, string_value, strip_attr, to_fn_macro_path_head, to_path, to_path_head, to_path_marked, unraw, use_leaves, walk, walk_rows};
// resolve.rs: a made module's paths joined as the walk joins them.
pub(crate) use lower::{
    inventory_target, joined, module_candidates, pop_dir, read_item_attrs, walk_with_dirs,
};
#[cfg(test)]
pub(crate) use lower::module_path_target;
