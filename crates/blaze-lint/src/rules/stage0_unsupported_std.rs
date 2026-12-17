//! Recognize calls by their final path segment, including explicit generic arguments.
#![blaze::spelling_table = "standard library calls unavailable to Stage-0 mblaze"]

use super::{Kind, Module, View, scope_track::{is_locally_allowed, matching_angle_close}};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::Stage0UnsupportedStd,
    template: Template::Stage0UnsupportedStd,
    name: "stage0-unsupported-std",
    lint: "stage0_unsupported_std",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "stage0-unsupported-std",
        message: "Stage-0 mblaze does not provide this standard library call. Use a bootstrap-compatible operation",
    }],
};

pub(super) fn is_call(view: &View<'_, '_>, i: usize) -> bool {
    let Some(name) = view.path_ident(i) else { return false };
    if name == "noop" {
        if i < 3 || !view.colons(i - 2) || view.path_ident(i - 3) != Some("Waker") {
            return false;
        }
    } else if !matches!(name,
        "split_at_checked" | "split_at_mut_checked" | "first_chunk" | "first_chunk_mut"
        | "last_chunk" | "split_first_chunk" | "split_last_chunk" | "div_ceil" | "is_none_or"
        | "next_multiple_of" | "checked_next_multiple_of" | "is_multiple_of" | "cast_signed"
        | "cast_unsigned" | "as_chunks" | "as_flattened" | "is_sorted_by_key" | "extract_if"
        | "inspect_err" | "floor_char_boundary" | "ceil_char_boundary"
    ) {
        return false;
    } else if i == 0 || !view.punct(i - 1, b'.') {
        // Associated-call spelling, e.g. usize::div_ceil(n, d). An
        // arbitrary module's free function with the same name is unrelated.
        if i < 3 || !view.colons(i - 2) || !matches!(view.path_ident(i - 3),
            Some("u8" | "u16" | "u32" | "u64" | "u128" | "usize"
                | "i8" | "i16" | "i32" | "i64" | "i128" | "isize"
                | "str" | "Option" | "Result" | "Vec" | "HashMap" | "HashSet" | "Iterator"))
        {
            return false;
        }
    }
    let open = if view.colons(i + 1) {
        let Some(end) = matching_angle_close(view, i + 3) else { return false };
        end + 1
    } else {
        i + 1
    };
    view.punct(open, b'(') && view.closing(open).is_some() && !is_locally_allowed(view, i, RULE.lint)
}
