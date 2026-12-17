//! Recognize calls by their final path segment, including explicit generic arguments.
#![blaze::spelling_table = "standard library calls unavailable to Stage-0 mblaze"]

use super::{Kind, Module, View, scope_track::{is_locally_allowed, matching_angle_close}};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::Stage0UnsupportedStd,
    template: Template::Stage0UnsupportedStd,
    name: "stage0-unsupported-std",
    lint: "stage0_unsupported_std",
    version: 12,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "stage0-unsupported-std",
        message: "Stage-0 mblaze does not provide this standard library call. Use a bootstrap-compatible operation",
    }],
};

pub(super) fn is_call(view: &View<'_, '_>, i: usize) -> bool {
    let Some(name) = view.path_ident(i) else { return false };
    let mut target = i;
    if name == "noop" {
        if i < 3 || !view.colons(i - 2) || view.path_ident(i - 3) != Some("Waker") {
            return false;
        }
        target = i - 3;
    } else if !matches!(name,
        "split_at_checked" | "split_at_mut_checked" | "first_chunk" | "first_chunk_mut"
        | "last_chunk" | "split_first_chunk" | "split_last_chunk" | "div_ceil" | "is_none_or"
        | "next_multiple_of" | "checked_next_multiple_of" | "is_multiple_of" | "cast_signed"
        | "cast_unsigned" | "as_chunks" | "as_flattened" | "is_sorted_by_key" | "extract_if"
        | "inspect_err" | "floor_char_boundary" | "ceil_char_boundary"
    ) {
        return false;
    } else if !view.after_pipe(i) && (i == 0 || !view.punct(i - 1, b'.')) {
        // Associated-call spelling, e.g. usize::div_ceil(n, d). An
        // arbitrary module's free function with the same name is unrelated.
        if i < 3 || !view.colons(i - 2) { return false; }
        let Some(owner) = super::discarded_error::segment_before(view, i - 2) else { return false };
        if !matches!(view.path_ident(owner),
            Some("u8" | "u16" | "u32" | "u64" | "u128" | "usize"
                | "i8" | "i16" | "i32" | "i64" | "i128" | "isize"
                | "str" | "Option" | "Result" | "Vec" | "HashMap" | "HashSet" | "Iterator"))
        {
            return false;
        }
        target = owner;
    }
    let open = if view.colons(i + 1) {
        let Some(end) = matching_angle_close(view, i + 3) else { return false };
        end + 1
    } else {
        i + 1
    };
    let called = if view.punct(open, b'(') {
        view.closing(open).is_some()
    } else {
        super::scope_track::piped_path(view, target)
            && !view.colons(open) && super::macro_input_end(view, open).is_none()
    };
    called && !is_locally_allowed(view, i, RULE.lint)
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn piped_std_calls_require_a_known_target() {
        let text = "pub comptime fn f() { xs |> first_chunk::<4>(); x |> cast_signed; n.match { N => n |> div_ceil(2) } }";
        assert_eq!(found(RULE.rule, text, FILE), [
            ("stage0-unsupported-std", "first_chunk"), ("stage0-unsupported-std", "cast_signed"),
            ("stage0-unsupported-std", "div_ceil"),
        ]);
        assert_eq!(found(RULE.rule, "fn f() { x |> u32::cast_signed; }", FILE),
            [("stage0-unsupported-std", "cast_signed")]);
        assert_eq!(found(RULE.rule, "fn f() { x |> ::core::primitive::u32::cast_signed; }", FILE),
            [("stage0-unsupported-std", "cast_signed")]);
        assert_eq!(found(RULE.rule, "fn f() { x |> Option::<u8>::is_none_or(pred); }", FILE),
            [("stage0-unsupported-std", "is_none_or")]);
        none(RULE.rule, &[
            "fn f() { n |> math::div_ceil(2); n |> noop(); n |> ceil(); }",
            "fn f() { stringify!(xs |> first_chunk::<4>()); }",
            "fn f() { n |> div_ceil!(2); }",
        ]);
    }
}
