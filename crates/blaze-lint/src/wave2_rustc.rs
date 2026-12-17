//! Rustc lints for syntax with a bounded token witness.

use super::Anchor;
use crate::Span;
use crate::engine::K;
use crate::wave1::{CheckSpec, Tokens, check_spec};

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum Check {
    MissingAbi,
    UnsafeExtern,
    UnsafeAttribute,
    MacroUse,
    InvalidMacroExport,
    NoMangleConst,
    UnstableFeatures,
    DocMasked,
    ImportBraces,
    Ellipsis,
    RawBorrow,
    NegativeLiteral,
    OverflowingLiteral,
    DefaultFnTypeParameter,
    BreakWithLabelAndLoop,
    IrrefutableLet,
    VarargsWithoutPattern,
    InvalidNanComparisons,
    DynDrop,
    DropBounds,
    ForLoopsOverFallibles,
    UnusedUnsafe,
}

const SPECS: [CheckSpec<Check>; 22] = [
    check_spec(Check::MissingAbi, "missing_abi", Anchor::Word("extern")),
    check_spec(Check::UnsafeExtern, "missing_unsafe_on_extern", Anchor::Word("extern")),
    check_spec(Check::UnsafeAttribute, "unsafe_attr_outside_unsafe", Anchor::Punct(b'#')),
    check_spec(Check::MacroUse, "macro_use_extern_crate", Anchor::Punct(b'#')),
    check_spec(Check::InvalidMacroExport, "invalid_macro_export_arguments", Anchor::Punct(b'#')),
    check_spec(Check::NoMangleConst, "no_mangle_const_items", Anchor::Punct(b'#')),
    check_spec(Check::UnstableFeatures, "unstable_features", Anchor::Punct(b'#')),
    check_spec(Check::DocMasked, "invalid_doc_attributes", Anchor::Punct(b'#')),
    check_spec(Check::ImportBraces, "unused_import_braces", Anchor::Punct(b'{')),
    check_spec(Check::Ellipsis, "ellipsis_inclusive_range_patterns", Anchor::Punct(b'.')),
    check_spec(Check::RawBorrow, "raw_borrows_via_references", Anchor::Word("as")),
    check_spec(Check::NegativeLiteral, "ambiguous_negative_literals", Anchor::Punct(b'-')),
    check_spec(Check::OverflowingLiteral, "overflowing_literals", Anchor::Int),
    check_spec(Check::DefaultFnTypeParameter, "invalid_type_param_default", Anchor::Word("fn")),
    check_spec(Check::BreakWithLabelAndLoop, "break_with_label_and_loop", Anchor::Word("break")),
    check_spec(Check::IrrefutableLet, "irrefutable_let_patterns", Anchor::Word("let")),
    check_spec(Check::VarargsWithoutPattern, "varargs_without_pattern", Anchor::Word("fn")),
    check_spec(Check::InvalidNanComparisons, "invalid_nan_comparisons", Anchor::Word("std")),
    check_spec(Check::DynDrop, "dyn_drop", Anchor::Word("std")),
    check_spec(Check::DropBounds, "drop_bounds", Anchor::Word("std")),
    check_spec(Check::ForLoopsOverFallibles, "for_loops_over_fallibles", Anchor::Word("for")),
    check_spec(Check::UnusedUnsafe, "unused_unsafe", Anchor::Word("unsafe")),
];

const _: () = {
    let mut i = 0;
    while i < SPECS.len() {
        let tag = core::intrinsics::discriminant_value(&SPECS[i].check);
        assert!(crate::sequences::byte_index(tag) == i);
        i += 1;
    }
};

const CHECK_LIST: [Check; SPECS.len()] = crate::wave1::spec_checks(&SPECS);
const ID_LIST: [blaze_lint_defs::LintId; SPECS.len()] = crate::wave1::spec_ids(&SPECS);
pub(super) const CHECKS: &[Check] = &CHECK_LIST;
pub(super) const IDS: &[blaze_lint_defs::LintId] = &ID_LIST;
pub(super) const MASKS: [u128; crate::wave1::OTHER_CLASS + 1] = crate::wave1::spec_masks(&SPECS);

use Check::{
    BreakWithLabelAndLoop, DefaultFnTypeParameter, DocMasked, DropBounds, DynDrop, Ellipsis,
    ForLoopsOverFallibles, ImportBraces, InvalidMacroExport, InvalidNanComparisons,
    IrrefutableLet, MacroUse, MissingAbi, NegativeLiteral, NoMangleConst, OverflowingLiteral,
    RawBorrow, UnsafeAttribute, UnsafeExtern, UnstableFeatures, UnusedUnsafe,
    VarargsWithoutPattern,
};

pub(super) fn check(
    check: Check,
    v: Tokens<'_>,
    i: usize,
    in_use: bool,
    _function_end: Option<usize>,
) -> Option<Span> {
    match check {
        MissingAbi => {
            matches!(v.at(i + 1), "fn" | "{").then(|| v.span(i, i))
        }
        UnsafeExtern => {
            let first = i + 1 + usize::from(v.is_kind(i + 1, K::Lit));
            (v.prev(i) != "unsafe" && v.is(first, "{")).then(|| v.span(i, first))
        }
        ImportBraces => import_braces(v, i, in_use),
        Ellipsis => ellipsis(v, i),
        RawBorrow => raw_borrow(v, i),
        NegativeLiteral => negative_literal(v, i),
        OverflowingLiteral => overflowing_literal(v, i),
        DefaultFnTypeParameter => default_fn_type_parameter(v, i),
        BreakWithLabelAndLoop => break_with_label_and_loop(v, i),
        IrrefutableLet => {
            (matches!(v.prev(i), "if" | "while") && v.is(i + 1, "_") && v.is(i + 2, "="))
                .then(|| v.span(i + 1, i + 1))
        }
        VarargsWithoutPattern => varargs_without_pattern(v, i),
        InvalidNanComparisons => invalid_nan_comparison(v, i, in_use),
        DynDrop | DropBounds => drop_trait(check, v, i, in_use),
        ForLoopsOverFallibles => fallible_loop(v, i),
        UnusedUnsafe => unused_unsafe(v, i),
        UnsafeAttribute | MacroUse | InvalidMacroExport | NoMangleConst | UnstableFeatures
        | DocMasked => attribute(check, v, i),
    }
}

pub(super) fn nan_end(v: Tokens<'_>, i: usize) -> Option<usize> {
    let start = i.checked_sub(2)?;
    if !v.pair(start, ":", ":") || !v.is(i, "std")
        || matches!(v.prev(start), ">" | ")" | "]")
        || v.ident(start.wrapping_sub(1)) && !matches!(v.prev(start), "return" | "if" | "while")
        || !v.pair(i + 1, ":", ":")
    {
        return None;
    }
    let primitive = if v.is(i + 3, "primitive") && v.pair(i + 4, ":", ":") {
        i + 6
    } else {
        i + 3
    };
    (matches!(v.at(primitive), "f32" | "f64") && v.pair(primitive + 1, ":", ":")
        && v.is(primitive + 3, "NAN")).then_some(primitive + 3)
}

fn invalid_nan_comparison(v: Tokens<'_>, i: usize, in_use: bool) -> Option<Span> {
    if in_use {
        return None;
    }
    let end = nan_end(v, i)?;
    let start = i.checked_sub(2)?;
    let equality = |op| v.pair(op, "=", "=") || v.pair(op, "!", "=");
    if equality(end + 1) && expression_start(v.prev(start)) {
        return Some(v.span(start, end));
    }
    let op = start.checked_sub(2)?;
    if !equality(op)
        || !matches!(v.at(end + 1), ")" | "}" | "]" | "," | ";" | "{" | "&" | "|")
    {
        return None;
    }
    // The left operand already reports when both sides are NaN.
    let left_reported = |distance| {
        op.checked_sub(distance).is_some_and(|left| {
            nan_end(v, left) == op.checked_sub(1) && expression_start(v.prev(left - 2))
        })
    };
    if left_reported(7) || left_reported(10) {
        return None;
    }
    Some(v.span(start, end))
}

fn expression_start(previous: &str) -> bool {
    matches!(previous, "(" | "{" | "[" | "=" | "," | ";" | "return" | "if" | "while")
}

fn drop_trait(check: Check, v: Tokens<'_>, i: usize, in_use: bool) -> Option<Span> {
    let start = i.checked_sub(2)?;
    if in_use || !v.pair(start, ":", ":") || !v.pair(i + 1, ":", ":")
        || !v.is(i + 3, "ops") || !v.pair(i + 4, ":", ":") || !v.is(i + 6, "Drop")
    {
        return None;
    }
    let hit = if matches!(check, Check::DynDrop) {
        v.prev(start) == "dyn"
    } else {
        let parameter = start.checked_sub(2)?;
        v.ident(parameter) && v.is(parameter + 1, ":")
            && matches!(v.prev(parameter), "<" | "where")
    };
    hit.then(|| v.span(start, i + 6))
}

fn fallible_loop(v: Tokens<'_>, i: usize) -> Option<Span> {
    if !v.ident(i + 1) || !v.is(i + 2, "in") || !v.pair(i + 3, ":", ":")
        || !v.is(i + 5, "std") || !v.pair(i + 6, ":", ":")
        || !v.pair(i + 9, ":", ":") || !v.pair(i + 12, ":", ":")
        || !matches!((v.at(i + 8), v.at(i + 11), v.at(i + 14)),
            ("option", "Option", "Some") | ("result", "Result", "Ok" | "Err"))
        || !v.is(i + 15, "(")
    {
        return None;
    }
    let end = v.close(i + 15)?;
    v.is(end + 1, "{").then(|| v.span(i + 3, end))
}

fn unused_unsafe(v: Tokens<'_>, i: usize) -> Option<Span> {
    if !v.is(i + 1, "{") || v.prev(i) == "]" {
        return None;
    }
    let end = v.close(i + 1)?;
    let first = i + 2;
    // Macros, paths and expressions with operators need resolution. The
    // literal-only cases have no operation that can require an unsafe block.
    (end == first || end == first + 1 && (matches!(v.at(first), "true" | "false")
        || matches!(v.toks[first].k, K::Int | K::Float | K::Lit))).then(|| v.span(i, end))
}

fn attribute(check: Check, v: Tokens<'_>, i: usize) -> Option<Span> {
    if v.toks[i].in_attr() {
        return None;
    }
    let inner = v.is(i + 1, "!");
    let open = i + 1 + usize::from(inner);
    if !v.is(open, "[") {
        return None;
    }
    let end = v.close(open)?;
    let name = open + 1;
    let args = name + 1;
    let first = args + 1;
    let item = after_visibility(v, end + 1)?;
    let hit = match check {
        UnsafeAttribute => match v.at(name) {
            "no_mangle" | "naked" => args == end,
            "export_name" | "link_section" => name + 3 == end && v.is(args, "="),
            _ => false,
        },
        MacroUse => !inner && v.is(name, "macro_use") && v.is(item, "extern")
            && v.is(item + 1, "crate"),
        InvalidMacroExport => !inner && v.is(name, "macro_export") && v.is(args, "(")
            && v.ident(first) && matches!(v.at(first + 1), "," | ")")
            && (!v.is(first, "local_inner_macros")
                || v.is(first + 1, ",") && v.ident(first + 2)),
        NoMangleConst => !inner && (v.is(name, "no_mangle") && args == end
            || v.is(name, "unsafe") && v.is(args, "(") && v.is(first, "no_mangle")
                && v.is(first + 1, ")") && first + 2 == end)
            && v.is(item, "const") && v.ident(item + 1) && v.is(item + 2, ":"),
        UnstableFeatures => inner && v.is(name, "feature") && v.is(args, "(")
            && v.ident(first),
        DocMasked => !inner && v.is(name, "doc") && v.is(args, "(") && v.is(first, "masked")
            && first + 2 == end && v.is(first + 1, ")")
            && (matches!(v.at(item), "fn" | "type" | "struct" | "enum" | "mod" | "trait")
                || v.is(item, "extern") && v.is(item + 1, "crate") && v.is(item + 2, "self")),
        MissingAbi | UnsafeExtern | ImportBraces | Ellipsis | RawBorrow | NegativeLiteral
        | OverflowingLiteral | DefaultFnTypeParameter | BreakWithLabelAndLoop | IrrefutableLet
        | VarargsWithoutPattern | InvalidNanComparisons | DynDrop | DropBounds
        | ForLoopsOverFallibles | UnusedUnsafe => false,
    };
    hit.then(|| v.span(i, end))
}

fn after_visibility(v: Tokens<'_>, i: usize) -> Option<usize> {
    if !v.is(i, "pub") {
        return Some(i);
    }
    if v.is(i + 1, "(") {
        return Some(v.close(i + 1)? + 1);
    }
    Some(i + 1)
}

fn import_braces(v: Tokens<'_>, i: usize, in_use: bool) -> Option<Span> {
    if !in_use {
        return None;
    }
    let end = v.close(i)?;
    let first = i + 1;
    if v.is(first, "self") || !(v.ident(first) || v.is(first, "*")) {
        return None;
    }
    let last = if v.is(first + 1, "as") && v.ident(first + 2) { first + 2 } else { first };
    (last + 1 == end || last + 2 == end && v.is(last + 1, ",")).then(|| v.span(i, end))
}

fn ellipsis(v: Tokens<'_>, i: usize) -> Option<Span> {
    if !v.pair(i, ".", ".") || !v.pair(i + 1, ".", ".") {
        return None;
    }
    // On valid unexpanded Rust, three adjacent dots with an integer or character endpoint
    // form a range pattern. Variadic parameters end with the dots.
    (v.is_kind(i + 3, K::Int)
        || v.is_kind(i + 3, K::Lit) && v.at(i + 3).starts_with('\''))
        .then(|| v.span(i, i + 2))
}

fn raw_borrow(v: Tokens<'_>, i: usize) -> Option<Span> {
    let place = i.wrapping_sub(1);
    let borrow = i.wrapping_sub(if v.is(i.wrapping_sub(2), "mut") { 3 } else { 2 });
    if !v.ident(place) || !v.is(borrow, "&") || v.prev(borrow) == "&"
        || !matches!(v.prev(borrow), "=" | "return" | "(" | "," | "{")
        || !v.is(i + 1, "*") || !matches!(v.at(i + 2), "const" | "mut")
    {
        return None;
    }
    Some(v.span(borrow, i + 2))
}

fn negative_literal(v: Tokens<'_>, i: usize) -> Option<Span> {
    if !matches!(v.prev(i), "=" | "return" | "(" | "[" | "," | "{" | ";")
        || !(v.is_kind(i + 1, K::Int) || v.is_kind(i + 1, K::Float))
        || !v.is(i + 2, ".") || !v.ident(i + 3) || !v.is(i + 4, "(")
    {
        return None;
    }
    let end = v.close(i + 4)?;
    (!matches!(v.at(end + 1), "." | "[" | "(" | "?")).then(|| v.span(i, end))
}

fn overflowing_literal(v: Tokens<'_>, i: usize) -> Option<Span> {
    let raw = v.at(i);
    // Fixed-width suffixes have the same limits on every target.
    let (bits, suffix_len) = match raw.as_bytes() {
        [.., b'u' | b'i', b'8'] => (8, 2),
        [.., b'u' | b'i', b'1', b'6'] => (16, 3),
        [.., b'u' | b'i', b'3', b'2'] => (32, 3),
        [.., b'u' | b'i', b'6', b'4'] => (64, 3),
        [.., b'u' | b'i', b'1', b'2', b'8'] => (128, 4),
        _ => return None,
    };
    let (digits, suffix) = raw.split_at(raw.len() - suffix_len);
    let (value, overflow) = Tokens::integer_digits(digits)?;
    let signed = suffix.starts_with('i');
    let max = if signed {
        // A subtraction does not grant its RHS the extra negative magnitude.
        // Keep ambiguous cases conservative, e.g. a label before a break value.
        let left = i.wrapping_sub(2);
        // A closing attribute leaves the following minus unary.
        let bracket_expr = v.is(left, "]") && v.toks.get(left).is_some_and(|t| !t.in_attr());
        let subtraction = bracket_expr || matches!(v.at(left), ")" | "?")
            || v.atom(left) && !matches!(v.at(left), "return" | "break" | "yield" | "if"
                | "while" | "match" | "in" | "else" | "become");
        let negative = v.prev(i) == "-" && !subtraction;
        (1u128 << (bits - 1)) - u128::from(!negative)
    } else {
        u128::MAX >> (128 - bits)
    };
    (overflow || value > max).then(|| v.span(i, i))
}

fn break_with_label_and_loop(v: Tokens<'_>, i: usize) -> Option<Span> {
    if !v.is_kind(i + 1, K::Life) {
        return None;
    }
    let open = i + 2 + usize::from(v.is(i + 2, "loop"));
    if !v.is(open, "{") {
        return None;
    }
    let end = v.close(open)?;
    matches!(v.at(end + 1), ";" | "}" | ")" | ",").then(|| v.span(i, end))
}

fn default_fn_type_parameter(v: Tokens<'_>, i: usize) -> Option<Span> {
    (v.ident(i + 1) && v.is(i + 2, "<") && v.ident(i + 3) && v.is(i + 4, "="))
        .then(|| v.span(i + 3, i + 4))
}

fn varargs_without_pattern(v: Tokens<'_>, i: usize) -> Option<Span> {
    let open = i + 2;
    if !v.ident(i + 1) || !v.is(open, "(") {
        return None;
    }
    let close = v.close(open)?;
    // Foreign declarations and function pointers do not have a function body here.
    if close < open + 4 || !v.is(close + 1, "{") {
        return None;
    }
    let tail = close - usize::from(v.prev(close) == ",");
    let dots = tail - 3;
    (matches!(v.prev(dots), "(" | ",") && v.pair(dots, ".", ".")
        && v.pair(dots + 1, ".", ".")).then(|| v.span(dots, tail - 1))
}
