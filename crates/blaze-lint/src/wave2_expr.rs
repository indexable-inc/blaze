//! Bounded expression recognizers. Literal receivers establish the operation without
//! guessing the type of an identifier or the meaning of an unresolved method call.

use crate::Span;
use crate::engine::K;
use crate::wave1::{CheckSpec, Tokens, check_spec};
use super::Anchor;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum Check {
    ElseFormatting,
    UnaryFormatting,
    MissingElse,
    MultiAssignments,
    EmptyLoop,
    EmptyEnum,
    EmptyStruct,
    WhileFloat,
    UnusedRounding,
    StringAsBytes,
    NeedlessAsBytes,
    SlicedStringAsBytes,
    BytesCount,
    BytesNth,
    NeedlessCharacterIteration,
    StringCharsAny,
    NoEffectReplace,
    CollapsibleReplace,
    IgnoreCaseCmp,
    DigitAsciiRadix,
    ToDigitIsSome,
    LetUnit,
    UnusedUnit,
    ForUnbounded,
    SingleElementLoop,
    ManualStrRepeat,
    BoxCollection,
    CastNanToInt,
    IneffectiveOpenOptions,
    SuspiciousOpenOptions,
    JoinAbsolutePaths,
    PathBufPushOverwrite,
    ManualClear,
    DoubleEndedIteratorLast,
    ByRefPeekablePeek,
    MissingTransmuteAnnotations,
    RepeatVecWithCapacity,
    RcCloneInVecInit,
}

const SPECS: [CheckSpec<Check>; 38] = [
    check_spec(Check::ElseFormatting, "clippy::suspicious_else_formatting", Anchor::Word("else")),
    check_spec(
        Check::UnaryFormatting,
        "clippy::suspicious_unary_op_formatting",
        Anchor::Punct(b'!'),
    ),
    check_spec(Check::MissingElse, "clippy::possible_missing_else", Anchor::Word("if")),
    check_spec(Check::MultiAssignments, "clippy::multi_assignments", Anchor::Punct(b'=')),
    check_spec(Check::EmptyLoop, "clippy::empty_loop", Anchor::Word("loop")),
    check_spec(Check::EmptyEnum, "clippy::empty_enums", Anchor::Word("enum")),
    check_spec(Check::EmptyStruct, "clippy::empty_structs_with_brackets", Anchor::Word("struct")),
    check_spec(Check::WhileFloat, "clippy::while_float", Anchor::Word("while")),
    check_spec(Check::UnusedRounding, "clippy::unused_rounding", Anchor::Float),
    check_spec(Check::StringAsBytes, "clippy::string_lit_as_bytes", Anchor::Lit),
    check_spec(Check::NeedlessAsBytes, "clippy::needless_as_bytes", Anchor::Lit),
    check_spec(Check::SlicedStringAsBytes, "clippy::sliced_string_as_bytes", Anchor::Lit),
    check_spec(Check::BytesCount, "clippy::bytes_count_to_len", Anchor::Lit),
    check_spec(Check::BytesNth, "clippy::bytes_nth", Anchor::Lit),
    check_spec(
        Check::NeedlessCharacterIteration,
        "clippy::needless_character_iteration",
        Anchor::Lit,
    ),
    check_spec(Check::StringCharsAny, "clippy::string_lit_chars_any", Anchor::Lit),
    check_spec(Check::NoEffectReplace, "clippy::no_effect_replace", Anchor::Lit),
    check_spec(Check::CollapsibleReplace, "clippy::collapsible_str_replace", Anchor::Lit),
    check_spec(Check::IgnoreCaseCmp, "clippy::manual_ignore_case_cmp", Anchor::Lit),
    check_spec(Check::DigitAsciiRadix, "clippy::is_digit_ascii_radix", Anchor::Lit),
    check_spec(Check::ToDigitIsSome, "clippy::to_digit_is_some", Anchor::Lit),
    check_spec(Check::LetUnit, "clippy::let_unit_value", Anchor::Word("let")),
    check_spec(Check::UnusedUnit, "clippy::unused_unit", Anchor::Word("fn")),
    check_spec(Check::ForUnbounded, "clippy::for_unbounded_range", Anchor::Word("for")),
    check_spec(Check::SingleElementLoop, "clippy::single_element_loop", Anchor::Word("for")),
    check_spec(Check::ManualStrRepeat, "clippy::manual_str_repeat", Anchor::Word("std")),
    check_spec(Check::BoxCollection, "clippy::box_collection", Anchor::Word("std")),
    check_spec(Check::CastNanToInt, "clippy::cast_nan_to_int", Anchor::Word("std")),
    check_spec(
        Check::IneffectiveOpenOptions,
        "clippy::ineffective_open_options",
        Anchor::Word("std"),
    ),
    check_spec(
        Check::SuspiciousOpenOptions,
        "clippy::suspicious_open_options",
        Anchor::Word("std"),
    ),
    check_spec(Check::JoinAbsolutePaths, "clippy::join_absolute_paths", Anchor::Word("std")),
    check_spec(Check::PathBufPushOverwrite, "clippy::path_buf_push_overwrite", Anchor::Word("std")),
    check_spec(Check::ManualClear, "clippy::manual_clear", Anchor::Word("std")),
    check_spec(Check::DoubleEndedIteratorLast, "clippy::double_ended_iterator_last", Anchor::Lit),
    check_spec(Check::ByRefPeekablePeek, "clippy::by_ref_peekable_peek", Anchor::Lit),
    check_spec(
        Check::MissingTransmuteAnnotations,
        "clippy::missing_transmute_annotations",
        Anchor::Word("std"),
    ),
    check_spec(
        Check::RepeatVecWithCapacity,
        "clippy::repeat_vec_with_capacity",
        Anchor::Word("std"),
    ),
    check_spec(Check::RcCloneInVecInit, "clippy::rc_clone_in_vec_init", Anchor::Word("std")),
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

pub(super) fn check(
    check: Check,
    v: Tokens<'_>,
    i: usize,
    in_use: bool,
    function_end: Option<usize>,
) -> Option<Span> {
    use Check::{
        BoxCollection, ByRefPeekablePeek, BytesCount, BytesNth, CastNanToInt, CollapsibleReplace,
        DigitAsciiRadix, DoubleEndedIteratorLast, ElseFormatting, EmptyEnum, EmptyLoop,
        EmptyStruct, ForUnbounded, IgnoreCaseCmp, IneffectiveOpenOptions, JoinAbsolutePaths,
        LetUnit, ManualClear, ManualStrRepeat, MissingElse, MissingTransmuteAnnotations,
        MultiAssignments, NeedlessAsBytes, NeedlessCharacterIteration, NoEffectReplace,
        PathBufPushOverwrite, RcCloneInVecInit, RepeatVecWithCapacity, SingleElementLoop,
        SlicedStringAsBytes, StringAsBytes, StringCharsAny, SuspiciousOpenOptions, ToDigitIsSome,
        UnaryFormatting, UnusedRounding, UnusedUnit, WhileFloat,
    };
    if in_use {
        return None;
    }
    let end = match check {
        ElseFormatting => else_formatting(v, i)?,
        UnaryFormatting => {
            let op = i.checked_sub(2)?;
            if !(v.pair(op, "&", "&") || v.pair(op, "|", "|"))
                || !v.atom(op.checked_sub(1)?)
                || v.toks[i - 1].end != v.toks[i].start
                || v.at(i + 1).is_empty()
                || !gap(v, i, i + 1)?.ends_with(' ')
            {
                return None;
            }
            i
        }
        MissingElse => {
            if !v.atom(i + 1) || !v.is(i + 2, "{") || v.prev(i) == "else" {
                return None;
            }
            let then = v.close(i + 2)?;
            if !matches!(v.at(then + 1), "{" | "if")
                || gap(v, then, then + 1)?.contains('\n')
            {
                return None;
            }
            then + 1
        }
        MultiAssignments => multi_assignments(v, i)?,
        EmptyLoop => {
            // A parameterless function cannot be the panic handler excluded by Clippy.
            if !v.is(i + 1, "{") || v.close(i + 1)? != i + 2 || v.prev(i) != "{"
                || !v.is(i.checked_sub(2)?, ")") || !v.is(i.checked_sub(3)?, "(")
                || !v.is(i.checked_sub(5)?, "fn") || function_end != Some(i + 3)
            {
                return None;
            }
            i + 2
        }
        EmptyEnum | EmptyStruct => {
            if !v.ident(i + 1) || !v.is(i + 2, "{") || v.close(i + 2)? != i + 3 {
                return None;
            }
            i + 3
        }
        WhileFloat => {
            let rhs = float_comparison_rhs(v, i + 2)?;
            if !v.is_kind(i + 1, K::Float) || !v.is_kind(rhs, K::Float) || !v.is(rhs + 1, "{") {
                return None;
            }
            rhs
        }
        UnusedRounding => {
            if !matches!(v.at(i + 2), "ceil" | "floor" | "round") || !whole_float(v.at(i)) {
                return None;
            }
            method0(v, i, v.at(i + 2))?
        }
        StringAsBytes => {
            let end = method0(v, i, "as_bytes")?;
            if !short_ascii_string(v, i) || v.prev(i) == "match"
                || v.match_operator(end + 2) == Some(end + 1)
                || v.match_operator(end + 3) == Some(end + 1)
            {
                return None;
            }
            end
        }
        NeedlessAsBytes => {
            let bytes = method0(v, i, "as_bytes")?;
            if !string(v, i) {
                return None;
            }
            method0(v, bytes, "len").or_else(|| method0(v, bytes, "is_empty"))?
        }
        SlicedStringAsBytes => method0(v, bounded_string_slice(v, i)?, "as_bytes")?,
        BytesCount | BytesNth => {
            if !string(v, i) {
                return None;
            }
            let bytes = method0(v, i, "bytes")?;
            if matches!(check, BytesCount) {
                method0(v, bytes, "count")?
            } else {
                method1(v, bytes, "nth")?
            }
        }
        NeedlessCharacterIteration | StringCharsAny => {
            if !string(v, i) {
                return None;
            }
            let chars = method0(v, i, "chars")?;
            let open = chars + 3;
            if !v.is(chars + 1, ".") || !v.is(open, "(")
                || !v.is(open + 1, "|") || !v.ident(open + 2)
                || !v.is(open + 3, "|")
            {
                return None;
            }
            let method = v.at(chars + 2);
            let arg = v.at(open + 2);
            if arg.len() > 64 {
                return None;
            }
            let body = open + 4;
            let last = if matches!(check, NeedlessCharacterIteration) {
                let receiver = match method {
                    "all" => body,
                    "any" if v.is(body, "!") => body + 1,
                    _ => return None,
                };
                if !v.is(receiver, arg) {
                    return None;
                }
                method0(v, receiver, "is_ascii")?
            } else {
                if method != "any" || !v.is(body, arg)
                    || !v.pair(body + 1, "=", "=")
                    || !character(v, body + 3)
                {
                    return None;
                }
                body + 3
            };
            if v.close(open)? != last + 1 {
                return None;
            }
            last + 1
        }
        NoEffectReplace | CollapsibleReplace => {
            if !string(v, i) {
                return None;
            }
            let end = literal_replace(v, i)?;
            if matches!(check, NoEffectReplace) {
                if string_body(v, i + 4)? != string_body(v, i + 6)? {
                    return None;
                }
                end
            } else {
                let next_end = literal_replace(v, end)?;
                let first = simple_char(v, i + 4)?;
                let second = simple_char(v, end + 4)?;
                let replacement = string_body(v, i + 6)?;
                if first == second || replacement.contains('\\') || replacement.contains(second)
                    || replacement != string_body(v, end + 6)?
                {
                    return None;
                }
                next_end
            }
        }
        IgnoreCaseCmp => {
            if !string(v, i) {
                return None;
            }
            let method = v.at(i + 2);
            if !matches!(method, "to_ascii_lowercase" | "to_ascii_uppercase") {
                return None;
            }
            let call = method0(v, i, method)?;
            if !(v.pair(call + 1, "=", "=") || v.pair(call + 1, "!", "="))
                || !string(v, call + 3)
            {
                return None;
            }
            let end = method0(v, call + 3, method)?;
            if matches!(v.at(end + 1), "." | "[" | "?" | "+" | "*") {
                return None;
            }
            end
        }
        DigitAsciiRadix | ToDigitIsSome => {
            if !character(v, i) {
                return None;
            }
            if matches!(check, DigitAsciiRadix) {
                let end = method1(v, i, "is_digit")?;
                if !matches!(v.at(i + 4), "10" | "16") {
                    return None;
                }
                end
            } else {
                method0(v, method1(v, i, "to_digit")?, "is_some")?
            }
        }
        LetUnit => {
            if !v.ident(i + 1) || v.is(i + 1, "_") || !v.is(i + 2, "=")
                || !v.is(i + 3, "(") || v.close(i + 3)? != i + 4 || !v.is(i + 5, ";")
            {
                return None;
            }
            i + 4
        }
        UnusedUnit => {
            if !v.ident(i + 1) || !v.is(i + 2, "(") {
                return None;
            }
            let args = v.close(i + 2)?;
            if !v.pair(args + 1, "-", ">") || !v.is(args + 3, "(") || v.close(args + 3)? != args + 4
                || !matches!(v.at(args + 5), "{" | "where" | "using" | ";")
            {
                return None;
            }
            args + 4
        }
        ForUnbounded => {
            let start = for_start(v, i)?;
            if !matches!(v.toks.get(start)?.k, K::Int) && !character(v, start) {
                return None;
            }
            if !v.pair(start + 1, ".", ".") || !v.is(start + 3, "{") {
                return None;
            }
            let close = v.close(start + 3)?;
            if close != start + 4 && !simple_loop_body(v, start + 3, close) {
                return None;
            }
            close
        }
        SingleElementLoop => {
            let start = for_start(v, i)?;
            if !v.is(start, "&") || !v.is(start + 1, "[") || !v.atom(start + 2)
                || v.close(start + 1)? != start + 3 || !v.is(start + 4, "{")
            {
                return None;
            }
            let close = v.close(start + 4)?;
            if !simple_loop_body(v, start + 4, close) {
                return None;
            }
            close
        }
        ManualStrRepeat => manual_str_repeat(v, i)?,
        BoxCollection => box_collection(v, i)?,
        CastNanToInt => cast_nan_to_int(v, i)?,
        IneffectiveOpenOptions => open_options(v, i, "append")?,
        SuspiciousOpenOptions => open_options(v, i, "create")?,
        JoinAbsolutePaths => absolute_path_argument(v, i, "Path", "new", "join")?,
        PathBufPushOverwrite => absolute_path_argument(v, i, "PathBuf", "from", "push")?,
        ManualClear => manual_clear(v, i)?,
        DoubleEndedIteratorLast => {
            let iter = string_iterator(v, i)?;
            method0(v, iter, "last")?
        }
        ByRefPeekablePeek => by_ref_peekable_peek(v, i)?,
        MissingTransmuteAnnotations => {
            let function = std_item(v, i, "mem", "transmute")?;
            if !v.is(function + 1, "(") {
                return None;
            }
            v.close(function + 1)?
        }
        RepeatVecWithCapacity | RcCloneInVecInit => repeated_allocation(v, i, check)?,
    };
    Some(v.span(i, end))
}

fn gap<'t>(v: Tokens<'t>, left: usize, right: usize) -> Option<&'t str> {
    let start = crate::index(v.toks.get(left)?.end);
    let end = crate::index(v.toks.get(right)?.start);
    // Formatting only uses short trivia. Long gaps and comments cannot trigger the rules.
    if end.checked_sub(start)? > 64 {
        return None;
    }
    let trivia = v.text.get(start..end)?;
    trivia.bytes().all(|b| b.is_ascii_whitespace()).then_some(trivia)
}

fn else_formatting(v: Tokens<'_>, i: usize) -> Option<usize> {
    if v.prev(i) != "}" || !matches!(v.at(i + 1), "{" | "if") {
        return None;
    }
    let before = gap(v, i.checked_sub(1)?, i)?;
    let (_, after_line) = gap(v, i, i + 1)?.split_once('\n')?;
    if v.is(i + 1, "{") && !after_line.contains('\n')
        && before.split_once('\n').is_some_and(|(_, before_line)| !before_line.contains('\n'))
    {
        return None;
    }
    Some(i + 1)
}

fn multi_assignments(v: Tokens<'_>, i: usize) -> Option<usize> {
    let lhs = i.checked_sub(1)?;
    if !v.ident(lhs) || !matches!(v.prev(lhs), "{" | ";" | "}") || v.is(i + 1, "=") {
        return None;
    }
    let parenthesized = v.is(i + 1, "(");
    let inner = i + 1 + usize::from(parenthesized);
    if !v.ident(inner) || !v.is(inner + 1, "=") || v.is(inner + 2, "=") || !v.atom(inner + 2) {
        return None;
    }
    if parenthesized && v.close(i + 1)? != inner + 3 {
        return None;
    }
    Some(inner + 2 + usize::from(parenthesized))
}

fn float_comparison_rhs(v: Tokens<'_>, op: usize) -> Option<usize> {
    let lhs = v.at(op);
    if matches!(lhs, "<" | ">" | "=" | "!") && v.pair(op, lhs, "=") {
        Some(op + 2)
    } else {
        matches!(lhs, "<" | ">").then_some(op + 1)
    }
}

fn whole_float(text: &str) -> bool {
    let Some(value) = text.strip_suffix("f32").or_else(|| text.strip_suffix("f64")) else {
        return false;
    };
    // Plain decimal literals suffice for a proof. Integral exponents and separators
    // can be handled where the lexer exposes the decoded float.
    if value.len() > 33 {
        return false;
    }
    let (whole, fraction) = value.split_once('.').unwrap_or((value, ""));
    !whole.is_empty() && whole.len() <= 16 && fraction.len() <= 16
        && whole.bytes().all(|b| b.is_ascii_digit())
        && fraction.bytes().all(|b| b == b'0')
}

fn string(v: Tokens<'_>, i: usize) -> bool {
    v.is_kind(i, K::Lit) && (v.at(i).starts_with('"') || v.at(i).starts_with("r\"") || v.at(i).starts_with("r#"))
}

fn character(v: Tokens<'_>, i: usize) -> bool {
    v.is_kind(i, K::Lit) && v.at(i).starts_with('\'')
}

fn simple_char(v: Tokens<'_>, i: usize) -> Option<char> {
    if !character(v, i) || v.at(i).len() != 3 {
        return None;
    }
    let byte = v.at(i).as_bytes()[1];
    (byte.is_ascii() && byte != b'\\').then_some(char::from(byte))
}

fn string_body<'t>(v: Tokens<'t>, i: usize) -> Option<&'t str> {
    if !v.is_kind(i, K::Lit) || v.at(i).len() > 34 {
        return None;
    }
    v.at(i).strip_prefix('"')?.strip_suffix('"')
}

fn short_ascii_string(v: Tokens<'_>, i: usize) -> bool {
    string_body(v, i).is_some_and(|body| body.is_ascii() && !body.contains('\\'))
}

fn method0(v: Tokens<'_>, receiver_end: usize, name: &str) -> Option<usize> {
    let open = receiver_end + 3;
    if !v.is(receiver_end + 1, ".") || !v.is(receiver_end + 2, name) || !v.is(open, "(") {
        return None;
    }
    let end = v.close(open)?;
    (end == open + 1).then_some(end)
}

fn method1(v: Tokens<'_>, receiver_end: usize, name: &str) -> Option<usize> {
    let open = receiver_end + 3;
    if !v.is(receiver_end + 1, ".") || !v.is(receiver_end + 2, name) || !v.is(open, "(")
        || !v.atom(open + 1)
    {
        return None;
    }
    let end = v.close(open)?;
    (end == open + 2).then_some(end)
}

fn literal_replace(v: Tokens<'_>, receiver_end: usize) -> Option<usize> {
    let open = receiver_end + 3;
    if !v.is(receiver_end + 1, ".") || !v.is(receiver_end + 2, "replace") || !v.is(open, "(")
        || !(character(v, open + 1) || string(v, open + 1))
        || !v.is(open + 2, ",") || !string(v, open + 3)
    {
        return None;
    }
    let end = v.close(open)?;
    (end == open + 4).then_some(end)
}

fn bounded_string_slice(v: Tokens<'_>, i: usize) -> Option<usize> {
    if !string(v, i) || !v.is(i + 1, "[") {
        return None;
    }
    let end = v.close(i + 1)?;
    let range = if v.is_kind(i + 2, K::Int) { i + 3 } else { i + 2 };
    if !v.pair(range, ".", ".") {
        return None;
    }
    let upper = if v.is(range + 2, "=") { range + 3 } else { range + 2 };
    let has_lower = range == i + 3;
    let has_upper = end == upper + 1 && v.is_kind(upper, K::Int);
    if !has_upper && !(has_lower && end == range + 2) {
        return None;
    }
    Some(end)
}

fn for_start(v: Tokens<'_>, i: usize) -> Option<usize> {
    (v.ident(i + 1) && v.is(i + 2, "in")).then_some(i + 3)
}

fn simple_loop_body(v: Tokens<'_>, open: usize, close: usize) -> bool {
    // A standalone call without arguments cannot contain a break or continue expression.
    v.ident(open + 1) && v.is(open + 2, "(") && v.close(open + 2) == Some(open + 3)
        && v.is(open + 4, ";") && close == open + 5
}

fn manual_str_repeat(v: Tokens<'_>, i: usize) -> Option<usize> {
    if !absolute_std(v, i) || !v.is(i + 3, "iter") || !v.pair(i + 4, ":", ":")
        || !v.is(i + 6, "repeat") || !v.is(i + 7, "(")
        || !(character(v, i + 8) || string(v, i + 8))
        || v.close(i + 7)? != i + 9
    {
        return None;
    }
    let take = method1(v, i + 9, "take")?;
    if !v.is(take + 1, ".") || !v.is(take + 2, "collect") || !v.pair(take + 3, ":", ":")
        || !v.is(take + 5, "<") || !absolute_std(v, take + 8)
        || !v.is(take + 11, "string") || !v.pair(take + 12, ":", ":")
        || !v.is(take + 14, "String") || !v.is(take + 15, ">") || !v.is(take + 16, "(")
    {
        return None;
    }
    let end = v.close(take + 16)?;
    (end == take + 17).then_some(end)
}

fn absolute_std(v: Tokens<'_>, at: usize) -> bool {
    at >= 2 && v.pair(at - 2, ":", ":") && v.is(at, "std") && v.pair(at + 1, ":", ":")
        && !v.ident(at.wrapping_sub(3))
}

fn box_collection(v: Tokens<'_>, i: usize) -> Option<usize> {
    if !absolute_std(v, i) || !v.is(i + 3, "boxed") || !v.pair(i + 4, ":", ":")
        || !v.is(i + 6, "Box") || !v.is(i + 7, "<") || !absolute_std(v, i + 10)
        || !v.pair(i + 14, ":", ":")
    {
        return None;
    }
    match (v.at(i + 13), v.at(i + 16)) {
        ("string", "String") if v.is(i + 17, ">") => Some(i + 17),
        ("vec", "Vec") if v.is(i + 17, "<") && v.ident(i + 18) && v.is(i + 19, ">")
            && v.is(i + 20, ">") => Some(i + 20),
        _ => None,
    }
}

fn cast_nan_to_int(v: Tokens<'_>, i: usize) -> Option<usize> {
    if !absolute_std(v, i) {
        return None;
    }
    let end = super::rustc::nan_end(v, i)?;
    if !v.is(end + 1, "as")
        || !matches!(v.at(end + 2), "i8" | "i16" | "i32" | "i64" | "i128" | "isize"
            | "u8" | "u16" | "u32" | "u64" | "u128" | "usize")
        || v.is(end + 3, ":")
    {
        return None;
    }
    Some(end + 2)
}

fn std_item(v: Tokens<'_>, at: usize, module: &str, item: &str) -> Option<usize> {
    (absolute_std(v, at) && v.is(at + 3, module) && v.pair(at + 4, ":", ":")
        && v.is(at + 6, item)).then_some(at + 6)
}

fn constructor(v: Tokens<'_>, at: usize, method: &str) -> Option<usize> {
    if !v.pair(at + 1, ":", ":") || !v.is(at + 3, method) || !v.is(at + 4, "(") {
        return None;
    }
    v.close(at + 4)
}

fn open_options(v: Tokens<'_>, i: usize, other: &str) -> Option<usize> {
    let ty = std_item(v, i, "fs", "OpenOptions")?;
    let new = constructor(v, ty, "new")?;
    if new != ty + 5 {
        return None;
    }
    let option = |receiver, name| {
        let end = method1(v, receiver, name)?;
        v.is(end - 1, "true").then_some(end)
    };
    let options = option(new, "write").and_then(|first| option(first, other))
        .or_else(|| option(new, other).and_then(|first| option(first, "write")))?;
    method1(v, options, "open")
}

fn absolute_path_argument(
    v: Tokens<'_>, i: usize, ty: &str, constructor_name: &str, method: &str,
) -> Option<usize> {
    let path = std_item(v, i, "path", ty)?;
    let receiver = constructor(v, path, constructor_name)?;
    if receiver != path + 6 || !string(v, receiver - 1) {
        return None;
    }
    let target = if method == "push" {
        local_receiver(v, i - 2, receiver).unwrap_or(receiver)
    } else {
        receiver
    };
    let end = method1(v, target, method)?;
    let path = string_body(v, end - 1)?;
    // Two leading slashes denote a UNC prefix with additional Windows rules.
    (path == "/" || path.starts_with('/') && !path.starts_with("//")).then_some(end)
}

fn manual_clear(v: Tokens<'_>, i: usize) -> Option<usize> {
    let ty = std_item(v, i, "vec", "Vec")?;
    let constructed = constructor(v, ty, "from")?;
    let receiver = local_receiver(v, i - 2, constructed).unwrap_or(constructed);
    let end = method1(v, receiver, "truncate")?;
    v.is(end - 1, "0").then_some(end)
}

fn string_iterator(v: Tokens<'_>, i: usize) -> Option<usize> {
    if !string(v, i) {
        return None;
    }
    let method = v.at(i + 2);
    if !matches!(method, "chars" | "bytes" | "char_indices") {
        return None;
    }
    method0(v, i, method)
}

/// Finds an immediate use of a local initialized by the proven receiver expression.
fn local_receiver(v: Tokens<'_>, start: usize, end: usize) -> Option<usize> {
    let binding = start.checked_sub(2)?;
    let receiver = if v.is(end + 2, "let") && v.is(end + 3, "_") && v.is(end + 4, "=") {
        end + 5
    } else {
        end + 2
    };
    if !v.is(binding.checked_sub(2)?, "let") || !v.is(binding - 1, "mut")
        || !v.ident(binding) || !v.is(binding + 1, "=") || !v.is(end + 1, ";")
        || v.at(binding).len() > 64 || !v.is(receiver, v.at(binding))
    {
        return None;
    }
    Some(receiver)
}

fn by_ref_peekable_peek(v: Tokens<'_>, i: usize) -> Option<usize> {
    let iter = string_iterator(v, i)?;
    let receiver = local_receiver(v, i, iter)?;
    let borrowed = method0(v, receiver, "by_ref")?;
    let peekable = method0(v, borrowed, "peekable")?;
    method0(v, peekable, "peek")
}

fn repeated_allocation(v: Tokens<'_>, i: usize, check: Check) -> Option<usize> {
    let open = i + 5;
    if !absolute_std(v, i) || !v.is(i + 3, "vec") || !v.is(i + 4, "!")
        || !v.is(open, "[")
    {
        return None;
    }
    let allocation = open + 3;
    let (ty, method) = if matches!(check, Check::RepeatVecWithCapacity) {
        (std_item(v, allocation, "vec", "Vec")?, "with_capacity")
    } else {
        (
            std_item(v, allocation, "rc", "Rc").or_else(|| std_item(v, allocation, "sync", "Arc"))?,
            "new",
        )
    };
    let separator = constructor(v, ty, method)? + 1;
    let count = v.at(separator + 1);
    if v.is(separator, ";") && count.len() <= 20 && v.uint(separator + 1)? > 1
        && v.close(open)? == separator + 2
    {
        return Some(separator + 2);
    }
    None
}

