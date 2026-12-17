//! Attribute and macro checks using bounded lookaround and existing delimiter links.

use crate::Span;
use crate::engine::{K, NO_MATCH_POS};
use crate::wave1::{CheckSpec, Tokens, check_spec};
use super::Anchor;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub(super) enum Check {
    DeprecatedSemver,
    InlineFnWithoutBody,
    UselessAttribute,
    DeprecatedCfgAttr,
    DeprecatedClippyCfgAttr,
    UnnecessaryClippyCfg,
    BlanketRestriction,
    DuplicatedAttributes,
    EmptyLineAfterOuterAttr,
    ReprPackedWithoutAbi,
    NonMinimalCfg,
    IgnoreWithoutReason,
    ShouldPanicWithoutExpect,
    FormatInFormatArgs,
    PrintlnEmptyString,
    WritelnEmptyString,
    PrintLiteral,
    WriteLiteral,
    PrintWithNewline,
    WriteWithNewline,
    UselessFormat,
    AssertionsOnConstants,
}

const SPECS: [CheckSpec<Check>; 22] = [
    check_spec(Check::DeprecatedSemver, "clippy::deprecated_semver", Anchor::Punct(b'#')),
    check_spec(Check::InlineFnWithoutBody, "clippy::inline_fn_without_body", Anchor::Punct(b'#')),
    check_spec(Check::UselessAttribute, "clippy::useless_attribute", Anchor::Punct(b'#')),
    check_spec(Check::DeprecatedCfgAttr, "clippy::deprecated_cfg_attr", Anchor::Punct(b'#')),
    check_spec(
        Check::DeprecatedClippyCfgAttr,
        "clippy::deprecated_clippy_cfg_attr",
        Anchor::Punct(b'#'),
    ),
    check_spec(Check::UnnecessaryClippyCfg, "clippy::unnecessary_clippy_cfg", Anchor::Punct(b'#')),
    check_spec(
        Check::BlanketRestriction,
        "clippy::blanket_clippy_restriction_lints",
        Anchor::Punct(b'#'),
    ),
    check_spec(Check::DuplicatedAttributes, "clippy::duplicated_attributes", Anchor::Punct(b'#')),
    check_spec(
        Check::EmptyLineAfterOuterAttr,
        "clippy::empty_line_after_outer_attr",
        Anchor::Punct(b'#'),
    ),
    check_spec(Check::ReprPackedWithoutAbi, "clippy::repr_packed_without_abi", Anchor::Punct(b'#')),
    check_spec(Check::NonMinimalCfg, "clippy::non_minimal_cfg", Anchor::Punct(b'#')),
    check_spec(Check::IgnoreWithoutReason, "clippy::ignore_without_reason", Anchor::Punct(b'#')),
    check_spec(
        Check::ShouldPanicWithoutExpect,
        "clippy::should_panic_without_expect",
        Anchor::Punct(b'#'),
    ),
    check_spec(Check::FormatInFormatArgs, "clippy::format_in_format_args", Anchor::Punct(b'!')),
    check_spec(Check::PrintlnEmptyString, "clippy::println_empty_string", Anchor::Punct(b'!')),
    check_spec(Check::WritelnEmptyString, "clippy::writeln_empty_string", Anchor::Punct(b'!')),
    check_spec(Check::PrintLiteral, "clippy::print_literal", Anchor::Punct(b'!')),
    check_spec(Check::WriteLiteral, "clippy::write_literal", Anchor::Punct(b'!')),
    check_spec(Check::PrintWithNewline, "clippy::print_with_newline", Anchor::Punct(b'!')),
    check_spec(Check::WriteWithNewline, "clippy::write_with_newline", Anchor::Punct(b'!')),
    check_spec(Check::UselessFormat, "clippy::useless_format", Anchor::Punct(b'!')),
    check_spec(
        Check::AssertionsOnConstants,
        "clippy::assertions_on_constants",
        Anchor::Punct(b'!'),
    ),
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
    _in_use: bool,
    _function_end: Option<usize>,
) -> Option<Span> {
    if v.is(i, "!") {
        check_macro(check, v, i)
    } else {
        check_attribute(check, v, i)
    }
}

fn check_attribute(check: Check, v: Tokens<'_>, i: usize) -> Option<Span> {
    let inner = v.is(i + 1, "!");
    let bracket = i + if inner { 2 } else { 1 };
    if !v.is(bracket, "[") || v.toks[i].in_attr() {
        return None;
    }
    let end = v.close(bracket)?;
    let name = bracket + 1;
    let arg = name + 2;
    let bare = end == name + 1;
    let list = v.is(name + 1, "(") && v.close(name + 1) == end.checked_sub(1);
    let level = matches!(v.at(name), "allow" | "expect" | "warn" | "deny" | "forbid");
    let deprecated = v.is(name, "deprecated");
    let since_field = if deprecated && list && v.is(arg, "since") {
        Some(arg)
    } else if deprecated && list && v.is(arg, "note") && v.is(arg + 3, ",")
        && v.is(arg + 4, "since")
    {
        Some(arg + 4)
    } else {
        None
    };

    let matched = match check {
        Check::DeprecatedSemver => {
            let field = since_field?;
            v.is(field + 1, "=") && proven_invalid_version(v.at(field + 2))
        }
        Check::InlineFnWithoutBody => {
            !inner && v.is(name, "inline")
                && (bare || list && end == arg + 2 && matches!(v.at(arg), "always" | "never"))
                && required_trait_method(v, i, end)
        }
        Check::UselessAttribute => {
            !inner && level && list && end == arg + 2
                && matches!(v.at(arg), "unused_variables" | "unused_mut" | "non_snake_case"
                    | "unused_parens" | "unused_braces")
                && v.is(end + 1, "extern") && v.is(end + 2, "crate")
        }
        Check::DeprecatedCfgAttr => {
            !inner && v.is(name, "cfg_attr") && list && v.is(arg, "rustfmt")
                && v.is(arg + 1, ",")
                && (end == arg + 4 && v.is(arg + 2, "rustfmt_skip")
                    || end == arg + 7 && v.is(arg + 2, "rustfmt")
                        && v.pair(arg + 3, ":", ":") && v.is(arg + 5, "skip"))
        }
        Check::DeprecatedClippyCfgAttr => {
            list && v.is(arg, "feature") && v.is(arg + 1, "=")
                && v.is(arg + 2, "\"cargo-clippy\"")
                && (v.is(name, "cfg") && end == arg + 4
                    || v.is(name, "cfg_attr") && v.is(arg + 3, ","))
        }
        Check::UnnecessaryClippyCfg => {
            v.is(name, "cfg_attr") && list && v.is(arg, "clippy") && v.is(arg + 1, ",")
                && matches!(v.at(arg + 2), "allow" | "warn" | "deny" | "forbid" | "expect")
                && v.is(arg + 3, "(") && clippy_path(v, arg + 4)
                && matches!(v.at(arg + 8), ")" | ",")
                && v.close(arg + 3) == end.checked_sub(2)
        }
        Check::BlanketRestriction => {
            level && !v.is(name, "allow") && list && clippy_path(v, arg)
                && v.is(arg + 3, "restriction") && matches!(v.at(arg + 4), ")" | ",")
        }
        Check::DuplicatedAttributes => {
            bare && matches!(v.at(name), "inline" | "cold" | "must_use" | "test" | "ignore" | "track_caller")
                && previous_attribute_open(v, i).is_some_and(|open| {
                    let same_style = v.is(open.wrapping_sub(1), if inner { "!" } else { "#" });
                    same_style && open + 3 == i && v.is(open + 1, v.at(name))
                })
        }
        Check::EmptyLineAfterOuterAttr => !inner && next_item_after_blank_line(v, end),
        Check::ReprPackedWithoutAbi => {
            !inner && v.is(name, "repr") && list && v.is(arg, "packed") && end == arg + 2
                && !v.is(i.wrapping_sub(1), "]")
                && matches!(v.at(end + 1), "struct" | "union")
        }
        Check::NonMinimalCfg => {
            v.is(name, "cfg") && list && matches!(v.at(arg), "all" | "any")
                && v.is(arg + 1, "(") && v.ident(arg + 2) && v.is(arg + 3, ")")
                && end == arg + 5
        }
        Check::IgnoreWithoutReason => bare && v.is(name, "ignore"),
        Check::ShouldPanicWithoutExpect => bare && v.is(name, "should_panic"),
        Check::FormatInFormatArgs | Check::PrintlnEmptyString | Check::WritelnEmptyString
        | Check::PrintLiteral | Check::WriteLiteral | Check::PrintWithNewline
        | Check::WriteWithNewline | Check::UselessFormat | Check::AssertionsOnConstants => false,
    };
    matched.then(|| v.span(i, end))
}

fn clippy_path(v: Tokens<'_>, start: usize) -> bool {
    v.is(start, "clippy") && v.pair(start + 1, ":", ":") && v.ident(start + 3)
}

fn previous_attribute_open(v: Tokens<'_>, start: usize) -> Option<usize> {
    let close = start.checked_sub(1)?;
    let open = *v.links.get(close)?;
    (v.is(close, "]") && open != NO_MATCH_POS && crate::index(open) < close)
        .then_some(crate::index(open))
}

fn required_trait_method(v: Tokens<'_>, attr: usize, attr_end: usize) -> bool {
    let Some(trait_start) = attr.checked_sub(3) else { return false };
    let method = attr_end + 1;
    let Some(params_end) = v.close(method + 2) else { return false };
    v.is(trait_start, "trait") && v.ident(trait_start + 1) && v.is(trait_start + 2, "{")
        && v.is(method, "fn") && v.ident(method + 1) && v.is(method + 2, "(")
        && (v.is(params_end + 1, ";")
            || v.pair(params_end + 1, "-", ">") && simple_return_without_body(v, params_end + 3))
}

fn simple_return_without_body(v: Tokens<'_>, start: usize) -> bool {
    let mut ty = start;
    if v.is(ty, "&") {
        ty += 1;
        if v.is_kind(ty, K::Life) {
            ty += 1;
        }
        if v.is(ty, "mut") {
            ty += 1;
        }
    }
    if v.ident(ty) || v.is(ty, "!") {
        return v.is(ty + 1, ";");
    }
    matches!(v.at(ty), "(" | "[")
        && v.close(ty).is_some_and(|end| v.is(end + 1, ";"))
}

fn next_item_after_blank_line(v: Tokens<'_>, end: usize) -> bool {
    if !matches!(v.at(end + 1), "fn" | "struct" | "enum" | "trait" | "mod" | "pub"
        | "union" | "const" | "static" | "type" | "use" | "impl" | "extern")
        && !(v.is(end + 1, "comptime") && v.is(end + 2, "fn"))
        && !(v.is(end + 1, "machine") && v.ident(end + 2))
    {
        return false;
    }
    let gap = v.text.get(crate::index(v.toks[end].end)..crate::index(v.toks[end + 1].start));
    matches!(gap, Some("\n\n" | "\r\n\r\n"))
}

fn proven_invalid_version(literal: &str) -> bool {
    // Rust accepts version placeholders such as TBD. An escape may also supply a
    // version digit, so diagnose only when the spelling proves the version is invalid.
    match literal.as_bytes() {
        [b'"', b'"' | b'-' | b'+' | b'.' | b' ' | b'\t' | b'\n' | b'\r', ..] => true,
        [b'"', first, ..] if first.is_ascii_alphabetic() => !matches!(*first, b'T' | b'C'),
        [b'"', b'0', b'0'..=b'9', ..] => true,
        [b'"', b'0'..=b'9', b'"'] | [b'"', b'0'..=b'9', b'.', b'0'..=b'9', b'"'] => true,
        _ => false,
    }
}

fn qualified_macro(v: Tokens<'_>, bang: usize) -> Option<usize> {
    let root = bang.checked_sub(6)?;
    let boundary = matches!(v.prev(root), "" | "{" | "[" | "(" | "," | ";" | "=" | "return")
        || root.checked_sub(2).is_some_and(|arrow| v.pair(arrow, "=", ">"));
    (boundary && v.pair(root, ":", ":") && matches!(v.at(root + 2), "core" | "std")
        && v.pair(root + 3, ":", ":") && v.ident(root + 5))
        .then_some(root)
}

fn check_macro(check: Check, v: Tokens<'_>, bang: usize) -> Option<Span> {
    let root = qualified_macro(v, bang)?;
    let name = v.prev(bang);
    let open = bang + 1;
    let arg = open + 1;
    if !matches!(v.at(open), "(" | "[" | "{") {
        return None;
    }
    let end = v.close(open)?;
    let printing = matches!(name, "print" | "println" | "eprint" | "eprintln");
    let writing = matches!(name, "write" | "writeln");
    let format = if writing && v.atom(arg) && v.is(arg + 1, ",") { arg + 2 } else { arg };
    let matched = match check {
        Check::FormatInFormatArgs => {
            (printing || writing && format != arg || matches!(name, "format" | "format_args"))
                && v.is(format, "\"{}\"") && v.is(format + 1, ",")
                && v.is(format + 7, "format") && v.is(format + 8, "!")
                && qualified_macro(v, format + 8) == Some(format + 2)
                && v.close(format + 9).is_some_and(|nested_end| nested_end + 1 == end)
        }
        Check::PrintlnEmptyString => {
            matches!(name, "println" | "eprintln") && end == arg + 1 && v.is(arg, "\"\"")
        }
        Check::WritelnEmptyString => {
            name == "writeln" && format != arg && end == format + 1 && v.is(format, "\"\"")
        }
        Check::PrintLiteral | Check::WriteLiteral => {
            let target = if matches!(check, Check::PrintLiteral) { printing } else { writing && format != arg };
            target && v.is(format, "\"{}\"") && v.is(format + 1, ",")
                && v.is_kind(format + 2, K::Lit) && end == format + 3
                && v.at(format + 2).starts_with('"')
        }
        Check::PrintWithNewline => {
            matches!(name, "print" | "eprint") && end == arg + 1 && v.is(arg, "\"\\n\"")
        }
        Check::WriteWithNewline => {
            name == "write" && format != arg && end == format + 1 && v.is(format, "\"\\n\"")
        }
        Check::UselessFormat => {
            name == "format"
                && (end == arg + 1 && v.is(arg, "\"\"")
                    || end == arg + 3 && v.is(arg, "\"{}\"") && v.is(arg + 1, ",")
                        && v.is_kind(arg + 2, K::Lit) && v.at(arg + 2).starts_with('"'))
        }
        Check::AssertionsOnConstants => {
            end == arg + 1 && (name == "assert" && matches!(v.at(arg), "true" | "false")
                || name == "debug_assert" && v.is(arg, "true"))
        }
        Check::DeprecatedSemver | Check::InlineFnWithoutBody | Check::UselessAttribute
        | Check::DeprecatedCfgAttr | Check::DeprecatedClippyCfgAttr | Check::UnnecessaryClippyCfg
        | Check::BlanketRestriction | Check::DuplicatedAttributes | Check::EmptyLineAfterOuterAttr
        | Check::ReprPackedWithoutAbi | Check::NonMinimalCfg | Check::IgnoreWithoutReason
        | Check::ShouldPanicWithoutExpect => false,
    };
    matched.then(|| v.span(root, end))
}
