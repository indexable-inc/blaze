//! Recognize the unchecked sum and its matching low-bit mask in the shared token walk.

use core::ops::Range;

use super::{Kind, Module, Sink, View, scope_track::is_locally_allowed};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UncheckedAlignRound,
    template: Template::UncheckedAlignRound,
    name: "unchecked-align-round",
    lint: "unchecked_align_round",
    version: 2,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "unchecked-align-round",
        message: "alignment rounding can overflow before masking. Use \
                  x.checked_add(align - 1).map(|v| v & !(align - 1)) or \
                  x.checked_next_multiple_of(align)",
    }],
};

// Delimit operands at operators of equal or lower precedence. Jump over nested
// groups with the delimiter table so each level walks only its own tokens.
fn boundary(view: &View<'_, '_>, i: usize) -> bool {
    matches!(view.kind(i), Some(K::Hole | K::P(
        b'&' | b'|' | b'^' | b'=' | b'<' | b'>' | b';' | b',' | b'(' | b')' | b'[' | b']' | b'{' | b'}'
    )))
        || matches!(view.ident(i), Some("return" | "break" | "yield" | "if" | "while" | "match"))
}

fn peel(view: &View<'_, '_>, mut expr: Range<usize>) -> Range<usize> {
    while expr.start < expr.end {
        if view.punct(expr.start, b'(') && view.closing(expr.start) == Some(expr.end - 1) {
            expr.start += 1;
            expr.end -= 1;
        } else {
            break;
        }
    }
    expr
}

fn split(view: &View<'_, '_>, expr: Range<usize>, op: u8) -> Option<(Range<usize>, Range<usize>)> {
    let mut end = expr.end;
    while end > expr.start {
        let i = end - 1;
        if let Some(open) = view.opening(i) {
            end = open;
        } else if view.punct(i, op) && i > expr.start && i + 1 < expr.end {
            return Some((peel(view, expr.start..i), peel(view, i + 1..expr.end)));
        } else if boundary(view, i) || matches!(view.kind(i), Some(K::P(b'+' | b'-'))) {
            break;
        } else {
            end = i;
        }
    }
    None
}

fn primitive_integer(name: &str) -> bool {
    matches!(name, "usize" | "isize" | "u8" | "i8" | "u16" | "i16" | "u32" | "i32" |
        "u64" | "i64" | "u128" | "i128")
}

fn parse_uint_lit_u128(raw: &str) -> Option<u128> {
    let digits = match raw.find(['u', 'i']) {
        Some(i) if primitive_integer(raw.get(i..)?) => raw.get(..i)?,
        Some(_) => return None,
        None => raw,
    };
    let (radix, digits) = if let Some(hex) = digits.strip_prefix("0x") {
        (16u32, hex)
    } else if let Some(octal) = digits.strip_prefix("0o") {
        (8u32, octal)
    } else if let Some(binary) = digits.strip_prefix("0b") {
        (2u32, binary)
    } else {
        (10u32, digits)
    };
    let mut value: Option<u128> = None;
    for ch in digits.chars().filter(|&c| c != '_') {
        let scaled = value.unwrap_or(0u128).checked_mul(u128::from(radix))?;
        value = Some(scaled.checked_add(u128::from(ch.to_digit(radix)?))?);
    }
    value
}

fn literal(view: &View<'_, '_>, expr: &Range<usize>) -> Option<u128> {
    if expr.len() == 1 && view.kind(expr.start) == Some(K::Int) {
        return parse_uint_lit_u128(view.str_at(expr.start));
    }
    None
}

fn same(view: &View<'_, '_>, a: Range<usize>, b: Range<usize>) -> bool {
    // Never compare through another candidate '&', even inside a nested group.
    !a.is_empty() && a.len() == b.len() && a.zip(b).all(|(i, j)| {
        !view.punct(i, b'&') && view.kind(i) != Some(K::Hole) && view.str_at(i) == view.str_at(j)
    })
}

// A cast on a path can accompany a change of index type. Keep casts on
// literals intact: even a subsequent widening cannot undo truncation.
fn path_operand(view: &View<'_, '_>, expr: Range<usize>) -> Range<usize> {
    if expr.len() >= 3 && view.is_ident(expr.end - 2, "as") && view.ident(expr.end - 1).is_some() {
        let path = peel(view, expr.start..expr.end - 2);
        if path.clone().all(|i| matches!(view.kind(i), Some(K::Ident | K::Raw | K::P(b'.' | b':')))) {
            return path;
        }
    }
    expr
}

fn before_minus_one(view: &View<'_, '_>, expr: Range<usize>) -> Option<Range<usize>> {
    let (value, one) = split(view, expr, b'-')?;
    (literal(view, &one) == Some(1)).then_some(value)
}

fn matching_base(view: &View<'_, '_>, sum: Range<usize>, mask: Range<usize>) -> Option<Range<usize>> {
    // Normalize (x + a) - 1 and x + (a - 1) independently of the mask.
    let partial = before_minus_one(view, sum.clone());
    let subtracted = partial.is_some();
    let (base, delta) = split(view, partial.unwrap_or(sum), b'+')?;
    // Either operand can supply the alignment, including in `a + x - 1`.
    if matches_delta(view, delta.clone(), mask.clone(), subtracted) {
        return Some(base);
    }
    matches_delta(view, base, mask, subtracted).then_some(delta)
}

fn matches_delta(view: &View<'_, '_>, delta: Range<usize>, mask: Range<usize>, subtracted: bool) -> bool {
    let added = if subtracted { Some(delta.clone()) } else { before_minus_one(view, delta.clone()) };
    let align = before_minus_one(view, mask.clone());
    let bits = |value: &Range<usize>, minus_one: Option<Range<usize>>| match minus_one {
        Some(n) => literal(view, &n)?.checked_sub(1),
        None => literal(view, value),
    };
    if let Some(n) = bits(&mask, align.clone()) {
        // `x + (1 - 1)` is a no-op, but `x + 1 - 1` can overflow.
        return (n != 0 || subtracted) && n & n.wrapping_add(1) == 0 && bits(&delta, added) == Some(n);
    }
    if let (Some(a), Some(b)) = (&added, &align) {
        return same(view, path_operand(view, a.clone()), path_operand(view, b.clone()));
    }
    if added.is_some() {
        return false;
    }
    let mask = path_operand(view, mask);
    let Some(name) = mask.end.checked_sub(1).and_then(|i| view.path_ident(i)) else { return false };
    let named = matches!(name, "mask" | "MASK") || name.ends_with("_mask") || name.ends_with("_MASK");
    named && same(view, path_operand(view, delta), mask)
}

fn constant(view: &View<'_, '_>, expr: Range<usize>) -> bool {
    if expr.is_empty() {
        return false;
    }
    // A literal, a const block, or a conventional named constant. No lookup
    // across item boundaries (whole-file and split linting must agree).
    if view.is_ident(expr.start, "const") && view.punct(expr.start + 1, b'{') {
        return view.closing(expr.start + 1) == Some(expr.end - 1);
    }
    // Stop at the first nonconstant token, including another candidate '&'.
    let start = expr.start;
    let primitive = |j| view.ident(j).is_some_and(primitive_integer);
    expr.rev().all(|i| {
        matches!(view.kind(i), Some(K::Int | K::P(b'+' | b'-' | b'*' | b'/' | b'%' | b'<' | b'>' | b')')))
            || (view.punct(i, b'(') && (i == 0 || view.path_ident(i - 1).is_none()))
            || (primitive(i) && (view.colons(i + 1) || (i > start && view.is_ident(i - 1, "as"))))
            || (view.is_ident(i, "as") && primitive(i + 1))
            || (view.colons(i) && i > start && primitive(i - 1))
            || (i >= start + 2 && view.colons(i - 1) && primitive(i - 2))
            || view.ident(i).is_some_and(|s| s.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_'))
    })
}

fn complement(view: &View<'_, '_>, expr: Range<usize>) -> Option<Range<usize>> {
    if expr.len() < 2 || !view.punct(expr.start, b'!') {
        return None;
    }
    // `!a - 1` subtracts from the complement. Only `!(a - 1)` inverts a mask.
    let operand = expr.start + 1;
    if view.punct(operand, b'(') {
        if view.closing(operand) != Some(expr.end - 1) {
            return None;
        }
    } else if !(operand..expr.end).all(|j| {
        matches!(view.kind(j), Some(K::Ident | K::Raw | K::Int | K::P(b'.' | b':')))
    }) {
        return None;
    }
    Some(peel(view, operand..expr.end))
}

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    if view.tok(i).is_some_and(|t| t.in_attr()) || i == 0 || view.punct(i - 1, b'&') {
        return;
    }
    let mut end = i + 1;
    while end < view.len() {
        if let Some(close) = view.closing(end) {
            end = close + 1;
        } else if boundary(view, end) {
            break;
        } else {
            end += 1;
        }
    }
    // Shifts bind more tightly than '&', so the complement is not the mask.
    if view.pair(end, b'<', b'<') || view.pair(end, b'>', b'>') {
        return;
    }
    let mut start = i;
    while start > 0 {
        if let Some(open) = view.opening(start - 1) {
            start = open;
        } else if boundary(view, start - 1) {
            break;
        } else {
            start -= 1;
        }
    }
    // In bits & (x + 7) & !7 the left operand is already a bitwise AND.
    if start > 0 && view.punct(start - 1, b'&') && !(start >= 2 && view.pair(start - 2, b'&', b'&')) {
        return;
    }
    if start >= 2 && (view.pair(start - 2, b'<', b'<') || view.pair(start - 2, b'>', b'>')) {
        return;
    }
    let lhs = peel(view, start..i);
    let rhs = peel(view, i + 1..end);
    let (mut sum, mask) = if let Some(mask) = complement(view, rhs.clone()) {
        (lhs, mask)
    } else if let Some(mask) = complement(view, lhs) {
        (rhs, mask)
    } else {
        return;
    };
    // A cast of the entire sum happens after the potentially overflowing add.
    if sum.len() >= 4 && view.is_ident(sum.end - 2, "as") && view.closing(sum.start) == Some(sum.end - 3) {
        sum = peel(view, sum.start..sum.end - 2);
    }
    let Some(base) = matching_base(view, sum, mask.clone()) else { return };
    if !(constant(view, base) && constant(view, mask)) && !is_locally_allowed(view, i, RULE.lint) {
        sink.report(view.span(start, end - 1), 0);
    }
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn matches_both_associations_and_casts() {
        for expr in [
            "(x + (a - 1)) & !(a - 1)",
            "((a - 1) + x) & !(a - 1)",
            "(7 + x) & !7",
            "(mask + *ptr) & !mask",
            "(x + a - 1) & !(a - 1)",
            "(a + x - 1) & !(a - 1)",
            "(x + 1 - 1) & !(1 - 1)",
            "((x + a) - 1) & !(a - 1)",
            "(x + ((self.align as usize) - 1)) & !(self.align - 1)",
            "((x as usize) + mask) & !mask",
            "(x + (align_mask as usize)) & (!(align_mask as usize))",
            "(size() + 7) & !7",
            "(200u8 + (a - 1)) & !(a - 1)",
            "(x + 8 - 1) & !7",
            "(x + 7) & !(8 - 1)",
            "!7 & (x + 7)",
            "!(a - 1) & (x + a - 1)",
            "(x + 0x1_ffff_ffff_ffff_ffffu128) & !36893488147419103231u128",
            "(n + 15usize) as usize & !0xf",
            "δ + 4095 /* mask */\n & !0x0fff",
        ] {
            assert_eq!(found(RULE.rule, expr, FILE), [("unchecked-align-round", expr)], "{expr}");
        }
    }

    #[test]
    fn accepts_checked_arithmetic_constants_and_unrelated_bits() {
        none(RULE.rule, &[
            "x.checked_add(a - 1).map(|v| v & !(a - 1))",
            "x.saturating_add(7) & !7",
            "x.next_multiple_of(8) & !7",
            "(16 + 7) & !7",
            "(usize::MAX - 7 + 7) & !7",
            "stringify!((x + 7) & !7)",
            "quote!((x + 7) & !7)",
            "x << (n + 7) & !7",
            "x >> (n + 7) & !7",
            "!7 & (x + 7) >> shift",
            "bits & !7 & (x + 7)",
            "(x + (511u16 as u8 as u16)) & !511u16",
            "(x + 9 - 1) & !7",
            "(x + 7) & !(9 - 1)",
            "(x + 0x1_ffff_ffff_ffff_ffffu128) & !0xffff_ffff_ffff_ffffu128",
            "const X: usize = ((16usize as usize) + 7) & !7;",
            "static X: usize = (16 + 8 - 1) & !(8 - 1);",
            "(BASE + 7) & !7",
            "((1 << 4) + 7) & !7",
            "((2 * (4 + 4)) + 7) & !7",
            "bits & (x + 7) & !7",
            "(x + 7) & !7 << shift",
            "(x + a - 1) & !a - 1",
            "(x + 6) & !6",
            "(x + (1 - 1)) & !(1 - 1)",
            "(x + (7 - 1)) & !(7 - 1)",
            "(x + 7) & !15",
            "(x + (a - 1)) & !(b - 1)",
            "(x + amount) & !amount",
            "f(x + 7) & !7",
            "x & !(a - 1)",
            "let s = \"(x + 7) & !7\"; // (x + 7) & !7",
        ]);
    }
}
