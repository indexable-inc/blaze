//! Arithmetic and shorthand expression spans over paired lexical tokens.
#![blaze::sans_io]

use super::super::value_block;
use super::{
    FailureClass, Hit, Token, at, cast_start, close, glob_end, hit, ident, keyword, receiver,
};

fn expression_end(word: &str) -> bool {
    (ident(word) && !keyword(word))
        || matches!(
            word,
            ")" | "]" | "}" | "self" | "Self" | "true" | "false" | "?"
        )
        || word.starts_with(|c: char| c.is_ascii_digit())
        || word.contains(['"', '\''])
}

// Conditions may contain comparisons, so skip groups without treating < as generics.
pub(super) fn branch(tokens: &[Token<'_>], mut i: usize) -> Option<usize> {
    while let Some(t) = tokens.get(i) {
        if t.text == "{" {
            return Some(i);
        }
        if t.mate < i || t.text == ";" {
            break;
        }
        i = t.mate + 1;
    }
    None
}

// Include postfix calls, projections, indexing and unary prefixes in the rhs.
pub(super) fn operand(tokens: &[Token<'_>], mut i: usize) -> Option<usize> {
    while matches!(at(tokens, i), "-" | "*" | "!" | "&" | ".") {
        i += 1;
    }
    while at(tokens, i) == "if" {
        let end = close(tokens, branch(tokens, i + 1)?)?;
        if at(tokens, end + 1) != "else" || !matches!(at(tokens, end + 2), "if" | "{") {
            return None;
        }
        i = end + 2;
    }
    if at(tokens, i) == "match" {
        i += 1;
        if at(tokens, i) == "{" {
            i = operand(tokens, i)? + 1;
        }
        let open = branch(tokens, i)?;
        i = close(tokens, open)?;
    }
    let start = tokens.get(i)?;
    if !(expression_end(start.text) || matches!(start.text, "(" | "[" | "{" | "crate" | "super")) {
        return None;
    }
    let mut last = start.mate.max(i);
    loop {
        last = match at(tokens, last + 1) {
            "(" | "[" => close(tokens, last + 1)?,
            "." if numeric(at(tokens, last + 2)) => last + 2,
            "." | "::" | "as" if ident(at(tokens, last + 2)) => last + 2,
            "?" if at(tokens, last + 2) != ":" => last + 1,
            _end => return Some(last),
        };
    }
}

// Bounds can occur inside a function too, e.g. a local type alias, a
// turbofish, or the annotation on a let binding.
fn type_bound(tokens: &[Token<'_>], mut i: usize) -> bool {
    let mut bound = false;
    while let Some(prev) = i.checked_sub(1) {
        let t = tokens[prev];
        if matches!(
            t.text,
            "impl" | "dyn" | "where" | "->" | "struct" | "enum" | "trait" | "union" | "type"
        ) {
            return true;
        }
        if t.text == ":" {
            bound = true;
        }
        if matches!(t.text, ";" | "{" | "}" | "(" | "[" | "=" | "=>" | "return" | "let")
            || (t.text == "," && !bound)
        {
            break;
        }
        i = t.mate.min(prev);
    }
    false
}

fn precedence(op: &str) -> u8 {
    match op {
        "+" | "-" => 1,
        "*" | "/" | "%" => 2,
        _other => 0,
    }
}

// Consume ties on the left only. Parentheses and postfix calls are single
// operands here, so an operator inside a group never changes an outer span.
fn span(tokens: &[Token<'_>], i: usize) -> Option<(usize, usize)> {
    let level = precedence(at(tokens, i));
    let mut first = cast_start(tokens, i)?;
    while first >= 2 && precedence(at(tokens, first - 1)) >= level {
        if !expression_end(at(tokens, first - 2)) {
            break;
        }
        first = cast_start(tokens, first - 1)?;
    }
    let mut last = operand(tokens, i + 1)?;
    while precedence(at(tokens, last + 1)) > level {
        last = operand(tokens, last + 2)?;
    }
    Some((first, last))
}

fn numeric(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_digit())
}

// Skip top-level statements, including control flow without a semicolon.
fn block_tail(tokens: &[Token<'_>], open: usize) -> usize {
    let mut start = open + 1;
    let mut i = start;
    while i < tokens[open].mate {
        let t = tokens[i];
        i = t.mate.max(i) + 1;
        if t.text == ";" || (t.text == "{" && i < tokens[open].mate
            && matches!(at(tokens, start), "while" | "for" | "loop" | "if" | "match")
            && at(tokens, i) != "else")
        {
            start = i;
        }
    }
    start
}

fn floating_arms(tokens: &[Token<'_>], open: usize, end: usize) -> bool {
    let mut i = open + 1;
    while i < end {
        if tokens[i].text != "=>" {
            i = tokens[i].mate.max(i) + 1;
            continue;
        }
        let first = i + 1;
        i = first;
        // A block arm can omit its trailing comma. Let floating inspect its tail.
        if at(tokens, first) == "{" {
            i = tokens[first].mate + 1;
        } else {
            while i < end && tokens[i].text != "," {
                i = tokens[i].mate.max(i) + 1;
            }
        }
        if first < i && floating(tokens, first, i - 1) {
            return true;
        }
    }
    false
}

fn floating(tokens: &[Token<'_>], first: usize, last: usize) -> bool {
    let mut i = first;
    while i <= last {
        let t = tokens[i];
        // Only the branches contribute values to a conditional operand.
        if t.text == "match"
            && let Some(open) = branch(&tokens[..=last], i + 1)
            && let Some(end) = close(tokens, open)
            && end <= last
        {
            if floating_arms(tokens, open, end) {
                return true;
            }
            i = end + 1;
            continue;
        }
        if t.text == "if" {
            if let Some(open) = branch(&tokens[..=last], i + 1) {
                i = open;
                continue;
            }
        }
        if t.text == "{" {
            i = block_tail(tokens, i);
            continue;
        }
        // A floating argument says nothing about the result of a call.
        if t.text == "[" || (t.text == "(" && i > first && expression_end(at(tokens, i - 1))) {
            i = t.mate.max(i) + 1;
            continue;
        }
        let grouped = t.text == "(" && t.mate > i && t.mate <= last;
        let mut next = if grouped { t.mate + 1 } else { i + 1 };
        while next <= last && at(tokens, next) == ")" {
            next += 1;
        }
        if grouped && matches!(at(tokens, next), "." | "as") {
            i = t.mate + 1;
            continue;
        }
        if numeric(t.text)
            && !t.text.starts_with("0x")
            && (t.text.contains(['.', 'e', 'E']) || t.text.ends_with("f32") || t.text.ends_with("f64"))
            && !matches!(at(tokens, next), "." | "as")
        {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) struct Interval<'a> {
    pub name: &'a str,
    ty: &'a str,
    limits: [i128; 2],
    range: [i128; 2],
}

fn integer(word: &str, ty: &str) -> Option<i128> {
    if !numeric(word) {
        return None;
    }
    let digits = word.strip_suffix(ty).unwrap_or(word);
    digits.replace('_', "").parse().ok()
}

fn endpoint(tokens: &[Token<'_>], ty: &str) -> Option<i128> {
    match tokens {
        [n] => integer(n.text, ty),
        [sign, n] if sign.text == "-" => integer(n.text, ty)?.checked_neg(),
        _invalid => None,
    }
}

pub(super) fn interval<'a>(arg: &[Token<'a>], ty: &'a str) -> Option<Interval<'a>> {
    let limits = match ty {
        "u8" => [0, i128::from(u8::MAX)],
        "u16" => [0, i128::from(u16::MAX)],
        "u32" => [0, i128::from(u32::MAX)],
        "u64" => [0, i128::from(u64::MAX)],
        "i8" => [i128::from(i8::MIN), i128::from(i8::MAX)],
        "i16" => [i128::from(i16::MIN), i128::from(i16::MAX)],
        "i32" => [i128::from(i32::MIN), i128::from(i32::MAX)],
        "i64" => [i128::from(i64::MIN), i128::from(i64::MAX)],
        _unknown => return None,
    };
    let separator = match at(arg, 1) {
        ":" | "in" | "=" => "..=",
        "," => ",", // Legacy interval(name, lo, hi).
        _invalid => return None,
    };
    let values = arg.get(2..)?;
    let split = values.iter().position(|t| t.text == separator)?;
    let lo = endpoint(&values[..split], ty)?;
    let hi = endpoint(&values[split + 1..], ty)?;
    (limits[0] <= lo && lo <= hi && hi <= limits[1]).then_some(Interval {
        name: at(arg, 0),
        ty,
        limits,
        range: [lo, hi],
    })
}

fn proven(lhs: &str, op: &str, rhs: &str, active: &[usize], bounds: &[Interval<'_>]) -> bool {
    let lookup = |name: &str| active.iter().map(|&id| &bounds[id]).find(|b| b.name == name);
    let Some(bound) = lookup(lhs).or_else(|| lookup(rhs)) else {
        return false;
    };
    let range = |word: &str| {
        if let Some(other) = lookup(word) {
            return (other.ty == bound.ty).then_some(other.range);
        }
        let n = integer(word, bound.ty)?;
        (bound.limits[0] <= n && n <= bound.limits[1]).then_some([n, n])
    };
    let (Some(a), Some(b)) = (range(lhs), range(rhs)) else {
        return false;
    };
    // All three operations attain their extrema at corners. Even the
    // widened product can overflow i128 for two u64 operands.
    a.into_iter().all(|x| b.into_iter().all(|y| {
        let result = match op {
            "+" => x.checked_add(y),
            "-" => x.checked_sub(y),
            "*" => x.checked_mul(y),
            _other => None,
        };
        result.is_some_and(|n| bound.limits[0] <= n && n <= bound.limits[1])
    }))
}

pub(super) fn expression(
    tokens: &[Token<'_>],
    i: usize,
    in_body: bool,
    active: &[usize],
    bounds: &[Interval<'_>],
) -> Option<Hit> {
    let word = at(tokens, i);
    let next = at(tokens, i + 1);
    let left = i > 0 && expression_end(at(tokens, i - 1));
    let adjacent = tokens
        .get(i + 1)
        .is_some_and(|rhs| rhs.start == tokens[i].end);
    let (first, last, class) = match word {
        "use" => (i, glob_end(tokens, i)?, FailureClass::GlobImport),
        "." if !left && adjacent && next.starts_with(|c: char| c.is_ascii_uppercase()) => {
            (i, i + 1, FailureClass::ReversedSyntaxSugar)
        }
        "f" if adjacent && next.starts_with('"') => (i, i + 1, FailureClass::ReversedSyntaxSugar),
        "?" if left && adjacent && next == ":" => (
            receiver(tokens, i)?,
            operand(tokens, i + 2)?,
            FailureClass::ReversedSyntaxSugar,
        ),
        "+" | "-" | "*"
            if in_body
                && left
                && (word == "+" || at(tokens, i - 1) != "}" || value_block(tokens, i - 1))
                && !matches!(next, "mut" | "const")
                && (word != "+" || !type_bound(tokens, i)) =>
        {
            let (first, last) = span(tokens, i)?;
            if floating(tokens, first, last) {
                return None;
            }
            if first + 1 == i && last == i + 1 && !active.is_empty()
                && proven(at(tokens, first), word, next, active, bounds)
            {
                return None;
            }
            (first, last, FailureClass::UncheckedIntArith)
        }
        _word => return None,
    };
    Some(hit(tokens, first, last, class))
}

#[cfg(test)]
mod tests {
    use super::super::tests::check;
    use super::FailureClass::UncheckedIntArith;

    #[test]
    fn interval_must_prove_the_result_fits() {
        check(
            "#[blaze::interval(x: 0..=255)] fn f(x: u8) -> u8 { x + 1 }",
            &[(UncheckedIntArith, "x + 1")],
        );
        check("#[blaze::interval(x: 0..=1)] fn f(x: u8) -> u8 { x + 1 }", &[]);
        check(
            "#[blaze::interval(x: 0..=128)] fn f(x: u8) { x - 1; 2u8 * x; x + 127u8; }",
            &[(UncheckedIntArith, "x - 1"), (UncheckedIntArith, "2u8 * x")],
        );
        check(
            "#[blaze::interval(x: -64..=1, y: -2..=1)] fn f(x: i8, flag: bool, y: i8) {
                x + y; x - y; x * y;
            }",
            &[(UncheckedIntArith, "x * y")],
        );
        check(
            "#[blaze::interval(x: 0..=18446744073709551615)] fn f(x: u64) { x * x; x * 1; }",
            &[(UncheckedIntArith, "x * x")],
        );
    }

    #[test]
    fn interval_only_covers_the_named_operand() {
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) -> u8 { 200u8 + 200u8 }",
            &[(UncheckedIntArith, "200u8 + 200u8")],
        );
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) {
                let y = 2u8; x + 1; y + 1; x + y;
             }
             fn g(x: u8) { x + 1 }",
            &[
                (UncheckedIntArith, "y + 1"),
                (UncheckedIntArith, "x + y"),
                (UncheckedIntArith, "x + 1"),
            ],
        );
    }

    #[test]
    fn local_item_bounds_are_types() {
        check("fn f() { struct S<T: A + B>(T); enum E<U, T: A + B> { V(U,T) } }", &[]);
    }

    #[test]
    fn block_operands_can_be_multiplied_and_subtracted() {
        check(
            "fn f() -> u8 { let y = { 2u8 } * 3u8; y }",
            &[(UncheckedIntArith, "{ 2u8 } * 3u8")],
        );
        check(
            "fn f() -> u8 { return { 8u8 } - 1u8; }",
            &[(UncheckedIntArith, "{ 8u8 } - 1u8")],
        );
        check("fn f(p: &i32) { while ok() {} *p; for x in xs {} -1; loop {} *p }", &[]);
    }

    #[test]
    fn conditional_operand_includes_both_branches() {
        for rhs in ["if b { 2u8 } else { 3u8 }", "if b { 2u8 } else if !b { 3u8 } else { 4u8 }"] {
            check(
                &format!("fn f(b: bool) -> u8 {{ 4u8 * {rhs} }}"),
                &[(UncheckedIntArith, &format!("4u8 * {rhs}"))],
            );
        }
        check(
            "fn f(b: bool) { let y = if b { 2u8 } else { 3u8 } * 4u8; }",
            &[(UncheckedIntArith, "if b { 2u8 } else { 3u8 } * 4u8")],
        );
        check("fn f(p: &i32) { if ok() {} *p }", &[]);
        check("fn f(p: &i32) { if ok() {} else {} *p }", &[]);
    }

    #[test]
    fn tuple_indices_complete_the_operand() {
        check("fn f(t: (u8,)) -> u8 { 1u8 + t.0 }", &[(UncheckedIntArith, "1u8 + t.0")]);
        check("fn f(t: ((u8, u8),)) -> u8 { 1u8 + t.0.1 }", &[(UncheckedIntArith, "1u8 + t.0.1")]);
    }

    #[test]
    fn postfix_try_ends_the_operand_before_subtraction() {
        check(
            "fn f(x: Option<i8>) -> Option<i8> { Some(x? - 2i8 * 3i8) }",
            &[
                (UncheckedIntArith, "x? - 2i8 * 3i8"),
                (UncheckedIntArith, "2i8 * 3i8"),
            ],
        );
    }

    #[test]
    fn unary_minus_binds_more_tightly_than_multiplication_after_a_statement() {
        check(
            "fn f() -> i8 { if ok() {} -2i8 * 3i8 }",
            &[(UncheckedIntArith, "-2i8 * 3i8")],
        );
    }

    #[test]
    fn unary_after_statement_block() {
        check("fn f(p: &i32) { if ok() {} *p } fn g() -> i32 { if ok() {} -1 }", &[]);
        check("fn f() { if ok() {} -1 + 2 }", &[(UncheckedIntArith, "-1 + 2")]);
    }

    #[test]
    fn match_operands_only_count_floats_in_arm_values() {
        check(
            "fn f(v: f32) -> u8 { 4u8 * match v > 0.0 { true => 100u8, false => 3u8 } }",
            &[(UncheckedIntArith, "4u8 * match v > 0.0 { true => 100u8, false => 3u8 }")],
        );
        check(
            "fn f(v: f32) -> u8 { 4u8 * match v { 0.0 => { let y = 1.0; 100u8 } other => 3u8 } }",
            &[(UncheckedIntArith, "4u8 * match v { 0.0 => { let y = 1.0; 100u8 } other => 3u8 }")],
        );
        check("fn f(v: f32, b: bool) -> f32 { v * match b { true => v, false => { 1.0 } } }", &[]);
    }

    #[test]
    fn left_match_operand_includes_the_scrutinee() {
        check(
            "fn f(b: bool) -> u8 { let n = match b { true => 100u8, false => 3u8 } * 4u8; n }",
            &[(UncheckedIntArith, "match b { true => 100u8, false => 3u8 } * 4u8")],
        );
    }

    #[test]
    fn floating_conditions_do_not_hide_integer_arithmetic() {
        check(
            "fn f(v: f32) -> u8 { 4u8 * if v > 0.0 { 100u8 } else { 3u8 } }",
            &[(UncheckedIntArith, "4u8 * if v > 0.0 { 100u8 } else { 3u8 }")],
        );
        check(
            "fn g(v: f32) -> u8 { 4u8 * if ok() { 1 } else if v > 0.0 { 100 } else { 3 } }",
            &[(UncheckedIntArith, "4u8 * if ok() { 1 } else if v > 0.0 { 100 } else { 3 }")],
        );
        check("fn h(b: bool, v: f32) -> f32 { v * if b { 1.0 } else { 2.0 } }", &[]);
    }

    #[test]
    fn only_block_tails_contribute_floating_literals() {
        check(
            "fn f(v: f32) -> u8 { 4u8 * { match v > 0.0 { true => (), false => () } 100u8 } }",
            &[(UncheckedIntArith, "4u8 * { match v > 0.0 { true => (), false => () } 100u8 }")],
        );
        check(
            "fn f(v: f32) -> u8 { 4u8 * { while v > 0.0 { break; } 100u8 } }",
            &[(UncheckedIntArith, "4u8 * { while v > 0.0 { break; } 100u8 }")],
        );
        check(
            "fn f(b: bool) -> u8 { 4u8 * if b { let _ = 0.0; 100u8 } else { 3u8 } }",
            &[(UncheckedIntArith, "4u8 * if b { let _ = 0.0; 100u8 } else { 3u8 }")],
        );
        check(
            "fn f(b: bool) -> f32 { 4.0 * if b { let _ = 1u8; 2.0 } else { 3.0 } }",
            &[],
        );
        check(
            "fn f() -> u8 { 4u8 * { let _ = 0.0; 100u8 } }",
            &[(UncheckedIntArith, "4u8 * { let _ = 0.0; 100u8 }")],
        );
        check("fn f(v: f32) -> f32 { v * { let _ = 1u8; 2.0 } }", &[]);
    }

    #[test]
    fn float_receiver_can_produce_an_integer() {
        check(
            "fn f() -> u32 { 4u32 * 2.0f32.to_bits() }",
            &[(UncheckedIntArith, "4u32 * 2.0f32.to_bits()")],
        );
        check(
            "fn f() -> u32 { 4u32 * (-2.0f32).to_bits() }",
            &[(UncheckedIntArith, "4u32 * (-2.0f32).to_bits()")],
        );
        check(
            "fn f(v: f32) -> u32 { 4u32 * (2.0f32 + v).to_bits() }",
            &[(UncheckedIntArith, "4u32 * (2.0f32 + v).to_bits()")],
        );
    }

    #[test]
    fn floating_literals_are_not_integer_arithmetic() {
        check(
            "fn f() { 1.0f32 + 2.0f32; 1.5 + 2.5; 1e4 * 2f64; 0xFe + 1 }",
            &[(UncheckedIntArith, "0xFe + 1")],
        );
    }

    #[test]
    fn arithmetic_spans_follow_binding_power_and_left_associativity() {
        check(
            "fn f() { 2u8 + 3u8 * 4u8; 3u8 - 2u8 - 1u8; 2 * 3 + 4 }",
            &[
                (UncheckedIntArith, "2u8 + 3u8 * 4u8"),
                (UncheckedIntArith, "3u8 * 4u8"),
                (UncheckedIntArith, "3u8 - 2u8"),
                (UncheckedIntArith, "3u8 - 2u8 - 1u8"),
                (UncheckedIntArith, "2 * 3"),
                (UncheckedIntArith, "2 * 3 + 4"),
            ],
        );
    }
}
