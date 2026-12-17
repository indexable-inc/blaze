//! Syntactic overflow witnesses. Refinement proofs belong to type checking.
use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};

use super::ambiguous_positional_args::{conditional_let, control_patterns};
use super::capability_shadowed::{each_pattern_name, top_colon};
use super::func_scan::{find_stmt_semi, skip_let_type_to_eq};
use super::{item_terminator, thread_bound_cache::field_separator};
use super::{ClosureBounds, Kind, Module, View, code_tokens, find_fn_parts, primitive_integer};
use crate::engine::{Cand, K, Plan};
use crate::{Arg, LintError, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UncheckedIntArith,
    template: Template::UncheckedIntArith,
    name: "unchecked-int-arith",
    lint: "unchecked_int_arith",
    version: 21,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "unchecked-int-arith",
        message: "Unproved integer arithmetic traps on overflow even in release and adds `/ {panic}`. Prove bounds with `IntPatTy` (`T is lo..=hi`), use `.checked_*`, `.wrapping_*` or `.saturating_*`, or declare `/ {panic}`.",
    }],
};

// For a zero-argument method, inspect the name rather than the closing parenthesis.
fn operand_name(v: &View<'_, '_>, end: usize) -> usize {
    if end >= 3 && v.punct(end, b')') && v.punct(end - 1, b'(') && v.punct(end - 3, b'.') {
        end - 2
    } else {
        end
    }
}

fn sensitive(v: &View<'_, '_>, end: usize) -> bool {
    matches!(v.path_ident(operand_name(v, end)), Some(
        "len" | "cap" | "capacity" | "size" | "offset" | "off" | "idx" | "index" | "count"
        | "bytes" | "ptr" | "addr" | "end" | "start" | "stride" | "align" | "total"
        | "width" | "height" | "alloc" | "limit" | "budget"
    ))
}

// A decimal integer token can carry a floating-point suffix.
fn float_suffix(v: &View<'_, '_>, i: usize) -> bool {
    if v.kind(i) != Some(K::Int) {
        return false;
    }
    let literal = v.str_at(i);
    !literal.starts_with("0x") && ["f16", "f32", "f64", "f128"].iter().any(|suffix| literal.ends_with(*suffix))
}

// Jump over an initializer, including nested blocks. A const parameter
// or a raw pointer type must not hide the following function.
fn constant_end(v: &View<'_, '_>, at: usize) -> Option<usize> {
    let mut name = at + 1;
    if v.is_ident(at, "const") {
        if v.punct(name, b'{') {
            return v.closing(name);
        }
        if v.is_ident(name, "unsafe") {
            name += 1;
        }
        if v.is_ident(name, "fn") {
            return find_fn_parts(v, name).map(|parts| parts.3);
        }
        if at > 0 && matches!(v.kind(at - 1), Some(K::P(b'<' | b',' | b'*'))) {
            return None;
        }
    } else if v.is_ident(name, "mut") || v.is_ident(name, "uniq") {
        name += 1;
    }
    v.path_ident(name)?;
    if !matches!(v.kind(name + 1), Some(K::P(b':' | b'='))) {
        return None;
    }
    let mut i = name + 2;
    while i < v.len() {
        if v.punct(i, b';') {
            return Some(i);
        }
        if v.is_ident(i, "fn") && v.path_ident(i + 1).is_some()
            || matches!(v.kind(i), Some(K::Hole | K::P(b'}' | b']' | b')')))
        {
            return None;
        }
        i = v.closing(i).unwrap_or(i) + 1;
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Number {
    Integer,
    IntegerSlice,
    Float,
    NonInteger,
    Unknown,
}

// References support arithmetic on the underlying primitive. Only the last
// segment names the type, including in absolute core/std primitive paths.
fn number_type(v: &View<'_, '_>, mut at: usize) -> Option<(Number, usize)> {
    let mut group = None;
    while v.punct(at, b'&') || v.punct(at, b'(') {
        if v.punct(at, b'&') {
            at += 1;
            at += usize::from(v.kind(at) == Some(K::Life));
            at += usize::from(matches!(v.ident(at), Some("mut" | "uniq")));
        } else {
            // Scan once across all nested groups. Even a trailing comma makes a tuple.
            let close = v.closing(at)?;
            if group.is_none() {
                if (at + 1..close).any(|i| v.punct(i, b',')) {
                    return None;
                }
                group = Some(close);
            }
            at += 1;
        }
    }
    let bracket = if v.punct(at, b'[') {
        let close = v.closing(at)?;
        at += 1;
        Some(close)
    } else {
        None
    };
    if v.colons(at) {
        at += 2;
    }
    while v.path_ident(at).is_some() && v.colons(at + 1) {
        at += 3;
    }
    let name = v.path_ident(at)?;
    // Float scalars and indexed float elements both suppress this rule.
    let kind = if primitive_integer(name) {
        if bracket.is_some() { Number::IntegerSlice } else { Number::Integer }
    } else if matches!(name, "f16" | "f32" | "f64" | "f128") {
        Number::Float
    } else {
        Number::NonInteger
    };
    Some((kind, group.or(bracket).unwrap_or(at)))
}

#[derive(Clone, Copy)]
struct Scope {
    end: usize,
    function: usize,
    pending_let: Option<(usize, usize)>,
}

type Locals<'a> = Map<&'a str, (usize, Number)>;
type Shadow<'a> = (usize, &'a str, Option<(usize, Number)>);

fn bind<'a>(
    v: &View<'a, '_>, at: usize, end: usize, scope: Scope, locals: &mut Locals<'a>, undo: &mut Vec<Shadow<'a>>,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let name = at + usize::from(matches!(v.ident(at), Some("mut" | "uniq")));
    let kind = if v.punct(name + 1, b':') && !v.colons(name + 1) {
        number_type(v, name + 2).map_or(Number::NonInteger, |(kind, _)| kind)
    } else if name + 1 == end {
        // An unannotated parameter or pattern hides an outer annotation.
        Number::Unknown
    } else if v.punct(name + 1, b'=') {
        // A cast or method call can change the type of the leading literal.
        let (init, last) = ungroup(v, name + 2, end.saturating_sub(1));
        if init == last && (matches!(v.kind(init), Some(K::Float | K::Lit)) || float_suffix(v, init)) {
            Number::NonInteger
        } else {
            Number::Unknown
        }
    } else {
        // A destructured value's type does not describe its components.
        let Some(eq) = field_separator(v, at, end, b'=') else { return Ok(()) };
        let mut outcome = Ok(());
        each_pattern_name(v, at, top_colon(v, at, eq).unwrap_or(eq), |index| {
            if let Some(key) = v.path_ident(index) {
                with alloc = alloc {
                    if outcome.is_ok() {
                        outcome = shadow(key, Number::Unknown, scope, locals, undo);
                    }
                }
            }
        });
        return outcome;
    };
    let Some(key) = v.path_ident(name) else { return Ok(()) };
    shadow(key, kind, scope, locals, undo)
}

fn shadow<'a>(
    key: &'a str, kind: Number, scope: Scope, locals: &mut Locals<'a>, undo: &mut Vec<Shadow<'a>>,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let previous = locals.try_insert(key, (scope.function, kind))?;
    undo.try_push((scope.end, key, previous))?;
    Ok(())
}

fn bind_parameters<'a>(
    v: &View<'a, '_>, mut at: usize, close: usize, scope: Scope, locals: &mut Locals<'a>, undo: &mut Vec<Shadow<'a>>,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    while at < close {
        let Some(next) = field_separator(v, at, close, b',') else { break };
        bind(v, at, next, scope, locals, undo)?;
        at = next + 1;
    }
    Ok(())
}

fn ungroup(v: &View<'_, '_>, mut start: usize, mut end: usize) -> (usize, usize) {
    while start < end {
        if matches!(v.kind(start), Some(K::P(b'-' | b'*' | b'&'))) {
            start += 1;
        } else if v.punct(start, b'(') && v.closing(start) == Some(end) {
            start += 1;
            end -= 1;
        } else {
            break;
        }
    }
    (start, end)
}

fn path_start(v: &View<'_, '_>, mut first: usize) -> usize {
    loop {
        if first >= 2 && v.punct(first - 1, b'.') && v.path_ident(first - 2).is_some() {
            first -= 2;
        } else if first >= 2 && v.colons(first - 2) {
            first -= 2;
            if first == 0 || v.path_ident(first - 1).is_none()
                || matches!(v.ident(first - 1), Some("return" | "break" | "yield" | "as"))
            {
                break;
            }
            first -= 1;
        } else {
            break;
        }
    }
    first
}

// Only a bare operand can name a local. Paths and fields may share its spelling.
fn operand(
    v: &View<'_, '_>, start: usize, end: usize, locals: &Locals<'_>, function: usize,
) -> (bool, Number) {
    let (mut start, mut end) = ungroup(v, start, end);
    // A cast changes the type, but sensitivity still comes from the indexed receiver.
    let mut cast = None;
    if start < end && v.path_ident(end).is_some() {
        let ty = path_start(v, end);
        if ty >= start + 2 && v.is_ident(ty - 1, "as") {
            if let Some((kind, _)) = number_type(v, ty) {
                (start, end) = ungroup(v, start, ty - 2);
                cast = Some(kind);
            }
        }
    }
    let index = v.opening(end).filter(|&open| open > start && v.punct(open, b'['));
    let (start, end) = index.map_or((start, end), |open| ungroup(v, start, open - 1));
    if let Some(kind) = cast {
        return (sensitive(v, end), kind);
    }
    let name = operand_name(v, end);
    if index.is_none() && name != end && matches!(v.path_ident(name), Some("len" | "count" | "capacity")) {
        return (true, Number::Integer);
    }
    let kind = if matches!(v.kind(end), Some(K::Float | K::Lit)) || float_suffix(v, end)
        || matches!(v.ident(end), Some("true" | "false"))
    {
        Number::NonInteger
    } else if start == end && !(end > 0 && v.punct(end - 1, b'.')) && !(end >= 2 && v.colons(end - 2)) {
        v.path_ident(end).and_then(|name| locals.get(name))
            .filter(|entry| entry.0 == function).map_or(Number::Unknown, |entry| entry.1)
    } else {
        Number::Unknown
    };
    if index.is_some() && kind == Number::IntegerSlice {
        return (sensitive(v, end), Number::Integer);
    }
    (sensitive(v, end), kind)
}

pub(super) fn check(v: &View<'_, '_>, cands: &mut Vec<Cand>) -> Result<(), LintError> using alloc: Alloc<'_> {
    let local = super::local_macro_masks(v)?;
    let mut scopes = Vec::new();
    let mut locals = Locals::new();
    let mut closures = ClosureBounds::new();
    let mut undo = Vec::new();
    let mut patterns = Vec::new();
    let result = scan(v, cands, &local, &mut scopes, &mut locals, &mut closures, &mut undo, &mut patterns);
    local.free();
    closures.free();
    patterns.free();
    undo.free();
    locals.free();
    scopes.free();
    result
}

fn scan<'a>(
    v: &View<'a, '_>, cands: &mut Vec<Cand>, local: &super::LocalMacros, scopes: &mut Vec<Scope>,
    locals: &mut Locals<'a>, closures: &mut ClosureBounds, undo: &mut Vec<Shadow<'a>>,
    patterns: &mut Vec<(usize, usize, usize, usize)>,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let non_operand_keyword = |at| matches!(v.ident(at), Some(
        "return" | "break" | "yield" | "if" | "while" | "match" | "in" | "as"
    ));
    let mut skip = 0;
    let root = Scope { end: v.len(), function: v.len(), pending_let: None };
    let mut scope = root;
    for i in code_tokens(v, local) {
        if i < skip {
            continue;
        }
        while i >= scope.end {
            let Some(parent) = scopes.pop() else { break };
            scope = parent;
        }
        while undo.last().is_some_and(|row| row.0 <= i) {
            let Some((_, name, previous)) = undo.pop() else { break };
            if let Some(value) = previous {
                let _previous = locals.try_insert(name, value)?;
            } else {
                locals.remove(name);
            }
        }
        // Activate only after the initializer, or at the arm guard. Nested
        // headers finish before the next pending part of their parent.
        while patterns.last().is_some_and(|row| row.2 <= i) {
            let Some((from, to, _, end)) = patterns.pop() else { break };
            if i < end {
                bind(v, from, to, Scope { end, ..scope }, locals, undo)?;
            }
        }
        if matches!(v.ident(i), Some("match" | "for" | "if" | "while")) {
            let first = patterns.len();
            let mut outcome = Ok(());
            control_patterns(v, i, scope.end, |from, to, start, end| {
                with alloc = alloc {
                    if outcome.is_ok() {
                        outcome = patterns.try_push((from, to, start, end));
                    }
                }
            });
            outcome?;
            if let Some(added) = patterns.get_mut(first..) {
                added.reverse();
            }
        }
        if v.is_ident(i, "fn") && v.path_ident(i + 1).is_some() {
            if let Some((open, close, body, end)) = find_fn_parts(v, i) {
                scopes.try_push(scope)?;
                scope = Scope { end, function: i, ..root };
                bind_parameters(v, open + 1, close, scope, locals, undo)?;
                skip = body + 1;
            } else if let Some(end) = item_terminator(v, i + 2, true) {
                skip = end + 1;
            }
            continue;
        }
        if matches!(v.ident(i), Some("struct" | "enum" | "trait" | "impl" | "type" | "dyn" | "where")) {
            if let Some(end) = item_terminator(v, i + 1, false) {
                skip = if matches!(v.ident(i), Some("struct" | "enum")) {
                    v.closing(end).unwrap_or(end) + 1
                } else {
                    end
                };
            }
            continue;
        }
        if let Some((body, last)) = closures.at(v, i, scope.end)? {
            // Preserve the enclosing function's captures and pending initializer.
            let params = Scope { end: last + 1, ..scope };
            bind_parameters(v, i + 1, body - 1, params, locals, undo)?;
            skip = body;
            continue;
        }
        if v.punct(i, b'{') {
            if let Some(end) = v.closing(i) {
                scopes.try_push(scope)?;
                scope = Scope { end, function: scope.function, ..root };
            }
        } else if let Some((at, _)) = scope.pending_let.filter(|&(_, semi)| i == semi) {
            scope.pending_let = None;
            bind(v, at, i, scope, locals, undo)?;
        } else if v.is_ident(i, "let") {
            // A shadowing initializer still reads the previous binding.
            if !conditional_let(v, i) {
                scope.pending_let = find_stmt_semi(v, i + 1, scope.end).map(|semi| (i + 1, semi));
            }
            let name = i + 1 + usize::from(matches!(v.ident(i + 1), Some("mut" | "uniq")));
            if let Some(eq) = skip_let_type_to_eq(v, name + 1) {
                skip = eq + 1;
            }
        }
        if matches!(v.ident(i), Some("const" | "static")) {
            if let Some(last) = constant_end(v, i) {
                skip = last + 1;
            }
            continue;
        }
        let Some(K::P(op @ (b'+' | b'-' | b'*'))) = v.kind(i) else { continue };
        let Some(left) = i.checked_sub(1) else { continue };
        let compound = v.pair(i, op, b'=');
        let right = i + 1 + usize::from(compound);
        if !matches!(v.kind(left), Some(K::Ident | K::Raw | K::Int | K::P(b')' | b']')))
            || non_operand_keyword(left)
            || v.safety_allowed(i, RULE.rule)
        {
            continue;
        }
        let mut atom = right;
        while matches!(v.kind(atom), Some(K::P(b'-' | b'*' | b'&'))) {
            atom += 1;
        }
        if v.colons(atom) {
            atom += 2;
        }
        // Allow a floating-point RHS until we have inspected any casts.
        if !matches!(v.kind(atom), Some(K::Ident | K::Raw | K::Int | K::Float | K::P(b'('))) {
            continue;
        }
        let mut first = path_start(v, left);
        if first >= 2 && v.is_ident(first - 1, "as") {
            first -= 2;
        }
        // Include the receiver so operand can resolve its element type.
        if v.punct(first, b']') {
            let Some(open) = v.opening(first) else { continue };
            if let Some(base) = open.checked_sub(1).filter(|&at| v.path_ident(at).is_some()) {
                first = base;
            }
        }
        first = operand_name(v, first);
        if let Some(open) = v.opening(first) {
            // Keep the callee in the operand so ungroup cannot expose a call argument.
            first = open.checked_sub(1).filter(|&prev| {
                v.punct(open, b'(') && !non_operand_keyword(prev)
                    && (matches!(v.kind(prev), Some(K::Ident | K::Raw | K::P(b']' | b')')))
                        || (v.punct(prev, b'>') && !(prev > 0 && v.pair(prev - 1, b'=', b'>'))
                            && super::discarded_error::segment_before(v, open).is_some()))
            }).unwrap_or(open);
        }
        first = path_start(v, first);
        // A projection after an index has its own type, independent of the slice.
        let mut last = v.closing(atom).unwrap_or(atom);
        loop {
            if v.punct(last + 1, b'.') && v.path_ident(last + 2).is_some() {
                last += 2;
            } else if v.colons(last + 1) && v.path_ident(last + 3).is_some() {
                last += 3;
            } else if matches!(v.kind(last + 1), Some(K::P(b'(' | b'['))) {
                let Some(close) = v.closing(last + 1) else { break };
                last = close;
            } else {
                break;
            }
        }
        let (lhs, left_kind) = operand(v, first, left, locals, scope.function);
        let (rhs, mut right_kind) = operand(v, right, last, locals, scope.function);
        while v.is_ident(last + 1, "as") {
            let Some((kind, end)) = number_type(v, last + 2) else { break };
            right_kind = kind;
            last = end;
        }
        if (!lhs && !rhs) || !matches!(left_kind, Number::Integer | Number::Unknown)
            || !matches!(right_kind, Number::Integer | Number::Unknown)
        {
            continue;
        }
        let range = v.span(first, last);
        // The caller chooses the overflow policy, even in an Option-returning function.
        cands.try_push(Cand { template: RULE.template, range, arg: Some(Arg::Int(0)), plan: Plan::None })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Scope, TestBits};

    #[test]
    fn overflow_guidance_matches_the_registry() {
        let [kind] = RULE.kinds else { panic!("expected one arithmetic diagnostic") };
        let Some(lint) = blaze_lint_defs::lint("blaze::unchecked_int_arith") else { panic!("missing arithmetic lint") };
        assert_eq!(kind.message, lint.desc);
        for advice in [
            "traps on overflow even in release", "adds `/ {panic}`", "IntPatTy", "T is lo..=hi",
            ".checked_*", ".wrapping_*", ".saturating_*", "declare `/ {panic}`",
        ] {
            assert!(kind.message.contains(advice), "{advice}");
        }
    }

    #[test]
    fn overflow_policy_is_always_explicit() {
        let text = "fn f(len: usize, width: usize) -> Option<usize> { let end: usize = len + 1; let size: usize = end - 1; Some(width * size) }";
        assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()).len(), 3);
        assert_fix(RULE.rule, text, text);
        for text in [
            "fn f(len: usize, n: usize) -> ::core::option::Option<usize> { Some(len - n) }",
            "fn f(len: usize) -> Option<usize> ! { io } { Some(len + 1) }",
            "fn f(len: usize, a: usize, b: usize) -> Option<usize> { let x = a | b; Some(len + 1) }",
            "fn f(len: usize, n: usize) -> Option<usize> { let (n,) = (&n,); Some(len + n) }",
            "fn f(len: usize) -> Option<usize> { let g = || ([0; 1], len + 1); Some(g().1) }",
            "fn f(len: usize) -> usize { len + 1 }",
            "fn f(len: usize) -> Result<usize, E> { Ok(len + 1) }",
            "fn f(len: usize) -> custom::Option<usize> { custom::Option(len + 1) }",
            "fn f(len: usize) -> Option<usize> { let delta = &1usize; Some(len + delta) }",
            "fn f(len: usize, delta: &usize) -> Option<usize> { Some(len + delta) }",
            "fn f(len: usize, delta: u32) -> Option<usize> { Some(len + delta) }",
            "fn f(len: usize) -> Option<usize> { Some(len + 1u32) }",
            "fn f(len: usize) -> Option<usize> { let delta = source(); Some(len + delta) }",
            "fn f(len: usize) -> Option<usize> { Some(1 + len) }",
            "fn f(mut len: usize) -> Option<usize> { len += 1; Some(len) }",
            "fn f(len: usize) -> Option<usize> { Some((len) + 1) }",
            "fn f(len: i32) -> Option<i32> { Some(len + -1) }",
            "fn f(len: usize) -> Option<usize> { let g = || len + 1; Some(g()) }",
            "fn f(len: usize, min: usize) { assert!(len + 1 > min); }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()).len(), 1, "{text}");
            assert_fix(RULE.rule, text, text);
        }
    }

    #[test]
    fn array_semicolons_do_not_activate_a_shadow_in_its_initializer() {
        let text = "fn f(len: usize) { let len: ([u8; 1], usize) = ([0; 1], len + 1); }";
        assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [("unchecked-int-arith", "len + 1")]);
    }

    #[test]
    fn references_dereferences_and_indices_follow_the_operand_type() {
        for (text, witness) in [
            ("fn f(len: (usize)) -> usize { len + 1 }", "len + 1"),
            ("fn f(len: &((usize))) -> usize { return (len) + 1; }", "(len) + 1"),
            ("fn f(x: usize, len: usize) -> bool { x > (len) + 1 }", "(len) + 1"),
            ("fn f(len: usize) -> usize { match 0 { _ => (len) + 1 } }", "(len) + 1"),
            ("fn f(len: usize) -> usize { len + &1usize }", "len + &1usize"),
            ("fn f(len: usize, n: usize) -> usize { len + &n }", "len + &n"),
            ("fn f(len: usize, n: &usize) -> usize { len + *n }", "len + *n"),
            ("fn f(len: usize, xs: &[usize]) -> usize { len + xs[0] }", "len + xs[0]"),
            ("fn f(xs: &[usize], len: usize) -> usize { xs[0] + len }", "xs[0] + len"),
            ("fn f(bytes: &[u8]) -> u8 { bytes[0] + 1 }", "bytes[0] + 1"),
            ("fn f(bytes: &[u8]) -> usize { bytes[0] as usize + 1 }", "bytes[0] as usize + 1"),
            ("fn f(len: usize, xs: &[String]) -> usize { len + xs[0].len() }", "len + xs[0].len()"),
            ("fn f(n: usize, xs: &[Row]) -> usize { n + xs[0].offset }", "n + xs[0].offset"),
            ("fn f(n: usize, xs: &[String]) -> usize { n + xs[0].chars().count() }", "n + xs[0].chars().count()"),
        ] {
            assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [("unchecked-int-arith", witness)]);
        }
        for text in [
            "fn f(len: u8) -> f64 { f64::from(len) + f64::from(len) }",
            "fn f(len: usize) { foo::<T>(len) + 1; foo::<Vec<T>>(len) + 1; }",
            "fn f(len: (usize, usize)) { len + 1 }",
            "fn f(len: ((usize,))) { len + 1 }",
            "fn f(len: usize, x: f64) { len + &x }",
            "fn f(len: usize) { len + &1.0f64 }",
            "fn f(len: usize, float_ref: &f64) { len + *float_ref }",
            "fn f(len: usize, fs: &[f32]) { len + fs[0] }",
            "fn f(xs: &[f32], len: f32) -> f32 { xs[0] + len }",
            "fn f(xs: [f64; N]) { xs[0] + len }",
            "fn f(len: usize, xs: &[usize]) { len + xs }",
            "fn f(bytes: &[u8]) -> f64 { bytes[0] as f64 + 1.0 }",
            "fn f(len: usize, xs: &[String]) { len + xs[0].len() as f64 }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
    }

    #[test]
    fn only_whole_float_initializers_and_bare_locals_suppress_arithmetic() {
        for (text, witness) in [
            ("fn f(data: &[u8]) -> u32 { data.len() as u32 + 1 }", "data.len() as u32 + 1"),
            ("fn f() { let len = 2.0 as usize; len + 1 }", "len + 1"),
            (r#"fn f() { let len = "x".len(); len + 1 }"#, "len + 1"),
            ("fn f() { let N = 1.0; len + constants::N }", "len + constants::N"),
            ("fn f() { let N = 1.0; constants::N + len }", "constants::N + len"),
            ("fn f() { let N = 1.0; len + obj.N }", "len + obj.N"),
            ("fn f() { let N = 1.0; obj.N + len }", "obj.N + len"),
        ] {
            assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [("unchecked-int-arith", witness)]);
            assert_fix(RULE.rule, text, text);
        }
    }

    #[test]
    fn respects_local_types_and_item_headers() {
        for text in [
            "fn f(width: f64, height: f64) { width * height }",
            "fn f() { let width = -((2.0)); width * height; }",
            "fn f(len: f32, x: f64) { len + 1; size * x; (x) - offset; }",
            "fn f() { let mut size: f16 = 0.0; let x: f128 = 0.0; size += 2; x + len; }",
            "fn f() { (2.0) + len; size * (2.0); len - (-3.0); width + 1f16; }",
            "fn f() { let width = (2.0); width + 1; let height = ((2.0)); height + 1; }",
            "fn f(len: String, other: Custom) { len + other; size * other; }",
            "fn f<T: size + Other>() -> impl width + Other where T: len + More {}",
            "struct S<T: size + B>(T); enum E<T> where T: size + B {}",
            "trait A: size + B {} impl<T: size + B> A for T {} type X = dyn size + Other;",
            "fn f() { let x: &dyn size + Other = y; }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
        let text = "fn f(len: f64) { len + 1; } fn g(len: usize) { { let len: f32 = 0.0; len + 1; } len + 2; }";
        assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [("unchecked-int-arith", "len + 2")]);
    }

    #[test]
    fn reference_and_qualified_annotations_follow_the_primitive() {
        let text = "fn f<'a>(len: &f64, width: &mut f32, height: &'a uniq f64, size: core::primitive::usize) {
            len + 1; width + 1; height + 1; size + 1;
            let offset: ::std::primitive::u64 = 0; offset + 2;
        }";
        assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [
            ("unchecked-int-arith", "size + 1"), ("unchecked-int-arith", "offset + 2"),
        ]);
    }

    #[test]
    fn pattern_bindings_hide_floats_only_while_visible() {
        for text in [
            "fn f(len: f64, x: Option<usize>) { if let Some(len) = x { let _ = len + 1; } }",
            "fn f(len: f64) { while let Some(len) = next(len + 2) { len + 1; } len + 3; }",
            "fn f(len: f64) { for len in values(len + 2) { len + 1; } len + 3; }",
            "fn f(len: f64) { match x { Some(len) if len + 1 > 0 => {}, None => { len + 2; } } }",
            "fn f(len: f64) { let (len,) = values(len + 2); len + 1; }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [("unchecked-int-arith", "len + 1")], "{text}");
        }
    }

    #[test]
    fn closure_annotations_shadow_only_their_body() {
        let text = "fn f(len: f64) { let g = |len: usize| len + 1; len + 2; }
            fn g(len: usize) { call(|len: f64| len + 3, len + 4); }";
        assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [
            ("unchecked-int-arith", "len + 1"), ("unchecked-int-arith", "len + 4"),
        ]);
    }

    #[test]
    fn closure_block_keeps_operator_tails_but_stops_before_a_statement() {
        for text in [
            "fn f(len: f64) { let _ = |len: usize| { 1usize } + len + 1; }",
            "fn f(len: f64) { let _ = |len: usize| { len + 1 } other_stmt(len + 2); }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [("unchecked-int-arith", "len + 1")]);
        }
    }

    #[test]
    fn absolute_paths_and_casts_keep_the_complete_operand() {
        let text = "fn f(len: usize, width: usize) {
            len + ::core::usize::MAX; ::core::usize::MAX + len;
            len + width as f64; len + (width as f64); width as f64 + len;
            len + 2.0 as usize; len + 3.0 as ::core::primitive::usize;
        }";
        assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()), [
            ("unchecked-int-arith", "len + ::core::usize::MAX"),
            ("unchecked-int-arith", "::core::usize::MAX + len"),
            ("unchecked-int-arith", "len + 2.0 as usize"),
            ("unchecked-int-arith", "len + 3.0 as ::core::primitive::usize"),
        ]);
    }

    #[test]
    fn compound_assignments_and_lengths() {
        let text = "fn f() { len += n; self.cap -= 2; size *= 3; data.len() + 1; }";
        assert_eq!(found(RULE.rule, text, FILE.in_blaze_edition()).len(), 4);
        assert!(found(RULE.rule, text, FILE).is_empty());
        assert!(found(RULE.rule, text, Scope::file(TestBits::ANY, false, false).in_blaze_edition()).is_empty());
    }

    #[test]
    fn constants_do_not_hide_following_operators() {
        let src = "const N: usize = len + 1; fn f<const N: usize>() { offset + N; }";
        assert_eq!(found(RULE.rule, src, FILE.in_blaze_edition()), [("unchecked-int-arith", "offset + N")]);
    }

    #[test]
    fn excludes_constants_opt_ins_and_suppressed_scopes() {
        for src in [
            r#"#[expect(blaze::unchecked_int_arith, reason = "proof")] fn f() / { io } { len + 1; }"#,
            "const N: usize = len + 1; static M: usize = { offset * 2 }; const fn g() { size - 1; }",
            "fn g() { 1 + 2; 1.0 + len; width * 2.0; len + 1f32; \"x\" + bytes; return *ptr; }",
            "fn g() { len.checked_add(1); off.wrapping_sub(2); cap.saturating_mul(4); }",
            "#[attr(len + 1)] fn f() { quote! { size * 2 }; }",
            "#[expect(blaze::unchecked_int_arith, reason = \"bounded\")] fn f() { len + 1; }",
        ] {
            assert!(found(RULE.rule, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
    }
}
