//! A sort comparator must return an ordering even for unordered inputs.
//! This syntax pass recognizes direct comparisons of the two closure arguments,
//! including projected keys. Only explicit primitive types prove a direct comparison total.

use core::ops::Range;

use blaze_own::{Alloc, cap::Vec};

use super::{K, Kind, Module, Sink, View, scope_track};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UncheckedNanPartialCmpSort,
    template: Template::UncheckedNanPartialCmpSort,
    name: "unchecked-nan-partial-cmp-sort",
    lint: "unchecked_nan_partial_cmp_sort",
    version: 3,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "unchecked-nan-partial-cmp-sort",
        message: "unwrapping partial_cmp in a sort comparator can panic on NaN. Use `total_cmp` \
                  (e.g. `sort_by(f64::total_cmp)` or `sort_by(f32::total_cmp)`) for floats, \
                  or handle unordered values explicitly to give a total order",
    }],
};

/// The stream dispatches on the name after a dot or pipe, outside macros and attributes.
pub(crate) fn check_at(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let unchecked = with alloc = sink.alloc { comparator(v, i) };
    if unchecked.is_some() && !scope_track::is_locally_allowed(v, i, RULE.lint) {
        sink.report(v.span(i, i), 0);
    }
}

/// Strip only groups enclosing the entire expression. In particular a guard or
/// a statement before the comparison leaves a block outside the accepted grammar.
fn ungroup(v: &View<'_, '_>, mut r: Range<usize>) -> Range<usize> {
    while r.start < r.end && matches!(v.kind(r.start), Some(K::P(b'(' | b'{')))
        && v.closing(r.start) == Some(r.end - 1)
    {
        r.start += 1;
        r.end -= 1;
    }
    r
}

fn total_scalar(v: &View<'_, '_>, at: usize) -> bool {
    matches!(v.ident(at), Some("bool" | "char" | "str" | "usize" | "isize"
        | "u8" | "u16" | "u32" | "u64" | "u128" | "i8" | "i16" | "i32" | "i64" | "i128"))
}

fn total_collection(v: &View<'_, '_>, mut at: usize) -> bool {
    if v.punct(at, b'&') {
        at += 1;
        at += usize::from(v.kind(at) == Some(K::Life));
        at += usize::from(v.is_ident(at, "mut"));
    }
    if v.punct(at, b'[') {
        return total_scalar(v, at + 1) && v.punct(at + 2, b']');
    }
    v.is_ident(at, "Vec") && v.punct(at + 1, b'<') && total_scalar(v, at + 2) && v.punct(at + 3, b'>')
}

/// Walk back only for a bare receiver and a direct comparison. Completed blocks
/// cannot supply its binding. An ambiguous rebinding invalidates an outer type.
fn total_receiver(v: &View<'_, '_>, method: usize) -> bool {
    let Some(receiver) = method.checked_sub(2 + usize::from(v.after_pipe(method))) else { return false };
    let Some(name) = v.path_ident(receiver) else { return false };
    let mut first = receiver;
    if first >= 2 && v.is_ident(first - 1, "mut") && v.punct(first - 2, b'&') {
        first -= 2;
    }
    if v.after_pipe(method) {
        if v.pipe_input_start(first) != Some(first) {
            return false;
        }
        // A single bar can also be binary OR. Only accept a closure boundary
        // when its opening bar starts a closure containing this call.
        if first > 0 && v.punct(first - 1, b'|') {
            let open = (0..first - 1).rev().take(super::MAX_HEADER_STEPS)
                .find(|&j| v.punct(j, b'|'));
            let limit = method.saturating_add(super::MAX_HEADER_STEPS).min(v.len());
            if !open.and_then(|j| super::closure_end(v, j, limit)).is_some_and(|end| method <= end) {
                return false;
            }
        }
    }
    if (receiver > 0 && v.punct(receiver - 1, b'.')) || (receiver >= 2 && v.colons(receiver - 2)) {
        return false;
    }
    let mut at = receiver;
    // Repeated comparisons on untyped receivers cannot each search to
    // the beginning of a generated file. Exhaustion proves no exemption.
    let floor = receiver.saturating_sub(super::MAX_HEADER_STEPS);
    let mut function = None;
    while at > floor {
        at -= 1;
        if v.punct(at, b'}') {
            let Some(open) = v.opening(at) else { return false };
            at = open;
        } else if v.is_ident(at, "fn") {
            return false;
        } else if v.path_ident(at) == Some(name) {
            let before = at - usize::from(at > 0 && v.is_ident(at - 1, "mut"));
            let typed = v.punct(at + 1, b':') && !v.colons(at + 1);
            if before > 0 && v.is_ident(before - 1, "let") {
                return typed && total_collection(v, at + 2)
                    && super::func_scan::find_stmt_semi(v, at + 1, receiver).is_some();
            }
            if typed {
                let parts = function.get_or_insert_with(|| {
                    let keyword = (floor..before).rev().find(|&i| v.is_ident(i, "fn"))?;
                    super::find_fn_parts(v, keyword)
                });
                let Some((open, close, body, end)) = *parts else { return false };
                if open < at && at < close && body < receiver && receiver < end {
                    return total_collection(v, at + 2);
                }
            }
        }
    }
    false
}

fn parameter<'u>(v: &View<'u, '_>, mut at: usize, limit: usize) -> Option<(&'u str, usize, bool)> {
    while v.punct(at, b'&') || v.is_ident(at, "mut") || v.is_ident(at, "ref") {
        at += 1;
    }
    let name = v.path_ident(at)?;
    at += 1;
    let mut total = false;
    if v.punct(at, b':') {
        at += 1;
        while v.punct(at, b'&') {
            at += 1;
        }
        total = total_scalar(v, at);
        while at < limit && !v.punct(at, b',') && !v.punct(at, b'|') {
            if v.punct(at, b'<') {
                at = scope_track::matching_angle_close(v, at)? + 1;
            } else {
                at = v.closing(at).unwrap_or(at) + 1;
            }
        }
    }
    (at < limit).then_some((name, at, total))
}

/// Remove a terminal method call, returning receiver, method and argument tokens.
fn call<'u>(v: &View<'u, '_>, r: Range<usize>) -> Option<(Range<usize>, &'u str, Range<usize>)> {
    let r = ungroup(v, r);
    let close = r.end.checked_sub(1)?;
    if v.after_pipe(close) && close > r.start + 2 {
        return Some((r.start..close - 2, v.path_ident(close)?, r.end..r.end));
    }
    let open = v.opening(close)?;
    let name = open.checked_sub(1)?;
    let piped = v.after_pipe(name);
    let separator = name.checked_sub(1 + usize::from(piped))?;
    if !v.punct(open, b'(') || separator <= r.start || !(piped || v.punct(separator, b'.')) {
        return None;
    }
    let mut start = open + 1;
    if piped && v.is_ident(start, "_") {
        start += 1 + usize::from(v.punct(start + 1, b','));
    }
    Some((r.start..separator, v.path_ident(name)?, start..close))
}

/// Walk back through projections without recursing into nested parentheses.
fn root<'u>(v: &View<'u, '_>, mut r: Range<usize>) -> Option<(&'u str, bool)> {
    let mut direct = true;
    while r.start < r.end {
        r = ungroup(v, r);
        if v.punct(r.start, b'&') || v.punct(r.start, b'*') {
            r.start += 1;
        } else if r.end == r.start + 1 {
            return Some((v.path_ident(r.start)?, direct));
        } else if r.end > r.start + 2 && v.punct(r.end - 2, b'.')
            && matches!(v.kind(r.end - 1), Some(K::Ident | K::Raw | K::Int))
        {
            direct = false;
            r.end -= 2;
        } else if r.start < r.end && v.punct(r.end - 1, b']') {
            direct = false;
            r.end = v.opening(r.end - 1)?;
        } else {
            direct = false;
            r = call(v, r)?.0;
        }
    }
    None
}

fn comparator(v: &View<'_, '_>, method: usize) -> Option<()> using alloc: Alloc<'_> {
    let mut open = method.checked_add(1)?;
    if v.colons(open) {
        open = scope_track::matching_angle_close(v, open + 2)? + 1;
    }
    if !v.punct(open, b'(') {
        return None;
    }
    let mut end = v.closing(open)?;
    if v.punct(end - 1, b',') {
        end -= 1;
    }
    let mut start = open + 1;
    if v.after_pipe(method) && v.is_ident(start, "_") && v.punct(start + 1, b',') {
        start += 2;
    } else if v.after_pipe(method) && end >= start + 2 && v.is_ident(end - 1, "_") && v.punct(end - 2, b',') {
        end -= 2;
    }
    let closure = ungroup(v, start..end);
    let pipe = closure.start + usize::from(v.is_ident(closure.start, "move"));
    if !v.punct(pipe, b'|') {
        return None;
    }
    let (a, comma, total_a) = parameter(v, pipe + 1, closure.end)?;
    if !v.punct(comma, b',') {
        return None;
    }
    let (b, last, total_b) = parameter(v, comma + 1, closure.end)?;
    let bar = last + usize::from(v.punct(last, b','));
    if a == b || !v.punct(bar, b'|') {
        return None;
    }
    let mut body = bar + 1;
    if v.pair(body, b'-', b'>') {
        body = super::item_terminator(v, body + 2, true)?;
        if !v.punct(body, b'{') {
            return None;
        }
    }
    // Follow only ordering-producing branches, including nested tie breakers.
    let mut pending = Vec::new();
    let mut expr = body..closure.end;
    let mut direct = false;
    let mut projected = false;
    loop {
        while let Some((recv, op, args)) = call(v, expr) {
            if op == "then" || op == "then_with" {
                if let Some(tie) = tie_breaker(v, op, args) {
                    pending.push(tie);
                }
            } else if op != "reverse" {
                if let Some(is_direct) = comparison(v, recv, op, args, a, b) {
                    direct |= is_direct;
                    projected |= !is_direct;
                }
                break;
            }
            expr = recv;
        }
        let Some(next) = pending.pop() else { break };
        expr = next;
    }
    pending.free();
    (projected || (direct && !total_a && !total_b && !total_receiver(v, method))).then_some(())
}

fn tie_breaker(v: &View<'_, '_>, op: &str, mut args: Range<usize>) -> Option<Range<usize>> {
    if !args.is_empty() && v.punct(args.end - 1, b',') {
        args.end -= 1;
    }
    if op == "then_with" {
        args = ungroup(v, args);
        args.start += usize::from(v.is_ident(args.start, "move"));
        if !v.punct(args.start, b'|') || !v.punct(args.start + 1, b'|') {
            return None;
        }
        args.start += 2;
    }
    (!args.is_empty()).then_some(args)
}

fn comparison(
    v: &View<'_, '_>, cmp: Range<usize>, extraction: &str, args: Range<usize>, a: &str, b: &str,
) -> Option<bool> {
    if !((extraction == "unwrap" && args.is_empty()) || (extraction == "expect" && !args.is_empty())) {
        return None;
    }
    let (lhs, comparison, mut rhs) = call(v, cmp)?;
    if comparison != "partial_cmp" || rhs.is_empty() {
        return None;
    }
    if v.punct(rhs.end - 1, b',') {
        rhs.end -= 1;
    }
    let (left, direct_left) = root(v, lhs)?;
    let (right, direct_right) = root(v, rhs)?;
    ((left == a && right == b) || (left == b && right == a)).then_some(direct_left && direct_right)
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn distant_bindings_cannot_exempt_an_unchecked_comparator() {
        let heap = blaze_own::testing::heap().alloc();
        with alloc = heap {
            let mut src = blaze_own::cap::String::new();
            src.push_str("fn f(xs: &mut [i32]) {");
            for _ in 0..super::super::MAX_HEADER_STEPS {
                src.push(';');
            }
            src.push_str("xs |> sort_by(|a,b| a |> partial_cmp(b) |> unwrap); }");
            assert_eq!(found(RULE.rule, src.as_str(), FILE).len(), 1);
            src.free();
        }
    }

    #[test]
    fn direct_unchecked_comparators() {
        for (text, method) in [
            ("fn f() { xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }", "sort_by"),
            ("fn f() { xs.sort_unstable_by(|a,b| b.partial_cmp(a).expect(\"finite\")); }", "sort_unstable_by"),
            ("fn f() { xs.as_mut_slice().sort_by::<_>(move |a: &f32, b: &f32| {\n\
                (a /* μ */ .partial_cmp(b,)).unwrap()\n},); }", "sort_by"),
            ("fn f() { xs.sort_by(|a,b| (*a).key().partial_cmp(&b.key()).unwrap()); }", "sort_by"),
            ("fn f() { xs.sort_by((|a,b| a.0.partial_cmp(&b.0).unwrap())); }", "sort_by"),
            ("fn f() { xs.sort_by(|a,b| -> Ordering { a.partial_cmp(b).unwrap() }); }", "sort_by"),
            ("fn f() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap().reverse()); }", "sort_by"),
            ("fn f() { xs |> sort_by(|a,b| a.partial_cmp(b).unwrap()); }", "sort_by"),
            ("fn f() { xs |> sort_by(_, |a,b| a |> partial_cmp(b) |> unwrap()); }", "sort_by"),
            ("fn f() { xs |> sort_by(|a,b| a.partial_cmp(b).unwrap(), _); }", "sort_by"),
            ("fn f() { xs |> sort_by(|a,b| a |> partial_cmp(b) |> unwrap); }", "sort_by"),
            ("fn f() { xs.sort_by(|a,b| a.partial_cmp(b) |> expect(\"finite\")); }", "sort_by"),
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("unchecked-nan-partial-cmp-sort", method)], "{text}");
        }
    }

    #[test]
    fn total_element_types_only_exempt_direct_comparisons() {
        none(RULE.rule, &[
            "fn f(xs: &mut [i32]) { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f(xs: &mut [i32]) { xs |> sort_by(|a,b| a |> partial_cmp(b) |> unwrap()); }",
            "fn f(mut xs: Vec<i32>) { &mut xs |> sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f(xs: &mut [i32]) { run(|x| xs |> sort_by(|a,b| a.partial_cmp(b).unwrap())); }",
            "fn f(xs: &mut [i32]) { consume(&xs); xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f(xs: &mut Vec<u64>) { xs.sort_unstable_by(|a,b| b.partial_cmp(a).unwrap()); }",
            "fn f() { let mut xs: Vec<char> = read(); xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f() { let xs: &mut [bool] = read(); xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
        ]);
        for text in [
            "fn f(xs: &mut [f32]) { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f<T: PartialOrd>(xs: &mut [T]) { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f(xs: &mut [i32]) { let xs = floats(); xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f(xs: &mut [f32]) { let xs: Vec<i32> = { work(); xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); vec![] }; }",
            "fn f(xs: &mut [i32]) { xs.sort_by(|a,b| a.score().partial_cmp(&b.score()).unwrap()); }",
            "fn f(xs: &mut [i32]) { obj.xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f(xs: &mut [i32]) { other + xs |> sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f(xs: &mut [i32]) { other | xs |> sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "fn f() { { let xs: Vec<i32> = read(); } xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("unchecked-nan-partial-cmp-sort", "sort_by")], "{text}");
        }
    }

    #[test]
    fn checks_both_orderings_in_tie_breakers() {
        for text in [
            "fn f() { xs.sort_by(|a,b| a.id.cmp(&b.id).then_with(|| a.score.partial_cmp(&b.score).unwrap())); }",
            "fn f() { xs.sort_by(|a,b| a.id.cmp(&b.id).then(a.score.partial_cmp(&b.score).unwrap())); }",
            "fn f() { xs.sort_by(|a,b| a.cmp(b).then_with(move || { b.cmp(a).then(a.partial_cmp(b).unwrap()) },).reverse()); }",
            "fn f() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap().then_with(|| a.cmp(b))); }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("unchecked-nan-partial-cmp-sort", "sort_by")], "{text}");
        }
        none(RULE.rule, &[
            "fn f() { xs.sort_by(|a,b| a.id.cmp(&b.id).then_with(|| a.score.total_cmp(&b.score))); }",
            "fn f() { xs.sort_by(|a,b| a.cmp(b).then_with(|| a.partial_cmp(b).unwrap_or(Ordering::Equal))); }",
            "fn f() { xs.sort_by(|a,b| a.cmp(b).then_with(|| c.partial_cmp(d).unwrap())); }",
            "fn f() { xs.sort_by(|a,b| a.cmp(b).then_with(|| other(a.partial_cmp(b).unwrap()))); }",
        ]);
    }

    #[test]
    fn skips_handled_comparisons_and_unrelated_expressions() {
        none(RULE.rule, &[
            "fn f() { xs.sort_by(f64::total_cmp); }",
            "fn f() { xs |> sort_by(|a,b| a.partial_cmp(b).match { Some(o) => o, None => Equal }); }",
            "fn f() { xs |> sort_by(|a,b| a |> partial_cmp(b) |> unwrap_or(Equal)); }",
            "fn f() { xs.sort_by(|a,b| a.total_cmp(b)); }",
            "fn f() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap_or(Ordering::Equal)); }",
            "fn f() { xs.sort_by(|a,b| if ok { a.partial_cmp(b).unwrap() } else { a.cmp(b) }); }",
            "fn f() { xs.sort_by(|a,b| other(a.partial_cmp(b).unwrap())); }",
            "fn f() { xs.sort_by(|a: &i32,b: &i32| a.partial_cmp(b).unwrap()); }",
            "fn f() { xs.sort_by_key(|a| a.partial_cmp(b).unwrap()); }",
            "fn f() { xs.sort_by(|a,b| c.partial_cmp(d).unwrap()); }",
            "fn f() { xs.sort_by(|a,b| a.partial_cmp().unwrap()); }",
            "fn f() { xs.sort_by(); }",
            "fn f() { quote!(xs.sort_by(|a,b| a.partial_cmp(b).unwrap())); }",
            "fn f() { /* xs.sort_by(|a,b| a.partial_cmp(b).unwrap()) */ }",
            r#"const S: &str = "xs.sort_by(|a,b| a.partial_cmp(b).unwrap())";"#,
        ]);
    }

    #[test]
    fn respects_scope_and_test_exemptions() {
        none(RULE.rule, &[
            "#[test] fn f() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "#[allow(blaze::unchecked_nan_partial_cmp_sort)] fn f() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
            "#[expect(blaze::unchecked_nan_partial_cmp_sort, reason = \"finite\")] fn f() { xs.sort_by(|a,b| a.partial_cmp(b).unwrap()); }",
        ]);
    }
}
