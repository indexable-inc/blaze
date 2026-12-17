//! Track direct decoded counts through simple bindings. Only conversions that
//! preserve the value propagate provenance. In particular, a call containing
//! a read in its arguments is not itself evidence of an unchecked count.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};

use super::discarded_error::callee;
use super::func_scan::{find_stmt_semi, skip_let_type_to_eq};
use super::scope_track::{is_locally_allowed, matching_angle_close};
use super::{
    Kind, Module, Sink, View, closure_end, find_fn_parts, find_loop_body_open, macro_input_end,
    nested_item_end, path_end,
};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UnboundedWithCapacity,
    template: Template::UnboundedWithCapacity,
    name: "unbounded-with-capacity",
    lint: "unbounded_with_capacity",
    version: 12,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "unbounded-with-capacity",
        message: "a decoded count controls allocation before validation. Reject counts above a limit \
                  or use checked_reserve_count before reserving",
    }],
};

// Keep header.count distinct from a local named count and from wire.count.
type Place<'u> = (&'u str, &'u str);
type Counts<'u> = Map<Place<'u>, bool>;

fn place<'u>(v: &View<'u, '_>, start: usize, end: usize) -> Option<Place<'u>> {
    let name = v.path_ident(start)?;
    if start + 1 == end {
        return Some(("", name));
    }
    if start + 3 == end && v.punct(start + 1, b'.')
        && matches!(name, "wire" | "reader" | "header" | "hdr" | "untrusted")
    {
        let field = v.path_ident(start + 2)?;
        if matches!(field, "count" | "length" | "len" | "size" | "n")
            || field.ends_with("_count") || field.ends_with("_len")
        {
            return Some((name, field));
        }
    }
    None
}

fn unbounded<'u>(counts: &Counts<'u>, key: Place<'u>) -> bool {
    counts.get(&key).copied().unwrap_or(!key.0.is_empty() || matches!(key.1,
        "wire_count" | "wire_len" | "header_count" | "header_len" | "untrusted_count" | "untrusted_len"
        | "reader_count" | "reader_len" | "decoded_count" | "decoded_len"
    ))
}

// Recover the complete count operand, never just the last term of a sum.
fn piped_count(v: &View<'_, '_>, target: usize) -> Option<(usize, usize)> {
    let end = target.checked_sub(2)?;
    let mut last = end.checked_sub(1)?;
    loop {
        if v.punct(last, b'?') {
            last = last.checked_sub(1)?;
        } else if last >= 2 && v.is_ident(last - 1, "as") {
            last -= 2;
        } else {
            let name = if v.punct(last, b')') {
                super::discarded_error::callee_index(v, last)
            } else {
                v.path_ident(last).map(|_| last)
            };
            let first = name.map(|at| super::scope_track::path_start(v, at));
            if let Some(prev) = first.filter(|&at| v.after_pipe(at)) {
                last = prev.checked_sub(3)?;
            } else {
                return Some((v.pipe_input_start(last)?, end));
            }
        }
    }
}

// Strip only whole-expression wrappers, never a suffix like .min(limit).
fn peel(v: &View<'_, '_>, mut start: usize, mut end: usize) -> (usize, usize) {
    while start < end {
        if v.punct(start, b'(') && v.closing(start) == Some(end - 1) {
            start += 1;
            end -= 1;
        } else if end >= start + 6 && v.is_ident(start, "usize") && v.colons(start + 1)
            && matches!(v.ident(start + 3), Some("from" | "try_from"))
            && v.punct(start + 4, b'(') && v.closing(start + 4) == Some(end - 1)
        {
            start += 5;
            end -= 1;
        } else if v.punct(end - 1, b'?') {
            end -= 1;
        } else if end >= start + 3 && v.is_ident(end - 2, "as") && v.path_ident(end - 1).is_some() {
            end -= 2;
        } else {
            let called = v.punct(end - 1, b')');
            let open = if called {
                let Some(open) = v.opening(end - 1) else { break };
                open
            } else {
                // A bare pipe stage invokes the target without parentheses.
                end
            };
            if open >= start + 7 && v.after_pipe(open - 4) && v.is_ident(open - 4, "usize")
                && v.colons(open - 3) && matches!(v.path_ident(open - 1), Some("from" | "try_from"))
            {
                end = open - 6;
            } else if open >= start + 3 && ((called && v.punct(open - 2, b'.')) || v.after_pipe(open - 1))
                && matches!(v.path_ident(open - 1), Some("unwrap" | "expect" | "into" | "try_into" | "map_err"))
            {
                end = open - 2 - usize::from(v.after_pipe(open - 1));
            } else {
                break;
            }
        }
    }
    (start, end)
}

fn decoded<'u>(v: &View<'u, '_>, start: usize, end: usize, counts: &Counts<'u>) -> bool {
    let (start, end) = peel(v, start, end);
    if let Some(key) = place(v, start, end) {
        return unbounded(counts, key);
    }
    if start >= end {
        return false;
    }
    let (name, open) = if v.punct(end - 1, b')') {
        let Some(name) = callee(v, end - 1) else { return false };
        let Some(open) = v.opening(end - 1) else { return false };
        (name, open)
    } else {
        let Some(name) = v.path_ident(end - 1) else { return false };
        let first = super::scope_track::path_start(v, end - 1);
        if first < start + 3 || !v.after_pipe(first) {
            return false;
        }
        (name, end)
    };
    let reader_call = matches!(v.path_ident(start), Some("wire" | "reader" | "decoder" | "r"))
        && (v.punct(start + 1, b'.') || v.pair(start + 1, b'|', b'>'))
        && matches!(name, "u16" | "u32" | "u64" | "usize" | "varint");
    if !matches!(name, "read_u32" | "read_u64" | "read_usize" | "read_varint" | "read_count"
        | "read_u32_le" | "read_u32_be" | "read_u64_le" | "read_u64_be"
        | "read_u16" | "read_u16_le" | "read_u16_be" | "read_len" | "from_le_bytes" | "from_be_bytes")
        && !reader_call && !name.starts_with("decode_")
    {
        return false;
    }
    // Require a direct call, not just the last operand of an expression.
    let mut j = start;
    while j < open {
        if v.pair(j, b'|', b'>') {
            j += 2;
        } else if v.path_ident(j).is_some() || v.punct(j, b'.') || v.punct(j, b':') {
            j += 1;
        } else if v.punct(j, b'<') && j >= start + 2 && v.colons(j - 2) {
            let Some(close) = matching_angle_close(v, j) else { return false };
            j = close + 1;
        } else {
            return false;
        }
    }
    j == open
}

fn allocation(v: &View<'_, '_>, i: usize) -> Option<usize> {
    match v.path_ident(i)? {
        "reserve" | "reserve_exact" if v.tok(i)?.after_dot() || v.after_pipe(i) => Some(i),
        "with_capacity" if v.after_pipe(i) => Some(i),
        "Vec" | "String" if v.colons(i + 1) => {
            let (at, _) = path_end(v, i)?;
            v.is_ident(at, "with_capacity").then_some(at)
        }
        _ => None,
    }
}

fn pipe_target(v: &View<'_, '_>, first: usize) -> Option<usize> {
    let mut target = first;
    if first >= 2 && v.punct(first - 1, b'.') {
        target -= 2;
    }
    target = super::scope_track::path_start(v, target);
    v.after_pipe(target).then_some(target)
}

fn count_arg(v: &View<'_, '_>, first: usize, site: usize) -> Option<(usize, usize)> {
    let target = pipe_target(v, first);
    if !v.punct(site + 1, b'(') {
        return piped_count(v, target?);
    }
    let close = v.closing(site + 1)?;
    let stop = close - usize::from(v.punct(close - 1, b','));
    let start = site + 2;
    if start == stop || (start + 1 == stop && v.is_ident(start, "_")) {
        return piped_count(v, target?);
    }
    // reserve(buffer, count) permits the pipe to fill either slot.
    if target == Some(site) && !v.is_ident(site, "with_capacity") {
        if v.is_ident(start, "_") && v.punct(start + 1, b',') {
            return Some((start + 2, stop));
        }
        if stop >= start + 3 && v.punct(stop - 2, b',') && v.is_ident(stop - 1, "_") {
            return piped_count(v, site);
        }
    }
    Some((start, stop))
}

// An upper-bound comparison grants the then branch. Its inverse grants the
// continuation only if the out-of-range branch leaves the current block.
fn guard<'u>(v: &View<'u, '_>, i: usize, scope: usize, counts: &Counts<'u>) -> Option<(usize, usize, Place<'u>)> {
    let (start, end) = match v.ident(i)? {
        "if" => (i + 1, find_loop_body_open(v, i + 1)?),
        "assert" if v.punct(i + 1, b'!') => (i + 3, v.closing(i + 2)?),
        "checked_reserve_count" if v.punct(i + 1, b'(') => {
            let end = v.closing(i + 1)?;
            // An ignored Result (or a probe such as .is_ok()) establishes no bound.
            if !v.punct(end + 1, b'?') {
                return None;
            }
            let comma = (i + 2..end).find(|&j| v.punct(j, b','));
            let (first, stop) = if let Some(target) = pipe_target(v, i) {
                if let Some(split) = comma.filter(|&j| v.is_ident(j + 1, "_")) {
                    (i + 2, split)
                } else {
                    piped_count(v, target)?
                }
            } else {
                (i + 2, comma?)
            };
            let (a, b) = peel(v, first, stop);
            return Some((end + 1, scope, place(v, a, b)?));
        }
        _ => return None,
    };
    // Only the first assert! argument is the predicate.
    let mut predicate_end = end;
    if v.is_ident(i, "assert") {
        let mut j = start;
        while j < end && !v.punct(j, b',') {
            j = v.closing(j).unwrap_or(j) + 1;
        }
        predicate_end = j;
    }
    // Only a comparison in the predicate itself proves a bound. In
    // particular, a helper taking a comparison may negate or ignore it.
    let (mut start, mut end_expr) = (start, predicate_end);
    while start < end_expr && v.punct(start, b'(') && v.closing(start) == Some(end_expr - 1) {
        start += 1;
        end_expr -= 1;
    }
    let mut op = start;
    while op < end_expr && !matches!(v.kind(op), Some(K::P(b'<' | b'>'))) {
        if v.pair(op, b'|', b'>') {
            return None;
        }
        op = v.closing(op).unwrap_or(op) + 1;
    }
    if op >= end_expr {
        return None;
    }
    if v.pair(op, b'<', b'<') || v.pair(op, b'>', b'>') {
        return None;
    }
    let rhs = op + 1 + usize::from(v.punct(op + 1, b'='));
    let logical = |j| v.pair(j, b'&', b'&') || v.pair(j, b'|', b'|');
    let left_start = (start..op).rev().find(|&j| logical(j)).map_or(start, |j| j + 2);
    let right_end = (rhs..end_expr).find(|&j| logical(j)).unwrap_or(end_expr);
    let (a, b) = peel(v, left_start, op);
    let (c, d) = peel(v, rhs, right_end);
    let lhs = place(v, a, b).filter(|&k| unbounded(counts, k));
    let right = place(v, c, d).filter(|&k| unbounded(counts, k));
    if lhs.is_some() && right.is_some() {
        return None;
    }
    let (key, upper, mut bound, mut operand) = if let Some(lhs) = lhs {
        (lhs, v.punct(op, b'<'), rhs..right_end, left_start..op)
    } else {
        (right?, v.punct(op, b'>'), left_start..op, rhs..right_end)
    };
    // Comparing a truncated copy or a limit derived from the count itself
    // cannot establish an upper bound on the original count.
    if operand.any(|j| v.is_ident(j, "as") && !v.is_ident(j + 1, "usize"))
        || bound.any(|j| v.path_ident(j) == Some(key.1)
            && (key.0.is_empty() || (j >= 2 && v.punct(j - 1, b'.') && v.path_ident(j - 2) == Some(key.0))))
    {
        return None;
    }
    // An alternative can bypass an upper bound. A conjunction can bypass rejection.
    let bypass = if upper { b'|' } else { b'&' };
    let mut j = start;
    while j < end_expr {
        if v.pair(j, bypass, bypass) || v.pair(j, b'|', b'>') {
            return None;
        }
        j = v.closing(j).unwrap_or(j) + 1;
    }
    let (from, until) = if v.is_ident(i, "assert") {
        if !upper {
            return None;
        }
        (end + 1, scope)
    } else if upper {
        (end + 1, v.closing(end)?)
    } else if matches!(v.ident(end + 1), Some("return" | "break" | "continue")) {
        (v.closing(end)? + 1, scope)
    } else {
        let after = v.closing(end)? + 1;
        if !v.is_ident(after, "else") {
            return None;
        }
        (after + 2, v.closing(after + 1)?)
    };
    Some((from, until, key))
}

pub(super) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some((_, _, body, end)) = find_fn_parts(v, i) else { return };
    let mut at = body + 1;
    while at < end {
        if let Some(last) = nested_item_end(v, at).or_else(|| macro_input_end(v, at)) {
            at = last + 1;
        } else if matches!(v.path_ident(at), Some("with_capacity" | "reserve" | "reserve_exact")) {
            with alloc = sink.alloc {
                scan(v, sink, body, end);
            }
            return;
        } else {
            at += 1;
        }
    }
}

fn scan<'u>(v: &View<'u, '_>, sink: &mut Sink<'_, '_>, body: usize, end: usize) using alloc: Alloc<'_> {
    let mut counts = Counts::new();
    let mut shadows: Vec<(usize, Place<'u>, Option<bool>)> = Vec::new();
    // A binding takes effect after its initializer, a guard after the
    // comparison or the rejecting branch. Both can contain allocations.
    // Assignments update an existing binding, so have no shadow to restore.
    let mut pending: Vec<(usize, Option<usize>, Place<'u>, bool)> = Vec::new();
    let mut blocks = Vec::new();
    let mut scope = end;
    let mut i = body + 1;
    while i < end {
        while shadows.last().is_some_and(|row| row.0 <= i) {
            let Some((_, key, old)) = shadows.pop() else { break };
            if let Some(value) = old {
                counts.insert(key, value);
            } else {
                counts.remove(&key);
            }
        }
        while pending.last().is_some_and(|row| row.0 <= i) {
            let Some((_, until, key, raw)) = pending.pop() else { break };
            if let Some(limit) = until {
                if i < limit {
                    shadows.push((limit, key, counts.insert(key, raw)));
                }
            } else {
                counts.insert(key, raw);
            }
        }
        if let Some(last) = nested_item_end(v, i).or_else(|| macro_input_end(v, i))
            .or_else(|| closure_end(v, i, scope))
        {
            i = last + 1;
            continue;
        }
        if v.punct(i, b'{') {
            blocks.push(scope);
            scope = v.closing(i).unwrap_or(scope);
        } else if i == scope {
            scope = blocks.pop().unwrap_or(end);
        } else if v.is_ident(i, "let") && !matches!(v.ident(i - 1), Some("if" | "while")) {
            let id = i + 1 + usize::from(v.is_ident(i + 1, "mut"));
            if let (Some(name), Some(eq)) = (v.path_ident(id), skip_let_type_to_eq(v, id + 1)) {
                let key = ("", name);
                if let Some(semi) = find_stmt_semi(v, eq + 1, scope) {
                    let raw = decoded(v, eq + 1, semi, &counts);
                    pending.push((semi, Some(scope), key, raw));
                }
            }
        } else if v.path_ident(i).is_some() && !v.tok(i).is_some_and(|t| t.in_attr()) {
            if let Some((from, until, key)) = guard(v, i, scope, &counts) {
                pending.push((from, Some(until), key, false));
            } else if let Some(site) = allocation(v, i) {
                if count_arg(v, i, site).is_some_and(|(a, b)| decoded(v, a, b, &counts))
                    && !is_locally_allowed(v, site, RULE.lint)
                {
                    sink.report(v.span(site, site), 0);
                }
            } else if matches!(v.kind(i - 1), Some(K::P(b'{' | b';' | b'}')))
                && v.punct(i + 1, b'=') && !v.punct(i + 2, b'=') && !v.punct(i + 2, b'>')
            {
                if let (Some(name), Some(semi)) = (v.path_ident(i), find_stmt_semi(v, i + 2, scope)) {
                    let raw = decoded(v, i + 2, semi, &counts);
                    pending.push((semi, None, ("", name), raw));
                }
            }
        }
        i += 1;
    }
    blocks.free();
    pending.free();
    shadows.free();
    counts.free();
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn pipes_preserve_direct_counts_but_not_validated_or_transformed_counts() {
        for (text, site) in [
            ("comptime fn f() { wire_count |> Vec::<u8>::with_capacity(); }", "with_capacity"),
            ("fn f() { header.count |> with_capacity(_); }", "with_capacity"),
            ("fn f() { r.read_u32()? |> usize::try_from()? |> String::with_capacity(); }", "with_capacity"),
            ("fn f() { let n = r |> read_len(); n |> buf.reserve(); }", "reserve"),
            ("fn f() { r |> read_len()? |> Vec::with_capacity; }", "with_capacity"),
            ("fn f() { r |> read_len |> usize::from |> Vec::with_capacity; }", "with_capacity"),
            ("fn f() { let n = r |> read_len; v.reserve(n); }", "reserve"),
            ("fn f() { x.match { A => buf |> reserve_exact(decoded_len) } }", "reserve_exact"),
            ("fn f() { wire_count |> reserve(buf, _); }", "reserve"),
            ("fn f() { buf |> reserve(_, wire_count); }", "reserve"),
            ("fn f() { if wire_count <= MAX |> invert() { v.reserve(wire_count); } }", "reserve"),
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("unbounded-with-capacity", site)], "{text}");
        }
        none(RULE.rule, &[
            "fn f() { wire_count |> min(MAX) |> Vec::with_capacity(); }",
            "fn f() { v.reserve(reader.read_len); }",
            "fn f() { wire_count |> checked_reserve_count(MAX)?; wire_count |> Vec::with_capacity(); }",
            "fn f() { if wire_count <= MAX { wire_count |> buf.reserve(); } }",
            "fn f() { if wire_count <= (config |> limit()) { v.reserve(wire_count); } }",
            "fn f() { 64 |> String::with_capacity(); }",
        ]);
    }
}
