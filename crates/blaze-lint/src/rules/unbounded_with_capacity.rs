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
    version: 1,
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
        } else if v.punct(end - 1, b')') && matches!(callee(v, end - 1), Some("unwrap" | "expect" | "into" | "try_into" | "map_err")) {
            let Some(open) = v.opening(end - 1) else { break };
            if open < start + 3 || !v.punct(open - 2, b'.') {
                break;
            }
            end = open - 2;
        } else {
            break;
        }
    }
    (start, end)
}

fn decoded<'u>(v: &View<'u, '_>, start: usize, end: usize, counts: &Counts<'u>) -> bool {
    let (start, end) = peel(v, start, end);
    if let Some(key) = place(v, start, end) {
        return unbounded(counts, key);
    }
    if start >= end || !v.punct(end - 1, b')') {
        return false;
    }
    let Some(name) = callee(v, end - 1) else { return false };
    let reader_call = matches!(v.path_ident(start), Some("wire" | "reader" | "decoder" | "r"))
        && v.punct(start + 1, b'.')
        && matches!(name, "u16" | "u32" | "u64" | "usize" | "varint");
    if !matches!(name, "read_u32" | "read_u64" | "read_usize" | "read_varint" | "read_count"
        | "read_u32_le" | "read_u32_be" | "read_u64_le" | "read_u64_be"
        | "read_u16" | "read_u16_le" | "read_u16_be" | "read_len" | "from_le_bytes" | "from_be_bytes")
        && !reader_call && !name.starts_with("decode_")
    {
        return false;
    }
    // Require a direct call, not just the last operand of an expression.
    let Some(open) = v.opening(end - 1) else { return false };
    let mut j = start;
    while j < open {
        if v.path_ident(j).is_some() || v.punct(j, b'.') || v.punct(j, b':') {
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
        "reserve" | "reserve_exact" if v.tok(i)?.after_dot() => Some(i),
        "Vec" | "String" if v.colons(i + 1) => {
            let (at, _) = path_end(v, i)?;
            v.is_ident(at, "with_capacity").then_some(at)
        }
        _ => None,
    }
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
            let comma = (i + 2..end).find(|&j| v.punct(j, b','))?;
            let (a, b) = peel(v, i + 2, comma);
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
    if (start..end_expr).any(|j| v.pair(j, bypass, bypass)) {
        return None;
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
            } else if let Some(site) = allocation(v, i).filter(|&site| v.punct(site + 1, b'(')) {
                if let Some(close) = v.closing(site + 1) {
                    let stop = close - usize::from(v.punct(close - 1, b','));
                    if decoded(v, site + 2, stop, &counts) && !is_locally_allowed(v, site, RULE.lint) {
                        sink.report(v.span(site, site), 0);
                    }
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
