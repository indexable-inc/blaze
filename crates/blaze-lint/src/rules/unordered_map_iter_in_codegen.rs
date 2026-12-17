//! Generated output must not depend on the order of a hash table. Require
//! both an emission context and a concrete collection binding in that function.

use blaze_hash::cap::Set;
use blaze_own::{Alloc, cap::Vec};

use super::func_scan::{find_for_in_kw, find_stmt_semi, skip_let_type_to_eq};
use super::parallel_maps::for_each_fn_param_type;
use super::scope_track::{is_locally_allowed, matching_angle_close};
use super::{
    Kind, Module, Sink, View, closure_end, find_fn_parts, find_loop_body_open, macro_input_end,
    nested_item_end, path_end,
};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UnorderedMapIterInCodegen,
    template: Template::UnorderedMapIterInCodegen,
    name: "unordered-map-iter-in-codegen",
    lint: "unordered_map_iter_in_codegen",
    version: 12,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "unordered-map-iter-in-codegen",
        message: "hash iteration can change generated output between runs. Sort by a stable key \
                  before emitting or use an ordered collection",
    }],
};

fn unordered(v: &View<'_, '_>, at: usize) -> bool {
    matches!(v.path_ident(at), Some("HashMap" | "HashSet"))
}

/// Only the outer type counts. A `Vec<HashMap<..>>` has a stable traversal order.
fn typed(v: &View<'_, '_>, mut at: usize, end: usize) -> bool {
    if v.punct(at, b'&') {
        at += 1 + usize::from(v.kind(at + 1) == Some(K::Life));
        at += usize::from(matches!(v.ident(at), Some("mut" | "uniq")));
    }
    path_end(v, at).is_some_and(|(name, after)| after == end && unordered(v, name))
}

/// Require the entire initializer to be a constructor, excluding conversions
/// like `HashMap::from(xs).into_keys().collect()`.
fn constructor(v: &View<'_, '_>, mut at: usize, semi: usize) -> bool {
    // A final piped constructor determines the binding's outer type too.
    let mut piped = false;
    if let Some(name) = semi.checked_sub(1).and_then(|last| {
        if v.path_ident(last).is_some() { Some(last) } else { super::discarded_error::callee_index(v, last) }
    }) {
        let first = super::scope_track::path_start(v, name);
        if first >= at + 3 && v.after_pipe(first) && v.pipe_input_start(first - 3) == Some(at) {
            at = first;
            piped = true;
        }
    }
    if v.colons(at) {
        at += 2;
    }
    while at < semi && v.path_ident(at).is_some() && v.colons(at + 1) && !unordered(v, at) {
        at += 3;
    }
    if !unordered(v, at) || !v.colons(at + 1) {
        return false;
    }
    at += 3;
    if v.punct(at, b'<') {
        let Some(close) = matching_angle_close(v, at) else { return false };
        if !v.colons(close + 1) {
            return false;
        }
        at = close + 3;
    }
    matches!(v.path_ident(at), Some("new" | "default" | "from" | "from_iter" | "with_capacity"
        | "with_hasher" | "with_capacity_and_hasher"))
        && ((piped && at + 1 == semi)
            || (v.punct(at + 1, b'(') && v.closing(at + 1).is_some_and(|close| close + 1 == semi)))
}

/// Recognize direct traversal only. A chain that sorts or collects the entries
/// can impose its own order and must not be diagnosed at the initial iterator.
fn receiver(v: &View<'_, '_>, mut at: usize, mut body: usize) -> Option<usize> {
    while at < body {
        if v.punct(at, b'&') {
            at += 1 + usize::from(v.is_ident(at + 1, "mut"));
        } else if v.punct(at, b'(') && v.closing(at) == Some(body - 1) {
            at += 1;
            body -= 1;
        } else {
            break;
        }
    }
    let name = at;
    v.path_ident(name)?;
    at += 1;
    while at < body {
        let piped = v.pair(at, b'|', b'>');
        let target = at + 1 + usize::from(piped);
        if !(piped || v.punct(at, b'.')) {
            return None;
        }
        let method = v.path_ident(target)?;
        if at == name + 1 {
            if !matches!(method, "iter" | "iter_mut" | "into_iter" | "keys" | "values" | "values_mut"
                | "into_keys" | "into_values" | "drain")
            {
                return None;
            }
        } else if !matches!(method, "copied" | "cloned" | "enumerate" | "fuse") {
            return None;
        }
        if piped && !v.punct(target + 1, b'(') {
            at = target + 1;
            continue;
        }
        if !v.punct(target + 1, b'(') {
            return None;
        }
        at = target + 2;
        if piped && v.is_ident(at, "_") {
            at += 1 + usize::from(v.punct(at + 1, b','));
        }
        if !v.punct(at, b')') {
            return None;
        }
        at += 1;
    }
    (at == body).then_some(name)
}

pub(super) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(name) = v.path_ident(i + 1) else { return };
    if !name.split('_').any(|part| matches!(part, "emit" | "codegen")) {
        return;
    }
    let Some((open, close, body, end)) = find_fn_parts(v, i) else { return };
    let mut maps = Set::new();
    for_each_fn_param_type(v, open, close, |start, limit| {
        if let Some(id) = start.checked_sub(2).and_then(|at| v.path_ident(at)) {
            if typed(v, start, limit) {
                with alloc = sink.alloc {
                    maps.insert(id);
                }
            }
        }
    });
    with alloc = sink.alloc {
        scan(v, sink, body, end, &mut maps);
        maps.free();
    }
}

fn scan<'u>(
    v: &View<'u, '_>, sink: &mut Sink<'_, '_>, body: usize, end: usize, maps: &mut Set<&'u str>,
) using alloc: Alloc<'_> {
    // Restore only names whose membership changes. Each binding pushes at
    // most one undo record, independent of the number of loops in the block.
    let mut undo: Vec<(usize, &'u str, bool)> = Vec::new();
    let mut pending: Vec<(usize, &'u str, bool)> = Vec::new();
    let mut depth = 0usize;
    let mut at = body + 1;
    while at < end {
        if let Some(last) = macro_input_end(v, at).or_else(|| nested_item_end(v, at))
            .or_else(|| closure_end(v, at, end))
        {
            at = last + 1;
            continue;
        }
        if v.tok(at).is_some_and(|tok| tok.in_attr()) {
            at += 1;
            continue;
        }
        if v.punct(at, b'{') {
            depth += 1;
        } else if v.punct(at, b'}') {
            while undo.last().is_some_and(|row| row.0 == depth) {
                let Some((_, id, previous)) = undo.pop() else { break };
                if previous {
                    maps.insert(id);
                } else {
                    maps.remove(id);
                }
            }
            depth = depth.saturating_sub(1);
        }
        while pending.last().is_some_and(|row| row.0 == at) {
            let Some((_, id, is_map)) = pending.pop() else { break };
            let changed = if is_map { maps.insert(id) } else { maps.remove(id) };
            if changed {
                undo.push((depth, id, !is_map));
            }
        }
        let conditional = v.is_ident(at, "let") && matches!(v.ident(at - 1), Some("if" | "while"));
        if !conditional && v.is_ident(at, "let") {
            let mut id = at + 1 + usize::from(v.is_ident(at + 1, "ref"));
            id += usize::from(v.is_ident(id, "mut"));
            if let (Some(name), Some(eq)) = (v.path_ident(id), skip_let_type_to_eq(v, id + 1)) {
                if let Some(semi) = find_stmt_semi(v, eq + 1, end) {
                    let is_map = if v.punct(id + 1, b':') && !v.is_ident(id + 2, "_") {
                        typed(v, id + 2, eq)
                    } else {
                        constructor(v, eq + 1, semi)
                    };
                    pending.push((semi, name, is_map));
                }
            } else if matches!(v.kind(id), Some(K::P(b'(' | b'['))) && !maps.is_empty() {
                // A destructuring let shadows its bindings only after the initializer.
                if let Some(close) = v.closing(id) {
                    if let Some(semi) = find_stmt_semi(v, close + 1, end) {
                        for name in (id + 1..close).filter_map(|j| v.path_ident(j)) {
                            if maps.contains(name) {
                                pending.push((semi, name, false));
                            }
                        }
                    }
                }
            } else if v.punct(id + 1, b';') || (v.punct(id + 1, b':') && !v.colons(id + 1)) {
                if let (Some(name), Some(semi)) = (v.path_ident(id), find_stmt_semi(v, id + 1, end)) {
                    pending.push((semi, name, typed(v, id + 2, semi)));
                }
            }
        } else if !maps.is_empty() && (conditional || v.is_ident(at, "for") && !v.punct(at + 1, b'<')) {
            if let Some(open) = find_loop_body_open(v, at + 1) {
                let mut pattern_end = at + 1;
                if conditional {
                    pattern_end = (at + 1..open).find(|&j| v.punct(j, b'=')).unwrap_or(open);
                } else if let Some(kw) = find_for_in_kw(v, at, open) {
                    pattern_end = kw;
                    if let Some(id) = receiver(v, kw + 1, open) {
                        if v.path_ident(id).is_some_and(|name| maps.contains(name))
                            && !is_locally_allowed(v, id, RULE.lint)
                        {
                            sink.report(v.span(id, id), 0);
                        }
                    }
                }
                for name in (at + 1..pattern_end).filter_map(|j| v.path_ident(j)) {
                    if maps.contains(name) {
                        pending.push((open, name, false));
                    }
                }
            }
        }
        at += 1;
    }
    pending.free();
    undo.free();
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};

    #[test]
    fn piped_traversal_keeps_the_source_and_emission_context() {
        for text in [
            "comptime fn emit(m: HashMap<K,V>) { for (k,v) in m {} }",
            "fn emit(m: HashMap<K,V>) { for (k,v) in m |> iter() {} }",
            "fn emit(m: HashMap<K,V>) { for (k,v) in m |> iter {} }",
            "fn emit() { let m = pairs |> HashMap::from(); for (k,v) in m |> iter() {} }",
            "fn emit() { let m = pairs |> HashMap::from; for (k,v) in m |> iter {} }",
            "fn codegen(m: HashMap<K,V>) { x.match { A => { for k in m |> keys(_) |> copied() {} } } }",
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("unordered-map-iter-in-codegen", "m")], "{text}");
        }
        none(RULE.rule, &[
            "fn emit(m: HashMap<K,V>) { for k in m |> keys() |> sorted() {} }",
            "fn emit(m: OrderMap<K,V>) { for k in m |> keys() {} }",
            "fn inspect(m: HashMap<K,V>) { for k in m |> keys() {} }",
            "fn emit() { let m = pairs |> HashMap::from() |> sorted(); for k in m {} }",
            "fn emit() { let m = HashMap::from; for k in m {} }",
        ]);
    }
}
