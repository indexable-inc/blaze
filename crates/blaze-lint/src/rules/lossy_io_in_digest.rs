//! Directory reads that silently omit entries can give distinct trees the same digest.
//! Imports come from the enclosing scope. Other evidence belongs to just one function.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};
use super::func_scan::{find_stmt_semi, skip_let_type_to_eq};
use super::scope_track::is_locally_allowed;
use super::{Kind, Module, Sink, View, find_fn_parts, find_loop_body_open, nested_item_end, path_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LossyIoInDigest,
    template: Template::LossyIoInDigest,
    name: "lossy-io-in-digest",
    lint: "lossy_io_in_digest",
    version: 14,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "read-dir-flatten",
            message: "this iterator discards directory entry errors while computing a digest: propagate each entry error",
        },
        Kind {
            name: "read-dir-discard",
            message: "discarding a `read_dir` error can omit a directory from the digest: propagate the error",
        },
        Kind {
            name: "file-type-wildcard",
            message: "a catch-all file type can hide a change from the digest: handle each file type and error explicitly",
        },
    ],
};

pub(crate) fn digest_name(name: &str) -> bool {
    matches!(name, "Hasher" | "digest" | "blake3" | "blaze_blake3" | "ContentId" | "KeyWriter")
}

fn mentions_digest(v: &View<'_, '_>, mut at: usize, body: usize, end: usize) -> bool {
    while at < end {
        // A conditional local import alone cannot establish a digest context
        // for the rest of the function. Actual uses still count below.
        if at > body && (v.is_ident(at, "use") || (v.is_ident(at, "extern") && v.is_ident(at + 1, "crate"))) {
            let mut before = at;
            while before > body + 1 && v.punct(before - 1, b']') {
                let Some(open) = v.opening(before - 1) else { break };
                if open <= body || !v.punct(open - 1, b'#') {
                    break;
                }
                if v.is_ident(open + 1, "cfg") {
                    if let Some(semi) = find_stmt_semi(v, at, end) {
                        at = semi;
                    }
                    break;
                }
                before = open - 1;
            }
        }
        if let Some(close) = super::macro_input_end(v, at)
            .or_else(|| if at > body { nested_item_end(v, at) } else { None })
        {
            at = close + 1;
            continue;
        }
        if v.path_ident(at).is_some_and(|name| digest_name(name) || name.ends_with("_digest"))
            && v.tok(at).is_some_and(|tok| !tok.in_attr())
        {
            return true;
        }
        at += 1;
    }
    false
}

pub(crate) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some((_, _, body, end)) = find_fn_parts(v, i) else { return };
    if !v.scope.has_digest_context && !mentions_digest(v, i + 1, body, end) {
        return;
    }
    with alloc = sink.alloc {
        scan(v, sink, body, end);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Directory,
    FileType,
    Other,
}

type Locals<'u> = Map<&'u str, Source>;

enum Update {
    Bind(Source),
    Assign(Source),
}

fn scan<'u>(v: &View<'u, '_>, sink: &mut Sink<'_, '_>, body: usize, end: usize) using alloc: Alloc<'_> {
    let mut locals = Locals::new();
    let mut pending: Vec<(usize, &'u str, Update)> = Vec::new();
    let mut undo: Vec<(usize, &'u str, Option<Source>)> = Vec::new();
    let mut blocks = Vec::new();
    let mut at = body + 1;
    'scan: while at < end {
        if let Some(close) = super::macro_input_end(v, at).or_else(|| nested_item_end(v, at)) {
            at = close + 1;
            continue;
        }
        if v.tok(at).is_some_and(|tok| !tok.in_attr()) {
            // A binding becomes visible only after its initializer. Roll back shadows
            // on block exit, so every lookup costs one probe instead of a prefix walk.
            if v.punct(at, b'{') {
                let Some(()) = sink.record(blocks.try_push(at)) else { break };
            }
            if pending.last().is_some_and(|&(start, _, _)| start == at) {
                if let Some((_, name, update)) = pending.pop() {
                    match update {
                        Update::Bind(source) => {
                            let Some(previous) = sink.record(locals.try_insert(name, source)) else { break };
                            let block = blocks.last().copied().unwrap_or(body);
                            let Some(()) = sink.record(undo.try_push((block, name, previous))) else { break };
                        }
                        Update::Assign(source) => {
                            // Assignment changes the visible binding, even if it
                            // belongs to an outer scope. Only declarations shadow.
                            if let Some(current) = locals.get_mut(name) {
                                *current = source;
                            }
                        }
                    }
                }
            }
            if v.punct(at, b'}') {
                if let Some(block) = blocks.pop() {
                    while undo.last().is_some_and(|&(scope, _, _)| scope == block) {
                        let Some((_, name, previous)) = undo.pop() else { break };
                        if let Some(source) = previous {
                            let Some(_shadow) = sink.record(locals.try_insert(name, source)) else { break 'scan };
                        } else {
                            locals.remove(name);
                        }
                    }
                }
            }
            if v.is_ident(at, "let") && !matches!(v.ident(at - 1), Some("while" | "if")) {
                let id = at + 1 + usize::from(v.is_ident(at + 1, "mut"));
                if let Some(name) = v.path_ident(id) {
                    if let Some(eq) = skip_let_type_to_eq(v, id + 1) {
                        if let Some(semi) = find_stmt_semi(v, eq + 1, end) {
                            let source = receiver(v, &locals, eq + 1, semi, true);
                            let Some(()) = sink.record(pending.try_push((semi, name, Update::Bind(source)))) else { break };
                        }
                    }
                }
            } else if v.is_ident(at, "for") && v.is_ident(at + 2, "in") {
                if let (Some(name), Some(open)) = (v.path_ident(at + 1), find_loop_body_open(v, at + 3)) {
                    let Some(()) = sink.record(pending.try_push((open, name, Update::Bind(Source::Other)))) else { break };
                }
            } else if v.punct(at + 1, b'=') && !v.pair(at + 1, b'=', b'=') && !v.pair(at + 1, b'=', b'>')
                && matches!(v.str_at(at - 1), "{" | "}" | ";")
            {
                // Only the leading name of a statement can start a scan.
                // In particular, chains of assignments share one semicolon.
                if let Some(name) = v.path_ident(at) {
                    if locals.contains_key(name) {
                        let close = blocks.last().and_then(|&open| v.closing(open)).unwrap_or(end);
                        let stop = find_stmt_semi(v, at + 2, close).unwrap_or(close);
                        let source = receiver(v, &locals, at + 2, stop, true);
                        let Some(()) = sink.record(pending.try_push((stop, name, Update::Assign(source)))) else { break };
                    }
                }
            }
            if v.path_ident(at) == Some("read_dir") && v.punct(at + 1, b'(') {
                if let Some(close) = v.closing(at + 1) {
                    check_read(v, sink, at, close);
                }
            } else if piped_read(v, at) {
                check_read(v, sink, at, at);
            } else if v.punct(at, b'.') || v.pair(at, b'|', b'>') {
                let piped = v.punct(at, b'|');
                let mut method = at + 1 + usize::from(piped);
                if piped && v.is_ident(method, "Iterator") && v.colons(method + 1) {
                    method += 3;
                }
                if lossy_adapter(v, method, piped)
                    && (!piped || v.direct_pipe_input(at - 1)
                        || piped_read(v, at - 1 - usize::from(v.punct(at - 1, b'?'))))
                    && receiver(v, &locals, body + 1, at, false) == Source::Directory
                {
                    report(v, sink, method, method, 0);
                }
            } else if v.is_ident(at, "match") {
                // Postfix arms start immediately. A prefix scan would skip
                // their braces as a block-valued scrutinee.
                let arms = if let Some(last) = v.match_receiver_end(at) {
                    let group = v.opening(last).filter(|&open| v.punct(open, b'(') && v.grouping_paren(open));
                    let file_type = match group {
                        Some(open) => matches_file_type(v, &locals, open, last + 1),
                        None => receiver(v, &locals, body + 1, last + 1, false) == Source::FileType,
                    };
                    (file_type && (v.punct(at - 1, b'.') || v.direct_pipe_input(last))).then_some(at + 1)
                } else {
                    find_loop_body_open(v, at + 1)
                        .filter(|&open| open < end && matches_file_type(v, &locals, at + 1, open))
                };
                if let Some(wildcard) = arms.and_then(|open| wildcard_arm(v, open)) {
                    report(v, sink, wildcard, wildcard, 2);
                }
            }
        }
        at += 1;
    }
    blocks.free();
    undo.free();
    pending.free();
    locals.free();
}

fn report(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, from: usize, to: usize, kind: u8) {
    if !is_locally_allowed(v, from, RULE.lint) {
        sink.report(v.span(from, to), kind);
    }
}

fn empty_method(v: &View<'_, '_>, dot: usize, name: &str) -> bool {
    v.punct(dot, b'.') && v.path_ident(dot + 1) == Some(name) && v.punct(dot + 2, b'(') && v.punct(dot + 3, b')')
}

/// Converting to Option loses the original error, but a missing directory
/// cannot silently disappear if the chain immediately propagates failure.
fn surfaces_failure(v: &View<'_, '_>, next: usize) -> bool {
    if v.punct(next, b'?') {
        return true;
    }
    if !v.punct(next, b'.') || !v.punct(next + 2, b'(') {
        return false;
    }
    matches!(v.ident(next + 1), Some("expect" | "unwrap"))
        || (matches!(v.ident(next + 1), Some("ok_or" | "ok_or_else"))
            && v.closing(next + 2).is_some_and(|close| v.punct(close + 1, b'?')))
}

fn piped_read(v: &View<'_, '_>, at: usize) -> bool {
    v.path_ident(at) == Some("read_dir") && !v.colons(at + 1) && !v.punct(at + 1, b'!')
        && super::scope_track::piped_path(v, at)
}

fn check_read(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, at: usize, close: usize) {
    let mut next = close + 1;
    if empty_method(v, next, "ok") && !surfaces_failure(v, next + 4) {
        report(v, sink, next + 1, next + 1, 1);
    }
    let mut rhs = read_start(v, at);
    if rhs >= 3 && v.after_pipe(rhs) {
        let Some(input) = v.pipe_input_start(rhs - 3) else { return };
        rhs = input;
    }
    // Only peel parentheses enclosing the entire call. A wrapper can
    // change its result and handle the directory error itself.
    while rhs > 0 && v.punct(rhs - 1, b'(') && v.closing(rhs - 1) == Some(next)
        && v.grouping_paren(rhs - 1)
    {
        rhs -= 1;
        next += 1;
    }
    let keyword = next + 1 + usize::from(v.pair(next, b'|', b'>'));
    let arms = if v.match_receiver_end(keyword) == Some(next - 1)
        && (v.punct(next, b'.') || close == at || v.direct_pipe_input(next - 1))
    {
        Some(keyword + 1)
    } else {
        (rhs > 0 && v.is_ident(rhs - 1, "match")).then_some(next)
    };
    if let Some(open) = arms.filter(|&open| v.punct(open, b'{')) {
        if let Some(arm) = discarded_arm(v, open) {
            report(v, sink, arm, arm, 1);
        }
        return;
    }
    let Some(start) = ok_pattern(v, rhs) else { return };
    let conditional = !v.is_ident(start, "let");
    let otherwise = if conditional {
        if !v.punct(next, b'{') && !v.pair(next, b'&', b'&') {
            return;
        }
        let Some(open) = find_loop_body_open(v, next) else { return };
        let Some(end_if) = v.closing(open) else { return };
        end_if + 1
    } else {
        next
    };
    if v.is_ident(otherwise, "else") {
        if !silent_branch(v, otherwise + 1) {
            return;
        }
    } else if !conditional {
        return;
    }
    report(v, sink, start, start + 1 + usize::from(conditional), 1);
}

fn silent_branch(v: &View<'_, '_>, mut at: usize) -> bool {
    while v.punct(at, b'{') {
        at += 1;
    }
    if matches!(v.ident(at), Some("return" | "break")) {
        at += 1;
    }
    if v.punct(at, b'(') && v.punct(at + 1, b')') {
        let after = at + 2;
        return v.punct(after, b',') || v.punct(after + usize::from(v.punct(after, b';')), b'}');
    }
    matches!(v.ident(at), Some("continue" | "Ok")) || matches!(v.str_at(at), "}" | ";" | ",")
}

fn discarded_arm(v: &View<'_, '_>, open: usize) -> Option<usize> {
    let end = v.closing(open)?;
    let mut at = open + 1;
    while at < end {
        if at == open + 1 || matches!(v.str_at(at - 1), "," | "}") {
            let arrow = if v.is_ident(at, "Err") && v.punct(at + 1, b'(') {
                v.closing(at + 1)? + 1
            } else if v.is_ident(at, "_") {
                at + 1
            } else {
                at
            };
            if arrow > at && v.pair(arrow, b'=', b'>') && silent_branch(v, arrow + 2) {
                return Some(at);
            }
        }
        at = v.closing(at).unwrap_or(at) + 1;
    }
    None
}

/// Require the directory call itself on the RHS, not a call buried inside a wrapper.
fn read_start(v: &View<'_, '_>, read: usize) -> usize {
    let mut start = read;
    while start >= 3 {
        if v.colons(start - 2) && v.path_ident(start - 3).is_some() && !v.is_ident(start - 3, "match") {
            start -= 3;
        } else if v.punct(start - 1, b'.') && v.path_ident(start - 2).is_some() {
            start -= 2;
        } else {
            break;
        }
    }
    if start >= 2 && v.colons(start - 2) {
        start -= 2;
    }
    start
}

fn ok_pattern(v: &View<'_, '_>, start: usize) -> Option<usize> {
    if start < 2 || !v.punct(start - 1, b'=') || !v.punct(start - 2, b')') {
        return None;
    }
    let open = v.opening(start - 2)?;
    let at = open.checked_sub(2)?;
    if !v.is_ident(at, "let") || !v.is_ident(at + 1, "Ok") {
        return None;
    }
    Some(at - usize::from(at > 0 && matches!(v.ident(at - 1), Some("if" | "while"))))
}

/// Follow only adapters preserving directory entries. A map or arbitrary
/// wrapper can turn the Result into an unrelated iterable.
fn receiver(v: &View<'_, '_>, locals: &Locals<'_>, mut start: usize, mut end: usize, mut whole: bool) -> Source {
    while end > start {
        let last = end - 1;
        if v.punct(last, b'?') {
            end = last;
            continue;
        }
        if !v.punct(last, b')') {
            if piped_read(v, last) {
                return Source::Directory;
            }
            // A complete initializer or match operand must reduce to the
            // binding itself. A comparison ending in that binding is a bool.
            if last > start && (whole || v.punct(last - 1, b'.') || (last >= 2 && v.colons(last - 2))) {
                return Source::Other;
            }
            return v.path_ident(last).and_then(|name| locals.get(name)).copied().unwrap_or(Source::Other);
        }
        let Some(open) = v.opening(last) else { break };
        if open < start {
            break;
        }
        if open == start || v.grouping_paren(open) {
            start = open + 1;
            end = last;
            whole = true;
            continue;
        }
        let method = open - 1;
        if v.path_ident(method) == Some("read_dir") {
            return Source::Directory;
        }
        if method == start || !v.punct(method - 1, b'.') {
            break;
        }
        if v.path_ident(method) == Some("file_type") && last == open + 1 {
            return Source::FileType;
        }
        if !matches!(v.path_ident(method),
            Some("unwrap" | "expect" | "into_iter" | "by_ref" | "fuse" | "peekable" | "rev" | "filter"
                | "inspect" | "take" | "take_while" | "skip" | "skip_while" | "step_by" | "chain"))
        {
            break;
        }
        end = method - 1;
    }
    Source::Other
}

fn lossy_adapter(v: &View<'_, '_>, method: usize, piped: bool) -> bool {
    if v.is_ident(method, "flatten") {
        return if v.punct(method + 1, b'(') {
            v.punct(method + 2, b')') || (piped && v.is_ident(method + 2, "_") && v.punct(method + 3, b')'))
        } else {
            piped && !v.colons(method + 1) && !v.punct(method + 1, b'!')
        };
    }
    if !matches!(v.path_ident(method), Some("filter_map" | "map_while" | "flat_map")) || !v.punct(method + 1, b'(') {
        return false;
    }
    let Some(close) = v.closing(method + 1) else { return false };
    let end = close - usize::from(v.punct(close - 1, b','));
    let mut arg = method + 2;
    if piped && v.is_ident(arg, "_") && v.punct(arg + 1, b',') {
        arg += 2;
    }
    if end >= arg + 4 && v.is_ident(end - 4, "Result") && v.colons(end - 3) && v.is_ident(end - 1, "ok") {
        return path_end(v, arg) == Some((end - 1, end));
    }
    let pipe = arg + usize::from(v.is_ident(arg, "move"));
    if !v.punct(pipe, b'|') || !v.punct(pipe + 2, b'|') {
        return false;
    }
    let Some(param) = v.path_ident(pipe + 1) else { return false };
    let block = v.punct(pipe + 3, b'{') && v.closing(pipe + 3) == Some(end - 1);
    let expr = pipe + 3 + usize::from(block);
    expr + 5 + usize::from(block) == end && v.path_ident(expr) == Some(param) && empty_method(v, expr + 1, "ok")
}

fn matches_file_type(v: &View<'_, '_>, locals: &Locals<'_>, from: usize, end: usize) -> bool {
    let tuple = v.punct(from, b'(') && v.closing(from) == Some(end - 1);
    let mut start = from + usize::from(tuple);
    let limit = end - usize::from(tuple);
    while start < limit {
        let mut next = start;
        while next < limit && !v.punct(next, b',') {
            next = v.closing(next).unwrap_or(next) + 1;
        }
        if receiver(v, locals, start, next, true) == Source::FileType {
            return true;
        }
        start = next + 1;
    }
    false
}

fn wildcard_arm(v: &View<'_, '_>, open: usize) -> Option<usize> {
    let end = v.closing(open)?;
    let mut at = open + 1;
    while at < end {
        if v.is_ident(at, "_") && v.pair(at + 1, b'=', b'>')
            && (at == open + 1 || matches!(v.str_at(at - 1), "," | "}" | "|"))
        {
            let mut expr = at + 3;
            while expr < end && v.punct(expr, b'{') {
                expr += 1;
            }
            expr += usize::from(v.is_ident(expr, "return"));
            while v.path_ident(expr).is_some() && v.colons(expr + 1) {
                expr += 3;
            }
            if (v.is_ident(expr, "Err") && v.punct(expr + 1, b'('))
                || (v.punct(expr + 1, b'!') && matches!(v.ident(expr),
                    Some("bail" | "ensure" | "assert" | "panic" | "unreachable" | "todo" | "unimplemented")))
            {
                return None;
            }
            return Some(at);
        }
        at = v.closing(at).unwrap_or(at) + 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found, kinds, none};
    use crate::Rule;

    const R: Rule = Rule::LossyIoInDigest;

    #[test]
    fn piped_directory_sources_and_adapters() {
        for src in [
            "fn digest() { fs::read_dir(p)? |> flatten; }",
            "fn digest() { p |> fs::read_dir? |> flatten; }",
            "fn digest() { let it = p |> fs::read_dir?; it.flatten(); }",
            "fn digest() { let it = read_dir(p)?; it |> Iterator::filter_map(_, Result::ok); }",
            "fn digest() { read_dir(p)? |> flat_map(|e| e.ok()); }",
        ] {
            assert_eq!(kinds(R, src), ["read-dir-flatten"], "{src}");
        }
        let src = "fn digest() { (p |> fs::read_dir).match { Ok(d) => visit(d), Err(_) => {} } }";
        assert_eq!(found(R, src, FILE), [("read-dir-discard", "Err")]);
        let src = "fn digest() { p |> fs::read_dir |> match { Ok(d) => visit(d), Err(_) => {} } }";
        assert_eq!(found(R, src, FILE), [("read-dir-discard", "Err")]);
        none(R, &[
            "fn digest() { xs |> flatten; }",
            "fn digest() { read_dir(p)? |> filter_map(keep); }",
            "fn digest() { let it = p |> fs::read_dir?; it |> custom::flatten; }",
        ]);
    }

    #[test]
    fn directory_chains_and_bindings() {
        for text in [
            "fn listing_digest() { fs::read_dir(p)?.flatten(); }",
            "fn f(h: &mut Hasher) { read_dir(p).expect(msg).filter(|e| keep(e)).flatten(); }",
            "fn f() { let mut it = std::fs::read_dir(p)?; it.into_iter().flatten(); digest(); }",
            "fn f() -> ContentId { let it = read_dir(p)?; it.flatten() }",
            "fn f() { read_dir(p).unwrap().flatten(); blaze_blake3::Hasher::new(); }",
            "fn digest() { (fs::read_dir(p)?).flatten(); }",
            "fn digest() { let it = read_dir(p).unwrap(); let next = it; next.flatten(); }",
            "fn digest() { let it = read_dir(p)?; { let it = xs; it.flatten(); } it.flatten(); }",
            "fn digest() { let it = read_dir(p)?; for it in xs { it.flatten(); } it.flatten(); }",
            "fn digest() { let it = read_dir(p)?; let it = it.flatten(); }",
        ] {
            assert_eq!(found(R, text, FILE), [("read-dir-flatten", "flatten")]);
        }
    }

    #[test]
    fn assignment_updates_the_visible_binding_after_the_rhs() {
        for text in [
            "fn digest() { let mut it = other(); it = read_dir(p)?; it.flatten(); }",
            "fn digest() { let mut it = other(); { it = read_dir(p)?; } it.flatten(); }",
            "fn digest() { let mut it = other(); { it = read_dir(p)? } it.flatten(); }",
            "fn digest() { let mut it = read_dir(p)?; it = replace(it.flatten()); it.flatten(); }",
        ] {
            assert_eq!(found(R, text, FILE), [("read-dir-flatten", "flatten")]);
        }
        none(R, &[
            "fn digest() { let mut it = read_dir(p)?; { it = other(); } it.flatten(); }",
            "fn digest() { let it = other(); { let mut it = xs; it = read_dir(p)?; } it.flatten(); }",
            "fn digest() { let it = other(); { let mut it = xs; it = read_dir(p)? } it.flatten(); }",
        ]);
    }

    #[test]
    fn drops_entry_errors_through_result_ok() {
        for text in [
            "fn digest() { read_dir(p)?.filter_map(Result::ok); }",
            "fn digest() { read_dir(p)?.flat_map(std::result::Result::ok); }",
            "fn digest() { let it = read_dir(p)?; it.by_ref().filter_map(|e| e.ok()); }",
            "fn digest() { read_dir(p)?.map_while(move |x| { x.ok() }); }",
        ] {
            assert_eq!(kinds(R, text), ["read-dir-flatten"]);
        }
    }

    #[test]
    fn silent_else_does_not_recover_a_directory() {
        for text in [
            "fn digest() { loop { let Ok(d) = read_dir(p) else { continue }; } }",
            "fn digest() { loop { if let Ok(d) = read_dir(p) {} else { break; } } }",
            "fn digest() { if let Ok(d) = read_dir(p) {} else { return Ok(()); } }",
            "fn digest() { if let Ok(d) = read_dir(p) {} else {} }",
            "fn digest() { if let Ok(d) = read_dir(p) {} else { ( /* ignore */ ) } }",
            "fn digest() { match read_dir(p) { Ok(d) => visit(d), Err(_) => (), } }",
            "fn digest() { loop { match fs::read_dir(p) { Ok(d) => visit(d), Err(_) => continue } } }",
            "fn digest() { match read_dir(p) { Ok(d) => visit(d), _ /* discard */ => {} } }",
        ] {
            assert_eq!(kinds(R, text), ["read-dir-discard"]);
        }
    }

    #[test]
    fn discards_and_wildcards() {
        let text = "fn stat_digest() { if let Ok(d) = fs::read_dir(p) {} while let Ok(d) = read_dir(p) {} std::fs::read_dir(p).ok(); }";
        assert_eq!(found(R, text, FILE), [
            ("read-dir-discard", "if let Ok"),
            ("read-dir-discard", "while let Ok"),
            ("read-dir-discard", "ok"),
        ]);
        for text in [
            "fn digest() { match e.file_type()? { File => {}, _ /* other */ => {} } }",
            "fn f(k: KeyWriter) { match e.file_type() { Ok(t) => {}, _ /* other */ => {} } }",
            "fn f() { let mut ft = m.file_type(); match (ft, x) { A | _ /* other */ => {} } digest(); }",
            "fn f() { let ft = e.file_type()?; match ft { _ /* other */ => {} } blake3::hash(b); }",
        ] {
            assert_eq!(found(R, text, FILE), [("file-type-wildcard", "_")]);
        }
    }

    #[test]
    fn postfix_matches_inspect_the_receiver_and_only_its_arms() {
        for text in [
            "fn digest() { e.file_type()?.match { File => {}, _ => {} } }",
            "fn digest() { let ft = e.file_type()?; ft.match { _ => {} } }",
            "fn digest() { let ft = e.file_type()?; (ft, x).match { _ => {} } }",
            "fn digest() { e.file_type()? |> match { _ => {} } }",
            "fn digest() { let ft = e.file_type()?; 0..match ft { _ => 1 } }",
        ] {
            assert_eq!(found(R, text, FILE), [("file-type-wildcard", "_")]);
        }
        let read = "fn digest() { fs::read_dir(p).match { Ok(d) => visit(d), Err(_) => {} } }";
        assert_eq!(found(R, read, FILE), [("read-dir-discard", "Err")]);
        let grouped = "fn digest() { (read_dir(p)).match { Ok(d) => visit(d), Err(_) => {} } }";
        assert_eq!(found(R, grouped, FILE), [("read-dir-discard", "Err")]);
        let piped = "fn digest() { read_dir(p) |> match { Ok(d) => visit(d), Err(_) => {} } }";
        assert_eq!(found(R, piped, FILE), [("read-dir-discard", "Err")]);
        none(R, &[
            "fn digest() { let ft = e.file_type()?; other == ft |> match { _ => {} } }",
            "fn digest() { wrap(read_dir(p)).match { Err(_) => {}, Ok(d) => visit(d) } }",
            "fn digest() { let ft = e.file_type()?; wrap(ft, x).match { _ => {} } }",
            "fn digest() { e.file_type()?.match { File => {}, Directory => {} } }",
            "fn digest() { let ft = e.file_type()?; obj.ft.match { _ => {} } }",
            "fn digest() { e.file_type()?.is_dir().match { _ => {} } }",
            "fn digest() { read_dir(p).match { Ok(d) => visit(d), Err(e) => return Err(e) } }",
        ]);
    }

    #[test]
    fn context_and_source_are_both_required() {
        none(R, &[
            "fn f() { read_dir(p)?.flatten(); if let Ok(d) = fs::read_dir(p) {} read_dir(p).ok(); match e.file_type()? { _ /* other */ => {} } }",
            "fn a() { Hasher::new(); } fn b() { read_dir(p).ok(); }",
            "fn scan() { #[cfg(test)] use keys::ContentId; read_dir(p).ok(); }",
            "fn digest() { read_dir(p).ok().ok_or(E)?; }",
            "fn digest() { read_dir(p).ok().ok_or_else(|| missing(p))?; }",
            "fn digest() { read_dir(p).ok().expect(msg); }",
            "fn digest() { read_dir(p).ok().unwrap(); }",
            "fn digest() { read_dir(p).ok()?; }",
            "fn f() { quote!(Hasher::new()); read_dir(p).ok(); }",
            "fn digest() { quote! { read_dir(p).ok(); } }",
            "fn digest() { quote!(read_dir(p)?).flatten(); }",
            "fn digest() { wrap::<T>(read_dir(p)?).flatten(); }",
            "fn digest() { match read_dir(p) { Ok(d) => visit(d), Err(e) => return Err(e) } }",
            "fn digest() { match read_dir(p) { Ok(d) => visit(d), Err(e) => ().report(e) } }",
            "quote! { fn digest() { read_dir(p).ok(); } }",
            "fn a() { fn b() { digest(); } read_dir(p).ok(); }",
            "fn digest() { fn b() { read_dir(p).ok(); } }",
            "fn digest() { for e in fs::read_dir(p)? { let entry = e?; } items.iter().flatten(); }",
            "fn digest() { match e.file_type() { Ok(_) => {}, Err(e) => return Err(e) } }",
            "fn digest() { match m.file_type() { T { f: _ } => match x { _ /* other */ => {} } } }",
            "fn digest() { let it = read_dir(p)?; let it = items; it.flatten(); }",
            "fn digest() { let mut it = read_dir(p)?; it = other; it.flatten(); }",
            "fn digest() { let it = read_dir(p)?; obj.it.flatten(); }",
            "fn digest() { let Ok(d) = read_dir(p) else { return Err(e) }; }",
            "fn digest() { xs.filter_map(Result::ok); read_dir(p)?.filter_map(|e| other.ok()); }",
            "fn digest() { read_dir(p)?.map(f).filter_map(Result::ok); }",
            "fn digest() { let ft = items; { let ft = e.file_type()?; } match ft { _ /* other */ => {} } }",
            "fn digest() { if let Ok(x) = wrap(read_dir(p)) {} wrap(read_dir(p)).flatten(); }",
            "fn digest() { if let Ok(x) = read_dir(p)?.next_entry() {} }",
            "fn digest() { if let Ok(d) = read_dir(p) {} else { return Err(error); } }",
            "fn digest() { read_dir(p)?.map(|e| [e.unwrap().path()]).flatten(); }",
            "fn digest() { match classify(e.file_type()?) { _ /* other */ => {} } }",
            "fn digest() { let ft = e.file_type()?; match other == ft { true => {}, _ /* other */ => {} } }",
            "fn digest() { let ft = e.file_type()?; let same = other == ft; match same { true => {}, _ /* other */ => {} } }",
            "fn digest() { match e.file_type()?.is_dir() { true => {}, _ /* other */ => {} } }",
            "fn digest() { match e.file_type()? { File => {}, _ /* other */ => return Err(error) } }",
            "fn digest() { match e.file_type()? { File => {}, _ /* other */ => { panic!() } } }",
            "fn digest() { match e.file_type()? { File => {}, _ /* other */ => anyhow::bail!(msg) } }",
            "fn digest() { match e.file_type()? { File => {}, _ /* other */ => { ensure!(false, msg); } } }",
            "#[test] fn digest() { read_dir(p).ok(); }",
        ]);
    }

    #[test]
    fn imports_apply_in_either_order() {
        for text in [
            "use blake3::Hasher; fn scan() { read_dir(p).ok(); }",
            "fn scan() { read_dir(p).ok(); } use blake3::Hasher;",
            "fn scan() { read_dir(p).ok(); } extern crate blaze_blake3;",
        ] {
            assert_eq!(kinds(R, text), ["read-dir-discard"]);
        }
    }
}
