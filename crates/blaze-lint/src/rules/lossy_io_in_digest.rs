//! Directory reads that silently omit entries can give distinct trees the same digest.
//! Imports come from the enclosing scope. Other evidence belongs to just one function.

use super::func_scan::{find_stmt_semi, skip_let_type_to_eq};
use super::scope_track::is_locally_allowed;
use super::{Kind, Module, Sink, View, find_fn_parts, find_loop_body_open, nested_item_end, path_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LossyIoInDigest,
    template: Template::LossyIoInDigest,
    name: "lossy-io-in-digest",
    lint: "lossy_io_in_digest",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "read-dir-flatten",
            message: "`flatten()` discards directory entry errors while computing a digest: propagate each entry error",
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
            while before > body + 1 && v.punct(before - 1, b']')
                && let Some(open) = v.opening(before - 1)
                && open > body && v.punct(open - 1, b'#')
            {
                if v.is_ident(open + 1, "cfg") && let Some(semi) = find_stmt_semi(v, at, end) {
                    at = semi;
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
    let mut at = body + 1;
    while at < end {
        if let Some(close) = super::macro_input_end(v, at).or_else(|| nested_item_end(v, at)) {
            at = close + 1;
            continue;
        }
        if v.tok(at).is_some_and(|tok| !tok.in_attr()) {
            if v.is_ident(at, "read_dir") && v.punct(at + 1, b'(')
                && let Some(close) = v.closing(at + 1)
            {
                if empty_method(v, close + 1, "ok") && !surfaces_failure(v, close + 5) {
                    report(v, sink, close + 2, close + 2, 1);
                }
                if (v.punct(close + 1, b'{') || v.pair(close + 1, b'&', b'&'))
                    && let Some(start) = ok_pattern(v, at)
                    && let Some(open) = find_loop_body_open(v, close + 1)
                    && let Some(end_if) = v.closing(open)
                    && !v.is_ident(end_if + 1, "else")
                {
                    report(v, sink, start, start + 2, 1);
                }
            } else if empty_method(v, at, "flatten") && directory_iterator(v, body, at) {
                report(v, sink, at + 1, at + 1, 0);
            } else if v.is_ident(at, "match")
                && let Some(open) = find_loop_body_open(v, at + 1)
                && open < end
                && let Some(wildcard) = wildcard_arm(v, open)
                && matches_file_type(v, body, at + 1, open)
            {
                report(v, sink, wildcard, wildcard, 2);
            }
        }
        at += 1;
    }
}

fn report(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, from: usize, to: usize, kind: u8) {
    if !is_locally_allowed(v, from, RULE.lint) {
        sink.report(v.span(from, to), kind);
    }
}

fn empty_method(v: &View<'_, '_>, dot: usize, name: &str) -> bool {
    v.punct(dot, b'.') && v.is_ident(dot + 1, name) && v.punct(dot + 2, b'(') && v.punct(dot + 3, b')')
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

/// Require the directory call itself on the RHS, not a call buried inside a wrapper.
fn ok_pattern(v: &View<'_, '_>, read: usize) -> Option<usize> {
    let mut start = read;
    while start >= 3 {
        if v.colons(start - 2) && v.path_ident(start - 3).is_some() {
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
    if start < 2 || !v.punct(start - 1, b'=') || !v.punct(start - 2, b')') {
        return None;
    }
    let open = v.opening(start - 2)?;
    let at = open.checked_sub(3)?;
    (matches!(v.ident(at), Some("if" | "while")) && v.is_ident(at + 1, "let") && v.is_ident(at + 2, "Ok"))
        .then_some(at)
}

/// Follow the receiver spine only. Jump over every argument, including closures.
fn directory_iterator(v: &View<'_, '_>, body: usize, mut dot: usize) -> bool {
    while dot > body + 1 {
        let mut recv = dot - 1;
        if v.punct(recv, b'?') {
            recv -= 1;
        }
        if !v.punct(recv, b')') {
            return bound_to(v, body, recv, "read_dir");
        }
        let Some(open) = v.opening(recv) else { return false };
        if open <= body + 1 {
            return false;
        }
        let method = open - 1;
        if v.is_ident(method, "read_dir") {
            return true;
        }
        // Transformations like map can replace the Result with an unrelated iterable.
        if !v.punct(method - 1, b'.') || !matches!(v.ident(method),
            Some("unwrap" | "expect" | "into_iter" | "by_ref" | "fuse" | "peekable" | "rev" | "filter"
                | "inspect" | "take" | "take_while" | "skip" | "skip_while" | "step_by" | "chain"))
        {
            return false;
        }
        dot = method - 1;
    }
    false
}

/// Resolve just the nearest simple local at a candidate use. Closed scopes cannot
/// supply that local, and shadowing and reassignment invalidate the earlier source.
fn bound_to(v: &View<'_, '_>, body: usize, use_at: usize, source: &str) -> bool {
    let Some(name) = v.ident(use_at) else { return false };
    if v.punct(use_at - 1, b'.') || v.colons(use_at - 2) {
        return false;
    }
    let mut at = use_at;
    while at > body + 1 {
        at -= 1;
        if let Some(open) = v.opening(at) {
            at = open;
            continue;
        }
        if !v.is_ident(at, name) {
            continue;
        }
        let prev = at - 1 - usize::from(v.is_ident(at - 1, "mut"));
        if v.is_ident(prev, "let") {
            let Some(eq) = skip_let_type_to_eq(v, at + 1) else { return false };
            let Some(semi) = find_stmt_semi(v, eq + 1, use_at) else { return false };
            let close = semi - 1 - usize::from(v.punct(semi - 1, b'?'));
            if !v.punct(close, b')') {
                return false;
            }
            let Some(open) = v.opening(close) else { return false };
            return open > eq + 1 && v.is_ident(open - 1, source)
                && (v.punct(open - 2, b'.') || path_end(v, eq + 1) == Some((open - 1, open)));
        }
        if v.is_ident(prev, "for") || (v.punct(at + 1, b'=') && !v.pair(at + 1, b'=', b'=')) {
            return false;
        }
    }
    false
}

fn matches_file_type(v: &View<'_, '_>, body: usize, from: usize, end: usize) -> bool {
    // Match a direct value or tuple component. A predicate or wrapper taking a
    // file type as input can return something entirely unrelated.
    let tuple = v.punct(from, b'(') && v.closing(from) == Some(end - 1);
    let mut start = from + usize::from(tuple);
    let limit = end - usize::from(tuple);
    while start < limit {
        let mut next = start;
        while next < limit && !v.punct(next, b',') {
            next = v.closing(next).unwrap_or(next) + 1;
        }
        let stop = next - usize::from(next > start && v.punct(next - 1, b'?'));
        if (stop == start + 1 && bound_to(v, body, start, "file_type"))
            || (stop >= start + 5 && empty_method(v, stop - 4, "file_type"))
        {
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
    fn directory_chains_and_bindings() {
        for text in [
            "fn listing_digest() { fs::read_dir(p)?.flatten(); }",
            "fn f(h: &mut Hasher) { read_dir(p).expect(msg).filter(|e| keep(e)).flatten(); }",
            "fn f() { let mut it = std::fs::read_dir(p)?; it.into_iter().flatten(); digest(); }",
            "fn f() -> ContentId { let it = read_dir(p)?; it.flatten() }",
            "fn f() { read_dir(p).unwrap().flatten(); blaze_blake3::Hasher::new(); }",
        ] {
            assert_eq!(found(R, text, FILE), [("read-dir-flatten", "flatten")]);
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
            "quote! { fn digest() { read_dir(p).ok(); } }",
            "fn a() { fn b() { digest(); } read_dir(p).ok(); }",
            "fn digest() { fn b() { read_dir(p).ok(); } }",
            "fn digest() { for e in fs::read_dir(p)? { let entry = e?; } items.iter().flatten(); }",
            "fn digest() { match e.file_type() { Ok(_) => {}, Err(e) => return Err(e) } }",
            "fn digest() { match m.file_type() { T { f: _ } => match x { _ /* other */ => {} } } }",
            "fn digest() { let it = read_dir(p)?; let it = items; it.flatten(); }",
            "fn digest() { let ft = items; { let ft = e.file_type()?; } match ft { _ /* other */ => {} } }",
            "fn digest() { if let Ok(x) = wrap(read_dir(p)) {} wrap(read_dir(p)).flatten(); }",
            "fn digest() { if let Ok(x) = read_dir(p)?.next_entry() {} }",
            "fn digest() { if let Ok(d) = read_dir(p) {} else { return Err(error); } }",
            "fn digest() { read_dir(p)?.map(|e| [e.unwrap().path()]).flatten(); }",
            "fn digest() { match classify(e.file_type()?) { _ /* other */ => {} } }",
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
