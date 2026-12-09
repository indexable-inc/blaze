//! Detects error replacement that drops the original cause. The token rule uses the
//! discarded-error rule's known non-error results, such as a search insertion point.

use super::discarded_error::{in_match_of_not_an_error, not_an_error};
use super::{Kind, Module, Sink, View};
use crate::engine::K;
use crate::sequences::{W_ERR, W_MAP_ERR};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SwallowedErrorCause,
    template: Template::SwallowedErrorCause,
    name: "swallowed-error-cause",
    lint: "swallowed_error_cause",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "map-err",
            message: "replaces the error without its cause: propagate it in an error union or attach it to the new error",
        },
        Kind {
            name: "err-arm",
            message: "returns a replacement error without its cause: propagate it in an error union or attach it to the new error",
        },
    ],
};

pub(crate) fn check_word(v: &View<'_, '_>, i: usize, word: u16, sink: &mut Sink<'_, '_>) {
    match word {
        W_MAP_ERR => map_err(v, i, sink),
        W_ERR => err_arm(v, i, sink),
        _ => {}
    }
}

fn map_err(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    if i == 0 || !v.punct(i - 1, b'.') || !v.punct(i + 1, b'(') {
        return;
    }
    let pipe = if v.is_ident(i + 2, "move") { i + 3 } else { i + 2 };
    if !v.punct(pipe, b'|') || !v.punct(pipe + 2, b'|') {
        return;
    }
    let Some(close) = v.closing(i + 1) else { return };
    if i >= 2 && not_an_error(v, i - 2) {
        return;
    }
    let body = pipe + 3;
    if !diverges(v, body) && drops_binding(v, pipe + 1, body, close) {
        sink.report(v.span(pipe + 1, pipe + 1), 0);
    }
}

fn err_arm(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    if !v.punct(i + 1, b'(')
        || !v.punct(i + 3, b')')
        || !v.pair(i + 4, b'=', b'>')
        || !v.ident(i + 2).is_some_and(|name| name.starts_with('_'))
        || in_match_of_not_an_error(v, i)
    {
        return;
    }
    let body = i + 6;
    let mut at = body;
    // Accept a direct error expression, an early return, or either inside a block.
    while v.punct(at, b'{') {
        at += 1;
    }
    let returns = v.is_ident(at, "return");
    at += usize::from(returns);
    if v.colons(at) {
        at += 2;
    }
    while v.ident(at).is_some() && v.colons(at + 1) {
        at += 3;
    }
    if v.is_ident(at, "Err") && v.punct(at + 1, b'(')
        && let Some(close) = v.closing(at + 1)
        && (returns && matches!(v.kind(close + 1), Some(K::P(b';' | b',' | b'}')))
            || !returns && is_arm_value(v, body, close + 1))
        && drops_binding(v, i + 2, at + 2, close)
    {
        sink.report(v.span(i, i + 3), 1);
    }
}

fn is_arm_value(v: &View<'_, '_>, body: usize, mut end: usize) -> bool {
    if !v.punct(body, b'{') {
        return matches!(v.kind(end), Some(K::P(b',' | b'}')));
    }
    while v.punct(end, b'}') {
        if v.opening(end) == Some(body) {
            return !matches!(v.kind(end + 1), Some(K::P(b'.' | b'?')))
                && !v.is_ident(end + 1, "as");
        }
        end += 1;
    }
    false
}

fn diverges(v: &View<'_, '_>, mut at: usize) -> bool {
    while v.punct(at, b'{') {
        at += 1;
    }
    matches!(v.ident(at), Some("panic" | "unreachable" | "todo" | "unimplemented"))
        && v.punct(at + 1, b'!')
}

/// Treat any reference in the replacement expression as a use, since the
/// token pass cannot resolve shadowing or follow data flow.
fn drops_binding(v: &View<'_, '_>, binding: usize, from: usize, to: usize) -> bool {
    v.ident(binding).is_some_and(|name| {
        name == "_" || !(from..to).any(|at| v.is_ident(at, name))
    })
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found, none};
    use crate::Rule;

    const R: Rule = Rule::SwallowedErrorCause;

    #[test]
    fn replacing_an_error_in_map_err_drops_its_cause() {
        assert_eq!(
            found(R, "fn f() { read().map_err(|_| MyErr::Io) }", FILE),
            [("map-err", "_")]
        );
        assert_eq!(
            found(R, "fn f() { read().map_err(move |_cause| MyErr::Io) }", FILE),
            [("map-err", "_cause")]
        );
        assert_eq!(
            found(R, "fn f() { read().map_err(|cause| MyErr::Io) }", FILE),
            [("map-err", "cause")]
        );
        none(R, &[
            "fn f() { read().map_err(|e| MyErr::Wrap(e)) }",
            "fn f() { read().map_err(MyErr::from) }",
            "fn f() { read().map_err(move |_cause| MyErr::Io { cause: _cause }) }",
            "fn f() { read().map_err(|_| { unreachable!() }) }",
            "fn f() -> Result<(), ErrA | ErrB> { read()?; Ok(()) }",
        ]);
    }

    #[test]
    fn replacing_an_err_arm_drops_its_cause() {
        assert_eq!(
            found(R, "fn f() { match read() { Ok(v) => Ok(v), Err(_) => Err(MyErr::Io) } }", FILE),
            [("err-arm", "Err(_)")]
        );
        assert_eq!(
            found(R, "fn f() { match read() { Err(_) => return Err(MyErr::Io), Ok(v) => v } }", FILE),
            [("err-arm", "Err(_)")]
        );
        assert_eq!(
            found(R, "fn f() { match read() { Err(_cause) => { return Result::Err(MyErr::Io); } Ok(v) => v } }", FILE),
            [("err-arm", "Err(_cause)")]
        );
        none(R, &[
            "fn f() { match read() { Err(cause) => Err(MyErr::Io { cause }), Ok(v) => Ok(v) } }",
            "fn f() { match read() { Err(NOT_FOUND) => Err(MyErr::Io), Err(e) => Err(e), Ok(v) => Ok(v) } }",
            "fn f() { match read() { Err(_cause) => { return Err(MyErr::Io { cause: _cause }); } Ok(v) => v } }",
            "fn f() { match read() { Err(_) => Ok(0), Ok(v) => Ok(v) } }",
            "fn f() { match read() { Err(_) => { Err(E::Io); Ok(0) }, Ok(v) => Ok(v) } }",
            "fn f() { match read() { Err(_) => {{ Err(E::Io) }.or(Ok(0))}, Ok(v) => Ok(v) } }",
        ]);
    }

    #[test]
    fn search_misses_and_atomic_mismatches_are_not_errors() {
        none(R, &[
            "fn f() { xs.binary_search(key).map_err(|_| E::Missing) }",
            "fn f() { atom.compare_exchange(old, new, success, failure).map_err(|_actual| E::Mismatch) }",
            "fn f() { match xs.binary_search(key) { Err(_) => Err(E::Missing), Ok(i) => Ok(i) } }",
            "fn f() { match (xs.binary_search(key)) { Err(_) => Err(E::Missing), Ok(i) => Ok(i) } }",
            "fn f() { match atom.compare_exchange(old, new, success, failure) { Err(_) => return Err(E::Mismatch), Ok(v) => v } }",
        ]);
        assert_eq!(
            found(R, "fn f() { xs.lookup(key).map_err(|_| E::Missing) }", FILE),
            [("map-err", "_")]
        );
        assert_eq!(
            found(R, "fn f() { match read(xs.binary_search(key)) { Err(_) => Err(E::Io), Ok(v) => Ok(v) } }", FILE),
            [("err-arm", "Err(_)")]
        );
    }
}
