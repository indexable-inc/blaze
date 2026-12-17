//! Detects error replacement that drops the original cause. The token rule uses the
//! discarded-error rule's known non-error results, such as a search insertion point.

use super::discarded_error::in_match_of_not_an_error;
use super::lossy_map_err::Bindings;
use super::{Kind, Module, View};
use blaze_own::Alloc;
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SwallowedErrorCause,
    template: Template::SwallowedErrorCause,
    name: "swallowed-error-cause",
    lint: "swallowed_error_cause",
    version: 49,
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

pub(crate) fn err_arm<'u>(
    v: &View<'u, '_>, i: usize, brace: Option<usize>, bindings: &mut Bindings<'u>,
) using alloc: Alloc<'_> {
    if !v.punct(i + 1, b'(') {
        return;
    }
    let mut binding = i + 2;
    binding += usize::from(v.is_ident(binding, "ref"));
    binding += usize::from(v.is_ident(binding, "mut"));
    let Some(name) = v.path_ident(binding) else { return };
    let pattern_end = binding + 1 + usize::from(v.punct(binding + 1, b','));
    if !v.punct(pattern_end, b')')
        || !v.pair(pattern_end + 1, b'=', b'>')
        // A bare upper-case path can be a constant pattern, not a binding.
        || binding == i + 2 && !name.starts_with('_') && !name.chars().next().is_some_and(char::is_lowercase)
        || in_match_of_not_an_error(v, brace)
    {
        return;
    }
    let body = pattern_end + 3;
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
    while v.path_ident(at).is_some() && v.colons(at + 1) {
        at += 3;
    }
    if v.path_ident(at) != Some("Err") || !v.punct(at + 1, b'(') {
        return;
    }
    let Some(close) = v.closing(at + 1) else { return };
    if returns && matches!(v.kind(close + 1), Some(K::P(b';' | b',' | b'}')))
        || !returns && is_arm_value(v, body, close + 1)
    {
        bindings.track(v, binding..binding + 1, v.span(i, pattern_end), Template::SwallowedErrorCause, 1, at + 2, close);
    }
}

fn is_arm_value(v: &View<'_, '_>, body: usize, mut end: usize) -> bool {
    if !v.punct(body, b'{') {
        return matches!(v.kind(end), Some(K::P(b',' | b'}')));
    }
    while v.punct(end, b'}') {
        if v.opening(end) == Some(body) {
            return !matches!(v.kind(end + 1), Some(K::P(b'.' | b'?')))
                && !v.pair(end + 1, b'|', b'>')
                && !v.is_ident(end + 1, "as");
        }
        end += 1;
    }
    false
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
            found(R, "fn f() { match read() { Err(cause) => return Err(E::Io), Ok(x) => x } }", FILE),
            [("err-arm", "Err(cause)")]
        );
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
    fn postfix_matches_require_a_complete_replacement() {
        assert_eq!(found(R, "fn f() { read().match { Err(e) => Err(E::Io), Ok(x) => Ok(x) } }", FILE),
            [("err-arm", "Err(e)")]);
        none(R, &[
            "fn f() { read() |> match { Err(e) => Err(E::Io(e)), Ok(x) => Ok(x) } }",
            "fn f() { read().match { Err(e) => { Err(E::Io) } |> attach(e), Ok(x) => Ok(x) } }",
            "fn f() { xs.binary_search(k).match { Err(_) => Err(E::Missing), Ok(x) => Ok(x) } }",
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
