//! `no-expect-too-many-args` (`blaze::no_expect_too_many_args`): detects
//! `#[expect(clippy::too_many_arguments)]`, `#[allow(clippy::too_many_arguments)]`,
//! `#[expect(too_many_arguments)]`, and `#[allow(too_many_arguments)]` (including inner
//! `#![...]` and non-test `#[cfg_attr(..., allow|expect(...))]`) in non-test code.
//!
//! Suppressing `too_many_arguments` papers over parameter bloat instead of grouping related
//! inputs into a typed context, `#[blaze::args]` options struct, or SoA struct.
//!
//! Exempt in test code (`TestBits::ANY`), including when the attribute precedes `#[test]` or
//! `#[cfg(test)]` on the same item.

use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::NoExpectTooManyArgs,
    template: Template::NoExpectTooManyArgs,
    name: "no-expect-too-many-args",
    lint: "no_expect_too_many_args",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "expect-too-many-args",
        message: "suppressing `too_many_arguments` hides parameter bloat: group parameters into a typed context, `#[blaze::args]` options struct, or SoA struct instead",
    }],
    check,
};

const EXPECT_TOO_MANY_ARGS: u8 = 0;

/// Fused single-pass entry point called on `#` when `SAW_TOO_MANY_ARGS` is set.
#[inline]
pub(crate) fn check_attr_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) -> Option<usize> {
    let (inner, bracket) = if view.punct(i + 1, b'!') && view.punct(i + 2, b'[') {
        (true, i + 2)
    } else if view.punct(i + 1, b'[') {
        (false, i + 1)
    } else {
        return None;
    };
    let close_bracket = view.closing(bracket)?;
    if attr_suppresses_too_many_args(view, bracket + 1, close_bracket) {
        if inner || !followed_by_test_attr(view, close_bracket + 1) {
            sink.report(view.span(i, close_bracket), EXPECT_TOO_MANY_ARGS);
        }
    }
    Some(close_bracket + 1)
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let n = view.len();
    let mut i = 0;
    // Bounded: each turn advances `i` strictly forward.
    while i < n {
        if view.punct(i, b'#') {
            let (inner, bracket) = if view.punct(i + 1, b'!') && view.punct(i + 2, b'[') {
                (true, i + 2)
            } else if view.punct(i + 1, b'[') {
                (false, i + 1)
            } else {
                i += 1;
                continue;
            };
            let Some(close_bracket) = view.closing(bracket) else {
                i += 1;
                continue;
            };
            if attr_suppresses_too_many_args(view, bracket + 1, close_bracket) {
                // If an outer attribute sits BEFORE `#[test]` or `#[cfg(test)]` on the same item,
                // engine.rs's test region begins at the later test attribute; skip it here too.
                if inner || !followed_by_test_attr(view, close_bracket + 1) {
                    sink.report(view.span(i, close_bracket), EXPECT_TOO_MANY_ARGS);
                }
            }
            i = close_bracket + 1;
            continue;
        }
        i += 1;
    }
}

/// Returns `true` if the attribute body `from..to` (inside `[...]`) suppresses
/// `too_many_arguments` via `expect(...)`, `allow(...)`, or non-test `cfg_attr(..., expect|allow(...))`.
fn attr_suppresses_too_many_args(view: &View<'_>, from: usize, to: usize) -> bool {
    if from >= to {
        return false;
    }
    match view.ident(from) {
        Some("expect" | "allow") if from + 1 < to && view.punct(from + 1, b'(') => {
            if let Some(close) = view.closing(from + 1)
                && close < to
            {
                return list_has_too_many_args(view, from + 2, close);
            }
            false
        }
        Some("cfg_attr") if from + 1 < to && view.punct(from + 1, b'(') => {
            let Some(close) = view.closing(from + 1) else { return false };
            if close >= to {
                return false;
            }
            // Predicate is before the first top-level comma; skip `cfg_attr(test, ...)`.
            let Some(comma) = first_comma(view, from + 2, close) else { return false };
            if pred_is_test(view, from + 2, comma) {
                return false;
            }
            // Check each trailing meta item inside `cfg_attr(pred, meta1, meta2, ...)`.
            let mut k = comma + 1;
            // Bounded: advances `k` strictly past each comma-separated item.
            while k < close {
                let item_end = first_comma(view, k, close).unwrap_or(close);
                if attr_suppresses_too_many_args(view, k, item_end) {
                    return true;
                }
                k = if item_end < close { item_end + 1 } else { close };
            }
            false
        }
        _ => false,
    }
}

/// Returns `true` if a lint list inside `expect(...)` / `allow(...)` (`from..to`) contains
/// `clippy::too_many_arguments` or `too_many_arguments`.
fn list_has_too_many_args(view: &View<'_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly past each comma-separated entry.
    while k < to {
        let entry_end = first_comma(view, k, to).unwrap_or(to);
        if is_too_many_args_entry(view, k, entry_end) {
            return true;
        }
        k = if entry_end < to { entry_end + 1 } else { to };
    }
    false
}

/// Matches exactly `too_many_arguments` or `clippy::too_many_arguments` (never `reason = "..."`).
fn is_too_many_args_entry(view: &View<'_>, from: usize, to: usize) -> bool {
    match to.saturating_sub(from) {
        1 => view.is_ident(from, "too_many_arguments"),
        4 => {
            view.is_ident(from, "clippy")
                && view.colons(from + 1)
                && view.is_ident(from + 3, "too_many_arguments")
        }
        _ => false,
    }
}

/// Returns `true` if the `cfg_attr` predicate `from..to` is `test`.
fn pred_is_test(view: &View<'_>, from: usize, to: usize) -> bool {
    to == from + 1 && view.is_ident(from, "test")
}

/// Returns `true` if consecutive outer attributes starting at `from` include `#[test]`,
/// `#[...::test]`, or `#[cfg(test)]`.
fn followed_by_test_attr(view: &View<'_>, mut k: usize) -> bool {
    let n = view.len();
    // Bounded: advances `k` strictly past each outer attribute.
    while k + 1 < n && view.punct(k, b'#') && view.punct(k + 1, b'[') {
        let Some(close) = view.closing(k + 1) else { break };
        if is_test_attr_body(view, k + 2, close) {
            return true;
        }
        k = close + 1;
    }
    false
}

/// Checks whether the tokens inside `#[...]` (`from..to`) are `test`, `...::test`, or `cfg(test)`.
fn is_test_attr_body(view: &View<'_>, from: usize, to: usize) -> bool {
    if from >= to {
        return false;
    }
    if view.is_ident(from, "cfg")
        && from + 1 < to
        && view.punct(from + 1, b'(')
        && let Some(close) = view.closing(from + 1)
        && close < to
    {
        return pred_is_test(view, from + 2, close);
    }
    // `test` or `foo::bar::test` (optionally followed by `(...)`, e.g. `#[blaze_sim::test]`).
    let mut k = from;
    let mut last_ident = None;
    // Bounded: advances `k` strictly forward.
    while k < to {
        if let Some(id) = view.ident(k) {
            last_ident = Some(id);
            k += 1;
            if k + 1 < to && view.colons(k) {
                k += 2;
                continue;
            }
            break;
        }
        return false;
    }
    last_ident == Some("test") && (k == to || view.punct(k, b'('))
}

/// First top-level `,` in `from..to` outside balanced brackets.
fn first_comma(view: &View<'_>, from: usize, to: usize) -> Option<usize> {
    let mut k = from;
    // Bounded: each turn advances `k` strictly forward.
    while k < to {
        if view.punct(k, b',') {
            return Some(k);
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            let close = view.closing(k)?;
            if close >= to {
                return None;
            }
            k = close;
        }
        k += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, Template, TestBits};

    const R: Rule = Rule::NoExpectTooManyArgs;

    #[test]
    fn registration_and_metadata() {
        assert_eq!(R.name(), "no-expect-too-many-args");
        assert_eq!(Rule::from_lint("no_expect_too_many_args"), Some(R));
        assert_eq!(Template::NoExpectTooManyArgs.rule(), R);
    }

    #[test]
    fn flags_expect_and_allow_too_many_arguments_variants() {
        assert_eq!(
            found(R, "#[expect(clippy::too_many_arguments)]\nfn f(a: u8) {}", FILE),
            [("expect-too-many-args", "#[expect(clippy::too_many_arguments)]")]
        );
        assert_eq!(
            kinds(
                R,
                "#[expect(clippy::too_many_arguments, reason = \"wire encoder\")]\nfn f() {}"
            ),
            ["expect-too-many-args"]
        );
        assert_eq!(
            kinds(R, "#[allow(clippy::too_many_arguments)]\nfn f() {}"),
            ["expect-too-many-args"]
        );
        assert_eq!(
            kinds(R, "#[expect(too_many_arguments)]\nfn f() {}"),
            ["expect-too-many-args"]
        );
        assert_eq!(
            kinds(R, "#[allow(dead_code, clippy::too_many_arguments)]\nfn f() {}"),
            ["expect-too-many-args"]
        );
        assert_eq!(
            kinds(R, "#![allow(clippy::too_many_arguments)]\nfn f() {}"),
            ["expect-too-many-args"]
        );
        assert_eq!(
            kinds(R, "#[cfg_attr(feature = \"x\", allow(clippy::too_many_arguments))]\nfn f() {}"),
            ["expect-too-many-args"]
        );
    }

    #[test]
    fn stays_silent_on_other_lints_enables_and_test_code() {
        none(
            R,
            &[
                "#[expect(clippy::type_complexity)]\nfn f() {}",
                "#[allow(dead_code)]\nfn f() {}",
                "#[deny(clippy::too_many_arguments)]\nfn f() {}",
                "#[warn(clippy::too_many_arguments)]\nfn f() {}",
                // Mentioning the string inside a reason for another lint must not fire.
                "#[expect(dead_code, reason = \"too_many_arguments\")]\nfn f() {}",
                // String literal mentioning the attribute must not fire.
                "const S: &str = \"#[expect(clippy::too_many_arguments)]\";",
                // `cfg_attr(test, ...)` is test-only.
                "#[cfg_attr(test, allow(clippy::too_many_arguments))]\nfn f() {}",
                // Inside `#[cfg(test)] mod tests`.
                "#[cfg(test)]\nmod tests {\n    #[expect(clippy::too_many_arguments)]\n    fn helper() {}\n}",
                // After `#[test]`.
                "#[test]\n#[expect(clippy::too_many_arguments)]\nfn t() {}",
                // Before `#[test]` on the same item.
                "#[expect(clippy::too_many_arguments)]\n#[test]\nfn t() {}",
                // Before `#[cfg(test)]` on the same item.
                "#[allow(clippy::too_many_arguments)]\n#[cfg(test)]\nfn helper() {}",
                // Before custom test attribute `#[blaze_sim::test]`.
                "#[expect(clippy::too_many_arguments)]\n#[blaze_sim::test]\nfn sim_t() {}",
            ],
        );

        let bad = "#[expect(clippy::too_many_arguments)]\nfn f() {}";
        assert!(found(R, bad, Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
