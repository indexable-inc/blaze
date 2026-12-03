#![blaze::spelling_table = "iterator and option method names checked by the token-level zip-truncating lint"]
//! `zip-truncating` (`blaze::zip_truncating`): warns by default on `.zip(...)` chained on
//! `.iter()` / `.iter_mut()` / slices in non-test code (when not already using `zip_exact` /
//! `try_zip_exact` / `zip_exact_mut` or explicit `.min(` / `.take(` / infinite-iterator
//! truncation intent), recommending `bstd::iter::zip_exact` / `try_zip_exact` / `zip_exact_mut`.
//!
//! Dispatched directly from `Pass::on_word` on `W_ZIP` (`SAW_ZIP`), paying 0 ns on units without
//! `.zip`.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::zip_truncating)]` / `#[expect(blaze::zip_truncating)]` /
//! `#![allow(blaze::zip_truncating)]`.

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_INTO_ITER, W_ITER, W_ITER_MUT, W_MIN, W_ZIP};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ZipTruncating,
    template: Template::ZipTruncating,
    name: "zip-truncating",
    lint: "zip_truncating",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "zip-truncating",
        message: "`.zip()` silently truncates on length mismatch and checks min-length every \
                  iteration: prefer `bstd::iter::zip_exact` / `try_zip_exact` / `zip_exact_mut` \
                  (single upfront length check, zero silent truncation; \
                  `#[allow(blaze::zip_truncating)]` to silence)",
    }],
    check,
};

const ZIP_TRUNCATING: u8 = 0;

const ITER_PRODUCERS: [&str; 16] = [
    "iter",
    "iter_mut",
    "into_iter",
    "bytes",
    "chars",
    "keys",
    "values",
    "values_mut",
    "drain",
    "chunks",
    "chunks_exact",
    "rchunks",
    "rchunks_exact",
    "windows",
    "split",
    "lines",
];

const OPTION_METHODS_AFTER: [&str; 10] = [
    "is_some",
    "is_none",
    "is_some_and",
    "is_none_or",
    "unwrap_or",
    "unwrap_or_else",
    "map_or",
    "map_or_else",
    "ok_or",
    "ok_or_else",
];

const OPTION_PRODUCERS: [&str; 8] = ["get", "get_mut", "ok", "first", "last", "next", "find", "pop"];

/// Fused single-pass entry point called from `Pass::on_word` on `W_ZIP` when
/// `tok.after_dot() && !tok.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    if i == 0 || !view.punct(i + 1, b'(') {
        return;
    }
    let Some(close_paren) = view.closing(i + 1) else {
        return;
    };
    let dot = i - 1;

    // 1. Exclude `Option::zip` chains (`opt_a.zip(opt_b).is_none_or(...)`).
    if view.punct(close_paren + 1, b'.')
        && let Some(after) = view.ident(close_paren + 2)
        && OPTION_METHODS_AFTER.contains(&after)
    {
        return;
    }

    // 2. Determine whether receiver or argument is a slice/collection iterator.
    let recv_iter = receiver_is_iter(view, dot);
    let arg_iter = arg_is_iter(view, i + 2, close_paren);
    if !recv_iter && !arg_iter {
        return;
    }
    // If only `arg_iter` matched, guard against `Option::zip` on the receiver side.
    if !recv_iter && receiver_looks_like_option_or_infinite(view, dot) {
        return;
    }

    // 3. Exclude intentional truncation: `.take(...)`, `.min(...)`, `repeat(...)`, `0..`.
    if receiver_truncates(view, dot) || arg_is_infinite_or_truncating(view, i + 2, close_paren) {
        return;
    }
    if statement_has_min_truncation(view, i) {
        return;
    }

    if is_locally_allowed(view, i, "zip_truncating") {
        return;
    }
    sink.report(view.span(dot, close_paren), ZIP_TRUNCATING);
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        if let Some(tok) = view.tok(i)
            && tok.after_dot()
            && !tok.in_attr()
            && tok.word() == W_ZIP
        {
            check_at(view, sink, i);
        }
        i += 1;
    }
}

/// True when the expression ending at `dot - 1` is an iterator producer (`.iter()`, `.iter_mut()`,
/// `.into_iter()`, `.bytes()`, `.chars()`, ...) or a slice expression (`xs[..]` / `&xs[..]`).
fn receiver_is_iter(view: &View<'_>, dot: usize) -> bool {
    if dot == 0 {
        return false;
    }
    let prev = dot - 1;
    if view.punct(prev, b')')
        && let Some(open) = view.opening(prev)
        && open >= 2
        && view.tok(open - 1).is_some_and(|t| t.after_dot())
        && let Some(method) = view.ident(open - 1)
    {
        return ITER_PRODUCERS.contains(&method);
    }
    false
}

/// True when the expression ending at `dot - 1` is an `Option`-returning call or `repeat(...)`
/// / open-ended range `(0..)`.
fn receiver_looks_like_option_or_infinite(view: &View<'_>, dot: usize) -> bool {
    if dot == 0 {
        return true;
    }
    let prev = dot - 1;
    if view.punct(prev, b')')
        && let Some(open) = view.opening(prev)
    {
        if open >= 1
            && let Some(callee) = view.ident(open - 1)
        {
            if OPTION_PRODUCERS.contains(&callee)
                || matches!(callee, "Some" | "repeat" | "repeat_with" | "repeat_n")
            {
                return true;
            }
        }
        // `(0..).zip(b.iter())`
        if open + 2 <= prev && view.pair(prev - 2, b'.', b'.') {
            return true;
        }
    }
    false
}

/// True when the receiver chain ends in `.take(...)` or slices with `.min(`.
fn receiver_truncates(view: &View<'_>, dot: usize) -> bool {
    if dot == 0 {
        return false;
    }
    let prev = dot - 1;
    if view.punct(prev, b')')
        && let Some(open) = view.opening(prev)
        && open >= 2
        && view.tok(open - 1).is_some_and(|t| t.after_dot())
        && view.is_ident(open - 1, "take")
    {
        return true;
    }
    false
}

/// True when the `.zip(arg)` argument ends with `.iter()`, `.iter_mut()`, `.into_iter()`,
/// `.bytes()`, or `.chars()`.
fn arg_is_iter(view: &View<'_>, start: usize, close_paren: usize) -> bool {
    if close_paren <= start {
        return false;
    }
    let last = close_paren - 1;
    if view.punct(last, b')')
        && let Some(open) = view.opening(last)
        && open >= start + 2
        && let Some(tok) = view.tok(open - 1)
        && tok.after_dot()
    {
        if matches!(tok.word(), W_ITER | W_ITER_MUT | W_INTO_ITER) {
            return true;
        }
        if let Some(m) = view.ident(open - 1) {
            return ITER_PRODUCERS.contains(&m);
        }
    }
    false
}

/// True when the `.zip(arg)` argument is an open-ended range (`0..`, `1..`), `repeat(..)` /
/// `repeat_with(..)`, `.take(..)`, or contains `.min(`.
fn arg_is_infinite_or_truncating(view: &View<'_>, start: usize, close_paren: usize) -> bool {
    if close_paren <= start {
        return true;
    }
    // Open-ended range at top level: `0..`, `(0..)`, `idx..`
    let mut last = close_paren - 1;
    let mut first = start;
    while first < last && view.punct(first, b'(') && view.closing(first) == Some(last) {
        first += 1;
        last -= 1;
    }
    if last >= first + 1 && view.pair(last - 1, b'.', b'.') {
        return true;
    }
    let mut k = first;
    // Bounded: walks tokens inside `.zip(...)`.
    while k <= last {
        if let Some(tok) = view.tok(k) {
            if tok.word() == W_MIN && view.punct(k + 1, b'(') {
                return true;
            }
            if let Some(w) = view.ident(k) {
                if matches!(w, "repeat" | "repeat_with" | "repeat_n") && view.punct(k + 1, b'(') {
                    return true;
                }
                if w == "take" && tok.after_dot() && view.punct(k + 1, b'(') {
                    return true;
                }
            }
        }
        k += 1;
    }
    false
}

/// True when the enclosing expression or the statement immediately preceding `.zip(` explicitly
/// computes a minimum length via `.min(` or `min(a.len(), b.len())`.
fn statement_has_min_truncation(view: &View<'_>, zip_at: usize) -> bool {
    // Walk back at most 48 tokens (stopping at `{` or second `;`) looking for `.min(` / `min(`.
    let floor = zip_at.saturating_sub(48);
    let mut semis = 0u8;
    let mut k = zip_at;
    // Bounded: at most 48 steps backward.
    while k > floor {
        k -= 1;
        let Some(tok) = view.tok(k) else { break };
        match tok.k {
            crate::engine::K::P(b'{') => break,
            crate::engine::K::P(b';') => {
                semis += 1;
                if semis >= 2 {
                    break;
                }
            }
            crate::engine::K::Ident if tok.word() == W_MIN && view.punct(k + 1, b'(') => {
                return true;
            }
            _ => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::ZipTruncating;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "zip-truncating");
        assert!(Rule::from_name("zip-truncating") == Some(R));
        assert!(R.lint() == Some("zip_truncating"));
        assert!(Rule::from_lint("zip_truncating") == Some(R));
        assert!(Template::ZipTruncating.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::zip_truncating)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_truncating_zip_on_slice_and_collection_iterators() {
        assert!(
            found(R, "fn f(a: &[u32], b: &[u32]) { for (x, y) in a.iter().zip(b.iter()) {} }", FILE)
                == [("zip-truncating", ".zip(b.iter())")]
        );
        assert!(
            found(R, "fn f(a: &mut [u32], b: &[u32]) { for (x, y) in a.iter_mut().zip(b) { *x += *y; } }", FILE)
                == [("zip-truncating", ".zip(b)")]
        );
        assert!(
            found(R, "fn f(a: Vec<u32>, b: Vec<u32>) { for (x, y) in a.into_iter().zip(b.into_iter()) {} }", FILE)
                == [("zip-truncating", ".zip(b.into_iter())")]
        );
        assert!(
            found(R, "fn f(a: &str, b: &str) { for (x, y) in a.bytes().zip(b.bytes()) {} }", FILE)
                == [("zip-truncating", ".zip(b.bytes())")]
        );
        assert!(
            found(R, "fn f(a: &[u32], b: &[u32]) { for (x, y) in a.zip(b.iter()) {} }", FILE)
                == [("zip-truncating", ".zip(b.iter())")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(a: &[u32], b: &[u32]) { for (x, y) in a.iter().zip(b.iter()) {} }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("zip_exact"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("try_zip_exact"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("#[allow(blaze::zip_truncating)]"), "msg: {}", msg.as_str());
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_exact_zip_option_zip_and_intentional_truncation() {
        none(
            R,
            &[
                // Exact zip helpers: zero warnings.
                "fn f(a: &[u32], b: &[u32]) { for (x, y) in bstd::iter::zip_exact(a, b) {} }",
                "fn f(a: &[u32], b: &[u32]) { let _ = bstd::iter::try_zip_exact(a, b); }",
                "fn f(a: &mut [u32], b: &[u32]) { for (x, y) in bstd::iter::zip_exact_mut(a, b) {} }",
                // `Option::zip` is NOT iterator truncation.
                "fn f(a: Option<u32>, b: Option<u32>) -> Option<(u32, u32)> { a.zip(b) }",
                "fn f(a: &[u32], b: &[u32]) -> bool { a.get(0).zip(b.get(0)).is_none_or(|(x, y)| x == y) }",
                "fn f(a: &[u32], b: &[u32]) { let _ = a.first().zip(b.iter().next()); }",
                // Infinite / counter right-hand iterators: intentionally bounded by left side.
                "fn f(a: &[u32]) { for (x, i) in a.iter().zip(0..) {} }",
                "fn f(a: &[u32]) { for (x, y) in a.iter().zip(core::iter::repeat(0u32)) {} }",
                // Explicit `.min(` / `.take(` truncation intent.
                "fn f(a: &[u32], b: &[u32]) { let n = a.len().min(b.len()); for (x, y) in a[..n].iter().zip(&b[..n]) {} }",
                "fn f(a: &[u32], b: &[u32]) { for (x, y) in a.iter().take(4).zip(b.iter()) {} }",
                "fn f(a: &[u32], b: &[u32]) { for (x, y) in a.iter().zip(b.iter().take(4)) {} }",
                // Comments and strings never trigger.
                "const S: &str = \"a.iter().zip(b.iter())\";",
                // Scoped allows.
                "#[allow(blaze::zip_truncating)]\nfn f(a: &[u32], b: &[u32]) { for _ in a.iter().zip(b.iter()) {} }",
                "fn f(a: &[u32], b: &[u32]) { #[expect(blaze::zip_truncating, reason = \"prefix match\")] for _ in a.iter().zip(b.iter()) {} }",
                "#![allow(blaze::zip_truncating)]\nfn f(a: &[u32], b: &[u32]) { for _ in a.iter().zip(b.iter()) {} }",
                // Test code is exempt.
                "#[test]\nfn t() { let (a, b) = ([1], [2]); for _ in a.iter().zip(b.iter()) {} }",
                "#[cfg(test)]\nmod tests { fn h(a: &[u32], b: &[u32]) { for _ in a.iter().zip(b.iter()) {} } }",
            ],
        );

        let partial = "fn f(a: &[u32], b: &[u32]) { #[allow(blaze::zip_truncating)] let _ = a.iter().zip(b.iter()); let _ = b.iter().zip(a.iter()); }";
        assert!(found(R, partial, FILE) == [("zip-truncating", ".zip(a.iter())")]);
        assert!(found(R, "fn f(a: &[u32], b: &[u32]) { let _ = a.iter().zip(b.iter()); }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
