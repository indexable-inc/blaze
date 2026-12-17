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
use crate::sequences::W_MIN;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ZipTruncating,
    template: Template::ZipTruncating,
    name: "zip-truncating",
    lint: "zip_truncating",
    version: 3,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "zip-truncating",
        message: "`.zip()` silently truncates on length mismatch. For slices, use \
                  `bstd::iter::zip_exact` or `try_zip_exact`. Use `zip_exact_mut_left` for a mutable \
                  left slice or `zip_exact_mut` for two mutable slices.",
    }],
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

/// Fused single-pass entry point for method and pipe calls to `zip`.
#[inline]
pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    if i == 0 || !view.punct(i + 1, b'(') {
        return;
    }
    let Some(close_paren) = view.closing(i + 1) else {
        return;
    };
    let pipe = view.after_pipe(i);
    let operator = if pipe { i - 2 } else { i - 1 };

    let following = if view.punct(close_paren + 1, b'.') {
        view.path_ident(close_paren + 2)
    } else if view.pair(close_paren + 1, b'|', b'>') {
        view.path_ident(close_paren + 3)
    } else {
        None
    };
    if following.is_some_and(|after| OPTION_METHODS_AFTER.contains(&after)) {
        return;
    }
    let mut start = i + 2;
    let mut end = if view.punct(close_paren - 1, b',') { close_paren - 1 } else { close_paren };
    // Either argument can be the pipe input. Truncation is symmetric.
    if pipe && start + 2 < end {
        if view.is_ident(start, "_") && view.punct(start + 1, b',') {
            start += 2;
        } else if view.punct(end - 2, b',') && view.is_ident(end - 1, "_") {
            end -= 2;
        }
    }
    if start >= end {
        return;
    }
    let receiver = operand(view, 0, operator);
    let arg = operand(view, start, end);
    if matches!(receiver, Operand::Intentional | Operand::Option)
        || matches!(arg, Operand::Intentional)
        || !(matches!(receiver, Operand::Iter) || matches!(arg, Operand::Iter))
    {
        return;
    }

    if is_locally_allowed(view, i, "zip_truncating") {
        return;
    }
    sink.report(view.span(operator, close_paren), ZIP_TRUNCATING);
}

#[derive(Clone, Copy)]
enum Operand {
    Iter,
    Option,
    Intentional,
    Unknown,
}

/// Follow only the outer chain. Each call jumps over its arguments via
/// match_pos, including closures and nested zips. A zip itself ends the
/// walk so successive zips never rescan the same chain.
fn operand(view: &View<'_, '_>, mut start: usize, mut end: usize) -> Operand {
    while start < end {
        let last = end - 1;
        if last > start && view.pair(last - 1, b'.', b'.') {
            return Operand::Intentional;
        }
        if view.punct(last, b']') {
            // Inspect just this slice's range, skipping nested calls and groups.
            let Some(open) = view.opening(last).filter(|&k| k >= start) else { break };
            let mut k = open + 1;
            let mut range = false;
            while k < last {
                range |= view.pair(k, b'.', b'.');
                if range && view.is_ident(k, "min") && view.punct(k + 1, b'(') {
                    return Operand::Intentional;
                }
                k = view.closing(k).unwrap_or(k) + 1;
            }
            if range && statement_has_min_truncation(view, open) {
                return Operand::Intentional;
            }
            return if range { Operand::Iter } else { Operand::Unknown };
        }
        let name = if view.punct(last, b')') {
            let Some(open) = view.opening(last).filter(|&k| k >= start) else { break };
            if open == start || matches!(view.ident(open - 1), Some("in" | "return" | "break" | "match"))
                || (view.path_ident(open - 1).is_none() && !view.punct(open - 1, b')'))
            {
                start = open + 1;
                end = last;
                continue;
            }
            open - 1
        } else if view.after_pipe(last) {
            // A bare pipeline stage invokes the callee without parentheses.
            last
        } else {
            break;
        };
        let Some(callee) = view.path_ident(name) else { break };
        let pipe = view.after_pipe(name);
        let method = pipe || view.tok(name).is_some_and(|tok| tok.after_dot());
        if callee == "min" {
            return Operand::Intentional;
        }
        if !method {
            return match callee {
                "repeat" | "repeat_with" => Operand::Intentional,
                "repeat_n" => Operand::Iter,
                "Some" => Operand::Option,
                _ => Operand::Unknown,
            };
        }
        let operator = name - 1 - usize::from(pipe);
        if ITER_PRODUCERS.contains(&callee) {
            if operator > start && view.punct(operator - 1, b']') && statement_has_min_truncation(view, operator) {
                return Operand::Intentional;
            }
            return Operand::Iter;
        }
        if OPTION_PRODUCERS.contains(&callee) {
            return Operand::Option;
        }
        if matches!(callee, "take" | "cycle") {
            return Operand::Intentional;
        }
        if matches!(callee, "map" | "filter" | "filter_map" | "flat_map" | "flatten" | "inspect"
            | "enumerate" | "rev" | "copied" | "cloned" | "skip" | "step_by" | "fuse" | "peekable")
            && operator > start
        {
            end = operator;
        } else {
            break;
        }
    }
    Operand::Unknown
}

/// True when the enclosing expression or the statement immediately preceding a slice explicitly
/// computes a minimum length via `.min(` or `min(a.len(), b.len())`.
fn statement_has_min_truncation(view: &View<'_, '_>, slice_at: usize) -> bool {
    // Walk back at most 48 tokens (stopping at `{` or second `;`) looking for `.min(` / `min(`.
    let floor = slice_at.saturating_sub(48);
    let mut semis = 0u8;
    let mut k = slice_at;
    // Bounded: at most 48 steps backward.
    while k > floor {
        k -= 1;
        // Skip call arguments, including closures on the other zip operand.
        // The callee remains visible for a length computed with min(...).
        if view.punct(k, b')') {
            let Some(open) = view.opening(k) else { break };
            if open > 0 && view.path_ident(open - 1).is_some() {
                k = open;
            }
            continue;
        }
        if view.punct(k, b'{') {
            break;
        }
        if view.punct(k, b';') {
            semis += 1;
            if semis >= 2 {
                break;
            }
        }
        if view.tok(k).is_some_and(|tok| tok.word() == W_MIN) && view.punct(k + 1, b'(') {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::ZipTruncating;

    #[test]
    fn piped_zip_preserves_explicit_truncation() {
        assert_eq!(found(R, "fn f() { a.iter() |> zip(b); }", FILE),
            [("zip-truncating", "|> zip(b)")]);
        assert_eq!(found(R, "fn f() { a |> iter |> copied |> zip(b); }", FILE),
            [("zip-truncating", "|> zip(b)")]);
        assert_eq!(found(R, "fn f() { a |> zip(b.iter(), _); }", FILE),
            [("zip-truncating", "|> zip(b.iter(), _)")]);
        none(R, &[
            "fn f() { a.iter() |> take(4) |> zip(b.iter()); }",
            "fn f() { a.iter() |> take(4) |> copied |> zip(b.iter()); }",
            "fn f() { let n = a.len().min(b.len()); a[..n] |> iter |> zip(b); }",
            "fn f() { a.iter() |> zip(_, 0..); }",
            "fn f() { a.first() |> zip(b.first()); }",
        ]);
    }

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
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains("zip_exact"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("try_zip_exact"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("zip_exact_mut_left"), "msg: {}", msg.as_str());
    }

    #[test]
    fn nested_calls_do_not_exempt_the_outer_zip() {
        assert!(found(R, "fn f() { a.iter().zip(b.iter().map(|x| x.min(4))); }", FILE)
            == [("zip-truncating", ".zip(b.iter().map(|x| x.min(4)))")]);
        assert!(found(R, "fn f() { a.iter().map(|x| x.min(4)).zip(b.iter()); }", FILE)
            == [("zip-truncating", ".zip(b.iter())")]);
        assert!(found(R, "fn f() { a.iter().map(|x| x.min(4)).zip(&b[..n]); }", FILE)
            == [("zip-truncating", ".zip(&b[..n])")]);
        assert!(found(R, "fn f() { a.iter().copied().zip(b); }", FILE)
            == [("zip-truncating", ".zip(b)")]);
        assert!(found(R, "fn f() { xs.zip(b.iter(),); }", FILE)
            == [("zip-truncating", ".zip(b.iter(),)")]);
        assert!(found(R, "fn f() { a.iter().zip(core::iter::repeat_n(0, n)); }", FILE)
            == [("zip-truncating", ".zip(core::iter::repeat_n(0, n))")]);
        none(R, &[
            "fn f() { a.iter().zip((0..),); }",
            "fn f() { for x in (0..).zip(b.iter()) {} }",
            "fn f() { a.iter().zip(&b[..a.len().min(b.len())]); }",
            "fn f() { a.iter().take(n).copied().zip(b.iter()); }",
        ]);
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_exact_zip_option_zip_and_intentional_truncation() {
        none(
            R,
            &[
                // Exact zip helpers: zero warnings.
                "fn f(a: &[u32], b: &[u32]) { for (x, y) in bstd::iter::zip_exact(a, b) {} }",
                "fn f(a: &[u32], b: &[u32]) { let _ = bstd::iter::try_zip_exact(a, b); }",
                "fn f(a: &mut [u32], b: &[u32]) { for (x, y) in bstd::iter::zip_exact_mut_left(a, b) {} }",
                "fn f(a: &mut [u32], b: &mut [u32]) { for (x, y) in bstd::iter::zip_exact_mut(a, b) {} }",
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
