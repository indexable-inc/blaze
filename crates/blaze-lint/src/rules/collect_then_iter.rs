#![blaze::spelling_table = "deduplicating set/map container names skipped by the token-level collect-then-iter lint"]
//! `collect-then-iter` (`blaze::collect_then_iter`): warns by default on
//! `.collect::<...>().into_iter()` / `.collect().into_iter()` / `.collect::<...>().iter()` /
//! `.collect::<...>().iter_mut()`, where allocating a temporary collection only to immediately
//! iterate it wastes a heap allocation and copy.
//!
//! Carefully skips:
//! - deduplicating/sorting set or map targets (`.collect::<HashSet<_>>().into_iter()`,
//!   `.collect::<BTreeSet<_>>().into_iter()`, `.collect::<HashMap<_, _>>().into_iter()`, ...),
//! - fallible validation barriers (`.collect::<Result<Vec<_>, _>>()?.into_iter()`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::collect_then_iter)]` /
//!   `#[expect(blaze::collect_then_iter)]` / `#![allow(blaze::collect_then_iter)]`.
//!
//! Dispatched directly from `Pass::on_word` on `W_COLLECT` (`SAW_COLLECT`), paying 0 ns on units
//! without `.collect`.

use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_COLLECT, W_INTO_ITER, W_ITER, W_ITER_MUT};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::CollectThenIter,
    template: Template::CollectThenIter,
    name: "collect-then-iter",
    lint: "collect_then_iter",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "collect-then-iter",
        message: "`.collect()` allocates a temporary collection only to immediately iterate it: \
                  chain iterator adapters directly with zero allocation \
                  (`#[allow(blaze::collect_then_iter)]` to silence)",
    }],
    check,
};

const COLLECT_THEN_ITER: u8 = 0;

/// Target collection types whose `.collect::<T>()` performs semantic deduplication, sorting, or
/// fallible short-circuiting rather than a pure temporary buffer.
const SEMANTIC_COLLECT_TYPES: [&str; 18] = [
    "HashSet",
    "BTreeSet",
    "IndexSet",
    "ByHashSet",
    "FxHashSet",
    "AHashSet",
    "UnmanagedSet",
    "FrameSet",
    "HashMap",
    "BTreeMap",
    "IndexMap",
    "ByHash",
    "FxHashMap",
    "AHashMap",
    "UnmanagedMap",
    "FrameMap",
    "Result",
    "Option",
];

/// Fused single-pass entry point called from `Pass::on_word` on `W_COLLECT` when
/// `tok.after_dot() && !tok.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) {
    if i == 0 {
        return;
    }
    let dot = i - 1;
    let mut cur = i + 1;

    // Optional turbofish `::<Type>`: skip deduplicating/sorting sets/maps and `Result`/`Option`.
    if view.colons(cur) && view.punct(cur + 2, b'<') {
        let Some(gt) = matching_angle_close(view, cur + 2) else {
            return;
        };
        if turbofish_is_semantic(view, cur + 3, gt) {
            return;
        }
        cur = gt + 1;
    }

    // Must be `.collect()` (empty parens).
    if !view.punct(cur, b'(') || !view.punct(cur + 1, b')') {
        return;
    }
    let after_collect = cur + 2;

    // Immediately chained `.into_iter()` / `.iter()` / `.iter_mut()` (no `?` in between).
    if !view.punct(after_collect, b'.') {
        return;
    }
    let iter_tok = after_collect + 1;
    if !view
        .tok(iter_tok)
        .is_some_and(|t| matches!(t.word(), W_INTO_ITER | W_ITER | W_ITER_MUT))
    {
        return;
    }
    if !view.punct(iter_tok + 1, b'(') || !view.punct(iter_tok + 2, b')') {
        return;
    }
    if is_locally_allowed(view, i, "collect_then_iter") {
        return;
    }
    sink.report(view.span(dot, iter_tok + 2), COLLECT_THEN_ITER);
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        if let Some(tok) = view.tok(i)
            && tok.after_dot()
            && !tok.in_attr()
            && tok.word() == W_COLLECT
        {
            check_at(view, sink, i);
        }
        i += 1;
    }
}

/// Checks the outermost type name inside `::<...>` (stopping before nested `<...>`).
fn turbofish_is_semantic(view: &View<'_>, from: usize, gt: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` up to `gt` or nested `<`.
    while k < gt {
        if view.punct(k, b'<') || view.punct(k, b'(') || view.punct(k, b'[') {
            break;
        }
        if let Some(ident) = view.ident(k)
            && SEMANTIC_COLLECT_TYPES.contains(&ident)
        {
            return true;
        }
        k += 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::CollectThenIter;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "collect-then-iter");
        assert!(Rule::from_name("collect-then-iter") == Some(R));
        assert!(R.lint() == Some("collect_then_iter"));
        assert!(Rule::from_lint("collect_then_iter") == Some(R));
        assert!(Template::CollectThenIter.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::collect_then_iter)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_collect_immediately_followed_by_iter_or_into_iter() {
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs.iter().map(|x| x + 1).collect::<Vec<_>>().into_iter() {} }", FILE)
                == [("collect-then-iter", ".collect::<Vec<_>>().into_iter()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) -> usize { xs.iter().filter(|x| **x > 0).collect::<Vec<_>>().iter().count() }", FILE)
                == [("collect-then-iter", ".collect::<Vec<_>>().iter()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect().into_iter(); }", FILE)
                == [("collect-then-iter", ".collect().into_iter()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect::<std::vec::Vec<u32>>().iter_mut(); }", FILE)
                == [("collect-then-iter", ".collect::<std::vec::Vec<u32>>().iter_mut()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect().iter(); }", FILE)
                == [("collect-then-iter", ".collect().iter()")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) { let _ = xs.iter().collect::<Vec<_>>().into_iter(); }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("zero allocation"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("#[allow(blaze::collect_then_iter)]"), "msg: {}", msg.as_str());
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_valid_collects_sets_fallible_and_tests() {
        none(
            R,
            &[
                // Chained iterator adapters directly: zero warnings.
                "fn f(xs: &[u32]) -> usize { xs.iter().map(|x| x + 1).filter(|x| *x > 2).count() }",
                // Collecting into a variable (returned / sorted / indexed).
                "fn f(xs: &[u32]) -> Vec<u32> { let mut v: Vec<u32> = xs.iter().copied().collect(); v.sort(); v }",
                // Deduplicating / sorting via Set/Map is semantically meaningful.
                "fn f(xs: &[u32]) { for x in xs.iter().copied().collect::<HashSet<_>>().into_iter() {} }",
                "fn f(xs: &[u32]) { for x in xs.iter().copied().collect::<std::collections::BTreeSet<_>>().into_iter() {} }",
                "fn f(xs: &[(u32, u32)]) { for (k, v) in xs.iter().copied().collect::<HashMap<_, _>>().into_iter() {} }",
                // Fallible validation barrier via `?` before iterating.
                "fn f(xs: &[&str]) -> Result<(), E> { for x in xs.iter().map(|s| s.parse::<u32>()).collect::<Result<Vec<_>, _>>()?.into_iter() {} Ok(()) }",
                // Non-iterator methods on collected result.
                "fn f(xs: &[u32]) -> usize { xs.iter().collect::<Vec<_>>().len() }",
                // Comments and string literals never trigger.
                "const S: &str = \"xs.iter().collect::<Vec<_>>().into_iter()\";",
                // Scoped allows.
                "#[allow(blaze::collect_then_iter)]\nfn f(xs: &[u32]) { let _ = xs.iter().collect::<Vec<_>>().into_iter(); }",
                "fn f(xs: &[u32]) { #[expect(blaze::collect_then_iter, reason = \"borrow release\")] let _ = xs.iter().collect::<Vec<_>>().into_iter(); }",
                "#![allow(blaze::collect_then_iter)]\nfn f(xs: &[u32]) { let _ = xs.iter().collect().into_iter(); }",
                // Test code is exempt.
                "#[test]\nfn t() { let _ = [1, 2].iter().collect::<Vec<_>>().into_iter(); }",
                "#[cfg(test)]\nmod tests { fn h(xs: &[u32]) { let _ = xs.iter().collect().iter(); } }",
            ],
        );

        let partial = "fn f(xs: &[u32]) { #[allow(blaze::collect_then_iter)] let _ = xs.iter().collect().into_iter(); let _ = xs.iter().collect::<Vec<_>>().iter(); }";
        assert!(found(R, partial, FILE) == [("collect-then-iter", ".collect::<Vec<_>>().iter()")]);
        assert!(found(R, "fn f(xs: &[u32]) { let _ = xs.iter().collect().into_iter(); }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
