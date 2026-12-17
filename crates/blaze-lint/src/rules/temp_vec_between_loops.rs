#![blaze::spelling_table = "keyword spellings checked by temp-vec-between-loops"]
//! `temp-vec-between-loops` (`blaze::temp_vec_between_loops`): warns when a fresh temporary
//! `Vec`/`SVec` is populated in one `for` loop, immediately
//! consumed linearly by the next `for` loop in the same block, and never returned or referenced
//! afterward, suggesting fusing both passes into a single lazy iterator pipeline with zero
//! intermediate allocation (generalizing `blaze::collect_then_iter`).
//!
//! Carefully skips:
//! - vectors that are returned, indexed, sorted, deduped, reversed, or used anywhere after the
//!   second loop,
//! - vectors mutated or read between their declaration and the first loop,
//! - intervening statements (e.g. `tmp.sort();`, `tmp.dedup();`, `tmp.reverse();`) between the
//!   two loops,
//! - second loops using non-linear iteration (`.rev()`, `.windows(...)`, `.chunks(...)`) or
//!   indexing `tmp[...]` directly inside the second loop body,
//! - `for<'a>`, `for const`, `impl Trait for Type`, and nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::temp_vec_between_loops)]` /
//!   `#[expect(blaze::temp_vec_between_loops)]` / `#![allow(blaze::temp_vec_between_loops)]`.

use crate::rules::func_scan::{
    Binding, VecInitializer, is_pure_vec_populate_loop, matches_temp_vec_second_loop,
    range_mentions_ident,
};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::TempVecBetweenLoops,
    template: Template::TempVecBetweenLoops,
    name: "temp-vec-between-loops",
    lint: "temp_vec_between_loops",
    version: 14,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "temp-vec-between-loops",
        message: "temporary vector allocated in one `for` loop and immediately consumed by the next `for` loop: \
                  fuse both passes into a single lazy iterator pipeline with zero intermediate allocation \
                  (`#[allow(blaze::temp_vec_between_loops)]` to silence)",
    }],
};

const TEMP_VEC_BETWEEN_LOOPS: u8 = 0;

pub(super) fn check_first_loop(
    view: &View<'_, '_>,
    sink: &mut Sink<'_, '_>,
    vecs: &[Binding<'_, VecInitializer>],
    block_depth: usize,
    fn_depth: usize,
    for1_idx: usize,
    body1_open: usize,
    body1_close: usize,
) {
    for v in vecs {
        if v.fn_depth != fn_depth || v.block_depth != block_depth {
            continue;
        }
        if v.data.semi >= for1_idx || body1_close >= v.data.block_close {
            continue;
        }
        // Reject unrelated loops before looking back. Repeated loops sharing
        // one long setup must not rescan its entire prefix on every visit.
        if for1_idx - v.data.semi > 4096
            || !is_pure_vec_populate_loop(view, body1_open + 1, body1_close, v.name)
        {
            continue;
        }
        // `v` must not be touched between its declaration and loop 1, nor in loop 1's header.
        if range_mentions_ident(view, v.data.semi + 1, for1_idx, v.name)
            || range_mentions_ident(view, for1_idx + 1, body1_open, v.name)
        {
            continue;
        }
        let Some(for2_idx) = matches_temp_vec_second_loop(view, v.name, body1_close, v.data.block_close) else {
            continue;
        };
        if is_locally_allowed(view, v.let_idx, "temp_vec_between_loops")
            || is_locally_allowed(view, for1_idx, "temp_vec_between_loops")
            || is_locally_allowed(view, for2_idx, "temp_vec_between_loops")
        {
            return;
        }
        sink.report(view.span(v.let_idx, v.data.semi), TEMP_VEC_BETWEEN_LOOPS);
        return;
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::TempVecBetweenLoops;

    #[test]
    fn piped_push_operand_and_comptime_consumers() {
        assert_eq!(found(R,
            "fn f() { let mut v = Vec::new(); for x in xs { v.push(x |> map); } for y in v { emit(y); } }",
            FILE), [("temp-vec-between-loops", "let mut v = Vec::new();")]);
        none(R, &[
            "fn f() { let mut v = Vec::new(); for x in xs { v.push(x); } inline for y in v { emit(y); } }",
            "fn f() { comptime { let mut v = Vec::new(); for x in xs { v.push(x); } for y in v { emit(y); } } }",
        ]);
    }

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "temp-vec-between-loops");
        assert!(Rule::from_name("temp-vec-between-loops") == Some(R));
        assert!(R.lint() == Some("temp_vec_between_loops"));
        assert!(Rule::from_lint("temp_vec_between_loops") == Some(R));
        assert!(Template::TempVecBetweenLoops.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::temp_vec_between_loops)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_temp_vec_populated_then_immediately_iterated() {
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x * 2); } for y in tmp { consume(y); } }",
                FILE,
            ) == [("temp-vec-between-loops", "let mut tmp = Vec::new();")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> u32 using alloc: Alloc<'_> { let mut buf = Vec::new(); for &x in xs { if x > 0 { buf.push(x); } } let mut sum = 0; sum }",
                FILE,
            )
            .is_empty()
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) using alloc: Alloc<'_> { let mut buf = Vec::with_capacity(xs.len()); for &x in xs { if x > 0 { buf.push(x); } } for &y in &buf { emit(y); } }",
                FILE,
            ) == [("temp-vec-between-loops", "let mut buf = Vec::with_capacity(xs.len());")]
        );
        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { let mut tmp = vec![]; let k = 3; for &x in xs { tmp.push(x + k); } for y in tmp.into_iter() { emit(y); } }",
                FILE,
            ) == [("temp-vec-between-loops", "let mut tmp = vec![];")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for y in tmp { emit(y); } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains("lazy iterator pipeline"), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_returned_sorted_multi_use_non_linear_allows_and_tests() {
        none(
            R,
            &[
                // Returned after second loop (not temporary!).
                "fn f(xs: &[u32]) -> Vec<u32> { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for &y in &tmp { emit(y); } tmp }",
                // Used after second loop (multi-use!).
                "fn f(xs: &[u32]) -> usize { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for &y in &tmp { emit(y); } tmp.len() }",
                // Sorted between loops (materialization barrier!).
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } tmp.sort(); for y in tmp { emit(y); } }",
                // Reversed or windowed iteration needs materialized buffer.
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for y in tmp.iter().rev() { emit(y); } }",
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for w in tmp.windows(2) { emit(w); } }",
                // Second loop indexes `tmp` directly.
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for &y in &tmp { emit(y + tmp[0]); } }",
                // Mutated before loop 1.
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); tmp.push(0); for &x in xs { tmp.push(x); } for y in tmp { emit(y); } }",
                // Local/crate allows.
                "#[allow(blaze::temp_vec_between_loops)]\nfn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for y in tmp { emit(y); } }",
                "fn f(xs: &[u32]) { #[expect(blaze::temp_vec_between_loops)] let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for y in tmp { emit(y); } }",
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); #[allow(blaze::temp_vec_between_loops)] for &x in xs { tmp.push(x); } for y in tmp { emit(y); } }",
                "#![allow(blaze::temp_vec_between_loops)]\nfn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for y in tmp { emit(y); } }",
                // Test code exempt.
                "#[test]\nfn t() { let mut tmp = Vec::new(); for x in [1, 2] { tmp.push(x); } for y in tmp { assert!(y > 0); } }",
                // Malformed input never panics.
                "fn broken(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for y in tmp {",
            ],
        );

        assert!(
            found(
                R,
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x); } for y in tmp { emit(y); } }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
