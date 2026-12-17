#![blaze::spelling_table = "integer, float, and fold method spellings checked by manual-fold-reduce"]
//! `manual-fold-reduce` (`blaze::manual_fold_reduce`): warns on imperative scalar
//! accumulator loops (`let mut acc = init; for x in xs { acc += ...; }` /
//! `acc = acc.max(...)` / `acc |= ...`), suggesting an ordered fold. A method name alone
//! cannot establish associativity, especially for signed saturating arithmetic.
//!
//! Carefully skips:
//! - ALL floating-point accumulators (`0.0`, `f32`, `f64`, `f16`, `f128`, float literals or float
//!   parameters), handled by `blaze::sequential_float_accum` so there are zero duplicate findings,
//! - boolean / `Option` search flags (`false`/`true`/`None`), handled by `manual_any_all_find`,
//! - collection builders (`Vec::new`, `String::new`, etc.), handled by `manual_map_filter_push`,
//! - indexed slice loops (`for i in 0..xs.len()` indexing by `i`), handled by `indexed_slice_loop`,
//! - recurrences referencing `acc` on the RHS (`acc += acc * x`), extra statements, `else`
//!   branches, and early exits (`return`, `break`, `continue`, `?`, `.await`),
//! - `for<'a>`, `for const`, `impl Trait for Type`, and nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::manual_fold_reduce)]` /
//!   `#[expect(blaze::manual_fold_reduce)]` / `#![allow(blaze::manual_fold_reduce)]`.

use crate::engine::K;
use crate::rules::func_scan::{
    Binding, find_stmt_semi, range_has_assignment, range_has_early_exit, range_mentions_ident,
};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualFoldReduce,
    template: Template::ManualFoldReduce,
    name: "manual-fold-reduce",
    lint: "manual_fold_reduce",
    version: 14,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "manual-fold-reduce",
        message: "imperative scalar accumulator loop: preserve evaluation order with \
                  `.iter().fold(init, |acc, x| ...)` \
                  (`#[allow(blaze::manual_fold_reduce)]` to silence)",
    }],
};

const MANUAL_FOLD_REDUCE: u8 = 0;

pub(super) const MAX_FLOAT_PARAMS: usize = 16;

const FLOAT_TYPES: [&str; 4] = ["f16", "f32", "f64", "f128"];
const INT_TYPES: [&str; 12] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];
const FOLD_METHODS: [&str; 9] = [
    "max",
    "min",
    "wrapping_add",
    "wrapping_mul",
    "saturating_add",
    "saturating_mul",
    "bitor",
    "bitand",
    "bitxor",
];

#[derive(Clone, Copy)]
pub(super) struct FloatParam<'u> {
    name: &'u str,
    pub(super) fn_depth: usize,
}

impl<'u> FloatParam<'u> {
    pub(super) const EMPTY: FloatParam<'static> = FloatParam { name: "", fn_depth: 0 };
}

pub(super) fn check_for_loop(
    view: &View<'_, '_>,
    sink: &mut Sink<'_, '_>,
    accs: &[Binding<'_, ()>],
    fn_depth: usize,
    for_idx: usize,
    body_open: usize,
    body_close: usize,
) {
    for acc in accs {
        if acc.fn_depth != fn_depth {
            continue;
        }
        if range_mentions_ident(view, for_idx + 1, body_open, acc.name) {
            continue;
        }
        let matched = matches_fold_stmt(view, body_open + 1, body_close, acc.name)
            || matches_if_fold_stmt(view, body_open + 1, body_close, acc.name);
        if !matched {
            continue;
        }
        if range_has_float_hint(view, body_open + 1, body_close) {
            return;
        }
        if is_locally_allowed(view, acc.let_idx, "manual_fold_reduce")
            || is_locally_allowed(view, for_idx, "manual_fold_reduce")
        {
            return;
        }
        sink.report(view.span(for_idx, body_open - 1), MANUAL_FOLD_REDUCE);
        return;
    }
}

/// Records any parameter `<name>: <ty>` whose type mentions `f16`/`f32`/`f64`/`f128`.
pub(super) fn collect_float_params<'u>(
    view: &View<'u, '_>,
    from: usize,
    to: usize,
    target_fn_depth: usize,
    out: &mut [FloatParam<'u>; MAX_FLOAT_PARAMS],
    out_len: &mut usize,
) {
    let Some(open) = from.checked_sub(1) else { return };
    super::parallel_maps::for_each_fn_param_type(view, open, to, |start, end| {
        let Some(name_idx) = start.checked_sub(2) else { return };
        let Some(name) = view.ident(name_idx) else { return };
        let Some(slot) = out.get_mut(*out_len) else { return };
        if range_has_float_hint(view, start, end) {
            *slot = FloatParam { name, fn_depth: target_fn_depth };
            *out_len += 1;
        }
    });
}

/// Recognizes a non-float scalar initializer, including its type annotation when present.
pub(super) fn is_non_float_scalar_initializer(
    view: &View<'_, '_>,
    annotation: usize,
    eq: usize,
    float_params: &[FloatParam<'_>],
    fn_depth: usize,
) -> bool {
    if range_has_float_hint(view, annotation, eq) {
        return false;
    }
    let init_from = eq + 1;
    // Form 1: optional unary `-` + integer literal (`0`, `1usize`, `-1i64`).
    let int_idx = if view.punct(init_from, b'-') { init_from + 1 } else { init_from };
    if view.kind(int_idx) == Some(K::Int) && view.punct(int_idx + 1, b';') {
        return true;
    }
    // Form 2: `<int_ty>::MIN` or `<int_ty>::MAX`.
    let Some(id) = view.ident(init_from) else { return false };
    if INT_TYPES.contains(&id)
        && view.colons(init_from + 1)
        && matches!(view.ident(init_from + 3), Some("MIN" | "MAX"))
        && view.punct(init_from + 4, b';')
    {
        return true;
    }
    // Form 3: simple identifier initializer (not bool/Option literal and not a float fn param).
    if view.punct(init_from + 1, b';')
        && !matches!(id, "true" | "false" | "None" | "f16" | "f32" | "f64" | "f128")
    {
        return !float_params.iter().any(|p| p.fn_depth == fn_depth && p.name == id);
    }
    false
}

/// True when `from..to` (skipping nested items and attributes) contains a float literal (`K::Float`)
/// or a float primitive type spelling (`f16`, `f32`, `f64`, `f128`).
fn range_has_float_hint(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let mut k = from;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(to);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if !tok.in_attr() {
            if tok.k == K::Float {
                return true;
            }
            if tok.k == K::Ident && !tok.after_dot() && FLOAT_TYPES.contains(&view.str_at(k)) {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// Matches a single pure fold update statement across `from..to`:
/// - `<acc> += <rhs>[;]` (or `*=`, `|=`, `&=`, `^=`)
/// - `<acc> = <acc>.<fold_method>(<arg>)[;]`
fn matches_fold_stmt(view: &View<'_, '_>, from: usize, to: usize, acc: &str) -> bool {
    if from + 3 >= to || !view.is_ident(from, acc) {
        return false;
    }
    // Strip optional trailing `;`.
    let stmt_end = if to > from && view.punct(to - 1, b';') { to - 1 } else { to };
    // Ensure there are no extra `;` inside the statement at depth 0.
    if find_stmt_semi(view, from, stmt_end).is_some() {
        return false;
    }

    // Form A: `<acc> (+=|*=||=|&=|^=) <rhs>`.
    if from + 3 < stmt_end
        && (view.pair(from + 1, b'+', b'=')
            || view.pair(from + 1, b'*', b'=')
            || view.pair(from + 1, b'|', b'=')
            || view.pair(from + 1, b'&', b'=')
            || view.pair(from + 1, b'^', b'='))
    {
        let rhs_from = from + 3;
        return !range_has_early_exit(view, rhs_from, stmt_end)
            && !range_has_assignment(view, rhs_from, stmt_end)
            && !range_mentions_ident(view, rhs_from, stmt_end, acc);
    }

    // Form B: `<acc> = <acc>.<method>(<arg>)`.
    if from + 7 < stmt_end
        && view.punct(from + 1, b'=')
        && !view.pair(from + 1, b'=', b'=')
        && !view.pair(from + 1, b'=', b'>')
        && view.is_ident(from + 2, acc)
        && view.punct(from + 3, b'.')
        && view.ident(from + 4).is_some_and(|method| FOLD_METHODS.contains(&method))
        && view.punct(from + 5, b'(')
    {
        let Some(close) = view.closing(from + 5) else { return false };
        return close + 1 == stmt_end
            && close > from + 6
            && !range_has_early_exit(view, from + 6, close)
            && !range_has_assignment(view, from + 6, close)
            && !range_mentions_ident(view, from + 6, close, acc);
    }

    false
}

/// Matches `from..to` consisting solely of `if <pure_cond> { <fold_stmt> }[;]` (no `else`).
fn matches_if_fold_stmt(view: &View<'_, '_>, from: usize, to: usize, acc: &str) -> bool {
    if view.is_ident(from + 1, "let") {
        return false;
    }
    let Some((_, _, then_open, then_close)) = super::manual_any_all_find::match_sole_if_no_else(view, from, to)
    else { return false };
    if range_has_early_exit(view, from + 1, then_open)
        || range_has_assignment(view, from + 1, then_open)
        || range_mentions_ident(view, from + 1, then_open, acc)
    {
        return false;
    }
    matches_fold_stmt(view, then_open + 1, then_close, acc)
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::ManualFoldReduce;

    #[test]
    fn annotated_float_seed_and_comptime_are_excluded() {
        assert_eq!(found(R,
            "fn f(seed: u64) using alloc: Alloc<'_> { let mut n = seed; for x in xs { n += x |> size; } }",
            FILE), [("manual-fold-reduce", "for x in xs")]);
        none(R, &[
            "fn f(#[hint] seed: f32) using alloc: Alloc<'_> { let mut n = seed; for x in xs { n += x; } }",
            "pub comptime fn f() -> type { let mut n = 0; for x in xs { n += x; } Array<n> }",
        ]);
    }

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "manual-fold-reduce");
        assert!(Rule::from_name("manual-fold-reduce") == Some(R));
        assert!(R.lint() == Some("manual_fold_reduce"));
        assert!(Rule::from_lint("manual_fold_reduce") == Some(R));
        assert!(Template::ManualFoldReduce.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::manual_fold_reduce)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_integer_accumulator_loops() {
        assert!(
            found(
                R,
                "fn sum(xs: &[u64]) -> u64 { let mut acc = 0; for &x in xs { acc += x; } acc }",
                FILE,
            ) == [("manual-fold-reduce", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn max_val(xs: &[i32]) -> i32 { let mut best = i32::MIN; for &x in xs { best = best.max(x); } best }",
                FILE,
            ) == [("manual-fold-reduce", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn mask_all(xs: &[u32]) -> u32 { let mut bits = 0u32; for &x in xs { bits |= x; } bits }",
                FILE,
            ) == [("manual-fold-reduce", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn sum_pos(xs: &[i64], init: i64) -> i64 { let mut acc = init; for &x in xs { if x > 0 { acc += x; } } acc }",
                FILE,
            ) == [("manual-fold-reduce", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn prod(xs: &[u64]) -> u64 { let mut acc = 1u64; for &x in xs { acc = acc.wrapping_mul(x); } acc }",
                FILE,
            ) == [("manual-fold-reduce", "for &x in xs")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn sum(xs: &[u64]) -> u64 { let mut acc = 0; for &x in xs { acc += x; } acc }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains(".iter().fold("), "msg: {}", msg.as_str());
    }

    #[test]
    fn signed_saturation_requires_an_ordered_fold() {
        let alloc = blaze_own::testing::heap().alloc();
        let only = RuleSet::only(&[R]);
        for text in [
            "fn f(xs: &[i8]) { let mut a = 0i8; for &x in xs { a = a.saturating_add(x); } }",
            "fn f(xs: &[i8]) { let mut a = 1i8; for &x in xs { if x != 0 { a = a.saturating_mul(x); } } }",
        ] {
            let mut out = Findings::new_in(alloc);
            assert!(lint(&only, &Unit { text, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
            let [finding] = out.list.as_slice() else { panic!("expected one fold for {text}") };
            let msg = message(&only, text, &out, finding);
            assert!(msg.as_str().contains(".iter().fold("));
            assert!(!msg.as_str().contains("`reduce`"));
        }
    }

    #[test]
    fn skips_floats_recurrences_strings_indexed_loops_allows_and_tests() {
        none(
            R,
            &[
                // Floats are handled exclusively by `sequential_float_accum` (zero overlap!).
                "fn sum_f32(xs: &[f32]) -> f32 { let mut acc = 0.0; for &x in xs { acc += x; } acc }",
                "fn sum_f64(xs: &[f64]) -> f64 { let mut acc: f64 = 0.0_f64; for &x in xs { acc += x; } acc }",
                "fn sum_f32_init(xs: &[f32], init: f32) -> f32 { let mut acc = init; for &x in xs { acc += x; } acc }",
                "fn max_f32(xs: &[f32]) -> f32 { let mut acc = f32::NEG_INFINITY; for &x in xs { acc = acc.max(x); } acc }",
                "fn scale_f32(xs: &[f32], init: f32) -> f32 { let mut acc = init; for &x in xs { acc += x * 0.5; } acc }",
                // String / Vec builders are not scalar folds.
                "fn concat(xs: &[&str]) -> String { let mut s = String::new(); for x in xs { s += x; } s }",
                // Self-referential recurrence (`acc` on RHS).
                "fn hash(xs: &[u64]) -> u64 { let mut h = 0u64; for &x in xs { h += h * 31 + x; } h }",
                // Multi-statement or early-exit loops.
                "fn capped(xs: &[u64]) -> u64 { let mut acc = 0; for &x in xs { acc += x; if acc > 100 { break; } } acc }",
                "fn fallible(xs: &[&str]) -> Result<u64, E> { let mut acc = 0; for s in xs { acc += parse(s)?; } Ok(acc) }",
                // Indexed slice loop handled by `indexed_slice_loop` (zero overlap).
                "fn idx_sum(xs: &[u64]) -> u64 { let mut acc = 0; for i in 0..xs.len() { acc += xs[i]; } acc }",
                // Local/crate allows.
                "#[allow(blaze::manual_fold_reduce)]\nfn sum(xs: &[u64]) -> u64 { let mut acc = 0; for &x in xs { acc += x; } acc }",
                "fn sum(xs: &[u64]) -> u64 { #[expect(blaze::manual_fold_reduce)] let mut acc = 0; for &x in xs { acc += x; } acc }",
                "fn sum(xs: &[u64]) -> u64 { let mut acc = 0; #[allow(blaze::manual_fold_reduce)] for &x in xs { acc += x; } acc }",
                "#![allow(blaze::manual_fold_reduce)]\nfn sum(xs: &[u64]) -> u64 { let mut acc = 0; for &x in xs { acc += x; } acc }",
                // Test code exempt.
                "#[test]\nfn t() { let mut acc = 0; for x in [1, 2, 3] { acc += x; } assert_eq!(acc, 6); }",
                // Malformed input never panics.
                "fn broken(xs: &[u64]) { let mut acc = 0; for &x in xs { acc +=",
            ],
        );

        assert!(
            found(
                R,
                "fn sum(xs: &[u64]) -> u64 { let mut acc = 0; for &x in xs { acc += x; } acc }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
