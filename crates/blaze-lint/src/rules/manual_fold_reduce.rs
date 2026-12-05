#![blaze::spelling_table = "integer, float, and monoid method spellings checked by manual-fold-reduce"]
//! `manual-fold-reduce` (`blaze::manual_fold_reduce`): warns on imperative scalar/monoid
//! accumulator loops (`let mut acc = init; for x in xs { acc += ...; }` /
//! `acc = acc.max(...)` / `acc |= ...`), suggesting `.iter().fold(...)` / `.sum()` / associative
//! `reduce`.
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
    find_for_in_kw, find_stmt_semi, is_for_loop_start, is_indexed_len_loop, parse_let_binding_name,
    range_has_assignment, range_has_early_exit, range_mentions_ident, skip_let_type_to_eq,
};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_fn_parts, find_loop_body_open, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualFoldReduce,
    template: Template::ManualFoldReduce,
    name: "manual-fold-reduce",
    lint: "manual_fold_reduce",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "manual-fold-reduce",
        message: "imperative scalar/monoid accumulator loop: replace with `.iter().fold(init, |acc, x| ...)` / \
                  `.sum()` / associative `reduce` to expose reduction semantics for vectorization \
                  (`#[allow(blaze::manual_fold_reduce)]` to silence)",
    }],
    check,
};

const MANUAL_FOLD_REDUCE: u8 = 0;

const MAX_ACCS: usize = 32;
const MAX_FN_DEPTH: usize = 32;
const MAX_FLOAT_PARAMS: usize = 16;

const FLOAT_TYPES: [&str; 4] = ["f16", "f32", "f64", "f128"];
const INT_TYPES: [&str; 12] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];
const MONOID_METHODS: [&str; 9] = [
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
struct AccVar<'u> {
    name: &'u str,
    let_idx: usize,
    block_depth: usize,
    fn_depth: usize,
}

impl<'u> AccVar<'u> {
    const EMPTY: AccVar<'static> = AccVar { name: "", let_idx: 0, block_depth: 0, fn_depth: 0 };
}

#[derive(Clone, Copy)]
struct FloatParam<'u> {
    name: &'u str,
    fn_depth: usize,
}

impl<'u> FloatParam<'u> {
    const EMPTY: FloatParam<'static> = FloatParam { name: "", fn_depth: 0 };
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut accs = [AccVar::EMPTY; MAX_ACCS];
    let mut accs_len = 0usize;
    let mut float_params = [FloatParam::EMPTY; MAX_FLOAT_PARAMS];
    let mut float_params_len = 0usize;
    let mut fn_depths = [0usize; MAX_FN_DEPTH];
    let mut fn_depth = 0usize;
    let mut block_depth = 0usize;
    let mut pending_item = false;
    let mut item_group = 0u32;

    let mut i = 0usize;
    // Bounded: advances `i` by 1 each iteration up to `len`.
    while i < len {
        let Some(tok) = view.tok(i) else { break };
        if tok.in_attr() {
            i += 1;
            continue;
        }
        match tok.k {
            K::P(b'(' | b'[') => {
                if pending_item {
                    item_group = item_group.saturating_add(1);
                }
            }
            K::P(b')' | b']') => {
                if pending_item {
                    item_group = item_group.saturating_sub(1);
                }
            }
            K::P(b';') => {
                if pending_item && item_group == 0 {
                    pending_item = false;
                }
            }
            K::P(b'{') => {
                if pending_item && item_group == 0 {
                    if i > 0 && view.is_ident(i - 1, "const") {
                        block_depth += 1;
                    } else {
                        pending_item = false;
                        block_depth += 1;
                        if fn_depth < MAX_FN_DEPTH {
                            fn_depths[fn_depth] = block_depth;
                            fn_depth += 1;
                        }
                    }
                } else {
                    block_depth += 1;
                }
            }
            K::P(b'}') => {
                let mut a = 0;
                // Bounded: at most `MAX_ACCS` entries.
                while a < accs_len {
                    if accs[a].block_depth >= block_depth {
                        accs[a] = accs[accs_len - 1];
                        accs_len -= 1;
                    } else {
                        a += 1;
                    }
                }
                if fn_depth > 0 && fn_depths[fn_depth - 1] == block_depth {
                    let mut p = 0;
                    // Bounded: at most `MAX_FLOAT_PARAMS` entries.
                    while p < float_params_len {
                        if float_params[p].fn_depth >= fn_depth {
                            float_params[p] = float_params[float_params_len - 1];
                            float_params_len -= 1;
                        } else {
                            p += 1;
                        }
                    }
                    fn_depth -= 1;
                }
                block_depth = block_depth.saturating_sub(1);
            }
            K::Ident if !tok.after_dot() && !tok.after_colons() => match view.str_at(i) {
                "fn" if view.ident(i + 1).is_some() => {
                    pending_item = true;
                    item_group = 0;
                    if let Some((params_open, params_close, _, _)) = find_fn_parts(view, i) {
                        let next_fn_depth = fn_depth + 1;
                        collect_float_params(
                            view,
                            params_open + 1,
                            params_close,
                            next_fn_depth,
                            &mut float_params,
                            &mut float_params_len,
                        );
                    }
                }
                "impl" | "trait" | "mod" => {
                    pending_item = true;
                    item_group = 0;
                }
                "let" => {
                    if let Some(name) =
                        parse_non_float_scalar_let(view, i, &float_params[..float_params_len], fn_depth)
                    {
                        let mut updated = false;
                        let mut a = 0;
                        // Bounded: at most `MAX_ACCS` entries.
                        while a < accs_len {
                            if accs[a].fn_depth == fn_depth && accs[a].name == name {
                                accs[a] = AccVar { name, let_idx: i, block_depth, fn_depth };
                                updated = true;
                                break;
                            }
                            a += 1;
                        }
                        if !updated && accs_len < MAX_ACCS {
                            accs[accs_len] = AccVar { name, let_idx: i, block_depth, fn_depth };
                            accs_len += 1;
                        }
                    } else if let Some(shadowed) = parse_let_binding_name(view, i) {
                        let mut a = 0;
                        // Bounded: at most `MAX_ACCS` entries.
                        while a < accs_len {
                            if accs[a].fn_depth == fn_depth && accs[a].name == shadowed {
                                accs[a] = accs[accs_len - 1];
                                accs_len -= 1;
                            } else {
                                a += 1;
                            }
                        }
                    }
                }
                "for" if is_for_loop_start(view, i) => {
                    if accs_len > 0
                        && let Some(body_open) = find_loop_body_open(view, i + 1)
                        && let Some(body_close) = view.closing(body_open)
                        && find_for_in_kw(view, i, body_open).is_some()
                        && !is_indexed_len_loop(view, i, body_open, body_close)
                        && !range_has_float_hint(view, body_open + 1, body_close)
                    {
                        check_for_loop(view, sink, &accs[..accs_len], fn_depth, i, body_open, body_close);
                    }
                }
                _ => {}
            },
            _ => {}
        }
        i += 1;
    }
}

fn check_for_loop(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    accs: &[AccVar<'_>],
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
        let matched = matches_monoid_stmt(view, body_open + 1, body_close, acc.name)
            || matches_if_monoid_stmt(view, body_open + 1, body_close, acc.name);
        if !matched {
            continue;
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
fn collect_float_params<'u>(
    view: &View<'u>,
    from: usize,
    to: usize,
    target_fn_depth: usize,
    out: &mut [FloatParam<'u>; MAX_FLOAT_PARAMS],
    out_len: &mut usize,
) {
    let mut cur = from;
    // Bounded: advances `cur` strictly forward up to `to`.
    while cur < to {
        // Find top-level comma terminating this parameter.
        let mut end = cur;
        // Bounded: scans to `,` or `to`.
        while end < to {
            if let Some(tok) = view.tok(end) {
                match tok.k {
                    K::P(b'(' | b'[' | b'{') => {
                        let Some(close) = view.closing(end) else { return };
                        end = (close + 1).min(to);
                        continue;
                    }
                    K::P(b',') => break,
                    _ => {}
                }
            }
            end += 1;
        }
        let name_idx = if view.is_ident(cur, "mut") { cur + 1 } else { cur };
        if name_idx + 2 < end
            && let Some(name) = view.ident(name_idx)
            && view.punct(name_idx + 1, b':')
            && !view.colons(name_idx + 1)
            && range_has_float_hint(view, name_idx + 2, end)
            && *out_len < MAX_FLOAT_PARAMS
        {
            out[*out_len] = FloatParam { name, fn_depth: target_fn_depth };
            *out_len += 1;
        }
        cur = end + 1;
    }
}

/// Matches `let mut <name> [: <non_float_ty>] = <non_float_scalar_init>;`.
fn parse_non_float_scalar_let<'u>(
    view: &View<'u>,
    let_idx: usize,
    float_params: &[FloatParam<'_>],
    fn_depth: usize,
) -> Option<&'u str> {
    if !view.is_ident(let_idx + 1, "mut") {
        return None;
    }
    let name = view.ident(let_idx + 2)?;
    if name == "_" {
        return None;
    }
    let eq = skip_let_type_to_eq(view, let_idx + 3)?;
    // Reject float type annotations (`: f32`, `: f64`, etc.).
    if range_has_float_hint(view, let_idx + 3, eq) {
        return None;
    }
    let semi = find_stmt_semi(view, eq + 1, view.len())?;
    let init_from = eq + 1;
    if init_from >= semi || range_has_float_hint(view, init_from, semi) {
        return None;
    }
    // Form 1: optional unary `-` + integer literal (`0`, `1usize`, `-1i64`).
    let int_idx = if view.punct(init_from, b'-') { init_from + 1 } else { init_from };
    if int_idx + 1 == semi && view.kind(int_idx) == Some(K::Int) {
        return Some(name);
    }
    // Form 2: `<int_ty>::MIN` or `<int_ty>::MAX`.
    if init_from + 4 == semi
        && let Some(ty_name) = view.ident(init_from)
        && INT_TYPES.contains(&ty_name)
        && view.colons(init_from + 1)
        && matches!(view.ident(init_from + 3), Some("MIN" | "MAX"))
    {
        return Some(name);
    }
    // Form 3: simple identifier initializer (not bool/Option literal and not a float fn param).
    if init_from + 1 == semi
        && let Some(id) = view.ident(init_from)
        && !matches!(id, "true" | "false" | "None")
    {
        let is_float_param = float_params.iter().any(|p| p.fn_depth == fn_depth && p.name == id);
        if !is_float_param {
            return Some(name);
        }
    }
    None
}

/// True when `from..to` (skipping nested items and attributes) contains a float literal (`K::Float`)
/// or a float primitive type spelling (`f16`, `f32`, `f64`, `f128`).
fn range_has_float_hint(view: &View<'_>, from: usize, to: usize) -> bool {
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

/// Matches a single pure monoid update statement across `from..to`:
/// - `<acc> += <rhs>[;]` (or `*=`, `|=`, `&=`, `^=`)
/// - `<acc> = <acc>.<monoid_method>(<arg>)[;]`
fn matches_monoid_stmt(view: &View<'_>, from: usize, to: usize, acc: &str) -> bool {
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
        && let Some(method) = view.ident(from + 4)
        && MONOID_METHODS.contains(&method)
        && view.punct(from + 5, b'(')
        && let Some(close) = view.closing(from + 5)
        && close + 1 == stmt_end
        && close > from + 6
    {
        return !range_has_early_exit(view, from + 6, close)
            && !range_has_assignment(view, from + 6, close)
            && !range_mentions_ident(view, from + 6, close, acc);
    }

    false
}

/// Matches `from..to` consisting solely of `if <pure_cond> { <monoid_stmt> }[;]` (no `else`).
fn matches_if_monoid_stmt(view: &View<'_>, from: usize, to: usize, acc: &str) -> bool {
    if from >= to || !view.is_ident(from, "if") || view.is_ident(from + 1, "let") {
        return false;
    }
    let Some(then_open) = find_loop_body_open(view, from + 1) else {
        return false;
    };
    if then_open >= to {
        return false;
    }
    let Some(then_close) = view.closing(then_open) else {
        return false;
    };
    if then_close >= to {
        return false;
    }
    let mut after = then_close + 1;
    if after < to && view.punct(after, b';') {
        after += 1;
    }
    if after != to {
        return false;
    }
    if range_has_early_exit(view, from + 1, then_open)
        || range_has_assignment(view, from + 1, then_open)
        || range_mentions_ident(view, from + 1, then_open, acc)
    {
        return false;
    }
    matches_monoid_stmt(view, then_open + 1, then_close, acc)
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::ManualFoldReduce;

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
    fn flags_integer_and_monoid_accumulator_loops() {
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
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains(".iter().fold("), "msg: {}", msg.as_str());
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
