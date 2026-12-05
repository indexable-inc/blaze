#![blaze::spelling_table = "Vec push and control-flow spellings checked by manual-map-filter-push"]
//! `manual-map-filter-push` (`blaze::manual_map_filter_push`): warns on imperative
//! map-and-push or filter-and-push loops (`let mut out = Vec/AVec/FrameVec::new...; for x in xs {
//! [if p(x) {] out.push(f(x)); [}] }`), suggesting declarative `.iter().filter(...).map(...)
//! .collect_in(...)` / fused iterator pipelines.
//!
//! Carefully skips:
//! - temporary vectors immediately consumed by the next `for` loop (deferred to
//!   `blaze::temp_vec_between_loops` so users never receive contradictory advice),
//! - indexed slice loops (`for i in 0..xs.len()` indexing by `i`), handled by `indexed_slice_loop`,
//! - loops with `else` branches, extra statements, self-referential pushes (`out.push(out[...])`),
//!   early exits (`return`, `break`, `continue`, `?`, `.await`), or assignments,
//! - fallible `.try_push(...)` loops,
//! - `for<'a>`, `for const`, `impl Trait for Type`, and nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::manual_map_filter_push)]` /
//!   `#[expect(blaze::manual_map_filter_push)]` / `#![allow(blaze::manual_map_filter_push)]`.

use crate::engine::K;
use crate::rules::func_scan::{
    find_for_in_kw, find_stmt_semi, is_for_loop_start, is_indexed_len_loop, is_vec_ctor_expr,
    matches_temp_vec_second_loop, parse_let_binding_name, range_has_assignment,
    range_has_early_exit, range_mentions_ident, skip_let_type_to_eq,
};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualMapFilterPush,
    template: Template::ManualMapFilterPush,
    name: "manual-map-filter-push",
    lint: "manual_map_filter_push",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "manual-map-push",
            message: "imperative map-and-push loop: replace with `.iter().map(|...| ...).collect_in(...)` \
                      (or `.collect()`) to fuse iteration and avoid repeated growth checks \
                      (`#[allow(blaze::manual_map_filter_push)]` to silence)",
        },
        Kind {
            name: "manual-filter-map-push",
            message: "imperative filter-and-push loop: replace with `.iter().filter(|...| ...).map(|...| ...).collect_in(...)` \
                      (or `.filter_map(...)`) for a fused declarative pipeline \
                      (`#[allow(blaze::manual_map_filter_push)]` to silence)",
        },
    ],
    check,
};

const MANUAL_MAP_PUSH: u8 = 0;
const MANUAL_FILTER_MAP_PUSH: u8 = 1;

const MAX_VECS: usize = 32;
const MAX_FN_DEPTH: usize = 32;
const MAX_BLOCK_DEPTH: usize = 128;

#[derive(Clone, Copy)]
struct VecVar<'u> {
    name: &'u str,
    let_idx: usize,
    block_depth: usize,
    fn_depth: usize,
    block_close: usize,
}

impl<'u> VecVar<'u> {
    const EMPTY: VecVar<'static> =
        VecVar { name: "", let_idx: 0, block_depth: 0, fn_depth: 0, block_close: 0 };
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut vecs = [VecVar::EMPTY; MAX_VECS];
    let mut vecs_len = 0usize;
    let mut fn_depths = [0usize; MAX_FN_DEPTH];
    let mut fn_depth = 0usize;
    let mut block_closes = [len; MAX_BLOCK_DEPTH];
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
                let close = view.closing(i).unwrap_or(len);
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
                if block_depth < MAX_BLOCK_DEPTH {
                    block_closes[block_depth] = close;
                }
            }
            K::P(b'}') => {
                let mut a = 0;
                // Bounded: at most `MAX_VECS` entries.
                while a < vecs_len {
                    if vecs[a].block_depth >= block_depth {
                        vecs[a] = vecs[vecs_len - 1];
                        vecs_len -= 1;
                    } else {
                        a += 1;
                    }
                }
                if fn_depth > 0 && fn_depths[fn_depth - 1] == block_depth {
                    fn_depth -= 1;
                }
                block_depth = block_depth.saturating_sub(1);
            }
            K::Ident if !tok.after_dot() && !tok.after_colons() => match view.str_at(i) {
                "fn" if view.ident(i + 1).is_some() => {
                    pending_item = true;
                    item_group = 0;
                }
                "impl" | "trait" | "mod" => {
                    pending_item = true;
                    item_group = 0;
                }
                "let" => {
                    let cur_close = if block_depth < MAX_BLOCK_DEPTH { block_closes[block_depth] } else { len };
                    if let Some(name) = parse_vec_let(view, i, cur_close) {
                        let mut updated = false;
                        let mut a = 0;
                        // Bounded: at most `MAX_VECS` entries.
                        while a < vecs_len {
                            if vecs[a].fn_depth == fn_depth && vecs[a].name == name {
                                vecs[a] = VecVar { name, let_idx: i, block_depth, fn_depth, block_close: cur_close };
                                updated = true;
                                break;
                            }
                            a += 1;
                        }
                        if !updated && vecs_len < MAX_VECS {
                            vecs[vecs_len] = VecVar { name, let_idx: i, block_depth, fn_depth, block_close: cur_close };
                            vecs_len += 1;
                        }
                    } else if let Some(shadowed) = parse_let_binding_name(view, i) {
                        let mut a = 0;
                        // Bounded: at most `MAX_VECS` entries.
                        while a < vecs_len {
                            if vecs[a].fn_depth == fn_depth && vecs[a].name == shadowed {
                                vecs[a] = vecs[vecs_len - 1];
                                vecs_len -= 1;
                            } else {
                                a += 1;
                            }
                        }
                    }
                }
                "for" if is_for_loop_start(view, i) => {
                    if vecs_len > 0
                        && let Some(body_open) = find_loop_body_open(view, i + 1)
                        && let Some(body_close) = view.closing(body_open)
                        && find_for_in_kw(view, i, body_open).is_some()
                        && !is_indexed_len_loop(view, i, body_open, body_close)
                    {
                        check_for_loop(view, sink, &vecs[..vecs_len], block_depth, fn_depth, i, body_open, body_close);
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
    vecs: &[VecVar<'_>],
    block_depth: usize,
    fn_depth: usize,
    for_idx: usize,
    body_open: usize,
    body_close: usize,
) {
    for v in vecs {
        if v.fn_depth != fn_depth {
            continue;
        }
        if range_mentions_ident(view, for_idx + 1, body_open, v.name) {
            continue;
        }
        let kind = if matches_sole_push(view, body_open + 1, body_close, v.name) {
            MANUAL_MAP_PUSH
        } else if matches_sole_if_push(view, body_open + 1, body_close, v.name) {
            MANUAL_FILTER_MAP_PUSH
        } else {
            continue;
        };
        // Defer to `temp_vec_between_loops` when the very next statement is a `for` loop
        // linearly consuming `v.name` and `v.name` is never used afterward.
        if v.block_depth == block_depth
            && matches_temp_vec_second_loop(view, v.name, body_close, v.block_close).is_some()
        {
            return;
        }
        if is_locally_allowed(view, v.let_idx, "manual_map_filter_push")
            || is_locally_allowed(view, for_idx, "manual_map_filter_push")
        {
            return;
        }
        sink.report(view.span(for_idx, body_open - 1), kind);
        return;
    }
}

fn parse_vec_let<'u>(view: &View<'u>, let_idx: usize, limit: usize) -> Option<&'u str> {
    if !view.is_ident(let_idx + 1, "mut") {
        return None;
    }
    let name = view.ident(let_idx + 2)?;
    if name == "_" {
        return None;
    }
    let eq = skip_let_type_to_eq(view, let_idx + 3)?;
    let semi = find_stmt_semi(view, eq + 1, limit)?;
    if is_vec_ctor_expr(view, eq + 1, semi) { Some(name) } else { None }
}

/// Matches `from..to` consisting solely of `<name>.push(<pure_expr>)[;]`.
fn matches_sole_push(view: &View<'_>, from: usize, to: usize, name: &str) -> bool {
    if from + 4 >= to
        || !view.is_ident(from, name)
        || !view.punct(from + 1, b'.')
        || !view.is_ident(from + 2, "push")
        || !view.punct(from + 3, b'(')
    {
        return false;
    }
    let Some(close) = view.closing(from + 3) else {
        return false;
    };
    if close >= to || close <= from + 4 {
        return false;
    }
    let mut after = close + 1;
    if after < to && view.punct(after, b';') {
        after += 1;
    }
    if after != to {
        return false;
    }
    !range_has_early_exit(view, from + 4, close)
        && !range_has_assignment(view, from + 4, close)
        && !range_mentions_ident(view, from + 4, close, name)
}

/// Matches `from..to` consisting solely of `if <pure_cond> { <name>.push(<pure_expr>)[;] }[;]`
/// (no `else` branch; supports both `if <cond>` and `if let <pat> = <expr>`).
fn matches_sole_if_push(view: &View<'_>, from: usize, to: usize, name: &str) -> bool {
    if from >= to || !view.is_ident(from, "if") {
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
    let cond_from = if view.is_ident(from + 1, "let") {
        let mut cur = from + 2;
        let mut found_eq = None;
        // Bounded: scans pattern to top-level `=` before `then_open`.
        while cur < then_open {
            if let Some(tok) = view.tok(cur) {
                match tok.k {
                    K::P(b'(' | b'[' | b'{') => {
                        let Some(close) = view.closing(cur) else { return false };
                        if close >= then_open {
                            return false;
                        }
                        cur = close + 1;
                        continue;
                    }
                    K::P(b'=') if !view.pair(cur, b'=', b'=') && !view.pair(cur, b'=', b'>') => {
                        found_eq = Some(cur + 1);
                        break;
                    }
                    _ => {}
                }
            }
            cur += 1;
        }
        let Some(eq_after) = found_eq else { return false };
        eq_after
    } else {
        from + 1
    };
    if range_has_early_exit(view, cond_from, then_open)
        || range_has_assignment(view, cond_from, then_open)
        || range_mentions_ident(view, cond_from, then_open, name)
    {
        return false;
    }
    matches_sole_push(view, then_open + 1, then_close, name)
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::ManualMapFilterPush;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "manual-map-filter-push");
        assert!(Rule::from_name("manual-map-filter-push") == Some(R));
        assert!(R.lint() == Some("manual_map_filter_push"));
        assert!(Rule::from_lint("manual_map_filter_push") == Some(R));
        assert!(Template::ManualMapFilterPush.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::manual_map_filter_push)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_map_and_filter_push_loops() {
        assert!(
            found(
                R,
                "fn double(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { out.push(x * 2); } out }",
                FILE,
            ) == [("manual-map-push", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn evens<'a>(xs: &[u32], a: Alloc<'a>) -> AVec<'a, u32> { let mut out = AVec::with_capacity_in(xs.len(), a); for &x in xs { if x % 2 == 0 { out.push(x * 3); } } out }",
                FILE,
            ) == [("manual-filter-map-push", "for &x in xs")]
        );
        assert!(
            found(
                R,
                "fn parsed<'a>(xs: &[&str], f: Frame<'a>) -> FrameVec<'a, u32> { let mut out = FrameVec::new_in(f); for s in xs { if let Some(v) = parse(s) { out.push(v); } } out }",
                FILE,
            ) == [("manual-filter-map-push", "for s in xs")]
        );
        assert!(
            found(
                R,
                "fn copy_all(xs: &[u32]) -> Vec<u32> { let mut out = vec![]; for &x in xs { out.push(x + 1); } out }",
                FILE,
            ) == [("manual-map-push", "for &x in xs")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { out.push(x * 2); } out }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains(".collect_in("), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_temp_vec_between_loops_side_effects_fallible_allows_and_tests() {
        none(
            R,
            &[
                // Deferred to `temp_vec_between_loops` (immediately consumed by next `for` loop and unused after).
                "fn f(xs: &[u32]) { let mut tmp = Vec::new(); for &x in xs { tmp.push(x * 2); } for y in tmp { consume(y); } }",
                // Fallible push (`?`) cannot become simple `.collect()` without changing semantics.
                "fn f(xs: &[u32]) -> Result<Vec<u32>, E> { let mut out = Vec::new(); for &x in xs { out.push(parse(x)?); } Ok(out) }",
                // `try_push` is fallible allocation.
                "fn f(xs: &[u32]) -> Result<Vec<u32>, E> { let mut out = Vec::new(); for &x in xs { out.try_push(x)?; } Ok(out) }",
                // Self-referential DP push.
                "fn dp(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { out.push(out.len() as u32 + x); } out }",
                // Extra statements or `else` branch.
                "fn f(xs: &[u32], dropped: &mut usize) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { if x > 0 { out.push(x); } else { *dropped += 1; } } out }",
                "fn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { log(x); out.push(x); } out }",
                // Indexed slice loop handled by `indexed_slice_loop` (zero overlap).
                "fn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for i in 0..xs.len() { out.push(xs[i] * 2); } out }",
                // Local/crate allows.
                "#[allow(blaze::manual_map_filter_push)]\nfn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { out.push(x); } out }",
                "fn f(xs: &[u32]) -> Vec<u32> { #[expect(blaze::manual_map_filter_push)] let mut out = Vec::new(); for &x in xs { out.push(x); } out }",
                "fn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); #[allow(blaze::manual_map_filter_push)] for &x in xs { out.push(x); } out }",
                "#![allow(blaze::manual_map_filter_push)]\nfn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { out.push(x); } out }",
                // Test code exempt.
                "#[test]\nfn t() { let mut out = Vec::new(); for x in [1, 2] { out.push(x); } assert_eq!(out.len(), 2); }",
                // Malformed input never panics.
                "fn broken(xs: &[u32]) { let mut out = Vec::new(); for &x in xs { out.push(x",
            ],
        );

        assert!(
            found(
                R,
                "fn f(xs: &[u32]) -> Vec<u32> { let mut out = Vec::new(); for &x in xs { out.push(x); } out }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
