#![blaze::spelling_table = "keyword spellings checked by temp-vec-between-loops"]
//! `temp-vec-between-loops` (`blaze::temp_vec_between_loops`): warns when a fresh temporary
//! `Vec`/`AVec`/`FrameVec`/`UnmanagedVec`/`SVec` is populated in one `for` loop, immediately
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

use crate::engine::K;
use crate::rules::func_scan::{
    find_for_in_kw, find_stmt_semi, is_for_loop_start, is_pure_vec_populate_loop, is_vec_ctor_expr,
    matches_temp_vec_second_loop, parse_let_binding_name, range_mentions_ident,
    skip_let_type_to_eq,
};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::TempVecBetweenLoops,
    template: Template::TempVecBetweenLoops,
    name: "temp-vec-between-loops",
    lint: "temp_vec_between_loops",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "temp-vec-between-loops",
        message: "temporary vector allocated in one `for` loop and immediately consumed by the next `for` loop: \
                  fuse both passes into a single lazy iterator pipeline with zero intermediate allocation \
                  (`#[allow(blaze::temp_vec_between_loops)]` to silence)",
    }],
    check,
};

const TEMP_VEC_BETWEEN_LOOPS: u8 = 0;

const MAX_VECS: usize = 32;
const MAX_FN_DEPTH: usize = 32;
const MAX_BLOCK_DEPTH: usize = 128;

#[derive(Clone, Copy)]
struct TempVecVar<'u> {
    name: &'u str,
    let_idx: usize,
    semi_idx: usize,
    block_depth: usize,
    fn_depth: usize,
    block_close: usize,
}

impl<'u> TempVecVar<'u> {
    const EMPTY: TempVecVar<'static> =
        TempVecVar { name: "", let_idx: 0, semi_idx: 0, block_depth: 0, fn_depth: 0, block_close: 0 };
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut vecs = [TempVecVar::EMPTY; MAX_VECS];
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
                    if let Some((name, semi_idx)) = parse_temp_vec_let(view, i, cur_close) {
                        let mut updated = false;
                        let mut a = 0;
                        // Bounded: at most `MAX_VECS` entries.
                        while a < vecs_len {
                            if vecs[a].fn_depth == fn_depth && vecs[a].name == name {
                                vecs[a] = TempVecVar {
                                    name,
                                    let_idx: i,
                                    semi_idx,
                                    block_depth,
                                    fn_depth,
                                    block_close: cur_close,
                                };
                                updated = true;
                                break;
                            }
                            a += 1;
                        }
                        if !updated && vecs_len < MAX_VECS {
                            vecs[vecs_len] = TempVecVar {
                                name,
                                let_idx: i,
                                semi_idx,
                                block_depth,
                                fn_depth,
                                block_close: cur_close,
                            };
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
                    {
                        check_first_loop(
                            view,
                            sink,
                            &vecs[..vecs_len],
                            block_depth,
                            fn_depth,
                            i,
                            body_open,
                            body_close,
                        );
                    }
                }
                _ => {}
            },
            _ => {}
        }
        i += 1;
    }
}

fn check_first_loop(
    view: &View<'_>,
    sink: &mut Sink<'_, '_>,
    vecs: &[TempVecVar<'_>],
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
        if v.semi_idx >= for1_idx || body1_close >= v.block_close {
            continue;
        }
        // `v` must not be touched between its declaration and loop 1, nor in loop 1's header.
        if range_mentions_ident(view, v.semi_idx + 1, for1_idx, v.name)
            || range_mentions_ident(view, for1_idx + 1, body1_open, v.name)
        {
            continue;
        }
        if !is_pure_vec_populate_loop(view, body1_open + 1, body1_close, v.name) {
            continue;
        }
        let Some(for2_idx) = matches_temp_vec_second_loop(view, v.name, body1_close, v.block_close) else {
            continue;
        };
        if is_locally_allowed(view, v.let_idx, "temp_vec_between_loops")
            || is_locally_allowed(view, for1_idx, "temp_vec_between_loops")
            || is_locally_allowed(view, for2_idx, "temp_vec_between_loops")
        {
            return;
        }
        sink.report(view.span(v.let_idx, v.semi_idx), TEMP_VEC_BETWEEN_LOOPS);
        return;
    }
}

fn parse_temp_vec_let<'u>(view: &View<'u>, let_idx: usize, limit: usize) -> Option<(&'u str, usize)> {
    if !view.is_ident(let_idx + 1, "mut") {
        return None;
    }
    let name = view.ident(let_idx + 2)?;
    if name == "_" {
        return None;
    }
    let eq = skip_let_type_to_eq(view, let_idx + 3)?;
    let semi = find_stmt_semi(view, eq + 1, limit)?;
    if is_vec_ctor_expr(view, eq + 1, semi) { Some((name, semi)) } else { None }
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::TempVecBetweenLoops;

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
                "fn f<'a>(xs: &[u32], a: Alloc<'a>) -> u32 { let mut buf = AVec::new_in(a); for &x in xs { if x > 0 { buf.push(x); } } let mut sum = 0; sum }",
                FILE,
            )
            .is_empty()
        );
        assert!(
            found(
                R,
                "fn f<'a>(xs: &[u32], f: Frame<'a>) { let mut buf = FrameVec::new_in(f); for &x in xs { if x > 0 { buf.push(x); } } for &y in &buf { emit(y); } }",
                FILE,
            ) == [("temp-vec-between-loops", "let mut buf = FrameVec::new_in(f);")]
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
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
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
