//! Safe-Rust Loop-Versioning Bounds-Check Hoister (`bce_hoist`).
//!
//! Real safe Rust slice-indexing loops (`a[i]`, `a[i + c]`, `a[i * n + k]`, `b[k * n + j]`,
//! `c[i * n + j]`) contain per-iteration bounds-check branches whose cold targets terminate in
//! `Op::Trap` or `Op::Unreachable` (optionally after a `#[cold]`/`#[noreturn]` panic call).
//! Those in-loop trap branches fragment loop bodies into multi-block CFGs that prevent
//! [`super::auto_vectorize_loops`], [`super::optimize_gemm_loops`], [`super::lower_simd_idioms`],
//! and [`super::unroll_scalar_loops`] from firing.
//!
//! [`hoist_loop_bounds_checks`] discovers counted 1D/2D/3D natural loops, iteratively classifies
//! affine bounds-check indices (bounded depth, zero recursion), synthesizes overflow-free
//! loop-invariant preheader guards, and versions each eligible loop (or outermost loop nest):
//!
//! - **Static proof**: when all selected guards hold, redirect the branches in place
//!   and compact the CFG without dispatch or a slow clone.
//! - **Fast clone (`BlockKind::Normal`)**: every hoisted bounds-check `Op::Br` is replaced by an
//!   unconditional `Op::Jump` straight to the in-bounds continuation, and `dead` + `coalesce_cfg`
//!   collapse the fast body back into clean single-block loops behind a dedicated `Op::Jump`
//!   preheader — immediately unlocking NEON auto-vectorization and Auto-SME2 GEMM lowering.
//! - **Slow fallback (`BlockKind::Cold`)**: the untouched original loop executes whenever any
//!   hoisted guard fails, preserving exact Rust out-of-bounds panic semantics on the exact
//!   offending iteration and ensuring strict idempotence on repeated runs.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, `#![no_std]` compatible, deterministic (Rule 25),
//! bounded loops (Rule 18), explicit allocator only.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_own::{Alloc, BrandedAlloc, LinearGuard};

use super::{
    scratch_filled, scratch_vec,
    counted::{
        CfgInfo, positive_const_bound, read_header_edge, read_loop_exit, read_pretested_back_edge_to_header,
        within_nest_budget,
    },
    decode::{BoolMode, IntMode::Unflagged, disjoint_or_const},
    SimplifyError,
    dce::{
        Item, NONE, ValFixup, coalesce_cfg, copy_with_exit_args, dead, dead_with_branches, each, emit_folded_br, for_each_use,
        push_bin_at, push_br_at, push_icmp_at, push_iconst_at, push_inst_at, push_mapped_extra,
    },
    value_info::{ValueInfo, scalar_int_width},
    at, set_at, to_idx, to_u32, trunc_u32,
};
use crate::{
    GuardedVec, Block, BlockKind, Flags, Func, IntCond, Op, Ty, View,
    cfg::CfgAnalysis,
    verify,
};

/// Maximum number of loops versioned in a single call to [`hoist_loop_bounds_checks`].
const MAX_LOOPS_PER_FUNC: usize = 16;

/// Count even rejected headers before allocating their membership maps.
const MAX_LOOP_HEADERS: usize = 64;

/// Bound linear deduplication and fusion's two-edge search through facts.
const MAX_ASSUMPTION_FACTS: usize = 64;

/// Maximum depth for iterative affine index matching (zero recursion).
const MAX_AFFINE_DEPTH: u32 = 8;

/// Maximum single-successor `Op::Jump` / `Op::Invoke` hops when recognizing a panic sink block.
const MAX_SINK_HOPS: usize = 8;

/// Configuration for [`hoist_loop_bounds_checks`] (Rule 83: single options struct).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BceHoistOpts {
    /// Maximum number of basic blocks inside a candidate loop (or nest) to version.
    pub max_loop_blocks: usize,
    /// Maximum total instructions inside a candidate loop (or nest) to version.
    pub max_loop_insts: usize,
    /// Maximum number of hoisted bounds-check branches per versioned loop.
    pub max_checks: usize,
}

impl BceHoistOpts {
    /// Optimizer default budgets for 1D vectorizable loops and 2D/3D matrix nests.
    pub const fn default_opt() -> Self {
        Self {
            max_loop_blocks: 64,
            max_loop_insts: 512,
            max_checks: 16,
        }
    }
}

impl Default for BceHoistOpts {
    fn default() -> Self {
        Self::default_opt()
    }
}

/// Telemetry returned by [`hoist_loop_bounds_checks`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct BceHoistStats {
    /// Loops or nests rewritten by static elimination or guarded versioning.
    pub loops_versioned: u32,
    /// Total in-loop bounds-check branches removed on the proven path.
    pub checks_hoisted: u32,
}

/// Output of [`hoist_loop_bounds_checks`].
#[derive(Debug)]
pub struct BceHoistOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: BceHoistStats,
}

// ---------------------------------------------------------------------------
// Low-level ratchet-clean indexing, conversion, and encoding helpers
// ---------------------------------------------------------------------------

#[inline]
fn same_val_or_const(view: &View<'_>, a: u32, b: u32) -> bool {
    if a == b {
        return view.op(to_idx(a)) != Op::Uninit;
    }
    let (ai, bi) = (to_idx(a), to_idx(b));
    at(view.tys, ai) == at(view.tys, bi)
        && Unflagged.const_u64(view, ai).is_some()
        && Unflagged.const_u64(view, ai) == Unflagged.const_u64(view, bi)
}

#[inline]
fn fits_in_ty(c: u64, ty: Ty) -> bool {
    if ty == Ty::I64 {
        true
    } else if ty == Ty::I32 {
        c <= u64::from(u32::MAX)
    } else {
        false
    }
}

// ---------------------------------------------------------------------------
// CFG, Dominators, & Panic-Sink Detection
// ---------------------------------------------------------------------------

/// Returns `true` if block `b` is a cold panic/trap sink outside `in_loop`:
///
/// - `b` is NOT in `in_loop` (cannot reach `header`), and
/// - `b` terminates directly in `Op::Trap` or `Op::Unreachable` (optionally after a `#[cold]` /
///   `#[noreturn]` panic `Op::Call`), OR terminates in an unwinding panic `Op::Invoke` /
///   `Op::InvokeIndirect` whose normal continuation leads to `Op::Trap`/`Op::Unreachable` and whose
///   unwind pad is outside `in_loop`, OR follows a short chain (<= `MAX_SINK_HOPS`) of non-loop
///   `Op::Jump` trampolines to a block terminating in `Op::Trap` or `Op::Unreachable`.
fn is_panic_sink_block(view: &View<'_>, mut b: u32, in_loop: &[bool]) -> bool {
    let mut visited = [NONE; MAX_SINK_HOPS];
    for hop in 0..MAX_SINK_HOPS {
        let bi = to_idx(b);
        if bi >= view.blocks() || at(in_loop, bi) {
            return false;
        }
        if visited.iter().take(hop).any(|&v| v == b) {
            return false;
        }
        set_at(&mut visited, hop, b);
        let term = view.terminator(Block(b));
        let op = view.op(term);
        if matches!(op, Op::Trap | Op::Unreachable) {
            return true;
        } else if op == Op::Jump {
            let pos = to_idx(at(view.data, term));
            b = at(view.extra, pos);
        } else if matches!(op, Op::Invoke | Op::InvokeIndirect) {
            // Layout: `[Ref|Value, Sig, Block(normal), Block(unwind), Values]`.
            let pos = to_idx(at(view.data, term));
            let normal_blk = at(view.extra, pos + 2);
            let unwind_blk = at(view.extra, pos + 3);
            if to_idx(unwind_blk) >= view.blocks() || at(in_loop, to_idx(unwind_blk)) {
                return false;
            }
            b = normal_blk;
        } else {
            return false;
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Counted Loop Discovery (`0..n` or `start..end`, `Ult`/`Slt`, step `+1`)
// ---------------------------------------------------------------------------

#[inline]
fn match_add_operands(view: &View<'_>, inst: u32) -> Option<(u32, u32)> {
    let i = to_idx(inst);
    if i >= view.len() {
        return None;
    }
    let op = view.op(i);
    if op == Op::Add {
        let pos = to_idx(at(view.data, i));
        Some((at(view.extra, pos), at(view.extra, pos + 1)))
    } else if op == Op::Project {
        let pos = to_idx(at(view.data, i));
        let pair = at(view.extra, pos);
        let field = at(view.extra, pos + 1);
        let pi = to_idx(pair);
        if field == 0 && pi < view.len() && view.op(pi) == Op::UaddOverflow {
            let apos = to_idx(at(view.data, pi));
            Some((at(view.extra, apos), at(view.extra, apos + 1)))
        } else {
            None
        }
    } else {
        None
    }
}

#[inline]
fn is_step_one(view: &View<'_>, inst: u32, iv: u32) -> bool {
    let Some((a, b)) = match_add_operands(view, inst) else {
        return false;
    };
    (a == iv && Unflagged.const_u64(view, to_idx(b)) == Some(1))
        || (b == iv && Unflagged.const_u64(view, to_idx(a)) == Some(1))
}

#[inline]
fn step_stride_of(view: &View<'_>, inst: u32, param: u32) -> Option<u32> {
    let (a, b) = match_add_operands(view, inst)?;
    if a == param {
        Some(b)
    } else if b == param {
        Some(a)
    } else {
        None
    }
}

/// Parses `cond` testing `iv < bound` (true -> stay, false -> exit) or swapped/inverted equivalents
/// (including `iv != bound` / `!(iv == bound)` when `start_is_zero`).
/// Returns `(bound, is_signed)`.
fn parse_lt_cond(
    view: &View<'_>,
    cond_val: u32,
    iv_val: u32,
    start_is_zero: bool,
    stay_is_then: bool,
) -> Option<(u32, bool)> {
    let (inner_cond, flipped) = BoolMode::FreezeUnflagged.unwrap_bool_cond(view, cond_val);
    let stay = stay_is_then ^ flipped;
    let ci = to_idx(inner_cond);
    if view.op(ci) != Op::Icmp {
        return None;
    }
    let cat = to_idx(at(view.data, ci));
    let cond = IntCond::from_word(at(view.extra, cat))?;
    let (lhs, rhs) = (at(view.extra, cat + 1), at(view.extra, cat + 2));
    if stay {
        if lhs == iv_val && cond == IntCond::Ult {
            Some((rhs, false))
        } else if lhs == iv_val && cond == IntCond::Slt {
            Some((rhs, true))
        } else if rhs == iv_val && cond == IntCond::Ugt {
            Some((lhs, false))
        } else if rhs == iv_val && cond == IntCond::Sgt {
            Some((lhs, true))
        } else if start_is_zero && cond == IntCond::Ne && lhs == iv_val {
            Some((rhs, false))
        } else if start_is_zero && cond == IntCond::Ne && rhs == iv_val {
            Some((lhs, false))
        } else {
            None
        }
    } else if lhs == iv_val && cond == IntCond::Uge {
        Some((rhs, false))
    } else if lhs == iv_val && cond == IntCond::Sge {
        Some((rhs, true))
    } else if rhs == iv_val && cond == IntCond::Ule {
        Some((lhs, false))
    } else if rhs == iv_val && cond == IntCond::Sle {
        Some((lhs, true))
    } else if start_is_zero && cond == IntCond::Eq && lhs == iv_val {
        Some((rhs, false))
    } else if start_is_zero && cond == IntCond::Eq && rhs == iv_val {
        Some((lhs, false))
    } else {
        None
    }
}

/// Checks whether a rotated preheader branch guards `start < bound`.
fn preheader_guards_entry(
    view: &View<'_>,
    cond_val: u32,
    start: u32,
    bound: u32,
    is_signed: bool,
    enter_is_then: bool,
) -> bool {
    let (inner_cond, flipped) = BoolMode::FreezeUnflagged.unwrap_bool_cond(view, cond_val);
    let enter = enter_is_then ^ flipped;
    let ci = to_idx(inner_cond);
    if view.op(ci) != Op::Icmp {
        return false;
    }
    let cat = to_idx(at(view.data, ci));
    let Some(cond) = IntCond::from_word(at(view.extra, cat)) else {
        return false;
    };
    let (lhs, rhs) = (at(view.extra, cat + 1), at(view.extra, cat + 2));
    let start_is_zero = Unflagged.const_u64(view, to_idx(start)) == Some(0);
    let lhs_start = same_val_or_const(view, lhs, start);
    let rhs_start = same_val_or_const(view, rhs, start);
    let lhs_bound = same_val_or_const(view, lhs, bound);
    let rhs_bound = same_val_or_const(view, rhs, bound);

    if enter {
        if is_signed {
            (lhs_start && rhs_bound && cond == IntCond::Slt)
                || (lhs_bound && rhs_start && cond == IntCond::Sgt)
        } else {
            (lhs_start && rhs_bound && (cond == IntCond::Ult || (start_is_zero && cond == IntCond::Ne)))
                || (lhs_bound && rhs_start && (cond == IntCond::Ugt || (start_is_zero && cond == IntCond::Ne)))
        }
    } else if is_signed {
        (lhs_start && rhs_bound && cond == IntCond::Sge)
            || (lhs_bound && rhs_start && cond == IntCond::Sle)
    } else {
        (lhs_start && rhs_bound && (cond == IntCond::Uge || (start_is_zero && cond == IntCond::Eq)))
            || (lhs_bound && rhs_start && (cond == IntCond::Ule || (start_is_zero && cond == IntCond::Eq)))
    }
}

struct CountedLoop<'a> {
    header: u32,
    preheader: u32,
    preheader_is_jump: bool,
    iv_inst: u32,
    iv_ty: Ty,
    start: u32,
    bound: u32,
    is_signed: bool,
    scaled_ivs: [(u32, u32); 2],
    scaled_iv_len: usize,
    pre_args: GuardedVec<'a, u32>,
    in_loop: GuardedVec<'a, bool>,
    loop_blocks: GuardedVec<'a, u32>,
}

/// Resolves a loop-invariant `Op::Param` on `header` (every back-edge passes the param itself) to
/// its preheader incoming value.
fn resolve_invariant_header_param(
    raw: u32,
    h_params: core::ops::Range<usize>,
    pre_args: &[u32],
    back_edges: &[GuardedVec<'_, u32>],
) -> u32 {
    let ri = to_idx(raw);
    if ri >= h_params.start && ri < h_params.end {
        let q = ri - h_params.start;
        if !back_edges.is_empty() && back_edges.iter().all(|be| at(be, q) == raw) {
            return at(pre_args, q);
        }
    }
    raw
}

/// Collects up to two secondary scaled induction variables on `header` (`start == 0`, stepping by
/// `+stride` on every back-edge with `stride` defined outside `in_loop`).
fn collect_scaled_ivs<A: Allocator + Copy>(
    view: &View<'_>,
    h_params: core::ops::Range<usize>,
    iv_pos: usize,
    iv_ty: Ty,
    pre_args: &[u32],
    back_edges: &[GuardedVec<'_, u32>],
    in_loop: &[bool],
    cfg: &CfgInfo<'_, A>,
) -> ([(u32, u32); 2], usize) {
    let mut scaled_ivs = [(NONE, NONE); 2];
    let mut scaled_iv_len = 0usize;
    if back_edges.is_empty() {
        return (scaled_ivs, 0);
    }
    for q in 0..h_params.len() {
        if q == iv_pos {
            continue;
        }
        if scaled_iv_len >= scaled_ivs.len() {
            break;
        }
        let p_idx = h_params.start + q;
        let p_inst = to_u32(p_idx);
        if Ty(at(view.tys, p_idx)) != iv_ty {
            continue;
        }
        if Unflagged.const_u64(view, to_idx(at(pre_args, q))) != Some(0) {
            continue;
        }
        let mut common_stride: Option<u32> = None;
        let mut all_ok = true;
        for be in back_edges {
            let Some(st) = step_stride_of(view, at(be, q), p_inst) else {
                all_ok = false;
                break;
            };
            let st_resolved = resolve_invariant_header_param(st, h_params.start..h_params.end, pre_args, back_edges);
            if at(in_loop, to_idx(at(&cfg.inst_block, to_idx(st_resolved)))) {
                all_ok = false;
                break;
            }
            match common_stride {
                None => common_stride = Some(st_resolved),
                Some(prev) if same_val_or_const(view, prev, st_resolved) => {}
                Some(_) => {
                    all_ok = false;
                    break;
                }
            }
        }
        if let Some(st) = common_stride.filter(|_| all_ok) {
            set_at(&mut scaled_ivs, scaled_iv_len, (p_inst, st));
            scaled_iv_len += 1;
        }
    }
    (scaled_ivs, scaled_iv_len)
}

/// Discovers all single-preheader counted natural loops (`start..bound`, step `+1`) with
/// `BlockKind::Normal` headers, plus a mask of every natural loop's own header/latch exit blocks.
fn discover_counted_loops<'a, A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgInfo<'a, A>,
    wave_alloc: Alloc<'a>,
) -> (GuardedVec<'a, CountedLoop<'a>>, GuardedVec<'a, bool>) {
    let mut back_latches = scratch_vec(0, wave_alloc);
    let blocks = view.blocks();
    let mut counted = scratch_vec(0, wave_alloc);
    let mut loop_header_or_exit_br = scratch_filled(blocks, false, wave_alloc);

    let mut headers = 0;
    for h in 1..blocks {
        let header = to_u32(h);
        if !cfg.graph.is_reachable(header) {
            continue;
        }
        let preheader = cfg.loop_entries(header, &mut back_latches, wave_alloc);
        if back_latches.is_empty() {
            continue;
        }
        headers += 1;
        if headers > MAX_LOOP_HEADERS {
            // A partial header/exit mask cannot safely drive branch folding.
            counted.clear();
            break;
        }
        // Mark back-latch `Op::Br` blocks as loop exits immediately; mark `header` too unless
        // this turns out to be a multi-block post-tested/rotated loop (where `header` is the
        // start of the body and may itself end in a hoistable bounds-check branch!).
        for &bl in back_latches.iter() {
            if view.op(view.terminator(Block(bl))) == Op::Br {
                set_at(&mut loop_header_or_exit_br, to_idx(bl), true);
            }
        }
        let mark_header_as_exit = |mask: &mut [bool]| {
            set_at(mask, h, true);
        };

        // Only consider `BlockKind::Normal` loops (skips already-versioned `BlockKind::Cold` fallbacks).
        if view.block_kind(Block(header)) != BlockKind::Normal {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            continue;
        }
        let Some(preheader) = preheader else {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            continue;
        };
        if view.block_kind(Block(preheader)) != BlockKind::Normal || !cfg.dominates(preheader, header) {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            continue;
        }

        let Some((in_loop, mut loop_blocks)) = cfg.loop_members(header, &back_latches, wave_alloc) else {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            continue;
        };
        loop_blocks.sort_unstable();

        // Reject loops containing landing blocks.
        if loop_blocks.iter().any(|&bb| view.block_kind(Block(bb)).is_landing()) {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            continue;
        }

        let h_params = view.params(Block(header));
        if h_params.is_empty() {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            continue;
        }

        // Read preheader edge into `header`.
        // For pre-tested `HeaderBody` loops, `preheader` may end in `Op::Jump` OR any `Op::Br`
        // (e.g. a preceding sibling loop header `z_hdr` exiting directly into `k_hdr(0)`).
        let Some((pre_args, pre_br_skip)) = read_header_edge(view, preheader, header, h_params.len(), wave_alloc) else {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            continue;
        };
        let preheader_is_jump = pre_br_skip.is_none();

        // Check pre-tested (`HeaderBody`) loop first: every back-latch either ends in
        // `Op::Jump(header, ...)` or in an `Op::Br` whose non-header arm stays inside `in_loop`.
        let mut pretested_edges = scratch_vec(back_latches.len(), wave_alloc);
        let mut all_pretested = true;
        for &bl in back_latches.iter() {
            if let Some(args) =
                read_pretested_back_edge_to_header(view, bl, header, h_params.len(), &in_loop, wave_alloc)
            {
                pretested_edges.push(args);
            } else {
                all_pretested = false;
                break;
            }
        }

        if all_pretested {
            mark_header_as_exit(&mut loop_header_or_exit_br);
            let Some(h_br) = read_loop_exit(view, header, &in_loop, wave_alloc) else {
                continue;
            };
            let stay_is_then = h_br.stay_is_then;
            if is_panic_sink_block(view, h_br.exit, &in_loop) {
                continue;
            }

            let mut found = None;
            for pos in 0..h_params.len() {
                let p_idx = h_params.start + pos;
                let p_inst = to_u32(p_idx);
                let p_ty = Ty(at(view.tys, p_idx));
                if p_ty != Ty::I64 && p_ty != Ty::I32 {
                    continue;
                }
                let start_v = at(&pre_args, pos);
                if !pretested_edges.iter().all(|be| is_step_one(view, at(be, pos), p_inst)) {
                    continue;
                }
                let start_is_zero = Unflagged.const_u64(view, to_idx(start_v)) == Some(0);
                if let Some((raw_bound, is_signed)) =
                    parse_lt_cond(view, h_br.cond, p_inst, start_is_zero, stay_is_then)
                {
                    let bound = resolve_invariant_header_param(
                        raw_bound,
                        h_params.start..h_params.end,
                        pre_args.as_slice(),
                        pretested_edges.as_slice(),
                    );
                    if !at(&in_loop, to_idx(at(&cfg.inst_block, to_idx(bound)))) {
                        found = Some((pos, p_inst, p_ty, start_v, bound, is_signed));
                        break;
                    }
                }
            }
            let Some((iv_pos, iv_inst, iv_ty, start, bound, is_signed)) = found else {
                continue;
            };
            let (scaled_ivs, scaled_iv_len) = collect_scaled_ivs(
                view,
                h_params.start..h_params.end,
                iv_pos,
                iv_ty,
                pre_args.as_slice(),
                pretested_edges.as_slice(),
                &in_loop,
                cfg,
            );
            counted.push(CountedLoop {
                header,
                preheader,
                preheader_is_jump,
                iv_inst,
                iv_ty,
                start,
                bound,
                is_signed,
                scaled_ivs,
                scaled_iv_len,
                pre_args,
                in_loop,
                loop_blocks,
            });
        } else if back_latches.len() == 1 {
            let latch = at(&back_latches, 0);
            let Some(l_br) = read_loop_exit(view, latch, &in_loop, wave_alloc) else {
                mark_header_as_exit(&mut loop_header_or_exit_br);
                continue;
            };
            // Post-tested / rotated loop (single block or multiple blocks with a latch test).
            if l_br.stay != header || l_br.stay_args.len() != h_params.len() {
                mark_header_as_exit(&mut loop_header_or_exit_br);
                continue;
            }
            let stay_is_then = l_br.stay_is_then;
            let exit_blk = l_br.exit;
            let single_back = [l_br.stay_args];
            let mut found = None;
            for pos in 0..h_params.len() {
                let p_idx = h_params.start + pos;
                let p_inst = to_u32(p_idx);
                let p_ty = Ty(at(view.tys, p_idx));
                if p_ty != Ty::I64 && p_ty != Ty::I32 {
                    continue;
                }
                let start_v = at(&pre_args, pos);
                let back_v = single_back.first().map_or(0, |be| at(be, pos));
                if !is_step_one(view, back_v, p_inst) {
                    continue;
                }
                let start_is_zero = Unflagged.const_u64(view, to_idx(start_v)) == Some(0);
                if let Some((raw_bound, is_signed)) =
                    parse_lt_cond(view, l_br.cond, back_v, start_is_zero, stay_is_then)
                {
                    let bound = resolve_invariant_header_param(
                        raw_bound,
                        h_params.start..h_params.end,
                        pre_args.as_slice(),
                        &single_back,
                    );
                    if !at(&in_loop, to_idx(at(&cfg.inst_block, to_idx(bound)))) {
                        found = Some((pos, p_inst, p_ty, start_v, bound, is_signed));
                        break;
                    }
                }
            }
            let Some((iv_pos, iv_inst, iv_ty, start, bound, is_signed)) = found else {
                mark_header_as_exit(&mut loop_header_or_exit_br);
                continue;
            };

            // Rotated loops must guarantee `start < bound` on entry (via preheader guard or constant).
            let entry_guarded = match pre_br_skip {
                Some((guard_cond, enter_is_then, skip_blk, _)) => {
                    skip_blk == exit_blk
                        && preheader_guards_entry(view, guard_cond, start, bound, is_signed, enter_is_then)
                }
                None => {
                    Unflagged.const_u64(view, to_idx(start)) == Some(0)
                        && view.flags.get(to_idx(bound)).copied() == Some(Flags::NONE.0)
                        && positive_const_bound(view, bound, is_signed)
                }
            };
            if !entry_guarded {
                mark_header_as_exit(&mut loop_header_or_exit_br);
                continue;
            }
            if latch == header {
                mark_header_as_exit(&mut loop_header_or_exit_br);
            }

            let (scaled_ivs, scaled_iv_len) = collect_scaled_ivs(
                view,
                h_params.start..h_params.end,
                iv_pos,
                iv_ty,
                pre_args.as_slice(),
                &single_back,
                &in_loop,
                cfg,
            );
            counted.push(CountedLoop {
                header,
                preheader,
                preheader_is_jump,
                iv_inst,
                iv_ty,
                start,
                bound,
                is_signed,
                scaled_ivs,
                scaled_iv_len,
                pre_args,
                in_loop,
                loop_blocks,
            });
        } else {
            mark_header_as_exit(&mut loop_header_or_exit_br);
        }
    }

    (counted, loop_header_or_exit_br)
}

// ---------------------------------------------------------------------------
// Iterative Affine Index Matcher & Overflow-Free Hoisted Guard Algebra
// ---------------------------------------------------------------------------

/// A value usable in the hoisted preheader guard (either a pure constant or an SSA value
/// strictly outside the versioned loop and dominating `outer_preheader`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum TermVal {
    Const(u64),
    Inv(u32),
}

fn classify_invariant<A: Allocator + Copy>(
    view: &View<'_>,
    val: u32,
    expected_ty: Ty,
    outer_in_loop: &[bool],
    outer_preheader: u32,
    cfg: &CfgInfo<'_, A>,
) -> Option<TermVal> {
    let vi = to_idx(val);
    // A dispatch guard and the loop can observe different bits of Uninit.
    if Ty(at(view.tys, vi)) != expected_ty || view.op(vi) == Op::Uninit {
        return None;
    }
    if let Some(c) = Unflagged.const_u64(view, vi) {
        return Some(TermVal::Const(c));
    }
    let vb = at(&cfg.inst_block, vi);
    if !at(outer_in_loop, to_idx(vb)) && cfg.dominates(vb, outer_preheader) {
        return Some(TermVal::Inv(val));
    }
    None
}

/// Active counted-loop IV descriptor available at a candidate bounds-check block.
#[derive(Clone, Copy, Debug)]
struct ActiveLoop {
    iv_inst: u32,
    iv_ty: Ty,
    start: TermVal,
    bound: TermVal,
    is_signed: bool,
    scaled_ivs: [(u32, TermVal); 2],
    scaled_iv_len: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum IdxExpr {
    Const(u64),
    Inv(u32),
    Linear {
        active_idx: usize,
        offset: u64,
    },
    Scaled {
        active_idx: usize,
        stride: TermVal,
        offset: u64,
    },
    Affine2D {
        outer_active: usize,
        stride: TermVal,
        inner_active: usize,
        offset: u64,
    },
    /// Statically upper-bounded unsigned index (e.g. `(inp[i] & 15) as usize` -> `max_val = 15`).
    Bounded {
        max_val: u64,
    },
    Unknown,
}

impl IdxExpr {
    fn add(self, other: Self) -> Self {
        match (self, other) {
            (Self::Const(a), Self::Const(b)) => a.checked_add(b).map_or(Self::Unknown, Self::Const),
            (Self::Linear { active_idx, offset }, Self::Const(c))
            | (Self::Const(c), Self::Linear { active_idx, offset }) => offset
                .checked_add(c)
                .map_or(Self::Unknown, |o| Self::Linear { active_idx, offset: o }),
            (Self::Scaled { active_idx, stride, offset }, Self::Const(c))
            | (Self::Const(c), Self::Scaled { active_idx, stride, offset }) => offset
                .checked_add(c)
                .map_or(Self::Unknown, |o| Self::Scaled { active_idx, stride, offset: o }),
            (
                Self::Scaled { active_idx: outer_active, stride, offset: o1 },
                Self::Linear { active_idx: inner_active, offset: o2 },
            )
            | (
                Self::Linear { active_idx: inner_active, offset: o2 },
                Self::Scaled { active_idx: outer_active, stride, offset: o1 },
            ) if outer_active != inner_active => o1.checked_add(o2).map_or(Self::Unknown, |offset| Self::Affine2D {
                outer_active,
                stride,
                inner_active,
                offset,
            }),
            (
                Self::Affine2D { outer_active, stride, inner_active, offset },
                Self::Const(c),
            )
            | (
                Self::Const(c),
                Self::Affine2D { outer_active, stride, inner_active, offset },
            ) => offset.checked_add(c).map_or(Self::Unknown, |o| Self::Affine2D {
                outer_active,
                stride,
                inner_active,
                offset: o,
            }),
            (Self::Inv(_) | Self::Bounded { .. } | Self::Unknown, Self::Const(_))
            | (Self::Const(_), Self::Inv(_) | Self::Bounded { .. } | Self::Unknown)
            | (
                Self::Linear { .. } | Self::Scaled { .. } | Self::Affine2D { .. }
                | Self::Inv(_) | Self::Bounded { .. } | Self::Unknown,
                Self::Linear { .. } | Self::Scaled { .. } | Self::Affine2D { .. }
                | Self::Inv(_) | Self::Bounded { .. } | Self::Unknown,
            ) => Self::Unknown,
        }
    }

    fn mul(self, other: Self) -> Self {
        match (self, other) {
            (Self::Const(a), Self::Const(b)) => a.checked_mul(b).map_or(Self::Unknown, Self::Const),
            (Self::Linear { active_idx, offset: 0 }, Self::Const(c))
            | (Self::Const(c), Self::Linear { active_idx, offset: 0 }) => {
                Self::Scaled { active_idx, stride: TermVal::Const(c), offset: 0 }
            }
            (Self::Linear { active_idx, offset: 0 }, Self::Inv(v))
            | (Self::Inv(v), Self::Linear { active_idx, offset: 0 }) => {
                Self::Scaled { active_idx, stride: TermVal::Inv(v), offset: 0 }
            }
            (
                Self::Scaled { .. } | Self::Affine2D { .. } | Self::Bounded { .. } | Self::Unknown,
                Self::Const(_) | Self::Inv(_) | Self::Linear { .. } | Self::Scaled { .. }
                | Self::Affine2D { .. } | Self::Bounded { .. } | Self::Unknown,
            )
            | (
                Self::Const(_) | Self::Inv(_) | Self::Linear { .. },
                Self::Scaled { .. } | Self::Affine2D { .. } | Self::Bounded { .. } | Self::Unknown,
            )
            | (Self::Inv(_), Self::Inv(_) | Self::Const(_))
            | (Self::Const(_), Self::Inv(_))
            | (Self::Linear { .. }, Self::Linear { .. })
            | (Self::Linear { offset: 1.., .. }, Self::Const(_) | Self::Inv(_))
            | (Self::Const(_) | Self::Inv(_), Self::Linear { offset: 1.., .. }) => Self::Unknown,
        }
    }
}

#[derive(Clone, Copy)]
enum MatchFrame {
    Empty,
    AddWaitLhs { rhs: u32, depth: u32 },
    AddWaitRhs { lhs: IdxExpr },
    MulWaitLhs { rhs: u32, depth: u32 },
    MulWaitRhs { lhs: IdxExpr },
    ShlWait { shift_amt: u64 },
}

/// Iteratively classifies `root` as a 1D or 2D affine expression of `active_loops` (bounded depth
/// `MAX_AFFINE_DEPTH`, zero recursion).
fn eval_idx_expr<A: Allocator + Copy>(
    view: &View<'_>,
    root: u32,
    idx_ty: Ty,
    active_loops: &[ActiveLoop],
    outer_in_loop: &[bool],
    outer_preheader: u32,
    cfg: &CfgInfo<'_, A>,
) -> IdxExpr {
    let mut frames = [MatchFrame::Empty; 16];
    let mut sp = 0usize;
    let mut cur = root;
    let mut depth = 0u32;
    let max_shift: u64 = if idx_ty == Ty::I32 { 31 } else { 63 };

    for _ in 0..64 {
        let mut res_opt: Option<IdxExpr> = None;

        // Descend until we hit a leaf or push a binary/shift frame.
        for _ in 0..16 {
            if depth > MAX_AFFINE_DEPTH {
                res_opt = Some(IdxExpr::Unknown);
                break;
            }
            let vi = to_idx(cur);
            if Ty(at(view.tys, vi)) != idx_ty || view.op(vi) == Op::Uninit {
                res_opt = Some(IdxExpr::Unknown);
                break;
            }
            if let Some(c) = Unflagged.const_u64(view, vi) {
                res_opt = Some(IdxExpr::Const(c));
                break;
            }
            if let Some(ai) = active_loops.iter().position(|al| al.iv_inst == cur && al.iv_ty == idx_ty) {
                res_opt = Some(IdxExpr::Linear { active_idx: ai, offset: 0 });
                break;
            }
            let mut matched_scaled = None;
            for (ai, al) in active_loops.iter().enumerate() {
                if al.iv_ty != idx_ty {
                    continue;
                }
                for &(siv, stride) in al.scaled_ivs.iter().take(al.scaled_iv_len) {
                    if siv == cur {
                        matched_scaled = Some(IdxExpr::Scaled { active_idx: ai, stride, offset: 0 });
                        break;
                    }
                }
                if matched_scaled.is_some() {
                    break;
                }
            }
            if let Some(expr) = matched_scaled {
                res_opt = Some(expr);
                break;
            }
            let vb = at(&cfg.inst_block, vi);
            if !at(outer_in_loop, to_idx(vb)) && cfg.dominates(vb, outer_preheader) {
                res_opt = Some(IdxExpr::Inv(cur));
                break;
            }
            let op = view.op(vi);
            if op == Op::Freeze {
                cur = at(view.data, vi);
                depth += 1;
                continue;
            }
            if sp >= frames.len() || !matches!(op, Op::Add | Op::Mul | Op::Shl | Op::Or) {
                res_opt = Some(IdxExpr::Unknown);
                break;
            }
            let pos = to_idx(at(view.data, vi));
            let (a, b) = (at(view.extra, pos), at(view.extra, pos + 1));
            let frame = if op == Op::Shl {
                let Some(sh) = Unflagged.const_u64(view, to_idx(b)).filter(|&k| k <= max_shift) else {
                    res_opt = Some(IdxExpr::Unknown);
                    break;
                };
                MatchFrame::ShlWait { shift_amt: sh }
            } else if op == Op::Mul {
                MatchFrame::MulWaitLhs { rhs: b, depth: depth + 1 }
            } else {
                if op == Op::Or && disjoint_or_const(view, vi).is_none() {
                    res_opt = Some(IdxExpr::Unknown);
                    break;
                }
                MatchFrame::AddWaitLhs { rhs: b, depth: depth + 1 }
            };
            set_at(&mut frames, sp, frame);
            sp += 1;
            cur = a;
            depth += 1;
        }

        let mut val = res_opt.unwrap_or(IdxExpr::Unknown);

        // Unwind pending frames until we need to evaluate a RHS or finish.
        let mut descend_rhs = false;
        for _ in 0..16 {
            if sp == 0 {
                return val;
            }
            sp -= 1;
            let frame = frames.get(sp).copied().unwrap_or(MatchFrame::Empty);
            match frame {
                MatchFrame::Empty => return IdxExpr::Unknown,
                MatchFrame::ShlWait { shift_amt } => {
                    // The frame is only pushed for shifts below the index width.
                    val = val.mul(IdxExpr::Const(1u64 << shift_amt));
                }
                MatchFrame::AddWaitLhs { rhs, depth: d } => {
                    if matches!(val, IdxExpr::Unknown) {
                        continue;
                    }
                    set_at(&mut frames, sp, MatchFrame::AddWaitRhs { lhs: val });
                    sp += 1;
                    cur = rhs;
                    depth = d;
                    descend_rhs = true;
                    break;
                }
                MatchFrame::AddWaitRhs { lhs } => {
                    val = lhs.add(val);
                }
                MatchFrame::MulWaitLhs { rhs, depth: d } => {
                    if matches!(val, IdxExpr::Unknown) {
                        continue;
                    }
                    set_at(&mut frames, sp, MatchFrame::MulWaitRhs { lhs: val });
                    sp += 1;
                    cur = rhs;
                    depth = d;
                    descend_rhs = true;
                    break;
                }
                MatchFrame::MulWaitRhs { lhs } => {
                    val = lhs.mul(val);
                }
            }
        }
        if !descend_rhs {
            return val;
        }
    }
    IdxExpr::Unknown
}

/// Returns `Some(max_val)` if `root` is statically upper-bounded in `0..=max_val` (unsigned)
/// via bitmask (`And(_, mask)`), unsigned shift of a narrow integer (`Lshr(i8, k)`), or `Zext` of
/// a narrow integer (`i8` -> `255`, `i16` -> `65535`). Iterative, zero recursion.
pub(super) fn proven_bounded_max(view: &View<'_>, mut cur: u32) -> Option<u64> {
    let mut best: Option<u64> = None;
    for _ in 0..4 {
        let ci = to_idx(cur);
        if ci >= view.len() {
            break;
        }
        let ty = Ty(at(view.tys, ci));
        if ty == Ty::I8 {
            best = Some(best.map_or(255u64, |b| b.min(255u64)));
        } else if ty == Ty::I16 {
            best = Some(best.map_or(65_535u64, |b| b.min(65_535u64)));
        }
        let op = view.op(ci);
        if op == Op::Zext {
            cur = at(view.data, ci);
        } else if op == Op::And {
            let pos = to_idx(at(view.data, ci));
            let (l, r) = (at(view.extra, pos), at(view.extra, pos + 1));
            if let Some(m) = Unflagged.const_u64(view, to_idx(r)) {
                return Some(best.map_or(m, |b| b.min(m)));
            }
            if let Some(m) = Unflagged.const_u64(view, to_idx(l)) {
                return Some(best.map_or(m, |b| b.min(m)));
            }
            break;
        } else if op == Op::Lshr {
            let pos = to_idx(at(view.data, ci));
            let (l, r) = (at(view.extra, pos), at(view.extra, pos + 1));
            let lty = Ty(at(view.tys, to_idx(l)));
            if let Some(k) = Unflagged.const_u64(view, to_idx(r)).filter(|_| lty.is_scalar() && lty.is_int())
            {
                let bits = u64::from(lty.bits(view.head.ptr_bits));
                if bits > 0 && bits <= 64 && k < bits {
                    let type_max = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
                    let shifted = type_max >> k;
                    return Some(best.map_or(shifted, |b| b.min(shifted)));
                }
            }
            break;
        } else {
            break;
        }
    }
    best
}

/// Returns `true` if `lhs <=u rhs` is statically guaranteed by equality, constants, `Op::Umin`,
/// or min-shaped `Op::Select` (e.g. `n = y.len().min(x.len())`). Iterative, zero recursion.
fn proves_ule(view: &View<'_>, lhs: u32, rhs: u32) -> bool {
    let mut stack = [NONE; 8];
    let mut sp = 1usize;
    set_at(&mut stack, 0, lhs);
    for _ in 0..16 {
        if sp == 0 {
            return false;
        }
        sp -= 1;
        let cur = at(&stack, sp);
        if same_val_or_const(view, cur, rhs) {
            return true;
        }
        let ci = to_idx(cur);
        if ci >= view.len() {
            continue;
        }
        if Unflagged.const_u64(view, ci)
            .zip(Unflagged.const_u64(view, to_idx(rhs)))
            .is_some_and(|(a, b)| a <= b)
        {
            return true;
        }
        let op = view.op(ci);
        if op == Op::Umin {
            let pos = to_idx(at(view.data, ci));
            let (a, b) = (at(view.extra, pos), at(view.extra, pos + 1));
            if sp < stack.len() {
                set_at(&mut stack, sp, a);
                sp += 1;
            }
            if sp < stack.len() {
                set_at(&mut stack, sp, b);
                sp += 1;
            }
        } else if op == Op::Select {
            let pos = to_idx(at(view.data, ci));
            let (cv, tv, fv) = (
                at(view.extra, pos),
                at(view.extra, pos + 1),
                at(view.extra, pos + 2),
            );
            let (inner_c, flipped) = BoolMode::FreezeUnflagged.unwrap_bool_cond(view, cv);
            let ii = to_idx(inner_c);
            if view.op(ii) == Op::Icmp {
                let cat = to_idx(at(view.data, ii));
                if let Some(ic) = IntCond::from_word(at(view.extra, cat)) {
                    let (x, y) = (at(view.extra, cat + 1), at(view.extra, cat + 2));
                    let (t_eff, f_eff) = if flipped { (fv, tv) } else { (tv, fv) };
                    let is_umin = (matches!(ic, IntCond::Ult | IntCond::Ule) && t_eff == x && f_eff == y)
                        || (matches!(ic, IntCond::Ugt | IntCond::Uge) && t_eff == y && f_eff == x);
                    if is_umin && view.op(to_idx(x)) != Op::Uninit && view.op(to_idx(y)) != Op::Uninit {
                        if sp < stack.len() {
                            set_at(&mut stack, sp, x);
                            sp += 1;
                        }
                        if sp < stack.len() {
                            set_at(&mut stack, sp, y);
                            sp += 1;
                        }
                    }
                }
            }
        }
    }
    false
}

/// Deduplicatable overflow-free preheader guard condition.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum GuardCond {
    /// 1D unit-stride (`offset == 0`) or shifted (`offset > 0`):
    /// `start <= bound` (if `start != 0`, plus `start >= 0` if signed)
    /// AND `bound <=u len` (and `(len - bound) >=u offset` when `offset > 0`).
    Bound1D {
        ty: Ty,
        start: TermVal,
        is_signed: bool,
        bound: TermVal,
        offset: u64,
        len: TermVal,
    },
    /// 2D/3D affine `iv_a * stride + iv_b + offset` (`0..bound_outer`, `0..bound_inner`):
    /// `(bound_outer empty || bound_inner empty)` OR exact zero-overflow:
    /// `max_a = bound_outer - 1`, `max_b = bound_inner - 1`,
    /// `umulhi(max_a, stride) == 0 && (max_a * stride + max_b + offset) <u len` (no wrap).
    Bound2D {
        ty: Ty,
        bound_outer: TermVal,
        outer_signed: bool,
        bound_inner: TermVal,
        inner_signed: bool,
        stride: TermVal,
        offset: u64,
        len: TermVal,
    },
    /// A statically upper-bounded index only needs `max_val <u len`.
    /// Its width need not match the outer induction variable's width.
    BoundMax {
        ty: Ty,
        max_val: u64,
        len: TermVal,
    },
}

#[inline]
fn is_const_empty_bound(tv: TermVal, ty: Ty, is_signed: bool) -> bool {
    let TermVal::Const(c) = tv else {
        return false;
    };
    if c == 0 {
        return true;
    }
    if !is_signed {
        return false;
    }
    if ty == Ty::I32 {
        i32::from_le_bytes(trunc_u32(c).to_le_bytes()) <= 0
    } else {
        i64::from_le_bytes(c.to_le_bytes()) <= 0
    }
}

/// One relational fact `(cond, a, b)` extracted from a dominating `Op::Assume` instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct AssumeRel {
    pub(crate) cond: IntCond,
    pub(crate) a: u32,
    pub(crate) b: u32,
}

/// Unpacks relational [`AssumeRel`] facts from a boolean SSA condition `cond_val` known to be
/// `expect_true` (unpacking up to 8 `Op::And` conjuncts when `expect_true`, or `Op::Or`
/// disjuncts when `!expect_true`).
pub(super) fn extract_scratch_rels(
    view: &View<'_>,
    cond_val: u32,
    expect_true: bool,
    out: &mut GuardedVec<'_, AssumeRel>,
) {
    let mut work = [(NONE, true); 8];
    let mut sp = 1usize;
    set_at(&mut work, 0, (cond_val, expect_true));
    for _ in 0..16 {
        if sp == 0 || out.len() >= MAX_ASSUMPTION_FACTS {
            break;
        }
        sp -= 1;
        let (cv, is_true) = work.get(sp).copied().unwrap_or((NONE, true));
        if cv == NONE {
            continue;
        }
        let (raw, flipped) = BoolMode::FreezeUnflagged.unwrap_bool_cond(view, cv);
        let eff_true = is_true ^ flipped;
        let ri = to_idx(raw);
        if ri >= view.len() {
            continue;
        }
        let op = view.op(ri);
        if op == Op::And && eff_true {
            let pos = to_idx(at(view.data, ri));
            let (l, r) = (at(view.extra, pos), at(view.extra, pos + 1));
            if sp < work.len() {
                set_at(&mut work, sp, (l, true));
                sp += 1;
            }
            if sp < work.len() {
                set_at(&mut work, sp, (r, true));
                sp += 1;
            }
        } else if op == Op::Or && !eff_true {
            let pos = to_idx(at(view.data, ri));
            let (l, r) = (at(view.extra, pos), at(view.extra, pos + 1));
            if sp < work.len() {
                set_at(&mut work, sp, (l, false));
                sp += 1;
            }
            if sp < work.len() {
                set_at(&mut work, sp, (r, false));
                sp += 1;
            }
        } else if op == Op::Icmp {
            let cat = to_idx(at(view.data, ri));
            if let Some(ic) = IntCond::from_word(at(view.extra, cat)) {
                let (a, b) = (at(view.extra, cat + 1), at(view.extra, cat + 2));
                let cond = if eff_true { ic } else { ic.invert() };
                let rel = AssumeRel { cond, a, b };
                if !out.iter().any(|&x| x == rel) {
                    out.push(rel);
                }
            }
        }
    }
}

/// Collects relational facts from `Op::Assume` instructions along the dominator chain ending at
/// `preheader` (bounded walk, unpacking up to 8 `Op::And` conjuncts per assume).
pub(super) fn collect_dominating_assumes<'a, A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgAnalysis<A>,
    preheader: u32,
    alloc: Alloc<'a>,
) -> GuardedVec<'a, AssumeRel> {
    let mut out = scratch_vec(0, alloc);
    let mut cur = preheader;
    for _ in 0..64 {
        if to_idx(cur) >= view.blocks() {
            break;
        }
        for inst in view.block(Block(cur)) {
            if view.op(inst) != Op::Assume {
                continue;
            }
            let cond_val = at(view.data, inst);
            extract_scratch_rels(view, cond_val, true, &mut out);
            if out.len() == MAX_ASSUMPTION_FACTS {
                return out;
            }
        }
        if cur == 0 {
            break;
        }
        let next = cfg.idom(cur);
        if next == NONE || next == cur {
            break;
        }
        cur = next;
    }
    out
}

/// Returns `true` if any dominating `Op::Assume` proves `lhs <=u rhs` (or `lhs <u rhs`).
pub(crate) fn assumes_prove_ule(view: &View<'_>, assumes: &[AssumeRel], lhs: u32, rhs: u32) -> bool {
    for &f in assumes {
        let ok = if same_val_or_const(view, f.a, lhs) && same_val_or_const(view, f.b, rhs) {
            matches!(f.cond, IntCond::Ult | IntCond::Ule | IntCond::Eq)
        } else if same_val_or_const(view, f.a, rhs) && same_val_or_const(view, f.b, lhs) {
            matches!(f.cond, IntCond::Ugt | IntCond::Uge | IntCond::Eq)
        } else {
            false
        };
        if ok {
            return true;
        }
    }
    false
}

/// Returns `true` if any dominating `Op::Assume` proves `lhs <u rhs`.
pub(crate) fn assumes_prove_ult(view: &View<'_>, assumes: &[AssumeRel], lhs: u32, rhs: u32) -> bool {
    for &f in assumes {
        let ok = if same_val_or_const(view, f.a, lhs) && same_val_or_const(view, f.b, rhs) {
            f.cond == IntCond::Ult
        } else if same_val_or_const(view, f.a, rhs) && same_val_or_const(view, f.b, lhs) {
            f.cond == IntCond::Ugt
        } else {
            false
        };
        if ok {
            return true;
        }
    }
    false
}

/// Returns the provable unsigned `[lo, hi]` range of `tv` at `block` from [`ValueInfo`].
fn term_val_range(
    value_info: &ValueInfo<'_>,
    block: Block,
    tv: TermVal,
) -> (u128, u128) {
    match tv {
        TermVal::Const(c) => (u128::from(c), u128::from(c)),
        TermVal::Inv(v) => {
            let r = value_info.range(block, to_idx(v));
            (r.lo, r.hi)
        }
    }
}

/// A rectangular domain has its maximum at the last corner for the
/// nonnegative coefficients accepted by eval_idx_expr. Keep the proof in
/// mathematical integers even for i32, where a wide stride may truncate.
fn affine_corner(ty: Ty, outer: u128, inner: u128, stride: u128, offset: u64, len: u128) -> bool {
    if outer == 0 || inner == 0 {
        return true;
    }
    let Ok(last) = u64::try_from(outer - 1) else { return false };
    let Ok(scale) = u64::try_from(stride) else { return false };
    let Ok(bias) = u64::try_from(inner - 1) else { return false };
    let Some(bias) = bias.checked_add(offset) else { return false };
    let Ok(len) = u64::try_from(len) else { return false };
    let max = if ty == Ty::I32 { u64::from(u32::MAX) } else { u64::MAX };
    crate::polyhedral::affine_in_bounds(last, scale, bias, len, max)
}

fn is_guard_trivially_true(
    view: &View<'_>,
    value_info: &ValueInfo<'_>,
    preheader: Block,
    assumes: &[AssumeRel],
    guard: GuardCond,
) -> bool {
    match guard {
        GuardCond::Bound1D { start: TermVal::Const(0), offset: 0, bound, len, .. } => {
            if bound == len || bound == TermVal::Const(0) {
                return true;
            }
            let (_, b_hi) = term_val_range(value_info, preheader, bound);
            let (l_lo, _) = term_val_range(value_info, preheader, len);
            if b_hi <= l_lo {
                return true;
            }
            match (bound, len) {
                (TermVal::Const(b), TermVal::Const(l)) => b <= l,
                (TermVal::Inv(bv), TermVal::Inv(lv)) => {
                    proves_ule(view, bv, lv)
                        || assumes_prove_ule(view, assumes, bv, lv)
                        || value_info.eval_icmp(preheader, IntCond::Ule, to_idx(bv), to_idx(lv)) == Some(true)
                }
                (TermVal::Inv(bv), TermVal::Const(l)) => {
                    Unflagged.const_u64(view, to_idx(bv)).is_some_and(|b| b <= l)
                        || b_hi <= u128::from(l)
                }
                (TermVal::Const(b), TermVal::Inv(lv)) => {
                    u128::from(b) <= l_lo
                        || Unflagged.const_u64(view, to_idx(lv)).is_some_and(|l| b <= l)
                }
            }
        }
        GuardCond::Bound1D { ty, start: TermVal::Const(0), offset, bound, len, .. } => {
            let (_, b_hi) = term_val_range(value_info, preheader, bound);
            let (l_lo, _) = term_val_range(value_info, preheader, len);
            affine_corner(ty, b_hi, 1, 1, offset, l_lo)
        }
        GuardCond::Bound2D { ty, bound_outer, outer_signed, bound_inner, inner_signed, stride, offset, len } => {
            if is_const_empty_bound(bound_outer, ty, outer_signed)
                || is_const_empty_bound(bound_inner, ty, inner_signed)
            {
                return true;
            }
            let (_, bo_hi) = term_val_range(value_info, preheader, bound_outer);
            let (_, bi_hi) = term_val_range(value_info, preheader, bound_inner);
            let (_, st_hi) = term_val_range(value_info, preheader, stride);
            let (l_lo, _) = term_val_range(value_info, preheader, len);
            affine_corner(ty, bo_hi, bi_hi, st_hi, offset, l_lo)
        }
        GuardCond::BoundMax { max_val, len, .. } => {
            let (l_lo, _) = term_val_range(value_info, preheader, len);
            if u128::from(max_val) < l_lo {
                return true;
            }
            match len {
                TermVal::Const(l) => max_val < l,
                TermVal::Inv(lv) => Unflagged.const_u64(view, to_idx(lv)).is_some_and(|l| max_val < l),
            }
        }
        GuardCond::Bound1D { .. } => false,
    }
}

/// One in-loop bounds-check `Op::Br` to replace with `Op::Jump(ok_blk, ok_args)` in `L_fast`.
#[derive(Clone, Copy, Debug)]
struct HoistedBranch {
    br_inst: usize,
    ok_is_then: bool,
    trap_blk: u32,
}

/// Normalizes an in-loop bounds-check `Op::Br` (unsigned, or signed with a nonnegative constant length, including boolean
/// negations via `Not`/`Xor(_, 1)`/`Icmp(Eq|Ne, zext(i1), 0|1)`) with one panic-sink target into
/// `(ok_is_then, trap_blk, idx, len, ty)`.
fn parse_bounds_check_br(
    view: &View<'_>,
    term: usize,
    outer_in_loop: &[bool],
) -> Option<(bool, u32, u32, u32, Ty)> {
    if view.op(term) != Op::Br {
        return None;
    }
    let pos = to_idx(at(view.data, term));
    let cond_val = at(view.extra, pos);
    let t_blk = at(view.extra, pos + 1);
    let t_argc = to_idx(at(view.extra, pos + 2));
    let e_at = pos + 3 + t_argc;
    let e_blk = at(view.extra, e_at);

    let (ok_is_then, trap_blk) = if at(outer_in_loop, to_idx(t_blk)) && is_panic_sink_block(view, e_blk, outer_in_loop) {
        (true, e_blk)
    } else if at(outer_in_loop, to_idx(e_blk)) && is_panic_sink_block(view, t_blk, outer_in_loop) {
        (false, t_blk)
    } else {
        return None;
    };

    let (inner_cond, flipped) = BoolMode::FreezeUnflagged.unwrap_bool_cond(view, cond_val);
    let ci = to_idx(inner_cond);
    if view.op(ci) != Op::Icmp || at(view.flags, ci) != 0 {
        return None;
    }
    let cat = to_idx(at(view.data, ci));
    let cond = IntCond::from_word(at(view.extra, cat))?;
    let (lhs, rhs) = (at(view.extra, cat + 1), at(view.extra, cat + 2));
    let ty = Ty(at(view.tys, to_idx(lhs)));
    if (ty != Ty::I64 && ty != Ty::I32) || Ty(at(view.tys, to_idx(rhs))) != ty {
        return None;
    }

    let pred = if ok_is_then ^ flipped { cond } else { cond.invert() };
    let (idx, len) = match pred {
        IntCond::Ult | IntCond::Slt => (lhs, rhs),
        IntCond::Ugt | IntCond::Sgt => (rhs, lhs),
        IntCond::Eq | IntCond::Ne | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge => return None,
    };
    // For signed checks the unsigned proof is sufficient only when len is
    // nonnegative in the comparison width. Negative indices then cannot pass
    // the unsigned guard, and the original comparison stays in the slow loop.
    if matches!(pred, IntCond::Slt | IntCond::Sgt) {
        let sign_bit = if ty == Ty::I32 { 1u64 << 31 } else { 1u64 << 63 };
        if Unflagged.const_u64(view, to_idx(len))? >= sign_bit {
            return None;
        }
    }

    Some((ok_is_then, trap_blk, idx, len, ty))
}

fn build_guard_cond(expr: IdxExpr, active_loops: &[ActiveLoop], len: TermVal, ty: Ty) -> Option<GuardCond> {
    match expr {
        IdxExpr::Linear { active_idx, offset } => {
            if !fits_in_ty(offset, ty) {
                return None;
            }
            let lp = active_loops.get(active_idx).copied()?;
            Some(GuardCond::Bound1D {
                ty,
                start: lp.start,
                is_signed: lp.is_signed,
                bound: lp.bound,
                offset,
                len,
            })
        }
        IdxExpr::Scaled { active_idx, stride, offset } => {
            if !fits_in_ty(offset, ty) || matches!(stride, TermVal::Const(c) if !fits_in_ty(c, ty)) {
                return None;
            }
            let outer = active_loops.get(active_idx).copied()?;
            if outer.start != TermVal::Const(0) {
                return None;
            }
            Some(GuardCond::Bound2D {
                ty,
                bound_outer: outer.bound,
                outer_signed: outer.is_signed,
                bound_inner: TermVal::Const(1),
                inner_signed: false,
                stride,
                offset,
                len,
            })
        }
        IdxExpr::Affine2D { outer_active, stride, inner_active, offset } => {
            if !fits_in_ty(offset, ty) || matches!(stride, TermVal::Const(c) if !fits_in_ty(c, ty)) {
                return None;
            }
            let outer = active_loops.get(outer_active).copied()?;
            let inner = active_loops.get(inner_active).copied()?;
            if outer.start != TermVal::Const(0) || inner.start != TermVal::Const(0) {
                return None;
            }
            Some(GuardCond::Bound2D {
                ty,
                bound_outer: outer.bound,
                outer_signed: outer.is_signed,
                bound_inner: inner.bound,
                inner_signed: inner.is_signed,
                stride,
                offset,
                len,
            })
        }
        IdxExpr::Bounded { max_val } => {
            if !fits_in_ty(max_val, ty) {
                return None;
            }
            Some(GuardCond::BoundMax { ty, max_val, len })
        }
        IdxExpr::Const(_) | IdxExpr::Inv(_) | IdxExpr::Unknown => None,
    }
}

// ---------------------------------------------------------------------------
// Candidate Selection & Escaped-Value / Slow-Only-Sink Analysis
// ---------------------------------------------------------------------------

struct VersionPlan<'a> {
    preheader: u32,
    header: u32,
    preheader_is_jump: bool,
    pre_args: GuardedVec<'a, u32>,
    loop_blocks: GuardedVec<'a, u32>,
    in_loop: GuardedVec<'a, bool>,
    checks: GuardedVec<'a, HoistedBranch>,
    unique_guards: GuardedVec<'a, GuardCond>,
    slow_only_sinks: GuardedVec<'a, bool>,
    direct_exit: Option<u32>,
    escaped_vals: GuardedVec<'a, u32>,
}

fn find_version_plan<'a, A: Allocator + Copy>(
    view: &View<'_>,
    opts: BceHoistOpts,
    alloc: A,
    wave_alloc: Alloc<'a>,
) -> Option<VersionPlan<'a>> {
    let blocks = view.blocks();
    // Bound repeated CFG construction and range analysis, including newly cloned blocks.
    if !within_nest_budget(view)
        || opts.max_checks == 0
        || opts.max_loop_blocks == 0
        || opts.max_loop_insts == 0
    {
        return None;
    }

    let cfg = CfgInfo::build(view, alloc, wave_alloc);
    let (mut counted, loop_header_or_exit_br) = discover_counted_loops(view, &cfg, wave_alloc);
    if counted.is_empty() {
        return None;
    }
    BrandedAlloc::scope(alloc, |balloc| {
    let value_info = LinearGuard::new(ValueInfo::analyze(*view, balloc), |v| v.free(balloc));
    let mut defined = None;

    // Order candidate loops outermost-first (descending block count, deterministic tie-break on header).
    let mut order = scratch_vec::<usize>(counted.len(), wave_alloc);
    for idx in 0..counted.len() {
        order.push(idx);
    }
    order.sort_unstable_by(|&a, &b| {
        let la = counted.get(a);
        let lb = counted.get(b);
        let ba = la.map_or(0, |l| l.loop_blocks.len());
        let bb = lb.map_or(0, |l| l.loop_blocks.len());
        let ha = la.map_or(0, |l| l.header);
        let hb = lb.map_or(0, |l| l.header);
        bb.cmp(&ba).then_with(|| ha.cmp(&hb))
    });

    // Discovery emits at most one loop per header, in ascending block order.
    let mut loop_at_header = scratch_filled(blocks, None, wave_alloc);
    for (li, lp) in counted.iter().enumerate() {
        set_at(&mut loop_at_header, to_idx(lp.header), Some(li));
    }

    'candidates: for &cand_idx in order.iter() {
        let Some(outer) = counted.get(cand_idx) else {
            continue;
        };

        // Enforce entry-block separation and loop-versioning budget.
        if at(&outer.in_loop, 0) || outer.loop_blocks.len() > opts.max_loop_blocks {
            continue;
        }
        let mut total_insts = 0usize;
        for &bb in outer.loop_blocks.iter() {
            total_insts += view.block(Block(bb)).len();
        }
        if total_insts > opts.max_loop_insts {
            continue;
        }

        // Verify all `pre_args` are defined outside `outer.in_loop` and dominate `outer.preheader`.
        if outer.pre_args.iter().any(|&a| {
            let ab = at(&cfg.inst_block, to_idx(a));
            at(&outer.in_loop, to_idx(ab)) || !cfg.dominates(ab, outer.preheader)
        }) {
            continue;
        }

        // Pre-collect all counted loops nested inside `outer` whose `start` & `bound` are
        // invariant to `outer` (putting `outer` first so `active_at_blk.first()` is `outer`).
        let mut nested_loops = scratch_vec::<(usize, ActiveLoop)>(0, wave_alloc);
        let push_active = |li: usize, lp: &CountedLoop<'_>, dst: &mut GuardedVec<'_, (usize, ActiveLoop)>| {
            let Some(start_tv) =
                classify_invariant(view, lp.start, lp.iv_ty, &outer.in_loop, outer.preheader, &cfg)
            else {
                return;
            };
            let Some(bound_tv) =
                classify_invariant(view, lp.bound, lp.iv_ty, &outer.in_loop, outer.preheader, &cfg)
            else {
                return;
            };
            let mut scaled_ivs = [(NONE, TermVal::Const(0)); 2];
            let mut scaled_iv_len = 0usize;
            for &(siv, stride_v) in lp.scaled_ivs.iter().take(lp.scaled_iv_len) {
                if let Some(st_tv) =
                    classify_invariant(view, stride_v, lp.iv_ty, &outer.in_loop, outer.preheader, &cfg)
                {
                    set_at(&mut scaled_ivs, scaled_iv_len, (siv, st_tv));
                    scaled_iv_len += 1;
                }
            }
            dst.push((
                li,
                ActiveLoop {
                    iv_inst: lp.iv_inst,
                    iv_ty: lp.iv_ty,
                    start: start_tv,
                    bound: bound_tv,
                    is_signed: lp.is_signed,
                    scaled_ivs,
                    scaled_iv_len,
                },
            ));
        };
        push_active(cand_idx, outer, &mut nested_loops);
        // A natural loop contains every predecessor of each non-header member.
        // From an inner header that closure includes its latches and body:
        // the inner header cannot dominate the distinct outer header.
        for &bb in outer.loop_blocks.iter() {
            if bb == outer.header {
                continue;
            }
            if let Some(li) = at(&loop_at_header, to_idx(bb)) {
                let lp = counted.get(li)?;
                push_active(li, lp, &mut nested_loops);
            }
        }

        // Collect dominating `Op::Assume` relations at `outer.preheader` once for this nest.
        let preheader_blk = Block(outer.preheader);
        let preheader_assumes = collect_dominating_assumes(view, &cfg.graph, outer.preheader, wave_alloc);

        // Scan every block in `outer.loop_blocks` for hoistable bounds-check branches.
        let mut checks = scratch_vec(0, wave_alloc);
        let mut unique_guards = scratch_vec(0, wave_alloc);
        let mut seen_unique_guards = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut active_at_blk = scratch_vec::<ActiveLoop>(nested_loops.len(), wave_alloc);

        for &bb in outer.loop_blocks.iter() {
            // Never mistake a natural loop's own header/latch exit branch for a bounds check!
            if at(&loop_header_or_exit_br, to_idx(bb)) {
                continue;
            }
            let term = view.terminator(Block(bb));
            let Some((ok_is_then, trap_blk, idx_val, len_val, ty)) =
                parse_bounds_check_br(view, term, &outer.in_loop)
            else {
                continue;
            };
            if view.op(to_idx(idx_val)) == Op::Uninit || view.op(to_idx(len_val)) == Op::Uninit {
                continue;
            }
            if checks.len() >= opts.max_checks {
                break;
            }
            let check = HoistedBranch { br_inst: term, ok_is_then, trap_blk };
            let known = value_info.eval_icmp(Block(bb), IntCond::Ult, to_idx(idx_val), to_idx(len_val)) == Some(true)
                || assumes_prove_ult(view, preheader_assumes.as_slice(), idx_val, len_val);
            let Some(len_tv) = classify_invariant(view, len_val, ty, &outer.in_loop, outer.preheader, &cfg) else {
                if known {
                    checks.push(check);
                }
                continue;
            };

            // Active counted loops containing `bb`.
            active_at_blk.clear();
            for &(li, al) in nested_loops.iter() {
                if counted.get(li).is_some_and(|lp| at(&lp.in_loop, to_idx(bb))) {
                    active_at_blk.push(al);
                }
            }
            if active_at_blk.is_empty() || active_at_blk.len() > 3 {
                continue;
            }

            let expr = match eval_idx_expr(
                view,
                idx_val,
                ty,
                active_at_blk.as_slice(),
                &outer.in_loop,
                outer.preheader,
                &cfg,
            ) {
                IdxExpr::Unknown => {
                    let type_max = if scalar_int_width(ty, view.head.ptr_bits) == 32 {
                        u64::from(u32::MAX)
                    } else {
                        u64::MAX
                    };
                    let vi_max = value_info
                        .max_u64(Block(bb), to_idx(idx_val))
                        .filter(|&m| m < type_max && fits_in_ty(m, ty));
                    let combined = match (proven_bounded_max(view, idx_val), vi_max) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (Some(a), None) => Some(a),
                        (None, Some(b)) => Some(b),
                        (None, None) => None,
                    };
                    match combined {
                        Some(max_val) => IdxExpr::Bounded { max_val },
                        None => IdxExpr::Unknown,
                    }
                }
                other @ (IdxExpr::Const(_) | IdxExpr::Inv(_) | IdxExpr::Linear { .. }
                    | IdxExpr::Scaled { .. } | IdxExpr::Affine2D { .. } | IdxExpr::Bounded { .. }) => other,
            };
            let Some(guard) = build_guard_cond(expr, active_at_blk.as_slice(), len_tv, ty) else {
                if known {
                    checks.push(check);
                }
                continue;
            };
            let proved = is_guard_trivially_true(
                view,
                &value_info,
                preheader_blk,
                preheader_assumes.as_slice(),
                guard,
            );
            // A failed constant guard can never select the fast path. Keep
            // the original check even if the wrapped result looks favorable.
            if !proved && matches!(guard,
                GuardCond::Bound2D {
                    bound_outer: TermVal::Const(_), bound_inner: TermVal::Const(_),
                    stride: TermVal::Const(_), len: TermVal::Const(_), ..
                } | GuardCond::Bound1D {
                    start: TermVal::Const(0), bound: TermVal::Const(_), len: TermVal::Const(_), ..
                } | GuardCond::BoundMax { len: TermVal::Const(_), .. }
            ) {
                continue;
            }
            checks.push(check);
            if !proved && !known && seen_unique_guards.insert(guard) {
                unique_guards.push(guard);
            }
        }

        if checks.is_empty() {
            continue;
        }

        // Dispatch runs even if the loop (or an inner loop) never executes.
        // Dominance alone does not make a forwarded length or stride safe
        // to read here. Static elimination introduces no such observation.
        if !unique_guards.is_empty() {
            let facts = defined.get_or_insert_with(|| {
                super::stream_fusion::known_defined(view, |b| !cfg.graph.preds(to_u32(b)).is_empty(), wave_alloc)
            });
            let safe = |term| match term {
                TermVal::Const(_) => true,
                TermVal::Inv(v) => at(facts, to_idx(v)),
            };
            if !unique_guards.iter().all(|&guard| match guard {
                GuardCond::Bound1D { start, bound, len, .. } => safe(start) && safe(bound) && safe(len),
                GuardCond::Bound2D { bound_outer, bound_inner, stride, len, .. } => {
                    safe(bound_outer) && safe(bound_inner) && safe(stride) && safe(len)
                }
                GuardCond::BoundMax { len, .. } => safe(len),
            }) {
                continue;
            }
        }

        // Identify which outside blocks are reached ONLY via hoisted-out panic edges (`slow_only_sinks`).
        let mut fast_reaches_outside = scratch_filled(blocks, false, wave_alloc);
        let mut slow_reaches_outside = scratch_filled(blocks, false, wave_alloc);
        let mut trap_targets = scratch_filled(blocks, false, wave_alloc);
        let mut folded_checks = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        for &ch in checks.iter() {
            folded_checks.insert(ch.br_inst, ch);
            set_at(&mut trap_targets, to_idx(ch.trap_blk), true);
        }

        for &bb in outer.loop_blocks.iter() {
            let term = view.terminator(Block(bb));
            let folded = folded_checks.get(&term).copied();
            let mut remaining_trap = false;
            each(view, term, |item| {
                if let Item::Edge(edge) = item {
                    if at(&outer.in_loop, to_idx(edge.block)) {
                        return;
                    }
                    set_at(&mut slow_reaches_outside, to_idx(edge.block), true);
                    let is_folded_trap = folded.is_some_and(|ch| {
                        (ch.ok_is_then && edge.ordinal == 1) || (!ch.ok_is_then && edge.ordinal == 0)
                    });
                    if !is_folded_trap {
                        set_at(&mut fast_reaches_outside, to_idx(edge.block), true);
                        if is_panic_sink_block(view, edge.block, &outer.in_loop) {
                            remaining_trap = true;
                        }
                    }
                }
            });
            // A surviving panic branch still blocks vectorization. Inspect actual fast
            // edges so unsupported conditions and checks past max_checks count too.
            if remaining_trap {
                continue 'candidates;
            }
        }

        let mut slow_only_sinks = scratch_filled(blocks, false, wave_alloc);
        for b in 1..blocks {
            if !at(&outer.in_loop, b) && at(&trap_targets, b) && !at(&fast_reaches_outside, b) {
                let ps = cfg.graph.preds(to_u32(b));
                let all_preds_in_loop =
                    !ps.is_empty() && ps.iter().all(|&p| at(&outer.in_loop, to_idx(p)));
                if all_preds_in_loop {
                    set_at(&mut slow_only_sinks, b, true);
                }
            }
        }
        // Sink membership only grows. Resume each predecessor scan at its
        // first unmarked block so even a wide join advances at most once per edge.
        let mut sink_prefix = scratch_filled(blocks, 0usize, wave_alloc);
        let max_sink_rounds = blocks.min(32);
        for _ in 0..max_sink_rounds {
            let mut changed = false;
            for b in 1..blocks {
                if !at(&slow_only_sinks, b) {
                    continue;
                }
                for &succ in cfg.graph.succs(to_u32(b)) {
                    let nb = to_idx(succ);
                    if nb != 0
                        && !at(&outer.in_loop, nb)
                        && !at(&slow_only_sinks, nb)
                        && !at(&fast_reaches_outside, nb)
                    {
                        let ps = cfg.graph.preds(succ);
                        let mut prefix = at(&sink_prefix, nb);
                        while prefix < ps.len() && at(&slow_only_sinks, to_idx(at(ps, prefix))) {
                            prefix += 1;
                        }
                        set_at(&mut sink_prefix, nb, prefix);
                        if !ps.is_empty() && prefix == ps.len() {
                            set_at(&mut slow_only_sinks, nb, true);
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Collect values defined inside `outer.in_loop` directly used in non-`slow_only_sinks` outside blocks.
        let mut escaped_vals = scratch_vec(0, wave_alloc);
        let mut seen_escaped_vals = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut escape_use_blocks = scratch_vec(0, wave_alloc);
        let mut uses_escape = scratch_filled(blocks, false, wave_alloc);
        for b in 0..blocks {
            if at(&outer.in_loop, b) || at(&slow_only_sinks, b) {
                continue;
            }
            let b32 = to_u32(b);
            for inst in view.block(Block(b32)) {
                for_each_use(view, inst, |v| {
                    if at(&outer.in_loop, to_idx(at(&cfg.inst_block, to_idx(v)))) {
                        if seen_escaped_vals.insert(v) {
                            escaped_vals.push(v);
                        }
                        if !at(&uses_escape, b) {
                            set_at(&mut uses_escape, b, true);
                            escape_use_blocks.push(b32);
                        }
                    }
                });
            }
        }

        let mut shared_exits = scratch_vec::<u32>(0, wave_alloc);
        for b in 0..blocks {
            let b32 = to_u32(b);
            let is_trap_only = at(&trap_targets, b)
                && !at(&fast_reaches_outside, b)
                && !at(&uses_escape, b);
            if !at(&outer.in_loop, b)
                && !at(&slow_only_sinks, b)
                && !is_trap_only
                && (at(&fast_reaches_outside, b) || at(&slow_reaches_outside, b))
            {
                shared_exits.push(b32);
            }
        }

        let direct_exit = if escaped_vals.is_empty() {
            None
        } else if let [ex] = shared_exits.as_slice() {
            let ex = *ex;
            let ps = cfg.graph.preds(ex);
            let ex_ok = ex != 0
                && !view.block_kind(Block(ex)).is_landing()
                && !ps.is_empty()
                && ps.iter().all(|&p| {
                    at(&outer.in_loop, to_idx(p))
                        && matches!(view.op(view.terminator(Block(p))), Op::Jump | Op::Br | Op::Switch)
                })
                && escape_use_blocks.iter().all(|&ub| cfg.dominates(ex, ub));
            if ex_ok {
                Some(ex)
            } else {
                continue;
            }
        } else {
            continue;
        };

        // preds() excludes dead sources. Their edges are still copied and
        // cannot target a removed header or omit new exit parameters.
        if !unique_guards.is_empty() && cfg.graph.rpo.len() != blocks {
            for b in 0..blocks {
                let src = to_u32(b);
                if !cfg.graph.is_reachable(src) && cfg.graph.succs(src).iter().any(|&dst| {
                    at(&outer.in_loop, to_idx(dst)) || direct_exit == Some(dst)
                }) {
                    continue 'candidates;
                }
            }
        }
        let outer = counted.remove_swap(cand_idx);
        return Some(VersionPlan {
            preheader: outer.preheader,
            header: outer.header,
            preheader_is_jump: outer.preheader_is_jump,
            pre_args: outer.pre_args,
            loop_blocks: outer.loop_blocks,
            in_loop: outer.in_loop,
            checks,
            unique_guards,
            slow_only_sinks,
            direct_exit,
            escaped_vals,
        });
    }

    None
    })
}

// ---------------------------------------------------------------------------
// Guard Emission & Loop Versioning Rewrite
// ---------------------------------------------------------------------------

#[inline]
fn emit_term_val<A: Allocator>(func: &mut Func<A>, ty: Ty, tv: TermVal, val_map_out: &[u32], loc: u32) -> u32 {
    match tv {
        TermVal::Const(c) => push_iconst_at(func.head.ptr_bits, func, ty, c, loc),
        TermVal::Inv(v) => at(val_map_out, to_idx(v)),
    }
}

fn emit_guard_cond<A: Allocator>(
    func: &mut Func<A>,
    guard: GuardCond,
    val_map_out: &[u32],
    loc: u32,
) -> u32 {
    match guard {
        GuardCond::Bound1D { ty, start, is_signed, bound, offset, len } => {
            let bound_v = emit_term_val(func, ty, bound, val_map_out, loc);
            let len_v = emit_term_val(func, ty, len, val_map_out, loc);
            let mut acc = push_icmp_at(func, IntCond::Ule, Ty::I1, bound_v, len_v, loc);

            if start != TermVal::Const(0) {
                let start_v = emit_term_val(func, ty, start, val_map_out, loc);
                if is_signed {
                    let zero_v = push_iconst_at(func.head.ptr_bits, func, ty, 0, loc);
                    let non_neg = push_icmp_at(func, IntCond::Sge, Ty::I1, start_v, zero_v, loc);
                    let ordered = push_icmp_at(func, IntCond::Sle, Ty::I1, start_v, bound_v, loc);
                    let s_ok = push_bin_at(func, Op::And, Flags::NONE, Ty::I1, non_neg, ordered, loc);
                    acc = push_bin_at(func, Op::And, Flags::NONE, Ty::I1, s_ok, acc, loc);
                } else {
                    let ordered = push_icmp_at(func, IntCond::Ule, Ty::I1, start_v, bound_v, loc);
                    acc = push_bin_at(func, Op::And, Flags::NONE, Ty::I1, ordered, acc, loc);
                }
            }

            if offset > 0 {
                let rem = push_bin_at(func, Op::Sub, Flags::NONE, ty, len_v, bound_v, loc);
                let off_v = push_iconst_at(func.head.ptr_bits, func, ty, offset, loc);
                let off_ok = push_icmp_at(func, IntCond::Uge, Ty::I1, rem, off_v, loc);
                acc = push_bin_at(func, Op::And, Flags::NONE, Ty::I1, acc, off_ok, loc);
            }
            acc
        }
        GuardCond::Bound2D { ty, bound_outer, outer_signed, bound_inner, inner_signed, stride, offset, len } => {
            let bo_v = emit_term_val(func, ty, bound_outer, val_map_out, loc);
            let bi_is_one = bound_inner == TermVal::Const(1);
            let bi_same_as_bo = bound_inner == bound_outer;
            let bi_v = if bi_same_as_bo {
                bo_v
            } else if bi_is_one {
                NONE
            } else {
                emit_term_val(func, ty, bound_inner, val_map_out, loc)
            };
            let st_v = if stride == bound_outer {
                bo_v
            } else if !bi_is_one && stride == bound_inner {
                bi_v
            } else {
                emit_term_val(func, ty, stride, val_map_out, loc)
            };
            let len_v = emit_term_val(func, ty, len, val_map_out, loc);

            let zero_v = push_iconst_at(func.head.ptr_bits, func, ty, 0, loc);
            let bo_empty_cond = if outer_signed { IntCond::Sle } else { IntCond::Eq };
            let bo_empty = push_icmp_at(func, bo_empty_cond, Ty::I1, bo_v, zero_v, loc);
            let empty = if bi_is_one || (bi_same_as_bo && inner_signed == outer_signed) {
                bo_empty
            } else {
                let bi_empty_cond = if inner_signed { IntCond::Sle } else { IntCond::Eq };
                let bi_empty = push_icmp_at(func, bi_empty_cond, Ty::I1, bi_v, zero_v, loc);
                push_bin_at(func, Op::Or, Flags::NONE, Ty::I1, bo_empty, bi_empty, loc)
            };

            // Exact overflow-free upper-bound guard:
            //   max_a = bound_outer - 1, max_b = bound_inner - 1
            //   umulhi(max_a, stride) == 0 && (max_a * stride + max_b + offset) <u len (no wrap).
            let one_v = push_iconst_at(func.head.ptr_bits, func, ty, 1, loc);
            let max_a = push_bin_at(func, Op::Sub, Flags::NONE, ty, bo_v, one_v, loc);
            let hi = push_bin_at(func, Op::Umulhi, Flags::NONE, ty, max_a, st_v, loc);
            let mul_ok = push_icmp_at(func, IntCond::Eq, Ty::I1, hi, zero_v, loc);
            let prod = push_bin_at(func, Op::Mul, Flags::NONE, ty, max_a, st_v, loc);

            let (mut sum, mut in_bounds) = if bi_is_one {
                (prod, mul_ok)
            } else {
                let max_b = if bi_same_as_bo {
                    max_a
                } else {
                    push_bin_at(func, Op::Sub, Flags::NONE, ty, bi_v, one_v, loc)
                };
                let s = push_bin_at(func, Op::Add, Flags::NONE, ty, prod, max_b, loc);
                let add_ok = push_icmp_at(func, IntCond::Uge, Ty::I1, s, prod, loc);
                (s, push_bin_at(func, Op::And, Flags::NONE, Ty::I1, mul_ok, add_ok, loc))
            };

            if offset > 0 {
                let off_v = push_iconst_at(func.head.ptr_bits, func, ty, offset, loc);
                let s2 = push_bin_at(func, Op::Add, Flags::NONE, ty, sum, off_v, loc);
                let off_ok = push_icmp_at(func, IntCond::Uge, Ty::I1, s2, sum, loc);
                in_bounds = push_bin_at(func, Op::And, Flags::NONE, Ty::I1, in_bounds, off_ok, loc);
                sum = s2;
            }

            let lt_len = push_icmp_at(func, IntCond::Ult, Ty::I1, sum, len_v, loc);
            in_bounds = push_bin_at(func, Op::And, Flags::NONE, Ty::I1, in_bounds, lt_len, loc);
            push_bin_at(func, Op::Or, Flags::NONE, Ty::I1, empty, in_bounds, loc)
        }
        GuardCond::BoundMax { ty, max_val, len } => {
            let len_v = emit_term_val(func, ty, len, val_map_out, loc);
            let max_v = push_iconst_at(func.head.ptr_bits, func, ty, max_val, loc);
            push_icmp_at(func, IntCond::Ult, Ty::I1, max_v, len_v, loc)
        }
    }
}

fn emit_combined_guard<A: Allocator>(
    func: &mut Func<A>,
    guards: &[GuardCond],
    val_map_out: &[u32],
    loc: u32,
) -> Option<u32> {
    let (&first, rest) = guards.split_first()?;
    let mut combined = emit_guard_cond(func, first, val_map_out, loc);
    for &g in rest {
        let g_val = emit_guard_cond(func, g, val_map_out, loc);
        combined = push_bin_at(func, Op::And, Flags::NONE, Ty::I1, combined, g_val, loc);
    }
    Some(combined)
}

fn emit_redirected_br_preheader<A: Allocator>(
    view: &View<'_>,
    term: usize,
    old_header: u32,
    dispatch_blk: u32,
    val_map: &[u32],
    blk_map_outside: &[u32],
    func: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    let src = to_idx(at(view.data, term));
    let cond_old = at(view.extra, src);
    let t_blk = at(view.extra, src + 1);
    let t_argc = to_idx(at(view.extra, src + 2));
    let e_at = src + 3 + t_argc;
    let e_blk = at(view.extra, e_at);
    let e_argc = to_idx(at(view.extra, e_at + 1));

    let dst = to_u32(func.extra.len());
    push_mapped_extra(func, val_map, cond_old, fixups);

    if t_blk == old_header {
        func.extra.push(dispatch_blk);
        func.extra.push(0);
    } else {
        func.extra.push(at(blk_map_outside, to_idx(t_blk)));
        func.extra.push(to_u32(t_argc));
        for k in 0..t_argc {
            let old = at(view.extra, src + 3 + k);
            push_mapped_extra(func, val_map, old, fixups);
        }
    }

    if e_blk == old_header {
        func.extra.push(dispatch_blk);
        func.extra.push(0);
    } else {
        func.extra.push(at(blk_map_outside, to_idx(e_blk)));
        func.extra.push(to_u32(e_argc));
        for k in 0..e_argc {
            let old = at(view.extra, e_at + 2 + k);
            push_mapped_extra(func, val_map, old, fixups);
        }
    }

    push_inst_at(
        func,
        Op::Br,
        Flags(at(view.flags, term)),
        Ty::NONE,
        dst,
        0,
        at(view.locs, term),
    );
}

fn emit_pre_jump<A: Allocator>(
    func: &mut Func<A>,
    target: u32,
    pre_args: &[u32],
    val_map_out: &[u32],
    loc: u32,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    let dst = to_u32(func.extra.len());
    func.extra.push(target);
    func.extra.push(to_u32(pre_args.len()));
    for &a in pre_args {
        push_mapped_extra(func, val_map_out, a, fixups);
    }
    push_inst_at(func, Op::Jump, Flags::NONE, Ty::NONE, dst, 0, loc);
}

/// This pass leaves unresolved operands as NONE for the verifier to diagnose in the clone.
fn patch_clone<A: Allocator>(func: &mut Func<A>, fixups: &[ValFixup], val_map: &[u32]) {
    for &fix in fixups {
        fix.write(func, at(val_map, to_idx(fix.old_val())));
    }
}

/// Clones `plan.loop_blocks` into a bounds-check-free `L_fast` (`BlockKind::Normal`) and an
/// untouched `L_slow` (`BlockKind::Cold`) behind the hoisted preheader guard, then cleans up
/// with `dead` + `coalesce_cfg`.
fn version_loop_without_bounds_checks<A: Allocator + Copy>(
    v: &View<'_>,
    plan: &VersionPlan<'_>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let blocks = v.blocks();
    let len = v.len();

    // Block layout (arbitrary input block order; block 0 remains entry block 0):
    //   1. All non-loop, non-slow-only-sink blocks `0..blocks`
    //      (`preheader` jumps or branches to `dispatch_blk`; `coalesce_cfg` merges `preheader -> dispatch` when Jump)
    //   2. `dispatch_blk` (Normal): evaluates hoisted guards (every dominator of `preheader` is already mapped!)
    //   3. `fast_pre` (Normal, Op::Jump -> fast_header) + `L_fast` blocks (Normal)
    //   4. `slow_pre` (Cold, Op::Jump -> slow_header) + `L_slow` blocks (Cold)
    //   5. `slow_only_sinks` blocks (remapped with `val_map_slow` / `blk_map_slow`)
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut blk_map_outside = scratch_filled(blocks, NONE, wave_alloc);
    let mut blk_map_fast = scratch_filled(blocks, NONE, wave_alloc);
    let mut blk_map_slow = scratch_filled(blocks, NONE, wave_alloc);

    let mut next_blk = 0u32;
    for b in 0..blocks {
        if !at(&plan.in_loop, b) && !at(&plan.slow_only_sinks, b) {
            set_at(&mut blk_map_outside, b, next_blk);
            set_at(&mut blk_map_fast, b, next_blk);
            set_at(&mut blk_map_slow, b, next_blk);
            next_blk += 1;
        }
    }

    let dispatch_blk = next_blk;
    next_blk += 1;

    let fast_pre_blk = next_blk;
    next_blk += 1;
    for &lb in plan.loop_blocks.iter() {
        set_at(&mut blk_map_fast, to_idx(lb), next_blk);
        next_blk += 1;
    }

    let slow_pre_blk = next_blk;
    next_blk += 1;
    for &lb in plan.loop_blocks.iter() {
        set_at(&mut blk_map_slow, to_idx(lb), next_blk);
        next_blk += 1;
    }

    for b in 0..blocks {
        if at(&plan.slow_only_sinks, b) {
            set_at(&mut blk_map_outside, b, next_blk);
            set_at(&mut blk_map_fast, b, next_blk);
            set_at(&mut blk_map_slow, b, next_blk);
            next_blk += 1;
        }
    }

    let mut func = v.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let mut val_map_out = scratch_filled(len, NONE, wave_alloc);
    let mut val_map_fast = scratch_filled(len, NONE, wave_alloc);
    let mut val_map_slow = scratch_filled(len, NONE, wave_alloc);

    let mut fixups_out: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let mut fixups_fast: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let mut fixups_slow: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);

    let pre_term = v.terminator(Block(plan.preheader));
    let pre_loc = at(v.locs, pre_term);

    // 1. Emit all non-loop, non-slow-only-sink blocks (block 0 stays block 0).
    for b in 0..blocks {
        if at(&plan.in_loop, b) || at(&plan.slow_only_sinks, b) {
            continue;
        }
        let b32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(v.block_kinds, b));
        let range = v.block(Block(b32));
        if b32 == plan.preheader {
            let term = range.end.saturating_sub(1);
            for inst in range.start..term {
                let nv = copy_with_exit_args(
                    v,
                    inst,
                    &val_map_out,
                    &blk_map_outside,
                    None,
                    &[],
                    &mut func,
                    &mut fixups_out,
                );
                set_at(&mut val_map_out, inst, nv);
                set_at(&mut val_map_fast, inst, nv);
                set_at(&mut val_map_slow, inst, nv);
            }
            if plan.preheader_is_jump {
                emit_pre_jump(&mut func, dispatch_blk, &[], &val_map_out, pre_loc, &mut fixups_out);
            } else {
                emit_redirected_br_preheader(
                    v,
                    term,
                    plan.header,
                    dispatch_blk,
                    &val_map_out,
                    &blk_map_outside,
                    &mut func,
                    &mut fixups_out,
                );
            }
        } else if plan.direct_exit == Some(b32) {
            let params = v.params(Block(b32));
            for inst in params.start..params.end {
                let nv = copy_with_exit_args(
                    v,
                    inst,
                    &val_map_out,
                    &blk_map_outside,
                    None,
                    &[],
                    &mut func,
                    &mut fixups_out,
                );
                set_at(&mut val_map_out, inst, nv);
            }
            for &ev in plan.escaped_vals.iter() {
                let ev_i = to_idx(ev);
                let new_param = push_inst_at(
                    &mut func,
                    Op::Param,
                    Flags::NONE,
                    Ty(at(v.tys, ev_i)),
                    0,
                    0,
                    at(v.locs, ev_i),
                );
                set_at(&mut val_map_out, ev_i, new_param);
            }
            for inst in params.end..range.end {
                let nv = copy_with_exit_args(
                    v,
                    inst,
                    &val_map_out,
                    &blk_map_outside,
                    None,
                    &[],
                    &mut func,
                    &mut fixups_out,
                );
                set_at(&mut val_map_out, inst, nv);
            }
        } else {
            for inst in range {
                let nv = copy_with_exit_args(
                    v,
                    inst,
                    &val_map_out,
                    &blk_map_outside,
                    None,
                    &[],
                    &mut func,
                    &mut fixups_out,
                );
                set_at(&mut val_map_out, inst, nv);
                set_at(&mut val_map_fast, inst, nv);
                set_at(&mut val_map_slow, inst, nv);
            }
        }
    }

    // 2. Emit `dispatch_blk`: all dominators of `plan.preheader` are already mapped in `val_map_out`.
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let guard = emit_combined_guard(&mut func, plan.unique_guards.as_slice(), &val_map_out, pre_loc)
        .ok_or(SimplifyError::Refused { inst: pre_term, what: "BCE versioning without a runtime guard" })?;
    push_br_at(&mut func, guard, fast_pre_blk, &[], slow_pre_blk, &[], pre_loc);

    // 3. Emit `fast_pre` (`BlockKind::Normal`) and `L_fast` (`BlockKind::Normal`).
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    emit_pre_jump(
        &mut func,
        at(&blk_map_fast, to_idx(plan.header)),
        plan.pre_args.as_slice(),
        &val_map_out,
        pre_loc,
        &mut fixups_out,
    );

    for &lb in plan.loop_blocks.iter() {
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(v.block_kinds, to_idx(lb)));
        let range = v.block(Block(lb));
        for inst in range {
            if let Some(ch) = plan.checks.iter().find(|c| c.br_inst == inst).copied() {
                emit_folded_br(
                    v,
                    inst,
                    ch.ok_is_then,
                    to_idx,
                    &val_map_fast,
                    &blk_map_fast,
                    plan.direct_exit,
                    plan.escaped_vals.as_slice(),
                    &mut func,
                    &mut fixups_fast,
                );
            } else {
                let nv = copy_with_exit_args(
                    v,
                    inst,
                    &val_map_fast,
                    &blk_map_fast,
                    plan.direct_exit,
                    plan.escaped_vals.as_slice(),
                    &mut func,
                    &mut fixups_fast,
                );
                set_at(&mut val_map_fast, inst, nv);
            }
        }
    }

    // 4. Emit `slow_pre` (`BlockKind::Cold`) and `L_slow` (`BlockKind::Cold`, untouched checks).
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Cold.to_byte());
    emit_pre_jump(
        &mut func,
        at(&blk_map_slow, to_idx(plan.header)),
        plan.pre_args.as_slice(),
        &val_map_out,
        pre_loc,
        &mut fixups_out,
    );

    for &lb in plan.loop_blocks.iter() {
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Cold.to_byte());
        let range = v.block(Block(lb));
        for inst in range {
            let nv = copy_with_exit_args(
                v,
                inst,
                &val_map_slow,
                &blk_map_slow,
                plan.direct_exit,
                plan.escaped_vals.as_slice(),
                &mut func,
                &mut fixups_slow,
            );
            set_at(&mut val_map_slow, inst, nv);
        }
    }

    // 5. Emit `slow_only_sinks` blocks (reached exclusively via untouched checks in `L_slow`).
    for b in 0..blocks {
        if !at(&plan.slow_only_sinks, b) {
            continue;
        }
        let b32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(v.block_kinds, b));
        let range = v.block(Block(b32));
        for inst in range {
            let nv = copy_with_exit_args(
                v,
                inst,
                &val_map_slow,
                &blk_map_slow,
                None,
                &[],
                &mut func,
                &mut fixups_slow,
            );
            set_at(&mut val_map_slow, inst, nv);
            set_at(&mut val_map_out, inst, nv);
        }
    }

    patch_clone(&mut func, fixups_out.as_slice(), &val_map_out);
    patch_clone(&mut func, fixups_fast.as_slice(), &val_map_fast);
    patch_clone(&mut func, fixups_slow.as_slice(), &val_map_slow);

    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let cleaned = dead(func.view(), alloc)?;
    coalesce_cfg(cleaned.view(), alloc)
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

/// Hoists affine slice bounds checks (`a[i]`, `a[i + c]`, `a[i * stride + j]`) out of counted
/// 1D/2D/3D safe-Rust loops via loop versioning, collapsing the bounds-check-free fast clone
/// with `dead` + `coalesce_cfg` so downstream SIMD vectorization and Auto-SME2 GEMM passes fire.
pub fn hoist_loop_bounds_checks<A: Allocator + Copy>(
    view: View<'_>,
    opts: BceHoistOpts,
    alloc: A,
) -> Result<BceHoistOutput<A>, SimplifyError> {
    verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut cur = view.to_func_in(alloc);
    let mut stats = BceHoistStats::default();

    for _ in 0..MAX_LOOPS_PER_FUNC {
        let Some(plan) = find_version_plan(&cur.view(), opts, alloc, wave_alloc) else {
            break;
        };
        let hoisted_now = to_u32(plan.checks.len());
        if plan.unique_guards.is_empty() {
            // Retargeting Br.data into one arm would leave gaps in extra.
            // Let DCE choose the proven arm while rebuilding packed operands.
            // Checks follow the sorted loop block list, hence instruction order.
            let cleaned = dead_with_branches(cur.view(), |inst| {
                let pos = plan.checks.partition_point(|check| check.br_inst < inst);
                plan.checks.get(pos).filter(|check| check.br_inst == inst).map(|check| check.ok_is_then)
            }, alloc)?;
            cur = coalesce_cfg(cleaned.view(), alloc)?;
        } else {
            cur = version_loop_without_bounds_checks(&cur.view(), &plan, alloc)?;
        }
        stats.loops_versioned = stats.loops_versioned.saturating_add(1);
        stats.checks_hoisted = stats.checks_hoisted.saturating_add(hoisted_now);
    }

    verify::verify_in(cur.view(), cur.allocator()).map_err(SimplifyError::Verify)?;
    Ok(BceHoistOutput { func: cur, stats })
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        Allocator, BceHoistOpts, Block, BlockKind, Flags, Func, IntCond, Op, SimplifyError, Ty, Unflagged,
        View, at, coalesce_cfg, dead, hoist_loop_bounds_checks, to_idx, verify,
    };
    use crate::{
        tests::{must_ok, must_some},
        Scalar,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Trap, Val},
        func::{Conv, IntrinsicId, SlotKind},
        simplify::{
            defined_param,
            gemm::{GemmOpts, SME2_GEMM_F32_INTRINSIC, SME2_GEMM_I8_I32_INTRINSIC, optimize_gemm_loops},
            vectorize::auto_vectorize_loops,
        },
    };

    #[test]
    fn affine_corner_eliminates_only_proven_checks_and_preserves_traps() {
        // n, stride or shift, field, len, shift/or, signed, eliminated, traps
        for (n, scale, offset, len, packed, signed, eliminate, traps) in [
            (4u32, 3u32, 2u32, 12u32, false, false, true, false),
            (4, 3, 2, 11, false, false, false, true),
            (4, 2, 3, 16, true, false, true, false),
            (4, 2, 3, 15, true, false, false, true),
            (4, 2, 3, 16, true, true, true, false),
            (4, 2, 3, u32::MAX, true, true, false, true),
            (0, 2, 3, 0, true, false, true, false),
            (4, 0, 2, 3, false, false, true, false),
            (1, 31, 1, 2, true, false, true, false),
            // The field overlaps a shifted bit. LIR masks a full-width shift to zero.
            (2, 2, 4, 4, true, false, false, true),
            (2, 32, 0, 1, true, false, false, true),
            // Wrapped values happen to pass. They must not justify a
            // mathematical affine proof in the unsigned i32 domain.
            (3, 31, 1, u32::MAX, true, false, false, false),
            (3, 1 << 31, 1, u32::MAX, false, false, false, false),
            (2, u32::MAX, 1, u32::MAX, false, false, false, false),
        ] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            b.set_signature(sig);
            let [entry, header, body, latch, oob, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let zero = b.iconst(Ty::I32, 0);
            let one = b.iconst(Ty::I32, 1);
            let bound = b.iconst(Ty::I32, u128::from(n));
            let stride = b.iconst(Ty::I32, u128::from(scale));
            let bias = b.iconst(Ty::I32, u128::from(offset));
            let length = b.iconst(Ty::I32, u128::from(len));
            let pred = if signed { IntCond::Slt } else { IntCond::Ult };
            b.jump((header, &[zero]));
            b.begin(header);
            let iv = b.param(Ty::I32);
            let stay = b.icmp(pred, iv, bound);
            b.br(Flags::NONE, stay, (body, &[]), (exit, &[]));
            b.begin(body);
            let mul = if packed { Op::Shl } else { Op::Mul };
            let add = if packed { Op::Or } else { Op::Add };
            let base = b.binary(mul, Flags::NONE, iv, stride);
            let idx = b.binary(add, Flags::NONE, base, bias);
            let ok = b.icmp(pred, idx, length);
            b.br(Flags::NONE, ok, (latch, &[]), (oob, &[]));
            b.begin(latch);
            let next = b.binary(Op::Add, Flags::NONE, iv, one);
            b.jump((header, &[next]));
            b.begin(oob);
            b.trap(42);
            b.begin(exit);
            b.ret(&[]);
            let orig = must_ok(b.finish_checked());
            let out = must_ok(hoist_loop_bounds_checks(orig.view(), BceHoistOpts::default_opt(), TestHeap));
            let v = out.func.view();
            must_ok(verify::verify_in(v, TestHeap));
            assert_eq!(out.stats.checks_hoisted, u32::from(eliminate));
            assert_eq!((0..v.len()).any(|i| v.op(i) == Op::Trap), !eliminate);
            assert!(!(0..v.len()).any(|i| v.op(i) == Op::Umulhi));
            let expected = must_ok(eval::run_in(orig.view(), &[], 1000, TestHeap));
            let actual = must_ok(eval::run_in(v, &[], 1000, TestHeap));
            assert_eq!(expected, actual);
            if traps {
                assert_eq!(actual, Outcome::<TestHeap>::Trapped(Trap::Code(42)));
            } else {
                assert!(matches!(actual, Outcome::Returned(_)));
            }
        }
    }

    #[test]
    fn versioning_requires_every_trap_branch_to_be_eliminated() {
        // Both checks share a sink. Eliminating the first edge must not hide the second.
        for (pred, varying_len, budget, versioned) in [
            (Some(IntCond::Ult), true, 2, false),
            (Some(IntCond::Ne), false, 2, false),
            (None, false, 2, false),
            (Some(IntCond::Ult), false, 1, false),
            (Some(IntCond::Ult), false, 2, true),
        ] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C, Variadic::No,
                &[defined_param(Ty::I64), defined_param(Ty::I64), defined_param(Ty::I64)], &[],
            );
            b.set_signature(sig);
            let [entry, header, first, second, latch, trap, exit] = [(); 7].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let a = b.param(Ty::I64);
            let b_len = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let one = b.iconst(Ty::I64, 1);
            b.jump((header, &[zero]));
            b.begin(header);
            let i = b.param(Ty::I64);
            let stay = b.icmp(IntCond::Ult, i, n);
            b.br(Flags::NONE, stay, (first, &[]), (exit, &[]));
            b.begin(first);
            let ok_a = b.icmp(IntCond::Ult, i, a);
            b.br(Flags::NONE, ok_a, (second, &[]), (trap, &[]));
            b.begin(second);
            if let Some(cond) = pred {
                let len = if varying_len { b.binary(Op::Xor, Flags::NONE, b_len, i) } else { b_len };
                let ok_b = b.icmp(cond, i, len);
                b.br(Flags::NONE, ok_b, (latch, &[]), (trap, &[]));
            } else {
                b.switch(i, (latch, &[]), &[(2, (trap, &[]))]);
            }
            b.begin(latch);
            let next = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((header, &[next]));
            b.begin(trap);
            b.trap(42);
            b.begin(exit);
            b.ret(&[]);
            let orig = must_ok(b.finish_checked());
            let opts = BceHoistOpts { max_checks: budget, ..BceHoistOpts::default_opt() };
            let out = must_ok(hoist_loop_bounds_checks(orig.view(), opts, TestHeap));
            must_ok(verify::verify_in(out.func.view(), TestHeap));
            assert_eq!(out.stats.loops_versioned, u32::from(versioned));
            assert_eq!(out.stats.checks_hoisted, if versioned { 2 } else { 0 });
            for (n, a, len) in [(0, 0, 0), (4, 4, 4), (4, 3, 4), (4, 4, 3)] {
                let args = [Val::Int(n), Val::Int(a), Val::Int(len)];
                let expected = must_ok(eval::run_in(orig.view(), &args, 1000, TestHeap));
                let actual = must_ok(eval::run_in(out.func.view(), &args, 1000, TestHeap));
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn static_elimination_packs_the_chosen_edge_arguments() {
        for pred in [IntCond::Ult, IntCond::Uge] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let [entry, header, body, latch, trap, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let zero = b.iconst(Ty::I32, 0);
            let one = b.iconst(Ty::I32, 1);
            let n = b.iconst(Ty::I32, 4);
            b.jump((header, &[zero, zero]));
            b.begin(header);
            let iv = b.param(Ty::I32);
            let total = b.param(Ty::I32);
            let stay = b.icmp(IntCond::Ult, iv, n);
            b.br(Flags::NONE, stay, (body, &[]), (exit, &[]));
            b.begin(body);
            let cond = b.icmp(pred, iv, n);
            if pred == IntCond::Ult {
                b.br(Flags::NONE, cond, (latch, &[iv]), (trap, &[]));
            } else {
                b.br(Flags::NONE, cond, (trap, &[]), (latch, &[iv]));
            }
            b.begin(latch);
            let arg = b.param(Ty::I32);
            let sum = b.binary(Op::Add, Flags::NONE, total, arg);
            let next = b.binary(Op::Add, Flags::NONE, iv, one);
            b.jump((header, &[next, sum]));
            b.begin(trap);
            b.trap(42);
            b.begin(exit);
            b.ret(&[total]);
            let original = must_ok(b.finish_checked());
            let out = must_ok(hoist_loop_bounds_checks(original.view(), BceHoistOpts::default_opt(), TestHeap));
            assert_eq!(out.stats.checks_hoisted, 1);
            for view in [original.view(), out.func.view()] {
                let result = must_ok(eval::run_in(view, &[], 128, TestHeap));
                assert!(matches!(result, Outcome::Returned(vals) if vals.as_slice() == [Val::Int(6)]));
            }
        }
    }

    #[test]
    fn zero_trip_loop_does_not_observe_an_uninitialized_length() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[defined_param(Ty::I32), Param::of(Ty::I32)], &[]);
        b.set_signature(sig);
        let [entry, header, body, latch, trap, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I32);
        let len = b.param(Ty::I32);
        let zero = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I32, 1);
        b.jump((header, &[zero]));
        b.begin(header);
        let iv = b.param(Ty::I32);
        let stay = b.icmp(IntCond::Ult, iv, n);
        b.br(Flags::NONE, stay, (body, &[]), (exit, &[]));
        b.begin(body);
        let ok = b.icmp(IntCond::Ult, iv, len);
        b.br(Flags::NONE, ok, (latch, &[]), (trap, &[]));
        b.begin(latch);
        let next = b.binary(Op::Add, Flags::NONE, iv, one);
        b.jump((header, &[next]));
        b.begin(trap);
        b.trap(42);
        b.begin(exit);
        b.ret(&[]);
        let original = must_ok(b.finish_checked());
        let out = must_ok(hoist_loop_bounds_checks(original.view(), BceHoistOpts::default_opt(), TestHeap));
        assert_eq!(out.stats.checks_hoisted, 0);
        for view in [original.view(), out.func.view()] {
            let result = must_ok(eval::run_in(view, &[Val::Int(0), Val::Uninit], 64, TestHeap));
            assert!(matches!(result, Outcome::Returned(_)));
        }
    }

    #[test]
    fn hoisting_rejects_an_invalid_branch_condition() {
        let mut func = build_safe_saxpy_f32();
        let v = func.view();
        let branch = must_some((0..v.len()).find(|&i| v.op(i) == Op::Br));
        let pos = to_idx(at(v.data, branch));
        *must_some(func.extra.get_mut(pos)) = u32::MAX;
        assert!(matches!(
            hoist_loop_bounds_checks(func.view(), BceHoistOpts::default_opt(), TestHeap),
            Err(SimplifyError::Verify(_))
        ));
    }

    #[test]
    fn bounded_i32_index_in_i64_loop_keeps_guard_operands_same_width() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[defined_param(Ty::I64), defined_param(Ty::I32)], &[]);
        b.set_signature(sig);
        let [entry, header, body, latch, oob, exit] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let len = b.param(Ty::I32);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let mask = b.iconst(Ty::I32, 15);
        b.jump((header, &[zero]));
        b.begin(header);
        let iv = b.param(Ty::I64);
        let stay = b.icmp(IntCond::Ult, iv, n);
        b.br(Flags::NONE, stay, (body, &[]), (exit, &[]));
        b.begin(body);
        let lo = b.convert(Op::Trunc, Flags::NONE, Ty::I32, iv);
        let idx = b.binary(Op::And, Flags::NONE, lo, mask);
        let ok = b.icmp(IntCond::Ult, idx, len);
        b.br(Flags::NONE, ok, (latch, &[]), (oob, &[]));
        b.begin(latch);
        let next = b.binary(Op::Add, Flags::NONE, iv, one);
        b.jump((header, &[next]));
        b.begin(oob);
        b.trap(42);
        b.begin(exit);
        b.ret(&[]);
        let orig = must_ok(b.finish_checked());
        let out = must_ok(hoist_loop_bounds_checks(orig.view(), BceHoistOpts::default_opt(), TestHeap));
        must_ok(verify::verify_in(out.func.view(), TestHeap));
        assert_eq!(out.stats.checks_hoisted, 1);
        for (n, len) in [(0, 0), (17, 16), (17, 15)] {
            let args = [Val::Int(n), Val::Int(len)];
            let expected = must_ok(eval::run_in(orig.view(), &args, 1000, TestHeap));
            let actual = must_ok(eval::run_in(out.func.view(), &args, 1000, TestHeap));
            assert_eq!(actual, expected);
        }
    }

    /// Finds an `Op::TargetIntrinsic` call matching `name` and returns its argument values.
    fn find_intrinsic_call<'a>(view: View<'a>, name: &str) -> Option<&'a [u32]> {
        for inst in 0..view.len() {
            if view.op(inst) == Op::TargetIntrinsic {
                let pos = to_idx(view.data[inst]);
                let id = IntrinsicId(view.extra[pos]);
                if view.intrinsic_name(id) == name.as_bytes() {
                    let n = to_idx(view.extra[pos + 1]);
                    return Some(&view.extra[pos + 2..pos + 2 + n]);
                }
            }
        }
        None
    }

    /// Builds a safe-Rust 1D `saxpy` (`for i in 0..n { y[i] += a * x[i]; }`) over two 32-element
    /// `f32` stack slots with explicit per-iteration slice bounds checks (`i < len_x` -> `trap 1`,
    /// `i < len_y` -> `trap 2`), returning `y[probe_idx]` for exact evaluator verification.
    fn build_safe_saxpy_f32() -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                defined_param(Ty::I64), // n
                defined_param(Ty::I64), // len_x
                defined_param(Ty::I64), // len_y
                Param::of(Ty::F32), // a
                Param::of(Ty::I64), // probe_idx
            ],
            &[Param::of(Ty::F32)],
        );
        b.set_signature(sig);

        let slot_x = b.slot(32 * 4, 4, SlotKind::Temp);
        let slot_y = b.slot(32 * 4, 4, SlotKind::Temp);
        let [entry, header, body, after_x, after_y, trap_x, trap_y, exit] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let len_x = b.param(Ty::I64);
        let len_y = b.param(Ty::I64);
        let alpha = b.param(Ty::F32);
        let probe_idx = b.param(Ty::I64);
        let px = b.slot_addr(slot_x);
        let py = b.slot_addr(slot_y);
        for k in 0..32u16 {
            let vx = b.fconst(Ty::F32, u128::from((f32::from(k) * 0.5 + 1.0).to_bits()));
            let vy = b.fconst(Ty::F32, u128::from((f32::from(k) * 1.25 - 3.0).to_bits()));
            b.store(Flags::NONE, vx, px, i32::from(k * 4), MemAttrs::aligned(2));
            b.store(Flags::NONE, vy, py, i32::from(k * 4), MemAttrs::aligned(2));
        }
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let two = b.iconst(Ty::I64, 2);
        b.jump((header, &[zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        // Bounds check 1: `i < len_x`
        b.begin(body);
        let ok_x = b.icmp(IntCond::Ult, i, len_x);
        b.br(Flags::NONE, ok_x, (after_x, &[]), (trap_x, &[]));

        // Bounds check 2: `i < len_y`
        b.begin(after_x);
        let ok_y = b.icmp(IntCond::Ult, i, len_y);
        b.br(Flags::NONE, ok_y, (after_y, &[]), (trap_y, &[]));

        b.begin(after_y);
        let off = b.binary(Op::Shl, Flags::NONE, i, two);
        let p_x = b.ptr_add(Flags::NONE, px, off);
        let p_y = b.ptr_add(Flags::NONE, py, off);
        let vx = b.load(Ty::F32, Flags::NONE, p_x, 0, MemAttrs::aligned(2));
        let vy = b.load(Ty::F32, Flags::NONE, p_y, 0, MemAttrs::aligned(2));
        let prod = b.binary(Op::Fmul, Flags::NONE, alpha, vx);
        let res = b.binary(Op::Fadd, Flags::NONE, vy, prod);
        b.store(Flags::NONE, res, p_y, 0, MemAttrs::aligned(2));
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2]));

        b.begin(trap_x);
        b.trap(1);

        b.begin(trap_y);
        b.trap(2);

        b.begin(exit);
        let probe_off = b.binary(Op::Shl, Flags::NONE, probe_idx, two);
        let probe_ptr = b.ptr_add(Flags::NONE, py, probe_off);
        let out_v = b.load(Ty::F32, Flags::NONE, probe_ptr, 0, MemAttrs::aligned(2));
        b.ret(&[out_v]);

        must_ok(b.finish_checked())
    }

    /// Builds a safe-Rust 3D `matmul_f32` (`C[i*n + j] += A[i*n + k] * B[k*n + j]`) with all
    /// three slice bounds checks (`i*n+k < len_a`, `k*n+j < len_b`, `i*n+j < len_c`).
    fn build_safe_matmul_f32() -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::PTR), // c
                Param::of(Ty::PTR), // a
                Param::of(Ty::PTR), // b
                defined_param(Ty::I64), // n
                defined_param(Ty::I64), // len_a
                defined_param(Ty::I64), // len_b
                defined_param(Ty::I64), // len_c
            ],
            &[],
        );
        b.set_signature(sig);

        let [
            entry,
            i_hdr,
            i_body,
            k_hdr,
            k_body,
            k_after_a,
            j_hdr,
            j_body,
            j_after_b,
            j_after_c,
            k_latch,
            i_latch,
            trap_a,
            trap_b,
            trap_c,
            exit,
        ] = [(); 16].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let pc = b.param(Ty::PTR);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let len_a = b.param(Ty::I64);
        let len_b = b.param(Ty::I64);
        let len_c = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let two = b.iconst(Ty::I64, 2);
        b.jump((i_hdr, &[zero]));

        b.begin(i_hdr);
        let i = b.param(Ty::I64);
        let keep_i = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep_i, (i_body, &[]), (exit, &[]));

        b.begin(i_body);
        let i_n = b.binary(Op::Mul, Flags::NONE, i, n);
        b.jump((k_hdr, &[zero]));

        b.begin(k_hdr);
        let k = b.param(Ty::I64);
        let keep_k = b.icmp(IntCond::Ult, k, n);
        b.br(Flags::NONE, keep_k, (k_body, &[]), (i_latch, &[]));

        // Bounds check 1: `i * n + k < len_a`
        b.begin(k_body);
        let a_idx = b.binary(Op::Add, Flags::NONE, i_n, k);
        let ok_a = b.icmp(IntCond::Ult, a_idx, len_a);
        b.br(Flags::NONE, ok_a, (k_after_a, &[]), (trap_a, &[]));

        b.begin(k_after_a);
        let a_off = b.binary(Op::Shl, Flags::NONE, a_idx, two);
        let a_ptr = b.ptr_add(Flags::NONE, pa, a_off);
        let a_val = b.load(Ty::F32, Flags::NONE, a_ptr, 0, MemAttrs::aligned(2));
        let k_n = b.binary(Op::Mul, Flags::NONE, k, n);
        b.jump((j_hdr, &[zero]));

        b.begin(j_hdr);
        let j = b.param(Ty::I64);
        let keep_j = b.icmp(IntCond::Ult, j, n);
        b.br(Flags::NONE, keep_j, (j_body, &[]), (k_latch, &[]));

        // Bounds check 2: `k * n + j < len_b`
        b.begin(j_body);
        let b_idx = b.binary(Op::Add, Flags::NONE, k_n, j);
        let ok_b = b.icmp(IntCond::Ult, b_idx, len_b);
        b.br(Flags::NONE, ok_b, (j_after_b, &[]), (trap_b, &[]));

        // Bounds check 3: `i * n + j < len_c` (inverted `Uge` -> `trap_c`)
        b.begin(j_after_b);
        let b_off = b.binary(Op::Shl, Flags::NONE, b_idx, two);
        let b_ptr = b.ptr_add(Flags::NONE, pb, b_off);
        let b_val = b.load(Ty::F32, Flags::NONE, b_ptr, 0, MemAttrs::aligned(2));
        let c_idx = b.binary(Op::Add, Flags::NONE, i_n, j);
        let oob_c = b.icmp(IntCond::Uge, c_idx, len_c);
        b.br(Flags::NONE, oob_c, (trap_c, &[]), (j_after_c, &[]));

        b.begin(j_after_c);
        let c_off = b.binary(Op::Shl, Flags::NONE, c_idx, two);
        let c_ptr = b.ptr_add(Flags::NONE, pc, c_off);
        let c_val = b.load(Ty::F32, Flags::NONE, c_ptr, 0, MemAttrs::aligned(2));
        let c_new = b.ternary(Op::Fmuladd, Flags::NONE, a_val, b_val, c_val);
        b.store(Flags::NONE, c_new, c_ptr, 0, MemAttrs::aligned(2));
        let j2 = b.binary(Op::Add, Flags::NONE, j, one);
        b.jump((j_hdr, &[j2]));

        b.begin(k_latch);
        let k2 = b.binary(Op::Add, Flags::NONE, k, one);
        b.jump((k_hdr, &[k2]));

        b.begin(i_latch);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((i_hdr, &[i2]));

        b.begin(trap_a);
        b.trap(1);

        b.begin(trap_b);
        b.trap(2);

        b.begin(trap_c);
        b.trap(3);

        b.begin(exit);
        b.ret(&[]);

        must_ok(b.finish_checked())
    }

    #[test]
    fn hoists_1d_saxpy_bounds_checks_unlocks_neon_and_matches_eval() {
        let orig = build_safe_saxpy_f32();

        // Before hoisting, the 2 slice bounds checks prevent SIMD auto-vectorization.
        let pre_vec = must_ok(auto_vectorize_loops(orig.view(), TestHeap));
        assert_eq!(pre_vec.stats.loops_vectorized, 0);

        // Hoist both slice bounds checks out of the loop.
        let hoisted = must_ok(hoist_loop_bounds_checks(orig.view(), BceHoistOpts::default_opt(), TestHeap));
        must_ok(verify(hoisted.func.view()));
        assert_eq!(hoisted.stats.loops_versioned, 1);
        assert_eq!(hoisted.stats.checks_hoisted, 2);

        // The collapsed fast loop immediately auto-vectorizes into `<4 x f32>` NEON!
        let vec_out = must_ok(auto_vectorize_loops(hoisted.func.view(), TestHeap));
        must_ok(verify(vec_out.func.view()));
        assert_eq!(vec_out.stats.loops_vectorized, 1);
        let vv = vec_out.func.view();
        let v4f32 = must_some(Ty::vector(Scalar::F32, 4));
        assert!(
            (0..vv.len()).any(|i| vv.op(i) == Op::Fmul && Ty(vv.tys[i]) == v4f32),
            "expected `<4 x f32>` NEON vector multiply in hoisted saxpy"
        );
        assert!(
            (0..vv.len()).any(|i| vv.op(i) == Op::Fadd && Ty(vv.tys[i]) == v4f32),
            "expected `<4 x f32>` NEON vector add in hoisted saxpy"
        );

        // Evaluator bit-exact equivalence across BOTH in-bounds AND out-of-bounds cases!
        let alpha_bits = u128::from(2.5f32.to_bits());
        for &(n, lx, ly, probe) in &[
            (0u128, 16u128, 16u128, 0u128),
            (1, 16, 16, 0),
            (7, 16, 16, 6),
            (16, 16, 16, 15),
            (20, 32, 32, 19),
            // Out-of-bounds on `x` (must trap identically with Trap::Code(1))
            (17, 16, 20, 0),
            // Out-of-bounds on `y` (must trap identically with Trap::Code(2))
            (17, 20, 12, 0),
            // Out-of-bounds on both (first check `x` hits on iteration 10 -> Trap::Code(1))
            (17, 10, 12, 0),
            // Out-of-bounds on `y` first (hits on iteration 8 -> Trap::Code(2))
            (17, 12, 8, 0),
        ] {
            let args = [
                Val::Int(n),
                Val::Int(lx),
                Val::Int(ly),
                Val::Int(alpha_bits),
                Val::Int(probe),
            ];
            let expected = must_ok(eval::run_in(orig.view(), &args, 100_000, TestHeap));
            let actual = must_ok(eval::run_in(hoisted.func.view(), &args, 100_000, TestHeap));
            assert_eq!(expected, actual, "saxpy mismatch for n={n}, lx={lx}, ly={ly}");
            if n > lx || n > ly {
                let want_code = if lx <= ly { 1 } else { 2 };
                assert_eq!(actual, Outcome::<TestHeap>::Trapped(Trap::Code(want_code)));
            }
        }
    }

    #[test]
    fn hoists_3d_safe_matmul_f32_and_unlocks_auto_sme2_gemm() {
        let orig = build_safe_matmul_f32();

        // Before hoisting, in-loop bounds checks block GEMM detection completely.
        let pre_gemm = must_ok(optimize_gemm_loops(orig.view(), GemmOpts::sme2(), TestHeap));
        assert_eq!(pre_gemm.stats.gemms_detected, 0);

        // Hoist ALL THREE 2D row-major bounds checks (`i*n+k`, `k*n+j`, `i*n+j`) in one versioning!
        let hoisted = must_ok(hoist_loop_bounds_checks(orig.view(), BceHoistOpts::default_opt(), TestHeap));
        must_ok(verify(hoisted.func.view()));
        assert_eq!(hoisted.stats.loops_versioned, 1);
        assert_eq!(hoisted.stats.checks_hoisted, 3);

        // `optimize_gemm_loops` IMMEDIATELY recognizes the collapsed fast 3D nest and lowers it
        // to Auto-SME2 `blaze.sme2.gemm_f32`!
        let sme2_out = must_ok(optimize_gemm_loops(hoisted.func.view(), GemmOpts::sme2(), TestHeap));
        must_ok(verify(sme2_out.func.view()));
        assert_eq!(sme2_out.stats.gemms_detected, 1);
        assert_eq!(sme2_out.stats.sme2_lowered, 1);
        let Some(args) = find_intrinsic_call(sme2_out.func.view(), SME2_GEMM_F32_INTRINSIC) else {
            panic!("Auto-SME2 `blaze.sme2.gemm_f32` intrinsic emitted for safe-Rust matmul");
        };
        assert_eq!(args.len(), 7);
    }

    #[test]
    fn hoisting_is_strictly_idempotent() {
        // Test idempotence on both 1D saxpy and 3D matmul.
        for func in [build_safe_saxpy_f32(), build_safe_matmul_f32()] {
            let first = must_ok(hoist_loop_bounds_checks(func.view(), BceHoistOpts::default_opt(), TestHeap));
            assert_eq!(first.stats.loops_versioned, 1);
            assert!(first.stats.checks_hoisted >= 2);

            let second =
                must_ok(hoist_loop_bounds_checks(first.func.view(), BceHoistOpts::default_opt(), TestHeap));
            must_ok(verify(second.func.view()));
            assert_eq!(second.stats.loops_versioned, 0, "second pass must not re-version");
            assert_eq!(second.stats.checks_hoisted, 0, "second pass must hoist 0 checks");
            assert_eq!(first.func.ops.as_slice(), second.func.ops.as_slice());
        }
    }

    #[test]
    fn deduplicates_identical_guards_and_handles_shifted_index_and_3d_eval() {
        // Shifted 1D `a[i + 2]` + duplicated `b[i]` checks (2 checks on `b`, 1 shifted check on `a`).
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[defined_param(Ty::I64), defined_param(Ty::I64), defined_param(Ty::I64)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let slot_a = b.slot(16 * 4, 4, SlotKind::Temp);
        let slot_b = b.slot(16 * 4, 4, SlotKind::Temp);
        let [entry, header, b1, b2, b3, b4, trap1, trap2, trap3, exit] =
            [(); 10].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let len_a = b.param(Ty::I64);
        let len_b = b.param(Ty::I64);
        let pa = b.slot_addr(slot_a);
        let pb = b.slot_addr(slot_b);
        for k in 0..16u16 {
            let va = b.iconst(Ty::I32, u128::from(k * 3 + 1));
            let vb = b.iconst(Ty::I32, u128::from(k * 5 + 2));
            b.store(Flags::NONE, va, pa, i32::from(k * 4), MemAttrs::aligned(2));
            b.store(Flags::NONE, vb, pb, i32::from(k * 4), MemAttrs::aligned(2));
        }
        let zero = b.iconst(Ty::I64, 0);
        let zero32 = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I64, 1);
        let two = b.iconst(Ty::I64, 2);
        b.jump((header, &[zero, zero32]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I32);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (b1, &[]), (exit, &[acc]));

        // Check 1: `i + 2 < len_a`
        b.begin(b1);
        let idx_shift = b.binary(Op::Add, Flags::NONE, i, two);
        let ok1 = b.icmp(IntCond::Ult, idx_shift, len_a);
        b.br(Flags::NONE, ok1, (b2, &[]), (trap1, &[]));

        // Check 2: `i < len_b`
        b.begin(b2);
        let ok2 = b.icmp(IntCond::Ult, i, len_b);
        b.br(Flags::NONE, ok2, (b3, &[]), (trap2, &[]));

        // Check 3: duplicate `len_b > i` (swapped `Ugt`, same guard as Check 2!)
        b.begin(b3);
        let ok3 = b.icmp(IntCond::Ugt, len_b, i);
        b.br(Flags::NONE, ok3, (b4, &[]), (trap3, &[]));

        b.begin(b4);
        let off_a = b.binary(Op::Shl, Flags::NONE, idx_shift, two);
        let off_b = b.binary(Op::Shl, Flags::NONE, i, two);
        let ptr_a = b.ptr_add(Flags::NONE, pa, off_a);
        let ptr_b = b.ptr_add(Flags::NONE, pb, off_b);
        let va = b.load(Ty::I32, Flags::NONE, ptr_a, 0, MemAttrs::aligned(2));
        let vb = b.load(Ty::I32, Flags::NONE, ptr_b, 0, MemAttrs::aligned(2));
        let sum = b.binary(Op::Add, Flags::NONE, va, vb);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, sum);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(trap1);
        b.trap(11);
        b.begin(trap2);
        b.trap(12);
        b.begin(trap3);
        b.trap(13);

        b.begin(exit);
        let res = b.param(Ty::I32);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let hoisted = must_ok(hoist_loop_bounds_checks(func.view(), BceHoistOpts::default_opt(), TestHeap));
        must_ok(verify(hoisted.func.view()));
        assert_eq!(hoisted.stats.loops_versioned, 1);
        assert_eq!(hoisted.stats.checks_hoisted, 3);

        // Deduplication: entry block must emit ONLY 2 `Ule` comparisons (one for `len_a`, one for `len_b`)!
        let v = hoisted.func.view();
        let entry_ules = v
            .block(Block(0))
            .filter(|&k| v.op(k) == Op::Icmp && IntCond::from_word(v.extra[to_idx(v.data[k])]) == Some(IntCond::Ule))
            .count();
        assert_eq!(entry_ules, 2, "duplicate (bound, len_b) guard must be deduplicated");

        // Verify evaluator equivalence including boundary `n + 2 == len_a` and `n + 2 > len_a`!
        for &(n_v, la, lb) in &[
            (0u128, 2u128, 0u128),
            (1, 3, 1),
            (10, 12, 10),
            (14, 16, 16),
            // Shifted OOB: `n = 11, len_a = 12` -> `i = 10` checks `12 < 12` -> Trap::Code(11)
            (11, 12, 16),
            // `len_b` OOB: `n = 10, len_a = 16, len_b = 5` -> Trap::Code(12)
            (10, 16, 5),
        ] {
            let args = [Val::Int(n_v), Val::Int(la), Val::Int(lb)];
            let expected = must_ok(eval::run_in(func.view(), &args, 50_000, TestHeap));
            let actual = must_ok(eval::run_in(hoisted.func.view(), &args, 50_000, TestHeap));
            assert_eq!(expected, actual, "shifted mismatch for n={n_v}, la={la}, lb={lb}");
        }
    }

    #[test]
    fn hoists_panic_bounds_check_call_invoke_and_shared_sink_in_3d_matmul() {
        use crate::func::RefKind;

        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::PTR), // c
                Param::of(Ty::PTR), // a
                Param::of(Ty::PTR), // b
                defined_param(Ty::I64), // n
                defined_param(Ty::I64), // len_a
                defined_param(Ty::I64), // len_b
                defined_param(Ty::I64), // len_c
            ],
            &[],
        );
        b.set_signature(sig);
        let panic_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[],
        );
        let panic_fn = b.reference(RefKind::Func, 0);

        let [
            entry,
            i_hdr,
            i_body,
            k_hdr,
            k_body,
            k_after_a,
            j_hdr,
            j_body,
            j_after_b,
            j_after_c,
            k_latch,
            i_latch,
            panic_call_a,
            shared_panic_invoke,
            invoke_normal_unreach,
            exit,
        ] = [(); 16].map(|_| b.create_block(BlockKind::Normal));
        let cleanup_pad = b.create_block(BlockKind::Cleanup);

        b.begin(entry);
        let pc = b.param(Ty::PTR);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let len_a = b.param(Ty::I64);
        let len_b = b.param(Ty::I64);
        let len_c = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let four = b.iconst(Ty::I64, 4);
        b.jump((i_hdr, &[zero]));

        b.begin(i_hdr);
        let i = b.param(Ty::I64);
        let keep_i = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep_i, (i_body, &[]), (exit, &[]));

        b.begin(i_body);
        let i_n = b.binary(Op::Mul, Flags::NONE, i, n);
        b.jump((k_hdr, &[zero]));

        b.begin(k_hdr);
        let k = b.param(Ty::I64);
        let keep_k = b.icmp(IntCond::Ult, k, n);
        b.br(Flags::NONE, keep_k, (k_body, &[]), (i_latch, &[]));

        // Bounds check 1 (`Call` + `Op::Unreachable` panic sink, `Mul(idx, 4)` addressing).
        b.begin(k_body);
        let a_idx = b.binary(Op::Add, Flags::NONE, i_n, k);
        let ok_a = b.icmp(IntCond::Ult, a_idx, len_a);
        b.br(Flags::NONE, ok_a, (k_after_a, &[]), (panic_call_a, &[]));

        b.begin(k_after_a);
        let a_off = b.binary(Op::Mul, Flags::NONE, a_idx, four);
        let a_ptr = b.ptr_add(Flags::NONE, pa, a_off);
        let a_val = b.load(Ty::F32, Flags::NONE, a_ptr, 0, MemAttrs::aligned(2));
        let k_n = b.binary(Op::Mul, Flags::NONE, k, n);
        b.jump((j_hdr, &[zero]));

        b.begin(j_hdr);
        let j = b.param(Ty::I64);
        let keep_j = b.icmp(IntCond::Ult, j, n);
        b.br(Flags::NONE, keep_j, (j_body, &[]), (k_latch, &[]));

        // Bounds check 2 (`Uge` -> shared `Op::Invoke` panic sink!).
        b.begin(j_body);
        let b_idx = b.binary(Op::Add, Flags::NONE, k_n, j);
        let oob_b = b.icmp(IntCond::Uge, b_idx, len_b);
        b.br(Flags::NONE, oob_b, (shared_panic_invoke, &[b_idx, len_b]), (j_after_b, &[]));

        // Bounds check 3 (`Uge` -> same shared `Op::Invoke` panic sink!).
        b.begin(j_after_b);
        let b_off = b.binary(Op::Mul, Flags::NONE, b_idx, four);
        let b_ptr = b.ptr_add(Flags::NONE, pb, b_off);
        let b_val = b.load(Ty::F32, Flags::NONE, b_ptr, 0, MemAttrs::aligned(2));
        let c_idx = b.binary(Op::Add, Flags::NONE, i_n, j);
        let oob_c = b.icmp(IntCond::Uge, c_idx, len_c);
        b.br(Flags::NONE, oob_c, (shared_panic_invoke, &[c_idx, len_c]), (j_after_c, &[]));

        b.begin(j_after_c);
        let c_off = b.binary(Op::Mul, Flags::NONE, c_idx, four);
        let c_ptr = b.ptr_add(Flags::NONE, pc, c_off);
        let c_val = b.load(Ty::F32, Flags::NONE, c_ptr, 0, MemAttrs::aligned(2));
        let c_new = b.ternary(Op::Fmuladd, Flags::NONE, a_val, b_val, c_val);
        b.store(Flags::NONE, c_new, c_ptr, 0, MemAttrs::aligned(2));
        let j2 = b.binary(Op::Add, Flags::NONE, j, one);
        b.jump((j_hdr, &[j2]));

        b.begin(k_latch);
        let k2 = b.binary(Op::Add, Flags::NONE, k, one);
        b.jump((k_hdr, &[k2]));

        b.begin(i_latch);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((i_hdr, &[i2]));

        b.begin(panic_call_a);
        b.call(Flags::NONE, panic_fn, panic_sig, &[a_idx, len_a]);
        b.unreachable();

        b.begin(shared_panic_invoke);
        let p_idx = b.param(Ty::I64);
        let p_len = b.param(Ty::I64);
        b.invoke(Flags::NONE, panic_fn, panic_sig, &[p_idx, p_len], invoke_normal_unreach, cleanup_pad);

        b.begin(invoke_normal_unreach);
        b.unreachable();

        b.begin(cleanup_pad);
        let exc = b.param(Ty::PTR);
        b.resume(exc);

        b.begin(exit);
        b.ret(&[]);
        let func = must_ok(b.finish_checked());

        let hoisted = must_ok(hoist_loop_bounds_checks(func.view(), BceHoistOpts::default_opt(), TestHeap));
        must_ok(verify(hoisted.func.view()));
        assert_eq!(hoisted.stats.loops_versioned, 1);
        assert_eq!(hoisted.stats.checks_hoisted, 3);

        // Collapsed fast 3D nest immediately unlocks Auto-SME2 GEMM lowering!
        let sme2_out = must_ok(optimize_gemm_loops(hoisted.func.view(), GemmOpts::sme2(), TestHeap));
        must_ok(verify(sme2_out.func.view()));
        assert_eq!(sme2_out.stats.gemms_detected, 1);
        assert_eq!(sme2_out.stats.sme2_lowered, 1);
        assert!(find_intrinsic_call(sme2_out.func.view(), SME2_GEMM_F32_INTRINSIC).is_some());
    }

    #[test]
    fn eliminates_min_len_bounds_checks_without_slow_clone_and_hoists_rotated_header_check() {
        use crate::func::RefKind;

        // 1. `n = y.len().min(x.len())` via `Select(Ult(len_y, len_x), len_y, len_x)` with
        // `Call(panic_bounds_check)` + `Unreachable`: statically proven in-bounds -> zero slow clone!
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::PTR), // y
                Param::of(Ty::I64), // len_y
                Param::of(Ty::PTR), // x
                Param::of(Ty::I64), // len_x
                Param::of(Ty::F32), // a
            ],
            &[],
        );
        b.set_signature(sig);
        let panic_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[]);
        let panic_fn = b.reference(RefKind::Func, 0);

        let [entry, header, body, after_x, after_y, oob_x, oob_y, exit] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let py = b.param(Ty::PTR);
        let len_y = b.param(Ty::I64);
        let px = b.param(Ty::PTR);
        let len_x = b.param(Ty::I64);
        let alpha = b.param(Ty::F32);
        let y_lt_x = b.icmp(IntCond::Ult, len_y, len_x);
        let n = b.select(Flags::NONE, y_lt_x, len_y, len_x);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let four = b.iconst(Ty::I64, 4);
        b.jump((header, &[zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let oob1 = b.icmp(IntCond::Uge, i, len_x);
        b.br(Flags::NONE, oob1, (oob_x, &[]), (after_x, &[]));

        b.begin(after_x);
        let oob2 = b.icmp(IntCond::Uge, i, len_y);
        b.br(Flags::NONE, oob2, (oob_y, &[]), (after_y, &[]));

        b.begin(after_y);
        let off = b.binary(Op::Mul, Flags::NONE, i, four);
        let p_x = b.ptr_add(Flags::NONE, px, off);
        let p_y = b.ptr_add(Flags::NONE, py, off);
        let vx = b.load(Ty::F32, Flags::NONE, p_x, 0, MemAttrs::aligned(2));
        let vy = b.load(Ty::F32, Flags::NONE, p_y, 0, MemAttrs::aligned(2));
        let res = b.ternary(Op::Fma, Flags::REASSOC, alpha, vx, vy);
        b.store(Flags::NONE, res, p_y, 0, MemAttrs::aligned(2));
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2]));

        b.begin(oob_x);
        b.call(Flags::NONE, panic_fn, panic_sig, &[i, len_x]);
        b.unreachable();

        b.begin(oob_y);
        b.call(Flags::NONE, panic_fn, panic_sig, &[i, len_y]);
        b.unreachable();

        b.begin(exit);
        b.ret(&[]);
        let saxpy_min = must_ok(b.finish_checked());

        let hoisted = must_ok(hoist_loop_bounds_checks(saxpy_min.view(), BceHoistOpts::default_opt(), TestHeap));
        must_ok(verify(hoisted.func.view()));
        assert_eq!(hoisted.stats.loops_versioned, 1);
        assert_eq!(hoisted.stats.checks_hoisted, 2);
        let hv = hoisted.func.view();
        assert_eq!((0..hv.len()).filter(|&k| hv.op(k) == Op::Call).count(), 0, "slow panic calls must be dead-eliminated");
        assert_eq!((0..hv.len()).filter(|&k| hv.op(k) == Op::Unreachable).count(), 0);
        let vec_out = must_ok(auto_vectorize_loops(hv, TestHeap));
        must_ok(verify(vec_out.func.view()));
        assert_eq!(vec_out.stats.loops_vectorized, 1);

        // 2. Rotated post-tested loop whose `header` itself terminates in a bounds-check `Br`.
        let mut r = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let rsig = r.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), defined_param(Ty::I64), defined_param(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        r.set_signature(rsig);
        let r_psig = r.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[]);
        let r_pfn = r.reference(RefKind::Func, 0);
        let [rentry, rhdr, rlatch, roob, rexit] = [(); 5].map(|_| r.create_block(BlockKind::Normal));
        r.begin(rentry);
        let rp = r.param(Ty::PTR);
        let rn = r.param(Ty::I64);
        let rlen = r.param(Ty::I64);
        let rz = r.iconst(Ty::I64, 0);
        let rone = r.iconst(Ty::I64, 1);
        let r3 = r.iconst(Ty::I64, 3);
        let has_any = r.icmp(IntCond::Ult, rz, rn);
        r.br(Flags::NONE, has_any, (rhdr, &[rz, rz]), (rexit, &[rz]));

        r.begin(rhdr);
        let ri = r.param(Ty::I64);
        let racc = r.param(Ty::I64);
        let oob = r.icmp(IntCond::Uge, ri, rlen);
        r.br(Flags::NONE, oob, (roob, &[]), (rlatch, &[]));

        r.begin(rlatch);
        let roff = r.binary(Op::Shl, Flags::NONE, ri, r3);
        let rptr = r.ptr_add(Flags::NONE, rp, roff);
        let rv = r.load(Ty::I64, Flags::NONE, rptr, 0, MemAttrs::aligned(3));
        let racc2 = r.binary(Op::Add, Flags::NONE, racc, rv);
        let ri2 = r.binary(Op::Add, Flags::NONE, ri, rone);
        let rkeep = r.icmp(IntCond::Ult, ri2, rn);
        r.br(Flags::NONE, rkeep, (rhdr, &[ri2, racc2]), (rexit, &[racc2]));

        r.begin(roob);
        r.call(Flags::NONE, r_pfn, r_psig, &[ri, rlen]);
        r.unreachable();

        r.begin(rexit);
        let rres = r.param(Ty::I64);
        r.ret(&[rres]);
        let rot = must_ok(r.finish_checked());

        let rot_hoisted = must_ok(hoist_loop_bounds_checks(rot.view(), BceHoistOpts::default_opt(), TestHeap));
        must_ok(verify(rot_hoisted.func.view()));
        assert_eq!(rot_hoisted.stats.loops_versioned, 1);
        assert_eq!(rot_hoisted.stats.checks_hoisted, 1);
    }

    #[test]
    fn rotated_negative_i32_bound_preserves_first_iteration_trap() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[]);
        b.set_signature(sig);
        let [entry, body, latch, oob, exit] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let len = b.param(Ty::I32);
        let zero = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I32, 1);
        let two = b.iconst(Ty::I32, 2);
        let minus_one = b.iconst(Ty::I32, u128::from(u32::MAX));
        b.jump((body, &[zero]));
        b.begin(body);
        let i = b.param(Ty::I32);
        let idx = b.binary(Op::Mul, Flags::NONE, i, two);
        let ok = b.icmp(IntCond::Ult, idx, len);
        b.br(Flags::NONE, ok, (latch, &[]), (oob, &[]));
        b.begin(latch);
        let next = b.binary(Op::Add, Flags::NONE, i, one);
        let keep = b.icmp(IntCond::Slt, next, minus_one);
        b.br(Flags::NONE, keep, (body, &[next]), (exit, &[]));
        b.begin(oob);
        b.trap(42);
        b.begin(exit);
        b.ret(&[]);
        let orig = must_ok(b.finish_checked());
        let out = must_ok(hoist_loop_bounds_checks(orig.view(), BceHoistOpts::default_opt(), TestHeap));
        for view in [orig.view(), out.func.view()] {
            let result = must_ok(eval::run_in(view, &[Val::Int(0)], 100, TestHeap));
            assert_eq!(result, Outcome::<TestHeap>::Trapped(Trap::Code(42)));
        }
    }

    /// Builds the exact `showdown_blaze_w3b` safe-Rust `matmul_f32` (`is_i8 = false`) or
    /// `matmul_i8_i32` (`is_i8 = true`) CFG:
    /// - outer `i` loop (`0..n`),
    /// - sibling row-zero-init loop `z_hdr` (`0..n`) exiting directly via `Op::Br` into `k_hdr(0)`,
    /// - middle `k` loop (`0..n`) and inner `j` loop (`0..n`),
    /// - all 4 slice bounds checks (`i*n+jz < c_len`, `i*n+k < a_len`, `k*n+j < b_len`,
    ///   `i*n+j < c_len`) branching to `DataAddr + Call(panic_bounds_check) + Unreachable` sinks.
    ///
    /// When `collapse_latches` is true, also collapses `i_latch` and `k_latch` straight into
    /// `k_hdr`'s and `j_hdr`'s `Op::Br` exit arms (matching `Range::next` + `thread_jumps`).
    fn build_showdown_matmul<A: Allocator + Copy>(
        is_i8: bool,
        collapse_latches: bool,
        alloc: A,
    ) -> Func<A> {
        use crate::func::RefKind;

        let mut b = Builder::<A, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::PTR), // c
                Param::of(Ty::PTR), // a
                Param::of(Ty::PTR), // b
                defined_param(Ty::I64), // n
                defined_param(Ty::I64), // a_len
                defined_param(Ty::I64), // b_len
                defined_param(Ty::I64), // c_len
            ],
            &[],
        );
        b.set_signature(sig);
        let panic_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::PTR)],
            &[],
        );
        let panic_fn = b.reference(RefKind::Func, 0);
        let d_loc0 = b.data(b"matmul_loc_0", 0, &[]);
        let d_loc1 = b.data(b"matmul_loc_1", 0, &[]);
        let d_loc2 = b.data(b"matmul_loc_2", 0, &[]);
        let d_loc3 = b.data(b"matmul_loc_3", 0, &[]);

        let [
            entry,
            i_hdr,
            i_body,
            z_hdr,
            z_body,
            z_ok,
            k_hdr,
            k_body,
            k_ok,
            j_hdr,
            j_body,
            j_ok1,
            j_ok2,
            panic0,
            panic1,
            panic2,
            panic3,
            exit,
        ] = [(); 18].map(|_| b.create_block(BlockKind::Normal));
        let k_latch = if collapse_latches { None } else { Some(b.create_block(BlockKind::Normal)) };
        let i_latch = if collapse_latches { None } else { Some(b.create_block(BlockKind::Normal)) };

        let acc_ty = if is_i8 { Ty::I32 } else { Ty::F32 };

        b.begin(entry);
        let pc = b.param(Ty::PTR);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let a_len = b.param(Ty::I64);
        let b_len = b.param(Ty::I64);
        let c_len = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let two = b.iconst(Ty::I64, 2);
        let zero_elem = if is_i8 { b.iconst(Ty::I32, 0) } else { b.fconst(Ty::F32, 0) };
        b.jump((i_hdr, &[zero]));

        b.begin(i_hdr);
        let i = b.param(Ty::I64);
        let keep_i = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep_i, (i_body, &[]), (exit, &[]));

        b.begin(i_body);
        let i_next_early = if collapse_latches { Some(b.binary(Op::Add, Flags::NONE, i, one)) } else { None };
        let i_n = b.binary(Op::Mul, Flags::NONE, i, n);
        b.jump((z_hdr, &[zero]));

        // Sibling zero-init loop exiting DIRECTLY via `Op::Br` into `k_hdr(0)`!
        b.begin(z_hdr);
        let jz = b.param(Ty::I64);
        let keep_jz = b.icmp(IntCond::Ult, jz, n);
        b.br(Flags::NONE, keep_jz, (z_body, &[]), (k_hdr, &[zero]));

        // Check 1: `i*n + jz < c_len`
        b.begin(z_body);
        let idx0 = b.binary(Op::Add, Flags::NONE, i_n, jz);
        let oob0 = b.icmp(IntCond::Uge, idx0, c_len);
        b.br(Flags::NONE, oob0, (panic0, &[]), (z_ok, &[]));

        b.begin(z_ok);
        let z_off = b.binary(Op::Shl, Flags::NONE, idx0, two);
        let z_ptr = b.ptr_add(Flags::NONE, pc, z_off);
        b.store(Flags::NONE, zero_elem, z_ptr, 0, MemAttrs::aligned(2));
        let jz2 = b.binary(Op::Add, Flags::NONE, jz, one);
        b.jump((z_hdr, &[jz2]));

        b.begin(k_hdr);
        let k = b.param(Ty::I64);
        let keep_k = b.icmp(IntCond::Ult, k, n);
        if let Some(i_next) = i_next_early {
            b.br(Flags::NONE, keep_k, (k_body, &[]), (i_hdr, &[i_next]));
        } else {
            b.br(Flags::NONE, keep_k, (k_body, &[]), (must_some(i_latch), &[]));
        }

        // Check 2: `i*n + k < a_len`
        b.begin(k_body);
        let k_next_early = if collapse_latches { Some(b.binary(Op::Add, Flags::NONE, k, one)) } else { None };
        let idx1 = b.binary(Op::Add, Flags::NONE, i_n, k);
        let oob1 = b.icmp(IntCond::Uge, idx1, a_len);
        b.br(Flags::NONE, oob1, (panic1, &[]), (k_ok, &[]));

        b.begin(k_ok);
        let aik = if is_i8 {
            let a_ptr = b.ptr_add(Flags::NONE, pa, idx1);
            let a_raw = b.load(Ty::I8, Flags::NONE, a_ptr, 0, MemAttrs::aligned(0));
            b.convert(Op::Sext, Flags::NONE, Ty::I32, a_raw)
        } else {
            let a_off = b.binary(Op::Shl, Flags::NONE, idx1, two);
            let a_ptr = b.ptr_add(Flags::NONE, pa, a_off);
            b.load(Ty::F32, Flags::NONE, a_ptr, 0, MemAttrs::aligned(2))
        };
        let k_n = b.binary(Op::Mul, Flags::NONE, k, n);
        b.jump((j_hdr, &[zero]));

        b.begin(j_hdr);
        let j = b.param(Ty::I64);
        let keep_j = b.icmp(IntCond::Ult, j, n);
        if let Some(k_next) = k_next_early {
            b.br(Flags::NONE, keep_j, (j_body, &[]), (k_hdr, &[k_next]));
        } else {
            b.br(Flags::NONE, keep_j, (j_body, &[]), (must_some(k_latch), &[]));
        }

        // Check 3: `k*n + j < b_len`
        b.begin(j_body);
        let idx2 = b.binary(Op::Add, Flags::NONE, k_n, j);
        let oob2 = b.icmp(IntCond::Uge, idx2, b_len);
        b.br(Flags::NONE, oob2, (panic2, &[]), (j_ok1, &[]));

        // Check 4: `i*n + j < c_len` (identical guard to Check 1 -> deduplicated!)
        b.begin(j_ok1);
        let bkj = if is_i8 {
            let b_ptr = b.ptr_add(Flags::NONE, pb, idx2);
            let b_raw = b.load(Ty::I8, Flags::NONE, b_ptr, 0, MemAttrs::aligned(0));
            b.convert(Op::Sext, Flags::NONE, Ty::I32, b_raw)
        } else {
            let b_off = b.binary(Op::Shl, Flags::NONE, idx2, two);
            let b_ptr = b.ptr_add(Flags::NONE, pb, b_off);
            b.load(Ty::F32, Flags::NONE, b_ptr, 0, MemAttrs::aligned(2))
        };
        let idx3 = b.binary(Op::Add, Flags::NONE, i_n, j);
        let oob3 = b.icmp(IntCond::Uge, idx3, c_len);
        b.br(Flags::NONE, oob3, (panic3, &[]), (j_ok2, &[]));

        b.begin(j_ok2);
        let c_off = b.binary(Op::Shl, Flags::NONE, idx3, two);
        let c_ptr = b.ptr_add(Flags::NONE, pc, c_off);
        let c_val = b.load(acc_ty, Flags::NONE, c_ptr, 0, MemAttrs::aligned(2));
        let c_new = if is_i8 {
            let prod = b.binary(Op::Mul, Flags::NONE, aik, bkj);
            b.binary(Op::Add, Flags::NONE, c_val, prod)
        } else {
            b.ternary(Op::Fma, Flags::NONE, aik, bkj, c_val)
        };
        b.store(Flags::NONE, c_new, c_ptr, 0, MemAttrs::aligned(2));
        let j2 = b.binary(Op::Add, Flags::NONE, j, one);
        b.jump((j_hdr, &[j2]));

        if let Some(kl) = k_latch {
            b.begin(kl);
            let k2 = b.binary(Op::Add, Flags::NONE, k, one);
            b.jump((k_hdr, &[k2]));
        }
        if let Some(il) = i_latch {
            b.begin(il);
            let i2 = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((i_hdr, &[i2]));
        }

        b.begin(panic0);
        let loc0 = b.data_addr(d_loc0);
        b.call(Flags::NONE, panic_fn, panic_sig, &[idx0, c_len, loc0]);
        b.unreachable();

        b.begin(panic1);
        let loc1 = b.data_addr(d_loc1);
        b.call(Flags::NONE, panic_fn, panic_sig, &[idx1, a_len, loc1]);
        b.unreachable();

        b.begin(panic2);
        let loc2 = b.data_addr(d_loc2);
        b.call(Flags::NONE, panic_fn, panic_sig, &[idx2, b_len, loc2]);
        b.unreachable();

        b.begin(panic3);
        let loc3 = b.data_addr(d_loc3);
        b.call(Flags::NONE, panic_fn, panic_sig, &[idx3, c_len, loc3]);
        b.unreachable();

        b.begin(exit);
        b.ret(&[]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn hoists_showdown_matmul_f32_and_i8_sibling_zero_init_br_preheader_to_sme2() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Exact `showdown_blaze_w3b` CFG for both `matmul_f32` and `matmul_i8_i32`.
        for (is_i8, want_intrinsic) in [
            (false, SME2_GEMM_F32_INTRINSIC),
            (true, SME2_GEMM_I8_I32_INTRINSIC),
        ] {
            let orig = build_showdown_matmul(is_i8, false, alloc);
            let hoisted = must_ok(hoist_loop_bounds_checks(orig.view(), BceHoistOpts::default_opt(), alloc));
            must_ok(verify(hoisted.func.view()));
            assert_eq!(hoisted.stats.loops_versioned, 1, "outer i_hdr must be versioned once (is_i8={is_i8})");
            assert_eq!(hoisted.stats.checks_hoisted, 4, "all 4 bounds checks must hoist (is_i8={is_i8})");

            let post_dead = must_ok(dead(hoisted.func.view(), alloc));
            let post_coal = must_ok(coalesce_cfg(post_dead.view(), alloc));
            must_ok(verify(post_coal.view()));

            // Check 1 (`z_body`) and Check 4 (`j_ok1`) both guard `c_len` and deduplicate to 3 guards.
            let entry_umulhi = post_coal
                .view()
                .block(Block(0))
                .filter(|&inst| post_coal.view().op(inst) == Op::Umulhi)
                .count();
            assert_eq!(entry_umulhi, 3, "expected 3 deduplicated 2D Umulhi guards in entry (is_i8={is_i8})");

            let gemm = must_ok(optimize_gemm_loops(post_coal.view(), GemmOpts::sme2(), alloc));
            must_ok(verify(gemm.func.view()));
            assert_eq!(gemm.stats.gemms_detected, 1, "GEMM must be detected (is_i8={is_i8})");
            assert_eq!(gemm.stats.sme2_lowered, 1, "SME2 GEMM must lower (is_i8={is_i8})");
            let Some(args) = find_intrinsic_call(gemm.func.view(), want_intrinsic) else {
                panic!("expected Auto-SME2 intrinsic call");
            };
            assert_eq!(args.len(), 7);
            assert_eq!(
                Unflagged.const_u64(&gemm.func.view(), to_idx(args[6])),
                Some(0),
                "sibling zero-init matmul must lower with flags = 0 (overwrite mode, is_i8={is_i8})"
            );
        }

        // 2. Collapsed-latch `Range::next` + `thread_jumps` shape (where `k_hdr` branches directly
        //    back to `i_hdr(i + 1)` and `j_hdr` branches directly back to `k_hdr(k + 1)`).
        for is_i8 in [false, true] {
            let collapsed = build_showdown_matmul(is_i8, true, alloc);
            let hoisted = must_ok(hoist_loop_bounds_checks(collapsed.view(), BceHoistOpts::default_opt(), alloc));
            must_ok(verify(hoisted.func.view()));
            assert_eq!(hoisted.stats.loops_versioned, 1);
            assert_eq!(hoisted.stats.checks_hoisted, 4);
        }

        // 3. Evaluator bit-exact equivalence for exact `Bound2D` guard `(bound_a-1)*stride + (bound_b-1) < len`,
        //    including `bound_inner > stride` (overlapping window) and exact OOB trap preservation.
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[defined_param(Ty::I64), defined_param(Ty::I64), defined_param(Ty::I64), defined_param(Ty::I64)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let slot = b.slot(32 * 4, 4, SlotKind::Temp);
        let [entry, o_hdr, o_body, i_hdr, i_body, i_ok, o_latch, trap_blk, exit] =
            [(); 9].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let m = b.param(Ty::I64);
        let k = b.param(Ty::I64);
        let stride = b.param(Ty::I64);
        let len = b.param(Ty::I64);
        let base = b.slot_addr(slot);
        for idx in 0..32u16 {
            let v = b.iconst(Ty::I32, u128::from(idx * 7 + 3));
            b.store(Flags::NONE, v, base, i32::from(idx * 4), MemAttrs::aligned(2));
        }
        let zero = b.iconst(Ty::I64, 0);
        let zero32 = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I64, 1);
        let two = b.iconst(Ty::I64, 2);
        b.jump((o_hdr, &[zero, zero32]));

        b.begin(o_hdr);
        let i = b.param(Ty::I64);
        let acc_o = b.param(Ty::I32);
        let keep_o = b.icmp(IntCond::Ult, i, m);
        b.br(Flags::NONE, keep_o, (o_body, &[]), (exit, &[acc_o]));

        b.begin(o_body);
        let row = b.binary(Op::Mul, Flags::NONE, i, stride);
        b.jump((i_hdr, &[zero, acc_o]));

        b.begin(i_hdr);
        let j = b.param(Ty::I64);
        let acc_i = b.param(Ty::I32);
        let keep_i = b.icmp(IntCond::Ult, j, k);
        b.br(Flags::NONE, keep_i, (i_body, &[]), (o_latch, &[acc_i]));

        b.begin(i_body);
        let idx = b.binary(Op::Add, Flags::NONE, row, j);
        let oob = b.icmp(IntCond::Uge, idx, len);
        b.br(Flags::NONE, oob, (trap_blk, &[]), (i_ok, &[]));

        b.begin(i_ok);
        let off = b.binary(Op::Shl, Flags::NONE, idx, two);
        let ptr = b.ptr_add(Flags::NONE, base, off);
        let val = b.load(Ty::I32, Flags::NONE, ptr, 0, MemAttrs::aligned(2));
        let acc_next = b.binary(Op::Add, Flags::NONE, acc_i, val);
        let j_next = b.binary(Op::Add, Flags::NONE, j, one);
        b.jump((i_hdr, &[j_next, acc_next]));

        b.begin(o_latch);
        let acc_done = b.param(Ty::I32);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((o_hdr, &[i_next, acc_done]));

        b.begin(trap_blk);
        b.trap(42);

        b.begin(exit);
        let out = b.param(Ty::I32);
        b.ret(&[out]);
        let win_fn = must_ok(b.finish_checked());

        let win_hoisted = must_ok(hoist_loop_bounds_checks(win_fn.view(), BceHoistOpts::default_opt(), alloc));
        must_ok(verify(win_hoisted.func.view()));
        assert_eq!(win_hoisted.stats.loops_versioned, 1);
        assert_eq!(win_hoisted.stats.checks_hoisted, 1);

        for &(mv, kv, sv, lv) in &[
            (0u128, 5u128, 2u128, 0u128),  // empty outer
            (4, 0, 2, 0),                  // empty inner
            (4, 5, 2, 11),                 // exact boundary: (4-1)*2 + (5-1) = 10 < 11 (`k > stride`!)
            (4, 5, 2, 10),                 // OOB on last iteration: 10 >= 10 -> Trap::Code(42)
            (3, 4, 4, 12),                 // standard tight row-major: (3-1)*4 + (4-1) = 11 < 12
            (3, 4, 4, 11),                 // OOB: 11 >= 11 -> Trap::Code(42)
        ] {
            let args = [Val::Int(mv), Val::Int(kv), Val::Int(sv), Val::Int(lv)];
            let expected = must_ok(eval::run_in(win_fn.view(), &args, 50_000, alloc));
            let actual = must_ok(eval::run_in(win_hoisted.func.view(), &args, 50_000, alloc));
            assert_eq!(expected, actual, "2D guard mismatch for m={mv}, k={kv}, s={sv}, len={lv}");
        }
    }
}
