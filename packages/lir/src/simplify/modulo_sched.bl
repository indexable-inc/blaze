//! Swing Modulo Scheduler (2-Stage Load-Compute Software Pipelining, `blaze_lir::modulo_sched`).
//!
//! Classic out-of-order cores still stall on tight counted loops where every iteration loads from
//! memory and immediately feeds a multi-cycle compute / recurrence chain (crypto `wyhash`/`arx`,
//! stencils, gather reductions, parsers). **Swing Modulo Scheduling (SMS)** software-pipelines
//! eligible counted single-block (rotated do-while) and 2-block (`HeaderBody`) loops into
//! `guard -> prologue -> kernel -> epilogue` while strictly respecting the target register budget:
//!
//! 1. **Dependence Graph & Apple M5 Resource/Recurrence Bounds**:
//!    - Computes intra-iteration latencies (`Load: 4`, `Mul`/`Umulhi`/`Smulhi`/`Fmul`/`Fadd`/`Fsub`/
//!      `Fma`/`Fmuladd: 3`, `ALU`/`Shift`/`Rot`/`Select`/`PtrAdd`/`Store: 1`).
//!    - Computes exact `ResMII` under Apple M5 execution ports (6 ALU / 4 FP / 3 LDST) and exact
//!      `RecMII` (maximum loop-carried recurrence latency), setting `II = max(ResMII, RecMII)`.
//!    - Computes peak live GPR and FPR pressure across the pipelined steady-state kernel and
//!      refuses to pipeline whenever staging would exceed `max_gprs` / `max_fprs` (zero spills).
//! 2. **2-Stage Load-Compute Software Pipelining**:
//!    - **Stage 0** (address calculation + loads for iteration `i + 1`) starts after the last
//!      memory access of iteration `i`, overlapping the remaining **Stage 1** computation.
//!    - **Out-of-Bounds Safety Invariant**: the steady-state kernel stops while `i + 1` is still
//!      in bounds and hands the already-loaded final element `val_{n-1}` straight into `epilogue`;
//!      iteration `n - 1` NEVER issues a speculative load of `ptr[n]`.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), bounded (Rule 18),
//! explicit allocator only.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};

use super::{
    decode::IntMode::Narrow,
    SimplifyError,
    dce::{
        EmitVal, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups,
        for_each_operand_use, for_each_use, forward_fixups_with_aliases, push_bin_emit, push_br_emit,
        push_icmp_emit, push_jump_emit,
        scratch_owners, push_bin, push_iconst, push_raw_inst,
    },
    at, set_at, to_idx, to_u32,
};
use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    cfg::AllPreds,
    func::BlockKind,
    op::{ConstKind, MemoryRole},
    verify,
};

/// Maximum body instructions in a candidate loop (bounds compile time, Rule 18).
const MAX_BODY_INSTS: usize = 64;
/// Maximum Stage-0 loads staged across iterations per loop.
const MAX_STAGE0_LOADS: usize = 4;
/// Maximum loops pipelined in one function pass (bounds iterations, Rule 18).
const MAX_PIPELINED_LOOPS: usize = 8;

/// Apple M5 execution port counts for `ResMII`.
const M5_ALU_PORTS: u32 = 6;
const M5_FP_PORTS: u32 = 4;
const M5_LDST_PORTS: u32 = 3;

/// Configuration for [`swing_modulo_schedule`] (Rule 83: one options struct).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ModuloSchedOpts {
    /// Maximum peak live GPRs allowed in the steady-state pipelined kernel.
    pub max_gprs: u32,
    /// Maximum peak live FPRs allowed in the steady-state pipelined kernel.
    pub max_fprs: u32,
    /// Minimum Stage-1 compute latency (cycles) consuming a Stage-0 load to justify staging.
    pub min_compute_latency: u32,
}

impl ModuloSchedOpts {
    /// Apple Silicon M5 defaults (24 GPRs / 28 FPRs headroom, >= 3 cycles compute chain).
    pub const fn apple_m5() -> Self {
        Self {
            max_gprs: 24,
            max_fprs: 28,
            min_compute_latency: 3,
        }
    }
}

impl Default for ModuloSchedOpts {
    fn default() -> Self {
        Self::apple_m5()
    }
}

/// Telemetry returned by [`swing_modulo_schedule`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct ModuloSchedStats {
    pub loops_pipelined: u32,
    pub loads_hoisted: u32,
    pub res_mii: u32,
    pub rec_mii: u32,
    /// Functions left as they were because some use comes before its definition in layout
    /// order ([`NotPipelined::UseBeforeDefInLayout`]); 0 or 1.
    pub declined_use_before_def: u32,
}

/// Why [`swing_modulo_schedule`] left a whole function as it was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotPipelined {
    /// An instruction uses a value laid out after it. (Retained for API compatibility; the
    /// rewrite now resolves non-RPO operands via `ValFixup` and no longer declines these.)
    UseBeforeDefInLayout,
}

/// Output of [`swing_modulo_schedule`].
#[derive(Debug)]
pub struct ModuloSchedOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: ModuloSchedStats,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoopShape {
    HeaderBody { header: u32, body: u32, exit: u32 },
    SingleBlock { header: u32, exit: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PreheaderEdge {
    Jump,
    BrThen,
    BrElse,
}

struct PipelinePlan<'a> {
    preheader: u32,
    pre_edge: PreheaderEdge,
    shape: LoopShape,
    iv_pos: usize,
    iv_inst: u32,
    iv_next_inst: u32,
    iv_ty: Ty,
    iv_init: u32,
    bound: u32,
    pre_args: &'a [u32],
    back_args: &'a [u32],
    exit_args: &'a [u32],
    /// `HeaderBody` header parameter positions directly used outside the loop (promoted to
    /// new `Op::Param`s on `exit` when `exit` has `header` as its sole predecessor).
    promoted_header_params: crate::GuardedVec<'a, usize>,
    /// Ordered Stage-0 instructions (pure address computation + `stage0_loads`).
    stage0_insts: crate::GuardedVec<'a, u32>,
    /// Ordered Stage-0 `Op::Load` instruction indices whose results cross from Stage 0 to Stage 1.
    stage0_loads: crate::GuardedVec<'a, u32>,
    /// Ordered Stage-1 instructions (compute, reductions and remaining memory accesses).
    stage1_insts: crate::GuardedVec<'a, u32>,
    res_mii: u32,
    rec_mii: u32,
}

/// Apple M5 intra-iteration latency model (cycles).
#[inline]
fn m5_op_latency(op: Op) -> u32 {
    if matches!(op, Op::Udiv | Op::Urem | Op::Fdiv) {
        6
    } else {
        op.estimated_latency()
    }
}

#[inline]
fn is_pure_addr_op(op: Op) -> bool {
    matches!(
        op,
        Op::PtrAdd
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Zext
            | Op::Sext
            | Op::Trunc
            | Op::Iconst
            | Op::IconstWide
    )
}

#[inline]
fn is_fp_scalar(ty: Ty) -> bool {
    ty.is_scalar() && ty.is_float()
}

#[inline]
fn is_scalar_value_ty(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::I1 | Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR | Ty::F32 | Ty::F64
    )
}

/// Estimates peak live GPRs and FPRs across the planned steady-state `kernel`.
///
/// Models every loop-invariant value used in the kernel, every loop-carried header parameter,
/// double-buffered Stage-0 loads and the peak live temporaries inside each stage.
fn estimate_kernel_register_pressure<A: Allocator + Copy>(
    view: &View<'_>,
    header_params: core::ops::Range<usize>,
    bound: u32,
    stage0_insts: &[u32],
    stage0_loads: &[u32],
    is_stage0_load: &[bool],
    stage1_insts: &[u32],
    back_args: &[u32],
    body: core::ops::Range<usize>,
    alloc: A,
) -> (u32, u32) {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut inv_gprs = 0u32;
    let mut inv_fprs = 0u32;
    let mut seen_inv: Set<u32, FixedState, A> = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });

    let mut count_inv = |v: u32| {
        let vi = to_idx(v);
        if header_params.contains(&vi) || body.contains(&vi) {
            return;
        }
        // Small integer constants fold into AArch64 immediates and do not consume a persistent GPR.
        if view.op(vi) == Op::Iconst {
            return;
        }
        if seen_inv.insert(v) {
            let ty = Ty(at(view.tys, vi));
            if is_fp_scalar(ty) {
                inv_fprs = inv_fprs.saturating_add(1);
            } else if ty != Ty::NONE {
                inv_gprs = inv_gprs.saturating_add(1);
            }
        }
    };

    count_inv(bound);
    // Stage insts lie in `body_start..body_end`, which excludes the terminator: they carry no
    // edges, so their operands are every value they read.
    for &inst in stage0_insts {
        for_each_operand_use(view, to_idx(inst), &mut count_inv);
    }
    for &inst in stage1_insts {
        for_each_operand_use(view, to_idx(inst), &mut count_inv);
    }

    // Kernel header parameters: loop-carried params (`i`, `acc...`) + prefetched `val_i...`.
    let mut base_gprs = inv_gprs;
    let mut base_fprs = inv_fprs;
    for p in header_params {
        let ty = Ty(at(view.tys, p));
        if is_fp_scalar(ty) {
            base_fprs = base_fprs.saturating_add(1);
        } else {
            base_gprs = base_gprs.saturating_add(1);
        }
    }
    // `i_next` is computed at top of kernel and live through the back-edge/exit check.
    base_gprs = base_gprs.saturating_add(1);
    // Conservatively count both buffers throughout the kernel.
    for &ld in stage0_loads {
        let ty = Ty(at(view.tys, to_idx(ld)));
        if is_fp_scalar(ty) {
            base_fprs = base_fprs.saturating_add(2);
        } else {
            base_gprs = base_gprs.saturating_add(2);
        }
    }

    // Exact linear scan of intra-Stage-0 and intra-Stage-1 temporary values.
    let scan_peak = |insts: &[u32], extra_live_roots: &[u32]| -> (u32, u32) {
        let n = insts.len();
        if n == 0 {
            return (0, 0);
        }
        let mut positions = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(n) });
        let mut last_use = crate::simplify::scratch_filled(n, 0usize, wave_alloc);
        for (pos, &inst) in insts.iter().enumerate() {
            let _ = positions.insert(inst, pos);
            set_at(&mut last_use, pos, pos);
        }
        for &v in extra_live_roots {
            if let Some(&def) = positions.get(&v) {
                set_at(&mut last_use, def, n);
            }
        }
        for (pos, &inst) in insts.iter().enumerate() {
            for_each_operand_use(view, to_idx(inst), |v| {
                if let Some(&def) = positions.get(&v) {
                    if pos > at(&last_use, def) {
                        set_at(&mut last_use, def, pos);
                    }
                }
            });
        }

        // Closed intervals: count a definition before retiring every last use
        // at that same instruction. Stage-0 loads already count in the base.
        let mut ends = crate::simplify::scratch_filled(n, (0u32, 0u32), wave_alloc);
        let (mut live_g, mut live_f) = (0u32, 0u32);
        let (mut peak_g, mut peak_f) = (0u32, 0u32);
        for (pos, &inst) in insts.iter().enumerate() {
            let ty = Ty(at(view.tys, to_idx(inst)));
            if !at(is_stage0_load, to_idx(inst) - body.start) && ty != Ty::NONE {
                let fp = is_fp_scalar(ty);
                live_g += u32::from(!fp);
                live_f += u32::from(fp);
                if let Some(end) = ends.get_mut(at(&last_use, pos)) {
                    end.0 += u32::from(!fp);
                    end.1 += u32::from(fp);
                }
            }
            peak_g = peak_g.max(live_g);
            peak_f = peak_f.max(live_f);
            let (expire_g, expire_f) = at(&ends, pos);
            live_g -= expire_g;
            live_f -= expire_f;
        }
        (peak_g, peak_f)
    };

    let (s0_g, s0_f) = scan_peak(stage0_insts, stage0_loads);
    let (s1_g, s1_f) = scan_peak(stage1_insts, back_args);
    // Stage 1 temporaries may stay live through the next iteration's loads.
    let overlap = stage1_insts.iter().any(|&i| matches!(view.op(to_idx(i)), Op::Load | Op::Store));
    let peak = |a: u32, b: u32| if overlap { a.saturating_add(b) } else { a.max(b) };
    (base_gprs.saturating_add(peak(s0_g, s1_g)), base_fprs.saturating_add(peak(s0_f, s1_f)))
}

fn find_pipelinable_loop<'a, A: Allocator + Copy>(
    view: &'a View<'_>,
    opts: ModuloSchedOpts,
    alloc: A,
    wave_alloc: blaze_own::Alloc<'a>,
) -> Option<PipelinePlan<'a>> {
    let blocks = view.blocks();
    let len = view.len();
    if blocks < 2 || len < 4 {
        return None;
    }

    // Borrow only complete argument runs.
    let args_at = |start: usize, count: usize| {
        view.extra.get(start..)?.get(..count)
    };
    let inst_block = scratch_owners(view, wave_alloc);
    let preds = AllPreds::build(view, alloc);
    // A definition can have at most one other user block inside either loop
    // shape. Record the extrema of all nonlocal users, including edge args.
    // Two distinct user blocks already prove escape, even in non-RPO layout.
    let mut users = crate::simplify::scratch_filled(len, (NONE, 0u32), wave_alloc);
    for inst in 0..len {
        let block = at(&inst_block, inst);
        for_each_use(view, inst, |v| {
            let vi = to_idx(v);
            if at(&inst_block, vi) != block {
                let (lo, hi) = at(&users, vi);
                set_at(&mut users, vi, (lo.min(block), hi.max(block)));
            }
        });
    }

    for h in 1..blocks {
        let header = to_u32(h);
        if view.block_kind(Block(header)) != BlockKind::Normal {
            continue;
        }
        let Some(&[p0, p1]) = preds.get(h) else {
            continue;
        };
        let (preheader, latch) = if p0 < header && p1 >= header {
            (p0, p1)
        } else if p1 < header && p0 >= header {
            (p1, p0)
        } else {
            continue;
        };

        let h_params = view.params(Block(header));
        if h_params.is_empty() {
            continue;
        }
        // Every header parameter must be a clean scalar value type.
        let mut params_scalar = true;
        for p in h_params.start..h_params.end {
            if !is_scalar_value_ty(Ty(at(view.tys, p))) {
                params_scalar = false;
                break;
            }
        }
        if !params_scalar {
            continue;
        }

        // Match preheader edge (`Jump` or single-target `Br` into `header`).
        let pre_term = view.terminator(Block(preheader));
        let (pre_edge, pre_args) = if view.op(pre_term) == Op::Jump {
            let pat = to_idx(*view.data.get(pre_term)?);
            if *view.extra.get(pat)? != header {
                continue;
            }
            let argc = to_idx(*view.extra.get(pat.checked_add(1)?)?);
            if argc != h_params.len() {
                continue;
            }
            let args = args_at(pat.checked_add(2)?, argc)?;
            (PreheaderEdge::Jump, args)
        } else if view.op(pre_term) == Op::Br {
            let pat = to_idx(*view.data.get(pre_term)?);
            let t_blk = *view.extra.get(pat.checked_add(1)?)?;
            let t_argc = to_idx(*view.extra.get(pat.checked_add(2)?)?);
            let t_start = pat.checked_add(3)?;
            let then_args = args_at(t_start, t_argc)?;
            if core::alloc::Layout::array::<EmitVal>(t_argc).is_err() {
                return None;
            }
            let e_at = t_start.checked_add(t_argc)?;
            let e_blk = *view.extra.get(e_at)?;
            let e_argc = to_idx(*view.extra.get(e_at.checked_add(1)?)?);
            let else_args = args_at(e_at.checked_add(2)?, e_argc)?;
            if core::alloc::Layout::array::<EmitVal>(e_argc).is_err() {
                return None;
            }
            if (t_blk == header) == (e_blk == header) {
                continue;
            }
            if t_blk == header {
                if t_argc != h_params.len() {
                    continue;
                }
                (PreheaderEdge::BrThen, then_args)
            } else {
                if e_argc != h_params.len() {
                    continue;
                }
                (PreheaderEdge::BrElse, else_args)
            }
        } else {
            continue;
        };

        // Match either `SingleBlock` (rotated do-while) or `HeaderBody` (2-block loop).
        let (shape, body_block, exit_block, back_args_start, cond_val, exit_args) = if latch == header {
            let h_term = view.terminator(Block(header));
            if view.op(h_term) != Op::Br {
                continue;
            }
            let idx = to_idx(*view.data.get(h_term)?);
            let cv = *view.extra.get(idx)?;
            let t_blk = *view.extra.get(idx.checked_add(1)?)?;
            let t_argc = to_idx(*view.extra.get(idx.checked_add(2)?)?);
            let e_at = idx.checked_add(3)?.checked_add(t_argc)?;
            let e_blk = *view.extra.get(e_at)?;
            let e_argc = to_idx(*view.extra.get(e_at.checked_add(1)?)?);
            if t_blk != header || e_blk == header || t_argc != h_params.len() {
                continue;
            }
            let ex = args_at(e_at.checked_add(2)?, e_argc)?;
            (
                LoopShape::SingleBlock { header, exit: e_blk },
                header,
                e_blk,
                idx.checked_add(3)?,
                cv,
                ex,
            )
        } else {
            let latch_single = preds.get(to_idx(latch)) == Some(&[header]);
            if !latch_single
                || view.block_kind(Block(latch)) != BlockKind::Normal
                || !view.params(Block(latch)).is_empty()
            {
                continue;
            }
            let h_term = view.terminator(Block(header));
            let b_term = view.terminator(Block(latch));
            if view.op(h_term) != Op::Br || view.op(b_term) != Op::Jump {
                continue;
            }
            let hat = to_idx(*view.data.get(h_term)?);
            let cv = *view.extra.get(hat)?;
            let t_blk = *view.extra.get(hat.checked_add(1)?)?;
            let t_argc = to_idx(*view.extra.get(hat.checked_add(2)?)?);
            let e_at = hat.checked_add(3)?.checked_add(t_argc)?;
            let e_blk = *view.extra.get(e_at)?;
            let e_argc = to_idx(*view.extra.get(e_at.checked_add(1)?)?);
            let bat = to_idx(*view.data.get(b_term)?);
            if t_blk != latch || t_argc != 0 || e_blk == header || e_blk == latch {
                continue;
            }
            if *view.extra.get(bat)? != header
                || to_idx(*view.extra.get(bat.checked_add(1)?)?) != h_params.len()
            {
                continue;
            }
            let h_range = view.block(Block(header));
            if (h_params.end..(h_range.end - 1)).any(|inst| inst != to_idx(cv)) {
                continue;
            }
            let ex = args_at(e_at.checked_add(2)?, e_argc)?;
            // Reject if `exit_args` passes the branch condition itself.
            if ex.iter().any(|&a| a == cv) {
                continue;
            }
            (
                LoopShape::HeaderBody { header, body: latch, exit: e_blk },
                latch,
                e_blk,
                bat.checked_add(2)?,
                cv,
                ex,
            )
        };

        let is_loop_blk = |b: u32| b == header || b == body_block;

        // Only stage strict unsigned comparisons. With i <= MAX, incrementing
        // wraps and the original loop continues instead of entering an epilogue.
        let ci = to_idx(cond_val);
        if view.op(ci) != Op::Icmp {
            continue;
        }
        let cat = to_idx(at(view.data, ci));
        if IntCond::from_word(at(view.extra, cat)) != Some(IntCond::Ult) {
            continue;
        }
        let cmp_lhs = at(view.extra, cat + 1);
        let bound = at(view.extra, cat + 2);
        if is_loop_blk(at(&inst_block, to_idx(bound))) || at(&inst_block, to_idx(bound)) >= header {
            continue;
        }

        let back_args = args_at(back_args_start, h_params.len())?;

        // Match unit-step induction variable `i` (`i_next = i + 1`).
        let mut found_iv = None;
        for pos in 0..h_params.len() {
            let p_idx = h_params.start + pos;
            let p_inst = to_u32(p_idx);
            let p_ty = Ty(at(view.tys, p_idx));
            if p_ty != Ty::I64 && p_ty != Ty::I32 {
                continue;
            }
            let back_v = at(back_args, pos);
            let back_i = to_idx(back_v);
            if at(&inst_block, back_i) != body_block || view.op(back_i) != Op::Add {
                continue;
            }
            let aat = to_idx(at(view.data, back_i));
            let (al, ar) = (at(view.extra, aat), at(view.extra, aat + 1));
            let is_step1 = (al == p_inst && Narrow.const_u64(view, to_idx(ar)) == Some(1))
                || (ar == p_inst && Narrow.const_u64(view, to_idx(al)) == Some(1));
            if !is_step1 {
                continue;
            }
            let ok_cmp = match shape {
                LoopShape::HeaderBody { .. } => cmp_lhs == p_inst,
                LoopShape::SingleBlock { .. } => cmp_lhs == back_v,
            };
            if ok_cmp {
                found_iv = Some((pos, p_inst, back_v, p_ty));
                break;
            }
        }
        let Some((iv_pos, iv_inst, iv_next_inst, iv_ty)) = found_iv else {
            continue;
        };
        let iv_init = at(pre_args, iv_pos);
        // Guard, first address and kernel dispatch must agree on the IV domain.
        if view.op(to_idx(iv_init)) == Op::Uninit || view.op(to_idx(bound)) == Op::Uninit {
            continue;
        }

        // Require all `pre_args` to come from blocks emitted before `header`.
        if pre_args.iter().any(|&a| at(&inst_block, to_idx(a)) >= header) {
            continue;
        }

        let body_range = view.block(Block(body_block));
        let body_start = if body_block == header { h_params.end } else { body_range.start };
        let body_end = body_range.end - 1;
        if body_end <= body_start || body_end - body_start > MAX_BODY_INSTS {
            continue;
        }

        // Check every body instruction for allowed pure operations, loads and stores.
        let mut body_ok = true;
        for inst in body_start..body_end {
            let op = view.op(inst);
            let ty = Ty(at(view.tys, inst));
            if ty.is_vector() || (ty != Ty::NONE && !is_scalar_value_ty(ty)) {
                body_ok = false;
                break;
            }
            let fl = Flags(at(view.flags, inst));
            match op.memory_role() {
                MemoryRole::Load | MemoryRole::Store => {
                    if fl.contains(Flags::VOLATILE) {
                        body_ok = false;
                        break;
                    }
                }
                MemoryRole::None => {
                    if matches!(op, Op::Udiv | Op::Urem) {
                        let idx = to_idx(at(view.data, inst));
                        let rhs = to_idx(at(view.extra, idx + 1));
                        if Narrow.const_u64(view, rhs).map_or(true, |d| d == 0) {
                            body_ok = false;
                            break;
                        }
                    } else if op.info().flags.meanings_only(fl).0 != 0
                        || matches!(
                            op,
                            Op::Trap | Op::Unreachable | Op::Assume | Op::Cancelled
                                | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
                                | Op::StackSave | Op::Sdiv | Op::Srem | Op::GpuDiscard
                                | Op::SubgroupOp | Op::GpuDeriv | Op::Expose | Op::FromExposed
                        )
                    {
                        body_ok = false;
                        break;
                    }
                }
                MemoryRole::MaskedLoad | MemoryRole::MaskedStore | MemoryRole::Gather
                | MemoryRole::Scatter | MemoryRole::Memcpy | MemoryRole::Memmove
                | MemoryRole::Memset | MemoryRole::Memcmp | MemoryRole::AtomicLoad
                | MemoryRole::AtomicStore | MemoryRole::AtomicRmw | MemoryRole::Cmpxchg
                | MemoryRole::Fence | MemoryRole::GpuBarrier | MemoryRole::SlotLifetime
                | MemoryRole::FrameAlloc | MemoryRole::CallOrOpaque => {
                    body_ok = false;
                    break;
                }
            }
            // Verify all loop-invariant operands come from blocks strictly before `header`.
            // `inst` is a body non-terminator (no edge args); the loop's edge args are
            // `pre_args`, `back_args` and `exit_args`, checked on their own.
            for_each_operand_use(view, inst, |v| {
                let vb = at(&inst_block, to_idx(v));
                if !is_loop_blk(vb) && vb >= header {
                    body_ok = false;
                }
            });
            if !body_ok {
                break;
            }
        }
        // The split header's original comparison disappears. A body use (including
        // a back-edge argument) would have no definition in either replay.
        if !body_ok || (header != body_block && at(&users, ci).0 != NONE) {
            continue;
        }

        // Stage only a prefix of memory accesses. Even independent loads may fault,
        // so neither a store nor an unstaged load can move behind a later load.
        let body = body_start..body_end;
        let mut is_pure_iv_addr = [false; MAX_BODY_INSTS];
        let mut stage0_loads = super::scratch_vec::<u32>(0, wave_alloc);
        for inst in body_start..body_end {
            let op = view.op(inst);
            if op == Op::Load {
                let lat = to_idx(at(view.data, inst));
                let ptr_v = at(view.extra, lat);
                let pi = to_idx(ptr_v);
                let ptr_ok = if !is_loop_blk(at(&inst_block, pi)) {
                    true
                } else {
                    pi == to_idx(iv_inst) || (body.contains(&pi) && at(&is_pure_iv_addr, pi - body_start))
                };
                if !ptr_ok || stage0_loads.len() == MAX_STAGE0_LOADS {
                    break;
                }
                with alloc = wave_alloc { stage0_loads.push(to_u32(inst)) };
            } else if op == Op::Store {
                break;
            } else if is_pure_addr_op(op) && inst != to_idx(iv_next_inst) && inst != ci {
                let mut ok = true;
                // Pattern match on this address op's own inputs (a non-terminator: no edges).
                for_each_operand_use(view, inst, |v| {
                    let vi = to_idx(v);
                    if is_loop_blk(at(&inst_block, vi)) && v != iv_inst
                        && !(body.contains(&vi) && at(&is_pure_iv_addr, vi - body_start))
                    {
                        ok = false;
                    }
                });
                if ok {
                    set_at(&mut is_pure_iv_addr, inst - body_start, true);
                }
            }
        }
        if stage0_loads.is_empty() {
            continue;
        }

        // Mark backward slice of `stage0_loads` inside `body_start..body_end` as Stage 0.
        let mut in_stage0 = [false; MAX_BODY_INSTS];
        let mut is_stage0_load = [false; MAX_BODY_INSTS];
        for &ld in stage0_loads.iter() {
            set_at(&mut in_stage0, to_idx(ld) - body_start, true);
            set_at(&mut is_stage0_load, to_idx(ld) - body_start, true);
        }
        for inst in (body_start..body_end).rev() {
            if !at(&in_stage0, inst - body_start) {
                continue;
            }
            // Backward data slice inside the body: `inst` is a non-terminator (no edge args).
            for_each_operand_use(view, inst, |v| {
                let vi = to_idx(v);
                if vi >= body_start && vi < body_end {
                    set_at(&mut in_stage0, vi - body_start, true);
                }
            });
        }

        // Check external uses of loop-defined values (outside `header` and `body_block`).
        let mut bad_escape = false;
        let mut promoted_header_params = super::scratch_vec::<usize>(0, wave_alloc);
        let mut in_stage1 = [false; MAX_BODY_INSTS];
        let can_promote = preds.get(to_idx(exit_block)) == Some(&[header]) && exit_block > header;
        // Visit each definition once. The only non-parameter header value in
        // HeaderBody is the compare, which cannot escape.
        let header_end = if header == body_block { h_params.end } else { view.terminator(Block(header)) };
        for vi in (h_params.start..header_end).chain(body.clone()) {
            let (lo, hi) = at(&users, vi);
            if lo == NONE || (lo == hi && is_loop_blk(lo)) {
                continue;
            }
            if !can_promote || vi == ci {
                bad_escape = true;
                break;
            }
            match shape {
                LoopShape::HeaderBody { .. } => {
                    if !h_params.contains(&vi) {
                        bad_escape = true;
                        break;
                    }
                    with alloc = wave_alloc { promoted_header_params.push(vi - h_params.start) };
                }
                LoopShape::SingleBlock { .. } => {
                    if body.contains(&vi) && !at(&is_stage0_load, vi - body_start) && vi != to_idx(iv_next_inst) {
                        set_at(&mut in_stage1, vi - body_start, true);
                    }
                }
            }
        }
        if bad_escape {
            continue;
        }
        if exit_args.iter().any(|&ea| {
            let eb = at(&inst_block, to_idx(ea));
            !is_loop_blk(eb) && eb >= header
        }) {
            continue;
        }

        // Mark Stage-1 instructions via backward slice from Stage-1 roots (non-IV back-edge args,
        // remaining accesses, and SingleBlock exit args / escapes), stopping at `stage0_loads`, `iv_next`,
        // header params, and loop invariants.
        for (pos, &bv) in back_args.iter().enumerate() {
            if pos == iv_pos {
                continue;
            }
            let bi = to_idx(bv);
            if bi >= body_start && bi < body_end && !at(&is_stage0_load, bi - body_start) && bi != to_idx(iv_next_inst) {
                set_at(&mut in_stage1, bi - body_start, true);
            }
        }
        for inst in body.clone() {
            if matches!(view.op(inst), Op::Store | Op::Load) && !at(&is_stage0_load, inst - body_start) {
                set_at(&mut in_stage1, inst - body_start, true);
            }
        }
        if matches!(shape, LoopShape::SingleBlock { .. }) {
            for &ea in exit_args {
                let ei = to_idx(ea);
                if ei == ci {
                    bad_escape = true;
                    break;
                }
                if ei >= body_start && ei < body_end && !at(&is_stage0_load, ei - body_start) && ei != to_idx(iv_next_inst) {
                    set_at(&mut in_stage1, ei - body_start, true);
                }
            }
        }
        if bad_escape {
            continue;
        }
        for inst in (body_start..body_end).rev() {
            if !at(&in_stage1, inst - body_start) {
                continue;
            }
            // Backward data slice inside the body: `inst` is a non-terminator (no edge args);
            // the back-edge and exit args are the Stage-1 roots seeded above.
            for_each_operand_use(view, inst, |v| {
                let vi = to_idx(v);
                if vi >= body_start && vi < body_end && !at(&is_stage0_load, vi - body_start) && vi != to_idx(iv_next_inst) {
                    set_at(&mut in_stage1, vi - body_start, true);
                }
            });
        }

        let mut stage0_insts = super::scratch_vec::<u32>(0, wave_alloc);
        let mut stage1_insts = super::scratch_vec::<u32>(0, wave_alloc);
        for inst in body_start..body_end {
            if at(&in_stage0, inst - body_start) {
                with alloc = wave_alloc { stage0_insts.push(to_u32(inst)) };
            }
            if at(&in_stage1, inst - body_start) {
                with alloc = wave_alloc { stage1_insts.push(to_u32(inst)) };
            }
        }
        if stage1_insts.is_empty() {
            continue;
        }

        // Compute Stage-1 compute latency descending from Stage-0 loads!
        // Requiring `load_to_stage1_lat >= opts.min_compute_latency` BOTH ensures real latency
        // hiding AND guarantees idempotence (an already-pipelined kernel's loads feed only the
        // back-edge, so its `load_to_stage1_lat == 0`!).
        let mut from_load_lat = [NONE; MAX_BODY_INSTS];
        for &ld in stage0_loads.iter() {
            set_at(&mut from_load_lat, to_idx(ld) - body_start, 0);
        }
        let mut load_to_stage1_lat = 0u32;
        for &s1 in stage1_insts.iter() {
            let si = to_idx(s1);
            let mut best = NONE;
            // Latency along data operands of a body non-terminator (no edge args).
            for_each_operand_use(view, si, |v| {
                let vi = to_idx(v);
                if !body.contains(&vi) {
                    return;
                }
                let d = at(&from_load_lat, vi - body_start);
                if d != NONE {
                    let cand = d.saturating_add(m5_op_latency(view.op(si)));
                    if best == NONE || cand > best {
                        best = cand;
                    }
                }
            });
            if best != NONE {
                set_at(&mut from_load_lat, si - body_start, best);
                if best > load_to_stage1_lat {
                    load_to_stage1_lat = best;
                }
            }
        }
        if load_to_stage1_lat < opts.min_compute_latency {
            continue;
        }

        // Compute Apple M5 `ResMII` (6 ALU / 4 FP / 3 LDST ports).
        let mut alu_ops = 0u32;
        let mut fp_ops = 0u32;
        let mut ldst_ops = 0u32;
        for inst in body_start..body_end {
            let op = view.op(inst);
            let ty = Ty(at(view.tys, inst));
            if matches!(op.constant_kind(), ConstKind::Int | ConstKind::WideInt | ConstKind::Float | ConstKind::WideFloat) {
                continue;
            }
            if matches!(op.memory_role(), MemoryRole::Load | MemoryRole::Store) {
                ldst_ops = ldst_ops.saturating_add(1);
            } else if is_fp_scalar(ty) || op == Op::Fcmp {
                fp_ops = fp_ops.saturating_add(1);
            } else {
                alu_ops = alu_ops.saturating_add(1);
            }
        }
        // Account for the loop-exit compare when it sits in `header` (`HeaderBody`).
        if matches!(shape, LoopShape::HeaderBody { .. }) {
            alu_ops = alu_ops.saturating_add(1);
        }
        let res_mii = crate::arith::ceil_div_u32(alu_ops, M5_ALU_PORTS)
            .max(crate::arith::ceil_div_u32(fp_ops, M5_FP_PORTS))
            .max(crate::arith::ceil_div_u32(ldst_ops, M5_LDST_PORTS))
            .max(1);

        // Compute `RecMII`: maximum intra-iteration latency path from each loop-carried param `p`
        // to its back-edge value `back_args[pos]`.
        let mut rec_mii = 1u32;
        let mut dist = [NONE; MAX_BODY_INSTS];
        for pos in 0..h_params.len() {
            let p_idx = h_params.start + pos;
            let p_inst = to_u32(p_idx);
            let back_v = at(back_args, pos);
            let bi = to_idx(back_v);
            if bi < body_start || bi >= body_end {
                continue;
            }
            for inst in body_start..body_end {
                set_at(&mut dist, inst - body_start, NONE);
            }
            for inst in body_start..body_end {
                let mut best = NONE;
                // Intra-iteration latency path over data operands of a body non-terminator (no
                // edge args); the back-edge arg closing the recurrence is `back_args[pos]`.
                for_each_operand_use(view, inst, |v| {
                    if v == p_inst {
                        let cand = m5_op_latency(view.op(inst));
                        if best == NONE || cand > best {
                            best = cand;
                        }
                    } else {
                        let vi = to_idx(v);
                        if vi >= body_start && vi < body_end {
                            let prev = at(&dist, vi - body_start);
                            if prev != NONE {
                                let cand = prev.saturating_add(m5_op_latency(view.op(inst)));
                                if best == NONE || cand > best {
                                    best = cand;
                                }
                            }
                        }
                    }
                });
                set_at(&mut dist, inst - body_start, best);
            }
            let rec_lat = at(&dist, bi - body_start);
            if rec_lat != NONE && rec_lat > rec_mii {
                rec_mii = rec_lat;
            }
        }
        let _ii = res_mii.max(rec_mii);

        // Enforce register-pressure ceiling (zero spills!).
        let (peak_gprs, peak_fprs) = estimate_kernel_register_pressure(
            view,
            h_params,
            bound,
            &stage0_insts,
            &stage0_loads,
            &is_stage0_load,
            &stage1_insts,
            back_args,
            body,
            alloc,
        );
        if peak_gprs > opts.max_gprs || peak_fprs > opts.max_fprs {
            continue;
        }

        return Some(PipelinePlan {
            preheader,
            pre_edge,
            shape,
            iv_pos,
            iv_inst,
            iv_next_inst,
            iv_ty,
            iv_init,
            bound,
            pre_args,
            back_args,
            exit_args,
            promoted_header_params,
            stage0_insts,
            stage0_loads,
            stage1_insts,
            res_mii,
            rec_mii,
        });
    }

    None
}

fn pipeline_one_loop<A: Allocator + Copy>(
    view: View<'_>,
    opts: ModuloSchedOpts,
    alloc: A,
) -> Result<Option<(Func<A>, ModuloSchedStats)>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let Some(plan) = find_pipelinable_loop(&view, opts, alloc, wave_alloc) else {
        return Ok(None);
    };

    let blocks = view.blocks();
    let len = view.len();
    let combined_count = |base: usize, extra: usize| {
        base.checked_add(extra)
            .filter(|&n| u32::try_from(n).is_ok() && core::alloc::Layout::array::<EmitVal>(n).is_ok())
            .ok_or(SimplifyError::Refused {
                inst: to_idx(plan.iv_inst),
                what: "pipeline argument count exceeds LIR or allocation limits",
            })
    };
    let exit_count = combined_count(plan.exit_args.len(), plan.promoted_header_params.len())?;
    let stage_count = combined_count(plan.pre_args.len(), plan.stage0_loads.len())?;
    let (header_blk, body_blk, exit_blk, has_guard) = match plan.shape {
        LoopShape::HeaderBody { header, body, exit } => (header, Some(body), exit, true),
        LoopShape::SingleBlock { header, exit } => (header, None, exit, false),
    };
    let h_params = view.params(Block(header_blk));

    // Assign new block numbers deterministically.
    // `HeaderBody`: replaces `(header, body)` with `(guard, prologue, kernel, epilogue)`.
    // `SingleBlock`: replaces `(header)` with `(prologue, kernel, epilogue)`.
    let mut blk_map = crate::simplify::scratch_filled(blocks, NONE, wave_alloc);
    let mut next_blk = 0u32;
    let mut guard_blk = NONE;
    let mut prologue_blk = NONE;
    let mut kernel_blk = NONE;
    let mut epilogue_blk = NONE;
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        if b_u32 == header_blk {
            if has_guard {
                guard_blk = next_blk;
                prologue_blk = next_blk + 1;
                kernel_blk = next_blk + 2;
                epilogue_blk = next_blk + 3;
                set_at(&mut blk_map, b, guard_blk);
                next_blk += 4;
            } else {
                prologue_blk = next_blk;
                kernel_blk = next_blk + 1;
                epilogue_blk = next_blk + 2;
                set_at(&mut blk_map, b, prologue_blk);
                next_blk += 3;
            }
        } else if body_blk == Some(b_u32) {
            set_at(&mut blk_map, b, NONE);
        } else {
            set_at(&mut blk_map, b, next_blk);
            next_blk += 1;
        }
    }
    let exit_blk_new = at(&blk_map, to_idx(exit_blk));
    let entry_target_blk = if has_guard { guard_blk } else { prologue_blk };

    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let mut val_map = crate::simplify::scratch_filled(len, NONE, wave_alloc);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        if body_blk == Some(b_u32) {
            continue;
        }
        let range = view.block(Block(b_u32));
        let term = range.end - 1;

        if b_u32 == plan.preheader {
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(at(view.block_kinds, b));
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            match plan.pre_edge {
                PreheaderEdge::Jump => {
                    push_jump_emit(&mut func, entry_target_blk, &[], &mut fixups);
                }
                PreheaderEdge::BrThen => {
                    let pat = to_idx(at(view.data, term));
                    let cond_emit = EmitVal::resolve(&val_map, at(view.extra, pat));
                    let t_argc = to_idx(at(view.extra, pat + 2));
                    let e_at = pat + 3 + t_argc;
                    let e_blk = at(&blk_map, to_idx(at(view.extra, e_at)));
                    let e_argc = to_idx(at(view.extra, e_at + 1));
                    let mut e_args = blaze_own::LinearGuard::new(
                        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(e_argc) },
                        move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
                    );
                    for k in 0..e_argc {
                        with alloc = wave_alloc { e_args.push(EmitVal::resolve(&val_map, at(view.extra, e_at + 2 + k))) };
                    }
                    push_br_emit(&mut func, cond_emit, entry_target_blk, &[], e_blk, &e_args, &mut fixups);
                }
                PreheaderEdge::BrElse => {
                    let pat = to_idx(at(view.data, term));
                    let cond_emit = EmitVal::resolve(&val_map, at(view.extra, pat));
                    let t_blk = at(&blk_map, to_idx(at(view.extra, pat + 1)));
                    let t_argc = to_idx(at(view.extra, pat + 2));
                    let mut t_args = blaze_own::LinearGuard::new(
                        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(t_argc) },
                        move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
                    );
                    for k in 0..t_argc {
                        with alloc = wave_alloc { t_args.push(EmitVal::resolve(&val_map, at(view.extra, pat + 3 + k))) };
                    }
                    push_br_emit(&mut func, cond_emit, t_blk, &t_args, entry_target_blk, &[], &mut fixups);
                }
            }
            continue;
        }

        if b_u32 == header_blk {
            let iv_init_emit = EmitVal::resolve(&val_map, plan.iv_init);
            let bound_emit = EmitVal::resolve(&val_map, plan.bound);

            // 1. Optional `guard` (`HeaderBody` only): skips loop completely when `n == 0`.
            if has_guard {
                func.block_starts.push(to_u32(func.ops.len()));
                func.block_kinds.push(BlockKind::Normal.to_byte());
                let has_any = push_icmp_emit(&mut func, IntCond::Ult, iv_init_emit, bound_emit, &mut fixups);
                let mut g_exit_args = super::scratch_vec(exit_count, wave_alloc);
                for &ea in plan.exit_args {
                    let ei = to_idx(ea);
                    if ei >= h_params.start && ei < h_params.end {
                        let pos = ei - h_params.start;
                        with alloc = wave_alloc { g_exit_args.push(EmitVal::resolve(&val_map, at(plan.pre_args, pos))) };
                    } else {
                        with alloc = wave_alloc { g_exit_args.push(EmitVal::resolve(&val_map, ea)) };
                    }
                }
                for &pos in plan.promoted_header_params.iter() {
                    with alloc = wave_alloc { g_exit_args.push(EmitVal::resolve(&val_map, at(plan.pre_args, pos))) };
                }
                push_br_emit(&mut func, EmitVal::New(has_any), prologue_blk, &[], exit_blk_new, &g_exit_args, &mut fixups);
            }

            // 2. `prologue`: executes Stage 0 for iteration `0` (`val_0 = load(ptr_0)`),
            //    then branches to `kernel` (if `>= 2` iterations) or `epilogue` (`n == 1`).
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let mut pro_map = crate::guard_vec(with alloc = wave_alloc { val_map.clone_in() }, wave_alloc);
            let mut pro_aliases = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::new() },
                move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
            );
            let mut pro_fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
            for pos in 0..plan.pre_args.len() {
                let pa = at(plan.pre_args, pos);
                let mapped_pa = at(&val_map, to_idx(pa));
                set_at(&mut pro_map, h_params.start + pos, mapped_pa);
                if mapped_pa == NONE {
                    with alloc = wave_alloc { pro_aliases.push((to_u32(h_params.start + pos), pa)) };
                }
            }
            for &s0 in plan.stage0_insts.iter() {
                let si = to_idx(s0);
                let mapped = copy_remapped_with_fixups(&view, si, &pro_map, Some(&blk_map), &mut func, &mut pro_fixups);
                set_at(&mut pro_map, si, mapped);
            }
            forward_fixups_with_aliases(&mut pro_fixups, &pro_aliases, &mut fixups);
            let k1 = push_iconst(&mut func, plan.iv_ty, 1);
            let iv_1 = push_bin_emit(
                &mut func, Op::Add, Flags::NONE, plan.iv_ty, iv_init_emit, EmitVal::New(k1), &mut fixups,
            );
            let has_two = push_icmp_emit(&mut func, IntCond::Ult, EmitVal::New(iv_1), bound_emit, &mut fixups);
            let mut pro_out = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(stage_count) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for &pa in plan.pre_args {
                with alloc = wave_alloc { pro_out.push(EmitVal::resolve(&val_map, pa)) };
            }
            for &ld in plan.stage0_loads.iter() {
                with alloc = wave_alloc { pro_out.push(EmitVal::New(at(&pro_map, to_idx(ld)))) };
            }
            push_br_emit(&mut func, EmitVal::New(has_two), kernel_blk, &pro_out, epilogue_blk, &pro_out, &mut fixups);

            // 3. `kernel`: steady-state software-pipelined loop body.
            //    Stops while `i + 1` is still in bounds so `ptr[n]` is NEVER loaded!
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let mut k_params = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.pre_args.len()) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for pos in 0..plan.pre_args.len() {
                let p_ty = Ty(at(view.tys, h_params.start + pos));
                with alloc = wave_alloc { k_params.push(push_raw_inst(&mut func, Op::Param, Flags::NONE, p_ty, 0)) };
            }
            let mut k_loaded = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.stage0_loads.len()) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for &ld in plan.stage0_loads.iter() {
                let l_ty = Ty(at(view.tys, to_idx(ld)));
                with alloc = wave_alloc { k_loaded.push(push_raw_inst(&mut func, Op::Param, Flags::NONE, l_ty, 0)) };
            }
            let k1 = push_iconst(&mut func, plan.iv_ty, 1);
            let i_k = at(&k_params, plan.iv_pos);
            let i_next = push_bin(&mut func, Op::Add, Flags::NONE, plan.iv_ty, i_k, k1);


            // Emit Stage 1 for iteration `i_k` consuming prefetched `k_loaded`.
            let mut s1_map = crate::guard_vec(with alloc = wave_alloc { val_map.clone_in() }, wave_alloc);
            for pos in 0..plan.pre_args.len() {
                set_at(&mut s1_map, h_params.start + pos, at(&k_params, pos));
            }
            for (lidx, &ld) in plan.stage0_loads.iter().enumerate() {
                set_at(&mut s1_map, to_idx(ld), at(&k_loaded, lidx));
            }
            set_at(&mut s1_map, to_idx(plan.iv_next_inst), i_next);
            // Start the next iteration as soon as the current one's memory accesses
            // finish. This preserves fault order and all loop-carried dependences,
            // including wrapping addresses and stores with a runtime vector width.
            let split = plan.stage1_insts.iter()
                .rposition(|&i| matches!(view.op(to_idx(i)), Op::Load | Op::Store))
                .map_or(0, |pos| pos + 1);
            let (prefix, suffix) = plan.stage1_insts.split_at(split);
            let mut s0_map = crate::guard_vec(with alloc = wave_alloc { val_map.clone_in() }, wave_alloc);
            set_at(&mut s0_map, to_idx(plan.iv_inst), i_next);
            for (insts, stage0) in [(prefix, false), (plan.stage0_insts.as_slice(), true), (suffix, false)] {
                let map = if stage0 { &mut s0_map } else { &mut s1_map };
                for &inst in insts {
                    let si = to_idx(inst);
                    let mapped = copy_remapped_with_fixups(&view, si, map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(map, si, mapped);
                }
            }

            let i_next2 = push_bin(&mut func, Op::Add, Flags::NONE, plan.iv_ty, i_next, k1);
            let keep_kernel = push_icmp_emit(&mut func, IntCond::Ult, EmitVal::New(i_next2), bound_emit, &mut fixups);
            let mut k_out = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(stage_count) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for pos in 0..plan.pre_args.len() {
                if pos == plan.iv_pos {
                    with alloc = wave_alloc { k_out.push(EmitVal::New(i_next)) };
                } else {
                    with alloc = wave_alloc { k_out.push(EmitVal::resolve(&s1_map, at(plan.back_args, pos))) };
                }
            }
            for &ld in plan.stage0_loads.iter() {
                with alloc = wave_alloc { k_out.push(EmitVal::New(at(&s0_map, to_idx(ld)))) };
            }
            push_br_emit(&mut func, EmitVal::New(keep_kernel), kernel_blk, &k_out, epilogue_blk, &k_out, &mut fixups);

            // 4. `epilogue`: finishes Stage 1 for the final iteration `n - 1` using the last
            //    already-loaded value(s) — zero extra loads!
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let mut e_params = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.pre_args.len()) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for pos in 0..plan.pre_args.len() {
                let p_ty = Ty(at(view.tys, h_params.start + pos));
                with alloc = wave_alloc { e_params.push(push_raw_inst(&mut func, Op::Param, Flags::NONE, p_ty, 0)) };
            }
            let mut e_loaded = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.stage0_loads.len()) },
                move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
            );
            for &ld in plan.stage0_loads.iter() {
                let l_ty = Ty(at(view.tys, to_idx(ld)));
                with alloc = wave_alloc { e_loaded.push(push_raw_inst(&mut func, Op::Param, Flags::NONE, l_ty, 0)) };
            }
            let ek1 = push_iconst(&mut func, plan.iv_ty, 1);
            let i_after = push_bin(&mut func, Op::Add, Flags::NONE, plan.iv_ty, at(&e_params, plan.iv_pos), ek1);

            let mut e_map = crate::guard_vec(with alloc = wave_alloc { val_map.clone_in() }, wave_alloc);
            for pos in 0..plan.pre_args.len() {
                set_at(&mut e_map, h_params.start + pos, at(&e_params, pos));
            }
            for (lidx, &ld) in plan.stage0_loads.iter().enumerate() {
                set_at(&mut e_map, to_idx(ld), at(&e_loaded, lidx));
            }
            set_at(&mut e_map, to_idx(plan.iv_next_inst), i_after);
            for &s1 in plan.stage1_insts.iter() {
                let si = to_idx(s1);
                let mapped = copy_remapped_with_fixups(&view, si, &e_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut e_map, si, mapped);
            }

            let mut epi_exit_args = super::scratch_vec(exit_count, wave_alloc);
            match plan.shape {
                LoopShape::HeaderBody { .. } => {
                    for &ea in plan.exit_args {
                        let ei = to_idx(ea);
                        if ei >= h_params.start && ei < h_params.end {
                            let pos = ei - h_params.start;
                            let fin = if pos == plan.iv_pos {
                                EmitVal::New(i_after)
                            } else {
                                EmitVal::resolve(&e_map, at(plan.back_args, pos))
                            };
                            with alloc = wave_alloc { epi_exit_args.push(fin) };
                        } else {
                            with alloc = wave_alloc { epi_exit_args.push(EmitVal::resolve(&val_map, ea)) };
                        }
                    }
                    for &pos in plan.promoted_header_params.iter() {
                        let fin = if pos == plan.iv_pos {
                            EmitVal::New(i_after)
                        } else {
                            EmitVal::resolve(&e_map, at(plan.back_args, pos))
                        };
                        with alloc = wave_alloc { epi_exit_args.push(fin) };
                    }
                }
                LoopShape::SingleBlock { .. } => {
                    for &ea in plan.exit_args {
                        with alloc = wave_alloc { epi_exit_args.push(EmitVal::resolve(&e_map, ea)) };
                    }
                    // For SingleBlock where `exit` had `header` as sole predecessor, `epilogue`
                    // now dominates `exit`, so expose epilogue's values in `val_map`.
                    for pos in 0..plan.pre_args.len() {
                        set_at(&mut val_map, h_params.start + pos, at(&e_params, pos));
                    }
                    for (lidx, &ld) in plan.stage0_loads.iter().enumerate() {
                        set_at(&mut val_map, to_idx(ld), at(&e_loaded, lidx));
                    }
                    set_at(&mut val_map, to_idx(plan.iv_next_inst), i_after);
                    for &s1 in plan.stage1_insts.iter() {
                        let si = to_idx(s1);
                        set_at(&mut val_map, si, at(&e_map, si));
                    }
                }
            }
            push_jump_emit(&mut func, exit_blk_new, &epi_exit_args, &mut fixups);
            continue;
        }

        // Emit remaining blocks; if `b_u32 == exit_blk` with promoted `HeaderBody` params,
        // materialize those new `Op::Param`s at the top of `exit`.
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        if b_u32 == exit_blk && !plan.promoted_header_params.is_empty() {
            let params_end = view.params(Block(b_u32)).end;
            for inst in range.start..params_end {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            for &pos in plan.promoted_header_params.iter() {
                let p_ty = Ty(at(view.tys, h_params.start + pos));
                let new_p = push_raw_inst(&mut func, Op::Param, Flags::NONE, p_ty, 0);
                set_at(&mut val_map, h_params.start + pos, new_p);
            }
            for inst in params_end..range.end {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
        } else {
            for inst in range {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in swing_modulo_schedule")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let stats = ModuloSchedStats {
        loops_pipelined: 1,
        loads_hoisted: to_u32(plan.stage0_loads.len()),
        res_mii: plan.res_mii,
        rec_mii: plan.rec_mii,
        declined_use_before_def: 0,
    };
    Ok(Some((func, stats)))
}

/// Applies Swing Modulo Scheduling (2-stage load-compute software pipelining) to eligible
/// counted loops in `view`, overlapping iteration `i + 1`'s load(s) with iteration `i`'s compute
/// while staying strictly within the register-pressure ceiling in `opts`.
pub fn swing_modulo_schedule<A: Allocator + Copy>(
    view: View<'_>,
    opts: ModuloSchedOpts,
    alloc: A,
) -> Result<ModuloSchedOutput<A>, SimplifyError> {
    let mut cur = view.to_func_in(alloc);
    let mut stats = ModuloSchedStats::default();
    for _ in 0..MAX_PIPELINED_LOOPS {
        let Some((next, one)) = pipeline_one_loop(cur.view(), opts, alloc)? else {
            break;
        };
        cur = next;
        stats.loops_pipelined = stats.loops_pipelined.saturating_add(one.loops_pipelined);
        stats.loads_hoisted = stats.loads_hoisted.saturating_add(one.loads_hoisted);
        if one.res_mii > stats.res_mii {
            stats.res_mii = one.res_mii;
        }
        if one.rec_mii > stats.rec_mii {
            stats.rec_mii = one.rec_mii;
        }
    }
    Ok(ModuloSchedOutput { func: cur, stats })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        Flags, Func, IntCond, ModuloSchedOpts, Op, Ty, swing_modulo_schedule, verify,
    };
    use crate::tests::must_ok;
    use crate::{
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{BlockKind, Conv, SlotKind},
    };

    /// Builds `fn(n: i64) -> i64` filling a 16-element stack array and running a tight
    /// crypto-mix reduction loop:
    /// `acc = rotr((acc ^ load(p[i])) * 0x9e3779b97f4a7c15, 17)`
    /// over `0..n` (so `n == 16` sits at the exact end of the 128-byte slot; any speculative
    /// out-of-bounds read of `p[16]` immediately traps in `eval::run_in`!).
    fn build_crypto_mix_header_body(cond: IntCond, store_first: bool) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let slot = b.slot(16 * 8, 3, SlotKind::Temp);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let p = b.slot_addr(slot);
        for k in 0..16u64 {
            let v = b.iconst(Ty::I64, u128::from(k.wrapping_mul(0x517c_c1b7_2722_0a95) ^ 0x1234_5678));
            b.store(Flags::NONE, v, p, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        let k_mix = b.iconst(Ty::I64, 0x9e37_79b9_7f4a_7c15u128);
        let rot17 = b.iconst(Ty::I64, 17);
        let seed = b.iconst(Ty::I64, 0xfeed_face_cafe_beefu128);
        b.jump((header, &[zero, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(cond, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let addr = b.ptr_add(Flags::NONE, p, off);
        if store_first {
            b.store(Flags::NONE, one, addr, 0, MemAttrs::aligned(3));
        }
        let loaded = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
        let xored = b.binary(Op::Xor, Flags::NONE, acc, loaded);
        let muled = b.binary(Op::Mul, Flags::NONE, xored, k_mix);
        let acc2 = b.binary(Op::Rotr, Flags::NONE, muled, rot17);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        must_ok(b.finish_checked())
    }

    /// Rotated single-block (do-while) form of the same crypto-mix loop.
    fn build_crypto_mix_single_block() -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let slot = b.slot(16 * 8, 3, SlotKind::Temp);
        let [entry, loop_blk, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let p = b.slot_addr(slot);
        for k in 0..16u64 {
            let v = b.iconst(Ty::I64, u128::from(k.wrapping_mul(0x94d0_49bb_1331_11eb) ^ 0xdead_beef));
            b.store(Flags::NONE, v, p, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        let k_mix = b.iconst(Ty::I64, 0x9e37_79b9_7f4a_7c15u128);
        let rot17 = b.iconst(Ty::I64, 17);
        let seed = b.iconst(Ty::I64, 0x1122_3344_5566_7788u128);
        let has_any = b.icmp(IntCond::Ult, zero, n);
        b.br(Flags::NONE, has_any, (loop_blk, &[zero, seed]), (exit, &[seed]));

        b.begin(loop_blk);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let addr = b.ptr_add(Flags::NONE, p, off);
        let loaded = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
        let xored = b.binary(Op::Xor, Flags::NONE, acc, loaded);
        let muled = b.binary(Op::Mul, Flags::NONE, xored, k_mix);
        let acc2 = b.binary(Op::Rotr, Flags::NONE, muled, rot17);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        let keep = b.icmp(IntCond::Ult, i2, n);
        b.br(Flags::NONE, keep, (loop_blk, &[i2, acc2]), (exit, &[acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn sms_declines_same_iteration_store_before_load() {
        let func = build_crypto_mix_header_body(IntCond::Ult, true);
        let out = must_ok(swing_modulo_schedule(func.view(), ModuloSchedOpts::apple_m5(), TestHeap));
        assert_eq!(out.stats.loads_hoisted, 0);
    }

    #[test]
    fn sms_declines_inclusive_bound_that_may_be_max() {
        let func = build_crypto_mix_header_body(IntCond::Ule, false);
        let out = must_ok(swing_modulo_schedule(func.view(), ModuloSchedOpts::apple_m5(), TestHeap));
        assert_eq!(out.stats.loops_pipelined, 0);
    }

    #[test]
    fn sms_pipelines_crypto_mix_header_body_exact_no_oob() {
        let func = build_crypto_mix_header_body(IntCond::Ult, false);
        let out = must_ok(swing_modulo_schedule(func.view(), ModuloSchedOpts::apple_m5(), TestHeap));
        assert!(verify(out.func.view()).is_ok());
        assert_eq!(out.stats.loops_pipelined, 1);
        assert_eq!(out.stats.loads_hoisted, 1);
        assert!(out.stats.res_mii >= 1);
        assert!(out.stats.rec_mii >= 5, "expected xor+mul+rotr RecMII >= 5, got {}", out.stats.rec_mii);

        // Verify bit-exact equivalence across every edge case including exact slot boundary n=16!
        for &n in &[0u128, 1, 2, 3, 7, 16] {
            let Outcome::Returned(orig) = must_ok(eval::run_in(func.view(), &[Val::Int(n)], 50_000, TestHeap)) else {
                panic!("original eval failed at n={n}");
            };
            let Outcome::Returned(piped) =
                must_ok(eval::run_in(out.func.view(), &[Val::Int(n)], 50_000, TestHeap))
            else {
                panic!("pipelined eval failed (possible OOB load!) at n={n}");
            };
            assert_eq!(orig, piped, "crypto-mix HeaderBody mismatch at n={n}");
        }

        // Idempotence: a second SMS pass must not re-pipeline the steady-state kernel.
        let second = must_ok(swing_modulo_schedule(out.func.view(), ModuloSchedOpts::apple_m5(), TestHeap));
        assert_eq!(second.stats.loops_pipelined, 0);
    }

    #[test]
    fn sms_pipelines_rotated_single_block_exact_no_oob() {
        let func = build_crypto_mix_single_block();
        let out = must_ok(swing_modulo_schedule(func.view(), ModuloSchedOpts::apple_m5(), TestHeap));
        assert!(verify(out.func.view()).is_ok());
        assert_eq!(out.stats.loops_pipelined, 1);
        assert_eq!(out.stats.loads_hoisted, 1);
        assert!(out.stats.rec_mii >= 5);

        for &n in &[0u128, 1, 2, 3, 7, 16] {
            let Outcome::Returned(orig) = must_ok(eval::run_in(func.view(), &[Val::Int(n)], 50_000, TestHeap)) else {
                panic!("original rotated eval failed at n={n}");
            };
            let Outcome::Returned(piped) =
                must_ok(eval::run_in(out.func.view(), &[Val::Int(n)], 50_000, TestHeap))
            else {
                panic!("pipelined rotated eval failed at n={n}");
            };
            assert_eq!(orig, piped, "crypto-mix SingleBlock mismatch at n={n}");
        }
    }

    #[test]
    fn sms_respects_register_pressure_ceiling() {
        let func = build_crypto_mix_header_body(IntCond::Ult, false);
        let tight = ModuloSchedOpts {
            max_gprs: 3,
            max_fprs: 28,
            min_compute_latency: 3,
        };
        let out = must_ok(swing_modulo_schedule(func.view(), tight, TestHeap));
        assert_eq!(out.stats.loops_pipelined, 0, "must refuse to pipeline when register budget is exceeded");
    }

    #[test]
    fn sms_pipelines_inplace_load_compute_store_loop() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let slot = b.slot(16 * 8, 3, SlotKind::Temp);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let p = b.slot_addr(slot);
        for k in 0..16u64 {
            let v = b.iconst(Ty::I64, u128::from(k * 37 + 11));
            b.store(Flags::NONE, v, p, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        let k_mul = b.iconst(Ty::I64, 0xbf58_476d_1ce4_e5b9u128);
        let rot13 = b.iconst(Ty::I64, 13);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let addr = b.ptr_add(Flags::NONE, p, off);
        let val = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
        let mixed = b.binary(Op::Mul, Flags::NONE, val, k_mul);
        let rot = b.binary(Op::Rotr, Flags::NONE, mixed, rot13);
        b.store(Flags::NONE, rot, addr, 0, MemAttrs::aligned(3));
        let acc2 = b.binary(Op::Xor, Flags::NONE, acc, rot);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(swing_modulo_schedule(func.view(), ModuloSchedOpts::apple_m5(), TestHeap));
        assert!(verify(out.func.view()).is_ok());
        assert_eq!(out.stats.loops_pipelined, 1);

        for &n in &[0u128, 1, 2, 3, 7, 16] {
            let Outcome::Returned(orig) = must_ok(eval::run_in(func.view(), &[Val::Int(n)], 50_000, TestHeap)) else {
                panic!("orig inplace eval failed at n={n}");
            };
            let Outcome::Returned(piped) =
                must_ok(eval::run_in(out.func.view(), &[Val::Int(n)], 50_000, TestHeap))
            else {
                panic!("piped inplace eval failed at n={n}");
            };
            assert_eq!(orig, piped, "inplace load+compute+store mismatch at n={n}");
        }
    }
}
