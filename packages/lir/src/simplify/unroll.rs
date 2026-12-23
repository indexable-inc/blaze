//! 4x Scalar Loop Unrolling with Independent Multi-Accumulators (`unroll_scalar_loops`).
//!
//! Breaks loop-carried ALU/multiplier dependency chains on scalar reduction loops that are not
//! SIMD-vectorizable (e.g., constant division/modulo `i / 10 + i % 10`, integer hashing, CRC,
//! unswitched devirtualized loops):
//!
//! - Clones the loop body 4x (`i`, `i+1`, `i+2`, `i+3`) with **4 independent scalar accumulators**
//!   (`acc0, acc1, acc2, acc3`) per associative reduction (`Add`, `Xor`, `Or`, `And`), allowing
//!   out-of-order cores (Apple Silicon 6-ALU / 2-MUL, Zen 5 4-ALU) to execute 4 iterations in
//!   parallel!
//! - Finishes any `< 4` tail iterations in the untouched original scalar loop for bit-exact
//!   equivalence across every trip count (`0, 1, 2, 3, 4, 5, ...`).
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::Alloc;

use super::{
    scratch_filled, scratch_vec,
    decode::IntMode::ZeroIndex,
    SimplifyError,
    dce::{
        EmitVal, Item, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, each, emit_data_val,
        for_each_use, forward_fixups_with_aliases, push_bin_emit, push_br_emit, push_icmp_emit, push_jump_emit,
        scratch_owners, push_bin, push_iconst, push_raw_inst, removable,
    },
    at, idx_or_zero as to_idx, set_at, to_u32,
};
use crate::{
    GuardedVec, Block, Flags, Func, IntCond, Op, Ty, View,
    cfg::AllPreds,
    func::BlockKind,
    verify,
};

/// Telemetry returned by [`unroll_scalar_loops`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct UnrollStats {
    pub loops_unrolled: u32,
}

/// Output of [`unroll_scalar_loops`].
#[derive(Debug)]
pub struct UnrollOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: UnrollStats,
}

const UNROLL_FACTOR: usize = 4;
const MAX_BODY_INSTS: usize = 24;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScalarLoopShape {
    HeaderBody { header: u32, body: u32, exit: u32 },
    SingleBlock { header: u32, exit: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RedKind {
    /// Associative integer reduction (`Add`, `Xor`, `Or`, `And`): 4 independent accumulators.
    AssocInt,
    /// Strict IEEE-754 FP reduction (`Fadd` on `F64`/`F32`): 4 body evals first, then 4 chained `fadd`s.
    StrictFadd,
    /// Non-associative serial recurrence (`s -> f(s, iter)`): `update_inst` stays in `body_insts`,
    /// threaded `s0 -> s1 -> s2 -> s3 -> s4` across the 4 unrolled bodies while batching unit loads.
    Serial,
}

#[derive(Clone, Copy)]
struct ScalarReduction {
    param_pos: usize,
    param_inst: u32,
    init_val: u32,
    op: Op,
    flags: Flags,
    ty: Ty,
    kind: RedKind,
    update_inst: u32,
    elem_val: u32,
}

impl ScalarReduction {
    #[inline]
    fn is_single_acc(self) -> bool {
        matches!(self.kind, RedKind::StrictFadd | RedKind::Serial)
    }

    /// The unrolled loop and its reduction block receive the same accumulator layout.
    fn emit_params<A: Allocator>(self, func: &mut Func<A>) -> [u32; UNROLL_FACTOR] {
        let mut lanes = [push_raw_inst(func, Op::Param, Flags::NONE, self.ty, 0); UNROLL_FACTOR];
        if !self.is_single_acc() {
            for lane in lanes.iter_mut().skip(1) {
                *lane = push_raw_inst(func, Op::Param, Flags::NONE, self.ty, 0);
            }
        }
        lanes
    }
}

#[derive(Clone, Copy)]
struct UnitLoad {
    inst: u32,
    base: u32,
    ty: Ty,
    shift: u32,
    off: i32,
    mem_attr: u32,
}

struct UnrollPlan<'a> {
    preheader: u32,
    shape: ScalarLoopShape,
    iv_pos: usize,
    iv_inst: u32,
    iv_ty: Ty,
    iv_init: u32,
    bound: u32,
    /// Loop exit comparison instruction (`Op::Icmp`) and condition (`IntCond::Ult` / `IntCond::Ule`).
    cond_val: u32,
    /// `true` iff a `HeaderBody` body instruction or reduction element reads `cond_val`, which is
    /// provably `true` (`i1 1`) on every unrolled iteration (`iv + u < u_end <= bound`).
    header_cond_used: bool,
    cmp_cond: IntCond,
    pre_args: GuardedVec<'a, u32>,
    reductions: GuardedVec<'a, ScalarReduction>,
    /// Unit-stride scalar loads (`i8`/`i16`/`i32`/`i64`/`ptr`/`f32`/`f64`) emitted contiguously
    /// (`+0, +stride, +2*stride, +3*stride`) for `ldp` pair fusion!
    unit_loads: GuardedVec<'a, UnitLoad>,
    /// Ordered body instructions to replicate 4x (excluding IV step, exit cmp, unit_loads, and reduction updates).
    body_insts: GuardedVec<'a, u32>,
    single_exit_args: GuardedVec<'a, u32>,
    /// Indices into `reductions` whose `update_inst` escapes directly into `exit` (and is promoted
    /// to a new `Op::Param` on `exit` for `SingleBlock` loops).
    promoted_exits: GuardedVec<'a, usize>,
}

fn find_unrollable_loop<'a, A: Allocator + Copy>(view: &View<'_>, alloc: A, wave_alloc: Alloc<'a>) -> Option<UnrollPlan<'a>> {
    let blocks = view.blocks();
    let len = view.len();
    if blocks < 2 {
        return None;
    }

    let inst_block = scratch_owners(view, wave_alloc);
    let preds = AllPreds::build(view, alloc);

    // Index cross-block uses once, including branch arguments. A candidate consists
    // of at most two blocks, so one foreign user and a "multiple" bit suffice.
    let mut foreign = scratch_filled(len, NONE, wave_alloc);
    let mut multiple = scratch_filled(len, false, wave_alloc);
    let mut local_uses = scratch_filled(len, 0u32, wave_alloc);
    for inst in 0..len {
        let user = at(&inst_block, inst);
        for_each_use(view, inst, |v| {
            let i = to_idx(v);
            if at(&inst_block, i) == user {
                let count = at(&local_uses, i);
                set_at(&mut local_uses, i, count.saturating_add(1));
            } else if at(&foreign, i) == NONE {
                set_at(&mut foreign, i, user);
            } else if at(&foreign, i) != user {
                set_at(&mut multiple, i, true);
            }
        });
    }
    // Reuse scratch across candidates. Only entries in the candidate are read.
    let mut is_red_upd = scratch_filled(len, false, wave_alloc);
    let mut is_unit_load_or_addr = scratch_filled(len, false, wave_alloc);
    let mut is_unit_addr_helper = scratch_filled(len, false, wave_alloc);
    let mut avail_in_u_loop = scratch_filled(len, false, wave_alloc);

    for h in 1..blocks {
        let header = to_u32(h);
        if view.block_kind(Block(header)) != BlockKind::Normal {
            continue;
        }
        let Some(&[p0, p1]) = preds.get(h) else { continue };
        let (preheader, latch) = if p0 < header && p1 >= header {
            (p0, p1)
        } else if p1 < header && p0 >= header {
            (p1, p0)
        } else {
            continue;
        };
        let pre_term = view.terminator(Block(preheader));
        if view.op(pre_term) != Op::Jump {
            continue;
        }
        let pre_at = to_idx(at(view.data, pre_term));
        if at(view.extra, pre_at) != header {
            continue;
        }
        let h_params = view.params(Block(header));
        let pre_argc = to_idx(at(view.extra, pre_at + 1));
        if h_params.len() < 2 || h_params.len() > MAX_BODY_INSTS + 1 || pre_argc != h_params.len() {
            continue;
        }
        let mut pre_args = scratch_vec(pre_argc, wave_alloc);
        for k in 0..pre_argc {
            with alloc = wave_alloc { pre_args.push(at(view.extra, pre_at + 2 + k)) };
        }

        let (shape, body_block, back_args_start, cond_val, single_exit_args) = if latch == header {
            let h_term = view.terminator(Block(header));
            if view.op(h_term) != Op::Br {
                continue;
            }
            let idx = to_idx(at(view.data, h_term));
            let cv = at(view.extra, idx);
            let t_blk = at(view.extra, idx + 1);
            let t_argc = to_idx(at(view.extra, idx + 2));
            let e_at = idx + 3 + t_argc;
            let e_blk = at(view.extra, e_at);
            let e_argc = to_idx(at(view.extra, e_at + 1));
            if t_blk != header || e_blk == header || t_argc != h_params.len() {
                continue;
            }
            let exit = view.extra.get(e_at.checked_add(2)?..)?.get(..e_argc)?;
            let mut ex_args = scratch_vec(exit.len(), wave_alloc);
            for &arg in exit {
                with alloc = wave_alloc { ex_args.push(arg) };
            }
            (ScalarLoopShape::SingleBlock { header, exit: e_blk }, header, idx + 3, cv, ex_args)
        } else {
            let latch_single = preds.get(to_idx(latch)) == Some(&[header]);
            if !latch_single || !view.params(Block(latch)).is_empty() {
                continue;
            }
            let h_term = view.terminator(Block(header));
            let b_term = view.terminator(Block(latch));
            if view.op(h_term) != Op::Br || view.op(b_term) != Op::Jump {
                continue;
            }
            let hat = to_idx(at(view.data, h_term));
            let cv = at(view.extra, hat);
            let t_blk = at(view.extra, hat + 1);
            let t_argc = to_idx(at(view.extra, hat + 2));
            let e_at = hat + 3 + t_argc;
            let e_blk = at(view.extra, e_at);
            let bat = to_idx(at(view.data, b_term));
            if t_blk != latch || t_argc != 0 || e_blk == header || e_blk == latch {
                continue;
            }
            if at(view.extra, bat) != header || to_idx(at(view.extra, bat + 1)) != h_params.len() {
                continue;
            }
            let h_range = view.block(Block(header));
            if (h_params.end..(h_range.end - 1)).any(|inst| inst != to_idx(cv)) {
                continue;
            }
            (ScalarLoopShape::HeaderBody { header, body: latch, exit: e_blk }, latch, bat + 2, cv, scratch_vec(0, wave_alloc))
        };

        let is_loop_blk = |b: u32| b == header || b == body_block;
        let ci = to_idx(cond_val);
        if view.op(ci) != Op::Icmp {
            continue;
        }
        let cat = to_idx(at(view.data, ci));
        let Some(cmp_cond) = IntCond::from_word(at(view.extra, cat)).filter(|c| matches!(c, IntCond::Ult | IntCond::Ule)) else {
            continue;
        };
        let cmp_lhs = at(view.extra, cat + 1);
        let bound = at(view.extra, cat + 2);
        // The guard, remainder and tail must agree on the same bound.
        if is_loop_blk(at(&inst_block, to_idx(bound))) || view.op(to_idx(bound)) == Op::Uninit {
            continue;
        }

        // Match unit-step induction variable `i` (`i_next = i + 1`).
        let mut found_iv = None;
        for pos in 0..h_params.len() {
            let p_idx = h_params.start + pos;
            let p_inst = to_u32(p_idx);
            let back_v = at(view.extra, back_args_start + pos);
            let back_i = to_idx(back_v);
            let p_ty = Ty(at(view.tys, p_idx));
            if p_ty != Ty::I64 && p_ty != Ty::I32 {
                continue;
            }
            if view.op(back_i) != Op::Add {
                continue;
            }
            let aat = to_idx(at(view.data, back_i));
            let (al, ar) = (at(view.extra, aat), at(view.extra, aat + 1));
            let is_step1 = (al == p_inst && ZeroIndex.const_u64(view, to_idx(ar)) == Some(1))
                || (ar == p_inst && ZeroIndex.const_u64(view, to_idx(al)) == Some(1));
            if !is_step1 {
                continue;
            }
            let ok_cmp = match shape {
                ScalarLoopShape::HeaderBody { .. } => cmp_lhs == p_inst,
                ScalarLoopShape::SingleBlock { .. } => cmp_lhs == back_v,
            };
            if ok_cmp {
                found_iv = Some((pos, p_inst, back_v, p_ty));
                break;
            }
        }
        let Some((iv_pos, iv_inst, iv_next_inst, iv_ty)) = found_iv else {
            continue;
        };
        let iv_init = at(&pre_args, iv_pos);
        // Splitting one incoming edge operand across several arithmetic uses
        // would let an unfrozen initializer choose a different start each time.
        if view.op(to_idx(iv_init)) == Op::Uninit {
            continue;
        }

        let body_range = view.block(Block(body_block));
        let body_start = if body_block == header { h_params.end } else { body_range.start };
        let body_end = body_range.end - 1;
        if body_end - body_start == 0 || body_end - body_start > MAX_BODY_INSTS {
            continue;
        }

        // Skip loops with calls, stores, volatile loads, atomics, vectors (already vectorized!),
        // or trapping variable divisions! Non-volatile scalar `Load`s are allowed (vectorizable
        // loops have already been vectorized earlier in the pipeline, leaving their scalar tails
        // with 3 header predecessors).
        let mut body_ok = true;
        for inst in body_start..body_end {
            let op = view.op(inst);
            let ty = Ty(at(view.tys, inst));
            if ty.is_vector() {
                body_ok = false;
                break;
            }
            // Reordering across iterations requires effect-free operations.
            // In particular, GPU collectives, barriers and provenance exposure
            // must never be admitted by a stale blacklist.
            let safe = if op == Op::Load {
                !Flags(at(view.flags, inst)).contains(Flags::VOLATILE)
            } else if matches!(op, Op::Udiv | Op::Urem) {
                let idx = to_idx(at(view.data, inst));
                let rhs = to_idx(at(view.extra, idx + 1));
                ZeroIndex.const_u64(view, rhs).is_some_and(|d| d != 0)
            } else {
                op == Op::Assume || removable(op)
            };
            if !safe {
                body_ok = false;
                break;
            }
            set_at(&mut is_red_upd, inst, false);
            set_at(&mut is_unit_load_or_addr, inst, false);
            set_at(&mut is_unit_addr_helper, inst, false);
            set_at(&mut avail_in_u_loop, inst, false);
        }
        if !body_ok {
            continue;
        }

        // Match every non-IV header parameter as:
        // 1. An associative integer reduction (`Add`, `Xor`, `Or`, `And` -> 4 independent accumulators),
        // 2. A strict-order IEEE-754 FP reduction (`Fadd` on `F64`/`F32` -> 1 sequentially threaded accumulator), OR
        // 3. A general non-associative serial recurrence (`s -> f(s, iter)` -> threaded sequentially across 4
        //    unrolled bodies while batching 4 contiguous unit-stride loads into `ldp` pairs!).
        let iv_next_idx = to_idx(iv_next_inst);
        let mut reductions: GuardedVec<'_, ScalarReduction> = scratch_vec(0, wave_alloc);
        let mut bad_param = false;
        for pos in 0..h_params.len() {
            if pos == iv_pos {
                continue;
            }
            let p_idx = h_params.start + pos;
            let p_inst = to_u32(p_idx);
            let p_ty = Ty(at(view.tys, p_idx));
            let back_v = at(view.extra, back_args_start + pos);
            let bi = to_idx(back_v);
            let bop = view.op(bi);
            let bflags = Flags(at(view.flags, bi));
            if at(&inst_block, bi) != body_block || bi == iv_next_idx || bi == ci {
                bad_param = true;
                break;
            }
            let is_int_red = (p_ty == Ty::I64 || p_ty == Ty::I32)
                && matches!(bop, Op::Add | Op::Xor | Op::Or | Op::And);
            let is_fp_red = (p_ty == Ty::F64 || p_ty == Ty::F32) && bop == Op::Fadd;
            let mut matched_simple = None;
            if is_int_red || is_fp_red {
                let bat = to_idx(at(view.data, bi));
                let (l, r) = (at(view.extra, bat), at(view.extra, bat + 1));
                // Require strictly one operand to be `p_inst`: a self-dependent recurrence such as
                // `t = add a, a` or `t = fadd a, a` is NOT an independent-element reduction
                // (`a_{k+1} = op(a_k, elem_k)`) and must stay on `RedKind::Serial`.
                let elem_opt = if l == p_inst && r != p_inst {
                    Some(r)
                } else if is_int_red && r == p_inst && l != p_inst {
                    Some(l)
                } else {
                    None
                };
                if let Some(elem_val) = elem_opt {
                    // Ensure neither the accumulator param nor its update is read by any other
                    // body instruction (e.g. an `Op::Assume` guard over `acc2`): an `AssocInt`
                    // split turns `acc` into 4 partial lane accumulators, and `is_red_upd` omits
                    // `back_v` from `body_insts`, so any in-body reader of `p_inst` or `back_v`
                    // must stay on the sequential `RedKind::Serial` path (or decline).
                    let mut other_use = false;
                    for inst in body_start..body_end {
                        if inst == bi {
                            continue;
                        }
                        for_each_use(view, inst, |v| {
                            if v == p_inst || v == back_v {
                                other_use = true;
                            }
                        });
                    }
                    if !other_use {
                        matched_simple = Some((
                            if is_fp_red { RedKind::StrictFadd } else { RedKind::AssocInt },
                            elem_val,
                        ));
                    }
                }
            }
            if let Some((kind, elem_val)) = matched_simple {
                set_at(&mut is_red_upd, bi, true);
                with alloc = wave_alloc { reductions.push(ScalarReduction {
                    param_pos: pos,
                    param_inst: p_inst,
                    init_val: at(&pre_args, pos),
                    op: bop,
                    flags: bflags,
                    ty: p_ty,
                    kind,
                    update_inst: back_v,
                    elem_val,
                }) };
            } else if matches!(p_ty, Ty::I64 | Ty::I32 | Ty::F64 | Ty::F32) {
                with alloc = wave_alloc { reductions.push(ScalarReduction {
                    param_pos: pos,
                    param_inst: p_inst,
                    init_val: at(&pre_args, pos),
                    op: bop,
                    flags: bflags,
                    ty: p_ty,
                    kind: RedKind::Serial,
                    update_inst: back_v,
                    elem_val: NONE,
                }) };
            } else {
                bad_param = true;
                break;
            }
        }
        if bad_param || reductions.is_empty() {
            continue;
        }

        // Ensure no body instruction escapes illegally outside the loop.
        // For `SingleBlock { header, exit }` where `exit` has only `header` as predecessor, a
        // reduction update (`acc2`) used directly in downstream blocks is safely promoted to a
        // new block parameter on `exit`!
        let mut bad_escape = false;
        let mut promoted_exits: GuardedVec<'_, usize> = scratch_vec(0, wave_alloc);
        let mut update_index = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        for (idx, red) in reductions.iter().enumerate().rev() {
            update_index.insert(red.update_inst, idx);
        }
        let can_promote_exit = match shape {
            ScalarLoopShape::SingleBlock { header: sh, exit: ex } => {
                preds.get(to_idx(ex)) == Some(&[sh])
            }
            ScalarLoopShape::HeaderBody { .. } => false,
        };
        // HeaderBody always enters the original header before exiting, so
        // header parameters remain available. SingleBlock can bypass it.
        let header_dominates_exit = matches!(shape, ScalarLoopShape::HeaderBody { .. });
        let header_defs = view.block(Block(header));
        let extra_defs = if body_block == header { 0..0 } else { body_range.clone() };
        for vi in header_defs.chain(extra_defs) {
            let user = at(&foreign, vi);
            if user == NONE || (!at(&multiple, vi) && is_loop_blk(user))
                || (header_dominates_exit && h_params.contains(&vi))
            {
                continue;
            }
            if can_promote_exit {
                if let Some(&ridx) = update_index.get(&to_u32(vi)) {
                    with alloc = wave_alloc { promoted_exits.push(ridx) };
                    continue;
                }
            }
            bad_escape = true;
            break;
        }
        if bad_escape {
            continue;
        }
        if matches!(shape, ScalarLoopShape::SingleBlock { .. })
            && single_exit_args.iter().any(|&ea| {
                let ei = to_idx(ea);
                is_loop_blk(at(&inst_block, ei)) && !update_index.contains_key(&ea)
            })
        {
            continue;
        }

        // Identify unit-stride scalar loads (`i8`/`i16`/`i32`/`i64`/`ptr`/`f32`/`f64`) addressed as
        // `ptr_add(base, iv << shift)` / `ptr_add(base, iv * stride)` (or `ptr_add(base, iv)` for `i8`)
        // so we emit all 4 adjacent loads per base contiguously (`+0, +stride, +2*stride, +3*stride`)
        // for AArch64 `ldp x, x` / `ldp w, w` / `ldp d, d` pair fusion!
        let mut unit_loads: GuardedVec<'_, UnitLoad> = scratch_vec(0, wave_alloc);
        let is_iv_val = |v: u32| -> bool {
            v == iv_inst
                || (view.op(to_idx(v)) == Op::Zext
                    && at(&inst_block, to_idx(v)) == body_block
                    && at(view.data, to_idx(v)) == iv_inst)
        };
        for inst in body_start..body_end {
            if view.op(inst) == Op::Load && view.head.ptr_bits == 64 {
                let lty = Ty(at(view.tys, inst));
                let shift = if lty == Ty::F64 || lty == Ty::I64 || lty == Ty::PTR {
                    3u32
                } else if lty == Ty::F32 || lty == Ty::I32 {
                    2
                } else if lty == Ty::I16 {
                    1
                } else if lty == Ty::I8 {
                    0
                } else {
                    continue;
                };
                let stride = 1i32 << shift;
                let idx = to_idx(at(view.data, inst));
                let ptr = to_idx(at(view.extra, idx));
                let off = i32::from_ne_bytes(at(view.extra, idx + 1).to_ne_bytes());
                if off.checked_add(3 * stride).is_none() {
                    continue;
                }
                if view.op(ptr) == Op::PtrAdd && at(&inst_block, ptr) == body_block {
                    let pat = to_idx(at(view.data, ptr));
                    let base = at(view.extra, pat);
                    let by_u32 = at(view.extra, pat + 1);
                    let by = to_idx(by_u32);
                    // PtrAdd sign-extends its offset. The synthesized stream
                    // scales in i64 and carries a generic pointer, so it cannot
                    // replace a narrow wrapping offset or another address space.
                    if !is_loop_blk(at(&inst_block, to_idx(base)))
                        && view.op(to_idx(base)) != Op::Uninit
                        && Ty(at(view.tys, to_idx(base))) == Ty::PTR
                        && Ty(at(view.tys, by)) == Ty::I64
                    {
                        let (is_unit, extra_zext) = if shift == 0 {
                            let z = if by_u32 != iv_inst && is_iv_val(by_u32) { Some(by) } else { None };
                            (is_iv_val(by_u32), z)
                        } else if at(&inst_block, by) == body_block {
                            if view.op(by) == Op::Shl {
                                let sat = to_idx(at(view.data, by));
                                let lhs = at(view.extra, sat);
                                let ok = is_iv_val(lhs)
                                    && ZeroIndex.const_u64(view, to_idx(at(view.extra, sat + 1))) == Some(u64::from(shift));
                                let z = if ok && lhs != iv_inst { Some(to_idx(lhs)) } else { None };
                                (ok, z)
                            } else if view.op(by) == Op::Mul {
                                let mat = to_idx(at(view.data, by));
                                let (l, r) = (at(view.extra, mat), at(view.extra, mat + 1));
                                if is_iv_val(l) && ZeroIndex.const_u64(view, to_idx(r)) == Some(1u64 << shift) {
                                    (true, (l != iv_inst).then_some(to_idx(l)))
                                } else if is_iv_val(r) && ZeroIndex.const_u64(view, to_idx(l)) == Some(1u64 << shift) {
                                    (true, (r != iv_inst).then_some(to_idx(r)))
                                } else {
                                    (false, None)
                                }
                            } else {
                                (false, None)
                            }
                        } else {
                            (false, None)
                        };
                        if is_unit {
                            with alloc = wave_alloc { unit_loads.push(UnitLoad {
                                inst: to_u32(inst),
                                base,
                                ty: lty,
                                shift,
                                off,
                                mem_attr: at(view.attrs, inst),
                            }) };
                            set_at(&mut is_unit_load_or_addr, inst, true);
                            if at(&local_uses, ptr) == 1 {
                                set_at(&mut is_unit_load_or_addr, ptr, true);
                            }
                            if shift > 0 && at(&inst_block, by) == body_block {
                                set_at(&mut is_unit_addr_helper, by, true);
                            }
                            if let Some(zi) = extra_zext {
                                set_at(&mut is_unit_addr_helper, zi, true);
                            }
                        }
                    }
                }
            }
        }
        // Only unroll non-associative serial recurrences when there is a single recurrence with
        // unit-stride loads (so 4x unrolling batches 4 contiguous loads into 2 `ldp` pairs and cuts
        // branch/IV overhead 4x, e.g. `wyhash_mix`).
        let has_serial = reductions.iter().any(|r| r.kind == RedKind::Serial);
        if has_serial
            && (reductions.len() != 1
                || unit_loads.is_empty()
                || reductions.iter().any(|r| at(&is_unit_load_or_addr, to_idx(r.update_inst))))
        {
            continue;
        }
        // Drop absorbed unit-load address helpers (`shl(iv, shift)` / `mul(iv, stride)` / `zext(iv)`)
        // when ALL of their body uses were absorbed `ptr_add`s or helpers.
        for _ in 0..2 {
            for inst in body_start..body_end {
                if !at(&is_unit_load_or_addr, inst) && at(&is_unit_addr_helper, inst) {
                    // A serial update also feeds the backedge, outside the body scan.
                    let mut any_kept_use = update_index.contains_key(&to_u32(inst));
                    for u_inst in body_start..body_end {
                        if at(&is_unit_load_or_addr, u_inst) || u_inst == iv_next_idx || u_inst == ci {
                            continue;
                        }
                        for_each_use(view, u_inst, |v| {
                            if to_idx(v) == inst {
                                any_kept_use = true;
                            }
                        });
                    }
                    if !any_kept_use {
                        set_at(&mut is_unit_load_or_addr, inst, true);
                    }
                }
            }
        }

        // Collect pure body instructions to replicate 4x (exclude iv_next, cond_val, unit_loads,
        // and reduction updates) and prove by construction that every operand read inside `u_loop`
        // (including `Op::Assume` guards and `red.elem_val`s) is either loop-invariant (dominates
        // `preheader` and therefore `u_loop`) or explicitly mapped in `local_maps[u]` before use
        // (never falling through to `outer_fixups` pointing at the scalar tail block!).
        for i in h_params.clone() {
            set_at(&mut avail_in_u_loop, i, false);
        }
        set_at(&mut avail_in_u_loop, to_idx(iv_inst), true);
        for red in reductions.iter() {
            if red.kind == RedKind::Serial {
                set_at(&mut avail_in_u_loop, to_idx(red.param_inst), true);
            }
        }
        for ul in unit_loads.iter() {
            set_at(&mut avail_in_u_loop, to_idx(ul.inst), true);
        }
        // In `HeaderBody`, `cond_val` (`i < bound` / `i <= bound`) is mathematically `true` on every
        // unrolled iteration (`iv + u < u_end <= bound`), so `u_loop` maps it to `const i1 1`.
        // In `SingleBlock`, `cond_val` tests `i_next < bound`, which can be `false` on `u = 3`, so
        // it stays unavailable in `u_loop` and any body instruction reading it declines unrolling.
        if matches!(shape, ScalarLoopShape::HeaderBody { .. }) {
            set_at(&mut avail_in_u_loop, ci, true);
        }
        let mut header_cond_used = false;
        let mut body_insts: GuardedVec<'_, u32> = scratch_vec(0, wave_alloc);
        for inst in body_start..body_end {
            if inst == iv_next_idx || inst == ci || at(&is_red_upd, inst) || at(&is_unit_load_or_addr, inst) {
                continue;
            }
            let mut all_avail = true;
            for_each_use(view, inst, |v| {
                let vi = to_idx(v);
                if is_loop_blk(at(&inst_block, vi)) && !at(&avail_in_u_loop, vi) {
                    all_avail = false;
                } else if vi == ci {
                    header_cond_used = true;
                }
            });
            if !all_avail {
                body_ok = false;
                break;
            }
            set_at(&mut avail_in_u_loop, inst, true);
            with alloc = wave_alloc { body_insts.push(to_u32(inst)) };
        }
        if body_ok {
            for red in reductions.iter() {
                if red.kind != RedKind::Serial {
                    let ei = to_idx(red.elem_val);
                    if is_loop_blk(at(&inst_block, ei)) && !at(&avail_in_u_loop, ei) {
                        body_ok = false;
                        break;
                    }
                    if ei == ci {
                        header_cond_used = true;
                    }
                }
            }
        }
        if !body_ok {
            continue;
        }

        return Some(UnrollPlan {
            preheader,
            shape,
            iv_pos,
            iv_inst,
            iv_ty,
            iv_init,
            bound,
            cond_val,
            header_cond_used,
            cmp_cond,
            pre_args,
            reductions,
            unit_loads,
            body_insts,
            single_exit_args,
            promoted_exits,
        });
    }

    None
}

#[derive(Clone, Copy)]
struct UnrollPtrStream {
    base: u32,
    shift: u32,
    init_ptr: EmitVal,
}

/// Unrolls an eligible scalar integer reduction loop 4x with 4 independent accumulators.
pub fn unroll_scalar_loops<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<UnrollOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let Some(plan) = find_unrollable_loop(&view, alloc, wave_alloc) else {
        return Ok(UnrollOutput { func: view.to_func_in(alloc), stats: UnrollStats::default() });
    };

    let blocks = view.blocks();
    let len = view.len();
    let insert_at = to_idx(plan.preheader) + 1;
    let u_pre_blk = to_u32(insert_at);
    let u_loop_blk = to_u32(insert_at + 1);
    let u_red_blk = to_u32(insert_at + 2);

    let mut blk_map = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for b in 0..blocks {
        with alloc = wave_alloc { with alloc = wave_alloc { blk_map.push(if b < insert_at { to_u32(b) } else { to_u32(b + 3) }) } };
    }
    let orig_header_new = match plan.shape {
        ScalarLoopShape::HeaderBody { header, .. } | ScalarLoopShape::SingleBlock { header, .. } => {
            at(&blk_map, to_idx(header))
        }
    };
    let orig_exit_new = match plan.shape {
        ScalarLoopShape::HeaderBody { exit, .. } | ScalarLoopShape::SingleBlock { exit, .. } => {
            at(&blk_map, to_idx(exit))
        }
    };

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

    let mut val_map = scratch_filled(len, NONE, wave_alloc);
    let mut outer_fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let mut header_fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let mut header_upd = scratch_filled(plan.reductions.len(), NONE, wave_alloc);
    let mut exit_upd = scratch_filled(plan.reductions.len(), NONE, wave_alloc);
    let unroll_u64 = u64::try_from(UNROLL_FACTOR).unwrap_or(4);

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        if let ScalarLoopShape::SingleBlock { header, .. } = plan.shape {
            for &ridx in plan.promoted_exits.iter() {
                if let Some(&red) = plan.reductions.get(ridx) {
                    set_at(
                        &mut val_map,
                        to_idx(red.update_inst),
                        if b_u32 == header { at(&header_upd, ridx) } else { at(&exit_upd, ridx) },
                    );
                }
            }
        }
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));
        let term = range.end - 1;

        if b_u32 == plan.preheader {
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut outer_fixups);
                set_at(&mut val_map, inst, mapped);
            }
            let iv_init_emit = EmitVal::resolve(&val_map, plan.iv_init);
            let bound_emit = EmitVal::resolve(&val_map, plan.bound);
            let has_rem = push_icmp_emit(&mut func, IntCond::Ult, iv_init_emit, bound_emit, &mut outer_fixups);
            let rem_val = push_bin_emit(&mut func, Op::Sub, Flags::NONE, plan.iv_ty, bound_emit, iv_init_emit, &mut outer_fixups);
            let k4 = push_iconst(&mut func, plan.iv_ty, unroll_u64);
            let enough = push_icmp_emit(&mut func, IntCond::Uge, EmitVal::New(rem_val), EmitVal::New(k4), &mut outer_fixups);
            let mut go_unroll = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, has_rem, enough);
            let needs_iv_u = plan.reductions.iter().any(|r| {
                if r.kind == RedKind::Serial {
                    r.update_inst == plan.iv_inst
                } else {
                    r.elem_val == plan.iv_inst
                }
            }) || plan.body_insts.iter().any(|&bi| {
                    let mut used = false;
                    for_each_use(&view, to_idx(bi), |v| used |= v == plan.iv_inst);
                    used
                });
            let use_ptr_iv = !plan.unit_loads.is_empty() && !needs_iv_u;
            // Pointer order can wrap across address zero. Terminate by equality
            // and prove the first stream cannot reach its sentinel a lap early.
            if use_ptr_iv && plan.iv_ty == Ty::I64 {
                if let Some(first) = plan.unit_loads.first().filter(|load| load.shift != 0) {
                    let shift = first.shift;
                    let max_count = push_iconst(&mut func, Ty::I64, u64::MAX >> shift);
                    let fits = push_icmp_emit(&mut func, IntCond::Ule, EmitVal::New(rem_val), EmitVal::New(max_count), &mut outer_fixups);
                    go_unroll = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, go_unroll, fits);
                }
            }

            let mut fb_args = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.pre_args.len()) },
                move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
            );
            for &a in plan.pre_args.iter() {
                with alloc = wave_alloc { fb_args.push(EmitVal::resolve(&val_map, a)) };
            }
            push_br_emit(&mut func, EmitVal::New(go_unroll), u_pre_blk, &[], orig_header_new, &fb_args, &mut outer_fixups);

            // --- `u_pre`: compute `u_end = iv_init + (rem & !3)`, running pointers, and init accumulators ---
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let iv_starts_zero = ZeroIndex.const_u64(&view, to_idx(plan.iv_init)) == Some(0);
            let k_mask = push_iconst(&mut func, plan.iv_ty, !(unroll_u64 - 1));
            let u_cnt = push_bin(&mut func, Op::And, Flags::NONE, plan.iv_ty, rem_val, k_mask);
            let u_end = if iv_starts_zero {
                u_cnt
            } else {
                push_bin_emit(&mut func, Op::Add, Flags::NONE, plan.iv_ty, iv_init_emit, EmitVal::New(u_cnt), &mut outer_fixups)
            };
            let header_cond_true = if plan.header_cond_used {
                push_iconst(&mut func, Ty::I1, 1)
            } else {
                NONE
            };

            let mut ptr_streams = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.unit_loads.len()) },
                move |v: blaze_own::cap::Vec<UnrollPtrStream>| with alloc = wave_alloc { v.free() },
            );
            let mut load_stream_idx = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.unit_loads.len()) },
                move |v: blaze_own::cap::Vec<usize>| with alloc = wave_alloc { v.free() },
            );
            let mut p0_end = NONE;
            if use_ptr_iv {
                let iv_init64 = if iv_starts_zero {
                    EmitVal::New(NONE)
                } else if plan.iv_ty == Ty::I32 {
                    let zdata = emit_data_val(func.ops.len(), iv_init_emit, &mut outer_fixups);
                    EmitVal::New(push_raw_inst(&mut func, Op::Zext, Flags::NONE, Ty::I64, zdata))
                } else {
                    iv_init_emit
                };
                for ul in plan.unit_loads.iter() {
                    if let Some(si) = ptr_streams.iter().position(|s| s.base == ul.base && s.shift == ul.shift) {
                        with alloc = wave_alloc { load_stream_idx.push(si) };
                    } else {
                        let base_emit = EmitVal::resolve(&val_map, ul.base);
                        let init_ptr = if iv_starts_zero {
                            base_emit
                        } else {
                            let init_off = if ul.shift == 0 {
                                iv_init64
                            } else {
                                let ks = push_iconst(&mut func, Ty::I64, u64::from(ul.shift));
                                EmitVal::New(push_bin_emit(&mut func, Op::Shl, Flags::NONE, Ty::I64, iv_init64, EmitVal::New(ks), &mut outer_fixups))
                            };
                            EmitVal::New(push_bin_emit(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, base_emit, init_off, &mut outer_fixups))
                        };
                        let si = ptr_streams.len();
                        with alloc = wave_alloc { ptr_streams.push(UnrollPtrStream { base: ul.base, shift: ul.shift, init_ptr }) };
                        with alloc = wave_alloc { load_stream_idx.push(si) };
                    }
                }
                if let Some(s0) = ptr_streams.first() {
                    let u_cnt64 = if plan.iv_ty == Ty::I32 {
                        push_raw_inst(&mut func, Op::Zext, Flags::NONE, Ty::I64, u_cnt)
                    } else {
                        u_cnt
                    };
                    let total_bytes = if s0.shift == 0 {
                        u_cnt64
                    } else {
                        let ks = push_iconst(&mut func, Ty::I64, u64::from(s0.shift));
                        push_bin(&mut func, Op::Shl, Flags::NONE, Ty::I64, u_cnt64, ks)
                    };
                    p0_end = push_bin_emit(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, s0.init_ptr, EmitVal::New(total_bytes), &mut outer_fixups);
                }
            }

            let n_iv_params = if use_ptr_iv { ptr_streams.len() } else { 1 };
            let overflow = || SimplifyError::Refused { inst: term, what: "unrolled argument count overflow" };
            let lanes = plan.reductions.len().checked_mul(UNROLL_FACTOR).ok_or_else(overflow)?;
            let loop_args = n_iv_params.checked_add(lanes).ok_or_else(overflow)?;
            let mut init_args: GuardedVec<'_, EmitVal> = scratch_vec(loop_args, wave_alloc);
            if use_ptr_iv {
                for s in ptr_streams.iter() {
                    with alloc = wave_alloc { init_args.push(s.init_ptr) };
                }
            } else {
                with alloc = wave_alloc { init_args.push(iv_init_emit) };
            }
            for red in plan.reductions.iter() {
                with alloc = wave_alloc { init_args.push(EmitVal::resolve(&val_map, red.init_val)) };
                if !red.is_single_acc() {
                    let id_val = if red.op == Op::And { u64::MAX } else { 0 };
                    let id_c = push_iconst(&mut func, red.ty, id_val);
                    for _ in 1..UNROLL_FACTOR {
                        with alloc = wave_alloc { init_args.push(EmitVal::New(id_c)) };
                    }
                }
            }
            push_jump_emit(&mut func, u_loop_blk, &init_args, &mut outer_fixups);

            // --- `u_loop`: 4x unrolled scalar loop with pointer-IV + breadth-first ILP! ---
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let mut ptr_params = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(ptr_streams.len()) },
                move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
            );
            let iv0 = if use_ptr_iv {
                for _ in 0..ptr_streams.len() {
                    with alloc = wave_alloc { ptr_params.push(push_raw_inst(&mut func, Op::Param, Flags::NONE, Ty::PTR, 0)) };
                }
                NONE
            } else {
                push_raw_inst(&mut func, Op::Param, Flags::NONE, plan.iv_ty, 0)
            };
            let mut acc_params = scratch_vec(plan.reductions.len(), wave_alloc);
            for red in plan.reductions.iter() {
                with alloc = wave_alloc { acc_params.push(red.emit_params(&mut func)) };
            }

            let mut u_next_accs = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.reductions.len()) },
                move |v: blaze_own::cap::Vec<[u32; UNROLL_FACTOR]>| with alloc = wave_alloc { v.free() },
            );
            for _ in 0..plan.reductions.len() {
                with alloc = wave_alloc { u_next_accs.push([NONE; UNROLL_FACTOR]) };
            }

            let mut local_maps: [GuardedVec<'_, u32>; UNROLL_FACTOR] = [
                scratch_filled(len, NONE, wave_alloc),
                scratch_filled(len, NONE, wave_alloc),
                scratch_filled(len, NONE, wave_alloc),
                scratch_filled(len, NONE, wave_alloc),
            ];
            for lm in &mut local_maps {
                for (dst, &src) in lm.iter_mut().zip(val_map.iter()) {
                    *dst = src;
                }
                if plan.header_cond_used {
                    set_at(lm, to_idx(plan.cond_val), header_cond_true);
                }
            }

            // Emit all 4 contiguous loads per `UnitLoad` stream (`+0, +stride, +2*stride, +3*stride`)
            // so AArch64 `isel.rs` fuses them into post-index `ldp x, x, [p], #16` pairs!
            let mut ptr_nexts = scratch_filled(ptr_streams.len(), NONE, wave_alloc);
            if use_ptr_iv {
                for (lidx, ul) in plan.unit_loads.iter().enumerate() {
                    let si = at(&load_stream_idx, lidx);
                    let base_p = at(&ptr_params, si);
                    let stride = 1i32 << ul.shift;
                    for (u, lm) in local_maps.iter_mut().enumerate() {
                        let idx = to_u32(func.extra.len());
                        func.extra.push(base_p);
                        let u_i32 = i32::try_from(u).unwrap_or(0);
                        func.extra.push(u32::from_ne_bytes(ul.off.wrapping_add(u_i32 * stride).to_ne_bytes()));
                        let l_idx = to_u32(func.ops.len());
                        func.ops.push(Op::Load.to_byte());
                        func.flags.push(0);
                        func.tys.push(ul.ty.0);
                        func.data.push(idx);
                        func.attrs.push(ul.mem_attr);
                        func.locs.push(0);
                        set_at(lm, to_idx(ul.inst), l_idx);
                    }
                    let is_last_for_stream =
                        !load_stream_idx.get(lidx + 1..).is_some_and(|rest| rest.iter().any(|&s| s == si));
                    if is_last_for_stream {
                        let step_bytes = unroll_u64 << ul.shift;
                        let k_sb = push_iconst(&mut func, Ty::I64, step_bytes);
                        let p_next = push_bin(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, base_p, k_sb);
                        set_at(&mut ptr_nexts, si, p_next);
                    }
                }
            } else if !plan.unit_loads.is_empty() {
                let iv0_64 = if plan.iv_ty == Ty::I32 {
                    push_raw_inst(&mut func, Op::Zext, Flags::NONE, Ty::I64, iv0)
                } else {
                    iv0
                };
                let mut boff_by_shift: [(u32, u32); 4] = [(u32::MAX, NONE); 4];
                for ul in plan.unit_loads.iter() {
                    let boff = if ul.shift == 0 {
                        iv0_64
                    } else if let Some(&(_, existing)) = boff_by_shift.iter().find(|&&(s, _)| s == ul.shift) {
                        existing
                    } else {
                        let ks = push_iconst(&mut func, Ty::I64, u64::from(ul.shift));
                        let b_val = push_bin(&mut func, Op::Shl, Flags::NONE, Ty::I64, iv0_64, ks);
                        if let Some(slot) = boff_by_shift.iter_mut().find(|&&mut (s, _)| s == u32::MAX) {
                            *slot = (ul.shift, b_val);
                        }
                        b_val
                    };
                    let base_p = push_bin_emit(
                        &mut func,
                        Op::PtrAdd,
                        Flags::NONE,
                        Ty::PTR,
                        EmitVal::resolve(&val_map, ul.base),
                        EmitVal::New(boff),
                        &mut outer_fixups,
                    );
                    let stride = 1i32 << ul.shift;
                    for (u, lm) in local_maps.iter_mut().enumerate() {
                        let idx = to_u32(func.extra.len());
                        func.extra.push(base_p);
                        let u_i32 = i32::try_from(u).unwrap_or(0);
                        func.extra.push(u32::from_ne_bytes(ul.off.wrapping_add(u_i32 * stride).to_ne_bytes()));
                        let l_idx = to_u32(func.ops.len());
                        func.ops.push(Op::Load.to_byte());
                        func.flags.push(0);
                        func.tys.push(ul.ty.0);
                        func.data.push(idx);
                        func.attrs.push(ul.mem_attr);
                        func.locs.push(0);
                        set_at(lm, to_idx(ul.inst), l_idx);
                    }
                }
            }

            // Emit replicated body expressions:
            let has_serial = plan.reductions.iter().any(|r| r.kind == RedKind::Serial);
            if has_serial {
                let mut cur_serial = blaze_own::LinearGuard::new(
                    with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.reductions.len()) },
                    move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
                );
                for ridx in 0..plan.reductions.len() {
                    with alloc = wave_alloc { cur_serial.push(acc_params.get(ridx).map_or(NONE, |&[first, ..]| first)) };
                }
                for (u, lm) in local_maps.iter_mut().enumerate() {
                    if !use_ptr_iv {
                        let iv_u = if u == 0 {
                            iv0
                        } else if needs_iv_u {
                            let ku = push_iconst(&mut func, plan.iv_ty, u64::try_from(u).unwrap_or(0));
                            push_bin(&mut func, Op::Add, Flags::NONE, plan.iv_ty, iv0, ku)
                        } else {
                            iv0
                        };
                        set_at(lm, to_idx(plan.iv_inst), iv_u);
                    }
                    for (ridx, red) in plan.reductions.iter().enumerate() {
                        let acc_u = if red.kind == RedKind::Serial {
                            at(&cur_serial, ridx)
                        } else {
                            acc_params.get(ridx).and_then(|row| row.get(u)).copied().unwrap_or(NONE)
                        };
                        set_at(lm, to_idx(red.param_inst), acc_u);
                    }
                    for &bi in plan.body_insts.iter() {
                        let bi_idx = to_idx(bi);
                        let mapped = copy_remapped_with_fixups(&view, bi_idx, lm, Some(&blk_map), &mut func, &mut outer_fixups);
                        set_at(lm, bi_idx, mapped);
                    }
                    for (ridx, red) in plan.reductions.iter().enumerate() {
                        if red.kind == RedKind::Serial {
                            let next_s = at(lm, to_idx(red.update_inst));
                            set_at(&mut cur_serial, ridx, next_s);
                            if u + 1 == UNROLL_FACTOR {
                                if let Some([first, ..]) = u_next_accs.get_mut(ridx) {
                                    *first = next_s;
                                }
                            }
                        }
                    }
                }
            } else {
                let mut cur_fadd = blaze_own::LinearGuard::new(
                    with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.reductions.len()) },
                    move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
                );
                for ridx in 0..plan.reductions.len() {
                    with alloc = wave_alloc { cur_fadd.push(acc_params.get(ridx).map_or(NONE, |&[first, ..]| first)) };
                }
                for pair in [[0usize, 1usize], [2usize, 3usize]] {
                    for u in pair {
                        if let Some(lm) = local_maps.get_mut(u) {
                            if !use_ptr_iv {
                                let iv_u = if u == 0 {
                                    iv0
                                } else if needs_iv_u {
                                    let ku = push_iconst(&mut func, plan.iv_ty, u64::try_from(u).unwrap_or(0));
                                    push_bin(&mut func, Op::Add, Flags::NONE, plan.iv_ty, iv0, ku)
                                } else {
                                    iv0
                                };
                                set_at(lm, to_idx(plan.iv_inst), iv_u);
                            }
                            for (ridx, red) in plan.reductions.iter().enumerate() {
                                let acc_u = acc_params.get(ridx).and_then(|row| row.get(u)).copied().unwrap_or(NONE);
                                set_at(lm, to_idx(red.param_inst), acc_u);
                            }
                        }
                    }
                    for &bi in plan.body_insts.iter() {
                        let bi_idx = to_idx(bi);
                        for u in pair {
                            if let Some(lm) = local_maps.get_mut(u) {
                                let mapped = copy_remapped_with_fixups(&view, bi_idx, lm, Some(&blk_map), &mut func, &mut outer_fixups);
                                set_at(lm, bi_idx, mapped);
                            }
                        }
                    }
                    for (ridx, red) in plan.reductions.iter().enumerate() {
                        match red.kind {
                            RedKind::StrictFadd => {
                                let mut cur = at(&cur_fadd, ridx);
                                for u in pair {
                                    if let Some(lm) = local_maps.get(u) {
                                        let elem_v = EmitVal::resolve(lm, red.elem_val);
                                        cur = push_bin_emit(
                                            &mut func,
                                            red.op,
                                            red.flags,
                                            red.ty,
                                            EmitVal::New(cur),
                                            elem_v,
                                            &mut outer_fixups,
                                        );
                                    }
                                }
                                set_at(&mut cur_fadd, ridx, cur);
                                if let Some([first, ..]) = u_next_accs.get_mut(ridx) {
                                    *first = cur;
                                }
                            }
                            RedKind::AssocInt => {
                                for u in pair {
                                    if let Some(lm) = local_maps.get(u) {
                                        let elem_v = EmitVal::resolve(lm, red.elem_val);
                                        let acc_u = acc_params.get(ridx).and_then(|row| row.get(u)).copied().unwrap_or(NONE);
                                        let next_v = push_bin_emit(
                                            &mut func,
                                            red.op,
                                            Flags::NONE,
                                            red.ty,
                                            EmitVal::New(acc_u),
                                            elem_v,
                                            &mut outer_fixups,
                                        );
                                        if let Some(row) = u_next_accs.get_mut(ridx) {
                                            set_at(row, u, next_v);
                                        }
                                    }
                                }
                            }
                            RedKind::Serial => {}
                        }
                    }
                }
            }

            let mut back_args: GuardedVec<'_, EmitVal> = scratch_vec(loop_args, wave_alloc);
            let mut red_args = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(lanes) },
                move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
            );
            let iv_next = if use_ptr_iv {
                for &pn in ptr_nexts.iter() {
                    with alloc = wave_alloc { back_args.push(EmitVal::New(pn)) };
                }
                NONE
            } else {
                let k_step4 = push_iconst(&mut func, plan.iv_ty, unroll_u64);
                let next = push_bin(&mut func, Op::Add, Flags::NONE, plan.iv_ty, iv0, k_step4);
                with alloc = wave_alloc { back_args.push(EmitVal::New(next)) };
                next
            };
            for (ridx, red) in plan.reductions.iter().enumerate() {
                if let Some(row) = u_next_accs.get(ridx) {
                    if red.is_single_acc() {
                        let &[first, ..] = row;
                        with alloc = wave_alloc { back_args.push(EmitVal::New(first)) };
                        with alloc = wave_alloc { red_args.push(EmitVal::New(first)) };
                    } else {
                        for &v in row {
                            with alloc = wave_alloc { back_args.push(EmitVal::New(v)) };
                            with alloc = wave_alloc { red_args.push(EmitVal::New(v)) };
                        }
                    }
                }
            }
            let keep = if use_ptr_iv {
                push_icmp_emit(&mut func, IntCond::Ne, EmitVal::New(at(&ptr_nexts, 0)), EmitVal::New(p0_end), &mut outer_fixups)
            } else {
                push_icmp_emit(&mut func, IntCond::Ult, EmitVal::New(iv_next), EmitVal::New(u_end), &mut outer_fixups)
            };
            push_br_emit(&mut func, EmitVal::New(keep), u_loop_blk, &back_args, u_red_blk, &red_args, &mut outer_fixups);

            // --- `u_red`: tree-reduce associative accumulators (uses `u_end` from `u_pre`!) ---
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let mut reduced_vals = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.reductions.len()) },
                move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
            );
            // Reuse the loop's lane table. Every Param must precede the first combine.
            for (red, row) in plan.reductions.iter().zip(acc_params.iter_mut()) {
                *row = red.emit_params(&mut func);
            }
            for (red, &[d0, d1, d2, d3]) in plan.reductions.iter().zip(acc_params.iter()) {
                if red.is_single_acc() {
                    with alloc = wave_alloc { reduced_vals.push(d0) };
                } else {
                    let c01 = push_bin(&mut func, red.op, Flags::NONE, red.ty, d0, d1);
                    let c23 = push_bin(&mut func, red.op, Flags::NONE, red.ty, d2, d3);
                    with alloc = wave_alloc { reduced_vals.push(push_bin(&mut func, red.op, Flags::NONE, red.ty, c01, c23)) };
                }
            }

            let mut tail_args = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(plan.pre_args.len()) },
                move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
            );
            for (pos, &pre_arg) in plan.pre_args.iter().enumerate() {
                if pos == plan.iv_pos {
                    with alloc = wave_alloc { tail_args.push(EmitVal::New(u_end)) };
                } else if let Some(ridx) = plan.reductions.iter().position(|r| r.param_pos == pos) {
                    with alloc = wave_alloc { tail_args.push(EmitVal::New(at(&reduced_vals, ridx))) };
                } else {
                    with alloc = wave_alloc { tail_args.push(EmitVal::resolve(&val_map, pre_arg)) };
                }
            }
            match plan.shape {
                ScalarLoopShape::HeaderBody { .. } => push_jump_emit(&mut func, orig_header_new, &tail_args, &mut outer_fixups),
                ScalarLoopShape::SingleBlock { .. } => {
                    let has_tail = push_icmp_emit(&mut func, plan.cmp_cond, EmitVal::New(u_end), bound_emit, &mut outer_fixups);
                    let mut direct_exit_args: GuardedVec<'_, EmitVal> = scratch_vec(plan.single_exit_args.len().checked_add(plan.promoted_exits.len()).ok_or_else(overflow)?, wave_alloc);
                    for &ea in plan.single_exit_args.iter() {
                        if let Some(ridx) = plan.reductions.iter().position(|r| r.update_inst == ea) {
                            with alloc = wave_alloc { direct_exit_args.push(EmitVal::New(at(&reduced_vals, ridx))) };
                        } else {
                            with alloc = wave_alloc { direct_exit_args.push(EmitVal::resolve(&val_map, ea)) };
                        }
                    }
                    for &ridx in plan.promoted_exits.iter() {
                        with alloc = wave_alloc { direct_exit_args.push(EmitVal::New(at(&reduced_vals, ridx))) };
                    }
                    push_br_emit(
                        &mut func,
                        EmitVal::New(has_tail),
                        orig_header_new,
                        &tail_args,
                        orig_exit_new,
                        &direct_exit_args,
                        &mut outer_fixups,
                    );
                }
            }
        } else if !plan.promoted_exits.is_empty()
            && matches!(plan.shape, ScalarLoopShape::SingleBlock { header, .. } if b_u32 == header)
        {
            // Append promoted reduction updates onto the scalar tail's edge to `exit`.
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut header_fixups);
                set_at(&mut val_map, inst, mapped);
            }
            for &ridx in plan.promoted_exits.iter() {
                if let Some(&red) = plan.reductions.get(ridx) {
                    set_at(&mut header_upd, ridx, at(&val_map, to_idx(red.update_inst)));
                }
            }
            let idx = to_idx(at(view.data, term));
            let cv = EmitVal::resolve(&val_map, at(view.extra, idx));
            let t_blk = at(&blk_map, to_idx(at(view.extra, idx + 1)));
            let t_argc = to_idx(at(view.extra, idx + 2));
            let then_args = view.extra.get(idx + 3..).and_then(|args| args.get(..t_argc))
                .ok_or(SimplifyError::Refused { inst: term, what: "truncated unroll then arguments" })?;
            let mut t_args = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(then_args.len()) },
                move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
            );
            for &arg in then_args {
                with alloc = wave_alloc { t_args.push(EmitVal::resolve(&val_map, arg)) };
            }
            let e_at = idx + 3 + t_argc;
            let e_blk = at(&blk_map, to_idx(at(view.extra, e_at)));
            let e_argc = to_idx(at(view.extra, e_at + 1));
            let else_args = view.extra.get(e_at + 2..).and_then(|args| args.get(..e_argc))
                .ok_or(SimplifyError::Refused { inst: term, what: "truncated unroll else arguments" })?;
            let exit_count = else_args.len().checked_add(plan.promoted_exits.len())
                .ok_or(SimplifyError::Refused { inst: term, what: "unrolled exit argument count overflow" })?;
            let mut e_args = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(exit_count) },
                move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
            );
            for &arg in else_args {
                with alloc = wave_alloc { e_args.push(EmitVal::resolve(&val_map, arg)) };
            }
            for &ridx in plan.promoted_exits.iter() {
                if let Some(red) = plan.reductions.get(ridx) {
                    with alloc = wave_alloc { e_args.push(EmitVal::resolve(&val_map, red.update_inst)) };
                }
            }
            push_br_emit(&mut func, cv, t_blk, &t_args, e_blk, &e_args, &mut header_fixups);
        } else if !plan.promoted_exits.is_empty()
            && matches!(plan.shape, ScalarLoopShape::SingleBlock { exit, .. } if b_u32 == exit)
        {
            // Materialize the promoted `Op::Param`s at the top of `exit` and remap their uses.
            let params_end = view.params(Block(b_u32)).end;
            for inst in range.start..params_end {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut outer_fixups);
                set_at(&mut val_map, inst, mapped);
            }
            for &ridx in plan.promoted_exits.iter() {
                if let Some(&red) = plan.reductions.get(ridx) {
                    let new_p = push_raw_inst(&mut func, Op::Param, Flags::NONE, red.ty, 0);
                    set_at(&mut exit_upd, ridx, new_p);
                    set_at(&mut val_map, to_idx(red.update_inst), new_p);
                }
            }
            for inst in params_end..range.end {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut outer_fixups);
                set_at(&mut val_map, inst, mapped);
            }
        } else {
            for inst in range {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut outer_fixups);
                set_at(&mut val_map, inst, mapped);
            }
        }
    }

    if !plan.promoted_exits.is_empty() {
        for &ridx in plan.promoted_exits.iter() {
            if let Some(&red) = plan.reductions.get(ridx) {
                set_at(&mut val_map, to_idx(red.update_inst), at(&header_upd, ridx));
            }
        }
        apply_val_fixups(&mut func, &val_map, &header_fixups, "unmapped header operand in unroll_scalar_loops")?;
        for &ridx in plan.promoted_exits.iter() {
            if let Some(&red) = plan.reductions.get(ridx) {
                set_at(&mut val_map, to_idx(red.update_inst), at(&exit_upd, ridx));
            }
        }
    }
    apply_val_fixups(&mut func, &val_map, &outer_fixups, "unmapped operand in unroll_scalar_loops")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(UnrollOutput {
        func,
        stats: UnrollStats { loops_unrolled: 1 },
    })
}

/// Why [`rotate_loops`] left a loop as it was: the pass's own legality check (a shape the
/// rewrite does not take), never a fallback. Counted per reason in [`RotateDeclines`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotRotated {
    /// The header is not a `Normal` block (a landing pad, a cold block).
    HeaderKind,
    /// The header branches to itself (already a one-block bottom-tested loop).
    SelfLoop,
    /// Not exactly one block laid out before the header enters it.
    NotOnePreheader,
    /// More than four back edges (the most the rewrite copies the guard into).
    TooManyLatches,
    /// The header does not end in a `br`.
    HeaderNotBr,
    /// The preheader ends in neither a `jump` to the header nor a `br` with exactly one edge to it.
    PreheaderEdge,
    /// A back edge is not a `jump` to the header: a bottom-tested loop (rotated already, by
    /// this pass or as built).
    LatchNotJump,
    /// The preheader is inside the loop (the loop is not single-entry).
    PreheaderInLoop,
    /// The header's `br` does not have one argument-free target in the loop and one outside.
    HeaderTargets,
    /// The body's first block has a predecessor besides the header, has parameters, or is
    /// laid out before the header.
    BodyEntry,
    /// A loop block is laid out before the body's first block, or has a predecessor outside
    /// the loop.
    LoopShape,
    /// The header does more than a guard of at most four pure operations, or reads a value
    /// defined inside the loop.
    HeaderNotPureGuard,
    /// An argument on the edge into the header is laid out after that edge.
    ArgsNotReady,
    /// A value the header defines, other than its parameters, is used outside the header (the
    /// rewrite has no copy of the header to define it).
    HeaderValueEscapes,
    /// A value defined in the loop is used outside the loop (operand or edge argument).
    LoopValueEscapes,
    /// A header parameter is used outside the loop in a block laid out before the exit.
    HeaderParamBeforeExit,
    /// The header's exit edge passes a value neither a header parameter nor defined before the
    /// preheader's end.
    ExitArgNotAvailable,
    /// A header parameter is live past the loop, but the exit does not have the header as its
    /// one predecessor, the loop has another exit, or the exit is laid out inside the loop: the
    /// exit cannot take the parameter as a block parameter fed by the guard and every latch.
    ExitNotDedicated,
    /// A value is used at an instruction laid out before its definition (the rewrite copies
    /// the function in one pass in layout order).
    UseBeforeDefInLayout,
}

impl NotRotated {
    /// How many reasons there are.
    pub const COUNT: usize = 19;

    /// Every reason, in declaration order (the index [`RotateDeclines`] counts at).
    pub const ALL: [NotRotated; Self::COUNT] = [
        NotRotated::HeaderKind,
        NotRotated::SelfLoop,
        NotRotated::NotOnePreheader,
        NotRotated::TooManyLatches,
        NotRotated::HeaderNotBr,
        NotRotated::PreheaderEdge,
        NotRotated::LatchNotJump,
        NotRotated::PreheaderInLoop,
        NotRotated::HeaderTargets,
        NotRotated::BodyEntry,
        NotRotated::LoopShape,
        NotRotated::HeaderNotPureGuard,
        NotRotated::ArgsNotReady,
        NotRotated::HeaderValueEscapes,
        NotRotated::LoopValueEscapes,
        NotRotated::HeaderParamBeforeExit,
        NotRotated::ExitArgNotAvailable,
        NotRotated::ExitNotDedicated,
        NotRotated::UseBeforeDefInLayout,
    ];

    /// The reason's place in [`NotRotated::ALL`].
    pub const fn index(self) -> usize {
        match self {
            Self::HeaderKind => 0,
            Self::SelfLoop => 1,
            Self::NotOnePreheader => 2,
            Self::TooManyLatches => 3,
            Self::HeaderNotBr => 4,
            Self::PreheaderEdge => 5,
            Self::LatchNotJump => 6,
            Self::PreheaderInLoop => 7,
            Self::HeaderTargets => 8,
            Self::BodyEntry => 9,
            Self::LoopShape => 10,
            Self::HeaderNotPureGuard => 11,
            Self::ArgsNotReady => 12,
            Self::HeaderValueEscapes => 13,
            Self::LoopValueEscapes => 14,
            Self::HeaderParamBeforeExit => 15,
            Self::ExitArgNotAvailable => 16,
            Self::ExitNotDedicated => 17,
            Self::UseBeforeDefInLayout => 18,
        }
    }

    /// The reason's name, for a stats row.
    pub const fn as_str(self) -> &'static str {
        match self {
            NotRotated::HeaderKind => "header_kind",
            NotRotated::SelfLoop => "self_loop",
            NotRotated::NotOnePreheader => "not_one_preheader",
            NotRotated::TooManyLatches => "too_many_latches",
            NotRotated::HeaderNotBr => "header_not_br",
            NotRotated::PreheaderEdge => "preheader_edge",
            NotRotated::LatchNotJump => "latch_not_jump",
            NotRotated::PreheaderInLoop => "preheader_in_loop",
            NotRotated::HeaderTargets => "header_targets",
            NotRotated::BodyEntry => "body_entry",
            NotRotated::LoopShape => "loop_shape",
            NotRotated::HeaderNotPureGuard => "header_not_pure_guard",
            NotRotated::ArgsNotReady => "args_not_ready",
            NotRotated::HeaderValueEscapes => "header_value_escapes",
            NotRotated::LoopValueEscapes => "loop_value_escapes",
            NotRotated::HeaderParamBeforeExit => "header_param_before_exit",
            NotRotated::ExitArgNotAvailable => "exit_arg_not_available",
            NotRotated::ExitNotDedicated => "exit_not_dedicated",
            NotRotated::UseBeforeDefInLayout => "use_before_def_in_layout",
        }
    }
}

/// How many loops [`rotate_loops`] left unrotated, per [`NotRotated`] reason: the loops the
/// last scan of a call found and declined (the scan that found nothing left to rotate).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct RotateDeclines {
    counts: [u32; NotRotated::COUNT],
}

impl RotateDeclines {
    /// The loops declined for `reason`.
    pub const fn get(&self, reason: NotRotated) -> u32 {
        // Slice::get is not const on Stage-0. Bind all counters in declaration order.
        let [
            header_kind,
            self_loop,
            not_one_preheader,
            too_many_latches,
            header_not_br,
            preheader_edge,
            latch_not_jump,
            preheader_in_loop,
            header_targets,
            body_entry,
            loop_shape,
            header_not_pure_guard,
            args_not_ready,
            header_value_escapes,
            loop_value_escapes,
            header_param_before_exit,
            exit_arg_not_available,
            exit_not_dedicated,
            use_before_def_in_layout,
        ] = self.counts;
        match reason {
            NotRotated::HeaderKind => header_kind,
            NotRotated::SelfLoop => self_loop,
            NotRotated::NotOnePreheader => not_one_preheader,
            NotRotated::TooManyLatches => too_many_latches,
            NotRotated::HeaderNotBr => header_not_br,
            NotRotated::PreheaderEdge => preheader_edge,
            NotRotated::LatchNotJump => latch_not_jump,
            NotRotated::PreheaderInLoop => preheader_in_loop,
            NotRotated::HeaderTargets => header_targets,
            NotRotated::BodyEntry => body_entry,
            NotRotated::LoopShape => loop_shape,
            NotRotated::HeaderNotPureGuard => header_not_pure_guard,
            NotRotated::ArgsNotReady => args_not_ready,
            NotRotated::HeaderValueEscapes => header_value_escapes,
            NotRotated::LoopValueEscapes => loop_value_escapes,
            NotRotated::HeaderParamBeforeExit => header_param_before_exit,
            NotRotated::ExitArgNotAvailable => exit_arg_not_available,
            NotRotated::ExitNotDedicated => exit_not_dedicated,
            NotRotated::UseBeforeDefInLayout => use_before_def_in_layout,
        }
    }

    /// Every loop declined, whatever the reason.
    pub fn total(&self) -> u32 {
        self.counts.iter().sum()
    }

    fn count(&mut self, reason: NotRotated) {
        if let Some(slot) = self.counts.get_mut(reason.index()) {
            *slot = slot.saturating_add(1);
        }
    }
}

/// Telemetry returned by [`rotate_loops`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct RotateStats {
    pub loops_rotated: u32,
    /// The loops left as they were, per reason. Empty when the call stopped at its rotation
    /// bound before a scan found nothing to rotate (the pipeline calls the pass again).
    pub declined: RotateDeclines,
}

/// Output of [`rotate_loops`].
#[derive(Debug)]
pub struct RotateOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: RotateStats,
}

/// Rotates top-tested natural loops (both single-block bodies and multi-block / nested outer
/// loops with 1..=4 latches) whose `header` is a pure guard (`params` + pure `icmp`/`br` ->
/// `body_entry` | `exit`, with `preheader` ending in `Jump(header, init_args)` or
/// `Br(cond, header(init_args), other)` and each latch ending in `Jump(header, next_args)`)
/// into bottom-tested loops.
///
/// Eliminates the unconditional back-edge `b header` on EVERY iteration (both inner and outer
/// loops like `bsearch_batch`'s unswitched `h_q` & `h_bs`) and frees loop-header accumulators
/// from exit-block liveness interference, unlocking zero-copy register coalescing!
///
/// Correct by construction, not by repair: a loop is rotated only in the one shape the rewrite
/// takes (`plan_rotation` checks it up front; any other shape is declined with a
/// [`NotRotated`] reason counted in [`RotateStats::declined`]). Every value live across the
/// exit is either defined before the preheader's end (it dominates the guard and every latch)
/// or a header parameter, which becomes a new parameter of a dedicated exit fed from the guard
/// and from every latch (LCSSA form); the use scan sees every use, block arguments included
/// (`dce::for_each_use`).
pub fn rotate_loops<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<RotateOutput<A>, SimplifyError> {
    let mut cur = view.to_func_in(alloc);
    let mut total_rotated = 0u32;
    let mut declined = RotateDeclines::default();
    const MAX_ROTATIONS: usize = 16;
    for _ in 0..MAX_ROTATIONS {
        match rotate_one_loop(cur.view(), alloc)? {
            Scan::Rotated(next) => {
                cur = next;
                total_rotated += 1;
            }
            Scan::Done(last) => {
                declined = last;
                break;
            }
        }
    }
    Ok(RotateOutput {
        func: cur,
        stats: RotateStats { loops_rotated: total_rotated, declined },
    })
}

/// What one scan of [`rotate_one_loop`] did.
enum Scan<A: Allocator> {
    /// It rotated the first loop it could (layout order); the function after it.
    Rotated(Func<A>),
    /// It found no loop to rotate; the loops it declined, per reason.
    Done(RotateDeclines),
}

/// Why [`plan_rotation`] made no plan for a block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Refusal {
    /// The block heads no loop (no back edge into it): nothing to count.
    NotLoopHeader,
    /// The block heads a loop the rewrite does not take.
    Declined(NotRotated),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PreEdge {
    Jump,
    BrThen,
    BrElse,
}

/// A loop [`plan_rotation`] proved the rewrite takes, with where its pieces are.
struct RotatePlan<'a, A: Allocator> {
    preheader: u32,
    pre_edge: PreEdge,
    header: u32,
    body_entry: u32,
    exit: u32,
    body_on_then: bool,
    cond_v: u32,
    pre_args_at: usize,
    latches: GuardedVec<'a, (u32, usize)>,
    exit_args_at: usize,
    exit_argc: usize,
    /// Header parameters live past the loop: each becomes a new parameter of `exit`, its
    /// argument the initial value on the guard's edge and the next value on each latch's.
    promoted_params: GuardedVec<'a, usize>,
    /// Natural loop block membership (for routing promoted header-param fixups to `body_entry`
    /// inside the loop vs `exit` outside the loop on non-RPO layouts).
    in_loop: Map<u32, (), FixedState, A>,
}

fn rotate_one_loop<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<Scan<A>, SimplifyError> {
    let blocks = view.blocks();
    let mut declines = RotateDeclines::default();
    if blocks < 3 {
        return Ok(Scan::Done(declines));
    }
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let cfg = rotate_cfg(view, alloc, wave_alloc);
    // Rotate the first loop (layout order) whose header is a pure guard; count the others.
    for h in 1..blocks {
        match plan_rotation(view, h, &cfg, alloc, wave_alloc) {
            Ok(plan) => return rewrite_rotation(view, &plan, alloc).map(Scan::Rotated),
            Err(Refusal::NotLoopHeader) => {}
            Err(Refusal::Declined(reason)) => declines.count(reason),
        }
    }
    Ok(Scan::Done(declines))
}

/// What [`plan_rotation`] reads of the whole function, computed once per scan.
struct RotateCfg<'a, A: Allocator> {
    /// Each block's predecessors, each once.
    preds: AllPreds<A>,
    /// Each instruction's block.
    inst_block: GuardedVec<'a, u32>,
    /// Cross-block users indexed by defining instruction, including edge arguments.
    use_heads: GuardedVec<'a, Option<usize>>,
    uses: GuardedVec<'a, (u32, Option<usize>)>,
}

fn rotate_cfg<'a, A: Allocator + Copy>(view: View<'_>, alloc: A, wave_alloc: Alloc<'a>) -> RotateCfg<'a, A> {
    let inst_block = scratch_owners(&view, wave_alloc);
    let preds = AllPreds::build(&view, alloc);
    let mut use_heads = scratch_filled(view.len(), None::<usize>, wave_alloc);
    let mut uses = scratch_vec(0, wave_alloc);
    for inst in 0..view.len() {
        let user = at(&inst_block, inst);
        for_each_use(&view, inst, |v| {
            let vi = to_idx(v);
            if at(&inst_block, vi) != user {
                with alloc = wave_alloc { uses.push((user, at(&use_heads, vi))) };
                set_at(&mut use_heads, vi, Some(uses.len() - 1));
            }
        });
    }
    RotateCfg { preds, inst_block, use_heads, uses }
}

use NotRotated as No;

/// The plan for rotating the loop headed by block `h`, or why there is none. Every condition
/// the rewrite ([`rewrite_rotation`]) relies on is checked here; it checks nothing again.
fn plan_rotation<'a, A: Allocator + Copy>(
    view: View<'_>,
    h: usize,
    cfg: &RotateCfg<'a, A>,
    alloc: A,
    wave_alloc: Alloc<'a>,
) -> Result<RotatePlan<'a, A>, Refusal> {
    let no = |reason: NotRotated| Err(Refusal::Declined(reason));
    let preds = &cfg.preds;
    let inst_block: &[u32] = &cfg.inst_block;
    let header = to_u32(h);
    let Some(h_preds) = preds.get(h) else {
        return Err(Refusal::NotLoopHeader);
    };
    let mut preheaders = 0usize;
    let mut preheader = 0u32;
    let mut has_self_loop = false;
    let mut latch_blks = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for &p in h_preds {
        if p < header {
            preheaders += 1;
            preheader = p;
        } else if p > header {
            with alloc = wave_alloc { latch_blks.push(p) };
        } else {
            has_self_loop = true;
        }
    }
    if latch_blks.is_empty() && !has_self_loop {
        return Err(Refusal::NotLoopHeader);
    }
    if view.block_kind(Block(header)) != BlockKind::Normal {
        return no(No::HeaderKind);
    }
    if has_self_loop {
        return no(No::SelfLoop);
    }
    if preheaders != 1 {
        return no(No::NotOnePreheader);
    }
    if latch_blks.len() > 4 {
        return no(No::TooManyLatches);
    }

    let pre_term = view.terminator(Block(preheader));
    let h_term = view.terminator(Block(header));
    if view.op(h_term) != Op::Br {
        return no(No::HeaderNotBr);
    }
    let h_params = view.params(Block(header));
    let n_params = h_params.len();
    let (pre_edge, pre_args_at) = if view.op(pre_term) == Op::Jump {
        let pre_at = to_idx(at(view.data, pre_term));
        if at(view.extra, pre_at) != header || to_idx(at(view.extra, pre_at + 1)) != n_params {
            return no(No::PreheaderEdge);
        }
        (PreEdge::Jump, pre_at + 2)
    } else if view.op(pre_term) == Op::Br {
        let pidx = to_idx(at(view.data, pre_term));
        let t_blk = at(view.extra, pidx + 1);
        let t_argc = to_idx(at(view.extra, pidx + 2));
        let e_at = pidx + 3 + t_argc;
        let e_blk = at(view.extra, e_at);
        let e_argc = to_idx(at(view.extra, e_at + 1));
        if t_blk == header && e_blk != header && t_argc == n_params {
            (PreEdge::BrThen, pidx + 3)
        } else if e_blk == header && t_blk != header && e_argc == n_params {
            (PreEdge::BrElse, e_at + 2)
        } else {
            return no(No::PreheaderEdge);
        }
    } else {
        return no(No::PreheaderEdge);
    };

    let mut latches: GuardedVec<'_, (u32, usize)> = scratch_vec(latch_blks.len(), wave_alloc);
    for &lb in latch_blks.iter() {
        let l_term = view.terminator(Block(lb));
        if view.op(l_term) != Op::Jump {
            return no(No::LatchNotJump);
        }
        let lat = to_idx(at(view.data, l_term));
        if at(view.extra, lat) != header || to_idx(at(view.extra, lat + 1)) != n_params {
            return no(No::LatchNotJump);
        }
        with alloc = wave_alloc { latches.push((lb, lat + 2)) };
    }

    // The natural loop: backward reachability from the latches, stopping at `header`.
    // Keep the discovered blocks for subsequent checks. Rejected small loops
    // should not allocate or scan a whole-function membership array each.
    let mut in_loop = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    in_loop.insert(header, ());
    let mut members = scratch_vec(0, wave_alloc);
    for &(lb, _) in latches.iter() {
        if in_loop.insert(lb, ()).is_none() {
            with alloc = wave_alloc { members.push(lb) };
        }
    }
    let mut cursor = 0;
    while cursor < members.len() {
        let cur = at(&members, cursor);
        cursor += 1;
        if let Some(cp) = preds.get(to_idx(cur)) {
            for &p in cp {
                if in_loop.insert(p, ()).is_none() {
                    with alloc = wave_alloc { members.push(p) };
                }
            }
        }
    }
    if in_loop.contains_key(&preheader) {
        return no(No::PreheaderInLoop);
    }

    let hat = to_idx(at(view.data, h_term));
    let cond_v = at(view.extra, hat);
    let t_blk = at(view.extra, hat + 1);
    let t_argc = to_idx(at(view.extra, hat + 2));
    let e_at = hat + 3 + t_argc;
    let e_blk = at(view.extra, e_at);
    let e_argc = to_idx(at(view.extra, e_at + 1));
    if t_blk == header || e_blk == header || t_blk == e_blk {
        return no(No::HeaderTargets);
    }

    let (body_entry, exit, body_on_then, exit_args_at, exit_argc) =
        if in_loop.contains_key(&t_blk) && !in_loop.contains_key(&e_blk) && t_argc == 0 {
            (t_blk, e_blk, true, e_at + 2, e_argc)
        } else if in_loop.contains_key(&e_blk) && !in_loop.contains_key(&t_blk) && e_argc == 0 {
            (e_blk, t_blk, false, hat + 3, t_argc)
        } else {
            return no(No::HeaderTargets);
        };

    if body_entry < header
        || preds.get(to_idx(body_entry)) != Some(&[header])
        || !view.params(Block(body_entry)).is_empty()
    {
        return no(No::BodyEntry);
    }

    // A reducible single-entry natural loop in layout order: every loop block but `header` is
    // laid out at or after `body_entry` and has all its predecessors in the loop.
    let mut max_loop_blk = header;
    for &bu in members.iter() {
        if bu < body_entry {
            return no(No::LoopShape);
        }
        max_loop_blk = max_loop_blk.max(bu);
        // The complete predecessor closure above already includes every
        // predecessor of each non-header member.
    }

    // The header is just the guard (at most four pure operations), reading only its
    // parameters and values defined in blocks laid out at or before `preheader` (those
    // dominate `header`, so `preheader` and every latch, where the guard is copied).
    let h_range = view.block(Block(header));
    let h_body_start = h_params.end;
    let h_body_end = h_range.end - 1;
    if h_body_end - h_body_start == 0 || h_body_end - h_body_start > 4 {
        return no(No::HeaderNotPureGuard);
    }
    for hi in h_body_start..h_body_end {
        if !matches!(
            view.op(hi),
            Op::Icmp
                | Op::Fcmp
                | Op::Iconst
                | Op::IconstWide
                | Op::Add
                | Op::Sub
                | Op::And
                | Op::Or
                | Op::Xor
                | Op::Zext
                | Op::Trunc
        ) {
            return no(No::HeaderNotPureGuard);
        }
        let mut reads_loop = false;
        for_each_use(&view, hi, |v| {
            let vb = at(inst_block, to_idx(v));
            if vb != header && vb > preheader {
                reads_loop = true;
            }
        });
        if reads_loop {
            return no(No::HeaderNotPureGuard);
        }
    }
    let cond_blk = at(inst_block, to_idx(cond_v));
    if cond_blk != header && cond_blk > preheader {
        return no(No::HeaderNotPureGuard);
    }

    // `pre_args` and each latch's `back_args` are laid out before their edges.
    for k in 0..n_params {
        let pa = at(view.extra, pre_args_at + k);
        // The cloned guard and the body edge both consume this incoming value.
        if at(inst_block, to_idx(pa)) > preheader || view.op(to_idx(pa)) == Op::Uninit {
            return no(No::ArgsNotReady);
        }
    }
    for &(lb, bat) in latches.iter() {
        for k in 0..n_params {
            let ba = at(view.extra, bat + k);
            if at(inst_block, to_idx(ba)) > lb || view.op(to_idx(ba)) == Op::Uninit {
                return no(No::ArgsNotReady);
            }
        }
    }

    // Every use outside `header`, operands AND block arguments ([`for_each_use`]; matching only
    // `Item::Value` missed the arguments, and a header parameter passed on the exit block's
    // `jump` was rewired to the body's copy, which the guard's path to the exit never defines:
    // "v98 (`jump`): a use its value does not dominate", 2026-11-28):
    // - a header value other than a parameter has no copy after the rewrite: declined;
    // - a loop value used outside the loop: declined;
    // - a header parameter used outside the loop: it is live across the exit, so it becomes a
    //   new parameter of `exit` (`promoted_params`), fed from the guard and every latch; a use
    //   laid out before `exit` cannot see that parameter: declined.
    let mut promoted_params: GuardedVec<'_, usize> = scratch_vec(0, wave_alloc);
    for def_block in core::iter::once(header).chain(members.iter().copied()) {
        for vi in view.block(Block(def_block)) {
            let mut promote = false;
            let mut link = at(&cfg.use_heads, vi);
            while let Some(i) = link {
                let (user, next) = at(&cfg.uses, i);
                link = next;
                if def_block == header && !h_params.contains(&vi) {
                    return no(No::HeaderValueEscapes);
                }
                if !in_loop.contains_key(&user) {
                    if def_block != header {
                        return no(No::LoopValueEscapes);
                    }
                    if user < exit {
                        return no(No::HeaderParamBeforeExit);
                    }
                    promote = true;
                }
            }
            if promote {
                with alloc = wave_alloc { promoted_params.push(vi - h_params.start) };
            }
        }
    }
    // The header's own exit arguments: a header parameter (the guard passes its initial value,
    // a latch its next one) or a value laid out at or before `preheader` (it dominates the
    // guard and every latch).
    for k in 0..exit_argc {
        let ea = to_idx(at(view.extra, exit_args_at + k));
        let eb = at(inst_block, ea);
        let available = if eb == header { ea >= h_params.start && ea < h_params.end } else { eb <= preheader };
        if !available {
            return no(No::ExitArgNotAvailable);
        }
    }

    // A promoted parameter's uses are dominated by `exit` only when `header -> exit` is the one
    // edge out of the loop and `exit` has no other predecessor; it is mapped for every block
    // copied after `exit`, so `exit` must be laid out after every loop block.
    if !promoted_params.is_empty() {
        if preds.get(to_idx(exit)) != Some(&[header]) || exit <= max_loop_blk {
            return no(No::ExitNotDedicated);
        }
        let mut has_other_exit = false;
        for &bu in members.iter() {
            let bterm = view.terminator(Block(bu));
            each(&view, bterm, |item| {
                if let Item::Edge(edge) = item {
                    has_other_exit |= !in_loop.contains_key(&edge.block);
                }
            });
        }
        if has_other_exit {
            return no(No::ExitNotDedicated);
        }
    }

    Ok(RotatePlan {
        preheader,
        pre_edge,
        header,
        body_entry,
        exit,
        body_on_then,
        cond_v,
        pre_args_at,
        latches,
        exit_args_at,
        exit_argc,
        promoted_params,
        in_loop,
    })
}

/// Rotates the loop `plan` names: the guard copied onto the preheader's edge (the header's
/// block dropped, or kept as the guard block when the preheader ends in a `br`) and onto every
/// latch, the header's parameters made the parameters of the body's first block, and each
/// promoted parameter a new parameter of `exit`. Takes only a plan [`plan_rotation`] made.
fn rewrite_rotation<A: Allocator + Copy>(
    view: View<'_>,
    plan: &RotatePlan<'_, A>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();

    // For `PreEdge::Jump`, omit the dead `header` block (shifting indices `> header` down by 1).
    // For `PreEdge::BrThen`/`PreEdge::BrElse`, reuse `header`'s block index as `rot_guard` so
    // `preheader`'s `Br` edge targets `rot_guard` with 0 args and all other block indices stay fixed!
    let mut blk_map: GuardedVec<'_, u32> = scratch_vec(blocks, wave_alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        if plan.pre_edge == PreEdge::Jump {
            with alloc = wave_alloc { blk_map.push(if b_u32 < plan.header { b_u32 } else { to_u32(b.saturating_sub(1)) }) };
        } else {
            with alloc = wave_alloc { blk_map.push(b_u32) };
        }
    }
    let body_new = at(&blk_map, to_idx(plan.body_entry));
    let exit_new = at(&blk_map, to_idx(plan.exit));
    let h_params = view.params(Block(plan.header));
    let n_params = h_params.len();
    let h_body_start = h_params.end;
    let h_body_end = view.block(Block(plan.header)).end - 1;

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

    let exit_args = view.extra.get(plan.exit_args_at..).and_then(|args| args.get(..plan.exit_argc))
        .ok_or(SimplifyError::Refused { inst: h_body_end, what: "truncated rotation exit arguments" })?;
    let exit_count = exit_args.len().checked_add(plan.promoted_params.len())
        .ok_or(SimplifyError::Refused { inst: h_body_end, what: "rotation exit argument count overflow" })?;
    let emit_cloned_header_br = |func: &mut Func<A>,
                                 val_map: &[u32],
                                 edge_args_at: usize,
                                 target_fixups: &mut crate::GuardedVec<'_, ValFixup>| {
        let mut edge_args = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(n_params) },
            move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
        );
        for k in 0..n_params {
            with alloc = wave_alloc { edge_args.push(EmitVal::resolve(val_map, at(view.extra, edge_args_at + k))) };
        }
        let mut local_map = scratch_filled(len, NONE, wave_alloc);
        for (dst, &src) in local_map.iter_mut().zip(val_map.iter()) {
            *dst = src;
        }
        let mut aliases = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
        );
        let mut local_fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
        for (k, &arg) in edge_args.iter().enumerate() {
            match arg {
                EmitVal::New(v) => set_at(&mut local_map, h_params.start + k, v),
                EmitVal::Pending(old_arg) => {
                    set_at(&mut local_map, h_params.start + k, NONE);
                    with alloc = wave_alloc { aliases.push((to_u32(h_params.start + k), old_arg)) };
                }
            }
        }
        for hi in h_body_start..h_body_end {
            let mapped = copy_remapped_with_fixups(&view, hi, &local_map, Some(&blk_map), func, &mut local_fixups);
            set_at(&mut local_map, hi, mapped);
        }
        let resolve_local = |old_v: u32| -> EmitVal {
            let mapped = at(&local_map, to_idx(old_v));
            if mapped != NONE {
                return EmitVal::New(mapped);
            }
            for &(from, to) in aliases.iter().rev() {
                if from == old_v {
                    return EmitVal::Pending(to);
                }
            }
            EmitVal::Pending(old_v)
        };
        let br_cond = resolve_local(plan.cond_v);
        let mut br_exit_args: GuardedVec<'_, EmitVal> = scratch_vec(exit_count, wave_alloc);
        for &arg in exit_args {
            with alloc = wave_alloc { br_exit_args.push(resolve_local(arg)) };
        }
        for &ppos in plan.promoted_params.iter() {
            with alloc = wave_alloc { br_exit_args.push(edge_args.get(ppos).copied().unwrap_or(EmitVal::Pending(to_u32(h_params.start + ppos)))) };
        }
        if plan.body_on_then {
            push_br_emit(func, br_cond, body_new, &edge_args, exit_new, &br_exit_args, target_fixups);
        } else {
            push_br_emit(func, br_cond, exit_new, &br_exit_args, body_new, &edge_args, target_fixups);
        }
        forward_fixups_with_aliases(&mut local_fixups, &aliases, target_fixups);
    };

    let mut val_map = scratch_filled(len, NONE, wave_alloc);
    let mut body_hp = scratch_filled(n_params, NONE, wave_alloc);
    let mut exit_hp = scratch_filled(n_params, NONE, wave_alloc);
    let mut loop_fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let mut outer_fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    for b in 0..blocks {
        let bu = to_u32(b);
        let is_in_loop = plan.in_loop.contains_key(&bu) && bu != plan.header;
        // The plan proves all body uses follow body_entry, all external
        // uses follow exit, and exit follows every loop block. Installing
        // the mapping once at each definition suffices.
        let target_fixups = if is_in_loop { &mut loop_fixups } else { &mut outer_fixups };

        if bu == plan.header {
            if plan.pre_edge == PreEdge::Jump {
                continue;
            }
            // Emit split `rot_guard` block in place of `header` (0 params; dominated by `preheader`).
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(at(view.block_kinds, b));
            emit_cloned_header_br(&mut func, &val_map, plan.pre_args_at, target_fixups);
            continue;
        }
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(bu));
        let term = range.end - 1;
        let latch_args_at = plan.latches.iter().find(|&&(lb, _)| lb == bu).map(|&(_, at_idx)| at_idx);

        if bu == plan.preheader {
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, target_fixups);
                set_at(&mut val_map, inst, mapped);
            }
            match plan.pre_edge {
                PreEdge::Jump => emit_cloned_header_br(&mut func, &val_map, plan.pre_args_at, target_fixups),
                PreEdge::BrThen => {
                    let pidx = to_idx(at(view.data, term));
                    let p_cond = EmitVal::resolve(&val_map, at(view.extra, pidx));
                    let t_blk = at(&blk_map, to_idx(at(view.extra, pidx + 1)));
                    let t_argc = to_idx(at(view.extra, pidx + 2));
                    let e_at = pidx + 3 + t_argc;
                    let e_blk = at(&blk_map, to_idx(at(view.extra, e_at)));
                    let e_argc = to_idx(at(view.extra, e_at + 1));
                    let args = view.extra.get(e_at + 2..).and_then(|tail| tail.get(..e_argc))
                        .ok_or(SimplifyError::Refused { inst: term, what: "truncated rotation else arguments" })?;
                    let mut e_args = blaze_own::LinearGuard::new(
                        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(args.len()) },
                        move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
                    );
                    for &arg in args {
                        with alloc = wave_alloc { e_args.push(EmitVal::resolve(&val_map, arg)) };
                    }
                    push_br_emit(&mut func, p_cond, t_blk, &[], e_blk, &e_args, target_fixups);
                }
                PreEdge::BrElse => {
                    let pidx = to_idx(at(view.data, term));
                    let p_cond = EmitVal::resolve(&val_map, at(view.extra, pidx));
                    let t_blk = at(&blk_map, to_idx(at(view.extra, pidx + 1)));
                    let t_argc = to_idx(at(view.extra, pidx + 2));
                    let args = view.extra.get(pidx + 3..).and_then(|tail| tail.get(..t_argc))
                        .ok_or(SimplifyError::Refused { inst: term, what: "truncated rotation then arguments" })?;
                    let mut t_args: GuardedVec<'_, EmitVal> = scratch_vec(args.len(), wave_alloc);
                    for &arg in args {
                        with alloc = wave_alloc { t_args.push(EmitVal::resolve(&val_map, arg)) };
                    }
                    let e_at = pidx + 3 + t_argc;
                    let e_blk = at(&blk_map, to_idx(at(view.extra, e_at)));
                    push_br_emit(&mut func, p_cond, t_blk, &t_args, e_blk, &[], target_fixups);
                }
            }
        } else if bu == plan.body_entry {
            // Materialize rotated header params directly at the top of `body_entry`!
            for k in 0..n_params {
                let hp = h_params.start + k;
                let np = push_raw_inst(&mut func, Op::Param, Flags::NONE, Ty(at(view.tys, hp)), 0);
                set_at(&mut body_hp, k, np);
                set_at(&mut val_map, hp, np);
            }
            if let Some(back_args_at) = latch_args_at {
                for inst in range.start..term {
                    let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, target_fixups);
                    set_at(&mut val_map, inst, mapped);
                }
                emit_cloned_header_br(&mut func, &val_map, back_args_at, target_fixups);
            } else {
                for inst in range {
                    let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, target_fixups);
                    set_at(&mut val_map, inst, mapped);
                }
            }
        } else if let Some(back_args_at) = latch_args_at {
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, target_fixups);
                set_at(&mut val_map, inst, mapped);
            }
            emit_cloned_header_br(&mut func, &val_map, back_args_at, target_fixups);
        } else if bu == plan.exit && !plan.promoted_params.is_empty() {
            let ex_params_end = view.params(Block(plan.exit)).end;
            for inst in range.start..ex_params_end {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, target_fixups);
                set_at(&mut val_map, inst, mapped);
            }
            for &ppos in plan.promoted_params.iter() {
                let hp = h_params.start + ppos;
                let np = push_raw_inst(&mut func, Op::Param, Flags::NONE, Ty(at(view.tys, hp)), 0);
                set_at(&mut exit_hp, ppos, np);
                set_at(&mut val_map, hp, np);
            }
            for inst in ex_params_end..range.end {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, target_fixups);
                set_at(&mut val_map, inst, mapped);
            }
        } else {
            for inst in range {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, target_fixups);
                set_at(&mut val_map, inst, mapped);
            }
        }
    }

    for &ppos in plan.promoted_params.iter() {
        set_at(&mut val_map, h_params.start + ppos, at(&body_hp, ppos));
    }
    apply_val_fixups(&mut func, &val_map, &loop_fixups, "unmapped loop operand in rotate_loops")?;
    for &ppos in plan.promoted_params.iter() {
        set_at(&mut val_map, h_params.start + ppos, at(&exit_hp, ppos));
    }
    apply_val_fixups(&mut func, &val_map, &outer_fixups, "unmapped outer operand in rotate_loops")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(func)
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use blaze_own::testing::TestHeap;
    use blaze_sim::{Broke, Config, Tape};
    use super::{
        Block, BlockKind, Flags, Func, IntCond, NotRotated, Op, RedKind, SimplifyError, Ty, View,
        find_unrollable_loop, for_each_use, plan_rotation, rewrite_rotation, rotate_cfg, rotate_loops,
        to_u32, unroll_scalar_loops, verify,
    };
    use crate::simplify::sound_tests::{must_ok, must_ok_msg, must_some};
    use crate::{
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{Conv, SlotKind},
    };

    #[test]
    fn scalar_unroll_emits_all_reduction_params_before_combining_lanes() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, body, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((body, &[zero, zero, one]));
        b.begin(body);
        let i = b.param(Ty::I64);
        let sum = b.param(Ty::I64);
        let bits = b.param(Ty::I64);
        let square = b.binary(Op::Mul, Flags::NONE, i, i);
        let sum_next = b.binary(Op::Add, Flags::NONE, sum, square);
        let bits_next = b.binary(Op::Xor, Flags::NONE, bits, i);
        let next = b.binary(Op::Add, Flags::NONE, i, one);
        let keep = b.icmp(IntCond::Ult, next, n);
        b.br(Flags::NONE, keep, (body, &[next, sum_next, bits_next]), (exit, &[sum_next, bits_next]));
        b.begin(exit);
        let total = b.param(Ty::I64);
        let mask = b.param(Ty::I64);
        let result = b.binary(Op::Sub, Flags::NONE, total, mask);
        b.ret(&[result]);
        let func = must_ok(b.finish_checked());
        let plan = must_some(find_unrollable_loop(&func.view(), TestHeap, blaze_own::testing::heap().alloc()));
        assert_eq!(plan.reductions.len(), 2);
        assert!(plan.reductions.iter().all(|red| red.kind == RedKind::AssocInt));
        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_unrolled, 1);
        must_ok(verify::verify_in(out.func.view(), TestHeap));
        agree_on(&func, &out.func, &[1, 3, 4, 5, 8, 9, 17], "multi-reduction unroll");
    }

    #[test]
    fn scalar_unroll_4x_matches_evaluator_on_udiv10_loop() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, loop_b, exit_b] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        b.jump((loop_b, &[z, z]));
        b.begin(loop_b);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let c10 = b.iconst(Ty::I64, 10);
        let c1 = b.iconst(Ty::I64, 1);
        let q = b.binary(Op::Udiv, Flags::NONE, i, c10);
        let r = b.binary(Op::Urem, Flags::NONE, i, c10);
        let t = b.binary(Op::Add, Flags::NONE, q, r);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, t);
        let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
        let keep = b.icmp(IntCond::Ult, i2, n);
        b.br(Flags::NONE, keep, (loop_b, &[i2, acc2]), (exit_b, &[acc2]));
        b.begin(exit_b);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_unrolled, 1);

        for &nv in &[1u128, 2, 3, 4, 5, 7, 8, 9, 15, 33] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else {
                panic!("orig eval");
            };
            let Outcome::Returned(b) = must_ok(eval::run_in(out.func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else {
                panic!("unroll eval");
            };
            assert_eq!(a, b, "unroll mismatch at n={nv}");
        }
    }

    #[test]
    fn rotate_loops_converts_header_body_and_matches_evaluator() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let seed = b.iconst(Ty::I64, 0x9e37_79b9);
        b.jump((header, &[z, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let s = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let c1 = b.iconst(Ty::I64, 1);
        let c17 = b.iconst(Ty::I64, 17);
        let s1 = b.binary(Op::Xor, Flags::NONE, s, i);
        let sh = b.binary(Op::Lshr, Flags::NONE, s1, c17);
        let s2 = b.binary(Op::Add, Flags::NONE, s1, sh);
        let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
        b.jump((header, &[i2, s2]));

        b.begin(exit);
        b.ret(&[s]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 1);

        for &nv in &[0u128, 1, 2, 3, 7, 16, 65] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else {
                panic!("orig eval");
            };
            let Outcome::Returned(b) = must_ok(eval::run_in(out.func.view(), &[Val::Int(nv)], 10_000, TestHeap)) else {
                panic!("rotated eval");
            };
            assert_eq!(a, b, "rotate_loops mismatch at n={nv}");
        }
    }

    #[test]
    fn scalar_unroll_4x_arx_mix_with_unit_loads_and_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let arr_slot = b.slot(16 * 8, 3, SlotKind::Temp);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let ptr = b.slot_addr(arr_slot);
        for k in 0..16u64 {
            let v = b.iconst(Ty::I64, u128::from(k.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(17)));
            b.store(Flags::NONE, v, ptr, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let zero = b.iconst(Ty::I64, 0);
        let init = b.iconst(Ty::I64, 0x1234_5678_9abc_def0);
        let golden = b.iconst(Ty::I64, 0x9e37_79b9_7f4a_7c15);
        let c13 = b.iconst(Ty::I64, 13);
        let three = b.iconst(Ty::I64, 3);
        let one = b.iconst(Ty::I64, 1);
        b.jump((header, &[zero, init]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let p = b.ptr_add(Flags::NONE, ptr, off);
        let x = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        let rot = b.binary(Op::Rotl, Flags::NONE, x, c13);
        let m = b.binary(Op::Mul, Flags::NONE, x, golden);
        let mix = b.binary(Op::Xor, Flags::NONE, rot, m);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, mix);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_unrolled, 1);
        assert!(verify(out.func.view()).is_ok());
        // `u_loop` (block 2) must carry `iv0` + 4 independent accumulators (5 params) and 4 contiguous `Load`s!
        let uv = out.func.view();
        assert_eq!(uv.params(Block(2)).len(), 5);
        let u_loads = uv.block(Block(2)).filter(|&inst| uv.op(inst) == Op::Load).count();
        assert_eq!(u_loads, 4);

        for &nv in &[0u128, 1, 2, 3, 4, 5, 7, 8, 9, 13, 16] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &[Val::Int(nv)], 50_000, TestHeap)) else {
                panic!("orig arx eval");
            };
            let Outcome::Returned(c) = must_ok(eval::run_in(out.func.view(), &[Val::Int(nv)], 50_000, TestHeap)) else {
                panic!("unroll arx eval");
            };
            assert_eq!(a, c, "arx_mix unroll mismatch at n={nv}");
        }
    }

    #[test]
    fn scalar_unroll_4x_div_const_sum_with_unit_loads_and_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let arr_slot = b.slot(16 * 8, 3, SlotKind::Temp);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let ptr = b.slot_addr(arr_slot);
        for k in 0..16u64 {
            let v = b.iconst(Ty::I64, u128::from(k.wrapping_mul(100_003).wrapping_add(11)));
            b.store(Flags::NONE, v, ptr, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let zero = b.iconst(Ty::I64, 0);
        let seven = b.iconst(Ty::I64, 7);
        let three = b.iconst(Ty::I64, 3);
        let one = b.iconst(Ty::I64, 1);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let p = b.ptr_add(Flags::NONE, ptr, off);
        let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        let q = b.binary(Op::Udiv, Flags::NONE, v, seven);
        let r = b.binary(Op::Urem, Flags::NONE, v, seven);
        let qr = b.binary(Op::Add, Flags::NONE, q, r);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, qr);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_unrolled, 1);
        assert!(verify(out.func.view()).is_ok());
        let uv = out.func.view();
        assert_eq!(uv.params(Block(2)).len(), 5);
        assert_eq!(uv.block(Block(2)).filter(|&inst| uv.op(inst) == Op::Load).count(), 4);

        for &nv in &[0u128, 1, 2, 3, 4, 5, 7, 8, 9, 13, 16] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &[Val::Int(nv)], 50_000, TestHeap)) else {
                panic!("orig div_const eval");
            };
            let Outcome::Returned(c) = must_ok(eval::run_in(out.func.view(), &[Val::Int(nv)], 50_000, TestHeap)) else {
                panic!("unroll div_const eval");
            };
            assert_eq!(a, c, "div_const_sum unroll mismatch at n={nv}");
        }
    }

    #[test]
    fn scalar_unroll_4x_wyhash_serial_recurrence_and_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let arr_slot = b.slot(16 * 8, 3, SlotKind::Temp);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let seed = b.param(Ty::I64);
        let ptr = b.slot_addr(arr_slot);
        for k in 0..16u64 {
            let v = b.iconst(Ty::I64, u128::from(k.wrapping_mul(0x517c_c1b7_2722_0a95).wrapping_add(3)));
            b.store(Flags::NONE, v, ptr, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let zero = b.iconst(Ty::I64, 0);
        let secret = b.iconst(Ty::I64, 0xa076_1d64_78bd_642f);
        let three = b.iconst(Ty::I64, 3);
        let one = b.iconst(Ty::I64, 1);
        b.jump((header, &[zero, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let s = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[s]));

        b.begin(body);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let p = b.ptr_add(Flags::NONE, ptr, off);
        let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        let x = b.binary(Op::Xor, Flags::NONE, s, v);
        let y = b.binary(Op::Xor, Flags::NONE, v, secret);
        let lo = b.binary(Op::Mul, Flags::NONE, x, y);
        let hi = b.binary(Op::Umulhi, Flags::NONE, x, y);
        let s2 = b.binary(Op::Xor, Flags::NONE, lo, hi);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, s2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_unrolled, 1);
        assert!(verify(out.func.view()).is_ok());
        // `u_loop` (block 2) carries `iv0` + 1 threaded serial state `s` (2 params) and 4 contiguous `Load`s!
        let uv = out.func.view();
        assert_eq!(uv.params(Block(2)).len(), 2);
        assert_eq!(uv.block(Block(2)).filter(|&inst| uv.op(inst) == Op::Load).count(), 4);
        assert_eq!(uv.block(Block(2)).filter(|&inst| uv.op(inst) == Op::Umulhi).count(), 4);

        for &nv in &[0u128, 1, 2, 3, 4, 5, 7, 8, 9, 13, 16] {
            let args = [Val::Int(nv), Val::Int(0x1234_5678_9abc_def0)];
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &args, 50_000, TestHeap)) else {
                panic!("orig wyhash eval");
            };
            let Outcome::Returned(c) = must_ok(eval::run_in(out.func.view(), &args, 50_000, TestHeap)) else {
                panic!("unroll wyhash eval");
            };
            assert_eq!(a, c, "wyhash serial unroll mismatch at n={nv}");
        }
    }

    #[test]
    fn scalar_unroll_4x_pointer_iv_and_breadth_first_interleave_arx_mix() {
    let wave_allocator = blaze_own::Erased::new(TestHeap);
    let wave_alloc = wave_allocator.handle();
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let arr_slot = b.slot(20 * 8, 3, SlotKind::Temp);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let start = b.param(Ty::I64);
        let n = b.param(Ty::I64);
        let ptr = b.slot_addr(arr_slot);
        for k in 0..20u64 {
            let v = b.iconst(Ty::I64, u128::from(k.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(17)));
            b.store(Flags::NONE, v, ptr, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let init = b.iconst(Ty::I64, 0x1234_5678_9abc_def0);
        let golden = b.iconst(Ty::I64, 0x9e37_79b9_7f4a_7c15);
        let c13 = b.iconst(Ty::I64, 13);
        let three = b.iconst(Ty::I64, 3);
        let one = b.iconst(Ty::I64, 1);
        b.jump((header, &[start, init]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let p = b.ptr_add(Flags::NONE, ptr, off);
        let x = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        let rot = b.binary(Op::Rotl, Flags::NONE, x, c13);
        let m = b.binary(Op::Mul, Flags::NONE, x, golden);
        let mix = b.binary(Op::Xor, Flags::NONE, rot, m);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, mix);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_unrolled, 1);
        let uv = out.func.view();
        assert!(verify(uv).is_ok());
        // `u_loop` (block 2): running `Ty::PTR` param + 4 accumulators, ZERO `Op::Shl`, 1 `Op::PtrAdd`,
        // and 2x2 pair-interleaved `Op::Mul` instructions (2 contiguous muls per pair, reducing
        // peak simultaneous live GPRs by 2 for a frameless leaf)!
        let u_params = uv.params(Block(2));
        assert_eq!(u_params.len(), 5);
        assert_eq!(Ty(uv.tys[u_params.start]), Ty::PTR);
        assert_eq!(uv.block(Block(2)).filter(|&k| uv.op(k) == Op::Shl).count(), 0);
        assert_eq!(uv.block(Block(2)).filter(|&k| uv.op(k) == Op::PtrAdd).count(), 1);
        let mut mul_idxs = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<usize>| with alloc = wave_alloc { v.free() },
        );
        for k in uv.block(Block(2)) {
            if uv.op(k) == Op::Mul {
                with alloc = wave_alloc { mul_idxs.push(k) };
            }
        }
        assert_eq!(mul_idxs.len(), 4);
        assert_eq!(mul_idxs[1], mul_idxs[0] + 1, "expected pair (0,1) muls contiguous");
        assert_eq!(mul_idxs[3], mul_idxs[2] + 1, "expected pair (2,3) muls contiguous");
        assert!(mul_idxs[2] > mul_idxs[1] + 1, "expected pair (0,1) ops before pair (2,3) muls");

        for &(s, nv) in &[
            (0u128, 0u128),
            (0, 4),
            (0, 17),
            (3, 3),
            (3, 6),
            (3, 7),
            (3, 8),
            (3, 19),
            (3, 20),
        ] {
            let args = [Val::Int(s), Val::Int(nv)];
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &args, 50_000, TestHeap)) else {
                panic!("orig arx ptr-iv eval");
            };
            let Outcome::Returned(c) = must_ok(eval::run_in(out.func.view(), &args, 50_000, TestHeap)) else {
                panic!("unroll arx ptr-iv eval");
            };
            assert_eq!(a, c, "arx_mix ptr-iv mismatch at start={s}, n={nv}");
        }
    }

    #[test]
    fn rotate_loops_nested_bsearch_batch_rotates_outer_and_inner_and_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let arr_slot = b.slot(8 * 8, 3, SlotKind::Temp);
        let qry_slot = b.slot(8 * 8, 3, SlotKind::Temp);
        let [entry, h_q, b_q, h_bs, b_bs, end_bs, exit_all] =
            [(); 7].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n_q = b.param(Ty::I64);
        let n_arr = b.param(Ty::I64);
        let arr_p = b.slot_addr(arr_slot);
        let qry_p = b.slot_addr(qry_slot);
        for k in 0..8u64 {
            let av = b.iconst(Ty::I64, u128::from(k * 10 + 5));
            let qv = b.iconst(Ty::I64, u128::from((k * 13) % 85));
            b.store(Flags::NONE, av, arr_p, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
            b.store(Flags::NONE, qv, qry_p, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        b.jump((h_q, &[zero, zero]));

        // Outer query loop header `h_q`.
        b.begin(h_q);
        let q = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep_q = b.icmp(IntCond::Ult, q, n_q);
        b.br(Flags::NONE, keep_q, (b_q, &[]), (exit_all, &[acc]));

        // Outer body entry `b_q`: load query, enter inner binary search `h_bs`.
        b.begin(b_q);
        let q_off = b.binary(Op::Shl, Flags::NONE, q, three);
        let qp = b.ptr_add(Flags::NONE, qry_p, q_off);
        let target = b.load(Ty::I64, Flags::NONE, qp, 0, MemAttrs::aligned(3));
        b.jump((h_bs, &[zero, n_arr]));

        // Inner binary search header `h_bs`.
        b.begin(h_bs);
        let lo = b.param(Ty::I64);
        let hi = b.param(Ty::I64);
        let keep_bs = b.icmp(IntCond::Ult, lo, hi);
        b.br(Flags::NONE, keep_bs, (b_bs, &[]), (end_bs, &[lo]));

        // Inner binary search body `b_bs`.
        b.begin(b_bs);
        let sum_lh = b.binary(Op::Add, Flags::NONE, lo, hi);
        let mid = b.binary(Op::Lshr, Flags::NONE, sum_lh, one);
        let m_off = b.binary(Op::Shl, Flags::NONE, mid, three);
        let mp = b.ptr_add(Flags::NONE, arr_p, m_off);
        let mv = b.load(Ty::I64, Flags::NONE, mp, 0, MemAttrs::aligned(3));
        let lt = b.icmp(IntCond::Ult, mv, target);
        let mid1 = b.binary(Op::Add, Flags::NONE, mid, one);
        let lo2 = b.select(Flags::NONE, lt, mid1, lo);
        let hi2 = b.select(Flags::NONE, lt, hi, mid);
        b.jump((h_bs, &[lo2, hi2]));

        // Outer latch `end_bs`.
        b.begin(end_bs);
        let res_lo = b.param(Ty::I64);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, res_lo);
        let q2 = b.binary(Op::Add, Flags::NONE, q, one);
        b.jump((h_q, &[q2, acc2]));

        b.begin(exit_all);
        let final_acc = b.param(Ty::I64);
        b.ret(&[final_acc]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 2, "both outer h_q and inner h_bs must rotate");
        let rv = out.func.view();
        assert!(verify(rv).is_ok());
        assert_eq!(
            (0..rv.len()).filter(|&k| rv.op(k) == Op::Jump).count(),
            0,
            "rotated nested bsearch_batch must have ZERO unconditional Jump back-edges"
        );

        for &(nq, na) in &[
            (0u128, 0u128),
            (0, 8),
            (1, 0),
            (1, 1),
            (1, 8),
            (3, 5),
            (8, 8),
        ] {
            let args = [Val::Int(nq), Val::Int(na)];
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &args, 50_000, TestHeap)) else {
                panic!("orig bsearch_batch eval");
            };
            let Outcome::Returned(c) = must_ok(eval::run_in(out.func.view(), &args, 50_000, TestHeap)) else {
                panic!("rotated bsearch_batch eval");
            };
            assert_eq!(a, c, "bsearch_batch rotation mismatch at n_q={nq}, n_arr={na}");
        }
    }

    #[test]
    fn rotate_loops_multi_latch_if_else_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, even_b, odd_b, exit] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        let seven = b.iconst(Ty::I64, 7);
        b.jump((header, &[z, z]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let lsb = b.binary(Op::And, Flags::NONE, i, one);
        let is_even = b.icmp(IntCond::Eq, lsb, z);
        b.br(Flags::NONE, is_even, (even_b, &[]), (odd_b, &[]));

        b.begin(even_b);
        let ae = b.binary(Op::Add, Flags::NONE, acc, three);
        let ie = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[ie, ae]));

        b.begin(odd_b);
        let ao = b.binary(Op::Xor, Flags::NONE, acc, seven);
        let io = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[io, ao]));

        b.begin(exit);
        b.ret(&[acc]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 1);
        let rv = out.func.view();
        assert!(verify(rv).is_ok());
        assert_eq!((0..rv.len()).filter(|&k| rv.op(k) == Op::Jump).count(), 0);

        for &nv in &[0u128, 1, 2, 3, 5, 11, 20] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &[Val::Int(nv)], 50_000, TestHeap)) else {
                panic!("orig multi-latch eval");
            };
            let Outcome::Returned(c) = must_ok(eval::run_in(out.func.view(), &[Val::Int(nv)], 50_000, TestHeap)) else {
                panic!("rotated multi-latch eval");
            };
            assert_eq!(a, c, "multi-latch rotation mismatch at n={nv}");
        }
    }

    #[test]
    fn rotate_loops_preheader_br_rotates_unswitched_outer_loops_and_matches_eval() {
        // Mirrors post-`unswitch_loops` `bsearch_batch`: `entry` ends in `Br(0 < n_arr, L_true(0, 0), L_false(0, 0))`!
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, lt_hdr, lt_body, lt_inner, lt_latch, lf_hdr, lf_body, exit_all] =
            [(); 8].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n_q = b.param(Ty::I64);
        let n_arr = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let seven = b.iconst(Ty::I64, 7);
        let has_arr = b.icmp(IntCond::Ult, zero, n_arr);
        b.br(Flags::NONE, has_arr, (lt_hdr, &[zero, zero]), (lf_hdr, &[zero, zero]));

        // L_true outer header (preheader = entry via BrThen).
        b.begin(lt_hdr);
        let q_t = b.param(Ty::I64);
        let acc_t = b.param(Ty::I64);
        let keep_qt = b.icmp(IntCond::Ult, q_t, n_q);
        b.br(Flags::NONE, keep_qt, (lt_body, &[]), (exit_all, &[acc_t]));

        b.begin(lt_body);
        b.jump((lt_inner, &[zero, n_arr]));

        // Already-rotated inner loop inside L_true.
        b.begin(lt_inner);
        let lo = b.param(Ty::I64);
        let hi = b.param(Ty::I64);
        let lo_next = b.binary(Op::Add, Flags::NONE, lo, one);
        let keep_in = b.icmp(IntCond::Ult, lo_next, hi);
        b.br(Flags::NONE, keep_in, (lt_inner, &[lo_next, hi]), (lt_latch, &[lo_next]));

        b.begin(lt_latch);
        let res_in = b.param(Ty::I64);
        let mix_t = b.binary(Op::Add, Flags::NONE, acc_t, res_in);
        let qt2 = b.binary(Op::Add, Flags::NONE, q_t, one);
        b.jump((lt_hdr, &[qt2, mix_t]));

        // L_false outer header (preheader = entry via BrElse).
        b.begin(lf_hdr);
        let q_f = b.param(Ty::I64);
        let acc_f = b.param(Ty::I64);
        let keep_qf = b.icmp(IntCond::Ult, q_f, n_q);
        b.br(Flags::NONE, keep_qf, (lf_body, &[]), (exit_all, &[acc_f]));

        b.begin(lf_body);
        let acc_f2 = b.binary(Op::Xor, Flags::NONE, acc_f, seven);
        let qf2 = b.binary(Op::Add, Flags::NONE, q_f, one);
        b.jump((lf_hdr, &[qf2, acc_f2]));

        b.begin(exit_all);
        let final_acc = b.param(Ty::I64);
        b.ret(&[final_acc]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 2, "both BrThen L_true and BrElse L_false outer loops must rotate");
        let rv = out.func.view();
        assert!(verify(rv).is_ok());
        // Only the entry jump `lt_body -> lt_inner` remains; ZERO outer-loop Jump back-edges!
        assert_eq!((0..rv.len()).filter(|&k| rv.op(k) == Op::Jump).count(), 1);

        for &(nq, na) in &[
            (0u128, 0u128),
            (0, 5),
            (1, 0),
            (1, 1),
            (1, 5),
            (4, 0),
            (4, 6),
            (7, 3),
        ] {
            let args = [Val::Int(nq), Val::Int(na)];
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &args, 50_000, TestHeap)) else {
                panic!("orig unswitched outer eval");
            };
            let Outcome::Returned(c) = must_ok(eval::run_in(out.func.view(), &args, 50_000, TestHeap)) else {
                panic!("rotated unswitched outer eval");
            };
            assert_eq!(a, c, "unswitched preheader-Br rotation mismatch at n_q={nq}, n_arr={na}");
        }
    }

    /// `before` and `after` return the same on every `n` in `ns` (one `i64` argument each).
    fn agree_on(before: &Func<TestHeap>, after: &Func<TestHeap>, ns: &[u128], what: &str) {
        for &n in ns {
            let args = [Val::Int(n)];
            let a = must_ok(eval::run_in(before.view(), &args, 50_000, TestHeap));
            let b = must_ok(eval::run_in(after.view(), &args, 50_000, TestHeap));
            assert!(matches!(a, Outcome::Returned(_)), "{what}: the input did not return at n={n}: {a:?}");
            assert_eq!(a, b, "{what}: the rotated function differs at n={n}");
        }
    }

    /// `f(n)`: `while i < n { s = (s ^ i) + (s ^ i); i += 1 }`, the exit block forwarding the
    /// header parameter `s` on its `jump` to `join` (no operand reads `s` past the loop). The
    /// shape of the 2026-11-28 `blaze-launcher` failure ("v98 (`jump`): a use its value does
    /// not dominate"). Blocks: 0 entry, 1 header, 2 body, 3 exit, 4 join.
    fn exit_jump_passes_header_param() -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, exit, join] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let seed = b.iconst(Ty::I64, 0x9e37_79b9);
        b.jump((header, &[z, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let s = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let c1 = b.iconst(Ty::I64, 1);
        let s1 = b.binary(Op::Xor, Flags::NONE, s, i);
        let s2 = b.binary(Op::Add, Flags::NONE, s1, s1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
        b.jump((header, &[i2, s2]));

        b.begin(exit);
        b.jump((join, &[s]));

        b.begin(join);
        let r = b.param(Ty::I64);
        b.ret(&[r]);
        must_ok(b.finish_checked())
    }

    /// Shape (2) of the brief: a header parameter live past the loop only as an edge argument.
    /// It becomes a parameter of the exit, fed by the guard and the latch; the result verifies
    /// and computes what the input does.
    #[test]
    fn rotate_loops_makes_an_exit_param_for_a_header_param_passed_on_the_exit_jump() {
        let func = exit_jump_passes_header_param();
        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 1);
        let rv = out.func.view();
        assert!(verify(rv).is_ok());
        // Block 3 was the exit (the header's block dropped, so the exit is now block 2): it has
        // the one new parameter.
        assert_eq!(rv.params(Block(2)).len(), 1, "the exit must take `s` as a block parameter");
        agree_on(&func, &out.func, &[0, 1, 2, 3, 5, 9, 16], "exit jump forwards a header param");
    }

    /// The planted control: the rewiring before the fix (the header parameter used past the
    /// loop not made an exit parameter) on the same input fails verify with the dominance rule
    /// the launcher build hit. And the cause: the old operand-only scan does not see `s` on the
    /// exit's `jump` (`for_each_operand_use`); the full use walk does. Remove
    /// `promoted_params.clear()` and the rewrite verifies; replace `for_each_use` in
    /// `plan_rotation`'s escape scan with `for_each_operand_use` and the first test above fails
    /// the same way.
    #[test]
    fn rotate_loops_old_rewiring_of_an_exit_jump_argument_fails_verify() {
        let func = exit_jump_passes_header_param();
        let view = func.view();
        let s = to_u32(view.params(Block(1)).start + 1);
        let exit_term = view.terminator(Block(3));
        let mut seen_as_operand = false;
        super::super::dce::for_each_operand_use(&view, exit_term, |v| {
            if v == s {
                seen_as_operand = true;
            }
        });
        let mut seen_as_use = false;
        for_each_use(&view, exit_term, |v| {
            if v == s {
                seen_as_use = true;
            }
        });
        assert!(!seen_as_operand, "an operand-only scan must not see the edge argument (the cause)");
        assert!(seen_as_use, "the full use walk must see the edge argument");

        let cfg = rotate_cfg(view, TestHeap, blaze_own::testing::heap().alloc());
        let mut plan = match plan_rotation(view, 1, &cfg, TestHeap, blaze_own::testing::heap().alloc()) {
            Ok(plan) => plan,
            Err(why) => panic!("the loop must be planned: {why:?}"),
        };
        assert_eq!(plan.promoted_params.as_slice(), &[1usize], "`s` (parameter 1) is live past the loop");
        plan.promoted_params.clear();
        match rewrite_rotation(view, &plan, TestHeap) {
            Err(SimplifyError::Verify(why)) => assert_eq!(why.rule, "a use its value does not dominate"),
            Err(other) => panic!("the old rewiring must fail verify on dominance, got {other:?}"),
            Ok(_) => panic!("the old rewiring must fail verify on dominance, and it verified"),
        }
    }

    /// Shape (4): two exits, the second a `break` out of the body carrying a body value as a
    /// block argument, the first passing a header parameter as the exit's argument. Rotated:
    /// the guard passes the initial value, the latch the next one; the break edge is untouched.
    #[test]
    fn rotate_loops_two_exits_with_a_break_argument_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, latch, exit, brk, join] = [(); 7].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let seed = b.iconst(Ty::I64, 5);
        b.jump((header, &[z, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let t = b.binary(Op::Add, Flags::NONE, acc, i);
        let seven = b.iconst(Ty::I64, 7);
        let three = b.iconst(Ty::I64, 3);
        let low = b.binary(Op::And, Flags::NONE, t, seven);
        let out = b.icmp(IntCond::Eq, low, three);
        b.br(Flags::NONE, out, (brk, &[t]), (latch, &[]));

        b.begin(latch);
        let c1 = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
        b.jump((header, &[i2, t]));

        b.begin(exit);
        let r = b.param(Ty::I64);
        b.jump((join, &[r]));

        b.begin(brk);
        let bv = b.param(Ty::I64);
        b.jump((join, &[bv]));

        b.begin(join);
        let x = b.param(Ty::I64);
        b.ret(&[x]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 1);
        assert!(verify(out.func.view()).is_ok());
        agree_on(&func, &out.func, &[0, 1, 2, 3, 4, 5, 8], "two exits");
    }

    /// A header parameter live past a loop that has a second exit: the exit cannot take it as
    /// a parameter fed by the guard and the latches alone, so the loop is declined with the
    /// typed reason, counted, and the function is left as it was.
    #[test]
    fn rotate_loops_declines_a_header_param_live_past_a_loop_with_two_exits() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, latch, exit, brk, join] = [(); 7].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let seed = b.iconst(Ty::I64, 5);
        b.jump((header, &[z, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let t = b.binary(Op::Add, Flags::NONE, acc, i);
        let seven = b.iconst(Ty::I64, 7);
        let three = b.iconst(Ty::I64, 3);
        let low = b.binary(Op::And, Flags::NONE, t, seven);
        let out = b.icmp(IntCond::Eq, low, three);
        b.br(Flags::NONE, out, (brk, &[t]), (latch, &[]));

        b.begin(latch);
        let c1 = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
        b.jump((header, &[i2, t]));

        b.begin(exit);
        b.jump((join, &[acc]));

        b.begin(brk);
        let bv = b.param(Ty::I64);
        b.jump((join, &[bv]));

        b.begin(join);
        let x = b.param(Ty::I64);
        b.ret(&[x]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 0);
        assert_eq!(out.stats.declined.get(NotRotated::ExitNotDedicated), 1);
        assert_eq!(out.stats.declined.total(), 1);
        agree_on(&func, &out.func, &[0, 1, 4, 8], "declined two-exit loop");
    }

    /// Shape (3): nested loops whose inner exit is the outer latch, the outer latch passing
    /// the inner header parameter `s` straight on its back edge (after the outer rotation, on
    /// both edges of its `br`). The inner rotation makes `s` a parameter of the outer latch.
    #[test]
    fn rotate_loops_nested_inner_param_passed_on_the_outer_latch_edge_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, oh, ob, ih, ib, ol, done] = [(); 7].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let nq = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let seed = b.iconst(Ty::I64, 3);
        b.jump((oh, &[z, seed]));

        b.begin(oh);
        let q = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let kq = b.icmp(IntCond::Ult, q, nq);
        b.br(Flags::NONE, kq, (ob, &[]), (done, &[acc]));

        b.begin(ob);
        b.jump((ih, &[z, acc]));

        b.begin(ih);
        let j = b.param(Ty::I64);
        let s = b.param(Ty::I64);
        let kj = b.icmp(IntCond::Ult, j, q);
        b.br(Flags::NONE, kj, (ib, &[]), (ol, &[]));

        b.begin(ib);
        let c1 = b.iconst(Ty::I64, 1);
        let t = b.binary(Op::Xor, Flags::NONE, s, j);
        let t2 = b.binary(Op::Add, Flags::NONE, t, c1);
        let j2 = b.binary(Op::Add, Flags::NONE, j, c1);
        b.jump((ih, &[j2, t2]));

        b.begin(ol);
        let one = b.iconst(Ty::I64, 1);
        let q2 = b.binary(Op::Add, Flags::NONE, q, one);
        b.jump((oh, &[q2, s]));

        b.begin(done);
        let r = b.param(Ty::I64);
        b.ret(&[r]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(rotate_loops(func.view(), TestHeap));
        assert_eq!(out.stats.loops_rotated, 2, "the outer and the inner loop rotate");
        assert!(verify(out.func.view()).is_ok());
        agree_on(&func, &out.func, &[0, 1, 2, 3, 4, 6], "nested, inner param on the outer latch");
    }

    /// Which rewiring [`rotation_agrees`] runs: the pass, or (the planted control) the
    /// rewiring before 2026-11-28, which made no exit parameter for a header parameter live
    /// past the loop.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Rewire {
        Pass,
        DropExitParams,
    }

    /// One rotation of the first loop the planner takes, with `promoted_params` dropped: the
    /// old rewiring, for the control only.
    fn rotate_dropping_exit_params(view: View<'_>) -> Result<Func<TestHeap>, SimplifyError> {
        let cfg = rotate_cfg(view, TestHeap, blaze_own::testing::heap().alloc());
        for h in 1..view.blocks() {
            if let Ok(mut plan) = plan_rotation(view, h, &cfg, TestHeap, blaze_own::testing::heap().alloc()) {
                plan.promoted_params.clear();
                return rewrite_rotation(view, &plan, TestHeap);
            }
        }
        Ok(view.to_func_in(TestHeap))
    }

    /// The property: `rewire` on the crate's one generator's pass inputs
    /// ([`crate::random::pass_input`]: loop nests to depth 3 whose header values reach the code
    /// after them as exit arguments, exit operands and arguments of the exit's `jump`, the
    /// 2026-11-28 shape) gives LIR that verifies and runs as the input does on every argument
    /// vector of [`crate::random::pass_args`]. The pass itself, over every pass input, is
    /// `rotate_loops_is_sound` (src/simplify/sound_tests.rs); this is its control's half that
    /// needs the planner's internals.
    fn rotation_agrees(tape: &Tape, rewire: Rewire) -> Result<(), Broke> {
        let input = crate::random::pass_input(tape, TestHeap)
            .map_err(|why| Broke::Harness(format!("a generated pass input does not build: {why:?}")))?;
        let view = input.func.view();
        let rotated = match rewire {
            Rewire::Pass => rotate_loops(view, TestHeap).map(|out| out.func),
            Rewire::DropExitParams => rotate_dropping_exit_params(view),
        }
        .map_err(|why| Broke::Oracle(format!("rotation failed: {why:?}\n{}", crate::print(view))))?;
        verify(rotated.view())
            .map_err(|why| Broke::Oracle(format!("the rotated function is not LIR: {why}\n{}", crate::print(view))))?;
        let callees = input.callees();
        for args in crate::random::pass_args() {
            let run = |v: View<'_>, fuel: u64| {
                eval::run_calls_in(v, crate::random::ROOT, &args, fuel, &callees, TestHeap)
            };
            let a = run(view, 2_000_000)
                .map_err(|why| Broke::Harness(format!("the evaluator refused a generated pass input: {why:?}")))?;
            if matches!(a, Outcome::Undefined { .. } | Outcome::OutOfFuel) {
                continue;
            }
            let b = run(rotated.view(), 8_000_000)
                .map_err(|why| Broke::Oracle(format!("the evaluator refused the rotated function: {why:?}")))?;
            if a != b {
                return Err(Broke::Oracle(format!(
                    "the rotated function differs at {args:?}: {b:?} against {a:?}\n{}",
                    crate::print(view)
                )));
            }
        }
        Ok(())
    }

    /// The oracle catches the old rewiring (no exit parameter for a header parameter live past
    /// the loop) on the same generator.
    #[test]
    fn the_rotation_oracle_catches_the_dropped_exit_params() {
        blaze_sim::control(
            Config::cases(512),
            Rewire::Pass,
            Rewire::DropExitParams,
            "does not dominate",
            rotation_agrees,
        );
    }

    /// Regression test (Rule 54): `HeaderBody` scalar loop whose body contains `Op::Assume(keep)`
    /// reading the header's exit-guard `icmp` (`cond_val`). Before the fix, `cond_val` was omitted
    /// from `local_maps` and fell through to `outer_fixups`, wiring `u_loop`'s `assume` to the
    /// scalar tail's `icmp` ("`assume`: a use its value does not dominate"). Now `u_loop` binds
    /// `cond_val` to `const i1 1` (provably true on `iv + u < u_end <= bound`) and unrolls cleanly.
    #[test]
    fn scalar_unroll_header_body_with_assume_on_header_cond_verifies_and_matches_eval() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        b.jump((header, &[z, z]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        b.assume(keep);
        let c10 = b.iconst(Ty::I64, 10);
        let c1 = b.iconst(Ty::I64, 1);
        let q = b.binary(Op::Udiv, Flags::NONE, i, c10);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, q);
        let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        b.ret(&[acc]);
        let func = must_ok(b.finish_checked());

        let out = must_ok_msg(unroll_scalar_loops(func.view(), TestHeap), "unroll must verify");
        assert_eq!(out.stats.loops_unrolled, 1, "HeaderBody loop with assume(keep) must still unroll 4x");
        assert!(verify(out.func.view()).is_ok());

        for &nv in &[0u128, 1, 2, 3, 4, 5, 7, 8, 9, 15, 33] {
            let Outcome::Returned(a) = must_ok(eval::run_in(func.view(), &[Val::Int(nv)], 20_000, TestHeap)) else {
                panic!("orig eval at n={nv}");
            };
            let Outcome::Returned(b_res) = must_ok(eval::run_in(out.func.view(), &[Val::Int(nv)], 20_000, TestHeap)) else {
                panic!("unroll eval at n={nv}");
            };
            assert_eq!(a, b_res, "unroll mismatch at n={nv}");
        }
    }

    /// Regression test (Rule 54): covers the full dominance-violation class in `unroll_scalar_loops`:
    /// 1. `SingleBlock` body with `Op::Assume(keep)` reading the back-edge `cond_val`;
    /// 2. `HeaderBody` body with `Op::Assume(pred(acc2))` reading the reduction update `acc2`;
    /// 3. `SingleBlock` exit directly reading a `header` parameter (`i` / `acc`) after `u_red`
    ///    would otherwise bypass `orig_header_new`.
    #[test]
    fn scalar_unroll_handles_assume_on_cond_red_update_and_single_block_header_escape() {
        // Case 1: SingleBlock with `assume(keep)` reading `cond_val` (`i2 < n`).
        {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, loop_b, exit_b] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let z = b.iconst(Ty::I64, 0);
            b.jump((loop_b, &[z, z]));

            b.begin(loop_b);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let c1 = b.iconst(Ty::I64, 1);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, i);
            let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
            let keep = b.icmp(IntCond::Ult, i2, n);
            let not_keep = b.unary(Op::Not, Flags::NONE, keep);
            let taut = b.binary(Op::Or, Flags::NONE, keep, not_keep);
            b.assume(taut);
            b.br(Flags::NONE, keep, (loop_b, &[i2, acc2]), (exit_b, &[acc2]));

            b.begin(exit_b);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            let func = must_ok(b.finish_checked());

            let out = must_ok_msg(unroll_scalar_loops(func.view(), TestHeap), "SingleBlock assume(cond_val) must verify");
            assert_eq!(out.stats.loops_unrolled, 0, "SingleBlock reading cond_val must decline cleanly");
            assert!(verify(out.func.view()).is_ok());
            agree_on(&func, &out.func, &[1, 2, 4, 5, 9], "SingleBlock assume(cond_val)");
        }

        // Case 2: HeaderBody with `assume` on `acc2` (`red.update_inst`).
        {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let z = b.iconst(Ty::I64, 0);
            b.jump((header, &[z, z]));

            b.begin(header);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, i, n);
            b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

            b.begin(body);
            let c1 = b.iconst(Ty::I64, 1);
            let lim = b.iconst(Ty::I64, 1_000_000);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, i);
            let ok = b.icmp(IntCond::Ult, acc2, lim);
            b.assume(ok);
            let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
            b.jump((header, &[i2, acc2]));

            b.begin(exit);
            b.ret(&[acc]);
            let func = must_ok(b.finish_checked());

            let out = must_ok_msg(unroll_scalar_loops(func.view(), TestHeap), "HeaderBody assume(acc2) must verify");
            assert!(verify(out.func.view()).is_ok());
            agree_on(&func, &out.func, &[0, 1, 3, 4, 5, 9, 17], "HeaderBody assume(acc2)");
        }

        // Case 3: SingleBlock whose `exit` directly uses `header` param `i` in `Op::Assume` / `ret`.
        {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, loop_b, exit_b] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let z = b.iconst(Ty::I64, 0);
            b.jump((loop_b, &[z, z]));

            b.begin(loop_b);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let c1 = b.iconst(Ty::I64, 1);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, i);
            let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
            let keep = b.icmp(IntCond::Ult, i2, n);
            b.br(Flags::NONE, keep, (loop_b, &[i2, acc2]), (exit_b, &[]));

            b.begin(exit_b);
            let ok = b.icmp(IntCond::Ule, i, n);
            b.assume(ok);
            let out_v = b.binary(Op::Add, Flags::NONE, acc2, i);
            b.ret(&[out_v]);
            let func = must_ok(b.finish_checked());

            let out = must_ok_msg(unroll_scalar_loops(func.view(), TestHeap), "SingleBlock header-param escape must verify");
            assert_eq!(out.stats.loops_unrolled, 0, "SingleBlock with header param escaping to exit must decline");
            assert!(verify(out.func.view()).is_ok());
            agree_on(&func, &out.func, &[1, 2, 4, 5, 9], "SingleBlock header-param escape");
        }
    }

    /// Property test (`blaze-sim`, Rule 43): generates random `HeaderBody` and `SingleBlock`
    /// scalar reduction loops containing `Op::Assume` guards over every loop SSA source
    /// (`cond_val`, `iv`, `iv_next`, `acc`, `acc2`, and loop-invariant values) and optional
    /// escaping uses in `exit`. Verifies `unroll_scalar_loops` succeeds with valid LIR on 100%
    /// of cases and preserves exact evaluator semantics across edge trip counts.
    #[test]
    fn scalar_unroll_with_assumes_and_guards_blaze_sim_property() {
        blaze_sim::check(
            Config::cases(256).must_reach(&[
                "unrolled header_body with assume",
                "unrolled single_block with assume",
                "declined guarded loop",
            ]),
            |tape: &Tape| -> Result<(), Broke> {
                let single_block = tape.coin("single_block shape");
                let use_ule = tape.coin("use Ule instead of Ult");
                let use_i32 = tape.coin("use i32 iv/acc");
                let red_op = *tape
                    .pick(&[Op::Add, Op::Xor, Op::Or, Op::And], "reduction op")
                    .ok_or_else(|| Broke::Harness(format!("empty reduction op slice")))?;
                let assume_src = tape.below(6, "assume operand source");
                let second_assume = tape.coin("emit second assume");
                let escape_hparam = tape.coin("exit reads header param directly");
                let elem_uses_iv_next = tape.coin("elem reads iv_next");

                let ty = if use_i32 { Ty::I32 } else { Ty::I64 };
                let cond = if use_ule { IntCond::Ule } else { IntCond::Ult };

                let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
                b.set_signature(sig);

                let func = if !single_block {
                    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
                    b.begin(entry);
                    let n = b.param(ty);
                    let z = b.iconst(ty, 0);
                    let seed = b.iconst(ty, 7);
                    let big = b.iconst(ty, 10_000);
                    b.jump((header, &[z, seed]));

                    b.begin(header);
                    let i = b.param(ty);
                    let acc = b.param(ty);
                    let keep = b.icmp(cond, i, n);
                    b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

                    b.begin(body);
                    let c1 = b.iconst(ty, 1);
                    let c3 = b.iconst(ty, 3);
                    let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
                    let src_i = if elem_uses_iv_next { i2 } else { i };
                    let elem = b.binary(Op::Xor, Flags::NONE, src_i, c3);
                    let acc2 = b.binary(red_op, Flags::NONE, acc, elem);

                    // Emit tautological/valid `Op::Assume` referencing the chosen SSA source.
                    match assume_src {
                        0 => b.assume(keep),
                        1 => {
                            let c = b.icmp(IntCond::Ule, i, n);
                            b.assume(c);
                        }
                        2 => {
                            let c = b.icmp(IntCond::Ult, i2, big);
                            b.assume(c);
                        }
                        3 => {
                            let c = b.icmp(IntCond::Eq, acc, acc);
                            b.assume(c);
                        }
                        4 => {
                            let c = b.icmp(IntCond::Eq, acc2, acc2);
                            b.assume(c);
                        }
                        _ => {
                            let c = b.icmp(IntCond::Ult, n, big);
                            b.assume(c);
                        }
                    }
                    if second_assume {
                        let ok = b.icmp(IntCond::Ult, i, big);
                        b.assume(ok);
                    }
                    b.jump((header, &[i2, acc2]));

                    b.begin(exit);
                    let out_v = if escape_hparam {
                        b.binary(Op::Xor, Flags::NONE, acc, i)
                    } else {
                        acc
                    };
                    b.ret(&[out_v]);
                    b.finish_checked()
                        .map_err(|e| Broke::Harness(format!("header_body build failed: {e}")))?
                } else {
                    let [entry, loop_b, exit_b] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
                    b.begin(entry);
                    let n = b.param(ty);
                    let z = b.iconst(ty, 0);
                    let seed = b.iconst(ty, 7);
                    let big = b.iconst(ty, 10_000);
                    b.jump((loop_b, &[z, seed]));

                    b.begin(loop_b);
                    let i = b.param(ty);
                    let acc = b.param(ty);
                    let c1 = b.iconst(ty, 1);
                    let c3 = b.iconst(ty, 3);
                    let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
                    let src_i = if elem_uses_iv_next { i2 } else { i };
                    let elem = b.binary(Op::Xor, Flags::NONE, src_i, c3);
                    let acc2 = b.binary(red_op, Flags::NONE, acc, elem);
                    let keep = b.icmp(cond, i2, n);

                    match assume_src {
                        0 => {
                            let nk = b.unary(Op::Not, Flags::NONE, keep);
                            let taut = b.binary(Op::Or, Flags::NONE, keep, nk);
                            b.assume(taut);
                        }
                        1 => {
                            let c = b.icmp(IntCond::Ult, i, big);
                            b.assume(c);
                        }
                        2 => {
                            let c = b.icmp(IntCond::Ult, i2, big);
                            b.assume(c);
                        }
                        3 => {
                            let c = b.icmp(IntCond::Eq, acc, acc);
                            b.assume(c);
                        }
                        4 => {
                            let c = b.icmp(IntCond::Eq, acc2, acc2);
                            b.assume(c);
                        }
                        _ => {
                            let c = b.icmp(IntCond::Ult, n, big);
                            b.assume(c);
                        }
                    }
                    if second_assume {
                        let ok = b.icmp(IntCond::Ult, i, big);
                        b.assume(ok);
                    }
                    b.br(Flags::NONE, keep, (loop_b, &[i2, acc2]), (exit_b, &[acc2]));

                    b.begin(exit_b);
                    let res = b.param(ty);
                    let out_v = if escape_hparam {
                        let ok = b.icmp(IntCond::Ult, i, big);
                        b.assume(ok);
                        b.binary(Op::Xor, Flags::NONE, res, i)
                    } else {
                        res
                    };
                    b.ret(&[out_v]);
                    b.finish_checked()
                        .map_err(|e| Broke::Harness(format!("single_block build failed: {e}")))?
                };

                let out = unroll_scalar_loops(func.view(), TestHeap).map_err(|why| {
                    Broke::Oracle(format!("unroll_scalar_loops failed: {why:?}\n{}", crate::print(func.view())))
                })?;
                verify(out.func.view()).map_err(|why| {
                    Broke::Oracle(format!("unrolled function failed verify: {why}\n{}", crate::print(out.func.view())))
                })?;
                if out.stats.loops_unrolled > 0 {
                    if single_block {
                        tape.reached("unrolled single_block with assume");
                    } else {
                        tape.reached("unrolled header_body with assume");
                    }
                } else {
                    tape.reached("declined guarded loop");
                }

                let trip_counts: &[u128] = if single_block { &[1, 2, 3, 4, 5, 8, 9, 13] } else { &[0, 1, 2, 3, 4, 5, 8, 9, 13] };
                for &nv in trip_counts {
                    let a = eval::run_in(func.view(), &[Val::Int(nv)], 20_000, TestHeap)
                        .map_err(|e| Broke::Harness(format!("orig eval err: {e:?}")))?;
                    if matches!(a, Outcome::Undefined { .. } | Outcome::OutOfFuel) {
                        continue;
                    }
                    let b_res = eval::run_in(out.func.view(), &[Val::Int(nv)], 20_000, TestHeap)
                        .map_err(|e| Broke::Oracle(format!("unroll eval err: {e:?}")))?;
                    if a != b_res {
                        return Err(Broke::Oracle(format!(
                            "eval mismatch at n={nv}: orig={a:?} unroll={b_res:?}\n{}",
                            crate::print(func.view())
                        )));
                    }
                }
                Ok(())
            },
        );
    }

    #[test]
    fn unroll_self_dependent_add_reduction_preserves_doubling() {
        // `a = 1; for i in 0..4 { a = a + a; } return a;` must return 16, never 2.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let z = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I32, 1);
        let four = b.iconst(Ty::I32, 4);
        b.jump((header, &[z, one]));

        b.begin(header);
        let i = b.param(Ty::I32);
        let a = b.param(Ty::I32);
        let cond = b.icmp(IntCond::Ult, i, four);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let c1 = b.iconst(Ty::I32, 1);
        let j = b.binary(Op::Add, Flags::NONE, i, c1);
        let t = b.binary(Op::Add, Flags::NONE, a, a);
        b.jump((header, &[j, t]));

        b.begin(exit);
        b.ret(&[a]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert!(verify(out.func.view()).is_ok());

        let orig = must_ok(eval::run_in(func.view(), &[], 10_000, TestHeap));
        let after = must_ok(eval::run_in(out.func.view(), &[], 10_000, TestHeap));
        assert_eq!(orig, after);
        assert!(
            matches!(after, Outcome::Returned(ref vals) if vals.as_slice() == [Val::Int(16)]),
            "expected 16, got {after:?}"
        );
    }

    #[test]
    fn unroll_self_dependent_fadd_reduction_preserves_doubling() {
        // `a = 1.0; for i in 0..4 { a = a + a; } return a;` must return 16.0, never 5.0.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::F64)]);
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let z = b.iconst(Ty::I32, 0);
        let one_f = b.fconst(Ty::F64, u128::from(1.0f64.to_bits()));
        let four = b.iconst(Ty::I32, 4);
        b.jump((header, &[z, one_f]));

        b.begin(header);
        let i = b.param(Ty::I32);
        let a = b.param(Ty::F64);
        let cond = b.icmp(IntCond::Ult, i, four);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let c1 = b.iconst(Ty::I32, 1);
        let j = b.binary(Op::Add, Flags::NONE, i, c1);
        let t = b.binary(Op::Fadd, Flags::NONE, a, a);
        b.jump((header, &[j, t]));

        b.begin(exit);
        b.ret(&[a]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(unroll_scalar_loops(func.view(), TestHeap));
        assert!(verify(out.func.view()).is_ok());

        let orig = must_ok(eval::run_in(func.view(), &[], 10_000, TestHeap));
        let after = must_ok(eval::run_in(out.func.view(), &[], 10_000, TestHeap));
        let expected_bits = u128::from(16.0f64.to_bits());
        assert_eq!(orig, after);
        assert!(
            matches!(after, Outcome::Returned(ref vals) if vals.as_slice() == [Val::Int(expected_bits)]),
            "expected 16.0 ({expected_bits:#x}), got {after:?}"
        );
    }
}
