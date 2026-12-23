//! Loop-Invariant Code Motion (`licm`) over `blaze-lir`.
//!
//! Materializes LICM by hoisting pure, flag-free loop-invariant instructions out of natural loop
//! bodies into their unique dominating preheader, and hoisting expensive 3–4-chunk 64-bit
//! `Op::IconstWide` constants out of all enclosing loops to the nearest dominating non-loop block.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic, explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Alloc;

use super::{
    scratch_filled, scratch_vec,
    SimplifyError,
    dce::{NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, for_each_operand_use},
    set_at,
};
use crate::{
    GuardedVec, Block, Flags, Func, Op, Ty, View,
    arith::wide_value,
    cfg::CfgAnalysis,
};

#[inline]
fn u32_ix(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn usize_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn get_u32(s: &[u32], i: usize) -> Option<u32> {
    s.get(i).copied()
}

#[inline]
fn get_u8(s: &[u8], i: usize) -> Option<u8> {
    s.get(i).copied()
}

#[inline]
fn inst_ty(view: &View<'_>, inst: usize) -> Option<Ty> {
    view.tys.get(inst).copied().map(Ty)
}

#[inline]
fn inst_flags_zero(view: &View<'_>, inst: usize) -> bool {
    get_u8(view.flags, inst).unwrap_or(0) == 0
}

#[inline]
fn csr_slice<'a>(off: &[u32], data: &'a [u32], idx: usize) -> &'a [u32] {
    let Some(start) = get_u32(off, idx).map(u32_ix) else {
        return &[];
    };
    let end = get_u32(off, idx.saturating_add(1)).map(u32_ix).unwrap_or(start);
    data.get(start..end).unwrap_or(&[])
}

#[inline]
fn is_pure_non_sret_call(view: &View<'_>, inst: usize) -> bool {
    if view.op(inst) != Op::Call {
        return false;
    }
    let flags = Flags(get_u8(view.flags, inst).unwrap_or(0));
    if !flags.contains(Flags::PURE) {
        return false;
    }
    let Some(at) = get_u32(view.data, inst).map(u32_ix) else {
        return false;
    };
    let Some(sig_id) = get_u32(view.extra, at.saturating_add(1)) else {
        return false;
    };
    let sig = view.sig(crate::func::SigId(sig_id));
    // PURE guarantees totality only on valid inputs. The loop guard may
    // establish a parameter range, such as a nonzero divisor.
    sig.params.iter().all(|p| {
        p.facts == 0 && crate::func::ParamKind::from_byte(p.kind) == Some(crate::func::ParamKind::Value)
    })
}

/// Verified `#[blaze::pure]` (`Flags::PURE`) non-void, non-sret direct `Op::Call` taking only
/// non-pointer scalar/vector arguments: total, deterministic, and completely immune to memory
/// stores (safe for LICM across arbitrary stores).
#[inline]
fn is_value_only_pure_call(view: &View<'_>, inst: usize) -> bool {
    if !is_pure_non_sret_call(view, inst) {
        return false;
    }
    let Some(ty) = inst_ty(view, inst) else {
        return false;
    };
    if ty == Ty::NONE {
        return false;
    }
    let Some(at) = get_u32(view.data, inst).map(u32_ix) else {
        return false;
    };
    let Some(argc) = get_u32(view.extra, at.saturating_add(2)).map(u32_ix) else {
        return false;
    };
    let args_start = at.saturating_add(3);
    for k in 0..argc {
        let Some(arg) = get_u32(view.extra, args_start.saturating_add(k)) else {
            return false;
        };
        let Some(arg_ty) = inst_ty(view, u32_ix(arg)) else {
            return false;
        };
        if arg_ty.is_ptr() || (!arg_ty.is_scalar() && !arg_ty.is_vector()) {
            return false;
        }
    }
    true
}

/// Bound both repeated predecessor scans and stored memberships in deeply nested loops.
const MAX_BODY_VISITS: u8 = 8;
struct BodyLimit;

/// Unique natural loop headers (sorted outermost-first by ascending `rpo_num`) with their
/// deduplicated back-edge latches packed into flat CSR.
struct HeaderGroupedLoops<'a> {
    headers: GuardedVec<'a, u32>,
    latch_off: GuardedVec<'a, u32>,
    latch_data: GuardedVec<'a, u32>,
}

impl<'a> HeaderGroupedLoops<'a> {
    fn build<A: Allocator>(blocks: usize, dom: &CfgAnalysis<A>, scratch: Alloc<'a>) -> Self {
        let mut latch_deg = scratch_filled(blocks, 0u32, scratch);
        let mut total_back_edges: usize = 0;

        for &b in dom.rpo.iter() {
            for &to in dom.succs(b) {
                if dom.dominates(to, b) {
                    let ti = u32_ix(to);
                    if let Some(d) = latch_deg.get_mut(ti) {
                        *d = d.saturating_add(1);
                    }
                    total_back_edges = total_back_edges.saturating_add(1);
                }
            }
        }

        let mut headers = scratch_vec(0, scratch);
        if total_back_edges == 0 {
            let mut latch_off = scratch_vec(1, scratch);
            latch_off.push(0);
            return Self { headers, latch_off, latch_data: scratch_vec(0, scratch) };
        }

        // Collect unique headers in ascending RPO order (outermost headers strictly before inner).
        let mut header_slot = scratch_filled(blocks, NONE, scratch);
        for &b in dom.rpo.iter() {
            let bi = u32_ix(b);
            if get_u32(&latch_deg, bi).unwrap_or(0) > 0 {
                set_at(&mut header_slot, bi, usize_u32(headers.len()));
                headers.push(b);
            }
        }

        let n_headers = headers.len();
        let mut latch_off = scratch_vec(n_headers.saturating_add(1), scratch);
        let mut latch_cur = scratch_vec(n_headers, scratch);
        let mut acc = 0u32;
        latch_off.push(0);
        for &h in headers.iter() {
            latch_cur.push(acc);
            acc = acc.saturating_add(get_u32(&latch_deg, u32_ix(h)).unwrap_or(0));
            latch_off.push(acc);
        }

        let mut latch_data = scratch_filled(total_back_edges, NONE, scratch);
        for &b in dom.rpo.iter() {
            for &to in dom.succs(b) {
                if dom.dominates(to, b) {
                    let slot = get_u32(&header_slot, u32_ix(to)).unwrap_or(NONE);
                    if let Some(cur) = latch_cur.get_mut(u32_ix(slot)) {
                        let pos = u32_ix(*cur);
                        *cur = cur.saturating_add(1);
                        set_at(&mut latch_data, pos, b);
                    }
                }
            }
        }

        Self { headers, latch_off, latch_data }
    }

    #[inline]
    fn latches(&self, header_idx: usize) -> &[u32] {
        csr_slice(&self.latch_off, &self.latch_data, header_idx)
    }

    /// Collects all blocks in the natural loop headed by `header` (union across all `latches`)
    /// into `body_blocks` in one backward DFS over deduplicated CSR `dom.preds`.
    fn collect_body<A: Allocator>(
        header: u32,
        latches: &[u32],
        dom: &CfgAnalysis<A>,
        in_loop: &mut [bool],
        remaining: &mut [u8],
        work: &mut GuardedVec<'_, u32>,
        body_blocks: &mut GuardedVec<'_, u32>,
    ) -> Result<(), BodyLimit> {
        body_blocks.clear();
        work.clear();
        // Charge on discovery, before queuing any predecessor scan. Even partial
        // walks consume budget, and body_blocks records every mark to clear.
        let mut discover = |b: u32| -> Result<bool, BodyLimit> {
            let i = u32_ix(b);
            let marked = in_loop.get_mut(i).ok_or(BodyLimit)?;
            if *marked {
                return Ok(false);
            }
            let budget = remaining.get_mut(i).ok_or(BodyLimit)?;
            *budget = budget.checked_sub(1).ok_or(BodyLimit)?;
            *marked = true;
            body_blocks.push(b);
            Ok(true)
        };
        discover(header)?;
        for &latch in latches {
            if discover(latch)? {
                work.push(latch);
            }
        }
        while let Some(cur) = work.pop() {
            for &p in dom.preds(cur) {
                if discover(p)? {
                    work.push(p);
                }
            }
        }
        Ok(())
    }
}

/// Loop transforms admit different sets of operations for motion and duplication.
pub(super) enum LoopPass {
    Licm,
    Nest,
}

impl LoopPass {
    #[inline]
    pub(super) const fn is_pure(self, op: Op) -> bool {
        match op {
            Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Add | Op::Sub | Op::Mul
            | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl
            | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::Icmp | Op::Fcmp | Op::Select | Op::Zext | Op::Sext
            | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd
            | Op::Fsub | Op::Fmul | Op::Fneg | Op::Fabs | Op::Fma | Op::PtrAdd | Op::SlotAddr => true,
            Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Sqrt
            | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::PtrAddr
            | Op::FuncAddr | Op::DataAddr | Op::Splat => matches!(self, Self::Licm),
            Op::Vconst | Op::Null | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin
            | Op::Umax | Op::Smin | Op::Smax | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev
            | Op::FptoUi | Op::FptoSi | Op::Fmuladd => matches!(self, Self::Nest),
            Op::Param | Op::Uninit | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::UaddOverflow
            | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
            // Exposing provenance and recovering it must stay ordered even for constant addresses.
            | Op::Expose | Op::FromExposed
            | Op::Frem | Op::Freeze | Op::Assume | Op::PtrWithAddr | Op::TlsAddr | Op::SlotLive
            | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
            | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Extract
            | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
            | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
            | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
            | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call
            | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress
            | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return
            | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
            | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
            | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
            | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => false,
        }
    }
}

/// Returns `true` if 64-bit value `v` encodes as a single AArch64 logical bitmask immediate
/// (e.g. `0x3fffff`, `0xffffffffff`, `0x00ff_ffff_ffff_ffff`, `0x0101_0101_0101_0101`).
#[inline]
fn is_a64_logical_imm64(v: u64) -> bool {
    if v == 0 || v == u64::MAX {
        return false;
    }
    for size in [2u32, 4, 8, 16, 32, 64] {
        let repeats = size == 64 || v == v.rotate_right(size);
        if !repeats {
            continue;
        }
        let mask = if size == 64 { u64::MAX } else { (1u64 << size) - 1 };
        let elem = v & mask;
        if elem == 0 || elem == mask {
            return false;
        }
        let shifted = ((elem << 1) | (elem >> (size - 1))) & mask;
        if (elem ^ shifted).count_ones() == 2 {
            return true;
        }
    }
    false
}

/// Returns `true` when 64-bit integer constant `v` requires 3 or 4 AArch64 `movz`/`movn`/`movk`
/// instructions to materialize (e.g. 64-bit hash primes like `0x9e37_79b1_85eb_ca87`), and is NOT
/// a cheap 1-instruction logical bitmask or 1–2 chunk constant.
#[inline]
fn is_expensive_wide_const(v: u64) -> bool {
    if v == 0 || v == u64::MAX || is_a64_logical_imm64(v) {
        return false;
    }
    let mut nz_chunks = 0u32;
    let mut nf_chunks = 0u32;
    for hw in 0..4u32 {
        let chunk = (v >> (hw * 16)) & 0xffff;
        if chunk != 0 {
            nz_chunks += 1;
        }
        if chunk != 0xffff {
            nf_chunks += 1;
        }
    }
    nz_chunks.min(nf_chunks) >= 3
}

/// Materializes Loop-Invariant Code Motion (LICM): physically hoists pure, flag-free loop-invariant
/// instructions out of natural loop bodies into the loop's single dominating `Jump` preheader,
/// and hoists multi-instruction 64-bit `Op::IconstWide` constants (>= 3 movk chunks) out of all
/// enclosing loops (including multi-back-edge loops) to the nearest dominating non-loop block.
///
/// Returns `(rewritten_func, hoisted_count)`.
pub fn hoist_loop_invariants<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<(Func<A>, u32), SimplifyError> {
    let blocks = view.blocks();
    let len = view.len();
    if blocks < 2 {
        return Ok((view.to_func_in(alloc), 0));
    }

    let arena = blaze_own::Erased::new(alloc);
    let scratch = arena.handle();
    let dom = CfgAnalysis::build(&view, alloc);
    let loops = HeaderGroupedLoops::build(blocks, &dom, scratch);
    if loops.headers.is_empty() {
        return Ok((view.to_func_in(alloc), 0));
    }

    let inst_block = super::dce::scratch_owners(&view, scratch);

    // `hoist_to[inst]` = target preheader block index, or `NONE`.
    let mut hoist_to = scratch_filled(len, NONE, scratch);
    let mut hoisted_by_preheader: GuardedVec<'_, GuardedVec<'_, usize>> = scratch_vec(blocks, scratch);
    for _ in 0..blocks {
        hoisted_by_preheader.push(scratch_vec(0, scratch));
    }
    let mut total_hoisted = 0u32;

    let mut in_loop = scratch_filled(blocks, false, scratch);
    let mut in_any_loop = Some(scratch_filled(blocks, false, scratch));
    let mut remaining = scratch_filled(blocks, MAX_BODY_VISITS, scratch);
    let mut work = scratch_vec(0, scratch);
    let mut body_blocks = scratch_vec(0, scratch);

    // 1. Collect each unique natural loop body ONCE (in outermost-first RPO order), marking
    //    `in_any_loop` and recording candidate `(preheader, body_range)` for valid single-preheader
    //    loops so Pass 2 never re-runs backward DFS.
    struct CandidateLoop {
        preheader: u32,
        body_start: usize,
        body_end: usize,
    }
    let mut cand_loops: GuardedVec<'_, CandidateLoop> = scratch_vec(0, scratch);
    let mut cand_bodies = scratch_vec(0, scratch);

    for (hi, &header) in loops.headers.iter().enumerate() {
        let latches = loops.latches(hi);
        if let Err(BodyLimit) = HeaderGroupedLoops::collect_body(
            header,
            latches,
            &dom,
            &mut in_loop,
            &mut remaining,
            &mut work,
            &mut body_blocks,
        ) {
            // A partial body proves neither invariance nor absence from all loops.
            in_any_loop = None;
            for &bb in body_blocks.iter() {
                set_at(&mut in_loop, u32_ix(bb), false);
            }
            work.clear();
            continue;
        }
        // Suspend replaces entry parameters on the next poll. Dominance alone cannot
        // prove a value derived from those parameters invariant across that edge.
        let mut suspends = false;
        for &bb in body_blocks.iter() {
            if let Some(membership) = &mut in_any_loop {
                set_at(membership, u32_ix(bb), true);
            }
            suspends |= view.op(view.terminator(Block(bb))) == Op::Suspend;
        }

        // Find unique outside preheader dominating `header` and ending in `Op::Jump`/`Op::Br`
        // (appearing before `header` in layout order so single-pass emission stays ordered).
        let mut outside_preds = 0u32;
        let mut preheader = NONE;
        for &p in dom.preds(header) {
            if !in_loop.get(u32_ix(p)).copied().unwrap_or(false) {
                outside_preds = outside_preds.saturating_add(1);
                preheader = p;
            }
        }
        let valid_preheader = outside_preds == 1
            && preheader != NONE
            && preheader < header
            && dom.dominates(preheader, header)
            && matches!(view.op(view.terminator(Block(preheader))), Op::Jump | Op::Br);

        if valid_preheader && !suspends {
            // Sort loop blocks in ascending RPO order: every pure SSA def inside the loop
            // strictly dominates its uses and therefore precedes them in RPO, enabling single-pass
            // transitive LICM hoisting without a fixed-point loop!
            body_blocks.sort_unstable_by_key(|&bb| dom.rpo_num(bb));
            let body_start = cand_bodies.len();
            with alloc = scratch { cand_bodies.extend_from_slice(body_blocks.as_slice()) };
            let body_end = cand_bodies.len();
            cand_loops.push(CandidateLoop { preheader, body_start, body_end });
        }

        for &bb in body_blocks.iter() {
            set_at(&mut in_loop, u32_ix(bb), false);
        }
    }

    // 2. Hoist expensive 3-4-chunk 64-bit `Op::IconstWide` constants out of ALL enclosing loops
    //    to the nearest dominating non-loop block (computed in one `O(B)` RPO pass).
    if let Some(in_any_loop) = in_any_loop.filter(|m| !m.first().copied().unwrap_or(true)) {
        let mut outer_non_loop = scratch_filled(blocks, NONE, scratch);
        for &b in dom.rpo.iter() {
            let bi = u32_ix(b);
            if !in_any_loop.get(bi).copied().unwrap_or(true) {
                set_at(&mut outer_non_loop, bi, b);
            } else if b != 0 {
                let d = dom.idom(b);
                if d != NONE {
                    let t = get_u32(&outer_non_loop, u32_ix(d)).unwrap_or(NONE);
                    set_at(&mut outer_non_loop, bi, t);
                }
            }
        }

        let ptr_bits = view.head.ptr_bits;
        for b in 1..blocks {
            if !in_any_loop.get(b).copied().unwrap_or(false) {
                continue;
            }
            let target = get_u32(&outer_non_loop, b).unwrap_or(NONE);
            if target == NONE {
                continue;
            }
            for inst in view.block(Block(usize_u32(b))) {
                if get_u32(&hoist_to, inst) != Some(NONE)
                    || view.op(inst) != Op::IconstWide
                    || !inst_flags_zero(&view, inst)
                {
                    continue;
                }
                let Some(ty) = inst_ty(&view, inst) else { continue };
                if !(ty.is_scalar()
                    && ty.is_int()
                    && ty.bits(ptr_bits) == 64
                    && ty.const_words() == 2)
                {
                    continue;
                }
                let Some(at) = get_u32(view.data, inst).map(u32_ix) else { continue };
                let Some(words) = view.extra.get(at..at.saturating_add(2)) else { continue };
                let v64 = super::trunc_u64(wide_value(words, 64));
                if is_expensive_wide_const(v64) {
                    set_at(&mut hoist_to, inst, target);
                    if let Some(list) = hoisted_by_preheader.get_mut(u32_ix(target)) {
                        list.push(inst);
                    }
                    total_hoisted = total_hoisted.saturating_add(1);
                }
            }
        }
    }

    // 3. Single-pass RPO transitive LICM hoisting per candidate natural loop (outermost first).
    for cand in cand_loops.iter() {
        let Some(loop_body) = cand_bodies.get(cand.body_start..cand.body_end) else {
            continue;
        };
        let preheader = cand.preheader;
        for &bb in loop_body {
            set_at(&mut in_loop, u32_ix(bb), true);
        }

        for &bb in loop_body {
            for inst in view.block(Block(bb)) {
                if get_u32(&hoist_to, inst) != Some(NONE) {
                    continue;
                }
                let op = view.op(inst);
                // Intrinsic purity depends on the declaration, unlike opcode-only loop transforms.
                let pure = LoopPass::Licm.is_pure(op)
                    || (op == Op::TargetIntrinsic && view.is_pure_target_intrinsic(inst));
                if !is_value_only_pure_call(&view, inst) && (!pure || !inst_flags_zero(&view, inst)) {
                    continue;
                }
                // Step 2 alone places wide i64 constants. Leave cheap masks and
                // constants without a proven non-loop destination in place.
                if op == Op::IconstWide {
                    let Some(ty) = inst_ty(&view, inst) else { continue };
                    if ty.is_scalar() && ty.is_int() && ty.bits(view.head.ptr_bits) == 64 && ty.const_words() == 2 {
                        continue;
                    }
                }
                let mut all_ok = true;
                // Check every operand, including the full argument list of calls and intrinsics.
                for_each_operand_use(&view, inst, |v| {
                    let vi = u32_ix(v);
                    let def_b = get_u32(&inst_block, vi).unwrap_or(NONE);
                    let defined_outside = def_b != NONE
                        && !in_loop.get(u32_ix(def_b)).copied().unwrap_or(true)
                        && dom.dominates(def_b, preheader);
                    let h_blk = get_u32(&hoist_to, vi).unwrap_or(NONE);
                    let already_hoisted_here = h_blk != NONE
                        && h_blk <= preheader
                        && dom.dominates(h_blk, preheader);
                    // Uninit may choose fresh bits on each dynamic use.
                    if (!defined_outside && !already_hoisted_here) || view.op(vi) == Op::Uninit {
                        all_ok = false;
                    }
                });
                if all_ok {
                    set_at(&mut hoist_to, inst, preheader);
                    if let Some(list) = hoisted_by_preheader.get_mut(u32_ix(preheader)) {
                        list.push(inst);
                    }
                    total_hoisted = total_hoisted.saturating_add(1);
                }
            }
        }

        for &bb in loop_body {
            set_at(&mut in_loop, u32_ix(bb), false);
        }
    }

    if total_hoisted == 0 {
        return Ok((view.to_func_in(alloc), 0));
    }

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

    let mut val_map = scratch_filled(len, NONE, scratch);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, scratch);

    for b in 0..blocks {
        func.block_starts.push(usize_u32(func.ops.len()));
        func.block_kinds.push(get_u8(view.block_kinds, b).unwrap_or(0));
        let range = view.block(Block(usize_u32(b)));
        let term = range.end.saturating_sub(1);

        for inst in range.start..term {
            if get_u32(&hoist_to, inst) != Some(NONE) {
                continue;
            }
            let mapped = copy_remapped_with_fixups(&view, inst, &val_map, None, &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
        }
        // Insert any instructions hoisted into this preheader right before its terminator.
        if let Some(hoisted) = hoisted_by_preheader.get(b) {
            for &h_inst in hoisted.iter() {
                let mapped = copy_remapped_with_fixups(&view, h_inst, &val_map, None, &mut func, &mut fixups);
                set_at(&mut val_map, h_inst, mapped);
            }
        }
        // Emit block terminator.
        let mapped = copy_remapped_with_fixups(&view, term, &val_map, None, &mut func, &mut fixups);
        set_at(&mut val_map, term, mapped);
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand during licm rewrite")?;
    crate::verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok((func, total_hoisted))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::hoist_loop_invariants;
    use crate::tests::must_ok_msg;
    use crate::{
        Block, BlockKind, Flags, IntCond, Op, Ty,
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Val},
        func::Conv,
        verify,
    };

    #[test]
    fn licm_hoists_only_invariant_pure_intrinsics() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let word = Param::of(Ty::I64);
        let sig = b.sig(Conv::C, Variadic::No, &[word, word], &[word]);
        b.set_signature(sig);
        let crc = b.intrinsic("llvm.x86.sse42.crc32.64.64", sig);
        let timer_sig = b.sig(Conv::C, Variadic::No, &[], &[word]);
        let timer = b.intrinsic("llvm.x86.rdtsc", timer_sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let seed = b.param(Ty::I64);
        let limit = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((header, &[zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let fixed = b.target_intrinsic(crc, &[seed, limit]);
        let varying = b.target_intrinsic(crc, &[fixed, i]);
        let ticks = b.target_intrinsic(timer, &[]);
        let result = b.binary(Op::Xor, Flags::NONE, varying, ticks);
        let next = b.binary(Op::Add, Flags::NONE, i, one);
        let again = b.icmp(IntCond::Ult, next, limit);
        b.br(Flags::NONE, again, (header, &[next]), (exit, &[result]));

        b.begin(exit);
        let out = b.param(Ty::I64);
        b.ret(&[out]);
        let func = must_ok_msg(b.finish_checked(), "intrinsic loop");
        let (hoisted, count) = must_ok_msg(hoist_loop_invariants(func.view(), TestHeap), "LICM");
        let view = hoisted.view();
        must_ok_msg(verify::verify_in(view, TestHeap), "valid hoisted loop");
        assert_eq!(count, 1);
        let occurrences = |block, id| {
            view.block(block)
                .filter(|&inst| view.op(inst) == Op::TargetIntrinsic && view.operands(inst).intrinsic() == id)
                .count()
        };
        assert_eq!(occurrences(entry, crc), 1);
        assert_eq!(occurrences(header, crc), 1);
        assert_eq!(occurrences(header, timer), 1);
    }

    #[test]
    fn licm_hoists_uitofp_out_of_loop() {
        let alloc = TestHeap;
        let func_licm = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::F64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let header = b.create_block(BlockKind::Normal);
            let body = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let n = b.param(Ty::I64);
            let count = b.param(Ty::I64);
            let zero_i = b.iconst(Ty::I64, 0);
            let zero_f = b.fconst(Ty::F64, u128::from(0.0f64.to_bits()));
            b.jump((header, &[zero_i, zero_f]));

            b.begin(header);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::F64);
            let cond = b.icmp(IntCond::Ult, i, count);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[acc]));

            b.begin(body);
            // Loop-invariant conversion `n as f64`: must be hoisted out of the loop!
            let scale = b.convert(Op::UitoFp, Flags::NONE, Ty::F64, n);
            let next_acc = b.binary(Op::Fadd, Flags::NONE, acc, scale);
            let one = b.iconst(Ty::I64, 1);
            let next_i = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((header, &[next_i, next_acc]));

            b.begin(exit);
            let out = b.param(Ty::F64);
            b.ret(&[out]);
            must_ok_msg(b.finish_checked(), "builds LICM uitofp loop")
        };

        let (hoisted_fn, hoisted_count) =
            must_ok_msg(hoist_loop_invariants(func_licm.view(), alloc), "LICM runs");
        assert!(hoisted_count >= 1, "expected loop-invariant UitoFp to be hoisted");
        must_ok_msg(verify(hoisted_fn.view()), "verified after LICM");
        let hv = hoisted_fn.view();
        // `UitoFp` must now live in entry block 0, not in the loop body!
        let uitofp_in_entry = hv.block(Block(0)).any(|i| hv.op(i) == Op::UitoFp);
        let uitofp_elsewhere = (1..hv.blocks())
            .any(|bi| hv.block(Block(u32::try_from(bi).unwrap_or(0))).any(|i| hv.op(i) == Op::UitoFp));
        assert!(uitofp_in_entry, "UitoFp should be hoisted into entry preheader");
        assert!(!uitofp_elsewhere, "no UitoFp should remain inside the loop");
        for (nv, cv) in [(7u128, 0u128), (7, 5), (1024, 3)] {
            let args = [Val::Int(nv), Val::Int(cv)];
            let before = must_ok_msg(eval::run_in(func_licm.view(), &args, 10_000, alloc), "eval before");
            let after = must_ok_msg(eval::run_in(hv, &args, 10_000, alloc), "eval after");
            assert_eq!(after, before);
        }
    }
}
