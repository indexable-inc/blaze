//! Loop-Invariant Code Motion (`licm`) over `blaze-lir`.
//!
//! Materializes LICM by hoisting pure, flag-free loop-invariant instructions out of natural loop
//! bodies into their unique dominating preheader, and hoisting expensive 3–4-chunk 64-bit
//! `Op::IconstWide` constants out of all enclosing loops to the nearest dominating non-loop block.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic, explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
    SimplifyError,
    dce::{NONE, filled, for_each_operand_use},
};
use crate::{
    Block, Flags, Func, Op, Ty, View,
    arith::wide_value,
    cfg::CfgAnalysis,
    op::{Field, Layout},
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
fn low_u64(v: u128) -> u64 {
    let b = v.to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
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
fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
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
    !sig.params
        .iter()
        .any(|p| crate::func::ParamKind::from_byte(p.kind) == Some(crate::func::ParamKind::Sret))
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

/// Unique natural loop headers (sorted outermost-first by ascending `rpo_num`) with their
/// deduplicated back-edge latches packed into flat CSR.
struct HeaderGroupedLoops<A: Allocator> {
    headers: Vec<u32, A>,
    latch_off: Vec<u32, A>,
    latch_data: Vec<u32, A>,
}

impl<A: Allocator + Copy> HeaderGroupedLoops<A> {
    fn build(blocks: usize, dom: &CfgAnalysis<A>, alloc: &A) -> Self {
        let mut latch_deg = filled(blocks, 0u32, alloc);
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

        let mut headers: Vec<u32, A> = Vec::new_in(*alloc);
        if total_back_edges == 0 {
            let mut latch_off: Vec<u32, A> = Vec::with_capacity_in(1, *alloc);
            latch_off.push(0);
            return Self { headers, latch_off, latch_data: Vec::new_in(*alloc) };
        }

        // Collect unique headers in ascending RPO order (outermost headers strictly before inner).
        let mut header_slot = filled(blocks, NONE, alloc);
        for &b in dom.rpo.iter() {
            let bi = u32_ix(b);
            if get_u32(&latch_deg, bi).unwrap_or(0) > 0 {
                set_at(&mut header_slot, bi, usize_u32(headers.len()));
                headers.push(b);
            }
        }

        let n_headers = headers.len();
        let mut latch_off: Vec<u32, A> = Vec::with_capacity_in(n_headers.saturating_add(1), *alloc);
        let mut latch_cur: Vec<u32, A> = Vec::with_capacity_in(n_headers, *alloc);
        let mut acc = 0u32;
        latch_off.push(0);
        for &h in headers.iter() {
            latch_cur.push(acc);
            acc = acc.saturating_add(get_u32(&latch_deg, u32_ix(h)).unwrap_or(0));
            latch_off.push(acc);
        }

        let mut latch_data = filled(total_back_edges, NONE, alloc);
        for &b in dom.rpo.iter() {
            for &to in dom.succs(b) {
                if dom.dominates(to, b) {
                    let slot = get_u32(&header_slot, u32_ix(to)).unwrap_or(NONE);
                    if slot != NONE
                        && let Some(cur) = latch_cur.get_mut(u32_ix(slot))
                    {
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
    fn collect_body(
        header: u32,
        latches: &[u32],
        dom: &CfgAnalysis<A>,
        in_loop: &mut [bool],
        work: &mut Vec<u32, A>,
        body_blocks: &mut Vec<u32, A>,
    ) {
        body_blocks.clear();
        work.clear();
        set_at(in_loop, u32_ix(header), true);
        body_blocks.push(header);
        for &latch in latches {
            let li = u32_ix(latch);
            if !in_loop.get(li).copied().unwrap_or(true) {
                set_at(in_loop, li, true);
                body_blocks.push(latch);
                work.push(latch);
            }
        }
        while let Some(cur) = work.pop() {
            for &p in dom.preds(cur) {
                let pi = u32_ix(p);
                if !in_loop.get(pi).copied().unwrap_or(true) {
                    set_at(in_loop, pi, true);
                    body_blocks.push(p);
                    work.push(p);
                }
            }
        }
    }
}

/// Returns `true` if `op` is a pure, trap-free arithmetic/logic op safe to hoist out of loops (LICM).
#[inline]
const fn is_licm_pure(op: Op) -> bool {
    matches!(
        op,
        Op::Iconst
            | Op::IconstWide
            | Op::Fconst
            | Op::FconstWide
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Umulhi
            | Op::Smulhi
            | Op::Neg
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Not
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Rotl
            | Op::Rotr
            | Op::Zext
            | Op::Sext
            | Op::Trunc
            | Op::UitoFp
            | Op::SitoFp
            | Op::Fpext
            | Op::Fptrunc
            | Op::Bitcast
            | Op::Fadd
            | Op::Fsub
            | Op::Fmul
            | Op::Icmp
            | Op::Fcmp
            | Op::Fdiv
            | Op::Fneg
            | Op::Fabs
            | Op::Sqrt
            | Op::Floor
            | Op::Ceil
            | Op::Ftrunc
            | Op::Nearest
            | Op::Fround
            | Op::FminNum
            | Op::FmaxNum
            | Op::Fminimum
            | Op::Fmaximum
            | Op::Fcopysign
            | Op::Fma
            | Op::Select
            | Op::FuncAddr
            | Op::DataAddr
            | Op::SlotAddr
            | Op::PtrAddr
            | Op::Expose
            | Op::FromExposed
            | Op::PtrAdd
            | Op::Splat
    )
}

#[derive(Clone, Copy)]
enum ValFixup {
    Data { dst_inst: usize, old_val: u32 },
    Extra { dst_extra: usize, old_val: u32 },
}

/// Copies one instruction from `view` into `func`, remapping all value operands through `val_map`.
/// Any operand whose defining block appears later in non-RPO layout order is recorded in `fixups`
/// and patched once all blocks have been emitted.
fn copy_inst_remapped<A: Allocator + Copy>(
    view: &View<'_>,
    inst: usize,
    val_map: &[u32],
    fixups: &mut Vec<ValFixup, A>,
    func: &mut Func<A>,
) -> u32 {
    let op = view.op(inst);
    let flags = get_u8(view.flags, inst).unwrap_or(0);
    let ty = view.tys.get(inst).copied().unwrap_or(0);
    let attrs = get_u32(view.attrs, inst).unwrap_or(0);
    let loc = get_u32(view.locs, inst).unwrap_or(0);
    let out_idx = usize_u32(func.ops.len());

    let data = match op.info().layout {
        Layout::None => 0,
        Layout::Data(Field::Value) => {
            let old = get_u32(view.data, inst).unwrap_or(0);
            let mapped = get_u32(val_map, u32_ix(old)).unwrap_or(NONE);
            if mapped == NONE {
                fixups.push(ValFixup::Data { dst_inst: u32_ix(out_idx), old_val: old });
                0
            } else {
                mapped
            }
        }
        Layout::Data(_) => get_u32(view.data, inst).unwrap_or(0),
        Layout::Extra(fields) => {
            let start = usize_u32(func.extra.len());
            let words = view.extra;
            let mut at = u32_ix(get_u32(view.data, inst).unwrap_or(0));
            let mut scrutinee = None;
            let mut push_val = |func: &mut Func<A>, old: u32| {
                let mapped = get_u32(val_map, u32_ix(old)).unwrap_or(NONE);
                if mapped == NONE {
                    let dst_extra = func.extra.len();
                    fixups.push(ValFixup::Extra { dst_extra, old_val: old });
                    func.extra.push(0);
                } else {
                    func.extra.push(mapped);
                }
            };
            for &field in fields {
                match field {
                    Field::Value => {
                        let w = get_u32(words, at).unwrap_or(0);
                        scrutinee = Some(w);
                        push_val(func, w);
                        at += 1;
                    }
                    Field::Block
                    | Field::Imm
                    | Field::Offset
                    | Field::IntCond
                    | Field::FloatCond
                    | Field::Rmw
                    | Field::Ref
                    | Field::Sig
                    | Field::Slot
                    | Field::Intrinsic
                    | Field::Asm => {
                        func.extra.push(get_u32(words, at).unwrap_or(0));
                        at += 1;
                    }
                    Field::Target => {
                        let block = get_u32(words, at).unwrap_or(0);
                        let n = u32_ix(get_u32(words, at + 1).unwrap_or(0));
                        func.extra.push(block);
                        func.extra.push(usize_u32(n));
                        for k in 0..n {
                            push_val(func, get_u32(words, at + 2 + k).unwrap_or(0));
                        }
                        at += 2 + n;
                    }
                    Field::Values => {
                        let n = u32_ix(get_u32(words, at).unwrap_or(0));
                        func.extra.push(usize_u32(n));
                        for k in 0..n {
                            push_val(func, get_u32(words, at + 1 + k).unwrap_or(0));
                        }
                        at += 1 + n;
                    }
                    Field::Blocks | Field::Mask => {
                        let n = u32_ix(get_u32(words, at).unwrap_or(0));
                        if let Some(slice) = words.get(at..at + 1 + n) {
                            func.extra.extend_from_slice(slice);
                        }
                        at += 1 + n;
                    }
                    Field::Const => {
                        let n = u32_ix(Ty(ty).const_words());
                        if let Some(slice) = words.get(at..at + n) {
                            func.extra.extend_from_slice(slice);
                        }
                        at += n;
                    }
                    Field::Cases => {
                        let width = scrutinee
                            .and_then(|it| view.tys.get(u32_ix(it)).copied())
                            .map_or(0, |t| u32_ix(Ty(t).const_words()));
                        let n = u32_ix(get_u32(words, at).unwrap_or(0));
                        func.extra.push(usize_u32(n));
                        at += 1;
                        for _ in 0..n {
                            if let Some(slice) = words.get(at..at + width) {
                                func.extra.extend_from_slice(slice);
                            }
                            at += width;
                            let block = get_u32(words, at).unwrap_or(0);
                            let argc = u32_ix(get_u32(words, at + 1).unwrap_or(0));
                            func.extra.push(block);
                            func.extra.push(usize_u32(argc));
                            for k in 0..argc {
                                push_val(func, get_u32(words, at + 2 + k).unwrap_or(0));
                            }
                            at += 2 + argc;
                        }
                    }
                }
            }
            start
        }
    };

    func.ops.push(op.to_byte());
    func.flags.push(flags);
    func.tys.push(ty);
    func.data.push(data);
    func.attrs.push(attrs);
    func.locs.push(loc);
    out_idx
}

fn apply_val_fixups<A: Allocator>(
    func: &mut Func<A>,
    val_map: &[u32],
    fixups: &[ValFixup],
) -> Result<(), SimplifyError> {
    for &fix in fixups {
        match fix {
            ValFixup::Data { dst_inst, old_val } => {
                let mapped = get_u32(val_map, u32_ix(old_val)).unwrap_or(NONE);
                if mapped == NONE {
                    return Err(SimplifyError::Refused {
                        inst: dst_inst,
                        what: "unmapped operand during licm rewrite",
                    });
                }
                set_at(&mut func.data, dst_inst, mapped);
            }
            ValFixup::Extra { dst_extra, old_val } => {
                let mapped = get_u32(val_map, u32_ix(old_val)).unwrap_or(NONE);
                if mapped == NONE {
                    return Err(SimplifyError::Refused {
                        inst: dst_extra,
                        what: "unmapped operand during licm rewrite",
                    });
                }
                set_at(&mut func.extra, dst_extra, mapped);
            }
        }
    }
    Ok(())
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

    let dom = CfgAnalysis::build(&view, alloc);
    let loops = HeaderGroupedLoops::build(blocks, &dom, &alloc);
    if loops.headers.is_empty() {
        return Ok((view.to_func_in(alloc), 0));
    }

    let mut inst_block = filled(len, 0u32, &alloc);
    for b in 0..blocks {
        let b_u32 = usize_u32(b);
        for inst in view.block(Block(b_u32)) {
            set_at(&mut inst_block, inst, b_u32);
        }
    }

    // `hoist_to[inst]` = target preheader block index, or `NONE`.
    let mut hoist_to = filled(len, NONE, &alloc);
    let mut hoisted_by_preheader: Vec<Vec<usize, A>, A> = Vec::with_capacity_in(blocks, alloc);
    for _ in 0..blocks {
        hoisted_by_preheader.push(Vec::new_in(alloc));
    }
    let mut total_hoisted = 0u32;

    let mut in_loop = filled(blocks, false, &alloc);
    let mut in_any_loop = filled(blocks, false, &alloc);
    let mut work: Vec<u32, A> = Vec::new_in(alloc);
    let mut body_blocks: Vec<u32, A> = Vec::new_in(alloc);

    // 1. Collect each unique natural loop body ONCE (in outermost-first RPO order), marking
    //    `in_any_loop` and recording candidate `(preheader, body_range)` for valid single-preheader
    //    loops so Pass 2 never re-runs backward DFS.
    struct CandidateLoop {
        preheader: u32,
        body_start: usize,
        body_end: usize,
    }
    let mut cand_loops: Vec<CandidateLoop, A> = Vec::new_in(alloc);
    let mut cand_bodies: Vec<u32, A> = Vec::new_in(alloc);

    for (hi, &header) in loops.headers.iter().enumerate() {
        let latches = loops.latches(hi);
        HeaderGroupedLoops::collect_body(
            header,
            latches,
            &dom,
            &mut in_loop,
            &mut work,
            &mut body_blocks,
        );
        for &bb in &body_blocks {
            set_at(&mut in_any_loop, u32_ix(bb), true);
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

        if valid_preheader {
            // Sort loop blocks in ascending RPO order: every pure SSA def inside the loop
            // strictly dominates its uses and therefore precedes them in RPO, enabling single-pass
            // transitive LICM hoisting without a fixed-point loop!
            body_blocks.sort_unstable_by_key(|&bb| dom.rpo_num(bb));
            let body_start = cand_bodies.len();
            cand_bodies.extend_from_slice(body_blocks.as_slice());
            let body_end = cand_bodies.len();
            cand_loops.push(CandidateLoop { preheader, body_start, body_end });
        }

        for &bb in &body_blocks {
            set_at(&mut in_loop, u32_ix(bb), false);
        }
    }

    // 2. Hoist expensive 3-4-chunk 64-bit `Op::IconstWide` constants out of ALL enclosing loops
    //    to the nearest dominating non-loop block (computed in one `O(B)` RPO pass).
    if !in_any_loop.first().copied().unwrap_or(true) {
        let mut outer_non_loop = filled(blocks, NONE, &alloc);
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
                let v64 = low_u64(wide_value(words, 64));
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
                let pure_call = is_value_only_pure_call(&view, inst);
                if !pure_call
                    && (op == Op::Param || !inst_flags_zero(&view, inst) || !is_licm_pure(op))
                {
                    continue;
                }
                // Step 2 already hoisted expensive 3-4-chunk 64-bit `IconstWide` constants out of
                // all enclosing loops; do not hoist cheap 1-2-inst logical masks (e.g. `MASK_7BYTES`)
                // which fold into immediates and would otherwise burn a live GPR across the loop.
                if op == Op::IconstWide
                    && let Some(ty) = inst_ty(&view, inst)
                    && ty.is_scalar()
                    && ty.is_int()
                    && ty.bits(view.head.ptr_bits) == 64
                    && ty.const_words() == 2
                    && let Some(at) = get_u32(view.data, inst).map(u32_ix)
                    && let Some(words) = view.extra.get(at..at.saturating_add(2))
                    && !is_expensive_wide_const(low_u64(wide_value(words, 64)))
                {
                    continue;
                }
                let mut all_ok = true;
                // "Are all operands invariant": `is_licm_pure` admits no terminator, so
                // `inst` has no edge args.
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
                    if !defined_outside && !already_hoisted_here {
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

    let mut val_map = filled(len, NONE, &alloc);
    let mut fixups: Vec<ValFixup, A> = Vec::new_in(alloc);

    for b in 0..blocks {
        func.block_starts.push(usize_u32(func.ops.len()));
        func.block_kinds.push(get_u8(view.block_kinds, b).unwrap_or(0));
        let range = view.block(Block(usize_u32(b)));
        let term = range.end.saturating_sub(1);

        for inst in range.start..term {
            if get_u32(&hoist_to, inst) != Some(NONE) {
                continue;
            }
            let mapped = copy_inst_remapped(&view, inst, &val_map, &mut fixups, &mut func);
            set_at(&mut val_map, inst, mapped);
        }
        // Insert any instructions hoisted into this preheader right before its terminator.
        if let Some(hoisted) = hoisted_by_preheader.get(b) {
            for &h_inst in hoisted.iter() {
                let mapped = copy_inst_remapped(&view, h_inst, &val_map, &mut fixups, &mut func);
                set_at(&mut val_map, h_inst, mapped);
            }
        }
        // Emit block terminator.
        let mapped = copy_inst_remapped(&view, term, &val_map, &mut fixups, &mut func);
        set_at(&mut val_map, term, mapped);
    }

    apply_val_fixups(&mut func, &val_map, &fixups)?;
    crate::verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok((func, total_hoisted))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::hoist_loop_invariants;
    use crate::{
        Block, BlockKind, Flags, IntCond, Op, Ty,
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Val},
        func::Conv,
        verify,
    };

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
            b.finish_checked().expect("builds LICM uitofp loop")
        };

        let (hoisted_fn, hoisted_count) =
            hoist_loop_invariants(func_licm.view(), alloc).expect("LICM runs");
        assert!(hoisted_count >= 1, "expected loop-invariant UitoFp to be hoisted");
        verify(hoisted_fn.view()).expect("verified after LICM");
        let hv = hoisted_fn.view();
        // `UitoFp` must now live in entry block 0, not in the loop body!
        let uitofp_in_entry = hv.block(Block(0)).any(|i| hv.op(i) == Op::UitoFp);
        let uitofp_elsewhere = (1..hv.blocks())
            .any(|bi| hv.block(Block(u32::try_from(bi).unwrap_or(0))).any(|i| hv.op(i) == Op::UitoFp));
        assert!(uitofp_in_entry, "UitoFp should be hoisted into entry preheader");
        assert!(!uitofp_elsewhere, "no UitoFp should remain inside the loop");
        for (nv, cv) in [(7u128, 0u128), (7, 5), (1024, 3)] {
            let args = [Val::Int(nv), Val::Int(cv)];
            let before = eval::run_in(func_licm.view(), &args, 10_000, alloc).expect("eval before");
            let after = eval::run_in(hv, &args, 10_000, alloc).expect("eval after");
            assert_eq!(after, before);
        }
    }
}
