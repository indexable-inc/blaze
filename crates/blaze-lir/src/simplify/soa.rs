//! Compiler-Driven Local Non-Escaping `AoS -> SoA` Layout Transformation (`blaze_lir::soa`).
//!
//! Analyzes counted loops streaming over a local non-escaping stack slot containing an
//! Array-of-Structs (`slot + iv * stride + field_off`), splits hot (loaded) fields into contiguous
//! Structure-of-Arrays column slots with unit-stride accesses (unlocking 4x SIMD vectorization),
//! and elides write-only cold field stores while preserving the function's external ABI.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit
//! allocator (`blaze_own::Vec<T, A>`) only.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
    SimplifyError,
    dce::{
        EmitVal, Item, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, dead, each, filled,
        map_data_val, push_emit_val,
    },
};
use crate::{
    Block, BlockKind, Flags, Func, IntCond, Op, Ty, View,
    arith::{iconst_value, wide_value},
    func::MemAttrsRec,
};

/// Maximum recursion depth for affine address matching (Rule 18: bounded progress).
const MAX_ADDR_DEPTH: u32 = 8;

/// Telemetry returned by [`rewrite_local_aos_to_soa`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct SoaStats {
    /// Number of strided AoS `Op::Load` instructions rewritten into contiguous column loads.
    pub loads_rewritten: u32,
    /// Number of contiguous SoA column slots created.
    pub columns_created: u32,
    /// Exact integer percentage of memory bandwidth saved by dropping cold fields.
    pub bandwidth_saved_pct: u32,
}

/// Output of [`rewrite_local_aos_to_soa`].
#[derive(Debug)]
pub struct SoaOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: SoaStats,
}

/// A counted natural loop with unit-step induction variable `iv_inst`.
struct CountedLoop<A: Allocator> {
    iv_inst: u32,
    blocks: Vec<u32, A>,
}

#[inline]
fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(0)
}

#[inline]
fn to_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn trunc_u32(v: u64) -> u32 {
    let b = v.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[inline]
fn at<T: Copy + Default>(s: &[T], i: usize) -> T {
    s.get(i).copied().unwrap_or_default()
}

#[inline]
fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

#[inline]
fn const_u64(view: &View<'_>, inst: usize) -> Option<u64> {
    let ty = Ty(at(view.tys, inst));
    if !ty.is_scalar() || !ty.is_int() || ty.bits(64) > 64 {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    let v = match view.op(inst) {
        Op::Iconst => iconst_value(at(view.data, inst), width),
        Op::IconstWide => {
            let idx = to_idx(at(view.data, inst));
            let words = view.extra.get(idx..idx + to_idx(ty.const_words()))?;
            wide_value(words, width)
        }
        _ => return None,
    };
    u64::try_from(v).ok()
}

enum IvFrame {
    Eval { val: u32, depth: u32 },
    CombineMul,
    CombineShl(u64),
    CombineAdd,
    CombineSub,
    CombineOr,
}

/// Decomposes an integer expression into `(iv_scale, const_offset)` representing
/// `iv_inst * iv_scale + const_offset`, bounded by `MAX_ADDR_DEPTH`.
fn decompose_iv_int<A: Allocator + Copy>(
    view: &View<'_>,
    val: u32,
    iv_inst: u32,
    start_depth: u32,
    alloc: A,
) -> Option<(u64, i64)> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut frames = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(16) },
        move |v: blaze_own::cap::Vec<IvFrame>| with alloc = wave_alloc { v.free() },
    );
    let mut vals = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(16) },
        move |v: blaze_own::cap::Vec<(u64, i64)>| with alloc = wave_alloc { v.free() },
    );
    with alloc = wave_alloc { frames.push(IvFrame::Eval { val, depth: start_depth }) };

    while let Some(frame) = frames.pop() {
        match frame {
            IvFrame::Eval { val: cur, depth } => {
                if depth >= MAX_ADDR_DEPTH {
                    return None;
                }
                if cur == iv_inst {
                    with alloc = wave_alloc { vals.push((1, 0)) };
                    continue;
                }
                let vi = to_idx(cur);
                if let Some(c) = const_u64(view, vi) {
                    let ci = i64::try_from(c).ok()?;
                    with alloc = wave_alloc { vals.push((0, ci)) };
                    continue;
                }
                match view.op(vi) {
                    Op::Zext | Op::Sext => {
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: at(view.data, vi), depth: depth + 1 }) };
                    }
                    Op::Mul => {
                        let idx = to_idx(at(view.data, vi));
                        let (l, r) = (at(view.extra, idx), at(view.extra, idx + 1));
                        with alloc = wave_alloc { frames.push(IvFrame::CombineMul) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: r, depth: depth + 1 }) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: l, depth: depth + 1 }) };
                    }
                    Op::Shl => {
                        let idx = to_idx(at(view.data, vi));
                        let (l, r) = (at(view.extra, idx), at(view.extra, idx + 1));
                        let shift = const_u64(view, to_idx(r))?;
                        if shift >= 63 {
                            return None;
                        }
                        with alloc = wave_alloc { frames.push(IvFrame::CombineShl(1u64 << shift)) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: l, depth: depth + 1 }) };
                    }
                    Op::Add => {
                        let idx = to_idx(at(view.data, vi));
                        let (l, r) = (at(view.extra, idx), at(view.extra, idx + 1));
                        with alloc = wave_alloc { frames.push(IvFrame::CombineAdd) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: r, depth: depth + 1 }) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: l, depth: depth + 1 }) };
                    }
                    Op::Sub => {
                        let idx = to_idx(at(view.data, vi));
                        let (l, r) = (at(view.extra, idx), at(view.extra, idx + 1));
                        with alloc = wave_alloc { frames.push(IvFrame::CombineSub) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: r, depth: depth + 1 }) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: l, depth: depth + 1 }) };
                    }
                    Op::Or => {
                        // Canonicalized disjoint-bit add: `Or(iv * 2^k, field_off)` where `0 <= field_off < 2^k`.
                        let idx = to_idx(at(view.data, vi));
                        let (l, r) = (at(view.extra, idx), at(view.extra, idx + 1));
                        with alloc = wave_alloc { frames.push(IvFrame::CombineOr) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: r, depth: depth + 1 }) };
                        with alloc = wave_alloc { frames.push(IvFrame::Eval { val: l, depth: depth + 1 }) };
                    }
                    _ => return None,
                }
            }
            IvFrame::CombineMul => {
                let (sr, cr) = vals.pop()?;
                let (sl, cl) = vals.pop()?;
                if sr == 0 && cr >= 0 {
                    let factor = cr.cast_unsigned();
                    with alloc = wave_alloc { vals.push((sl.checked_mul(factor)?, cl.checked_mul(cr)?)) };
                } else if sl == 0 && cl >= 0 {
                    let factor = cl.cast_unsigned();
                    with alloc = wave_alloc { vals.push((sr.checked_mul(factor)?, cr.checked_mul(cl)?)) };
                } else {
                    return None;
                }
            }
            IvFrame::CombineShl(factor) => {
                let (sl, cl) = vals.pop()?;
                with alloc = wave_alloc { vals.push((sl.checked_mul(factor)?, cl.checked_mul(factor.cast_signed())?)) };
            }
            IvFrame::CombineAdd => {
                let (sr, cr) = vals.pop()?;
                let (sl, cl) = vals.pop()?;
                with alloc = wave_alloc { vals.push((sl.checked_add(sr)?, cl.checked_add(cr)?)) };
            }
            IvFrame::CombineSub => {
                let (sr, cr) = vals.pop()?;
                let (sl, cl) = vals.pop()?;
                if sr != 0 {
                    return None;
                }
                with alloc = wave_alloc { vals.push((sl, cl.checked_sub(cr)?)) };
            }
            IvFrame::CombineOr => {
                let (sr, cr) = vals.pop()?;
                let (sl, cl) = vals.pop()?;
                if sl > 0 && sl.is_power_of_two() && cl == 0 && sr == 0 && cr >= 0 && cr.cast_unsigned() < sl {
                    with alloc = wave_alloc { vals.push((sl, cr)) };
                } else if sr > 0 && sr.is_power_of_two() && cr == 0 && sl == 0 && cl >= 0 && cl.cast_unsigned() < sr {
                    with alloc = wave_alloc { vals.push((sr, cl)) };
                } else {
                    return None;
                }
            }
        }
    }

    vals.pop()
}

/// Finds all counted natural loops in `view` with a unit-step (`+1`) induction variable.
fn find_counted_loops<A: Allocator + Copy>(
    view: &View<'_>,
    inst_block: &[u32],
    alloc: &A,
) -> Vec<CountedLoop<A>, A> {
    let wave_allocator = blaze_own::Erased::new(*alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let mut loops: Vec<CountedLoop<A>, A> = Vec::new_in(*alloc);
    if blocks < 2 {
        return loops;
    }

    let mut preds: Vec<Vec<u32, A>, A> = Vec::with_capacity_in(blocks, *alloc);
    for _ in 0..blocks {
        preds.push(Vec::new_in(*alloc));
    }
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        let term = view.terminator(Block(b_u32));
        each(view, term, |item| {
            if let Item::Edge(edge) = item {
                let tb = to_idx(edge.block);
                if let Some(p) = preds.get_mut(tb)
                    && p.scan_for(&b_u32).is_none()
                {
                    p.push(b_u32);
                }
            }
        });
    }

    let mut in_loop = filled(blocks, false, alloc);
    for h in 1..blocks {
        let header = to_u32(h);
        if view.block_kind(Block(header)) != BlockKind::Normal {
            continue;
        }
        let mut latches = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
        );
        let mut pre_count = 0u32;
        for &p in preds.get(h).map(Vec::as_slice).unwrap_or(&[]) {
            if p >= header {
                with alloc = wave_alloc { latches.push(p) };
            } else {
                pre_count += 1;
            }
        }
        if latches.len() != 1 || pre_count != 1 {
            continue;
        }
        let latch = latches[0];
        let h_params = view.params(Block(header));
        if h_params.is_empty() {
            continue;
        }

        // Collect all blocks in this natural loop via backward walk from `latch` stopping at `header`.
        let mut loop_blocks: Vec<u32, A> = Vec::new_in(*alloc);
        let mut work = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
        );
        set_at(&mut in_loop, h, true);
        loop_blocks.push(header);
        if latch != header {
            set_at(&mut in_loop, to_idx(latch), true);
            loop_blocks.push(latch);
            with alloc = wave_alloc { work.push(latch) };
        }
        let mut malformed = false;
        while let Some(cur) = work.pop() {
            for &p in preds.get(to_idx(cur)).map(Vec::as_slice).unwrap_or(&[]) {
                if p < header {
                    malformed = true;
                    break;
                }
                if !at(&in_loop, to_idx(p)) {
                    set_at(&mut in_loop, to_idx(p), true);
                    loop_blocks.push(p);
                    with alloc = wave_alloc { work.push(p) };
                }
            }
            if malformed {
                break;
            }
        }

        // Find the backedge argument list passed from `latch` to `header`.
        let latch_term = view.terminator(Block(latch));
        let mut back_args_start: Option<usize> = None;
        each(view, latch_term, |item| {
            if let Item::Edge(edge) = item
                && edge.block == header
                && let Some((start, argc)) = edge.args
                && argc == h_params.len()
            {
                back_args_start = Some(start);
            }
        });

        let mut found_iv: Option<u32> = None;
        if !malformed
            && let Some(b_start) = back_args_start
        {
            // Find a header parameter `iv` incremented by 1 (`iv_next = Add(iv, 1)`) and
            // tested against a loop-invariant bound in a loop exit `Br`.
            for pos in 0..h_params.len() {
                let p_idx = h_params.start + pos;
                let p_inst = to_u32(p_idx);
                let p_ty = Ty(at(view.tys, p_idx));
                if p_ty != Ty::I64 && p_ty != Ty::I32 {
                    continue;
                }
                let back_v = at(view.extra, b_start + pos);
                let bi = to_idx(back_v);
                if view.op(bi) != Op::Add || !at(&in_loop, to_idx(at(inst_block, bi))) {
                    continue;
                }
                let aat = to_idx(at(view.data, bi));
                let (al, ar) = (at(view.extra, aat), at(view.extra, aat + 1));
                let step1 = (al == p_inst && const_u64(view, to_idx(ar)) == Some(1))
                    || (ar == p_inst && const_u64(view, to_idx(al)) == Some(1));
                if !step1 {
                    continue;
                }
                // Check that either `header` or `latch` branches on an `Icmp` comparing `p_inst`
                // or `back_v` with a loop-invariant bound.
                let check_br_exit = |blk: u32| -> bool {
                    let t = view.terminator(Block(blk));
                    if view.op(t) != Op::Br {
                        return false;
                    }
                    let cond = to_idx(at(view.extra, to_idx(at(view.data, t))));
                    if view.op(cond) != Op::Icmp {
                        return false;
                    }
                    let cat = to_idx(at(view.data, cond));
                    let Some(cc) = IntCond::from_word(at(view.extra, cat)) else {
                        return false;
                    };
                    if !matches!(
                        cc,
                        IntCond::Ult
                            | IntCond::Ule
                            | IntCond::Slt
                            | IntCond::Sle
                            | IntCond::Ne
                            | IntCond::Eq
                            | IntCond::Ugt
                            | IntCond::Uge
                            | IntCond::Sgt
                            | IntCond::Sge
                    ) {
                        return false;
                    }
                    let (cl, cr) = (at(view.extra, cat + 1), at(view.extra, cat + 2));
                    let lhs_iv = cl == p_inst || cl == back_v;
                    let rhs_iv = cr == p_inst || cr == back_v;
                    (lhs_iv && !at(&in_loop, to_idx(at(inst_block, to_idx(cr)))))
                        || (rhs_iv && !at(&in_loop, to_idx(at(inst_block, to_idx(cl)))))
                };
                if check_br_exit(header) || check_br_exit(latch) {
                    found_iv = Some(p_inst);
                    break;
                }
            }
        }

        // Clear `in_loop` marks before next header.
        for &lb in &loop_blocks {
            set_at(&mut in_loop, to_idx(lb), false);
        }

        if let Some(iv_inst) = found_iv {
            loop_blocks.sort_unstable();
            loops.push(CountedLoop { iv_inst, blocks: loop_blocks });
        }
    }
    loops
}

fn push_inst<A: Allocator>(
    func: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    data: u32,
    attr: u32,
    loc: u32,
) -> u32 {
    let idx = to_u32(func.ops.len());
    func.ops.push(op.to_byte());
    func.flags.push(flags.0);
    func.tys.push(ty.0);
    func.data.push(data);
    func.attrs.push(attr);
    func.locs.push(loc);
    idx
}

fn push_iconst<A: Allocator>(func: &mut Func<A>, ty: Ty, val: u64, loc: u32) -> u32 {
    let bits = ty.bits(64);
    if bits < 32 {
        let masked = trunc_u32(val & ((1u64 << bits) - 1));
        push_inst(func, Op::Iconst, Flags::NONE, ty, masked, 0, loc)
    } else if bits == 32 {
        push_inst(func, Op::Iconst, Flags::NONE, ty, trunc_u32(val), 0, loc)
    } else if let Ok(v32) = i32::try_from(val.cast_signed()) {
        push_inst(func, Op::Iconst, Flags::NONE, ty, v32.cast_unsigned(), 0, loc)
    } else {
        let idx = to_u32(func.extra.len());
        func.extra.push(trunc_u32(val));
        func.extra.push(trunc_u32(val >> 32));
        push_inst(func, Op::IconstWide, Flags::NONE, ty, idx, 0, loc)
    }
}

fn push_bin_emit<A: Allocator>(
    func: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    a: EmitVal,
    b: EmitVal,
    loc: u32,
    fixups: &mut Vec<ValFixup, A>,
) -> u32 {
    let idx = to_u32(func.extra.len());
    push_emit_val(func, a, fixups);
    push_emit_val(func, b, fixups);
    push_inst(func, op, flags, ty, idx, 0, loc)
}

/// Computes a safe `mem_attrs` index for a contiguous column load of element size `field_size`:
/// never promises stricter alignment than `field_size` (for example, when an offset-0 AoS load had
/// 64-byte struct alignment, the split `i64` column is aligned to at most 8 bytes).
fn column_mem_attr<A: Allocator>(
    view: &View<'_>,
    orig_attr: u32,
    field_size: u32,
    func: &mut Func<A>,
) -> u32 {
    let Some(row) = orig_attr.checked_sub(1) else {
        return 0;
    };
    let Some(&rec) = view.mem_attrs.get(to_idx(row)) else {
        return 0;
    };
    let max_align = u8::try_from(field_size.trailing_zeros().min(63)).unwrap_or(63);
    if rec.align <= max_align {
        return orig_attr;
    }
    let mut capped = rec;
    capped.align = max_align;
    if capped == MemAttrsRec::default() {
        return 0;
    }
    func.mem_attrs.push(capped);
    to_u32(func.mem_attrs.len())
}

/// One matched strided AoS load or store into a local non-escaping stack slot.
#[derive(Clone, Copy, Debug)]
struct LocalAosAccess {
    inst: usize,
    iv_inst: u32,
    field_idx: usize,
    is_store: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LocalFieldSpec {
    offset: u32,
    size: u32,
    ty: Ty,
    loaded: bool,
}

/// Decomposes a pointer expression + memory offset relative to any `Op::SlotAddr(slot_id)` root.
fn decompose_local_slot_ptr<A: Allocator + Copy>(
    view: &View<'_>,
    ptr_val: u32,
    extra_off: i32,
    slot_id: u32,
    iv_inst: u32,
    alloc: A,
) -> Option<(u64, i64)> {
    let mut cur = ptr_val;
    let mut scale = 0u64;
    let mut off = i64::from(extra_off);
    for depth in 0..MAX_ADDR_DEPTH {
        let pi = to_idx(cur);
        if view.op(pi) == Op::SlotAddr && at(view.data, pi) == slot_id {
            return Some((scale, off));
        }
        if view.op(pi) != Op::PtrAdd {
            return None;
        }
        let idx = to_idx(at(view.data, pi));
        let base = at(view.extra, idx);
        let by = at(view.extra, idx + 1);
        let (s_by, c_by) = decompose_iv_int(view, by, iv_inst, depth + 1, alloc)?;
        scale = scale.checked_add(s_by)?;
        off = off.checked_add(c_by)?;
        cur = base;
    }
    None
}

#[inline]
fn scalar_field_bytes(ty: Ty, ptr_bits: u32) -> Option<u32> {
    if !ty.is_scalar() {
        return None;
    }
    let bits = ty.bits(ptr_bits);
    match bits {
        8 | 16 | 32 | 64 => Some(bits / 8),
        _ => None,
    }
}

/// ABI-preserving intra-procedural `AoS -> SoA` transformation for local non-escaping stack
/// buffers (`Op::SlotAddr`, including buffers freshly promoted from heap by
/// [`super::escape::promote_heap_to_stack`]).
///
/// For each eligible local AoS `SlotRec` accessed solely via non-volatile strided `Load`/`Store`
/// instructions (`slot + iv * stride + field_off`) inside counted natural loops:
/// - Splits every **hot** (loaded) field into its own contiguous column `SlotRec` (`elem_count * field_size` bytes),
/// - Rewrites every hot load/store to unit-stride `col_slot + iv * field_size` (unlocking 4x SIMD auto-vectorization),
/// - Drops **cold** (write-only, never-loaded) field stores completely,
/// - Keeps the function's signature and external ABI 100% unchanged!
pub fn rewrite_local_aos_to_soa<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<SoaOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    if blocks < 2 || len == 0 || view.slots.is_empty() {
        return Ok(SoaOutput { func: view.to_func_in(alloc), stats: SoaStats::default() });
    }

    let mut inst_block = filled(len, 0u32, &alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        for inst in view.block(Block(b_u32)) {
            set_at(&mut inst_block, inst, b_u32);
        }
    }

    let loops = find_counted_loops(&view, &inst_block, &alloc);
    if loops.is_empty() {
        return Ok(SoaOutput { func: view.to_func_in(alloc), stats: SoaStats::default() });
    }

    let mut cur = view.to_func_in(alloc);
    let mut total = SoaStats::default();
    let slot_count = view.slots.len();

    for slot_idx in 0..slot_count {
        let v = cur.view();
        let Some(&slot_rec) = v.slots.get(slot_idx) else {
            continue;
        };
        let slot_kind = crate::func::SlotKind::from_byte(slot_rec.kind);
        if !matches!(slot_kind, Some(crate::func::SlotKind::Temp | crate::func::SlotKind::Named)) {
            continue;
        }
        let slot_size = u64::from(slot_rec.size);
        if slot_size < 32 {
            continue;
        }
        let slot_id = to_u32(slot_idx);
        let v_len = v.len();

        // Recompute block map & loops on `v` when prior slots were rewritten.
        let mut v_inst_block = filled(v_len, 0u32, &alloc);
        for b in 0..v.blocks() {
            let b_u32 = to_u32(b);
            for inst in v.block(Block(b_u32)) {
                set_at(&mut v_inst_block, inst, b_u32);
            }
        }
        let v_loops = find_counted_loops(&v, &v_inst_block, &alloc);
        if v_loops.is_empty() {
            break;
        }

        // Reject slots with explicit lifetime markers (`SlotLive`/`SlotDead`) so lifetime
        // semantics never drift, and seed all `Op::SlotAddr(slot_id)` instructions.
        let mut derived = filled(v_len, false, &alloc);
        let mut has_slot_addr = false;
        let mut has_lifetime = false;
        for inst in 0..v_len {
            match v.op(inst) {
                Op::SlotAddr if at(v.data, inst) == slot_id => {
                    set_at(&mut derived, inst, true);
                    has_slot_addr = true;
                }
                Op::SlotLive | Op::SlotDead if at(v.data, inst) == slot_id => {
                    has_lifetime = true;
                    break;
                }
                _ => {}
            }
        }
        if !has_slot_addr || has_lifetime {
            continue;
        }

        // Fixed-point propagation of `Op::PtrAdd` derived from `slot_id`.
        for _ in 0..=v_len {
            let mut changed = false;
            for inst in 0..v_len {
                if v.op(inst) == Op::PtrAdd && !at(&derived, inst) {
                    let base = at(v.extra, to_idx(at(v.data, inst)));
                    if at(&derived, to_idx(base)) {
                        set_at(&mut derived, inst, true);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Audit every use of every derived pointer: must be ONLY `PtrAdd` (as base) or
        // non-volatile `Load`/`Store` (as address, NEVER stored value!) inside a counted loop
        // with one consistent `struct_stride >= 16` dividing `slot_size`.
        let mut stride: Option<u64> = None;
        let mut fields = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<LocalFieldSpec>| with alloc = wave_alloc { v.free() },
        );
        let mut accesses = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<LocalAosAccess>| with alloc = wave_alloc { v.free() },
        );
        let mut slot_ok = true;

        for inst in 0..v_len {
            let mut uses_derived = false;
            let mut edge_uses_derived = false;
            each(&v, inst, |item| match item {
                Item::Value(val) => {
                    if at(&derived, to_idx(val)) {
                        uses_derived = true;
                    }
                }
                Item::Edge(edge) => {
                    if let Some((start, argc)) = edge.args {
                        for k in 0..argc {
                            if at(&derived, to_idx(at(v.extra, start + k))) {
                                edge_uses_derived = true;
                            }
                        }
                    }
                }
            });
            if edge_uses_derived {
                slot_ok = false;
                break;
            }
            if !uses_derived {
                continue;
            }

            let op = v.op(inst);
            if op == Op::PtrAdd {
                let idx = to_idx(at(v.data, inst));
                let (base, by) = (at(v.extra, idx), at(v.extra, idx + 1));
                if at(&derived, to_idx(base)) && !at(&derived, to_idx(by)) {
                    continue;
                }
                slot_ok = false;
                break;
            }

            if !matches!(op, Op::Load | Op::Store)
                || Flags(at(v.flags, inst)).contains(Flags::VOLATILE)
            {
                slot_ok = false;
                break;
            }

            let is_store = op == Op::Store;
            let idx = to_idx(at(v.data, inst));
            let (mem_ptr, mem_off, access_ty) = if is_store {
                let val = at(v.extra, idx);
                if at(&derived, to_idx(val)) {
                    // Pointer to local slot escapes as a stored value!
                    slot_ok = false;
                    break;
                }
                let p = at(v.extra, idx + 1);
                let o = at(v.extra, idx + 2).cast_signed();
                let t = Ty(at(v.tys, to_idx(val)));
                (p, o, t)
            } else {
                let p = at(v.extra, idx);
                let o = at(v.extra, idx + 1).cast_signed();
                let t = Ty(at(v.tys, inst));
                (p, o, t)
            };

            let Some(f_size) = scalar_field_bytes(access_ty, v.head.ptr_bits) else {
                slot_ok = false;
                break;
            };

            let blk = at(&v_inst_block, inst);
            let mut matched: Option<(u32, u64, u32)> = None;
            for lp in v_loops.iter().rev() {
                if lp.blocks.binary_search(&blk).is_err() {
                    continue;
                }
                let Some((scale, total_off)) =
                    decompose_local_slot_ptr(&v, mem_ptr, mem_off, slot_id, lp.iv_inst, alloc)
                else {
                    continue;
                };
                if scale < 16 || !slot_size.is_multiple_of(scale) || slot_size / scale < 2 {
                    continue;
                }
                if total_off < 0 {
                    continue;
                }
                let Ok(off_u32) = u32::try_from(total_off) else {
                    continue;
                };
                if u64::from(off_u32).saturating_add(u64::from(f_size)) > scale {
                    continue;
                }
                matched = Some((lp.iv_inst, scale, off_u32));
                break;
            }

            let Some((iv_inst, scale, off_u32)) = matched else {
                slot_ok = false;
                break;
            };
            match stride {
                None => stride = Some(scale),
                Some(prev) if prev == scale => {}
                Some(_) => {
                    slot_ok = false;
                    break;
                }
            }

            // Record or match `(off_u32, f_size, access_ty)`, refusing any partial overlap or
            // type punning at the same offset!
            let mut fidx_found: Option<usize> = None;
            let f_end = off_u32.saturating_add(f_size);
            for (fi, f) in fields.iter_mut().enumerate() {
                let g_end = f.offset.saturating_add(f.size);
                if f.offset == off_u32 && f.size == f_size && f.ty == access_ty {
                    if !is_store {
                        f.loaded = true;
                    }
                    fidx_found = Some(fi);
                    break;
                }
                if off_u32 < g_end && f.offset < f_end {
                    slot_ok = false;
                    break;
                }
            }
            if !slot_ok {
                break;
            }
            let field_idx = if let Some(fi) = fidx_found {
                fi
            } else {
                let fi = fields.len();
                with alloc = wave_alloc { fields.push(LocalFieldSpec {
                    offset: off_u32,
                    size: f_size,
                    ty: access_ty,
                    loaded: !is_store,
                }) };
                fi
            };
            with alloc = wave_alloc { accesses.push(LocalAosAccess { inst, iv_inst, field_idx, is_store }) };
        }

        if !slot_ok {
            continue;
        }
        let Some(struct_stride) = stride else {
            continue;
        };
        let Ok(elem_count) = u32::try_from(slot_size / struct_stride) else {
            continue;
        };

        // Partition fields into hot (loaded at least once) vs cold (never loaded -> stores elided).
        let mut field_to_col = filled(fields.len(), NONE, &alloc);
        let mut hot_fields = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<LocalFieldSpec>| with alloc = wave_alloc { v.free() },
        );
        let mut hot_bytes = 0u64;
        for (fi, &f) in fields.iter().enumerate() {
            if f.loaded {
                set_at(&mut field_to_col, fi, to_u32(hot_fields.len()));
                with alloc = wave_alloc { hot_fields.push(f) };
                hot_bytes = hot_bytes.saturating_add(u64::from(f.size));
            }
        }
        if hot_fields.is_empty() {
            continue;
        }
        // Only rewrite if we strictly turn strided accesses into narrower contiguous columns.
        let max_field_size = hot_fields.iter().map(|f| u64::from(f.size)).max().unwrap_or(0);
        if struct_stride <= max_field_size {
            continue;
        }

        // Verify column sizes fit `u32` before mutating.
        let mut col_sizes = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(hot_fields.len()) },
            move |v: blaze_own::cap::Vec<(u32, u8)>| with alloc = wave_alloc { v.free() },
        );
        let mut sizes_ok = true;
        for f in hot_fields.iter() {
            let Some(col_bytes) = elem_count.checked_mul(f.size) else {
                sizes_ok = false;
                break;
            };
            let align_log2 = u8::try_from(f.size.trailing_zeros().min(u32::from(slot_rec.align)))
                .unwrap_or(0);
            with alloc = wave_alloc { col_sizes.push((col_bytes, align_log2)) };
        }
        if !sizes_ok {
            continue;
        }

        // Map each access instruction to its index in `accesses`.
        let mut access_map = filled(v_len, NONE, &alloc);
        for (ai, acc) in accesses.iter().enumerate() {
            set_at(&mut access_map, acc.inst, to_u32(ai));
        }

        // Rebuild `Func` allocating `K = hot_fields.len()` contiguous column `SlotRec`s and
        // rewriting every hot load/store to unit-stride `col_slot_k + iv * field_size` while
        // eliding dead stores to cold-only fields!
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

        let first_col_slot = to_u32(func.slots.len());
        for &(col_bytes, align_log2) in col_sizes.iter() {
            func.slots.push(crate::func::SlotRec {
                size: col_bytes,
                align: align_log2,
                kind: slot_rec.kind,
                pad: [0; 2],
            });
        }

        let mut val_map = filled(v_len, NONE, &alloc);
        let mut fixups: Vec<ValFixup, A> = Vec::new_in(alloc);
        let mut col_bases = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(hot_fields.len()) },
            move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
        );
        let mut loads_here = 0u32;

        for b in 0..v.blocks() {
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(at(v.block_kinds, b));
            let range = v.block(Block(to_u32(b)));
            let params_end = v.params(Block(to_u32(b))).end;

            for inst in range.start..params_end {
                let mapped = copy_remapped_with_fixups(&v, inst, &val_map, None, &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }

            // Emit column `Op::SlotAddr` bases once at the top of entry block `0` after its params.
            if b == 0 {
                for k in 0..hot_fields.len() {
                    let cs = first_col_slot.saturating_add(to_u32(k));
                    let addr = push_inst(&mut func, Op::SlotAddr, Flags::NONE, Ty::PTR, cs, 0, 0);
                    with alloc = wave_alloc { col_bases.push(addr) };
                }
            }

            for inst in params_end..range.end {
                let ai = at(&access_map, inst);
                if ai == NONE {
                    let mapped =
                        copy_remapped_with_fixups(&v, inst, &val_map, None, &mut func, &mut fixups);
                    set_at(&mut val_map, inst, mapped);
                    continue;
                }
                let Some(&acc) = accesses.get(to_idx(ai)) else {
                    return Err(SimplifyError::Refused { inst, what: "invalid local SoA access" });
                };
                let col_idx = at(&field_to_col, acc.field_idx);
                if col_idx == NONE {
                    // Cold-only (never-loaded) field store: elide completely!
                    continue;
                }
                let Some(&field) = fields.get(acc.field_idx) else {
                    return Err(SimplifyError::Refused { inst, what: "invalid local SoA field" });
                };
                let col_base = at(&col_bases, to_idx(col_idx));
                let loc = at(v.locs, inst);

                let iv_ty = Ty(at(v.tys, to_idx(acc.iv_inst)));
                let iv64 = if iv_ty == Ty::I64 {
                    EmitVal::resolve(&val_map, acc.iv_inst)
                } else {
                    let zext_data = map_data_val(func.ops.len(), &val_map, acc.iv_inst, &mut fixups);
                    EmitVal::New(push_inst(&mut func, Op::Zext, Flags::NONE, Ty::I64, zext_data, 0, loc))
                };

                let byte_off = if field.size == 1 {
                    iv64
                } else if field.size.is_power_of_two() {
                    let shift = u64::from(field.size.trailing_zeros());
                    let k_sh = push_iconst(&mut func, Ty::I64, shift, loc);
                    EmitVal::New(push_bin_emit(
                        &mut func,
                        Op::Shl,
                        Flags::NONE,
                        Ty::I64,
                        iv64,
                        EmitVal::New(k_sh),
                        loc,
                        &mut fixups,
                    ))
                } else {
                    let k_sz = push_iconst(&mut func, Ty::I64, u64::from(field.size), loc);
                    EmitVal::New(push_bin_emit(
                        &mut func,
                        Op::Mul,
                        Flags::NONE,
                        Ty::I64,
                        iv64,
                        EmitVal::New(k_sz),
                        loc,
                        &mut fixups,
                    ))
                };

                let col_ptr = push_bin_emit(
                    &mut func,
                    Op::PtrAdd,
                    Flags::NONE,
                    Ty::PTR,
                    EmitVal::New(col_base),
                    byte_off,
                    loc,
                    &mut fixups,
                );
                let mem_attr = column_mem_attr(&v, at(v.attrs, inst), field.size, &mut func);
                if acc.is_store {
                    let old_val = at(v.extra, to_idx(at(v.data, inst)));
                    let st_at = to_u32(func.extra.len());
                    push_emit_val(&mut func, EmitVal::resolve(&val_map, old_val), &mut fixups);
                    func.extra.push(col_ptr);
                    func.extra.push(0);
                    let new_st = push_inst(
                        &mut func,
                        Op::Store,
                        Flags(at(v.flags, inst)),
                        Ty::NONE,
                        st_at,
                        mem_attr,
                        loc,
                    );
                    set_at(&mut val_map, inst, new_st);
                } else {
                    let ld_at = to_u32(func.extra.len());
                    func.extra.push(col_ptr);
                    func.extra.push(0);
                    let new_ld = push_inst(
                        &mut func,
                        Op::Load,
                        Flags(at(v.flags, inst)),
                        field.ty,
                        ld_at,
                        mem_attr,
                        loc,
                    );
                    set_at(&mut val_map, inst, new_ld);
                    loads_here = loads_here.saturating_add(1);
                }
            }
        }

        apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in rewrite_local_aos_to_soa")?;
        let cleaned = dead(func.view(), alloc)?;
        crate::verify::verify_in(cleaned.view(), cleaned.allocator())
            .map_err(SimplifyError::Verify)?;

        let saved_pct = u32::try_from(
            struct_stride.saturating_sub(hot_bytes.min(struct_stride)) * 100 / struct_stride,
        )
        .unwrap_or(0);
        total.loads_rewritten = total.loads_rewritten.saturating_add(loads_here);
        total.columns_created = total.columns_created.saturating_add(to_u32(hot_fields.len()));
        total.bandwidth_saved_pct = total.bandwidth_saved_pct.max(saved_pct);
        cur = cleaned;
    }

    Ok(SoaOutput { func: cur, stats: total })
}
