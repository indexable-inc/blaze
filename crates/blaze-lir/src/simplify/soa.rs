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
    counted::{CfgInfo, read_header_edge},
    decode::{IntMode::ZeroIndex, disjoint_field},
    SimplifyError,
    dce::{
        EmitVal, Item, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, dead, each, filled,
        map_data_val, push_emit_val,
        push_iconst_at, push_inst_at,
    },
    at, idx_or_zero as to_idx, set_at, to_u32,
};
use crate::{
    Block, BlockKind, Flags, Func, Op, Ty, View,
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

/// A natural loop with a zero-based unit-step induction variable.
struct CountedLoop {
    iv_inst: u32,
    header: u32,
    latch: u32,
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
    // PtrAdd sign-extends its operand. Rebuilding a narrow IV or constant
    // as an unsigned i64 would change negative displacements.
    if Ty(*view.tys.get(to_idx(val))?) != Ty::I64 {
        return None;
    }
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
                if let Some(c) = ZeroIndex.const_u64(view, vi) {
                    let ci = i64::try_from(c).ok()?;
                    with alloc = wave_alloc { vals.push((0, ci)) };
                    continue;
                }
                // Column addresses are rebuilt from a zero-extended IV in i64.
                // Extending a narrow calculation could hide a wrap or sign change.
                if Ty(at(view.tys, vi)) != Ty::I64 {
                    return None;
                }
                let op = view.op(vi);
                if op == Op::Zext && at(view.data, vi) == iv_inst {
                    with alloc = wave_alloc { vals.push((1, 0)) };
                    continue;
                }
                let combine = if op == Op::Mul {
                    IvFrame::CombineMul
                } else if op == Op::Add {
                    IvFrame::CombineAdd
                } else if op == Op::Sub {
                    IvFrame::CombineSub
                } else if op == Op::Or {
                    IvFrame::CombineOr
                } else if op == Op::Shl {
                    let idx = to_idx(at(view.data, vi));
                    let shift = ZeroIndex.const_u64(view, to_idx(at(view.extra, idx + 1)))?;
                    if shift >= 63 {
                        return None;
                    }
                    IvFrame::CombineShl(1u64 << shift)
                } else {
                    return None;
                };
                let idx = to_idx(at(view.data, vi));
                let (l, r) = (at(view.extra, idx), at(view.extra, idx + 1));
                with alloc = wave_alloc { frames.push(combine) };
                if op != Op::Shl {
                    with alloc = wave_alloc { frames.push(IvFrame::Eval { val: r, depth: depth + 1 }) };
                }
                with alloc = wave_alloc { frames.push(IvFrame::Eval { val: l, depth: depth + 1 }) };
            }
            IvFrame::CombineMul => {
                let (sr, cr) = vals.pop()?;
                let (sl, cl) = vals.pop()?;
                if sr == 0 && cr >= 0 {
                    let factor = u64::try_from(cr).ok()?;
                    with alloc = wave_alloc { vals.push((sl.checked_mul(factor)?, cl.checked_mul(cr)?)) };
                } else if sl == 0 && cl >= 0 {
                    let factor = u64::try_from(cl).ok()?;
                    with alloc = wave_alloc { vals.push((sr.checked_mul(factor)?, cr.checked_mul(cl)?)) };
                } else {
                    return None;
                }
            }
            IvFrame::CombineShl(factor) => {
                let (sl, cl) = vals.pop()?;
                with alloc = wave_alloc { vals.push((sl.checked_mul(factor)?, cl.checked_mul(i64::try_from(factor).ok()?)?)) };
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
                let (stride, offset, field) = if sr == 0 {
                    (sl, cl, cr)
                } else if sl == 0 {
                    (sr, cr, cl)
                } else {
                    return None;
                };
                let offset_bits = u64::from_ne_bytes(offset.to_ne_bytes());
                if !disjoint_field(stride, offset_bits, u64::try_from(field).ok()?) {
                    return None;
                }
                with alloc = wave_alloc { vals.push((stride, offset.checked_add(field)?)) };
            }
        }
    }

    vals.pop()
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;
    use crate::{
        IntCond,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{Conv, SlotKind},
    };

    #[test]
    fn column_stride_must_not_unwrap_a_wrapped_index() {
        for (start, columns) in [(0u128, 1), (1u128 << 60, 0)] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(32, 3, SlotKind::Named);
            let [entry, body, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let base = b.slot_addr(slot);
            let init = b.iconst(Ty::I64, start);
            let bound = b.iconst(Ty::I64, start + 1);
            let one = b.iconst(Ty::I64, 1);
            let four = b.iconst(Ty::I64, 4);
            let eight = b.iconst(Ty::I64, 8);
            b.jump((body, &[init]));
            b.begin(body);
            let i = b.param(Ty::I64);
            // Both initial offsets are 8, but (1 << 60) * 8 is not 0.
            let row = b.binary(Op::Shl, Flags::NONE, i, four);
            let off = b.binary(Op::Or, Flags::NONE, row, eight);
            let p = b.ptr_add(Flags::NONE, base, off);
            b.store(Flags::NONE, one, p, 0, MemAttrs::aligned(3));
            let value = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let next = b.binary(Op::Add, Flags::NONE, i, one);
            let again = b.icmp(IntCond::Ult, next, bound);
            b.br(Flags::NONE, again, (body, &[next]), (exit, &[]));
            b.begin(exit);
            b.ret(&[value]);
            let func = b.finish_checked().unwrap();
            let result = rewrite_local_aos_to_soa(func.view(), TestHeap).unwrap();
            assert_eq!(result.stats.columns_created, columns);
        }
    }

    #[test]
    fn or_checks_both_the_stride_and_existing_offset() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let i = b.param(Ty::I64);
        let stride = b.iconst(Ty::I64, 24);
        let two = b.iconst(Ty::I64, 2);
        let four = b.iconst(Ty::I64, 4);
        let eight = b.iconst(Ty::I64, 8);
        let scaled = b.binary(Op::Mul, Flags::NONE, i, stride);
        let base = b.binary(Op::Add, Flags::NONE, scaled, two);
        let good = b.binary(Op::Or, Flags::NONE, four, base);
        let repeated = b.binary(Op::Or, Flags::NONE, base, two);
        let overlap = b.binary(Op::Or, Flags::NONE, base, eight);
        b.ret(&[good]);
        let func = b.finish_checked().unwrap();
        let index = |v| decompose_iv_int(&func.view(), v, i.0, 0, TestHeap);
        assert_eq!(index(good.0), Some((24, 6)));
        assert_eq!(index(repeated.0), None);
        assert_eq!(index(overlap.0), None);
    }
}

/// Require a unique latch and entry edge, including their argument lists.
fn find_counted_loops<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgInfo<A>,
    alloc: A,
) -> Vec<CountedLoop, A> {
    let mut loops = Vec::new_in(alloc);
    let mut latches = Vec::new_in(alloc);
    for &header in &cfg.graph.rpo {
        if header == 0 || view.block_kind(Block(header)) != BlockKind::Normal {
            continue;
        }
        let params = view.params(Block(header));
        if params.is_empty() {
            continue;
        }
        let Some(pre) = cfg.loop_entries(header, &mut latches) else { continue };
        let &[latch] = latches.as_slice() else { continue };
        let Some((initial, _)) = read_header_edge(view, pre, header, params.len(), alloc) else { continue };
        let Some((back, _)) = read_header_edge(view, latch, header, params.len(), alloc) else { continue };
        for ((param, &init), &step) in params.zip(initial.iter()).zip(back.iter()) {
            let Some(&ty) = view.tys.get(param) else { break };
            let ty = Ty(ty);
            if (ty != Ty::I64 && ty != Ty::I32) || ZeroIndex.const_u64(view, to_idx(init)) != Some(0) {
                continue;
            }
            let next = to_idx(step);
            if view.op(next) != Op::Add {
                continue;
            }
            let mut operands = view.operands(next);
            let (a, b) = (operands.value().0, operands.value().0);
            let iv_inst = to_u32(param);
            if (a == iv_inst && ZeroIndex.const_u64(view, to_idx(b)) == Some(1))
                || (b == iv_inst && ZeroIndex.const_u64(view, to_idx(a)) == Some(1))
            {
                loops.push(CountedLoop { iv_inst, header, latch });
                break;
            }
        }
    }
    loops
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
    push_inst_at(func, op, flags, ty, idx, 0, loc)
}

/// Cap access alignment at the actual column alignment, which accounts
/// for both the new element stride and the slot's alignment.
fn column_mem_attr<A: Allocator>(
    view: &View<'_>,
    orig_attr: u32,
    max_align: u8,
    func: &mut Func<A>,
) -> Option<u32> {
    let Some(row) = orig_attr.checked_sub(1) else {
        return Some(0);
    };
    let rec = *view.mem_attrs.get(to_idx(row))?;
    if rec.align <= max_align {
        return Some(orig_attr);
    }
    let mut capped = rec;
    capped.align = max_align;
    if capped == MemAttrsRec::default() {
        return Some(0);
    }
    func.mem_attrs.push(capped);
    u32::try_from(func.mem_attrs.len()).ok()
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

    // Bound whole-function scans and candidate comparisons by input work.
    // Exhaustion leaves the current candidate untouched, never partly split.
    let mut scans_left = 16usize;
    let mut match_work = len.saturating_mul(64);

    let mut cur = view.to_func_in(alloc);
    let mut total = SoaStats::default();
    let slot_count = view.slots.len();

    'slots: for slot_idx in 0..slot_count {
        let v = cur.view();
        let Some(&slot_rec) = v.slots.get(slot_idx) else {
            continue;
        };
        let slot_kind = crate::func::SlotKind::from_byte(slot_rec.kind);
        if !matches!(slot_kind, Some(crate::func::SlotKind::Temp | crate::func::SlotKind::Named)) {
            continue;
        }
        let slot_size = u64::from(slot_rec.size);
        if slot_size < 32 || (v.head.ptr_bits == 32 && slot_size > u64::from(u32::MAX >> 1)) {
            continue;
        }
        let slot_id = to_u32(slot_idx);
        let v_len = v.len();

        let Some(remaining) = scans_left.checked_sub(1) else { break };
        scans_left = remaining;
        let cfg = CfgInfo::build(&v, alloc);
        if !cfg.graph.dom_settled {
            break;
        }
        let v_loops = find_counted_loops(&v, &cfg, alloc);
        if v_loops.is_empty() {
            break;
        }

        // Reject slots with explicit lifetime markers (`SlotLive`/`SlotDead`) so lifetime
        // semantics never drift, and seed all `Op::SlotAddr(slot_id)` instructions.
        let mut derived = filled(v_len, false, &alloc);
        let mut has_slot_addr = false;
        for inst in 0..v_len {
            if v.data.get(inst) != Some(&slot_id) {
                continue;
            }
            let op = v.op(inst);
            if matches!(op, Op::SlotLive | Op::SlotDead) {
                continue 'slots;
            }
            if op == Op::SlotAddr {
                set_at(&mut derived, inst, true);
                has_slot_addr = true;
            }
        }
        if !has_slot_addr {
            continue;
        }

        // Fixed-point propagation of `Op::PtrAdd` derived from `slot_id`.
        for round in 0..=MAX_ADDR_DEPTH {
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
            if round == MAX_ADDR_DEPTH {
                continue 'slots;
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
                let o = i32::from_ne_bytes(at(v.extra, idx + 2).to_ne_bytes());
                let t = Ty(at(v.tys, to_idx(val)));
                (p, o, t)
            } else {
                let p = at(v.extra, idx);
                let o = i32::from_ne_bytes(at(v.extra, idx + 1).to_ne_bytes());
                let t = Ty(at(v.tys, inst));
                (p, o, t)
            };

            let Some(f_size) = scalar_field_bytes(access_ty, v.head.ptr_bits) else {
                slot_ok = false;
                break;
            };

            let Some(&blk) = cfg.inst_block.get(inst) else { continue 'slots };
            let mut matched: Option<(u32, u64, u32)> = None;
            for lp in v_loops.iter().rev() {
                let Some(remaining) = match_work.checked_sub(1) else { break 'slots };
                match_work = remaining;
                // A skipped access could first execute after iv * stride
                // wrapped to a valid slot offset. Starting at zero and
                // accessing on every backedge forces an out-of-slot access
                // at slot_size / stride before any such wrap.
                if !cfg.dominates(lp.header, blk) || !cfg.dominates(blk, lp.latch) {
                    continue;
                }
                let Some((scale, total_off)) =
                    decompose_local_slot_ptr(&v, mem_ptr, mem_off, slot_id, lp.iv_inst, alloc)
                else {
                    continue;
                };
                if scale < 16 || slot_size % scale != 0 || slot_size / scale < 2 {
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
                let Some(remaining) = match_work.checked_sub(1) else { break 'slots };
                match_work = remaining;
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
        // A unit step does not prove a trip bound. An out-of-slot cold
        // store may be the first fault, even if the loop also touches a
        // hot field later. Require an earlier retained access to this row.
        let mut checked_row = filled(v.blocks(), NONE, &alloc);
        for acc in accesses.iter() {
            let Some(&blk) = cfg.inst_block.get(acc.inst) else { continue 'slots };
            let Some(field) = fields.get(acc.field_idx) else { continue 'slots };
            let block = to_idx(blk);
            if field.loaded {
                set_at(&mut checked_row, block, acc.iv_inst);
            } else if at(&checked_row, block) != acc.iv_inst {
                continue 'slots;
            }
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
            let Ok(align) = u8::try_from(f.size.trailing_zeros()) else {
                sizes_ok = false;
                break;
            };
            let align_log2 = align.min(slot_rec.align);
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
                    let addr = push_inst_at(&mut func, Op::SlotAddr, Flags::NONE, Ty::PTR, cs, 0, 0);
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
                    EmitVal::New(push_inst_at(&mut func, Op::Zext, Flags::NONE, Ty::I64, zext_data, 0, loc))
                };

                let byte_off = if field.size == 1 {
                    iv64
                } else if field.size.is_power_of_two() {
                    let shift = u64::from(field.size.trailing_zeros());
                    let k_sh = push_iconst_at(64, &mut func, Ty::I64, shift, loc);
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
                    let k_sz = push_iconst_at(64, &mut func, Ty::I64, u64::from(field.size), loc);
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
                let Some((&attr, &(_, align))) = v.attrs.get(inst).zip(col_sizes.get(to_idx(col_idx))) else {
                    return Err(SimplifyError::Refused { inst, what: "invalid local SoA column" });
                };
                let mem_attr = column_mem_attr(&v, attr, align, &mut func)
                    .ok_or(SimplifyError::Refused { inst, what: "invalid local SoA memory attribute" })?;
                if acc.is_store {
                    let old_val = at(v.extra, to_idx(at(v.data, inst)));
                    let st_at = to_u32(func.extra.len());
                    push_emit_val(&mut func, EmitVal::resolve(&val_map, old_val), &mut fixups);
                    func.extra.push(col_ptr);
                    func.extra.push(0);
                    let new_st = push_inst_at(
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
                    let new_ld = push_inst_at(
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
