//! Cross-Suspend Coroutine Frame Graph Coloring & Sync-Completion Fast Path
//! (`blaze_lir::coro_opt`).
//!
//! Computes exact per-`Op::Suspend` liveness across the CFG + dominator tree via
//! [`pack_coroutine_frame_colored`]:
//! - An SSA value (non-void, non-entry-parameter, non-rematerializable constant) is live across
//!   suspend `s` iff its definition dominates `s`'s block and some use of it is reachable from
//!   `s`'s resume or cancel target without re-entering its defining block.
//! - Constructs the exact spill-slot interference graph between cross-suspend values matching
//!   [`crate::coroutine`]'s spill-at-def / reload-at-first-use lowering: edge `(u, v)` whenever
//!   both share a defining block, one is live-out of the other's defining block (which strictly
//!   subsumes simultaneous liveness across any `Op::Suspend`), or one is spilled in a block
//!   before the other's first reload in that block.
//! - Greedily packs non-conflicting values into overlapping byte ranges ordered by descending
//!   `(align, size)` then ascending instruction index (deterministic, Rule 25), reporting both
//!   `naive_bytes` and `colored_bytes`.
//! - Computes `can_sync_complete`: whether an entry-to-`Op::Return` path exists that visits
//!   zero `Op::Suspend` instructions (enabling a zero-frame-write synchronous fast path).
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;
use core::cmp::Reverse;

use blaze_own::Vec;

use super::{
    SimplifyError,
    dce::{NONE, filled, for_each_use},
};
use crate::{Block, Op, Ty, View, cfg::CfgAnalysis, ty::Form};

/// Telemetry from [`pack_coroutine_frame_colored`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct CoroFrameStats {
    pub saved_values: u32,
    pub naive_bytes: u32,
    pub colored_bytes: u32,
    pub can_sync_complete: bool,
}

/// Frame slot assignment for one cross-suspend SSA value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CoroFrameSlot {
    pub inst: u32,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

/// Graph-colored coroutine frame layout produced by [`pack_coroutine_frame_colored`].
#[derive(Debug)]
pub struct CoroFramePlan<A: Allocator> {
    pub slots: Vec<CoroFrameSlot, A>,
    pub total_bytes: u32,
    pub total_align: u32,
    pub stats: CoroFrameStats,
}

#[inline]
fn to_idx(x: u32) -> usize {
    usize::try_from(x).unwrap_or(usize::MAX)
}

#[inline]
fn to_u32(x: usize) -> u32 {
    u32::try_from(x).unwrap_or(u32::MAX)
}

#[inline]
fn at_u32(slice: &[u32], idx: usize) -> u32 {
    slice.get(idx).copied().unwrap_or(0)
}

#[inline]
fn at_u32_or(slice: &[u32], idx: usize, default: u32) -> u32 {
    slice.get(idx).copied().unwrap_or(default)
}

#[inline]
fn at_u16(slice: &[u16], idx: usize) -> u16 {
    slice.get(idx).copied().unwrap_or(0)
}

#[inline]
fn at_bool(slice: &[bool], idx: usize) -> bool {
    slice.get(idx).copied().unwrap_or(false)
}

#[inline]
fn at_pair(slice: &[(u32, u32)], idx: usize) -> (u32, u32) {
    slice.get(idx).copied().unwrap_or((0, 0))
}

#[inline]
fn set_at<T>(slice: &mut [T], idx: usize, val: T) {
    if let Some(slot) = slice.get_mut(idx) {
        *slot = val;
    }
}

#[inline]
fn align_up(offset: u64, align: u32) -> u64 {
    let a = u64::from(align.max(1));
    (offset + a - 1) & !(a - 1)
}

#[inline]
fn is_rematerializable(op: Op) -> bool {
    matches!(
        op,
        Op::Iconst
            | Op::IconstWide
            | Op::Fconst
            | Op::FconstWide
            | Op::Vconst
            | Op::Null
            | Op::Uninit
            | Op::FuncAddr
            | Op::DataAddr
    )
}

/// Size and byte alignment for spilling a cross-suspend value of `ty`.
#[inline]
fn spill_size_align(ty: Ty, ptr_bits: u32) -> Option<(u32, u32)> {
    if ty == Ty::I1 {
        return Some((1, 1));
    }
    match ty.form() {
        Form::Scalar | Form::Vector => {
            let bits = ty.bits(ptr_bits);
            if bits == 0 || bits % 8 != 0 {
                return None;
            }
            let size = bits / 8;
            let align = size.next_power_of_two().min(16);
            Some((size, align))
        }
        Form::Scalable | Form::Compound => None,
    }
}

/// Block where SSA value `v` is defined (`Invoke`/`InvokeIndirect`/`AsmBr` define at their normal
/// target block's head).
#[inline]
fn def_block_of(view: &View<'_>, block_of: &[u32], v: usize) -> u32 {
    let op = view.op(v);
    if matches!(op, Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
        let at = to_idx(at_u32(view.data, v));
        if op == Op::AsmBr {
            at_u32(view.extra, at + 1)
        } else {
            at_u32(view.extra, at + 2)
        }
    } else {
        at_u32(block_of, v)
    }
}

/// Computes blocks reachable from `roots`, optionally forbidding entry into `blocked`.
fn reachable_from<A: Allocator + Copy>(
    dom: &CfgAnalysis<A>,
    roots: &[u32],
    blocked: u32,
    alloc: &A,
) -> Vec<bool, A> {
    let wave_allocator = blaze_own::Erased::new(*alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = dom.blocks;
    let mut seen = filled(blocks, false, alloc);
    let mut work = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for &r in roots {
        let ri = to_idx(r);
        if r != blocked && ri < blocks && !at_bool(&seen, ri) {
            set_at(&mut seen, ri, true);
            with alloc = wave_alloc { work.push(r) };
        }
    }
    while let Some(b) = work.pop() {
        for &s in dom.succs(b) {
            let si = to_idx(s);
            if s != blocked && si < blocks && !at_bool(&seen, si) {
                set_at(&mut seen, si, true);
                with alloc = wave_alloc { work.push(s) };
            }
        }
    }
    seen
}

/// Whether `op`'s cross-suspend spill is emitted at the head of its defining block (before any
/// non-param instruction in that block) rather than immediately after the instruction itself.
#[inline]
fn is_head_spilled(op: Op) -> bool {
    matches!(op, Op::Param | Op::Invoke | Op::InvokeIndirect | Op::AsmBr)
}

/// Records a symmetric interference edge between saved-value ordinals `a` and `b`.
#[inline]
fn set_conflict(conflicts: &mut [u64], rw: usize, a: usize, b: usize) {
    if a == b {
        return;
    }
    if let Some(w) = conflicts.get_mut(a * rw + b / 64) {
        *w |= 1u64 << (b % 64);
    }
    if let Some(w) = conflicts.get_mut(b * rw + a / 64) {
        *w |= 1u64 << (a % 64);
    }
}

/// Shared exact spill-slot interference coloring engine for a set of cross-suspend SSA values
/// `saved_insts`.
///
/// Models the exact store/load positions emitted by [`crate::coroutine`]:
/// - A saved value `u` is spilled once at its definition point (`head` of `def_block(u)` for
///   `Param`/`Invoke`/`InvokeIndirect`/`AsmBr`, else immediately after `u`) and is always live-out
///   of `def_block(u)`.
/// - `u` is reloaded once per non-defining block `b != def_block(u)` that uses `u`, immediately
///   before the FIRST instruction in `b` that uses `u`.
///
/// Therefore two distinct saved values `u` and `v` interfere iff:
/// 1. `def_block(u) == def_block(v)` (both live-out of their defining block when spilled), OR
/// 2. `u` is live-out of `def_block(v)` (reaches a non-def-block use without re-entering
///    `def_block(u)`), OR
/// 3. `u` has its first use in `b = def_block(v)` AFTER `v`'s spill point (`v` is head-spilled in
///    `b`, or `v_inst < first_use_inst(u, b)`), OR symmetrically with `u` and `v` swapped.
///
/// This strictly subsumes simultaneous liveness across any `Op::Suspend` AND prevents clobbering
/// between def and first reload across branches or within a block, while still allowing sequential
/// suspend phases (e.g. `v1 = v0 + k` where `fetch(v0)` precedes `spill(v1)`) to share one slot.
#[expect(
    clippy::too_many_arguments,
    reason = "frame coloring engine takes disjoint read-only IR/CFG slices and prefix parameters"
)]
fn color_saved_values<A: Allocator + Copy>(
    view: &View<'_>,
    dom: &CfgAnalysis<A>,
    block_of: &[u32],
    saved_insts: &[u32],
    prefix_bytes: u32,
    prefix_align: u32,
    can_sync_complete: bool,
    alloc: A,
) -> Result<CoroFramePlan<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    if prefix_align != 0 && !prefix_align.is_power_of_two() {
        return Err(SimplifyError::Refused {
            inst: 0,
            what: "coroutine prefix alignment is not a power of two",
        });
    }
    let base_align = prefix_align.max(1);
    let blocks = view.blocks();
    let len = view.len();

    let mut unique_saved = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(saved_insts.len()) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut saved_ord = filled(len, NONE, &alloc);
    for &inst in saved_insts {
        let inst_idx = to_idx(inst);
        if inst_idx >= len {
            return Err(SimplifyError::Refused {
                inst: inst_idx,
                what: "saved coroutine value index out of bounds",
            });
        }
        if at_u32(&saved_ord, inst_idx) == NONE {
            set_at(&mut saved_ord, inst_idx, to_u32(unique_saved.len()));
            with alloc = wave_alloc { unique_saved.push(inst) };
        }
    }

    let n = unique_saved.len();
    if n == 0 {
        let total = u32::try_from(align_up(u64::from(prefix_bytes), base_align)).map_err(|_| {
            SimplifyError::Refused { inst: 0, what: "coroutine frame size overflows u32" }
        })?;
        return Ok(CoroFramePlan {
            slots: Vec::new_in(alloc),
            total_bytes: total,
            total_align: base_align,
            stats: CoroFrameStats {
                saved_values: 0,
                naive_bytes: total,
                colored_bytes: total,
                can_sync_complete,
            },
        });
    }

    let mut sizes = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(n) },
        move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut def_blks = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(n) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut total_align = base_align;
    for &inst in unique_saved.iter() {
        let inst_idx = to_idx(inst);
        let ty = Ty(at_u16(view.tys, inst_idx));
        let Some((size, align)) = spill_size_align(ty, view.head.ptr_bits) else {
            return Err(SimplifyError::Refused {
                inst: inst_idx,
                what: "compound or scalable value live across coroutine suspend",
            });
        };
        with alloc = wave_alloc { sizes.push((size, align)) };
        with alloc = wave_alloc { def_blks.push(def_block_of(view, block_of, inst_idx)) };
        total_align = total_align.max(align);
    }

    // Group saved value ordinals by defining block in a flat CSR.
    let mut def_off = filled(blocks + 1, 0u32, &alloc);
    for &db in def_blks.iter() {
        let dbi = to_idx(db);
        if dbi < blocks
            && let Some(c) = def_off.get_mut(dbi + 1)
        {
            *c += 1;
        }
    }
    for b in 0..blocks {
        let prev = at_u32(&def_off, b);
        if let Some(cur) = def_off.get_mut(b + 1) {
            *cur += prev;
        }
    }
    let mut def_cur = filled(blocks, 0u32, &alloc);
    for b in 0..blocks {
        set_at(&mut def_cur, b, at_u32(&def_off, b));
    }
    let mut def_ords = filled(n, 0u32, &alloc);
    for (ord, &db) in def_blks.iter().enumerate() {
        let dbi = to_idx(db);
        if dbi < blocks {
            let pos = to_idx(at_u32(&def_cur, dbi));
            set_at(&mut def_ords, pos, to_u32(ord));
            set_at(&mut def_cur, dbi, to_u32(pos + 1));
        }
    }

    // Build exact spill-slot interference bit matrix over saved values.
    let rw = n.div_ceil(64);
    let mut conflicts = filled(n * rw, 0u64, &alloc);

    // 1. Saved values defined in the same block always interfere (both are live-out when spilled).
    for b in 0..blocks {
        let start = to_idx(at_u32(&def_off, b));
        let end = to_idx(at_u32(&def_off, b + 1));
        for a_i in start..end {
            let oa = to_idx(at_u32(&def_ords, a_i));
            for b_i in (a_i + 1)..end {
                let ob = to_idx(at_u32(&def_ords, b_i));
                set_conflict(&mut conflicts, rw, oa, ob);
            }
        }
    }

    // Guard: if a saved value is defined in a block not reachable from entry block 0 (e.g., an
    // unusual finished-state block), conservatively mark it conflicting with all other values.
    for (ord, &db) in def_blks.iter().enumerate() {
        if !dom.is_reachable(db) {
            for other in 0..n {
                set_conflict(&mut conflicts, rw, ord, other);
            }
        }
    }

    // 2. Same-block def-before-first-use conflicts and non-defining use-block collection.
    let mut seen_blk = filled(n, NONE, &alloc);
    let mut use_pairs = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
    );
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        if !dom.is_reachable(b_u32) {
            continue;
        }
        let defs_start = to_idx(at_u32(&def_off, b));
        let defs_end = to_idx(at_u32(&def_off, b + 1));
        for inst in view.block(Block(b_u32)) {
            for_each_use(view, inst, |used_v| {
                let ord_u32 = at_u32_or(&saved_ord, to_idx(used_v), NONE);
                if ord_u32 == NONE {
                    return;
                }
                let ord = to_idx(ord_u32);
                if at_u32(&def_blks, ord) == b_u32 {
                    return;
                }
                if at_u32(&seen_blk, ord) == b_u32 {
                    return;
                }
                set_at(&mut seen_blk, ord, b_u32);
                with alloc = wave_alloc { use_pairs.push((ord_u32, b_u32)) };

                for di in defs_start..defs_end {
                    let v_ord = to_idx(at_u32(&def_ords, di));
                    let v_inst = to_idx(at_u32(&unique_saved, v_ord));
                    if is_head_spilled(view.op(v_inst)) || v_inst < inst {
                        set_conflict(&mut conflicts, rw, ord, v_ord);
                    }
                }
            });
        }
    }

    // 3. Backward live-out walk per saved value: if `ord` is live-out of `pred`, it conflicts
    //    with every saved value defined in `pred`.
    use_pairs.sort_unstable();
    let mut live_in_seen = filled(blocks, NONE, &alloc);
    let mut live_out_seen = filled(blocks, NONE, &alloc);
    let mut work = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut pi = 0usize;
    while pi < use_pairs.len() {
        let ord_u32 = at_pair(&use_pairs, pi).0;
        let ord = to_idx(ord_u32);
        let def_blk = at_u32(&def_blks, ord);
        work.clear();
        while pi < use_pairs.len() && at_pair(&use_pairs, pi).0 == ord_u32 {
            let ub = at_pair(&use_pairs, pi).1;
            pi += 1;
            let ubi = to_idx(ub);
            if ub != def_blk && at_u32(&live_in_seen, ubi) != ord_u32 {
                set_at(&mut live_in_seen, ubi, ord_u32);
                with alloc = wave_alloc { work.push(ub) };
            }
        }
        while let Some(cur_b) = work.pop() {
            for &pred in dom.preds(cur_b) {
                let pred_i = to_idx(pred);
                if at_u32(&live_out_seen, pred_i) != ord_u32 {
                    set_at(&mut live_out_seen, pred_i, ord_u32);
                    let ds = to_idx(at_u32(&def_off, pred_i));
                    let de = to_idx(at_u32(&def_off, pred_i + 1));
                    for di in ds..de {
                        let v_ord = to_idx(at_u32(&def_ords, di));
                        set_conflict(&mut conflicts, rw, ord, v_ord);
                    }
                }
                if pred != def_blk && at_u32(&live_in_seen, pred_i) != ord_u32 {
                    set_at(&mut live_in_seen, pred_i, ord_u32);
                    with alloc = wave_alloc { work.push(pred) };
                }
            }
        }
    }

    // Deterministic ordering by descending `(align, size)` then ascending `inst` (Rule 25).
    let mut order = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(n) },
        move |v: blaze_own::cap::Vec<usize>| with alloc = wave_alloc { v.free() },
    );
    for i in 0..n {
        with alloc = wave_alloc { order.push(i) };
    }
    order.sort_unstable_by_key(|&i| {
        let (sz, al) = at_pair(&sizes, i);
        (Reverse(al), Reverse(sz), at_u32(&unique_saved, i))
    });

    // Naive sequential layout: distinct non-overlapping offset for every saved value.
    let mut naive_at = u64::from(prefix_bytes);
    for &i in order.iter() {
        let (size, align) = at_pair(&sizes, i);
        naive_at = align_up(naive_at, align) + u64::from(size);
    }
    let naive_bytes = u32::try_from(align_up(naive_at, total_align)).map_err(|_| {
        SimplifyError::Refused { inst: 0, what: "naive coroutine frame size overflows u32" }
    })?;

    // Graph-colored interval packing: share byte ranges among non-conflicting cross-suspend values.
    let mut offsets = filled(n, 0u32, &alloc);
    let mut placed = filled(n, false, &alloc);
    let mut taken = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(n) },
        move |v: blaze_own::cap::Vec<(u64, u64)>| with alloc = wave_alloc { v.free() },
    );
    let mut colored_end = u64::from(prefix_bytes);

    for &i in order.iter() {
        let (size, align) = at_pair(&sizes, i);
        taken.clear();
        for j in 0..n {
            let bit = conflicts.get(i * rw + j / 64).copied().unwrap_or(0) & (1u64 << (j % 64));
            if j != i && at_bool(&placed, j) && bit != 0 {
                let start = u64::from(at_u32(&offsets, j));
                let j_size = at_pair(&sizes, j).0;
                with alloc = wave_alloc { taken.push((start, start + u64::from(j_size))) };
            }
        }
        taken.sort_unstable();
        let mut at = align_up(u64::from(prefix_bytes), align);
        for &(first, end) in taken.iter() {
            if end <= at {
                continue;
            }
            if first >= at + u64::from(size) {
                break;
            }
            at = align_up(end, align);
        }
        let end = at + u64::from(size);
        let _end_u32 = u32::try_from(end).map_err(|_| SimplifyError::Refused {
            inst: to_idx(at_u32(&unique_saved, i)),
            what: "colored coroutine frame offset overflows u32",
        })?;
        let off = u32::try_from(at).map_err(|_| SimplifyError::Refused {
            inst: to_idx(at_u32(&unique_saved, i)),
            what: "colored coroutine frame offset overflows u32",
        })?;
        set_at(&mut offsets, i, off);
        set_at(&mut placed, i, true);
        colored_end = colored_end.max(end);
    }

    let total_bytes = u32::try_from(align_up(colored_end, total_align)).map_err(|_| {
        SimplifyError::Refused { inst: 0, what: "colored coroutine frame size overflows u32" }
    })?;

    let mut slots: Vec<CoroFrameSlot, A> = Vec::with_capacity_in(n, alloc);
    for i in 0..n {
        let (size, align) = at_pair(&sizes, i);
        slots.push(CoroFrameSlot {
            inst: at_u32(&unique_saved, i),
            offset: at_u32(&offsets, i),
            size,
            align,
        });
    }
    slots.sort_unstable_by_key(|s| (s.offset, s.inst));

    Ok(CoroFramePlan {
        slots,
        total_bytes,
        total_align,
        stats: CoroFrameStats {
            saved_values: to_u32(n),
            naive_bytes,
            colored_bytes: total_bytes,
            can_sync_complete,
        },
    })
}

/// Graph-colors a caller-supplied list of cross-suspend SSA values `saved_insts` starting at byte
/// offset `prefix_bytes` (with alignment `prefix_align` in bytes, power of two or `0`).
///
/// Used by [`crate::coroutine`] so rematerializable values (e.g., kept `slot_addr`s and pure
/// address DAGs) excluded by `can_remat` are not allocated frame bytes while all spilled SSA
/// values share slots whenever their spill-to-reload live ranges do not interfere.
pub(crate) fn pack_coroutine_frame_colored_for<A: Allocator + Copy>(
    view: View<'_>,
    saved_insts: &[u32],
    prefix_bytes: u32,
    prefix_align: u32,
    alloc: A,
) -> Result<CoroFramePlan<A>, SimplifyError> {
    if prefix_align != 0 && !prefix_align.is_power_of_two() {
        return Err(SimplifyError::Refused {
            inst: 0,
            what: "coroutine prefix alignment is not a power of two",
        });
    }
    let base_align = prefix_align.max(1);
    let blocks = view.blocks();
    let len = view.len();
    if blocks == 0 || len == 0 || saved_insts.is_empty() {
        let total = u32::try_from(align_up(u64::from(prefix_bytes), base_align)).map_err(|_| {
            SimplifyError::Refused { inst: 0, what: "coroutine frame size overflows u32" }
        })?;
        return Ok(CoroFramePlan {
            slots: Vec::new_in(alloc),
            total_bytes: total,
            total_align: base_align,
            stats: CoroFrameStats {
                saved_values: 0,
                naive_bytes: total,
                colored_bytes: total,
                can_sync_complete: false,
            },
        });
    }

    let dom = CfgAnalysis::build(&view, alloc);
    let mut block_of = filled(len, 0u32, &alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        for inst in view.block(Block(b_u32)) {
            set_at(&mut block_of, inst, b_u32);
        }
    }

    color_saved_values(
        &view,
        &dom,
        &block_of,
        saved_insts,
        prefix_bytes,
        prefix_align,
        false,
        alloc,
    )
}

/// Computes exact per-`Op::Suspend` liveness, builds the cross-suspend spill-slot interference
/// graph, and greedily packs non-conflicting values into overlapping frame byte offsets.
pub fn pack_coroutine_frame_colored<A: Allocator + Copy>(
    view: View<'_>,
    prefix_bytes: u32,
    prefix_align: u32,
    alloc: A,
) -> Result<CoroFramePlan<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    if prefix_align != 0 && !prefix_align.is_power_of_two() {
        return Err(SimplifyError::Refused {
            inst: 0,
            what: "coroutine prefix alignment is not a power of two",
        });
    }
    let base_align = prefix_align.max(1);
    let blocks = view.blocks();
    let len = view.len();
    if blocks == 0 || len == 0 {
        let total = u32::try_from(align_up(u64::from(prefix_bytes), base_align)).map_err(|_| {
            SimplifyError::Refused { inst: 0, what: "coroutine frame size overflows u32" }
        })?;
        return Ok(CoroFramePlan {
            slots: Vec::new_in(alloc),
            total_bytes: total,
            total_align: base_align,
            stats: CoroFrameStats {
                saved_values: 0,
                naive_bytes: total,
                colored_bytes: total,
                can_sync_complete: false,
            },
        });
    }

    let dom = CfgAnalysis::build(&view, alloc);

    // 1. Check `can_sync_complete`: path from entry block 0 to `Op::Return` visiting zero `Op::Suspend`.
    let mut can_sync_complete = false;
    {
        let mut seen = filled(blocks, false, &alloc);
        let mut work: Vec<u32, A> = Vec::with_capacity_in(blocks, alloc);
        set_at(&mut seen, 0, true);
        work.push(0);
        while let Some(b) = work.pop() {
            let term = view.terminator(Block(b));
            match view.op(term) {
                Op::Return => {
                    can_sync_complete = true;
                    break;
                }
                Op::Suspend => {}
                _ => {
                    for &s in dom.succs(b) {
                        let si = to_idx(s);
                        if !at_bool(&seen, si) {
                            set_at(&mut seen, si, true);
                            work.push(s);
                        }
                    }
                }
            }
        }
    }

    // 2. Map instructions to blocks and record per-value use blocks (unique per value).
    let mut block_of = filled(len, 0u32, &alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        for inst in view.block(Block(b_u32)) {
            set_at(&mut block_of, inst, b_u32);
        }
    }

    let entry_params = view.params(Block(0));
    let mut use_blocks: Vec<Vec<u32, A>, A> = Vec::with_capacity_in(len, alloc);
    for _ in 0..len {
        use_blocks.push(Vec::new_in(alloc));
    }
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        if !dom.is_reachable(b_u32) {
            continue;
        }
        for inst in view.block(Block(b_u32)) {
            for_each_use(&view, inst, |v| {
                if let Some(ub) = use_blocks.get_mut(to_idx(v))
                    && !ub.iter().any(|&x| x == b_u32)
                {
                    ub.push(b_u32);
                }
            });
        }
    }

    // Candidate saveable values: reachable, non-void, non-entry-param, non-rematerializable, used.
    let mut candidates = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for v in 0..len {
        if entry_params.contains(&v) {
            continue;
        }
        if Ty(at_u16(view.tys, v)).is_none() || is_rematerializable(view.op(v)) {
            continue;
        }
        if use_blocks.get(v).is_none_or(|ub| ub.is_empty()) {
            continue;
        }
        let def_blk = def_block_of(&view, &block_of, v);
        if !dom.is_reachable(def_blk) {
            continue;
        }
        with alloc = wave_alloc { candidates.push(to_u32(v)) };
    }

    // 3. Collect all reachable `Op::Suspend` points and mark every value live across at least one.
    let mut is_saved = filled(len, false, &alloc);

    for sb in 0..blocks {
        let sb_u32 = to_u32(sb);
        if !dom.is_reachable(sb_u32) {
            continue;
        }
        let term = view.terminator(Block(sb_u32));
        if view.op(term) != Op::Suspend {
            continue;
        }
        let at = to_idx(at_u32(view.data, term));
        let resume_blk = at_u32(view.extra, at + 1);
        let cancel_blk = at_u32(view.extra, at + 2);
        let roots = [resume_blk, cancel_blk];
        let post_all = reachable_from(&dom, &roots, NONE, &alloc);

        for &v in candidates.iter() {
            let vi = to_idx(v);
            let def_blk = def_block_of(&view, &block_of, vi);
            if !dom.dominates(def_blk, sb_u32) {
                continue;
            }
            let Some(ub_list) = use_blocks.get(vi) else {
                continue;
            };
            let live_across = if !at_bool(&post_all, to_idx(def_blk)) {
                // Fast path: `def_blk` is not reachable after this suspend, so every block in
                // `post_all` is reached without re-entering `def_blk`.
                ub_list.iter().any(|&ub| at_bool(&post_all, to_idx(ub)))
            } else {
                // Loop path: walk from `{resume_blk, cancel_blk}` without entering `def_blk`.
                let post_without_def = reachable_from(&dom, &roots, def_blk, &alloc);
                ub_list.iter().any(|&ub| at_bool(&post_without_def, to_idx(ub)))
            };
            if live_across {
                set_at(&mut is_saved, vi, true);
            }
        }
    }

    // 4. Number saved values deterministically in ascending instruction order and color.
    let mut saved_insts = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for (v, &keep) in is_saved.iter().enumerate() {
        if keep {
            with alloc = wave_alloc { saved_insts.push(to_u32(v)) };
        }
    }

    color_saved_values(
        &view,
        &dom,
        &block_of,
        &saved_insts,
        prefix_bytes,
        prefix_align,
        can_sync_complete,
        alloc,
    )
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::*;
    use crate::{
        BlockKind, Flags, IntCond,
        builder::{Builder, Full, Param, Variadic},
        func::Conv,
    };

    #[test]
    fn frame_graph_coloring_shrinks_sequential_await_locals() {
        // 1. Always-suspending coroutine with 4 sequential `.await` (`Op::Suspend`) phases.
        //    Each phase keeps a distinct `i64` local live across ONLY its own suspend:
        //      phase 0: v0 = x + 1;  suspend 0 -> phase 1
        //      phase 1: v1 = v0 + 2; suspend 1 -> phase 2
        //      phase 2: v2 = v1 + 3; suspend 2 -> phase 3
        //      phase 3: v3 = v2 + 4; suspend 3 -> done
        //      done:    return v3
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [p0, p1, p2, p3, done, cancel] = [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(p0);
        let _state = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let pending = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        let v0 = b.binary(Op::Add, Flags::NONE, x, k1);
        b.suspend(0, p1, cancel, &[pending]);

        b.begin(p1);
        let k2 = b.iconst(Ty::I64, 2);
        let v1 = b.binary(Op::Add, Flags::NONE, v0, k2);
        b.suspend(1, p2, cancel, &[pending]);

        b.begin(p2);
        let k3 = b.iconst(Ty::I64, 3);
        let v2 = b.binary(Op::Add, Flags::NONE, v1, k3);
        b.suspend(2, p3, cancel, &[pending]);

        b.begin(p3);
        let k4 = b.iconst(Ty::I64, 4);
        let v3 = b.binary(Op::Add, Flags::NONE, v2, k4);
        b.suspend(3, done, cancel, &[pending]);

        b.begin(done);
        b.ret(&[v3]);

        b.begin(cancel);
        b.cancelled();

        let seq_coro = b.finish_checked().unwrap();

        let plan = pack_coroutine_frame_colored(seq_coro.view(), 16, 8, TestHeap).unwrap();
        assert_eq!(plan.stats.saved_values, 4, "all 4 phase locals cross their respective suspends");
        assert_eq!(plan.stats.naive_bytes, 16 + 4 * 8, "naive layout allocates 4 distinct 8-byte slots");
        assert_eq!(plan.stats.colored_bytes, 16 + 8, "colored layout must pack all 4 phases into ONE 8-byte slot");
        assert!(plan.stats.colored_bytes < plan.stats.naive_bytes);
        assert_eq!(plan.total_bytes, 24);
        assert_eq!(plan.total_align, 8);
        assert!(!plan.stats.can_sync_complete, "every path suspends before returning");
        // Every one of the 4 non-overlapping phase locals shares exact offset 16!
        assert_eq!(plan.slots.len(), 4);
        for slot in &plan.slots {
            assert_eq!(slot.offset, 16, "non-interfering await locals must share the same frame offset");
            assert_eq!(slot.size, 8);
            assert_eq!(slot.align, 8);
        }

        // 2. Sync-capable coroutine: fast path returns directly without visiting `Op::Suspend`.
        let mut sb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let ssig = sb.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        sb.set_signature(ssig);
        let [s_entry, s_fast, s_slow, s_resume, s_cancel] =
            [(); 5].map(|_| sb.create_block(BlockKind::Normal));

        sb.begin(s_entry);
        let _s_state = sb.param(Ty::PTR);
        let sx = sb.param(Ty::I64);
        let sz = sb.iconst(Ty::I64, 0);
        let ready = sb.icmp(IntCond::Eq, sx, sz);
        sb.br(Flags::NONE, ready, (s_fast, &[]), (s_slow, &[]));

        sb.begin(s_fast);
        let k42 = sb.iconst(Ty::I64, 42);
        sb.ret(&[k42]);

        sb.begin(s_slow);
        let k5 = sb.iconst(Ty::I64, 5);
        let sv = sb.binary(Op::Add, Flags::NONE, sx, k5);
        sb.suspend(0, s_resume, s_cancel, &[sz]);

        sb.begin(s_resume);
        sb.ret(&[sv]);

        sb.begin(s_cancel);
        sb.cancelled();

        let sync_coro = sb.finish_checked().unwrap();
        let sync_plan = pack_coroutine_frame_colored(sync_coro.view(), 0, 8, TestHeap).unwrap();
        assert!(sync_plan.stats.can_sync_complete, "fast path reaches Return with zero suspends");
        assert_eq!(sync_plan.stats.saved_values, 1);
        assert_eq!(sync_plan.stats.colored_bytes, 8);
    }

    #[test]
    fn spill_slot_interference_prevents_same_block_and_def_before_use_clobber() {
        // Case 1: `v0` and `v1` are BOTH defined in entry before branching to disjoint suspends.
        // Even though no single suspend has both live, `entry` spills `v1` right after `v0` before
        // the branch, so `v0` and `v1` MUST NOT alias the same offset.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, left, r_left, right, r_right, cancel] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let _state = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let k0 = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        let k2 = b.iconst(Ty::I64, 2);
        let v0 = b.binary(Op::Add, Flags::NONE, x, k1);
        let v1 = b.binary(Op::Add, Flags::NONE, x, k2);
        let cond = b.icmp(IntCond::Eq, x, k0);
        b.br(Flags::NONE, cond, (left, &[]), (right, &[]));
        b.begin(left);
        b.suspend(0, r_left, cancel, &[k0]);
        b.begin(r_left);
        b.ret(&[v0]);
        b.begin(right);
        b.suspend(1, r_right, cancel, &[k0]);
        b.begin(r_right);
        b.ret(&[v1]);
        b.begin(cancel);
        b.cancelled();
        let branch_coro = b.finish_checked().unwrap();

        let plan = pack_coroutine_frame_colored(branch_coro.view(), 16, 8, TestHeap).unwrap();
        assert_eq!(plan.stats.saved_values, 2);
        assert_eq!(plan.slots.len(), 2);
        assert_ne!(
            plan.slots[0].offset, plan.slots[1].offset,
            "values spilled in the same entry block before disjoint suspend arms must not alias"
        );
        assert_eq!(plan.total_bytes, 32);

        // Case 2: `v0` is live across suspend 0; in resume 0, `v1` is defined BEFORE `v0`'s first
        // use in resume 0 and lives across suspend 1. Because `spill(v1)` executes before
        // `fetch(v0)`, `v0` and `v1` MUST NOT alias the same offset.
        let mut b2 = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig2 = b2.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b2.set_signature(sig2);
        let [e2, r0, r1, c2] = [(); 4].map(|_| b2.create_block(BlockKind::Normal));
        b2.begin(e2);
        let _s2 = b2.param(Ty::PTR);
        let x2 = b2.param(Ty::I64);
        let z2 = b2.iconst(Ty::I64, 0);
        let one = b2.iconst(Ty::I64, 1);
        let two = b2.iconst(Ty::I64, 2);
        let u0 = b2.binary(Op::Add, Flags::NONE, x2, one);
        b2.suspend(0, r0, c2, &[z2]);
        b2.begin(r0);
        let u1 = b2.binary(Op::Add, Flags::NONE, x2, two);
        let sum = b2.binary(Op::Add, Flags::NONE, u0, u1);
        b2.suspend(1, r1, c2, &[sum]);
        b2.begin(r1);
        b2.ret(&[u1]);
        b2.begin(c2);
        b2.cancelled();
        let def_before_use = b2.finish_checked().unwrap();

        let plan2 = pack_coroutine_frame_colored(def_before_use.view(), 16, 8, TestHeap).unwrap();
        assert_eq!(plan2.stats.saved_values, 2);
        assert_eq!(plan2.slots.len(), 2);
        assert_ne!(
            plan2.slots[0].offset, plan2.slots[1].offset,
            "v1 spilled before v0's first reload in r0 must not alias v0"
        );
        assert_eq!(plan2.total_bytes, 32);
    }
}
