//! Frame layout for `pass.rs` (Reference tier) and shared LIR stack-slot lifetime coloring
//! (reused by `opt/isel.rs`, rule 30: one concept, one home).
//!
//! # Why this exists
//!
//! Without cell and slot coloring, a function with N LIR instructions and S stack slots gets a
//! frame of `16 * N + sum(slot.size)`: `syn::ty::parsing::ambig_ty` (~600k instructions, ~500
//! slots) produced a >9.2 MiB stack frame (overflowing macOS's 8 MiB main stack on its first
//! call) and 13.4 MiB of code because every cell past 32 KiB needed 3 instructions per access.
//!
//! # Two independent, strictly bounded, deterministic colorings
//!
//! 1. **SSA value cell coloring ([`layout_cells`])**:
//!    - Instructions with `Ty::NONE` get no cell (0 bytes).
//!    - Value-producing instructions get exact size/alignment classes: 8 bytes (8-aligned) for
//!      <=64-bit scalars, 16 bytes (16-aligned) for `i128`, `f128`, 2-word pairs, and `asm!`
//!      operands/results (which may use 16-byte `ldr q`/`str q`), and 32 bytes (16-aligned,
//!      holding the 3 words of a wide `{i128, iN}` pair).
//!    - Live intervals `[lo, hi]` (inclusive) are computed in O(N + E): block-local non-`Param`
//!      values keep exact `[v, last_use(v)]`; cross-block values and block parameters extend over
//!      every overlapping merged back-edge connected component (100% sound on arbitrary CFGs,
//!      including irreducible loops, switches, invokes, landing pads, and unreachable blocks).
//!    - Linear scan with counting-sort by `lo`, a binary min-heap of active intervals ordered by
//!      `hi`, and O(1) per-class free lists runs in O(N log K) where K is peak live values.
//!
//! 2. **LIR stack-slot lifetime coloring ([`pack_slots`])**:
//!    - Forward may-addressed dataflow over the CFG, matching LIR's `SlotLive`/`SlotDead`
//!      semantics (`blaze-lir/src/eval.rs`, `coroutine_overlap.rs`), and hardened against mid-end
//!      `SlotAddr` hoisting/GVN (`blaze-lir/src/simplify/egraph.rs`): a slot becomes live at
//!      `SlotLive` and at every non-address-arithmetic instruction that consumes a pointer
//!      derived from `SlotAddr(slot)` (`PtrAdd`/`Freeze`/`PtrWithAddr` propagate provenance), and
//!      becomes dead at `SlotDead(slot)` unless its pointer escaped or a join lost provenance.
//!    - Slots in disjoint `if/else` or `match` arms never conflict even without `SlotDead`, and
//!      sequential temporaries bounded by `SlotDead` share stack bytes.
//!    - Greedy placement in deterministic `(Reverse(size), Reverse(align), slot_idx)` order.

use core::cmp::Reverse;

use blaze_lir::{
    Block, Op, Ty, Value, View,
    cfg::CfgAnalysis,
    func::NONE,
    op::{Layout, WalkError, Word, walk},
};
use blaze_own::{Alloc, cap};

use super::{FRAME_LIMIT, MOST_SLOT_ALIGN, float_width::FloatWidth, wide};
use crate::{EmitError, ScratchVecGuard, guard_scratch};
use crate::scalar::{ceil_usize, vec_filled as filled};

/// Combined limit on the block-entry and slot-conflict tables, in u64 words:
/// `(blocks + tracked) * ceil(tracked / 64)` (32 MB).
const MAX_SLOT_BITSET_WORDS: usize = 4_000_000;

/// Largest prefix that fits both tables. Fewer than two slots cannot share storage.
#[blaze::pure]
fn max_tracked_slots(blocks: usize, nonzero_len: usize) -> usize {
    let mut lo = 0usize;
    let mut hi = nonzero_len.min(MAX_SLOT_BITSET_WORDS.saturating_sub(blocks));
    while lo < hi {
        let mid = lo + ceil_usize(hi - lo, 2);
        // mid is positive. Divide first so neither row addition nor table size can overflow.
        let rows = MAX_SLOT_BITSET_WORDS / ceil_usize(mid, 64);
        if mid <= rows.saturating_sub(blocks) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    if lo < 2 { 0 } else { lo }
}

#[inline]
fn idx(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

#[inline]
fn u32_of_u64(n: u64) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

#[inline]
fn get_u32(s: &[u32], i: usize) -> u32 {
    s.get(i).copied().unwrap_or(NONE)
}

#[inline]
fn set_u32(s: &mut [u32], i: usize, v: u32) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

/// Cell size/alignment class for one LIR instruction in `pass.rs`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum CellClass {
    /// `Ty::NONE`: no cell allocated.
    None = 0,
    /// Single 64-bit word (8 bytes, 8-aligned).
    W8 = 1,
    /// Two 64-bit words or 16-byte vector/quad (16 bytes, 16-aligned).
    W16 = 2,
    /// Three 64-bit words for a wide `{i128, iN}` pair (32-byte stride, 16-aligned).
    W24 = 3,
    /// Up to four 64-bit words (32 bytes, 16-aligned): 3..=4 `f16`/`f32`/`f64` or 2 `f128` HFA returns.
    W32 = 4,
    /// Up to eight 64-bit words (64 bytes, 16-aligned): 3..=4 `f128` HFA returns.
    W64 = 5,
}

/// Compact cell layout produced by [`layout_cells`] for `pass.rs`.
pub(crate) struct CellLayout<'a> {
    /// Per instruction, byte offset from `sp` of its cell (`NONE` for `Ty::NONE` instructions).
    pub(crate) cell_at: ScratchVecGuard<'a, u32>,
    /// Per instruction, byte offset from `sp` of a wide pair's third word (`NONE` otherwise).
    pub(crate) wide_pair_at: ScratchVecGuard<'a, u32>,
    /// Total bytes occupied by all cells (multiple of 8).
    pub(crate) end: u64,
}

/// Compact LIR stack-slot layout produced by [`pack_slots`].
pub(crate) struct SlotLayout<'a> {
    /// Per stack slot `0..view.slots.len()`, byte offset from `sp`.
    pub(crate) slot_at: ScratchVecGuard<'a, u32>,
    /// Highest byte end of all placed slots (`>= base_offset`).
    pub(crate) end: u64,
    /// Maximum alignment required by any slot (at least 16).
    pub(crate) most_align: u64,
}

/// Borrow an instruction’s operand words for the layout walker.
#[inline]
fn operand_words<'a>(view: View<'a>, inst: usize, layout: Layout) -> Result<&'a [u32], &'static str> {
    match layout {
        Layout::None => Ok(&[]),
        Layout::Data(_) => view.data.get(inst).map(core::slice::from_ref).ok_or("missing operand data"),
        Layout::Extra(_) => {
            let &start = view.data.get(inst).ok_or("missing extra operand offset")?;
            view.extra.get(idx(start)..).ok_or("extra operand offset past the column")
        }
    }
}

/// Visits every operand, refusing partial walks before inferring liveness.
fn walk_operands(view: View<'_>, inst: usize, visit: &mut impl FnMut(Word)) -> Result<(), &'static str> {
    let layout = view.op(inst).info().layout;
    let words = operand_words(view, inst, layout)?;
    let &ty_raw = view.tys.get(inst).ok_or("missing instruction type")?;
    match walk::<core::convert::Infallible>(words, layout.fields(), Ty(ty_raw), view.tys, &mut |w| {
        visit(w);
        Ok(())
    }) {
        Ok(_) => Ok(()),
        Err(WalkError::Short) => Err("truncated instruction operands"),
        Err(WalkError::NoScrutinee) => Err("missing switch scrutinee"),
        Err(WalkError::Visit(never)) => match never {},
    }
}

/// AAPCS64 HFA returns in `v0..v3` have a single element width. This also keeps
/// every quad member at a multiple of 16 from the start of its cell.
fn float_compound(view: View<'_>, ty: Ty) -> Option<(u32, FloatWidth)> {
    ty.compound_row()?;
    let members = view.members(ty);
    if !(2..=4).contains(&members.len()) {
        return None;
    }
    let (&first, rest) = members.split_first()?;
    let width = FloatWidth::of(Ty(first))?;
    if rest.iter().any(|&it| FloatWidth::of(Ty(it)) != Some(width)) {
        return None;
    }
    Some((u32_of(members.len()), width))
}

/// Cell bytes for an HFA, with one word per lane except two per quad.
pub(crate) fn float_compound_bytes(view: View<'_>, ty: Ty) -> Option<u32> {
    let (count, width) = float_compound(view, ty)?;
    Some(count * 8 * width.words())
}

/// The byte offset and width of member `k` in an HFA cell.
pub(crate) fn float_compound_member(view: View<'_>, ty: Ty, k: u32) -> Option<(u32, FloatWidth)> {
    let (count, width) = float_compound(view, ty)?;
    if k >= count {
        return None;
    }
    Some((k * 8 * width.words(), width))
}

/// Computes merged connected components of all layout back-edges `(from -> to)` with `to <= from`.
///
/// Returns `(comp_id, comp_ranges)` where `comp_id[b]` is the component index covering block `b`
/// (or `NONE`), and `comp_ranges[cid]` is `(first_inst, last_inst)` inclusive.
fn back_edge_components<'a>(
    view: View<'_>,
) -> Result<(ScratchVecGuard<'a, u32>, ScratchVecGuard<'a, (u32, u32)>), EmitError>
using alloc: Alloc<'a> {
    let blocks = view.blocks();
    let mut max_back_from = filled(blocks, NONE);

    for b in 0..blocks {
        let range = view.block(Block(u32_of(b)));
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        walk_operands(view, term, &mut |w| {
            if let Word::Block(to) = w {
                let to_usize = idx(to);
                if to_usize <= b && to_usize < blocks {
                    let cur = get_u32(max_back_from.as_slice(), to_usize);
                    let b_u32 = u32_of(b);
                    if cur == NONE || b_u32 > cur {
                        set_u32(max_back_from.as_mut_slice(), to_usize, b_u32);
                    }
                }
            }
        }).map_err(|why| super::unsupported(term, view.op(term), why))?;
    }

    let mut comp_id = filled(blocks, NONE);
    let mut comp_ranges = super::scratch_vec(cap::Vec::<(u32, u32)>::new());

    let mut cur_start: Option<usize> = None;
    let mut cur_end: usize = 0;
    for b in 0..blocks {
        let back = get_u32(max_back_from.as_slice(), b);
        if back != NONE {
            let back_usize = idx(back);
            match cur_start {
                None => {
                    cur_start = Some(b);
                    cur_end = back_usize;
                }
                Some(_) => {
                    if back_usize > cur_end {
                        cur_end = back_usize;
                    }
                }
            }
        }
        if let Some(start_b) = cur_start {
            let cid = u32_of(comp_ranges.len());
            set_u32(comp_id.as_mut_slice(), b, cid);
            if b == cur_end {
                let first_inst = u32_of(view.block(Block(u32_of(start_b))).start);
                let last_inst = u32_of(view.block(Block(u32_of(cur_end))).end.saturating_sub(1));
                comp_ranges.0.push((first_inst, last_inst));
                cur_start = None;
            }
        }
    }

    Ok((comp_id, comp_ranges))
}

/// Min-heap entry for active intervals during linear-scan cell coloring, ordered by smallest `hi`.
#[derive(Clone, Copy)]
struct ActiveCell {
    hi: u32,
    /// The class and assigned slot are stable until the scan finishes.
    value: u32,
}

const _: () = assert!(core::mem::size_of::<ActiveCell>() == 8);

#[inline]
fn heap_push(heap: &mut cap::Vec<ActiveCell>, item: ActiveCell) using alloc: Alloc<'_> {
    heap.push(item);
    let mut i = heap.len().saturating_sub(1);
    while i > 0 {
        let parent = (i - 1) / 2;
        let (Some(p), Some(c)) = (heap.get(parent).copied(), heap.get(i).copied()) else {
            break;
        };
        if p.hi <= c.hi {
            break;
        }
        heap.swap(parent, i);
        i = parent;
    }
}

#[inline]
fn heap_pop(heap: &mut cap::Vec<ActiveCell>) -> Option<ActiveCell> using alloc: Alloc<'_> {
    if heap.is_empty() {
        return None;
    }
    let last = heap.len() - 1;
    heap.swap(0, last);
    let out = heap.pop()?;
    let len = heap.len();
    let mut i = 0;
    loop {
        let left = 2 * i + 1;
        if left >= len {
            break;
        }
        let right = left + 1;
        let left_hi = heap.get(left)?.hi;
        let smallest = if heap.get(right).is_some_and(|r| r.hi < left_hi) { right } else { left };
        let (Some(cur), Some(sm)) = (heap.get(i).copied(), heap.get(smallest).copied()) else {
            break;
        };
        if cur.hi <= sm.hi {
            break;
        }
        heap.swap(i, smallest);
        i = smallest;
    }
    Some(out)
}

/// Computes compact, lifetime-colored stack cell offsets for every value-producing instruction in
/// `view` (used by `pass.rs`).
pub(crate) fn layout_cells<'a>(
    view: View<'_>,
    scratch: Alloc<'a>,
) -> Result<CellLayout<'a>, EmitError> {
    let n = view.len();
    let blocks = view.blocks();

    let mut cell_at = with alloc = scratch { filled(n, NONE) };
    let mut wide_pair_at = with alloc = scratch { filled(n, NONE) };

    if n == 0 || blocks == 0 {
        return Ok(CellLayout { cell_at, wide_pair_at, end: 0 });
    }

    // 1. Classify every instruction and record its owning block.
    let mut class = with alloc = scratch { super::scratch_vec(cap::Vec::with_capacity(n)) };
    let mut block_of = with alloc = scratch { filled(n, 0u32) };
    let mut is_cross = with alloc = scratch { filled(n, false) };
    let mut lo = with alloc = scratch { super::scratch_vec(cap::Vec::with_capacity(n)) };
    let mut hi = with alloc = scratch { super::scratch_vec(cap::Vec::with_capacity(n)) };

    for inst in 0..n {
        let inst_u32 = u32_of(inst);
        let ty = view.ty(Value(inst_u32));
        let c = if ty == Ty::NONE {
            CellClass::None
        } else if wide::is_wide_pair(view, ty) {
            CellClass::W24
        } else if let Some(bytes) = float_compound_bytes(view, ty) {
            if bytes <= 16 {
                CellClass::W16
            } else if bytes <= 32 {
                CellClass::W32
            } else {
                CellClass::W64
            }
        } else if ty == Ty::I128
            || FloatWidth::of(ty) == Some(FloatWidth::Quad)
            // words_of moves two words for every remaining compound, including
            // mixed asm outputs forwarded through a block parameter.
            || ty.compound_row().is_some()
        {
            CellClass::W16
        } else {
            CellClass::W8
        };
        with alloc = scratch {
            class.0.push(c);
            lo.0.push(inst_u32);
            hi.0.push(inst_u32);
        }
    }

    for b in 0..blocks {
        let b_u32 = u32_of(b);
        let blk = Block(b_u32);
        let range = view.block(blk);
        for inst in range.start..range.end {
            set_u32(block_of.as_mut_slice(), inst, b_u32);
        }
        let params = view.params(blk);
        for p in params {
            if let Some(slot) = is_cross.as_mut_slice().get_mut(p) {
                *slot = true;
            }
            if b == 0 {
                // Entry parameters are all written in the prologue before inst 0.
                set_u32(lo.as_mut_slice(), p, 0);
            } else if let Some(slot) = lo.as_mut_slice().get_mut(p) {
                // Landing/merge parameters are alive at block entry.
                *slot = (*slot).min(u32_of(range.start));
            }
        }
    }

    // 2. Scan operands to compute raw `[lo, hi]`, mark cross-block uses, and upgrade `asm!`
    //    operands/results to 16-byte 16-aligned cells (for `ldr q` / `str q`).
    for b in 0..blocks {
        let b_u32 = u32_of(b);
        let blk = Block(b_u32);
        let range = view.block(blk);
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        for inst in range.start..range.end {
            let op = view.op(inst);
            let is_asm = op == Op::Asm;
            if is_asm && class.as_slice().get(inst).copied() == Some(CellClass::W8) {
                if let Some(slot) = class.as_mut_slice().get_mut(inst) {
                    *slot = CellClass::W16;
                }
            }
            let inst_u32 = u32_of(inst);
            walk_operands(view, inst, &mut |w| match w {
                Word::Value(v) => {
                    let vi = idx(v);
                    if vi < n {
                        if let Some(slot) = lo.as_mut_slice().get_mut(vi) {
                            if inst_u32 < *slot {
                                *slot = inst_u32;
                            }
                        }
                        if let Some(slot) = hi.as_mut_slice().get_mut(vi) {
                            if inst_u32 > *slot {
                                *slot = inst_u32;
                            }
                        }
                        if get_u32(block_of.as_slice(), vi) != b_u32 {
                            if let Some(slot) = is_cross.as_mut_slice().get_mut(vi) {
                                *slot = true;
                            }
                        }
                        if is_asm && class.as_slice().get(vi).copied() == Some(CellClass::W8) {
                            if let Some(slot) = class.as_mut_slice().get_mut(vi) {
                                *slot = CellClass::W16;
                            }
                        }
                    }
                }
                Word::Block(to) if inst == term => {
                    let to_blk = Block(to);
                    if idx(to) < blocks && !view.block_kind(to_blk).is_landing() {
                        let term_u32 = u32_of(term);
                        for p in view.params(to_blk) {
                            if let Some(slot) = lo.as_mut_slice().get_mut(p) {
                                if term_u32 < *slot {
                                    *slot = term_u32;
                                }
                            }
                            if let Some(slot) = hi.as_mut_slice().get_mut(p) {
                                if term_u32 > *slot {
                                    *slot = term_u32;
                                }
                            }
                        }
                    }
                }
                Word::Block(_) | Word::Of(..) => {}
            }).map_err(|why| super::unsupported(inst, op, why))?;
        }
    }

    // 3. Extend cross-block values over any overlapping merged back-edge component in O(1) each.
    let (comp_id, comp_ranges) = with alloc = scratch { back_edge_components(view) }?;
    if !comp_ranges.is_empty() {
        for v in 0..n {
            if class.as_slice().get(v).copied() == Some(CellClass::None)
                || !is_cross.as_slice().get(v).copied().unwrap_or(false)
            {
                continue;
            }
            let lo_v = get_u32(lo.as_slice(), v);
            let lo_b = idx(get_u32(block_of.as_slice(), idx(lo_v)));
            let lo_c = get_u32(comp_id.as_slice(), lo_b);
            if lo_c != NONE {
                if let Some(&(c_lo, _)) = comp_ranges.as_slice().get(idx(lo_c)) {
                    set_u32(lo.as_mut_slice(), v, lo_v.min(c_lo));
                }
            }
            let hi_v = get_u32(hi.as_slice(), v);
            let hi_b = idx(get_u32(block_of.as_slice(), idx(hi_v)));
            let hi_c = get_u32(comp_id.as_slice(), hi_b);
            if hi_c != NONE {
                if let Some(&(_, c_hi)) = comp_ranges.as_slice().get(idx(hi_c)) {
                    set_u32(hi.as_mut_slice(), v, hi_v.max(c_hi));
                }
            }
        }
    }

    // 4. Counting-sort all valued instructions by ascending `lo` in O(N).
    // Block ownership is dead. Each start is read once before its slot becomes a link.
    let mut bucket_head = block_of;
    bucket_head.as_mut_slice().fill(NONE);
    // Iterate in reverse so each bucket list comes out in ascending `v` order (deterministic).
    for v in (0..n).rev() {
        if class.as_slice().get(v).copied() == Some(CellClass::None) {
            continue;
        }
        let start = idx(get_u32(lo.as_slice(), v));
        let prev = get_u32(bucket_head.as_slice(), start);
        set_u32(lo.as_mut_slice(), v, prev);
        set_u32(bucket_head.as_mut_slice(), start, u32_of(v));
    }
    let bucket_next = lo;

    // 5. Linear scan with binary min-heap on `hi` and O(1) per-class free lists.
    // cell_at holds class-local slots until step 6 converts them to byte offsets in place.
    let mut active = with alloc = scratch { super::scratch_vec(cap::Vec::<ActiveCell>::new()) };
    let mut free_w8 = with alloc = scratch { super::scratch_vec(cap::Vec::<u32>::new()) };
    let mut free_w16 = with alloc = scratch { super::scratch_vec(cap::Vec::<u32>::new()) };
    let mut free_w24 = with alloc = scratch { super::scratch_vec(cap::Vec::<u32>::new()) };
    let mut free_w32 = with alloc = scratch { super::scratch_vec(cap::Vec::<u32>::new()) };
    let mut free_w64 = with alloc = scratch { super::scratch_vec(cap::Vec::<u32>::new()) };
    let mut count_w8: u32 = 0;
    let mut count_w16: u32 = 0;
    let mut count_w24: u32 = 0;
    let mut count_w32: u32 = 0;
    let mut count_w64: u32 = 0;

    for pos in 0..n {
        let pos_u32 = u32_of(pos);
        // Release intervals that ended strictly before `pos` (inclusive interference: `hi < pos`).
        while let Some(top) = active.as_slice().first().copied() {
            if top.hi >= pos_u32 {
                break;
            }
            with alloc = scratch {
                let Some(done) = heap_pop(&mut active.0) else { break };
                let v = idx(done.value);
                let bounds = EmitError::Record { why: "active cell outside the value table" };
                let slot = *cell_at.as_slice().get(v).ok_or(bounds)?;
                match *class.as_slice().get(v).ok_or(bounds)? {
                    CellClass::W8 => free_w8.0.push(slot),
                    CellClass::W16 => free_w16.0.push(slot),
                    CellClass::W24 => free_w24.0.push(slot),
                    CellClass::W32 => free_w32.0.push(slot),
                    CellClass::W64 => free_w64.0.push(slot),
                    CellClass::None => {}
                }
            }
        }

        let mut cur = get_u32(bucket_head.as_slice(), pos);
        while cur != NONE {
            let value = cur;
            let v = idx(value);
            cur = get_u32(bucket_next.as_slice(), v);
            let c = class.as_slice().get(v).copied().unwrap_or(CellClass::None);
            let slot = match c {
                CellClass::W8 => (with alloc = scratch { free_w8.0.pop() }).unwrap_or_else(|| {
                    let s = count_w8;
                    count_w8 += 1;
                    s
                }),
                CellClass::W16 => (with alloc = scratch { free_w16.0.pop() }).unwrap_or_else(|| {
                    let s = count_w16;
                    count_w16 += 1;
                    s
                }),
                CellClass::W24 => (with alloc = scratch { free_w24.0.pop() }).unwrap_or_else(|| {
                    let s = count_w24;
                    count_w24 += 1;
                    s
                }),
                CellClass::W32 => (with alloc = scratch { free_w32.0.pop() }).unwrap_or_else(|| {
                    let s = count_w32;
                    count_w32 += 1;
                    s
                }),
                CellClass::W64 => (with alloc = scratch { free_w64.0.pop() }).unwrap_or_else(|| {
                    let s = count_w64;
                    count_w64 += 1;
                    s
                }),
                CellClass::None => continue,
            };
            set_u32(cell_at.as_mut_slice(), v, slot);
            with alloc = scratch {
                heap_push(&mut active.0, ActiveCell { hi: get_u32(hi.as_slice(), v), value });
            }
        }
    }

    // 6. Map per-class indices to exact aligned byte offsets:
    //    [W16 (16B)] [W24 (32B)] [W32 (32B)] [W64 (64B)] [W8 (8B)] — all multi-word classes 16-aligned.
    let base_w16: u64 = 0;
    let base_w24: u64 = base_w16 + u64::from(count_w16) * 16;
    let base_w32: u64 = base_w24 + u64::from(count_w24) * 32;
    let base_w64: u64 = base_w32 + u64::from(count_w32) * 32;
    let base_w8: u64 = base_w64 + u64::from(count_w64) * 64;
    let end: u64 = base_w8 + u64::from(count_w8) * 8;
    if end >= FRAME_LIMIT {
        return Err(EmitError::TooLarge { what: "the frame (16 MiB)" });
    }

    for v in 0..n {
        let slot = get_u32(cell_at.as_slice(), v);
        match class.as_slice().get(v).copied().unwrap_or(CellClass::None) {
            CellClass::None => {}
            CellClass::W8 => {
                set_u32(cell_at.as_mut_slice(), v, u32_of_u64(base_w8 + u64::from(slot) * 8));
            }
            CellClass::W16 => {
                set_u32(cell_at.as_mut_slice(), v, u32_of_u64(base_w16 + u64::from(slot) * 16));
            }
            CellClass::W24 => {
                let off = u32_of_u64(base_w24 + u64::from(slot) * 32);
                set_u32(cell_at.as_mut_slice(), v, off);
                set_u32(wide_pair_at.as_mut_slice(), v, off + 16);
            }
            CellClass::W32 => {
                set_u32(cell_at.as_mut_slice(), v, u32_of_u64(base_w32 + u64::from(slot) * 32));
            }
            CellClass::W64 => {
                set_u32(cell_at.as_mut_slice(), v, u32_of_u64(base_w64 + u64::from(slot) * 64));
            }
        }
    }

    Ok(CellLayout { cell_at, wide_pair_at, end })
}

/// Computes reverse postorder of reachable blocks (followed by any unreachable blocks).
fn block_rpo<'a>(view: View<'_>) -> ScratchVecGuard<'a, u32>
using alloc: Alloc<'a> {
    let blocks = view.blocks();
    let cfg = CfgAnalysis::build(&view, alloc);
    let mut rpo = super::scratch_vec(cap::Vec::with_capacity(blocks));
    rpo.0.extend_from_slice(&cfg.rpo);
    // Append any unreachable blocks in deterministic order so all blocks are processed.
    for b in 0..blocks {
        let b_u32 = u32_of(b);
        if !cfg.is_reachable(b_u32) {
            rpo.0.push(b_u32);
        }
    }
    rpo
}

/// At most four distinct local origins. Once a foreign pointer or a fifth
/// origin reaches a join, pin all current and future local contributors.
#[derive(Clone, Copy)]
enum SlotSet {
    Local([u32; 4]),
    Unknown,
}

impl SlotSet {
    const EMPTY: Self = Self::Local([NONE; 4]);

    fn each(self, mut visit: impl FnMut(u32)) {
        if let Self::Local(slots) = self {
            for slot in slots {
                if slot == NONE {
                    break;
                }
                visit(slot);
            }
        }
    }

    fn merge(&mut self, incoming: Self, pinned: &mut [bool]) -> bool {
        let mut pin = |slot| {
            if let Some(flag) = pinned.get_mut(idx(slot)) {
                *flag = true;
            }
        };
        let Self::Local(mut slots) = *self else {
            incoming.each(pin);
            return false;
        };
        if let Self::Local(src) = incoming {
            let mut changed = false;
            for slot in src {
                if slot == NONE {
                    break;
                }
                if slots.contains(&slot) {
                    continue;
                }
                let Some(empty) = slots.iter_mut().find(|s| **s == NONE) else {
                    self.each(&mut pin);
                    incoming.each(pin);
                    *self = Self::Unknown;
                    return true;
                };
                *empty = slot;
                changed = true;
            }
            *self = Self::Local(slots);
            return changed;
        }
        self.each(pin);
        *self = Self::Unknown;
        true
    }
}

#[derive(Clone, Copy)]
enum SlotEvent {
    Marker(u32),
    Use { value: u32, escapes: bool },
}

/// Resolve pointer copies after the last edge is known. Both LIR and the streaming
/// sink can see a loop header (including its escaping uses) before the back edge.
/// Only slot addresses, derived addresses and joins need a node.
pub(crate) struct SlotFlow<'a> {
    node: ScratchVecGuard<'a, u32>,
    sets: ScratchVecGuard<'a, SlotSet>,
    copies: ScratchVecGuard<'a, (u32, u32)>,
    edges: ScratchVecGuard<'a, (u32, u32, u32)>,
    events: ScratchVecGuard<'a, (u32, SlotEvent)>,
}

impl<'a> SlotFlow<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self {
            node: guard_scratch(cap::Vec::new(), alloc),
            sets: guard_scratch(cap::Vec::new(), alloc),
            copies: guard_scratch(cap::Vec::new(), alloc),
            edges: guard_scratch(cap::Vec::new(), alloc),
            events: guard_scratch(cap::Vec::new(), alloc),
        }
    }

    pub(crate) fn edge(&mut self, block: u32, source: u32, target: u32, param: u32) {
        with alloc = self.edges.allocator() { self.edges.0.push((source, target, param)); }
        with alloc = self.events.allocator() { self.events.0.push((block, SlotEvent::Use { value: source, escapes: false })); }
    }

    /// Record a pointer-producing instruction or an explicit lifetime marker.
    /// Returns true when all its operands have been handled.
    pub(crate) fn define(
        &mut self, block: u32, value: u32, op: Op, ty: Ty, words: &[u32],
    ) -> Result<bool, &'static str> {
        if matches!(op, Op::SlotLive | Op::SlotDead) {
            let marker = (*words.first().ok_or("missing slot operand")? << 1) | u32::from(op == Op::SlotDead);
            with alloc = self.events.allocator() { self.events.0.push((block, SlotEvent::Marker(marker))); }
            return Ok(true);
        }
        if !ty.is_ptr() {
            return Ok(false);
        }
        let set = if op == Op::SlotAddr {
            SlotSet::Local([*words.first().ok_or("missing slot operand")?, NONE, NONE, NONE])
        } else if op == Op::Param {
            SlotSet::EMPTY
        } else if op == Op::Select {
            for &source in words.get(1..3).ok_or("missing select inputs")? {
                with alloc = self.copies.allocator() { self.copies.0.push((source, value)); }
                with alloc = self.events.allocator() { self.events.0.push((block, SlotEvent::Use { value: source, escapes: false })); }
            }
            SlotSet::EMPTY
        } else if matches!(op, Op::PtrAdd | Op::Freeze | Op::PtrWithAddr | Op::AddrSpaceCast) {
            with alloc = self.copies.allocator() { self.copies.0.push((*words.first().ok_or("missing slot operand")?, value)); }
            SlotSet::EMPTY
        } else {
            return Ok(false);
        };
        if self.node.len() <= idx(value) {
            with alloc = self.node.allocator() { self.node.0.resize(idx(value) + 1, NONE); }
        }
        *self.node.as_mut_slice().get_mut(idx(value)).ok_or("missing slot node")? = u32_of(self.sets.len());
        with alloc = self.sets.allocator() { self.sets.0.push(set); }
        Ok(true)
    }

    pub(crate) fn operand(
        &mut self, block: u32, value: u32, op: Op, ordinal: usize, words: &[u32],
        tables: &blaze_lir::LirTablesView<'_>,
    ) {
        // Only dereferences, comparisons and explicitly noncapturing arguments
        // preserve a finite lifetime. Never infer this from a callee name.
        let local = matches!(op, Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
            | Op::Icmp | Op::Assume)
            || (matches!(op, Op::Load | Op::AtomicLoad | Op::AtomicRmw | Op::Cmpxchg)
                && ordinal == 0)
            || (matches!(op, Op::Store | Op::AtomicStore | Op::MaskedStore | Op::Scatter)
                && ordinal == 1)
            || (matches!(op, Op::MaskedLoad | Op::Gather) && ordinal == 0)
            || (matches!(op, Op::Call | Op::Invoke | Op::CallIndirect | Op::InvokeIndirect)
                && ordinal.checked_sub(usize::from(matches!(op, Op::CallIndirect | Op::InvokeIndirect)))
                    .and_then(|i| words.get(1).and_then(|&sig| tables.sig(blaze_lir::func::SigId(sig)).params.get(i)))
                    .and_then(|p| tables.facts(p))
                    .is_some_and(|f| f.bits & blaze_lir::func::ParamFactsRec::CAPTURES_NONE != 0));
        with alloc = self.events.allocator() { self.events.0.push((block, SlotEvent::Use { value, escapes: !local })); }
    }

    pub(crate) fn resolve(
        mut self,
        first_param: impl Fn(u32) -> Option<u32>,
        pinned: &mut [bool],
        mut emit: impl FnMut(u32, u32),
    ) -> Result<(), &'static str> {
        let alloc = self.sets.allocator();
        let escape_sink = self.sets.len();
        with alloc = self.sets.allocator() { self.sets.0.push(SlotSet::Unknown); }
        for &(source, target, param) in self.edges.as_slice().iter() {
            let start = first_param(target).ok_or("slot edge target")?;
            let dst = if start != NONE && param != NONE { start.checked_add(param) } else { None };
            with alloc = self.copies.allocator() { self.copies.0.push((source, dst.unwrap_or(NONE))); }
        }
        // Build outgoing adjacency lists. Unknown inputs include entry parameters,
        // globals and loaded pointers. A block parameter with incoming edges starts
        // at bottom so loop-carried copies can converge to a finite set.
        let mut head = with alloc = alloc { filled(self.sets.len(), NONE) };
        let mut incoming = with alloc = alloc { filled(self.sets.len(), false) };
        for (i, copy) in self.copies.as_mut_slice().iter_mut().enumerate() {
            let src = get_u32(self.node.as_slice(), idx(copy.0));
            let dst_raw = if copy.1 == NONE { NONE } else { get_u32(self.node.as_slice(), idx(copy.1)) };
            let dst = if dst_raw == NONE { escape_sink } else { idx(dst_raw) };
            *incoming.as_mut_slice().get_mut(dst).ok_or("slot destination index")? = true;
            if src == NONE {
                *self.sets.as_mut_slice().get_mut(dst).ok_or("slot destination index")? = SlotSet::Unknown;
            } else {
                let link = head.as_mut_slice().get_mut(idx(src)).ok_or("slot source index")?;
                *copy = (*link, u32_of(dst));
                *link = u32_of(i);
            }
        }
        let mut work = guard_scratch(cap::Vec::new(), alloc);
        for (i, set) in self.sets.as_mut_slice().iter_mut().enumerate() {
            if let SlotSet::Local(slots) = set {
                if slots.first() == Some(&NONE) {
                    if *incoming.as_slice().get(i).ok_or("slot incoming index")? {
                        continue;
                    }
                    *set = SlotSet::Unknown;
                }
            }
            with alloc = alloc { work.0.push(i); }
        }
        // At most four insertions and one transition to Unknown per node.
        while let Some(src) = (with alloc = alloc { work.0.pop() }) {
            let set = *self.sets.as_slice().get(src).ok_or("slot source index")?;
            let mut link = *head.as_slice().get(src).ok_or("slot source index")?;
            while link != NONE {
                let &(next, dst) = self.copies.as_slice().get(idx(link)).ok_or("slot copy index")?;
                if self.sets.as_mut_slice().get_mut(idx(dst)).ok_or("slot destination index")?.merge(set, pinned) {
                    with alloc = alloc { work.0.push(idx(dst)); }
                }
                link = next;
            }
        }
        for &(block, event) in self.events.as_slice().iter() {
            match event {
                SlotEvent::Marker(marker) => emit(block, marker),
                SlotEvent::Use { value, escapes } => {
                    if let Some(&set) = self.sets.as_slice().get(idx(get_u32(self.node.as_slice(), idx(value)))) {
                        set.each(|slot| {
                            emit(block, slot << 1);
                            if escapes {
                                if let Some(flag) = pinned.get_mut(idx(slot)) {
                                    *flag = true;
                                }
                            }
                        });
                    }
                }
            }
        }
        Ok(())
    }
}

/// Computes compact, lifetime-colored stack-slot offsets from pre-collected per-block slot
/// `Live`/`Dead` events and an arbitrary CFG successor oracle (`succs_of`).
///
/// Shared by [`pack_slots`] (LIR `View` callers: `pass.rs`, `misel.rs`, `x86_64.rs`) and
/// `DirectFastIselSink::pack_slots_colored` (`opt/direct_isel.rs`, Rule 30: one concept, one home).
///
/// Each entry in `events[event_start[b]..event_start[b + 1]]` encodes `(slot_idx << 1)` for a
/// `Live` event or `(slot_idx << 1) | 1` for a `Dead` event. `never_kill[slot_idx]` disables
/// `Dead` kills for slots whose address escaped outside direct SSA provenance tracking
/// ([`SlotFlow`]).
#[expect(clippy::too_many_arguments, reason = "shared slot coloring core parameterized by slots, CFG, events, and layout bounds")]
pub(crate) fn pack_slots_from_events<'a>(
    slots: &[blaze_lir::func::SlotRec],
    blocks: usize,
    rpo: &[u32],
    succs_of: impl Fn(usize, &mut dyn FnMut(usize)) -> Result<(), &'static str>,
    event_start: &[u32],
    events: &[u32],
    never_kill: &[bool],
    base_offset: u64,
    frame_limit: u64,
    scratch: Alloc<'a>,
) -> Result<SlotLayout<'a>, &'static str> {
    let slot_count = slots.len();
    // A marker reserves the low bit for Dead. Block event boundaries are u32.
    if slot_count > (1usize << 31) || u32::try_from(events.len()).is_err() {
        return Err("stack slot lifetime events");
    }
    // Offsets and placed ends are u32. Bound the initial cursor before any
    // alignment or size addition, even on the zero- and one-slot paths.
    let frame_limit = frame_limit.min(u64::from(u32::MAX) + 1);
    if base_offset >= frame_limit {
        return Err("the frame base offset");
    }
    let mut most_align: u64 = 16;
    for slot in slots {
        if slot.align > MOST_SLOT_ALIGN {
            return Err("a stack slot's alignment (past 4 KiB)");
        }
        most_align = most_align.max(1u64 << slot.align);
    }

    // All offsets are bounded by u32::MAX and all alignments are powers of two up to 4 KiB.
    let align_slot = |off: u64, align: u64| (off + (align - 1)) & !(align - 1);
    let mut slot_at = with alloc = scratch { filled(slot_count, 0u32) };

    if slot_count == 0 {
        return Ok(SlotLayout { slot_at, end: base_offset, most_align });
    }
    if let [slot] = slots {
        let align = 1u64 << slot.align;
        let off = align_slot(base_offset, align);
        let end = off + u64::from(slot.size);
        if end >= frame_limit {
            return Err("the frame (16 MiB)");
        }
        set_u32(slot_at.as_mut_slice(), 0, u32_of_u64(off));
        return Ok(SlotLayout { slot_at, end, most_align });
    }

    // 1. Select tracked non-zero slots within the bounded bitset memory budget.
    let mut nonzero = with alloc = scratch {
        super::scratch_vec(cap::Vec::<u32>::with_capacity(slot_count))
    };
    for (i, s) in slots.iter().enumerate() {
        if s.size > 0 {
            with alloc = scratch { nonzero.0.push(u32_of(i)); }
        }
    }
    nonzero.as_mut_slice().sort_unstable_by_key(|&s| {
        let (size, align) = slots.get(idx(s)).map_or((0, 0), |rec| (rec.size, rec.align));
        (Reverse(size), Reverse(align), s)
    });

    let tracked_count = max_tracked_slots(blocks, nonzero.len());
    let (tracked, untracked) = nonzero.as_slice().split_at(tracked_count);
    let words = ceil_usize(tracked_count, 64);

    if tracked_count == 0 || blocks == 0 {
        let mut cursor = base_offset;
        for (i, slot) in slots.iter().enumerate() {
            let align = 1u64 << slot.align;
            cursor = align_slot(cursor, align);
            if cursor >= frame_limit {
                return Err("the frame (16 MiB)");
            }
            set_u32(slot_at.as_mut_slice(), i, u32_of_u64(cursor));
            cursor += u64::from(slot.size);
            if cursor >= frame_limit {
                return Err("the frame (16 MiB)");
            }
        }
        return Ok(SlotLayout { slot_at, end: cursor, most_align });
    }

    let mut bit_of = with alloc = scratch { filled(slot_count, NONE) };
    let mut tracked_never_kill = with alloc = scratch { filled(tracked_count, false) };
    for (bit, &s) in tracked.iter().enumerate() {
        let s_idx = idx(s);
        set_u32(bit_of.as_mut_slice(), s_idx, u32_of(bit));
        if never_kill.get(s_idx).copied().unwrap_or(false) {
            if let Some(dst) = tracked_never_kill.as_mut_slice().get_mut(bit) {
                *dst = true;
            }
        }
    }

    // 2. Forward may-addressed fixed-point dataflow in RPO worklist order.
    let mut at_start = with alloc = scratch { filled(blocks * words, 0u64) };
    let mut cur = with alloc = scratch { filled(words, 0u64) };

    let mut queued = with alloc = scratch { filled(blocks, true) };
    let mut work = with alloc = scratch { super::scratch_vec(cap::Vec::with_capacity(blocks)) };
    for &b in rpo.iter().rev() {
        with alloc = scratch { work.0.push(b); }
    }

    while let Some(b_u32) = (with alloc = scratch { work.0.pop() }) {
        let b = idx(b_u32);
        if let Some(q) = queued.as_mut_slice().get_mut(b) {
            *q = false;
        }
        let base = b * words;
        if let Some(src) = at_start.as_slice().get(base..base + words) {
            cur.as_mut_slice().copy_from_slice(src);
        }

        let ev_s = idx(get_u32(event_start, b));
        let ev_e = idx(get_u32(event_start, b + 1));
        if let Some(ev_slice) = events.get(ev_s..ev_e) {
            for &ev in ev_slice {
                let s_idx = idx(ev >> 1);
                let bit_u32 = get_u32(bit_of.as_slice(), s_idx);
                if bit_u32 == NONE {
                    continue;
                }
                let bit = idx(bit_u32);
                let is_dead = (ev & 1) != 0;
                let w = bit / 64;
                let m = 1u64 << (bit % 64);
                if let Some(cw) = cur.as_mut_slice().get_mut(w) {
                    if is_dead {
                        if !tracked_never_kill.as_slice().get(bit).copied().unwrap_or(false) {
                            *cw &= !m;
                        }
                    } else {
                        *cw |= m;
                    }
                }
            }
        }

        succs_of(b, &mut |to_usize| {
            if to_usize < blocks {
                let to_base = to_usize * words;
                let mut grew = false;
                if let Some(dst_slice) = at_start.as_mut_slice().get_mut(to_base..to_base + words) {
                    for (dst, &out) in dst_slice.iter_mut().zip(cur.as_slice().iter()) {
                        if (out & !*dst) != 0 {
                            *dst |= out;
                            grew = true;
                        }
                    }
                }
                if grew {
                    if let Some(q) = queued.as_mut_slice().get_mut(to_usize) {
                        if !*q {
                            *q = true;
                            with alloc = scratch { work.0.push(u32_of(to_usize)); }
                        }
                    }
                }
            }
        })?;
    }

    // 3. Build symmetric conflict matrix over tracked slots.
    let mut conflict = with alloc = scratch { filled(tracked_count * words, 0u64) };

    for b in 0..blocks {
        let base = b * words;
        let ev_s = idx(get_u32(event_start, b));
        let ev_e = idx(get_u32(event_start, b + 1));
        if ev_s == ev_e {
            continue;
        }
        if let Some(src) = at_start.as_slice().get(base..base + words) {
            cur.as_mut_slice().copy_from_slice(src);
        }
        if let Some(ev_slice) = events.get(ev_s..ev_e) {
            for &ev in ev_slice {
                let s_idx = idx(ev >> 1);
                let bit_u32 = get_u32(bit_of.as_slice(), s_idx);
                if bit_u32 == NONE {
                    continue;
                }
                let bit = idx(bit_u32);
                let is_dead = (ev & 1) != 0;
                let w = bit / 64;
                let m = 1u64 << (bit % 64);
                if is_dead {
                    if !tracked_never_kill.as_slice().get(bit).copied().unwrap_or(false) {
                        if let Some(cw) = cur.as_mut_slice().get_mut(w) {
                            *cw &= !m;
                        }
                    }
                } else {
                    // Scatter a reverse edge only once per conflicting pair,
                    // even when the same live slots are used repeatedly.
                    for (wi, &live) in cur.as_slice().iter().enumerate() {
                        let cell = bit * words + wi;
                        let entry = conflict.as_mut_slice().get_mut(cell).ok_or("stack conflict index")?;
                        let mut added = live & !*entry;
                        *entry |= added;
                        while added != 0 {
                            let other = wi * 64 + idx(added.trailing_zeros());
                            *conflict.as_mut_slice().get_mut(other * words + w).ok_or("reverse stack conflict index")? |= m;
                            added &= added - 1;
                        }
                    }
                    if let Some(cw) = cur.as_mut_slice().get_mut(w) {
                        *cw |= m;
                    }
                }
            }
        }
    }

    // 4. Greedy deterministic placement (`tracked` sorted by descending size, align, slot index).
    let mut placed_start = with alloc = scratch { filled(tracked_count, 0u32) };
    let mut placed_end = with alloc = scratch { filled(tracked_count, 0u32) };
    let mut blocked = with alloc = scratch {
        super::scratch_vec(cap::Vec::<(u32, u32)>::with_capacity(tracked_count))
    };
    let mut max_end = base_offset;

    for (t, &s_u32) in tracked.iter().enumerate() {
        let s = idx(s_u32);
        let Some(&rec) = slots.get(s) else { continue };
        let align = 1u64 << rec.align;
        let size = u64::from(rec.size);
        let row = conflict.as_slice().get(t * words..(t + 1) * words).unwrap_or(&[]);

        with alloc = scratch { blocked.0.clear(); }
        let mut sorted = true;
        let mut prev_start = 0u32;
        let full_words = t / 64;
        let rem_bits = t % 64;
        let word_limit = full_words + usize::from(rem_bits != 0);
        for (wi, &raw_word) in row.iter().take(word_limit).enumerate() {
            let mut mask = if wi == full_words { raw_word & ((1u64 << rem_bits) - 1) } else { raw_word };
            let base_u = wi * 64;
            while mask != 0 {
                let u = base_u + idx(mask.trailing_zeros());
                mask &= mask - 1;
                let u_s = placed_start.as_slice().get(u).copied().unwrap_or(0);
                let u_e = placed_end.as_slice().get(u).copied().unwrap_or(0);
                if u_s < prev_start {
                    sorted = false;
                }
                prev_start = u_s;
                with alloc = scratch { blocked.0.push((u_s, u_e)); }
            }
        }
        if !sorted {
            blocked.as_mut_slice().sort_unstable_by_key(|&(u_s, _)| u_s);
        }

        let mut off = align_slot(base_offset, align);
        for &(u_s_u32, u_e_u32) in blocked.as_slice().iter() {
            let u_s = u64::from(u_s_u32);
            let u_e = u64::from(u_e_u32);
            if u_s >= off + size {
                break;
            }
            if off < u_e {
                off = align_slot(u_e, align);
            }
        }

        let end = off + size;
        if end >= frame_limit {
            return Err("the frame (16 MiB)");
        }
        let off_u32 = u32_of_u64(off);
        let end_u32 = u32_of_u64(end);
        set_u32(slot_at.as_mut_slice(), s, off_u32);
        if let Some(ps) = placed_start.as_mut_slice().get_mut(t) {
            *ps = off_u32;
        }
        if let Some(pe) = placed_end.as_mut_slice().get_mut(t) {
            *pe = end_u32;
        }
        if end > max_end {
            max_end = end;
        }
    }

    // Place zero-sized slots at aligned `base_offset`.
    for (i, rec) in slots.iter().enumerate() {
        if rec.size == 0 {
            let align = 1u64 << rec.align;
            let off = align_slot(base_offset, align);
            if off >= frame_limit {
                return Err("the frame (16 MiB)");
            }
            set_u32(slot_at.as_mut_slice(), i, u32_of_u64(off));
            if off > max_end {
                max_end = off;
            }
        }
    }

    // Place any untracked non-zero slots disjointly after `max_end`.
    for &s_u32 in untracked {
        let s = idx(s_u32);
        let Some(&rec) = slots.get(s) else { continue };
        let align = 1u64 << rec.align;
        let off = align_slot(max_end, align);
        let end = off + u64::from(rec.size);
        if end >= frame_limit {
            return Err("the frame (16 MiB)");
        }
        set_u32(slot_at.as_mut_slice(), s, u32_of_u64(off));
        max_end = end;
    }

    Ok(SlotLayout { slot_at, end: max_end, most_align })
}

/// (x86-64 opt/fast).
pub(crate) fn pack_slots<'a>(
    view: View<'_>,
    base_offset: u64,
    frame_limit: u64,
    scratch: Alloc<'a>,
) -> Result<SlotLayout<'a>, EmitError> {
    let slot_count = view.slots.len();
    let blocks = view.blocks();

    if slot_count <= 1 || blocks == 0 {
        return pack_slots_from_events(
            view.slots,
            blocks,
            &[],
            |_, _| Ok(()),
            &[],
            &[],
            &[],
            base_offset,
            frame_limit,
            scratch,
        ).map_err(|what| EmitError::TooLarge { what });
    }

    let rpo = with alloc = scratch { block_rpo(view) };
    let mut flow = SlotFlow::new(scratch);
    let tables = view.tables();
    for b in 0..blocks {
        let block = u32_of(b);
        for inst in view.block(Block(block)) {
            let op = view.op(inst);
            let invalid = |why| super::unsupported(inst, op, why);
            let words = operand_words(view, inst, op.info().layout).map_err(invalid)?;
            let &ty = view.tys.get(inst).ok_or_else(|| invalid("missing instruction type"))?;
            if flow.define(block, u32_of(inst), op, Ty(ty), words).map_err(invalid)? {
                continue;
            }
            let mut ordinal = 0;
            let mut target = None;
            walk_operands(view, inst, &mut |word| {
                match word {
                    Word::Block(to) => {
                        if matches!(op, Op::Jump | Op::Br | Op::Switch) {
                            target = Some(to);
                            ordinal = 0;
                        }
                    }
                    Word::Value(v) => {
                        if view.ty(Value(v)).is_ptr() {
                            if let Some(to) = target {
                                flow.edge(block, v, to, u32_of(ordinal));
                            } else {
                                flow.operand(block, v, op, ordinal, words, &tables);
                            }
                        }
                        ordinal += 1;
                    }
                    Word::Of(..) => {}
                }
            }).map_err(invalid)?;
        }
    }

    let mut never_kill = with alloc = scratch { filled(slot_count, false) };
    let mut event_start = with alloc = scratch {
        super::scratch_vec(cap::Vec::with_capacity(blocks + 1))
    };
    let mut events = with alloc = scratch { super::scratch_vec(cap::Vec::<u32>::new()) };
    flow.resolve(
        |b| view.block_starts.get(idx(b)).copied(),
        never_kill.as_mut_slice(),
        |block, event| {
            with alloc = scratch {
                while event_start.len() <= idx(block) {
                    event_start.0.push(u32_of(events.len()));
                }
                events.0.push(event);
            }
        },
    ).map_err(|what| EmitError::TooLarge { what })?;
    while event_start.len() <= blocks {
        with alloc = scratch { event_start.0.push(u32_of(events.len())); }
    }

    pack_slots_from_events(
        view.slots,
        blocks,
        rpo.as_slice(),
        |b, visit| {
            let range = view.block(Block(u32_of(b)));
            if range.is_empty() {
                return Ok(());
            }
            let term = range.end - 1;
            walk_operands(view, term, &mut |w| {
                if let Word::Block(to) = w {
                    visit(idx(to));
                }
            })
        },
        event_start.as_slice(),
        events.as_slice(),
        never_kill.as_slice(),
        base_offset,
        frame_limit,
        scratch,
    ).map_err(|what| EmitError::TooLarge { what })
}

/// Precomputes in one O(B) pass, for every block `b`, the `Op::Switch` terminator instruction
/// whose empty-arg default edge is the SOLE incoming edge to `b` (`NONE` otherwise).
///
/// Matches `blaze_lir::verify::sole_switch_default` identically, avoiding an O(B) scan per
/// `Op::Unreachable` / `Op::Switch` instruction (which becomes O(B^2) on large match-heavy functions).
pub(crate) fn sole_switch_defaults<'a>(view: View<'_>, scratch: Alloc<'a>) -> ScratchVecGuard<'a, u32> {
    let blocks = view.blocks();
    let mut in_edges = with alloc = scratch { filled(blocks, 0u32) };
    let mut switch_term = with alloc = scratch { filled(blocks, NONE) };

    for b in 0..blocks {
        let range = view.block(Block(u32_of(b)));
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        if walk_operands(view, term, &mut |w| {
            if let Word::Block(to) = w {
                if let Some(cnt) = in_edges.as_mut_slice().get_mut(idx(to)) {
                    *cnt = cnt.saturating_add(1);
                }
            }
        }).is_err() {
            // An incomplete predecessor walk proves no default is unique.
            switch_term.as_mut_slice().fill(NONE);
            return switch_term;
        }
        if view.op(term) == Op::Switch {
            let mut o = view.operands(term);
            let _ = o.value();
            let default = o.target();
            if default.args.is_empty() && default.block.index() < blocks {
                set_u32(switch_term.as_mut_slice(), default.block.index(), u32_of(term));
            }
        }
    }

    for (st, &cnt) in switch_term.as_mut_slice().iter_mut().zip(in_edges.as_slice().iter()) {
        if cnt != 1 {
            *st = NONE;
        }
    }
    switch_term
}

#[cfg(test)]
mod tests {
    #[test]
    fn slot_bitset_budget_bounds_both_tables_and_tracks_the_largest_prefix() {
        use super::{MAX_SLOT_BITSET_WORDS, ceil_usize, max_tracked_slots};

        for (blocks, slots) in [
            (1, 65_536),
            (1, 1_000_000),
            (10_000, 10_000),
            (5_000_000, 100),
            (16, 256),
            (1, usize::MAX),
            (usize::MAX, usize::MAX),
        ] {
            let t = max_tracked_slots(blocks, slots);
            assert!(t <= slots && t != 1);
            if t > 1 {
                assert!((blocks + t) * ceil_usize(t, 64) <= MAX_SLOT_BITSET_WORDS);
            }
            if t < slots {
                let next = (t + 1).max(2);
                let words = blocks.saturating_add(next).saturating_mul(ceil_usize(next, 64));
                assert!(words > MAX_SLOT_BITSET_WORDS);
            }
        }
        assert_eq!(max_tracked_slots(16, 256), 256);
        assert_eq!(max_tracked_slots(MAX_SLOT_BITSET_WORDS - 2, 100), 2);
        assert_eq!(max_tracked_slots(MAX_SLOT_BITSET_WORDS - 1, 100), 0);
        assert_eq!(max_tracked_slots(5_000_000, 100), 0);
    }

    #[test]
    fn float_compound_requires_a_single_width() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = blaze_lir::Builder::<blaze_own::Alloc<'static>, blaze_lir::Full>::new_in(64, alloc);
        let mixed = b.compound(&[super::Ty::F64, super::Ty::F128]);
        let same_stride = b.compound(&[super::Ty::F32, super::Ty::F64]);
        let doubles = b.compound(&[super::Ty::F64; 2]);
        let quads = b.compound(&[super::Ty::F128; 2]);
        let view = b.view();
        for ty in [mixed, same_stride] {
            assert_eq!(super::float_compound_bytes(view, ty), None);
            assert_eq!(super::float_compound_member(view, ty, 0), None);
            assert_eq!(super::float_compound_member(view, ty, 1), None);
        }
        for (ty, width, stride) in [
            (doubles, super::FloatWidth::Double, 8u32),
            (quads, super::FloatWidth::Quad, 16u32),
        ] {
            assert_eq!(super::float_compound_bytes(view, ty), Some(2 * stride));
            assert_eq!(super::float_compound_member(view, ty, 0), Some((0, width)));
            assert_eq!(super::float_compound_member(view, ty, 1), Some((stride, width)));
            assert_eq!(super::float_compound_member(view, ty, 2), None);
        }
    }
}

#[cfg(test)]
mod slot_escape_tests {
    use crate::test_support::{must_ok, must_ok_msg, must_some_msg};

    use super::pack_slots;
    use blaze_lir::{
        Flags, Op, Ty,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv, RefKind, SlotKind},
    };
    use blaze_own::Alloc;

    #[test]
    fn many_disjoint_slots_fit_bounded_scratch_and_respect_live_storage() {
        use core::{
            alloc::{AllocError, Allocator, Layout},
            cell::Cell,
            ptr::NonNull,
        };

        // Charge cumulative requests, including vector growth. Fail before requesting
        // the old 512 MiB conflict matrix from the heap.
        struct BudgetAlloc(Cell<usize>);

        // SAFETY: Every grant comes unchanged from the same static heap, even if this
        // counter moves. Keep Allocator's defaults: allocate_zeroed, grow, grow_zeroed
        // and shrink all charge the new request through allocate, with zeroing as needed.
        // Resizes release the old block only after a successful allocation and copy.
        unsafe impl Allocator for BudgetAlloc {
            fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
                let left = must_some_msg(self.0.get().checked_sub(layout.size()), "slot layout exceeded budget");
                self.0.set(left);
                blaze_own::testing::heap().alloc().allocate(layout)
            }

            unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
                // SAFETY: The caller supplies a live grant and a fitting layout. Both
                // remain valid for the heap since allocate forwards its exact grant.
                unsafe { blaze_own::testing::heap().alloc().deallocate(ptr, layout) }
            }
        }

        const COUNT: usize = 65_536;
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let live = b.slot(8, 3, SlotKind::Named);
        b.slot_live(live);
        for _ in 1..COUNT {
            let temp = b.slot(8, 3, SlotKind::Named);
            b.slot_live(temp);
            b.slot_dead(temp);
        }
        b.slot_dead(live);
        b.ret(&[]);
        let func = must_ok(b.finish_checked());
        let budget = BudgetAlloc(Cell::new(48 << 20));
        let erased = blaze_own::Erased::new(&budget);
        let layout = must_ok(pack_slots(func.view(), 0, crate::pass::FRAME_LIMIT, erased.handle()));
        let tracked = super::max_tracked_slots(1, COUNT);
        assert_eq!(layout.slot_at.len(), COUNT);
        assert_eq!(layout.slot_at.as_slice()[0], 0);
        assert!(layout.slot_at.as_slice()[1..tracked].iter().all(|&off| off == 8));
        let mut end = 16u64;
        for &off in &layout.slot_at.as_slice()[tracked..] {
            assert_eq!(u64::from(off), end);
            end += 8;
        }
        assert_eq!(layout.end, end);
    }

    #[test]
    fn selected_slots_reuse_only_with_bounded_provenance_and_nocapture() {
        let alloc = blaze_own::testing::heap().alloc();
        for (count, captures, foreign, reuse) in [
            (2, false, false, true),
            (4, false, false, true),
            (5, false, false, false),
            (2, true, false, false),
            (2, false, true, false),
        ] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let mut arg = Param::of(Ty::PTR);
            if !captures {
                arg.facts.bits = blaze_lir::func::ParamFactsRec::CAPTURES_NONE;
            }
            let callee_sig = b.sig(Conv::C, Variadic::No, &[arg], &[]);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let cond = b.param(Ty::I1);
            let external = b.param(Ty::PTR);
            let first = b.slot(1024, 3, SlotKind::Named);
            let mut slots = [first; 5];
            b.slot_live(first);
            let mut picked = b.slot_addr(first);
            for slot in &mut slots[1..count] {
                *slot = b.slot(1024, 3, SlotKind::Named);
                b.slot_live(*slot);
                let next = b.slot_addr(*slot);
                picked = b.select(Flags::NONE, cond, picked, next);
            }
            if foreign {
                picked = b.select(Flags::NONE, cond, picked, external);
            }
            b.call(Flags::NONE, callee, callee_sig, &[picked]);
            for &slot in &slots[..count] {
                b.slot_dead(slot);
            }
            let later = b.slot(1024, 3, SlotKind::Named);
            b.slot_live(later);
            b.slot_dead(later);
            b.ret(&[]);
            let func = must_ok(b.finish_checked());
            let packed = must_ok(pack_slots(func.view(), 0, crate::pass::FRAME_LIMIT, alloc));
            assert_eq!(packed.slot_at.as_slice()[..count].contains(&packed.slot_at.as_slice()[count]), reuse);
            for i in 0..count {
                assert!(!packed.slot_at.as_slice()[..i].contains(&packed.slot_at.as_slice()[i]));
            }
        }
    }

    #[test]
    fn back_edge_origin_reaches_escaping_header_use() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cond = b.param(Ty::I1);
        let a = b.slot(1024, 3, SlotKind::Named);
        let c = b.slot(1024, 3, SlotKind::Named);
        let later = b.slot(1024, 3, SlotKind::Named);
        let holder = b.slot(8, 3, SlotKind::Named);
        b.slot_live(a);
        b.slot_live(c);
        b.slot_live(holder);
        let pa = b.slot_addr(a);
        let ph = b.slot_addr(holder);
        b.jump((header, &[pa]));
        b.begin(header);
        let joined = b.param(Ty::PTR);
        b.store(Flags::NONE, joined, ph, 0, MemAttrs::aligned(3));
        let pc = b.slot_addr(c);
        let next = b.select(Flags::NONE, cond, pc, joined);
        b.br(Flags::NONE, cond, (header, &[next]), (exit, &[]));
        b.begin(exit);
        b.slot_dead(a);
        b.slot_dead(c);
        b.slot_live(later);
        b.slot_dead(later);
        b.slot_dead(holder);
        b.ret(&[]);
        let func = must_ok(b.finish_checked());
        let packed = must_ok(pack_slots(func.view(), 0, crate::pass::FRAME_LIMIT, alloc));
        assert!(!packed.slot_at.as_slice()[..2].contains(&packed.slot_at.as_slice()[2]));
    }

    /// Regression test (Wave 26B): `pack_slots` must treat a `SlotAddr`-derived pointer
    /// consumed in any escaping position (`Store` value operand, `Call` argument, `Expose`)
    /// as `never_kill` so a subsequent `SlotDead` cannot overlap another slot onto stack bytes
    /// still reachable through the escaped pointer, while non-escaping `Store` destination
    /// addresses still pack cleanly.
    #[test]
    fn pack_slots_pins_escaped_slot_addresses_and_packs_nonescaping() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. `Store(val = &s0, addr = &holder)` escapes `s0` (value operand 0); even after
        //    `SlotDead(s0)`, `s1` MUST NOT share stack bytes with `s0`.
        let store_escape = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let holder = b.slot(8, 3, SlotKind::Named);
            let s0 = b.slot(1024, 3, SlotKind::Named);
            let s1 = b.slot(1024, 3, SlotKind::Named);
            b.slot_live(holder);
            b.slot_live(s0);
            let ph = b.slot_addr(holder);
            let p0 = b.slot_addr(s0);
            let c1 = b.iconst(Ty::I64, 0x1111_2222);
            b.store(Flags::NONE, c1, p0, 0, MemAttrs::aligned(3));
            // Store `&s0` as the *value* into `holder`: provenance escapes SSA.
            b.store(Flags::NONE, p0, ph, 0, MemAttrs::aligned(3));
            b.slot_dead(s0);
            b.slot_live(s1);
            let p1 = b.slot_addr(s1);
            let c2 = b.iconst(Ty::I64, 0x9999_8888);
            b.store(Flags::NONE, c2, p1, 0, MemAttrs::aligned(3));
            let reloaded_p0 = b.load(Ty::PTR, Flags::NONE, ph, 0, MemAttrs::aligned(3));
            let out = b.load(Ty::I64, Flags::NONE, reloaded_p0, 0, MemAttrs::aligned(3));
            b.slot_dead(s1);
            b.slot_dead(holder);
            b.ret(&[out]);
            must_ok(b.finish_checked())
        };
        let packed_store = must_ok_msg(pack_slots(store_escape.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs");
        assert!(
            packed_store.slot_at.as_slice()[1] + 1024 <= packed_store.slot_at.as_slice()[2]
                || packed_store.slot_at.as_slice()[2] + 1024 <= packed_store.slot_at.as_slice()[1],
            "store-escaped s0 ({}) and s1 ({}) must never overlap",
            packed_store.slot_at.as_slice()[1],
            packed_store.slot_at.as_slice()[2],
        );

        // 2. `Call(callee, [&s0])` escapes `s0` (e.g. `Option::as_ref(&tmp)` returning a derived
        //    pointer whose SSA provenance is untracked); `s1` MUST NOT overlap `s0`.
        let call_escape = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::PTR)]);
            let callee_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let s0 = b.slot(1024, 3, SlotKind::Named);
            let s1 = b.slot(1024, 3, SlotKind::Named);
            b.slot_live(s0);
            let p0 = b.slot_addr(s0);
            let derived = b.call(Flags::NONE, callee_ref, callee_sig, &[p0]);
            b.slot_dead(s0);
            b.slot_live(s1);
            let p1 = b.slot_addr(s1);
            let c2 = b.iconst(Ty::I64, 7);
            b.store(Flags::NONE, c2, p1, 0, MemAttrs::aligned(3));
            let out = b.load(Ty::I64, Flags::NONE, derived, 0, MemAttrs::aligned(3));
            b.slot_dead(s1);
            b.ret(&[out]);
            must_ok(b.finish_checked())
        };
        let packed_call = must_ok_msg(pack_slots(call_escape.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs");
        assert!(
            packed_call.slot_at.as_slice()[0] + 1024 <= packed_call.slot_at.as_slice()[1]
                || packed_call.slot_at.as_slice()[1] + 1024 <= packed_call.slot_at.as_slice()[0],
            "call-escaped s0 ({}) and s1 ({}) must never overlap",
            packed_call.slot_at.as_slice()[0],
            packed_call.slot_at.as_slice()[1],
        );

        // 3. `Expose(&s0)` escapes `s0`; `s1` MUST NOT overlap `s0`.
        let expose_escape = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let s0 = b.slot(1024, 3, SlotKind::Named);
            let s1 = b.slot(1024, 3, SlotKind::Named);
            b.slot_live(s0);
            let p0 = b.slot_addr(s0);
            let addr_int = b.convert(Op::Expose, Flags::NONE, Ty::I64, p0);
            b.slot_dead(s0);
            b.slot_live(s1);
            let p1 = b.slot_addr(s1);
            let c2 = b.iconst(Ty::I64, 9);
            b.store(Flags::NONE, c2, p1, 0, MemAttrs::aligned(3));
            let p0_back = b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, addr_int);
            let out = b.load(Ty::I64, Flags::NONE, p0_back, 0, MemAttrs::aligned(3));
            b.slot_dead(s1);
            b.ret(&[out]);
            must_ok(b.finish_checked())
        };
        let packed_expose = must_ok_msg(pack_slots(expose_escape.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs");
        assert!(
            packed_expose.slot_at.as_slice()[0] + 1024 <= packed_expose.slot_at.as_slice()[1]
                || packed_expose.slot_at.as_slice()[1] + 1024 <= packed_expose.slot_at.as_slice()[0],
            "expose-escaped s0 ({}) and s1 ({}) must never overlap",
            packed_expose.slot_at.as_slice()[0],
            packed_expose.slot_at.as_slice()[1],
        );

        // 4. Causal control: non-escaping `Store(const, &s0)` (destination address operand 1)
        //    followed by `SlotDead(s0)` MUST still pack `s0` and `s1` onto the same offset.
        let non_escape = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let s0 = b.slot(1024, 3, SlotKind::Named);
            let s1 = b.slot(1024, 3, SlotKind::Named);
            b.slot_live(s0);
            let p0 = b.slot_addr(s0);
            let c1 = b.iconst(Ty::I64, 1);
            b.store(Flags::NONE, c1, p0, 0, MemAttrs::aligned(3));
            let v0 = b.load(Ty::I64, Flags::NONE, p0, 0, MemAttrs::aligned(3));
            b.slot_dead(s0);
            b.slot_live(s1);
            let p1 = b.slot_addr(s1);
            let c2 = b.iconst(Ty::I64, 2);
            b.store(Flags::NONE, c2, p1, 0, MemAttrs::aligned(3));
            let v1 = b.load(Ty::I64, Flags::NONE, p1, 0, MemAttrs::aligned(3));
            b.slot_dead(s1);
            let sum = b.binary(Op::Add, Flags::NONE, v0, v1);
            b.ret(&[sum]);
            must_ok(b.finish_checked())
        };
        let packed_ctrl = must_ok_msg(pack_slots(non_escape.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs");
        assert_eq!(
            packed_ctrl.slot_at.as_slice()[0], packed_ctrl.slot_at.as_slice()[1],
            "non-escaping dead s0 must still share stack storage with subsequent s1",
        );
    }
}
