//! Loop-Nest Optimizer: Adjacent Loop Fusion ([`fuse_adjacent_loops`]) and 2D Loop Interchange
//! + L1 Cache Tiling ([`interchange_and_tile_loops`]).
//!
//! - **Adjacent Loop Fusion**: merges consecutive counted loops over the same `[0, n)` iteration
//!   space when Loop 1 produces `tmp[i] = v` and Loop 2 consumes `tmp[j]`, forwarding `v`
//!   directly in SSA registers (eliminating memory reads of `tmp[j]` completely and cutting
//!   branch/IV overhead in half).
//! - **2D Loop Interchange & L1 Cache Tiling**: detects perfectly nested 2D rectangular reduction
//!   loops whose inner induction variable has strided column-major access (`mat[(j * M + i) * e]`)
//!   while the outer induction variable has unit stride (`1`), interchanging them so the inner
//!   loop streams linearly at stride 1 (unlocking 4x SIMD auto-vectorization and hardware
//!   prefetching) and optionally strip-mining into L1-resident tiles of width `tile_size`.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Alloc;

use super::{
    scratch_filled, scratch_vec,
    decode::IntMode::Narrow,
    SimplifyError,
    alias::provably_noalias_bases,
    bce_hoist::{AssumeRel, assumes_prove_ule, collect_dominating_assumes, proven_bounded_max},
    counted::{edge_args_in, else_edge_at, within_nest_budget},
    dce::{
        EmitVal, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, dead, scratch_owners,
        for_each_use, push_bin_emit, push_br_emit, push_icmp_emit, push_jump_emit,
        clear_code_columns, push_bin, push_iconst, push_inst,
    },
    licm::LoopPass,
    at_u16, at_u32, set_at, to_idx, to_u32,
};
use crate::{
    GuardedVec, Block, BlockKind, Flags, Func, IntCond, Op, Ty, View,
    cfg::{AllPreds, CfgAnalysis},
    polyhedral::{ByteAccess, fusion_independent},
    verify,
};

/// Telemetry returned by [`fuse_adjacent_loops`] and [`interchange_and_tile_loops`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct LoopNestStats {
    /// Number of adjacent loop pairs fused into a single loop.
    pub loops_fused: u32,
    /// Number of 2D strided loop nests interchanged to unit-stride inner order.
    pub loops_interchanged: u32,
    /// Number of interchanged loop nests tiled into L1-resident strips.
    pub loops_tiled: u32,
}

/// Output of [`fuse_adjacent_loops`] and [`interchange_and_tile_loops`].
#[derive(Debug)]
pub struct LoopNestOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: LoopNestStats,
}

// ---------------------------------------------------------------------------
// Low-level LIR emission & inspection helpers
// ---------------------------------------------------------------------------

#[inline]
fn at_u8(s: &[u8], i: usize) -> u8 {
    s.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_bool(s: &[bool], i: usize) -> bool {
    s.get(i).copied().unwrap_or(false)
}

#[inline]
fn same_val_or_const(view: &View<'_>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let ai = to_idx(a);
    let bi = to_idx(b);
    if at_u16(view.tys, ai) != at_u16(view.tys, bi) {
        return false;
    }
    match (Narrow.const_u64(view, ai), Narrow.const_u64(view, bi)) {
        (Some(ca), Some(cb)) => ca == cb,
        (None, None) | (None, Some(_)) | (Some(_), None) => false,
    }
}

/// Checks whether `inst` computes `iv + 1` or `1 + iv`.
fn is_step_one(view: &View<'_>, inst: u32, iv: u32) -> bool {
    let i = to_idx(inst);
    if view.op(i) != Op::Add || view.flags(i) != Flags::NONE {
        return false;
    }
    let at = to_idx(at_u32(view.data, i));
    let (a, b) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
    (a == iv && Narrow.const_u64(view, to_idx(b)) == Some(1))
        || (b == iv && Narrow.const_u64(view, to_idx(a)) == Some(1))
}

/// Parsed loop header branch: `iv < bound` (unsigned or signed).
struct HeaderBranch<'a> {
    iv_inst: u32,
    iv_pos: usize,
    iv_ty: Ty,
    bound: u32,
    is_signed: bool,
    body_blk: u32,
    exit_blk: u32,
    exit_args: GuardedVec<'a, u32>,
    /// True if `Br` takes `then` to `body_blk` and `else` to `exit_blk`.
    body_is_then: bool,
}

fn parse_header_branch<'a>(
    view: &View<'_>,
    header: u32,
    params: &core::ops::Range<usize>,
    wave_alloc: Alloc<'a>,
) -> Option<HeaderBranch<'a>> {
    let term = view.terminator(Block(header));
    if view.op(term) != Op::Br {
        return None;
    }
    // Header body must only contain pure instructions (Icmp + constants).
    for inst in params.end..term {
        if !LoopPass::Nest.is_pure(view.op(inst)) || view.flags(inst) != Flags::NONE {
            return None;
        }
    }
    let at = to_idx(at_u32(view.data, term));
    let cond_val = at_u32(view.extra, at);
    let t_blk = at_u32(view.extra, at + 1);
    let t_argc = to_idx(at_u32(view.extra, at + 2));
    let e_at = else_edge_at(view, at, t_argc)?;
    let e_blk = at_u32(view.extra, e_at);
    let e_argc = to_idx(at_u32(view.extra, e_at + 1));

    let ci = to_idx(cond_val);
    if view.op(ci) != Op::Icmp {
        return None;
    }
    let cat = to_idx(at_u32(view.data, ci));
    let cond = IntCond::from_word(at_u32(view.extra, cat))?;
    let (lhs, rhs) = (at_u32(view.extra, cat + 1), at_u32(view.extra, cat + 2));

    // Exactly one operand can be a parameter: the bound must be invariant.
    // Normalize to IV on the left and index the incoming edges directly.
    let (iv_inst, bound, pred) = match (params.contains(&to_idx(lhs)), params.contains(&to_idx(rhs))) {
        (true, false) => (lhs, rhs, cond),
        (false, true) => (rhs, lhs, cond.swap()),
        (false, false) | (true, true) => return None,
    };
    let iv_pos = to_idx(iv_inst) - params.start;
    let iv_ty = Ty(at_u16(view.tys, to_idx(iv_inst)));
    // Each use of an unfrozen bound can observe different bits.
    if (iv_ty != Ty::I64 && iv_ty != Ty::I32) || t_blk == e_blk || view.op(to_idx(bound)) == Op::Uninit {
        return None;
    }
    let (body_is_then, is_signed) = match pred {
        IntCond::Ult => (true, false),
        IntCond::Slt => (true, true),
        IntCond::Uge => (false, false),
        IntCond::Sge => (false, true),
        IntCond::Eq | IntCond::Ne | IntCond::Ule | IntCond::Ugt | IntCond::Sle | IntCond::Sgt => return None,
    };
    let (body_blk, body_argc, exit_blk, exit_start, exit_argc) = if body_is_then {
        (t_blk, t_argc, e_blk, e_at + 2, e_argc)
    } else {
        (e_blk, e_argc, t_blk, at + 3, t_argc)
    };
    if body_argc != 0 {
        return None;
    }

    let exit_args = edge_args_in(view, exit_start, exit_argc, wave_alloc)?;

    Some(HeaderBranch {
        iv_inst,
        iv_pos,
        iv_ty,
        bound,
        is_signed,
        body_blk,
        exit_blk,
        exit_args,
        body_is_then,
    })
}

// ---------------------------------------------------------------------------
// Pass 1: Adjacent Loop Fusion (`fuse_adjacent_loops`)
// ---------------------------------------------------------------------------

struct SimpleLoop<'a> {
    header: u32,
    body: u32,
    exit: u32,
    exit_args: GuardedVec<'a, u32>,
    body_is_then: bool,
    pre_args: GuardedVec<'a, u32>,
    back_args: GuardedVec<'a, u32>,
    iv_pos: usize,
    iv_inst: u32,
    iv_ty: Ty,
    iv_init: u32,
    iv_next: u32,
    bound: u32,
    is_signed: bool,
}

#[derive(Clone, Copy)]
struct IndexedAccess {
    inst: u32,
    ptr: u32,
    base: u32,
    bytes: ByteAccess,
    ty: Ty,
    store_val: u32,
}

impl IndexedAccess {
    fn same_location(self, other: Self) -> bool {
        self.base == other.base && self.ty == other.ty
            && self.bytes.stride == other.bytes.stride && self.bytes.offset == other.bytes.offset
    }
}

/// Upper envelope of the header bound. Only follow unsigned dominating
/// relations, at most two edges (e.g. n <= cap <= 1024).
fn bound_ceiling(view: &View<'_>, bound: u32, facts: &[AssumeRel]) -> Option<u64> {
    let direct = |v| Narrow.const_u64(view, to_idx(v)).or_else(|| proven_bounded_max(view, v));
    let upper = |v, f: &AssumeRel| {
        if f.a == v && matches!(f.cond, IntCond::Ult | IntCond::Ule | IntCond::Eq) {
            Some(f.b)
        } else if f.b == v && matches!(f.cond, IntCond::Ugt | IntCond::Uge | IntCond::Eq) {
            Some(f.a)
        } else {
            None
        }
    };
    if let Some(c) = direct(bound) {
        return Some(c);
    }
    for mid in facts.iter().filter_map(|f| upper(bound, f)) {
        if let Some(c) = direct(mid).or_else(|| facts.iter().filter_map(|f| upper(mid, f)).find_map(direct)) {
            return Some(c);
        }
    }
    super::alias::is_narrow_u32(view, bound).then_some(u64::from(u32::MAX))
}

/// Decode a positive stride without assuming shift/multiply or signed
/// PtrAdd deltas are mathematical integers until their widths are checked.
fn byte_stride(view: &View<'_>, mut cur: u32, iv: u32, last: u64) -> Option<i64> {
    let mut scale = 1u64;
    let bits = Ty(at_u16(view.tys, to_idx(cur))).bits(view.head.ptr_bits);
    if !matches!(bits, 32 | 64) {
        return None;
    }
    let max = (1u64 << (bits - 1)) - 1;
    for _ in 0..8 {
        if cur == iv {
            return i64::try_from(scale).ok().filter(|_| last.checked_mul(scale).is_some_and(|x| x <= max));
        }
        let i = to_idx(cur);
        let op = view.op(i);
        if matches!(op, Op::Zext | Op::Sext) {
            let src_bits = Ty(at_u16(view.tys, to_idx(iv))).bits(view.head.ptr_bits);
            if at_u32(view.data, i) != iv || !(1..bits).contains(&src_bits)
                || (op == Op::Sext && last >= 1u64 << (src_bits - 1))
            {
                return None;
            }
            cur = iv;
            continue;
        }
        if !matches!(op, Op::Mul | Op::Shl) {
            return None;
        }
        let at = to_idx(at_u32(view.data, i));
        let (a, b) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
        let (next, factor) = if let Some(k) = Narrow.const_u64(view, to_idx(b)) {
            if op == Op::Shl && k >= u64::from(bits) {
                return None;
            }
            (a, if op == Op::Shl { 1u64 << k } else { k })
        } else if op == Op::Mul {
            (b, Narrow.const_u64(view, to_idx(a))?)
        } else {
            return None;
        };
        scale = scale.checked_mul(factor)?;
        cur = next;
    }
    None
}

fn match_indexed_access(
    view: &View<'_>, inst: usize, iv: u32, last: u64,
    inst_block: &[u32], in_loop: impl Fn(u32) -> bool,
) -> Option<IndexedAccess> {
    if view.flags(inst).contains(Flags::VOLATILE) {
        return None;
    }
    let at = to_idx(at_u32(view.data, inst));
    let store = view.op(inst) == Op::Store;
    let store_val = if store { at_u32(view.extra, at) } else { NONE };
    let ty = Ty(at_u16(view.tys, if store { to_idx(store_val) } else { inst }));
    if !ty.is_scalar() || !(ty.is_int() || ty.is_float()) {
        return None;
    }
    let ptr_at = at + usize::from(store);
    let ptr = at_u32(view.extra, ptr_at);
    let offset = i64::from(i32::from_le_bytes(at_u32(view.extra, ptr_at + 1).to_le_bytes()));
    // The displacement proof uses the generic 64-bit address space. A
    // workgroup pointer, for example, need not use that address width.
    if view.op(to_idx(ptr)) != Op::PtrAdd || Ty(at_u16(view.tys, to_idx(ptr))) != Ty::PTR {
        return None;
    }
    let pat = to_idx(at_u32(view.data, to_idx(ptr)));
    let base = at_u32(view.extra, pat);
    if in_loop(at_u32(inst_block, to_idx(base))) {
        return None;
    }
    let stride = byte_stride(view, at_u32(view.extra, pat + 1), iv, last)?;
    let bits = ty.bits(view.head.ptr_bits);
    if !matches!(bits, 8 | 16 | 32 | 64) {
        return None;
    }
    let width = i64::from(bits / 8);
    // Include the last byte, not just the starting address. All relative
    // displacements now fit i64, including negative load/store immediates.
    // A second nonnegative i64 column delta therefore cannot wrap through
    // zero modulo 2^64 and overlap the first column in separate_columns.
    let final_byte = i128::from(stride) * i128::from(last) + i128::from(offset) + i128::from(width - 1);
    if stride < width || final_byte > i128::from(i64::MAX) {
        return None;
    }
    let bytes = ByteAccess { stride, offset, width };
    Some(IndexedAccess { inst: to_u32(inst), ptr, base, bytes, ty, store_val })
}

/// A symbolic column must start at a nonnegative, representable byte
/// displacement. INBOUNDS alone permits negative deltas from interior bases.
fn separate_columns(
    view: &View<'_>, low: IndexedAccess, high: IndexedAccess, bound: u32, facts: &[AssumeRel],
) -> bool {
    if view.op(to_idx(high.base)) != Op::PtrAdd || low.bytes.offset != 0 || high.bytes.offset != 0 {
        return false;
    }
    let at = to_idx(at_u32(view.data, to_idx(high.base)));
    if at_u32(view.extra, at) != low.base {
        return false;
    }
    let off = at_u32(view.extra, at + 1);
    if let Some(delta) = super::decode::const_i64(view, to_idx(off)) {
        return bound_ceiling(view, bound, facts).is_some_and(|n| {
            i128::from(n) * i128::from(low.bytes.stride) <= i128::from(delta)
        });
    }
    let slab = super::alias::decompose_slab_ptr(view, high.base, 0);
    let Some(cap) = slab.sym_var else { return false };
    if !slab.exact || slab.root != low.base || slab.const_off != 0
        || !(cap == bound || assumes_prove_ule(view, facts, bound, cap))
    {
        return false;
    }
    let Some(max) = bound_ceiling(view, cap, facts) else { return false };
    byte_stride(view, off, cap, max).is_some_and(|stride| stride >= low.bytes.stride)
}

/// Prove a bounded private store, then distinguish a live stream from one
/// whose reads are all forwarded. A direct load may observe the slot later
/// without exposing its address outside this invocation.
fn private_stream(view: &View<'_>, store: IndexedAccess, ptr_base: &[u32], forward: &[u32], last: u64) -> Option<bool> {
    let base = to_idx(store.base);
    if view.op(base) != Op::SlotAddr {
        return None;
    }
    let slot = at_u32(view.data, base);
    let rec = view.slots.get(to_idx(slot))?;
    let bytes = store.bytes;
    if !matches!(crate::func::SlotKind::from_byte(rec.kind), Some(crate::func::SlotKind::Temp | crate::func::SlotKind::Named))
        || bytes.offset < 0
        || i128::from(bytes.stride) * i128::from(last) + i128::from(bytes.offset) + i128::from(bytes.width)
            > i128::from(rec.size)
    {
        return None;
    }
    let mut dead = true;
    for inst in 0..view.len() {
        if inst != base && view.op(inst) == Op::SlotAddr && at_u32(view.data, inst) == slot {
            return None;
        }
        if matches!(view.op(inst), Op::SlotLive | Op::SlotDead) && at_u32(view.data, inst) == slot {
            return None;
        }
        let mut safe = true;
        for_each_use(view, inst, |v| {
            if v == store.base {
                if view.op(inst) == Op::Load {
                    dead = false;
                } else {
                    safe &= at_u32(ptr_base, inst) == v;
                }
            } else if at_u32(ptr_base, to_idx(v)) == store.base {
                safe &= inst == to_idx(store.inst) || at_u32(forward, inst) != NONE;
            }
        });
        if !safe {
            return None;
        }
    }
    Some(dead)
}

/// Parses a single counted loop `(header, body)` given its entering predecessor `enter_pred` and
/// incoming argument list `pre_args`.
fn parse_simple_loop<'a, A: Allocator + Copy>(
    view: &View<'_>,
    header: u32,
    enter_pred: u32,
    pre_args: GuardedVec<'a, u32>,
    preds: &AllPreds<A>,
    inst_block: &[u32],
    wave_alloc: Alloc<'a>,
) -> Option<SimpleLoop<'a>> {
    if header == 0 || view.block_kind(Block(header)) != BlockKind::Normal {
        return None;
    }
    let h_preds = preds.get(to_idx(header))?;
    if h_preds.len() != 2 {
        return None;
    }
    let (p0, p1) = (*h_preds.first()?, *h_preds.get(1)?);
    let body = if p0 == enter_pred {
        p1
    } else if p1 == enter_pred {
        p0
    } else {
        return None;
    };
    if body == 0 || body == header || view.block_kind(Block(body)) != BlockKind::Normal {
        return None;
    }
    let b_preds = preds.get(to_idx(body))?;
    if b_preds.len() != 1 || b_preds.first().copied() != Some(header) {
        return None;
    }
    let body_term = view.terminator(Block(body));
    if view.op(body_term) != Op::Jump {
        return None;
    }
    let bat = to_idx(at_u32(view.data, body_term));
    if at_u32(view.extra, bat) != header {
        return None;
    }
    let h_params = view.params(Block(header));
    let b_argc = to_idx(at_u32(view.extra, bat + 1));
    if h_params.is_empty() || b_argc != h_params.len() || pre_args.len() != h_params.len() {
        return None;
    }
    let back_args = edge_args_in(view, bat + 2, b_argc, wave_alloc)?;

    let hb = parse_header_branch(view, header, &h_params, wave_alloc)?;
    let iv_next = at_u32(&back_args, hb.iv_pos);
    let bound_b = at_u32(inst_block, to_idx(hb.bound));
    if hb.body_blk != body || bound_b == header || bound_b == body
        || at_u32(inst_block, to_idx(iv_next)) != body || !is_step_one(view, iv_next, hb.iv_inst)
    {
        return None;
    }
    let iv_init = at_u32(&pre_args, hb.iv_pos);
    if view.op(to_idx(iv_init)) == Op::Uninit {
        return None;
    }
    Some(SimpleLoop {
        header,
        body,
        exit: hb.exit_blk,
        exit_args: hb.exit_args,
        body_is_then: hb.body_is_then,
        pre_args,
        back_args,
        iv_pos: hb.iv_pos,
        iv_inst: hb.iv_inst,
        iv_ty: hb.iv_ty,
        iv_init,
        iv_next,
        bound: hb.bound,
        is_signed: hb.is_signed,
    })
}

struct FusionPlan<'a> {
    pre1: u32,
    loop1: SimpleLoop<'a>,
    /// Optional pure connector block (`loop1.exit == connector` jumping to `loop2.header`).
    connector: Option<u32>,
    loop2: SimpleLoop<'a>,
    /// Per instruction index of `view`: `NONE`, or the SSA value in `body1` forwarded directly to
    /// replace a load in `body2`.
    forward: GuardedVec<'a, u32>,
    omit: GuardedVec<'a, bool>,
}

fn find_fusion_candidate<'a, A: Allocator + Copy>(view: &View<'_>, alloc: &A, wave_alloc: Alloc<'a>) -> Option<FusionPlan<'a>> {
    let blocks = view.blocks();
    let len = view.len();
    // At most eight rewrites, eight candidate pairs per scan, twelve
    // memory operations per pair and a fixed solver budget per conflict.
    if blocks < 5 || !within_nest_budget(view) || view.head.ptr_bits != 64 {
        return None;
    }
    let inst_block = scratch_owners(view, wave_alloc);
    let mut candidates = 8usize;
    let cfg = CfgAnalysis::build(view, *alloc);
    let preds = AllPreds::from_cfg(&cfg, *alloc);

    for h1 in 1..blocks {
        let header1 = to_u32(h1);
        let Some(h1_preds) = preds.get(h1) else {
            continue;
        };
        if h1_preds.len() != 2 || !cfg.is_reachable(header1) {
            continue;
        }
        // Identify `pre1` as the predecessor of `header1` whose terminator is `Jump(header1)` and
        // is not the single-pred body block.
        let mut pre1 = NONE;
        for &p in h1_preds {
            if let Some(pp) = preds.get(to_idx(p)) {
                if pp.len() == 1 && pp.first().copied() == Some(header1) {
                    continue;
                }
            }
            if view.op(view.terminator(Block(p))) == Op::Jump {
                pre1 = p;
            }
        }
        if pre1 == NONE {
            continue;
        }
        let p1_term = view.terminator(Block(pre1));
        let p1_at = to_idx(at_u32(view.data, p1_term));
        if at_u32(view.extra, p1_at) != header1 {
            continue;
        }
        let p1_argc = to_idx(at_u32(view.extra, p1_at + 1));
        let pre1_args = edge_args_in(view, p1_at + 2, p1_argc, wave_alloc)?;

        let Some(loop1) = parse_simple_loop(view, header1, pre1, pre1_args, &preds, &inst_block, wave_alloc) else {
            continue;
        };

        // Check how `loop1.exit` connects to `loop2`:
        // Case A: `loop1.exit` is a pure single-predecessor preheader jumping to `header2`.
        // Case B: `loop1.exit == header2` directly.
        let (connector, header2, enter_pred2, pre2_args) = {
            let ex = loop1.exit;
            if view.block_kind(Block(ex)) != BlockKind::Normal {
                continue;
            }
            let Some(ex_preds) = preds.get(to_idx(ex)) else {
                continue;
            };
            if ex_preds.len() == 1 && ex_preds.first().copied() == Some(loop1.header) {
                let ex_range = view.block(Block(ex));
                let ex_params = view.params(Block(ex));
                let ex_term = ex_range.end - 1;
                if !ex_params.is_empty() || view.op(ex_term) != Op::Jump {
                    continue;
                }
                let mut conn_ok = true;
                for inst in ex_range.start..ex_term {
                    if !LoopPass::Nest.is_pure(view.op(inst)) || view.flags(inst) != Flags::NONE {
                        conn_ok = false;
                        break;
                    }
                    for_each_use(view, inst, |v| {
                        let b = at_u32(&inst_block, to_idx(v));
                        if b == loop1.header || b == loop1.body {
                            conn_ok = false;
                        }
                    });
                }
                if !conn_ok {
                    continue;
                }
                let jat = to_idx(at_u32(view.data, ex_term));
                let h2 = at_u32(view.extra, jat);
                let argc2 = to_idx(at_u32(view.extra, jat + 1));
                let args2 = edge_args_in(view, jat + 2, argc2, wave_alloc)?;
                for &a in args2.iter() {
                    let b = at_u32(&inst_block, to_idx(a));
                    if b == loop1.header || b == loop1.body {
                        conn_ok = false;
                    }
                }
                if !conn_ok {
                    continue;
                }
                (Some(ex), h2, ex, args2)
            } else if ex_preds.len() == 2 {
                // Direct edge `header1 -> header2`: ensure `exit_args` don't depend on loop1.
                let mut ok = true;
                for &a in loop1.exit_args.iter() {
                    let b = at_u32(&inst_block, to_idx(a));
                    if b == loop1.header || b == loop1.body {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                let mut args2: GuardedVec<'_, u32> = scratch_vec(loop1.exit_args.len(), wave_alloc);
                for &a in loop1.exit_args.iter() {
                    with alloc = wave_alloc { args2.push(a) };
                }
                (None, ex, loop1.header, args2)
            } else {
                continue;
            }
        };

        if connector == Some(0) || header2 == loop1.header || header2 == loop1.body || header2 == pre1 {
            continue;
        }
        let Some(loop2) = parse_simple_loop(view, header2, enter_pred2, pre2_args, &preds, &inst_block, wave_alloc) else {
            continue;
        };
        if loop2.body == loop1.header || loop2.body == loop1.body || loop2.body == pre1 {
            continue;
        }

        candidates = candidates.checked_sub(1)?;
        // Trip count, IV type, signedness, and start value must match identically!
        if loop1.iv_ty != loop2.iv_ty
            || loop1.is_signed != loop2.is_signed
            || !same_val_or_const(view, loop1.iv_init, loop2.iv_init)
            || !same_val_or_const(view, loop1.bound, loop2.bound)
        {
            continue;
        }

        let in_either_loop = |b: u32| {
            b == loop1.header
                || b == loop1.body
                || b == loop2.header
                || b == loop2.body
                || connector == Some(b)
        };
        if in_either_loop(at_u32(&inst_block, to_idx(loop1.bound))) {
            continue;
        }

        // Analyze the enclosing [0, bound) even for a nonzero start.
        if in_either_loop(loop2.exit) || (loop1.is_signed
            && !super::decode::const_i64(view, to_idx(loop1.iv_init)).is_some_and(|c| c >= 0))
        {
            continue;
        }
        let facts = collect_dominating_assumes(view, &cfg, pre1, wave_alloc);
        if facts.len() > 32 {
            continue;
        }
        let Some(ceiling) = bound_ceiling(view, loop1.bound, &facts) else { continue };
        let Some(last) = ceiling.checked_sub(1) else { continue };
        let Ok(last_iv) = i64::try_from(last) else { continue };
        let mut accesses: GuardedVec<'_, IndexedAccess> = scratch_vec(0, wave_alloc);
        let mut legal = true;
        for lp in [&loop1, &loop2] {
            let header = view.params(Block(lp.header)).end..view.terminator(Block(lp.header));
            let body = view.block(Block(lp.body)).start..view.terminator(Block(lp.body));
            for inst in header.chain(body) {
                let op = view.op(inst);
                if matches!(op, Op::Load | Op::Store) {
                    if accesses.len() == 12 {
                        legal = false;
                        break;
                    }
                    let Some(acc) = match_indexed_access(view, inst, lp.iv_inst, last, &inst_block, in_either_loop)
                    else {
                        legal = false;
                        break;
                    };
                    with alloc = wave_alloc { accesses.push(acc) };
                } else if !LoopPass::Nest.is_pure(op) {
                    legal = false;
                    break;
                }
            }
        }
        if !legal || accesses.is_empty() {
            continue;
        }
        // A use of the producer's final IV or accumulator would instead
        // observe its current value after moving the consumer into the loop.
        for block in [loop2.header, loop2.body] {
            for inst in view.block(Block(block)) {
                for_each_use(view, inst, |v| {
                    let owner = at_u32(&inst_block, to_idx(v));
                    if owner == loop1.header || owner == loop1.body {
                        legal = false;
                    }
                });
            }
        }
        if !legal {
            continue;
        }

        let mut forward = scratch_filled(len, NONE, wave_alloc);
        let mut omit = scratch_filled(len, false, wave_alloc);
        let producer = |a: IndexedAccess| at_u32(&inst_block, to_idx(a.inst)) == loop1.body;
        // Each PtrAdd has just one base. Track the earliest consumer store
        // separately by base, preserving the instruction-order clobber test.
        let mut ptr_base = scratch_filled(len, NONE, wave_alloc);
        let mut first_write = scratch_filled(len, NONE, wave_alloc);
        for &a in accesses.iter() {
            set_at(&mut ptr_base, to_idx(a.ptr), a.base);
            if !producer(a) && a.store_val != NONE {
                let base = to_idx(a.base);
                let earliest = at_u32(&first_write, base).min(a.inst);
                set_at(&mut first_write, base, earliest);
            }
        }
        // The vector is in execution order, including when blocks are laid
        // out in reverse. Require disjoint bases or a common coordinate
        // system. In a body reject recurrences and ambiguous reaching stores.
        'pairs: for (index, &a) in accesses.iter().enumerate() {
            for &b in accesses.iter().skip(index + 1) {
                if a.store_val == NONE && b.store_val == NONE {
                    continue;
                }
                if a.base != b.base {
                    if provably_noalias_bases(view, a.base, b.base)
                        || separate_columns(view, a, b, loop1.bound, &facts)
                        || separate_columns(view, b, a, loop1.bound, &facts)
                    {
                        continue;
                    }
                    legal = false;
                    break 'pairs;
                }
                let across = producer(a) != producer(b);
                let safe = with alloc = wave_alloc {
                    fusion_independent(a.bytes, b.bytes, last_iv)
                        && (across || fusion_independent(b.bytes, a.bytes, last_iv))
                };
                if !safe || (!across && a.store_val != NONE && b.store_val != NONE) {
                    legal = false;
                    break 'pairs;
                }
                if across && a.store_val != NONE && b.store_val == NONE && a.same_location(b) {
                    // A consumer write before this read may already have
                    // replaced its bytes. Leave such reads in memory.
                    if at_u32(&first_write, to_idx(b.base)) >= b.inst {
                        set_at(&mut forward, to_idx(b.inst), a.store_val);
                    }
                }
            }
        }
        if !legal {
            continue;
        }
        // A consumer fault must not skip later producer writes, and an
        // early consumer write must not precede a producer fault. If the
        // consumer still touches memory, cross only bounded private stores.
        let crosses_memory = last != 0 && accesses.iter().any(|&a| {
            !producer(a) && at_u32(&forward, to_idx(a.inst)) == NONE
        });
        for &a in accesses.iter() {
            if producer(a) {
                let private = if a.store_val == NONE {
                    None
                } else {
                    private_stream(view, a, &ptr_base, &forward, last)
                };
                if crosses_memory && private.is_none() {
                    legal = false;
                    break;
                }
                set_at(&mut omit, to_idx(a.inst), private == Some(true));
            }
        }
        if !legal {
            continue;
        }

        return Some(FusionPlan {
            pre1,
            loop1,
            connector,
            loop2,
            forward,
            omit,
        });
    }

    None
}

/// Fuses consecutive counted loops over the same `[0, n)` trip count into a single loop,
/// forwarding producer stores (`tmp[i] = v`) directly in SSA registers to eliminate consumer
/// loads (`x = tmp[j]`).
///
/// `HotPgo` selects `OptTier::Release` and thus `EmitProfile::Opt`.
/// For functions with loops and auto-vectorization enabled, the emitter's
/// `run_opt_loop_and_late_passes_with_loops` calls `hoist_loop_bounds_checks`
/// before fusion, then `interchange_and_tile_loops` with tiling disabled.
/// RVSDG strategies A and B also run both nest rewrites. The lean `MidOpt`
/// profile and the generic `stage::simplify` omit these rewrites.
///
/// Fusion considers 64-bit functions with 5–128 blocks, at most 2,048
/// instructions and 8,192 extra words. Up to eight scans each consider
/// eight pairs, 32 dominating facts and 12 memory accesses per pair.
pub fn fuse_adjacent_loops<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<LoopNestOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut cur = view.to_func_in(alloc);
    let mut fused_count = 0u32;

    for _ in 0..8 {
        let Some(plan) = find_fusion_candidate(&cur.view(), &alloc, wave_alloc) else {
            break;
        };
        let v = cur.view();
        let blocks = v.blocks();
        let len = v.len();

        let is_removed = |b: usize| -> bool {
            let bu = to_u32(b);
            bu == plan.loop2.header || bu == plan.loop2.body || plan.connector == Some(bu)
        };

        let mut blk_map = scratch_filled(blocks, NONE, wave_alloc);
        let mut next_blk = 0u32;
        for b in 0..blocks {
            if !is_removed(b) {
                set_at(&mut blk_map, b, next_blk);
                next_blk += 1;
            }
        }

        let mut func = v.to_func_in(alloc);
        clear_code_columns(&mut func);
        let mut val_map = scratch_filled(len, NONE, wave_alloc);
        let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);

        let h1_params = v.params(Block(plan.loop1.header));
        let h2_params = v.params(Block(plan.loop2.header));
        let h1_new = at_u32(&blk_map, to_idx(plan.loop1.header));
        let b1_new = at_u32(&blk_map, to_idx(plan.loop1.body));
        let exit2_new = at_u32(&blk_map, to_idx(plan.loop2.exit));

        for b in 0..blocks {
            if is_removed(b) {
                continue;
            }
            let bu = to_u32(b);
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(at_u8(v.block_kinds, b));
            let range = v.block(Block(bu));

            if bu == plan.pre1 {
                let term = range.end - 1;
                for inst in range.start..term {
                    let mapped = copy_remapped_with_fixups(&v, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(&mut val_map, inst, mapped);
                }
                // Hoist connector's pure setup instructions (e.g., `init_acc = iconst 0`) into `pre1`.
                if let Some(conn) = plan.connector {
                    let cr = v.block(Block(conn));
                    for inst in cr.start..(cr.end - 1) {
                        let mapped = copy_remapped_with_fixups(&v, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                        set_at(&mut val_map, inst, mapped);
                    }
                }
                let mut fused_pre_args: GuardedVec<'_, EmitVal> = scratch_vec(plan.loop1.pre_args.len().saturating_add(plan.loop2.pre_args.len()).min(len), wave_alloc);
                for &a in plan.loop1.pre_args.iter() {
                    with alloc = wave_alloc { fused_pre_args.push(EmitVal::resolve(&val_map, a)) };
                }
                for (pos, &a) in plan.loop2.pre_args.iter().enumerate() {
                    if pos != plan.loop2.iv_pos {
                        with alloc = wave_alloc { fused_pre_args.push(EmitVal::resolve(&val_map, a)) };
                    }
                }
                push_jump_emit(&mut func, h1_new, &fused_pre_args, &mut fixups);
            } else if bu == plan.loop1.header {
                let term = range.end - 1;
                // Emit `header1` params, then `header2` non-IV params.
                for p in h1_params.start..h1_params.end {
                    let mapped = copy_remapped_with_fixups(&v, p, &val_map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(&mut val_map, p, mapped);
                }
                let iv1_mapped = at_u32(&val_map, to_idx(plan.loop1.iv_inst));
                set_at(&mut val_map, to_idx(plan.loop2.iv_inst), iv1_mapped);
                for pos in 0..h2_params.len() {
                    if pos != plan.loop2.iv_pos {
                        let p2 = h2_params.start + pos;
                        let new_p = push_inst(&mut func, Op::Param, Flags::NONE, Ty(at_u16(v.tys, p2)), 0, 0);
                        set_at(&mut val_map, p2, new_p);
                    }
                }
                // Copy `header1` condition instructions.
                for inst in h1_params.end..term {
                    let mapped = copy_remapped_with_fixups(&v, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(&mut val_map, inst, mapped);
                }
                // Retain header computations used by the consumer or its exit.
                for inst in h2_params.end..v.terminator(Block(plan.loop2.header)) {
                    let mapped = copy_remapped_with_fixups(&v, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(&mut val_map, inst, mapped);
                }
                let br_at = to_idx(at_u32(v.data, term));
                let cond_emit = EmitVal::resolve(&val_map, at_u32(v.extra, br_at));
                let mut exit2_args_new: GuardedVec<'_, EmitVal> = scratch_vec(plan.loop2.exit_args.len(), wave_alloc);
                for &ea in plan.loop2.exit_args.iter() {
                    with alloc = wave_alloc { exit2_args_new.push(EmitVal::resolve(&val_map, ea)) };
                }
                if plan.loop1.body_is_then {
                    push_br_emit(&mut func, cond_emit, b1_new, &[], exit2_new, &exit2_args_new, &mut fixups);
                } else {
                    push_br_emit(&mut func, cond_emit, exit2_new, &exit2_args_new, b1_new, &[], &mut fixups);
                }
            } else if bu == plan.loop1.body {
                let term1 = range.end - 1;
                for inst in range.start..term1 {
                    if at_bool(&plan.omit, inst) {
                        continue;
                    }
                    let mapped = copy_remapped_with_fixups(&v, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(&mut val_map, inst, mapped);
                }
                let r2 = v.block(Block(plan.loop2.body));
                let term2 = r2.end - 1;
                for inst in r2.start..term2 {
                    if inst == to_idx(plan.loop2.iv_next) {
                        let next = at_u32(&val_map, to_idx(plan.loop1.iv_next));
                        set_at(&mut val_map, inst, next);
                        continue;
                    }
                    if at_u32(&plan.forward, inst) == NONE {
                        let mapped = copy_remapped_with_fixups(&v, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                        set_at(&mut val_map, inst, mapped);
                    }
                }
                let mut fused_back_args: GuardedVec<'_, EmitVal> = scratch_vec(plan.loop1.back_args.len().saturating_add(plan.loop2.back_args.len()).min(len), wave_alloc);
                for &a in plan.loop1.back_args.iter() {
                    with alloc = wave_alloc { fused_back_args.push(EmitVal::resolve(&val_map, a)) };
                }
                for (pos, &a) in plan.loop2.back_args.iter().enumerate() {
                    if pos != plan.loop2.iv_pos {
                        with alloc = wave_alloc { fused_back_args.push(EmitVal::resolve(&val_map, a)) };
                    }
                }
                push_jump_emit(&mut func, h1_new, &fused_back_args, &mut fixups);
            } else {
                for inst in range {
                    let mapped = copy_remapped_with_fixups(&v, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(&mut val_map, inst, mapped);
                }
            }
        }

        // A producer may store a header parameter or an invariant defined
        // later in block order. Resolve all aliases after those definitions
        // exist, including forwarded loads used directly as back-edge args.
        for inst in v.block(Block(plan.loop2.body)) {
            let source = at_u32(&plan.forward, inst);
            if source != NONE {
                let mapped = at_u32(&val_map, to_idx(source));
                set_at(&mut val_map, inst, mapped);
            }
        }
        apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in fuse_adjacent_loops")?;
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
        cur = dead(func.view(), alloc)?;
        fused_count += 1;
    }

    Ok(LoopNestOutput {
        func: cur,
        stats: LoopNestStats {
            loops_fused: fused_count,
            loops_interchanged: 0,
            loops_tiled: 0,
        },
    })
}

// ---------------------------------------------------------------------------
// Pass 2: 2D Loop Interchange + L1 Cache Tiling (`interchange_and_tile_loops`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stride {
    Zero,
    Const(u64),
    Dynamic,
    Complex,
}

impl Stride {
    fn scale_const(self, k: u64) -> Stride {
        if k == 0 {
            return Stride::Zero;
        }
        match self {
            Stride::Zero => Stride::Zero,
            Stride::Const(c) => c.checked_mul(k).map_or(Stride::Complex, Stride::Const),
            Stride::Dynamic => Stride::Dynamic,
            Stride::Complex => Stride::Complex,
        }
    }

    fn scale_dynamic(self) -> Stride {
        match self {
            Stride::Zero => Stride::Zero,
            Stride::Const(_) | Stride::Dynamic => Stride::Dynamic,
            Stride::Complex => Stride::Complex,
        }
    }

    fn combine_add(a: Stride, b: Stride) -> Stride {
        match (a, b) {
            (Stride::Zero, x) | (x, Stride::Zero) => x,
            (
                Stride::Const(_) | Stride::Dynamic | Stride::Complex,
                Stride::Const(_) | Stride::Dynamic | Stride::Complex,
            ) => Stride::Complex,
        }
    }
}

#[derive(Clone, Copy)]
enum StrideBinOp {
    Add,
    Sub,
    Mul { a: u32, b: u32 },
}

#[derive(Clone, Copy)]
enum StrideFrame {
    Empty,
    ShlWait { b: u32 },
    BinWaitLhs { kind: StrideBinOp, rhs: u32, rhs_depth: u32 },
    BinWaitRhs { kind: StrideBinOp, lhs: Stride },
}

/// Computes the byte stride of `target_iv` inside an address or index expression `val` iteratively.
fn analyze_iv_stride(
    view: &View<'_>,
    val: u32,
    target_iv: u32,
    other_iv: u32,
    inst_block: &[u32],
    in_nest: &[bool],
    depth: u32,
) -> Stride {
    let mut frames = [StrideFrame::Empty; 16];
    let mut sp = 0usize;
    let mut cur_val = val;
    let mut cur_depth = depth;

    // A shared expression DAG can expand exponentially even at depth 12.
    for _ in 0..256 {
        let mut res = loop {
            if cur_depth > 12 {
                break Stride::Complex;
            }
            if cur_val == target_iv {
                break Stride::Const(1);
            }
            let vi = to_idx(cur_val);
            if cur_val == other_iv || !at_bool(in_nest, to_idx(at_u32(inst_block, vi))) {
                break Stride::Zero;
            }
            let op = view.op(vi);
            if matches!(op, Op::Iconst | Op::IconstWide) {
                break Stride::Zero;
            }
            cur_depth += 1;
            if matches!(op, Op::Zext | Op::Sext | Op::Trunc) {
                cur_val = at_u32(view.data, vi);
                continue;
            }
            if !matches!(op, Op::Add | Op::PtrAdd | Op::Sub | Op::Shl | Op::Mul) || sp >= frames.len() {
                break Stride::Complex;
            }
            let at = to_idx(at_u32(view.data, vi));
            let (a, b) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
            let frame = if op == Op::Shl {
                StrideFrame::ShlWait { b }
            } else {
                let kind = if op == Op::Sub {
                    StrideBinOp::Sub
                } else if op == Op::Mul {
                    StrideBinOp::Mul { a, b }
                } else {
                    StrideBinOp::Add
                };
                StrideFrame::BinWaitLhs { kind, rhs: b, rhs_depth: cur_depth }
            };
            set_at(&mut frames, sp, frame);
            sp += 1;
            cur_val = a;
        };
        let mut descend_rhs = false;
        while sp > 0 {
            sp -= 1;
            match frames.get(sp).copied().unwrap_or(StrideFrame::Empty) {
                StrideFrame::Empty => return Stride::Complex,
                StrideFrame::ShlWait { b } => {
                    res = if res == Stride::Zero {
                        Stride::Zero
                    } else if let Some(sh) = Narrow.const_u64(view, to_idx(b)).filter(|&sh| sh <= 12) {
                        res.scale_const(1u64 << sh)
                    } else if !at_bool(in_nest, to_idx(at_u32(inst_block, to_idx(b)))) {
                        res.scale_dynamic()
                    } else {
                        Stride::Complex
                    };
                }
                StrideFrame::BinWaitLhs { kind, rhs, rhs_depth } => {
                    set_at(&mut frames, sp, StrideFrame::BinWaitRhs { kind, lhs: res });
                    sp += 1;
                    cur_val = rhs;
                    cur_depth = rhs_depth;
                    descend_rhs = true;
                    break;
                }
                StrideFrame::BinWaitRhs { kind, lhs } => {
                    res = match kind {
                        StrideBinOp::Add => Stride::combine_add(lhs, res),
                        StrideBinOp::Sub => if res == Stride::Zero { lhs } else { Stride::Complex },
                        StrideBinOp::Mul { a, b } => match (lhs, res) {
                            (Stride::Zero, Stride::Zero) => Stride::Zero,
                            (x, Stride::Zero) => {
                                if let Some(k) = Narrow.const_u64(view, to_idx(b)) {
                                    x.scale_const(k)
                                } else if !at_bool(in_nest, to_idx(at_u32(inst_block, to_idx(b)))) {
                                    x.scale_dynamic()
                                } else {
                                    Stride::Complex
                                }
                            }
                            (Stride::Zero, y) => {
                                if let Some(k) = Narrow.const_u64(view, to_idx(a)) {
                                    y.scale_const(k)
                                } else if !at_bool(in_nest, to_idx(at_u32(inst_block, to_idx(a)))) {
                                    y.scale_dynamic()
                                } else {
                                    Stride::Complex
                                }
                            }
                            (
                                Stride::Const(_) | Stride::Dynamic | Stride::Complex,
                                Stride::Const(_) | Stride::Dynamic | Stride::Complex,
                            ) => Stride::Complex,
                        },
                    };
                }
            }
        }
        if !descend_rhs {
            return res;
        }
    }
    Stride::Complex
}

#[inline]
fn is_assoc_comm_reduction(op: Op, flags: Flags) -> bool {
    (matches!(op, Op::Add | Op::Mul | Op::Xor | Op::Or | Op::And) && flags == Flags::NONE)
        || (matches!(op, Op::Fadd | Op::Fmul) && flags.contains(Flags::REASSOC))
}

#[derive(Clone, Copy, Debug)]
struct NestReduction {
    outer_param_inst: u32,
    inner_param_inst: u32,
    init_val: u32,
    update_inst: u32,
    ty: Ty,
}

struct InterchangePlan<'a> {
    preheader: u32,
    inner_pre: Option<u32>,
    exit: u32,
    exit_args: GuardedVec<'a, u32>,
    iv_ty: Ty,
    is_signed: bool,
    outer_iv: u32,
    outer_init: u32,
    outer_bound: u32,
    inner_iv: u32,
    inner_init: u32,
    inner_bound: u32,
    reductions: GuardedVec<'a, NestReduction>,
    /// Instructions in `inner_body` hoisted into the new outer loop body (`j_body`).
    hoisted_j_insts: GuardedVec<'a, u32>,
    /// Remaining payload instructions executed inside the new unit-stride inner loop (`i_body`).
    payload_insts: GuardedVec<'a, u32>,
    /// Mask of blocks belonging to the original 2D loop nest.
    in_nest: GuardedVec<'a, bool>,
}

fn find_interchange_candidate<'a, A: Allocator + Copy>(
    view: &View<'_>,
    alloc: &A,
    wave_alloc: Alloc<'a>,
) -> Option<InterchangePlan<'a>> {
    let blocks = view.blocks();
    let len = view.len();
    if blocks < 5 || !within_nest_budget(view) {
        return None;
    }
    // One rewrite, at most eight candidate nests, twelve loads per nest.
    let mut candidates = 8usize;
    let cfg = CfgAnalysis::build(view, *alloc);
    let preds = AllPreds::from_cfg(&cfg, *alloc);
    let inst_block = scratch_owners(view, wave_alloc);

    for oh in 1..blocks {
        let outer_hdr = to_u32(oh);
        let Some(oh_preds) = preds.get(oh) else {
            continue;
        };
        if view.block_kind(Block(outer_hdr)) != BlockKind::Normal || oh_preds.len() != 2
            || !cfg.is_reachable(outer_hdr)
        {
            continue;
        }
        // Identify `preheader` (outside) and `outer_latch` (back-edge) of `outer_hdr`.
        let (Some(&p0), Some(&p1)) = (oh_preds.first(), oh_preds.get(1)) else {
            continue;
        };
        let (preheader, outer_latch) = if p0 < outer_hdr && p1 >= outer_hdr {
            (p0, p1)
        } else if p1 < outer_hdr && p0 >= outer_hdr {
            (p1, p0)
        } else {
            continue;
        };
        if view.block_kind(Block(outer_latch)) != BlockKind::Normal {
            continue;
        }
        let pre_term = view.terminator(Block(preheader));
        let latch_term = view.terminator(Block(outer_latch));
        if view.op(pre_term) != Op::Jump || view.op(latch_term) != Op::Jump {
            continue;
        }
        let pre_at = to_idx(at_u32(view.data, pre_term));
        let lat_at = to_idx(at_u32(view.data, latch_term));
        if at_u32(view.extra, pre_at) != outer_hdr || at_u32(view.extra, lat_at) != outer_hdr {
            continue;
        }
        let oh_params = view.params(Block(outer_hdr));
        let oh_pc = oh_params.len();
        if oh_pc < 2
            || to_idx(at_u32(view.extra, pre_at + 1)) != oh_pc
            || to_idx(at_u32(view.extra, lat_at + 1)) != oh_pc
        {
            continue;
        }

        let Some(outer_hb) = parse_header_branch(view, outer_hdr, &oh_params, wave_alloc) else {
            continue;
        };
        let outer_iv = outer_hb.iv_inst;
        let outer_iv_pos = outer_hb.iv_pos;
        let back_v = at_u32(view.extra, lat_at + 2 + outer_iv_pos);
        if at_u32(&inst_block, to_idx(back_v)) != outer_latch || !is_step_one(view, back_v, outer_iv) {
            continue;
        }
        let iv_ty = outer_hb.iv_ty;
        let outer_init = at_u32(view.extra, pre_at + 2 + outer_iv_pos);
        if view.op(to_idx(outer_init)) == Op::Uninit {
            continue;
        }
        let outer_bound = outer_hb.bound;
        let exit = outer_hb.exit_blk;
        let enter_target = outer_hb.body_blk;

        // `enter_target` is either `inner_pre` (pure setup block jumping to `inner_hdr`) or `inner_hdr` itself.
        let (inner_pre, inner_hdr, inner_enter_pred, inner_pre_args) =
            if enter_target != 0 && preds.get(to_idx(enter_target)).is_some_and(|p| p == [outer_hdr]) {
                let ip = enter_target;
                if view.block_kind(Block(ip)) != BlockKind::Normal || !view.params(Block(ip)).is_empty() {
                    continue;
                }
                let ip_range = view.block(Block(ip));
                let ip_term = ip_range.end - 1;
                if view.op(ip_term) != Op::Jump {
                    continue;
                }
                let mut pure_ok = true;
                for inst in ip_range.start..ip_term {
                    // Setup moves before the outer condition, even for an empty rectangle.
                    if !matches!(view.op(inst), Op::Iconst | Op::IconstWide) {
                        pure_ok = false;
                        break;
                    }
                }
                if !pure_ok {
                    continue;
                }
                let jat = to_idx(at_u32(view.data, ip_term));
                let ih = at_u32(view.extra, jat);
                let argc = to_idx(at_u32(view.extra, jat + 1));
                let args = edge_args_in(view, jat + 2, argc, wave_alloc)?;
                (Some(ip), ih, ip, args)
            } else {
                // Direct `outer_hdr -> inner_hdr` (only when `inner_hdr` receives args from `Br`,
                // which `parse_header_branch` requires empty, so inner_pre is the normal path).
                continue;
            };

        let Some(inner_loop) =
            parse_simple_loop(view, inner_hdr, inner_enter_pred, inner_pre_args, &preds, &inst_block, wave_alloc)
        else {
            continue;
        };
        if inner_loop.exit != outer_latch || !inner_loop.exit_args.is_empty() {
            continue;
        }
        if inner_loop.iv_ty != iv_ty || inner_loop.is_signed != outer_hb.is_signed {
            continue;
        }
        let Some(ol_preds) = preds.get(to_idx(outer_latch)) else {
            continue;
        };
        if ol_preds.len() != 1
            || ol_preds.first().copied() != Some(inner_hdr)
            || !view.params(Block(outer_latch)).is_empty()
        {
            continue;
        }
        // `outer_latch` must only contain pure instructions (computing `i_next`).
        let lat_range = view.block(Block(outer_latch));
        let mut latch_ok = true;
        for inst in lat_range.start..(lat_range.end - 1) {
            if !LoopPass::Nest.is_pure(view.op(inst)) || view.flags(inst) != Flags::NONE {
                latch_ok = false;
                break;
            }
        }
        if !latch_ok {
            continue;
        }

        let inner_body = inner_loop.body;
        candidates = candidates.checked_sub(1)?;
        let mut in_nest = scratch_filled(blocks, false, wave_alloc);
        set_at(&mut in_nest, to_idx(outer_hdr), true);
        if let Some(ip) = inner_pre {
            set_at(&mut in_nest, to_idx(ip), true);
        }
        set_at(&mut in_nest, to_idx(inner_hdr), true);
        set_at(&mut in_nest, to_idx(inner_body), true);
        set_at(&mut in_nest, to_idx(outer_latch), true);

        // Bounds & initial IVs must be invariant outside the ENTIRE loop nest (rectangular space!).
        if at_bool(&in_nest, to_idx(exit)) || at_bool(&in_nest, to_idx(preheader))
            || at_bool(&in_nest, to_idx(at_u32(&inst_block, to_idx(outer_bound))))
            || at_bool(&in_nest, to_idx(at_u32(&inst_block, to_idx(inner_loop.bound))))
            || at_bool(&in_nest, to_idx(at_u32(&inst_block, to_idx(outer_init))))
        {
            continue;
        }
        // `inner_init` may be defined outside the nest OR as a pure constant inside `inner_pre`.
        let ii_blk = at_u32(&inst_block, to_idx(inner_loop.iv_init));
        if at_bool(&in_nest, to_idx(ii_blk)) && inner_pre != Some(ii_blk) {
            continue;
        }

        // Verify all other params of `outer_hdr` and `inner_hdr` are 1-to-1 associative+commutative reductions!
        let ih_params = view.params(Block(inner_hdr));
        if ih_params.len() != oh_pc {
            continue;
        }
        let mut reductions: GuardedVec<'_, NestReduction> = scratch_vec(oh_pc - 1, wave_alloc);
        let mut red_ok = true;
        let mut is_red_update = scratch_filled(len, false, wave_alloc);
        for opos in 0..oh_pc {
            if opos == outer_iv_pos {
                continue;
            }
            let outer_p = to_u32(oh_params.start + opos);
            let init_val = at_u32(view.extra, pre_at + 2 + opos);
            if at_bool(&in_nest, to_idx(at_u32(&inst_block, to_idx(init_val)))) {
                red_ok = false;
                break;
            }
            // The latch indexes the inner parameter directly. Checking its
            // inverse on entry also excludes duplicate accumulator mappings.
            let inner_p = at_u32(view.extra, lat_at + 2 + opos);
            if !ih_params.contains(&to_idx(inner_p)) || inner_p == inner_loop.iv_inst {
                red_ok = false;
                break;
            }
            let ipos = to_idx(inner_p) - ih_params.start;
            if at_u32(&inner_loop.pre_args, ipos) != outer_p {
                red_ok = false;
                break;
            }
            // `inner_body` back-edge updates `inner_p` via an associative+commutative reduction op!
            let upd = at_u32(&inner_loop.back_args, ipos);
            let ui = to_idx(upd);
            // One update cannot serve two accumulators: it would read both.
            if at_u32(&inst_block, ui) != inner_body || at_bool(&is_red_update, ui)
                || !is_assoc_comm_reduction(view.op(ui), view.flags(ui))
            {
                red_ok = false;
                break;
            }
            let uat = to_idx(at_u32(view.data, ui));
            let (ua, ub) = (at_u32(view.extra, uat), at_u32(view.extra, uat + 1));
            // Exactly one accumulator input. Reading the prior row's total
            // in the other operand would change the recurrence on interchange.
            if (ua == inner_p) == (ub == inner_p) || ua == outer_p || ub == outer_p {
                red_ok = false;
                break;
            }
            set_at(&mut is_red_update, ui, true);
            with alloc = wave_alloc { reductions.push(NestReduction {
                outer_param_inst: outer_p,
                inner_param_inst: inner_p,
                init_val,
                update_inst: upd,
                ty: Ty(at_u16(view.tys, to_idx(outer_p))),
            }) };
        }
        if !red_ok || reductions.is_empty() {
            continue;
        }

        // Verify `inner_body` has only pure ops + non-volatile loads (no stores, calls, atomics, traps).
        let ib_range = view.block(Block(inner_body));
        let mut loads = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<usize>| with alloc = wave_alloc { v.free() },
        );
        let mut body_ok = true;
        for inst in ib_range.start..(ib_range.end - 1) {
            let op = view.op(inst);
            if op == Op::Load {
                if loads.len() == 12 || view.flags(inst).contains(Flags::VOLATILE) {
                    body_ok = false;
                    break;
                }
                with alloc = wave_alloc { loads.push(inst) };
            } else if !LoopPass::Nest.is_pure(op) {
                body_ok = false;
                break;
            }
            // The back-edge argument table names the unique permitted user
            // of each inner accumulator. Check every operand once, rejecting
            // cross-reduction reads, partial results and header computations.
            for_each_use(view, inst, |v| {
                let vi = to_idx(v);
                let owner = at_u32(&inst_block, vi);
                if v == inner_loop.iv_next || at_bool(&is_red_update, vi)
                    || (owner == outer_hdr && v != outer_iv)
                    || (owner == inner_hdr && v != inner_loop.iv_inst
                        && (!ih_params.contains(&vi)
                            || at_u32(&inner_loop.back_args, vi - ih_params.start) != to_u32(inst)))
                {
                    body_ok = false;
                }
            });
        }
        if !body_ok || loads.is_empty() {
            continue;
        }

        // Ensure no value defined inside `in_nest` escapes outside except `outer_hdr` reduction params!
        // The exiting branch itself is inside the nest, so its arguments
        // must be checked separately from uses in surviving blocks.
        // Every non-IV header parameter passed the reduction checks above.
        let is_reduction = |v| v != outer_iv && oh_params.contains(&to_idx(v));
        let mut escape_ok = outer_hb.exit_args.iter().all(|&v| {
            !at_bool(&in_nest, to_idx(at_u32(&inst_block, to_idx(v))))
                || is_reduction(v)
        });
        for b in 0..blocks {
            if at_bool(&in_nest, b) {
                continue;
            }
            for inst in view.block(Block(to_u32(b))) {
                for_each_use(view, inst, |v| {
                    if at_bool(&in_nest, to_idx(at_u32(&inst_block, to_idx(v))))
                        && !is_reduction(v)
                    {
                        escape_ok = false;
                    }
                });
            }
        }
        if !escape_ok {
            continue;
        }

        // Profitability check: analyze strides of `outer_iv` (`i`) vs `inner_iv` (`j`) on every load!
        // Interchange is profitable when inner `j` has strictly larger stride than outer `i` (e.g.,
        // `j` is multiplied by `M` -> `Dynamic` or `Const > elem_bytes`, while `i` has constant stride
        // `elem_bytes`), and no load degrades.
        let mut any_improved = false;
        let mut any_regressed = false;
        for &ld in loads.iter() {
            let ptr = at_u32(view.extra, to_idx(at_u32(view.data, ld)));
            let s_outer = analyze_iv_stride(view, ptr, outer_iv, inner_loop.iv_inst, &inst_block, &in_nest, 0);
            let s_inner = analyze_iv_stride(view, ptr, inner_loop.iv_inst, outer_iv, &inst_block, &in_nest, 0);
            match (s_outer, s_inner) {
                (Stride::Const(co), Stride::Dynamic) => any_improved |= co > 0,
                (Stride::Dynamic, Stride::Const(ci)) => any_regressed |= ci > 0,
                (Stride::Const(co), Stride::Const(ci)) => {
                    any_improved |= co > 0 && ci > co;
                    any_regressed |= ci > 0 && co > ci;
                }
                (Stride::Dynamic, Stride::Dynamic)
                | (Stride::Zero | Stride::Complex, Stride::Zero | Stride::Complex | Stride::Const(_) | Stride::Dynamic)
                | (Stride::Const(_) | Stride::Dynamic, Stride::Zero | Stride::Complex) => {}
            }
        }
        if !any_improved || any_regressed {
            continue;
        }

        // Partition `inner_body` instructions into `j`-only hoistable invariants (computed once per
        // outer `j` row) vs inner-loop payload instructions (executed at unit stride along `i`).
        let mut is_hoisted = scratch_filled(len, false, wave_alloc);
        let mut hoisted_j_insts: GuardedVec<'_, u32> = scratch_vec(0, wave_alloc);
        let mut payload_insts: GuardedVec<'_, u32> = scratch_vec(0, wave_alloc);
        for inst in ib_range.start..(ib_range.end - 1) {
            if inst == to_idx(inner_loop.iv_next) {
                continue;
            }
            let op = view.op(inst);
            let can_hoist = !at_bool(&is_red_update, inst)
                // An empty original outer loop never evaluated the row.
                // Only speculate total operations, e.g. wrapping j * M.
                && matches!(op, Op::Iconst | Op::IconstWide | Op::Add | Op::Sub | Op::Mul
                    | Op::And | Op::Or | Op::Xor | Op::Zext | Op::Sext | Op::Trunc)
                && view.flags(inst) == Flags::NONE
                && {
                    let mut ok = true;
                    for_each_use(view, inst, |v| {
                        let vi = to_idx(v);
                        let vb = at_u32(&inst_block, vi);
                        if at_bool(&in_nest, to_idx(vb)) && v != inner_loop.iv_inst && !at_bool(&is_hoisted, vi) {
                            ok = false;
                        }
                    });
                    ok
                };
            if can_hoist {
                set_at(&mut is_hoisted, inst, true);
                with alloc = wave_alloc { hoisted_j_insts.push(to_u32(inst)) };
            } else {
                with alloc = wave_alloc { payload_insts.push(to_u32(inst)) };
            }
        }

        return Some(InterchangePlan {
            preheader,
            inner_pre,
            exit,
            exit_args: outer_hb.exit_args,
            iv_ty,
            is_signed: outer_hb.is_signed,
            outer_iv,
            outer_init,
            outer_bound,
            inner_iv: inner_loop.iv_inst,
            inner_init: inner_loop.iv_init,
            inner_bound: inner_loop.bound,
            reductions,
            hoisted_j_insts,
            payload_insts,
            in_nest,
        });
    }

    None
}

/// Interchanges a strided column-major 2D rectangular reduction loop nest
/// (`for i in 0..M { for j in 0..N { acc = op(acc, mat[j * M + i]); } }`) into a unit-stride
/// row-major nest (`for j in 0..N { for i in 0..M { ... } }`), hoisting `j`-invariant row
/// calculations out of the inner loop.
///
/// The same 5–128 block, 2,048 instruction and 8,192 extra-word limits as
/// fusion apply. One invocation rewrites at most one of eight candidate
/// nests with up to 12 loads each. Each stride walk stops at depth 12
/// or after 256 descents.
///
/// When `tile_size > 0`, also strip-mines the inner `i` dimension into L1-resident tiles of width
/// `tile_size`:
/// ```text
/// for ii in 0..M step tile_size {
///     i_end = min(ii + tile_size, M)   // saturating add -> overflow-safe!
///     for j in 0..N {
///         for i in ii..i_end {
///             acc = op(acc, mat[j * M + i]);
///         }
///     }
/// }
/// ```
pub fn interchange_and_tile_loops<A: Allocator + Copy>(
    view: View<'_>,
    tile_size: u64,
    alloc: A,
) -> Result<LoopNestOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let Some(plan) = find_interchange_candidate(&view, &alloc, wave_alloc) else {
        return Ok(LoopNestOutput {
            func: view.to_func_in(alloc),
            stats: LoopNestStats::default(),
        });
    };

    let blocks = view.blocks();
    let len = view.len();
    let do_tile = tile_size > 0;
    let new_nest_blocks: u32 = if do_tile { 8 } else { 5 };
    let pre_idx = to_idx(plan.preheader);
    let insert_at = pre_idx + 1;

    let mut blk_map = scratch_filled(blocks, NONE, wave_alloc);
    let mut next_blk = 0u32;
    for b in 0..=pre_idx {
        if !at_bool(&plan.in_nest, b) {
            set_at(&mut blk_map, b, next_blk);
            next_blk += 1;
        }
    }
    let nest_base = next_blk;
    next_blk += new_nest_blocks;
    for b in insert_at..blocks {
        if !at_bool(&plan.in_nest, b) {
            set_at(&mut blk_map, b, next_blk);
            next_blk += 1;
        }
    }
    let exit_new = at_u32(&blk_map, to_idx(plan.exit));

    let mut func = view.to_func_in(alloc);
    clear_code_columns(&mut func);
    let mut val_map = scratch_filled(len, NONE, wave_alloc);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let cmp_cond = if plan.is_signed { IntCond::Slt } else { IntCond::Ult };
    let num_red = plan.reductions.len();
    let header_capacity = num_red.saturating_add(1).min(len);
    let normal_kind = BlockKind::Normal.to_byte();

    let emit_hoisted_and_inner = |func: &mut Func<A>,
                                  val_map: &mut [u32],
                                  fixups: &mut crate::GuardedVec<'_, ValFixup>,
                                  j_body_iv_start: EmitVal,
                                  j_body_iv_end: EmitVal,
                                  j_hdr_blk: u32,
                                  j_hdr_iv: u32,
                                  j_hdr_accs: &[u32],
                                  i_hdr_blk: u32,
                                  i_body_blk: u32,
                                  j_latch_blk: u32| {
        // `j_body`: hoist `j`-invariant row expressions (e.g., `row_base = j * M`) once per row!
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(normal_kind);
        set_at(val_map, to_idx(plan.inner_iv), j_hdr_iv);
        for &hi in plan.hoisted_j_insts.iter() {
            let hii = to_idx(hi);
            let nv = copy_remapped_with_fixups(&view, hii, val_map, Some(&blk_map), func, fixups);
            set_at(val_map, hii, nv);
        }
        let mut i_entry_args = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(header_capacity) },
            move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
        );
        with alloc = wave_alloc { i_entry_args.push(j_body_iv_start) };
        for &ja in j_hdr_accs {
            with alloc = wave_alloc { i_entry_args.push(EmitVal::New(ja)) };
        }
        push_jump_emit(func, i_hdr_blk, &i_entry_args, fixups);

        // `i_hdr(i, acc_i...)`: unit-stride inner loop header (`i < j_body_iv_end`).
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(normal_kind);
        let i_param = push_inst(func, Op::Param, Flags::NONE, plan.iv_ty, 0, 0);
        let mut i_accs = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(num_red) },
            move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
        );
        for red in plan.reductions.iter() {
            let ap = push_inst(func, Op::Param, Flags::NONE, red.ty, 0, 0);
            with alloc = wave_alloc { i_accs.push(ap) };
        }
        let c_i = push_icmp_emit(func, cmp_cond, EmitVal::New(i_param), j_body_iv_end, fixups);
        push_br_emit(func, EmitVal::New(c_i), i_body_blk, &[], j_latch_blk, &[], fixups);

        // `i_body`: unit-stride payload (`mat[j * M + i]`) + `i_next = i + 1`.
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(normal_kind);
        set_at(val_map, to_idx(plan.outer_iv), i_param);
        for (ridx, red) in plan.reductions.iter().enumerate() {
            set_at(val_map, to_idx(red.inner_param_inst), at_u32(&i_accs, ridx));
        }
        for &pi in plan.payload_insts.iter() {
            let pii = to_idx(pi);
            let nv = copy_remapped_with_fixups(&view, pii, val_map, Some(&blk_map), func, fixups);
            set_at(val_map, pii, nv);
        }
        let k1_i = push_iconst(func, plan.iv_ty, 1);
        let i_next = push_bin(func, Op::Add, Flags::NONE, plan.iv_ty, i_param, k1_i);
        let mut i_back_args = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(header_capacity) },
            move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
        );
        with alloc = wave_alloc { i_back_args.push(EmitVal::New(i_next)) };
        for red in plan.reductions.iter() {
            // Interchange can overflow an intermediate and then combine
            // infinities or multiply by zero. Only the reduction changed order.
            let old = to_idx(red.update_inst);
            if matches!(view.op(old), Op::Fadd | Op::Fmul) {
                let update = to_idx(at_u32(val_map, old));
                let flags = view.flags(old).without(Flags::NINF | Flags::NNAN);
                set_at(&mut func.flags, update, flags.bits());
            }
            with alloc = wave_alloc { i_back_args.push(EmitVal::resolve(val_map, red.update_inst)) };
        }
        push_jump_emit(func, i_hdr_blk, &i_back_args, fixups);

        // `j_latch`: `j_next = j + 1`, jump back to `j_hdr(j_next, acc_i...)`.
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(normal_kind);
        let k1_j = push_iconst(func, plan.iv_ty, 1);
        let j_next = push_bin(func, Op::Add, Flags::NONE, plan.iv_ty, j_hdr_iv, k1_j);
        let mut j_back_args = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(header_capacity) },
            move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
        );
        with alloc = wave_alloc { j_back_args.push(EmitVal::New(j_next)) };
        for &ia in i_accs.iter() {
            with alloc = wave_alloc { j_back_args.push(EmitVal::New(ia)) };
        }
        push_jump_emit(func, j_hdr_blk, &j_back_args, fixups);
    };

    // Emit blocks `0..=preheader`, then the new interchanged/tiled loop nest, then remaining blocks.
    for b in 0..=pre_idx {
        if at_bool(&plan.in_nest, b) {
            continue;
        }
        let b32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at_u8(view.block_kinds, b));
        let range = view.block(Block(b32));
        if b32 == plan.preheader {
            let term = range.end - 1;
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            // Hoist any pure setup instructions from `inner_pre` (e.g., `j_init = iconst 0`).
            if let Some(ip) = plan.inner_pre {
                let ip_r = view.block(Block(ip));
                for inst in ip_r.start..(ip_r.end - 1) {
                    let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                    set_at(&mut val_map, inst, mapped);
                }
            }
            let outer_init_emit = EmitVal::resolve(&val_map, plan.outer_init);
            let outer_bound_emit = EmitVal::resolve(&val_map, plan.outer_bound);
            let inner_init_emit = EmitVal::resolve(&val_map, plan.inner_init);
            let inner_bound_emit = EmitVal::resolve(&val_map, plan.inner_bound);

            if !do_tile {
                // 5 blocks: `j_hdr` (0), `j_body` (1), `i_hdr` (2), `i_body` (3), `j_latch` (4).
                let j_hdr_blk = nest_base;
                let j_body_blk = nest_base + 1;
                let i_hdr_blk = nest_base + 2;
                let i_body_blk = nest_base + 3;
                let j_latch_blk = nest_base + 4;

                let mut pre_args: GuardedVec<'_, EmitVal> = scratch_vec(header_capacity, wave_alloc);
                with alloc = wave_alloc { pre_args.push(inner_init_emit) };
                for red in plan.reductions.iter() {
                    with alloc = wave_alloc { pre_args.push(EmitVal::resolve(&val_map, red.init_val)) };
                }
                push_jump_emit(&mut func, j_hdr_blk, &pre_args, &mut fixups);

                // `j_hdr(j, acc_j...)`: outer loop header (`j < N`).
                func.block_starts.push(to_u32(func.ops.len()));
                func.block_kinds.push(normal_kind);
                let j_param = push_inst(&mut func, Op::Param, Flags::NONE, plan.iv_ty, 0, 0);
                let mut j_accs: GuardedVec<'_, u32> = scratch_vec(num_red, wave_alloc);
                for red in plan.reductions.iter() {
                    let ap = push_inst(&mut func, Op::Param, Flags::NONE, red.ty, 0, 0);
                    with alloc = wave_alloc { j_accs.push(ap) };
                    set_at(&mut val_map, to_idx(red.outer_param_inst), ap);
                }
                let mut exit_args_new: GuardedVec<'_, EmitVal> = scratch_vec(plan.exit_args.len(), wave_alloc);
                for &ea in plan.exit_args.iter() {
                    with alloc = wave_alloc { exit_args_new.push(EmitVal::resolve(&val_map, ea)) };
                }
                let c_j = push_icmp_emit(&mut func, cmp_cond, EmitVal::New(j_param), inner_bound_emit, &mut fixups);
                push_br_emit(&mut func, EmitVal::New(c_j), j_body_blk, &[], exit_new, &exit_args_new, &mut fixups);

                emit_hoisted_and_inner(
                    &mut func,
                    &mut val_map,
                    &mut fixups,
                    outer_init_emit,
                    outer_bound_emit,
                    j_hdr_blk,
                    j_param,
                    &j_accs,
                    i_hdr_blk,
                    i_body_blk,
                    j_latch_blk,
                );
            } else {
                // 8 blocks: `tile_hdr` (0), `tile_body` (1), `j_hdr` (2), `j_body` (3),
                //           `i_hdr` (4), `i_body` (5), `j_latch` (6), `tile_latch` (7).
                let tile_hdr_blk = nest_base;
                let tile_body_blk = nest_base + 1;
                let j_hdr_blk = nest_base + 2;
                let j_body_blk = nest_base + 3;
                let i_hdr_blk = nest_base + 4;
                let i_body_blk = nest_base + 5;
                let j_latch_blk = nest_base + 6;
                let tile_latch_blk = nest_base + 7;

                let clamped_tile = match (plan.iv_ty == Ty::I32, plan.is_signed) {
                    (true, true) => tile_size.min(u64::from(u32::MAX >> 1)),
                    (true, false) => tile_size.min(u64::from(u32::MAX)),
                    (false, true) => tile_size.min(u64::MAX >> 1),
                    (false, false) => tile_size,
                };

                let mut pre_args: GuardedVec<'_, EmitVal> = scratch_vec(header_capacity, wave_alloc);
                with alloc = wave_alloc { pre_args.push(outer_init_emit) };
                for red in plan.reductions.iter() {
                    with alloc = wave_alloc { pre_args.push(EmitVal::resolve(&val_map, red.init_val)) };
                }
                push_jump_emit(&mut func, tile_hdr_blk, &pre_args, &mut fixups);

                // `tile_hdr(ii, acc_tile...)`: `ii < M` -> `tile_body` | `exit`.
                func.block_starts.push(to_u32(func.ops.len()));
                func.block_kinds.push(normal_kind);
                let ii_param = push_inst(&mut func, Op::Param, Flags::NONE, plan.iv_ty, 0, 0);
                let mut tile_accs = blaze_own::LinearGuard::new(
                    with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(num_red) },
                    move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
                );
                for red in plan.reductions.iter() {
                    let ap = push_inst(&mut func, Op::Param, Flags::NONE, red.ty, 0, 0);
                    with alloc = wave_alloc { tile_accs.push(ap) };
                    set_at(&mut val_map, to_idx(red.outer_param_inst), ap);
                }
                let mut exit_args_new: GuardedVec<'_, EmitVal> = scratch_vec(plan.exit_args.len(), wave_alloc);
                for &ea in plan.exit_args.iter() {
                    with alloc = wave_alloc { exit_args_new.push(EmitVal::resolve(&val_map, ea)) };
                }
                let c_tile = push_icmp_emit(&mut func, cmp_cond, EmitVal::New(ii_param), outer_bound_emit, &mut fixups);
                push_br_emit(&mut func, EmitVal::New(c_tile), tile_body_blk, &[], exit_new, &exit_args_new, &mut fixups);

                // `tile_body`: `i_end = min(sat_add(ii, T), M)`, jump to `j_hdr(j_init, acc_tile...)`.
                func.block_starts.push(to_u32(func.ops.len()));
                func.block_kinds.push(normal_kind);
                let k_tile = push_iconst(&mut func, plan.iv_ty, clamped_tile);
                let sat_op = if plan.is_signed { Op::SaddSat } else { Op::UaddSat };
                let min_op = if plan.is_signed { Op::Smin } else { Op::Umin };
                let ii_sat = push_bin(&mut func, sat_op, Flags::NONE, plan.iv_ty, ii_param, k_tile);
                let i_end = push_bin_emit(&mut func, min_op, Flags::NONE, plan.iv_ty, EmitVal::New(ii_sat), outer_bound_emit, &mut fixups);
                let mut j_entry_args = blaze_own::LinearGuard::new(
                    with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(header_capacity) },
                    move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
                );
                with alloc = wave_alloc { j_entry_args.push(inner_init_emit) };
                for &ta in tile_accs.iter() {
                    with alloc = wave_alloc { j_entry_args.push(EmitVal::New(ta)) };
                }
                push_jump_emit(&mut func, j_hdr_blk, &j_entry_args, &mut fixups);

                // `j_hdr(j, acc_j...)`: `j < N` -> `j_body` | `tile_latch`.
                func.block_starts.push(to_u32(func.ops.len()));
                func.block_kinds.push(normal_kind);
                let j_param = push_inst(&mut func, Op::Param, Flags::NONE, plan.iv_ty, 0, 0);
                let mut j_accs: GuardedVec<'_, u32> = scratch_vec(num_red, wave_alloc);
                for red in plan.reductions.iter() {
                    let ap = push_inst(&mut func, Op::Param, Flags::NONE, red.ty, 0, 0);
                    with alloc = wave_alloc { j_accs.push(ap) };
                }
                let c_j = push_icmp_emit(&mut func, cmp_cond, EmitVal::New(j_param), inner_bound_emit, &mut fixups);
                push_br_emit(&mut func, EmitVal::New(c_j), j_body_blk, &[], tile_latch_blk, &[], &mut fixups);

                emit_hoisted_and_inner(
                    &mut func,
                    &mut val_map,
                    &mut fixups,
                    EmitVal::New(ii_param),
                    EmitVal::New(i_end),
                    j_hdr_blk,
                    j_param,
                    &j_accs,
                    i_hdr_blk,
                    i_body_blk,
                    j_latch_blk,
                );

                // `tile_latch`: advance `ii -> i_end` (guaranteed strictly increasing & overflow-free).
                func.block_starts.push(to_u32(func.ops.len()));
                func.block_kinds.push(normal_kind);
                let mut tile_back_args = blaze_own::LinearGuard::new(
                    with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(header_capacity) },
                    move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
                );
                with alloc = wave_alloc { tile_back_args.push(EmitVal::New(i_end)) };
                for &ja in j_accs.iter() {
                    with alloc = wave_alloc { tile_back_args.push(EmitVal::New(ja)) };
                }
                push_jump_emit(&mut func, tile_hdr_blk, &tile_back_args, &mut fixups);
            }
        } else {
            for inst in range {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
        }
    }

    // Emit remaining non-nest blocks (`exit` and anything after).
    for b in insert_at..blocks {
        if at_bool(&plan.in_nest, b) {
            continue;
        }
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at_u8(view.block_kinds, b));
        for inst in view.block(Block(to_u32(b))) {
            let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in interchange_and_tile_loops")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let cleaned = dead(func.view(), alloc)?;
    Ok(LoopNestOutput {
        func: cleaned,
        stats: LoopNestStats {
            loops_fused: 0,
            loops_interchanged: 1,
            loops_tiled: u32::from(do_tile),
        },
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::{DropWith, LinearGuard, testing::{TestHeap, heap}};

    use super::{
        Block, BlockKind, Flags, Func, IntCond, NONE, Op, Stride, Ty, View, analyze_iv_stride,
        fuse_adjacent_loops, interchange_and_tile_loops, scratch_filled, scratch_owners, to_idx,
        to_u32, verify,
    };
    use crate::tests::{must_ok, must_ok_msg};
    use crate::{
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Bodies, BodyId, Outcome, Val},
        func::{Conv, ParamFactsRec, RefId, RefKind, SlotKind},
        interp::{self, EvalMem, EvalOutcome, NoCallees, SimVal},
    };

    const FUEL: u64 = 500_000;
    const CALLER_ID: BodyId = BodyId([1; 32]);
    const CALLEE_ID: BodyId = BodyId([2; 32]);

    struct SingleCallee<'a> {
        callee: View<'a>,
    }

    impl Bodies for SingleCallee<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            (from == CALLER_ID && reference == RefId(0)).then_some((CALLEE_ID, self.callee))
        }
    }

    #[test]
    fn fuse_adjacent_loops_eliminates_tmp_reads_and_matches_eval() {
        // `fn kernel(a: *const u64, tmp: *mut u64, count: u64) -> u64`:
        //   let n = count & 15;
        //   for i in 0..n { tmp[i] = a[i] + 1; }
        //   let mut sum = 0;
        //   for j in 0..n { sum += tmp[j] * 3; }
        //   sum
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let mut unique = Param::of(Ty::PTR);
        unique.facts.bits = ParamFactsRec::NOALIAS;
        let params = [unique, unique, Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, h1, b1, mid, h2, b2, exit] = [(); 7].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let a = b.param(Ty::PTR);
        let tmp = b.param(Ty::PTR);
        let count = b.param(Ty::I64);
        let mask = b.iconst(Ty::I64, 15);
        let n = b.binary(Op::And, Flags::NONE, count, mask);
        let z0 = b.iconst(Ty::I64, 0);
        b.jump((h1, &[z0]));

        b.begin(h1);
        let i = b.param(Ty::I64);
        let c1 = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, c1, (b1, &[]), (mid, &[]));

        b.begin(b1);
        let k3a = b.iconst(Ty::I64, 3);
        let off1 = b.binary(Op::Shl, Flags::NONE, i, k3a);
        let ap = b.ptr_add(Flags::NONE, a, off1);
        let tp1 = b.ptr_add(Flags::NONE, tmp, off1);
        let av = b.load(Ty::I64, Flags::NONE, ap, 0, MemAttrs::aligned(3));
        let one1 = b.iconst(Ty::I64, 1);
        let v = b.binary(Op::Add, Flags::NONE, av, one1);
        b.store(Flags::NONE, v, tp1, 0, MemAttrs::aligned(3));
        let i2 = b.binary(Op::Add, Flags::NONE, i, one1);
        b.jump((h1, &[i2]));

        b.begin(mid);
        let z2 = b.iconst(Ty::I64, 0);
        b.jump((h2, &[z2, z2]));

        b.begin(h2);
        let j = b.param(Ty::I64);
        let sum = b.param(Ty::I64);
        let c2 = b.icmp(IntCond::Ult, j, n);
        b.br(Flags::NONE, c2, (b2, &[]), (exit, &[]));

        b.begin(b2);
        let k3b = b.iconst(Ty::I64, 3);
        let off2 = b.binary(Op::Shl, Flags::NONE, j, k3b);
        let tp2 = b.ptr_add(Flags::NONE, tmp, off2);
        let tv = b.load(Ty::I64, Flags::NONE, tp2, 0, MemAttrs::aligned(3));
        let mul3 = b.iconst(Ty::I64, 3);
        let prod = b.binary(Op::Mul, Flags::NONE, tv, mul3);
        let sum2 = b.binary(Op::Add, Flags::NONE, sum, prod);
        let one2 = b.iconst(Ty::I64, 1);
        let j2 = b.binary(Op::Add, Flags::NONE, j, one2);
        b.jump((h2, &[j2, sum2]));

        b.begin(exit);
        b.ret(&[sum]);
        let orig = must_ok(b.finish_checked());

        let out = must_ok(fuse_adjacent_loops(orig.view(), TestHeap));
        assert_eq!(out.stats.loops_fused, 1, "must fuse adjacent [0, n) loops");

        // Verify: only 1 loop remains AND 0 loads from `tmp`!
        let fv = out.func.view();
        let tmp_param = to_u32(fv.params(Block(0)).start + 1);
        let mut load_count = 0usize;
        for inst in 0..fv.len() {
            if fv.op(inst) == Op::Load {
                load_count += 1;
                let ptr = to_idx(fv.extra[to_idx(fv.data[inst])]);
                if fv.op(ptr) == Op::PtrAdd {
                    let base = fv.extra[to_idx(fv.data[ptr])];
                    assert_ne!(base, tmp_param, "fused loop must have 0 reads from `tmp`");
                }
            }
        }
        assert_eq!(load_count, 1, "only the load from `a[i]` should remain after forwarding `tmp[i]`");

        // Build a harness `caller(n)` allocating real stack slots for `a` and `tmp`, initializing `a`,
        // calling `kernel(a, tmp, n)`, and returning `sum + tmp[0]` (when `n > 0`) to check BOTH
        // the returned reduction AND the preserved contents of `tmp`!
        let mut hb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let h_sig = hb.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let k_sig = hb.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
        hb.set_signature(h_sig);
        let k_ref = hb.reference(RefKind::Func, 0);
        let s_a = hb.slot(128, 3, SlotKind::Named);
        let s_tmp = hb.slot(128, 3, SlotKind::Named);
        let [he, init_h, init_b, run_b, check_b, done_b] = [(); 6].map(|_| hb.create_block(BlockKind::Normal));
        hb.begin(he);
        let hn = hb.param(Ty::I64);
        let pa = hb.slot_addr(s_a);
        let ptmp = hb.slot_addr(s_tmp);
        let hz = hb.iconst(Ty::I64, 0);
        hb.jump((init_h, &[hz]));
        hb.begin(init_h);
        let hi = hb.param(Ty::I64);
        let hc = hb.icmp(IntCond::Ult, hi, hn);
        hb.br(Flags::NONE, hc, (init_b, &[]), (run_b, &[]));
        hb.begin(init_b);
        let k7 = hb.iconst(Ty::I64, 7);
        let k5 = hb.iconst(Ty::I64, 5);
        let v1 = hb.binary(Op::Mul, Flags::NONE, hi, k7);
        let val = hb.binary(Op::Add, Flags::NONE, v1, k5);
        let sh3 = hb.iconst(Ty::I64, 3);
        let hoff = hb.binary(Op::Shl, Flags::NONE, hi, sh3);
        let hap = hb.ptr_add(Flags::NONE, pa, hoff);
        hb.store(Flags::NONE, val, hap, 0, MemAttrs::aligned(3));
        let hone = hb.iconst(Ty::I64, 1);
        let hi2 = hb.binary(Op::Add, Flags::NONE, hi, hone);
        hb.jump((init_h, &[hi2]));
        hb.begin(run_b);
        let kres = hb.call(Flags::NONE, k_ref, k_sig, &[pa, ptmp, hn]);
        let has_elem = hb.icmp(IntCond::Ugt, hn, hz);
        hb.br(Flags::NONE, has_elem, (check_b, &[]), (done_b, &[kres]));
        hb.begin(check_b);
        let t0 = hb.load(Ty::I64, Flags::NONE, ptmp, 0, MemAttrs::aligned(3));
        let comb = hb.binary(Op::Add, Flags::NONE, kres, t0);
        hb.jump((done_b, &[comb]));
        hb.begin(done_b);
        let final_v = hb.param(Ty::I64);
        hb.ret(&[final_v]);
        let harness = must_ok(hb.finish_checked());

        for &nv in &[0u128, 1, 2, 5, 12, 15] {
            let r_orig = must_ok(eval::run_calls_in(
                harness.view(),
                CALLER_ID,
                &[Val::Int(nv)],
                FUEL,
                &SingleCallee { callee: orig.view() },
                TestHeap,
            ));
            let r_fused = must_ok(eval::run_calls_in(
                harness.view(),
                CALLER_ID,
                &[Val::Int(nv)],
                FUEL,
                &SingleCallee { callee: out.func.view() },
                TestHeap,
            ));
            assert_eq!(r_orig, r_fused, "fusion mismatch for n={nv}");
            let Outcome::Returned(values) = r_fused else {
                panic!("kernel did not return for n={nv}");
            };
            let sum = (0..nv).map(|i| (7 * i + 6) * 3).sum::<u128>();
            let first = if nv == 0 { 0 } else { 6 };
            assert_eq!(values.as_slice(), &[Val::Int(sum + first)]);
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum StreamCase {
        Private,
        Checked,
        LiveAfter,
        FinalIv,
        NextElement,
        PreviousElement,
        Overwrite,
        ProducerTrap,
        UnknownAlias,
        ShortConsumer,
        Volatile,
    }

    // In NextElement and UnknownAlias the producer writes p directly. Reading q[j]
    // with q = p + 8 then observes exactly the same future store as p[j+1].
    fn paired_streams(case: StreamCase) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, h1, b1, h2, b2] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
        let check = if case == StreamCase::Checked {
            Some((b.create_block(BlockKind::Cold), b.create_block(BlockKind::Normal)))
        } else {
            None
        };
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.param(Ty::PTR);
        let q = b.param(Ty::PTR);
        let tmp = if matches!(case, StreamCase::NextElement | StreamCase::UnknownAlias) {
            p
        } else if case == StreamCase::PreviousElement {
            q // q[-1] is the initialized first element of p.
        } else {
            let slot = b.slot(32, 3, SlotKind::Named);
            b.slot_addr(slot)
        };
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        let n = b.iconst(Ty::I64, 4);
        let limit = if case == StreamCase::ShortConsumer { three } else { n };
        b.jump((h1, &[zero]));

        b.begin(h1);
        let i = b.param(Ty::I64);
        let more = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, more, (b1, &[]), (h2, &[zero, zero]));
        b.begin(b1);
        let off = b.binary(Op::Shl, Flags::NONE, i, three);
        let dest = b.ptr_add(Flags::NONE, tmp, off);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        let flags = if case == StreamCase::Volatile { Flags::VOLATILE } else { Flags::NONE };
        let produced = if case == StreamCase::PreviousElement {
            let prev = b.load(Ty::I64, Flags::NONE, dest, -8, MemAttrs::aligned(3));
            b.binary(Op::Add, Flags::NONE, prev, one)
        } else if case == StreamCase::ProducerTrap {
            // Trap on the last iteration, before any externally visible consumer writes.
            let divisor = b.binary(Op::Sub, Flags::NONE, three, i);
            b.binary(Op::Udiv, Flags::NONE, three, divisor)
        } else {
            next_i
        };
        b.store(flags, produced, dest, 0, MemAttrs::aligned(3));
        b.jump((h1, &[next_i]));

        b.begin(h2);
        let j = b.param(Ty::I64);
        let sum = b.param(Ty::I64);
        let more = b.icmp(IntCond::Ult, j, limit);
        b.br(Flags::NONE, more, (b2, &[]), (exit, &[]));
        b.begin(b2);
        let off = b.binary(Op::Shl, Flags::NONE, j, three);
        if let Some((trap, ok)) = check {
            let field = b.binary(Op::Or, Flags::NONE, off, three);
            let bytes = b.iconst(Ty::I64, 32);
            let inside = b.icmp(IntCond::Ult, field, bytes);
            b.br(Flags::NONE, inside, (ok, &[]), (trap, &[]));
            b.begin(trap);
            b.trap(42);
            b.begin(ok);
        }
        let base = if case == StreamCase::UnknownAlias { q } else { tmp };
        let displacement = if case == StreamCase::NextElement { 8 } else { 0 };
        let src = b.ptr_add(Flags::NONE, base, off);
        if case == StreamCase::Overwrite {
            b.store(Flags::NONE, one, src, 0, MemAttrs::aligned(3));
        }
        let value = b.load(Ty::I64, Flags::NONE, src, displacement, MemAttrs::aligned(3));
        let factor = if case == StreamCase::FinalIv { i } else { three };
        let scaled = b.binary(Op::Mul, Flags::NONE, value, factor);
        // Isolate the cross-loop alias check from dependencies inside the consumer.
        if case != StreamCase::UnknownAlias {
            let output = if case == StreamCase::PreviousElement { q } else { p };
            let dst = b.ptr_add(Flags::NONE, output, off);
            b.store(Flags::NONE, scaled, dst, 0, MemAttrs::aligned(3));
        }
        let next_sum = b.binary(Op::Add, Flags::NONE, sum, scaled);
        let next_j = b.binary(Op::Add, Flags::NONE, j, one);
        b.jump((h2, &[next_j, next_sum]));
        b.begin(exit);
        let result = if case == StreamCase::LiveAfter {
            let first = b.load(Ty::I64, Flags::NONE, tmp, 0, MemAttrs::aligned(3));
            b.binary(Op::Add, Flags::NONE, sum, first)
        } else {
            sum
        };
        b.ret(&[result]);
        must_ok_msg(b.finish_checked(), "verified paired streams")
    }

    #[test]
    fn fusion_preserves_observable_memory_and_refuses_future_reads() {
        let run = |view: View<'_>| {
            must_ok_msg(crate::verify_in(view, TestHeap), "stream IR verifies");
            let alloc = heap().alloc();
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let id = mem.alloc_buf(40, alloc);
            let p = SimVal::Ptr { alloc: id, offset: 0 };
            let q = SimVal::Ptr { alloc: id, offset: 8 };
            interp::eval(view, &[p, q], &mut mem, &NoCallees, alloc)
        };
        let returned = |sum| EvalOutcome::Returned([sum, 0], 1);
        for (case, expected) in [
            (StreamCase::Private, returned(30)),
            (StreamCase::Checked, returned(30)),
            (StreamCase::LiveAfter, returned(31)),
            (StreamCase::FinalIv, returned(40)),
            (StreamCase::NextElement, returned(27)),
            (StreamCase::PreviousElement, returned(30)),
            (StreamCase::Overwrite, returned(12)),
            (StreamCase::ProducerTrap, EvalOutcome::ArithTrap),
            (StreamCase::UnknownAlias, returned(27)),
            (StreamCase::ShortConsumer, returned(18)),
            (StreamCase::Volatile, returned(30)),
        ] {
            let original = paired_streams(case);
            let out = if case == StreamCase::Checked {
                use crate::simplify::{BceHoistOpts, hoist_loop_bounds_checks};
                let clean = must_ok(hoist_loop_bounds_checks(original.view(), BceHoistOpts::default_opt(), TestHeap));
                assert_eq!(clean.stats.checks_hoisted, 1);
                must_ok_msg(fuse_adjacent_loops(clean.func.view(), TestHeap), "fusion after BCE")
            } else {
                must_ok_msg(fuse_adjacent_loops(original.view(), TestHeap), "fusion pass")
            };
            let view = out.func.view();
            let before = run(original.view());
            let after = run(view);
            assert_eq!(before.outcome, expected, "{case:?}");
            assert_eq!(before.outcome, after.outcome, "{case:?}");
            assert_eq!(before.memory_digest, after.memory_digest, "{case:?}");
            if matches!(case, StreamCase::Private | StreamCase::Checked) {
                assert_eq!(out.stats.loops_fused, 1);
                let count = |op: Op| (0..view.len()).filter(|&i| view.op(i) == op).count();
                assert_eq!(count(Op::Br), 1);
                assert_eq!(count(Op::Load), 0);
                assert_eq!(count(Op::Store), 1);
                assert_eq!(before.mem_writes, 64);
                assert_eq!(after.mem_writes, 32);
            } else if case == StreamCase::LiveAfter {
                assert_eq!(out.stats.loops_fused, 1);
                assert_eq!(after.mem_writes, 64);
            } else if case != StreamCase::Overwrite {
                // Overwrite may fuse only if the read sees the consumer's own store.
                assert_eq!(out.stats.loops_fused, 0, "{case:?}");
            }
        }
    }

    #[test]
    fn interchange_and_tile_converts_column_major_to_unit_stride_and_matches_eval() {
        // `fn col_sum(mat: *const u64, m: u64, n: u64) -> u64`:
        //   let mut acc = 0;
        //   for i in 0..m {
        //       for j in 0..n {
        //           acc += mat[(j * m + i) * 8];
        //       }
        //   }
        //   acc
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, o_hdr, i_pre, i_hdr, i_body, o_latch, exit] =
            [(); 7].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let mat = b.param(Ty::PTR);
        let m = b.param(Ty::I64);
        let n = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        b.jump((o_hdr, &[z, z]));

        b.begin(o_hdr);
        let i = b.param(Ty::I64);
        let acc_o = b.param(Ty::I64);
        let co = b.icmp(IntCond::Ult, i, m);
        b.br(Flags::NONE, co, (i_pre, &[]), (exit, &[]));

        b.begin(i_pre);
        let j0 = b.iconst(Ty::I64, 0);
        b.jump((i_hdr, &[j0, acc_o]));

        b.begin(i_hdr);
        let j = b.param(Ty::I64);
        let acc_i = b.param(Ty::I64);
        let ci = b.icmp(IntCond::Ult, j, n);
        b.br(Flags::NONE, ci, (i_body, &[]), (o_latch, &[]));

        b.begin(i_body);
        let jm = b.binary(Op::Mul, Flags::NONE, j, m);
        let idx = b.binary(Op::Add, Flags::NONE, jm, i);
        let sh3 = b.iconst(Ty::I64, 3);
        let off = b.binary(Op::Shl, Flags::NONE, idx, sh3);
        let ep = b.ptr_add(Flags::NONE, mat, off);
        let val = b.load(Ty::I64, Flags::NONE, ep, 0, MemAttrs::aligned(3));
        let acc2 = b.binary(Op::Add, Flags::NONE, acc_i, val);
        let one_j = b.iconst(Ty::I64, 1);
        let j2 = b.binary(Op::Add, Flags::NONE, j, one_j);
        b.jump((i_hdr, &[j2, acc2]));

        b.begin(o_latch);
        let one_i = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one_i);
        b.jump((o_hdr, &[i2, acc_i]));

        b.begin(exit);
        b.ret(&[acc_o]);
        let orig = must_ok(b.finish_checked());

        // Starting with m, add the row's initial accumulator on every
        // column. Exchanging rows and columns changes m*(1+n)^m to m*(1+m)^n.
        let mut recurrence = orig.view().to_func_in(TestHeap);
        let jump = orig.view().terminator(entry);
        let args = to_idx(orig.data[jump]) + 2;
        recurrence.extra[args + 1] = m.0;
        let update = to_idx(orig.data[acc2.index()]);
        recurrence.extra[update + 1] = acc_o.0;
        must_ok(verify::verify_in(recurrence.view(), TestHeap));
        for tile in [0, 4] {
            let refused = must_ok(interchange_and_tile_loops(recurrence.view(), tile, TestHeap));
            assert_eq!(refused.stats.loops_interchanged, 0);
        }

        // 1. Untiled interchange (`tile_size = 0`): inner loop IV must now have unit stride (`8` bytes = 1 u64)!
        let inter = must_ok(interchange_and_tile_loops(orig.view(), 0, TestHeap));
        assert_eq!(inter.stats.loops_interchanged, 1);
        assert_eq!(inter.stats.loops_tiled, 0);

        let iv = inter.func.view();
        let ib_map = scratch_owners(&iv, blaze_own::testing::heap().alloc());
        let Some(ld_inst) = (0..iv.len()).find(|&k| iv.op(k) == Op::Load) else {
            panic!("must contain Load");
        };
        let ld_blk = ib_map[ld_inst];
        // The inner header immediately precedes `ld_blk` (`i_hdr` -> `i_body`).
        let inner_hdr_blk = ld_blk - 1;
        let inner_iv = to_u32(iv.params(Block(inner_hdr_blk)).start);
        let mut in_inner = scratch_filled(iv.blocks(), false, blaze_own::testing::heap().alloc());
        in_inner[to_idx(inner_hdr_blk)] = true;
        in_inner[to_idx(ld_blk)] = true;
        let ld_ptr = iv.extra[to_idx(iv.data[ld_inst])];
        let inner_stride = analyze_iv_stride(&iv, ld_ptr, inner_iv, NONE, &ib_map, &in_inner, 0);
        assert_eq!(
            inner_stride,
            Stride::Const(8),
            "interchanged inner loop IV must have unit element stride (8 bytes per u64)"
        );

        // 2. Interchange + L1 cache tiling (`tile_size = 4`)!
        let tiled = must_ok(interchange_and_tile_loops(orig.view(), 4, TestHeap));
        assert_eq!(tiled.stats.loops_interchanged, 1);
        assert_eq!(tiled.stats.loops_tiled, 1);

        // Build harness allocating an `8 * 64 = 512`-byte matrix filled with `k * 13 + 1`, calling `col_sum(mat, m, n)`.
        let mut hb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let h_sig = hb.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let k_sig = hb.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        hb.set_signature(h_sig);
        let k_ref = hb.reference(RefKind::Func, 0);
        let s_mat = hb.slot(512, 3, SlotKind::Named);
        let [he, ih, ib, run_b] = [(); 4].map(|_| hb.create_block(BlockKind::Normal));
        hb.begin(he);
        let hm = hb.param(Ty::I64);
        let hn = hb.param(Ty::I64);
        let total = hb.binary(Op::Mul, Flags::NONE, hm, hn);
        let pmat = hb.slot_addr(s_mat);
        let hz = hb.iconst(Ty::I64, 0);
        hb.jump((ih, &[hz]));
        hb.begin(ih);
        let hk = hb.param(Ty::I64);
        let hc = hb.icmp(IntCond::Ult, hk, total);
        hb.br(Flags::NONE, hc, (ib, &[]), (run_b, &[]));
        hb.begin(ib);
        let k13 = hb.iconst(Ty::I64, 13);
        let k1 = hb.iconst(Ty::I64, 1);
        let prod = hb.binary(Op::Mul, Flags::NONE, hk, k13);
        let v = hb.binary(Op::Add, Flags::NONE, prod, k1);
        let sh3 = hb.iconst(Ty::I64, 3);
        let off = hb.binary(Op::Shl, Flags::NONE, hk, sh3);
        let ep = hb.ptr_add(Flags::NONE, pmat, off);
        hb.store(Flags::NONE, v, ep, 0, MemAttrs::aligned(3));
        let hk2 = hb.binary(Op::Add, Flags::NONE, hk, k1);
        hb.jump((ih, &[hk2]));
        hb.begin(run_b);
        let res = hb.call(Flags::NONE, k_ref, k_sig, &[pmat, hm, hn]);
        hb.ret(&[res]);
        let harness = must_ok(hb.finish_checked());

        for &(mv, nv) in &[(0u128, 0u128), (0, 5), (5, 0), (1, 1), (3, 5), (4, 4), (7, 6), (9, 5)] {
            let Outcome::Returned(r_orig) = must_ok(eval::run_calls_in(
                harness.view(),
                CALLER_ID,
                &[Val::Int(mv), Val::Int(nv)],
                FUEL,
                &SingleCallee { callee: orig.view() },
                TestHeap,
            )) else {
                panic!("orig eval failed");
            };
            let Outcome::Returned(r_inter) = must_ok(eval::run_calls_in(
                harness.view(),
                CALLER_ID,
                &[Val::Int(mv), Val::Int(nv)],
                FUEL,
                &SingleCallee { callee: inter.func.view() },
                TestHeap,
            )) else {
                panic!("interchanged eval failed");
            };
            let Outcome::Returned(r_tiled) = must_ok(eval::run_calls_in(
                harness.view(),
                CALLER_ID,
                &[Val::Int(mv), Val::Int(nv)],
                FUEL,
                &SingleCallee { callee: tiled.func.view() },
                TestHeap,
            )) else {
                panic!("tiled eval failed");
            };
            assert_eq!(r_orig, r_inter, "interchange mismatch for m={mv}, n={nv}");
            assert_eq!(r_orig, r_tiled, "tiled mismatch for m={mv}, n={nv}");
        }
    }
}
