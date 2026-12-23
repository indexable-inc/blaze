//! Software-Pipelined Hardware Prefetcher (`insert_software_prefetch`) & `bstd` Compiler-Intrinsic
//! Builders (`build_swisstable_probe_16b`, `build_fast_utoa_u64`).
//!
//! 1. **Software-Pipelined Hardware Prefetcher (`insert_software_prefetch`)**: detects counted
//!    loops (`for i in init..n`) containing strided loads (`data[i * stride]`), including
//!    the index stream of an indirect load (`data[table[i]]`), registers the
//!    `"blaze.prefetch.r1"` target intrinsic, and inserts clamped lookahead prefetches
//!    (`i_pf = i + umin(lookahead, n - 1 - i)`) at the top of the loop body. For pointer chains,
//!    hint the next node as soon as the original link load completes. Skip cold loops.
//! 2. **SwissTable 16-Byte Control-Group Probe (`build_swisstable_probe_16b`)**: builds a
//!    verified, branchless, 16-byte-parallel control-group probe `fn(ctrl: *const u8, h2: u8) -> u64`
//!    returning the exact 16-bit match mask (bit `k` set iff `ctrl[k] == h2`, zero cross-byte
//!    borrow, single-multiply bit-gather per 64-bit half) that executes identically in the LIR
//!    reference evaluator and native opt codegen.
//! 3. **Zero-Allocation Fast `u64` Decimal Formatter (`build_fast_utoa_u64`)**: builds a verified
//!    `fn(val: u64, dst: *mut u8) -> u64` writing ASCII decimal digits directly into `dst` and
//!    returning the length `1..=20` with zero heap allocation (using `/ 10` and `% 10` so opt
//!    lowers them via Granlund-Montgomery magic multiply with no hardware `udiv`).
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Set, SetOpts};

use super::{
    scratch_filled, scratch_vec,
    decode::IntMode::Narrow,
    SimplifyError,
    dce::{
        EmitVal, Item, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, each,
        map_data_val, push_bin_emit,
        push_bin, push_iconst, push_inst,
    },
    at_u16, at_u32, set_at, to_idx, to_u32,
};
use crate::{
    GuardedVec, Block, BlockKind, Flags, Func, IntCond, Op, Ty, View,
    builder::{Builder, Full, MemAttrs, Param, Variadic},
    cfg::CfgAnalysis,
    func::{Conv, Ext, FnAttrs, IntrinsicId, IntrinsicRec, ParamKind, ParamRec, SigRec},
    verify,
};

/// Target intrinsic name emitted for L1 read prefetching (`PRFM PLDL1KEEP` / `PREFETCHT0`).
pub const PREFETCH_READ_L1_INTRINSIC: &str = "blaze.prefetch.r1";

/// Maximum number of prefetch streams emitted per loop to avoid saturating L1 MSHRs.
const MAX_PREFETCHES_PER_LOOP: usize = 4;

/// Telemetry returned by [`insert_software_prefetch`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct PrefetchStats {
    pub loops_prefetched: u32,
    pub prefetches_inserted: u32,
}

/// Output of [`insert_software_prefetch`].
#[derive(Debug)]
pub struct PrefetchOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: PrefetchStats,
}

#[inline]
fn at_u8(s: &[u8], i: usize) -> u8 {
    s.get(i).copied().unwrap_or(0)
}

/// Linear byte-offset scaling applied to an index value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum IndexScale {
    /// `off = idx` (byte stride 1).
    Unit,
    /// `off = idx << shift`.
    Shl(u64),
    /// `off = idx * factor`.
    Mul(u64),
}

/// Address of a strided load inside a counted loop body.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct StridedLoad {
    base: u32,
    scale: IndexScale,
    load_off: i32,
}

/// Prefetch plan attached to a single counted loop body.
struct LoopPrefetchPlan<'a> {
    iv: u32,
    bound: u32,
    lookahead_delta: u64,
    strided: GuardedVec<'a, StridedLoad>,
    /// Original loads of loop-carried successor pointers, in body order.
    links: GuardedVec<'a, usize>,
}

/// Checks whether `val` is `iv`, `iv << k`, or `iv * c` (for `c >= 1`).
fn decompose_iv_scale(view: &View<'_>, val: u32, iv: u32) -> Option<IndexScale> {
    if val == iv {
        return Some(IndexScale::Unit);
    }
    let vi = to_idx(val);
    let op = view.op(vi);
    if op != Op::Shl && op != Op::Mul {
        return None;
    }
    let at = to_idx(at_u32(view.data, vi));
    let (lhs, rhs) = (at_u32(view.extra, at), at_u32(view.extra, at + 1));
    let factor = if lhs == iv {
        rhs
    } else if op == Op::Mul && rhs == iv {
        lhs
    } else {
        return None;
    };
    let c = Narrow.const_u64(view, to_idx(factor))?;
    if op == Op::Shl {
        (c < 64).then_some(if c == 0 { IndexScale::Unit } else { IndexScale::Shl(c) })
    } else {
        (c >= 1).then_some(if c == 1 { IndexScale::Unit } else { IndexScale::Mul(c) })
    }
}

fn push_prefetch<A: Allocator>(func: &mut Func<A>, intrinsic: IntrinsicId, ptr: u32) -> u32 {
    let at = to_u32(func.extra.len());
    func.extra.push(intrinsic.0);
    func.extra.push(1);
    func.extra.push(ptr);
    push_inst(func, Op::TargetIntrinsic, Flags::NONE, Ty::NONE, at, 0)
}

fn emit_scaled_offset<A: Allocator>(func: &mut Func<A>, idx: u32, scale: IndexScale) -> u32 {
    match scale {
        IndexScale::Unit => idx,
        IndexScale::Shl(k) => {
            let ck = push_iconst(func, Ty::I64, k);
            push_bin(func, Op::Shl, Flags::NONE, Ty::I64, idx, ck)
        }
        IndexScale::Mul(c) => {
            let cc = push_iconst(func, Ty::I64, c);
            push_bin(func, Op::Mul, Flags::NONE, Ty::I64, idx, cc)
        }
    }
}

fn emit_addr_with_off<A: Allocator>(
    func: &mut Func<A>,
    base: EmitVal,
    off_val: u32,
    load_off: i32,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    let ptr = push_bin_emit(func, Op::PtrAdd, Flags::NONE, Ty::PTR, base, EmitVal::New(off_val), fixups);
    emit_field_addr(func, ptr, load_off)
}

fn emit_field_addr<A: Allocator>(func: &mut Func<A>, ptr: u32, load_off: i32) -> u32 {
    if load_off != 0 {
        let extra = push_iconst(func, Ty::I64, u64::from_ne_bytes(i64::from(load_off).to_ne_bytes()));
        push_bin(func, Op::PtrAdd, Flags::NONE, Ty::PTR, ptr, extra)
    } else {
        ptr
    }
}

/// Ensures `"blaze.prefetch.r1"` with signature `(ptr) -> ()` exists in `func.intrinsics`,
/// preserving canonical CSR tiling of `sigs`/`sig_params` and `intrinsics`/`names`.
pub(super) fn ensure_prefetch_intrinsic<A: Allocator>(func: &mut Func<A>) -> IntrinsicId {
    let want = PREFETCH_READ_L1_INTRINSIC.as_bytes();
    // A hint may receive a null or dangling address. Never inherit a stronger
    // parameter contract (or an indirect ABI) just because the name matches.
    let c_conv = Conv::C.to_byte();
    let pointer = ParamRec {
        facts: 0,
        ty: Ty::PTR.0,
        ext: Ext::None.to_byte(),
        kind: ParamKind::Value.to_byte(),
    };
    let compatible = |sig: &SigRec| {
        sig.conv == c_conv && sig.bits == 0 && sig.params == 1 && sig.rets == 0
            && func.sig_params.get(to_idx(sig.first)) == Some(&pointer)
    };
    for (row, rec) in func.intrinsics.iter().enumerate() {
        let start = to_idx(rec.name_first);
        let Some(end) = start.checked_add(to_idx(rec.name_len)) else {
            continue;
        };
        if func.names.get(start..end) == Some(want) {
            if let Some(sig) = func.sigs.get(to_idx(rec.sig)) {
                if compatible(sig) {
                    return IntrinsicId(to_u32(row));
                }
            }
        }
    }

    // Reuse an existing `(ptr) -> ()` C signature if present; otherwise append one.
    let existing_sig = func.sigs.iter().position(compatible).map(to_u32);
    let sig_row = match existing_sig {
        Some(row) => row,
        None => {
            let first = to_u32(func.sig_params.len());
            func.sig_params.push(pointer);
            let row = to_u32(func.sigs.len());
            func.sigs.push(SigRec {
                first,
                params: 1,
                rets: 0,
                conv: c_conv,
                bits: 0,
                pad: [0; 2],
            });
            row
        }
    };

    let name_first = to_u32(func.names.len());
    func.names.extend_from_slice(want);
    let id = to_u32(func.intrinsics.len());
    func.intrinsics.push(IntrinsicRec {
        name_first,
        name_len: to_u32(want.len()),
        sig: sig_row,
    });
    IntrinsicId(id)
}

/// Inserts software-pipelined L1 read prefetches (`"blaze.prefetch.r1"`) into non-cold counted
/// loops. Clamp strided hints to the remaining index distance. A clamp proves neither
/// initialization nor lifetime, so never load a future gather index. Pointer chains
/// use the original link load.
pub fn insert_software_prefetch<A: Allocator + Copy>(
    view: View<'_>,
    lookahead: u64,
    alloc: A,
) -> Result<PrefetchOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    if lookahead == 0 || len < 4 || view.head.ptr_bits != 64 || view.head.attrs & FnAttrs::COLD != 0 {
        return Ok(PrefetchOutput { func: view.to_func_in(alloc), stats: PrefetchStats::default() });
    }

    let mut inst_block = scratch_filled(len, 0u32, wave_alloc);
    let mut pred_counts = scratch_filled(blocks, 0u32, wave_alloc);
    for b in 0..blocks {
        let b32 = to_u32(b);
        for inst in view.block(Block(b32)) {
            set_at(&mut inst_block, inst, b32);
        }
        each(&view, view.terminator(Block(b32)), |item| {
            if let Item::Edge(edge) = item {
                if let Some(pc) = pred_counts.get_mut(to_idx(edge.block)) {
                    *pc += 1;
                }
            }
        });
    }
    let cfg = CfgAnalysis::build(&view, alloc);

    let mut plans = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<LoopPrefetchPlan<'_>>| with alloc = wave_alloc { v.free() },
    );
    let mut planned_body = scratch_filled(blocks, usize::MAX, wave_alloc);

    for hdr_idx in 0..blocks {
        let hdr = to_u32(hdr_idx);
        if !cfg.is_reachable(hdr) || view.block_kind(Block(hdr)) != BlockKind::Normal {
            continue;
        }
        let hparams = view.params(Block(hdr));
        if hparams.is_empty() {
            continue;
        }
        let hterm = view.terminator(Block(hdr));
        if view.op(hterm) != Op::Br {
            continue;
        }

        // Decode `br cond, t_blk(...), e_blk(...)`.
        let bat = to_idx(at_u32(view.data, hterm));
        let cond_v = to_idx(at_u32(view.extra, bat));
        let t_blk = at_u32(view.extra, bat + 1);
        let t_n = to_idx(at_u32(view.extra, bat + 2));
        let e_blk = at_u32(view.extra, bat + 3 + t_n);
        if view.op(cond_v) != Op::Icmp {
            continue;
        }
        let iat = to_idx(at_u32(view.data, cond_v));
        let Some(icond) = IntCond::from_word(at_u32(view.extra, iat)) else { continue };
        let (lhs, rhs) = (at_u32(view.extra, iat + 1), at_u32(view.extra, iat + 2));

        // Match counted loop guard `iv < bound` (unsigned or signed, either branch polarity).
        let is_hdr_i64_param = |v: u32| {
            let vi = to_idx(v);
            vi >= hparams.start && vi < hparams.end && Ty(at_u16(view.tys, vi)) == Ty::I64
        };
        let (iv, bound, body) = match icond {
            IntCond::Ult | IntCond::Slt => (lhs, rhs, t_blk),
            IntCond::Ugt | IntCond::Sgt => (rhs, lhs, t_blk),
            IntCond::Uge | IntCond::Sge => (lhs, rhs, e_blk),
            IntCond::Ule | IntCond::Sle => (rhs, lhs, e_blk),
            IntCond::Eq | IntCond::Ne => continue,
        };
        if !is_hdr_i64_param(iv) {
            continue;
        }

        let body_i = to_idx(body);
        // The loop can enter on either arm of the branch. Respect even an unlikely edge
        // that has not yet been materialized as a cold block by cold splitting.
        let unlikely = if body == t_blk { Flags::EXPECT_FALSE } else { Flags::EXPECT_TRUE };
        if body == hdr
            || planned_body.get(body_i) != Some(&usize::MAX)
            || view.block_kind(Block(body)) != BlockKind::Normal
            || view.flags(hterm).contains(unlikely)
        {
            continue;
        }
        let bound_b = at_u32(&inst_block, to_idx(bound));
        // Require `body` to have single predecessor `hdr` and no block params, and `bound` strictly
        // dominating `hdr` (forward references in non-RPO layouts are patched via `ValFixup`).
        if at_u32(&pred_counts, body_i) != 1
            || !view.params(Block(body)).is_empty()
            || bound_b == hdr
            || !cfg.dominates(bound_b, hdr)
        {
            continue;
        }

        // Locate the latch jumping back to `hdr` (either `body` itself or a single-pred latch block).
        let bterm = view.terminator(Block(body));
        if view.op(bterm) != Op::Jump {
            continue;
        }
        let bjat = to_idx(at_u32(view.data, bterm));
        let b_target = at_u32(view.extra, bjat);
        let (latch, latch_jump) = if b_target == hdr {
            (body, bterm)
        } else if at_u32(&pred_counts, to_idx(b_target)) == 1 && view.params(Block(b_target)).is_empty() {
            let lterm = view.terminator(Block(b_target));
            if view.op(lterm) == Op::Jump && at_u32(view.extra, to_idx(at_u32(view.data, lterm))) == hdr {
                (b_target, lterm)
            } else {
                continue;
            }
        } else {
            continue;
        };

        if view.block_kind(Block(latch)) != BlockKind::Normal {
            continue;
        }
        // Verify the backedge increments `iv` by a positive constant `step`.
        let iv_pos = to_idx(iv) - hparams.start;
        let ljat = to_idx(at_u32(view.data, latch_jump));
        let arg_count = to_idx(at_u32(view.extra, ljat + 1));
        if iv_pos >= arg_count {
            continue;
        }
        let iv_next = to_idx(at_u32(view.extra, ljat + 2 + iv_pos));
        if view.op(iv_next) != Op::Add {
            continue;
        }
        let aat = to_idx(at_u32(view.data, iv_next));
        let (al, ar) = (at_u32(view.extra, aat), at_u32(view.extra, aat + 1));
        let step = if al == iv {
            Narrow.const_u64(&view, to_idx(ar))
        } else if ar == iv {
            Narrow.const_u64(&view, to_idx(al))
        } else {
            None
        };
        let Some(step) = step.filter(|&s| s >= 1) else { continue };

        let brange = view.block(Block(body));
        // Skip loops that already carry a software prefetch intrinsic (idempotent).
        let already_prefetched = (brange.start..bterm).any(|inst| {
            view.op(inst) == Op::TargetIntrinsic
                && view.intrinsic_name(IntrinsicId(at_u32(view.extra, to_idx(at_u32(view.data, inst)))))
                    == PREFETCH_READ_L1_INTRINSIC.as_bytes()
        });
        if already_prefetched {
            continue;
        }

        // Deduplicate during planning, preserving the first occurrence in body order.
        let mut strided = scratch_vec(0, wave_alloc);
        let mut seen: Set<StridedLoad, FixedState, A> =
            Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut links = scratch_vec(0, wave_alloc);

        let is_invariant_base = |base: u32| -> bool {
            let bb = at_u32(&inst_block, to_idx(base));
            bb != hdr && bb != body && bb != latch && cfg.dominates(bb, hdr)
        };

        for inst in brange.start..bterm {
            if view.op(inst) != Op::Load || Flags(at_u8(view.flags, inst)).contains(Flags::VOLATILE) {
                continue;
            }
            let lat = to_idx(at_u32(view.data, inst));
            let ptr_v = to_idx(at_u32(view.extra, lat));
            let load_off = i32::from_ne_bytes(at_u32(view.extra, lat.saturating_add(1)).to_ne_bytes());
            // p = phi(..., next), next = load.ptr(p + field). Requiring the same parameter
            // slot on the backedge excludes unrelated pointer-valued fields.
            if links.len() < MAX_PREFETCHES_PER_LOOP
                && hparams.contains(&ptr_v)
                && Ty(at_u16(view.tys, inst)) == Ty::PTR
                && at_u32(view.extra, ljat + 2 + (ptr_v - hparams.start)) == to_u32(inst)
            {
                with alloc = wave_alloc { links.push(inst) };
            }
            if view.op(ptr_v) != Op::PtrAdd {
                continue;
            }
            let pat = to_idx(at_u32(view.data, ptr_v));
            let (base, off_v) = (at_u32(view.extra, pat), at_u32(view.extra, pat + 1));
            // The hint and its address arithmetic use the default address space.
            if Ty(at_u16(view.tys, to_idx(base))) != Ty::PTR || !is_invariant_base(base) {
                continue;
            }

            if let Some(scale) = decompose_iv_scale(&view, off_v, iv) {
                let stream = StridedLoad { base, scale, load_off };
                if seen.insert(stream) {
                    with alloc = wave_alloc { strided.push(stream) };
                    if strided.len() == MAX_PREFETCHES_PER_LOOP {
                        break;
                    }
                }
            }
        }

        if strided.is_empty() && links.is_empty() {
            continue;
        }

        set_at(&mut planned_body, body_i, plans.len());
        with alloc = wave_alloc { plans.push(LoopPrefetchPlan {
            iv,
            bound,
            lookahead_delta: lookahead.saturating_mul(step),
            strided,
            links,
        }) };
    }

    if plans.is_empty() {
        return Ok(PrefetchOutput { func: view.to_func_in(alloc), stats: PrefetchStats::default() });
    }

    // Rebuild instruction columns, inserting clamped lookahead prefetches at each planned body head.
    let mut func = view.to_func_in(alloc);
    let prefetch_id = ensure_prefetch_intrinsic(&mut func);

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
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let mut stats = PrefetchStats::default();

    for b in 0..blocks {
        let b32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at_u8(view.block_kinds, b));
        let range = view.block(Block(b32));

        let plan = planned_body.get(b).copied().and_then(|i| plans.as_slice().get(i));
        let mut inserted_here = 0usize;
        if let Some(plan) = plan.filter(|p| !p.strided.is_empty()) {
            let iv_new = EmitVal::resolve(&val_map, plan.iv);
            let bound_new = EmitVal::resolve(&val_map, plan.bound);

            // For both signed and unsigned guards, i < bound implies that the unsigned
            // distance to the last index fits u64. Clamp before adding so even a huge
            // lookahead cannot wrap to an earlier (potentially inaccessible) table entry.
            let k_la = push_iconst(&mut func, Ty::I64, plan.lookahead_delta);
            let k_one = push_iconst(&mut func, Ty::I64, 1);
            let last_idx = push_bin_emit(
                &mut func,
                Op::Sub,
                Flags::NONE,
                Ty::I64,
                bound_new,
                EmitVal::New(k_one),
                &mut fixups,
            );
            let remaining = push_bin_emit(
                &mut func, Op::Sub, Flags::NONE, Ty::I64, EmitVal::New(last_idx), iv_new, &mut fixups,
            );
            let delta = push_bin(&mut func, Op::Umin, Flags::NONE, Ty::I64, k_la, remaining);
            let i_pf = push_bin_emit(
                &mut func, Op::Add, Flags::NONE, Ty::I64, iv_new, EmitVal::New(delta), &mut fixups,
            );

            for s in plan.strided.iter() {
                // An earlier trap or diverging call can prevent the original
                // PtrAdd. The speculative hint must not demand defined bits.
                let data = map_data_val(func.ops.len(), &val_map, s.base, &mut fixups);
                let s_base = EmitVal::New(push_inst(&mut func, Op::Freeze, Flags::NONE, Ty::PTR, data, 0));
                let s_off = emit_scaled_offset(&mut func, i_pf, s.scale);
                let s_ptr = emit_addr_with_off(&mut func, s_base, s_off, s.load_off, &mut fixups);
                push_prefetch(&mut func, prefetch_id, s_ptr);
                inserted_here += 1;
            }
        }

        let mut links = plan.into_iter().flat_map(|p| p.links.iter())
            .take(MAX_PREFETCHES_PER_LOOP - inserted_here);
        let mut next_link = links.next().copied();
        for inst in range {
            let mapped = copy_remapped_with_fixups(&view, inst, &val_map, None, &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
            if next_link == Some(inst) {
                // Only issue a non-faulting hint. The final successor may be null, so the
                // offset must not carry INBOUNDS and the successor must not be dereferenced.
                let lat = to_idx(at_u32(view.data, inst));
                let off = i32::from_ne_bytes(at_u32(view.extra, lat.saturating_add(1)).to_ne_bytes());
                let addr = emit_field_addr(&mut func, mapped, off);
                push_prefetch(&mut func, prefetch_id, addr);
                inserted_here += 1;
                next_link = links.next().copied();
            }
        }
        if inserted_here > 0 {
            stats.loops_prefetched += 1;
            stats.prefetches_inserted += to_u32(inserted_here);
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in insert_software_prefetch")?;

    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(PrefetchOutput { func, stats })
}

/// Builds a verified LIR function `fn swisstable_probe_16b(ctrl: *const u8, h2: u8) -> u64`
/// returning the exact 16-bit match mask (bit `k` set iff `ctrl[k] == h2` for `k in 0..16`).
///
/// Uses branchless 64-bit SWAR parallel byte matching across two 8-byte halves with zero
/// cross-byte borrow:
/// - `x = word ^ (h2 * 0x0101_0101_0101_0101)`
/// - `m = !(((x & 0x7F7F...) + 0x7F7F...) | x) & 0x8080...` (bit `8k + 7` is 1 iff byte `k == h2`)
/// - `bits = (m * 0x0002_0408_1020_4081) >> 56` (exact 8-bit mask in 1 multiply + 1 shift)
///
/// Runs identically in both `eval::run_calls_in` and native AArch64/x86-64 opt codegen.
pub fn build_swisstable_probe_16b<A: Allocator + Copy>(
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I8)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let ctrl = b.param(Ty::PTR);
    let h2 = b.param(Ty::I8);

    // Load the 16 control bytes as two unaligned 64-bit little-endian words (align = 1 byte).
    let lo = b.load(Ty::I64, Flags::NONE, ctrl, 0, MemAttrs::default());
    let hi = b.load(Ty::I64, Flags::NONE, ctrl, 8, MemAttrs::default());

    // Broadcast `h2` across all 8 lanes of an `i64`.
    let ones = b.iconst(Ty::I64, 0x0101_0101_0101_0101u128);
    let mask7f = b.iconst(Ty::I64, 0x7F7F_7F7F_7F7F_7F7Fu128);
    let mask80 = b.iconst(Ty::I64, 0x8080_8080_8080_8080u128);
    let gather = b.iconst(Ty::I64, 0x0002_0408_1020_4081u128);
    let sh56 = b.iconst(Ty::I64, 56);
    let sh8 = b.iconst(Ty::I64, 8);

    let h2_64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, h2);
    let needle = b.binary(Op::Mul, Flags::NONE, h2_64, ones);

    // Low 8 control bytes -> bits 0..8.
    let lo_x = b.binary(Op::Xor, Flags::NONE, lo, needle);
    let lo_low = b.binary(Op::And, Flags::NONE, lo_x, mask7f);
    let lo_sum = b.binary(Op::Add, Flags::NONE, lo_low, mask7f);
    let lo_nz = b.binary(Op::Or, Flags::NONE, lo_sum, lo_x);
    let lo_inv = b.unary(Op::Not, Flags::NONE, lo_nz);
    let lo_msb = b.binary(Op::And, Flags::NONE, lo_inv, mask80);
    let lo_pack = b.binary(Op::Mul, Flags::NONE, lo_msb, gather);
    let lo_bits = b.binary(Op::Lshr, Flags::NONE, lo_pack, sh56);

    // High 8 control bytes -> bits 8..16.
    let hi_x = b.binary(Op::Xor, Flags::NONE, hi, needle);
    let hi_low = b.binary(Op::And, Flags::NONE, hi_x, mask7f);
    let hi_sum = b.binary(Op::Add, Flags::NONE, hi_low, mask7f);
    let hi_nz = b.binary(Op::Or, Flags::NONE, hi_sum, hi_x);
    let hi_inv = b.unary(Op::Not, Flags::NONE, hi_nz);
    let hi_msb = b.binary(Op::And, Flags::NONE, hi_inv, mask80);
    let hi_pack = b.binary(Op::Mul, Flags::NONE, hi_msb, gather);
    let hi_bits = b.binary(Op::Lshr, Flags::NONE, hi_pack, sh56);

    let hi_shifted = b.binary(Op::Shl, Flags::NONE, hi_bits, sh8);
    let mask16 = b.binary(Op::Or, Flags::NONE, lo_bits, hi_shifted);
    b.ret(&[mask16]);

    b.finish_checked().map_err(SimplifyError::Build)
}

/// Builds a verified zero-allocation LIR function `fn fast_utoa_u64(val: u64, dst: *mut u8) -> u64`
/// that formats `val` in base-10 ASCII into `dst` (caller provides >= 20 writable bytes) and
/// returns the digit count `1..=20`.
///
/// Uses a do-while `/ 10` + `% 10` digit-extraction loop followed by an in-place byte reversal so
/// Optimizer automatically strength-reduces the constant division by 10 to a Granlund-Montgomery magic
/// multiply with zero hardware `udiv` instructions.
pub fn build_fast_utoa_u64<A: Allocator + Copy>(alloc: A) -> Result<Func<A>, SimplifyError> {
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let [entry, write_loop, rev_init, rev_hdr, rev_body, done] =
        [(); 6].map(|_| b.create_block(BlockKind::Normal));

    b.begin(entry);
    let val = b.param(Ty::I64);
    let dst = b.param(Ty::PTR);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    let ten = b.iconst(Ty::I64, 10);
    let ascii0 = b.iconst(Ty::I8, u128::from(b'0'));
    b.jump((write_loop, &[val, zero]));

    // Extract digits least-significant first (do-while handles `val == 0` in 1 iteration).
    b.begin(write_loop);
    let cur = b.param(Ty::I64);
    let len = b.param(Ty::I64);
    let q = b.binary(Op::Udiv, Flags::NONE, cur, ten);
    let r = b.binary(Op::Urem, Flags::NONE, cur, ten);
    let r8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, r);
    let ch = b.binary(Op::Add, Flags::NONE, r8, ascii0);
    let p_out = b.ptr_add(Flags::NONE, dst, len);
    b.store(Flags::NONE, ch, p_out, 0, MemAttrs::default());
    let len2 = b.binary(Op::Add, Flags::NONE, len, one);
    let more = b.icmp(IntCond::Ne, q, zero);
    b.br(Flags::NONE, more, (write_loop, &[q, len2]), (rev_init, &[len2]));

    // Reverse `dst[0..total_len]` in place.
    b.begin(rev_init);
    let total_len = b.param(Ty::I64);
    let hi_init = b.binary(Op::Sub, Flags::NONE, total_len, one);
    b.jump((rev_hdr, &[zero, hi_init]));

    b.begin(rev_hdr);
    let lo = b.param(Ty::I64);
    let hi = b.param(Ty::I64);
    let need_swap = b.icmp(IntCond::Ult, lo, hi);
    b.br(Flags::NONE, need_swap, (rev_body, &[]), (done, &[]));

    b.begin(rev_body);
    let p_lo = b.ptr_add(Flags::NONE, dst, lo);
    let p_hi = b.ptr_add(Flags::NONE, dst, hi);
    let b_lo = b.load(Ty::I8, Flags::NONE, p_lo, 0, MemAttrs::default());
    let b_hi = b.load(Ty::I8, Flags::NONE, p_hi, 0, MemAttrs::default());
    b.store(Flags::NONE, b_hi, p_lo, 0, MemAttrs::default());
    b.store(Flags::NONE, b_lo, p_hi, 0, MemAttrs::default());
    let lo2 = b.binary(Op::Add, Flags::NONE, lo, one);
    let hi2 = b.binary(Op::Sub, Flags::NONE, hi, one);
    b.jump((rev_hdr, &[lo2, hi2]));

    b.begin(done);
    b.ret(&[total_len]);

    b.finish_checked().map_err(SimplifyError::Build)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        BlockKind, Builder, Conv, Flags, FnAttrs, Full, Func, IntCond, IntrinsicId, MemAttrs, Narrow,
        Op, PREFETCH_READ_L1_INTRINSIC, Param, PrefetchStats, Ty, Variadic, View, build_fast_utoa_u64,
        build_swisstable_probe_16b, insert_software_prefetch, to_idx, to_u32, verify,
    };
    use crate::simplify::sound_tests::{must_ok, must_ok_msg, must_some};
    use crate::{
        eval::{Bodies, BodyId, Outcome, Val, run_calls_in},
        func::{RefId, RefKind, SlotKind},
    };

    const CALLER_ID: BodyId = BodyId([1; 32]);
    const CALLEE_ID: BodyId = BodyId([2; 32]);
    const FUEL: u64 = 100_000;

    struct SingleCallee<'a> {
        func: &'a Func<TestHeap>,
    }

    impl Bodies for SingleCallee<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            match (from, reference) {
                (CALLER_ID, RefId(0)) => Some((CALLEE_ID, self.func.view())),
                _ => None,
            }
        }
    }

    #[test]
    fn gather_prefetch_hints_only_the_index_stream_without_speculative_loads() {
        // `fn gather_sum(table: *const u64, data: *const u64, n: u64) -> u64`
        //   for i in 0..n { acc += data[table[i]]; }
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let table = b.param(Ty::PTR);
        let data = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[zero, zero]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let sh3 = b.iconst(Ty::I64, 3);
        let t_off = b.binary(Op::Shl, Flags::NONE, i, sh3);
        let t_ptr = b.ptr_add(Flags::NONE, table, t_off);
        let idx = b.load(Ty::I64, Flags::NONE, t_ptr, 0, MemAttrs::aligned(3));
        let d_off = b.binary(Op::Shl, Flags::NONE, idx, sh3);
        let d_ptr = b.ptr_add(Flags::NONE, data, d_off);
        let val = b.load(Ty::I64, Flags::NONE, d_ptr, 0, MemAttrs::aligned(3));
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, val);
        let one = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i2, acc2]));

        b.begin(exit);
        b.ret(&[acc]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(insert_software_prefetch(func.view(), 4, TestHeap));
        must_ok_msg(verify(out.func.view()), "prefetched gather loop must verify");
        assert_eq!(out.stats.loops_prefetched, 1);
        assert_eq!(out.stats.prefetches_inserted, 1);

        let v = out.func.view();
        let pf_count = (0..v.len())
            .filter(|&k| {
                v.op(k) == Op::TargetIntrinsic
                    && v.intrinsic_name(IntrinsicId(v.extra[to_idx(v.data[k])]))
                        == PREFETCH_READ_L1_INTRINSIC.as_bytes()
            })
            .count();
        assert_eq!(pf_count, 1);
        assert_eq!((0..v.len()).filter(|&k| v.op(k) == Op::Load).count(), 2);

        // Clamp the distance before the addition, even if i + lookahead would wrap.
        for distance in [4, u64::MAX] {
            let result = must_ok(insert_software_prefetch(func.view(), distance, TestHeap));
            let v = result.func.view();
            must_ok(verify::verify_in(v, TestHeap));
            let clamp = must_some(v.block(body).find(|&k| v.op(k) == Op::Umin));
            let mut operands = v.operands(clamp);
            assert_eq!(Narrow.const_u64(&v, to_idx(operands.value().0)), Some(distance));
            assert_eq!(v.op(to_idx(operands.value().0)), Op::Sub);
            let mut add = v.operands(clamp + 1);
            assert_eq!(v.op(clamp + 1), Op::Add);
            assert_eq!(add.value(), i);
            assert_eq!(add.value().0, to_u32(clamp));
        }

        // Idempotence: a second pass must not insert duplicate prefetches.
        let again = must_ok(insert_software_prefetch(out.func.view(), 4, TestHeap));
        assert_eq!(again.stats.loops_prefetched, 0);
        assert_eq!(again.stats.prefetches_inserted, 0);
    }

    fn pointer_walk(inverted: bool, hint: Flags, flags: Flags) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::PTR)],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let first = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((hdr, &[zero, first]));
        b.begin(hdr);
        let i = b.param(Ty::I64);
        let p = b.param(Ty::PTR);
        if inverted {
            let done = b.icmp(IntCond::Uge, i, n);
            b.br(hint, done, (exit, &[]), (body, &[]));
        } else {
            let keep = b.icmp(IntCond::Ult, i, n);
            b.br(hint, keep, (body, &[]), (exit, &[]));
        }
        b.begin(body);
        let next = b.load(Ty::PTR, flags, p, 8, MemAttrs::default());
        let inc = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[inc, next]));
        b.begin(exit);
        b.ret(&[p]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn prefetches_successor_field_without_speculative_load() {
        for (inverted, hot) in [(false, Flags::EXPECT_TRUE), (true, Flags::EXPECT_FALSE)] {
            let f = pointer_walk(inverted, hot, Flags::NONE);
            let out = must_ok(insert_software_prefetch(f.view(), 8, TestHeap));
            let v = out.func.view();
            must_ok(verify::verify_in(v, TestHeap));
            assert_eq!(out.stats.prefetches_inserted, 1);
            assert_eq!((0..v.len()).filter(|&k| v.op(k) == Op::Load).count(), 1);
            let link = must_some((0..v.len()).find(|&k| v.op(k) == Op::Load));
            assert_eq!(Narrow.const_u64(&v, link + 1), Some(8));
            assert_eq!(v.op(link + 2), Op::PtrAdd);
            assert_eq!(v.flags(link + 2), Flags::NONE);
            let mut addr = v.operands(link + 2);
            assert_eq!(addr.value().0, to_u32(link));
            assert_eq!(addr.value().0, to_u32(link + 1));
            assert_eq!(v.op(link + 3), Op::TargetIntrinsic);
            let mut hint = v.operands(link + 3);
            assert_eq!(v.intrinsic_name(hint.intrinsic()), PREFETCH_READ_L1_INTRINSIC.as_bytes());
            assert_eq!(hint.values().0, &[to_u32(link + 2)]);
        }
    }

    #[test]
    fn cold_or_volatile_walk_has_no_prefetch_overhead() {
        let unchanged = |f: &Func<TestHeap>| {
            let out = must_ok(insert_software_prefetch(f.view(), 8, TestHeap));
            must_ok(verify::verify_in(out.func.view(), TestHeap));
            assert_eq!(out.stats, PrefetchStats::default());
            assert!(out.func.intrinsics.is_empty());
            assert_eq!(out.func.ops.len(), f.ops.len());
        };
        unchanged(&pointer_walk(false, Flags::EXPECT_FALSE, Flags::NONE));
        unchanged(&pointer_walk(true, Flags::EXPECT_TRUE, Flags::NONE));
        unchanged(&pointer_walk(false, Flags::NONE, Flags::VOLATILE));
        for cold in [1, 2] {
            let mut f = pointer_walk(false, Flags::NONE, Flags::NONE);
            f.block_kinds[cold] = BlockKind::Cold.to_byte();
            unchanged(&f);
        }
        let mut f = pointer_walk(false, Flags::NONE, Flags::NONE);
        f.head.attrs |= FnAttrs::COLD;
        unchanged(&f);
    }

    fn eval_swisstable_probe(probe: &Func<TestHeap>, ctrl: [u8; 16], h2: u8) -> u64 {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let caller_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I8)], &[Param::of(Ty::I64)]);
        let probe_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I8)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(caller_sig);
        let callee_ref = b.reference(RefKind::Func, 0);
        let slot = b.slot(16, 0, SlotKind::Temp);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let h2_arg = b.param(Ty::I8);
        let base = b.slot_addr(slot);
        for (idx, &byte) in ctrl.iter().enumerate() {
            let bv = b.iconst(Ty::I8, u128::from(byte));
            b.store(Flags::NONE, bv, base, must_ok(i32::try_from(idx)), MemAttrs::default());
        }
        let mask = b.call(Flags::NONE, callee_ref, probe_sig, &[base, h2_arg]);
        b.ret(&[mask]);
        let harness = must_ok(b.finish_checked());

        let bodies = SingleCallee { func: probe };
        let outcome = must_ok_msg(
            run_calls_in(
                harness.view(),
                CALLER_ID,
                &[Val::Int(u128::from(h2))],
                FUEL,
                &bodies,
                TestHeap,
            ),
            "evaluator runs swisstable_probe_16b",
        );
        match outcome {
            Outcome::Returned(rets) => match rets[..] {
                [Val::Int(v)] => super::super::trunc_u64(v),
                _ => panic!("unexpected return values: {rets:?}"),
            },
            other => panic!("unexpected outcome: {other:?}"),
        }
    }

    #[test]
    fn swisstable_probe_16b_matches_exact_bitmask() {
        let probe = must_ok(build_swisstable_probe_16b(TestHeap));
        must_ok_msg(verify(probe.view()), "swisstable_probe_16b must verify");

        let ref_mask = |ctrl: [u8; 16], h2: u8| -> u64 {
            let mut m = 0u64;
            for (k, &c) in ctrl.iter().enumerate() {
                if c == h2 {
                    m |= 1u64 << k;
                }
            }
            m
        };

        let cases: [([u8; 16], u8); 7] = [
            // All empty (0x80) vs probe for empty sentinel and for a full tag.
            ([0x80; 16], 0x80),
            ([0x80; 16], 0x42),
            // Adjacent `h2` and `h2 ^ 1` (catches naive SWAR cross-byte borrow bugs!).
            (
                [
                    0x42, 0x43, 0x42, 0x41, 0x80, 0xFE, 0x00, 0x42,
                    0x43, 0x42, 0x43, 0xFF, 0x7F, 0x42, 0x43, 0x42,
                ],
                0x42,
            ),
            // Boundary lanes: 0, 7, 8, 15.
            (
                [
                    0x19, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x19,
                    0x19, 0x80, 0x81, 0xFE, 0xFF, 0x18, 0x1A, 0x19,
                ],
                0x19,
            ),
            // All 0x00 and all 0xFF extremes.
            ([0x00; 16], 0x00),
            ([0xFF; 16], 0xFF),
            // Alternating pattern.
            (
                [
                    0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5,
                    0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5,
                ],
                0xA5,
            ),
        ];

        for (ctrl, h2) in cases {
            let got = eval_swisstable_probe(&probe, ctrl, h2);
            let want = ref_mask(ctrl, h2);
            assert_eq!(got, want, "mismatch for ctrl={ctrl:02x?} h2=0x{h2:02x}");
        }

        // Single-bit match across every lane 0..16.
        for lane in 0..16usize {
            let mut ctrl = [0x80u8; 16];
            ctrl[lane] = 0x37;
            assert_eq!(eval_swisstable_probe(&probe, ctrl, 0x37), 1u64 << lane);
        }
    }

    fn eval_fast_utoa(utoa: &Func<TestHeap>, val: u64, expected: &[u8]) {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let caller_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64)],
            &[Param::of(Ty::I64), Param::of(Ty::I32)],
        );
        let utoa_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::PTR)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(caller_sig);
        let callee_ref = b.reference(RefKind::Func, 0);
        let dst_slot = b.slot(24, 0, SlotKind::Temp);
        let exp_slot = b.slot(24, 0, SlotKind::Temp);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let v = b.param(Ty::I64);
        let dst = b.slot_addr(dst_slot);
        let exp = b.slot_addr(exp_slot);
        for (idx, &byte) in expected.iter().enumerate() {
            let bv = b.iconst(Ty::I8, u128::from(byte));
            b.store(Flags::NONE, bv, exp, must_ok(i32::try_from(idx)), MemAttrs::default());
        }
        let written = b.call(Flags::NONE, callee_ref, utoa_sig, &[v, dst]);
        let exp_len = b.iconst(Ty::I64, must_ok(u128::try_from(expected.len())));
        let cmp = b.memcmp(dst, exp, exp_len, MemAttrs::default());
        b.ret(&[written, cmp]);
        let harness = must_ok(b.finish_checked());

        let bodies = SingleCallee { func: utoa };
        let outcome = must_ok_msg(
            run_calls_in(
                harness.view(),
                CALLER_ID,
                &[Val::Int(u128::from(val))],
                FUEL,
                &bodies,
                TestHeap,
            ),
            "evaluator runs fast_utoa_u64",
        );
        match outcome {
            Outcome::Returned(rets) => {
                assert_eq!(
                    rets[..],
                    [Val::Int(must_ok(u128::try_from(expected.len()))), Val::Int(0)],
                    "fast_utoa_u64({val}) expected {:?} (len {})",
                    must_ok(core::str::from_utf8(expected)),
                    expected.len()
                );
            }
            other => panic!("unexpected outcome for fast_utoa_u64({val}): {other:?}"),
        }
    }

    #[test]
    fn fast_utoa_u64_formats_zero_small_and_u64_max() {
        let utoa = must_ok(build_fast_utoa_u64(TestHeap));
        must_ok_msg(verify(utoa.view()), "fast_utoa_u64 must verify");

        eval_fast_utoa(&utoa, 0, b"0");
        eval_fast_utoa(&utoa, 7, b"7");
        eval_fast_utoa(&utoa, 10, b"10");
        eval_fast_utoa(&utoa, 42, b"42");
        eval_fast_utoa(&utoa, 123_456_789, b"123456789");
        eval_fast_utoa(&utoa, u64::MAX, b"18446744073709551615");
    }
}
