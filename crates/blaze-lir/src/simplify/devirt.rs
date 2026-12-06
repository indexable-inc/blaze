//! PGO-Guided Speculative Devirtualization for `Op::CallIndirect` (`dyn Trait` & fn pointers).
//!
//! Static compilers (including LLVM `-O3` without LTO/ICP profiles) cannot inline through
//! indirect function pointers or trait-object vtables. With Blaze's runtime PGO target profiles
//! (`BPG1`), a monomorphic or dominant indirect call site (`>= min_hit_percent`, default 80%) is
//! rewritten into a branch-predicted guarded direct call:
//!
//! ```text
//!   expected_fp = func_addr(hot_callee)
//!   if ptr_addr(fp) == ptr_addr(expected_fp) {
//!       res = call hot_callee(args...)         // DIRECT -> inlinable, SROA-able, vectorizable!
//!   } else {
//!       res = call_indirect [cold] fp(args...) // COLD -> sunk out of hot loop!
//!   }
//! ```
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
    SimplifyError,
    dce::{EmitVal, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, filled, push_emit_val},
};
use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    func::{BlockKind, RefId, RefKind, SigId},
    verify,
};

/// One closed-world or known-vtable `Op::CallIndirect` site provably targeting `callee` directly
/// (no runtime pointer guard needed).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DirectTarget {
    /// Instruction index of the `Op::CallIndirect` in the input function.
    pub call_inst: u32,
    /// Callee reference (must exist in `func.refs` with `RefKind::Func`).
    pub callee: RefId,
    /// Expected signature matching the `CallIndirect` site.
    pub sig: SigId,
}

impl DirectTarget {
    /// Constructs a provably direct devirtualization target.
    #[inline]
    pub const fn new(call_inst: u32, callee: RefId, sig: SigId) -> Self {
        Self { call_inst, callee, sig }
    }
}

/// Computes a deterministic 64-bit structural fingerprint of signature `sig` in `view`
/// (`conv`, variadic bit, parameter `(ty, ext, kind)` list, return `(ty, ext, kind)` list)
/// for sound cross-function CHA signature matching.
pub fn sig_fingerprint(view: View<'_>, sig: SigId) -> Option<u64> {
    let rec = view.sigs.get(sig.index())?;
    let first = usize::try_from(rec.first).ok()?;
    let n_params = usize::from(rec.params);
    let n_rets = usize::from(rec.rets);
    let total = n_params.checked_add(n_rets)?;
    let end = first.checked_add(total)?;
    let slice = view.sig_params.get(first..end)?;

    const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const FNV_PRIME: u64 = 0x0100_0000_01b3;
    let mix = |mut h: u64, bytes: &[u8]| -> u64 {
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(FNV_PRIME);
        }
        h
    };

    let mut h = FNV_OFFSET;
    h = mix(h, &[rec.conv, rec.bits]);
    h = mix(h, &rec.params.to_le_bytes());
    h = mix(h, &rec.rets.to_le_bytes());
    for p in slice {
        h = mix(h, &p.ty.to_le_bytes());
        h = mix(h, &[p.ext, p.kind]);
    }
    Some(h)
}

/// Unwraps `Op::Freeze` wrappers around `val` (bounded depth).
#[inline]
fn unwrap_freeze(view: View<'_>, mut val: u32) -> u32 {
    for _ in 0..8 {
        let vi = to_idx(val);
        if vi >= view.len() || view.op(vi) != Op::Freeze {
            break;
        }
        val = at(view.data, vi, val);
    }
    val
}

/// If `call_inst` is an `Op::CallIndirect` whose callee pointer comes directly from
/// `Op::FuncAddr(ref_id)`, returns `Some((ref_id, sig_id))`.
pub fn find_direct_func_addr_site(view: View<'_>, call_inst: usize) -> Option<(RefId, SigId)> {
    if call_inst >= view.len() || view.op(call_inst) != Op::CallIndirect {
        return None;
    }
    let extra_at = to_idx(at(view.data, call_inst, 0));
    let fp_val = unwrap_freeze(view, at(view.extra, extra_at, 0));
    let sig_id = SigId(at(view.extra, extra_at.checked_add(1)?, 0));
    let fp_idx = to_idx(fp_val);
    if fp_idx >= view.len() || view.op(fp_idx) != Op::FuncAddr {
        return None;
    }
    let callee = RefId(at(view.data, fp_idx, 0));
    let rec = view.refs.get(callee.index())?;
    if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
        return None;
    }
    Some((callee, sig_id))
}

/// If `call_inst` is an `Op::CallIndirect` whose callee pointer is loaded from a vtable slot
/// (`Op::Load(vt_ptr, byte_off)`), returns `Some((vt_ptr_val, known_vtable_ref, byte_off, sig_id))`:
/// - `vt_ptr_val` is the SSA value index of the base vtable pointer (unwrapped through `Freeze`),
/// - `known_vtable_ref = Some(ref_id)` when `vt_ptr` is `Op::DataAddr(ref_id)` with
///   `RefKind::Vtable` (exact concrete vtable -> unconditionally devirtualizable!),
/// - `known_vtable_ref = None` when `vt_ptr` is dynamic and `byte_off >= 24 && byte_off % 8 == 0`
///   (standard Rust `dyn Trait` / `using` capability method slot offset past the 3-word header).
pub fn find_vtable_load_base(view: View<'_>, call_inst: usize) -> Option<(u32, Option<RefId>, i32, SigId)> {
    if call_inst >= view.len() || view.op(call_inst) != Op::CallIndirect {
        return None;
    }
    let extra_at = to_idx(at(view.data, call_inst, 0));
    let fp_val = unwrap_freeze(view, at(view.extra, extra_at, 0));
    let sig_id = SigId(at(view.extra, extra_at.checked_add(1)?, 0));
    let fp_idx = to_idx(fp_val);
    if fp_idx >= view.len() || view.op(fp_idx) != Op::Load {
        return None;
    }
    let load_at = to_idx(at(view.data, fp_idx, 0));
    let base_val = unwrap_freeze(view, at(view.extra, load_at, 0));
    let byte_off = at(view.extra, load_at.checked_add(1)?, 0).cast_signed();
    if byte_off < 0 || (byte_off & 7) != 0 {
        return None;
    }
    let base_idx = to_idx(base_val);
    if base_idx < view.len() && view.op(base_idx) == Op::DataAddr {
        let vt_ref = RefId(at(view.data, base_idx, 0));
        if let Some(rec) = view.refs.get(vt_ref.index())
            && RefKind::from_word(rec.kind) == Some(RefKind::Vtable)
        {
            return Some((base_val, Some(vt_ref), byte_off, sig_id));
        }
    }
    // Dynamic vtable pointer: method slots begin after the 3-word header (`drop_in_place`, `size`, `align`).
    if byte_off >= 24 {
        return Some((base_val, None, byte_off, sig_id));
    }
    None
}

/// If `call_inst` is an `Op::CallIndirect` whose callee pointer is loaded from a vtable slot
/// (`Op::Load(vt_ptr, byte_off)`), returns `Some((known_vtable_ref, byte_off, sig_id))`.
#[inline]
pub fn find_vtable_load_site(view: View<'_>, call_inst: usize) -> Option<(Option<RefId>, i32, SigId)> {
    find_vtable_load_base(view, call_inst).map(|(_, known_vt, off, sig)| (known_vt, off, sig))
}

/// Unconditionally rewrites provably single-target `Op::CallIndirect` sites into direct `Op::Call`
/// instructions with zero branch overhead, preserving all instruction indices and block structure.
///
/// Caller MUST only supply [`DirectTarget`]s that are 100% sound (exact `FuncAddr`, exact known
/// vtable slot, or strictly closed-world CHA single-implementer proof). For unguarded/open-world
/// targets, always use [`speculative_devirt`] instead!
pub fn direct_devirt<A: Allocator + Copy>(
    view: View<'_>,
    targets: &[DirectTarget],
    alloc: A,
) -> Result<DevirtOutput<A>, SimplifyError> {
    if targets.is_empty() {
        return Ok(DevirtOutput {
            func: view.to_func_in(alloc),
            stats: DevirtStats::default(),
        });
    }
    let mut func = view.to_func_in(alloc);
    let mut devirtualized = 0u32;

    for &target in targets {
        let ci = to_idx(target.call_inst);
        if ci >= func.ops.len() {
            continue;
        }
        if Op::from_byte(at(&func.ops, ci, 0)) != Some(Op::CallIndirect) {
            continue;
        }
        let Some(ref_rec) = func.refs.get(target.callee.index()) else {
            continue;
        };
        if RefKind::from_word(ref_rec.kind) != Some(RefKind::Func) {
            continue;
        }
        let extra_at = to_idx(at(&func.data, ci, 0));
        let Some(&sig_word) = func.extra.get(extra_at.saturating_add(1)) else {
            continue;
        };
        if SigId(sig_word) != target.sig {
            continue;
        }
        let Some(&argc_u32) = func.extra.get(extra_at.saturating_add(2)) else {
            continue;
        };
        let argc = to_idx(argc_u32);
        let args_start = extra_at.saturating_add(3);
        let Some(args_end) = args_start.checked_add(argc) else {
            continue;
        };
        if args_end > func.extra.len() {
            continue;
        }

        // `Op::CallIndirect` and `Op::Call` share identical `extra` layout length
        // (`[fn_ptr|callee_ref, sig_id, argc, args...]`). Rewrite word 0 in place so
        // `func.data[ci] == extra_at` stays strictly contiguous with neighboring instructions'
        // `extra` slices (required by `verify.rs` `Layout::Extra`).
        set_at(&mut func.extra, extra_at, target.callee.0);
        set_at(&mut func.ops, ci, Op::Call.to_byte());
        devirtualized = devirtualized.saturating_add(1);
    }

    if devirtualized > 0 {
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    }
    Ok(DevirtOutput {
        func,
        stats: DevirtStats { sites_devirtualized: devirtualized },
    })
}

/// One PGO indirect-call target observation for a `CallIndirect` site (`dyn Trait` or fn pointer).
///
/// Supports both **monomorphic** (`secondary: None`) and **bimorphic** (`secondary: Some(...)`)
/// inline caches: both hot targets become direct `Op::Call` sites eligible for immediate inlining!
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndirectTarget {
    /// Instruction index of the `Op::CallIndirect` in the input function.
    pub call_inst: u32,
    /// Primary observed hot callee reference (must exist in `func.refs` with `RefKind::Func`).
    pub callee: RefId,
    /// Expected signature matching the `CallIndirect` site.
    pub sig: SigId,
    /// Percentage (`0..=100`) of dynamic executions that targeted `callee`.
    pub hit_percent: u8,
    /// Optional second hot callee `(callee2, hit_percent2)` for bimorphic `dyn Trait` call sites.
    pub secondary: Option<(RefId, u8)>,
    /// Optional expected vtable reference (`RefKind::Vtable`) for `callee`: when present on a
    /// vtable-load call site, emits `if vtable == data_addr(vtable) { direct_call(); }` so the
    /// hot path avoids waiting on the vtable load!
    pub vtable: Option<RefId>,
    /// Optional expected vtable reference (`RefKind::Vtable`) for `secondary`.
    pub secondary_vtable: Option<RefId>,
}

impl IndirectTarget {
    /// Constructs a monomorphic indirect-call target observation.
    pub const fn monomorphic(call_inst: u32, callee: RefId, sig: SigId, hit_percent: u8) -> Self {
        Self {
            call_inst,
            callee,
            sig,
            hit_percent,
            secondary: None,
            vtable: None,
            secondary_vtable: None,
        }
    }

    /// Constructs a bimorphic (`2-target`) indirect-call target observation for `dyn Trait` sites.
    pub const fn bimorphic(
        call_inst: u32,
        callee1: RefId,
        hit1: u8,
        callee2: RefId,
        hit2: u8,
        sig: SigId,
    ) -> Self {
        Self {
            call_inst,
            callee: callee1,
            sig,
            hit_percent: hit1,
            secondary: Some((callee2, hit2)),
            vtable: None,
            secondary_vtable: None,
        }
    }

    /// Attaches an expected `RefKind::Vtable` guard for the primary target.
    #[inline]
    pub const fn with_vtable(mut self, vtable: RefId) -> Self {
        self.vtable = Some(vtable);
        self
    }

    /// Attaches an expected `RefKind::Vtable` guard for the secondary target.
    #[inline]
    pub const fn with_secondary_vtable(mut self, vtable: RefId) -> Self {
        self.secondary_vtable = Some(vtable);
        self
    }

    /// Total percentage covered by the guarded direct target(s).
    #[inline]
    pub const fn total_hit_percent(&self) -> u8 {
        match self.secondary {
            Some((_, h2)) => self.hit_percent.saturating_add(h2),
            None => self.hit_percent,
        }
    }
}

/// Telemetry returned by [`speculative_devirt`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct DevirtStats {
    pub sites_devirtualized: u32,
}

/// Output of [`speculative_devirt`].
#[derive(Debug)]
pub struct DevirtOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: DevirtStats,
}

/// Rewrites the first eligible hot `Op::CallIndirect` site (`hit_percent >= min_hit_percent`) into
/// a branch-predicted guarded direct `Op::Call` + cold `Op::CallIndirect` fallback.
///
/// Call in a loop or before `inline_guided_with_cache` / `lto_optimize_module` so every hot
/// devirtualized site immediately unlocks cross-function inlining and post-inline SROA/SIMD!
pub fn speculative_devirt<A: Allocator + Copy>(
    view: View<'_>,
    targets: &[IndirectTarget],
    min_hit_percent: u8,
    alloc: A,
) -> Result<DevirtOutput<A>, SimplifyError> {
    let mut cur = view.to_func_in(alloc);
    let mut total = 0u32;

    // Sort targets descending by `call_inst` so splitting blocks at higher instruction indices
    // never shifts instruction indices of earlier sites!
    let mut sorted: Vec<IndirectTarget, A> = Vec::with_capacity_in(targets.len(), alloc);
    for &t in targets {
        if t.total_hit_percent() >= min_hit_percent {
            sorted.push(t);
        }
    }
    sorted.sort_unstable_by(|a, b| b.call_inst.cmp(&a.call_inst));

    for target in sorted {
        let (next, did) = devirt_one(cur.view(), target, alloc)?;
        if did {
            cur = next;
            total += 1;
        }
    }

    Ok(DevirtOutput {
        func: cur,
        stats: DevirtStats { sites_devirtualized: total },
    })
}

#[inline]
fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
const fn block_kind_byte(k: BlockKind) -> u8 {
    match k {
        BlockKind::Normal => 0,
        BlockKind::Cold => 1,
        BlockKind::Cleanup => 2,
        BlockKind::Catch => 3,
        BlockKind::Terminate => 4,
    }
}

#[inline]
fn int_cond_word(c: IntCond) -> u32 {
    IntCond::ALL.iter().position(|&x| x == c).and_then(|i| u32::try_from(i).ok()).unwrap_or(0)
}

#[inline]
fn at<T: Copy>(s: &[T], i: usize, default: T) -> T {
    s.get(i).copied().unwrap_or(default)
}

#[inline]
fn set_at<T>(s: &mut [T], i: usize, val: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = val;
    }
}

fn devirt_one<A: Allocator + Copy>(
    view: View<'_>,
    target: IndirectTarget,
    alloc: A,
) -> Result<(Func<A>, bool), SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let ci = to_idx(target.call_inst);
    if view.head.ptr_bits != 64
        || ci >= view.len()
        || view.op(ci) != Op::CallIndirect
        || Flags(at(view.flags, ci, 0)).contains(Flags::COLD)
    {
        return Ok((view.to_func_in(alloc), false));
    }
    if view
        .refs
        .get(target.callee.index())
        .and_then(|r| RefKind::from_word(r.kind))
        != Some(RefKind::Func)
    {
        return Ok((view.to_func_in(alloc), false));
    }
    let extra_at = to_idx(at(view.data, ci, 0));
    let fp_val = at(view.extra, extra_at, 0);
    let sig_id = SigId(at(view.extra, extra_at + 1, 0));
    if sig_id != target.sig {
        return Ok((view.to_func_in(alloc), false));
    }
    let argc_u32 = at(view.extra, extra_at + 2, 0);
    let argc = to_idx(argc_u32);
    let ret_ty = Ty(at(view.tys, ci, 0));

    // Locate the block containing `ci`.
    let blocks = view.blocks();
    let mut call_blk = None;
    for b in 0..blocks {
        let r = view.block(Block(u32_of(b)));
        if ci >= r.start && ci < r.end {
            call_blk = Some(b);
            break;
        }
    }
    let Some(split_b) = call_blk else {
        return Ok((view.to_func_in(alloc), false));
    };

    // Split `split_b` into `[split_b (guard), fast_b (direct Call), slow_b (cold CallIndirect), merge_b (tail)]`.
    // Blocks `<= split_b` keep their index; blocks `> split_b` shift by `+3`.
    // Wait: back-edges targeting `split_b` still target `split_b` (its entry!), while edges leaving `split_b`
    // move into `merge_b` — so EVERY existing predecessor edge targeting `split_b` stays 100% valid!
    let secondary = target.secondary.filter(|&(r, h)| {
        h > 0
            && r != target.callee
            && view
                .refs
                .get(r.index())
                .and_then(|rec| RefKind::from_word(rec.kind))
                == Some(RefKind::Func)
    });
    let extra_blks: usize = if secondary.is_some() { 5 } else { 3 };
    let fast1_blk = u32_of(split_b + 1);
    let check2_blk = u32_of(split_b + 2);
    let fast2_blk = u32_of(split_b + 3);
    let slow_blk = if secondary.is_some() { u32_of(split_b + 4) } else { u32_of(split_b + 2) };
    let merge_blk = u32_of(split_b + extra_blks);

    let mut blk_map = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(blocks) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    for b in 0..blocks {
        with alloc = wave_alloc { blk_map.push(if b <= split_b { u32_of(b) } else { u32_of(b + extra_blks) }) };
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

    let mut val_map = filled(view.len(), NONE, &alloc);

    let push = |f: &mut Func<A>, op: Op, fl: Flags, ty: Ty, data: u32, loc: u32| -> u32 {
        let idx = u32_of(f.ops.len());
        f.ops.push(op.to_byte());
        f.flags.push(fl.0);
        f.tys.push(ty.0);
        f.data.push(data);
        f.attrs.push(0);
        f.locs.push(loc);
        idx
    };

    let mut fixups: Vec<ValFixup, A> = Vec::new_in(alloc);

    for b in 0..blocks {
        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b, 0));
        let range = view.block(Block(u32_of(b)));

        if b == split_b {
            // Emit instructions strictly before `ci`.
            for inst in range.start..ci {
                let mapped = copy_remapped_with_fixups(&view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            let loc = at(view.locs, ci, 0);
            let fp_emit = EmitVal::resolve(&val_map, fp_val);
            let vtable_base_emit = find_vtable_load_base(view, ci).map(|(vt_val, _, _, _)| {
                EmitVal::resolve(&val_map, vt_val)
            });
            let valid_vtable = |vt_opt: Option<RefId>| -> Option<RefId> {
                let vt = vt_opt?;
                let ok = view
                    .refs
                    .get(vt.index())
                    .and_then(|rec| RefKind::from_word(rec.kind))
                    == Some(RefKind::Vtable);
                (ok && vtable_base_emit.is_some()).then_some(vt)
            };
            let vt1_guard = valid_vtable(target.vtable);
            let vt2_guard = valid_vtable(target.secondary_vtable);
            let mut args_emit = blaze_own::LinearGuard::new(
                with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(argc) },
                move |v: blaze_own::cap::Vec<EmitVal>| with alloc = wave_alloc { v.free() },
            );
            for k in 0..argc {
                with alloc = wave_alloc { args_emit.push(EmitVal::resolve(&val_map, at(view.extra, extra_at + 3 + k, 0))) };
            }

            // Guard 1: prefer `vtable == data_addr(EXPECTED_VTABLE)` when this is a `&dyn Trait` /
            // `using` vtable-load call with a unique expected vtable (removes vtable load from the
            // hot critical path!); otherwise guard `fp == func_addr(callee1)`.
            let (lhs1, expected1) = if let (Some(vt_ref), Some(vt_emit)) = (vt1_guard, vtable_base_emit) {
                let exp = push(&mut func, Op::DataAddr, Flags::NONE, Ty::PTR, vt_ref.0, loc);
                (vt_emit, exp)
            } else {
                let exp = push(&mut func, Op::FuncAddr, Flags::NONE, Ty::PTR, target.callee.0, loc);
                (fp_emit, exp)
            };
            let cmp_at = u32_of(func.extra.len());
            func.extra.push(int_cond_word(IntCond::Eq));
            push_emit_val(&mut func, lhs1, &mut fixups);
            func.extra.push(expected1);
            let is_hot = push(&mut func, Op::Icmp, Flags::NONE, Ty::I1, cmp_at, loc);
            let br_at = u32_of(func.extra.len());
            func.extra.push(is_hot);
            func.extra.push(fast1_blk);
            func.extra.push(0);
            func.extra.push(if secondary.is_some() { check2_blk } else { slow_blk });
            func.extra.push(0);
            push(&mut func, Op::Br, Flags::EXPECT_TRUE, Ty::NONE, br_at, loc);

            // Fast block 1: direct `Op::Call(callee1, sig, args...)` -> ready for immediate inlining!
            func.block_starts.push(u32_of(func.ops.len()));
            func.block_kinds.push(block_kind_byte(BlockKind::Normal));
            let fast_call_at = u32_of(func.extra.len());
            func.extra.push(target.callee.0);
            func.extra.push(sig_id.0);
            func.extra.push(argc_u32);
            for &a in args_emit.iter() {
                push_emit_val(&mut func, a, &mut fixups);
            }
            let fast_res = push(&mut func, Op::Call, Flags::NONE, ret_ty, fast_call_at, loc);
            let fj_at = u32_of(func.extra.len());
            func.extra.push(merge_blk);
            if ret_ty != Ty::NONE {
                func.extra.push(1);
                func.extra.push(fast_res);
            } else {
                func.extra.push(0);
            }
            push(&mut func, Op::Jump, Flags::NONE, Ty::NONE, fj_at, loc);

            // Optional bimorphic second target (`dyn Trait` 2-target inline cache)!
            if let Some((callee2, _)) = secondary {
                func.block_starts.push(u32_of(func.ops.len()));
                func.block_kinds.push(block_kind_byte(BlockKind::Normal));
                let (lhs2, exp2) = if let (Some(vt_ref2), Some(vt_emit)) = (vt2_guard, vtable_base_emit) {
                    let exp = push(&mut func, Op::DataAddr, Flags::NONE, Ty::PTR, vt_ref2.0, loc);
                    (vt_emit, exp)
                } else {
                    let exp = push(&mut func, Op::FuncAddr, Flags::NONE, Ty::PTR, callee2.0, loc);
                    (fp_emit, exp)
                };
                let cmp2_at = u32_of(func.extra.len());
                func.extra.push(int_cond_word(IntCond::Eq));
                push_emit_val(&mut func, lhs2, &mut fixups);
                func.extra.push(exp2);
                let is_hot2 = push(&mut func, Op::Icmp, Flags::NONE, Ty::I1, cmp2_at, loc);
                let br2_at = u32_of(func.extra.len());
                func.extra.push(is_hot2);
                func.extra.push(fast2_blk);
                func.extra.push(0);
                func.extra.push(slow_blk);
                func.extra.push(0);
                push(&mut func, Op::Br, Flags::EXPECT_TRUE, Ty::NONE, br2_at, loc);

                func.block_starts.push(u32_of(func.ops.len()));
                func.block_kinds.push(block_kind_byte(BlockKind::Normal));
                let fast2_call_at = u32_of(func.extra.len());
                func.extra.push(callee2.0);
                func.extra.push(sig_id.0);
                func.extra.push(argc_u32);
                for &a in args_emit.iter() {
                    push_emit_val(&mut func, a, &mut fixups);
                }
                let fast2_res = push(&mut func, Op::Call, Flags::NONE, ret_ty, fast2_call_at, loc);
                let fj2_at = u32_of(func.extra.len());
                func.extra.push(merge_blk);
                if ret_ty != Ty::NONE {
                    func.extra.push(1);
                    func.extra.push(fast2_res);
                } else {
                    func.extra.push(0);
                }
                push(&mut func, Op::Jump, Flags::NONE, Ty::NONE, fj2_at, loc);
            }

            // Slow block: cold `Op::CallIndirect` fallback (automatically sunk out of hot loops!).
            func.block_starts.push(u32_of(func.ops.len()));
            func.block_kinds.push(block_kind_byte(BlockKind::Normal));
            let slow_call_at = u32_of(func.extra.len());
            push_emit_val(&mut func, fp_emit, &mut fixups);
            func.extra.push(sig_id.0);
            func.extra.push(argc_u32);
            for &a in args_emit.iter() {
                push_emit_val(&mut func, a, &mut fixups);
            }
            let slow_res = push(&mut func, Op::CallIndirect, Flags::COLD, ret_ty, slow_call_at, loc);
            let sj_at = u32_of(func.extra.len());
            func.extra.push(merge_blk);
            if ret_ty != Ty::NONE {
                func.extra.push(1);
                func.extra.push(slow_res);
            } else {
                func.extra.push(0);
            }
            push(&mut func, Op::Jump, Flags::NONE, Ty::NONE, sj_at, loc);

            // Merge block: receives `call` result via block param and runs remaining instructions of `split_b`.
            func.block_starts.push(u32_of(func.ops.len()));
            func.block_kinds.push(block_kind_byte(BlockKind::Normal));
            if ret_ty != Ty::NONE {
                let merged = push(&mut func, Op::Param, Flags::NONE, ret_ty, 0, loc);
                set_at(&mut val_map, ci, merged);
            }
            for inst in (ci + 1)..range.end {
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

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in speculative_devirt")?;
    crate::verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok((func, true))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use super::*;
    use crate::{
        builder::{Builder, Full, Param, Variadic},
        func::{Conv, RefKind},
    };

    #[test]
    fn speculative_devirt_splits_hot_indirect_call_into_guarded_direct_call() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let cb_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let fn_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(fn_sig);
        let hot_ref = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let fp = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let res = b.call_indirect(Flags::NONE, fp, cb_sig, &[x]);
        let k1 = b.iconst(Ty::I64, 1);
        let out = b.binary(Op::Add, Flags::NONE, res, k1);
        b.ret(&[out]);
        let func = b.finish_checked().unwrap();

        let call_inst = (0..func.view().len()).find(|&i| func.view().op(i) == Op::CallIndirect).unwrap() as u32;
        let targets = [IndirectTarget::monomorphic(call_inst, hot_ref, cb_sig, 98)];
        let dev = speculative_devirt(func.view(), &targets, 80, TestHeap).unwrap();
        assert_eq!(dev.stats.sites_devirtualized, 1);
        let v = dev.func.view();
        let has_direct = (0..v.len()).any(|i| v.op(i) == Op::Call);
        let has_cold_indirect = (0..v.len()).any(|i| v.op(i) == Op::CallIndirect && Flags(v.flags[i]).contains(Flags::COLD));
        assert!(has_direct && has_cold_indirect, "expected guarded direct Call + cold CallIndirect fallback");

        // Also test bimorphic (2-target) `dyn Trait` inline cache!
        let mut b2 = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let cb2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let fn2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b2.set_signature(fn2);
        let r1 = b2.reference(RefKind::Func, 0);
        let r2 = b2.reference(RefKind::Func, 1);
        let e2 = b2.create_block(BlockKind::Normal);
        b2.begin(e2);
        let fp2 = b2.param(Ty::PTR);
        let x2 = b2.param(Ty::I64);
        let res2 = b2.call_indirect(Flags::NONE, fp2, cb2, &[x2]);
        b2.ret(&[res2]);
        let f2 = b2.finish_checked().unwrap();
        let ci2 = (0..f2.view().len()).find(|&i| f2.view().op(i) == Op::CallIndirect).unwrap() as u32;
        let bi = speculative_devirt(f2.view(), &[IndirectTarget::bimorphic(ci2, r1, 55, r2, 43, cb2)], 80, TestHeap).unwrap();
        assert_eq!(bi.stats.sites_devirtualized, 1);
        let direct_calls = (0..bi.func.view().len()).filter(|&i| bi.func.view().op(i) == Op::Call).count();
        assert_eq!(direct_calls, 2, "bimorphic dyn devirt must emit 2 direct Call arms");
    }

    #[test]
    fn direct_devirt_rewrites_extra_in_place_preserving_contiguity() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let cb_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let fn_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(fn_sig);
        let callee_ref = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let k1 = b.iconst(Ty::I64, 1);
        let before = b.binary(Op::Add, Flags::NONE, x, k1);
        let fp = b.func_addr(callee_ref);
        let res = b.call_indirect(Flags::NONE, fp, cb_sig, &[before]);
        let after = b.binary(Op::Add, Flags::NONE, res, k1);
        b.ret(&[after]);
        let func = b.finish_checked().unwrap();

        let call_inst = (0..func.view().len())
            .find(|&i| func.view().op(i) == Op::CallIndirect)
            .unwrap() as u32;
        let dev = direct_devirt(
            func.view(),
            &[DirectTarget::new(call_inst, callee_ref, cb_sig)],
            TestHeap,
        )
        .unwrap();
        assert_eq!(dev.stats.sites_devirtualized, 1);
        let v = dev.func.view();
        assert_eq!(v.op(call_inst as usize), Op::Call);
        assert_eq!(v.extra.len(), func.view().extra.len(), "in-place rewrite must not grow extra");
    }
}
