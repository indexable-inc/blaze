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

use blaze_hash::Fnv1a64;
use blaze_own::Vec;

use super::{
    SimplifyError,
    dce::{EmitVal, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, filled, push_emit_val},
    set_at, to_idx,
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

    let mut h = Fnv1a64::new().byte(rec.conv).byte(rec.bits).u16_le(rec.params).u16_le(rec.rets);
    for p in slice {
        // Compound row numbers are local to a function. Their members are
        // scalar/vector encodings, never further compound rows (verify::structure_tables).
        if let Some(row) = Ty(p.ty).compound_row() {
            let layout = view.compounds.get(to_idx(row))?;
            if layout.len == 0 {
                return None;
            }
            let start = to_idx(layout.first);
            let end = start.checked_add(to_idx(layout.len))?;
            h = h.u16_le(Ty::NONE.0).u32_le(layout.len);
            for &member in view.compound_tys.get(start..end)? {
                let ty = Ty(member);
                if !ty.is_valid() || ty.is_none() || ty.compound_row().is_some() {
                    return None;
                }
                h = h.u16_le(member);
            }
        } else {
            if !Ty(p.ty).is_valid() || Ty(p.ty).is_none() {
                return None;
            }
            h = h.u16_le(p.ty);
        }
        h = h.byte(p.ext).byte(p.kind);
    }
    Some(h.get())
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

/// A word-aligned method byte offset after the target's vtable header.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct VtableMethodOffset(i32);

impl VtableMethodOffset {
    /// The header contains drop_in_place, size and alignment, in that order.
    pub const HEADER_WORDS: i32 = 3;
    pub const WORD_BYTES_64: i32 = 8;
    pub const MIN_BYTES_64: i32 = Self::HEADER_WORDS * Self::WORD_BYTES_64;
    pub const WORD_BYTES_32: i32 = 4;
    pub const MIN_BYTES_32: i32 = Self::HEADER_WORDS * Self::WORD_BYTES_32;

    pub const fn word_bytes(ptr_bits: u8) -> Option<i32> {
        match ptr_bits {
            32 => Some(Self::WORD_BYTES_32),
            64 => Some(Self::WORD_BYTES_64),
            _ => None,
        }
    }

    pub const fn min_bytes(ptr_bits: u8) -> Option<i32> {
        match Self::word_bytes(ptr_bits) {
            Some(word) => Some(Self::HEADER_WORDS * word),
            None => None,
        }
    }

    pub const fn from_ptr_bits(ptr_bits: u8, byte_offset: i32) -> Option<Self> {
        let Some(word) = Self::word_bytes(ptr_bits) else { return None };
        if byte_offset >= Self::HEADER_WORDS * word && byte_offset % word == 0 {
            Some(Self(byte_offset))
        } else {
            None
        }
    }

    /// Relocations use u64 offsets, but a LIR load has a signed i32 displacement.
    pub const fn from_u64_ptr_bits(ptr_bits: u8, byte_offset: u64) -> Option<Self> {
        if byte_offset >> (i32::BITS - 1) != 0 {
            return None;
        }
        Self::from_ptr_bits(ptr_bits, super::trunc_u32(byte_offset).cast_signed())
    }

    pub const fn new_64(byte_offset: i32) -> Option<Self> {
        Self::from_ptr_bits(64, byte_offset)
    }

    /// Method zero immediately follows the header.
    pub const fn from_slot_index(ptr_bits: u8, method_index: u32) -> Option<Self> {
        let Some(word) = Self::word_bytes(ptr_bits) else { return None };
        let max_index = i32::MAX / word - Self::HEADER_WORDS;
        if method_index > max_index.cast_unsigned() {
            return None;
        }
        Some(Self((Self::HEADER_WORDS + method_index.cast_signed()) * word))
    }

    pub const fn byte_offset(self) -> i32 {
        self.0
    }

    /// Revalidate the offset because the witness stores only the byte displacement.
    pub const fn method_index(self, ptr_bits: u8) -> Option<u32> {
        let Some(word) = Self::word_bytes(ptr_bits) else { return None };
        let Some(offset) = Self::from_ptr_bits(ptr_bits, self.0) else { return None };
        Some((offset.0 / word - Self::HEADER_WORDS).cast_unsigned())
    }
}

/// Callable vtable slots. The size and alignment words cannot be represented.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VtableSlotOffset {
    DropInPlace,
    Method(VtableMethodOffset),
}

impl VtableSlotOffset {
    pub const fn from_ptr_bits(ptr_bits: u8, byte_offset: i32) -> Option<Self> {
        if byte_offset == 0 && VtableMethodOffset::word_bytes(ptr_bits).is_some() {
            return Some(Self::DropInPlace);
        }
        match VtableMethodOffset::from_ptr_bits(ptr_bits, byte_offset) {
            Some(method) => Some(Self::Method(method)),
            None => None,
        }
    }

    pub const fn from_u64_ptr_bits(ptr_bits: u8, byte_offset: u64) -> Option<Self> {
        if byte_offset == 0 {
            return Self::from_ptr_bits(ptr_bits, 0);
        }
        match VtableMethodOffset::from_u64_ptr_bits(ptr_bits, byte_offset) {
            Some(method) => Some(Self::Method(method)),
            None => None,
        }
    }

    pub const fn byte_offset(self) -> i32 {
        match self {
            Self::DropInPlace => 0,
            Self::Method(method) => method.byte_offset(),
        }
    }

    pub const fn as_method(self) -> Option<VtableMethodOffset> {
        match self {
            Self::DropInPlace => None,
            Self::Method(method) => Some(method),
        }
    }
}

/// If `call_inst` is an `Op::CallIndirect` whose callee pointer is loaded from a vtable slot
/// (`Op::Load(vt_ptr, byte_off)`), returns `Some((vt_ptr_val, known_vtable_ref, slot, sig_id))`:
/// - `vt_ptr_val` is the SSA value index of the base vtable pointer (unwrapped through `Freeze`),
/// - `known_vtable_ref = Some(ref_id)` when `vt_ptr` is `Op::DataAddr(ref_id)` with
///   `RefKind::Vtable` (exact concrete vtable -> unconditionally devirtualizable!),
/// - `known_vtable_ref = None` for a split fat-pointer forwarding thunk. This shape
///   alone is not a closed-world proof of the possible incoming metadata values.
pub fn find_vtable_load_base(
    view: View<'_>,
    call_inst: usize,
) -> Option<(u32, Option<RefId>, VtableSlotOffset, SigId)> {
    if call_inst >= view.len() || view.op(call_inst) != Op::CallIndirect {
        return None;
    }
    let call = view.extra.get(to_idx(*view.data.get(call_inst)?)..)?;
    let fp_val = unwrap_freeze(view, *call.first()?);
    let sig_id = SigId(*call.get(1)?);
    let fp_idx = to_idx(fp_val);
    if fp_idx >= view.len() || view.op(fp_idx) != Op::Load || view.flags(fp_idx).contains(Flags::VOLATILE) {
        return None;
    }
    let load = view.extra.get(to_idx(*view.data.get(fp_idx)?)..)?;
    let base_val = unwrap_freeze(view, *load.first()?);
    let byte_off = load.get(1)?.cast_signed();
    let Ok(ptr_bits) = u8::try_from(view.head.ptr_bits) else { return None };
    let slot = VtableSlotOffset::from_ptr_bits(ptr_bits, byte_off)?;
    let base_idx = to_idx(base_val);
    if base_idx >= view.len() {
        return None;
    }
    if view.op(base_idx) == Op::DataAddr {
        let vt_ref = RefId(*view.data.get(base_idx)?);
        let rec = view.refs.get(vt_ref.index())?;
        return (RefKind::from_word(rec.kind) == Some(RefKind::Vtable))
            .then_some((base_val, Some(vt_ref), slot, sig_id));
    }
    // An aligned callback field is not evidence of a vtable. Recognize only
    // (data, metadata, args...) -> metadata[slot](data, args...), with the
    // two pointer halves adjacent at entry and metadata absent from the call.
    let VtableSlotOffset::Method(_) = slot else { return None };
    let entry = view.sigs.get(to_idx(view.head.sig))?;
    let method = view.sigs.get(sig_id.index())?;
    let argc = to_idx(*call.get(2)?);
    if base_idx != 1 || argc == 0 || usize::from(method.params) != argc
        || usize::from(entry.params) != argc.checked_add(1)?
        || entry.conv != method.conv || entry.rets != method.rets || entry.bits != 0 || method.bits != 0
        || view.op(0) != Op::Param || view.op(1) != Op::Param
        || *view.tys.first()? != Ty::PTR.0 || *view.tys.get(1)? != Ty::PTR.0
    {
        return None;
    }
    for (i, &arg) in call.get(3..3usize.checked_add(argc)?)?.iter().enumerate() {
        let expected = if i == 0 { 0 } else { i + 1 };
        if to_idx(unwrap_freeze(view, arg)) != expected {
            return None;
        }
    }
    Some((base_val, None, slot, sig_id))
}

/// Returns the known vtable (if any), callable slot and signature of a vtable load.
#[inline]
pub fn find_vtable_load_slot(
    view: View<'_>,
    call_inst: usize,
) -> Option<(Option<RefId>, VtableSlotOffset, SigId)> {
    find_vtable_load_base(view, call_inst).map(|(_, vt, slot, sig)| (vt, slot, sig))
}

/// If `call_inst` is an `Op::CallIndirect` whose callee pointer is loaded from a vtable slot
/// (`Op::Load(vt_ptr, byte_off)`), returns `Some((known_vtable_ref, byte_off, sig_id))`.
#[inline]
pub fn find_vtable_load_site(view: View<'_>, call_inst: usize) -> Option<(Option<RefId>, i32, SigId)> {
    find_vtable_load_slot(view, call_inst).map(|(vt, slot, sig)| (vt, slot.byte_offset(), sig))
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

/// Rewrites all eligible hot sites with one block remap, one emission pass and one
/// verification. Duplicate profile records select the first eligible target per site.
pub fn speculative_devirt<A: Allocator + Copy>(
    view: View<'_>,
    targets: &[IndirectTarget],
    min_hit_percent: u8,
    alloc: A,
) -> Result<DevirtOutput<A>, SimplifyError> {
    if targets.is_empty() || view.head.ptr_bits != 64 {
        return Ok(DevirtOutput { func: view.to_func_in(alloc), stats: DevirtStats::default() });
    }
    let mut sites = filled(view.len(), None, &alloc);
    let is_func = |r: RefId| {
        view.refs.get(r.index()).and_then(|rec| RefKind::from_word(rec.kind)) == Some(RefKind::Func)
    };
    let mut total = 0u32;
    let mut output_insts = view.len();
    let mut output_extra = view.extra.len();
    for mut target in targets.iter().copied() {
        let ci = to_idx(target.call_inst);
        let Some(slot) = sites.get_mut(ci) else { continue };
        if slot.is_some() || view.op(ci) != Op::CallIndirect
            || view.flags(ci).contains(Flags::COLD) || !is_func(target.callee)
        {
            continue;
        }
        let extra_at = to_idx(at(view.data, ci, 0));
        if view.extra.get(extra_at.saturating_add(1)) != Some(&target.sig.0) {
            continue;
        }
        target.secondary = target.secondary.filter(|&(r, h)| h > 0 && r != target.callee && is_func(r));
        if target.total_hit_percent() >= min_hit_percent {
            // Each guard emits an address, comparison, branch, call and jump.
            // The original call moves to the slow arm, with a new jump to merge.
            let guards = if target.secondary.is_some() { 2 } else { 1 };
            let argc = to_idx(at(view.extra, extra_at + 2, 0));
            let returns = usize::from(at(view.tys, ci, 0) != Ty::NONE.0);
            let jump = 2 + returns;
            output_insts = output_insts.saturating_add(guards * 5 + 1 + returns);
            let guard_words = argc.saturating_add(3 + 5 + 3 + jump);
            output_extra = output_extra.saturating_add(guard_words.saturating_mul(guards)).saturating_add(jump);
            if output_insts >= to_idx(NONE) || output_extra >= to_idx(NONE) {
                return Err(SimplifyError::Refused { inst: ci, what: "guarded calls exceed LIR column limits" });
            }
            *slot = Some(target);
            total += 1;
        }
    }
    if total == 0 {
        return Ok(DevirtOutput { func: view.to_func_in(alloc), stats: DevirtStats::default() });
    }

    // Existing edges enter the first guard's block. Each site adds fast, slow
    // and merge blocks, plus another guard and fast block for a second target.
    // Count splits before copying any edges, including forward references.
    let blocks = view.blocks();
    let mut blk_map = Vec::with_capacity_in(blocks, alloc);
    let mut next = 0usize;
    for b in 0..blocks {
        blk_map.push(u32_of(next));
        next += 1;
        for inst in view.block(Block(u32_of(b))) {
            if let Some(Some(target)) = sites.get(inst) {
                next += if target.secondary.is_some() { 5 } else { 3 };
            }
        }
    }

    let mut func = View {
        ops: &[], flags: &[], tys: &[], data: &[], extra: &[], attrs: &[], locs: &[],
        block_starts: &[], block_kinds: &[], ..view
    }.to_func_in(alloc);
    func.ops.reserve(output_insts);
    func.flags.reserve(output_insts);
    func.tys.reserve(output_insts);
    func.data.reserve(output_insts);
    func.attrs.reserve(output_insts);
    func.locs.reserve(output_insts);
    func.extra.reserve(output_extra);
    func.block_starts.reserve(next);
    func.block_kinds.reserve(next);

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

        for ci in range {
            let Some(target) = at(&sites, ci, None) else {
                let mapped = copy_remapped_with_fixups(&view, ci, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, ci, mapped);
                continue;
            };
            let extra_at = to_idx(at(view.data, ci, 0));
            let fp_val = at(view.extra, extra_at, 0);
            let sig_id = target.sig;
            let argc_u32 = at(view.extra, extra_at + 2, 0);
            let argc = to_idx(argc_u32);
            let ret_ty = Ty(at(view.tys, ci, 0));
            let call_flags = view.flags(ci);
            let added_blocks = if target.secondary.is_some() { 5 } else { 3 };
            let merge_blk = u32_of(func.block_starts.len() + added_blocks - 1);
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
            let start = extra_at + 3;
            let args = view.extra.get(start..start + argc).ok_or(SimplifyError::Refused {
                inst: ci, what: "truncated indirect call arguments",
            })?;

            // Each miss enters the next guard, or the original indirect call
            // after the last guard. All successful arms jump over it to merge.
            let first = (target.callee, target.vtable);
            let second = target.secondary.map(|(r, _)| (r, target.secondary_vtable));
            for (callee, hint) in core::iter::once(first).chain(second) {
                let fast = u32_of(func.block_starts.len());
                let (lhs, expected) = if let (Some(vt), Some(base)) = (valid_vtable(hint), vtable_base_emit) {
                    (base, push(&mut func, Op::DataAddr, Flags::NONE, Ty::PTR, vt.0, loc))
                } else {
                    (fp_emit, push(&mut func, Op::FuncAddr, Flags::NONE, Ty::PTR, callee.0, loc))
                };
                let cmp_at = u32_of(func.extra.len());
                func.extra.push(IntCond::Eq.word());
                push_emit_val(&mut func, lhs, &mut fixups);
                func.extra.push(expected);
                let is_hot = push(&mut func, Op::Icmp, Flags::NONE, Ty::I1, cmp_at, loc);
                let br_at = u32_of(func.extra.len());
                func.extra.extend_from_slice(&[is_hot, fast, 0, fast + 1, 0]);
                push(&mut func, Op::Br, Flags::EXPECT_TRUE, Ty::NONE, br_at, loc);

                func.block_starts.push(u32_of(func.ops.len()));
                func.block_kinds.push(BlockKind::Normal.to_byte());
                let call_at = u32_of(func.extra.len());
                func.extra.extend_from_slice(&[callee.0, sig_id.0, argc_u32]);
                for &arg in args {
                    push_emit_val(&mut func, EmitVal::resolve(&val_map, arg), &mut fixups);
                }
                let result = push(&mut func, Op::Call, call_flags, ret_ty, call_at, loc);
                let jump_at = u32_of(func.extra.len());
                func.extra.push(merge_blk);
                if ret_ty != Ty::NONE {
                    func.extra.extend_from_slice(&[1, result]);
                } else {
                    func.extra.push(0);
                }
                push(&mut func, Op::Jump, Flags::NONE, Ty::NONE, jump_at, loc);
                func.block_starts.push(u32_of(func.ops.len()));
                func.block_kinds.push(BlockKind::Normal.to_byte());
            }

            let slow_call_at = u32_of(func.extra.len());
            push_emit_val(&mut func, fp_emit, &mut fixups);
            func.extra.push(sig_id.0);
            func.extra.push(argc_u32);
            for &arg in args {
                push_emit_val(&mut func, EmitVal::resolve(&val_map, arg), &mut fixups);
            }
            let slow_res = push(&mut func, Op::CallIndirect, call_flags | Flags::COLD, ret_ty, slow_call_at, loc);
            let sj_at = u32_of(func.extra.len());
            func.extra.push(merge_blk);
            if ret_ty != Ty::NONE {
                func.extra.push(1);
                func.extra.push(slow_res);
            } else {
                func.extra.push(0);
            }
            push(&mut func, Op::Jump, Flags::NONE, Ty::NONE, sj_at, loc);

            // Merge block: receives `call` result via block param and runs the original block tail.
            func.block_starts.push(u32_of(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            if ret_ty != Ty::NONE {
                let merged = push(&mut func, Op::Param, Flags::NONE, ret_ty, 0, loc);
                set_at(&mut val_map, ci, merged);
            }
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in speculative_devirt")?;
    crate::verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(DevirtOutput { func, stats: DevirtStats { sites_devirtualized: total } })
}

#[inline]
fn u32_of(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn at<T: Copy>(s: &[T], i: usize, default: T) -> T {
    s.get(i).copied().unwrap_or(default)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;
    use super::*;
    use crate::{
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{Conv, RefKind},
    };

    #[test]
    fn vtable_slot_layout_and_method_indices() {
        use super::{VtableMethodOffset as Method, VtableSlotOffset as Slot};

        assert_eq!(Method::new_64(12), None);
        assert_eq!(Method::new_64(24), Method::from_slot_index(64, 0));
        assert_eq!(Method::from_slot_index(32, 0).unwrap().method_index(64), None);
        assert_eq!(Method::from_ptr_bits(32, 28).unwrap().method_index(64), None);
        for (bits, word, first) in [(32, 4, 12), (64, 8, 24)] {
            assert_eq!(Method::word_bytes(bits), Some(word));
            assert_eq!(Method::min_bytes(bits), Some(first));
            assert_eq!(Method::from_ptr_bits(bits, 0), None);
            assert_eq!(Slot::from_ptr_bits(bits, 0), Some(Slot::DropInPlace));
            assert_eq!(Slot::from_u64_ptr_bits(bits, 0), Some(Slot::DropInPlace));
            assert_eq!(Slot::DropInPlace.byte_offset(), 0);
            assert_eq!(Slot::DropInPlace.as_method(), None);
            for offset in [i32::MIN, -word, 1, word, 2 * word, first - 1, first + 1, i32::MAX] {
                assert_eq!(Method::from_ptr_bits(bits, offset), None);
                assert_eq!(Slot::from_ptr_bits(bits, offset), None);
                assert_eq!(Slot::from_u64_ptr_bits(bits, u64::from(offset.cast_unsigned())), None);
            }
            let last = (i32::MAX / word - 3).cast_unsigned();
            for index in [0, 1, 17, last] {
                let offset = first + word * index.cast_signed();
                let wide = u64::from(offset.cast_unsigned());
                let method = Method::from_slot_index(bits, index).unwrap();
                assert_eq!(method.byte_offset(), offset);
                assert_eq!(method.method_index(bits), Some(index));
                assert_eq!(Method::from_ptr_bits(bits, offset), Some(method));
                assert_eq!(Method::from_u64_ptr_bits(bits, wide), Some(method));
                let slot = Slot::Method(method);
                assert_eq!(slot.as_method(), Some(method));
                assert_eq!(slot.byte_offset(), offset);
                assert_eq!(Slot::from_ptr_bits(bits, offset), Some(slot));
                assert_eq!(Slot::from_u64_ptr_bits(bits, wide), Some(slot));
            }
            assert_eq!(Method::from_slot_index(bits, last + 1), None);
            assert_eq!(Method::from_slot_index(bits, u32::MAX), None);
            for offset in [1 << 31, 1 << 32, (1 << 32) + 24, u64::MAX] {
                assert_eq!(Method::from_u64_ptr_bits(bits, offset), None);
                assert_eq!(Slot::from_u64_ptr_bits(bits, offset), None);
            }
        }
        for bits in [0, 16, 128, u8::MAX] {
            assert_eq!(Method::word_bytes(bits), None);
            assert_eq!(Method::min_bytes(bits), None);
            assert_eq!(Method::from_slot_index(bits, 0), None);
            assert_eq!(Method::new_64(24).unwrap().method_index(bits), None);
            assert_eq!(Slot::from_ptr_bits(bits, 0), None);
            assert_eq!(Slot::from_u64_ptr_bits(bits, 24), None);
        }
    }

    #[test]
    fn only_known_vtables_can_dispatch_drop() {
        for bits in [32u8, 64] {
            let word = VtableMethodOffset::word_bytes(bits).unwrap();
            let first = VtableMethodOffset::from_slot_index(bits, 0).unwrap();
            for (offset, expected) in [
                (0, Some(VtableSlotOffset::DropInPlace)),
                (word, None),
                (2 * word, None),
                (first.byte_offset(), Some(VtableSlotOffset::Method(first))),
                (first.byte_offset() + 1, None),
            ] {
                let mut b = Builder::<TestHeap, Full>::new_in(u32::from(bits), TestHeap);
                let ptr = Param::of(Ty::PTR);
                let sig = b.sig(Conv::C, Variadic::No, &[ptr], &[ptr]);
                let thunk = b.sig(Conv::C, Variadic::No, &[ptr, ptr], &[ptr]);
                b.set_signature(thunk);
                let vt = b.reference(RefKind::Vtable, 0);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let data = b.param(Ty::PTR);
                let metadata = b.param(Ty::PTR);
                let known = b.data_addr(vt);
                let fp = b.load(Ty::PTR, Flags::NONE, known, offset, MemAttrs::aligned(0));
                let exact = b.call_indirect(Flags::NONE, fp, sig, &[data]);
                let fp = b.load(Ty::PTR, Flags::NONE, metadata, offset, MemAttrs::aligned(0));
                let dynamic = b.call_indirect(Flags::NONE, fp, sig, &[data]);
                b.ret(&[dynamic]);
                let f = b.finish_checked().unwrap();
                assert_eq!(
                    find_vtable_load_slot(f.view(), exact.index()),
                    expected.map(|s| (Some(vt), s, sig)),
                );
                assert_eq!(
                    find_vtable_load_site(f.view(), exact.index()),
                    expected.map(|_| (Some(vt), offset, sig)),
                );
                let method = expected.filter(|s| matches!(s, VtableSlotOffset::Method(_)));
                assert_eq!(
                    find_vtable_load_slot(f.view(), dynamic.index()),
                    method.map(|s| (None, s, sig)),
                );
                assert_eq!(
                    find_vtable_load_site(f.view(), dynamic.index()),
                    method.map(|_| (None, offset, sig)),
                );
            }
        }
    }

    #[test]
    fn signature_hash_uses_members_not_local_row_numbers() {
        let fingerprint = |prefix: bool, last: Ty| {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            if prefix {
                b.compound(&[Ty::I32, Ty::I32]);
            }
            let pair = b.compound(&[Ty::I64, last]);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(pair)], &[]);
            sig_fingerprint(b.func(), sig).unwrap()
        };
        assert_eq!(fingerprint(false, Ty::PTR), fingerprint(true, Ty::PTR));
        assert_ne!(fingerprint(false, Ty::PTR), fingerprint(false, Ty::I64));
    }

    #[test]
    fn aligned_callback_fields_are_not_vtables_and_batch_once_per_site() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let a = b.reference(RefKind::Func, 0);
        let c = b.reference(RefKind::Func, 1);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let obj = b.param(Ty::PTR);
        let callback = b.load(Ty::PTR, Flags::NONE, obj, VtableMethodOffset::MIN_BYTES_64, MemAttrs::aligned(3));
        let first = b.call_indirect(Flags::PURE, callback, sig, &[obj]);
        let second = b.call_indirect(Flags::PURE, callback, sig, &[first]);
        b.ret(&[second]);
        let f = b.finish_checked().unwrap();
        assert_eq!(find_vtable_load_site(f.view(), first.index()), None);
        let mono = IndirectTarget::monomorphic(first.0, a, sig, 95);
        let bi = IndirectTarget::bimorphic(second.0, a, 50, c, 45, sig);
        let out = speculative_devirt(f.view(), &[bi, mono, bi], 80, TestHeap).unwrap();
        assert_eq!(out.stats.sites_devirtualized, 2);
        let v = out.func.view();
        assert_eq!(v.blocks(), 9);
        assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::Call).count(), 3);
        assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::CallIndirect).count(), 2);
        for i in 0..v.len() {
            if matches!(v.op(i), Op::Call | Op::CallIndirect) {
                assert!(v.flags(i).contains(Flags::PURE));
            }
        }
    }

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
