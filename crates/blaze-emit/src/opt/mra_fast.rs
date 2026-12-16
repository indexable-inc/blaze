//! Single-Pass Backwards SSA Linear-Scan Fast Register Allocator (`mra_fast`,
//! `regalloc2-fastalloc` style) for [`super::super::EmitProfile::Fast`].
//!
//! Designed specifically for cold / unprofiled / mega functions (~98% of compile-time volume):
//! - **No interference graph, live intervals or copy-edge graph.** Cross-block uses share
//!   one stamped predecessor walk per virtual register to validate reaching definitions.
//! - **1 flat `O(N)` pre-scan** classifies each [`VReg`] as block-local vs cross-block/multi-def
//!   global, validates `CallClobbers` & `VRegClass`, and seeds a sparse 64-bit `u64` physical
//!   register liveness mask (`O(B)` worklist only when physical registers cross block boundaries).
//! - **1 backwards linear-scan pass per block** assigns registers in `O(1)` via `trailing_zeros`
//!   bitmasks, reuses live registers across uses, honors copy hints (`Mov` / `ParallelCopy`
//!   coalescing), handles fixed-register constraints (`Call` args/returns/clobbers, IPRA,
//!   `Vec128` across calls, `Stxr` early-clobber, writeback `Ldr`/`Ldp` aliasing, `RawWord`),
//!   evicts via Belady furthest-next-use (`min reg_stamp` in backwards order — exact MIN oracle),
//!   upgrades call-crossing locals into free callee-saved registers before spilling, and lowers
//!   arbitrary `ParallelCopy` cycles with zero recursion.
//! - Supports post-RA `mverify` and reports exact IPRA [`blaze_tier::CallClobbers`],
//!   callee-saved masks, spill bytes, and `MRaStats::fast_ra_hits = 1`.

use blaze_own::{Alloc, Vec};
use blaze_tier::RegSet;

use super::{
    ALL_CALL_ARG_PHYS_MASK, BlockRaFlags, BoundCallClobbers, CopyLoc, LivenessPhase, MRaError,
    MRaOpts, MRaOut, MRaStats, NONE_U32, NO_REG, RET_FP_PHYS_MASK, RegBank, RegPools, RegWrites,
    SpillEmitter, SpillSlots, class_spill_size, explicit_phys_masks, is_call_op,
    is_redundant_self_move, preg_bit, preg_mask, remap_op_regs, slice_at, slice_set, subslice,
    swap_remove_fast, to_idx, u32_of, visit_op_defs, visit_op_uses,
};
use super::super::mfunc::{
    AddrMode, FpAluOp, MBlock, MFunc, MInst, MInstFlags, MOp, MReg, MemSize, NO_NOTE, NO_VFLAG,
    PReg, VReg, VRegClass, VecAluOp, mverify,
};

/// Bitmask of `V8..=V15` in the 64-bit register space (bits `40..=47`): AAPCS64 preserves only
/// the low 64 bits (`D8..=D15`) across calls, so 128-bit `Vec128` values cannot survive calls in
/// `V8..=V15`.
const VEC128_CALL_FORBID_MASK: u64 = 0x0000_ff00_0000_0000u64;

/// Per-`VReg` bit-packed classification and spill-soundness flags.
const VF_SEEN_DEF: u8 = 1 << 0;
const VF_SEEN_USE: u8 = 1 << 1;
const VF_GLOBAL: u8 = 1 << 2;
const VF_ALLOCATED: u8 = 1 << 3;
const VF_SPILL_READ: u8 = 1 << 4;
const VF_SPILL_WRITTEN: u8 = 1 << 5;
const VF_MULTI_DEF_BLK: u8 = 1 << 6;
const VF_MULTI_EXT_USE: u8 = 1 << 7;

/// One rewritten machine instruction buffered in reverse order during the per-block backward scan.
#[derive(Clone, Copy)]
struct RevInst {
    op: MOp,
    flags: MInstFlags,
    vdef: u32,
    vuse: u32,
    note: u32,
}

/// Instruction-wide physical definition and early-clobber masks, seeded from fixed physical
/// definitions (`op_pd`) so live-through evacuations, sibling def temporaries, and early-clobber
/// inputs never collide with a register written by the instruction.
#[derive(Clone, Copy)]
struct InstDefMasks {
    def_used: u64,
    early_clobber: u64,
}

impl InstDefMasks {
    #[inline]
    const fn from_fixed(op_pd: u64, early_clobber_dst: bool) -> Self {
        Self {
            def_used: op_pd,
            early_clobber: if early_clobber_dst { op_pd } else { 0 },
        }
    }

    #[inline]
    fn record_def(&mut self, bit: u8, early_clobber_dst: bool) {
        let bm = 1u64 << bit;
        self.def_used |= bm;
        if early_clobber_dst {
            self.early_clobber |= bm;
        }
    }
}

#[inline]
const fn preg_from_bit(bit: u8) -> PReg {
    if bit < 32 {
        PReg::Gpr(bit)
    } else {
        PReg::V(bit - 32)
    }
}

/// Precomputed bitmasks and preferred orderings for `O(1)` register selection.
struct FastPoolMasks {
    gpr_scratch_mask: u64,
    gpr_callee_mask: u64,
    fp_scratch_mask: u64,
    fp_callee_mask: u64,
    custom_gpr_order: Option<[u8; 16]>,
    custom_gpr_len: usize,
}

impl FastPoolMasks {
    fn from_pools(pools: &RegPools, has_custom_gpr_order: bool) -> Self {
        let mut gpr_scratch_mask = 0u64;
        for &hw in pools.scratch_slice(RegBank::Gpr) {
            if hw < 32 {
                gpr_scratch_mask |= 1u64 << hw;
            }
        }
        let mut gpr_callee_mask = 0u64;
        for &hw in pools.callee_slice(RegBank::Gpr) {
            if hw < 32 {
                gpr_callee_mask |= 1u64 << hw;
            }
        }
        let mut fp_scratch_mask = 0u64;
        for &hw in pools.scratch_slice(RegBank::Fp) {
            if hw < 32 {
                fp_scratch_mask |= 1u64 << (32 + hw);
            }
        }
        let mut fp_callee_mask = 0u64;
        for &hw in pools.callee_slice(RegBank::Fp) {
            if hw < 32 {
                fp_callee_mask |= 1u64 << (32 + hw);
            }
        }
        let (custom_gpr_order, custom_gpr_len) = if has_custom_gpr_order {
            (Some(pools.gpr_scratch), pools.gpr_scratch_len)
        } else {
            (None, 0)
        };
        Self {
            gpr_scratch_mask,
            gpr_callee_mask,
            fp_scratch_mask,
            fp_callee_mask,
            custom_gpr_order,
            custom_gpr_len,
        }
    }

    #[inline]
    const fn bank_scratch(&self, is_fp: bool) -> u64 {
        if is_fp { self.fp_scratch_mask } else { self.gpr_scratch_mask }
    }

    #[inline]
    const fn bank_callee(&self, is_fp: bool) -> u64 {
        if is_fp { self.fp_callee_mask } else { self.gpr_callee_mask }
    }

    #[inline]
    const fn bank_all(&self, is_fp: bool) -> u64 {
        self.bank_scratch(is_fp) | self.bank_callee(is_fp)
    }

    #[inline]
    const fn is_allocatable_bit(&self, is_fp: bool, bit: u8) -> bool {
        bit < 64 && (self.bank_all(is_fp) & (1u64 << bit)) != 0
    }

    /// Picks one free register bit in `O(1)` (`trailing_zeros` on bitmasks), preferring
    /// `X9..=X15` / `V16..=V28` caller-saved scratch before argument regs and callee-saved regs.
    #[inline]
    fn pick_free(&self, is_fp: bool, avail: u64) -> Option<u8> {
        if !is_fp {
            if let Some(order) = self.custom_gpr_order {
                for &hw in subslice(&order, 0, self.custom_gpr_len) {
                    if (avail & (1u64 << hw)) != 0 {
                        return Some(hw);
                    }
                }
                let callee = avail & self.gpr_callee_mask;
                return (callee != 0).then(|| lowest_bit(callee));
            }
            // Prefer non-arg caller-saved scratch (`X9..=X15`, bits 9..=15), then `X8`, then `X0..=X7`.
            let scratch = avail & self.gpr_scratch_mask;
            if scratch != 0 {
                let high = scratch & 0x0000_fe00;
                if high != 0 {
                    return Some(lowest_bit(high));
                }
                if (scratch & (1u64 << 8)) != 0 {
                    return Some(8);
                }
                return Some(lowest_bit(scratch));
            }
            let callee = avail & self.gpr_callee_mask;
            return (callee != 0).then(|| lowest_bit(callee));
        }

        let scratch = avail & self.fp_scratch_mask;
        if scratch != 0 {
            // Prefer `V16..=V28` (bits 48..=60) before `V0..=V7` (bits 32..=39).
            let high = scratch & (0x1fff_0000u64 << 32);
            if high != 0 {
                return Some(lowest_bit(high));
            }
            return Some(lowest_bit(scratch));
        }
        let callee = avail & self.fp_callee_mask;
        (callee != 0).then(|| lowest_bit(callee))
    }

    /// Picks a free register preferring callee-saved FIRST (used when upgrading a live `VReg`
    /// across a `Call` without spilling!).
    #[inline]
    fn pick_free_callee_first(&self, is_fp: bool, avail: u64) -> Option<u8> {
        let callee = avail & self.bank_callee(is_fp);
        if callee != 0 {
            return Some(lowest_bit(callee));
        }
        self.pick_free(is_fp, avail)
    }
}

/// Lowest set bit index (`0..=64`) of a 64-bit register mask.
#[inline]
const fn lowest_bit(mask: u64) -> u8 {
    let [b0, _, _, _] = mask.trailing_zeros().to_le_bytes();
    b0
}

/// Forward-order micro-snippet builder that flushes reversed into a block's `rev_block` buffer.
struct Snippet<'a> {
    insts: Vec<RevInst, Alloc<'a>>,
    spill_base_reg: PReg,
    protected: u64,
    inst: MInst,
    spills: u32,
    reloads: u32,
}

impl<'a> Snippet<'a> {
    fn new(opts: MRaOpts<'_>, alloc: Alloc<'a>) -> Self {
        Self {
            insts: Vec::new_in(alloc),
            spill_base_reg: opts.spill_base_reg,
            protected: u64::from(opts.reserved_gprs),
            inst: MInst(NONE_U32),
            spills: 0,
            reloads: 0,
        }
    }

    #[inline]
    fn begin(&mut self, inst: MInst) {
        self.inst = inst;
        self.insts.clear();
    }

    #[inline]
    fn push(&mut self, op: MOp, flags: MInstFlags, vdef: u32, vuse: u32, note: u32) {
        self.insts.push(RevInst { op, flags, vdef, vuse, note });
    }

    #[inline]
    fn flush_reversed_into(&mut self, rev_block: &mut Vec<RevInst, Alloc<'a>>) {
        while let Some(inst) = self.insts.pop() {
            rev_block.push(inst);
        }
    }
}

impl SpillEmitter for Snippet<'_> {
    fn spill_base(&self) -> PReg {
        self.spill_base_reg
    }

    fn spill_op(&mut self, op: MOp, flags: MInstFlags) {
        self.push(op, flags, NO_VFLAG, NO_VFLAG, NO_NOTE);
    }

    fn record_load(&mut self, _off: u32) {
        self.reloads = self.reloads.saturating_add(1);
    }

    fn record_store(&mut self, _off: u32) {
        self.spills = self.spills.saturating_add(1);
    }
}

impl Snippet<'_> {
    fn emit_spill_load_safe(
        &mut self,
        dst: PReg,
        off: u32,
        size: MemSize,
        live: u64,
    ) -> Result<(), MRaError> {
        self.emit_copy_loc(CopyLoc::Reg(dst), CopyLoc::Spill { off, size }, live)
    }

    fn emit_spill_store_safe(
        &mut self,
        src: PReg,
        off: u32,
        size: MemSize,
        phys_live: u64,
        live_sc: u64,
    ) -> Result<(), MRaError> {
        self.emit_copy_loc(CopyLoc::Spill { off, size }, CopyLoc::Reg(src), phys_live | live_sc)
    }

    fn emit_copy_loc(&mut self, dst: CopyLoc, src: CopyLoc, live: u64) -> Result<(), MRaError> {
        let inst = self.inst;
        // Fast allocation never creates rematerialized locations.
        let live = live | self.protected;
        super::emit_copy_loc(self, inst, dst, src, live, |_, _, _| {
            Err(MRaError::InvalidParallelCopy { inst })
        })
    }
}

/// Active per-block backwards register-allocation state (all fixed-size stack arrays + flat slices).
struct FastBlockState<'s> {
    pools: FastPoolMasks,
    vreg_class: &'s [VRegClass],
    vreg_flags: &'s mut [u8],
    vreg_spill_off: &'s mut [u32],
    vreg_to_reg: &'s mut [u8],
    reg_to_vreg: [u32; 64],
    reg_stamp: [u32; 64],
    /// Bitmask of currently FREE allocatable physical registers (`1` = free, `0` = occupied/unallocatable).
    free_mask: u64,
    /// Bitmask of currently OCCUPIED physical registers (`1` = holds a live `VReg`).
    occ_mask: u64,
    /// Bitmask of physical registers holding live non-`VReg` ABI/fixed values.
    phys_live: u64,
    tick: u32,
    spills: &'s mut SpillSlots,
}

impl<'s> FastBlockState<'s> {
    fn new(
        pools: FastPoolMasks,
        vreg_class: &'s [VRegClass],
        vreg_flags: &'s mut [u8],
        vreg_spill_off: &'s mut [u32],
        vreg_to_reg: &'s mut [u8],
        spills: &'s mut SpillSlots,
    ) -> Self {
        let all_alloc = pools.bank_all(false) | pools.bank_all(true);
        Self {
            pools,
            vreg_class,
            vreg_flags,
            vreg_spill_off,
            vreg_to_reg,
            reg_to_vreg: [NONE_U32; 64],
            reg_stamp: [0u32; 64],
            free_mask: all_alloc,
            occ_mask: 0,
            phys_live: 0,
            tick: 1,
            spills,
        }
    }

    /// Resets per-block register occupancy in `O(popcount(occ_mask))` (never clears `vreg_to_reg`!).
    #[inline]
    fn reset_for_block(&mut self, block_p_live_out: u64) {
        let mut m = self.occ_mask;
        while m != 0 {
            let bit = to_idx(m.trailing_zeros());
            m &= m - 1;
            let v = slice_at(&self.reg_to_vreg, bit, NONE_U32);
            if v != NONE_U32 {
                slice_set(self.vreg_to_reg, to_idx(v), NO_REG);
                slice_set(&mut self.reg_to_vreg, bit, NONE_U32);
            }
        }
        self.occ_mask = 0;
        self.free_mask = self.pools.bank_all(false) | self.pools.bank_all(true);
        self.phys_live = block_p_live_out;
        self.tick = 1;
    }

    #[inline]
    fn next_tick(&mut self) -> u32 {
        let t = self.tick;
        self.tick = t.wrapping_add(1);
        t
    }

    #[inline]
    fn ensure_spill_slot(&mut self, v: u32) -> Result<(u32, MemSize), MRaError> {
        let vi = to_idx(v);
        let cls = slice_at(self.vreg_class, vi, VRegClass::Gpr64);
        let size = class_spill_size(cls);
        let existing = slice_at(self.vreg_spill_off, vi, NONE_U32);
        if existing != NONE_U32 {
            return Ok((existing, size));
        }
        let off = self.spills.alloc_slot(size)?;
        slice_set(self.vreg_spill_off, vi, off);
        Ok((off, size))
    }

    #[inline]
    fn mark_spill_read(&mut self, v: u32) {
        if let Some(f) = self.vreg_flags.get_mut(to_idx(v)) {
            *f |= VF_SPILL_READ;
        }
    }

    #[inline]
    fn mark_spill_written(&mut self, v: u32) {
        if let Some(f) = self.vreg_flags.get_mut(to_idx(v)) {
            *f |= VF_SPILL_WRITTEN;
        }
    }

    #[inline]
    fn bind_reg(&mut self, v: u32, bit: u8) {
        let bi = usize::from(bit);
        let mask = 1u64 << bit;
        slice_set(&mut self.reg_to_vreg, bi, v);
        slice_set(self.vreg_to_reg, to_idx(v), bit);
        let t = self.next_tick();
        slice_set(&mut self.reg_stamp, bi, t);
        self.free_mask &= !mask;
        self.occ_mask |= mask;
        if let Some(f) = self.vreg_flags.get_mut(to_idx(v)) {
            *f |= VF_ALLOCATED;
        }
    }

    #[inline]
    fn free_reg(&mut self, bit: u8) {
        let bi = usize::from(bit);
        let v = slice_at(&self.reg_to_vreg, bi, NONE_U32);
        if v != NONE_U32 {
            slice_set(self.vreg_to_reg, to_idx(v), NO_REG);
            slice_set(&mut self.reg_to_vreg, bi, NONE_U32);
        }
        let mask = 1u64 << bit;
        self.occ_mask &= !mask;
        let is_fp = bit >= 32;
        if self.pools.is_allocatable_bit(is_fp, bit) {
            self.free_mask |= mask;
        }
    }

    /// Evacuates whatever `VReg` currently occupies `bit`:
    /// - If a free register `dst_bit` outside `forbidden_mask | phys_live` exists in the same
    ///   bank (preferring callee-saved when `prefer_callee` is true, e.g. across a call), moves the
    ///   `VReg` to `dst_bit` and emits `mov preg(bit), preg(dst_bit)` into `post` (runs AFTER the
    ///   current instruction in forward order).
    /// - Otherwise spills the `VReg` to its spill slot and emits `ldr preg(bit), [sp, #off]` into
    ///   `post` (runs AFTER the current instruction in forward order).
    fn evacuate_reg(
        &mut self,
        bit: u8,
        forbidden_mask: u64,
        prefer_callee: bool,
        post: &mut Snippet<'_>,
    ) -> Result<(), MRaError> {
        let bi = usize::from(bit);
        let v = slice_at(&self.reg_to_vreg, bi, NONE_U32);
        if v == NONE_U32 {
            return Ok(());
        }
        let vi = to_idx(v);
        let cls = slice_at(self.vreg_class, vi, VRegClass::Gpr64);
        let is_fp = cls.is_fp_or_vec();
        let extra_forbid = if prefer_callee && cls == VRegClass::Vec128 {
            VEC128_CALL_FORBID_MASK
        } else {
            0
        };
        let avail = self.free_mask & !(self.phys_live | forbidden_mask | extra_forbid);
        let new_bit = if prefer_callee {
            self.pools.pick_free_callee_first(is_fp, avail)
        } else {
            self.pools.pick_free(is_fp, avail)
        };
        let old_preg = preg_from_bit(bit);

        if let Some(nb) = new_bit {
            let old_stamp = slice_at(&self.reg_stamp, bi, 0);
            self.free_reg(bit);
            self.bind_reg(v, nb);
            slice_set(&mut self.reg_stamp, usize::from(nb), old_stamp);
            post.emit_reg_copy(old_preg, preg_from_bit(nb));
            return Ok(());
        }

        // Spill `v` and emit reload into `old_preg` after the current instruction.
        let (off, size) = self.ensure_spill_slot(v)?;
        self.mark_spill_read(v);
        self.free_reg(bit);
        post.emit_spill_load_safe(old_preg, off, size, self.phys_live)?;
        Ok(())
    }

    /// Evacuates every `VReg` occupying any bit in `mask`, forbidding moves into `forbid_dest`.
    fn evacuate_mask(
        &mut self,
        mask: u64,
        forbid_dest: u64,
        prefer_callee: bool,
        post: &mut Snippet<'_>,
    ) -> Result<(), MRaError> {
        let mut todo = self.occ_mask & mask;
        while todo != 0 {
            let bit = lowest_bit(todo);
            todo &= todo - 1;
            self.evacuate_reg(bit, forbid_dest | mask, prefer_callee, post)?;
        }
        Ok(())
    }

    /// Allocates a physical register for a `VReg` USE (reusing its active register if live and
    /// not in `forbid_self_mask`, checking `hint_bit` for O(1) copy coalescing, grabbing a free
    /// register in O(1), or evicting the Belady furthest-next-use occupant (`min reg_stamp`)
    /// outside `forbid_self_mask | pinned_mask`).
    fn alloc_use_reg(
        &mut self,
        v: u32,
        hint_bit: Option<u8>,
        forbid_self_mask: u64,
        pinned_mask: u64,
        evac_forbid_mask: u64,
        post: &mut Snippet<'_>,
    ) -> Result<u8, MRaError> {
        let vi = to_idx(v);
        let cur = slice_at(self.vreg_to_reg, vi, NO_REG);
        if cur != NO_REG {
            let cur_mask = 1u64 << cur;
            if (forbid_self_mask & cur_mask) == 0 {
                let t = self.next_tick();
                slice_set(&mut self.reg_stamp, usize::from(cur), t);
                return Ok(cur);
            }
            // Genuine early-clobber conflict: `cur` is written early by `I`, so move `v` out
            // cleanly without touching any register written by `I` or pinned by sibling uses.
            self.evacuate_reg(cur, forbid_self_mask | pinned_mask | evac_forbid_mask, false, post)?;
            let moved = slice_at(self.vreg_to_reg, vi, NO_REG);
            if moved != NO_REG && (forbid_self_mask & (1u64 << moved)) == 0 {
                let t = self.next_tick();
                slice_set(&mut self.reg_stamp, usize::from(moved), t);
                return Ok(moved);
            }
        }

        let blocked_mask = forbid_self_mask | pinned_mask;
        let cls = slice_at(self.vreg_class, vi, VRegClass::Gpr64);
        let is_fp = cls.is_fp_or_vec();
        let avail = self.free_mask & !(self.phys_live | blocked_mask);

        if let Some(hb) = hint_bit.filter(|&hb| {
            self.pools.is_allocatable_bit(is_fp, hb) && (avail & (1u64 << hb)) != 0
        }) {
            self.bind_reg(v, hb);
            return Ok(hb);
        }

        if let Some(bit) = self.pools.pick_free(is_fp, avail) {
            self.bind_reg(v, bit);
            return Ok(bit);
        }

        // No free register: Belady optimal eviction (smallest `reg_stamp` in backward walk =
        // furthest next forward use; tie-break preferring vregs that already own a spill slot).
        let candidates = self.pools.bank_all(is_fp) & self.occ_mask & !(self.phys_live | blocked_mask);
        let mut best_bit: u8 = NO_REG;
        let mut best_has_slot = false;
        let mut best_stamp = u32::MAX;
        let mut m = candidates;
        while m != 0 {
            let b = lowest_bit(m);
            m &= m - 1;
            let occ_v = slice_at(&self.reg_to_vreg, usize::from(b), NONE_U32);
            if occ_v == NONE_U32 {
                continue;
            }
            let has_slot = slice_at(self.vreg_spill_off, to_idx(occ_v), NONE_U32) != NONE_U32;
            let stamp = slice_at(&self.reg_stamp, usize::from(b), u32::MAX);
            if best_bit == NO_REG
                || (has_slot && !best_has_slot && stamp <= best_stamp.saturating_add(4))
                || (has_slot == best_has_slot && stamp < best_stamp)
                || (!has_slot && best_has_slot && stamp.saturating_add(4) < best_stamp)
            {
                best_bit = b;
                best_has_slot = has_slot;
                best_stamp = stamp;
            }
        }

        if best_bit == NO_REG {
            return Err(MRaError::SpillScratchExhausted { inst: post.inst });
        }

        let vic_v = slice_at(&self.reg_to_vreg, usize::from(best_bit), NONE_U32);
        let (off, size) = self.ensure_spill_slot(vic_v)?;
        self.mark_spill_read(vic_v);
        self.free_reg(best_bit);
        // Earlier backward evacuations may already read best_bit. Restore
        // this victim first, keeping a far reload's address sequence intact.
        let previous = post.insts.len();
        post.emit_spill_load_safe(preg_from_bit(best_bit), off, size, self.phys_live)?;
        if previous != 0 {
            post.insts.as_mut_slice().rotate_left(previous);
        }

        self.bind_reg(v, best_bit);
        Ok(best_bit)
    }

    /// Picks a scratch/free physical register for an unallocated pure DEF (either dead or
    /// spilled-only), preferring a free allocatable scratch reg and falling back to reserved
    /// `X16`/`X17` or `V30`/`V31` only when neither physically live nor occupied/blocked.
    #[inline]
    fn pick_def_temp(
        &self,
        is_fp: bool,
        blocked_mask: u64,
        second_slot: bool,
        inst: MInst,
    ) -> Result<PReg, MRaError> {
        let busy = self.phys_live | self.occ_mask | blocked_mask;
        let avail = self.free_mask & self.pools.bank_scratch(is_fp) & !busy;
        if let Some(bit) = self.pools.pick_free(is_fp, avail) {
            return Ok(preg_from_bit(bit));
        }
        let (first_bit, first_reg, second_bit, second_reg) = if is_fp {
            (62u8, PReg::V(30), 63u8, PReg::V(31))
        } else {
            (16u8, PReg::X16, 17u8, PReg::X17)
        };
        if !second_slot && (busy & (1u64 << first_bit)) == 0 {
            return Ok(first_reg);
        }
        if (busy & (1u64 << second_bit)) == 0 {
            return Ok(second_reg);
        }
        if second_slot && (busy & (1u64 << first_bit)) == 0 {
            return Ok(first_reg);
        }
        if is_fp && (busy & (1u64 << 61)) == 0 {
            return Ok(PReg::V(29));
        }
        Err(MRaError::SpillScratchExhausted { inst })
    }
}

/// Every virtual destination was marked by the definition pass. Temporarily
/// consume that bit to reject duplicates, then restore it for the next copy.
/// An error aborts allocation, so no failed check can leak scratch state.
fn check_parallel_copy(
    pairs: &[(MReg, MReg)],
    classes: &[VRegClass],
    flags: &mut [u8],
    inst: MInst,
) -> Result<(u64, u64), MRaError> {
    let mut phys = 0u64;
    let mut sources = 0u64;
    let mut seen_sp = false;
    let mut seen_xzr = false;
    for &(dst, src) in pairs {
        let Some(bank) = mreg_is_fp(dst, classes) else {
            return Err(MRaError::InvalidParallelCopy { inst });
        };
        if mreg_is_fp(src, classes) != Some(bank) {
            return Err(MRaError::InvalidParallelCopy { inst });
        }
        if let MReg::P(p) = src {
            sources |= preg_mask(p);
        }
        match dst {
            MReg::V(v) => {
                let f = flags.get_mut(to_idx(v.0)).ok_or(MRaError::InvalidParallelCopy { inst })?;
                if *f & VF_SEEN_DEF == 0 {
                    return Err(MRaError::InvalidParallelCopy { inst });
                }
                *f &= !VF_SEEN_DEF;
            }
            MReg::P(PReg::Sp) if !seen_sp => seen_sp = true,
            MReg::P(PReg::Xzr) if !seen_xzr => seen_xzr = true,
            MReg::P(p) => {
                let bit = preg_mask(p);
                if bit == 0 || phys & bit != 0 {
                    return Err(MRaError::InvalidParallelCopy { inst });
                }
                phys |= bit;
            }
        }
    }
    for &(dst, _) in pairs {
        if let MReg::V(v) = dst {
            flags[to_idx(v.0)] |= VF_SEEN_DEF;
        }
    }
    Ok((phys, sources))
}

/// Only live destinations have a writer. Emitting the writer clears its slot,
/// so successive copies never have to walk unrelated spill slots.
#[derive(Clone, Copy)]
struct CopySlot {
    writer: u32,
    readers: u32,
}

pub(super) struct CopyWorkspace<'a> {
    spill_base: u32,
    slots: Vec<CopySlot, Alloc<'a>>,
    ready: Vec<usize, Alloc<'a>>,
}

impl<'a> CopyWorkspace<'a> {
    pub(super) fn new(spill_base: u32, alloc: Alloc<'a>) -> Self {
        Self { spill_base, slots: Vec::new_in(alloc), ready: Vec::new_in(alloc) }
    }

    /// SpillSlots allocates all scalar homes in eight-byte units, including S32.
    /// A rematerialization is a source only, with no dependency on any destination.
    #[inline]
    fn index(&self, loc: CopyLoc) -> usize {
        match loc {
            CopyLoc::Reg(PReg::Gpr(r)) if r < 32 => usize::from(r),
            CopyLoc::Reg(PReg::V(r)) if r < 32 => 32 + usize::from(r),
            CopyLoc::Reg(PReg::Sp) => 64,
            CopyLoc::Reg(PReg::Xzr) => 65,
            CopyLoc::Reg(PReg::Nzcv) => 66,
            CopyLoc::Spill { off, .. } => 67 + to_idx((off - self.spill_base) / 8),
            CopyLoc::Reg(PReg::Gpr(_) | PReg::V(_)) | CopyLoc::Remat { .. } => usize::MAX,
        }
    }
}

#[inline]
const fn scratch_bit(loc: CopyLoc) -> u64 {
    match loc {
        CopyLoc::Reg(PReg::Gpr(16)) => 1u64 << 16,
        CopyLoc::Reg(PReg::Gpr(17)) => 1u64 << 17,
        CopyLoc::Reg(PReg::V(29)) => 1u64 << 61,
        CopyLoc::Reg(PReg::V(30)) => 1u64 << 62,
        CopyLoc::Reg(PReg::V(31)) => 1u64 << 63,
        CopyLoc::Reg(PReg::Gpr(_) | PReg::V(_) | PReg::Sp | PReg::Xzr | PReg::Nzcv)
        | CopyLoc::Spill { .. }
        | CopyLoc::Remat { .. } => 0,
    }
}

/// A cycle can only use scratch registers outside the source and protected masks.
#[inline]
fn pick_cycle_loc(inst: MInst, src: CopyLoc, live: u64) -> Result<CopyLoc, MRaError> {
    if src.is_fp_bank() {
        Ok(CopyLoc::Reg(super::copy_fp_scratch(inst, live)?))
    } else if live & preg_mask(PReg::X16) == 0 {
        Ok(CopyLoc::Reg(PReg::X16))
    } else if live & preg_mask(PReg::X17) == 0 {
        Ok(CopyLoc::Reg(PReg::X17))
    } else {
        Err(MRaError::SpillScratchExhausted { inst })
    }
}

/// Original source per completed destination in this bundle. Only GPR pairs
/// lower unconditionally to a full-width X-register Mov (see emit_reg_copy).
struct GprFanout([u8; 31]);

impl GprFanout {
    #[inline]
    fn write(&mut self, dst: CopyLoc, completed_src: Option<CopyLoc>) {
        if let CopyLoc::Reg(PReg::Gpr(d @ 0..=30)) = dst {
            // Replace the previous alias even on a scratch write or reload.
            // Other destinations still hold their original source values.
            let source = if let Some(CopyLoc::Reg(PReg::Gpr(s @ 0..=30))) = completed_src {
                s
            } else {
                NO_REG
            };
            self.0[usize::from(d)] = source;
        }
    }

    fn redirect_cycle(&self, pending: &mut [(CopyLoc, CopyLoc)]) -> bool {
        for (dst, src) in pending {
            let (CopyLoc::Reg(PReg::Gpr(0..=30)), CopyLoc::Reg(PReg::Gpr(s @ 0..=30))) =
                (*dst, *src)
            else {
                continue;
            };
            if let Some(d) = (0u8..31).find(|&d| self.0[usize::from(d)] == s) {
                // Completed destinations are unique and protected from scratch.
                // None can be a pending destination (including this move's).
                // Replacing the sole read of s thus makes its writer ready.
                *src = CopyLoc::Reg(PReg::Gpr(d));
                return true;
            }
        }
        false
    }
}

/// Validate destinations before dropping identity moves. Once no writer is
/// ready, every distinct destination has a reader. There are as many sources
/// as destinations, so each is read exactly once. Saving one source breaks a
/// cycle, and the live source mask protects *every* remaining destination.
pub(super) fn lower_parallel_copy_locs(
    inst: MInst,
    pending: &mut Vec<(CopyLoc, CopyLoc), Alloc<'_>>,
    work: &mut CopyWorkspace<'_>,
    mut protected: u64,
    mut emit: impl FnMut(CopyLoc, CopyLoc, u64) -> Result<(), MRaError>,
) -> Result<(), MRaError> {
    let keep = |dst, src| dst != src && dst != CopyLoc::Reg(PReg::Xzr);
    if pending.len() <= 1 {
        if let Some((dst, src)) = pending.pop().filter(|&(dst, src)| keep(dst, src)) {
            emit(dst, src, protected | scratch_bit(src))?;
        }
        return Ok(());
    }
    // A spill or rematerialization can read SP implicitly. Defer the SP write
    // until all frame accesses finish. Save its input only if it can change.
    let sp = CopyLoc::Reg(PReg::Sp);
    let mut deferred = None;
    let sp_write = pending.iter().position(|&(d, s)| d == sp && d != s);
    if let Some(i) = sp_write.filter(|_| {
        pending.iter().any(|&(d, s)| {
            d != sp && keep(d, s)
                && (!matches!(d, CopyLoc::Reg(_)) || !matches!(s, CopyLoc::Reg(_)))
        })
    }) {
        let src = pending[i].1;
        let mut occupied = protected;
        let mut overwritten = false;
        for (j, &(d, s)) in pending.iter().enumerate() {
            if j != i && d == sp {
                return Err(MRaError::InvalidParallelCopy { inst });
            }
            occupied |= scratch_bit(d) | scratch_bit(s);
            overwritten |= d == src && keep(d, s);
        }
        if overwritten {
            let tmp = pick_cycle_loc(inst, src, occupied)?;
            pending[i].0 = tmp;
            deferred = Some(tmp);
        } else {
            protected |= scratch_bit(src);
            swap_remove_fast(pending, i);
            deferred = Some(src);
        }
    }
    if pending.len() <= 16 {
        // Reuse the bounded destination scratch as the live source list.
        let mut locations = [sp; 16];
        for (i, &(dst, _)) in pending.iter().enumerate() {
            if locations[..i].contains(&dst) {
                return Err(MRaError::InvalidParallelCopy { inst });
            }
            locations[i] = dst;
        }
        for i in (0..pending.len()).rev() {
            let (dst, src) = pending[i];
            if !keep(dst, src) {
                protected |= scratch_bit(dst);
                swap_remove_fast(pending, i);
            }
        }
        let initial_len = pending.len();
        let mut fanout = GprFanout([NO_REG; 31]);
        while let Some(&(_, src)) = pending.first() {
            let mut live = protected;
            for (i, &(_, s)) in pending.iter().enumerate() {
                live |= scratch_bit(s);
                locations[i] = s;
            }
            let mut ready = None;
            for (i, &(dst, _)) in pending.iter().enumerate() {
                if !locations[..pending.len()].contains(&dst) {
                    ready = Some(i);
                    break;
                }
            }
            if let Some(i) = ready {
                let (dst, source) = pending[i];
                swap_remove_fast(pending, i);
                emit(dst, source, live)?;
                fanout.write(dst, Some(source));
                protected |= scratch_bit(dst);
            } else if pending.len() == initial_len || !fanout.redirect_cycle(pending) {
                let tmp = pick_cycle_loc(inst, src, live)?;
                emit(tmp, src, live)?;
                fanout.write(tmp, None);
                pending[0].1 = tmp;
            }
        }
        if let Some(src) = deferred {
            emit(sp, src, protected)?;
        }
        return Ok(());
    }

    // Direct addressing grows only to the largest destination in this function.
    // Each writer enters the ready stack exactly once, on reaching zero readers.
    // Keep slots for scratch registers even when they are only sources.
    let empty = CopySlot { writer: NONE_U32, readers: 0 };
    if work.slots.len() < 64 {
        work.slots.resize(64, empty);
    }
    for (i, &(dst, _)) in pending.iter().enumerate() {
        let d = work.index(dst);
        if d == usize::MAX {
            return Err(MRaError::InvalidParallelCopy { inst });
        }
        if d >= work.slots.len() {
            work.slots.resize(d + 1, empty);
        }
        let slot = &mut work.slots[d];
        if slot.writer != NONE_U32 {
            return Err(MRaError::InvalidParallelCopy { inst });
        }
        slot.writer = u32_of(i).ok_or(MRaError::FunctionTooLarge)?;
    }
    let mut scratch = 0u64;
    let mut remaining = pending.len();
    for &(dst, src) in pending.iter() {
        let s = work.index(src);
        if !keep(dst, src) {
            protected |= scratch_bit(dst);
            let d = work.index(dst);
            work.slots[d].writer = NONE_U32;
            remaining -= 1;
            continue;
        }
        if let Some(slot) = work.slots.get_mut(s) {
            slot.readers += 1;
            scratch |= scratch_bit(src);
        }
    }
    for (i, &(dst, src)) in pending.iter().enumerate() {
        if keep(dst, src) && work.slots[work.index(dst)].readers == 0 {
            work.ready.push(i);
        }
    }

    let mut scan = 0usize;
    while remaining != 0 {
        let live = scratch | protected;
        let consumed = if let Some(i) = work.ready.pop() {
            let (dst, src) = pending[i];
            emit(dst, src, live)?;
            protected |= scratch_bit(dst);
            let d = work.index(dst);
            work.slots[d].writer = NONE_U32;
            remaining -= 1;
            src
        } else {
            while work.slots[work.index(pending[scan].0)].writer == NONE_U32 {
                scan += 1;
            }
            let src = pending[scan].1;
            let tmp = pick_cycle_loc(inst, src, live)?;
            emit(tmp, src, live)?;
            pending[scan].1 = tmp;
            let t = work.index(tmp);
            work.slots[t].readers = 1;
            scratch |= scratch_bit(tmp);
            src
        };
        let s = work.index(consumed);
        if let Some(slot) = work.slots.get_mut(s) {
            slot.readers -= 1;
            if slot.readers == 0 {
                scratch &= !scratch_bit(consumed);
                if slot.writer != NONE_U32 {
                    work.ready.push(to_idx(slot.writer));
                }
            }
        }
    }
    pending.clear();
    if let Some(src) = deferred {
        emit(sp, src, protected)?;
    }
    Ok(())
}

/// Allocates physical AArch64 registers for an SSA [`MFunc`] in a single backwards linear-scan
/// pass (`regalloc2-fastalloc` style), setting `func.is_ssa = false`, lowering every [`VReg`] and
/// [`MOp::ParallelCopy`], and returning exact IPRA [`blaze_tier::CallClobbers`], callee-saved masks, spill
/// bytes, and `MRaStats` with `fast_ra_hits = 1`.
pub fn allocate_mfunc_fast<'a>(
    func: &mut MFunc<'a>,
    opts: MRaOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<MRaOut, MRaError> {
    allocate_mfunc_fast_with_traffic(func, opts, alloc).map(|(out, _)| out)
}

#[derive(Clone, Copy, Default, Debug)]
pub struct TpdeRaStats {
    pub spills: u32,
    pub reloads: u32,
    pub freed_on_last_use: u32,
    pub recycled_spill_slots: u32,
}

pub fn allocate_mfunc_fast_with_traffic<'a>(
    func: &mut MFunc<'a>,
    opts: MRaOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<(MRaOut, TpdeRaStats), MRaError> {
    allocate_fast(func, opts, None, alloc)
}

pub fn allocate_mfunc_tpde_forward<'a>(
    func: &mut MFunc<'a>,
    opts: MRaOpts<'_>,
    free_on_last_use: bool,
    alloc: Alloc<'a>,
) -> Result<(MRaOut, TpdeRaStats), MRaError> {
    allocate_fast(func, opts, Some(free_on_last_use), alloc)
}

fn allocate_fast<'a>(
    func: &mut MFunc<'a>,
    opts: MRaOpts<'_>,
    forward: Option<bool>,
    alloc: Alloc<'a>,
) -> Result<(MRaOut, TpdeRaStats), MRaError> {
    if !func.is_ssa {
        return Err(MRaError::NotInSsa);
    }
    if (opts.spill_base_off & 15) != 0
        || !matches!(opts.spill_base_reg, PReg::Sp | PReg::Gpr(0..=15 | 19..=29))
    {
        return Err(MRaError::InvalidSpillOffset { off: opts.spill_base_off });
    }
    if opts.verify_ir {
        mverify(func).map_err(MRaError::InputMalformed)?;
    }

    let n_blocks = func.block_insts.len();
    let n_vregs = func.vreg_class.len();

    let call_clobbers_bound = BoundCallClobbers::bind(func, opts.call_clobbers, alloc)?;

    if func.block_order.len() > 1
        && (func.block_succs_off.len() != n_blocks + 1 || func.block_preds_off.len() != n_blocks + 1)
    {
        func.rebuild_cfg(alloc);
    }

    // -------------------------------------------------------------------------
    // Pass 1 (Flat O(N) Pre-Scan): Global vs Local VReg Classification + Phys Masks
    // -------------------------------------------------------------------------
    let multi_block = func.block_order.len() > 1;
    let mut vreg_flags = Vec::new_in(alloc);
    let mut vreg_def_block = Vec::new_in(alloc);
    let mut vreg_ext_use_block = Vec::new_in(alloc);
    let mut vreg_spill_off = Vec::new_in(alloc);
    let mut vreg_to_reg = Vec::new_in(alloc);
    let mut remaining_uses: Vec<u32, Alloc<'a>> = Vec::new_in(alloc);
    vreg_flags.resize(n_vregs, 0u8);
    vreg_spill_off.resize(n_vregs, NONE_U32);
    vreg_to_reg.resize(n_vregs, NO_REG);
    if multi_block {
        vreg_def_block.resize(n_vregs, NONE_U32);
        vreg_ext_use_block.resize(n_vregs, NONE_U32);
    }
    if forward.is_some() {
        remaining_uses.resize(n_vregs, 0);
    }

    let mut has_calls = false;
    let mut explicit_phys = 0u64;
    let mut transitive_call_clobbers = RegSet::EMPTY;
    let mut written_phys: u64 = 0;

    // A declared GPR result can pass through from entry without a physical def.
    // Only call arguments and undeclared FP results depend on written_phys.
    let ret_gpr_live = u64::from(func.ret_live_gprs) & 0xff;
    let mut p_live_in = Vec::new_in(alloc);
    let mut p_live_out = Vec::new_in(alloc);
    let mut p_def = Vec::new_in(alloc);
    let mut block_flags = Vec::new_in(alloc);
    if multi_block {
        p_live_in.resize(n_blocks, 0u64);
        p_live_out.resize(n_blocks, 0u64);
        p_def.resize(n_blocks, 0u64);
        block_flags.resize(n_blocks, BlockRaFlags::NONE);
    }
    let mut upward_uses = Vec::new_in(alloc);
    let mut earlier_defs = Vec::new_in(alloc);
    let mut self_edge = false;
    let mut single_live_out = 0u64;
    let entry = func.block_order.first().copied();
    for &blk in func.block_order.iter() {
        let b = to_idx(blk.0);
        let mut exposed = 0u64;
        let mut implicit = 0u64;
        let mut defined = 0u64;
        let (orig_s, orig_e) = slice_at(&func.block_insts, b, (0, 0));
        for orig in to_idx(orig_s)..to_idx(orig_e) {
            let Some(op) = func.ops.get(orig) else {
                continue;
            };
            let fl = slice_at(&func.flags, orig, MInstFlags::NONE);
            if !multi_block && op.branch_target() == Some(blk) {
                self_edge = true;
            }
            // RawWord carries packed masks instead of register operands.
            let (mut op_pu, mut op_pd) = if matches!(*op, MOp::RawWord { .. }) {
                explicit_phys_masks(op, &func.copy_pairs)
            } else {
                (0, 0)
            };
            let mut undefined = None;
            visit_op_uses(op, &func.copy_pairs, |r| match r {
                MReg::P(p) => op_pu |= preg_mask(p),
                MReg::V(v) => {
                    let vi = to_idx(v.0);
                    // A back-edge cannot supply the first trip through entry.
                    if entry == Some(blk) && slice_at(&vreg_flags, vi, 0) & VF_SEEN_DEF == 0 {
                        undefined = Some(v);
                    }
                    if let Some(uses) = remaining_uses.get_mut(vi) {
                        // A pair slice may be referenced by many instructions.
                        // Saturate at the sentinel rejected before the forward scan.
                        *uses = uses.saturating_add(1);
                    }
                    if let Some(f) = vreg_flags.get_mut(vi) {
                        *f |= VF_SEEN_USE;
                        if !multi_block {
                            if *f & VF_SEEN_DEF == 0 {
                                *f |= VF_GLOBAL;
                            }
                        } else if slice_at(&vreg_def_block, vi, NONE_U32) != blk.0 {
                            *f |= VF_GLOBAL;
                            let prev_u = slice_at(&vreg_ext_use_block, vi, NONE_U32);
                            if prev_u != blk.0 {
                                upward_uses.push((v.0, blk.0));
                                slice_set(&mut vreg_ext_use_block, vi, blk.0);
                                if prev_u != NONE_U32 {
                                    *f |= VF_MULTI_EXT_USE;
                                }
                            }
                        }
                    }
                }
            });
            if let Some(vreg) = undefined {
                return Err(MRaError::UndefinedVReg { vreg });
            }
            visit_op_defs(op, &func.copy_pairs, |r| match r {
                MReg::P(p) => op_pd |= preg_mask(p),
                MReg::V(v) => {
                    let vi = to_idx(v.0);
                    if let Some(f) = vreg_flags.get_mut(vi) {
                        let prev_def = slice_at(&vreg_def_block, vi, NONE_U32);
                        let new_block = multi_block && prev_def != blk.0;
                        if *f & VF_SEEN_DEF != 0 && (forward.is_some() || new_block) {
                            *f |= VF_GLOBAL | VF_MULTI_DEF_BLK;
                        }
                        *f |= VF_SEEN_DEF;
                        if new_block {
                            // Track the latest defining block so subsequent uses in
                            // each arm of a multi-definition join are local to it.
                            if prev_def != NONE_U32 {
                                earlier_defs.push((v.0, prev_def));
                            }
                            slice_set(&mut vreg_def_block, vi, blk.0);
                        }
                    }
                }
            });
            explicit_phys |= op_pu | op_pd;
            written_phys |= op_pd;
            exposed |= op_pu & !defined;
            if is_call_op(op, fl) {
                has_calls = true;
                let orig_u32 = u32_of(orig).ok_or(MRaError::FunctionTooLarge)?;
                let clob = call_clobbers_bound.checked(orig_u32, blk)?;
                transitive_call_clobbers = transitive_call_clobbers.union(clob.clobbered);
                implicit |= ALL_CALL_ARG_PHYS_MASK & !defined;
                defined |= clob.clobbered.0 | (1u64 << 30);
            } else if matches!(*op, MOp::Ret) {
                exposed |= ret_gpr_live & !defined;
                implicit |= RET_FP_PHYS_MASK & !defined;
            }
            defined |= op_pd;
        }
        if multi_block {
            slice_set(&mut p_live_in, b, exposed);
            slice_set(&mut p_live_out, b, implicit);
            slice_set(&mut p_def, b, defined);
        } else if self_edge {
            // One block can still have a back-edge. Its own upward-exposed
            // uses are exactly the least live-out solution for that edge.
            single_live_out = exposed | (implicit & written_phys);
        }
    }

    let call_impl_phys_uses = written_phys & ALL_CALL_ARG_PHYS_MASK;
    let ret_impl_phys_uses = ret_gpr_live | (written_phys & RET_FP_PHYS_MASK);
    let has_external_use = !upward_uses.is_empty();
    if multi_block {
        for b in 0..n_blocks {
            p_live_in[b] |= p_live_out[b] & written_phys;
            p_live_out[b] = 0;
        }
        let mut worklist = Vec::new_in(alloc);
        super::propagate_phys(
            func,
            LivenessPhase::PhysLive,
            &mut p_live_in,
            &p_def,
            &mut p_live_out,
            &mut block_flags,
            &mut worklist,
        )?;
        if has_external_use {
            let root = entry.ok_or(MRaError::FunctionTooLarge)?;
            let (use_off, uses) = super::build_u32_csr(n_vregs, &upward_uses, alloc)?;
            let extra_defs = if earlier_defs.is_empty() {
                None
            } else {
                Some(super::build_u32_csr(n_vregs, &earlier_defs, alloc)?)
            };
            let mut def_epoch = Vec::new_in(alloc);
            let mut live_in_epoch = Vec::new_in(alloc);
            def_epoch.resize(n_blocks, 0u32);
            live_in_epoch.resize(n_blocks, 0u32);
            worklist.reserve(n_blocks);
            for vi in 0..n_vregs {
                let roots = subslice(&uses, to_idx(use_off[vi]), to_idx(use_off[vi + 1]));
                if roots.is_empty() {
                    continue;
                }
                let epoch = u32_of(vi + 1).ok_or(MRaError::FunctionTooLarge)?;
                let last_def = vreg_def_block[vi];
                if last_def != NONE_U32 {
                    slice_set(&mut def_epoch, to_idx(last_def), epoch);
                }
                if let Some((off, defs)) = &extra_defs {
                    for &b in subslice(defs, to_idx(off[vi]), to_idx(off[vi + 1])) {
                        slice_set(&mut def_epoch, to_idx(b), epoch);
                    }
                }
                // A definition later in a use block cannot satisfy its own
                // upward use. Seed even those blocks before walking predecessors.
                for &b in roots {
                    slice_set(&mut live_in_epoch, to_idx(b), epoch);
                    worklist.push(MBlock(b));
                }
                super::validate_live_ins(
                    func, root, VReg(epoch - 1), epoch, &def_epoch, &mut live_in_epoch,
                    &mut worklist, |b| block_flags[b].has(BlockRaFlags::IN_ORDER),
                )?;
            }
        }
    }
    drop(upward_uses);
    drop(earlier_defs);

    // 3-color single-predecessor handoff graph in O(B) so edge-local globals (defined in `D` and
    // used only in `S` where `preds(S) == &[D]`) pool spill slots instead of growing O(B) stack!
    let mut sole_pred: Vec<u32, Alloc<'a>> = Vec::new_in(alloc);
    let mut blk_color: Vec<u8, Alloc<'a>> = Vec::new_in(alloc);
    let mut blk_edge_cnt_8: Vec<u32, Alloc<'a>> = Vec::new_in(alloc);
    let mut blk_edge_cnt_16: Vec<u32, Alloc<'a>> = Vec::new_in(alloc);
    let mut bank_slots_8: [Vec<u32, Alloc<'a>>; 3] = [Vec::new_in(alloc), Vec::new_in(alloc), Vec::new_in(alloc)];
    let mut bank_slots_16: [Vec<u32, Alloc<'a>>; 3] = [Vec::new_in(alloc), Vec::new_in(alloc), Vec::new_in(alloc)];
    if has_external_use {
        let entry_blk = func.block_order.first().map_or(NONE_U32, |b| b.0);
        sole_pred.reserve(n_blocks);
        blk_color.reserve(n_blocks);
        blk_edge_cnt_8.reserve(n_blocks);
        blk_edge_cnt_16.reserve(n_blocks);
        for b in 0..n_blocks {
            let b_u32 = u32_of(b).unwrap_or(NONE_U32);
            let in_order = |i| slice_at(&block_flags, i, BlockRaFlags::NONE).has(BlockRaFlags::IN_ORDER);
            let sp = if b_u32 != entry_blk && in_order(b) {
                let preds = func.block_preds(MBlock(b_u32));
                if preds.len() == 1 && preds[0].0 != b_u32 && in_order(to_idx(preds[0].0)) {
                    preds[0].0
                } else {
                    NONE_U32
                }
            } else {
                NONE_U32
            };
            sole_pred.push(sp);
            blk_color.push(u8::MAX);
            blk_edge_cnt_8.push(0);
            blk_edge_cnt_16.push(0);
        }
        // The 8-byte slot counters are unused until coloring finishes. Thread
        // the current path through them, restoring zero as each node unwinds.
        const VISITING: u8 = u8::MAX - 1;
        for start in 0..n_blocks {
            if blk_color[start] != u8::MAX {
                continue;
            }
            let mut cur = u32_of(start).ok_or(MRaError::FunctionTooLarge)?;
            let mut tail = NONE_U32;
            while cur != NONE_U32 && blk_color[to_idx(cur)] == u8::MAX {
                let b = to_idx(cur);
                blk_color[b] = VISITING;
                blk_edge_cnt_8[b] = tail;
                tail = cur;
                cur = sole_pred[b];
            }
            // A repeated node on this path closes a cycle. Alternate 0/1
            // from its entry and use 2 on the closing node of an odd cycle.
            if cur != NONE_U32 && blk_color[to_idx(cur)] == VISITING {
                let mut node = cur;
                let mut color = 0u8;
                loop {
                    let b = to_idx(node);
                    node = sole_pred[b];
                    if node == cur {
                        blk_color[b] = if color == 0 { 2 } else { 1 };
                        break;
                    }
                    blk_color[b] = color;
                    color ^= 1;
                }
            }
            while tail != NONE_U32 {
                let b = to_idx(tail);
                if blk_color[b] == VISITING {
                    let parent = sole_pred[b];
                    blk_color[b] = if parent != NONE_U32 && blk_color[to_idx(parent)] == 0 { 1 } else { 0 };
                }
                tail = blk_edge_cnt_8[b];
                blk_edge_cnt_8[b] = 0;
            }
        }
    }

    // Validate VRegs and pre-allocate canonical home spill slots for cross-block/multi-def globals
    // (pooling single-predecessor edge-local globals across 3-colored disjoint banks!).
    let mut spills = SpillSlots::new(opts.spill_base_off);
    for vi in 0..n_vregs {
        let f = slice_at(&vreg_flags, vi, 0);
        if remaining_uses.get(vi) == Some(&u32::MAX) {
            return Err(MRaError::FunctionTooLarge);
        }
        if (f & VF_SEEN_USE) != 0 && (f & VF_SEEN_DEF) == 0 {
            return Err(MRaError::UndefinedVReg { vreg: VReg(u32_of(vi).unwrap_or(0)) });
        }
        if (f & (VF_SEEN_DEF | VF_SEEN_USE)) == 0 {
            continue;
        }
        let cls = slice_at(&func.vreg_class, vi, VRegClass::Gpr64);
        if cls.is_flags() {
            return Err(MRaError::UnsupportedVRegClass {
                vreg: VReg(u32_of(vi).unwrap_or(0)),
                class: cls,
            });
        }
        if (f & VF_GLOBAL) != 0 {
            let sz = class_spill_size(cls);
            let def_b = slice_at(&vreg_def_block, vi, NONE_U32);
            let ext_u = slice_at(&vreg_ext_use_block, vi, NONE_U32);
            let is_edge_local = multi_block
                && (f & (VF_MULTI_DEF_BLK | VF_MULTI_EXT_USE)) == 0
                && def_b != NONE_U32
                && ext_u != NONE_U32
                && def_b != ext_u
                && slice_at(&sole_pred, to_idx(ext_u), NONE_U32) == def_b;

            let off = if is_edge_local {
                let db = to_idx(def_b);
                let col = usize::from(blk_color[db]);
                let (count, bank) = if matches!(sz, MemSize::Q128) {
                    (&mut blk_edge_cnt_16[db], &mut bank_slots_16[col])
                } else {
                    (&mut blk_edge_cnt_8[db], &mut bank_slots_8[col])
                };
                let slot_idx = to_idx(*count);
                *count = count.checked_add(1).ok_or(MRaError::FunctionTooLarge)?;
                if let Some(&reused) = bank.get(slot_idx) {
                    reused
                } else {
                    let fresh = spills.alloc_slot(sz)?;
                    bank.push(fresh);
                    fresh
                }
            } else {
                spills.alloc_slot(sz)?
            };
            slice_set(&mut vreg_spill_off, vi, off);
        }
    }

    // -------------------------------------------------------------------------
    // Pass 2 (Single-Pass Backwards SSA Linear Scan + Rewriting per Block)
    // -------------------------------------------------------------------------
    let explicitly_uses_fp = explicit_phys & (1u64 << 29) != 0;
    let explicitly_uses_lr = explicit_phys & (1u64 << 30) != 0;
    let pools = RegPools::new(opts, has_calls, explicitly_uses_fp, explicitly_uses_lr);
    let fast_pools = FastPoolMasks::from_pools(&pools, opts.scratch_gpr_order.is_some());

    let est_out = func.ops.len().saturating_add(to_idx(spills.count).saturating_mul(2));
    let mut out_ops: Vec<MOp, Alloc<'a>> = Vec::with_capacity_in(est_out, alloc);
    let mut out_flags: Vec<MInstFlags, Alloc<'a>> = Vec::with_capacity_in(est_out, alloc);
    let mut out_vflag_def: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(est_out, alloc);
    let mut out_vflag_use: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(est_out, alloc);
    let mut out_note_idx: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(est_out, alloc);
    let mut new_block_insts: Vec<(u32, u32), Alloc<'a>> = Vec::with_capacity_in(n_blocks, alloc);
    for _ in 0..n_blocks {
        new_block_insts.push((0, 0));
    }

    let mut rev_block: Vec<RevInst, Alloc<'a>> = Vec::with_capacity_in(func.ops.len().min(64), alloc);
    let mut copy_workspace = CopyWorkspace::new(opts.spill_base_off, alloc);
    let reserved = u64::from(opts.reserved_gprs);
    let mut post_evict = Snippet::new(opts, alloc);
    let mut post_stores = Snippet::new(opts, alloc);
    let mut body_snip = Snippet::new(opts, alloc);
    let mut pc_pending: Vec<(CopyLoc, CopyLoc), Alloc<'a>> = Vec::new_in(alloc);
    let mut pc_dst_locs: Vec<Option<CopyLoc>, Alloc<'a>> = Vec::new_in(alloc);
    let mut phys_after = Vec::new_in(alloc);
    let mut free_slots = [Vec::new_in(alloc), Vec::new_in(alloc)];
    let mut tpde_stats = TpdeRaStats::default();

    let mut stats = MRaStats { fast_ra_hits: 1, ..MRaStats::default() };
    let mut writes = RegWrites::default();

    let mut st = FastBlockState::new(
        fast_pools,
        &func.vreg_class,
        &mut vreg_flags,
        &mut vreg_spill_off,
        &mut vreg_to_reg,
        &mut spills,
    );

    for &blk in func.block_order.iter() {
        let b = to_idx(blk.0);
        let (orig_s, orig_e) = slice_at(&func.block_insts, b, (0, 0));
        rev_block.clear();

        let block_po = if multi_block { slice_at(&p_live_out, b, 0) } else { single_live_out };
        st.reset_for_block(block_po);

        if let Some(free_on_last_use) = forward {
            let start = to_idx(orig_s);
            let end = to_idx(orig_e);
            phys_after.clear();
            phys_after.resize(end - start, 0);
            let mut live = block_po;
            for orig in (start..end).rev() {
                slice_set(&mut phys_after, orig - start, live);
                let op = &func.ops[orig];
                let (mut uses, mut defs) = explicit_phys_masks(op, &func.copy_pairs);
                if is_call_op(op, func.flags[orig]) {
                    uses |= call_impl_phys_uses;
                    defs |= call_clobbers_bound.of(u32_of(orig).ok_or(MRaError::FunctionTooLarge)?).clobbered.0
                        | (1u64 << 30);
                } else if matches!(op, MOp::Ret) {
                    uses |= ret_impl_phys_uses;
                }
                live = (live & !defs) | uses;
            }
            let mut state = ForwardBlock {
                regs: &mut st,
                remaining: &mut remaining_uses,
                free_slots: &mut free_slots,
                free_on_last_use,
                stats: &mut tpde_stats,
            };
            for orig in start..end {
                let inst = MInst(u32_of(orig).ok_or(MRaError::FunctionTooLarge)?);
                let op = func.ops[orig];
                let flags = func.flags[orig];
                let call = is_call_op(&op, flags);
                let clobber = if call {
                    call_clobbers_bound.of(inst.0).clobbered.0 | (1u64 << 30)
                } else {
                    0
                };
                let implicit_uses = if call {
                    call_impl_phys_uses
                } else if matches!(op, MOp::Ret) {
                    ret_impl_phys_uses
                } else {
                    0
                };
                post_stores.begin(inst);
                body_snip.begin(inst);
                let (uses, defs) = explicit_phys_masks(&op, &func.copy_pairs);
                let live_after = phys_after[orig - start];
                state.regs.phys_live = (live_after & !(defs | clobber)) | uses | implicit_uses;
                state.allocate_inst(
                    RevInst { op, flags, vdef: func.vflag_def[orig], vuse: func.vflag_use[orig], note: func.note_idx[orig] },
                    inst,
                    defs,
                    clobber,
                    live_after,
                    &func.copy_pairs,
                    &mut pc_pending,
                    &mut copy_workspace,
                    &mut body_snip,
                    &mut post_stores,
                    &mut stats,
                )?;
                rev_block.extend_from_slice(&body_snip.insts);
                rev_block.extend_from_slice(&post_stores.insts);
            }
        }
        let mut orig = if forward.is_none() { to_idx(orig_e) } else { to_idx(orig_s) };
        while orig > to_idx(orig_s) {
            orig -= 1;
            let Some(&op) = func.ops.get(orig) else {
                continue;
            };
            let fl = slice_at(&func.flags, orig, MInstFlags::NONE);
            let vdef = slice_at(&func.vflag_def, orig, NO_VFLAG);
            let vuse = slice_at(&func.vflag_use, orig, NO_VFLAG);
            let note = slice_at(&func.note_idx, orig, NO_NOTE);
            let inst = MInst(u32_of(orig).unwrap_or(NONE_U32));

            let live_after = st.phys_live;
            post_evict.begin(inst);
            post_evict.protected = reserved | live_after;
            post_stores.begin(inst);
            body_snip.begin(inst);

            // -----------------------------------------------------------------
            // Case A: `ParallelCopy`
            // -----------------------------------------------------------------
            if let MOp::ParallelCopy { start, len } = op {
                let pairs = super::parallel_copy_pairs(&func.copy_pairs, start, len, inst)?;

                let (pc_phys_dst_mask, sources) =
                    check_parallel_copy(pairs, st.vreg_class, st.vreg_flags, inst)?;

                // A destination evacuation must not land in a physical source:
                // evacuating it again would read the first move's input too early.
                st.evacuate_mask(pc_phys_dst_mask, sources, false, &mut post_evict)?;

                // Resolve all destinations & free virtual destination registers.
                pc_dst_locs.clear();
                let mut pc_all_dst_mask = pc_phys_dst_mask;
                let mut pc_phys_src_mask = 0u64;
                pc_dst_locs.reserve(pairs.len());
                for &(dst, src) in pairs {
                    let loc = match dst {
                        MReg::P(pd) => Some(CopyLoc::Reg(pd)),
                        MReg::V(vd) => {
                            let vi = to_idx(vd.0);
                            let cur = slice_at(st.vreg_to_reg, vi, NO_REG);
                            let sp_off = slice_at(st.vreg_spill_off, vi, NONE_U32);
                            let cls = slice_at(st.vreg_class, vi, VRegClass::Gpr64);
                            let sp_sz = class_spill_size(cls);
                            if cur != NO_REG {
                                let preg = preg_from_bit(cur);
                                pc_all_dst_mask |= 1u64 << cur;
                                if sp_off != NONE_U32 {
                                    st.mark_spill_written(vd.0);
                                    post_stores.emit_spill_store_safe(
                                        preg,
                                        sp_off,
                                        sp_sz,
                                        st.phys_live,
                                        0,
                                    )?;
                                }
                                st.free_reg(cur);
                                Some(CopyLoc::Reg(preg))
                            } else if sp_off != NONE_U32 {
                                st.mark_spill_written(vd.0);
                                Some(CopyLoc::Spill { off: sp_off, size: sp_sz })
                            } else {
                                // Dead virtual destination.
                                None
                            }
                        }
                    };
                    if let (Some(_), MReg::P(p)) = (loc, src) {
                        pc_phys_src_mask |= preg_mask(p);
                    }
                    pc_dst_locs.push(loc);
                }

                // Bound virtual sources are already excluded by free_mask. An
                // evacuation can only free an explicit source, itself forbidden.
                st.evacuate_mask(pc_phys_src_mask, pc_all_dst_mask, false, &mut post_evict)?;
                st.phys_live = (st.phys_live & !pc_phys_dst_mask) | pc_phys_src_mask;

                // Prefer each destination as a coalescing hint for its source.
                pc_pending.clear();
                for (&(_, src), &dst_opt) in pairs.iter().zip(pc_dst_locs.iter()) {
                    let Some(dst_loc) = dst_opt else {
                        continue;
                    };
                    let src_loc = match src {
                        MReg::P(ps_reg) => CopyLoc::Reg(ps_reg),
                        MReg::V(vs) => {
                            let vi = to_idx(vs.0);
                            let cur = slice_at(st.vreg_to_reg, vi, NO_REG);
                            if cur != NO_REG {
                                let t = st.next_tick();
                                slice_set(&mut st.reg_stamp, usize::from(cur), t);
                                CopyLoc::Reg(preg_from_bit(cur))
                            } else {
                                let cls = slice_at(st.vreg_class, vi, VRegClass::Gpr64);
                                let is_fp = cls.is_fp_or_vec();
                                let avail = st.free_mask & !st.phys_live;
                                let hint = match dst_loc {
                                    CopyLoc::Reg(p) => preg_bit(p),
                                    CopyLoc::Spill { .. } | CopyLoc::Remat { .. } => None,
                                };
                                let chosen = hint.filter(|&hb| {
                                    st.pools.is_allocatable_bit(is_fp, hb) && (avail & (1u64 << hb)) != 0
                                }).or_else(|| st.pools.pick_free(is_fp, avail));
                                if let Some(bit) = chosen {
                                    st.bind_reg(vs.0, bit);
                                    CopyLoc::Reg(preg_from_bit(bit))
                                } else {
                                    // All registers busy: pass spill slot directly to `lower_parallel_copy`!
                                    let (off, size) = st.ensure_spill_slot(vs.0)?;
                                    st.mark_spill_read(vs.0);
                                    CopyLoc::Spill { off, size }
                                }
                            }
                        }
                    };

                    if dst_loc == src_loc {
                        stats.vregs_coalesced = stats.vregs_coalesced.saturating_add(1);
                        continue;
                    }
                    pc_pending.push((dst_loc, src_loc));
                }

                let protected = st.phys_live | reserved;
                lower_parallel_copy_locs(inst, &mut pc_pending, &mut copy_workspace, protected, |d, s, live| {
                    body_snip.emit_copy_loc(d, s, live)
                })?;
                stats.parallel_copies_lowered = stats.parallel_copies_lowered.saturating_add(1);

                // Forward order: `[body_snip, post_stores, post_evict]` -> push reversed!
                post_evict.flush_reversed_into(&mut rev_block);
                post_stores.flush_reversed_into(&mut rev_block);
                body_snip.flush_reversed_into(&mut rev_block);
                continue;
            }

            // -----------------------------------------------------------------
            // Case B: Call Instructions (`Bl`, `BExt`, `Blr`, or `MInstFlags::CALL`)
            // -----------------------------------------------------------------
            if is_call_op(&op, fl) {
                let orig_u32 = u32_of(orig).ok_or(MRaError::FunctionTooLarge)?;
                let clob = call_clobbers_bound.of(orig_u32).clobbered.0 | (1u64 << 30);
                // Any `Vec128` live across a call also cannot stay in `V8..=V15` (AAPCS64 only
                // preserves the low 64 bits `D8..=D15`).
                let mut vec128_evict = 0u64;
                let mut fp_cs = st.occ_mask & VEC128_CALL_FORBID_MASK;
                while fp_cs != 0 {
                    let b = lowest_bit(fp_cs);
                    fp_cs &= fp_cs - 1;
                    let occ_v = slice_at(&st.reg_to_vreg, usize::from(b), NONE_U32);
                    if occ_v != NONE_U32
                        && slice_at(st.vreg_class, to_idx(occ_v), VRegClass::Gpr64) == VRegClass::Vec128
                    {
                        vec128_evict |= 1u64 << b;
                    }
                }
                // A call-marked RawWord can have operands outside the ABI masks.
                let (uses, defs) = explicit_phys_masks(&op, &[]);
                let evac_mask = clob | call_impl_phys_uses | vec128_evict | uses | defs;
                st.evacuate_mask(evac_mask, evac_mask, true, &mut post_evict)?;
                st.phys_live = (st.phys_live & !(clob | defs)) | call_impl_phys_uses | uses;

                let rewritten = if let MOp::Blr { target: MReg::V(v_fn) }
                    | MOp::Br { target: MReg::V(v_fn) } = op
                {
                    let bit = st.alloc_use_reg(v_fn.0, None, 0, 0, evac_mask, &mut post_evict)?;
                    let target = MReg::P(preg_from_bit(bit));
                    if matches!(op, MOp::Br { .. }) {
                        MOp::Br { target }
                    } else {
                        MOp::Blr { target }
                    }
                } else {
                    op
                };

                post_evict.flush_reversed_into(&mut rev_block);
                rev_block.push(RevInst { op: rewritten, flags: fl, vdef, vuse, note });
                continue;
            }

            // -----------------------------------------------------------------
            // Case C: `Ret` & `RawWord`
            // -----------------------------------------------------------------
            if matches!(op, MOp::Ret) {
                st.evacuate_mask(ret_impl_phys_uses, ret_impl_phys_uses, false, &mut post_evict)?;
                st.phys_live |= ret_impl_phys_uses;
                post_evict.flush_reversed_into(&mut rev_block);
                rev_block.push(RevInst { op, flags: fl, vdef, vuse, note });
                continue;
            }
            if let MOp::RawWord { defs_gpr, uses_gpr, defs_fp, uses_fp, .. } = op {
                let op_pd = u64::from(defs_gpr) | (u64::from(defs_fp) << 32);
                let op_pu = u64::from(uses_gpr) | (u64::from(uses_fp) << 32);
                st.evacuate_mask(op_pd | op_pu, op_pd | op_pu, false, &mut post_evict)?;
                st.phys_live = (st.phys_live & !op_pd) | op_pu;
                post_evict.flush_reversed_into(&mut rev_block);
                rev_block.push(RevInst { op, flags: fl, vdef, vuse, note });
                continue;
            }

            // -----------------------------------------------------------------
            // Case D: Normal Machine Instruction (Single-Pass Backward Defs -> Uses)
            // -----------------------------------------------------------------
            let (op_pu, op_pd) = explicit_phys_masks(&op, &[]);

            // 1. Evacuate any `VReg` sitting in an explicit physical DEF, and clear `op_pd` from `phys_live`.
            if op_pd != 0 {
                st.evacuate_mask(op_pd, op_pu, false, &mut post_evict)?;
                st.phys_live &= !op_pd;
            }

            // Detect architectural early-clobber / no-alias constraints checked by `mverify`.
            let early_clobber_dst = matches!(op, MOp::Stxr { .. })
                || matches!(
                    op,
                    MOp::Ldr { addr: AddrMode::PostIdx { .. } | AddrMode::PreIdx { .. }, size, .. }
                        | MOp::Ldp { size, .. } if !size.is_fp_or_vec()
                );

            // 2. Collect pure virtual defs & RMW virtual operands via `remap_op_regs` probe.
            let mut pure_defs = [NONE_U32; 2];
            let mut pure_def_len = 0usize;
            let mut rmw_vreg = NONE_U32;
            let _: MOp = remap_op_regs(
                op,
                |r| r,
                |r, is_rmw| {
                    if let MReg::V(v) = r {
                        if is_rmw {
                            rmw_vreg = v.0;
                        } else if pure_def_len < 2 {
                            slice_set(&mut pure_defs, pure_def_len, v.0);
                            pure_def_len += 1;
                        }
                    }
                    r
                },
            );

            // Resolve pure virtual DEFs (freeing their registers so non-early-clobber uses may reuse!).
            let mut pure_def_regs = [PReg::X16; 2];
            let mut def_post_stores: [(PReg, u32, MemSize); 3] = [(PReg::X16, 0, MemSize::X64); 3];
            let mut def_post_store_len = 0usize;
            let mut def_masks = InstDefMasks::from_fixed(op_pd, early_clobber_dst);
            let mut copy_hint_bit: Option<u8> = None;

            // Check if this is a simple `Mov` whose physical destination can serve as a coalescing hint.
            if let MOp::Mov { dst: MReg::P(p), src: MReg::V(_), .. }
            | MOp::FpAlu { op: FpAluOp::Mov, dst: MReg::P(p), rn: MReg::V(_), .. }
            | MOp::VecAlu { op: VecAluOp::Mov, dst: MReg::P(p), rn: MReg::V(_), .. } = op
            {
                copy_hint_bit = preg_bit(p);
            }

            // Reserve already-in-register RMW `v` (if any) so a pure def temp on `Ldr`/`Ldp` Pre/PostIdx
            // cannot collide with it.
            let mut rmw_existing_mask = 0u64;
            if rmw_vreg != NONE_U32 {
                let cur = slice_at(st.vreg_to_reg, to_idx(rmw_vreg), NO_REG);
                if cur != NO_REG {
                    rmw_existing_mask = 1u64 << cur;
                }
            }

            for idx_d in 0..pure_def_len {
                let vd = slice_at(&pure_defs, idx_d, NONE_U32);
                let vi = to_idx(vd);
                let cls = slice_at(st.vreg_class, vi, VRegClass::Gpr64);
                let is_fp = cls.is_fp_or_vec();
                let sp_off = slice_at(st.vreg_spill_off, vi, NONE_U32);
                let sp_sz = class_spill_size(cls);
                let cur = slice_at(st.vreg_to_reg, vi, NO_REG);

                let dst_preg = if cur != NO_REG {
                    let cur_mask = 1u64 << cur;
                    if early_clobber_dst && ((op_pu | def_masks.def_used) & cur_mask) != 0 {
                        // Rare: pure def sat in a physical register also read as an early-clobber
                        // input (e.g. `Stxr { status: V(v), src: P(x0) }` with `v` in `x0`).
                        let tmp_p = st.pick_def_temp(
                            is_fp,
                            reserved | op_pu | def_masks.def_used | rmw_existing_mask | def_masks.early_clobber,
                            idx_d > 0,
                            inst,
                        )?;
                        post_evict.emit_reg_copy(preg_from_bit(cur), tmp_p);
                        post_evict.protected |= preg_mask(tmp_p);
                        if sp_off != NONE_U32 {
                            st.mark_spill_written(vd);
                            slice_set(&mut def_post_stores, def_post_store_len, (tmp_p, sp_off, sp_sz));
                            def_post_store_len += 1;
                        }
                        st.free_reg(cur);
                        tmp_p
                    } else {
                        let p = preg_from_bit(cur);
                        if sp_off != NONE_U32 {
                            st.mark_spill_written(vd);
                            slice_set(&mut def_post_stores, def_post_store_len, (p, sp_off, sp_sz));
                            def_post_store_len += 1;
                        }
                        st.free_reg(cur);
                        p
                    }
                } else {
                    // Not live in a register after `I` (either global/spilled-only or dead def).
                    let avoid = def_masks.def_used
                        | rmw_existing_mask
                        | def_masks.early_clobber
                        | if early_clobber_dst { op_pu } else { 0 };
                    let p = st.pick_def_temp(is_fp, avoid | reserved, idx_d > 0, inst)?;
                    if sp_off != NONE_U32 {
                        st.mark_spill_written(vd);
                        slice_set(&mut def_post_stores, def_post_store_len, (p, sp_off, sp_sz));
                        def_post_store_len += 1;
                    }
                    p
                };

                slice_set(&mut pure_def_regs, idx_d, dst_preg);
                if let Some(b) = preg_bit(dst_preg) {
                    def_masks.record_def(b, early_clobber_dst);
                    if idx_d == 0
                        && matches!(
                            op,
                            MOp::Mov { src: MReg::V(_), .. }
                                | MOp::FpAlu { op: FpAluOp::Mov, rn: MReg::V(_), .. }
                                | MOp::VecAlu { op: VecAluOp::Mov, rn: MReg::V(_), .. }
                        )
                    {
                        copy_hint_bit = Some(b);
                    }
                }
            }

            // 3. Evacuate any live-through `VReg` sitting in an explicit physical USE `op_pu`
            //    (forbidding `def_masks.def_used`, which includes `op_pd`, so live-through values
            //    never move into a reg written by `I`), then mark `op_pu` live!
            let mut use_pinned = op_pu | def_masks.early_clobber;
            if op_pu != 0 {
                st.evacuate_mask(
                    op_pu,
                    op_pu | def_masks.def_used | def_masks.early_clobber,
                    false,
                    &mut post_evict,
                )?;
                st.phys_live |= op_pu;
            }

            // 4. Resolve RMW virtual operand (keep it live in its register above `I`, store after `I` if spilled!).
            let mut rmw_preg = PReg::X16;
            if rmw_vreg != NONE_U32 {
                let vi = to_idx(rmw_vreg);
                let sp_off = slice_at(st.vreg_spill_off, vi, NONE_U32);
                let sp_sz = class_spill_size(slice_at(st.vreg_class, vi, VRegClass::Gpr64));
                let bit = st.alloc_use_reg(
                    rmw_vreg,
                    None,
                    def_masks.early_clobber,
                    use_pinned,
                    def_masks.def_used,
                    &mut post_evict,
                )?;
                rmw_preg = preg_from_bit(bit);
                use_pinned |= 1u64 << bit;
                if sp_off != NONE_U32 {
                    st.mark_spill_written(rmw_vreg);
                    if def_post_store_len < 3 {
                        slice_set(&mut def_post_stores, def_post_store_len, (rmw_preg, sp_off, sp_sz));
                        def_post_store_len += 1;
                    }
                }
            }

            // 5. Pin all ALREADY-allocated virtual uses of `I` BEFORE allocating new virtual uses
            //    so allocating one operand can never evict another operand of the same instruction!
            let mut use_vregs = [NONE_U32; 4];
            let mut use_vreg_len = 0usize;
            visit_op_uses(&op, &[], |r| {
                let MReg::V(v) = r else { return };
                if v.0 != rmw_vreg {
                    let mut dup = false;
                    for &prev in subslice(&use_vregs, 0, use_vreg_len) {
                        if prev == v.0 {
                            dup = true;
                            break;
                        }
                    }
                    if !dup && use_vreg_len < 4 {
                        slice_set(&mut use_vregs, use_vreg_len, v.0);
                        use_vreg_len += 1;
                        let cur = slice_at(st.vreg_to_reg, to_idx(v.0), NO_REG);
                        if cur != NO_REG && (def_masks.early_clobber & (1u64 << cur)) == 0 {
                            use_pinned |= 1u64 << cur;
                        }
                    }
                }
            });

            // Allocate every unique virtual use of `I`.
            let mut use_regs = [PReg::X16; 4];
            for idx_u in 0..use_vreg_len {
                let vu = slice_at(&use_vregs, idx_u, NONE_U32);
                let hint = if idx_u == 0 { copy_hint_bit } else { None };
                let bit = st.alloc_use_reg(
                    vu,
                    hint,
                    def_masks.early_clobber,
                    use_pinned,
                    def_masks.def_used,
                    &mut post_evict,
                )?;
                use_pinned |= 1u64 << bit;
                slice_set(&mut use_regs, idx_u, preg_from_bit(bit));
            }

            // 6. Emit post-instruction spill stores (GPR stores first, preserving both `X16` and `X17`
            //    if an `Ldp`/writeback instruction spilled two GPR defs simultaneously!).
            emit_def_post_stores(
                subslice(&def_post_stores, 0, def_post_store_len),
                post_evict.protected,
                &mut post_stores,
            )?;

            // 7. Rewrite `op` operands to physical registers.
            let mut def_cursor = 0usize;
            let rewritten = remap_op_regs(
                op,
                |r| match r {
                    MReg::P(_) => r,
                    MReg::V(v) => {
                        if v.0 == rmw_vreg {
                            return MReg::P(rmw_preg);
                        }
                        for idx_u in 0..use_vreg_len {
                            if slice_at(&use_vregs, idx_u, NONE_U32) == v.0 {
                                return MReg::P(slice_at(&use_regs, idx_u, PReg::X16));
                            }
                        }
                        MReg::P(PReg::X16)
                    }
                },
                |r, is_rmw| match r {
                    MReg::P(_) => r,
                    MReg::V(_) => {
                        if is_rmw {
                            MReg::P(rmw_preg)
                        } else {
                            let p = slice_at(&pure_def_regs, def_cursor, PReg::X16);
                            def_cursor += 1;
                            MReg::P(p)
                        }
                    }
                },
            );

            // Elide redundant full-width self-moves (`mov xD, xD`, `mov vD.16b, vD.16b`)
            // when unpinned & noteless; never elide narrow 32-bit `mov` or scalar `fmov`.
            let is_self_move = note == NO_NOTE
                && !fl.contains(MInstFlags::PINNED)
                && is_redundant_self_move(rewritten);
            if is_self_move {
                stats.vregs_coalesced = stats.vregs_coalesced.saturating_add(1);
            } else {
                body_snip.push(rewritten, fl, vdef, vuse, note);
            }

            // Forward order: `[body_snip, post_stores, post_evict]` -> push reversed!
            post_evict.flush_reversed_into(&mut rev_block);
            post_stores.flush_reversed_into(&mut rev_block);
            body_snip.flush_reversed_into(&mut rev_block);
        }

        // Top of block: every `VReg` still live in a register is upward-exposed (global) and
        // reloads once from its canonical home spill slot!
        if forward.is_none() && st.occ_mask != 0 {
            body_snip.begin(MInst(orig_s));
            let mut m = st.occ_mask;
            while m != 0 {
                let bit = lowest_bit(m);
                m &= m - 1;
                let v = slice_at(&st.reg_to_vreg, usize::from(bit), NONE_U32);
                if v == NONE_U32 {
                    continue;
                }
                let (off, size) = st.ensure_spill_slot(v)?;
                st.mark_spill_read(v);
                body_snip.emit_spill_load_safe(preg_from_bit(bit), off, size, st.phys_live)?;
            }
            body_snip.flush_reversed_into(&mut rev_block);
        }

        // Flush `rev_block` in reverse into final forward `out_*` SoA columns and accumulate
        // physical writes in the same loop.
        let new_s = u32_of(out_ops.len()).ok_or(MRaError::FunctionTooLarge)?;
        let len = rev_block.len();
        for i in 0..len {
            let ri = rev_block[if forward.is_some() { i } else { len - i - 1 }];
            writes.record(&ri.op);
            out_ops.push(ri.op);
            out_flags.push(ri.flags);
            out_vflag_def.push(ri.vdef);
            out_vflag_use.push(ri.vuse);
            out_note_idx.push(ri.note);
        }
        let new_e = u32_of(out_ops.len()).ok_or(MRaError::FunctionTooLarge)?;
        slice_set(&mut new_block_insts, b, (new_s, new_e));
    }
    drop(st);

    // Soundness invariant (Rule 53): every spill slot loaded anywhere MUST have been stored.
    for vi in 0..n_vregs {
        let f = slice_at(&vreg_flags, vi, 0);
        if (f & VF_ALLOCATED) != 0 {
            stats.vregs_allocated = stats.vregs_allocated.saturating_add(1);
        }
        if (f & VF_SPILL_READ) != 0 && (f & VF_SPILL_WRITTEN) == 0 {
            let off = slice_at(&vreg_spill_off, vi, opts.spill_base_off);
            return Err(MRaError::UninitializedSpillSlot { off });
        }
    }
    stats.spill_slots_used = spills.count;

    writes.check_sp_base(func, opts, &spills, alloc)?;
    func.ops = out_ops;
    func.flags = out_flags;
    func.vflag_def = out_vflag_def;
    func.vflag_use = out_vflag_use;
    func.note_idx = out_note_idx;
    func.block_insts = new_block_insts;
    func.copy_pairs.clear();
    func.is_ssa = false;

    let out = writes.finish(func, opts, has_calls, transitive_call_clobbers, &spills, stats)?;

    for snippet in [&body_snip, &post_evict, &post_stores] {
        tpde_stats.spills = tpde_stats.spills.saturating_add(snippet.spills);
        tpde_stats.reloads = tpde_stats.reloads.saturating_add(snippet.reloads);
    }

    Ok((out, tpde_stats))
}

/// One forward walk owns all cache bindings. Only local homes enter the free lists.
struct ForwardBlock<'s, 'r, 'a> {
    regs: &'s mut FastBlockState<'r>,
    remaining: &'s mut [u32],
    free_slots: &'s mut [Vec<u32, Alloc<'a>>; 2],
    free_on_last_use: bool,
    stats: &'s mut TpdeRaStats,
}

impl ForwardBlock<'_, '_, '_> {
    #[inline]
    fn is_global(&self, v: u32) -> bool {
        (self.regs.vreg_flags[to_idx(v)] & VF_GLOBAL) != 0
    }

    #[inline]
    fn size(&self, v: u32) -> MemSize {
        class_spill_size(self.regs.vreg_class[to_idx(v)])
    }

    fn home(&mut self, v: u32) -> Result<(u32, MemSize), MRaError> {
        let vi = to_idx(v);
        let size = self.size(v);
        let mut off = self.regs.vreg_spill_off[vi];
        if off == NONE_U32 {
            let bank = usize::from(matches!(size, MemSize::Q128));
            off = match self.free_slots[bank].pop() {
                Some(recycled) => recycled,
                None => self.regs.spills.alloc_slot(size)?,
            };
            slice_set(self.regs.vreg_spill_off, vi, off);
        }
        Ok((off, size))
    }

    fn retire(&mut self, v: u32, on_use: bool) -> Option<u8> {
        let vi = to_idx(v);
        if self.remaining[vi] != 0 || self.is_global(v) || (on_use && !self.free_on_last_use) {
            return None;
        }
        let off = self.regs.vreg_spill_off[vi];
        if off != NONE_U32 {
            let bank = usize::from(matches!(self.size(v), MemSize::Q128));
            self.free_slots[bank].push(off);
            slice_set(self.regs.vreg_spill_off, vi, NONE_U32);
            self.stats.recycled_spill_slots = self.stats.recycled_spill_slots.saturating_add(1);
        }
        let bit = self.regs.vreg_to_reg[vi];
        if bit == NO_REG {
            return None;
        }
        self.regs.free_reg(bit);
        if on_use {
            self.stats.freed_on_last_use = self.stats.freed_on_last_use.saturating_add(1);
        }
        Some(bit)
    }

    fn read(&mut self, v: u32) -> bool {
        let uses = &mut self.remaining[to_idx(v)];
        *uses -= 1;
        *uses == 0
    }

    fn evict(&mut self, bit: u8, scratch_live: u64, out: &mut Snippet<'_>) -> Result<(), MRaError> {
        let v = self.regs.reg_to_vreg[usize::from(bit)];
        if self.regs.vreg_spill_off[to_idx(v)] == NONE_U32 {
            let (off, size) = self.home(v)?;
            out.emit_spill_store_safe(preg_from_bit(bit), off, size, scratch_live, 0)?;
            self.regs.mark_spill_written(v);
        }
        self.regs.free_reg(bit);
        Ok(())
    }

    fn pick(
        &mut self,
        v: u32,
        avoid: u64,
        hint: Option<u8>,
        inst: MInst,
        out: &mut Snippet<'_>,
    ) -> Result<u8, MRaError> {
        let is_fp = self.regs.vreg_class[to_idx(v)].is_fp_or_vec();
        let bank = self.regs.pools.bank_all(is_fp);
        let available = bank & !avoid;
        let free = self.regs.free_mask & available;
        let bit = if let Some(bit) = hint.filter(|&bit| (free & (1u64 << bit)) != 0) {
            bit
        } else if let Some(bit) = self.regs.pools.pick_free(is_fp, free) {
            bit
        } else {
            let mut candidates = self.regs.occ_mask & available;
            let mut best = None;
            while candidates != 0 {
                let bit = lowest_bit(candidates);
                candidates &= candidates - 1;
                let vi = to_idx(self.regs.reg_to_vreg[usize::from(bit)]);
                let key = (self.regs.vreg_spill_off[vi] != NONE_U32, self.remaining[vi]);
                if best.is_none_or(|(best_key, _)| key > best_key) {
                    best = Some((key, bit));
                }
            }
            let (_, bit) = best.ok_or(MRaError::SpillScratchExhausted { inst })?;
            self.evict(bit, self.regs.phys_live, out)?;
            bit
        };
        self.regs.bind_reg(v, bit);
        Ok(bit)
    }

    fn location(&mut self, r: MReg) -> Result<CopyLoc, MRaError> {
        match r {
            MReg::P(p) => Ok(CopyLoc::Reg(p)),
            MReg::V(v) => {
                let bit = self.regs.vreg_to_reg[to_idx(v.0)];
                if bit != NO_REG {
                    return Ok(CopyLoc::Reg(preg_from_bit(bit)));
                }
                let off = self.regs.vreg_spill_off[to_idx(v.0)];
                if off == NONE_U32 {
                    return Err(MRaError::UndefinedVReg { vreg: v });
                }
                self.regs.mark_spill_read(v.0);
                Ok(CopyLoc::Spill { off, size: self.size(v.0) })
            }
        }
    }

    fn allocate_inst(
        &mut self,
        mut row: RevInst,
        inst: MInst,
        phys_defs: u64,
        call_clobber: u64,
        live_after: u64,
        copy_pairs: &[(MReg, MReg)],
        pending: &mut Vec<(CopyLoc, CopyLoc), Alloc<'_>>,
        copy_workspace: &mut CopyWorkspace<'_>,
        out: &mut Snippet<'_>,
        stores: &mut Snippet<'_>,
        stats: &mut MRaStats,
    ) -> Result<(), MRaError> {
        let live_before = self.regs.phys_live;
        let mut conflicts = self.regs.occ_mask & (live_before | phys_defs | call_clobber);
        if call_clobber != 0 {
            let mut cached = self.regs.occ_mask & !conflicts;
            while cached != 0 {
                let bit = lowest_bit(cached);
                cached &= cached - 1;
                let v = self.regs.reg_to_vreg[usize::from(bit)];
                if self.is_global(v)
                    || ((1u64 << bit) & VEC128_CALL_FORBID_MASK != 0
                        && self.regs.vreg_class[to_idx(v)] == VRegClass::Vec128)
                {
                    conflicts |= 1u64 << bit;
                }
            }
        }
        while conflicts != 0 {
            let bit = lowest_bit(conflicts);
            conflicts &= conflicts - 1;
            self.evict(bit, live_before, out)?;
        }

        if let MOp::ParallelCopy { start, len } = row.op {
            let pairs = super::parallel_copy_pairs(copy_pairs, start, len, inst)?;
            pending.clear();
            check_parallel_copy(pairs, self.regs.vreg_class, self.regs.vreg_flags, inst)?;
            // A redefined global's old value participates in the copy through
            // its canonical home. Drop its cache before choosing destinations.
            for &(dst, _) in pairs {
                let MReg::V(v) = dst else { continue };
                if self.is_global(v.0) {
                    let bit = self.regs.vreg_to_reg[to_idx(v.0)];
                    if bit != NO_REG {
                        self.regs.free_reg(bit);
                    }
                }
            }
            for &(dst, src) in pairs {
                let dst_fp = mreg_is_fp(dst, self.regs.vreg_class);
                let source = self.location(src)?;
                let destination = match dst {
                    MReg::P(p) => CopyLoc::Reg(p),
                    MReg::V(v) => {
                        if self.is_global(v.0) {
                            let (off, size) = self.home(v.0)?;
                            self.regs.mark_spill_written(v.0);
                            CopyLoc::Spill { off, size }
                        } else if self.remaining[to_idx(v.0)] == 0 {
                            continue;
                        } else if let Some(bit) = self.regs.pools.pick_free(
                            dst_fp == Some(true),
                            self.regs.free_mask & !(live_before | live_after | phys_defs),
                        ) {
                            self.regs.bind_reg(v.0, bit);
                            CopyLoc::Reg(preg_from_bit(bit))
                        } else {
                            let (off, size) = self.home(v.0)?;
                            self.regs.mark_spill_written(v.0);
                            CopyLoc::Spill { off, size }
                        }
                    }
                };
                if destination == source {
                    stats.vregs_coalesced = stats.vregs_coalesced.saturating_add(1);
                    continue;
                }
                pending.push((destination, source));
            }
            let protected = live_before | live_after | out.protected;
            lower_parallel_copy_locs(inst, pending, copy_workspace, protected, |d, s, live| {
                out.emit_copy_loc(d, s, live)
            })?;
            for &(_, src) in pairs {
                let MReg::V(v) = src else { continue };
                if self.read(v.0) {
                    self.retire(v.0, true);
                }
            }
            stats.parallel_copies_lowered = stats.parallel_copies_lowered.saturating_add(1);
            return Ok(());
        }

        // The machine operands are bounded by the register-richest instruction.
        // Keep the original read occurrences so e.g. ADD x, x consumes two uses.
        let mut reads = [NONE_U32; 4];
        let mut read_count = 0;
        visit_op_uses(&row.op, &[], |r| {
            if let MReg::V(v) = r {
                reads[read_count] = v.0;
                read_count += 1;
            }
        });
        let reads = &reads[..read_count];
        let mut pinned = live_before | phys_defs;
        for &v in reads {
            let bit = self.regs.vreg_to_reg[to_idx(v)];
            if bit != NO_REG {
                pinned |= 1u64 << bit;
            }
        }
        let mut read_regs = [NO_REG; 4];
        for (index, &v) in reads.iter().enumerate() {
            let mut bit = self.regs.vreg_to_reg[to_idx(v)];
            if bit == NO_REG {
                let off = self.regs.vreg_spill_off[to_idx(v)];
                if off == NONE_U32 {
                    return Err(MRaError::UndefinedVReg { vreg: VReg(v) });
                }
                bit = self.pick(v, pinned, None, inst, out)?;
                out.emit_spill_load_safe(preg_from_bit(bit), off, self.size(v), live_before)?;
                self.regs.mark_spill_read(v);
            }
            pinned |= 1u64 << bit;
            read_regs[index] = bit;
        }

        let mut defs = [(NONE_U32, false, NO_REG); 3];
        let mut n_defs = 0;
        remap_op_regs(row.op, |r| r, |r, tied| {
            if let MReg::V(v) = r {
                defs[n_defs] = (v.0, tied, NO_REG);
                n_defs += 1;
            }
            r
        });
        let defs = &mut defs[..n_defs];
        let may_overlap = !matches!(
            row.op,
            MOp::Stxr { .. }
                | MOp::Ldr { addr: AddrMode::PostIdx { .. } | AddrMode::PreIdx { .. }, .. }
                | MOp::Ldp { .. }
        );
        let mut dying = 0u64;
        for &v in reads {
            if self.read(v) && may_overlap && !defs.iter().any(|&(d, _, _)| d == v) {
                if let Some(bit) = self.retire(v, true) {
                    dying |= 1u64 << bit;
                }
            }
        }

        let mut blocked = (pinned & !dying) | live_after | call_clobber;
        let mut stores_to_emit = [(PReg::X16, 0, MemSize::X64); 3];
        let mut n_stores = 0;
        for (v, tied, assigned) in defs.iter_mut() {
            let v = *v;
            let old = self.regs.vreg_to_reg[to_idx(v)];
            let bit = if *tied {
                old
            } else {
                if old != NO_REG {
                    self.regs.free_reg(old);
                }
                let class = self.regs.vreg_class[to_idx(v)];
                let hint = reads.iter().zip(read_regs).find_map(|(&read, bit)| {
                    ((dying & !blocked & (1u64 << bit)) != 0
                        && self.regs.vreg_class[to_idx(read)] == class).then_some(bit)
                });
                self.pick(v, blocked, hint, inst, out)?
            };
            *assigned = bit;
            blocked |= 1u64 << bit;
            if self.is_global(v) {
                let (off, size) = self.home(v)?;
                stores_to_emit[n_stores] = (preg_from_bit(bit), off, size);
                n_stores += 1;
                self.regs.mark_spill_written(v);
            }
        }

        let mut next_def = defs.iter();
        row.op = remap_op_regs(row.op, |r| match r {
            MReg::P(_) => r,
            MReg::V(v) => {
                let i = reads.iter().position(|&read| read == v.0).expect("exact machine use visitor");
                MReg::P(preg_from_bit(read_regs[i]))
            }
        }, |r, _| match r {
            MReg::P(_) => r,
            MReg::V(_) => {
                let &(_, _, bit) = next_def.next().expect("exact machine def visitor");
                MReg::P(preg_from_bit(bit))
            }
        });
        if row.note == NO_NOTE
            && !row.flags.contains(MInstFlags::PINNED)
            && is_redundant_self_move(row.op)
        {
            stats.vregs_coalesced = stats.vregs_coalesced.saturating_add(1);
        } else {
            out.push(row.op, row.flags, row.vdef, row.vuse, row.note);
        }
        emit_def_post_stores(&stores_to_emit[..n_stores], live_after, stores)?;
        if !may_overlap {
            for &v in reads {
                self.retire(v, true);
            }
        }
        for &(v, _, _) in defs.iter() {
            self.retire(v, false);
        }

        // A reloaded indirect target is read before the call writes its clobbers.
        let mut clobbered = self.regs.occ_mask & call_clobber;
        while clobbered != 0 {
            let bit = lowest_bit(clobbered);
            clobbered &= clobbered - 1;
            self.regs.free_reg(bit);
        }
        Ok(())
    }
}

#[inline]
fn mreg_is_fp(reg: MReg, vreg_class: &[VRegClass]) -> Option<bool> {
    match reg {
        MReg::P(p) if !p.is_arch_valid() => None,
        MReg::P(PReg::V(_)) => Some(true),
        MReg::P(PReg::Gpr(_) | PReg::Sp | PReg::Xzr) => Some(false),
        MReg::P(PReg::Nzcv) => None,
        MReg::V(v) => vreg_class.get(to_idx(v.0)).map(|&c| c.is_fp_or_vec()),
    }
}

/// Emits up to 3 post-instruction spill stores safely (handles simultaneous `X16`+`X17` GPR defs
/// with far spill offsets > 32 KiB without clobbering either live scratch).
fn emit_def_post_stores(
    stores: &[(PReg, u32, MemSize)],
    phys_live: u64,
    out: &mut Snippet<'_>,
) -> Result<(), MRaError> {
    if stores.is_empty() {
        return Ok(());
    }
    let mut gpr_stores = [(PReg::X16, 0u32, MemSize::X64); 3];
    let mut gpr_len = 0usize;
    let mut fp_stores = [(PReg::V(30), 0u32, MemSize::D64); 3];
    let mut fp_len = 0usize;
    let mut live_fp_sc = 0u64;

    for &(src, off, size) in stores {
        if size.is_fp_or_vec() {
            if fp_len < 3 {
                slice_set(&mut fp_stores, fp_len, (src, off, size));
                fp_len += 1;
                live_fp_sc |= scratch_bit(CopyLoc::Reg(src));
            }
        } else if gpr_len < 3 {
            slice_set(&mut gpr_stores, gpr_len, (src, off, size));
            gpr_len += 1;
        }
    }

    for i in 0..gpr_len {
        let (src, off, size) = slice_at(&gpr_stores, i, (PReg::X16, 0, MemSize::X64));
        let mut live_other = live_fp_sc;
        for &(other, _, _) in subslice(&gpr_stores, i + 1, gpr_len) {
            if other == PReg::X16 {
                live_other |= 1u64 << 16;
            } else if other == PReg::X17 {
                live_other |= 1u64 << 17;
            }
        }
        out.emit_spill_store_safe(src, off, size, phys_live, live_other)?;
    }

    for &(src, off, size) in subslice(&fp_stores, 0, fp_len) {
        out.emit_spill_store_safe(src, off, size, phys_live, live_fp_sc)?;
    }
    Ok(())
}

// -----------------------------------------------------------------------------
// Rule 23 Causal Proof, Native ARM64 Execution, & Compile-Time Benchmark Tests
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_lir::{
        Flags, Op, Ty,
        builder::{Builder, Full, Param, Variadic},
        func::{BlockKind, Conv},
    };
    use blaze_own::{Alloc, Vec};
    use blaze_tier::{Arch, CallClobbers, Machine, Named, Names, Os, Outside, RoutinePlaces};

    struct LocalNoNames;
    impl Names for LocalNoNames {
        fn name(&self, _of: Outside) -> Option<Named<'_>> {
            None
        }
        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    use super::{
        CopyLoc, CopyWorkspace, GprFanout, NO_REG, allocate_mfunc_fast,
        allocate_mfunc_tpde_forward, lower_parallel_copy_locs,
    };
    use super::super::{MRaOpts, allocate_mfunc};
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    use super::super::MRaOut;
    use crate::opt::mfunc::{
        DEFAULT_RET_LIVE_GPRS, FpAluOp, MCond, MFunc, MFuncOpts, MInst, MInstFlags, MOp, MReg,
        MemSize, NO_VFLAG, PReg, VReg, VRegClass, VecAluOp, mverify,
    };
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    use crate::opt::mfunc::{AddrMode, mencode};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn completed_gpr_fanouts_break_independent_cycles_without_scratch() {
        let alloc = test_alloc();
        let mut work = CopyWorkspace::new(0, alloc);
        let reg = |r| CopyLoc::Reg(PReg::Gpr(r));
        // (destination, source), including a fanout from a non-first reader.
        let swap = [(1, 0), (0, 1), (2, 0)];
        let triple = [(4, 3), (5, 4), (3, 5), (6, 3)];
        let both = [(1, 0), (0, 1), (4, 3), (5, 4), (3, 5), (2, 1), (6, 3)];
        for moves in [swap.as_slice(), triple.as_slice(), both.as_slice()] {
            let mut pending = Vec::new_in(alloc);
            let mut state: [usize; 7] = core::array::from_fn(|i| i);
            let mut expected = state;
            for &(d, s) in moves {
                pending.push((reg(d), reg(s)));
                expected[usize::from(d)] = usize::from(s);
            }
            let mut count = 0;
            lower_parallel_copy_locs(MInst(0), &mut pending, &mut work, u64::MAX, |d, s, _| {
                let (CopyLoc::Reg(PReg::Gpr(dst)), CopyLoc::Reg(PReg::Gpr(src))) = (d, s) else {
                    panic!("unexpected non-GPR move {d:?} <- {s:?}");
                };
                state[usize::from(dst)] = state[usize::from(src)];
                count += 1;
                Ok(())
            }).unwrap();
            assert_eq!(count, moves.len());
            assert_eq!(state, expected);
        }
    }

    #[test]
    fn fanout_overwrites_invalidate_only_the_written_destination() {
        let a = CopyLoc::Reg(PReg::X0);
        let b = CopyLoc::Reg(PReg::X1);
        let c = CopyLoc::Reg(PReg::X2);
        let mut fanout = GprFanout([NO_REG; 31]);
        let mut cycle = [(b, a), (a, b)];
        // Duplicate destinations are rejected before scheduling. Exercise
        // invalidation directly for a second write, reload and scratch save.
        for replacement in [
            Some(CopyLoc::Reg(PReg::X3)),
            Some(CopyLoc::Spill { off: 8, size: MemSize::W32 }),
            None,
        ] {
            fanout.write(c, Some(a));
            fanout.write(c, replacement);
            assert!(!fanout.redirect_cycle(&mut cycle));
        }
        fanout.write(c, Some(a));
        fanout.write(a, Some(CopyLoc::Reg(PReg::X3)));
        assert!(fanout.redirect_cycle(&mut cycle));
        assert_eq!(cycle, [(b, c), (a, b)]);
    }

    #[test]
    fn excluded_fanouts_leave_cycles_to_scratch() {
        let alloc = test_alloc();
        let mut work = CopyWorkspace::new(0, alloc);
        let a = CopyLoc::Reg(PReg::X0);
        let b = CopyLoc::Reg(PReg::X1);
        let c = CopyLoc::Reg(PReg::X2);
        let v = |r| CopyLoc::Reg(PReg::V(r));
        for (x, y, dst, src) in [
            (a, b, CopyLoc::Reg(PReg::Sp), a),
            (a, b, CopyLoc::Reg(PReg::Xzr), a),
            (a, b, CopyLoc::Spill { off: 0, size: MemSize::W32 }, a),
            (a, b, c, CopyLoc::Remat { def_inst: 0, is_fp: false }),
            (a, b, c, CopyLoc::Reg(PReg::Xzr)),
            (a, b, c, CopyLoc::Reg(PReg::Sp)),
            (a, b, v(2), v(0)),
            (v(0), v(1), v(2), v(0)),
        ] {
            let mut pending = Vec::new_in(alloc);
            pending.push((x, y));
            pending.push((y, x));
            pending.push((dst, src));
            let mut saves = 0;
            lower_parallel_copy_locs(MInst(0), &mut pending, &mut work, 0, |d, _, _| {
                if super::scratch_bit(d) != 0 {
                    saves += 1;
                }
                Ok(())
            }).unwrap();
            assert_eq!(saves, 1, "{dst:?} <- {src:?}");
        }
    }

    fn new_ssa(os: Os) -> MFunc<'static> {
        MFunc::new(MFuncOpts {
            os,
            is_ssa: true,
            ret_live_gprs: (DEFAULT_RET_LIVE_GPRS & !0xff) | 1,
            alloc: test_alloc(),
        })
    }

    #[test]
    fn fast_and_tpde_preserve_incoming_return_gpr() {
        let alloc = test_alloc();
        super::super::tests::check_return_passthrough(|f, opts| {
            allocate_mfunc_fast(f, opts, alloc).unwrap()
        });
        for free_on_last_use in [false, true] {
            super::super::tests::check_return_passthrough(|f, opts| {
                allocate_mfunc_tpde_forward(f, opts, free_on_last_use, alloc).unwrap().0
            });
        }
    }

    #[test]
    fn fast_and_full_agree_on_empty_and_return_only_functions() {
        use super::super::MRaError;
        use crate::opt::mfunc::MVerifyError;

        let alloc = test_alloc();
        for fast_mode in [false, true] {
            let opts = MRaOpts { fast_mode, verify_ir: true, ..MRaOpts::default() };
            let mut f = new_ssa(Os::MacOs);
            f.ret_live_gprs &= !0xff;
            assert_eq!(
                allocate_mfunc(&mut f, opts, alloc).unwrap_err(),
                MRaError::InputMalformed(MVerifyError::EmptyFunction),
            );
            assert!(f.is_ssa);
            let block = f.new_block(false);
            f.begin_block(block);
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(block);
            let out = allocate_mfunc(&mut f, opts, alloc).unwrap();
            assert!(!f.is_ssa);
            assert!(matches!(f.ops.as_slice(), [MOp::Ret]));
            assert_eq!(out.stats.fast_ra_hits, u32::from(fast_mode));
            assert_eq!(out.stats.spill_slots_used, 0);
            assert_eq!(out.spill_bytes, 0);
            assert_eq!(out.used_callee_saved_gprs | out.used_callee_saved_fps, 0);
        }
    }

    #[test]
    fn self_loop_preserves_scratch_read_on_the_next_iteration() {
        let alloc = test_alloc();
        for forward in [false, true] {
            let mut f = new_ssa(Os::MacOs);
            f.ret_live_gprs &= !0xff;
            let block = f.new_block(false);
            f.begin_block(block);
            f.push_inst(
                MOp::Mov { dst: MReg::gpr(2), src: MReg::gpr(16), wide: true },
                MInstFlags::NONE,
            );
            f.push_parallel_copy(
                &[(MReg::gpr(0), MReg::gpr(1)), (MReg::gpr(1), MReg::gpr(0))],
                MInstFlags::NONE,
            );
            f.push_inst(MOp::B { target: block }, MInstFlags::TERMINATOR);
            f.end_block(block);
            let opts = MRaOpts { verify_ir: true, ..MRaOpts::default() };
            let out = if forward {
                allocate_mfunc_tpde_forward(&mut f, opts, true, alloc).unwrap().0
            } else {
                allocate_mfunc_fast(&mut f, opts, alloc).unwrap()
            };
            assert_eq!(out.clobbers.clobbered.0, (1u64 << 17) | 0b111);
            assert_eq!(out.stats.parallel_copies_lowered, 1);
        }
    }

    /// Deep-clones an SSA `MFunc` so identical inputs can be fed to both `allocate_mfunc_fast`
    /// and full coalescing `allocate_mfunc` for bit-identical execution & compile-time comparison.
    fn clone_mfunc(src: &MFunc<'static>, alloc: Alloc<'static>) -> MFunc<'static> {
        let mut dst = MFunc::new(MFuncOpts {
            os: src.os,
            is_ssa: src.is_ssa,
            ret_live_gprs: src.ret_live_gprs,
            alloc,
        });
        for &cls in src.vreg_class.iter() {
            dst.alloc_vreg(cls);
        }
        for &align in src.block_align16.iter() {
            dst.new_block(align);
        }
        for &blk in src.block_order.iter() {
            dst.begin_block(blk);
            for i in src.block_inst_range(blk) {
                let op = src.ops[i];
                let fl = src.flags[i];
                let inst = if let MOp::ParallelCopy { start, len } = op {
                    let s = usize::try_from(start).unwrap_or(0);
                    let e = s + usize::from(len);
                    dst.push_parallel_copy(&src.copy_pairs[s..e], fl)
                } else {
                    dst.push_inst(op, fl)
                };
                if src.vflag_def[i] != NO_VFLAG {
                    dst.set_vflag_def(inst, src.vflag_def[i]);
                }
                if src.vflag_use[i] != NO_VFLAG {
                    dst.set_vflag_use(inst, src.vflag_use[i]);
                }
            }
            dst.end_block(blk);
        }
        dst.rebuild_cfg(alloc);
        dst
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn compile_framed_exec(
        func: &MFunc<'static>,
        out: &MRaOut,
        save_lr: bool,
        alloc: Alloc<'static>,
    ) -> blaze_launch_rt::exec::Executable {
        let gpr_mask = out.used_callee_saved_gprs | if save_lr { 1u32 << 30 } else { 0 };
        let mut save_gprs: Vec<u8, Alloc<'static>> = Vec::new_in(alloc);
        for r in 19u8..=30u8 {
            if (gpr_mask & (1u32 << u32::from(r))) != 0 {
                save_gprs.push(r);
            }
        }
        let mut save_fps: Vec<u8, Alloc<'static>> = Vec::new_in(alloc);
        for v in 8u8..=15u8 {
            if (out.used_callee_saved_fps & (1u32 << u32::from(v))) != 0 {
                save_fps.push(v);
            }
        }
        let saved_bytes = u32::try_from(save_gprs.len() + save_fps.len())
            .expect("saved regs fit u32")
            .saturating_mul(8);
        let frame_bytes = out.spill_bytes.saturating_add(saved_bytes).saturating_add(15) & !15u32;

        let mut wrapped = MFunc::new(MFuncOpts {
            os: func.os,
            is_ssa: false,
            ret_live_gprs: func.ret_live_gprs,
            alloc,
        });
        for &align in func.block_align16.iter() {
            wrapped.new_block(align);
        }
        for (ord_pos, &blk) in func.block_order.iter().enumerate() {
            wrapped.begin_block(blk);
            if ord_pos == 0 && frame_bytes > 0 {
                let (ops, len) = super::super::super::frame_off_ops(
                    MReg::SP,
                    MReg::SP,
                    frame_bytes,
                    MReg::p(PReg::X16),
                    true,
                );
                for &op in ops.iter().take(len) {
                    wrapped.push_inst(op, MInstFlags::NONE);
                }
                let mut cur_off = i32::try_from(out.spill_bytes).expect("spill_bytes fits i32");
                for &r in save_gprs.iter() {
                    wrapped.push_inst(
                        MOp::Str {
                            src: MReg::gpr(r),
                            addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                            size: MemSize::X64,
                        },
                        MInstFlags::MEM_WRITE,
                    );
                    cur_off += 8;
                }
                for &v in save_fps.iter() {
                    wrapped.push_inst(
                        MOp::Str {
                            src: MReg::vec(v),
                            addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                            size: MemSize::D64,
                        },
                        MInstFlags::MEM_WRITE,
                    );
                    cur_off += 8;
                }
            }
            for i in func.block_inst_range(blk) {
                if matches!(func.ops[i], MOp::Ret) && frame_bytes > 0 {
                    let mut cur_off = i32::try_from(out.spill_bytes).expect("spill_bytes fits i32");
                    for &r in save_gprs.iter() {
                        wrapped.push_inst(
                            MOp::Ldr {
                                dst: MReg::gpr(r),
                                addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                                size: MemSize::X64,
                                signed: false,
                            },
                            MInstFlags::MEM_READ,
                        );
                        cur_off += 8;
                    }
                    for &v in save_fps.iter() {
                        wrapped.push_inst(
                            MOp::Ldr {
                                dst: MReg::vec(v),
                                addr: AddrMode::BaseOff { base: MReg::SP, off: cur_off },
                                size: MemSize::D64,
                                signed: false,
                            },
                            MInstFlags::MEM_READ,
                        );
                        cur_off += 8;
                    }
                    let (ops, len) = super::super::super::frame_off_ops(
                        MReg::SP,
                        MReg::SP,
                        frame_bytes,
                        MReg::p(PReg::X16),
                        false,
                    );
                    for &op in ops.iter().take(len) {
                        wrapped.push_inst(op, MInstFlags::NONE);
                    }
                }
                let inst = wrapped.push_inst(func.ops[i], func.flags[i]);
                if func.vflag_def[i] != NO_VFLAG {
                    wrapped.set_vflag_def(inst, func.vflag_def[i]);
                }
                if func.vflag_use[i] != NO_VFLAG {
                    wrapped.set_vflag_use(inst, func.vflag_use[i]);
                }
            }
            wrapped.end_block(blk);
        }
        wrapped.rebuild_cfg(alloc);
        assert_eq!(mverify(&wrapped), Ok(()), "framed post-RA MFunc must verify");
        let enc = mencode(&wrapped, alloc).expect("mencode must succeed");
        let mut bytes: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(enc.words.len() * 4, alloc);
        for &w in enc.words.iter() {
            for b in w.to_le_bytes() {
                bytes.push(b);
            }
        }
        blaze_launch_rt::exec::Executable::new(&bytes, 0).expect("W^X exec mapping must succeed")
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn make_clobber_callee(alloc: Alloc<'static>) -> blaze_launch_rt::exec::Executable {
        let mut f = MFunc::new(MFuncOpts {
            os: Os::MacOs,
            is_ssa: false,
            ret_live_gprs: (DEFAULT_RET_LIVE_GPRS & !0xff) | 1,
            alloc,
        });
        let b0 = f.new_block(false);
        f.begin_block(b0);
        // Compute x0 = x0 * 3 + 1 and clobber every caller-saved GPR x1..=x17 & V0..=V7, V16..=V31.
        f.push_inst(
            MOp::AddReg {
                dst: MReg::gpr(1),
                rn: MReg::gpr(0),
                rm: MReg::gpr(0),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        f.push_inst(
            MOp::AddReg {
                dst: MReg::gpr(0),
                rn: MReg::gpr(0),
                rm: MReg::gpr(1),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        f.push_inst(
            MOp::AddImm {
                dst: MReg::gpr(0),
                rn: MReg::gpr(0),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        for r in 1u8..=17 {
            f.push_inst(
                MOp::MovImm { dst: MReg::gpr(r), imm: 0xbad0_0000 + u64::from(r), wide: true },
                MInstFlags::NONE,
            );
        }
        for v in (0u8..=7).chain(16u8..=31) {
            f.push_inst(
                MOp::VecAlu {
                    op: VecAluOp::Zero,
                    dst: MReg::vec(v),
                    rn: MReg::vec(0),
                    rm: None,
                    elem_size: 0,
                },
                MInstFlags::NONE,
            );
        }
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(b0);
        f.rebuild_cfg(alloc);
        let leaf = MRaOut {
            clobbers: CallClobbers::C_ABI_ARM64,
            used_callee_saved_gprs: 0,
            used_callee_saved_fps: 0,
            spill_bytes: 0,
            stats: super::super::MRaStats::default(),
        };
        compile_framed_exec(&f, &leaf, false, alloc)
    }

    /// Builds a rich multi-block SSA function combining:
    /// - Loop with cyclic `ParallelCopy` back-edge (swap + accumulate)
    /// - Indirect call inside the loop with live GPRs, Fp64s, and Vec128s across the call
    /// - High register pressure (34 simultaneous live GPRs forcing Belady spill/reload)
    /// - `Udiv`, `ShiftVar`, and scalar FP64 (`Fadd`/`Fmul`/`Fcvtzs`) + NEON `Vec128` (`Add`)!
    fn build_complex_loop_calls_spills_fp_simd(
        alloc: Alloc<'static>,
    ) -> (MFunc<'static>, Vec<(u32, CallClobbers), Alloc<'static>>) {
        let mut func = new_ssa(Os::MacOs);
        let mut calls: Vec<(u32, CallClobbers), Alloc<'static>> = Vec::new_in(alloc);

        let v_n = func.alloc_vreg(VRegClass::Gpr64);
        let v_fn = func.alloc_vreg(VRegClass::Gpr64);
        let v_a0 = func.alloc_vreg(VRegClass::Gpr64);
        let v_b0 = func.alloc_vreg(VRegClass::Gpr64);
        let v_i0 = func.alloc_vreg(VRegClass::Gpr64);
        let v_a = func.alloc_vreg(VRegClass::Gpr64);
        let v_b = func.alloc_vreg(VRegClass::Gpr64);
        let v_i = func.alloc_vreg(VRegClass::Gpr64);
        let v_fp0 = func.alloc_vreg(VRegClass::Fp64);
        let v_fp1 = func.alloc_vreg(VRegClass::Fp64);
        let v_vec0 = func.alloc_vreg(VRegClass::Vec128);
        let v_vec1 = func.alloc_vreg(VRegClass::Vec128);

        // 32 live GPRs across the loop to force register pressure & eviction beyond 26 GPRs!
        let mut pressure: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(32, alloc);
        for _ in 0..32 {
            pressure.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_exit = func.new_block(false);

        func.begin_block(b_entry);
        func.push_inst(MOp::Mov { dst: MReg::V(v_n), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Mov { dst: MReg::V(v_fn), src: MReg::gpr(1), wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::MovImm { dst: MReg::V(v_a0), imm: 1, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::MovImm { dst: MReg::V(v_b0), imm: 2, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::MovImm { dst: MReg::V(v_i0), imm: 0, wide: true }, MInstFlags::NONE);
        func.push_inst(
            MOp::FpAlu {
                op: FpAluOp::Scvtf { int_wide: true },
                dst: MReg::V(v_fp0),
                rn: MReg::V(v_n),
                rm: None,
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::FpAlu {
                op: FpAluOp::Scvtf { int_wide: true },
                dst: MReg::V(v_fp1),
                rn: MReg::V(v_b0),
                rm: None,
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::VecAlu { op: VecAluOp::DupGen, dst: MReg::V(v_vec0), rn: MReg::V(v_n), rm: None, elem_size: 3 },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::VecAlu { op: VecAluOp::DupGen, dst: MReg::V(v_vec1), rn: MReg::V(v_b0), rm: None, elem_size: 3 },
            MInstFlags::NONE,
        );
        for (k, &vp) in pressure.iter().enumerate() {
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(vp),
                    rn: MReg::V(v_n),
                    imm12: u16::try_from(k + 1).unwrap_or(1),
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        func.push_parallel_copy(
            &[
                (MReg::V(v_a), MReg::V(v_a0)),
                (MReg::V(v_b), MReg::V(v_b0)),
                (MReg::V(v_i), MReg::V(v_i0)),
            ],
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Cbz { rt: MReg::V(v_n), target: b_exit, wide: true }, MInstFlags::TERMINATOR);
        func.end_block(b_entry);

        // Loop body: call `v_fn(v_a)`, compute `Udiv`, `ShiftVar`, FP + NEON, and cyclic ParallelCopy!
        func.begin_block(b_loop);
        let v_call_ret = func.alloc_vreg(VRegClass::Gpr64);
        let v_div = func.alloc_vreg(VRegClass::Gpr64);
        let v_sh = func.alloc_vreg(VRegClass::Gpr64);
        let v_sum = func.alloc_vreg(VRegClass::Gpr64);
        let v_three = func.alloc_vreg(VRegClass::Gpr64);
        let v_one = func.alloc_vreg(VRegClass::Gpr64);
        let v_inext = func.alloc_vreg(VRegClass::Gpr64);

        func.push_inst(MOp::Mov { dst: MReg::gpr(0), src: MReg::V(v_a), wide: true }, MInstFlags::NONE);
        let blr = func.push_inst(MOp::Blr { target: MReg::V(v_fn) }, MInstFlags::CALL);
        calls.push((blr.0, CallClobbers::C_ABI_ARM64));
        func.push_inst(MOp::Mov { dst: MReg::V(v_call_ret), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);

        func.push_inst(MOp::MovImm { dst: MReg::V(v_three), imm: 3, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::MovImm { dst: MReg::V(v_one), imm: 1, wide: true }, MInstFlags::NONE);
        func.push_inst(
            MOp::Udiv { dst: MReg::V(v_div), rn: MReg::V(v_call_ret), rm: MReg::V(v_three), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::ShiftVar {
                dst: MReg::V(v_sh),
                rn: MReg::V(v_div),
                rm: MReg::V(v_one),
                kind: crate::opt::mfunc::ShiftKind::Lsl,
                wide: true,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_sum),
                rn: MReg::V(v_sh),
                rm: MReg::V(v_b),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_inext),
                rn: MReg::V(v_i),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        // Advance the loop values, then swap through an actual copy cycle.
        func.push_parallel_copy(
            &[
                (MReg::V(v_a), MReg::V(v_b)),
                (MReg::V(v_b), MReg::V(v_sum)),
                (MReg::V(v_i), MReg::V(v_inext)),
            ],
            MInstFlags::NONE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_a), MReg::V(v_b)), (MReg::V(v_b), MReg::V(v_a))],
            MInstFlags::NONE,
        );
        let cmp = func.push_inst(
            MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
            MInstFlags::NONE,
        );
        func.set_vflag_def(cmp, 0);
        let br = func.push_inst(MOp::BCond { cond: MCond::Lo, target: b_loop }, MInstFlags::TERMINATOR);
        func.set_vflag_use(br, 0);
        func.end_block(b_loop);

        // Exit: combine `v_a`, `v_b`, all 32 pressured GPRs, FP64 result, and Vec128 lane 0!
        func.begin_block(b_exit);
        let v_fp_add = func.alloc_vreg(VRegClass::Fp64);
        let v_fp_int = func.alloc_vreg(VRegClass::Gpr64);
        let v_vec_add = func.alloc_vreg(VRegClass::Vec128);
        let v_vec_lane = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::FpAlu {
                op: FpAluOp::Add,
                dst: MReg::V(v_fp_add),
                rn: MReg::V(v_fp0),
                rm: Some(MReg::V(v_fp1)),
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::FpAlu {
                op: FpAluOp::Fcvtzs { int_wide: true },
                dst: MReg::V(v_fp_int),
                rn: MReg::V(v_fp_add),
                rm: None,
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::VecAlu {
                op: VecAluOp::Add,
                dst: MReg::V(v_vec_add),
                rn: MReg::V(v_vec0),
                rm: Some(MReg::V(v_vec1)),
                elem_size: 3,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::VecAlu {
                op: VecAluOp::UmovLane { lane: 0 },
                dst: MReg::V(v_vec_lane),
                rn: MReg::V(v_vec_add),
                rm: None,
                elem_size: 3,
            },
            MInstFlags::NONE,
        );
        let mut acc = v_a;
        let extras = [v_b, v_fp_int, v_vec_lane];
        for &v in extras.iter().chain(pressure.iter()) {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(acc),
                    rm: MReg::V(v),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            acc = next;
        }
        func.push_inst(MOp::Mov { dst: MReg::gpr(0), src: MReg::V(acc), wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_exit);
        func.rebuild_cfg(alloc);
        (func, calls)
    }

    /// Rule 23 causal proof + `mverify` (`PostRa`) + bit-identical native ARM64 execution of
    /// `allocate_mfunc_fast` vs full coalescing `allocate_mfunc` on a complex multi-block function
    /// with loops, cyclic `ParallelCopy`, calls, 32+ live GPR spills, `Udiv`, `ShiftVar`, FP64,
    /// and `Vec128` live across calls!
    #[test]
    fn mra_fast_causal_mverify_and_bit_identical_arm64_execution() {
        let alloc = test_alloc();
        let (orig, calls) = build_complex_loop_calls_spills_fp_simd(alloc);
        assert_eq!(mverify(&orig), Ok(()));

        let mut f_fast = clone_mfunc(&orig, alloc);
        let mut f_opt = clone_mfunc(&orig, alloc);

        let out_fast = allocate_mfunc_fast(
            &mut f_fast,
            MRaOpts { call_clobbers: &calls, fast_mode: true, verify_ir: true, ..MRaOpts::default() },
            alloc,
        )
        .expect("allocate_mfunc_fast must succeed");
        let out_opt = allocate_mfunc(
            &mut f_opt,
            MRaOpts { call_clobbers: &calls, fast_mode: false, verify_ir: true, ..MRaOpts::default() },
            alloc,
        )
        .expect("full coalescing allocate_mfunc must succeed");

        // Rule 23 causal proof: fast RA hits > 0 for fast path, 0 for full coalescing path!
        assert!(out_fast.stats.fast_ra_hits > 0, "fast RA must record fast_ra_hits > 0");
        assert_eq!(out_opt.stats.fast_ra_hits, 0, "full coalescing RA must record fast_ra_hits == 0");
        assert!(out_fast.stats.spill_slots_used > 0, "34 live GPRs across call must spill");
        assert_eq!(mverify(&f_fast), Ok(()), "mra_fast output must pass PostRa mverify");
        assert_eq!(mverify(&f_opt), Ok(()), "mra full output must pass PostRa mverify");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let callee = make_clobber_callee(alloc);
            let ex_fast = compile_framed_exec(&f_fast, &out_fast, true, alloc);
            let ex_opt = compile_framed_exec(&f_opt, &out_opt, true, alloc);
            // SAFETY: both functions are verified AAPCS64 `(n: u64, callee: u64) -> u64`.
            let fn_fast: extern "C" fn(u64, u64) -> u64 = unsafe { ex_fast.as_fn() };
            let fn_opt: extern "C" fn(u64, u64) -> u64 = unsafe { ex_opt.as_fn() };
            for n in [0u64, 1, 2, 5, 12, 25] {
                let got_fast = fn_fast(n, callee.code_address());
                let got_opt = fn_opt(n, callee.code_address());
                assert_eq!(got_fast, got_opt, "fast RA vs opt RA mismatch at n={n}");
            }
        }
    }

    #[test]
    fn direct_tpde_allocator_preserves_loop_and_call_values() {
        let alloc = test_alloc();
        let (orig, calls) = build_complex_loop_calls_spills_fp_simd(alloc);
        let opts = MRaOpts { call_clobbers: &calls, verify_ir: true, ..MRaOpts::default() };
        let mut forward = clone_mfunc(&orig, alloc);
        let mut legacy = clone_mfunc(&orig, alloc);
        let (out, stats) = allocate_mfunc_tpde_forward(&mut forward, opts, true, alloc).unwrap();
        let legacy_out = allocate_mfunc_fast(&mut legacy, opts, alloc).unwrap();
        assert!(stats.spills > 0 && stats.reloads > 0);
        assert!(stats.freed_on_last_use > 0);
        assert_eq!(mverify(&forward), Ok(()));
        assert_eq!(mverify(&legacy), Ok(()));
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let callee = make_clobber_callee(alloc);
            let forward_exec = compile_framed_exec(&forward, &out, true, alloc);
            let legacy_exec = compile_framed_exec(&legacy, &legacy_out, true, alloc);
            // SAFETY: Both functions use the verified fixture's AAPCS64 signature.
            let forward_fn: extern "C" fn(u64, u64) -> u64 = unsafe { forward_exec.as_fn() };
            let legacy_fn: extern "C" fn(u64, u64) -> u64 = unsafe { legacy_exec.as_fn() };
            for n in [0, 1, 2, 5, 12, 25] {
                assert_eq!(
                    forward_fn(n, callee.code_address()),
                    legacy_fn(n, callee.code_address())
                );
            }
        }
        assert_eq!(out.stats.parallel_copies_lowered, legacy_out.stats.parallel_copies_lowered);
    }

    #[test]
    fn direct_tpde_allocator_counts_duplicate_reads_and_keeps_tied_operands() {
        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        let b = f.new_block(false);
        let input = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        let doubled = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        let tied = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        f.begin_block(b);
        let mut push = |op| f.push_inst(op, MInstFlags::NONE);
        push(MOp::Mov { dst: input, src: MReg::gpr(0), wide: true });
        push(MOp::AddReg {
            dst: doubled, rn: input, rm: input, shift: None, wide: true, sets_flags: false,
        });
        push(MOp::MovImm { dst: tied, imm: 0x1234, wide: true });
        push(MOp::Bfxil { dst: tied, rn: doubled, lsb: 4, width: 4, wide: true });
        push(MOp::Bfxil { dst: tied, rn: input, lsb: 8, width: 8, wide: true });
        push(MOp::AddReg {
            dst: MReg::gpr(0), rn: tied, rm: doubled, shift: None, wide: true, sets_flags: false,
        });
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(b);
        f.rebuild_cfg(alloc);
        let (out, stats) = allocate_mfunc_tpde_forward(
            &mut f, MRaOpts { verify_ir: true, ..MRaOpts::default() }, true, alloc,
        ).unwrap();
        assert!(stats.freed_on_last_use >= 2);
        assert_eq!(mverify(&f), Ok(()));
        assert_eq!(out.stats.spill_slots_used, 1, "only the multi-def tied value needs a home");
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_framed_exec(&f, &out, false, alloc);
            // SAFETY: The verified function takes and returns one AAPCS64 integer.
            let run: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
            for x in [0u64, 0x33, 0x3141, u64::MAX] {
                assert_eq!(run(x), x.wrapping_mul(2).wrapping_add(0x1200 | ((x >> 8) & 0xff)));
            }
        }
    }

    /// Verifies `mra_fast` handles extreme single-block pressure (48 live GPRs + 36 live FP64s)
    /// exercising Belady furthest-next-use eviction with bit-identical Apple Silicon execution!
    #[test]
    fn mra_fast_high_pressure_gpr_and_fp_eviction_executes_identically() {
        let alloc = test_alloc();
        let mut orig = new_ssa(Os::MacOs);
        let b0 = orig.new_block(false);
        orig.begin_block(b0);
        let v_x = orig.alloc_vreg(VRegClass::Gpr64);
        orig.push_inst(MOp::Mov { dst: MReg::V(v_x), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);

        let mut gprs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(48, alloc);
        for k in 0..48u16 {
            let v = orig.alloc_vreg(VRegClass::Gpr64);
            orig.push_inst(
                MOp::AddImm {
                    dst: MReg::V(v),
                    rn: MReg::V(v_x),
                    imm12: k + 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            gprs.push(v);
        }

        let mut fps: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(36, alloc);
        for &vg in gprs.iter().take(36) {
            let vf = orig.alloc_vreg(VRegClass::Fp64);
            orig.push_inst(
                MOp::FpAlu {
                    op: FpAluOp::Scvtf { int_wide: true },
                    dst: MReg::V(vf),
                    rn: MReg::V(vg),
                    rm: None,
                    ra: None,
                    double: true,
                },
                MInstFlags::NONE,
            );
            fps.push(vf);
        }

        let mut g_acc = gprs[0];
        for &vg in gprs.iter().skip(1) {
            let next = orig.alloc_vreg(VRegClass::Gpr64);
            orig.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(g_acc),
                    rm: MReg::V(vg),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            g_acc = next;
        }
        let mut f_acc = fps[0];
        for &vf in fps.iter().skip(1) {
            let next = orig.alloc_vreg(VRegClass::Fp64);
            orig.push_inst(
                MOp::FpAlu {
                    op: FpAluOp::Add,
                    dst: MReg::V(next),
                    rn: MReg::V(f_acc),
                    rm: Some(MReg::V(vf)),
                    ra: None,
                    double: true,
                },
                MInstFlags::NONE,
            );
            f_acc = next;
        }
        let f_int = orig.alloc_vreg(VRegClass::Gpr64);
        orig.push_inst(
            MOp::FpAlu {
                op: FpAluOp::Fcvtzs { int_wide: true },
                dst: MReg::V(f_int),
                rn: MReg::V(f_acc),
                rm: None,
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        let total = orig.alloc_vreg(VRegClass::Gpr64);
        orig.push_inst(
            MOp::AddReg {
                dst: MReg::V(total),
                rn: MReg::V(g_acc),
                rm: MReg::V(f_int),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        orig.push_inst(MOp::Mov { dst: MReg::gpr(0), src: MReg::V(total), wide: true }, MInstFlags::NONE);
        orig.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        orig.end_block(b0);
        orig.rebuild_cfg(alloc);

        let mut f_fast = clone_mfunc(&orig, alloc);
        let mut f_opt = clone_mfunc(&orig, alloc);
        let out_fast = allocate_mfunc_fast(
            &mut f_fast,
            MRaOpts { fast_mode: true, verify_ir: true, ..MRaOpts::default() },
            alloc,
        )
        .expect("high-pressure fast RA must succeed");
        let out_opt = allocate_mfunc(
            &mut f_opt,
            MRaOpts { fast_mode: false, verify_ir: true, ..MRaOpts::default() },
            alloc,
        )
        .expect("high-pressure full RA must succeed");

        assert!(out_fast.stats.fast_ra_hits > 0);
        assert!(out_fast.stats.spill_slots_used > 0);
        assert_eq!(out_opt.stats.fast_ra_hits, 0);
        assert_eq!(mverify(&f_fast), Ok(()));
        assert_eq!(mverify(&f_opt), Ok(()));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let ex_fast = compile_framed_exec(&f_fast, &out_fast, false, alloc);
            let ex_opt = compile_framed_exec(&f_opt, &out_opt, false, alloc);
            let fn_fast: extern "C" fn(u64) -> u64 = unsafe { ex_fast.as_fn() };
            let fn_opt: extern "C" fn(u64) -> u64 = unsafe { ex_opt.as_fn() };
            for x in [0u64, 1, 7, 100, 1024] {
                assert_eq!(fn_fast(x), fn_opt(x), "high-pressure mismatch at x={x}");
            }
        }
    }

    /// End-to-end `misel::emit_mfunc_ssa_a64` causal wiring proof: `fast_mode: true` MUST route
    /// through `allocate_mfunc_fast` (`stats.mra.fast_ra_hits == 1`), whereas `fast_mode: false`
    /// MUST route through full coalescing `allocate_mfunc` (`stats.mra.fast_ra_hits == 0`)!
    #[test]
    fn mra_fast_misel_wiring_causal_proof() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let b0 = b.create_block(BlockKind::Normal);
        b.begin(b0);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let sum = b.binary(Op::Add, Flags::NONE, a, bv);
        let prod = b.binary(Op::Mul, Flags::NONE, sum, a);
        b.ret(&[prod]);
        let verified_func = b.finish_verified().expect("LIR verify");

        let machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 };
        let base_opts = crate::opt::misel::MIseOpts {
            machine,
            call_mode: crate::opt::CallMode::DirectBl,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: true,
            sfi: None,
        };
        let names: &dyn Names = &LocalNoNames;
        let (_em_fast, _clob_fast, st_fast) =
            crate::opt::misel::emit_mfunc_ssa_a64(verified_func.verified(), names, base_opts, alloc)
                .expect("misel fast emit");
        let (_em_opt, _clob_opt, st_opt) = crate::opt::misel::emit_mfunc_ssa_a64(
            verified_func.verified(),
            names,
            crate::opt::misel::MIseOpts { fast_mode: false, ..base_opts },
            alloc,
        )
        .expect("misel opt emit");

        assert_eq!(st_fast.mra.fast_ra_hits, 1, "misel fast_mode must hit allocate_mfunc_fast");
        assert_eq!(st_opt.mra.fast_ra_hits, 0, "misel opt mode must use full coalescing allocate_mfunc");
    }

    /// Before/after RA compile-time benchmark on large multi-block functions (400 blocks, ~3200
    /// instructions, cross-block values, and calls) comparing single-pass backwards `mra_fast`
    /// against full coalescing `mra`!
    #[test]
    fn mra_fast_compile_time_benchmark_large_fn() {
        let alloc = test_alloc();
        let n_blocks = 400usize;
        let insts_per_block = 8usize;
        let mut template = new_ssa(Os::MacOs);
        let mut calls: Vec<(u32, CallClobbers), Alloc<'static>> = Vec::new_in(alloc);

        let mut blocks = Vec::with_capacity_in(n_blocks, alloc);
        for _ in 0..n_blocks {
            blocks.push(template.new_block(false));
        }
        let v_seed = template.alloc_vreg(VRegClass::Gpr64);
        let v_fn = template.alloc_vreg(VRegClass::Gpr64);
        let mut carried = Vec::with_capacity_in(12, alloc);
        for _ in 0..12 {
            carried.push(template.alloc_vreg(VRegClass::Gpr64));
        }

        let mut chain_v = template.alloc_vreg(VRegClass::Gpr64);
        for i in 0..n_blocks {
            template.begin_block(blocks[i]);
            if i == 0 {
                template.push_inst(
                    MOp::Mov { dst: MReg::V(v_seed), src: MReg::gpr(0), wide: true },
                    MInstFlags::NONE,
                );
                template.push_inst(
                    MOp::Mov { dst: MReg::V(v_fn), src: MReg::gpr(1), wide: true },
                    MInstFlags::NONE,
                );
                template.push_inst(
                    MOp::Mov { dst: MReg::V(chain_v), src: MReg::V(v_seed), wide: true },
                    MInstFlags::NONE,
                );
                for (k, &vc) in carried.iter().enumerate() {
                    template.push_inst(
                        MOp::AddImm {
                            dst: MReg::V(vc),
                            rn: MReg::V(v_seed),
                            imm12: u16::try_from(k + 1).unwrap_or(1),
                            shift12: false,
                            wide: true,
                            sets_flags: false,
                        },
                        MInstFlags::NONE,
                    );
                }
            } else {
                let mut cur = chain_v;
                for step in 0..insts_per_block {
                    let next = template.alloc_vreg(VRegClass::Gpr64);
                    let partner = carried[(i + step) % carried.len()];
                    template.push_inst(
                        MOp::AddReg {
                            dst: MReg::V(next),
                            rn: MReg::V(cur),
                            rm: MReg::V(partner),
                            shift: None,
                            wide: true,
                            sets_flags: false,
                        },
                        MInstFlags::NONE,
                    );
                    cur = next;
                }
                if i % 25 == 0 && i + 1 < n_blocks {
                    template.push_inst(
                        MOp::Mov { dst: MReg::gpr(0), src: MReg::V(cur), wide: true },
                        MInstFlags::NONE,
                    );
                    let blr = template.push_inst(MOp::Blr { target: MReg::V(v_fn) }, MInstFlags::CALL);
                    calls.push((blr.0, CallClobbers::C_ABI_ARM64));
                    let ret_v = template.alloc_vreg(VRegClass::Gpr64);
                    template.push_inst(
                        MOp::Mov { dst: MReg::V(ret_v), src: MReg::gpr(0), wide: true },
                        MInstFlags::NONE,
                    );
                    cur = ret_v;
                }
                chain_v = cur;
            }
            if i + 1 < n_blocks {
                template.push_inst(MOp::B { target: blocks[i + 1] }, MInstFlags::TERMINATOR);
            } else {
                template.push_inst(
                    MOp::Mov { dst: MReg::gpr(0), src: MReg::V(chain_v), wide: true },
                    MInstFlags::NONE,
                );
                template.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            }
            template.end_block(blocks[i]);
        }
        template.rebuild_cfg(alloc);

        // Pre-clone iterations outside timing so we measure strictly RA wall time!
        const ITERS: usize = 5;
        let mut fast_funcs: Vec<MFunc<'static>, Alloc<'static>> = Vec::with_capacity_in(ITERS, alloc);
        let mut opt_funcs: Vec<MFunc<'static>, Alloc<'static>> = Vec::with_capacity_in(ITERS, alloc);
        for _ in 0..ITERS {
            fast_funcs.push(clone_mfunc(&template, alloc));
            opt_funcs.push(clone_mfunc(&template, alloc));
        }

        let opts_fast = MRaOpts {
            call_clobbers: &calls,
            fast_mode: true,
            verify_ir: false,
            ..MRaOpts::default()
        };
        let opts_opt = MRaOpts {
            call_clobbers: &calls,
            fast_mode: false,
            verify_ir: false,
            ..MRaOpts::default()
        };

        let t_opt = std::time::Instant::now();
        for f in opt_funcs.iter_mut() {
            let out = allocate_mfunc(f, opts_opt, alloc).expect("full mra bench");
            assert_eq!(out.stats.fast_ra_hits, 0);
        }
        let opt_us = t_opt.elapsed().as_micros();

        let t_fast = std::time::Instant::now();
        for f in fast_funcs.iter_mut() {
            let out = allocate_mfunc_fast(f, opts_fast, alloc).expect("fast mra bench");
            assert_eq!(out.stats.fast_ra_hits, 1);
        }
        let fast_us = t_fast.elapsed().as_micros();

        // Both must pass PostRa mverify.
        assert_eq!(mverify(&fast_funcs[0]), Ok(()));
        assert_eq!(mverify(&opt_funcs[0]), Ok(()));

        eprintln!(
            "[mra_fast bench] {n_blocks} blocks ({} ops, {ITERS} iters): full mra = {opt_us} us, mra_fast = {fast_us} us (speedup = {:.2}x)",
            template.ops.len(),
            (opt_us as f64) / (fast_us.max(1) as f64),
        );
        assert!(
            fast_us < opt_us,
            "single-pass mra_fast ({fast_us} us) must be strictly faster than full coalescing mra ({opt_us} us)"
        );
    }

    fn eval_straight_line_gprs(ops: &[MOp], init: [u64; 31]) -> u64 {
        let mut regs: [u64; 31] = init;
        let read_gpr = |regs: &[u64; 31], r: MReg| -> u64 {
            match r {
                MReg::P(PReg::Gpr(n)) => regs[usize::from(n)],
                MReg::P(PReg::Xzr) => 0,
                MReg::P(PReg::Sp | PReg::V(_) | PReg::Nzcv) | MReg::V(_) => {
                    panic!("unexpected register in GPR evaluator: {r:?}")
                }
            }
        };
        let write_gpr = |regs: &mut [u64; 31], r: MReg, val: u64| {
            match r {
                MReg::P(PReg::Gpr(n)) => regs[usize::from(n)] = val,
                MReg::P(PReg::Xzr) => {}
                MReg::P(PReg::Sp | PReg::V(_) | PReg::Nzcv) | MReg::V(_) => {
                    panic!("unexpected destination register in GPR evaluator: {r:?}")
                }
            }
        };
        for &op in ops {
            if let MOp::MovImm { dst, imm, wide } = op {
                let val = if wide { imm } else { imm & 0xffff_ffff };
                write_gpr(&mut regs, dst, val);
            } else if let MOp::Mov { dst, src, wide } = op {
                let raw = read_gpr(&regs, src);
                let val = if wide { raw } else { raw & 0xffff_ffff };
                write_gpr(&mut regs, dst, val);
            } else if let MOp::AddImm { dst, rn, imm12, shift12, wide, sets_flags: false } = op {
                let addend = u64::from(imm12) << if shift12 { 12 } else { 0 };
                let sum = read_gpr(&regs, rn).wrapping_add(addend);
                let val = if wide { sum } else { sum & 0xffff_ffff };
                write_gpr(&mut regs, dst, val);
            } else if let MOp::AddReg { dst, rn, rm, shift: None, wide, sets_flags: false } = op {
                let sum = read_gpr(&regs, rn).wrapping_add(read_gpr(&regs, rm));
                let val = if wide { sum } else { sum & 0xffff_ffff };
                write_gpr(&mut regs, dst, val);
            } else if op == MOp::Ret {
                return regs[0];
            } else if op == MOp::Nop {
                continue;
            } else {
                panic!("unexpected instruction in GPR evaluator: {op:?}");
            }
        }
        panic!("test block did not terminate with Ret");
    }

    #[test]
    fn fast_ra_evacuation_never_clobbers_fixed_physical_def() {
        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        let entry = f.new_block(false);
        let v = f.alloc_vreg(VRegClass::Gpr64);
        f.begin_block(entry);
        f.push_inst(MOp::MovImm { dst: MReg::gpr(9), imm: 5, wide: true }, MInstFlags::NONE);
        f.push_inst(MOp::MovImm { dst: MReg::V(v), imm: 42, wide: true }, MInstFlags::NONE);
        f.push_inst(
            MOp::AddImm {
                dst: MReg::gpr(10),
                rn: MReg::gpr(9),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        f.push_inst(
            MOp::AddReg {
                dst: MReg::gpr(0),
                rn: MReg::V(v),
                rm: MReg::gpr(10),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(entry);
        f.rebuild_cfg(alloc);

        let opts = MRaOpts { fast_mode: true, verify_ir: true, ..MRaOpts::default() };
        let out = allocate_mfunc_fast(&mut f, opts, alloc).expect("fast RA succeeds");
        assert_eq!(out.stats.fast_ra_hits, 1);
        assert_eq!(mverify(&f), Ok(()));
        // Previously evacuation moved `%v` from X9 into X10 (the fixed def of `add x10, x9, #1`)
        // and emitted `mov x9, x10` after the add, returning 6 + 6 = 12 instead of 42 + 6 = 48.
        assert_eq!(eval_straight_line_gprs(f.ops.as_slice(), [0u64; 31]), 48);
    }

    #[test]
    fn fast_ra_pick_def_temp_respects_live_x16_and_x17() {
        use super::super::MRaError;

        let alloc = test_alloc();
        let build = |also_live_x17: bool| -> MFunc<'static> {
            let mut f = new_ssa(Os::MacOs);
            let entry = f.new_block(false);
            let dead = f.alloc_vreg(VRegClass::Gpr64);
            f.begin_block(entry);
            f.push_inst(MOp::MovImm { dst: MReg::gpr(16), imm: 42, wide: true }, MInstFlags::NONE);
            if also_live_x17 {
                f.push_inst(
                    MOp::MovImm { dst: MReg::gpr(17), imm: 100, wide: true },
                    MInstFlags::NONE,
                );
            }
            f.push_inst(MOp::MovImm { dst: MReg::V(dead), imm: 7, wide: true }, MInstFlags::NONE);
            let last_reg: u8 = if also_live_x17 { 17 } else { 16 };
            for r in 1u8..=last_reg {
                f.push_inst(
                    MOp::AddReg {
                        dst: MReg::gpr(0),
                        rn: MReg::gpr(0),
                        rm: MReg::gpr(r),
                        shift: None,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
            }
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(entry);
            f.rebuild_cfg(alloc);
            f
        };

        let opts = MRaOpts { fast_mode: true, verify_ir: true, ..MRaOpts::default() };

        // Case 1: X0..=X16 live across dead virtual def -> must pick X17 and preserve X16 = 42.
        let mut f_ok = build(false);
        allocate_mfunc_fast(&mut f_ok, opts, alloc).expect("X17 is free for dead def temp");
        assert_eq!(mverify(&f_ok), Ok(()));
        assert_eq!(eval_straight_line_gprs(f_ok.ops.as_slice(), [0u64; 31]), 42);
        assert!(f_ok.ops.iter().any(|op| {
            matches!(op, MOp::MovImm { dst, imm: 7, wide: true } if *dst == MReg::gpr(17))
        }));

        // Case 2: X0..=X17 all live across dead virtual def -> must return SpillScratchExhausted
        // rather than silently clobbering X16 or X17.
        let mut f_full = build(true);
        let err = allocate_mfunc_fast(&mut f_full, opts, alloc).unwrap_err();
        assert!(
            matches!(err, MRaError::SpillScratchExhausted { .. }),
            "expected SpillScratchExhausted when X0..=X17 are all live, got {err:?}",
        );
    }
}
