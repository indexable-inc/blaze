#![cfg_attr(not(test), forbid(unsafe_code))]
//! SSA Register Allocator (`mra`) over Typed AArch64 Machine IR (`MFunc`).
//!
//! The allocation boundary is machine IR, including verification, immediate costs and
//! frame addressing. Callers pass register masks and weights through [`MRaOpts`].
//! The remaining dependencies are `blaze_own` storage, the scratch guard and
//! `blaze_tier` register conventions. Only tests invoke selection and execution.
//!
//! Transforms a verified SSA [`MFunc`] (`is_ssa == true`, virtual registers [`VReg`] and
//! [`MOp::ParallelCopy`]) into a verified post-RA [`MFunc`] (`is_ssa == false`, 100% physical
//! [`PReg`]s, zero [`VReg`]s, zero [`MOp::ParallelCopy`]s, and exact [`CallClobbers`] summary):
//!
//! 1. **Platform-Safe Physical Register Pools**:
//!    - GPR scratch: `X9..=X15, X8, X0..=X7` (or caller-supplied `opts.scratch_gpr_order`).
//!      `X16`/`X17` stay permanently reserved for reload/spill scratch and cycle breaking;
//!      `X18` is permanently excluded for macOS/cross-OS portability.
//!    - GPR callee-saved: `X19..=X28`, plus `X29` (`PReg::FP`) and `X30` (`PReg::LR`) ONLY when
//!      `opts.allow_x29_leaf && !has_calls`.
//!    - FP/NEON scratch: `V16..=V28, V0..=V7` (`V29` through `V31` reserved for spills);
//!      FP/NEON callee-saved: `V8..=V15`.
//! 2. **Sparse Per-Global-`VReg` Backward BFS + Bounded `PReg` Liveness + Wimmer–Franz Multi-Range Intervals**:
//!    - Budgeted per-global-`VReg` backward CFG traversal (`O(n_blocks)` scratch, zero `O(n_blocks * n_vregs)`
//!      dense bitsets) paired with `u64` physical-register dataflow (at most 64 pushes per block),
//!      producing exact disjoint live ranges for register candidates. Values that exceed
//!      the traversal budget are spilled or rematerialized before coloring.
//! 3. **Rematerialization & Cold-Exit Live-Range Splitting**:
//!    - Single-def `MovImm`, `AddImm { rn: SP, sets_flags: false }`, and `VecAlu::Zero`
//!      can rematerialize at uses when inputs are stable and no notes or virtual flags are attached.
//!    - Under `opts.block_weights`, values defined outside hot blocks (`weight >= 8`) that cross
//!      hot blocks with zero hot uses and only cold-exit uses (`weight <= 1`) split before the
//!      hot loop (rematerialized or spilled once before the loop, reloaded only in the cold exit).
//!    - Keep hot GPRs resident across cold returning calls. Only the registers actually
//!      clobbered on that path get a store and a reload immediately around the call.
//! 4. **Chordal Graph Coloring with Decoupled Spilling**:
//!    - Caps pressure by next use, then checks whether dominance order is simplicial.
//!      Multi-def graphs can require LexBFS and additional palette spills before coloring.
//! 5. **Proven Non-Recursive Cycle-Breaking `ParallelCopy` Lowering**:
//!    - Lowers simultaneous GPR, FP/NEON, spill-slot, and rematerialized copies in one bounded
//!      iterative pass. Cycles use a free `X16` or `X17` for GPRs, or `V30`, `V31`, or
//!      `V29` for FP/NEON. If all candidates are live, allocation reports scratch exhaustion.

#[path = "mra_fast.rs"]
pub mod mra_fast;
pub use mra_fast::allocate_mfunc_fast;
pub use super::mra_chordal::ChordalRaStats;

use core::fmt;

use blaze_own::{Alloc, BrandedAlloc, LinearGuard, Vec};
use blaze_tier::{CallClobbers, Reg, RegSet};

use super::mfunc::{
    AddrMode, FpAluOp, FrameOffForm, MBlock, MFunc, MInst, MInstFlags, MNoteKind, MOp, MReg,
    MVerifyError, MemSize, NO_NOTE, NO_VFLAG, PReg, VReg, VRegClass, VecAluOp, a64_abi,
    frame_off_ops, mov_imm_inst_cost, mverify,
};

// -----------------------------------------------------------------------------
// Constants & Zero-`as` Numeric Helpers
// -----------------------------------------------------------------------------

/// Hot-block weight threshold for cold-exit live-range splitting.
const HOT_BLOCK_WEIGHT_MIN: u32 = 8;

/// Cold-exit weight ceiling for cold-exit live-range splitting.
const COLD_EXIT_WEIGHT_MAX: u32 = 1;

/// Unassigned register sentinel (`u8`).
pub(super) const NO_REG: u8 = u8::MAX;

/// Unassigned vreg/node sentinel (`u32`).
const NONE_U32: u32 = u32::MAX;

/// Default caller-saved GPR allocation order (`X9..=X15, X8, X0..=X7`).
const DEFAULT_GPR_SCRATCH: [u8; 16] = [9, 10, 11, 12, 13, 14, 15, 8, 0, 1, 2, 3, 4, 5, 6, 7];

/// Callee-saved GPR pool (`X19..=X28`; `X29`/`X30` appended only when `allow_x29_leaf && !has_calls`).
const CALLEE_SAVED_GPRS: [u8; 10] = a64_abi::CALLEE_SAVED_GPRS;

/// Reserved FP/NEON spill-scratch registers (`V30`, `V31`, `V29`).
///
/// Three reserved FP scratches guarantee that all 3-FP-use AArch64 ops (`Sha256H`, `Sha256H2`,
/// `Sha256Su1`, `FpAlu` FMA `Fmadd`/`Fmsub`/`Fnmadd`/`Fnmsub`, and RMW `VecAlu` ops such as
/// `Bsl`/`Mla`/`Mls`/`Sdot`/`Udot`) can reload 3 distinct spilled FP operands without exhausting
/// scratches. `V30`/`V31` stay first so 1-2 operand ops preserve their existing scratch order.
const FP_SCRATCHES: [u8; 3] = [30, 31, 29];

/// Caller-saved FP/NEON allocation order (`V16..=V28, V0..=V7`; `V29`/`V30`/`V31` reserved).
const FP_SCRATCH_POOL: [u8; 21] = [
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 1, 2, 3, 4, 5, 6, 7,
];

/// Callee-saved FP/NEON pool (`V8..=V15`).
const CALLEE_SAVED_FPS: [u8; 8] = a64_abi::CALLEE_SAVED_FPS;

// Compile-time invariants preventing `SpillScratchExhausted` drift:
// 1. Reserved FP scratch count must cover `MOp::MAX_FP_USES` (3).
// 2. Every reserved FP scratch must be distinct and strictly disjoint from allocatable FP pools.
const _: () = {
    assert!(MOp::MAX_FP_USES <= FP_SCRATCHES.len());
    let mut i = 0;
    while i < FP_SCRATCHES.len() {
        let hw = FP_SCRATCHES[i];
        assert!(hw > 28 && hw < 32, "reserved FP scratch must be outside allocatable V0..=V28");
        let mut j = i + 1;
        while j < FP_SCRATCHES.len() {
            let other = FP_SCRATCHES[j];
            assert!(hw != other, "FP_SCRATCHES entries must be distinct");
            j += 1;
        }
        let mut k = 0;
        while k < FP_SCRATCH_POOL.len() {
            assert!(FP_SCRATCH_POOL[k] != hw, "reserved FP scratch leaked into FP_SCRATCH_POOL");
            k += 1;
        }
        let mut c = 0;
        while c < CALLEE_SAVED_FPS.len() {
            assert!(CALLEE_SAVED_FPS[c] != hw, "reserved FP scratch leaked into CALLEE_SAVED_FPS");
            c += 1;
        }
        i += 1;
    }
};

/// Bitmask of callee-saved GPRs (`X19..=X29`: bits 19..=29).
const CALLEE_SAVED_GPR_MASK: u32 = a64_abi::CALLEE_SAVED_GPR_MASK;

/// Bitmask of callee-saved GPRs including `LR` (`X19..=X30`: bits 19..=30) for zero-call leaves.
const CALLEE_SAVED_GPR_LEAF_LR_MASK: u32 = a64_abi::CALLEE_SAVED_GPR_LEAF_LR_MASK;

/// Bitmask of callee-saved FP/NEON registers (`V8..=V15`: bits 8..=15).
const CALLEE_SAVED_FP_MASK: u32 = a64_abi::CALLEE_SAVED_FP_MASK;

/// Calls may use AAPCS64 (including the indirect result) or InternalFast.
/// Both allocators intersect this union with physical definitions.
const ALL_CALL_ARG_PHYS_MASK: u64 = a64_abi::ALL_CALL_ARG_PHYS_MASK;

/// AAPCS64 floating-point return registers (`V0..=V7`).
const RET_FP_PHYS_MASK: u64 = a64_abi::RET_VAL_PHYS_MASK & (0xffu64 << 32);

/// True iff `op` is a full-width register-preserving self-move (`dst == src`) that can be elided
/// when unpinned and noteless.
///
/// Narrow 32-bit `Mov` (`wide: false`) clears the high 32 bits of `Xd`, and scalar
/// `FpAlu { op: FpAluOp::Mov, .. }` clears upper vector lanes of `Vd`, so neither is redundant
/// even when `dst == src`.
#[inline]
pub(super) fn is_redundant_self_move(op: MOp) -> bool {
    match op {
        MOp::Mov { dst, src, wide } => wide && dst == src,
        MOp::MovSp { dst, src } => dst == src,
        MOp::VecAlu { op: vec_op, dst, rn, rm: _, elem_size: _ } => match vec_op {
            VecAluOp::Mov => dst == rn,
            VecAluOp::Zero
            | VecAluOp::Not
            | VecAluOp::And
            | VecAluOp::Orr
            | VecAluOp::Eor
            | VecAluOp::Bsl
            | VecAluOp::Bit
            | VecAluOp::Bif
            | VecAluOp::Add
            | VecAluOp::Sub
            | VecAluOp::Mul
            | VecAluOp::Mla
            | VecAluOp::Mls
            | VecAluOp::Smin
            | VecAluOp::Smax
            | VecAluOp::Umin
            | VecAluOp::Umax
            | VecAluOp::Sqadd
            | VecAluOp::Uqadd
            | VecAluOp::Sqsub
            | VecAluOp::Uqsub
            | VecAluOp::Fadd
            | VecAluOp::Fsub
            | VecAluOp::Fmul
            | VecAluOp::Fdiv
            | VecAluOp::Fneg
            | VecAluOp::Fabs
            | VecAluOp::Fsqrt
            | VecAluOp::Fmin
            | VecAluOp::Fmax
            | VecAluOp::FminNm
            | VecAluOp::FmaxNm
            | VecAluOp::Fmla
            | VecAluOp::Fmls
            | VecAluOp::Cmeq
            | VecAluOp::Cmgt
            | VecAluOp::Cmge
            | VecAluOp::Cmhi
            | VecAluOp::Cmhs
            | VecAluOp::DupGen
            | VecAluOp::DupElem0
            | VecAluOp::Addv
            | VecAluOp::AddpD
            | VecAluOp::Addp
            | VecAluOp::FaddpScalar
            | VecAluOp::FaddpV
            | VecAluOp::UminvB
            | VecAluOp::UmovLane { .. }
            | VecAluOp::Ext { .. }
            | VecAluOp::Tbl1
            | VecAluOp::Neg
            | VecAluOp::Ushl
            | VecAluOp::Sshl
            | VecAluOp::ShlImm { .. }
            | VecAluOp::UshrImm { .. }
            | VecAluOp::SshrImm { .. }
            | VecAluOp::Rev32
            | VecAluOp::Rev16
            | VecAluOp::Rev64
            | VecAluOp::InsGpr { .. }
            | VecAluOp::InsElem0 { .. }
            | VecAluOp::Sdot
            | VecAluOp::Udot
            | VecAluOp::Fcvtl4h
            | VecAluOp::Fcvtl2_8h
            | VecAluOp::Fcvtn4s
            | VecAluOp::Bfcvtn4s
            | VecAluOp::Shll4h16
            | VecAluOp::Shll2_8h16
            | VecAluOp::MoviImm { .. }
            | VecAluOp::Cnt16b
            | VecAluOp::Addlp { .. }
            | VecAluOp::Xtn2s
            | VecAluOp::Mull { .. }
            | VecAluOp::Uzp2_4s => false,
        },
        MOp::MovImm { .. }
        | MOp::AddImm { .. }
        | MOp::SubImm { .. }
        | MOp::AddReg { .. }
        | MOp::SubReg { .. }
        | MOp::AddExt { .. }
        | MOp::SubExt { .. }
        | MOp::LogicalImm { .. }
        | MOp::LogicalReg { .. }
        | MOp::Mvn { .. }
        | MOp::ShiftVar { .. }
        | MOp::Ubfm { .. }
        | MOp::Sbfm { .. }
        | MOp::Bfxil { .. }
        | MOp::Extr { .. }
        | MOp::Rbit { .. }
        | MOp::Clz { .. }
        | MOp::Rev { .. }
        | MOp::Mul { .. }
        | MOp::Madd { .. }
        | MOp::Msub { .. }
        | MOp::Umulh { .. }
        | MOp::Smulh { .. }
        | MOp::CarryAddSub { .. }
        | MOp::Udiv { .. }
        | MOp::Sdiv { .. }
        | MOp::Umin { .. }
        | MOp::Umax { .. }
        | MOp::Smin { .. }
        | MOp::Smax { .. }
        | MOp::CmpImm { .. }
        | MOp::CmpReg { .. }
        | MOp::TstImm { .. }
        | MOp::TstReg { .. }
        | MOp::CcmpImm { .. }
        | MOp::CcmpReg { .. }
        | MOp::Csel { .. }
        | MOp::Csinc { .. }
        | MOp::Csinv { .. }
        | MOp::Csneg { .. }
        | MOp::Ldr { .. }
        | MOp::Str { .. }
        | MOp::Ldp { .. }
        | MOp::Stp { .. }
        | MOp::FpAlu { .. }
        | MOp::FpCmp { .. }
        | MOp::Fcsel { .. }
        | MOp::Adrp { .. }
        | MOp::AddLo12 { .. }
        | MOp::AdrTable { .. }
        | MOp::Bl
        | MOp::BExt
        | MOp::Blr { .. }
        | MOp::Br { .. }
        | MOp::B { .. }
        | MOp::BCond { .. }
        | MOp::Cbz { .. }
        | MOp::Cbnz { .. }
        | MOp::Tbz { .. }
        | MOp::Tbnz { .. }
        | MOp::Ret
        | MOp::Brk { .. }
        | MOp::Prfm { .. }
        | MOp::Crc32 { .. }
        | MOp::Sha256H { .. }
        | MOp::Sha256H2 { .. }
        | MOp::Sha256Su0 { .. }
        | MOp::Sha256Su1 { .. }
        | MOp::Ldar { .. }
        | MOp::Stlr { .. }
        | MOp::LseRmw { .. }
        | MOp::LseCas { .. }
        | MOp::Ldxr { .. }
        | MOp::Stxr { .. }
        | MOp::Udf
        | MOp::Nop
        | MOp::ParallelCopy { .. }
        | MOp::RawWord { .. } => false,
    }
}


#[inline]
pub(super) fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of(v: usize) -> Option<u32> {
    u32::try_from(v).ok()
}

#[inline]
fn i32_of(v: u32) -> Option<i32> {
    i32::try_from(v).ok()
}

#[inline]
const fn align_up(val: u32, align: u32) -> Option<u32> {
    let mask = align - 1;
    match val.checked_add(mask) {
        Some(v) => Some(v & !mask),
        None => None,
    }
}

#[inline]
fn block_raw_weight(weights: &[u32], blk: MBlock) -> u32 {
    weights.get(to_idx(blk.0)).copied().unwrap_or(1)
}

#[inline]
fn block_eff_weight(weights: &[u32], blk: MBlock) -> u64 {
    u64::from(block_raw_weight(weights, blk).max(1))
}

#[inline]
pub(super) fn slice_at<T: Copy>(s: &[T], i: usize, def: T) -> T {
    s.get(i).copied().unwrap_or(def)
}

#[inline]
pub(super) fn slice_set<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

#[inline]
fn subslice<T>(s: &[T], start: usize, end: usize) -> &[T] {
    s.get(start..end).unwrap_or(&[])
}

#[inline]
fn swap_remove_fast<T>(v: &mut Vec<T, Alloc<'_>>, idx: usize) {
    if let (Some(last_val), Some(slot)) = (v.pop(), v.get_mut(idx)) {
        *slot = last_val;
    }
}

/// Original instruction -> clobber row. Small tables need no scratch. For larger
/// tables a dense index bounds lookup work regardless of row or block order.
struct BoundCallClobbers<'t, 'a> {
    table: &'t [(u32, CallClobbers)],
    rows: Vec<u32, Alloc<'a>>,
    n_insts: usize,
}

impl<'t, 'a> BoundCallClobbers<'t, 'a> {
    fn bind(func: &MFunc<'_>, table: &'t [(u32, CallClobbers)], alloc: Alloc<'a>) -> Result<Self, MRaError> {
        let mut rows = Vec::new_in(alloc);
        if table.len() > 8 {
            u32_of(table.len()).ok_or(MRaError::FunctionTooLarge)?;
            rows.resize(func.ops.len(), NONE_U32);
            for (i, &(orig, _)) in table.iter().enumerate() {
                slice_set(&mut rows, to_idx(orig), u32_of(i).ok_or(MRaError::FunctionTooLarge)?);
            }
        }
        Ok(Self { table, rows, n_insts: func.ops.len() })
    }

    #[inline]
    fn lookup(&self, orig: u32) -> Option<CallClobbers> {
        if self.rows.is_empty() {
            if to_idx(orig) >= self.n_insts {
                return None;
            }
            for &(inst, clobbers) in self.table.iter().rev() {
                if inst == orig {
                    return Some(clobbers);
                }
            }
            return None;
        }
        let row = *self.rows.get(to_idx(orig))?;
        self.table.get(to_idx(row)).map(|&(_, c)| c)
    }

    /// Validate during the first instruction scan, before rewriting any calls.
    #[inline]
    fn checked(&self, orig: u32, block: MBlock) -> Result<CallClobbers, MRaError> {
        self.lookup(orig).ok_or(MRaError::MissingCallClobbers { inst: MInst(orig), block })
    }
}

// -----------------------------------------------------------------------------
// Public Options, Output, Statistics, & Error Types (Rules 83, 85)
// -----------------------------------------------------------------------------

/// Options configuring [`allocate_mfunc`] (Rule 83).
#[derive(Clone, Copy, Debug)]
pub struct MRaOpts<'a> {
    /// Allow `PReg::FP` (`X29`) and `PReg::LR` (`X30`) as the 27th/28th allocatable GPRs
    /// (strictly for zero-call fixed-frame leaves).
    pub allow_x29_leaf: bool,
    /// Optional preferred GPR scratch allocation order (e.g. from `abi::plan_module_abi`).
    pub scratch_gpr_order: Option<[u8; 16]>,
    /// Optional per-block execution weight (from `layout::BlockFreq` / PGO) for loop-weighted
    /// spilling & cold-exit detection.
    pub block_weights: &'a [u32],
    /// Per-call-instruction clobber masks, one row per call instruction (keyed by `MInst` index).
    /// Out-of-range keys are ignored. For duplicate keys the last row wins.
    /// A call without a row is refused with [`MRaError::MissingCallClobbers`]; there is no default
    /// convention.
    pub call_clobbers: &'a [(u32, CallClobbers)],
    /// Base byte offset from [`Self::spill_base_reg`] where spill slots begin (16-byte aligned).
    pub spill_base_off: u32,
    /// Base register for spill-slot addressing (`PReg::Sp` normally; `PReg::X28` in functions
    /// containing dynamic stack allocations so moving `SP` never shifts fixed spill slots).
    pub spill_base_reg: PReg,
    /// Single-pass linear scan for cold compilation. Uses a bitmask scan in place of
    /// cold-exit splitting, interference and copy graph construction, and chordal coloring.
    pub fast_mode: bool,
    /// Optional bitmask of GPRs (`bit r` = `Xr`) excluded from general-purpose register
    /// allocation (e.g. `x23..=x27` under software fault isolation). Defaults to zero.
    pub reserved_gprs: u32,
    /// When `true` (default in debug/test builds), runs `mverify` at register-allocator entry
    /// and exit. In release builds (`false`), `misel` still runs the final post-RA `mverify`
    /// right before binary encoding, avoiding two redundant full-function verification walks.
    pub verify_ir: bool,
}

impl Default for MRaOpts<'_> {
    fn default() -> Self {
        Self {
            allow_x29_leaf: false,
            scratch_gpr_order: None,
            block_weights: &[],
            call_clobbers: &[],
            spill_base_off: 0,
            spill_base_reg: PReg::Sp,
            fast_mode: false,
            reserved_gprs: 0,
            verify_ir: cfg!(debug_assertions),
        }
    }
}

/// Telemetry emitted by [`allocate_mfunc`] and [`allocate_mfunc_fast`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct MRaStats {
    pub vregs_allocated: u32,
    pub vregs_coalesced: u32,
    pub vregs_rematerialized: u32,
    pub vregs_cold_split: u32,
    pub spill_slots_used: u32,
    pub parallel_copies_lowered: u32,
    /// Number of functions allocated by the single-pass backwards linear-scan fast RA (`mra_fast`).
    pub fast_ra_hits: u32,
    pub chordal: ChordalRaStats,
}

/// Summary produced by [`allocate_mfunc`] for downstream frame lowering and IPRA.
#[derive(Clone, Copy, Debug)]
pub struct MRaOut {
    /// Exact set of physical GPRs and FP/NEON registers written by `func` + transitively by calls.
    pub clobbers: CallClobbers,
    /// Callee-saved GPRs written by the body or its callees, including explicit LR writes in leaves.
    pub used_callee_saved_gprs: u32,
    /// Callee-saved FP registers (`D8..=D15`) written by the body or its callees.
    pub used_callee_saved_fps: u32,
    /// Total stack spill area size in bytes (16-byte aligned).
    pub spill_bytes: u32,
    /// Allocation telemetry counters.
    pub stats: MRaStats,
}

/// Typed register-allocation failure returned by [`allocate_mfunc`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MRaError {
    /// The `MFunc` handed in failed structural verification: a bug of whatever made it (the
    /// selector, or a pre-RA pass), found before allocation started. Its `MInst`s are the input's.
    InputMalformed(MVerifyError),
    /// The `MFunc` this allocator rewrote failed structural verification: a bug of the
    /// allocator. Its `MInst`s are the rewritten function's, not the input's.
    OutputMalformed(MVerifyError),
    /// Input `MFunc` is not in SSA form (`func.is_ssa == false`).
    NotInSsa,
    /// Function exceeds `u32` indexing limits.
    FunctionTooLarge,
    /// The spill base register is invalid, the base offset is not 16-byte aligned,
    /// or a spill slot offset passes `u32`.
    InvalidSpillOffset { off: u32 },
    /// A physical write or call can change the register anchoring spill slots.
    ClobberedSpillBase { reg: PReg },
    /// A `VReg` operand carries unsupported class `VRegClass::Nzcv`.
    UnsupportedVRegClass { vreg: VReg, class: VRegClass },
    /// A `ParallelCopy` contains duplicate destinations, mismatched banks, or illegal registers.
    InvalidParallelCopy { inst: MInst },
    /// The fixed point `phase` took `steps` steps, past `bound`: the height of its lattice (64
    /// physical-register bits per block), which a monotone dataflow cannot pass. A
    /// bug of the dataflow, never a size limit.
    LivenessDidNotConverge { phase: LivenessPhase, steps: u64, bound: u64 },
    /// A rewrite requires more free scratch registers than are available.
    SpillScratchExhausted { inst: MInst },
    /// A virtual register has a use with no reaching definition on some path.
    UndefinedVReg { vreg: VReg },
    /// A spill slot was read without any store writing to that slot anywhere in the function.
    UninitializedSpillSlot { off: u32 },
    /// A call instruction has no row in [`MRaOpts::call_clobbers`], so the registers its callee
    /// destroys are unknown.
    MissingCallClobbers { inst: MInst, block: MBlock },
}

impl fmt::Display for MRaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Which fixed point of [`allocate_mfunc`] a [`MRaError::LivenessDidNotConverge`] names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LivenessPhase {
    /// The forward reach of physical-register definitions (`steps` counts blocks popped).
    PhysDefReach,
    /// The backward liveness of physical registers (worklist; `steps` counts blocks popped).
    PhysLive,
}

/// Every pop propagates at least one bit new to that block, including the initial seed.
fn worklist_bound(n_blocks: usize) -> u64 {
    u64::try_from(n_blocks).unwrap_or(u64::MAX).saturating_mul(64)
}

// -----------------------------------------------------------------------------
// Register Pools & Internal Data Structures
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum RegBank {
    Gpr,
    Fp,
}

#[derive(Clone, Copy)]
pub(super) struct RegPools {
    gpr_scratch: [u8; 16],
    gpr_scratch_len: usize,
    gpr_callee: [u8; 12],
    gpr_callee_len: usize,
    fp_scratch: [u8; 21],
    fp_callee: [u8; 8],
}

impl RegPools {
    fn new(
        opts: MRaOpts<'_>,
        has_calls: bool,
        explicitly_uses_fp: bool,
        explicitly_uses_lr: bool,
    ) -> Self {
        let mut reserved = opts.reserved_gprs;
        if let PReg::Gpr(r) = opts.spill_base_reg {
            reserved |= 1u32 << u32::from(r);
        }
        let mut gpr_scratch = [0u8; 16];
        let mut len = 0usize;
        let mut seen: u32 = 0;

        if let Some(order) = opts.scratch_gpr_order {
            for &r in &order {
                if r <= 15 {
                    let bit = 1u32 << u32::from(r);
                    if (seen & bit) == 0 && (reserved & bit) == 0 {
                        slice_set(&mut gpr_scratch, len, r);
                        len += 1;
                        seen |= bit;
                    }
                }
            }
        }
        for &r in &DEFAULT_GPR_SCRATCH {
            let bit = 1u32 << u32::from(r);
            if (seen & bit) == 0 && (reserved & bit) == 0 && len < 16 {
                slice_set(&mut gpr_scratch, len, r);
                len += 1;
                seen |= bit;
            }
        }

        let mut gpr_callee = [0u8; 12];
        let mut gpr_callee_len = 0usize;
        for &r in &CALLEE_SAVED_GPRS {
            if (reserved & (1u32 << u32::from(r))) == 0 {
                slice_set(&mut gpr_callee, gpr_callee_len, r);
                gpr_callee_len += 1;
            }
        }
        if opts.allow_x29_leaf && !has_calls {
            if !explicitly_uses_fp && (reserved & (1u32 << 29)) == 0 {
                slice_set(&mut gpr_callee, gpr_callee_len, 29);
                gpr_callee_len += 1;
            }
            if !explicitly_uses_lr && (reserved & (1u32 << 30)) == 0 {
                slice_set(&mut gpr_callee, gpr_callee_len, 30);
                gpr_callee_len += 1;
            }
        }

        Self {
            gpr_scratch,
            gpr_scratch_len: len,
            gpr_callee,
            gpr_callee_len,
            fp_scratch: FP_SCRATCH_POOL,
            fp_callee: CALLEE_SAVED_FPS,
        }
    }

    #[inline]
    pub(super) fn scratch_slice(&self, bank: RegBank) -> &[u8] {
        match bank {
            RegBank::Gpr => subslice(&self.gpr_scratch, 0, self.gpr_scratch_len),
            RegBank::Fp => &self.fp_scratch,
        }
    }

    #[inline]
    pub(super) fn callee_slice(&self, bank: RegBank) -> &[u8] {
        match bank {
            RegBank::Gpr => subslice(&self.gpr_callee, 0, self.gpr_callee_len),
            RegBank::Fp => &self.fp_callee,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum AllocLoc {
    Unassigned,
    Reg(PReg),
    Spill { off: u32, size: MemSize },
    Remat { def_inst: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CopyLoc {
    Reg(PReg),
    Spill { off: u32, size: MemSize },
    Remat { def_inst: u32, is_fp: bool },
}

impl CopyLoc {
    #[inline]
    const fn is_fp_bank(self) -> bool {
        match self {
            Self::Reg(PReg::V(_)) => true,
            Self::Reg(PReg::Gpr(_) | PReg::Sp | PReg::Xzr | PReg::Nzcv) => false,
            Self::Spill { size, .. } => size.is_fp_or_vec(),
            Self::Remat { is_fp, .. } => is_fp,
        }
    }
}

#[derive(Clone, Copy, Default)]
struct RangeNode {
    start: u32,
    end: u32,
    next: u32,
}

const _: () = assert!(core::mem::size_of::<RangeNode>() == 12);

#[derive(Clone, Copy)]
pub(super) struct VRegMeta {
    weight: u64,
    pub(super) forbidden_phys: RegSet,
    pub(super) fixed_hint_weight: u64,
    pub(super) fixed_hint2_weight: u64,
    pub(super) def_inst: u32,
    def_lin: u32,
    def_block: u32,
    pub(super) last_end: u32,
    range_start_idx: u32,
    pub(super) range_len: u32,
    pub(super) bank: RegBank,
    class: VRegClass,
    // Saturating counts distinguish zero, one and multiple occurrences only.
    def_count: u8,
    use_count: u8,
    // Only the capped length penalty enters spill density.
    length_penalty: u8,
    flags: u8,
    pub(super) fixed_hint_reg: u8,
    pub(super) fixed_hint2_reg: u8,
}

#[cfg(not(mblaze))]
const _: () = {
    assert!(core::mem::size_of::<AllocLoc>() == 8);
    assert!(core::mem::size_of::<VRegMeta>() == 64);
    assert!(core::mem::size_of::<VRegRaRow>() == 88);
};

impl VRegMeta {
    pub(super) const USED_IN_HOT: u8 = 1 << 0;
    pub(super) const DEF_IN_HOT: u8 = 1 << 1;
    const USED_IN_NON_COLD: u8 = 1 << 2;
    pub(super) const REMAT: u8 = 1 << 3;
    pub(super) const COLD_SPLIT: u8 = 1 << 4;

    #[inline]
    pub(super) fn has(&self, flag: u8) -> bool {
        self.flags & flag != 0
    }

    fn new(class: VRegClass) -> Self {
        let bank = if class.is_fp_or_vec() { RegBank::Fp } else { RegBank::Gpr };
        Self {
            bank,
            class,
            def_count: 0,
            use_count: 0,
            def_inst: NONE_U32,
            def_lin: NONE_U32,
            def_block: NONE_U32,
            weight: 0,
            length_penalty: 0,
            flags: 0,
            last_end: 0,
            range_start_idx: 0,
            range_len: 0,
            forbidden_phys: RegSet::EMPTY,
            fixed_hint_reg: NO_REG,
            fixed_hint_weight: 0,
            fixed_hint2_reg: NO_REG,
            fixed_hint2_weight: 0,
        }
    }

    /// Accumulates a direct physical-register hint `(hw, w)` into the top-2 fixed hint slots.
    #[inline]
    fn add_fixed_hint(&mut self, hw: u8, w: u64) {
        if hw == NO_REG || w == 0 {
            return;
        }
        if self.fixed_hint_reg == hw {
            self.fixed_hint_weight = self.fixed_hint_weight.saturating_add(w);
            return;
        }
        if self.fixed_hint2_reg == hw {
            self.fixed_hint2_weight = self.fixed_hint2_weight.saturating_add(w);
            if self.fixed_hint2_weight > self.fixed_hint_weight
                || (self.fixed_hint2_weight == self.fixed_hint_weight
                    && self.fixed_hint2_reg < self.fixed_hint_reg)
            {
                core::mem::swap(&mut self.fixed_hint_reg, &mut self.fixed_hint2_reg);
                core::mem::swap(&mut self.fixed_hint_weight, &mut self.fixed_hint2_weight);
            }
            return;
        }
        if w > self.fixed_hint_weight || (w == self.fixed_hint_weight && hw < self.fixed_hint_reg) {
            self.fixed_hint2_reg = self.fixed_hint_reg;
            self.fixed_hint2_weight = self.fixed_hint_weight;
            self.fixed_hint_reg = hw;
            self.fixed_hint_weight = w;
        } else if w > self.fixed_hint2_weight
            || (w == self.fixed_hint2_weight && hw < self.fixed_hint2_reg)
        {
            self.fixed_hint2_reg = hw;
            self.fixed_hint2_weight = w;
        }
    }

    /// Idempotently propagates an indirect fixed-register hint along a copy edge (monotonic max,
    /// never inflating weights across repeated propagation iterations).
    #[inline]
    pub(super) fn propagate_fixed_hint(&mut self, hw: u8, w: u64) -> bool {
        if hw == NO_REG || w == 0 {
            return false;
        }
        if self.fixed_hint_reg == hw {
            if w > self.fixed_hint_weight {
                self.fixed_hint_weight = w;
                return true;
            }
            return false;
        }
        if self.fixed_hint2_reg == hw {
            if w > self.fixed_hint2_weight {
                self.fixed_hint2_weight = w;
                if self.fixed_hint2_weight > self.fixed_hint_weight
                    || (self.fixed_hint2_weight == self.fixed_hint_weight
                        && self.fixed_hint2_reg < self.fixed_hint_reg)
                {
                    core::mem::swap(&mut self.fixed_hint_reg, &mut self.fixed_hint2_reg);
                    core::mem::swap(&mut self.fixed_hint_weight, &mut self.fixed_hint2_weight);
                }
                return true;
            }
            return false;
        }
        if w > self.fixed_hint_weight || (w == self.fixed_hint_weight && hw < self.fixed_hint_reg) {
            self.fixed_hint2_reg = self.fixed_hint_reg;
            self.fixed_hint2_weight = self.fixed_hint_weight;
            self.fixed_hint_reg = hw;
            self.fixed_hint_weight = w;
            return true;
        }
        if w > self.fixed_hint2_weight
            || (w == self.fixed_hint2_weight && hw < self.fixed_hint2_reg)
        {
            self.fixed_hint2_reg = hw;
            self.fixed_hint2_weight = w;
            return true;
        }
        false
    }

    /// Length-normalized loop-weighted spill density with sublinear length damping:
    /// `weight * 1024 / ((live_len / 8).min(48) + 16)`.
    ///
    /// Caps the length penalty at 4x (`64 / 16`) so long-lived loop-carried counters and pointers
    /// spanning hundreds of instructions keep registers over low-use values while still preferring
    /// short high-density inner-loop temporaries.
    #[inline]
    pub(super) fn spill_density(self) -> u64 {
        let denom = u64::from(self.length_penalty) + 16;
        let numer = self.weight.saturating_mul(1024);
        (numer / denom).max(1)
    }

    #[inline]
    pub(super) fn spill_mem_size(self) -> MemSize {
        class_spill_size(self.class)
    }
}

#[inline]
const fn class_spill_size(class: VRegClass) -> MemSize {
    match class {
        VRegClass::Gpr32 | VRegClass::Gpr64 | VRegClass::Nzcv => MemSize::X64,
        VRegClass::Fp32 => MemSize::S32,
        VRegClass::Fp64 => MemSize::D64,
        VRegClass::Vec128 => MemSize::Q128,
    }
}

#[derive(Clone, Copy)]
struct CallSite {
    def_pt: u32,
    clobbers: CallClobbers,
    cold: bool,
}

/// A local restore cannot reach an exceptional successor. Only ordinary returning calls
/// qualify, and a malformed note chain must never be mistaken for an ordinary call.
fn can_save_around_call(func: &MFunc<'_>, orig: usize) -> bool {
    if !matches!(func.ops[orig], MOp::Bl | MOp::Blr { .. })
        || slice_at(&func.flags, orig, MInstFlags::NONE).contains(MInstFlags::TERMINATOR)
    {
        return false;
    }
    let mut head = slice_at(&func.note_idx, orig, NO_NOTE);
    for _ in 0..func.notes.len() {
        if head == NO_NOTE {
            return true;
        }
        let Some(note) = func.notes.get(to_idx(head)) else {
            return false;
        };
        if matches!(note.kind, MNoteKind::Unwind { .. }) {
            return false;
        }
        head = note.next;
    }
    head == NO_NOTE
}

/// Bucket inclusive segments by their final half-point. At point t, an explicit
/// busy bit conflicts with starts <= t, a call clobber only with starts < t.
/// Store the exclusive upper bound on conflicting starts for each bit. Calls
/// and busy bits arriving at the same point are processed in that order, so
/// bounds only increase. One sweep answers all queries, even for disjoint
/// ranges and heterogeneous IPRA masks.
fn exclude_physical(
    meta: &mut [VRegMeta],
    ranges: &[(u32, u32)],
    busy: &[u64],
    calls: &[CallSite],
    alloc: Alloc<'_>,
) -> Result<(), MRaError> {
    if calls.is_empty() && busy.iter().all(|&mask| mask == 0) {
        return Ok(());
    }
    let mut heads = Vec::with_capacity_in(busy.len(), alloc);
    heads.resize(busy.len(), NONE_U32);
    let mut links = Vec::with_capacity_in(ranges.len(), alloc);
    for (vi, &m) in meta.iter().enumerate() {
        let v = u32_of(vi).ok_or(MRaError::FunctionTooLarge)?;
        for &(start, end) in meta_ranges(ranges, m) {
            let head = heads.get_mut(to_idx(end)).ok_or(MRaError::FunctionTooLarge)?;
            let index = u32_of(links.len()).filter(|&i| i != NONE_U32).ok_or(MRaError::FunctionTooLarge)?;
            links.push((v, start, *head));
            *head = index;
        }
    }

    let mut through = [0u32; 64];
    let mut cold_through = [0u32; 16];
    let mut touched = 0u64;
    let mut last_call = 0;
    let mut sites = calls.iter().peekable();
    for (i, (&mask, &head)) in busy.iter().zip(heads.iter()).enumerate() {
        let point = u32_of(i).ok_or(MRaError::FunctionTooLarge)?;
        let mut clobbers = 0;
        if let Some(site) = sites.next_if(|site| site.def_pt == point) {
            last_call = point;
            clobbers = site.clobbers.clobbered.0;
            if site.cold {
                // Separate only X0..X15 call clobbers. Argument setup, live results,
                // and every explicit use/def still constrain the normal busy sweep.
                let mut bits = clobbers & 0xffff;
                touched |= bits;
                clobbers &= !bits;
                while bits != 0 {
                    cold_through[to_idx(bits.trailing_zeros())] = point;
                    bits &= bits - 1;
                }
            }
        }
        touched |= mask | clobbers;
        for (mut bits, limit) in [(clobbers, point), (mask, point + 1)] {
            while bits != 0 {
                through[to_idx(bits.trailing_zeros())] = limit;
                bits &= bits - 1;
            }
        }
        let mut link = head;
        while link != NONE_U32 {
            let (v, start, next) = links[to_idx(link)];
            link = next;
            let m = &mut meta[to_idx(v)];
            let bank = match m.bank {
                RegBank::Gpr => 0x7fff_ffff,
                RegBank::Fp => 0xffff_ffff_0000_0000,
            };
            let mut candidates = touched & bank & !m.forbidden_phys.0;
            while candidates != 0 {
                let bit = candidates.trailing_zeros();
                candidates &= candidates - 1;
                if start < through[to_idx(bit)]
                    || (bit < 16 && !m.has(VRegMeta::USED_IN_HOT) && start < cold_through[to_idx(bit)])
                {
                    m.forbidden_phys.0 |= 1u64 << bit;
                }
            }
            // AAPCS64 preserves D8..D15 only. A zero-mask call still
            // invalidates the high half of a Q register in that set.
            if start < last_call && m.class == VRegClass::Vec128 {
                m.forbidden_phys.0 |= u64::from(CALLEE_SAVED_FP_MASK) << 32;
            }
        }
    }
    Ok(())
}

// -----------------------------------------------------------------------------
// Exhaustive `MOp` Operand Introspection & Rewriting
// -----------------------------------------------------------------------------

/// Bit index in a 64-bit `RegSet` mask for an allocatable/trackable physical register.
#[inline]
const fn preg_bit(preg: PReg) -> Option<u8> {
    match preg {
        PReg::Gpr(r) if r <= 30 => Some(r),
        PReg::V(v) if v <= 31 => Some(32 + v),
        PReg::Gpr(_) | PReg::V(_) | PReg::Sp | PReg::Xzr | PReg::Nzcv => None,
    }
}

#[inline]
const fn preg_mask(preg: PReg) -> u64 {
    match preg_bit(preg) {
        Some(b) => 1u64 << b,
        None => 0,
    }
}

#[inline]
const fn is_call_op(op: &MOp, flags: MInstFlags) -> bool {
    matches!(*op, MOp::Bl | MOp::BExt | MOp::Blr { .. }) || flags.contains(MInstFlags::CALL)
}

#[inline]
fn is_sp_write(op: &MOp, copy_pairs: &[(MReg, MReg)]) -> bool {
    // Raw words describe physical effects in masks, outside visit_op_defs.
    if let MOp::RawWord { defs_gpr, .. } = *op {
        return defs_gpr & (1u32 << 31) != 0;
    }
    if let MOp::ParallelCopy { start, len } = *op {
        let start = to_idx(start);
        let end = start.saturating_add(usize::from(len));
        return subslice(copy_pairs, start, end).iter().any(|&(dst, src)| dst == MReg::SP && src != dst);
    }
    let mut writes = false;
    visit_op_defs(op, copy_pairs, |dst| writes |= dst == MReg::SP);
    writes
}

/// Visits every register operand READ by `op` (exhaustive over all `MOp` variants).
pub(super) fn visit_op_uses(op: &MOp, copy_pairs: &[(MReg, MReg)], mut f: impl FnMut(MReg)) {
    match *op {
        MOp::Mov { src: a, .. }
        | MOp::MovSp { src: a, .. }
        | MOp::AddImm { rn: a, .. }
        | MOp::SubImm { rn: a, .. }
        | MOp::LogicalImm { rn: a, .. }
        | MOp::Mvn { rm: a, .. }
        | MOp::Ubfm { rn: a, .. }
        | MOp::Sbfm { rn: a, .. }
        | MOp::Rbit { rn: a, .. }
        | MOp::Clz { rn: a, .. }
        | MOp::Rev { rn: a, .. }
        | MOp::CmpImm { rn: a, .. }
        | MOp::TstImm { rn: a, .. }
        | MOp::CcmpImm { rn: a, .. }
        | MOp::AddLo12 { rn: a, .. }
        | MOp::Blr { target: a }
        | MOp::Br { target: a }
        | MOp::Cbz { rt: a, .. }
        | MOp::Cbnz { rt: a, .. }
        | MOp::Tbz { rt: a, .. }
        | MOp::Tbnz { rt: a, .. }
        | MOp::Prfm { base: a, .. }
        | MOp::Ldar { base: a, .. }
        | MOp::Ldxr { base: a, .. } => f(a),
        MOp::Stlr { src: a, base: b, .. }
        | MOp::Crc32 { rn: a, rm: b, .. }
        | MOp::LseRmw { val: a, base: b, .. }
        | MOp::Stxr { src: a, base: b, .. } => {
            f(a);
            f(b);
        }
        MOp::LseCas { dst_expected, new_val, base, .. } => {
            f(dst_expected);
            f(new_val);
            f(base);
        }
        MOp::Sha256H { dst, rn, rm }
        | MOp::Sha256H2 { dst, rn, rm }
        | MOp::Sha256Su1 { dst, rn, rm } => {
            f(dst);
            f(rn);
            f(rm);
        }
        MOp::Sha256Su0 { dst, rn } => {
            f(dst);
            f(rn);
        }
        MOp::Bfxil { dst, rn, .. } => {
            f(dst);
            f(rn);
        }
        MOp::AddReg { rn: a, rm: b, .. }
        | MOp::SubReg { rn: a, rm: b, .. }
        | MOp::AddExt { rn: a, rm: b, .. }
        | MOp::SubExt { rn: a, rm: b, .. }
        | MOp::LogicalReg { rn: a, rm: b, .. }
        | MOp::ShiftVar { rn: a, rm: b, .. }
        | MOp::Extr { rn: a, rm: b, .. }
        | MOp::Mul { rn: a, rm: b, .. }
        | MOp::Umulh { rn: a, rm: b, .. }
        | MOp::Smulh { rn: a, rm: b, .. }
        | MOp::CarryAddSub { rn: a, rm: b, .. }
        | MOp::Udiv { rn: a, rm: b, .. }
        | MOp::Sdiv { rn: a, rm: b, .. }
        | MOp::Umin { rn: a, rm: b, .. }
        | MOp::Umax { rn: a, rm: b, .. }
        | MOp::Smin { rn: a, rm: b, .. }
        | MOp::Smax { rn: a, rm: b, .. }
        | MOp::CmpReg { rn: a, rm: b, .. }
        | MOp::TstReg { rn: a, rm: b, .. }
        | MOp::CcmpReg { rn: a, rm: b, .. }
        | MOp::Csel { rn: a, rm: b, .. }
        | MOp::Csinc { rn: a, rm: b, .. }
        | MOp::Csinv { rn: a, rm: b, .. }
        | MOp::Csneg { rn: a, rm: b, .. }
        | MOp::FpCmp { rn: a, rm: b, .. }
        | MOp::Fcsel { rn: a, rm: b, .. } => {
            f(a);
            f(b);
        }
        MOp::Madd { rn, rm, ra, .. } | MOp::Msub { rn, rm, ra, .. } => {
            f(rn);
            f(rm);
            f(ra);
        }
        MOp::Ldr { addr, .. } => match addr {
            AddrMode::BaseOff { base, .. }
            | AddrMode::PostIdx { base, .. }
            | AddrMode::PreIdx { base, .. } => f(base),
            AddrMode::ScaledIdx { base, idx, .. } | AddrMode::UxtwIdx { base, idx, .. } => {
                f(base);
                f(idx);
            }
        },
        MOp::Str { src, addr, .. } => {
            f(src);
            match addr {
                AddrMode::BaseOff { base, .. }
                | AddrMode::PostIdx { base, .. }
                | AddrMode::PreIdx { base, .. } => f(base),
                AddrMode::ScaledIdx { base, idx, .. } | AddrMode::UxtwIdx { base, idx, .. } => {
                    f(base);
                    f(idx);
                }
            }
        }
        MOp::Ldp { base, .. } => f(base),
        MOp::Stp { src0, src1, base, .. } => {
            f(src0);
            f(src1);
            f(base);
        }
        MOp::FpAlu { rn, rm, ra, .. } => {
            f(rn);
            if let Some(m) = rm {
                f(m);
            }
            if let Some(a) = ra {
                f(a);
            }
        }
        MOp::VecAlu { op: vec_op, dst, rn, rm, .. } => {
            if !matches!(vec_op, VecAluOp::Zero | VecAluOp::MoviImm { .. }) {
                if vec_op.is_rmw() {
                    f(dst);
                }
                f(rn);
                if let Some(m) = rm {
                    f(m);
                }
            }
        }
        MOp::ParallelCopy { start, len } => {
            let s = to_idx(start);
            let e = s.saturating_add(usize::from(len)).min(copy_pairs.len());
            for &(_, src) in subslice(copy_pairs, s, e) {
                f(src);
            }
        }
        MOp::MovImm { .. }
        | MOp::Adrp { .. }
        | MOp::AdrTable { .. }
        | MOp::Bl
        | MOp::BExt
        | MOp::B { .. }
        | MOp::BCond { .. }
        | MOp::Ret
        | MOp::Brk { .. }
        | MOp::Udf
        | MOp::Nop
        | MOp::RawWord { .. } => {}
    }
}

/// Visits every register operand WRITTEN by `op` (exhaustive over all `MOp` variants).
pub(super) fn visit_op_defs(op: &MOp, copy_pairs: &[(MReg, MReg)], mut f: impl FnMut(MReg)) {
    match *op {
        MOp::Mov { dst, .. }
        | MOp::MovImm { dst, .. }
        | MOp::MovSp { dst, .. }
        | MOp::AddImm { dst, .. }
        | MOp::SubImm { dst, .. }
        | MOp::AddReg { dst, .. }
        | MOp::SubReg { dst, .. }
        | MOp::AddExt { dst, .. }
        | MOp::SubExt { dst, .. }
        | MOp::LogicalImm { dst, .. }
        | MOp::LogicalReg { dst, .. }
        | MOp::Mvn { dst, .. }
        | MOp::ShiftVar { dst, .. }
        | MOp::Ubfm { dst, .. }
        | MOp::Sbfm { dst, .. }
        | MOp::Bfxil { dst, .. }
        | MOp::Extr { dst, .. }
        | MOp::Rbit { dst, .. }
        | MOp::Clz { dst, .. }
        | MOp::Rev { dst, .. }
        | MOp::Mul { dst, .. }
        | MOp::Madd { dst, .. }
        | MOp::Msub { dst, .. }
        | MOp::Umulh { dst, .. }
        | MOp::Smulh { dst, .. }
        | MOp::CarryAddSub { dst, .. }
        | MOp::Udiv { dst, .. }
        | MOp::Sdiv { dst, .. }
        | MOp::Umin { dst, .. }
        | MOp::Umax { dst, .. }
        | MOp::Smin { dst, .. }
        | MOp::Smax { dst, .. }
        | MOp::Csel { dst, .. }
        | MOp::Csinc { dst, .. }
        | MOp::Csinv { dst, .. }
        | MOp::Csneg { dst, .. }
        | MOp::FpAlu { dst, .. }
        | MOp::Fcsel { dst, .. }
        | MOp::VecAlu { dst, .. }
        | MOp::Adrp { dst }
        | MOp::AddLo12 { dst, .. }
        | MOp::AdrTable { dst, .. }
        | MOp::Crc32 { dst, .. }
        | MOp::Sha256H { dst, .. }
        | MOp::Sha256H2 { dst, .. }
        | MOp::Sha256Su0 { dst, .. }
        | MOp::Sha256Su1 { dst, .. }
        | MOp::Ldar { dst, .. }
        | MOp::LseRmw { dst, .. }
        | MOp::LseCas { dst_expected: dst, .. }
        | MOp::Ldxr { dst, .. }
        | MOp::Stxr { status: dst, .. } => f(dst),
        MOp::Ldr { dst, addr, .. } => {
            f(dst);
            if let AddrMode::PostIdx { base, .. } | AddrMode::PreIdx { base, .. } = addr {
                f(base);
            }
        }
        MOp::Str { addr, .. } => {
            if let AddrMode::PostIdx { base, .. } | AddrMode::PreIdx { base, .. } = addr {
                f(base);
            }
        }
        MOp::Ldp { dst0, dst1, base, post_idx, pre_idx, .. } => {
            f(dst0);
            f(dst1);
            if post_idx || pre_idx {
                f(base);
            }
        }
        MOp::Stp { base, post_idx, pre_idx, .. } => {
            if post_idx || pre_idx {
                f(base);
            }
        }
        MOp::ParallelCopy { start, len } => {
            let s = to_idx(start);
            let e = s.saturating_add(usize::from(len)).min(copy_pairs.len());
            for &(dst, _) in subslice(copy_pairs, s, e) {
                f(dst);
            }
        }
        MOp::CmpImm { .. }
        | MOp::CmpReg { .. }
        | MOp::TstImm { .. }
        | MOp::TstReg { .. }
        | MOp::CcmpImm { .. }
        | MOp::CcmpReg { .. }
        | MOp::FpCmp { .. }
        | MOp::Bl
        | MOp::BExt
        | MOp::Blr { .. }
        | MOp::Br { .. }
        | MOp::B { .. }
        | MOp::BCond { .. }
        | MOp::Cbz { .. }
        | MOp::Cbnz { .. }
        | MOp::Tbz { .. }
        | MOp::Tbnz { .. }
        | MOp::Ret
        | MOp::Brk { .. }
        | MOp::Prfm { .. }
        | MOp::Stlr { .. }
        | MOp::Udf
        | MOp::Nop
        | MOp::RawWord { .. } => {}
    }
}

/// Returns `(phys_uses_mask, phys_defs_mask)` for the explicit physical operands of `op`
/// (including `RawWord` bitmasks, excluding implicit call/ret conventions).
fn explicit_phys_masks(op: &MOp, copy_pairs: &[(MReg, MReg)]) -> (u64, u64) {
    if let MOp::RawWord { defs_gpr, uses_gpr, defs_fp, uses_fp, .. } = *op {
        let uses = u64::from(uses_gpr) | (u64::from(uses_fp) << 32);
        let defs = u64::from(defs_gpr) | (u64::from(defs_fp) << 32);
        return (uses, defs);
    }
    let mut uses: u64 = 0;
    let mut defs: u64 = 0;
    visit_op_uses(op, copy_pairs, |r| {
        if let MReg::P(p) = r {
            uses |= preg_mask(p);
        }
    });
    visit_op_defs(op, copy_pairs, |r| {
        if let MReg::P(p) = r {
            defs |= preg_mask(p);
        }
    });
    (uses, defs)
}

/// Returns `true` iff `op` is a pure, non-flag-clobbering rematerializable definition of `v`.
fn is_rematerializable_def(
    op: &MOp,
    flags: MInstFlags,
    v: VReg,
    used_in_hot: bool,
    sp_unchanged: bool,
) -> bool {
    // Duplicating a definition must never duplicate a call, trap, memory
    // effect, or other instruction whose position is observable.
    if flags.0 & !(MInstFlags::REMATERIALIZABLE.0 | MInstFlags::COLD.0) != 0 {
        return false;
    }
    let target = MReg::V(v);
    if let MOp::MovImm { dst, imm, wide } = *op {
        return dst == target && (!used_in_hot || mov_imm_inst_cost(imm, wide) <= 1);
    }
    if let MOp::VecAlu { op: VecAluOp::Zero | VecAluOp::MoviImm { .. }, dst, .. }
        | MOp::FpAlu { op: FpAluOp::MovFromGpr, dst, rn: MReg::P(PReg::Xzr), rm: None, ra: None, .. } = *op
    {
        return dst == target;
    }
    // A hint cannot make PC-relative definitions position independent.
    // Unrelocated ADRP reads its own page, and a new ADR site need not
    // be within reach of the jump table.
    sp_unchanged && matches!(*op,
        MOp::AddImm { dst, rn: MReg::P(PReg::Sp), sets_flags: false, .. }
        | MOp::SubImm { dst, rn: MReg::P(PReg::Sp), sets_flags: false, .. }
        | MOp::MovSp { dst, src: MReg::P(PReg::Sp) } if dst == target
    )
}

/// Discard the entire rewrite if either visitor encounters a missing assignment.
fn assign_virtuals(
    op: MOp,
    mut read: impl FnMut(VReg) -> Option<PReg>,
    mut write: impl FnMut(VReg) -> Option<PReg>,
) -> Result<MOp, MRaError> {
    let missing = core::cell::Cell::new(None);
    let assign = |v, reg| match reg {
        Some(p) => MReg::P(p),
        None => {
            missing.set(Some(v));
            MReg::V(v)
        }
    };
    let rewritten = remap_op_regs(op, |r| match r {
        MReg::P(_) => r,
        MReg::V(v) => assign(v, read(v)),
    }, |r, _| match r {
        MReg::P(_) => r,
        MReg::V(v) => assign(v, write(v)),
    });
    match missing.get() {
        Some(vreg) => Err(MRaError::UndefinedVReg { vreg }),
        None => Ok(rewritten),
    }
}

/// Rewrites every register operand of `op` using `map_use` (for read operands) and
/// `map_write(reg, is_rmw)` (for write-only operands when `is_rmw == false`, and read-modify-write
/// operands when `is_rmw == true`).
fn remap_op_regs(
    op: MOp,
    mut map_use: impl FnMut(MReg) -> MReg,
    mut map_write: impl FnMut(MReg, bool) -> MReg,
) -> MOp {
    match op {
        MOp::Mov { dst, src, wide } => MOp::Mov { dst: map_write(dst, false), src: map_use(src), wide },
        MOp::MovImm { dst, imm, wide } => MOp::MovImm { dst: map_write(dst, false), imm, wide },
        MOp::MovSp { dst, src } => MOp::MovSp { dst: map_write(dst, false), src: map_use(src) },
        MOp::AddImm { dst, rn, imm12, shift12, wide, sets_flags } => {
            MOp::AddImm { dst: map_write(dst, false), rn: map_use(rn), imm12, shift12, wide, sets_flags }
        }
        MOp::SubImm { dst, rn, imm12, shift12, wide, sets_flags } => {
            MOp::SubImm { dst: map_write(dst, false), rn: map_use(rn), imm12, shift12, wide, sets_flags }
        }
        MOp::AddReg { dst, rn, rm, shift, wide, sets_flags } => {
            MOp::AddReg { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), shift, wide, sets_flags }
        }
        MOp::SubReg { dst, rn, rm, shift, wide, sets_flags } => {
            MOp::SubReg { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), shift, wide, sets_flags }
        }
        MOp::AddExt { dst, rn, rm, ext, wide, sets_flags } => {
            MOp::AddExt { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), ext, wide, sets_flags }
        }
        MOp::SubExt { dst, rn, rm, ext, wide, sets_flags } => {
            MOp::SubExt { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), ext, wide, sets_flags }
        }
        MOp::LogicalImm { dst, rn, imm, kind, wide } => {
            MOp::LogicalImm { dst: map_write(dst, false), rn: map_use(rn), imm, kind, wide }
        }
        MOp::LogicalReg { dst, rn, rm, shift, invert_rm, kind, wide } => MOp::LogicalReg {
            dst: map_write(dst, false),
            rn: map_use(rn),
            rm: map_use(rm),
            shift,
            invert_rm,
            kind,
            wide,
        },
        MOp::Mvn { dst, rm, shift, wide } => MOp::Mvn { dst: map_write(dst, false), rm: map_use(rm), shift, wide },
        MOp::ShiftVar { dst, rn, rm, kind, wide } => {
            MOp::ShiftVar { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), kind, wide }
        }
        MOp::Ubfm { dst, rn, immr, imms, wide } => {
            MOp::Ubfm { dst: map_write(dst, false), rn: map_use(rn), immr, imms, wide }
        }
        MOp::Sbfm { dst, rn, immr, imms, wide } => {
            MOp::Sbfm { dst: map_write(dst, false), rn: map_use(rn), immr, imms, wide }
        }
        MOp::Bfxil { dst, rn, lsb, width, wide } => {
            MOp::Bfxil { dst: map_write(dst, true), rn: map_use(rn), lsb, width, wide }
        }
        MOp::Extr { dst, rn, rm, lsb, wide } => {
            MOp::Extr { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), lsb, wide }
        }
        MOp::Rbit { dst, rn, wide } => MOp::Rbit { dst: map_write(dst, false), rn: map_use(rn), wide },
        MOp::Clz { dst, rn, wide } => MOp::Clz { dst: map_write(dst, false), rn: map_use(rn), wide },
        MOp::Rev { dst, rn, wide } => MOp::Rev { dst: map_write(dst, false), rn: map_use(rn), wide },
        MOp::Mul { dst, rn, rm, wide } => {
            MOp::Mul { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), wide }
        }
        MOp::Madd { dst, rn, rm, ra, wide } => {
            MOp::Madd { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), ra: map_use(ra), wide }
        }
        MOp::Msub { dst, rn, rm, ra, wide } => {
            MOp::Msub { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), ra: map_use(ra), wide }
        }
        MOp::Umulh { dst, rn, rm } => MOp::Umulh { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm) },
        MOp::Smulh { dst, rn, rm } => MOp::Smulh { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm) },
        MOp::CarryAddSub { dst, rn, rm, is_sub, sets_flags } => MOp::CarryAddSub {
            dst: map_write(dst, false),
            rn: map_use(rn),
            rm: map_use(rm),
            is_sub,
            sets_flags,
        },
        MOp::Udiv { dst, rn, rm, wide } => {
            MOp::Udiv { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), wide }
        }
        MOp::Sdiv { dst, rn, rm, wide } => {
            MOp::Sdiv { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), wide }
        }
        MOp::Umin { dst, rn, rm, wide } => {
            MOp::Umin { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), wide }
        }
        MOp::Umax { dst, rn, rm, wide } => {
            MOp::Umax { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), wide }
        }
        MOp::Smin { dst, rn, rm, wide } => {
            MOp::Smin { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), wide }
        }
        MOp::Smax { dst, rn, rm, wide } => {
            MOp::Smax { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), wide }
        }
        MOp::CmpImm { rn, imm12, shift12, wide } => {
            MOp::CmpImm { rn: map_use(rn), imm12, shift12, wide }
        }
        MOp::CmpReg { rn, rm, shift, wide } => {
            MOp::CmpReg { rn: map_use(rn), rm: map_use(rm), shift, wide }
        }
        MOp::TstImm { rn, imm, wide } => MOp::TstImm { rn: map_use(rn), imm, wide },
        MOp::TstReg { rn, rm, wide } => MOp::TstReg { rn: map_use(rn), rm: map_use(rm), wide },
        MOp::CcmpImm { rn, imm5, nzcv, cond, wide } => {
            MOp::CcmpImm { rn: map_use(rn), imm5, nzcv, cond, wide }
        }
        MOp::CcmpReg { rn, rm, nzcv, cond, wide } => {
            MOp::CcmpReg { rn: map_use(rn), rm: map_use(rm), nzcv, cond, wide }
        }
        MOp::Csel { dst, rn, rm, cond, wide } => {
            MOp::Csel { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), cond, wide }
        }
        MOp::Csinc { dst, rn, rm, cond, wide } => {
            MOp::Csinc { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), cond, wide }
        }
        MOp::Csinv { dst, rn, rm, cond, wide } => {
            MOp::Csinv { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), cond, wide }
        }
        MOp::Csneg { dst, rn, rm, cond, wide } => {
            MOp::Csneg { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), cond, wide }
        }
        MOp::Ldr { dst, addr, size, signed } => {
            let new_addr = match addr {
                AddrMode::BaseOff { base, off } => AddrMode::BaseOff { base: map_use(base), off },
                AddrMode::ScaledIdx { base, idx, shift } => {
                    AddrMode::ScaledIdx { base: map_use(base), idx: map_use(idx), shift }
                }
                AddrMode::UxtwIdx { base, idx, shift } => {
                    AddrMode::UxtwIdx { base: map_use(base), idx: map_use(idx), shift }
                }
                AddrMode::PostIdx { base, off } => AddrMode::PostIdx { base: map_write(base, true), off },
                AddrMode::PreIdx { base, off } => AddrMode::PreIdx { base: map_write(base, true), off },
            };
            MOp::Ldr { dst: map_write(dst, false), addr: new_addr, size, signed }
        }
        MOp::Str { src, addr, size } => {
            let new_src = map_use(src);
            let new_addr = match addr {
                AddrMode::BaseOff { base, off } => AddrMode::BaseOff { base: map_use(base), off },
                AddrMode::ScaledIdx { base, idx, shift } => {
                    AddrMode::ScaledIdx { base: map_use(base), idx: map_use(idx), shift }
                }
                AddrMode::UxtwIdx { base, idx, shift } => {
                    AddrMode::UxtwIdx { base: map_use(base), idx: map_use(idx), shift }
                }
                AddrMode::PostIdx { base, off } => AddrMode::PostIdx { base: map_write(base, true), off },
                AddrMode::PreIdx { base, off } => AddrMode::PreIdx { base: map_write(base, true), off },
            };
            MOp::Str { src: new_src, addr: new_addr, size }
        }
        MOp::Ldp { dst0, dst1, base, off, size, post_idx, pre_idx } => {
            let new_base = if post_idx || pre_idx { map_write(base, true) } else { map_use(base) };
            MOp::Ldp {
                dst0: map_write(dst0, false),
                dst1: map_write(dst1, false),
                base: new_base,
                off,
                size,
                post_idx,
                pre_idx,
            }
        }
        MOp::Stp { src0, src1, base, off, size, post_idx, pre_idx } => {
            let new_src0 = map_use(src0);
            let new_src1 = map_use(src1);
            let new_base = if post_idx || pre_idx { map_write(base, true) } else { map_use(base) };
            MOp::Stp { src0: new_src0, src1: new_src1, base: new_base, off, size, post_idx, pre_idx }
        }
        MOp::FpAlu { op: fp_op, dst, rn, rm, ra, double } => MOp::FpAlu {
            op: fp_op,
            dst: map_write(dst, false),
            rn: map_use(rn),
            rm: rm.map(&mut map_use),
            ra: ra.map(&mut map_use),
            double,
        },
        MOp::FpCmp { rn, rm, double } => MOp::FpCmp { rn: map_use(rn), rm: map_use(rm), double },
        MOp::Fcsel { dst, rn, rm, cond, double } => {
            MOp::Fcsel { dst: map_write(dst, false), rn: map_use(rn), rm: map_use(rm), cond, double }
        }
        MOp::VecAlu { op: vec_op, dst, rn, rm, elem_size } => {
            if matches!(vec_op, VecAluOp::Zero | VecAluOp::MoviImm { .. }) {
                MOp::VecAlu { op: vec_op, dst: map_write(dst, false), rn: MReg::vec(0), rm: None, elem_size }
            } else {
                let new_dst = map_write(dst, vec_op.is_rmw());
                MOp::VecAlu {
                    op: vec_op,
                    dst: new_dst,
                    rn: map_use(rn),
                    rm: rm.map(&mut map_use),
                    elem_size,
                }
            }
        }
        MOp::Adrp { dst } => MOp::Adrp { dst: map_write(dst, false) },
        MOp::AddLo12 { dst, rn } => MOp::AddLo12 { dst: map_write(dst, false), rn: map_use(rn) },
        MOp::AdrTable { dst, table_id } => MOp::AdrTable { dst: map_write(dst, false), table_id },
        MOp::Blr { target } => MOp::Blr { target: map_use(target) },
        MOp::Br { target } => MOp::Br { target: map_use(target) },
        MOp::Cbz { rt, target, wide } => MOp::Cbz { rt: map_use(rt), target, wide },
        MOp::Cbnz { rt, target, wide } => MOp::Cbnz { rt: map_use(rt), target, wide },
        MOp::Tbz { rt, bit, target } => MOp::Tbz { rt: map_use(rt), bit, target },
        MOp::Tbnz { rt, bit, target } => MOp::Tbnz { rt: map_use(rt), bit, target },
        MOp::Prfm { base, imm12 } => MOp::Prfm { base: map_use(base), imm12 },
        MOp::Crc32 { dst, rn, rm, castagnoli, size } => MOp::Crc32 {
            dst: map_write(dst, false),
            rn: map_use(rn),
            rm: map_use(rm),
            castagnoli,
            size,
        },
        MOp::Sha256H { dst, rn, rm } => MOp::Sha256H {
            dst: map_write(dst, true),
            rn: map_use(rn),
            rm: map_use(rm),
        },
        MOp::Sha256H2 { dst, rn, rm } => MOp::Sha256H2 {
            dst: map_write(dst, true),
            rn: map_use(rn),
            rm: map_use(rm),
        },
        MOp::Sha256Su0 { dst, rn } => MOp::Sha256Su0 {
            dst: map_write(dst, true),
            rn: map_use(rn),
        },
        MOp::Sha256Su1 { dst, rn, rm } => MOp::Sha256Su1 {
            dst: map_write(dst, true),
            rn: map_use(rn),
            rm: map_use(rm),
        },
        MOp::Ldar { dst, base, size } => MOp::Ldar { dst: map_write(dst, false), base: map_use(base), size },
        MOp::Stlr { src, base, size } => MOp::Stlr { src: map_use(src), base: map_use(base), size },
        MOp::LseRmw { op, dst, val, base, size, acq, rel } => MOp::LseRmw {
            op,
            dst: map_write(dst, false),
            val: map_use(val),
            base: map_use(base),
            size,
            acq,
            rel,
        },
        MOp::LseCas { dst_expected, new_val, base, size, acq, rel } => MOp::LseCas {
            dst_expected: map_write(dst_expected, true),
            new_val: map_use(new_val),
            base: map_use(base),
            size,
            acq,
            rel,
        },
        MOp::Ldxr { dst, base, size, acq } => MOp::Ldxr {
            dst: map_write(dst, false),
            base: map_use(base),
            size,
            acq,
        },
        MOp::Stxr { status, src, base, size, rel } => MOp::Stxr {
            status: map_write(status, false),
            src: map_use(src),
            base: map_use(base),
            size,
            rel,
        },
        other @ (MOp::Bl
        | MOp::BExt
        | MOp::B { .. }
        | MOp::BCond { .. }
        | MOp::Ret
        | MOp::Brk { .. }
        | MOp::Udf
        | MOp::Nop
        | MOp::ParallelCopy { .. }
        | MOp::RawWord { .. }) => other,
    }
}

// -----------------------------------------------------------------------------
// Sparse Liveness & Disjoint-Range Helpers
// -----------------------------------------------------------------------------

#[inline]
/// Builds a compact CSR `(offsets, data)` from `(key, value)` pairs for `key in 0..n_keys`.
fn build_u32_csr<'a>(
    n_keys: usize,
    pairs: &[(u32, u32)],
    alloc: Alloc<'a>,
) -> Result<(Vec<u32, Alloc<'a>>, Vec<u32, Alloc<'a>>), MRaError> {
    let mut off = Vec::new_in(alloc);
    off.resize(n_keys.checked_add(1).ok_or(MRaError::FunctionTooLarge)?, 0u32);
    for &(k, _) in pairs {
        let i = to_idx(k);
        if i >= n_keys {
            return Err(MRaError::FunctionTooLarge);
        }
        off[i] = off[i].checked_add(1).ok_or(MRaError::FunctionTooLarge)?;
    }
    let mut running = 0u32;
    for slot in off.iter_mut() {
        running = running.checked_add(*slot).ok_or(MRaError::FunctionTooLarge)?;
        *slot = running;
    }
    // Reverse insertion preserves row order and turns each end into its start.
    let mut data = Vec::new_in(alloc);
    data.resize(to_idx(running), 0u32);
    for &(k, v) in pairs.iter().rev() {
        let i = to_idx(k);
        off[i] -= 1;
        data[to_idx(off[i])] = v;
    }
    Ok((off, data))
}

/// Compact outputs of sparse per-global-`VReg` backward CFG BFS liveness.
struct SparseVRegLiveness<'a> {
    /// Globals whose walks hit the bank limit. Their partial ranges are never
    /// eligible for register assignment or range-dependent rematerialization.
    forced_spill: Vec<bool, Alloc<'a>>,
    /// Per-block CSR of `VReg` IDs (`v.0`) that are BOTH `live_out[b]` AND defined in `b`
    /// (non-empty blocks only). Total entries are bounded by `global_defs.len() <= O(n_insts)`.
    def_lo_off: Vec<u32, Alloc<'a>>,
    def_lo_vregs: Vec<u32, Alloc<'a>>,
    /// Per-global-`VReg` (`g in 0..n_global_vregs`) CSR of sorted, coalesced half-point spans
    /// `[blk_start_pt, blk_end_pt]` for non-empty pass-through `live_out` blocks (no defs of `g`).
    pass_through_off: Vec<u32, Alloc<'a>>,
    pass_through_ranges: Vec<(u32, u32), Alloc<'a>>,
    /// Per-global-`VReg` flag: the walk encountered a hot live-in or live-out.
    /// A stopped walk may not have visited every hot block.
    /// Empty when `block_is_hot` is empty (`!has_hot_cold_weights`).
    vreg_crosses_hot: Vec<bool, Alloc<'a>>,
}

/// Drain a marked live-in frontier without materializing live ranges. Only a
/// predecessor's definition stops propagation. A definition in the use block
/// itself may come after the use, including on the first trip through a loop.
#[expect(clippy::too_many_arguments, reason = "shares the allocator's stamped liveness scratch")]
fn validate_live_ins(
    func: &MFunc<'_>,
    entry: MBlock,
    vreg: VReg,
    epoch: u32,
    def_epoch: &[u32],
    live_in_epoch: &mut [u32],
    stack: &mut Vec<MBlock, Alloc<'_>>,
    in_order: impl Fn(usize) -> bool,
) -> Result<(), MRaError> {
    while let Some(blk) = stack.pop() {
        if blk == entry {
            return Err(MRaError::UndefinedVReg { vreg });
        }
        for &pred in func.block_preds(blk) {
            let pb = to_idx(pred.0);
            if pb < live_in_epoch.len()
                && in_order(pb)
                && def_epoch[pb] != epoch
                && live_in_epoch[pb] != epoch
            {
                live_in_epoch[pb] = epoch;
                stack.push(pred);
            }
        }
    }
    Ok(())
}

/// Compute exact liveness for register candidates, including multi-def edge
/// copies and irreducible loops. Global IDs follow first upward use. Each
/// block expands at most 2K candidate walks per bank. Beyond that budget,
/// finish only the definition check, visiting each block at most once per
/// spilled global without recording further live ranges. Never refund earlier
/// expansions, which could otherwise retrace a long prefix.
/// The differential test passes no budget to inspect every liveness fact.
///
/// `observe_live(g, blk_id, is_live_out)` is invoked once per newly discovered `(g, blk_id)` live-in
/// (`false`) or live-out (`true`) fact; production callers pass a no-op closure.
#[expect(clippy::too_many_arguments, reason = "internal sparse liveness kernel taking pre-linearized slices")]
fn compute_sparse_vreg_liveness_with<'a>(
    func: &MFunc<'_>,
    block_lin_range: &[(u32, u32)],
    block_ord_pos: &[u32],
    preorder: &[MBlock],
    block_is_hot: &[bool],
    global_to_vreg: &[u32],
    upward_uses: &[(u32, u32)],
    global_defs: &[(u32, u32)],
    budget: Option<(&[VRegMeta], &RegPools)>,
    alloc: Alloc<'a>,
    mut observe_live: impl FnMut(u32, u32, bool),
) -> Result<SparseVRegLiveness<'a>, MRaError> {
    let n_blocks = func.block_insts.len();
    let n_global = global_to_vreg.len();
    if n_global == 0 {
        return Ok(SparseVRegLiveness {
            forced_spill: Vec::new_in(alloc),
            def_lo_off: Vec::new_in(alloc),
            def_lo_vregs: Vec::new_in(alloc),
            pass_through_off: Vec::new_in(alloc),
            pass_through_ranges: Vec::new_in(alloc),
            vreg_crosses_hot: Vec::new_in(alloc),
        });
    }
    if u32_of(n_global.saturating_add(1)).is_none() {
        return Err(MRaError::FunctionTooLarge);
    }

    let (use_off, use_blocks) = build_u32_csr(n_global, upward_uses, alloc)?;
    let (def_off, def_blocks) = build_u32_csr(n_global, global_defs, alloc)?;

    // Reusable `O(n_blocks)` epoch scratch (zero per-vreg heap allocations).
    let mut def_epoch: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(n_blocks, alloc);
    let mut live_in_epoch: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(n_blocks, alloc);
    let mut live_out_epoch: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(n_blocks, alloc);
    for _ in 0..n_blocks {
        def_epoch.push(0);
        live_in_epoch.push(0);
        live_out_epoch.push(0);
    }
    let mut bfs_stack: Vec<MBlock, Alloc<'a>> = Vec::with_capacity_in(n_blocks, alloc);
    let mut expansions = Vec::new_in(alloc);
    expansions.resize(n_blocks, [0u8; 2]);
    let mut forced_spill = Vec::new_in(alloc);
    forced_spill.resize(n_global, false);
    let mut pass_blocks = Vec::new_in(alloc);

    let mut def_and_live_out_pairs: Vec<(u32, u32), Alloc<'a>> =
        Vec::with_capacity_in(n_global, alloc);

    let track_hot = !block_is_hot.is_empty();
    let mut vreg_crosses_hot: Vec<bool, Alloc<'a>> = Vec::new_in(alloc);
    if track_hot {
        vreg_crosses_hot.reserve(n_global);
        for _ in 0..n_global {
            vreg_crosses_hot.push(false);
        }
    }

    let entry = func.block_order.first().copied();
    for g in 0..n_global {
        let g_u32 = u32_of(g).ok_or(MRaError::FunctionTooLarge)?;
        let epoch = g_u32.checked_add(1).ok_or(MRaError::FunctionTooLarge)?;
        let v_u32 = slice_at(global_to_vreg, g, NONE_U32);
        let limit = if let Some((meta, pools)) = budget {
            let bank = meta.get(to_idx(v_u32)).ok_or(MRaError::FunctionTooLarge)?.bank;
            let k = pools.scratch_slice(bank).len() + pools.callee_slice(bank).len();
            // Keep one extra bank of candidates until we know cold exits,
            // rematerialization costs and precise call exclusions. The
            // pressure sweep reduces the surviving candidates to K.
            Some((usize::from(bank == RegBank::Fp), 2 * k))
        } else {
            None
        };

        let ds = to_idx(slice_at(&def_off, g, 0));
        let de = to_idx(slice_at(&def_off, g + 1, 0));
        for &db in subslice(&def_blocks, ds, de) {
            slice_set(&mut def_epoch, to_idx(db), epoch);
        }

        let mut crosses_hot = false;
        let us = to_idx(slice_at(&use_off, g, 0));
        let ue = to_idx(slice_at(&use_off, g + 1, 0));
        for &ub in subslice(&use_blocks, us, ue) {
            let bi = to_idx(ub);
            if bi < n_blocks
                && slice_at(block_ord_pos, bi, NONE_U32) != NONE_U32
                && slice_at(&live_in_epoch, bi, 0) != epoch
            {
                slice_set(&mut live_in_epoch, bi, epoch);
                observe_live(g_u32, ub, false);
                if track_hot && slice_at(block_is_hot, bi, false) {
                    crosses_hot = true;
                }
                bfs_stack.push(MBlock(ub));
            }
        }

        let pass_start = pass_blocks.len();
        let def_start = def_and_live_out_pairs.len();
        // Charge candidate expansion before reading any incoming edges.
        while let Some(blk) = bfs_stack.pop() {
            if let Some((bank, credits)) = limit {
                let count = &mut expansions[to_idx(blk.0)][bank];
                if usize::from(*count) == credits {
                    forced_spill[g] = true;
                    // Local ranges still describe every explicit operand.
                    // Discard incomplete propagation before transposition.
                    pass_blocks.truncate(pass_start);
                    def_and_live_out_pairs.truncate(def_start);
                    // Keep the unexpanded frontier, including this block, for
                    // the definition check. Already expanded blocks stay marked.
                    bfs_stack.push(blk);
                    break;
                }
                // Each bank has at most 32 architectural registers (2K <= 64).
                *count += 1;
            }
            for &pred in func.block_preds(blk) {
                let pb = to_idx(pred.0);
                if pb >= n_blocks || slice_at(block_ord_pos, pb, NONE_U32) == NONE_U32 {
                    continue;
                }
                if slice_at(&live_out_epoch, pb, 0) != epoch {
                    slice_set(&mut live_out_epoch, pb, epoch);
                    observe_live(g_u32, pred.0, true);
                    if track_hot && slice_at(block_is_hot, pb, false) {
                        crosses_hot = true;
                    }
                    let (ls, le) = slice_at(block_lin_range, pb, (0, 0));
                    if ls < le {
                        if slice_at(&def_epoch, pb, 0) == epoch {
                            if v_u32 != NONE_U32 {
                                def_and_live_out_pairs.push((pred.0, v_u32));
                            }
                        } else {
                            pass_blocks.push((pred.0, g_u32));
                        }
                    }
                }
                if slice_at(&def_epoch, pb, 0) != epoch
                    && slice_at(&live_in_epoch, pb, 0) != epoch
                {
                    slice_set(&mut live_in_epoch, pb, epoch);
                    observe_live(g_u32, pred.0, false);
                    if track_hot && slice_at(block_is_hot, pb, false) {
                        crosses_hot = true;
                    }
                    bfs_stack.push(pred);
                }
            }
        }

        // Machine entry arguments arrive in physical registers. An upward
        // use reaching entry lacks a definition on at least one path, even
        // if a backedge or another branch defines the same virtual register.
        // Entry may have already been popped before the budget ran out.
        if budget.is_some() && entry.is_some_and(|b| live_in_epoch[to_idx(b.0)] == epoch) {
            return Err(MRaError::UndefinedVReg { vreg: VReg(v_u32) });
        }
        if forced_spill[g] {
            let root = entry.ok_or(MRaError::UndefinedVReg { vreg: VReg(v_u32) })?;
            validate_live_ins(
                func,
                root,
                VReg(v_u32),
                epoch,
                &def_epoch,
                &mut live_in_epoch,
                &mut bfs_stack,
                |b| block_ord_pos[b] != NONE_U32,
            )?;
        }
        if track_hot && crosses_hot {
            slice_set(&mut vreg_crosses_hot, g, true);
        }
    }

    // Bucket by block, then transpose in linearization order. Stable CSR insertion
    // gives each global a sorted row without comparison sorting its segments.
    let (by_block, globals) = build_u32_csr(n_blocks, &pass_blocks, alloc)?;
    pass_blocks.clear();
    for &blk in preorder {
        let b = to_idx(blk.0);
        for &g in subslice(&globals, to_idx(by_block[b]), to_idx(by_block[b + 1])) {
            pass_blocks.push((g, blk.0));
        }
    }
    drop(by_block);
    drop(globals);
    let (mut pass_through_off, blocks) = build_u32_csr(n_global, &pass_blocks, alloc)?;
    pass_blocks.clear();
    for g in 0..n_global {
        let start = to_idx(pass_through_off[g]);
        let end = to_idx(pass_through_off[g + 1]);
        pass_through_off[g] = u32_of(pass_blocks.len()).ok_or(MRaError::FunctionTooLarge)?;
        let mut span: Option<(u32, u32)> = None;
        for &b in subslice(&blocks, start, end) {
            let (ls, le) = block_lin_range[to_idx(b)];
            let lo = ls * 2;
            let hi = le * 2 - 1;
            if let Some((first, last)) = span {
                if last + 1 == lo {
                    span = Some((first, hi));
                    continue;
                }
                pass_blocks.push((first, last));
            }
            span = Some((lo, hi));
        }
        if let Some(range) = span {
            pass_blocks.push(range);
        }
    }
    pass_through_off[n_global] = u32_of(pass_blocks.len()).ok_or(MRaError::FunctionTooLarge)?;
    let (def_lo_off, def_lo_vregs) = build_u32_csr(n_blocks, &def_and_live_out_pairs, alloc)?;

    Ok(SparseVRegLiveness {
        forced_spill,
        def_lo_off,
        def_lo_vregs,
        pass_through_off,
        pass_through_ranges: pass_blocks,
        vreg_crosses_hot,
    })
}

/// Seeds, uses and dead defs arrive in reverse half-point order. Shortening a
/// definition changes only the start, so no insert can extend past the head's
/// end or bridge a gap to its successor.
fn range_list_add(
    head: &mut u32,
    nodes: &mut Vec<RangeNode, Alloc<'_>>,
    s: u32,
    e: u32,
) {
    if let Some(front) = nodes.get_mut(to_idx(*head)) {
        debug_assert!(e <= front.end);
        if e.saturating_add(1) >= front.start {
            front.start = front.start.min(s);
            return;
        }
    }
    let idx = u32_of(nodes.len()).unwrap_or(NONE_U32);
    nodes.push(RangeNode { start: s, end: e, next: *head });
    *head = idx;
}

/// Shortens the front of `*head` to `def_pt` when covered by `block_start`, or inserts `[def_pt, def_pt]`
/// for a dead definition.
fn range_list_shorten_def(
    head: &mut u32,
    nodes: &mut Vec<RangeNode, Alloc<'_>>,
    block_start: u32,
    def_pt: u32,
) {
    if let Some(h_node) = nodes.get_mut(to_idx(*head)) {
        if h_node.start == block_start && def_pt <= h_node.end {
            h_node.start = def_pt;
            return;
        }
        if h_node.start <= def_pt && def_pt <= h_node.end {
            return;
        }
    }
    range_list_add(head, nodes, def_pt, def_pt);
}

#[inline]
pub(super) fn meta_ranges(vreg_ranges: &[(u32, u32)], meta: VRegMeta) -> &[(u32, u32)] {
    let s = to_idx(meta.range_start_idx);
    let e = to_idx(meta.range_start_idx.saturating_add(meta.range_len));
    subslice(vreg_ranges, s, e)
}

/// Spill-slot bump allocator (16-byte aligned base, 8B scalar / 16B `Vec128` slots).
pub(super) struct SpillSlots {
    base_off: u32,
    cur_rel_off: u32,
    count: u32,
}

impl SpillSlots {
    #[inline]
    const fn new(base_off: u32) -> Self {
        Self { base_off, cur_rel_off: 0, count: 0 }
    }

    pub(super) fn alloc_slot(&mut self, size: MemSize) -> Result<u32, MRaError> {
        let align = if matches!(size, MemSize::Q128) { 16u32 } else { 8u32 };
        let slot_bytes = align;
        let rel = align_up(self.cur_rel_off, align)
            .ok_or(MRaError::InvalidSpillOffset { off: u32::MAX })?;
        let abs_off = self
            .base_off
            .checked_add(rel)
            .ok_or(MRaError::InvalidSpillOffset { off: u32::MAX })?;
        let next_rel = rel
            .checked_add(slot_bytes)
            .ok_or(MRaError::InvalidSpillOffset { off: abs_off })?;
        // The aligned frame end must fit too, even when the slot starts
        // below the offset limit. Reject before committing the allocation.
        align_up(next_rel, 16)
            .and_then(|bytes| self.base_off.checked_add(bytes))
            .ok_or(MRaError::InvalidSpillOffset { off: abs_off })?;
        self.cur_rel_off = next_rel;
        self.count = self.count.saturating_add(1);
        Ok(abs_off)
    }

    #[inline]
    fn total_bytes_aligned16(&self) -> Result<u32, MRaError> {
        align_up(self.cur_rel_off, 16)
            .ok_or(MRaError::InvalidSpillOffset { off: self.cur_rel_off })
    }
}

// -----------------------------------------------------------------------------
// Rewrite Builder & Spill / Remat / ParallelCopy Emission Helpers
// -----------------------------------------------------------------------------

/// Bit-packed per-spill-slot access flags for [`RewriteOut`] soundness verification.
#[derive(Clone, Copy)]
struct SpillFlags(u8);

impl SpillFlags {
    const NONE: Self = Self(0);
    const READ: u8 = 1 << 0;
    const WRITTEN: u8 = 1 << 1;

    #[inline]
    const fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }

    #[inline]
    fn set(&mut self, bit: u8) {
        self.0 |= bit;
    }
}

/// Accumulate final physical definitions at emission, after removing identity moves.
#[derive(Default)]
struct RegWrites {
    gprs: u32,
    fps: u32,
    writes_sp: bool,
}

impl RegWrites {
    #[inline]
    fn record(&mut self, op: &MOp) {
        if let MOp::RawWord { defs_gpr, defs_fp, .. } = *op {
            self.gprs |= defs_gpr;
            self.fps |= defs_fp;
            self.writes_sp |= is_sp_write(op, &[]);
        } else {
            visit_op_defs(op, &[], |r| match r {
                MReg::SP => self.writes_sp = true,
                MReg::P(PReg::Gpr(g)) if g <= 30 => self.gprs |= 1u32 << g,
                MReg::P(PReg::V(v)) if v <= 31 => self.fps |= 1u32 << v,
                MReg::P(_) | MReg::V(_) => {}
            });
        }
    }

    /// Both selectors reserve outgoing arguments in the frame. Dynamic allocation
    /// uses X28. Direct selection can still restore a saved SP in a fixed frame,
    /// so check its sources before rewriting away the virtual definitions.
    fn check_sp_base(
        &self,
        func: &MFunc<'_>,
        opts: MRaOpts<'_>,
        spills: &SpillSlots,
        alloc: Alloc<'_>,
    ) -> Result<(), MRaError> {
        if !self.writes_sp || opts.spill_base_reg != PReg::Sp || spills.count == 0 {
            return Ok(());
        }
        let invalid = MRaError::ClobberedSpillBase { reg: PReg::Sp };
        let mut pending = Vec::new_in(alloc);
        let mut sources = Vec::new_in(alloc);
        for &block in func.block_order.iter() {
            for i in func.block_inst_range(block) {
                let op = func.ops.get(i).ok_or(MRaError::FunctionTooLarge)?;
                if is_sp_write(op, &func.copy_pairs) {
                    if let MOp::MovSp { dst: MReg::SP, src: MReg::V(saved) } = *op {
                        pending.push(saved.0);
                    } else if !is_redundant_self_move(*op) {
                        return Err(invalid);
                    }
                } else if let MOp::Mov { dst: MReg::V(dst), src: MReg::V(src), wide: true } = *op {
                    sources.push((dst.0, src.0));
                } else if let MOp::ParallelCopy { start, len } = *op {
                    let inst = MInst(u32_of(i).ok_or(MRaError::FunctionTooLarge)?);
                    for &(dst, src) in parallel_copy_pairs(&func.copy_pairs, start, len, inst)? {
                        if let MReg::V(v) = dst {
                            let from = match src {
                                MReg::V(s) => s.0,
                                MReg::P(_) => NONE_U32,
                            };
                            sources.push((v.0, from));
                        }
                    }
                } else if !matches!(*op, MOp::MovSp { src: MReg::SP, .. }) {
                    // Only StackSave ends a chain of copies successfully.
                    visit_op_defs(op, &func.copy_pairs, |dst| {
                        if let MReg::V(v) = dst {
                            sources.push((v.0, NONE_U32));
                        }
                    });
                }
            }
        }
        // Definite assignment already excludes unseeded cycles on reachable
        // paths. Follow every copy input once. A non-save producer (NONE_U32)
        // or a truncating register class invalidates the fixed-base invariant.
        let n = func.vreg_class.len();
        let (off, inputs) = build_u32_csr(n, &sources, alloc)?;
        let mut seen = Vec::new_in(alloc);
        seen.resize(n, false);
        while let Some(v) = pending.pop() {
            let i = to_idx(v);
            if func.vreg_class.get(i) != Some(&VRegClass::Gpr64) {
                return Err(invalid);
            }
            if !seen[i] {
                seen[i] = true;
                pending.extend_from_slice(&inputs[to_idx(off[i])..to_idx(off[i + 1])]);
            }
        }
        Ok(())
    }

    fn finish(
        self,
        func: &MFunc<'_>,
        opts: MRaOpts<'_>,
        has_calls: bool,
        call_mask: RegSet,
        spills: &SpillSlots,
        stats: MRaStats,
    ) -> Result<MRaOut, MRaError> {
        // The pool option only controls virtual assignments. An explicit
        // physical write to LR in a leaf still needs a save and restore.
        let callee = if !has_calls {
            CALLEE_SAVED_GPR_LEAF_LR_MASK
        } else {
            CALLEE_SAVED_GPR_MASK
        };
        let body = RegSet(u64::from(self.gprs) | (u64::from(self.fps) << 32));
        let clobbered = if has_calls { body.union(call_mask).with(Reg(30)) } else { body };
        let spill_bytes = spills.total_bytes_aligned16()?;
        // SP is outside the allocatable masks. Raw words and custom calls may
        // still declare bit 31, unlike a proven restore in check_sp_base.
        let base_mask = if opts.spill_base_reg == PReg::Sp {
            1u64 << 31
        } else {
            preg_mask(opts.spill_base_reg)
        };
        if spill_bytes != 0 && clobbered.0 & base_mask != 0 {
            return Err(MRaError::ClobberedSpillBase { reg: opts.spill_base_reg });
        }
        if opts.verify_ir {
            mverify(func).map_err(MRaError::OutputMalformed)?;
        }
        Ok(MRaOut {
            clobbers: CallClobbers { clobbered },
            used_callee_saved_gprs: (clobbered.0 & u64::from(callee)) as u32,
            used_callee_saved_fps: (clobbered.0 >> 32) as u32 & CALLEE_SAVED_FP_MASK,
            spill_bytes,
            stats,
        })
    }
}

struct RewriteOut<'a> {
    writes: RegWrites,
    ops: Vec<MOp, Alloc<'a>>,
    flags: Vec<MInstFlags, Alloc<'a>>,
    vflag_def: Vec<u32, Alloc<'a>>,
    vflag_use: Vec<u32, Alloc<'a>>,
    note_idx: Vec<u32, Alloc<'a>>,
    spill_base_off: u32,
    spill_base_reg: PReg,
    spill_flags: Vec<SpillFlags, Alloc<'a>>,
}

/// Whether `[SP + off]` fits in a single unsigned-scaled `ldr`/`str` without `addr_scratch`.
#[inline]
const fn spill_fits_direct(off: u32, size: MemSize) -> bool {
    let bytes = size.byte_size();
    let max_direct = 4095u32.saturating_mul(bytes);
    off <= max_direct && (off % bytes) == 0
}

/// A far spill swap can need a cycle value, data and a parked address at once.
fn copy_fp_scratch(inst: MInst, live: u64) -> Result<PReg, MRaError> {
    for hw in FP_SCRATCHES {
        let reg = PReg::V(hw);
        if live & preg_mask(reg) == 0 {
            return Ok(reg);
        }
    }
    Err(MRaError::SpillScratchExhausted { inst })
}

impl<'a> RewriteOut<'a> {
    fn new(cap: usize, spill_base_off: u32, spill_base_reg: PReg, spill_bytes: u32, alloc: Alloc<'a>) -> Self {
        let n_slots = to_idx(spill_bytes / 8);
        let mut spill_flags = Vec::with_capacity_in(n_slots, alloc);
        for _ in 0..n_slots {
            spill_flags.push(SpillFlags::NONE);
        }
        Self {
            writes: RegWrites::default(),
            ops: Vec::with_capacity_in(cap, alloc),
            flags: Vec::with_capacity_in(cap, alloc),
            vflag_def: Vec::with_capacity_in(cap, alloc),
            vflag_use: Vec::with_capacity_in(cap, alloc),
            note_idx: Vec::with_capacity_in(cap, alloc),
            spill_base_off,
            spill_base_reg,
            spill_flags,
        }
    }

    #[inline]
    fn mark_spill(&mut self, off: u32, flag: u8) -> Result<(), MRaError> {
        let rel = off.checked_sub(self.spill_base_off).ok_or(MRaError::InvalidSpillOffset { off })?;
        let slot = self.spill_flags.get_mut(to_idx(rel / 8)).ok_or(MRaError::InvalidSpillOffset { off })?;
        slot.set(flag);
        Ok(())
    }

    #[inline]
    fn push(&mut self, op: MOp, flags: MInstFlags, vdef: u32, vuse: u32, note: u32) {
        assert!(self.ops.len() < to_idx(NONE_U32), "MFunc instruction IDs exhausted during register allocation");
        self.writes.record(&op);
        self.ops.push(op);
        self.flags.push(flags);
        self.vflag_def.push(vdef);
        self.vflag_use.push(vuse);
        self.note_idx.push(note);
    }
}

/// Shared physical moves and spill addressing. The two output layouts differ
/// only in how they append instructions and account for memory traffic.
trait SpillEmitter {
    fn spill_base(&self) -> PReg;
    fn spill_op(&mut self, op: MOp, flags: MInstFlags);
    fn record_load(&mut self, off: u32) -> Result<(), MRaError>;
    fn record_store(&mut self, off: u32) -> Result<(), MRaError>;

    fn emit_park_gpr_in_fp(&mut self, fp: PReg, gpr: PReg) {
        self.spill_op(MOp::FpAlu {
            op: FpAluOp::MovFromGpr, dst: MReg::P(fp), rn: MReg::P(gpr),
            rm: None, ra: None, double: true,
        }, MInstFlags::NONE);
    }

    fn emit_unpark_gpr_from_fp(&mut self, gpr: PReg, fp: PReg) {
        self.spill_op(MOp::FpAlu {
            op: FpAluOp::MovToGpr, dst: MReg::P(gpr), rn: MReg::P(fp),
            rm: None, ra: None, double: true,
        }, MInstFlags::NONE);
    }

    fn spill_addr(&mut self, off: u32, size: MemSize, addr_scratch: PReg) -> Result<AddrMode, MRaError> {
        let base = MReg::P(self.spill_base());
        if spill_fits_direct(off, size) {
            let off = i32_of(off).ok_or(MRaError::InvalidSpillOffset { off })?;
            return Ok(AddrMode::BaseOff { base, off });
        }
        // Leave the aligned low twelve bits in the access when one high add suffices.
        let scratch = MReg::P(addr_scratch);
        let (page_off, lo) = match FrameOffForm::of(off) {
            FrameOffForm::HighLow(_, lo) => (off & !0xfff, lo),
            FrameOffForm::Low(_) | FrameOffForm::High(_) | FrameOffForm::Reg(_) => (off, 0),
        };
        let (ops, len) = frame_off_ops(scratch, base, page_off, scratch, false);
        for &op in ops.iter().take(len) {
            self.spill_op(op, MInstFlags::NONE);
        }
        Ok(AddrMode::BaseOff { base: scratch, off: i32::from(lo) })
    }

    fn emit_spill_load(&mut self, dst: PReg, off: u32, size: MemSize, addr_scratch: PReg) -> Result<(), MRaError> {
        self.record_load(off)?;
        let addr = self.spill_addr(off, size, addr_scratch)?;
        self.spill_op(MOp::Ldr { dst: MReg::P(dst), addr, size, signed: false }, MInstFlags::MEM_READ);
        Ok(())
    }

    fn emit_spill_store(&mut self, src: PReg, off: u32, size: MemSize, addr_scratch: PReg) -> Result<(), MRaError> {
        self.record_store(off)?;
        let addr = self.spill_addr(off, size, addr_scratch)?;
        self.spill_op(MOp::Str { src: MReg::P(src), addr, size }, MInstFlags::MEM_WRITE);
        Ok(())
    }

    fn emit_reg_copy(&mut self, inst: MInst, dst: PReg, src: PReg) -> Result<(), MRaError> {
        if dst == src {
            return Ok(());
        }
        let op = match (dst, src) {
            (PReg::V(_), PReg::V(_)) => MOp::VecAlu {
                op: VecAluOp::Mov, dst: MReg::P(dst), rn: MReg::P(src), rm: None, elem_size: 0,
            },
            (PReg::Sp, PReg::Gpr(_)) | (PReg::Gpr(_), PReg::Sp) => {
                MOp::MovSp { dst: MReg::P(dst), src: MReg::P(src) }
            }
            (PReg::Gpr(_) | PReg::Xzr, PReg::Gpr(_) | PReg::Xzr) => {
                MOp::Mov { dst: MReg::P(dst), src: MReg::P(src), wide: true }
            }
            (PReg::V(_) | PReg::Nzcv, _) | (_, PReg::V(_) | PReg::Nzcv)
            | (PReg::Sp, PReg::Sp | PReg::Xzr) | (PReg::Xzr, PReg::Sp) => {
                return Err(MRaError::InvalidParallelCopy { inst });
            }
        };
        self.spill_op(op, MInstFlags::NONE);
        Ok(())
    }
}

impl SpillEmitter for RewriteOut<'_> {
    fn spill_base(&self) -> PReg {
        self.spill_base_reg
    }

    fn spill_op(&mut self, op: MOp, flags: MInstFlags) {
        self.push(op, flags, NO_VFLAG, NO_VFLAG, NO_NOTE);
    }

    fn record_load(&mut self, off: u32) -> Result<(), MRaError> {
        self.mark_spill(off, SpillFlags::READ)
    }

    fn record_store(&mut self, off: u32) -> Result<(), MRaError> {
        self.mark_spill(off, SpillFlags::WRITTEN)
    }
}

impl RewriteOut<'_> {
    /// Re-emits a rematerializable defining instruction `def_inst` directly into physical `dst`.
    fn emit_remat(
        &mut self,
        dst: PReg,
        def_inst: u32,
        orig_ops: &[MOp],
        orig_note_idx: &[u32],
    ) -> Result<(), MRaError> {
        let di = to_idx(def_inst);
        // is_rematerializable_def admitted a single pure definition with
        // invariant physical inputs. Use the same exhaustive opcode mapping as
        // the normal rewrite so a newly admitted opcode cannot disappear.
        let def_op = *orig_ops.get(di).ok_or(MRaError::InputMalformed(MVerifyError::ColumnLengthMismatch))?;
        let rewritten = remap_op_regs(def_op, |reg| reg, |_, _| MReg::P(dst));
        // Eligibility requires a note-free definition.
        let head = *orig_note_idx.get(di).ok_or(MRaError::InputMalformed(MVerifyError::ColumnLengthMismatch))?;
        self.push(rewritten, MInstFlags::REMATERIALIZABLE, NO_VFLAG, NO_VFLAG, head);
        Ok(())
    }
}

/// Pick one data register and, only for far accesses, one address register.
/// Preserve occupied GPRs in distinct FP temporaries until the transfer finishes.
fn emit_copy_loc<E: SpillEmitter>(
    out: &mut E,
    inst: MInst,
    dst: CopyLoc,
    src: CopyLoc,
    mut live: u64,
    remat: impl FnOnce(&mut E, PReg, u32) -> Result<(), MRaError>,
) -> Result<(), MRaError> {
    // Register 31 means SP for MovSp and XZR for ordinary moves and
    // load/store data. Bridge those encodings with an actual GPR.
    if let (CopyLoc::Reg(d), CopyLoc::Reg(s)) = (dst, src) {
        if d != PReg::Sp || s != PReg::Xzr {
            return out.emit_reg_copy(inst, d, s);
        }
    }
    let mut saved_data = None;
    let data = match (dst, src) {
        (CopyLoc::Remat { .. }, _) => return Err(MRaError::InvalidParallelCopy { inst }),
        (CopyLoc::Reg(d), _) if d != PReg::Sp => d,
        (CopyLoc::Spill { .. }, CopyLoc::Reg(s)) if s != PReg::Sp => s,
        (CopyLoc::Spill { size, .. }, _) if size.is_fp_or_vec() => copy_fp_scratch(inst, live)?,
        (CopyLoc::Spill { .. } | CopyLoc::Reg(_), _) => {
            if live & preg_mask(PReg::X16) == 0 {
                PReg::X16
            } else if live & preg_mask(PReg::X17) == 0 {
                PReg::X17
            } else {
                let park = copy_fp_scratch(inst, live)?;
                live |= preg_mask(park);
                saved_data = Some(park);
                PReg::X16
            }
        }
    };
    let far_load = matches!(src, CopyLoc::Spill { off, size } if !spill_fits_direct(off, size))
        && !matches!(data, PReg::Gpr(_));
    let far_store = matches!(dst, CopyLoc::Spill { off, size } if !spill_fits_direct(off, size));
    let mut addr = if data == PReg::X16 { PReg::X17 } else { PReg::X16 };
    let mut saved_addr = None;
    if far_load || far_store {
        let busy = live | preg_mask(data);
        if busy & preg_mask(PReg::X16) == 0 {
            addr = PReg::X16;
        } else if busy & preg_mask(PReg::X17) == 0 {
            addr = PReg::X17;
        } else {
            saved_addr = Some(copy_fp_scratch(inst, busy)?);
        }
    }
    if let Some(fp) = saved_data {
        out.emit_park_gpr_in_fp(fp, data);
    }
    if let Some(fp) = saved_addr {
        out.emit_park_gpr_in_fp(fp, addr);
    }
    match src {
        CopyLoc::Reg(s) => out.emit_reg_copy(inst, data, s)?,
        CopyLoc::Spill { off, size } => {
            let base = if matches!(data, PReg::Gpr(_)) { data } else { addr };
            out.emit_spill_load(data, off, size, base)?;
        }
        CopyLoc::Remat { def_inst, .. } => remat(out, data, def_inst)?,
    }
    if let CopyLoc::Spill { off, size } = dst {
        out.emit_spill_store(data, off, size, addr)?;
    } else if dst == CopyLoc::Reg(PReg::Sp) {
        out.emit_reg_copy(inst, PReg::Sp, data)?;
    }
    if let Some(fp) = saved_addr {
        out.emit_unpark_gpr_from_fp(addr, fp);
    }
    if let Some(fp) = saved_data {
        out.emit_unpark_gpr_from_fp(data, fp);
    }
    Ok(())
}

/// Resolves an SSA `MReg` in a `ParallelCopy` into its post-RA [`CopyLoc`].
fn resolve_copy_loc(
    reg: MReg,
    alloc_loc: &[AllocLoc],
    vreg_meta: &[VRegMeta],
    inst: MInst,
) -> Result<CopyLoc, MRaError> {
    match reg {
        MReg::P(p) => {
            if !p.is_arch_valid() || matches!(p, PReg::Nzcv) {
                return Err(MRaError::InvalidParallelCopy { inst });
            }
            Ok(CopyLoc::Reg(p))
        }
        MReg::V(v) => {
            let vi = to_idx(v.0);
            let Some(&loc) = alloc_loc.get(vi) else {
                return Err(MRaError::InvalidParallelCopy { inst });
            };
            match loc {
                AllocLoc::Reg(p) => Ok(CopyLoc::Reg(p)),
                AllocLoc::Spill { off, size } => Ok(CopyLoc::Spill { off, size }),
                AllocLoc::Remat { def_inst } => {
                    let meta = vreg_meta.get(vi).ok_or(MRaError::InvalidParallelCopy { inst })?;
                    let is_fp = meta.bank == RegBank::Fp;
                    Ok(CopyLoc::Remat { def_inst, is_fp })
                }
                AllocLoc::Unassigned => Err(MRaError::InvalidParallelCopy { inst }),
            }
        }
    }
}

/// Never emit a prefix of a malformed assignment, even when verification is off.
fn parallel_copy_pairs(
    pairs: &[(MReg, MReg)],
    start: u32,
    len: u16,
    inst: MInst,
) -> Result<&[(MReg, MReg)], MRaError> {
    let end = start.checked_add(u32::from(len)).ok_or(MRaError::InvalidParallelCopy { inst })?;
    pairs.get(to_idx(start)..to_idx(end))
        .ok_or(MRaError::InvalidParallelCopy { inst })
}

/// Resolve the parallel assignment before sharing the fast allocator's scheduler.
/// CopyWorkspace indexes writers by register or eight-byte spill unit. Beyond
/// the bounded small-bundle path each reader is removed once. A cycle saves
/// one source in reserved scratch, protected until its last reader runs.
fn lower_parallel_copy(
    inst: MInst,
    protected: u64,
    pairs: &[(MReg, MReg)],
    alloc_loc: &[AllocLoc],
    vreg_meta: &[VRegMeta],
    orig_ops: &[MOp],
    orig_note_idx: &[u32],
    out: &mut RewriteOut<'_>,
    pending: &mut Vec<(CopyLoc, CopyLoc), Alloc<'_>>,
    workspace: &mut mra_fast::CopyWorkspace<'_>,
) -> Result<(), MRaError> {
    pending.clear();
    for &(dst_reg, src_reg) in pairs {
        let dst = resolve_copy_loc(dst_reg, alloc_loc, vreg_meta, inst)?;
        let src = resolve_copy_loc(src_reg, alloc_loc, vreg_meta, inst)?;
        // Rematerialization requires a unique, rematerializable definition.
        // A ParallelCopy definition can never meet that condition.
        if matches!(dst, CopyLoc::Remat { .. }) || dst.is_fp_bank() != src.is_fp_bank() {
            return Err(MRaError::InvalidParallelCopy { inst });
        }
        // Keep identities until the scheduler checks for duplicate destinations.
        pending.push((dst, src));
    }

    mra_fast::lower_parallel_copy_locs(inst, pending, workspace, protected, |dst, src, live| {
        emit_copy_loc(out, inst, dst, src, live, |out, reg, def| {
            out.emit_remat(reg, def, orig_ops, orig_note_idx)
        })
    })
}

// -----------------------------------------------------------------------------
// Single-Instruction Spill/Remat Materializer & Rewriter
// -----------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ScratchBinding {
    vreg: u32,
    scratch: PReg,
}

#[inline]
fn find_binding(bindings: &[ScratchBinding], len: usize, v: u32) -> Option<PReg> {
    for b in subslice(bindings, 0, len) {
        if b.vreg == v {
            return Some(b.scratch);
        }
    }
    None
}

/// Bind the read and write halves independently, except for tied operands
/// (writeback, CAS, SIMD accumulators) and early-clobber STXR status.
fn rewrite_single_inst(
    orig_idx: usize,
    op: MOp,
    flags: MInstFlags,
    vdef: u32,
    vuse: u32,
    note_head: u32,
    alloc_loc: &[AllocLoc],
    vreg_meta: &[VRegMeta],
    orig_ops: &[MOp],
    orig_note_idx: &[u32],
    out: &mut RewriteOut<'_>,
    protected: u64,
    reserved_gprs: u32,
) -> Result<(), MRaError> {
    let inst = MInst(u32_of(orig_idx).ok_or(MRaError::FunctionTooLarge)?);
    let exhausted = MRaError::SpillScratchExhausted { inst };
    // Interference separates distinct operands only. A repeated register
    // gets one binding, even for a spill. Reject architectural overlap
    // before binding, including when the caller skips verification.
    if matches!(op, MOp::Stxr { status, src, base, .. } if status == src || status == base)
        || matches!(op, MOp::Ldp { dst0, dst1, .. } if dst0 == dst1)
        || matches!(op,
            MOp::Ldr { dst: data, addr: AddrMode::PreIdx { base, .. } | AddrMode::PostIdx { base, .. }, .. }
            | MOp::Str { src: data, addr: AddrMode::PreIdx { base, .. } | AddrMode::PostIdx { base, .. }, .. }
            if data == base
        )
        || matches!(op,
            MOp::Ldp { dst0: a, dst1: b, base, pre_idx, post_idx, .. }
            | MOp::Stp { src0: a, src1: b, base, pre_idx, post_idx, .. }
            if (pre_idx || post_idx) && (a == base || b == base)
        )
    {
        return Err(MRaError::InputMalformed(MVerifyError::InvalidEncodingOperand { inst }));
    }
    let mut fixed = protected | preg_mask(out.spill_base_reg) | u64::from(reserved_gprs);
    // At most three reads and three writes for any non-copy MOp. Record
    // distinct spilled operands in visitor order and protect explicit operands
    // as well as allocated ones before choosing any temporary.
    let mut reads = [NONE_U32; 3];
    let mut writes = [NONE_U32; 3];
    let mut error = None;
    let mut record = |r: MReg, ids: &mut [u32]| {
        let v = match r {
            MReg::V(v) => v,
            MReg::P(p) => {
                fixed |= preg_mask(p);
                return;
            }
        };
        match alloc_loc.get(to_idx(v.0)) {
            Some(AllocLoc::Reg(p)) => fixed |= preg_mask(*p),
            Some(AllocLoc::Spill { .. } | AllocLoc::Remat { .. }) => {
                if !ids.contains(&v.0) {
                    if let Some(slot) = ids.iter_mut().find(|id| **id == NONE_U32) {
                        *slot = v.0;
                    } else {
                        error = Some(exhausted);
                    }
                }
            }
            None | Some(AllocLoc::Unassigned) => error = Some(MRaError::UndefinedVReg { vreg: v }),
        }
    };
    visit_op_uses(&op, &[], |r| record(r, &mut reads));
    let mut def_count = 0;
    visit_op_defs(&op, &[], |r| {
        def_count += 1;
        record(r, &mut writes);
    });
    if let Some(e) = error {
        return Err(e);
    }
    let reads = &reads[..reads.iter().take_while(|&&v| v != NONE_U32).count()];
    let writes = &writes[..writes.iter().take_while(|&&v| v != NONE_U32).count()];
    if def_count == 1 {
        if let Some(&v) = writes.first() {
            if matches!(alloc_loc[to_idx(v)], AllocLoc::Remat { def_inst } if def_inst == inst.0) {
                return Ok(());
            }
        }
    }

    let mut binds = [ScratchBinding { vreg: NONE_U32, scratch: PReg::X16 }; 6];
    let mut len = 0;
    let mut parked: Option<(PReg, PReg)> = None;
    let mut inputs = 0u64;
    let mut outputs = 0u64;
    for (is_read, ids) in [(true, reads), (false, writes)] {
        // Reserve every tied input before choosing any unrelated output,
        // independent of the order in which the instruction visits its defs.
        if !is_read {
            for &id in writes {
                if let Some(sc) = find_binding(&binds, len, id) {
                    outputs |= preg_mask(sc);
                }
            }
        }
        for &id in ids {
            if find_binding(&binds, len, id).is_some() {
                continue;
            }
            let mut busy = fixed | if is_read { inputs } else { outputs };
            if !is_read && matches!(op, MOp::Stxr { .. }) {
                busy |= inputs;
            }
            let sc = if vreg_meta[to_idx(id)].bank == RegBank::Fp {
                copy_fp_scratch(inst, busy)?
            } else if busy & preg_mask(PReg::X16) == 0 {
                PReg::X16
            } else if busy & preg_mask(PReg::X17) == 0 {
                PReg::X17
            } else {
                // Keep three-input and writeback instructions intact. A third
                // GPR may hold an unrelated live value, so park it losslessly
                // with FMOV around the entire reload/op/store sequence. Never
                // carry a parked value across control transfer or a call.
                if flags.contains(MInstFlags::TERMINATOR) || is_call_op(&op, flags) {
                    return Err(exhausted);
                }
                if let Some((gpr, _)) = parked {
                    if busy & preg_mask(gpr) != 0 {
                        return Err(exhausted);
                    }
                    gpr
                } else {
                    let gpr = DEFAULT_GPR_SCRATCH.iter().copied().map(PReg::Gpr)
                        .find(|&p| busy & preg_mask(p) == 0).ok_or(exhausted)?;
                    let fp = copy_fp_scratch(inst, busy | inputs)?;
                    fixed |= preg_mask(fp);
                    parked = Some((gpr, fp));
                    gpr
                }
            };
            binds[len] = ScratchBinding { vreg: id, scratch: sc };
            len += 1;
            if is_read {
                inputs |= preg_mask(sc);
            } else {
                outputs |= preg_mask(sc);
            }
        }
    }
    let bound = |id| find_binding(&binds, len, id);
    if let Some((gpr, fp)) = parked {
        out.emit_park_gpr_in_fp(fp, gpr);
    }
    // Load FP operands while both address scratches are still available.
    let mut live = fixed;
    for bank in [RegBank::Fp, RegBank::Gpr] {
        for &id in reads {
            if vreg_meta[to_idx(id)].bank != bank {
                continue;
            }
            let sc = bound(id).ok_or(exhausted)?;
            let src = resolve_copy_loc(MReg::V(VReg(id)), alloc_loc, vreg_meta, inst)?;
            emit_copy_loc(out, inst, CopyLoc::Reg(sc), src, live, |out, dst, def| {
                out.emit_remat(dst, def, orig_ops, orig_note_idx)
            })?;
            live |= preg_mask(sc);
        }
    }
    let physical = |v: VReg| match *alloc_loc.get(to_idx(v.0))? {
        AllocLoc::Reg(p) => Some(p),
        AllocLoc::Spill { .. } | AllocLoc::Remat { .. } => bound(v.0),
        AllocLoc::Unassigned => None,
    };
    let rewritten = assign_virtuals(op, physical, physical)?;
    let identity = note_head == NO_NOTE
        && !flags.contains(MInstFlags::PINNED)
        && writes.is_empty()
        && is_redundant_self_move(rewritten);
    if !identity {
        out.push(rewritten, flags, vdef, vuse, note_head);
    }
    // Store GPRs first. The shared far-copy emitter parks a second
    // still-live output if both address scratches are occupied.
    live = fixed | outputs;
    for bank in [RegBank::Gpr, RegBank::Fp] {
        for &id in writes {
            if vreg_meta[to_idx(id)].bank != bank {
                continue;
            }
            let sc = bound(id).ok_or(exhausted)?;
            let AllocLoc::Spill { off, size } = alloc_loc[to_idx(id)] else {
                return Err(MRaError::UndefinedVReg { vreg: VReg(id) });
            };
            emit_copy_loc(out, inst, CopyLoc::Spill { off, size }, CopyLoc::Reg(sc), live,
                |_, _, _| Err(MRaError::InvalidParallelCopy { inst }))?;
            live &= !preg_mask(sc);
        }
    }
    if let Some((gpr, fp)) = parked {
        out.emit_unpark_gpr_from_fp(gpr, fp);
    }
    Ok(())
}

// -----------------------------------------------------------------------------
// Main SSA Register Allocator Entry Point
// -----------------------------------------------------------------------------

/// Bit-packed per-block boolean flags for [`allocate_mfunc`].
#[derive(Clone, Copy)]
struct BlockRaFlags(u8);

impl BlockRaFlags {
    const NONE: Self = Self(0);
    const HAS_BACKEDGE: u8 = 1 << 0;
    const HOT_BACKEDGE: u8 = 1 << 3;
    const IN_WORKLIST: u8 = 1 << 1;
    const IN_ORDER: u8 = 1 << 2;

    #[inline]
    const fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }

    #[inline]
    fn set(&mut self, bit: u8) {
        self.0 |= bit;
    }

    #[inline]
    fn clear(&mut self, bit: u8) {
        self.0 &= !bit;
    }
}

blaze_own::soa! {
    unmanaged
    #[derive(Clone, Copy)]
    struct BlockRaRow, BlockRaSoa, BlockRaRef {
        lin_range: (u32, u32) => lin_ranges / lin_ranges_mut,
        ord_pos: u32 => ord_pos / ord_pos_mut,
        flags: BlockRaFlags => flags / flags_mut,
        is_hot: bool => is_hot / is_hot_mut,
    }
}

blaze_own::soa! {
    unmanaged
    #[derive(Clone, Copy)]
    struct BlockPhysRow, BlockPhysSoa, BlockPhysRef {
        col0: u64 => col0 / col0_mut,
        col1: u64 => col1 / col1_mut,
        col2: u64 => col2 / col2_mut,
    }
}

/// Push reaching definitions to successors or live uses to predecessors. Seed `send` with
/// local generators and `received` with any entry definitions. Each edge contributes even
/// killed bits to the receiver's boundary mask, but only newly surviving bits trigger a push.
fn propagate_phys(
    func: &MFunc<'_>,
    phase: LivenessPhase,
    send: &mut [u64],
    kill: &[u64],
    received: &mut [u64],
    flags: &mut [BlockRaFlags],
    worklist: &mut Vec<MBlock, Alloc<'_>>,
) -> Result<(), MRaError> {
    for &blk in func.block_order.iter() {
        let b = to_idx(blk.0);
        if let Some(f) = flags.get_mut(b) {
            f.set(BlockRaFlags::IN_ORDER);
            if slice_at(send, b, 0) != 0 && !f.has(BlockRaFlags::IN_WORKLIST) {
                f.set(BlockRaFlags::IN_WORKLIST);
                worklist.push(blk);
            }
        }
    }
    // Pop forward seeds in layout order and backward seeds in reverse layout order.
    if phase == LivenessPhase::PhysDefReach {
        worklist.reverse();
    }
    let bound = worklist_bound(func.block_order.len());
    let mut steps = 0u64;
    while let Some(blk) = worklist.pop() {
        if steps >= bound {
            return Err(MRaError::LivenessDidNotConverge { phase, steps, bound });
        }
        steps += 1;
        let b = to_idx(blk.0);
        if let Some(f) = flags.get_mut(b) {
            f.clear(BlockRaFlags::IN_WORKLIST);
        }
        let bits = slice_at(send, b, 0);
        let neighbors = match phase {
            LivenessPhase::PhysDefReach => func.block_succs(blk),
            LivenessPhase::PhysLive => func.block_preds(blk),
        };
        for &next in neighbors {
            let i = to_idx(next.0);
            let Some(f) = flags.get_mut(i) else { continue };
            if !f.has(BlockRaFlags::IN_ORDER) {
                continue;
            }
            let old = slice_at(received, i, 0);
            let added = bits & !old;
            if added == 0 {
                continue;
            }
            slice_set(received, i, old | added);
            let sent = slice_at(send, i, 0);
            let fresh = added & !slice_at(kill, i, 0) & !sent;
            if fresh != 0 {
                slice_set(send, i, sent | fresh);
                if !f.has(BlockRaFlags::IN_WORKLIST) {
                    f.set(BlockRaFlags::IN_WORKLIST);
                    worklist.push(next);
                }
            }
        }
    }
    Ok(())
}

blaze_own::soa! {
    unmanaged
    #[derive(Clone, Copy)]
    struct VRegRaRow, VRegRaSoa, VRegRaRef {
        def_stamp: u32 => def_stamps / def_stamps_mut,
        use_stamp: u32 => use_stamps / use_stamps_mut,
        to_global: u32 => to_globals / to_globals_mut,
        meta: VRegMeta => metas / metas_mut,
        range_head: u32 => range_heads / range_heads_mut,
        alloc_loc: AllocLoc => alloc_locs / alloc_locs_mut,
    }
}

/// Allocates physical AArch64 registers for an SSA [`MFunc`], lowering all [`VReg`]s and
/// [`MOp::ParallelCopy`]s in place, setting `func.is_ssa = false`, and returning exact
/// [`CallClobbers`], callee-saved register masks, stack spill size, and telemetry.
pub fn allocate_mfunc<'a>(
    func: &mut MFunc<'a>,
    opts: MRaOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<MRaOut, MRaError> {
    allocate_mfunc_with::<false>(func, opts, alloc, |_, _, _, _, _| {})
}

pub(super) fn allocate_mfunc_with<'a, const PLANT_SKIP_CONFLICT_EDGE: bool>(
    func: &mut MFunc<'a>,
    opts: MRaOpts<'_>,
    alloc: Alloc<'a>,
    observe: impl FnOnce(&MFunc<'_>, &[VRegMeta], &[(u32, u32)], &[AllocLoc], &[(u32, u32)]),
) -> Result<MRaOut, MRaError> {
    if !func.is_ssa {
        return Err(MRaError::NotInSsa);
    }
    // A far access materializes its address in X16/X17. Neither scratch,
    // the platform register nor LR can be the stable frame base.
    if (opts.spill_base_off & 15) != 0
        || !matches!(opts.spill_base_reg, PReg::Sp | PReg::Gpr(0..=15 | 19..=29))
    {
        return Err(MRaError::InvalidSpillOffset { off: opts.spill_base_off });
    }
    if opts.fast_mode {
        return mra_fast::allocate_mfunc_fast(func, opts, alloc);
    }
    if opts.verify_ir {
        mverify(func).map_err(MRaError::InputMalformed)?;
    }

    let n_blocks = func.block_insts.len();
    let n_vregs = func.vreg_class.len();
    // Reserve NONE_U32 for list ends before allocating the per-vreg columns.
    u32_of(n_vregs).ok_or(MRaError::FunctionTooLarge)?;

    let call_clobbers_bound = BoundCallClobbers::bind(func, opts.call_clobbers, alloc)?;

    // Keep populated tables: misel augments ordinary branches with unwind edges.
    if func.block_succs_off.len() != n_blocks + 1 || func.block_preds_off.len() != n_blocks + 1 {
        func.rebuild_cfg(alloc);
    }

    BrandedAlloc::scope(alloc, |balloc| -> Result<MRaOut, MRaError> {

    // -------------------------------------------------------------------------
    // Phase 1: Linearize in dominance order without changing emitted layout.
    // -------------------------------------------------------------------------
    let mut block_ra = LinearGuard::new(
        BlockRaSoa::from_elem_in(
            balloc,
            BlockRaRow { lin_range: (0, 0), ord_pos: NONE_U32, flags: BlockRaFlags::NONE, is_hot: false },
            n_blocks,
        ),
        |v| v.free(balloc),
    );
    let (block_lin_range, block_ord_pos, block_flags, block_is_hot) = block_ra.columns_mut();
    let mut block_phys = LinearGuard::new(
        BlockPhysSoa::from_elem_in(
            balloc,
            BlockPhysRow { col0: 0, col1: 0, col2: 0 },
            n_blocks,
        ),
        |v| v.free(balloc),
    );
    let (phys_reach_in, phys_reach_out, block_phys_kill) = block_phys.columns_mut();

    let mut lin_to_orig: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(func.ops.len(), alloc);
    let mut call_sites: Vec<CallSite, Alloc<'a>> = Vec::with_capacity_in(opts.call_clobbers.len(), alloc);
    let mut all_call_clobbers: u64 = 0;
    let mut sp_epoch = Vec::new_in(alloc);
    let mut last_sp_write = NONE_U32;
    let mut n_returns = 0usize;
    let mut explicitly_uses_fp = false;
    let mut explicitly_uses_lr = false;

    // Every path to a reachable block passes through its strict dominators.
    // Thus first discovery orders all such definitions before their uses,
    // even with a hot/cold layout that places uses before their definitions.
    // Keep detached blocks out and visit disconnected components separately.
    let mut preorder = Vec::with_capacity_in(func.block_order.len(), alloc);
    {
        let mut stack = Vec::new_in(alloc);
        for &block in func.block_order.iter() {
            let rank = block_ord_pos.get_mut(to_idx(block.0))
                .ok_or(MRaError::InputMalformed(MVerifyError::BlockOutOfBounds { block }))?;
            if *rank != NONE_U32 {
                return Err(MRaError::InputMalformed(MVerifyError::DuplicateBlockInOrder { block }));
            }
            *rank = 0;
        }
        for &root in func.block_order.iter() {
            stack.push((root, false));
            while let Some((block, leaving)) = stack.pop() {
                let rank = block_ord_pos.get_mut(to_idx(block.0)).ok_or(MRaError::FunctionTooLarge)?;
                if leaving {
                    *rank = 2;
                    continue;
                }
                if *rank != 0 {
                    continue;
                }
                *rank = 1;
                preorder.push(block);
                stack.push((block, true));
                for &succ in func.block_succs(block).iter().rev() {
                    // An edge to a completed sibling in a diamond is not a loop.
                    if slice_at(block_ord_pos, to_idx(succ.0), NONE_U32) == 1 {
                        block_flags[to_idx(block.0)].set(BlockRaFlags::HAS_BACKEDGE);
                        if block_raw_weight(opts.block_weights, block) > COLD_EXIT_WEIGHT_MAX
                            && block_raw_weight(opts.block_weights, succ) >= HOT_BLOCK_WEIGHT_MIN
                        {
                            block_flags[to_idx(block.0)].set(BlockRaFlags::HOT_BACKEDGE);
                        }
                    } else {
                        stack.push((succ, false));
                    }
                }
            }
        }
    }

    for (ord_pos, &blk) in preorder.iter().enumerate() {
        let b = to_idx(blk.0);
        block_ord_pos[b] = u32_of(ord_pos).ok_or(MRaError::FunctionTooLarge)?;
        let lin_s = u32_of(lin_to_orig.len()).ok_or(MRaError::FunctionTooLarge)?;
        // Incoming arguments reach uses in the entry block and, unless killed
        // by a call here, successors even when no instruction writes them.
        let mut phys_gen = 0u64;
        if ord_pos == 0 {
            phys_gen = func.entry_live_phys & ALL_CALL_ARG_PHYS_MASK;
            phys_reach_in[b] = phys_gen;
        }
        let mut kill = 0u64;
        let (orig_s, orig_e) = slice_at(&func.block_insts, b, (0, 0));
        if orig_s > orig_e || to_idx(orig_e) > func.ops.len() {
            return Err(MRaError::InputMalformed(MVerifyError::InvalidBlockRange {
                block: blk, start: orig_s, end: orig_e,
            }));
        }
        for orig in to_idx(orig_s)..to_idx(orig_e) {
            let lin_p = u32_of(lin_to_orig.len()).ok_or(MRaError::FunctionTooLarge)?;
            let orig_u32 = u32_of(orig).ok_or(MRaError::FunctionTooLarge)?;
            lin_to_orig.push(orig_u32);

            let op = func.ops.get(orig).ok_or(MRaError::FunctionTooLarge)?;
            let fl = slice_at(&func.flags, orig, MInstFlags::NONE);
            let (pu, pd) = explicit_phys_masks(op, &func.copy_pairs);
            if is_call_op(op, fl) {
                let clob = call_clobbers_bound.checked(orig_u32, blk)?;
                phys_gen &= !clob.clobbered.0;
                kill |= clob.clobbered.0;
                all_call_clobbers |= clob.clobbered.0;
                let def_pt = lin_p
                    .checked_mul(2)
                    .and_then(|x| x.checked_add(1))
                    .ok_or(MRaError::FunctionTooLarge)?;
                let cold = opts.block_weights.get(b).is_some_and(|&w| w <= COLD_EXIT_WEIGHT_MAX)
                    && clob.clobbered.0 & 0xffff != 0
                    && clob.clobbered.0 & preg_mask(opts.spill_base_reg) == 0
                    && opts.reserved_gprs & (1 << 17) == 0
                    && can_save_around_call(func, orig);
                call_sites.push(CallSite { def_pt, clobbers: clob, cold });
            } else if matches!(*op, MOp::Ret) {
                n_returns += 1;
            }
            // Match the per-instruction reach transfer below. A CALL-marked
            // RawWord can explicitly define a result in a clobbered register.
            phys_gen |= pd;
            if is_sp_write(op, &func.copy_pairs) {
                if last_sp_write == NONE_U32 {
                    sp_epoch.reserve(func.ops.len());
                    sp_epoch.resize(to_idx(lin_p), NONE_U32);
                }
                last_sp_write = lin_p;
            }
            if last_sp_write != NONE_U32 {
                sp_epoch.push(last_sp_write);
            }
            if ((pu | pd) & (1u64 << 29)) != 0 {
                explicitly_uses_fp = true;
            }
            if ((pu | pd) & (1u64 << 30)) != 0 {
                explicitly_uses_lr = true;
            }
        }
        let lin_e = u32_of(lin_to_orig.len()).ok_or(MRaError::FunctionTooLarge)?;
        slice_set(block_lin_range, b, (lin_s, lin_e));
        slice_set(phys_reach_out, b, phys_gen);
        slice_set(block_phys_kill, b, kill);
    }

    let max_half_pt = lin_to_orig.len()
        .checked_mul(2)
        .and_then(|x| x.checked_add(2))
        .ok_or(MRaError::FunctionTooLarge)?;
    u32_of(max_half_pt).ok_or(MRaError::FunctionTooLarge)?;

    let has_calls = !call_sites.is_empty();
    let pools = RegPools::new(opts, has_calls, explicitly_uses_fp, explicitly_uses_lr);

    // -------------------------------------------------------------------------
    // Phase 2: Forward `phys_def_reach` + Bounded Backward Liveness (`VReg` & `PReg`)
    // -------------------------------------------------------------------------
    let mut worklist: Vec<MBlock, Alloc<'a>> = Vec::with_capacity_in(func.block_order.len(), alloc);
    propagate_phys(
        func, LivenessPhase::PhysDefReach, phys_reach_out, block_phys_kill,
        phys_reach_in, block_flags, &mut worklist,
    )?;

    // Only calls and returns carry implicit uses. Phase 3 traverses these same
    // instructions in reverse DFS order, so one compact stack suffices.
    let mut implicit_uses: Vec<u64, Alloc<'a>> =
        Vec::with_capacity_in(call_sites.len() + n_returns, alloc);
    // Declared results can pass through from entry. Also retain reaching FP
    // definitions for producers that omit the FP result mask.
    let ret_live = func.ret_live_phys();

    // Prune liveness to upward-exposed (cross-block) `VReg`s and compute per-block `PReg` use/def
    // masks in one pass. A `VReg` never upward-exposed in any block is strictly block-local and
    // can never appear in `live_in` or `live_out` of any block.
    let mut vreg_ra = LinearGuard::new(
        VRegRaSoa::with_capacity_in(balloc, n_vregs),
        |v| v.free(balloc),
    );
    for &cls in func.vreg_class.iter() {
        vreg_ra.push(
            balloc,
            VRegRaRow {
                def_stamp: 0,
                use_stamp: 0,
                to_global: NONE_U32,
                meta: VRegMeta::new(cls),
                range_head: NONE_U32,
                alloc_loc: AllocLoc::Unassigned,
            },
        );
    }
    let (
        def_stamp,
        use_stamp,
        vreg_to_global,
        vreg_meta,
        vreg_range_heads,
        alloc_loc,
    ) = vreg_ra.columns_mut();

    let mut uses = Vec::with_capacity_in(lin_to_orig.len(), alloc);
    let mut global_to_vreg: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(n_vregs / 4, alloc);
    // Deduplicated `(g, b_u32)` pairs for upward-exposed uses of global `VReg`s.
    let mut upward_uses: Vec<(u32, u32), Alloc<'a>> = Vec::with_capacity_in(n_vregs / 2, alloc);

    // Read the forward entry mask once per block, then reuse all three columns.
    let (p_live_out, p_live_in, p_def) = (phys_reach_in, phys_reach_out, block_phys_kill);

    for (ord_idx, &blk) in preorder.iter().enumerate() {
        let b = to_idx(blk.0);
        let b_u32 = blk.0;
        let stamp = u32_of(ord_idx.saturating_add(1)).ok_or(MRaError::FunctionTooLarge)?;
        let (ls, le) = slice_at(block_lin_range, b, (0, 0));
        let mut reach = slice_at(p_live_out, b, 0);
        slice_set(p_live_out, b, 0);
        let mut pu_acc: u64 = 0;
        let mut pd_acc: u64 = 0;
        for p in to_idx(ls)..to_idx(le) {
            let orig_u32 = slice_at(&lin_to_orig, p, 0);
            let orig = to_idx(orig_u32);
            let Some(op) = func.ops.get(orig) else {
                continue;
            };
            let fl = slice_at(&func.flags, orig, MInstFlags::NONE);
            let use_point = u32_of(p).and_then(|p| p.checked_mul(2)).ok_or(MRaError::FunctionTooLarge)?;
            let mut invalid = None;
            visit_op_uses(op, &func.copy_pairs, |r| {
                if let MReg::V(v) = r {
                    let vi = to_idx(v.0);
                    if vi >= n_vregs {
                        invalid = Some(v);
                        return;
                    }
                    uses.push((v.0, use_point));
                    if def_stamp[vi] != stamp && use_stamp[vi] != stamp {
                        slice_set(use_stamp, vi, stamp);
                        let g = match slice_at(vreg_to_global, vi, NONE_U32) {
                            NONE_U32 => {
                                let ng = u32_of(global_to_vreg.len()).unwrap_or(NONE_U32);
                                slice_set(vreg_to_global, vi, ng);
                                global_to_vreg.push(v.0);
                                ng
                            }
                            existing => existing,
                        };
                        if g != NONE_U32 {
                            upward_uses.push((g, b_u32));
                        }
                    }
                }
            });
            let (mut op_pu, op_pd) = explicit_phys_masks(op, &func.copy_pairs);
            let mut defs = op_pd;
            if is_call_op(op, fl) {
                let args = reach & ALL_CALL_ARG_PHYS_MASK;
                implicit_uses.push(args);
                op_pu |= args;
                let clob = call_clobbers_bound.checked(orig_u32, blk)?.clobbered.0;
                reach &= !clob;
                defs |= clob | (1u64 << 30); // Calls write LR.
            } else if matches!(*op, MOp::Ret) {
                let returns = ret_live | (reach & RET_FP_PHYS_MASK);
                implicit_uses.push(returns);
                op_pu |= returns;
            }
            reach |= op_pd;
            pu_acc |= op_pu & !pd_acc;
            pd_acc |= defs;
            visit_op_defs(op, &func.copy_pairs, |r| {
                if let MReg::V(v) = r {
                    if let Some(slot) = def_stamp.get_mut(to_idx(v.0)) {
                        *slot = stamp;
                    } else {
                        invalid = Some(v);
                    }
                }
            });
            if let Some(vreg) = invalid {
                return Err(MRaError::InputMalformed(MVerifyError::VRegOutOfBounds {
                    inst: MInst(orig_u32), vreg,
                }));
            }
        }
        slice_set(p_live_in, b, pu_acc);
        slice_set(p_def, b, pd_acc);
    }

    // Collect deduplicated `(g, b_u32)` pairs for every block defining a global `VReg`.
    let mut global_defs: Vec<(u32, u32), Alloc<'a>> =
        Vec::with_capacity_in(global_to_vreg.len(), alloc);
    if !global_to_vreg.is_empty() {
        def_stamp.fill(0);
        for (ord_idx, &blk) in preorder.iter().enumerate() {
            let b = to_idx(blk.0);
            let b_u32 = blk.0;
            let stamp = u32_of(ord_idx.saturating_add(1)).ok_or(MRaError::FunctionTooLarge)?;
            let (ls, le) = slice_at(block_lin_range, b, (0, 0));
            for p in to_idx(ls)..to_idx(le) {
                let orig = to_idx(slice_at(&lin_to_orig, p, 0));
                let Some(op) = func.ops.get(orig) else {
                    continue;
                };
                visit_op_defs(op, &func.copy_pairs, |r| {
                    if let MReg::V(v) = r {
                        let vi = to_idx(v.0);
                        let g = slice_at(vreg_to_global, vi, NONE_U32);
                        if g != NONE_U32 && slice_at(def_stamp, vi, 0) != stamp {
                            slice_set(def_stamp, vi, stamp);
                            global_defs.push((g, b_u32));
                        }
                    }
                });
            }
        }
    }

    propagate_phys(
        func, LivenessPhase::PhysLive, p_live_in, p_def, p_live_out, block_flags, &mut worklist,
    )?;
    drop(worklist);

    let has_hot_cold_weights = !opts.block_weights.is_empty() && {
        let mut saw_hot = false;
        let mut saw_cold = false;
        for &blk in preorder.iter() {
            let rw = block_raw_weight(opts.block_weights, blk);
            if rw >= HOT_BLOCK_WEIGHT_MIN {
                saw_hot = true;
            }
            if rw <= COLD_EXIT_WEIGHT_MAX {
                saw_cold = true;
            }
        }
        saw_hot && saw_cold
    };
    if has_hot_cold_weights {
        for &blk in preorder.iter() {
            if block_raw_weight(opts.block_weights, blk) >= HOT_BLOCK_WEIGHT_MIN {
                slice_set(block_is_hot, to_idx(blk.0), true);
            }
        }
    }
    let hot_slice: &[bool] = if has_hot_cold_weights { block_is_hot } else { &[] };

    // Unified sparse per-global-`VReg` backward CFG BFS (`O(n_blocks)` scratch, zero dense
    // `n_blocks * n_global_vregs` matrices).
    let sparse_liveness = compute_sparse_vreg_liveness_with(
        func,
        block_lin_range,
        block_ord_pos,
        &preorder,
        hot_slice,
        &global_to_vreg,
        &upward_uses,
        &global_defs,
        Some((&*vreg_meta, &pools)),
        alloc,
        |_, _, _| {},
    )?;

    // -------------------------------------------------------------------------
    // Phase 3: Build Exact Physical Busy Spans + Wimmer–Franz `VReg` Live Ranges
    // -------------------------------------------------------------------------
    // Indexed by original instruction because rewriting follows machine layout.
    let mut live_through = Vec::new_in(alloc);
    live_through.resize(func.ops.len(), 0u64);
    let mut busy = Vec::with_capacity_in(max_half_pt, alloc);
    busy.resize(max_half_pt, 0u64);

    let mut vreg_range_nodes: Vec<RangeNode, Alloc<'a>> = Vec::with_capacity_in(n_vregs * 2, alloc);
    let mut raw_copy_edges: Vec<(u32, u32, u64), Alloc<'a>> =
        Vec::with_capacity_in(func.copy_pairs.len().saturating_add(16), alloc);

    // Single reverse pass over the DFS order constructs exact multi-range intervals with holes.
    for &blk in preorder.iter().rev() {
        let b = to_idx(blk.0);
        let (ls, le) = slice_at(block_lin_range, b, (0, 0));
        if ls >= le {
            continue;
        }
        let blk_start_pt = ls.saturating_mul(2);
        let blk_end_pt = (le - 1).saturating_mul(2).saturating_add(1);
        let raw_w = block_raw_weight(opts.block_weights, blk);
        let eff_w = u64::from(raw_w.max(1));
        let edge = slice_at(block_flags, b, BlockRaFlags::NONE);

        // Seed `[blk_start_pt, blk_end_pt]` for every `VReg` that is both `live_out[b]` AND
        // defined in `b` so `range_list_shorten_def` shortens it accurately. Pass-through
        // `live_out` blocks (no defs of `v`) merge directly during CSR compaction below.
        let dlo_s = to_idx(slice_at(&sparse_liveness.def_lo_off, b, 0));
        let dlo_e = to_idx(slice_at(&sparse_liveness.def_lo_off, b + 1, 0));
        for &v_u32 in subslice(&sparse_liveness.def_lo_vregs, dlo_s, dlo_e) {
            if let Some(head) = vreg_range_heads.get_mut(to_idx(v_u32)) {
                range_list_add(head, &mut vreg_range_nodes, blk_start_pt, blk_end_pt);
            }
        }

        // Track exact physical register occupancy backward through `blk`.
        let mut p_live = slice_at(p_live_out, b, 0);

        let mut p = to_idx(le);
        while p > to_idx(ls) {
            p -= 1;
            let p_u32 = u32_of(p).unwrap_or(0);
            let orig_u32 = slice_at(&lin_to_orig, p, 0);
            let orig = to_idx(orig_u32);
            let Some(op) = func.ops.get(orig) else {
                continue;
            };
            let fl = slice_at(&func.flags, orig, MInstFlags::NONE);
            let use_pt = p_u32.saturating_mul(2);
            let def_pt = use_pt.saturating_add(1);

            // 1. Physical busy spans at `def_pt` and `use_pt` (excluding call clobbers handled via `call_sites`).
            let (op_pu, op_pd) = explicit_phys_masks(op, &func.copy_pairs);
            let call = is_call_op(op, fl);
            let implicit = if call || matches!(*op, MOp::Ret) {
                implicit_uses.pop().ok_or(MRaError::InputMalformed(MVerifyError::ColumnLengthMismatch))?
            } else {
                0
            };
            let call_clob = if call {
                call_clobbers_bound.checked(orig_u32, blk)?.clobbered.0 | (1u64 << 30)
            } else {
                0
            };
            let busy_def = p_live | op_pd;
            live_through[orig] = p_live & !op_pd;
            busy[to_idx(def_pt)] = busy_def;
            p_live = (p_live & !(op_pd | call_clob)) | op_pu | implicit;
            // A fixed Stxr status must also exclude virtual src/base operands
            // that die here. It is not a use propagated to earlier points.
            let early = matches!(*op, MOp::Stxr { .. });
            busy[to_idx(use_pt)] = p_live | if early { op_pd } else { 0 };

            // 2. Virtual defs FIRST (backward order: shorten active range to `def_pt`).
            //    `Stxr` status register is architecturally early-clobber (must not alias `src`/`base`).
            let eff_def_pt = if early { use_pt } else { def_pt };
            visit_op_defs(op, &func.copy_pairs, |r| {
                if let MReg::V(v) = r {
                    let vi = to_idx(v.0);
                    if let Some(head) = vreg_range_heads.get_mut(vi) {
                        range_list_shorten_def(head, &mut vreg_range_nodes, blk_start_pt, eff_def_pt);
                    }
                    if let Some(meta) = vreg_meta.get_mut(vi) {
                        meta.def_count = meta.def_count.saturating_add(1);
                        meta.def_inst = orig_u32;
                        meta.def_lin = p_u32;
                        meta.def_block = blk.0;
                        meta.weight = meta.weight.saturating_add(eff_w);
                        if raw_w >= HOT_BLOCK_WEIGHT_MIN {
                            meta.flags |= VRegMeta::DEF_IN_HOT;
                        }
                    }
                }
            });

            // 3. Virtual uses SECOND (extend `[blk_start_pt, use_pt]`).
            visit_op_uses(op, &func.copy_pairs, |r| {
                if let MReg::V(v) = r {
                    let vi = to_idx(v.0);
                    if let Some(head) = vreg_range_heads.get_mut(vi) {
                        range_list_add(head, &mut vreg_range_nodes, blk_start_pt, use_pt);
                    }
                    if let Some(meta) = vreg_meta.get_mut(vi) {
                        meta.use_count = meta.use_count.saturating_add(1);
                        meta.weight = meta.weight.saturating_add(eff_w);
                        if raw_w >= HOT_BLOCK_WEIGHT_MIN {
                            meta.flags |= VRegMeta::USED_IN_HOT;
                        }
                        if raw_w > COLD_EXIT_WEIGHT_MAX {
                            meta.flags |= VRegMeta::USED_IN_NON_COLD;
                        }
                    }
                }
            });

            // 4. Coalescing hints from `Mov`, `FpAlu::Mov`, `VecAlu::Mov`, and `ParallelCopy`.
            collect_copy_hints(
                op,
                &func.copy_pairs,
                eff_w,
                edge,
                vreg_meta,
                &mut raw_copy_edges,
            );
        }
    }

    drop(call_clobbers_bound);
    drop(implicit_uses);

    // Operand visitors cannot return an error. Reject a node index that reached
    // the list sentinel before consuming the virtual range heads.
    u32_of(vreg_range_nodes.len()).ok_or(MRaError::FunctionTooLarge)?;

    // Soft coalescing hint for single-use narrow-masked entry parameters (`raw -> and/ubfm -> dst`)
    // so sub-32-bit entry args (`u8`/`u16`) stay in their incoming ABI register instead of
    // dirtying a scratch register.
    for (vi, &meta) in vreg_meta.iter().enumerate() {
        if meta.def_count == 1 && meta.def_inst != NONE_U32 && meta.def_block != NONE_U32 {
            let di = to_idx(meta.def_inst);
            if let Some(
                &MOp::LogicalImm { dst: MReg::V(vd), rn: MReg::V(vs), .. }
                | &MOp::Ubfm { dst: MReg::V(vd), rn: MReg::V(vs), .. },
            ) = func.ops.get(di) {
                if to_idx(vd.0) != vi || vd == vs {
                    continue;
                }
                let si = to_idx(vs.0);
                if vreg_meta.get(si).is_some_and(|smeta| smeta.use_count == 1
                    && smeta.fixed_hint_reg != NO_REG
                    && smeta.bank == meta.bank)
                {
                    let w = block_eff_weight(opts.block_weights, MBlock(meta.def_block));
                    raw_copy_edges.push((vd.0, vs.0, w));
                }
            }
        }
    }

    // Compact `vreg_range_heads` merged with pass-through `live_out` spans into contiguous CSR
    // `vreg_ranges`, and populate endpoints, spill penalties, interference and allocation flags.
    let mut vreg_ranges: Vec<(u32, u32), Alloc<'a>> = Vec::with_capacity_in(
        vreg_range_nodes.len().saturating_add(sparse_liveness.pass_through_ranges.len()),
        alloc,
    );
    for vi in 0..n_vregs {
        let start_idx = u32_of(vreg_ranges.len()).ok_or(MRaError::FunctionTooLarge)?;
        let pt_slice = match slice_at(vreg_to_global, vi, NONE_U32) {
            NONE_U32 => &[],
            g => {
                let gi = to_idx(g);
                let ps = to_idx(slice_at(&sparse_liveness.pass_through_off, gi, 0));
                let pe = to_idx(slice_at(&sparse_liveness.pass_through_off, gi + 1, 0));
                subslice(&sparse_liveness.pass_through_ranges, ps, pe)
            }
        };
        let mut cur_a = slice_at(vreg_range_heads, vi, NONE_U32);
        let mut pt_idx = 0usize;
        let max_steps = vreg_range_nodes.len().saturating_add(pt_slice.len());
        let mut steps = 0usize;
        while (cur_a != NONE_U32 || pt_idx < pt_slice.len()) && steps <= max_steps {
            steps += 1;
            let node_a = if cur_a != NONE_U32 {
                vreg_range_nodes.get(to_idx(cur_a)).copied()
            } else {
                None
            };
            let span_b = pt_slice.get(pt_idx).copied();
            let (s, e) = match (node_a, span_b) {
                (Some(na), Some((bs, be))) => {
                    if na.start <= bs {
                        cur_a = na.next;
                        (na.start, na.end)
                    } else {
                        pt_idx += 1;
                        (bs, be)
                    }
                }
                (Some(na), None) => {
                    cur_a = na.next;
                    (na.start, na.end)
                }
                (None, Some((bs, be))) => {
                    pt_idx += 1;
                    (bs, be)
                }
                (None, None) => break,
            };
            if vreg_ranges.len() > to_idx(start_idx) {
                let last = vreg_ranges.last_mut().ok_or(MRaError::FunctionTooLarge)?;
                if s <= last.1.saturating_add(1) {
                    last.1 = last.1.max(e);
                    continue;
                }
            }
            vreg_ranges.push((s, e));
        }
        let end_idx = u32_of(vreg_ranges.len()).ok_or(MRaError::FunctionTooLarge)?;
        let len = end_idx.saturating_sub(start_idx);
        let Some(meta) = vreg_meta.get_mut(vi) else {
            continue;
        };
        meta.range_start_idx = start_idx;
        meta.range_len = len;
        if meta.use_count > 0 && meta.def_count == 0 {
            return Err(MRaError::UndefinedVReg { vreg: VReg(u32_of(vi).unwrap_or(0)) });
        }
        if len == 0 {
            continue;
        }
        if meta.class.is_flags() {
            return Err(MRaError::UnsupportedVRegClass {
                vreg: VReg(u32_of(vi).unwrap_or(0)),
                class: meta.class,
            });
        }
        let slice = subslice(&vreg_ranges, to_idx(start_idx), to_idx(end_idx));
        let last_e = slice.last().map_or(0, |r| r.1);
        let mut live_len: u64 = 0;
        for &(rs, re) in slice {
            live_len = live_len.saturating_add(u64::from(re.saturating_sub(rs)).saturating_add(1));
        }
        meta.last_end = last_e;
        meta.length_penalty = (live_len / 8).min(48) as u8;

        if meta.def_count == 1 && meta.def_inst != NONE_U32 {
            let di = to_idx(meta.def_inst);
            let v = VReg(u32_of(vi).ok_or(MRaError::FunctionTooLarge)?);
            // Layout order alone cannot establish SP stability across CFG
            // edges. A local use can check the last SP write in O(1).
            let sp_unchanged = if last_sp_write == NONE_U32 {
                true
            } else {
                let write = sp_epoch[to_idx(last_e >> 1)];
                slice_at(vreg_to_global, vi, NONE_U32) == NONE_U32
                    && (write == NONE_U32 || write <= meta.def_lin)
            };
            let def_op = func.ops.get(di).ok_or(MRaError::FunctionTooLarge)?;
            // Rematerialization deletes the original site and can emit zero
            // or many copies. Keep anchored notes (including paired page
            // relocations) and virtual flag dependencies at their own site.
            if func.note_idx.get(di) == Some(&NO_NOTE)
                && func.vflag_def.get(di) == Some(&NO_VFLAG)
                && func.vflag_use.get(di) == Some(&NO_VFLAG)
                && is_rematerializable_def(
                    def_op,
                    slice_at(&func.flags, di, MInstFlags::NONE),
                    v,
                    meta.has(VRegMeta::USED_IN_HOT),
                    sp_unchanged,
                )
            {
                meta.flags |= VRegMeta::REMAT;
            }
        }
    }
    for site in call_sites.iter_mut() {
        // Reserve X17 for far stores/loads. GotSlot calls hold their target in X16.
        let pt = to_idx(site.def_pt);
        site.cold &= has_hot_cold_weights && (busy[pt - 1] | busy[pt]) & (1 << 17) == 0;
    }
    exclude_physical(vreg_meta, &vreg_ranges, &busy, &call_sites, alloc)?;
    drop(busy);
    drop(sp_epoch);

    // 4. Cold-exit live-range splitting detection:
    // Any single-def `VReg` defined outside hot blocks (`raw_weight < 8`), live across >= 1 hot
    // block (`raw_weight >= 8`), with ZERO uses in hot/non-cold blocks and >= 1 uses ONLY in cold
    // exit blocks (`raw_weight <= 1`), is split before the hot loop!
    let mut spills = SpillSlots::new(opts.spill_base_off);
    let mut stats = MRaStats::default();

    if has_hot_cold_weights {
        for (vi, meta) in vreg_meta.iter_mut().enumerate() {
            if meta.range_len == 0
                || meta.def_count != 1
                || meta.use_count == 0
                || meta.has(VRegMeta::USED_IN_HOT | VRegMeta::USED_IN_NON_COLD)
                || meta.def_block == NONE_U32
            {
                continue;
            }
            let def_w = block_raw_weight(opts.block_weights, MBlock(meta.def_block));
            if def_w >= HOT_BLOCK_WEIGHT_MIN {
                continue;
            }
            let g_u32 = slice_at(vreg_to_global, vi, NONE_U32);
            if g_u32 == NONE_U32 {
                continue;
            }
            let crosses_hot_block =
                slice_at(&sparse_liveness.vreg_crosses_hot, to_idx(g_u32), false);
            if crosses_hot_block {
                meta.flags |= VRegMeta::COLD_SPLIT;
                stats.vregs_cold_split = stats.vregs_cold_split.saturating_add(1);
                if let Some(slot) = alloc_loc.get_mut(vi) {
                    super::mra_chordal::spill(*meta, slot, &mut spills)?;
                }
            }
        }
    }

    // Walks stopped at a saturated boundary have incomplete live-through
    // information. Their whole-function home must be independent of it.
    for (g, &forced) in sparse_liveness.forced_spill.iter().enumerate() {
        if forced {
            let vi = to_idx(global_to_vreg[g]);
            if alloc_loc[vi] == AllocLoc::Unassigned {
                super::mra_chordal::spill(vreg_meta[vi], &mut alloc_loc[vi], &mut spills)?;
                stats.chordal.spills_inserted += 1;
            }
        }
    }

    // The compact ranges and exclusions carry the liveness facts into coloring.
    drop(vreg_range_nodes);
    drop(sparse_liveness);

    // -------------------------------------------------------------------------
    // Phase 4: Pressure Capping, Interference Graph, & Chordal Coloring
    // -------------------------------------------------------------------------
    drop(preorder);
    drop(global_defs);
    drop(upward_uses);
    drop(global_to_vreg);
    let (use_offsets, use_points) = build_u32_csr(n_vregs, &uses, alloc)?;
    drop(uses);
    super::mra_chordal::allocate::<PLANT_SKIP_CONFLICT_EDGE>(
        &use_offsets,
        &use_points,
        &raw_copy_edges,
        vreg_meta,
        &vreg_ranges,
        max_half_pt,
        &pools,
        alloc_loc,
        &mut spills,
        &mut stats,
        alloc,
    )?;
    observe(func, vreg_meta, &vreg_ranges, alloc_loc, block_lin_range);
    drop(use_offsets);
    drop(use_points);
    drop(raw_copy_edges);

    // Split at the clobber itself. The same register is valid on every incoming
    // edge and restored before every outgoing edge, including joins and latches.
    // Query only colored ranges: at most 16 such X registers cross any call.
    let mut cold_saves = Vec::new_in(alloc);
    let mut save_slots = Vec::new_in(alloc);
    if call_sites.iter().any(|site| site.cold) {
        cold_saves.resize(func.ops.len(), 0u16);
        for (&meta, &loc) in vreg_meta.iter().zip(alloc_loc.iter()) {
            let AllocLoc::Reg(PReg::Gpr(hw)) = loc else { continue };
            if hw >= 16 || !meta.has(VRegMeta::USED_IN_HOT) {
                continue;
            }
            let bit = 1u16 << hw;
            for &(start, end) in meta_ranges(&vreg_ranges, meta) {
                let first = call_sites.partition_point(|site| site.def_pt <= start);
                for site in &call_sites[first..] {
                    if site.def_pt > end {
                        break;
                    }
                    if site.cold && site.clobbers.clobbered.0 & u64::from(bit) != 0 {
                        let orig = to_idx(lin_to_orig[to_idx(site.def_pt / 2)]);
                        cold_saves[orig] |= bit;
                        // No two calls' local saves overlap. Reuse slots by register rank.
                        if to_idx(cold_saves[orig].count_ones()) > save_slots.len() {
                            save_slots.push(spills.alloc_slot(MemSize::X64)?);
                        }
                    }
                }
            }
        }
    }
    drop(call_sites);
    drop(lin_to_orig);
    drop(vreg_ranges);

    // Tally final per-`VReg` allocation stats, including cold splits.
    for (vi, &loc) in alloc_loc.iter().enumerate() {
        if !vreg_meta.get(vi).is_some_and(|m| m.range_len > 0) {
            continue;
        }
        match loc {
            AllocLoc::Reg(_) => {
                stats.vregs_allocated = stats.vregs_allocated.saturating_add(1);
            }
            AllocLoc::Remat { .. } => {
                stats.vregs_rematerialized = stats.vregs_rematerialized.saturating_add(1);
            }
            AllocLoc::Spill { .. } | AllocLoc::Unassigned => {}
        }
    }
    stats.spill_slots_used = spills.count;

    // -------------------------------------------------------------------------
    // Phase 5: Rewrite Every Block (ParallelCopy Lowering + Spills/Remats)
    // -------------------------------------------------------------------------
    let mut out = RewriteOut::new(
        func.ops.len().saturating_add(to_idx(spills.count).saturating_mul(3)),
        opts.spill_base_off,
        opts.spill_base_reg,
        spills.cur_rel_off,
        alloc,
    );
    let mut new_block_insts: Vec<(u32, u32), Alloc<'a>> = Vec::with_capacity_in(n_blocks, alloc);
    for _ in 0..n_blocks {
        new_block_insts.push((0, 0));
    }

    let mut pending = Vec::new_in(alloc);
    let mut copy_workspace = mra_fast::CopyWorkspace::new(opts.spill_base_off, alloc);

    for &blk in func.block_order.iter() {
        let b = to_idx(blk.0);
        let new_s = u32_of(out.ops.len()).ok_or(MRaError::FunctionTooLarge)?;
        let (orig_s, orig_e) = slice_at(&func.block_insts, b, (0, 0));

        for orig in to_idx(orig_s)..to_idx(orig_e) {
            let Some(&op) = func.ops.get(orig) else {
                continue;
            };
            let fl = slice_at(&func.flags, orig, MInstFlags::NONE);
            let vdef = slice_at(&func.vflag_def, orig, NO_VFLAG);
            let vuse = slice_at(&func.vflag_use, orig, NO_VFLAG);
            let note = slice_at(&func.note_idx, orig, NO_NOTE);

            if let MOp::ParallelCopy { start, len } = op {
                let inst = MInst(u32_of(orig).unwrap_or(NONE_U32));
                lower_parallel_copy(
                    inst,
                    live_through[orig] | u64::from(opts.reserved_gprs) | preg_mask(opts.spill_base_reg),
                    parallel_copy_pairs(&func.copy_pairs, start, len, inst)?,
                    alloc_loc,
                    vreg_meta,
                    &func.ops,
                    &func.note_idx,
                    &mut out,
                    &mut pending,
                    &mut copy_workspace,
                )?;
                stats.parallel_copies_lowered = stats.parallel_copies_lowered.saturating_add(1);
            } else {
                let mut bits = slice_at(&cold_saves, orig, 0);
                let saved = save_slots.iter().take(to_idx(bits.count_ones())).map(move |&off| {
                    let reg = PReg::Gpr(bits.trailing_zeros() as u8);
                    bits &= bits - 1;
                    (reg, off)
                });
                for (reg, off) in saved.clone() {
                    out.emit_spill_store(reg, off, MemSize::X64, PReg::X17)?;
                }
                rewrite_single_inst(
                    orig,
                    op,
                    fl,
                    vdef,
                    vuse,
                    note,
                    alloc_loc,
                    vreg_meta,
                    &func.ops,
                    &func.note_idx,
                    &mut out,
                    live_through[orig],
                    opts.reserved_gprs,
                )?;
                for (reg, off) in saved {
                    out.emit_spill_load(reg, off, MemSize::X64, PReg::X17)?;
                }
            }
        }

        let new_e = u32_of(out.ops.len()).ok_or(MRaError::FunctionTooLarge)?;
        slice_set(&mut new_block_insts, b, (new_s, new_e));
    }

    // Soundness invariant (Rule 53): every spill slot loaded anywhere in the function MUST have
    // at least one spill store writing it.
    for (slot_idx, &flags) in out.spill_flags.iter().enumerate() {
        if flags.has(SpillFlags::READ) && !flags.has(SpillFlags::WRITTEN) {
            let rel = u32_of(slot_idx).unwrap_or(0).saturating_mul(8);
            return Err(MRaError::UninitializedSpillSlot {
                off: opts.spill_base_off.saturating_add(rel),
            });
        }
    }

    // -------------------------------------------------------------------------
    // Phase 6: Finalize `MFunc` (`is_ssa = false`) & Compute Exact `CallClobbers`
    // -------------------------------------------------------------------------
    out.writes.check_sp_base(func, opts, &spills, alloc)?;
    func.ops = out.ops;
    func.flags = out.flags;
    func.vflag_def = out.vflag_def;
    func.vflag_use = out.vflag_use;
    func.note_idx = out.note_idx;
    func.block_insts = new_block_insts;
    func.copy_pairs.clear();
    func.is_ssa = false;

    out.writes.finish(func, opts, has_calls, RegSet(all_call_clobbers), &spills, stats)
    })
}

/// Records coalescing edges and physical-register hints from copy-like instructions (`Mov`,
/// `FpAlu::Mov`, `VecAlu::Mov`, and `ParallelCopy`) weighted by block frequency & back-edge priority.
fn collect_copy_hints(
    op: &MOp,
    copy_pairs: &[(MReg, MReg)],
    eff_w: u64,
    edge: BlockRaFlags,
    vreg_meta: &mut [VRegMeta],
    raw_copy_edges: &mut Vec<(u32, u32, u64), Alloc<'_>>,
) {
    let mut record_pair = |dst: MReg, src: MReg, v_w: u64, p_w: u64| match (dst, src) {
        (MReg::V(vd), MReg::V(vs)) => {
            if vd == vs {
                return;
            }
            let di = to_idx(vd.0);
            let si = to_idx(vs.0);
            if matches!((vreg_meta.get(di), vreg_meta.get(si)), (Some(dm), Some(sm)) if dm.bank == sm.bank) {
                raw_copy_edges.push((vd.0, vs.0, v_w));
            }
        }
        (MReg::V(v), MReg::P(p)) | (MReg::P(p), MReg::V(v)) => {
            let vi = to_idx(v.0);
            if let Some(meta) = vreg_meta.get_mut(vi) {
                match (meta.bank, p) {
                    (RegBank::Gpr, PReg::Gpr(hw)) | (RegBank::Fp, PReg::V(hw)) => {
                        meta.add_fixed_hint(hw, p_w);
                    }
                    (RegBank::Fp, PReg::Gpr(_)) | (RegBank::Gpr, PReg::V(_))
                    | (RegBank::Gpr | RegBank::Fp, PReg::Sp | PReg::Nzcv | PReg::Xzr) => {}
                }
            }
        }
        (MReg::P(_), MReg::P(_)) => {}
    };

    if let MOp::Mov { dst, src, .. }
        | MOp::FpAlu { op: FpAluOp::Mov, dst, rn: src, .. }
        | MOp::VecAlu { op: VecAluOp::Mov, dst, rn: src, .. } = *op
    {
        let v_w = eff_w.saturating_mul(2);
        let p_w = eff_w.saturating_mul(4);
        record_pair(dst, src, v_w, p_w);
    } else if let MOp::ParallelCopy { start, len } = *op {
        let s = to_idx(start);
        let e = s.saturating_add(usize::from(len)).min(copy_pairs.len());
        let pw = eff_w.saturating_mul(if edge.has(BlockRaFlags::HAS_BACKEDGE) { 8 } else { 4 });
        for &(dst, src) in subslice(copy_pairs, s, e) {
            record_pair(dst, src, pw, pw);
        }
        if edge.has(BlockRaFlags::HOT_BACKEDGE) {
            // A spilled block argument pays on *every* trip, even when its only
            // use is another edge copy. Use the latch frequency (already scaled
            // by loop depth in misel), with a floor for synthetic edge blocks.
            let cost = eff_w.max(u64::from(HOT_BLOCK_WEIGHT_MIN)).saturating_mul(4);
            for &(dst, src) in subslice(copy_pairs, s, e) {
                if let (MReg::V(d), MReg::V(s)) = (dst, src) {
                    for v in [d, s] {
                        let meta = &mut vreg_meta[to_idx(v.0)];
                        meta.weight = meta.weight.saturating_add(cost);
                        meta.flags |= VRegMeta::USED_IN_HOT;
                    }
                }
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Unit & Apple Silicon Hardware Execution Tests
// -----------------------------------------------------------------------------

#[cfg(test)]
pub(super) mod tests {
    use blaze_own::{Alloc, Vec};
    use blaze_tier::{CallClobbers, Os, Reg, RegSet};

    use super::{MRaOpts, allocate_mfunc, mov_imm_inst_cost};
    use crate::opt::mfunc::{
        DEFAULT_RET_LIVE_GPRS, MCond, MFunc, MFuncOpts, MInstFlags, MOp, MReg, MShift, PReg,
        VReg, VRegClass, mverify,
    };
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    use super::MRaOut;
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    use crate::opt::mfunc::{AddrMode, MemSize, NO_VFLAG, mencode};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    const VOID_RET_LIVE_GPRS: u32 = DEFAULT_RET_LIVE_GPRS & !0xff;

    // Most fixtures return a single integer in X0.
    fn new_ssa(os: Os) -> MFunc<'static> {
        MFunc::new(MFuncOpts {
            os,
            is_ssa: true,
            ret_live_gprs: VOID_RET_LIVE_GPRS | 1,
            alloc: test_alloc(),
        })
    }

    #[test]
    fn entry_use_cannot_be_satisfied_by_a_later_definition() {
        let mut f = new_ssa(Os::MacOs);
        let entry = f.new_block(false);
        let vreg = f.alloc_vreg(VRegClass::Gpr64);
        f.begin_block(entry);
        f.push_parallel_copy(&[(MReg::gpr(0), MReg::V(vreg)), (MReg::V(vreg), MReg::gpr(1))], MInstFlags::NONE);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(entry);
        assert_eq!(
            allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()).unwrap_err(),
            super::MRaError::UndefinedVReg { vreg },
        );
        assert!(f.is_ssa);
    }

    #[test]
    fn rejects_invalid_frame_bases_and_operands_without_optional_verification() {
        let mut f = new_ssa(Os::MacOs);
        let entry = f.new_block(false);
        f.begin_block(entry);
        let vreg = VReg(0);
        let inst = f.push_inst(
            MOp::Mov { dst: MReg::gpr(0), src: MReg::V(vreg), wide: true },
            MInstFlags::NONE,
        );
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(entry);
        let opts = MRaOpts { verify_ir: false, ..MRaOpts::default() };
        for spill_base_reg in [PReg::X16, PReg::X17, PReg::Gpr(32), PReg::V(0)] {
            assert_eq!(
                allocate_mfunc(&mut f, MRaOpts { spill_base_reg, ..opts }, test_alloc()).unwrap_err(),
                super::MRaError::InvalidSpillOffset { off: 0 },
            );
        }
        assert_eq!(
            allocate_mfunc(&mut f, opts, test_alloc()).unwrap_err(),
            super::MRaError::InputMalformed(super::MVerifyError::VRegOutOfBounds { inst, vreg }),
        );
        assert!(f.is_ssa);
    }

    /// Shared AAPCS64 harness for post-RA fixtures with SP-relative spills starting
    /// at offset zero. Save nonvolatile registers above the spills and restore them
    /// on every return. Each caller must match its fixture's signature and keep the
    /// executable and any indirect callees live through the last call.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    pub(in crate::opt) fn compile_executable(
        func: &MFunc<'static>,
        out: &MRaOut,
        alloc: Alloc<'static>,
    ) -> blaze_launch_rt::exec::Executable {
        // BLR writes LR even when the allocator has reserved it. Derive the
        // extra save from the body without replacing any reported save bits.
        let save_lr = func.ops.iter().enumerate().any(|(i, op)| super::is_call_op(op, func.flags[i]));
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
            .checked_mul(8).expect("saved bytes fit u32");
        let frame_bytes = out.spill_bytes.checked_add(saved_bytes)
            .and_then(|size| super::align_up(size, 16))
            .expect("test frame fits u32");

        let mut wrapped = MFunc::with_rebuild_capacity(func, false, 0, 0, alloc);
        for &align in func.block_align16.iter() {
            wrapped.new_block(align);
        }
        for (ord_pos, &blk) in func.block_order.iter().enumerate() {
            wrapped.begin_block(blk);
            if ord_pos == 0 && frame_bytes > 0 {
                let (ops, len) = super::frame_off_ops(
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
                    let (ops, len) = super::frame_off_ops(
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

    /// X0 has no explicit operand anywhere. Its only use is the ABI return.
    pub(in crate::opt) fn check_return_passthrough(
        mut allocate: impl FnMut(&mut MFunc<'static>, MRaOpts<'static>) -> super::MRaOut,
    ) {
        fn emit_store(f: &mut MFunc<'static>, imm: u64) {
            use crate::opt::mfunc::{AddrMode, MemSize};

            let tmp = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
            f.push_inst(MOp::MovImm { dst: tmp, imm, wide: true }, MInstFlags::NONE);
            f.push_inst(
                MOp::Str {
                    src: tmp,
                    addr: AddrMode::BaseOff { base: MReg::gpr(1), off: 0 },
                    size: MemSize::X64,
                },
                MInstFlags::MEM_WRITE,
            );
        }

        let alloc = test_alloc();
        for diamond in [false, true] {
            let mut f = new_ssa(Os::MacOs);
            f.ret_live_gprs = 1;
            let entry = f.new_block(false);
            f.begin_block(entry);
            let exit = if diamond {
                let left = f.new_block(false);
                let right = f.new_block(false);
                let join = f.new_block(false);
                f.push_inst(
                    MOp::Cbz { rt: MReg::gpr(2), target: right, wide: true },
                    MInstFlags::TERMINATOR,
                );
                f.end_block(entry);
                for (block, value) in [(left, 17), (right, 29)] {
                    f.begin_block(block);
                    emit_store(&mut f, value);
                    f.push_inst(MOp::B { target: join }, MInstFlags::TERMINATOR);
                    f.end_block(block);
                }
                f.begin_block(join);
                join
            } else {
                emit_store(&mut f, 17);
                entry
            };
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(exit);
            f.rebuild_cfg(alloc);
            // Prefer X0 over the usual X9 so the test exercises its exclusion.
            let opts = MRaOpts {
                scratch_gpr_order: Some([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
                verify_ir: true,
                ..MRaOpts::default()
            };
            let out = allocate(&mut f, opts);
            assert!(!f.is_ssa);
            assert_eq!(mverify(&f), Ok(()));
            let mut stores = 0;
            for op in f.ops.iter() {
                let (_, defs) = super::explicit_phys_masks(op, &f.copy_pairs);
                assert_eq!(defs & 1, 0, "incoming X0 overwritten by {op:?}, diamond={diamond}");
                if matches!(*op, MOp::Str {
                    addr: super::AddrMode::BaseOff { base: MReg::P(PReg::Gpr(1)), off: 0 }, ..
                }) {
                    stores += 1;
                }
            }
            assert_eq!(stores, if diamond { 2 } else { 1 });
            assert!(!out.clobbers.clobbers_gpr(0));

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = compile_executable(&f, &out, alloc);
                // SAFETY: AAPCS64 returns X0, stores one u64 through X1 and branches on X2.
                // The destination is live and aligned for the entire call.
                let run: extern "C" fn(u64, *mut u64, u64) -> u64 = unsafe { exec.as_fn() };
                let incoming = 0x1234_5678_9abc_def0u64;
                for selector in [0u64, 1] {
                    let mut stored = 0u64;
                    assert_eq!(run(incoming, &mut stored, selector), incoming);
                    assert_eq!(stored, if diamond && selector == 0 { 29 } else { 17 });
                }
            }
        }
    }

    #[test]
    fn incoming_x0_survives_a_local_store_until_return() {
        check_return_passthrough(|f, opts| allocate_mfunc(f, opts, test_alloc()).unwrap());
    }

    pub(in crate::opt) fn check_fp_return_passthrough(
        mut allocate: impl FnMut(&mut MFunc<'static>, MRaOpts<'static>) -> super::MRaOut,
    ) {
        use crate::opt::mfunc::{AddrMode, MemSize};

        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = VOID_RET_LIVE_GPRS;
        f.ret_live_fps = 1;
        let block = f.new_block(false);
        f.begin_block(block);
        // V0 follows the thirteen V16..V28 scratch registers in allocation order.
        let values = [(); 14].map(|()| MReg::V(f.alloc_vreg(VRegClass::Fp64)));
        for (off, &dst) in (0..).step_by(8).zip(values.iter()) {
            let addr = AddrMode::BaseOff { base: MReg::gpr(0), off };
            f.push_inst(MOp::Ldr { dst, addr, size: MemSize::D64, signed: false }, MInstFlags::MEM_READ);
        }
        for (off, src) in (0..).step_by(8).zip(values) {
            let addr = AddrMode::BaseOff { base: MReg::gpr(1), off };
            f.push_inst(MOp::Str { src, addr, size: MemSize::D64 }, MInstFlags::MEM_WRITE);
        }
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(block);
        f.rebuild_cfg(test_alloc());
        allocate(&mut f, MRaOpts { verify_ir: true, ..MRaOpts::default() });
        for op in f.ops.iter() {
            let (_, defs) = super::explicit_phys_masks(op, &f.copy_pairs);
            assert_eq!(defs & (1u64 << 32), 0, "incoming V0 overwritten by {op:?}");
        }
    }

    #[test]
    fn incoming_v0_survives_fourteen_live_fp_values() {
        check_fp_return_passthrough(|f, opts| allocate_mfunc(f, opts, test_alloc()).unwrap());
    }

    pub(in crate::opt) fn check_call_passthrough(
        mut allocate: impl FnMut(&mut MFunc<'static>, MRaOpts<'_>) -> super::MRaOut,
    ) {
        use crate::opt::mfunc::{AddrMode, MemSize};

        for split in [false, true] {
            let mut f = new_ssa(Os::MacOs);
            f.ret_live_gprs = VOID_RET_LIVE_GPRS;
            f.entry_live_phys = 1;
            let entry = f.new_block(false);
            f.begin_block(entry);
            let tmp = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
            f.push_inst(MOp::MovImm { dst: tmp, imm: 17, wide: true }, MInstFlags::NONE);
            let addr = AddrMode::BaseOff { base: MReg::gpr(1), off: 0 };
            f.push_inst(MOp::Str { src: tmp, addr, size: MemSize::X64 }, MInstFlags::MEM_WRITE);
            let exit = if split {
                let target = f.new_block(false);
                f.push_inst(MOp::B { target }, MInstFlags::TERMINATOR);
                f.end_block(entry);
                f.begin_block(target);
                target
            } else {
                entry
            };
            let call = f.push_inst(MOp::Bl, MInstFlags::CALL);
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(exit);
            f.rebuild_cfg(test_alloc());
            let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
            let opts = MRaOpts {
                scratch_gpr_order: Some([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
                call_clobbers: &calls,
                verify_ir: true,
                ..MRaOpts::default()
            };
            allocate(&mut f, opts);
            let bl = f.ops.iter().position(|op| matches!(op, MOp::Bl)).expect("missing call");
            let mut x0 = 42;
            for op in f.ops.iter().take(bl) {
                if let MOp::MovImm { dst: MReg::P(PReg::Gpr(0)), imm, .. } = *op {
                    x0 = imm;
                } else {
                    let (_, defs) = super::explicit_phys_masks(op, &f.copy_pairs);
                    assert_eq!(defs & 1, 0, "unexpected X0 write before BL by {op:?}");
                }
            }
            assert_eq!(x0, 42, "wrong argument at BL, split={split}");
        }
    }

    #[test]
    fn incoming_x0_survives_a_local_store_until_call() {
        check_call_passthrough(|f, opts| allocate_mfunc(f, opts, test_alloc()).unwrap());
    }

    #[test]
    fn mra_allocates_loop_with_coalescing_and_executes_on_apple_silicon() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);

        let v_n = func.alloc_vreg(VRegClass::Gpr64);
        let v_acc_init = func.alloc_vreg(VRegClass::Gpr64);
        let v_i_init = func.alloc_vreg(VRegClass::Gpr64);
        let v_acc = func.alloc_vreg(VRegClass::Gpr64);
        let v_i = func.alloc_vreg(VRegClass::Gpr64);
        let v_acc_next = func.alloc_vreg(VRegClass::Gpr64);
        let v_i_next = func.alloc_vreg(VRegClass::Gpr64);

        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_exit = func.new_block(false);

        // Entry: v_n = x0; v_acc = 0; v_i = 1; if v_n == 0 -> b_exit
        func.begin_block(b_entry);
        func.push_inst(
            MOp::Mov { dst: MReg::V(v_n), src: MReg::p(PReg::X0), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_acc_init), imm: 0, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_i_init), imm: 1, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_parallel_copy(
            &[
                (MReg::V(v_acc), MReg::V(v_acc_init)),
                (MReg::V(v_i), MReg::V(v_i_init)),
            ],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Cbz { rt: MReg::V(v_n), target: b_exit, wide: true },
            MInstFlags::TERMINATOR,
        );
        func.end_block(b_entry);

        // Loop: sum_{i=1..=n} i with SSA back-edge ParallelCopy!
        func.begin_block(b_loop);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_acc_next),
                rn: MReg::V(v_acc),
                rm: MReg::V(v_i),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_i_next),
                rn: MReg::V(v_i),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_parallel_copy(
            &[
                (MReg::V(v_acc), MReg::V(v_acc_next)),
                (MReg::V(v_i), MReg::V(v_i_next)),
            ],
            MInstFlags::NONE,
        );
        let cmp = func.push_inst(
            MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
            MInstFlags::NONE,
        );
        func.set_vflag_def(cmp, 0);
        let br = func.push_inst(
            MOp::BCond { cond: MCond::Ls, target: b_loop },
            MInstFlags::TERMINATOR,
        );
        func.set_vflag_use(br, 0);
        func.end_block(b_loop);

        // Exit: return v_acc in x0.
        func.begin_block(b_exit);
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_acc), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_exit);

        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { block_weights: &[1, 64, 1], ..MRaOpts::default() },
            alloc,
        )
        .expect("mra must succeed on SSA loop");

        assert!(!func.is_ssa);
        assert_eq!(out.spill_bytes, 0);
        assert_eq!(out.stats.spill_slots_used, 0);
        assert_eq!(out.stats.parallel_copies_lowered, 2);
        assert!(out.stats.vregs_coalesced >= 2, "loop back-edge copies must coalesce");
        assert_eq!(mverify(&func), Ok(()));

        // Verify the hot loop body has ZERO `Mov` copies left after coalescing!
        for i in func.block_inst_range(b_loop) {
            assert!(
                !matches!(func.ops[i], MOp::Mov { .. }),
                "loop back-edge ParallelCopy must coalesce with zero Movs in b_loop: {:?}",
                func.ops[i]
            );
        }

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&func, &out, alloc);
            // SAFETY: Valid AAPCS64 function taking `u64` in `X0` and returning `u64` in `X0`.
            let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
            for &n in &[0u64, 1, 2, 5, 10, 100, 1000] {
                assert_eq!(f(n), n * (n + 1) / 2);
            }
        }
    }

    #[test]
    fn mra_rematerializes_movimm_under_pressure_with_zero_spills() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);
        let b0 = func.new_block(false);

        let mut imm_vregs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(32, alloc);
        for _ in 0..32 {
            imm_vregs.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        func.begin_block(b0);
        for (k, &v) in imm_vregs.iter().enumerate() {
            let val = u64::try_from(k + 1).expect("k+1 fits u64");
            func.push_inst(
                MOp::MovImm { dst: MReg::V(v), imm: val, wide: true },
                MInstFlags::REMATERIALIZABLE,
            );
        }

        // Sum all 32 live `MovImm` vregs so all 32 are live simultaneously (> 26 allocatable GPRs).
        let mut acc = imm_vregs[0];
        for &v in &imm_vregs[1..] {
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
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);

        let out = allocate_mfunc(&mut func, MRaOpts::default(), alloc)
            .expect("mra must rematerialize 32 live MovImms");

        assert!(!func.is_ssa);
        assert!(
            out.stats.vregs_rematerialized > 0,
            "32 live MovImms must trigger rematerialization"
        );
        assert_eq!(out.stats.spill_slots_used, 0, "rematerialization must require zero spill slots");
        assert_eq!(out.spill_bytes, 0);
        assert_eq!(mverify(&func), Ok(()));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&func, &out, alloc);
            // SAFETY: Valid AAPCS64 function returning `u64` in `X0` with callee-saved regs preserved.
            let f: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
            assert_eq!(f(), 32 * 33 / 2);
        }
    }

    #[test]
    fn mra_spills_35_live_gprs_and_computes_exact_sum_on_hardware() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);
        let b0 = func.new_block(false);

        let v_base = func.alloc_vreg(VRegClass::Gpr64);
        let mut vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(35, alloc);
        for _ in 0..35 {
            vals.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        func.begin_block(b0);
        func.push_inst(
            MOp::Mov { dst: MReg::V(v_base), src: MReg::p(PReg::X0), wide: true },
            MInstFlags::NONE,
        );
        // Define 35 non-rematerializable runtime values: vals[k] = base + (k + 1).
        for k in 0..35 {
            let prev = if k == 0 { v_base } else { vals[k - 1] };
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(vals[k]),
                    rn: MReg::V(prev),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }

        // Sum all 35 live values simultaneously -> forces >= 9 real stack spills & reloads!
        let mut acc = vals[0];
        for &v in &vals[1..] {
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
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);

        let out = allocate_mfunc(&mut func, MRaOpts::default(), alloc)
            .expect("mra must spill 35 live GPRs cleanly");

        assert!(!func.is_ssa);
        assert!(out.stats.spill_slots_used >= 9, "35 live GPRs must spill >= 9 slots");
        assert!(out.spill_bytes >= 80 && (out.spill_bytes & 15) == 0);
        assert_ne!(out.used_callee_saved_gprs, 0);
        assert_eq!(mverify(&func), Ok(()));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&func, &out, alloc);
            // SAFETY: Valid AAPCS64 function taking `base: u64` and returning `35*base + 630`.
            let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
            for &base in &[0u64, 1, 7, 42, 1000] {
                let expected = 35u64.wrapping_mul(base).wrapping_add(35 * 36 / 2);
                assert_eq!(f(base), expected);
            }
        }
    }

    #[test]
    fn hot_loop_copy_only_state_survives_cold_call_pressure() {
        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        let entry = f.new_block(false);
        let header = f.new_block(false);
        let cold = f.new_block(false);
        let latch = f.new_block(false);
        let exit = f.new_block(false);
        let cursor = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        let len = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        let callee = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        let carried = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        let next = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        f.begin_block(entry);
        f.push_parallel_copy(&[
            (cursor, MReg::gpr(0)), (callee, MReg::gpr(1)), (len, MReg::gpr(2)),
        ], MInstFlags::NONE);
        f.push_inst(MOp::B { target: header }, MInstFlags::TERMINATOR);
        f.end_block(entry);
        f.begin_block(header);
        f.push_parallel_copy(&[(carried, len)], MInstFlags::NONE);
        f.push_inst(MOp::Cbz { rt: callee, target: latch, wide: true }, MInstFlags::TERMINATOR);
        f.end_block(header);
        f.begin_block(cold);
        let call = f.push_inst(MOp::Blr { target: callee }, MInstFlags::CALL);
        f.push_inst(MOp::B { target: latch }, MInstFlags::TERMINATOR);
        f.end_block(cold);
        f.begin_block(latch);
        f.push_inst(MOp::SubImm {
            dst: next, rn: cursor, imm12: 1, shift12: false, wide: true, sets_flags: false,
        }, MInstFlags::NONE);
        f.push_parallel_copy(&[(cursor, next), (len, carried)], MInstFlags::NONE);
        f.push_inst(MOp::Cbnz { rt: cursor, target: header, wide: true }, MInstFlags::TERMINATOR);
        f.end_block(latch);
        f.begin_block(exit);
        f.push_inst(MOp::Mov { dst: MReg::gpr(0), src: len, wide: true }, MInstFlags::NONE);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(exit);
        f.rebuild_cfg(alloc);
        // No callee registers are free, but cursor, callee and the copy-only length
        // all cross it. The synthetic latch has a lower weight than the header.
        let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
        let opts = MRaOpts {
            block_weights: &[2, 64, 1, 2, 1], call_clobbers: &calls,
            reserved_gprs: super::CALLEE_SAVED_GPR_MASK,
            ..MRaOpts::default()
        };
        let out = allocate_mfunc(&mut f, opts, alloc).unwrap();
        assert_eq!(out.stats.spill_slots_used, 3);
        for block in [entry, header, latch, exit] {
            for i in f.block_inst_range(block) {
                assert!(!matches!(f.ops[i], MOp::Str { .. } | MOp::Ldr { .. }), "{:?}", f.ops[i]);
            }
        }
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let junk = junk_callee(alloc);
            let code = compile_executable(&f, &out, alloc);
            // SAFETY: AAPCS64 (iterations, optional live callee, length), with LR saved.
            let run: extern "C" fn(u64, u64, u64) -> u64 = unsafe { code.as_fn() };
            for ptr in [0, junk.code_address()] {
                assert_eq!(run(5, ptr, 0x1234_5678_9abc_def0), 0x1234_5678_9abc_def0);
            }
        }
    }

    #[test]
    fn hot_diamond_saves_the_selected_argument_only_at_the_cold_call() {
        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        let entry = f.new_block(false);
        let left = f.new_block(false);
        let right = f.new_block(false);
        let join = f.new_block(false);
        let cold = f.new_block(false);
        let exit = f.new_block(false);
        let chosen = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        f.begin_block(entry);
        f.push_inst(MOp::Cbz { rt: MReg::gpr(0), target: right, wide: true }, MInstFlags::TERMINATOR);
        f.end_block(entry);
        for (block, input) in [(left, 2), (right, 3)] {
            f.begin_block(block);
            f.push_parallel_copy(&[(chosen, MReg::gpr(input))], MInstFlags::NONE);
            f.push_inst(MOp::B { target: join }, MInstFlags::TERMINATOR);
            f.end_block(block);
        }
        f.begin_block(join);
        f.push_inst(MOp::Cbz { rt: MReg::gpr(1), target: exit, wide: true }, MInstFlags::TERMINATOR);
        f.end_block(join);
        f.begin_block(cold);
        let call = f.push_inst(MOp::Blr { target: MReg::gpr(1) }, MInstFlags::CALL);
        f.push_inst(MOp::B { target: exit }, MInstFlags::TERMINATOR);
        f.end_block(cold);
        f.begin_block(exit);
        f.push_inst(MOp::Mov { dst: MReg::gpr(0), src: chosen, wide: true }, MInstFlags::NONE);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(exit);
        f.rebuild_cfg(alloc);
        let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
        let out = allocate_mfunc(&mut f, MRaOpts {
            block_weights: &[64, 32, 32, 64, 1, 64], call_clobbers: &calls,
            reserved_gprs: super::CALLEE_SAVED_GPR_MASK,
            ..MRaOpts::default()
        }, alloc).unwrap();
        assert_eq!(out.stats.spill_slots_used, 1);
        assert_eq!(f.ops.iter().filter(|op| matches!(op, MOp::Ldr { .. } | MOp::Str { .. })).count(), 2);
        assert!(matches!(&f.ops[f.block_inst_range(cold)],
            [MOp::Str { src, addr: a, .. }, MOp::Blr { .. }, MOp::Ldr { dst, addr: b, .. }, MOp::B { .. }]
            if src == dst && a == b));
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let junk = junk_callee(alloc);
            let code = compile_executable(&f, &out, alloc);
            // SAFETY: AAPCS64 (selector, optional live callee, left, right), with LR saved.
            let run: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { code.as_fn() };
            for ptr in [0, junk.code_address()] {
                assert_eq!(run(1, ptr, 17, 23), 17);
                assert_eq!(run(0, ptr, 17, 23), 23);
            }
        }
    }

    #[test]
    fn mra_cold_exit_splitting_keeps_hot_loop_spill_free() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);

        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_hot_exit = func.new_block(false);
        let b_cold_exit = func.new_block(false);

        let v_n = func.alloc_vreg(VRegClass::Gpr64);
        let v_flag = func.alloc_vreg(VRegClass::Gpr64);

        // 14 cold-exit-only non-rematerializable values (zero uses in `b_loop`, only used in `b_cold_exit`).
        let mut cold_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(14, alloc);
        for _ in 0..14 {
            cold_vals.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        // 18 hot loop values (all live & used inside `b_loop`). Total live across `b_loop` = 14 + 18 + 4 = 36 > 26!
        let mut hot_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(18, alloc);
        for _ in 0..18 {
            hot_vals.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        let v_zero = func.alloc_vreg(VRegClass::Gpr64);
        let v_acc = func.alloc_vreg(VRegClass::Gpr64);
        let v_i = func.alloc_vreg(VRegClass::Gpr64);

        // Entry (weight 2): build 14 cold-exit values & 18 hot loop values.
        func.begin_block(b_entry);
        func.push_inst(
            MOp::Mov { dst: MReg::V(v_n), src: MReg::p(PReg::X0), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Mov { dst: MReg::V(v_flag), src: MReg::p(PReg::X1), wide: true },
            MInstFlags::NONE,
        );
        for (k, &cv) in cold_vals.iter().enumerate() {
            let add_imm = u16::try_from((k + 1) * 10).expect("cold offset fits imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(cv),
                    rn: MReg::V(v_flag),
                    imm12: add_imm,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        for k in 0..18 {
            let prev = if k == 0 { v_n } else { hot_vals[k - 1] };
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(hot_vals[k]),
                    rn: MReg::V(prev),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(v_zero)), (MReg::V(v_i), MReg::V(v_zero))],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Cbz { rt: MReg::V(v_n), target: b_hot_exit, wide: true },
            MInstFlags::TERMINATOR,
        );
        func.end_block(b_entry);

        // Hot loop (weight 64): sums all 18 `hot_vals` into `v_acc` every iteration.
        func.begin_block(b_loop);
        let mut cur_acc = v_acc;
        for &hv in hot_vals.iter() {
            let next_acc = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next_acc),
                    rn: MReg::V(cur_acc),
                    rm: MReg::V(hv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            cur_acc = next_acc;
        }
        let v_i_next = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_i_next),
                rn: MReg::V(v_i),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(cur_acc)), (MReg::V(v_i), MReg::V(v_i_next))],
            MInstFlags::NONE,
        );
        let cmp = func.push_inst(
            MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
            MInstFlags::NONE,
        );
        func.set_vflag_def(cmp, 0);
        let br = func.push_inst(
            MOp::BCond { cond: MCond::Lo, target: b_loop },
            MInstFlags::TERMINATOR,
        );
        func.set_vflag_use(br, 0);
        func.end_block(b_loop);

        // Hot exit (weight 2): if `v_flag != 0` branch to `b_cold_exit`, else return `v_acc`.
        func.begin_block(b_hot_exit);
        func.push_inst(
            MOp::Cbnz { rt: MReg::V(v_flag), target: b_cold_exit, wide: true },
            MInstFlags::TERMINATOR,
        );
        func.end_block(b_hot_exit);

        let b_ret_hot = func.new_block(false);
        func.begin_block(b_ret_hot);
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_acc), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_ret_hot);

        // Cold exit (weight 1): adds all 14 `cold_vals` to `v_acc` and returns.
        func.begin_block(b_cold_exit);
        let mut cold_acc = v_acc;
        for &cv in cold_vals.iter() {
            let next_cold = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next_cold),
                    rn: MReg::V(cold_acc),
                    rm: MReg::V(cv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            cold_acc = next_cold;
        }
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(cold_acc), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_cold_exit);

        // Block order: [b_entry(0), b_loop(1), b_hot_exit(2), b_ret_hot(4), b_cold_exit(3)]
        // Weights indexed by MBlock id: 0=entry(2), 1=loop(64), 2=hot_exit(2), 3=cold_exit(1), 4=ret_hot(2).
        let weights = [2u32, 64, 2, 1, 2];
        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { block_weights: &weights, ..MRaOpts::default() },
            alloc,
        )
        .expect("mra with cold-exit splitting must succeed");

        assert!(!func.is_ssa);
        assert!(
            out.stats.vregs_cold_split >= 14,
            "all 14 cold-exit-only vregs must be cold-split, got {}",
            out.stats.vregs_cold_split
        );
        assert_eq!(mverify(&func), Ok(()));

        // Prove the hot loop `b_loop` has ZERO spill loads or spill stores!
        for i in func.block_inst_range(b_loop) {
            assert!(
                !matches!(func.ops[i], MOp::Ldr { .. } | MOp::Str { .. }),
                "hot loop must remain 100% spill-free, found {:?}",
                func.ops[i]
            );
        }

        // Verify `b_cold_exit` actually reloads the cold-split values!
        let mut cold_reloads = 0u32;
        for i in func.block_inst_range(b_cold_exit) {
            if matches!(func.ops[i], MOp::Ldr { .. }) {
                cold_reloads += 1;
            }
        }
        assert!(cold_reloads >= 14, "cold exit must reload the split values");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&func, &out, alloc);
            // SAFETY: Valid AAPCS64 function `(n, take_cold) -> u64`.
            let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
            let hot_sum_per_iter = |n: u64| -> u64 {
                // hot_vals[k] = n + (k + 1) for k in 0..18 => sum = 18*n + 18*19/2 = 18*n + 171
                18u64.wrapping_mul(n).wrapping_add(171)
            };
            let cold_bonus = |flag: u64| -> u64 {
                // cold_vals[k] = flag + 10*(k + 1) for k in 0..14 => sum = 14*flag + 10*(14*15/2) = 14*flag + 1050
                14u64.wrapping_mul(flag).wrapping_add(1050)
            };
            for &n in &[0u64, 1, 5, 20] {
                let expected_hot = n.wrapping_mul(hot_sum_per_iter(n));
                assert_eq!(f(n, 0), expected_hot);
                assert_eq!(f(n, 1), expected_hot.wrapping_add(cold_bonus(1)));
                assert_eq!(f(n, 7), expected_hot.wrapping_add(cold_bonus(7)));
            }
        }
    }

    #[test]
    fn mra_parallel_copy_breaks_4_reg_cycle_and_executes_on_hardware() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);
        let b0 = func.new_block(false);

        let v_a = func.alloc_vreg(VRegClass::Gpr64);
        let v_b = func.alloc_vreg(VRegClass::Gpr64);
        let v_c = func.alloc_vreg(VRegClass::Gpr64);
        let v_d = func.alloc_vreg(VRegClass::Gpr64);
        let v_s1 = func.alloc_vreg(VRegClass::Gpr64);
        let v_s2 = func.alloc_vreg(VRegClass::Gpr64);
        let v_s3 = func.alloc_vreg(VRegClass::Gpr64);

        // 4-register permutation cycle: `(x0, x1, x2, x3) <- (x1, x2, x3, x0)` via `ParallelCopy`.
        func.begin_block(b0);
        func.push_parallel_copy(
            &[
                (MReg::p(PReg::X0), MReg::p(PReg::X1)),
                (MReg::p(PReg::X1), MReg::p(PReg::X2)),
                (MReg::p(PReg::X2), MReg::p(PReg::X3)),
                (MReg::p(PReg::X3), MReg::p(PReg::X0)),
            ],
            MInstFlags::NONE,
        );
        // Pack rotated `(x0, x1, x2, x3)` into `x0 = x0 + (x1 << 8) + (x2 << 16) + (x3 << 24)`.
        func.push_inst(MOp::Mov { dst: MReg::V(v_a), src: MReg::p(PReg::X0), wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Mov { dst: MReg::V(v_b), src: MReg::p(PReg::X1), wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Mov { dst: MReg::V(v_c), src: MReg::p(PReg::X2), wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Mov { dst: MReg::V(v_d), src: MReg::p(PReg::X3), wide: true }, MInstFlags::NONE);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_s1),
                rn: MReg::V(v_a),
                rm: MReg::V(v_b),
                shift: Some(MShift::Lsl(8)),
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_s2),
                rn: MReg::V(v_s1),
                rm: MReg::V(v_c),
                shift: Some(MShift::Lsl(16)),
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_s3),
                rn: MReg::V(v_s2),
                rm: MReg::V(v_d),
                shift: Some(MShift::Lsl(24)),
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_s3), wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);

        let out = allocate_mfunc(&mut func, MRaOpts::default(), alloc)
            .expect("mra must break 4-reg ParallelCopy cycle");

        assert!(!func.is_ssa);
        assert_eq!(out.stats.parallel_copies_lowered, 1);
        assert_eq!(out.spill_bytes, 0);
        assert_eq!(mverify(&func), Ok(()));
        // Cycle breaking uses `X16`, which must appear in the exact `CallClobbers` summary!
        assert!(out.clobbers.clobbers_gpr(16));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&func, &out, alloc);
            // SAFETY: Valid AAPCS64 frameless leaf taking 4 `u64` args and returning packed `u64`.
            let f: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
            // `(a, b, c, d)` rotated -> `(b, c, d, a)` -> `b + (c << 8) + (d << 16) + (a << 24)`.
            assert_eq!(f(1, 2, 3, 4), 2 + (3 << 8) + (4 << 16) + (1 << 24));
            assert_eq!(
                f(0x11, 0x22, 0x33, 0x44),
                0x22 + (0x33 << 8) + (0x44 << 16) + (0x11 << 24)
            );
        }
    }

    #[test]
    fn physical_masks_stop_at_kills_in_both_directions() {
        use super::{BlockRaFlags, LivenessPhase, propagate_phys};

        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = VOID_RET_LIVE_GPRS;
        let a = f.new_block(false);
        let b = f.new_block(false);
        let c = f.new_block(false);
        for (block, target) in [(a, b), (b, c), (c, a)] {
            f.begin_block(block);
            f.push_inst(MOp::B { target }, MInstFlags::TERMINATOR);
            f.end_block(block);
        }
        f.rebuild_cfg(alloc);
        let mut flags = [BlockRaFlags::NONE; 3];
        let mut work = Vec::new_in(alloc);
        for (phase, expected) in [
            (LivenessPhase::PhysDefReach, [2u64, 3, 2]),
            (LivenessPhase::PhysLive, [2, 3, 3]),
        ] {
            let mut sent = [3, 0, 0];
            let mut received = [0; 3];
            propagate_phys(&f, phase, &mut sent, &[0, 1, 0], &mut received, &mut flags, &mut work)
                .expect("one surviving bit goes around the cycle");
            assert_eq!(received, expected);
            assert!(work.is_empty());
        }
    }

    #[test]
    fn internal_fast_argument_survives_intervening_virtual_definition() {
        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = VOID_RET_LIVE_GPRS;
        let block = f.new_block(false);
        let tmp = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        f.begin_block(block);
        f.push_inst(MOp::Mov { dst: MReg::gpr(9), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);
        f.push_inst(
            MOp::AddImm {
                dst: tmp, rn: MReg::gpr(1), imm12: 1, shift12: false, wide: true, sets_flags: false,
            },
            MInstFlags::NONE,
        );
        f.push_inst(MOp::Mov { dst: MReg::gpr(2), src: tmp, wide: true }, MInstFlags::NONE);
        let call = f.push_inst(MOp::Bl, MInstFlags::CALL);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(block);

        let calls = [(call.0, CallClobbers::EMPTY)];
        let opts = MRaOpts { call_clobbers: &calls, verify_ir: true, ..MRaOpts::default() };
        let mut protected = false;
        super::allocate_mfunc_with::<false>(&mut f, opts, alloc, |_, meta, _, _, _| {
            protected = meta[0].forbidden_phys.contains(Reg(9));
        }).unwrap();
        assert!(protected);
    }

    #[test]
    fn successor_return_uses_declared_gprs_independently_of_call_defs() {
        let alloc = test_alloc();
        for (defs_gpr, result) in [(0u32, 0u32), (0, 1), (1, 0), (1, 1)] {
            let mut f = new_ssa(Os::MacOs);
            f.ret_live_gprs = VOID_RET_LIVE_GPRS | result;
            let entry = f.new_block(false);
            let exit = f.new_block(false);
            let tmp = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
            f.begin_block(entry);
            let call = f.push_inst(
                MOp::RawWord {
                    word: 0x9400_0000, defs_gpr, uses_gpr: 0, defs_fp: 0, uses_fp: 0,
                    writes_flags: true, reads_flags: false, is_mem_barrier: true,
                },
                MInstFlags::CALL,
            );
            f.push_inst(MOp::B { target: exit }, MInstFlags::TERMINATOR);
            f.end_block(entry);
            f.begin_block(exit);
            f.push_inst(
                MOp::AddImm {
                    dst: tmp, rn: MReg::gpr(9), imm12: 1, shift12: false, wide: true, sets_flags: false,
                },
                MInstFlags::NONE,
            );
            f.push_inst(MOp::Mov { dst: MReg::gpr(10), src: tmp, wide: true }, MInstFlags::NONE);
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(exit);
            f.rebuild_cfg(alloc);

            let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
            let opts = MRaOpts { call_clobbers: &calls, verify_ir: true, ..MRaOpts::default() };
            let mut forbidden = None;
            super::allocate_mfunc_with::<false>(&mut f, opts, alloc, |_, meta, _, _, _| {
                forbidden = Some(meta[0].forbidden_phys.0 & 1);
            }).unwrap();
            assert_eq!(forbidden, Some(u64::from(result)), "defs_gpr={defs_gpr}");
        }
    }

    #[test]
    fn call_rows_ignore_invalid_indices_and_keep_the_last_duplicate() {
        use super::{BoundCallClobbers, MRaError};
        use crate::opt::mfunc::MInst;

        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = VOID_RET_LIVE_GPRS;
        let block = f.new_block(false);
        let mut rows = [(u32::MAX, CallClobbers::C_ABI_ARM64); 9];
        rows[0] = (0, CallClobbers::C_ABI_ARM64);
        rows[1] = (1, CallClobbers::EMPTY);
        rows[7] = (0, CallClobbers::EMPTY);
        for n in [8, 9] {
            let bound = BoundCallClobbers::bind(&f, &rows[..n], alloc).unwrap();
            assert_eq!(bound.lookup(0), None);
        }
        f.begin_block(block);
        f.push_inst(MOp::Bl, MInstFlags::CALL);
        f.end_block(block);
        for n in [8, 9] {
            let bound = BoundCallClobbers::bind(&f, &rows[..n], alloc).unwrap();
            assert_eq!(bound.checked(0, block), Ok(CallClobbers::EMPTY));
            for i in [1, u32::MAX] {
                assert_eq!(bound.checked(i, block), Err(MRaError::MissingCallClobbers {
                    inst: MInst(i), block,
                }));
            }
        }
    }

    #[test]
    fn crossed_calls_match_linear_union_including_trailing_calls() {
        use super::{BoundCallClobbers, CallSite, VRegMeta, exclude_physical};
        use crate::opt::mfunc::MInst;

        let alloc = test_alloc();
        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = VOID_RET_LIVE_GPRS;
        let block = f.new_block(false);
        f.begin_block(block);
        let mut rows = Vec::new_in(alloc);
        let mut sites = Vec::new_in(alloc);
        for i in 0..17u32 {
            let call = f.push_inst(MOp::Bl, MInstFlags::CALL);
            let clobbers = CallClobbers { clobbered: RegSet(1u64 << i) };
            rows.push((call.0, clobbers));
            sites.push(CallSite { def_pt: 2 * i + 1, clobbers, cold: false });
        }
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(block);
        rows.reverse();
        let bound = BoundCallClobbers::bind(&f, &rows, alloc).unwrap();
        for &(i, mask) in rows.iter() {
            assert_eq!(bound.checked(i, block), Ok(mask));
        }
        assert_eq!(bound.checked(17, block), Err(super::MRaError::MissingCallClobbers {
            inst: MInst(17), block,
        }));
        let mut meta = Vec::new_in(alloc);
        let mut ranges = Vec::new_in(alloc);
        for start in 0..=34 {
            for end in start..=34 {
                let mut m = VRegMeta::new(VRegClass::Gpr64);
                m.range_start_idx = u32::try_from(ranges.len()).unwrap();
                m.range_len = 1;
                meta.push(m);
                ranges.push((start, end));
            }
        }
        for n in [0, 1, 8, 9, 16, 17] {
            let calls = &sites[..n];
            for m in meta.iter_mut() {
                m.forbidden_phys = RegSet::EMPTY;
            }
            exclude_physical(&mut meta, &ranges, &[0; 35], calls, alloc).unwrap();
            for (m, &(start, end)) in meta.iter().zip(ranges.iter()) {
                let mut expected = 0;
                for c in calls {
                    if start < c.def_pt && c.def_pt <= end {
                        expected |= c.clobbers.clobbered.0;
                    }
                }
                assert_eq!(m.forbidden_phys.0, expected);
            }
        }
        let mut wide = VRegMeta::new(VRegClass::Vec128);
        wide.range_len = 1;
        let mut scalar = VRegMeta::new(VRegClass::Fp64);
        scalar.range_len = 1;
        let mut values = [wide, scalar];
        let call = CallSite { def_pt: 3, clobbers: CallClobbers::EMPTY, cold: false };
        exclude_physical(&mut values, &[(1, 3)], &[0; 4], &[call], alloc).unwrap();
        assert_eq!(values[0].forbidden_phys.0, 0xffu64 << 40);
        assert_eq!(values[1].forbidden_phys.0, 0);
    }

    #[test]
    fn live_across_call_has_distinct_preserved_registers_or_slots() {
        use crate::opt::mfunc::{AddrMode, MemSize};

        let alloc = test_alloc();
        for fast_mode in [false, true] {
            for count in [2u16, 12] {
                let mut f = new_ssa(Os::MacOs);
                let block = f.new_block(false);
                f.begin_block(block);
                let mut values = Vec::with_capacity_in(usize::from(count), alloc);
                for imm12 in 1..=count {
                    let dst = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
                    values.push(dst);
                    f.push_inst(
                        MOp::AddImm { dst, rn: MReg::gpr(0), imm12, shift12: false, wide: true, sets_flags: false },
                        MInstFlags::NONE,
                    );
                }
                let call = f.push_inst(MOp::Bl, MInstFlags::CALL);
                let mut rn = values[0];
                for &rm in values.iter().skip(1) {
                    let dst = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
                    f.push_inst(
                        MOp::AddReg { dst, rn, rm, shift: None, wide: true, sets_flags: false },
                        MInstFlags::NONE,
                    );
                    rn = dst;
                }
                f.push_inst(MOp::Mov { dst: MReg::gpr(0), src: rn, wide: true }, MInstFlags::NONE);
                f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
                f.end_block(block);
                let calls = [(call.0, CallClobbers::C_ABI_ARM64)];
                let opts = MRaOpts { fast_mode, call_clobbers: &calls, verify_ir: true, ..MRaOpts::default() };
                let out = allocate_mfunc(&mut f, opts, alloc).unwrap();
                assert_eq!(out.spill_bytes % 16, 0);
                if count == 2 {
                    assert_eq!(out.spill_bytes, 0);
                } else {
                    assert!(out.stats.spill_slots_used >= 2);
                }

                // Walk backwards through the rewritten moves and reloads. At the call
                // every input to the reduction must occupy a distinct surviving location.
                let mut regs = 1u64; // return value in X0
                let mut slots = 0u64;
                let mut saw_call = false;
                for op in f.ops.iter().rev() {
                    if matches!(op, MOp::Bl) {
                        assert_eq!(regs & CallClobbers::C_ABI_ARM64.clobbered.0, 0);
                        assert_eq!(regs.count_ones() + slots.count_ones(), u32::from(count));
                        saw_call = true;
                    }
                    if let MOp::AddReg { rn, rm, .. } = *op {
                        assert_ne!(rn, rm);
                    }
                    if let MOp::Ldr { addr: AddrMode::BaseOff { off, .. }, size: MemSize::X64, .. }
                        | MOp::Str { addr: AddrMode::BaseOff { off, .. }, size: MemSize::X64, .. } = *op
                    {
                        let byte = u32::try_from(off).unwrap();
                        assert!(byte < out.spill_bytes && byte % 8 == 0 && byte / 8 < 64);
                        let bit = 1u64 << (byte / 8);
                        if matches!(op, MOp::Ldr { .. }) {
                            slots |= bit;
                        } else {
                            slots &= !bit;
                        }
                    }
                    let (uses, defs) = super::explicit_phys_masks(op, &[]);
                    regs = (regs & !defs) | uses;
                }
                assert!(saw_call);
                assert_eq!(slots, 0, "every reload must have a preceding store");
            }
        }
    }

    /// A call with no clobber row is refused, naming the call and its block. Removing the
    /// `MRaError::MissingCallClobbers` return in `BoundCallClobbers::checked` (the old route assumed
    /// `CallClobbers::C_ABI_ARM64`) makes the first assertion fail; the second shows the same
    /// function allocates once the row is given.
    #[test]
    fn mra_refuses_call_without_clobber_row() {
        let alloc = test_alloc();
        let build = || {
            let mut f = new_ssa(Os::MacOs);
            let b0 = f.new_block(false);
            let v_live = f.alloc_vreg(VRegClass::Gpr64);
            f.begin_block(b0);
            f.push_inst(MOp::Mov { dst: MReg::V(v_live), src: MReg::p(PReg::X0), wide: true }, MInstFlags::NONE);
            let bl = f.push_inst(MOp::Bl, MInstFlags::CALL);
            f.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_live), wide: true }, MInstFlags::NONE);
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(b0);
            (f, b0, bl)
        };

        let (mut f_missing, b0, bl) = build();
        assert_eq!(
            allocate_mfunc(&mut f_missing, MRaOpts::default(), alloc).map(|_| ()),
            Err(super::MRaError::MissingCallClobbers { inst: bl, block: b0 }),
        );

        let (mut f_given, _, bl) = build();
        let table = [(bl.0, CallClobbers::C_ABI_ARM64)];
        allocate_mfunc(&mut f_given, MRaOpts { call_clobbers: &table, ..MRaOpts::default() }, alloc)
            .expect("a call with a clobber row allocates");
    }

    #[test]
    fn mra_respects_ipra_call_clobbers_x29_leaf_and_fp_parallel_copy_cycle() {
        let alloc = test_alloc();

        // 1. IPRA custom `call_clobbers`: callee only clobbers `X0`, preserving `X9..X15`!
        //    A live vreg crossing `Bl` must stay in an IPRA-preserved scratch GPR (`used_callee_saved_gprs == 0`).
        let mut f_ipra = new_ssa(Os::MacOs);
        let b0 = f_ipra.new_block(false);
        let v_live = f_ipra.alloc_vreg(VRegClass::Gpr64);
        let v_sum = f_ipra.alloc_vreg(VRegClass::Gpr64);
        f_ipra.begin_block(b0);
        f_ipra.push_inst(MOp::Mov { dst: MReg::V(v_live), src: MReg::p(PReg::X0), wide: true }, MInstFlags::NONE);
        let bl_inst = f_ipra.push_inst(MOp::Bl, MInstFlags::CALL);
        f_ipra.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_sum),
                rn: MReg::V(v_live),
                rm: MReg::p(PReg::X0),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        f_ipra.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_sum), wide: true }, MInstFlags::NONE);
        f_ipra.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f_ipra.end_block(b0);

        let custom_clob = CallClobbers { clobbered: RegSet::EMPTY.with(Reg(0)) };
        let clob_table = [(bl_inst.0, custom_clob)];
        let out_ipra = allocate_mfunc(
            &mut f_ipra,
            MRaOpts { call_clobbers: &clob_table, ..MRaOpts::default() },
            alloc,
        )
        .expect("IPRA allocation must succeed");
        assert_eq!(out_ipra.used_callee_saved_gprs, 0, "IPRA-preserved scratch X9 must avoid callee-saved regs");
        assert!(out_ipra.clobbers.clobbers_gpr(0));
        assert!(out_ipra.clobbers.clobbers_gpr(9));
        assert!(out_ipra.clobbers.clobbers_gpr(30));
        assert_eq!(mverify(&f_ipra), Ok(()));

        // 2. `allow_x29_leaf`: 27 simultaneously live non-remat GPRs fit in 0 spills with X29 enabled!
        let mut f_leaf = new_ssa(Os::MacOs);
        let lb0 = f_leaf.new_block(false);
        let v_in = f_leaf.alloc_vreg(VRegClass::Gpr64);
        let mut gprs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(27, alloc);
        for _ in 0..27 {
            gprs.push(f_leaf.alloc_vreg(VRegClass::Gpr64));
        }
        f_leaf.begin_block(lb0);
        f_leaf.push_inst(MOp::Mov { dst: MReg::V(v_in), src: MReg::p(PReg::X0), wide: true }, MInstFlags::NONE);
        for k in 0..27 {
            let prev = if k == 0 { v_in } else { gprs[k - 1] };
            f_leaf.push_inst(
                MOp::AddImm {
                    dst: MReg::V(gprs[k]),
                    rn: MReg::V(prev),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        let mut acc = gprs[0];
        for &v in &gprs[1..] {
            let next = f_leaf.alloc_vreg(VRegClass::Gpr64);
            f_leaf.push_inst(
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
        f_leaf.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true }, MInstFlags::NONE);
        f_leaf.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f_leaf.end_block(lb0);

        let out_leaf = allocate_mfunc(
            &mut f_leaf,
            MRaOpts { allow_x29_leaf: true, ..MRaOpts::default() },
            alloc,
        )
        .expect("27-GPR leaf with allow_x29_leaf must succeed");
        assert_eq!(out_leaf.stats.spill_slots_used, 0, "X29 as 27th GPR must keep 27 live GPRs spill-free");
        assert_ne!(out_leaf.used_callee_saved_gprs & (1u32 << 29), 0, "X29 must be reported in used_callee_saved_gprs");
        assert_eq!(mverify(&f_leaf), Ok(()));

        // 3. FP/NEON 3-register `ParallelCopy` cycle breaks cleanly using `V30`!
        let mut f_fp = new_ssa(Os::MacOs);
        f_fp.ret_live_gprs = VOID_RET_LIVE_GPRS;
        let fb0 = f_fp.new_block(false);
        f_fp.begin_block(fb0);
        f_fp.push_parallel_copy(
            &[
                (MReg::vec(0), MReg::vec(1)),
                (MReg::vec(1), MReg::vec(2)),
                (MReg::vec(2), MReg::vec(0)),
            ],
            MInstFlags::NONE,
        );
        f_fp.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f_fp.end_block(fb0);

        let out_fp = allocate_mfunc(&mut f_fp, MRaOpts::default(), alloc)
            .expect("FP 3-reg ParallelCopy cycle must lower cleanly");
        assert_eq!(out_fp.stats.parallel_copies_lowered, 1);
        assert!(out_fp.clobbers.clobbers_fp(30), "FP cycle breaker V30 must appear in clobbers");
        assert_eq!(mverify(&f_fp), Ok(()));
    }

    #[test]
    fn mra_entry_param_parallel_copy_hints_zero_prologue_shuffles() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);
        let b0 = func.new_block(false);

        // 8 entry parameters: v0..v4 (64-bit) + raw5..raw7 -> v5..v7 (32-bit zero-extended),
        // matching `misel.rs` entry lowering for leaf functions like `fse_pack_sequences_leaf`.
        let v0 = func.alloc_vreg(VRegClass::Gpr64);
        let v1 = func.alloc_vreg(VRegClass::Gpr64);
        let v2 = func.alloc_vreg(VRegClass::Gpr64);
        let v3 = func.alloc_vreg(VRegClass::Gpr64);
        let v4 = func.alloc_vreg(VRegClass::Gpr64);
        let raw5 = func.alloc_vreg(VRegClass::Gpr32);
        let raw6 = func.alloc_vreg(VRegClass::Gpr32);
        let raw7 = func.alloc_vreg(VRegClass::Gpr32);
        let v5 = func.alloc_vreg(VRegClass::Gpr32);
        let v6 = func.alloc_vreg(VRegClass::Gpr32);
        let v7 = func.alloc_vreg(VRegClass::Gpr32);

        func.begin_block(b0);
        func.push_parallel_copy(
            &[
                (MReg::V(v0), MReg::p(PReg::X0)),
                (MReg::V(v1), MReg::p(PReg::X1)),
                (MReg::V(v2), MReg::p(PReg::X2)),
                (MReg::V(v3), MReg::p(PReg::X3)),
                (MReg::V(v4), MReg::p(PReg::X4)),
                (MReg::V(raw5), MReg::p(PReg::X5)),
                (MReg::V(raw6), MReg::p(PReg::X6)),
                (MReg::V(raw7), MReg::p(PReg::X7)),
            ],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Mov { dst: MReg::V(v5), src: MReg::V(raw5), wide: false },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Mov { dst: MReg::V(v6), src: MReg::V(raw6), wide: false },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Mov { dst: MReg::V(v7), src: MReg::V(raw7), wide: false },
            MInstFlags::NONE,
        );
        // Exercise `MOp::Prfm` reading an allocated entry pointer `v0`.
        func.push_inst(MOp::Prfm { base: MReg::V(v0), imm12: 8 }, MInstFlags::NONE);

        let params = [v0, v1, v2, v3, v4, v5, v6, v7];
        let mut acc = params[0];
        for &p in &params[1..] {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(acc),
                    rm: MReg::V(p),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            acc = next;
        }
        func.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(acc))], MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);

        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(&mut func, MRaOpts::default(), alloc)
            .expect("8-param leaf with ParallelCopy + Prfm must allocate");

        assert!(!func.is_ssa);
        assert_eq!(out.stats.spill_slots_used, 0);
        assert_eq!(out.spill_bytes, 0);
        assert_eq!(mverify(&func), Ok(()));

        let mut saw_prfm_x0 = false;
        for i in func.block_inst_range(b0) {
            if let MOp::Mov { dst, src, wide } = func.ops[i] {
                assert!(!wide, "unexpected 64-bit shuffle: {dst:?} <- {src:?}");
                assert_eq!(dst, src, "32-bit parameter move must coalesce");
            } else if let MOp::Prfm { base, imm12: 8 } = func.ops[i] {
                assert_eq!(base, MReg::p(PReg::X0), "v0 entry param must stay in X0 for Prfm");
                saw_prfm_x0 = true;
            }
        }
        assert!(saw_prfm_x0, "Prfm must survive register allocation with X0 base");
    }

    #[test]
    fn mra_deferred_loop_backedge_parallel_copy_coalesces_across_lifetime_hole() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);

        // Mirrors `misel.rs` loop lowering where the back-edge `ParallelCopy` lives in a deferred
        // split block (`b_latch`) emitted at the tail of `block_order`, creating a lifetime hole
        // between phi uses early in `b_loop` and phi redefs in `b_latch`.
        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_exit = func.new_block(false);
        let b_latch = func.new_block(false);

        let v_n = func.alloc_vreg(VRegClass::Gpr64);
        let v_a0 = func.alloc_vreg(VRegClass::Gpr64);
        let v_b0 = func.alloc_vreg(VRegClass::Gpr64);
        let v_zero = func.alloc_vreg(VRegClass::Gpr64);
        let v_phi_a = func.alloc_vreg(VRegClass::Gpr64);
        let v_phi_b = func.alloc_vreg(VRegClass::Gpr64);
        let v_i = func.alloc_vreg(VRegClass::Gpr64);
        let v_t0 = func.alloc_vreg(VRegClass::Gpr64);
        let v_t1 = func.alloc_vreg(VRegClass::Gpr64);
        let v_t2 = func.alloc_vreg(VRegClass::Gpr64);
        let v_t3 = func.alloc_vreg(VRegClass::Gpr64);
        let v_next_a = func.alloc_vreg(VRegClass::Gpr64);
        let v_next_b = func.alloc_vreg(VRegClass::Gpr64);
        let v_i_next = func.alloc_vreg(VRegClass::Gpr64);

        func.begin_block(b_entry);
        func.push_parallel_copy(
            &[
                (MReg::V(v_n), MReg::p(PReg::X0)),
                (MReg::V(v_a0), MReg::p(PReg::X1)),
                (MReg::V(v_b0), MReg::p(PReg::X2)),
            ],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_parallel_copy(
            &[
                (MReg::V(v_phi_a), MReg::V(v_a0)),
                (MReg::V(v_phi_b), MReg::V(v_b0)),
                (MReg::V(v_i), MReg::V(v_zero)),
            ],
            MInstFlags::NONE,
        );
        func.push_inst(MOp::B { target: b_loop }, MInstFlags::TERMINATOR);
        func.end_block(b_entry);

        // `b_loop`: uses `v_phi_a` and `v_phi_b` early, then allocates 4 temporaries overlapping
        // the hole before `v_next_a` / `v_next_b` are defined!
        func.begin_block(b_loop);
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_t0),
                rn: MReg::V(v_phi_a),
                imm12: 3,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_t1),
                rn: MReg::V(v_phi_b),
                imm12: 5,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_t2),
                rn: MReg::V(v_t0),
                rm: MReg::V(v_t1),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_t3),
                rn: MReg::V(v_t2),
                imm12: 7,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_next_a),
                rn: MReg::V(v_t3),
                rm: MReg::V(v_t0),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_next_b),
                rn: MReg::V(v_t2),
                rm: MReg::V(v_t1),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_i_next),
                rn: MReg::V(v_i),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let cmp = func.push_inst(
            MOp::CmpReg { rn: MReg::V(v_i_next), rm: MReg::V(v_n), shift: None, wide: true },
            MInstFlags::NONE,
        );
        func.set_vflag_def(cmp, 0);
        let br = func.push_inst(
            MOp::BCond { cond: MCond::Lo, target: b_latch },
            MInstFlags::TERMINATOR,
        );
        func.set_vflag_use(br, 0);
        func.push_inst(MOp::B { target: b_exit }, MInstFlags::TERMINATOR);
        func.end_block(b_loop);

        func.begin_block(b_exit);
        func.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(v_next_a))], MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_exit);

        func.begin_block(b_latch);
        func.push_parallel_copy(
            &[
                (MReg::V(v_phi_a), MReg::V(v_next_a)),
                (MReg::V(v_phi_b), MReg::V(v_next_b)),
                (MReg::V(v_i), MReg::V(v_i_next)),
            ],
            MInstFlags::NONE,
        );
        func.push_inst(MOp::B { target: b_loop }, MInstFlags::TERMINATOR);
        func.end_block(b_latch);

        // Weights: entry=2, loop=64, exit=1, latch=64.
        let weights = [2u32, 64, 1, 64];
        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { block_weights: &weights, ..MRaOpts::default() },
            alloc,
        )
        .expect("deferred-latch loop must allocate");

        assert!(!func.is_ssa);
        assert_eq!(out.stats.spill_slots_used, 0);
        assert_eq!(mverify(&func), Ok(()));

        // Prove ZERO `Mov`s remain in both `b_loop` and `b_latch`!
        for i in func.block_inst_range(b_loop) {
            assert!(
                !matches!(func.ops[i], MOp::Mov { .. }),
                "loop body must contain zero Movs, found {:?}",
                func.ops[i]
            );
        }
        let latch_range = func.block_inst_range(b_latch);
        assert_eq!(
            latch_range.len(),
            1,
            "deferred loop latch must coalesce all 3 phis leaving only `B b_loop`"
        );
        assert!(matches!(func.ops[latch_range.start], MOp::B { target } if target == b_loop));
    }

    #[test]
    fn mra_high_pressure_27_live_gpr_leaf_uses_x0_x15_x19_x29_zero_spills() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);
        let b0 = func.new_block(false);

        // 8 entry params + 19 derived non-remat GPRs = 27 live non-remat GPRs simultaneously,
        // plus 4 rematerializable `MovImm` constants (31 total live VRegs!).
        let mut live: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(27, alloc);
        for _ in 0..27 {
            live.push(func.alloc_vreg(VRegClass::Gpr64));
        }
        let mut remats: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(4, alloc);
        for _ in 0..4 {
            remats.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        func.begin_block(b0);
        func.push_parallel_copy(
            &[
                (MReg::V(live[0]), MReg::p(PReg::X0)),
                (MReg::V(live[1]), MReg::p(PReg::X1)),
                (MReg::V(live[2]), MReg::p(PReg::X2)),
                (MReg::V(live[3]), MReg::p(PReg::X3)),
                (MReg::V(live[4]), MReg::p(PReg::X4)),
                (MReg::V(live[5]), MReg::p(PReg::X5)),
                (MReg::V(live[6]), MReg::p(PReg::X6)),
                (MReg::V(live[7]), MReg::p(PReg::X7)),
            ],
            MInstFlags::NONE,
        );
        for (i, &rv) in remats.iter().enumerate() {
            let imm = u64::try_from(100 + i).expect("imm fits u64");
            func.push_inst(
                MOp::MovImm { dst: MReg::V(rv), imm, wide: true },
                MInstFlags::REMATERIALIZABLE,
            );
        }
        for k in 8..27 {
            let src = live[k - 8];
            let imm12 = u16::try_from(k).expect("k fits imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(live[k]),
                    rn: MReg::V(src),
                    imm12,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        let mut acc = live[0];
        for &v in &live[1..] {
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
        for &rv in remats.iter() {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(acc),
                    rm: MReg::V(rv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            acc = next;
        }
        func.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(acc))], MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);

        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { allow_x29_leaf: true, ..MRaOpts::default() },
            alloc,
        )
        .expect("27 non-remat + 4 remat GPR leaf must allocate with zero spills");

        assert!(!func.is_ssa);
        assert_eq!(out.stats.spill_slots_used, 0, "all 27 GPRs + remat must need ZERO stack spills");
        assert_eq!(out.spill_bytes, 0);
        assert!(
            out.stats.vregs_rematerialized >= 3,
            "excess MovImms over 28 GPRs must rematerialize before spilling"
        );
        assert_ne!(out.used_callee_saved_gprs & (1u32 << 29), 0, "X29 must be used as 27th GPR");
        assert_ne!(out.used_callee_saved_gprs & (1u32 << 30), 0, "X30 must be used as 28th GPR");
        assert!(!out.clobbers.clobbers_gpr(18), "X18 must remain untouched on macOS");
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn mra_high_pressure_loop_evicts_long_low_use_over_short_hot_and_spills_prfm_cleanly() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);

        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_exit = func.new_block(false);

        let v_n = func.alloc_vreg(VRegClass::Gpr64);
        let v_base = func.alloc_vreg(VRegClass::Gpr64);
        let v_zero = func.alloc_vreg(VRegClass::Gpr64);
        let v_i = func.alloc_vreg(VRegClass::Gpr64);
        let v_acc = func.alloc_vreg(VRegClass::Gpr64);

        // 24 hot-loop values used multiple times per iteration + 3 long outer-loop low-use values
        // (1 use per iteration, including one fed to `MOp::Prfm`), plus `v_n`, `v_i`, `v_acc`
        // => 30 simultaneously live non-remat GPRs across `b_loop` (> 27 GPRs!).
        let mut hot_invs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(24, alloc);
        for _ in 0..24 {
            hot_invs.push(func.alloc_vreg(VRegClass::Gpr64));
        }
        let mut sparse_invs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(3, alloc);
        for _ in 0..3 {
            sparse_invs.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        func.begin_block(b_entry);
        func.push_parallel_copy(
            &[
                (MReg::V(v_n), MReg::p(PReg::X0)),
                (MReg::V(v_base), MReg::p(PReg::X1)),
            ],
            MInstFlags::NONE,
        );
        for k in 0..24 {
            let imm12 = u16::try_from((k + 1) * 8).expect("imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(hot_invs[k]),
                    rn: MReg::V(v_base),
                    imm12,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        for k in 0..3 {
            let imm12 = u16::try_from(512 + k * 64).expect("imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(sparse_invs[k]),
                    rn: MReg::V(v_base),
                    imm12,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(v_zero)), (MReg::V(v_i), MReg::V(v_zero))],
            MInstFlags::NONE,
        );
        func.push_inst(MOp::B { target: b_loop }, MInstFlags::TERMINATOR);
        func.end_block(b_entry);

        func.begin_block(b_loop);
        let mut cur = v_acc;
        // Each `hot_invs[k]` is used TWICE inside `b_loop` (high spill density).
        for &hv in hot_invs.iter() {
            let t1 = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(t1),
                    rn: MReg::V(cur),
                    rm: MReg::V(hv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            let t2 = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(t2),
                    rn: MReg::V(t1),
                    rm: MReg::V(hv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            cur = t2;
        }
        // Each `sparse_invs[k]` is used ONLY ONCE inside `b_loop` (lowest spill density!).
        func.push_inst(MOp::Prfm { base: MReg::V(sparse_invs[0]), imm12: 0 }, MInstFlags::NONE);
        for &sv in &sparse_invs[1..] {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(cur),
                    rm: MReg::V(sv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            cur = next;
        }
        let v_i_next = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_i_next),
                rn: MReg::V(v_i),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(cur)), (MReg::V(v_i), MReg::V(v_i_next))],
            MInstFlags::NONE,
        );
        let cmp = func.push_inst(
            MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
            MInstFlags::NONE,
        );
        func.set_vflag_def(cmp, 0);
        let br = func.push_inst(
            MOp::BCond { cond: MCond::Lo, target: b_loop },
            MInstFlags::TERMINATOR,
        );
        func.set_vflag_use(br, 0);
        func.push_inst(MOp::B { target: b_exit }, MInstFlags::TERMINATOR);
        func.end_block(b_loop);

        func.begin_block(b_exit);
        func.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(v_acc))], MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_exit);

        let weights = [2u32, 64, 1];
        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { allow_x29_leaf: true, block_weights: &weights, ..MRaOpts::default() },
            alloc,
        )
        .expect("30-live-value hot loop with Prfm must allocate cleanly");

        assert!(!func.is_ssa);
        assert_eq!(mverify(&func), Ok(()));
        assert!(
            out.stats.spill_slots_used <= 5,
            "30-live-value leaf using 27 GPRs should spill only sparse outer values, got {}",
            out.stats.spill_slots_used
        );

        // Count spill reloads (`Ldr` from SP) inside `b_loop`: must stay tiny (<= 6), never
        // spilling the 48 short hot temporaries `t1`/`t2`!
        let mut loop_sp_loads = 0u32;
        for i in func.block_inst_range(b_loop) {
            if matches!(func.ops[i], MOp::Ldr { .. }) {
                loop_sp_loads += 1;
            }
        }
        assert!(
            loop_sp_loads <= 6,
            "hot loop must keep spill reloads tiny (evicting sparse outer values, not short temps), got {loop_sp_loads}"
        );
    }

    #[test]
    fn mra_leaf_28_live_gprs_allocates_x30_with_zero_spills() {
        let alloc = test_alloc();

        let build_28_live = || -> MFunc<'static> {
            let mut func = new_ssa(Os::MacOs);
            let b0 = func.new_block(false);
            let v_in = func.alloc_vreg(VRegClass::Gpr64);
            let mut gprs: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(28, alloc);
            for _ in 0..28 {
                gprs.push(func.alloc_vreg(VRegClass::Gpr64));
            }
            func.begin_block(b0);
            func.push_inst(
                MOp::Mov { dst: MReg::V(v_in), src: MReg::p(PReg::X0), wide: true },
                MInstFlags::NONE,
            );
            for k in 0..28 {
                let prev = if k == 0 { v_in } else { gprs[k - 1] };
                func.push_inst(
                    MOp::AddImm {
                        dst: MReg::V(gprs[k]),
                        rn: MReg::V(prev),
                        imm12: 1,
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
            }
            let mut acc = gprs[0];
            for &v in &gprs[1..] {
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
            func.push_inst(
                MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            func.end_block(b0);
            func.rebuild_cfg(alloc);
            func
        };

        // 1. Leaf mode (`allow_x29_leaf: true`): 28 simultaneously live GPRs allocate `X30` (`LR`)
        //    with ZERO spills and pass `mverify` + Apple Silicon hardware execution.
        let mut func = build_28_live();
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { allow_x29_leaf: true, ..MRaOpts::default() },
            alloc,
        )
        .expect("28-GPR leaf with allow_x29_leaf must allocate cleanly");

        assert!(!func.is_ssa);
        assert_eq!(out.stats.spill_slots_used, 0, "28 live GPRs must fit in X0..X15 + X19..X30 with zero spills");
        assert_eq!(out.spill_bytes, 0);
        assert_ne!(out.used_callee_saved_gprs & (1u32 << 29), 0, "X29 must be reported in used_callee_saved_gprs");
        assert_ne!(out.used_callee_saved_gprs & (1u32 << 30), 0, "X30 must be reported in used_callee_saved_gprs");
        assert!(out.clobbers.clobbers_gpr(30), "X30 must appear in clobbers when allocated in leaf");
        assert!(!out.clobbers.clobbers_gpr(18), "X18 must remain untouched on macOS");
        assert_eq!(mverify(&func), Ok(()));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&func, &out, alloc);
            // SAFETY: Valid AAPCS64 function saving/restoring X19..=X30 and returning `28*base + 406`.
            let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
            for &base in &[0u64, 1, 7, 42, 1000] {
                let expected = 28u64.wrapping_mul(base).wrapping_add(28 * 29 / 2);
                assert_eq!(f(base), expected);
            }
        }

        // 2. Non-leaf mode (`allow_x29_leaf: false`): `X29` and `X30` stay strictly excluded.
        let mut func_no_leaf = build_28_live();
        let out_no_leaf = allocate_mfunc(&mut func_no_leaf, MRaOpts::default(), alloc)
            .expect("28-GPR non-leaf allocation must succeed with spills");
        assert_eq!(
            out_no_leaf.used_callee_saved_gprs & ((1u32 << 29) | (1u32 << 30)),
            0,
            "X29 and X30 must be strictly excluded when !allow_x29_leaf"
        );
        assert!(!out_no_leaf.clobbers.clobbers_gpr(30), "X30 must not be clobbered when !allow_x29_leaf");
        assert!(out_no_leaf.stats.spill_slots_used >= 2);
        assert_eq!(mverify(&func_no_leaf), Ok(()));
    }

    #[test]
    fn rematerialization_respects_raw_sp_writes_and_observable_flags() {
        use super::{is_rematerializable_def, is_sp_write};

        let v = VReg(0);
        let dst = MReg::V(v);
        let address = MOp::MovSp { dst, src: MReg::SP };
        for (defs_gpr, stable) in [(1u32 << 9, true), (1 << 31, false)] {
            let raw = MOp::RawWord {
                word: 0, defs_gpr, uses_gpr: 0, defs_fp: 0, uses_fp: 0,
                writes_flags: false, reads_flags: false, is_mem_barrier: false,
            };
            assert_eq!(
                is_rematerializable_def(&address, MInstFlags::NONE, v, false, !is_sp_write(&raw, &[])),
                stable,
            );
        }
        let imm = MOp::MovImm { dst, imm: 7, wide: true };
        let hint = MInstFlags::REMATERIALIZABLE;
        assert!(is_rematerializable_def(&imm, hint, v, false, true));
        for flag in [MInstFlags::VOLATILE, MInstFlags::PINNED, MInstFlags::CALL, MInstFlags::MAY_TRAP] {
            assert!(!is_rematerializable_def(&imm, hint.union(flag), v, false, true));
        }
    }

    #[test]
    fn mra_multi_inst_movimm_in_hot_loop_not_rematerialized() {
        const HASH_MULT: u64 = 0x9e37_79b1_85eb_ca87;
        const CHEAP_IMM: u64 = 0x1234;

        // Verify exact instruction costs of single- and multi-instruction `MovImm` constants.
        assert_eq!(mov_imm_inst_cost(0, true), 1);
        assert_eq!(mov_imm_inst_cost(CHEAP_IMM, true), 1);
        assert_eq!(mov_imm_inst_cost(0xffff_ffff_ffff_0000, true), 1);
        assert_eq!(mov_imm_inst_cost(0x0101_0101_0101_0101, true), 1);
        assert_eq!(mov_imm_inst_cost(0x1234_5678, false), 2);
        assert_eq!(mov_imm_inst_cost(HASH_MULT, true), 4);

        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);

        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_exit = func.new_block(false);

        let v_n = func.alloc_vreg(VRegClass::Gpr64);
        let v_base = func.alloc_vreg(VRegClass::Gpr64);
        let v_cold_base = func.alloc_vreg(VRegClass::Gpr64);
        let v_hash = func.alloc_vreg(VRegClass::Gpr64);
        let v_cheap = func.alloc_vreg(VRegClass::Gpr64);
        let v_zero = func.alloc_vreg(VRegClass::Gpr64);
        let v_acc = func.alloc_vreg(VRegClass::Gpr64);
        let v_i = func.alloc_vreg(VRegClass::Gpr64);

        let mut cold_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(6, alloc);
        for _ in 0..6 {
            cold_vals.push(func.alloc_vreg(VRegClass::Gpr64));
        }
        let mut hot_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(22, alloc);
        for _ in 0..22 {
            hot_vals.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        // Entry (weight 2): define 4-inst hash constant, 1-inst cheap constant, 6 entry/exit-only
        // values, and 22 hot-loop values -> 34 live values across `b_loop` (> 28 GPRs!).
        func.begin_block(b_entry);
        func.push_parallel_copy(
            &[
                (MReg::V(v_n), MReg::p(PReg::X0)),
                (MReg::V(v_base), MReg::p(PReg::X1)),
                (MReg::V(v_cold_base), MReg::p(PReg::X2)),
            ],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_hash), imm: HASH_MULT, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_cheap), imm: CHEAP_IMM, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        for (k, &cv) in cold_vals.iter().enumerate() {
            let imm12 = u16::try_from((k + 1) * 16).expect("imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(cv),
                    rn: MReg::V(v_cold_base),
                    imm12,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        for (k, &hv) in hot_vals.iter().enumerate() {
            let imm12 = u16::try_from((k + 1) * 8).expect("imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(hv),
                    rn: MReg::V(v_base),
                    imm12,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(v_zero)), (MReg::V(v_i), MReg::V(v_zero))],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Cbz { rt: MReg::V(v_n), target: b_exit, wide: true },
            MInstFlags::TERMINATOR,
        );
        func.end_block(b_entry);

        // Hot loop (weight 64): uses `v_hash` (4-inst), `v_cheap` (1-inst), and all 22 `hot_vals`.
        func.begin_block(b_loop);
        let mut cur = v_acc;
        for &hv in hot_vals.iter() {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(cur),
                    rm: MReg::V(hv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            cur = next;
        }
        let hashed = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::Mul { dst: MReg::V(hashed), rn: MReg::V(cur), rm: MReg::V(v_hash), wide: true },
            MInstFlags::NONE,
        );
        let mixed = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(mixed),
                rn: MReg::V(hashed),
                rm: MReg::V(v_cheap),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let v_i_next = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddImm {
                dst: MReg::V(v_i_next),
                rn: MReg::V(v_i),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(mixed)), (MReg::V(v_i), MReg::V(v_i_next))],
            MInstFlags::NONE,
        );
        let cmp = func.push_inst(
            MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
            MInstFlags::NONE,
        );
        func.set_vflag_def(cmp, 0);
        let br = func.push_inst(
            MOp::BCond { cond: MCond::Lo, target: b_loop },
            MInstFlags::TERMINATOR,
        );
        func.set_vflag_use(br, 0);
        func.end_block(b_loop);

        // Exit (weight 2): uses `cold_vals`.
        func.begin_block(b_exit);
        let mut exit_acc = v_acc;
        for &cv in cold_vals.iter() {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(exit_acc),
                    rm: MReg::V(cv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            exit_acc = next;
        }
        func.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(exit_acc))], MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_exit);

        let weights = [2u32, 64, 2];
        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { allow_x29_leaf: true, block_weights: &weights, ..MRaOpts::default() },
            alloc,
        )
        .expect("hot loop with 4-inst MovImm must allocate cleanly");

        assert!(!func.is_ssa);
        assert_eq!(mverify(&func), Ok(()));
        assert!(out.stats.vregs_rematerialized >= 1, "1-inst MovImm should still rematerialize");

        let mut hash_in_entry = 0u32;
        for i in func.block_inst_range(b_entry) {
            if matches!(func.ops[i], MOp::MovImm { imm: HASH_MULT, .. }) {
                hash_in_entry += 1;
            }
        }
        assert_eq!(
            hash_in_entry, 1,
            "4-inst MovImm 0x9e3779b185ebca87 must stay defined once in b_entry (never rematerialized)"
        );

        let mut cheap_in_loop = 0u32;
        for i in func.block_inst_range(b_loop) {
            assert!(
                !matches!(func.ops[i], MOp::MovImm { imm: HASH_MULT, .. }),
                "4-inst MovImm 0x9e3779b185ebca87 must NEVER be rematerialized inside hot b_loop"
            );
            assert!(
                !matches!(func.ops[i], MOp::Ldr { .. } | MOp::Str { .. }),
                "4-inst MovImm and hot loop values must stay in registers with zero spills in b_loop, found {:?}",
                func.ops[i]
            );
            if matches!(func.ops[i], MOp::MovImm { imm: CHEAP_IMM, .. }) {
                cheap_in_loop += 1;
            }
        }
        assert!(cheap_in_loop >= 1, "1-inst MovImm 0x1234 should rematerialize inside b_loop under pressure");
    }

    #[test]
    fn mra_hot_loop_evicts_non_hot_before_long_lived_loop_counter() {
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);

        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_exit = func.new_block(false);

        let v_n = func.alloc_vreg(VRegClass::Gpr64);
        let v_base = func.alloc_vreg(VRegClass::Gpr64);
        let v_cold_base = func.alloc_vreg(VRegClass::Gpr64);
        let v_zero = func.alloc_vreg(VRegClass::Gpr64);
        let v_acc = func.alloc_vreg(VRegClass::Gpr64);
        let v_rem = func.alloc_vreg(VRegClass::Gpr64);

        // 8 entry/exit-only non-hot values (`!used_in_hot`, defined FIRST so they occupy registers
        // before the hot loop values) + 22 hot values + `v_acc` + `v_rem` = 32 live across `b_loop`
        // (> 28 GPRs). Exit has weight 2 so cold-exit pre-splitting does not trigger;
        // the pressure sweep chooses victims by hot activity and damped spill density.
        let mut non_hot_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(8, alloc);
        for _ in 0..8 {
            non_hot_vals.push(func.alloc_vreg(VRegClass::Gpr64));
        }
        let mut hot_vals: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(22, alloc);
        for _ in 0..22 {
            hot_vals.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        func.begin_block(b_entry);
        func.push_parallel_copy(
            &[
                (MReg::V(v_n), MReg::p(PReg::X0)),
                (MReg::V(v_base), MReg::p(PReg::X1)),
                (MReg::V(v_cold_base), MReg::p(PReg::X2)),
            ],
            MInstFlags::NONE,
        );
        for (k, &cv) in non_hot_vals.iter().enumerate() {
            let imm12 = u16::try_from((k + 1) * 10).expect("imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(cv),
                    rn: MReg::V(v_cold_base),
                    imm12,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        for (k, &hv) in hot_vals.iter().enumerate() {
            let imm12 = u16::try_from(k + 1).expect("imm12");
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(hv),
                    rn: MReg::V(v_base),
                    imm12,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        func.push_inst(
            MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(v_zero)), (MReg::V(v_rem), MReg::V(v_n))],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Cbz { rt: MReg::V(v_n), target: b_exit, wide: true },
            MInstFlags::TERMINATOR,
        );
        func.end_block(b_entry);

        // Long hot loop (weight 64, ~70 instructions) so `v_rem` spans a long live range while
        // only being decremented/tested at the bottom of `b_loop`.
        func.begin_block(b_loop);
        let mut cur = v_acc;
        for &hv in hot_vals.iter() {
            let t1 = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(t1),
                    rn: MReg::V(cur),
                    rm: MReg::V(hv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            let t2 = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(t2),
                    rn: MReg::V(t1),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            let t3 = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(t3),
                    rn: MReg::V(t2),
                    rm: MReg::V(hv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            cur = t3;
        }
        let v_rem_next = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::SubImm {
                dst: MReg::V(v_rem_next),
                rn: MReg::V(v_rem),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_parallel_copy(
            &[(MReg::V(v_acc), MReg::V(cur)), (MReg::V(v_rem), MReg::V(v_rem_next))],
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Cbnz { rt: MReg::V(v_rem), target: b_loop, wide: true },
            MInstFlags::TERMINATOR,
        );
        func.end_block(b_loop);

        // Exit (weight 2): consumes all 8 non-hot values.
        func.begin_block(b_exit);
        let mut exit_acc = v_acc;
        for &cv in non_hot_vals.iter() {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(exit_acc),
                    rm: MReg::V(cv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            exit_acc = next;
        }
        func.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(exit_acc))], MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_exit);

        let weights = [2u32, 64, 2];
        func.rebuild_cfg(alloc);
        let out = allocate_mfunc(
            &mut func,
            MRaOpts { allow_x29_leaf: true, block_weights: &weights, ..MRaOpts::default() },
            alloc,
        )
        .expect("hot loop with overflowing non-hot values must allocate cleanly");

        assert!(!func.is_ssa);
        assert_eq!(
            out.stats.vregs_cold_split, 0,
            "weight-2 exit must exercise the pressure sweep's hot-vs-cold spill priority"
        );
        assert!(out.stats.spill_slots_used >= 4, "overflowing non-hot values must spill");
        assert_eq!(mverify(&func), Ok(()));

        // Prove `b_loop` has ZERO spill loads or stores (`v_rem` and all hot values stayed in regs!).
        for i in func.block_inst_range(b_loop) {
            assert!(
                !matches!(func.ops[i], MOp::Ldr { .. } | MOp::Str { .. }),
                "long-lived loop counter v_rem and hot values must never spill while !used_in_hot values exist, found {:?}",
                func.ops[i]
            );
        }

        let mut exit_reloads = 0u32;
        for i in func.block_inst_range(b_exit) {
            if matches!(func.ops[i], MOp::Ldr { .. }) {
                exit_reloads += 1;
            }
        }
        assert!(exit_reloads >= 4, "evicted non-hot values must reload in b_exit, got {exit_reloads}");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = compile_executable(&func, &out, alloc);
            // SAFETY: Valid AAPCS64 function `(n, base, cold_base) -> u64`.
            let f: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
            for &n in &[0u64, 1, 3, 10] {
                let base = 5u64;
                let cold_base = 11u64;
                let per_iter = 44u64.wrapping_mul(base).wrapping_add(528);
                let cold_sum = 8u64.wrapping_mul(cold_base).wrapping_add(360);
                let expected = n.wrapping_mul(per_iter).wrapping_add(cold_sum);
                assert_eq!(f(n, base, cold_base), expected);
            }
        }
    }

    #[test]
    fn aliased_stxr_is_rejected_even_without_verification() {
        use super::{MRaError, MVerifyError};

        let mut f = new_ssa(Os::MacOs);
        f.ret_live_gprs = VOID_RET_LIVE_GPRS;
        let entry = f.new_block(false);
        let value = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
        f.begin_block(entry);
        f.push_parallel_copy(&[(value, MReg::gpr(0))], MInstFlags::NONE);
        let inst = f.push_inst(MOp::Stxr {
            status: value, src: value, base: MReg::gpr(1),
            size: super::MemSize::X64, rel: true,
        }, MInstFlags::MEM_WRITE);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(entry);
        let opts = MRaOpts { verify_ir: false, ..MRaOpts::default() };
        assert_eq!(
            allocate_mfunc(&mut f, opts, test_alloc()).map(|_| ()),
            Err(MRaError::InputMalformed(MVerifyError::InvalidEncodingOperand { inst })),
        );
        assert!(f.is_ssa);
    }

    #[test]
    fn fixed_stxr_status_excludes_a_dying_virtual_input() {
        for fast_mode in [false, true] {
            let mut f = new_ssa(Os::MacOs);
            f.ret_live_gprs = VOID_RET_LIVE_GPRS;
            let entry = f.new_block(false);
            let src = MReg::V(f.alloc_vreg(VRegClass::Gpr64));
            f.begin_block(entry);
            f.push_parallel_copy(&[(src, MReg::gpr(9))], MInstFlags::NONE);
            f.push_inst(MOp::Stxr {
                status: MReg::gpr(9), src, base: MReg::gpr(1),
                size: super::MemSize::X64, rel: true,
            }, MInstFlags::MEM_WRITE);
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(entry);
            f.rebuild_cfg(test_alloc());
            let opts = MRaOpts { fast_mode, ..MRaOpts::default() };
            allocate_mfunc(&mut f, opts, test_alloc()).expect("fixed early clobber");
            assert_eq!(mverify(&f), Ok(()));
            assert!(f.ops.iter().any(|op| matches!(op,
                MOp::Stxr { status, src, .. } if *status == MReg::gpr(9) && status != src
            )));
        }
    }

    #[test]
    fn physical_exclusions_match_point_oracle_with_holes() {
        use super::{CallSite, VRegMeta, exclude_physical};
        let mut busy = [0u64; 1051];
        for i in 0..100 {
            busy[10 * i..10 * i + 4].fill(1);
        }
        busy[10] |= 2;
        let call = CallSite { def_pt: 15, clobbers: CallClobbers { clobbered: RegSet(4) }, cold: false };
        busy[15] |= 4;
        let probes: [&[(u32, u32)]; 10] = [
            &[],
            &[(4, 9)],
            &[(990, 990)],
            &[(994, 1050)],
            &[(4, 9), (14, 19), (994, 999)],
            &[(4, 9), (503, 505), (994, 999)],
            &[(0, 0), (10, 10)],
            &[(3, 10)],
            &[(5, 8), (15, 18), (25, 28), (35, 38), (45, 48), (55, 58)],
            &[(15, 15)],
        ];
        for ranges in probes {
            let mut meta = [VRegMeta::new(VRegClass::Gpr64)];
            meta[0].range_len = u32::try_from(ranges.len()).unwrap();
            exclude_physical(&mut meta, ranges, &busy, &[call], test_alloc()).unwrap();
            let mut expected = 0;
            for &(start, end) in ranges {
                for point in start..=end {
                    expected |= busy[super::to_idx(point)];
                }
            }
            assert_eq!(meta[0].forbidden_phys.0, expected, "ranges {ranges:?}");
        }
    }

    #[test]
    fn mra_sparse_vreg_liveness_matches_dense_oracle_across_cfgs() {
        use super::{
            HOT_BLOCK_WEIGHT_MIN, NONE_U32, RangeNode, block_raw_weight,
            compute_sparse_vreg_liveness_with, range_list_add, range_list_shorten_def, slice_at,
            slice_set, subslice, to_idx, u32_of, visit_op_defs, visit_op_uses,
        };
        fn dense_bitset_set(bits: &mut [u64], base: usize, id: u32) {
            let idx = to_idx(id);
            bits[base + (idx >> 6)] |= 1u64 << (idx & 63);
        }
        fn dense_bitset_test(bits: &[u64], base: usize, id: u32) -> bool {
            let idx = to_idx(id);
            (bits[base + (idx >> 6)] & (1u64 << (idx & 63))) != 0
        }

        /// Exact differential verification helper: compares `compute_sparse_vreg_liveness_with`
        /// bit-for-bit against the reference dense bitset dataflow oracle on:
        /// 1. `live_in(b, g)` for every block `b` and global VReg `g`,
        /// 2. `live_out(b, g)` for every block `b` and global VReg `g`,
        /// 3. `vreg_crosses_hot[g]` for every global VReg `g`,
        /// 4. exact Wimmer–Franz `vreg_ranges[v]` for every VReg `v` (including holes & redefs).
        fn assert_sparse_matches_dense_oracle(
            name: &str,
            func: &MFunc<'static>,
            block_weights: &[u32],
            alloc: Alloc<'static>,
        ) {
            let n_blocks = func.block_insts.len();
            let n_vregs = func.vreg_class.len();

            // Linearize blocks identically to Phase 1.
            let mut block_lin_range: Vec<(u32, u32), Alloc<'static>> =
                Vec::with_capacity_in(n_blocks, alloc);
            let mut block_ord_pos: Vec<u32, Alloc<'static>> =
                Vec::with_capacity_in(n_blocks, alloc);
            for _ in 0..n_blocks {
                block_lin_range.push((0, 0));
                block_ord_pos.push(NONE_U32);
            }
            let mut lin_to_orig: Vec<u32, Alloc<'static>> =
                Vec::with_capacity_in(func.ops.len(), alloc);
            for (ord_pos, &blk) in func.block_order.iter().enumerate() {
                let b = to_idx(blk.0);
                slice_set(&mut block_ord_pos, b, u32_of(ord_pos).unwrap_or(NONE_U32));
                let lin_s = u32_of(lin_to_orig.len()).expect("lin_s");
                let (orig_s, orig_e) = slice_at(&func.block_insts, b, (0, 0));
                for orig in to_idx(orig_s)..to_idx(orig_e) {
                    lin_to_orig.push(u32_of(orig).expect("orig"));
                }
                let lin_e = u32_of(lin_to_orig.len()).expect("lin_e");
                slice_set(&mut block_lin_range, b, (lin_s, lin_e));
            }

            // Collect upward uses & global defs identically to Phase 2.
            let mut def_stamp: Vec<u32, Alloc<'static>> = Vec::with_capacity_in(n_vregs, alloc);
            let mut use_stamp: Vec<u32, Alloc<'static>> = Vec::with_capacity_in(n_vregs, alloc);
            let mut vreg_to_global: Vec<u32, Alloc<'static>> =
                Vec::with_capacity_in(n_vregs, alloc);
            for _ in 0..n_vregs {
                def_stamp.push(0);
                use_stamp.push(0);
                vreg_to_global.push(NONE_U32);
            }
            let mut global_to_vreg: Vec<u32, Alloc<'static>> = Vec::new_in(alloc);
            let mut upward_uses: Vec<(u32, u32), Alloc<'static>> = Vec::new_in(alloc);
            for (ord_idx, &blk) in func.block_order.iter().enumerate() {
                let b = to_idx(blk.0);
                let stamp = u32_of(ord_idx + 1).expect("stamp");
                let (ls, le) = slice_at(&block_lin_range, b, (0, 0));
                for p in to_idx(ls)..to_idx(le) {
                    let orig = to_idx(slice_at(&lin_to_orig, p, 0));
                    let op = &func.ops[orig];
                    visit_op_uses(op, &func.copy_pairs, |r| {
                        if let MReg::V(v) = r {
                            let vi = to_idx(v.0);
                            if vi < n_vregs && def_stamp[vi] != stamp && use_stamp[vi] != stamp {
                                use_stamp[vi] = stamp;
                                let g = match vreg_to_global[vi] {
                                    NONE_U32 => {
                                        let ng = u32_of(global_to_vreg.len()).expect("ng");
                                        vreg_to_global[vi] = ng;
                                        global_to_vreg.push(v.0);
                                        ng
                                    }
                                    existing => existing,
                                };
                                upward_uses.push((g, blk.0));
                            }
                        }
                    });
                    visit_op_defs(op, &func.copy_pairs, |r| {
                        if let MReg::V(v) = r {
                            def_stamp[to_idx(v.0)] = stamp;
                        }
                    });
                }
            }
            let mut global_defs: Vec<(u32, u32), Alloc<'static>> = Vec::new_in(alloc);
            def_stamp.fill(0);
            for (ord_idx, &blk) in func.block_order.iter().enumerate() {
                let b = to_idx(blk.0);
                let stamp = u32_of(ord_idx + 1).expect("stamp");
                let (ls, le) = slice_at(&block_lin_range, b, (0, 0));
                for p in to_idx(ls)..to_idx(le) {
                    let orig = to_idx(slice_at(&lin_to_orig, p, 0));
                    let op = &func.ops[orig];
                    visit_op_defs(op, &func.copy_pairs, |r| {
                        if let MReg::V(v) = r {
                            let vi = to_idx(v.0);
                            let g = vreg_to_global[vi];
                            if g != NONE_U32 && def_stamp[vi] != stamp {
                                def_stamp[vi] = stamp;
                                global_defs.push((g, blk.0));
                            }
                        }
                    });
                }
            }

            let mut block_is_hot: Vec<bool, Alloc<'static>> = Vec::new_in(alloc);
            if !block_weights.is_empty() {
                for _ in 0..n_blocks {
                    block_is_hot.push(false);
                }
                for &blk in func.block_order.iter() {
                    if block_raw_weight(block_weights, blk) >= HOT_BLOCK_WEIGHT_MIN {
                        block_is_hot[to_idx(blk.0)] = true;
                    }
                }
            }

            // 1. Dense bitset fixed-point reference oracle.
            let n_global = global_to_vreg.len();
            let words_per_block = n_global / 64 + usize::from(n_global & 63 != 0);
            let total_words = n_blocks * words_per_block;
            let empty_bits = || {
                let mut bits = Vec::with_capacity_in(total_words, alloc);
                bits.resize(total_words, 0u64);
                bits
            };
            let mut v_use = empty_bits();
            let mut v_def = empty_bits();
            let mut dense_live_in = empty_bits();
            let mut dense_live_out = empty_bits();
            if words_per_block > 0 {
                for &(g, b_u32) in upward_uses.iter() {
                    dense_bitset_set(&mut v_use, to_idx(b_u32) * words_per_block, g);
                }
                for &(g, b_u32) in global_defs.iter() {
                    dense_bitset_set(&mut v_def, to_idx(b_u32) * words_per_block, g);
                }
                // The oracle runs to its fixed point: a round that changes nothing ends it, and
                // every other round grows a bit of `total_words` words of `in` and `out`.
                let mut oracle_converged = false;
                for _ in 0..=(2 * 64 * total_words) {
                    let mut changed = false;
                    for &blk in func.block_order.iter().rev() {
                        let b = to_idx(blk.0);
                        let base = b * words_per_block;
                        for w in 0..words_per_block {
                            let mut new_out = 0u64;
                            for &succ in func.block_succs(blk) {
                                new_out |= dense_live_in[to_idx(succ.0) * words_per_block + w];
                            }
                            let idx = base + w;
                            let new_in = v_use[idx] | (new_out & !v_def[idx]);
                            if new_out != dense_live_out[idx] || new_in != dense_live_in[idx] {
                                dense_live_out[idx] = new_out;
                                dense_live_in[idx] = new_in;
                                changed = true;
                            }
                        }
                    }
                    if !changed {
                        oracle_converged = true;
                        break;
                    }
                }
                assert!(oracle_converged, "the dense oracle reached its fixed point");
            }

            // 2. Run production sparse per-global-VReg backward CFG BFS and record every bit.
            let mut sparse_live_in = empty_bits();
            let mut sparse_live_out = empty_bits();
            let sparse = compute_sparse_vreg_liveness_with(
                func,
                &block_lin_range,
                &block_ord_pos,
                &func.block_order,
                &block_is_hot,
                &global_to_vreg,
                &upward_uses,
                &global_defs,
                None,
                alloc,
                |g, b_u32, is_live_out| {
                    let base = to_idx(b_u32) * words_per_block;
                    if is_live_out {
                        dense_bitset_set(&mut sparse_live_out, base, g);
                    } else {
                        dense_bitset_set(&mut sparse_live_in, base, g);
                    }
                },
            )
            .expect("sparse BFS must succeed");

            // Assert exact bit-for-bit equality of `live_in` and `live_out`.
            assert_eq!(sparse_live_in.as_slice(), dense_live_in.as_slice(), "{name}: live_in mismatch");
            assert_eq!(sparse_live_out.as_slice(), dense_live_out.as_slice(), "{name}: live_out mismatch");

            // Assert exact equality of `vreg_crosses_hot`.
            if !block_is_hot.is_empty() {
                for g in 0..n_global {
                    let g_u32 = u32_of(g).expect("g");
                    let mut dense_hot = false;
                    for &blk in func.block_order.iter() {
                        if block_raw_weight(block_weights, blk) >= HOT_BLOCK_WEIGHT_MIN {
                            let base = to_idx(blk.0) * words_per_block;
                            if dense_bitset_test(&dense_live_in, base, g_u32)
                                || dense_bitset_test(&dense_live_out, base, g_u32)
                            {
                                dense_hot = true;
                                break;
                            }
                        }
                    }
                    assert_eq!(
                        sparse.vreg_crosses_hot[g], dense_hot,
                        "{name}: vreg_crosses_hot mismatch for g={g} (v={})",
                        global_to_vreg[g]
                    );
                }
            }

            // 3. Assert exact Wimmer–Franz `vreg_ranges` equality (dense Phase 3 vs sparse Phase 3 + merge).
            let mut dense_heads: Vec<u32, Alloc<'static>> = Vec::with_capacity_in(n_vregs, alloc);
            let mut sparse_heads: Vec<u32, Alloc<'static>> = Vec::with_capacity_in(n_vregs, alloc);
            for _ in 0..n_vregs {
                dense_heads.push(NONE_U32);
                sparse_heads.push(NONE_U32);
            }
            let mut dense_nodes: Vec<RangeNode, Alloc<'static>> = Vec::new_in(alloc);
            let mut sparse_nodes: Vec<RangeNode, Alloc<'static>> = Vec::new_in(alloc);
            for &blk in func.block_order.iter().rev() {
                let b = to_idx(blk.0);
                let (ls, le) = slice_at(&block_lin_range, b, (0, 0));
                if ls >= le {
                    continue;
                }
                let blk_start_pt = ls * 2;
                let blk_end_pt = (le - 1) * 2 + 1;
                // Dense seeding
                for w in 0..words_per_block {
                    let mut bits = dense_live_out[b * words_per_block + w];
                    while bits != 0 {
                        let tz = bits.trailing_zeros();
                        bits &= bits - 1;
                        let g_idx = (w << 6) + to_idx(tz);
                        let v_u32 = global_to_vreg[g_idx];
                        range_list_add(
                            &mut dense_heads[to_idx(v_u32)],
                            &mut dense_nodes,
                            blk_start_pt,
                            blk_end_pt,
                        );
                    }
                }
                // Sparse seeding (`def_and_live_out` only)
                let dlo_s = to_idx(slice_at(&sparse.def_lo_off, b, 0));
                let dlo_e = to_idx(slice_at(&sparse.def_lo_off, b + 1, 0));
                for &v_u32 in subslice(&sparse.def_lo_vregs, dlo_s, dlo_e) {
                    range_list_add(
                        &mut sparse_heads[to_idx(v_u32)],
                        &mut sparse_nodes,
                        blk_start_pt,
                        blk_end_pt,
                    );
                }
                // Reverse intra-block instruction walk for both
                let mut p = to_idx(le);
                while p > to_idx(ls) {
                    p -= 1;
                    let orig = to_idx(lin_to_orig[p]);
                    let op = &func.ops[orig];
                    let use_pt = u32_of(p).expect("p") * 2;
                    let def_pt = use_pt + 1;
                    visit_op_defs(op, &func.copy_pairs, |r| {
                        if let MReg::V(v) = r {
                            range_list_shorten_def(
                                &mut dense_heads[to_idx(v.0)],
                                &mut dense_nodes,
                                blk_start_pt,
                                def_pt,
                            );
                            range_list_shorten_def(
                                &mut sparse_heads[to_idx(v.0)],
                                &mut sparse_nodes,
                                blk_start_pt,
                                def_pt,
                            );
                        }
                    });
                    visit_op_uses(op, &func.copy_pairs, |r| {
                        if let MReg::V(v) = r {
                            range_list_add(
                                &mut dense_heads[to_idx(v.0)],
                                &mut dense_nodes,
                                blk_start_pt,
                                use_pt,
                            );
                            range_list_add(
                                &mut sparse_heads[to_idx(v.0)],
                                &mut sparse_nodes,
                                blk_start_pt,
                                use_pt,
                            );
                        }
                    });
                }
            }
            for vi in 0..n_vregs {
                let mut dense_vec = Vec::new_in(alloc);
                let mut cur = dense_heads[vi];
                while cur != NONE_U32 {
                    let n = dense_nodes[to_idx(cur)];
                    dense_vec.push((n.start, n.end));
                    cur = n.next;
                }
                let pt_slice = match vreg_to_global[vi] {
                    NONE_U32 => &[],
                    g => {
                        let gi = to_idx(g);
                        let ps = to_idx(slice_at(&sparse.pass_through_off, gi, 0));
                        let pe = to_idx(slice_at(&sparse.pass_through_off, gi + 1, 0));
                        subslice(&sparse.pass_through_ranges, ps, pe)
                    }
                };
                let mut sparse_vec: Vec<(u32, u32), Alloc<'static>> = Vec::new_in(alloc);
                let mut cur_a = sparse_heads[vi];
                let mut pt_idx = 0usize;
                while cur_a != NONE_U32 || pt_idx < pt_slice.len() {
                    let na = (cur_a != NONE_U32).then(|| sparse_nodes[to_idx(cur_a)]);
                    let nb = pt_slice.get(pt_idx).copied();
                    let (s, e) = match (na, nb) {
                        (Some(a), Some((bs, _be))) if a.start <= bs => {
                            cur_a = a.next;
                            (a.start, a.end)
                        }
                        (Some(_), Some((bs, be))) => {
                            pt_idx += 1;
                            (bs, be)
                        }
                        (Some(a), None) => {
                            cur_a = a.next;
                            (a.start, a.end)
                        }
                        (None, Some((bs, be))) => {
                            pt_idx += 1;
                            (bs, be)
                        }
                        (None, None) => break,
                    };
                    if let Some(last) = sparse_vec.last_mut().filter(|last| s <= last.1.saturating_add(1))
                    {
                        last.1 = last.1.max(e);
                    } else {
                        sparse_vec.push((s, e));
                    }
                }
                assert_eq!(sparse_vec.as_slice(), dense_vec.as_slice(), "{name}: live range mismatch for vreg {vi}");
            }
        }

        let alloc = test_alloc();

        // Case 1: Diamond + partial redef + same-block use-before-def + redef + trailing dead def.
        {
            let mut func = new_ssa(Os::MacOs);
            let b0 = func.new_block(false);
            let b1 = func.new_block(false);
            let b2 = func.new_block(false);
            let b3 = func.new_block(false);
            let v_cond = func.alloc_vreg(VRegClass::Gpr64);
            let v_x = func.alloc_vreg(VRegClass::Gpr64);
            let v_y = func.alloc_vreg(VRegClass::Gpr64);
            let v_local = func.alloc_vreg(VRegClass::Gpr64);
            let v_res = func.alloc_vreg(VRegClass::Gpr64);

            func.begin_block(b0);
            func.push_parallel_copy(
                &[
                    (MReg::V(v_cond), MReg::p(PReg::X0)),
                    (MReg::V(v_x), MReg::p(PReg::X1)),
                    (MReg::V(v_y), MReg::p(PReg::X2)),
                ],
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::Cbz { rt: MReg::V(v_cond), target: b2, wide: true },
                MInstFlags::TERMINATOR,
            );
            func.end_block(b0);

            // b1: use-before-def of v_x, then redef v_x, then use v_x into v_local, then dead redef of v_x!
            func.begin_block(b1);
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(v_x),
                    rn: MReg::V(v_x),
                    imm12: 7,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(v_local),
                    rn: MReg::V(v_x),
                    imm12: 3,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_x),
                    rn: MReg::V(v_local),
                    rm: MReg::V(v_y),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::B { target: b3 }, MInstFlags::TERMINATOR);
            func.end_block(b1);

            // b2: pass-through for v_x, redefs v_y, plus a dead def of v_local at end before fallthrough.
            func.begin_block(b2);
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(v_y),
                    rn: MReg::V(v_y),
                    imm12: 11,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::MovImm { dst: MReg::V(v_local), imm: 99, wide: true },
                MInstFlags::NONE,
            );
            func.end_block(b2);

            func.begin_block(b3);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_res),
                    rn: MReg::V(v_x),
                    rm: MReg::V(v_y),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_res), wide: true },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            func.end_block(b3);

            func.rebuild_cfg(alloc);
            assert_sparse_matches_dense_oracle("diamond_redef", &func, &[], alloc);
            allocate_mfunc(&mut func, MRaOpts::default(), alloc).expect("diamond allocate");
            assert_eq!(mverify(&func), Ok(()));
        }

        // Case 2: Nested loops + empty pass-through block + hot/cold weights + cold-exit value.
        {
            let mut func = new_ssa(Os::MacOs);
            let b_entry = func.new_block(false);
            let b_outer = func.new_block(true);
            let b_empty_hot = func.new_block(false);
            let b_inner = func.new_block(true);
            let b_outer_latch = func.new_block(false);
            let b_exit = func.new_block(false);

            let v_n = func.alloc_vreg(VRegClass::Gpr64);
            let v_m = func.alloc_vreg(VRegClass::Gpr64);
            let v_cold = func.alloc_vreg(VRegClass::Gpr64);
            let v_acc = func.alloc_vreg(VRegClass::Gpr64);
            let v_i = func.alloc_vreg(VRegClass::Gpr64);
            let v_j = func.alloc_vreg(VRegClass::Gpr64);

            func.begin_block(b_entry);
            func.push_parallel_copy(
                &[
                    (MReg::V(v_n), MReg::p(PReg::X0)),
                    (MReg::V(v_m), MReg::p(PReg::X1)),
                    (MReg::V(v_cold), MReg::p(PReg::X2)),
                ],
                MInstFlags::NONE,
            );
            func.push_inst(MOp::MovImm { dst: MReg::V(v_acc), imm: 0, wide: true }, MInstFlags::NONE);
            func.push_inst(MOp::Mov { dst: MReg::V(v_i), src: MReg::V(v_n), wide: true }, MInstFlags::NONE);
            func.push_inst(MOp::Cbz { rt: MReg::V(v_i), target: b_exit, wide: true }, MInstFlags::TERMINATOR);
            func.end_block(b_entry);

            func.begin_block(b_outer);
            func.push_inst(MOp::Mov { dst: MReg::V(v_j), src: MReg::V(v_m), wide: true }, MInstFlags::NONE);
            func.end_block(b_outer);

            // Empty hot pass-through block (0 insts, falls through to b_inner).
            func.begin_block(b_empty_hot);
            func.end_block(b_empty_hot);

            func.begin_block(b_inner);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_acc),
                    rn: MReg::V(v_acc),
                    rm: MReg::V(v_j),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::SubImm {
                    dst: MReg::V(v_j),
                    rn: MReg::V(v_j),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Cbnz { rt: MReg::V(v_j), target: b_inner, wide: true }, MInstFlags::TERMINATOR);
            func.end_block(b_inner);

            func.begin_block(b_outer_latch);
            func.push_inst(
                MOp::SubImm {
                    dst: MReg::V(v_i),
                    rn: MReg::V(v_i),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Cbnz { rt: MReg::V(v_i), target: b_outer, wide: true }, MInstFlags::TERMINATOR);
            func.end_block(b_outer_latch);

            func.begin_block(b_exit);
            let v_out = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_out),
                    rn: MReg::V(v_acc),
                    rm: MReg::V(v_cold),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_out), wide: true }, MInstFlags::NONE);
            func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            func.end_block(b_exit);

            let weights = [2u32, 16, 32, 64, 16, 1];
            func.rebuild_cfg(alloc);
            assert_sparse_matches_dense_oracle("nested_loops_hot_cold", &func, &weights, alloc);
            let out = allocate_mfunc(
                &mut func,
                MRaOpts { block_weights: &weights, ..MRaOpts::default() },
                alloc,
            )
            .expect("nested loops allocate");
            assert_eq!(out.stats.vregs_cold_split, 1, "v_cold must cold-split across hot nested loop");
            assert_eq!(mverify(&func), Ok(()));
        }

        // Case 3: Irreducible two-entry loop (`entry -> A`, `entry -> B`, `A <-> B`, `A/B -> exit`)
        // plus an unreachable block in `block_order` AND a detached block outside `block_order`.
        {
            let mut func = new_ssa(Os::MacOs);
            let b_entry = func.new_block(false);
            let b_a = func.new_block(false);
            let b_b = func.new_block(false);
            let b_exit = func.new_block(false);
            let b_unreach_in_order = func.new_block(false);
            let b_detached = func.new_block(false);

            let v_sel = func.alloc_vreg(VRegClass::Gpr64);
            let v_p = func.alloc_vreg(VRegClass::Gpr64);
            let v_q = func.alloc_vreg(VRegClass::Gpr64);
            let v_cnt = func.alloc_vreg(VRegClass::Gpr64);

            func.begin_block(b_entry);
            func.push_parallel_copy(
                &[
                    (MReg::V(v_sel), MReg::p(PReg::X0)),
                    (MReg::V(v_p), MReg::p(PReg::X1)),
                    (MReg::V(v_q), MReg::p(PReg::X2)),
                    (MReg::V(v_cnt), MReg::p(PReg::X3)),
                ],
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Cbz { rt: MReg::V(v_sel), target: b_b, wide: true }, MInstFlags::TERMINATOR);
            func.end_block(b_entry);

            // A: uses v_p & v_q, redefs v_p, jumps to B or exit.
            func.begin_block(b_a);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_p),
                    rn: MReg::V(v_p),
                    rm: MReg::V(v_q),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::SubImm {
                    dst: MReg::V(v_cnt),
                    rn: MReg::V(v_cnt),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Cbz { rt: MReg::V(v_cnt), target: b_exit, wide: true }, MInstFlags::TERMINATOR);
            func.end_block(b_a);

            // B: uses v_q & v_p, redefs v_q, branches back to A or falls through to exit.
            func.begin_block(b_b);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_q),
                    rn: MReg::V(v_q),
                    rm: MReg::V(v_p),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::SubImm {
                    dst: MReg::V(v_cnt),
                    rn: MReg::V(v_cnt),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Cbnz { rt: MReg::V(v_cnt), target: b_a, wide: true }, MInstFlags::TERMINATOR);
            func.end_block(b_b);

            func.begin_block(b_exit);
            let v_sum = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_sum),
                    rn: MReg::V(v_p),
                    rm: MReg::V(v_q),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_sum), wide: true }, MInstFlags::NONE);
            func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            func.end_block(b_exit);

            // Unreachable block still in `block_order` branching into `b_a`.
            func.begin_block(b_unreach_in_order);
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(v_p),
                    rn: MReg::V(v_p),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::B { target: b_a }, MInstFlags::TERMINATOR);
            func.end_block(b_unreach_in_order);

            // Detached block: has insts & an edge into `b_b`, then removed from `block_order`
            // to verify `block_ord_pos[pb] == NONE_U32` filtering matches dense dataflow!
            func.begin_block(b_detached);
            func.push_inst(MOp::B { target: b_b }, MInstFlags::TERMINATOR);
            func.end_block(b_detached);
            assert_eq!(func.block_order.pop(), Some(b_detached));

            let weights = [2u32, 32, 32, 1, 1, 64];
            func.rebuild_cfg(alloc);
            assert_sparse_matches_dense_oracle("irreducible_and_detached", &func, &weights, alloc);

            // Restore `b_detached` in `block_order` so `mverify` accepts the full function for `allocate_mfunc`.
            func.block_order.push(b_detached);
            func.rebuild_cfg(alloc);
            assert_sparse_matches_dense_oracle("irreducible_all_in_order", &func, &weights, alloc);
            allocate_mfunc(
                &mut func,
                MRaOpts { block_weights: &weights, ..MRaOpts::default() },
                alloc,
            )
            .expect("irreducible allocate");
            assert_eq!(mverify(&func), Ok(()));
        }

        // Case 4: Single-block self-loop with use-before-def + multi-def + loop-invariant + local VReg.
        {
            let mut func = new_ssa(Os::MacOs);
            let b_entry = func.new_block(false);
            let b_loop = func.new_block(true);
            let b_exit = func.new_block(false);

            let v_inv = func.alloc_vreg(VRegClass::Gpr64);
            let v_acc = func.alloc_vreg(VRegClass::Gpr64);
            let v_cnt = func.alloc_vreg(VRegClass::Gpr64);
            let v_tmp = func.alloc_vreg(VRegClass::Gpr64);

            func.begin_block(b_entry);
            func.push_parallel_copy(
                &[
                    (MReg::V(v_inv), MReg::p(PReg::X0)),
                    (MReg::V(v_acc), MReg::p(PReg::X1)),
                    (MReg::V(v_cnt), MReg::p(PReg::X2)),
                ],
                MInstFlags::NONE,
            );
            func.end_block(b_entry);

            // Self-loop: reads v_acc & v_inv, writes v_tmp (block-local), redefs v_acc TWICE,
            // decrements v_cnt, branches back to b_loop.
            func.begin_block(b_loop);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_tmp),
                    rn: MReg::V(v_acc),
                    rm: MReg::V(v_inv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(v_acc),
                    rn: MReg::V(v_tmp),
                    imm12: 3,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(v_acc),
                    rn: MReg::V(v_acc),
                    rm: MReg::V(v_inv),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::SubImm {
                    dst: MReg::V(v_cnt),
                    rn: MReg::V(v_cnt),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.push_inst(
                MOp::Cbnz { rt: MReg::V(v_cnt), target: b_loop, wide: true },
                MInstFlags::TERMINATOR,
            );
            func.end_block(b_loop);

            func.begin_block(b_exit);
            func.push_inst(
                MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_acc), wide: true },
                MInstFlags::NONE,
            );
            func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            func.end_block(b_exit);

            let weights = [1u32, 64, 1];
            func.rebuild_cfg(alloc);
            assert_sparse_matches_dense_oracle("single_block_self_loop", &func, &weights, alloc);
            allocate_mfunc(
                &mut func,
                MRaOpts { block_weights: &weights, ..MRaOpts::default() },
                alloc,
            )
            .expect("self-loop allocate");
            assert_eq!(mverify(&func), Ok(()));
        }
    }

    #[test]
    fn mra_mega_function_sparse_liveness_stays_within_tight_memory_budget() {
        use core::alloc::{AllocError, Allocator, Layout};
        use core::ptr::NonNull;
        use core::sync::atomic::{AtomicUsize, Ordering};
        use blaze_own::Erased;
        use blaze_own::testing::TestHeap;

        /// Test allocator enforcing a hard live-byte ceiling and tracking exact peak live bytes.
        struct BudgetAlloc {
            live: AtomicUsize,
            peak: AtomicUsize,
            limit: AtomicUsize,
        }
        impl BudgetAlloc {
            fn new(limit: usize) -> Self {
                Self {
                    live: AtomicUsize::new(0),
                    peak: AtomicUsize::new(0),
                    limit: AtomicUsize::new(limit),
                }
            }
            fn live_bytes(&self) -> usize {
                self.live.load(Ordering::Relaxed)
            }
            fn peak_bytes(&self) -> usize {
                self.peak.load(Ordering::Relaxed)
            }
            fn reset_peak_and_set_limit(&self, new_limit: usize) {
                let cur = self.live.load(Ordering::Relaxed);
                self.peak.store(cur, Ordering::Relaxed);
                self.limit.store(new_limit, Ordering::Relaxed);
            }
            fn reserve_bytes(&self, add: usize) -> Result<(), AllocError> {
                let mut cur = self.live.load(Ordering::Relaxed);
                loop {
                    let next = cur.checked_add(add).ok_or(AllocError)?;
                    if next > self.limit.load(Ordering::Relaxed) {
                        return Err(AllocError);
                    }
                    match self.live.compare_exchange_weak(
                        cur,
                        next,
                        Ordering::AcqRel,
                        Ordering::Relaxed,
                    ) {
                        Ok(_) => {
                            let mut p = self.peak.load(Ordering::Relaxed);
                            while next > p {
                                match self.peak.compare_exchange_weak(
                                    p,
                                    next,
                                    Ordering::AcqRel,
                                    Ordering::Relaxed,
                                ) {
                                    Ok(_) => break,
                                    Err(actual) => p = actual,
                                }
                            }
                            return Ok(());
                        }
                        Err(actual) => cur = actual,
                    }
                }
            }
            fn release_bytes(&self, sub: usize) {
                self.live.fetch_sub(sub, Ordering::AcqRel);
            }
        }
        // SAFETY: All blocks come from the same TestHeap. Forward the caller's
        // layouts and zeroing request unchanged. Refusing a growth leaves the
        // old block live, and a failed heap request rolls back its reservation.
        unsafe impl Allocator for BudgetAlloc {
            fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
                self.reserve_bytes(layout.size())?;
                match TestHeap.allocate(layout) {
                    Ok(ptr) => Ok(ptr),
                    Err(e) => {
                        self.release_bytes(layout.size());
                        Err(e)
                    }
                }
            }
            fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
                self.reserve_bytes(layout.size())?;
                match TestHeap.allocate_zeroed(layout) {
                    Ok(ptr) => Ok(ptr),
                    Err(e) => {
                        self.release_bytes(layout.size());
                        Err(e)
                    }
                }
            }
            unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
                // SAFETY: Caller contract matches `TestHeap::deallocate`.
                unsafe { TestHeap.deallocate(ptr, layout) };
                self.release_bytes(layout.size());
            }
            unsafe fn grow(
                &self,
                ptr: NonNull<u8>,
                old: Layout,
                new: Layout,
            ) -> Result<NonNull<[u8]>, AllocError> {
                let delta = new.size().saturating_sub(old.size());
                self.reserve_bytes(delta)?;
                // SAFETY: Caller contract matches `TestHeap::grow`.
                match unsafe { TestHeap.grow(ptr, old, new) } {
                    Ok(p) => Ok(p),
                    Err(e) => {
                        self.release_bytes(delta);
                        Err(e)
                    }
                }
            }
            unsafe fn grow_zeroed(
                &self,
                ptr: NonNull<u8>,
                old: Layout,
                new: Layout,
            ) -> Result<NonNull<[u8]>, AllocError> {
                let delta = new.size().saturating_sub(old.size());
                self.reserve_bytes(delta)?;
                // SAFETY: Caller contract matches `TestHeap::grow_zeroed`.
                match unsafe { TestHeap.grow_zeroed(ptr, old, new) } {
                    Ok(p) => Ok(p),
                    Err(e) => {
                        self.release_bytes(delta);
                        Err(e)
                    }
                }
            }
            unsafe fn shrink(
                &self,
                ptr: NonNull<u8>,
                old: Layout,
                new: Layout,
            ) -> Result<NonNull<[u8]>, AllocError> {
                // SAFETY: Caller contract matches `TestHeap::shrink`.
                let res = unsafe { TestHeap.shrink(ptr, old, new) };
                if res.is_ok() {
                    self.release_bytes(old.size().saturating_sub(new.size()));
                }
                res
            }
        }

        // 16,384 blocks x 16,384 cross-block global VRegs:
        // 4 dense bitsets (`v_use`, `v_def`, `v_live_in`, `v_live_out`) would require:
        //   4 * 16_384 * (16_384 / 64) * 8 bytes = 128 MiB!
        // Plus one global accumulator `v_long` live across ALL 16,384 blocks!
        const N_BLOCKS: usize = 16_384;
        const DENSE_BITSET_BYTES: usize = 4 * N_BLOCKS * (N_BLOCKS / 64) * 8;
        const TIGHT_MRA_BUDGET_BYTES: usize = 12 * 1024 * 1024; // 12 MiB (< 1/10 of 128 MiB!)
        assert_eq!(DENSE_BITSET_BYTES, 128 * 1024 * 1024);

        let budget = Erased::new(BudgetAlloc::new(usize::MAX));
        let alloc = budget.handle();
        let mut func = MFunc::new(MFuncOpts {
            os: Os::MacOs,
            is_ssa: true,
            ret_live_gprs: VOID_RET_LIVE_GPRS | 1,
            alloc,
        });

        let mut blocks: Vec<crate::opt::mfunc::MBlock, Alloc<'_>> =
            Vec::with_capacity_in(N_BLOCKS, alloc);
        for _ in 0..N_BLOCKS {
            blocks.push(func.new_block(false));
        }
        let v_long = func.alloc_vreg(VRegClass::Gpr64);
        let mut chain_vregs: Vec<VReg, Alloc<'_>> = Vec::with_capacity_in(N_BLOCKS, alloc);
        for _ in 0..N_BLOCKS {
            chain_vregs.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        // Block 0: defines `v_long` and `chain_vregs[0]`.
        func.begin_block(blocks[0]);
        func.push_parallel_copy(
            &[
                (MReg::V(v_long), MReg::p(PReg::X0)),
                (MReg::V(chain_vregs[0]), MReg::p(PReg::X1)),
            ],
            MInstFlags::NONE,
        );
        func.end_block(blocks[0]);

        // Blocks 1..N_BLOCKS-1: each block uses `chain_vregs[i - 1]` (making it upward-exposed /
        // global!) and defines `chain_vregs[i]`. `v_long` passes through all 16,384 blocks.
        for i in 1..(N_BLOCKS - 1) {
            func.begin_block(blocks[i]);
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(chain_vregs[i]),
                    rn: MReg::V(chain_vregs[i - 1]),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            func.end_block(blocks[i]);
        }

        // Final block: consumes both `chain_vregs[N_BLOCKS - 2]` and `v_long` (so all 16,384
        // VRegs are genuinely upward-exposed cross-block globals!).
        let last = N_BLOCKS - 1;
        func.begin_block(blocks[last]);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(chain_vregs[last]),
                rn: MReg::V(chain_vregs[last - 1]),
                rm: MReg::V(v_long),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(chain_vregs[last]), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(blocks[last]);
        func.rebuild_cfg(alloc);

        // Lock in a 12 MiB headroom ceiling above `func`'s own baseline live bytes.
        let baseline_live = budget.inner().live_bytes();
        budget
            .inner()
            .reset_peak_and_set_limit(baseline_live + TIGHT_MRA_BUDGET_BYTES);

        let out = allocate_mfunc(&mut func, MRaOpts::default(), alloc)
            .expect("16384x16384 mega-function must allocate cleanly under tight 12 MiB budget");
        let peak_delta = budget.inner().peak_bytes().saturating_sub(baseline_live);

        assert!(!func.is_ssa);
        assert_eq!(out.stats.spill_slots_used, 0);
        assert_eq!(mverify(&func), Ok(()));
        assert!(
            peak_delta <= TIGHT_MRA_BUDGET_BYTES,
            "peak MRA allocation delta ({peak_delta} bytes) exceeded budget ({TIGHT_MRA_BUDGET_BYTES} bytes); dense bitsets alone would be {DENSE_BITSET_BYTES} bytes"
        );
    }

    #[test]
    fn large_offset_ldp_dual_spilled_defs_preserves_both_values() {
        // Reproduces the Stage-2 `blaze::run_package::locate` crash: `Ldp` defines 2 spilled GPRs
        // (`X16` and `X17`) whose spill slots both exceed `32 KiB` (`spill_base_off = 0xa000`).
        // Previously `emit_spill_store(X16, off0, X64, X17)` emitted `add x17, sp, #0xa, lsl #12`,
        // overwriting `X17` before `post_stores[1]` stored `X17` to `[sp + off1]`.
        let alloc = test_alloc();
        let mut func = new_ssa(Os::MacOs);
        let b0 = func.new_block(false);
        let v_ptr = func.alloc_vreg(VRegClass::Gpr64);
        let v_a = func.alloc_vreg(VRegClass::Gpr64);
        let v_b = func.alloc_vreg(VRegClass::Gpr64);

        // Pin 32 non-remat GPR live ranges across the `Ldp` so ALL allocatable GPRs are busy
        // with shorter live ranges than `(v_a, v_b)` and BOTH `v_a` and `v_b` spill at `>= 0xa000`.
        let mut crowd: Vec<VReg, Alloc<'static>> = Vec::new_in(alloc);
        for _ in 0..32 {
            crowd.push(func.alloc_vreg(VRegClass::Gpr64));
        }

        func.begin_block(b0);
        func.push_inst(
            MOp::Mov { dst: MReg::V(v_ptr), src: MReg::p(PReg::X0), wide: true },
            MInstFlags::NONE,
        );
        for (idx, &vc) in crowd.iter().enumerate() {
            // Non-rematerializable `AddImm` from `v_ptr` so linear scan cannot remat them.
            func.push_inst(
                MOp::AddImm {
                    dst: MReg::V(vc),
                    rn: MReg::V(v_ptr),
                    imm12: u16::try_from(idx + 1).expect("fits u16"),
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
        }
        // `Ldp` defines `v_a` and `v_b` simultaneously while all 26 GPRs are occupied.
        func.push_inst(
            MOp::Ldp {
                dst0: MReg::V(v_a),
                dst1: MReg::V(v_b),
                base: MReg::V(v_ptr),
                off: 0,
                size: crate::opt::mfunc::MemSize::X64,
                post_idx: false,
                pre_idx: false,
            },
            MInstFlags::MEM_READ,
        );
        // Keep `v_ptr` and every crowd vreg live strictly past `Ldp` (so `v_ptr` does not free
        // a register at `Ldp`), leaving 0 free GPRs for both `v_a` and `v_b`!
        let mut v_sum = v_ptr;
        for &vc in crowd.iter() {
            let next = func.alloc_vreg(VRegClass::Gpr64);
            func.push_inst(
                MOp::AddReg {
                    dst: MReg::V(next),
                    rn: MReg::V(v_sum),
                    rm: MReg::V(vc),
                    shift: None,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            v_sum = next;
        }
        // Return `v_a + (v_b << 1) + (v_sum - v_sum)` so the exact pair dominates.
        let v_zero = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::SubReg {
                dst: MReg::V(v_zero),
                rn: MReg::V(v_sum),
                rm: MReg::V(v_sum),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let v_res = func.alloc_vreg(VRegClass::Gpr64);
        func.push_inst(
            MOp::AddReg {
                dst: MReg::V(v_res),
                rn: MReg::V(v_a),
                rm: MReg::V(v_b),
                shift: Some(MShift::Lsl(1)),
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::p(PReg::X0),
                rn: MReg::V(v_res),
                rm: MReg::V(v_zero),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);
        func.rebuild_cfg(alloc);

        let opts = MRaOpts { spill_base_off: 0xa000, allow_x29_leaf: false, ..MRaOpts::default() };
        let out = allocate_mfunc(&mut func, opts, alloc)
            .expect("large-offset dual-spilled Ldp must allocate cleanly");
        assert_eq!(mverify(&func), Ok(()));
        assert!(out.stats.spill_slots_used >= 2);

        // Structural proof: right after `Ldp x16, x17, [...]`, `X17` MUST be parked via `fmov d, x17`
        // BEFORE any `add x17, sp, #hi, lsl #12` overwrites `X17`!
        let mut saw_ldp_x16_x17 = false;
        for (i, op) in func.ops.iter().enumerate() {
            if matches!(*op, MOp::Ldp {
                dst0: MReg::P(PReg::X16), dst1: MReg::P(PReg::X17), ..
            }) {
                saw_ldp_x16_x17 = true;
                let window = &func.ops[i + 1..(i + 8).min(func.ops.len())];
                let park_pos = window.iter().position(|w| {
                    matches!(
                        *w,
                        MOp::FpAlu {
                            op: crate::opt::mfunc::FpAluOp::MovFromGpr,
                            rn: MReg::P(PReg::X17),
                            double: true,
                            ..
                        }
                    )
                });
                let clobber_pos = window.iter().position(|w| {
                    matches!(
                        *w,
                        MOp::AddImm { dst: MReg::P(PReg::X17), rn: MReg::SP, shift12: true, .. }
                    )
                });
                assert!(
                    park_pos.is_some() && clobber_pos.is_some() && park_pos < clobber_pos,
                    "X17 must be parked in FP scratch before `add x17, sp, #hi, lsl #12` clobbers it: window={window:?}"
                );
            }
        }
        assert!(saw_ldp_x16_x17, "test must exercise dual-spilled Ldp x16, x17");

        // Live execution proof on Apple Silicon hardware with a real `> 0xa000`-byte frame!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let mut framed = MFunc::with_rebuild_capacity(&func, false, 0, 0, alloc);
            let fb = framed.new_block(false);
            framed.begin_block(fb);
            // The manual frame below has 4 KiB for spills and saves only X19..X28.
            assert!(out.spill_bytes <= 0x1000);
            assert_eq!(out.used_callee_saved_gprs >> 29, 0);
            assert_eq!(out.used_callee_saved_fps, 0);
            // Reserve `0xb000` bytes on stack (`0xa000` base + `0x1000` spill + callee saves).
            framed.push_inst(
                MOp::SubImm {
                    dst: MReg::SP,
                    rn: MReg::SP,
                    imm12: 0xb,
                    shift12: true,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            // Save all callee-saved GPRs `X19..=X28` at `[sp + 0..80]`.
            for r in 19u8..=28u8 {
                framed.push_inst(
                    MOp::Str {
                        src: MReg::gpr(r),
                        addr: AddrMode::BaseOff { base: MReg::SP, off: i32::from(r - 19) * 8 },
                        size: MemSize::X64,
                    },
                    MInstFlags::MEM_WRITE,
                );
            }
            for &op in func.ops.iter() {
                if matches!(op, MOp::Ret) {
                    for r in 19u8..=28u8 {
                        framed.push_inst(
                            MOp::Ldr {
                                dst: MReg::gpr(r),
                                addr: AddrMode::BaseOff { base: MReg::SP, off: i32::from(r - 19) * 8 },
                                size: MemSize::X64,
                                signed: false,
                            },
                            MInstFlags::MEM_READ,
                        );
                    }
                    framed.push_inst(
                        MOp::AddImm {
                            dst: MReg::SP,
                            rn: MReg::SP,
                            imm12: 0xb,
                            shift12: true,
                            wide: true,
                            sets_flags: false,
                        },
                        MInstFlags::NONE,
                    );
                }
                framed.push_inst(op, MInstFlags::NONE);
            }
            framed.end_block(fb);
            framed.rebuild_cfg(alloc);
            assert_eq!(mverify(&framed), Ok(()));
            let enc = mencode(&framed, alloc).expect("mencode must succeed");
            let mut bytes: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(enc.words.len() * 4, alloc);
            for &w in enc.words.iter() {
                for b in w.to_le_bytes() {
                    bytes.push(b);
                }
            }
            let exec = blaze_launch_rt::exec::Executable::new(&bytes, 0).expect("W^X mapping");
            // SAFETY: The framed leaf loads two u64s at X0, then returns one in X0.
            // Both the aligned pair and executable remain live for the call.
            let f: extern "C" fn(*const u64) -> u64 = unsafe { exec.as_fn() };
            let pair: [u64; 2] = [0x1122_3344_5566_7788, 0x0000_0000_0000_000a];
            let got = f(pair.as_ptr());
            let want = pair[0].wrapping_add(pair[1] << 1);
            assert_eq!(got, want, "Ldp second word (len=10) must not be clobbered by sp+0xa000");
        }
    }

    #[test]
    fn large_offset_fp_and_gpr_spilled_uses_and_writeback_fp_ldr_do_not_clobber_x16() {
        use super::{AllocLoc, RewriteOut, VRegMeta, rewrite_single_inst};
        use crate::opt::mfunc::{AddrMode, MemSize};

        let alloc = test_alloc();
        // 1. Pre-reload: `Str { src: fp_v0, addr: BaseOff { base: gpr_v1, off: 0 } }` where BOTH
        //    `fp_v0` and `gpr_v1` are spilled at `> 32 KiB`. FP reload MUST precede GPR reload so
        //    `add x16, sp, #hi, lsl #12` for FP does not clobber `X16` holding `gpr_v1`.
        let mut out = RewriteOut::new(16, 0xa000, PReg::Sp, 0x100, alloc);
        let alloc_loc = [
            AllocLoc::Spill { off: 0xa000, size: MemSize::D64 },
            AllocLoc::Spill { off: 0xa008, size: MemSize::X64 },
        ];
        let metas = [VRegMeta::new(VRegClass::Fp64), VRegMeta::new(VRegClass::Gpr64)];
        let op = MOp::Str {
            src: MReg::V(VReg(0)),
            addr: AddrMode::BaseOff { base: MReg::V(VReg(1)), off: 0 },
            size: MemSize::D64,
        };
        let orig_ops = [op];
        let orig_notes = [super::NO_NOTE];
        rewrite_single_inst(
            0,
            op,
            MInstFlags::MEM_WRITE,
            super::NO_VFLAG,
            super::NO_VFLAG,
            super::NO_NOTE,
            &alloc_loc,
            &metas,
            &orig_ops,
            &orig_notes,
            &mut out,
            0,
            0,
        )
        .expect("FP+GPR large-offset pre-reload must succeed");
        let fp_ldr_pos = out
            .ops
            .iter()
            .position(|o| matches!(*o, MOp::Ldr { dst: MReg::P(PReg::V(30)), .. }))
            .expect("FP spill reload into V30");
        let gpr_ldr_pos = out
            .ops
            .iter()
            .position(|o| matches!(*o, MOp::Ldr { dst: MReg::P(PReg::X16), .. }))
            .expect("GPR spill reload into X16");
        assert!(
            fp_ldr_pos < gpr_ldr_pos,
            "FP spill reload must run before GPR reload into X16: ops={:?}",
            out.ops
        );

        // 2. Post-store: writeback FP `Ldr { dst: fp_v0, addr: PostIdx { base: gpr_v1, off: 8 } }`
        //    where BOTH `fp_v0` (`V30`) and `gpr_v1` (`X16`) are spilled at `> 32 KiB`.
        //    The GPR post-store MUST run before the FP post-store so `add x16, sp, #hi, lsl #12`
        //    for FP does not clobber `X16` before `X16` is stored!
        let mut out2 = RewriteOut::new(16, 0xa000, PReg::Sp, 0x100, alloc);
        let wb_op = MOp::Ldr {
            dst: MReg::V(VReg(0)),
            addr: AddrMode::PostIdx { base: MReg::V(VReg(1)), off: 8 },
            size: MemSize::D64,
            signed: false,
        };
        let wb_ops = [wb_op];
        rewrite_single_inst(
            0,
            wb_op,
            MInstFlags::MEM_READ,
            super::NO_VFLAG,
            super::NO_VFLAG,
            super::NO_NOTE,
            &alloc_loc,
            &metas,
            &wb_ops,
            &orig_notes,
            &mut out2,
            0,
            0,
        )
        .expect("writeback FP Ldr large-offset post-store must succeed");
        let gpr_str_pos = out2
            .ops
            .iter()
            .position(|o| matches!(*o, MOp::Str { src: MReg::P(PReg::X16), .. }))
            .expect("GPR spill store from X16");
        let fp_str_pos = out2
            .ops
            .iter()
            .position(|o| matches!(*o, MOp::Str { src: MReg::P(PReg::V(30)), .. }))
            .expect("FP spill store from V30");
        assert!(
            gpr_str_pos < fp_str_pos,
            "GPR post-store must run before FP post-store using X16 as addr scratch: ops={:?}",
            out2.ops
        );
    }

    #[test]
    fn call_clobber_of_live_spill_base_names_the_register() {
        let f = new_ssa(Os::MacOs);
        let mut slots = super::SpillSlots::new(0);
        slots.alloc_slot(crate::opt::mfunc::MemSize::X64).unwrap();
        for (reg, bit) in [(PReg::Sp, 31), (PReg::X28, 28)] {
            let opts = MRaOpts { spill_base_reg: reg, ..MRaOpts::default() };
            let err = super::RegWrites::default()
                .finish(&f, opts, true, RegSet(1u64 << bit), &slots, super::MRaStats::default())
                .unwrap_err();
            assert_eq!(err, super::MRaError::ClobberedSpillBase { reg });
        }
    }

    #[test]
    fn spill_slots_align_mixed_widths_and_reject_frame_end_overflow() {
        use super::{MRaError, SpillSlots};
        use crate::opt::mfunc::MemSize;

        let mut slots = SpillSlots::new(32);
        assert_eq!(slots.alloc_slot(MemSize::X64), Ok(32));
        assert_eq!(slots.alloc_slot(MemSize::Q128), Ok(48));
        assert_eq!(slots.alloc_slot(MemSize::D64), Ok(64));
        assert_eq!(slots.total_bytes_aligned16(), Ok(48));

        let off = u32::MAX & !15;
        for size in [MemSize::X64, MemSize::Q128] {
            let mut slots = SpillSlots::new(off);
            assert_eq!(slots.alloc_slot(size), Err(MRaError::InvalidSpillOffset { off }));
            assert_eq!(slots.count, 0);
            assert_eq!(slots.total_bytes_aligned16(), Ok(0));
        }
    }

    #[test]
    fn scalar_self_move_clears_upper_lanes_but_vector_self_move_is_redundant() {
        use crate::opt::mfunc::{FpAluOp, VecAluOp};

        for double in [false, true] {
            for mode in [0u8, 1u8, 2u8] {
                let mut f = new_ssa(Os::MacOs);
                f.ret_live_gprs = VOID_RET_LIVE_GPRS;
                let block = f.new_block(false);
                let reg = MReg::vec(8);
                let scalar = MOp::FpAlu {
                    op: FpAluOp::Mov, dst: reg, rn: reg, rm: None, ra: None, double,
                };
                f.begin_block(block);
                f.push_inst(scalar, MInstFlags::NONE);
                f.push_inst(MOp::VecAlu {
                    op: VecAluOp::Mov, dst: reg, rn: reg, rm: None, elem_size: 0,
                }, MInstFlags::NONE);
                f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
                f.end_block(block);
                let out = match mode {
                    0 => allocate_mfunc(&mut f, MRaOpts::default(), test_alloc()).unwrap(),
                    1 => allocate_mfunc(
                        &mut f,
                        MRaOpts { fast_mode: true, ..MRaOpts::default() },
                        test_alloc(),
                    )
                    .unwrap(),
                    _ => super::mra_fast::allocate_mfunc_tpde_forward(
                        &mut f,
                        MRaOpts::default(),
                        true,
                        test_alloc(),
                    )
                    .unwrap()
                    .0,
                };
                assert_eq!(mverify(&f), Ok(()));
                assert_eq!(f.ops.as_slice(), &[scalar, MOp::Ret]);
                assert_eq!(out.used_callee_saved_fps, 1 << 8);
            }
        }
    }

    #[test]
    fn parallel_copy_small_banks_match_every_simultaneous_assignment() {
        use super::{CopyLoc, MRaError, mra_fast::{CopyWorkspace, lower_parallel_copy_locs}};
        use crate::opt::mfunc::MInst;

        let alloc = test_alloc();
        let mut workspace = CopyWorkspace::new(0, alloc);
        let mut pending = Vec::new_in(alloc);
        for fp in [false, true] {
            let reg = |r| CopyLoc::Reg(if fp { PReg::V(r) } else { PReg::Gpr(r) });
            let index = |loc| match loc {
                CopyLoc::Reg(PReg::Gpr(r)) if !fp => usize::from(r),
                CopyLoc::Reg(PReg::V(r)) if fp => usize::from(r),
                CopyLoc::Reg(_) | CopyLoc::Spill { .. } | CopyLoc::Remat { .. } => {
                    panic!("unexpected location in same-bank copy {loc:?}")
                }
            };
            // Four destinations, each reading one of five old values. This
            // includes identities, fanout, open chains, swaps and 3/4-cycles.
            // Padding selects the indexed scheduler without occupying scratch.
            for padded in [false, true] {
                for mut code in 0..625u32 {
                    let mut values: [usize; 32] = core::array::from_fn(|i| i);
                    let mut expected = [0; 4];
                    for dst in 0u8..4 {
                        let src = u8::try_from(code % 5).unwrap();
                        code /= 5;
                        pending.push((reg(dst), reg(src)));
                        expected[usize::from(dst)] = usize::from(src);
                    }
                    if padded {
                        for r in (5u8..=15).chain([19, 20]) {
                            pending.push((reg(r), reg(r)));
                        }
                    }
                    lower_parallel_copy_locs(MInst(0), &mut pending, &mut workspace, 0, |d, s, _| {
                        values[index(d)] = values[index(s)];
                        Ok(())
                    }).unwrap();
                    assert_eq!(&values[..4], &expected);
                    assert_eq!(values[4], 4);
                    assert!(pending.is_empty());
                }
            }
            pending.push((reg(0), reg(1)));
            pending.push((reg(1), reg(0)));
            assert_eq!(
                lower_parallel_copy_locs(MInst(1), &mut pending, &mut workspace, u64::MAX, |_, _, _| {
                    panic!("no scratch can be overwritten")
                }),
                Err(MRaError::SpillScratchExhausted { inst: MInst(1) }),
            );
            pending.clear();
        }
    }

    #[test]
    fn parallel_copy_swaps_and_fanout_match_simultaneous_assignment() {
        use super::{CopyLoc, MRaError, to_idx};
        use super::mra_fast::{CopyWorkspace, lower_parallel_copy_locs};
        use crate::opt::mfunc::{MInst, MemSize};

        let alloc = test_alloc();
        let mut workspace = CopyWorkspace::new(0xa000, alloc);
        let mut pending = Vec::new_in(alloc);
        let slot = |i: u32| CopyLoc::Spill { off: 0xa000 + 8 * i, size: MemSize::X64 };
        let index = |loc| match loc {
            CopyLoc::Spill { off, .. } => to_idx((off - 0xa000) / 8),
            CopyLoc::Reg(PReg::X17) => 19,
            CopyLoc::Reg(_) | CopyLoc::Remat { .. } => panic!("expected a spill or X17, X16 is live"),
        };
        // Cross the tiny-copy threshold in both directions, reusing the workspace.
        for swaps in [18u32, 2, 18] {
            let mut values = [0u32; 20];
            for i in 0..swaps {
                values[to_idx(i)] = i + 1;
                pending.push((slot(i), slot(i ^ 1)));
            }
            pending.push((slot(swaps), slot(0)));
            lower_parallel_copy_locs(MInst(7), &mut pending, &mut workspace, 1 << 16, |d, s, _| {
                values[index(d)] = values[index(s)];
                Ok(())
            }).expect("cyclic copies");
            assert!(pending.is_empty());
            for i in 0..swaps {
                assert_eq!(values[to_idx(i)], (i ^ 1) + 1);
            }
            assert_eq!(values[to_idx(swaps)], 1);
        }
        for i in 0..17 {
            pending.push((slot(i), slot(i + 1)));
        }
        pending.push((slot(0), slot(2)));
        assert_eq!(
            lower_parallel_copy_locs(MInst(8), &mut pending, &mut workspace, 0, |_, _, _| {
                panic!("duplicate destination must fail before emission")
            }),
            Err(MRaError::InvalidParallelCopy { inst: MInst(8) }),
        );
    }

    #[test]
    fn parallel_copy_reads_old_frame_before_replacing_sp() {
        use super::{CopyLoc, mra_fast::{CopyWorkspace, lower_parallel_copy_locs}};
        use crate::opt::mfunc::{MInst, MemSize};

        let alloc = test_alloc();
        let mut workspace = CopyWorkspace::new(0, alloc);
        let sp = CopyLoc::Reg(PReg::Sp);
        let x0 = CopyLoc::Reg(PReg::X0);
        let tmp = CopyLoc::Reg(PReg::X16);
        let slot = CopyLoc::Spill { off: 8, size: MemSize::X64 };
        for padding in [0u8, 15] {
            let mut pending = Vec::new_in(alloc);
            pending.push((sp, x0));
            pending.push((x0, slot));
            // Exercise both scheduler paths with the same dependencies.
            for r in 1..=padding {
                let reg = CopyLoc::Reg(PReg::Gpr(r));
                pending.push((reg, reg));
            }
            let mut trace = Vec::new_in(alloc);
            lower_parallel_copy_locs(MInst(0), &mut pending, &mut workspace, 0, |dst, src, live| {
                if src == slot {
                    assert_ne!(live & (1 << 16), 0, "saved X0 must survive the reload");
                }
                trace.push((dst, src));
                Ok(())
            }).unwrap();
            assert_eq!(trace.as_slice(), &[(tmp, x0), (x0, slot), (sp, tmp)]);
        }
    }

    #[test]
    fn parallel_copy_distinguishes_sp_and_zero_register_encodings() {
        let alloc = test_alloc();
        for fast_mode in [false, true] {
            let mut f = new_ssa(Os::MacOs);
            f.ret_live_gprs = VOID_RET_LIVE_GPRS;
            let block = f.new_block(false);
            f.begin_block(block);
            f.push_parallel_copy(&[(MReg::SP, MReg::XZR), (MReg::XZR, MReg::SP)], MInstFlags::NONE);
            f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            f.end_block(block);
            let opts = MRaOpts { fast_mode, verify_ir: true, ..MRaOpts::default() };
            allocate_mfunc(&mut f, opts, alloc).unwrap();
            assert_eq!(f.ops.as_slice(), &[
                MOp::Mov { dst: MReg::gpr(16), src: MReg::XZR, wide: true },
                MOp::MovSp { dst: MReg::SP, src: MReg::gpr(16) },
                MOp::Ret,
            ]);
        }
    }

    #[test]
    fn parallel_copy_protects_live_scratch_and_rejects_duplicate_identity() {
        use super::{MRaError, RewriteOut, lower_parallel_copy, mra_fast::CopyWorkspace};
        use crate::opt::mfunc::MInst;

        let alloc = test_alloc();
        let mut pending = Vec::new_in(alloc);
        let mut workspace = CopyWorkspace::new(0, alloc);
        let x0 = MReg::gpr(0);
        let x1 = MReg::gpr(1);
        let x16 = MReg::gpr(16);
        let x17 = MReg::gpr(17);
        let mut out = RewriteOut::new(3, 0, PReg::Sp, 0, alloc);
        assert_eq!(
            lower_parallel_copy(
                MInst(2), 0, &[(x0, x0), (x0, x1)], &[], &[], &[], &[],
                &mut out, &mut pending, &mut workspace,
            ),
            Err(MRaError::InvalidParallelCopy { inst: MInst(2) }),
        );
        assert!(out.ops.is_empty());
        let swap = [(x0, x1), (x1, x0), (x16, x16)];
        for fast_mode in [false, true] {
            for n in [2, 3] {
                let mut f = new_ssa(Os::MacOs);
                f.ret_live_gprs = VOID_RET_LIVE_GPRS | 0b111; // Swapped pair and saved X16.
                let block = f.new_block(false);
                f.begin_block(block);
                f.push_parallel_copy(&swap[..n], MInstFlags::NONE);
                let consume = MOp::Mov { dst: MReg::gpr(2), src: x16, wide: true };
                f.push_inst(consume, MInstFlags::NONE);
                f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
                f.end_block(block);
                let opts = MRaOpts { fast_mode, verify_ir: true, ..MRaOpts::default() };
                allocate_mfunc(&mut f, opts, alloc).unwrap();
                assert_eq!(f.ops.as_slice(), &[
                    MOp::Mov { dst: x17, src: x1, wide: true },
                    MOp::Mov { dst: x1, src: x0, wide: true },
                    MOp::Mov { dst: x0, src: x17, wide: true },
                    consume,
                    MOp::Ret,
                ]);
            }
        }
    }

    #[test]
    fn large_offset_parallel_copy_spill_swap_cycles_do_not_clobber_cycle_reg() {
        use blaze_own::CollectIn;
        use super::{AllocLoc, RewriteOut, VRegMeta, lower_parallel_copy};
        use crate::opt::mfunc::{FpAluOp, MInst, MemSize};

        let alloc = test_alloc();
        // 1. GPR `Spill(0xa000) <-> Spill(0xa008)` swap cycle: `X16` holds the saved value of
        //    slot `0xa008` while slot `0xa008 <- slot 0xa000` executes. It MUST NOT overwrite `X16`
        //    without parking `X16` first!
        let mut out = RewriteOut::new(32, 0xa000, PReg::Sp, 0x100, alloc);
        let alloc_loc = [
            AllocLoc::Spill { off: 0xa000, size: MemSize::X64 },
            AllocLoc::Spill { off: 0xa008, size: MemSize::X64 },
            AllocLoc::Spill { off: 0xa010, size: MemSize::D64 },
            AllocLoc::Spill { off: 0xa018, size: MemSize::D64 },
        ];
        let m_gpr = VRegMeta::new(VRegClass::Gpr64);
        let m_fp = VRegMeta::new(VRegClass::Fp64);
        let metas = [m_gpr, m_gpr, m_fp, m_fp];

        let gpr_swap = [
            (MReg::V(VReg(0)), MReg::V(VReg(1))),
            (MReg::V(VReg(1)), MReg::V(VReg(0))),
        ];
        let mut pending = Vec::new_in(alloc);
        let mut workspace = super::mra_fast::CopyWorkspace::new(0xa000, alloc);
        lower_parallel_copy(
            MInst(0), 0, &gpr_swap, &alloc_loc, &metas, &[], &[], &mut out, &mut pending, &mut workspace,
        )
        .expect("large-offset GPR spill swap must succeed");
        // First load saves slot 1 into `X16`; the second load MUST target `X17` (not `X16`)!
        let load_dsts: Vec<MReg, Alloc<'static>> = out
            .ops
            .iter()
            .filter_map(|o| if let MOp::Ldr { dst, .. } = *o { Some(dst) } else { None })
            .collect_in(alloc);
        assert_eq!(
            load_dsts.as_slice(),
            &[MReg::p(PReg::X16), MReg::p(PReg::X17)],
            "second load in GPR spill swap must use X17, not clobber live X16: ops={:?}",
            out.ops
        );
        assert!(
            out.ops.iter().any(|o| matches!(
                *o,
                MOp::FpAlu { op: FpAluOp::MovFromGpr, rn: MReg::P(PReg::X16), double: true, .. }
            )),
            "live X16 must be parked in FP scratch before large-offset store uses X16 as addr_sc: ops={:?}",
            out.ops
        );

        // 2. FP `Spill(0xa010) <-> Spill(0xa018)` swap cycle: `V30` holds saved slot `0xa018`, so
        //    the copy `0xa018 <- 0xa010` MUST use `V31` (never overwriting `V30`)!
        let mut out_fp = RewriteOut::new(32, 0xa000, PReg::Sp, 0x100, alloc);
        let fp_swap = [
            (MReg::V(VReg(2)), MReg::V(VReg(3))),
            (MReg::V(VReg(3)), MReg::V(VReg(2))),
        ];
        // With both address scratches live, the middle transfer needs V29
        // to preserve X16 while V30 and V31 hold the swapped values.
        lower_parallel_copy(
            MInst(0), 3 << 16, &fp_swap, &alloc_loc, &metas, &[], &[], &mut out_fp, &mut pending, &mut workspace,
        )
        .expect("large-offset FP spill swap must succeed");
        let parked = out_fp.ops.iter().position(|op| matches!(*op, MOp::FpAlu {
            op: FpAluOp::MovFromGpr, dst: MReg::P(PReg::V(29)), rn: MReg::P(PReg::X16), double: true, ..
        })).expect("park X16 in V29");
        let restored = out_fp.ops.iter().position(|op| matches!(*op, MOp::FpAlu {
            op: FpAluOp::MovToGpr, dst: MReg::P(PReg::X16), rn: MReg::P(PReg::V(29)), double: true, ..
        })).expect("restore X16 from V29");
        assert!(out_fp.ops[parked..restored].iter().any(|op| matches!(*op, MOp::Str {
            src: MReg::P(PReg::V(31)), ..
        })));
        let fp_load_dsts: Vec<MReg, Alloc<'static>> = out_fp
            .ops
            .iter()
            .filter_map(|o| if let MOp::Ldr { dst, .. } = *o { Some(dst) } else { None })
            .collect_in(alloc);
        assert_eq!(
            fp_load_dsts.as_slice(),
            &[MReg::p(PReg::V(30)), MReg::p(PReg::V(31))],
            "second load in FP spill swap must use V31, not clobber live V30: ops={:?}",
            out_fp.ops
        );
    }

    /// A [`chain_fn`] function and its calls' clobber rows.
    struct Chain {
        func: MFunc<'static>,
        calls: Vec<(u32, CallClobbers), Alloc<'static>>,
    }

    /// `f(base: x0, callee: x1) -> u64` over `n_blocks >= 2` blocks in a chain (block `i` jumps
    /// to `i + 1`), laid out `[0, n - 1, .., 1]` when `backwards`, else in order. The entry makes
    /// `keep` values `base + 1 ..= base + keep` and writes `x2` (a physical definition the
    /// forward reach carries down the chain); every later block steps a counter (from `base`)
    /// by one; every `call_every`th middle block (`0`: none) calls `callee` by `blr` with the C
    /// ABI's clobbers; the last block returns the counter plus the kept values
    /// (`chain_expected`). The kept values are live across every block and every call.
    fn chain_fn(n_blocks: usize, backwards: bool, keep: usize, call_every: usize, alloc: Alloc<'static>) -> Chain {
        assert!(n_blocks >= 2, "a chain has an entry and an exit");
        let mut func = new_ssa(Os::MacOs);
        let mut calls: Vec<(u32, CallClobbers), Alloc<'static>> = Vec::new_in(alloc);
        let mut blocks: Vec<crate::opt::mfunc::MBlock, Alloc<'static>> = Vec::with_capacity_in(n_blocks, alloc);
        for _ in 0..n_blocks {
            blocks.push(func.new_block(false));
        }
        let v_base = func.alloc_vreg(VRegClass::Gpr64);
        let v_fn = func.alloc_vreg(VRegClass::Gpr64);
        let mut kept: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(keep, alloc);
        for _ in 0..keep {
            kept.push(func.alloc_vreg(VRegClass::Gpr64));
        }
        let mut counters: Vec<VReg, Alloc<'static>> = Vec::with_capacity_in(n_blocks, alloc);
        counters.push(v_base);
        for _ in 1..n_blocks {
            counters.push(func.alloc_vreg(VRegClass::Gpr64));
        }
        let mut order: Vec<usize, Alloc<'static>> = Vec::with_capacity_in(n_blocks, alloc);
        order.push(0);
        if backwards {
            order.extend((1..n_blocks).rev());
        } else {
            order.extend(1..n_blocks);
        }

        for &i in order.iter() {
            let blk = blocks[i];
            func.begin_block(blk);
            if i == 0 {
                func.push_inst(MOp::Mov { dst: MReg::V(v_base), src: MReg::p(PReg::X0), wide: true }, MInstFlags::NONE);
                func.push_inst(MOp::Mov { dst: MReg::V(v_fn), src: MReg::gpr(1), wide: true }, MInstFlags::NONE);
                func.push_inst(MOp::MovImm { dst: MReg::gpr(2), imm: 0, wide: true }, MInstFlags::NONE);
                for (k, &v) in kept.iter().enumerate() {
                    let imm12 = u16::try_from(k + 1).expect("a kept value's step fits imm12");
                    func.push_inst(
                        MOp::AddImm { dst: MReg::V(v), rn: MReg::V(v_base), imm12, shift12: false, wide: true, sets_flags: false },
                        MInstFlags::NONE,
                    );
                }
            } else {
                func.push_inst(
                    MOp::AddImm {
                        dst: MReg::V(counters[i]),
                        rn: MReg::V(counters[i - 1]),
                        imm12: 1,
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
                if call_every != 0 && i + 1 < n_blocks && i % call_every == 0 {
                    let blr = func.push_inst(MOp::Blr { target: MReg::V(v_fn) }, MInstFlags::CALL);
                    calls.push((blr.0, CallClobbers::C_ABI_ARM64));
                }
            }
            if i + 1 < n_blocks {
                func.push_inst(MOp::B { target: blocks[i + 1] }, MInstFlags::TERMINATOR);
            } else {
                let mut acc = counters[i];
                for &v in kept.iter() {
                    let next = func.alloc_vreg(VRegClass::Gpr64);
                    func.push_inst(
                        MOp::AddReg { dst: MReg::V(next), rn: MReg::V(acc), rm: MReg::V(v), shift: None, wide: true, sets_flags: false },
                        MInstFlags::NONE,
                    );
                    acc = next;
                }
                func.push_inst(MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(acc), wide: true }, MInstFlags::NONE);
                func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            }
            func.end_block(blk);
        }
        func.rebuild_cfg(alloc);
        Chain { func, calls }
    }

    /// What a [`chain_fn`] function returns for `base`: the counter (`base + n_blocks - 1`) plus
    /// `base + 1 ..= base + keep`, wrapping.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn chain_expected(n_blocks: usize, keep: usize, base: u64) -> u64 {
        let n = u64::try_from(n_blocks).expect("block count fits u64");
        let k = u64::try_from(keep).expect("keep fits u64");
        base.wrapping_add(n - 1).wrapping_add(k.wrapping_mul(base)).wrapping_add(k * (k + 1) / 2)
    }

    /// A callee that overwrites caller-saved GPRs (`x0..=x17`; macOS reserves `x18`)
    /// and caller-saved FP registers.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    pub(in crate::opt) fn junk_callee(alloc: Alloc<'static>) -> blaze_launch_rt::exec::Executable {
        let mut f = MFunc::new(MFuncOpts { os: Os::MacOs, is_ssa: false, ret_live_gprs: VOID_RET_LIVE_GPRS, alloc });
        let b0 = f.new_block(false);
        f.begin_block(b0);
        for r in 0u8..=17 {
            f.push_inst(MOp::MovImm { dst: MReg::gpr(r), imm: 0xdead_0000 + u64::from(r), wide: true }, MInstFlags::NONE);
        }
        for r in (0u8..=7).chain(16..=31) {
            f.push_inst(MOp::FpAlu {
                op: super::FpAluOp::MovFromGpr, dst: MReg::vec(r), rn: MReg::gpr(0),
                rm: None, ra: None, double: true,
            }, MInstFlags::NONE);
        }
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(b0);
        f.rebuild_cfg(alloc);
        let leaf = MRaOut {
            clobbers: CallClobbers::C_ABI_ARM64,
            used_callee_saved_gprs: 0,
            used_callee_saved_fps: 0,
            spill_bytes: 0,
            stats: super::MRaStats::default(),
        };
        compile_executable(&f, &leaf, alloc)
    }

    /// Runs an allocated [`chain_fn`] function on hardware against [`chain_expected`], with
    /// `callee` as its callee; the frame also saves `x30`, which its `blr`s overwrite.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn run_chain(chain: &Chain, out: &MRaOut, n_blocks: usize, keep: usize, callee: &blaze_launch_rt::exec::Executable, alloc: Alloc<'static>) {
        let exec = compile_executable(&chain.func, out, alloc);
        // SAFETY: an AAPCS64 function of `(base: u64, callee: u64) -> u64` whose frame saves every
        // callee-saved register it writes and `x30`; `callee` is a live AAPCS64 function.
        let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
        for base in [0u64, 1, 1000, u64::MAX - 7] {
            assert_eq!(f(base, callee.code_address()), chain_expected(n_blocks, keep, base), "n_blocks {n_blocks}, keep {keep}, base {base}");
        }
    }

    /// K values live across a call, for K from 1 to well past the callee-saved registers (10,
    /// `x19..=x28`) and every allocatable GPR: each allocates, in both modes, spilling what does
    /// not fit, and computes its sum on hardware with a callee that destroys every caller-saved
    /// register. More values across the call than callee-saved registers must spill (the control
    /// that the call really constrains them).
    #[test]
    fn mra_allocates_k_values_live_across_a_call_for_k_past_the_register_count() {
        let alloc = test_alloc();
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let callee = junk_callee(alloc);
        for keep in 1..=40usize {
            for fast_mode in [false, true] {
                // Blocks: entry, one middle block with the call, exit.
                let mut chain = chain_fn(3, false, keep, 1, alloc);
                assert_eq!(chain.calls.len(), 1, "one call");
                let calls = chain.calls.clone();
                let out = allocate_mfunc(&mut chain.func, MRaOpts { call_clobbers: &calls, fast_mode, ..MRaOpts::default() }, alloc)
                    .unwrap_or_else(|e| panic!("{keep} values across a call (fast_mode {fast_mode}): {e}"));
                assert_eq!(mverify(&chain.func), Ok(()));
                // `keep` values and the counter cross the call; 10 callee-saved GPRs hold them.
                if keep + 1 > 10 {
                    assert!(out.stats.spill_slots_used > 0, "{keep} values across a call spill (fast_mode {fast_mode})");
                }
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                run_chain(&chain, &out, 3, keep, &callee, alloc);
            }
        }
    }

    /// The old forward sweep required one round per block on a reversed chain.
    /// Both layouts must propagate the same argument and return registers.
    #[test]
    fn mra_reach_converges_on_a_chain_laid_out_backwards() {
        let alloc = test_alloc();
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let callee = junk_callee(alloc);
        for backwards in [true, false] {
            for fast_mode in [false, true] {
                let mut chain = chain_fn(200, backwards, 4, 0, alloc);
                let out = allocate_mfunc(&mut chain.func, MRaOpts { fast_mode, ..MRaOpts::default() }, alloc)
                    .unwrap_or_else(|e| panic!("a 200-block chain (backwards {backwards}, fast_mode {fast_mode}): {e}"));
                assert_eq!(mverify(&chain.func), Ok(()));
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                run_chain(&chain, &out, 200, 4, &callee, alloc);
                let _ = out;
            }
        }
        assert_eq!(super::worklist_bound(3), 3 * 64);
    }

    /// The size class of a large real function (`blaze_typeck`'s `lower_node`: 341 LIR blocks,
    /// 2680 instructions, many calls): 3000 blocks laid out backwards, 16 values live across all
    /// of them and across a call every 50 blocks, allocated in both modes and run on hardware.
    #[test]
    fn mra_allocates_thousands_of_blocks_with_values_live_across_calls() {
        let alloc = test_alloc();
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let callee = junk_callee(alloc);
        for fast_mode in [false, true] {
            let mut chain = chain_fn(3000, true, 16, 50, alloc);
            assert!(chain.calls.len() >= 50, "calls along the chain");
            let calls = chain.calls.clone();
            let out = allocate_mfunc(&mut chain.func, MRaOpts { call_clobbers: &calls, fast_mode, ..MRaOpts::default() }, alloc)
                .unwrap_or_else(|e| panic!("3000 blocks, 16 values across calls (fast_mode {fast_mode}): {e}"));
            assert_eq!(mverify(&chain.func), Ok(()));
            assert!(out.stats.spill_slots_used > 0, "17 values across a call spill");
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            run_chain(&chain, &out, 3000, 16, &callee, alloc);
        }
    }

    #[test]
    fn spilled_stxr_status_is_disjoint_and_borrowed_register_is_restored() {
        use super::{AllocLoc, RewriteOut, VRegMeta, preg_mask, rewrite_single_inst};
        use crate::opt::mfunc::{FpAluOp, MemSize};

        let op = MOp::Stxr {
            status: MReg::V(VReg(0)), src: MReg::V(VReg(1)), base: MReg::gpr(2),
            size: MemSize::X64, rel: true,
        };
        let slots = [
            AllocLoc::Spill { off: 0, size: MemSize::X64 },
            AllocLoc::Spill { off: 8, size: MemSize::X64 },
        ];
        let metas = [VRegMeta::new(VRegClass::Gpr32), VRegMeta::new(VRegClass::Gpr64)];
        let mut out = RewriteOut::new(5, 0, PReg::Sp, 16, test_alloc());
        let protected = preg_mask(PReg::X16) | preg_mask(PReg::V(30));
        rewrite_single_inst(
            0, op, MInstFlags::MEM_WRITE, super::NO_VFLAG, super::NO_VFLAG,
            super::NO_NOTE, &slots, &metas, &[op], &[super::NO_NOTE], &mut out, protected, 1 << 9,
        ).expect("preserve X16 and V30, exclude X9");
        assert!(matches!(&out.ops[..], [
            MOp::FpAlu {
                op: FpAluOp::MovFromGpr, dst: MReg::P(PReg::V(31)), rn: MReg::P(PReg::Gpr(10)),
                double: true, ..
            },
            MOp::Ldr { dst: MReg::P(PReg::X17), .. },
            MOp::Stxr {
                status: MReg::P(PReg::Gpr(10)), src: MReg::P(PReg::X17),
                base: MReg::P(PReg::Gpr(2)), rel: true, ..
            },
            MOp::Str { src: MReg::P(PReg::Gpr(10)), .. },
            MOp::FpAlu {
                op: FpAluOp::MovToGpr, dst: MReg::P(PReg::Gpr(10)), rn: MReg::P(PReg::V(31)),
                double: true, ..
            },
        ]));
    }

    #[test]
    fn rewrite_three_spilled_fp_uses_uses_v29_v30_v31_without_exhaustion() {
        use super::{AllocLoc, FP_SCRATCHES, RewriteOut, VRegMeta, rewrite_single_inst, visit_op_uses};
        use crate::opt::mfunc::{FpAluOp, MemSize, VecAluOp};

        let alloc = test_alloc();
        let orig_notes = [super::NO_NOTE];

        let ops = [
            MOp::Sha256H { dst: MReg::V(VReg(0)), rn: MReg::V(VReg(1)), rm: MReg::V(VReg(2)) },
            MOp::Sha256H2 { dst: MReg::V(VReg(0)), rn: MReg::V(VReg(1)), rm: MReg::V(VReg(2)) },
            MOp::Sha256Su1 { dst: MReg::V(VReg(0)), rn: MReg::V(VReg(1)), rm: MReg::V(VReg(2)) },
            MOp::FpAlu {
                op: FpAluOp::Madd,
                dst: MReg::V(VReg(3)),
                rn: MReg::V(VReg(0)),
                rm: Some(MReg::V(VReg(1))),
                ra: Some(MReg::V(VReg(2))),
                double: true,
            },
            MOp::VecAlu {
                op: VecAluOp::Bsl,
                dst: MReg::V(VReg(0)),
                rn: MReg::V(VReg(1)),
                rm: Some(MReg::V(VReg(2))),
                elem_size: 0,
            },
        ];

        for op in ops {
            let (class, size) = if matches!(op, MOp::FpAlu { .. }) {
                (VRegClass::Fp64, MemSize::D64)
            } else {
                (VRegClass::Vec128, MemSize::Q128)
            };
            let metas = [VRegMeta::new(class); 4];
            let alloc_loc = [0x100, 0x110, 0x120, 0x130].map(|off| AllocLoc::Spill { off, size });
            let mut use_count = 0usize;
            visit_op_uses(&op, &[], |_| use_count += 1);
            assert_eq!(use_count, 3, "expected 3 FP uses for {op:?}");
            assert!(
                op.max_fp_uses() <= FP_SCRATCHES.len() && use_count <= op.max_fp_uses(),
                "MOp::max_fp_uses invariant violated for {op:?}"
            );

            let orig_ops = [op];
            let mut out = RewriteOut::new(16, 0x100, PReg::Sp, 0x100, alloc);
            rewrite_single_inst(
                0,
                op,
                MInstFlags::NONE,
                super::NO_VFLAG,
                super::NO_VFLAG,
                super::NO_NOTE,
                &alloc_loc,
                &metas,
                &orig_ops,
                &orig_notes,
                &mut out,
                0,
                0,
            )
            .unwrap_or_else(|e| panic!("3-FP-use op {op:?} must not exhaust FP scratches: {e:?}"));

            for sc in FP_SCRATCHES {
                assert!(
                    out.ops.iter().any(|o| matches!(*o,
                        MOp::Ldr { dst: MReg::P(r), size: width, .. } if r == PReg::V(sc) && width == size
                    )),
                    "expected reload into {sc:?} for {op:?}, ops={:?}",
                    out.ops
                );
            }
            assert!(
                out.ops.iter().any(|o| matches!(*o,
                    MOp::Str { src: MReg::P(PReg::V(r)), size: width, .. } if FP_SCRATCHES.contains(&r) && width == size
                )),
                "expected post-store from reserved FP scratch for {op:?}, ops={:?}",
                out.ops
            );
        }
    }
}
