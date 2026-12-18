//! Pure SSA `VReg` LIR -> `MFunc` Pattern-Fusing Instruction Selector & Full V3 Pipeline Driver
//! (`misel`) for `TierName::Optimizer` (V3 Wave 3).
//!
//! Lowers verified `blaze_lir` directly into typed SoA SSA [`MFunc`] (`VReg` + explicit `VFlag`
//! + edge `ParallelCopy` + side-band `MNote`) and executes the complete V3 backend pipeline:
//!
//! ```text
//! Verified LIR
//!   -> check_misel_subset (zero silent fallbacks, Rules 3 & 4)
//!   -> layout::compute_block_layout (Ext-TSP block order & BlockFreq weights)
//!   -> select_mfunc_ssa (SSA MFunc with VRegs, VFlags, MNotes, ParallelCopy on CFG edges)
//!   -> mverify (SSA structural check)
//!   -> mopt::optimize_mfunc (pre-RA SSA peepholes, MovImm CSE, redundant loads, Ldp/Stp, branch opt)
//!   -> msched::schedule_mfunc (pre-RA exact loop-carried recurrence height + TargetModel O(N) window)
//!   -> mra::allocate_mfunc (SSA regalloc: remat, cold-exit split, IPRA CallClobbers, X29 leaf, ParallelCopy)
//!   -> insert_prologue_epilogue (exact callee-saved Stp/Ldp + SP frame + incoming stack-arg patching)
//!   -> mopt::optimize_mfunc (post-RA PostIdx + copy/branch cleanup)
//!   -> edge_csel::optimize_edge_csel_post_ra -> shrink_wrap::shrink_wrap_mfunc
//!   -> msched::schedule_mfunc (post-RA macro-op cmp+b.cc fusion lock)
//!   -> mverify (post-RA check)
//!   -> mfunc::mencode (1-pass binary encoding with >32KB branch relaxation + direct MNote relocs/traps)
//! ```

use blaze_code::record::{
    Held, MOST_PART_ALIGN, OWN_RELRO, PositionRow, Space, Symbol,
    Target, TrapKind, TrapRow, Word,
};
use blaze_lir::{
    AtomicRmw, Block, BlockKind, Flags, FloatCond, IntCond, LegalOp, Op, Ordering, Ty, Value, Verified, View,
    func::{Conv, DataId, Ext, ParamRec, RefId, RefKind, SigId, SigRec},
    ty::Form,
};
use crate::{ScratchVecGuard, guard_scratch, scratch_vec};
use blaze_own::{Alloc, LinearGuard, cap};
use blaze_tier::{
    Arch, CallClobbers, Emitted, Live, LoopHeader, Machine, Named, Names, Os, Outside, Place,
    Poll, Reg, RegSet, Reloc, RelocKind, TierError, TierName,
};

use crate::enc::{self, Barrier};
use crate::enc_tls;
use crate::scalar::{at, set_at as set, to_idx, trunc_u32, u8_of, u16_of, u32_of};
use crate::pass::variadic::{self, VarLoc};
use crate::pass::{A64MemOperands, BRK_DIV_OVERFLOW, BRK_DIV_ZERO, BRK_UNREACHABLE, Loc, Regs};
use crate::tpde_a64::{
    DirectEncodeOpts, DirectEncodeSink, MFuncRefSink, MInstSink, TpdeLivenessPlan, TpdeStats,
    supports_tpde_stream,
};

use super::CallMode;
use super::plans::{AbiLoc, AbiWalk, ArgumentPlan, FRAME_LIMIT};
pub(super) use super::plans::{align_up_u32, int_bits, is_scalar_fp, is_scalar_int_or_ptr, is_vec128};
use blaze_bpg2::{Bpg2BodyKey, Bpg2View};
use super::edge_csel::{EdgeCselStats, optimize_edge_csel_post_ra};
use super::frame::FrameLayout;
use super::layout::{
    BlockLayout, compute_block_layout, compute_block_layout_with_bpg2,
    compute_block_layout_with_pgo, compute_fast_block_layout,
};
use super::lir_helpers::{for_each_use, result_branch};
use super::mfunc::{
    AddrMode, DEFAULT_RET_LIVE_GPRS, EncodedMFunc, FpAluOp, LocalStubKind, LogicalKind, MBlock,
    MCond, MEncodeError, MExt, MFunc, MFuncOpts, MInst, MInstFlags, MLseOp, MNoteKind, MOp, MReg,
    MShift, MemSize, NO_NOTE, PReg, ShiftKind, VReg, VRegClass, VecAluOp, a64_abi,
    mencode_preverified_with_metering,
};
use super::mfunc::{MVerifyError, mverify};
use super::mopt::{MOptStats, optimize_mfunc};
use super::mra::{
    LivenessPhase, MRaError, MRaOpts, MRaOut, MRaStats, allocate_mfunc, allocate_mfunc_fast,
};
use super::msched::{MSchedStats, TargetModel, schedule_mfunc};
use super::shrink_wrap::{ShrinkWrapStats, shrink_wrap_mfunc};

const TIER: TierName = TierName::Optimizer;

/// Maximum stack slot alignment exponent (`2^12 = 4 KiB`, matching `pass.rs` and `isel.rs`).
const MOST_SLOT_ALIGN: u8 = 12;

/// Page step for stack-guard probing when lowering frames larger than one 4 KiB guard page.
const PROBE_STEP: u32 = 4096;

/// Maximum byte length for inline NEON `Memcpy` / `Memset`.
pub(super) const INLINE_BULK_MAX: u64 = 256;

/// Maximum byte length for overlap-safe inline `Memmove` (up to 8× Q128 loads before stores).
pub(super) const INLINE_MEMMOVE_MAX: u64 = 128;

/// Runtime symbol bound by `blaze-launch-rt` to the protected OSR poll page.
const OSR_POLL_SYMBOL: &str = "blaze_poll_page";

/// Maximum live values recorded per OSR loop header (matches `blaze_launch_rt::poll::MAX_WORDS`).
const OSR_MAX_LIVE: usize = 128;

/// Sentinel `u32` meaning "none / unset".
const NONE_U32: u32 = u32::MAX;

// Wide and floating constants already live in the LIR data/extra columns.
// Decode them only when a consumer actually needs their bits.
#[inline]
pub(crate) fn extract_const_i128(view: &View<'_>, inst: usize) -> Option<(u64, u64)> {
    if ty_at(view, inst) != Ty::I128 {
        return None;
    }
    let op = view.op(inst);
    if op == Op::Iconst {
        let signed = view.operands(inst).imm().cast_signed();
        Some((i64::from(signed).cast_unsigned(), if signed < 0 { u64::MAX } else { 0 }))
    } else if op == Op::IconstWide {
        let words = view.operands(inst).constant();
        Some((iconst_word_pair(words, 0), iconst_word_pair(words, 2)))
    } else {
        None
    }
}

#[inline]
fn view_fconst_bits(view: &View<'_>, inst: usize) -> Option<u64> {
    let op = view.op(inst);
    if op == Op::Fconst {
        Some(u64::from(view.operands(inst).imm()))
    } else if op == Op::FconstWide {
        Some(iconst_word_pair(view.operands(inst).constant(), 0))
    } else {
        None
    }
}

// -----------------------------------------------------------------------------
// Numeric helpers
// -----------------------------------------------------------------------------

#[inline]
fn i32_of(v: u32) -> Option<i32> {
    i32::try_from(v).ok()
}

#[inline]
const fn trunc_u8(v: u64) -> u8 {
    let [low, ..] = v.to_le_bytes();
    low
}

#[inline]
pub(super) const fn bit_mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

#[inline]
pub(super) const fn sign_extend_u64(val: u64, bits: u32) -> i64 {
    if bits == 0 || bits >= 64 {
        val.cast_signed()
    } else {
        let shift = 64 - bits;
        (val << shift).cast_signed() >> shift
    }
}

#[inline]
fn sat_inc_u32(s: &mut [u32], i: usize, by: u32) {
    if let Some(slot) = s.get_mut(i) {
        *slot = slot.saturating_add(by);
    }
}

#[inline]
fn sat_dec_u32(s: &mut [u32], i: usize, by: u32) {
    if let Some(slot) = s.get_mut(i) {
        *slot = slot.saturating_sub(by);
    }
}

#[inline]
fn ty_at(view: &View<'_>, i: usize) -> Ty {
    view.tys.get(i).copied().map_or(Ty::NONE, Ty)
}

#[inline]
fn scalar_iconst_bits(raw: u32, bits: u32) -> u64 {
    if bits == 64 {
        i64::from(raw.cast_signed()).cast_unsigned()
    } else {
        u64::from(raw) & bit_mask(bits)
    }
}

#[inline]
fn iconst_word_pair(words: &[u32], start: usize) -> u64 {
    let lo = words.get(start).copied().unwrap_or(0);
    let hi = words.get(start + 1).copied().unwrap_or(0);
    u64::from(lo) | (u64::from(hi) << 32)
}

#[inline]
fn view_iconst_u64(view: &View<'_>, v: Value) -> Option<u64> {
    let idx = v.index();
    if idx >= view.len() || !matches!(view.op(idx), Op::Iconst | Op::IconstWide) {
        return None;
    }
    let bits = int_bits(ty_at(view, idx));
    if bits == 0 || bits > 64 {
        return None;
    }
    let mut o = view.operands(idx);
    Some(if view.op(idx) == Op::Iconst {
        scalar_iconst_bits(o.imm(), bits)
    } else {
        iconst_word_pair(o.constant(), 0) & bit_mask(bits)
    })
}

// -----------------------------------------------------------------------------
// Public Options, Statistics & Entry Point (Rules 83, 85)
// -----------------------------------------------------------------------------

/// Options configuring [`emit_mfunc_ssa_a64`] (Rule 83).
#[derive(Clone, Copy)]
pub struct MIseOpts<'a> {
    pub machine: Machine,
    pub call_mode: CallMode,
    pub scratch_gpr_order: Option<[u8; 16]>,
    pub preserve_all_cold: bool,
    pub call_clobbers: &'a [(u32, CallClobbers)],
    /// When `true`, this function's own signature uses `abi::INTERNAL_FAST_GPR_ARGS`
    /// (`X0..X7, X9..X15`, keeping `X8` for `Sret`) and `abi::INTERNAL_FAST_FP_ARGS`
    /// (`V0..V7, V16..V23`).
    pub internal_fast: bool,
    /// Sorted slice of LIR `Op::Call` instruction indices whose callee uses `InternalFast`.
    pub internal_fast_calls: &'a [u32],
    /// Fast cold-compilation mode ([`super::EmitProfile::Fast`]): uses `O(V + E)` RPO block
    /// layout (skipping Ext-TSP), skips pre-RA & post-RA `mopt` and `msched`, and runs single-pass
    /// bitmask linear-scan `mra`, while preserving exact ABI, IPRA `CallClobbers`, unwind frames,
    /// call sites, traps, and runtime semantics.
    pub fast_mode: bool,
    /// Opt-in Lean-4-verified AArch64 Software Fault Isolation (SFI) + Spectre + fuel mode
    /// (`None` by default so existing non-SFI emission is 100% unchanged).
    pub sfi: Option<super::SfiEmitConfig>,
}

/// Aggregate V3 pipeline telemetry returned by [`emit_mfunc_ssa_a64`] (Rule 85).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct MIseStats {
    pub mopt_pre: MOptStats,
    pub msched_pre: MSchedStats,
    pub mra: MRaStats,
    pub mopt_post: MOptStats,
    pub edge_csel: EdgeCselStats,
    pub shrink_wrap: ShrinkWrapStats,
    pub msched_post: MSchedStats,
    /// Total `mverify` walks executed across `misel` + `mra` (`1` in release builds: final
    /// post-RA check before `mencode_preverified`; `3` in fast debug builds; `6` in full debug
    /// builds).
    pub mverify_runs: u32,
    /// `true` when the fast cold/tiny/SFI backend path ran (`O(V + E)` RPO layout, skipped
    /// pre/post-RA `mopt` and `msched`, single-pass bitmask `mra`).
    pub fast_path_hit: bool,
}

/// Optional branch-weight PGO source threaded into `layout::compute_block_layout_with_pgo`.
enum MiselBranchPgo<'p> {
    None,
    Callback(&'p dyn Fn(usize, usize) -> Option<(u64, u64)>),
    Bpg2(Bpg2View<'p>, Bpg2BodyKey),
}

/// Default OSR back-edge poll policy: enabled automatically in JIT fast-tier mode
/// (`fast_mode && CallMode::GotSlot && sfi.is_none()`) so hot loops can OSR mid-loop
/// into compiled `Opt` loop-entry variants without altering non-OSR/AOT/SFI output.
#[inline]
const fn default_emit_osr_polls(opts: MIseOpts<'_>) -> bool {
    opts.fast_mode && matches!(opts.call_mode, CallMode::GotSlot) && opts.sfi.is_none()
}

/// Compiles verified LIR through the full V3 pure-SSA `MFunc` pipeline into native AArch64 code:
/// `check_misel_subset -> select_mfunc_ssa -> [debug mverify] -> mopt (pre-RA) -> [debug mverify] ->
///  msched (pre-RA) -> [debug mverify] -> mra -> prologue/epilogue -> mopt (post-RA) ->
///  edge CSEL -> shrink-wrap -> msched (post-RA) -> mverify (PostRa) -> mencode_preverified`.
pub fn emit_mfunc_ssa_a64<'a>(
    verified: Verified<'_>,
    names: &dyn Names,
    opts: MIseOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, CallClobbers, MIseStats), TierError> {
    emit_mfunc_ssa_a64_inner(
        verified,
        names,
        opts,
        MiselBranchPgo::None,
        cfg!(debug_assertions),
        default_emit_osr_polls(opts),
        alloc,
    )
}

/// Like [`emit_mfunc_ssa_a64`], with explicit control over back-edge OSR poll + loop-map emission.
pub fn emit_mfunc_ssa_a64_osr<'a>(
    verified: Verified<'_>,
    names: &dyn Names,
    opts: MIseOpts<'_>,
    emit_osr_polls: bool,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, CallClobbers, MIseStats), TierError> {
    emit_mfunc_ssa_a64_inner(
        verified,
        names,
        opts,
        MiselBranchPgo::None,
        cfg!(debug_assertions),
        emit_osr_polls && opts.sfi.is_none(),
        alloc,
    )
}

/// Compiles verified LIR through the full V3 pure-SSA `MFunc` pipeline using optional PGO branch
/// weights `branch_weights(src_block, then_target) -> Option<(taken, not_taken)>` to drive
/// `Ext-TSP` basic-block layout (`compute_block_layout_with_pgo`).
pub fn emit_mfunc_ssa_a64_with_pgo<'a>(
    verified: Verified<'_>,
    names: &dyn Names,
    opts: MIseOpts<'_>,
    branch_weights: Option<&dyn Fn(usize, usize) -> Option<(u64, u64)>>,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, CallClobbers, MIseStats), TierError> {
    let pgo = match branch_weights {
        Some(cb) => MiselBranchPgo::Callback(cb),
        None => MiselBranchPgo::None,
    };
    emit_mfunc_ssa_a64_inner(
        verified,
        names,
        opts,
        pgo,
        cfg!(debug_assertions),
        default_emit_osr_polls(opts),
        alloc,
    )
}

/// Compiles verified LIR through the full V3 pure-SSA `MFunc` pipeline using an optional persisted
/// `BPG2` profile (`Bpg2View`, `Bpg2BodyKey`) to drive `Ext-TSP` basic-block layout
/// (`compute_block_layout_with_bpg2`).
pub fn emit_mfunc_ssa_a64_with_bpg2<'a>(
    verified: Verified<'_>,
    names: &dyn Names,
    opts: MIseOpts<'_>,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, CallClobbers, MIseStats), TierError> {
    let pgo = match bpg2 {
        Some((profile, body)) => MiselBranchPgo::Bpg2(profile, body),
        None => MiselBranchPgo::None,
    };
    emit_mfunc_ssa_a64_inner(
        verified,
        names,
        opts,
        pgo,
        cfg!(debug_assertions),
        default_emit_osr_polls(opts),
        alloc,
    )
}

/// Inner V3 pipeline driver with explicit `verify_intermediate` control so release builds skip
/// redundant intermediate `mverify` passes (keeping the mandatory final post-RA `mverify` right
/// before `mencode_preverified`) while debug builds and causal unit tests can exercise both modes.
pub(crate) fn emit_mfunc_ssa_a64_with_verify<'a>(
    verified: Verified<'_>,
    names: &dyn Names,
    opts: MIseOpts<'_>,
    verify_intermediate: bool,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, CallClobbers, MIseStats), TierError> {
    emit_mfunc_ssa_a64_inner(
        verified,
        names,
        opts,
        MiselBranchPgo::None,
        verify_intermediate,
        default_emit_osr_polls(opts),
        alloc,
    )
}

/// Deferred conditional-branch edge split emitted after the RPO body in [`emit_tpde_stream_a64`].
#[derive(Clone, Copy)]
struct DeferredTpdeSplit<'v> {
    split_blk: MBlock,
    target: blaze_lir::op::Target<'v>,
    target_mblk: MBlock,
}

/// Zero-`MFunc` TPDE stream-fused AArch64 fast-tier emitter.
///
/// Streams verified LIR functions admitted by [`supports_tpde_stream`] directly through `misel`'s
/// canonical `<S: MInstSink<'a>>` scalar AArch64 lowering primitives into [`DirectEncodeSink`]:
/// - **Zero `MFunc` allocation**, **zero `mverify`**, **zero `mra_fast`**.
/// - Pass 1 ([`TpdeLivenessPlan::analyze_lir`]) pins up to 4 innermost-loop φs and cross-block
///   loop invariants into callee-saved `X19..=X22`.
/// - Pass 2 ([`DirectEncodeSink`]) fuses O(1) local greedy register allocation + direct AArch64
///   `u32` word encoding straight into [`Emitted<'a>`].
pub fn emit_tpde_stream_a64<'a>(
    verified: Verified<'_>,
    names: &dyn Names,
    machine: Machine,
    call_mode: CallMode,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, TpdeStats), TierError> {
    if machine.arch != Arch::Arm64 || machine.os == Os::Device {
        return Err(TierError::Machine { tier: TierName::Fast, machine });
    }
    let view = verified.view();
    if !supports_tpde_stream(view) {
        return Err(TierError::Refused {
            tier: TierName::Fast,
            inst: None,
            what: "function outside TPDE zero-MFunc streaming subset",
        });
    }
    let addresses = A64MemOperands::new(view, &[], alloc);
    let view = addresses.as_ref().map_or(view, |a| a.view(view));
    let refuse_fast = |inst: usize, what: &'static str| TierError::Refused {
        tier: TierName::Fast, inst: u32_of(inst), what,
    };
    // The shared symbol and data helpers otherwise report optimizer failures.
    let fast_error = |mut error: TierError| {
        match &mut error {
            TierError::Refused { tier, .. } | TierError::NoName { tier, .. }
            | TierError::Machine { tier, .. } | TierError::TooLarge { tier, .. }
            | TierError::Record { tier, .. } | TierError::Pass { tier, .. }
            | TierError::PassBrokeVerify { tier, .. } => *tier = TierName::Fast,
        }
        error
    };

    // 1. Lay out local stack slots at `SP + 0..stack_bytes` (below spill slots), running
    //    lifetime-colored `pack_slots` for multi-slot frames > 1 KiB so JIT Tier-0 functions
    //    reuse disjoint/dead local slots instead of bloating stack frames past macOS's 8 MiB limit.
    let (slot_off, stack_bytes, _) =
        layout_local_slots(view, 0, crate::pass::FRAME_LIMIT, TierName::Fast, alloc)?;

    // 2. Pass 1: loop-contiguous RPO + coarse liveness + X19..=X22 innermost-loop φ pinning.
    let mut plan = TpdeLivenessPlan::analyze_lir(view, alloc);
    let copy_plan_column = |column: &[u32]| {
        with alloc = alloc { scratch_vec(cap::Vec::from_slice(column)) }
    };
    let rpo_order = copy_plan_column(plan.rpo_order.as_slice());
    let block_preds = copy_plan_column(plan.block_preds.as_slice());
    let block_loop_depth = copy_plan_column(plan.block_loop_depth.as_slice());
    let use_count = copy_plan_column(plan.use_count.as_slice());
    let align_block = |b: usize| {
        b != 0 && at(block_loop_depth.as_slice(), b, 0) > 0 && at(block_preds.as_slice(), b, 0) > 1
    };

    // 3. Linear pre-scan of inline constants (`Iconst`/`IconstWide`/`Null`/`Uninit`) and
    //    same-block single-use `Icmp` -> `Br` fusions (no `MFunc` allocation).
    let n_insts = view.len();
    let mut const_u64 = with alloc = alloc { scratch_vec(cap::Vec::from_elem(None::<u64>, n_insts)) };
    let mut fused_cmp = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u8, n_insts)) };
    let mut unreach_ords = guard_scratch(cap::Vec::new(), alloc);
    let mut next_unreach = 0u32;
    // The pair's LIR id holds its low word. Only field-one projections
    // consume the separate CSET result. Count these before allocating either.
    let mut pair_flags = guard_scratch(cap::Vec::<(u32, Option<VReg>)>::new(), alloc);
    for inst in 0..n_insts {
        let op = view.op(inst);
        let mut o = view.operands(inst);
        if op == Op::Project && plan.first_rpo.get(inst).copied()
            .ok_or_else(|| refuse_fast(inst, "missing projection liveness"))? != NONE_U32 {
            let pair = o.value().index();
            if o.imm() == 1 {
                if pair_flags.is_empty() {
                    with alloc = alloc { pair_flags.0.resize(n_insts, (0, None)); }
                }
                let (flags, _) = pair_flags.as_mut_slice().get_mut(pair)
                    .ok_or_else(|| refuse_fast(inst, "missing projected pair"))?;
                *flags = flags.checked_add(1).ok_or_else(|| refuse_fast(inst, "flag projection count exceeds u32"))?;
                let uses = plan.use_count.get_mut(pair)
                    .ok_or_else(|| refuse_fast(inst, "missing pair use count"))?;
                *uses = uses.checked_sub(1).ok_or_else(|| refuse_fast(inst, "pair use count underflow"))?;
            }
            continue;
        }
        if op == Op::Unreachable {
            if unreach_ords.is_empty() {
                with alloc = alloc { unreach_ords.0.resize(n_insts, NONE_U32); }
            }
            set(unreach_ords.as_mut_slice(), inst, next_unreach);
            next_unreach += 1;
            continue;
        }
        let val = if op == Op::Iconst {
            scalar_iconst_bits(o.imm(), int_bits(ty_at(&view, inst)))
        } else if op == Op::IconstWide {
            iconst_word_pair(o.constant(), 0)
        } else if matches!(op, Op::Null | Op::Uninit) {
            0
        } else {
            continue;
        };
        set(const_u64.as_mut_slice(), inst, Some(val));
    }
    // A trap on the sole default edge reports the discriminant in X9. Keep
    // that extra read live across the switch, including the last comparison.
    let switch_defaults = if unreach_ords.is_empty() {
        guard_scratch(cap::Vec::new(), alloc)
    } else {
        crate::pass::frame::sole_switch_defaults(view, alloc)
    };
    let trap_discriminant = |block: usize| {
        let term = at(switch_defaults.as_slice(), block, NONE_U32);
        if block == 0 || term == NONE_U32 {
            return None;
        }
        Some(view.operands(to_idx(term)).value())
    };
    for &b_u32 in rpo_order.as_slice().iter() {
        let range = view.block(Block(b_u32));
        if range.is_empty() {
            continue;
        }
        let last = range.end - 1;
        if view.op(range.start) == Op::Unreachable {
            if let Some(value) = trap_discriminant(to_idx(b_u32)) {
                let uses = plan.use_count.get_mut(value.index())
                    .ok_or_else(|| refuse_fast(range.start, "missing trap discriminant use count"))?;
                *uses = uses.checked_add(1).ok_or_else(|| refuse_fast(range.start, "trap discriminant use count exceeds u32"))?;
            }
        }
        if view.op(last) == Op::Br {
            let cond_val = view.operands(last).value();
            let ci = cond_val.index();
            if ci >= range.start
                && ci < last
                && view.op(ci) == Op::Icmp
                && at(use_count.as_slice(), ci, 0) == 1
            {
                set(fused_cmp.as_mut_slice(), ci, 1);
            }
        }
    }

    // 4. Initialize zero-MIR `DirectEncodeSink` and declare one `MBlock` per LIR block.
    let mut sink = DirectEncodeSink::new(DirectEncodeOpts {
        machine,
        plan,
        stack_bytes,
        emit_frame: true,
        alloc,
    })?;
    let n_blocks = view.blocks();
    let mut mblocks = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n_blocks)) };
    for b in 0..n_blocks {
        with alloc = alloc { mblocks.0.push(sink.new_block(align_block(b))); }
    }

    // Helper closure: resolve a LIR `Value` to `MReg` (folding `0` to `XZR` when allowed and
    // materializing non-zero constants into a 1-use temporary `VReg` so they never spill).
    let get_val = |sink: &mut DirectEncodeSink<'a>,
                   val: Value,
                   allow_xzr: bool|
     -> Result<MReg, TierError> {
        let idx = val.index();
        if let Some(c) = at(const_u64.as_slice(), idx, None) {
            if allow_xzr && c == 0 {
                return Ok(MReg::XZR);
            }
            let wide = int_bits(view.ty(val)) == 64;
            let tmp = emit_materialize_int_const_sink(sink, c, wide, 1)?;
            return Ok(MReg::V(tmp));
        }
        Ok(MReg::V(VReg(val.0)))
    };

    let arithmetic_regs = |sink: &mut DirectEncodeSink<'a>, a: Value, b: Value,
                           imm: Option<u64>, allow_zr: bool| -> Result<(MReg, MReg), TierError> {
        let ar = get_val(sink, a, imm.is_none() && allow_zr)?;
        let br = if imm.is_some() { MReg::XZR } else { get_val(sink, b, allow_zr)? };
        Ok((ar, br))
    };

    // A materialized comparison and a fused branch use the same flag producer.
    let emit_cmp = |sink: &mut DirectEncodeSink<'a>, next_vflag: &mut u32,
                    ic: IntCond, a: Value, b: Value, rhs: Option<u64>, bits: u32| {
        let narrow_signed = bits < 32 && crate::pass::is_signed(ic);
        let imm = rhs.filter(|&c| !narrow_signed && encode_add_sub_imm12(c & bit_mask(bits)).is_some());
        let ar = get_val(sink, a, false)?;
        let br = if imm.is_some() { MReg::XZR } else { get_val(sink, b, !narrow_signed)? };
        emit_scalar_icmp_flags_sink(sink, next_vflag, ic, ar, br, imm, bits)
    };

    // Jump, folded branch and split edges all copy live parameters before transferring control.
    let emit_edge = |sink: &mut DirectEncodeSink<'a>,
                     target_blk: Block,
                     args: blaze_lir::op::Values<'_>,
                     branch: Option<MBlock>,
                     out: &mut ScratchVecGuard<'a, (MReg, MReg)>|
     -> Result<(), TierError> {
        out.0.clear();
        for (param_inst, arg_val) in view.params(target_blk).zip(args.iter()) {
            if at(use_count.as_slice(), param_inst, 0) == 0 {
                continue;
            }
            let Some(p_u32) = u32_of(param_inst) else {
                return Err(TierError::TooLarge { tier: TierName::Fast, what: "LIR value index" });
            };
            let dst = MReg::V(VReg(p_u32));
            let src = get_val(sink, arg_val, true)?;
            if dst != src {
                with alloc = out.allocator() { out.0.push((dst, src)); }
            }
        }
        if !out.is_empty() {
            sink.emit_parallel_copy(out.as_slice(), MInstFlags::NONE)?;
        }
        if let Some(target) = branch {
            sink.emit_inst(MOp::B { target }, MInstFlags::TERMINATOR, &[])?;
        }
        Ok(())
    };

    // 5. Bind ABI entry parameters (`X0..X7`, sret in `X8`) before opening block 0 so back-edges jumping to
    //    block 0 never re-execute parameter moves. Narrow params (`I1`/`I8`/`I16`/`I32`) are
    //    zero-extended immediately to establish the SSA narrow invariant.
    let entry_loops = at(block_preds.as_slice(), 0, 0) > 0;
    let entry_sig = view.sig(SigId(view.head.sig));
    let entry_carry = Conv::from_byte(entry_sig.conv) == Some(Conv::BlazeResult);
    let mut entry_abi = AbiWalk::new(machine.os, false);
    for (param_inst, param) in view.params(Block(0)).zip(entry_sig.params) {
        let plan = entry_abi.next_param(param, view.param_facts)
            .map_err(|err| refuse_fast(param_inst, err.why()))?;
        let AbiLoc::Gpr(r) = plan.loc() else {
            return Err(refuse_fast(param_inst, "TPDE entry argument outside GPR bank"));
        };
        if at(use_count.as_slice(), param_inst, 0) == 0 {
            continue;
        }
        let p_u32 = u32_of(param_inst)
            .ok_or(TierError::TooLarge { tier: TierName::Fast, what: "LIR value index" })?;
        let v = VReg(p_u32);
        let bits = int_bits(ty_at(&view, param_inst));
        if bits == 64 {
            sink.bind_entry_vreg(v, PReg::Gpr(r), entry_loops)?;
        } else {
            emit_narrow_copy(&mut sink, v, MReg::gpr(r), bits)?;
        }
    }
    if entry_loops {
        sink.flush_entry_locals()?;
    }

    // 6. Stream every reachable basic block in loop-contiguous RPO order directly through `misel`'s
    //    canonical `<S: MInstSink>` primitives into `DirectEncodeSink`.
    let has_cssc = (machine.features & Machine::CSSC) != 0;
    let mut dummy_vflag: u32 = 0;
    let mut scratch_pairs = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(16)) };
    let mut deferred_splits = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(8)) };
    let mut data_offsets = guard_scratch(cap::Vec::new(), alloc);
    let outgoing = |sink: &mut DirectEncodeSink<'a>, value: Value, param: &ParamRec| {
        let src = get_val(sink, value, true)?;
        emit_abi_value_sink(sink, src, param)
    };
    let mut div_zero_trap: Option<MBlock> = None;
    let mut div_ovf_trap: Option<MBlock> = None;

    for (rpo_i, &b_u32) in rpo_order.as_slice().iter().enumerate() {
        let bi = to_idx(b_u32);
        let next_lir_blk = rpo_order.as_slice().get(rpo_i + 1).copied();
        let branch_to = |block: Block| {
            (next_lir_blk != Some(block.0)).then(|| at(mblocks.as_slice(), block.index(), MBlock(0)))
        };
        // Keep a borrowed argument slice for each split. Re-decoding a switch
        // to find each case again would cost quadratic time.
        let mut resolve_edge = |sink: &mut DirectEncodeSink<'a>, target| {
            let tgt: blaze_lir::op::Target<'_> = target;
            let target_mblk = at(mblocks.as_slice(), tgt.block.index(), MBlock(0));
            let needs_copy = view.params(tgt.block).zip(tgt.args.iter()).any(|(param, arg)| {
                at(use_count.as_slice(), param, 0) > 0 && u32_of(param) != Some(arg.0)
            });
            if !needs_copy {
                return (target_mblk, next_lir_blk == Some(tgt.block.0));
            }
            let split_blk = sink.new_block(false);
            with alloc = alloc { deferred_splits.0.push(DeferredTpdeSplit { split_blk, target: tgt, target_mblk }); }
            (split_blk, false)
        };
        sink.begin_block(at(mblocks.as_slice(), bi, MBlock(0)), align_block(bi))?;

        let mut carry_branch = None;
        for inst in view.block(Block(b_u32)) {
            if at(fused_cmp.as_slice(), inst, 0) != 0 || carry_branch.is_some_and(|tag| to_idx(tag) == inst) {
                continue;
            }
            let op = view.op(inst);
            let res_ty = ty_at(&view, inst);
            let flags = view.flags(inst);
            let dst = VReg(u32_of(inst).unwrap_or(0));
            let mut o = view.operands(inst);

            match op {
                Op::Param | Op::Iconst | Op::IconstWide | Op::Null | Op::Uninit
                | Op::Assume | Op::SlotLive | Op::SlotDead => continue,

                Op::Freeze
                | Op::PtrAddr
                | Op::Expose
                | Op::FromExposed
                | Op::PtrWithAddr => {
                    if op == Op::PtrWithAddr {
                        o.value();
                    }
                    let src = get_val(&mut sink, o.value(), true)?;
                    sink.emit_inst(MOp::Mov { dst: MReg::V(dst), src, wide: true }, MInstFlags::NONE, &[])?;
                }

                Op::Sext | Op::Zext | Op::Trunc | Op::Bitcast => {
                    let a = o.value();
                    let plan = ConversionPlan::plan_op(op, view.ty(a), res_ty)
                        .map_err(|reason| refuse_fast(inst, reason.why()))?;
                    let ar = get_val(&mut sink, a, false)?;
                    match plan.action {
                        ConversionAction::Extend { to, .. } => match plan.clean {
                            InputClean::Sign { bits, .. } => emit_scalar_sext_sink(&mut sink, dst, ar, bits, to)?,
                            InputClean::Zero { bits } => emit_narrow_copy(&mut sink, dst, ar, bits)?,
                            InputClean::None => return Err(refuse_fast(inst, "TPDE wide extension")),
                        },
                        ConversionAction::Truncate { to } => emit_narrow_copy(&mut sink, dst, ar, to)?,
                        ConversionAction::Bitcast(BitcastMove::Alias) => {
                            sink.emit_inst(MOp::Mov { dst: MReg::V(dst), src: ar, wide: true }, MInstFlags::NONE, &[])?;
                        }
                        ConversionAction::Bitcast(BitcastMove::Scalar(_) | BitcastMove::Vector { .. })
                        | ConversionAction::Float(_) | ConversionAction::FloatToInt { .. }
                        | ConversionAction::FloatToI128 { .. } | ConversionAction::I128ToFloat { .. } => {
                            return Err(refuse_fast(inst, "TPDE float conversion"));
                        }
                    }
                }

                Op::SlotAddr => {
                    let off = at(slot_off.as_slice(), o.slot().index(), 0);
                    emit_sp_plus_off_sink(&mut sink, MReg::V(dst), off)?;
                }

                Op::FuncAddr | Op::DataAddr => {
                    let reference = view.reference(o.reference());
                    let place = reference.place;
                    let (outside, space, allow_c) = match RefKind::from_word(reference.kind) {
                        Some(RefKind::Func) => (Outside::Func(place), Space::Func, true),
                        Some(RefKind::Static) => (Outside::Static(place), Space::Static, true),
                        Some(RefKind::Vtable) => (Outside::Vtable(place), Space::Vtable, false),
                        Some(RefKind::Data) => {
                            if data_offsets.is_empty() {
                                with alloc = alloc { data_offsets.0.resize(view.datas.len(), None); }
                            }
                            let off = super::lir_helpers::place_data_row(
                                place, &view, names, data_offsets.as_mut_slice(), sink.emitted_mut(), inst, alloc,
                            ).map_err(fast_error)?;
                            emit_relro_addr_sink(&mut sink, dst, off)?;
                            continue;
                        }
                        Some(RefKind::Tls) | None => return Err(refuse_fast(inst, "TPDE address kind")),
                    };
                    let target = super::lir_helpers::resolve_outside_emitted(
                        names, outside, space, allow_c, sink.emitted_mut(), inst,
                    ).map_err(fast_error)?;
                    // Taking an address uses the stable GOT entry even with DirectBl calls.
                    emit_got_load_sink(&mut sink, MReg::p(PReg::X17), MReg::V(dst), target)?;
                }

                Op::PtrAdd => {
                    let p = o.value();
                    let by = o.value();
                    let base = get_val(&mut sink, p, false)?;
                    let by_bits = int_bits(view.ty(by));
                    if let Some(c) = at(const_u64.as_slice(), by.index(), None) {
                        emit_ptr_add_const_sink(
                            &mut sink,
                            MReg::V(dst),
                            base,
                            sign_extend_u64(c, by_bits),
                        )?;
                    } else {
                        let dst_reg = MReg::V(dst);
                        let raw = get_val(&mut sink, by, matches!(by_bits, 32 | 64))?;
                        let add = if by_bits == 32 {
                            MOp::AddExt {
                                dst: dst_reg, rn: base, rm: raw, ext: MExt::Sxtw,
                                wide: true, sets_flags: false,
                            }
                        } else {
                            let rm = if by_bits == 64 {
                                raw
                            } else {
                                emit_sign_extend_sink(&mut sink, raw, by_bits, true, 1)?
                            };
                            MOp::AddReg {
                                dst: dst_reg, rn: base, rm, shift: None,
                                wide: true, sets_flags: false,
                            }
                        };
                        sink.emit_inst(add, MInstFlags::NONE, &[])?;
                    }
                }

                Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor => {
                    let mut a = o.value();
                    let mut b = o.value();
                    if op != Op::Sub
                        && at(const_u64.as_slice(), a.index(), None).is_some()
                        && at(const_u64.as_slice(), b.index(), None).is_none()
                    {
                        core::mem::swap(&mut a, &mut b);
                    }
                    let bits = int_bits(res_ty);
                    let rhs = at(const_u64.as_slice(), b.index(), None);
                    if matches!(op, Op::Add | Op::Sub) {
                        let sub = op == Op::Sub;
                        let imm = rhs.filter(|&c| scalar_add_sub_imm(c, bits, sub).is_some());
                        let (ar, br) = arithmetic_regs(&mut sink, a, b, imm, true)?;
                        emit_scalar_add_sub_sink(&mut sink, dst, ar, br, imm, bits, sub)?;
                    } else {
                        let kind = scalar_logical_kind(op);
                        let imm = rhs.filter(|&c| scalar_logical_imm(kind, c, bits));
                        let ar = get_val(&mut sink, a, true)?;
                        let br = if imm.is_some() { MReg::XZR } else { get_val(&mut sink, b, true)? };
                        emit_scalar_logical_sink(&mut sink, dst, kind, ar, br, imm, bits)?;
                    }
                }

                Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow => {
                    let a = o.value();
                    let ar = get_val(&mut sink, a, true)?;
                    let br = get_val(&mut sink, o.value(), true)?;
                    let wide = view.ty(a) == Ty::I64;
                    let sub = matches!(op, Op::UsubOverflow | Op::SsubOverflow);
                    let arith = scalar_add_sub_op(MReg::V(dst), (ar, br), None, wide, sub, true);
                    let vf = emit_scalar_flag_def(&mut sink, &mut dummy_vflag, arith)?;
                    if let Some((uses, flag)) = pair_flags.as_mut_slice().get_mut(inst).filter(|pair| pair.0 != 0) {
                        let cond = if op == Op::UaddOverflow {
                            MCond::Hs
                        } else if op == Op::UsubOverflow {
                            MCond::Lo
                        } else {
                            MCond::Vs
                        };
                        let temp = sink.alloc_temp_vreg(VRegClass::Gpr32, *uses);
                        emit_cset_sink(&mut sink, temp, vf, cond)?;
                        *flag = Some(temp);
                    }
                }

                Op::Project => {
                    let pair = o.value();
                    let src = if o.imm() == 0 {
                        VReg(pair.0)
                    } else {
                        pair_flags.as_slice().get(pair.index()).and_then(|row| row.1)
                            .ok_or_else(|| refuse_fast(inst, "missing TPDE pair flag"))?
                    };
                    emit_plain(&mut sink, MOp::Mov { dst: MReg::V(dst), src: MReg::V(src), wide: true })?;
                }

                Op::Mul => {
                    let a = o.value();
                    let b = o.value();
                    let ar = get_val(&mut sink, a, true)?;
                    let br = get_val(&mut sink, b, true)?;
                    emit_scalar_mul_sink(&mut sink, dst, ar, br, int_bits(res_ty))?;
                }

                Op::Umulhi | Op::Smulhi => {
                    let a = o.value();
                    let b = o.value();
                    let bits = int_bits(res_ty);
                    let ar = get_val(&mut sink, a, bits == 64)?;
                    let br = get_val(&mut sink, b, bits == 64)?;
                    emit_scalar_umulhi_smulhi_sink(&mut sink, dst, op == Op::Smulhi, ar, br, bits)?;
                }

                Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => {
                    let a = o.value();
                    let b = o.value();
                    let ar = get_val(&mut sink, a, false)?;
                    let br = get_val(&mut sink, b, false)?;
                    let zero_blk = if !Flags::contains(flags, Flags::NONZERO) {
                        Some(*div_zero_trap.get_or_insert_with(|| sink.new_block(false)))
                    } else {
                        None
                    };
                    let ovf_blk = if op == Op::Sdiv && !Flags::contains(flags, Flags::NSW) {
                        Some(*div_ovf_trap.get_or_insert_with(|| sink.new_block(false)))
                    } else {
                        None
                    };
                    emit_scalar_div_rem_sink(
                        &mut sink,
                        &mut dummy_vflag,
                        dst,
                        op,
                        ar,
                        br,
                        int_bits(res_ty),
                        zero_blk,
                        ovf_blk,
                        None,
                        None,
                    )?;
                }

                Op::Neg => {
                    let a = o.value();
                    let ar = get_val(&mut sink, a, true)?;
                    emit_scalar_neg_sink(&mut sink, dst, ar, int_bits(res_ty))?;
                }

                Op::Not => {
                    let a = o.value();
                    let ar = get_val(&mut sink, a, true)?;
                    emit_scalar_not_sink(&mut sink, dst, ar, int_bits(res_ty))?;
                }

                Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr => {
                    let a = o.value();
                    let b = o.value();
                    let bits = int_bits(res_ty);
                    let rotate = matches!(op, Op::Rotl | Op::Rotr);
                    let ar = get_val(&mut sink, a, true)?;
                    let amount = if bits == 1 {
                        Some(0)
                    } else {
                        at(const_u64.as_slice(), b.index(), None).map(|c| scalar_shift_amount(op, c, bits))
                    };
                    if let Some(k) = amount {
                        if k == 0 {
                            sink.emit_inst(
                                MOp::Mov { dst: MReg::V(dst), src: ar, wide: bits == 64 },
                                MInstFlags::NONE,
                                &[],
                            )?;
                        } else if rotate {
                            emit_scalar_rotate_const_sink(&mut sink, dst, ar, k, bits)?;
                        } else {
                            emit_scalar_shift_const_sink(&mut sink, dst, op, ar, k, bits)?;
                        }
                    } else {
                        let br = get_val(&mut sink, b, true)?;
                        if rotate {
                            emit_scalar_rotate_var_sink(&mut sink, dst, op, ar, br, bits)?;
                        } else {
                            emit_scalar_shift_var_sink(&mut sink, dst, op, ar, br, bits)?;
                        }
                    }
                }

                Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
                    let a = o.value();
                    let ar = get_val(&mut sink, a, true)?;
                    emit_scalar_bitop_sink(&mut sink, dst, op, ar, int_bits(res_ty))?;
                }

                Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                    let a = o.value();
                    let b = o.value();
                    let ar = get_val(&mut sink, a, true)?;
                    let br = get_val(&mut sink, b, true)?;
                    emit_scalar_minmax_sink(
                        &mut sink,
                        &mut dummy_vflag,
                        dst,
                        op,
                        ar,
                        br,
                        int_bits(res_ty),
                        has_cssc,
                    )?;
                }

                Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat => {
                    let a = o.value();
                    let b = o.value();
                    let bits = int_bits(res_ty);
                    let imm_ok = matches!(op, Op::UsubSat)
                        || (op == Op::UaddSat && (bits == 32 || bits == 64));
                    let b_const = if imm_ok {
                        at(const_u64.as_slice(), b.index(), None)
                            .filter(|&c| encode_add_sub_imm12(c & bit_mask(bits)).is_some())
                    } else {
                        None
                    };
                    let allow_zr = bits >= 32 || matches!(op, Op::UaddSat | Op::UsubSat);
                    let (ar, br) = arithmetic_regs(&mut sink, a, b, b_const, allow_zr)?;
                    emit_scalar_sat_arith_sink(
                        &mut sink,
                        &mut dummy_vflag,
                        dst,
                        op,
                        ar,
                        br,
                        b_const,
                        bits,
                    )?;
                }

                Op::Icmp => {
                    let ic = o.int_cond();
                    let a = o.value();
                    let (ic, a, b, rhs) = canonical_icmp(ic, a, o.value(), const_u64.as_slice());
                    let bits = int_bits(view.ty(a));
                    let (vf, mc) = emit_cmp(&mut sink, &mut dummy_vflag, ic, a, b, rhs, bits)?;
                    emit_cset_sink(&mut sink, dst, vf, mc)?;
                }

                Op::Select => {
                    let c = o.value();
                    let t = o.value();
                    let f = o.value();
                    let tr = get_val(&mut sink, t, true)?;
                    let fr = get_val(&mut sink, f, true)?;
                    let cr = get_val(&mut sink, c, false)?;
                    sink.emit_inst(
                        MOp::CmpImm { rn: cr, imm12: 0, shift12: false, wide: false },
                        MInstFlags::NONE,
                        &[],
                    )?;
                    sink.emit_inst(
                        MOp::Csel {
                            dst: MReg::V(dst),
                            rn: tr,
                            rm: fr,
                            cond: MCond::Ne,
                            wide: int_bits(res_ty) == 64,
                        },
                        MInstFlags::NONE,
                        &[],
                    )?;
                }

                Op::Memcpy | Op::Memmove | Op::Memset => {
                    let to = o.value();
                    let from = o.value();
                    let len = tpde_bulk_len(&view, o.value())
                        .ok_or_else(|| refuse_fast(inst, "TPDE bulk length"))?;
                    if len != 0 {
                        let base = get_val(&mut sink, to, false)?;
                        let fill = op == Op::Memset;
                        let src = get_val(&mut sink, from, fill)?;
                        emit_tpde_bulk(&mut sink, base, src, len, fill)?;
                    }
                }

                Op::Load | Op::Store => {
                    let stored = if op == Op::Store { Some(o.value()) } else { None };
                    let ptr = o.value();
                    let off = o.offset();
                    let ty = stored.map_or(res_ty, |val| view.ty(val));
                    let size = mem_size_for_ty(ty).ok_or(TierError::Refused {
                        tier: TierName::Fast,
                        inst: u32_of(inst),
                        what: "unsupported scalar memory width",
                    })?;
                    let base = get_val(&mut sink, ptr, false)?;
                    let addr = emit_addr_base_off_sink(&mut sink, base, i64::from(off), size)?;
                    let volatile = Flags::contains(flags, Flags::VOLATILE);
                    if let Some(val) = stored {
                        let src = get_val(&mut sink, val, true)?;
                        emit_scalar_store_sink(&mut sink, src, addr, ty, volatile)?;
                    } else {
                        emit_scalar_load_sink(&mut sink, dst, addr, ty, volatile)?;
                    }
                }

                Op::Call | Op::CallIndirect => {
                    let callee = if op == Op::CallIndirect {
                        CallCallee::Indirect(o.value())
                    } else {
                        CallCallee::Direct(o.reference())
                    };
                    let sig = view.sig(o.sig());
                    let args = o.values();

                    scratch_pairs.0.clear();
                    let mut abi = AbiWalk::new(machine.os, false);
                    for (arg_val, param) in args.iter().zip(sig.params) {
                        let plan = abi.next_param(param, view.param_facts)
                            .map_err(|err| refuse_fast(inst, err.why()))?;
                        if matches!(plan, ArgumentPlan::Byval { .. }) {
                            return Err(refuse_fast(inst, "TPDE call requires a byval copy"));
                        }
                        let AbiLoc::Gpr(reg) = plan.loc() else {
                            return Err(refuse_fast(inst, "TPDE call argument outside GPR bank"));
                        };
                        let sr = outgoing(&mut sink, arg_val, param)?;
                        with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::gpr(reg), sr)); }
                    }
                    // Copy the indirect target simultaneously with the arguments. It may
                    // live in an argument register, and no reload may clobber staged args.
                    let indirect = MReg::gpr(14);
                    if let CallCallee::Indirect(value) = callee {
                        let target = get_val(&mut sink, value, false)?;
                        with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((indirect, target)); }
                    }
                    if !scratch_pairs.is_empty() {
                        sink.emit_parallel_copy(scratch_pairs.as_slice(), MInstFlags::NONE)?;
                    }

                    match callee {
                        CallCallee::Direct(ref_id) => {
                            let ref_rec = view.reference(ref_id);
                            let target_id = super::lir_helpers::resolve_outside_emitted(
                                names, Outside::Func(ref_rec.place), Space::Func, true, sink.emitted_mut(), inst,
                            ).map_err(fast_error)?;
                            emit_direct_call_site_sink(
                                &mut sink,
                                call_mode,
                                target_id,
                                CallClobbers::C_ABI_ARM64,
                            )?;
                        }
                        CallCallee::Indirect(_) => {
                            sink.emit_inst(
                                MOp::Blr { target: indirect },
                                MInstFlags::CALL.union(MInstFlags::PINNED),
                                &[],
                            )?;
                        }
                    }

                    let carry = Conv::from_byte(sig.conv) == Some(Conv::BlazeResult);
                    if carry {
                        carry_branch = result_branch(&view, use_count.as_slice(), inst, sig.rets.len());
                    }
                    if let Some(ret) = sig.rets.first().filter(|_| !carry || sig.rets.len() == 2) {
                        let ret_bits = int_bits(Ty(ret.ty));
                        let src = MReg::p(PReg::X0);
                        if ret_bits == 64 {
                            sink.emit_inst(
                                MOp::Mov { dst: MReg::V(dst), src, wide: true },
                                MInstFlags::NONE,
                                &[],
                            )?;
                        } else {
                            emit_narrow_copy(&mut sink, dst, src, ret_bits)?;
                        }
                    }
                    if carry && carry_branch.is_none() {
                        if sig.rets.len() == 1 {
                            emit_cset_sink(&mut sink, dst, dummy_vflag, MCond::Hs)?;
                        } else if let Some((uses, flag)) = pair_flags.as_mut_slice().get_mut(inst).filter(|pair| pair.0 != 0) {
                            let temp = sink.alloc_temp_vreg(VRegClass::Gpr32, *uses);
                            emit_cset_sink(&mut sink, temp, dummy_vflag, MCond::Hs)?;
                            *flag = Some(temp);
                        }
                    }
                }

                Op::Jump => {
                    let tgt = o.target();
                    let branch = branch_to(tgt.block);
                    emit_edge(&mut sink, tgt.block, tgt.args, branch, &mut scratch_pairs)?;
                }

                Op::Br => {
                    let cond_val = o.value();
                    let then_tgt = o.target();
                    let else_tgt = o.target();

                    if let Some(c) = at(const_u64.as_slice(), cond_val.index(), None) {
                        let taken = if (c & 1) != 0 { then_tgt } else { else_tgt };
                        let branch = branch_to(taken.block);
                        emit_edge(&mut sink, taken.block, taken.args, branch, &mut scratch_pairs)?;
                        continue;
                    }

                    let (then_eff, then_falls) = resolve_edge(&mut sink, then_tgt);
                    let (else_eff, else_falls) = resolve_edge(&mut sink, else_tgt);

                    // Choose fallthrough direction to eliminate trailing `b` in loop headers & diamonds.
                    let (invert_dir, branch_target, fall_target) =
                        if then_falls {
                            (true, else_eff, None)
                        } else if else_falls {
                            (false, then_eff, None)
                        } else {
                            (false, then_eff, Some(else_eff))
                        };

                    if carry_branch == Some(cond_val.0) {
                        let cond = if invert_dir { MCond::Lo } else { MCond::Hs };
                        sink.emit_inst(MOp::BCond { cond, target: branch_target }, MInstFlags::TERMINATOR, &[])?;
                    } else if at(fused_cmp.as_slice(), cond_val.index(), 0) != 0 {
                        let mut co = view.operands(cond_val.index());
                        let ic = co.int_cond();
                        let ic = if invert_dir { ic.invert() } else { ic };
                        let a = co.value();
                        let (ic, a, b, rhs) = canonical_icmp(ic, a, co.value(), const_u64.as_slice());
                        let bits = int_bits(view.ty(a));
                        if matches!(ic, IntCond::Eq | IntCond::Ne) && rhs == Some(0) {
                            let ar = get_val(&mut sink, a, true)?;
                            let wide = bits == 64;
                            let br_op = if ic == IntCond::Eq {
                                MOp::Cbz { rt: ar, target: branch_target, wide }
                            } else {
                                MOp::Cbnz { rt: ar, target: branch_target, wide }
                            };
                            sink.emit_inst(br_op, MInstFlags::TERMINATOR, &[])?;
                        } else {
                            let (_, mc) = emit_cmp(&mut sink, &mut dummy_vflag, ic, a, b, rhs, bits)?;
                            sink.emit_inst(
                                MOp::BCond { cond: mc, target: branch_target },
                                MInstFlags::TERMINATOR,
                                &[],
                            )?;
                        }
                    } else {
                        let cr = get_val(&mut sink, cond_val, true)?;
                        let br_op = if invert_dir {
                            MOp::Cbz { rt: cr, target: branch_target, wide: false }
                        } else {
                            MOp::Cbnz { rt: cr, target: branch_target, wide: false }
                        };
                        sink.emit_inst(br_op, MInstFlags::TERMINATOR, &[])?;
                    }

                    if let Some(ft) = fall_target {
                        sink.emit_inst(MOp::B { target: ft }, MInstFlags::TERMINATOR, &[])?;
                    }
                }

                Op::Switch => {
                    let scrut = o.value();
                    let default = o.target();
                    let cases = o.cases(scrut);
                    let bits = int_bits(view.ty(scrut));
                    if let Some(c) = at(const_u64.as_slice(), scrut.index(), None) {
                        let mut taken = default;
                        for (words, target) in cases {
                            if iconst_word_pair(words, 0) == (c & bit_mask(bits)) {
                                taken = target;
                                break;
                            }
                        }
                        emit_edge(&mut sink, taken.block, taken.args, branch_to(taken.block), &mut scratch_pairs)?;
                        continue;
                    }
                    let rn = get_val(&mut sink, scrut, false)?;
                    let wide = bits == 64;
                    let mut cases = cases.peekable();
                    while let Some((words, tgt)) = cases.next() {
                        if cases.peek().is_some() {
                            sink.note_extra_uses(rn, 1);
                        }
                        let (target, _) = resolve_edge(&mut sink, tgt);
                        let val = iconst_word_pair(words, 0);
                        if val == 0 {
                            sink.emit_inst(MOp::Cbz { rt: rn, target, wide }, MInstFlags::TERMINATOR, &[])?;
                        } else {
                            let cmp = if let Some((imm12, shift12)) = encode_add_sub_imm12(val) {
                                MOp::CmpImm { rn, imm12, shift12, wide }
                            } else {
                                let rm = MReg::V(emit_materialize_int_const_sink(&mut sink, val, wide, 1)?);
                                MOp::CmpReg { rn, rm, shift: None, wide }
                            };
                            emit_plain(&mut sink, cmp)?;
                            sink.emit_inst(MOp::BCond { cond: MCond::Eq, target }, MInstFlags::TERMINATOR, &[])?;
                        }
                    }
                    emit_edge(&mut sink, default.block, default.args, branch_to(default.block), &mut scratch_pairs)?;
                }

                Op::Return => {
                    let vals = o.values();
                    if entry_carry {
                        let flag = vals.iter().last().ok_or_else(|| refuse_fast(inst, "missing result carry"))?;
                        let constant = at(const_u64.as_slice(), flag.index(), None);
                        let tag = if constant.is_some() { MReg::XZR } else { get_val(&mut sink, flag, false)? };
                        sink.emit_inst(result_carry_op(tag, constant), MInstFlags::PINNED, &[])?;
                    }
                    if let Some((rv, ret)) = vals.iter().zip(entry_sig.rets).next().filter(|_| !entry_carry || vals.len() == 2) {
                        let sr = outgoing(&mut sink, rv, ret)?;
                        sink.emit_inst(
                            MOp::Mov { dst: MReg::p(PReg::X0), src: sr, wide: true },
                            MInstFlags::NONE,
                            &[],
                        )?;
                    }
                    sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[])?;
                }

                Op::Unreachable | Op::Trap => {
                    let code = if op == Op::Unreachable {
                        let mut held = Held::Unknown;
                        if inst == view.block(Block(b_u32)).start {
                            if let Some(value) = trap_discriminant(bi) {
                                let src = get_val(&mut sink, value, true)?;
                                emit_plain(&mut sink, MOp::Mov { dst: MReg::gpr(9), src, wide: true })?;
                                held = Held::Reg(9);
                            }
                        }
                        let out = sink.emitted_mut();
                        let offset = u32_of(out.code.len())
                            .ok_or(TierError::TooLarge { tier: TierName::Fast, what: "TPDE trap offset" })?;
                        with alloc = alloc {
                            out.traps.push(TrapRow {
                                at: offset,
                                kind: TrapKind::Intrinsic,
                                site: Some((0, at(unreach_ords.as_slice(), inst, NONE_U32))),
                                held,
                                subject: None,
                            });
                        }
                        BRK_UNREACHABLE
                    } else {
                        o.imm()
                    };
                    let imm = u16_of(code).ok_or_else(|| refuse_fast(inst, "TPDE trap immediate"))?;
                    sink.emit_inst(
                        MOp::Brk { imm },
                        MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP),
                        &[],
                    )?;
                }

                Op::AddrSpaceCast | Op::Asm | Op::AsmBr | Op::AtomicLoad | Op::AtomicRmw
                | Op::AtomicStore | Op::Bitmask | Op::Cancelled | Op::Ceil | Op::Cmpxchg
                | Op::DynAlloca | Op::Extract | Op::Fabs | Op::Fadd | Op::Fcmp
                | Op::Fconst | Op::FconstWide | Op::Fcopysign | Op::Fdiv | Op::Fence
                | Op::Floor | Op::Fma | Op::FmaxNum | Op::Fmaximum | Op::FminNum | Op::Fminimum
                | Op::Fmul | Op::Fmuladd | Op::Fneg | Op::Fpext | Op::FptoSi | Op::FptoUi
                | Op::Fptrunc | Op::FrameAddress | Op::Frem | Op::Fround | Op::Fsub
                | Op::Ftrunc | Op::Gather | Op::GpuBarrier | Op::GpuBuiltin
                | Op::GpuDeriv | Op::GpuDiscard | Op::Insert | Op::Invoke | Op::InvokeIndirect
                | Op::MaskedLoad | Op::MaskedStore | Op::Memcmp
                | Op::Nearest | Op::RayQuery
                | Op::ReduceAdd | Op::ReduceAnd | Op::ReduceFadd | Op::ReduceFmax
                | Op::ReduceFmin | Op::ReduceFmul | Op::ReduceMul | Op::ReduceOr
                | Op::ReduceSmax | Op::ReduceSmin | Op::ReduceUmax | Op::ReduceUmin
                | Op::ReduceXor | Op::Resume | Op::ReturnAddress
                | Op::Scatter | Op::Shuffle | Op::SitoFp | Op::SmulOverflow | Op::Splat
                | Op::Sqrt | Op::StackPointer | Op::StackRestore
                | Op::StackSave | Op::SubgroupOp | Op::Suspend | Op::Swizzle
                | Op::TailCall | Op::TailCallIndirect | Op::TargetIntrinsic | Op::TexSample
                | Op::TlsAddr | Op::UitoFp | Op::UmulOverflow | Op::Vconst => {
                    return Err(TierError::Refused {
                        tier: TierName::Fast,
                        inst: u32_of(inst),
                        what: op.name(),
                    });
                }
            }
        }
        sink.end_block()?;
    }

    // 7. Emit deferred conditional-branch edge split blocks & lazy div-trap cold blocks.
    for split in deferred_splits.as_slice().iter().copied() {
        sink.begin_block(split.split_blk, false)?;
        emit_edge(&mut sink, split.target.block, split.target.args, Some(split.target_mblk), &mut scratch_pairs)?;
        sink.end_block()?;
    }
    for (trap, imm) in division_traps(div_zero_trap, div_ovf_trap) {
        if let Some(blk) = trap {
            sink.begin_block(blk, false)?;
            sink.emit_inst(
                MOp::Brk { imm },
                MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP),
                &[],
            )?;
            sink.end_block()?;
        }
    }

    sink.finish_emitted()
}

/// Both tiers color large frames. Only the SSA path reserves an outgoing call area and
/// checks the maximum alignment for frame realignment.
fn layout_local_slots<'a>(
    view: View<'_>,
    start: u32,
    limit: u64,
    tier: TierName,
    alloc: Alloc<'a>,
) -> Result<(ScratchVecGuard<'a, u32>, u32, u64), TierError> {
    let too_large = || TierError::TooLarge { tier, what: "local stack slots" };
    let raw_slot_bytes: u64 = view.slots.iter().map(|s| u64::from(s.size)).sum();
    if view.slots.len() > 1 && raw_slot_bytes > 1024 {
        let packed = crate::pass::frame::pack_slots(view, u64::from(start), limit, alloc)
            .map_err(|err| super::slot_error(tier, err))?;
        let Ok(end) = u32::try_from(packed.end) else {
            return Err(TierError::TooLarge { tier, what: "packed stack end exceeds u32" });
        };
        return Ok((packed.slot_at, end, packed.most_align));
    }
    let mut offsets = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(view.slots.len())) };
    let mut cursor = start;
    let mut most_align = 16u32;
    for slot in view.slots {
        let align = 1u32 << u32::from(slot.align);
        most_align = most_align.max(align);
        let off = align_up_u32(cursor, align).ok_or_else(too_large)?;
        with alloc = alloc { offsets.0.push(off); }
        cursor = off.checked_add(slot.size).ok_or_else(too_large)?;
    }
    Ok((offsets, cursor, u64::from(most_align)))
}

/// A 32-bit move clears the upper word. Smaller scalar values also need a mask.
fn emit_narrow_copy<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    src: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    if bits == 32 {
        sink.emit_inst(MOp::Mov { dst: MReg::V(dst), src, wide: false }, MInstFlags::NONE, &[])?;
    } else {
        emit_narrow_mask_sink(sink, MReg::V(dst), src, bits)?;
    }
    Ok(())
}

fn division_traps(zero: Option<MBlock>, overflow: Option<MBlock>) -> [(Option<MBlock>, u16); 2] {
    [
        (zero, u16_of(BRK_DIV_ZERO).unwrap_or(0xff00)),
        (overflow, u16_of(BRK_DIV_OVERFLOW).unwrap_or(0xff01)),
    ]
}

fn scalar_shift_amount(op: Op, c: u64, bits: u32) -> u32 {
    let raw = trunc_u32(c) & (bits - 1);
    if op == Op::Rotl { (bits - raw) & (bits - 1) } else { raw }
}

fn scalar_logical_kind(op: Op) -> LogicalKind {
    if op == Op::And {
        LogicalKind::And
    } else if op == Op::Or {
        LogicalKind::Orr
    } else {
        LogicalKind::Eor
    }
}

fn scalar_logical_imm(kind: LogicalKind, c: u64, bits: u32) -> bool {
    let masked = c & bit_mask(bits);
    let wide = bits == 64;
    (kind == LogicalKind::And
        && (matches!(masked, 0 | 0xff | 0xffff) || (wide && masked == 0xffff_ffff)))
        || enc::logical_imm(masked, if wide { 64 } else { 32 }).is_some()
}

fn emit_mfunc_ssa_a64_inner<'a>(
    verified: Verified<'_>,
    names: &dyn Names,
    opts: MIseOpts<'_>,
    pgo: MiselBranchPgo<'_>,
    verify_intermediate: bool,
    emit_osr_polls: bool,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, CallClobbers, MIseStats), TierError> {
    let view = verified.view();

    // 1. Strict upfront subset validation (zero silent fallbacks, Rules 3 & 4).
    check_misel_subset(&view, names, opts)?;
    let fast_or_sfi = opts.fast_mode || opts.sfi.is_some();
    let mut mverify_runs: u32 = 0;

    // 2. Block layout: O(V + E) RPO in fast/SFI mode; Ext-TSP + BlockFreq (+ optional PGO/BPG2
    //    branch weights) in full opt mode.
    let layout = if fast_or_sfi {
        compute_fast_block_layout(&view, alloc)
    } else {
        match pgo {
            MiselBranchPgo::None => compute_block_layout(&view, alloc),
            MiselBranchPgo::Callback(cb) => compute_block_layout_with_pgo(&view, Some(cb), alloc),
            MiselBranchPgo::Bpg2(profile, body) => {
                compute_block_layout_with_bpg2(&view, profile, body, alloc)
            }
        }
    };

    // 3. Pure SSA VReg + explicit VFlag + ParallelCopy instruction selection.
    let mut sel = select_mfunc_ssa(&view, names, &layout, opts, emit_osr_polls, alloc)?;
    let has_osr_loops = !sel.osr_headers.is_empty();

    // 4 & 5. Pre-RA SSA optimization & loop-recurrence scheduling (skipped in fast/SFI mode;
    // unwind CFG edges are still wired before `allocate_mfunc`).
    let (mopt_pre, msched_pre) = if fast_or_sfi {
        if !sel.unwind_entries.is_empty() {
            add_unwind_cfg_edges(&mut sel.mfunc, sel.unwind_entries.as_slice(), alloc);
        }
        (MOptStats::default(), MSchedStats::default())
    } else {
        if verify_intermediate {
            mverify_runs += 1;
            mverify(&sel.mfunc).map_err(|e| mverify_refusal(VerifyStage::Selected, e, Some(&sel.origin)))?;
        }
        let target_model = TargetModel::from_machine(opts.machine);
        let mopt_pre = optimize_mfunc(&mut sel.mfunc, alloc);
        if !sel.unwind_entries.is_empty() {
            add_unwind_cfg_edges(&mut sel.mfunc, sel.unwind_entries.as_slice(), alloc);
        }
        // `mopt` renumbers instructions: from here an `MInst` names no LIR instruction.
        if verify_intermediate {
            mverify_runs += 1;
            mverify(&sel.mfunc).map_err(|e| mverify_refusal(VerifyStage::AfterMoptPre, e, None))?;
        }
        let msched_pre = schedule_mfunc(&mut sel.mfunc, target_model, alloc);
        if verify_intermediate {
            mverify_runs += 1;
            mverify(&sel.mfunc).map_err(|e| mverify_refusal(VerifyStage::AfterMschedPre, e, None))?;
        }
        (mopt_pre, msched_pre)
    };

    // 6. Extract per-call IPRA CallClobbers from attached `MNoteKind::CallClobbers` notes
    //    (invariant across pre-RA `mopt` block relocations/pruning and `msched` reordering).
    let mfunc_call_clobbers = bind_call_clobbers(&sel.mfunc, alloc)?;

    // 7. Linear-time SSA register allocation (fast single-pass bitmask scan in fast/SFI mode;
    // remat, cold-exit split, coalescing, IPRA, X29 leaf, ParallelCopy in full opt mode).
    let mra_opts = MRaOpts {
        allow_x29_leaf: opts.sfi.is_none() && !sel.has_calls && !sel.uses_fp && !has_osr_loops && !sel.has_dyn_alloca,
        scratch_gpr_order: opts.scratch_gpr_order,
        block_weights: if fast_or_sfi { &[] } else { sel.block_weights.as_slice() },
        call_clobbers: mfunc_call_clobbers.as_slice(),
        spill_base_off: sel.spill_base_off,
        spill_base_reg: if sel.has_dyn_alloca { PReg::X28 } else { PReg::Sp },
        fast_mode: fast_or_sfi,
        reserved_gprs: opts.sfi.map_or(0, super::SfiEmitConfig::reserved_gpr_mask)
            | if sel.has_dyn_alloca { 1u32 << 28 } else { 0 },
        verify_ir: verify_intermediate,
    };
    if verify_intermediate {
        // `allocate_mfunc` runs both entry and exit `mverify` checks when `verify_ir` is true.
        mverify_runs += 2;
    }
    // In fast/SFI mode no pass ran between selection and `mra`: the input's `MInst`s are the
    // selection's, so a refusal naming one names the LIR instruction it was selected for, and
    // `mra`'s input check is the first check of the selection's output.
    let mra_origin = if fast_or_sfi { Some(&sel.origin) } else { None };
    let mra_out = if fast_or_sfi {
        allocate_mfunc_fast(&mut sel.mfunc, mra_opts, alloc)
    } else {
        allocate_mfunc(&mut sel.mfunc, mra_opts, alloc)
    }
    .map_err(|e| map_mra_err(e, fast_or_sfi, mra_origin))?;
    // Even without spills, the dynamic frame restores SP from X28 in the epilogue.
    if sel.has_dyn_alloca && mra_out.clobbers.clobbered.0 & (1u64 << 28) != 0 {
        return Err(map_mra_err(MRaError::ClobberedSpillBase { reg: PReg::X28 }, fast_or_sfi, mra_origin));
    }

    // 8. Exact AAPCS64 / preserve_all_cold prologue & epilogue lowering + incoming stack-arg patching.
    let frame_info = insert_prologue_epilogue(
        &mut sel.mfunc,
        &mra_out,
        sel.spill_base_off,
        sel.most_slot_align,
        sel.has_calls && opts.sfi.is_none(),
        has_osr_loops,
        sel.has_dyn_alloca,
        opts.preserve_all_cold && !sel.has_landing_blocks && opts.sfi.is_none(),
        sel.ret_gpr_mask,
        sel.ret_fp_mask,
        sel.incoming_stack_params.as_slice(),
        alloc,
    )?;

    // 9. Post-RA peepholes, edge lowering, shrink-wrapping, and macro-op cmp+b.cc scheduling
    // (skipped in fast/SFI mode), OR Lean-4-verified AArch64 SFI hardening pass.
    let (mopt_post, edge_csel, shrink_wrap, msched_post) = if fast_or_sfi {
        (
            MOptStats::default(),
            EdgeCselStats::default(),
            ShrinkWrapStats::default(),
            MSchedStats::default(),
        )
    } else {
        let target_model = TargetModel::from_machine(opts.machine);
        let mopt_post = optimize_mfunc(&mut sel.mfunc, alloc);
        // OSR headers are external entries that the machine CFG does not represent.
        let edge_csel = if has_osr_loops {
            EdgeCselStats::default()
        } else {
            optimize_edge_csel_post_ra(&mut sel.mfunc, alloc)
        };
        // The unwind record describes one canonical prologue at function entry. It cannot
        // describe a frame whose presence varies by path.
        let shrink_wrap =
            if !has_osr_loops && frame_info.layout.unwind_frame().is_none() && !sel.has_dyn_alloca
                && sel.most_slot_align <= 16
            {
                shrink_wrap_mfunc(&mut sel.mfunc, alloc)
            } else {
                ShrinkWrapStats::default()
            };
        let msched_post = schedule_mfunc(&mut sel.mfunc, target_model, alloc);
        (mopt_post, edge_csel, shrink_wrap, msched_post)
    };

    #[cfg(feature = "sfi")]
    let mut metering = None;
    let mut clobbers = frame_info.final_clobbers;
    if let Some(sfi) = opts.sfi {
        let sfi_writes = lower_sfi_mfunc(
            &mut sel.mfunc,
            sfi,
            #[cfg(feature = "sfi")]
            &mut metering,
            alloc,
        )?;
        clobbers.clobbered = clobbers.clobbered.union(sfi_writes);
    }

    // 10. Mandatory final post-RA structural verification & 1-pass binary encoding with >32KB
    // branch relaxation (`mencode_preverified` avoids running a duplicate `mverify` right after).
    mverify_runs += 1;
    mverify(&sel.mfunc).map_err(|e| mverify_refusal(VerifyStage::PostRa, e, None))?;
    let encoded = mencode_preverified_with_metering(
        &sel.mfunc,
        #[cfg(feature = "sfi")]
        metering,
        alloc,
    )
    .map_err(map_encode_err)?;

    // 11. Assemble final `Emitted<'a>` code record directly from `EncodedMFunc` + side tables.
    let layout = if shrink_wrap.frameless_leaf_fns > 0 {
        FrameLayout::frameless()
    } else {
        frame_info.layout
    };
    let emitted = build_emitted(
        &sel.mfunc,
        &encoded,
        layout,
        sel.targets,
        sel.relro,
        sel.trap_kinds.as_slice(),
        sel.unwind_entries.as_slice(),
        sel.osr_headers.as_slice(),
        sel.osr_live_keys.as_slice(),
        sel.osr_cell_off.as_slice(),
        sel.slot_off.as_slice(),
        sel.osr_poll_target,
        view.len(),
        alloc,
    )?;

    let stats = MIseStats {
        mopt_pre,
        msched_pre,
        mra: mra_out.stats,
        mopt_post,
        edge_csel,
        shrink_wrap,
        msched_post,
        mverify_runs,
        fast_path_hit: fast_or_sfi,
    };

    Ok((emitted, clobbers, stats))
}

/// Which LIR instruction each run of selected machine instructions came from: rows of `(first
/// MInst, LIR instruction or NONE_U32)` in instruction order, one per lowered LIR instruction,
/// and a `NONE_U32` row where code no single LIR instruction owns begins (a block's entry copies,
/// the tail's edge-split and trap blocks). True of the selection's numbering only: a pass that
/// renumbers instructions (`mopt`, `msched`, `mra`'s rewrite) ends it.
pub(super) struct LirOrigin<'a> {
    rows: ScratchVecGuard<'a, (u32, u32)>,
}

impl LirOrigin<'_> {
    /// Code from machine instruction `at` on was selected for LIR instruction `lir` (or for none:
    /// `NONE_U32`).
    fn mark(&mut self, at: usize, lir: u32) {
        with alloc = self.rows.allocator() { self.rows.0.push((u32_of(at).unwrap_or(u32::MAX), lir)); }
    }

    /// The LIR instruction machine instruction `m` was selected for, where one was.
    fn lir_inst_of(&self, m: MInst) -> Option<u32> {
        let after = self.rows.as_slice().partition_point(|&(start, _)| start <= m.0);
        let &(_, lir) = self.rows.as_slice().get(after.checked_sub(1)?)?;
        (lir != NONE_U32).then_some(lir)
    }
}

/// Where in `misel`'s pipeline an `mverify` refusal was met, which says whose bug it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum VerifyStage {
    /// The selection's output, checked before `mopt` (full mode).
    Selected,
    /// `mra`'s check of what it is handed, in fast mode: no pass ran after the selection, so this
    /// is the first check of the selection's output and its bug is the selection's.
    MraInputFast,
    /// `mra`'s check of what it is handed, in full mode (after `msched_pre`, which was checked).
    MraInputFull,
    AfterMoptPre,
    AfterMschedPre,
    /// What `mra` rewrote: its bug.
    MraOutput,
    /// After the prologue, the epilogue and the post-RA passes.
    PostRa,
}

/// TierError carries a static string. Compose the stage and the reason at
/// compile time, so reporting a verifier failure needs no allocator.
fn mverify_what(stage: VerifyStage, err: MVerifyError) -> &'static str {
    struct Message {
        bytes: [u8; 256],
        len: usize,
    }

    const fn join(stage: &str, reason: &str) -> Message {
        let mut bytes = [0; 256];
        let (prefix, rest) = bytes.split_at_mut(stage.len());
        let (suffix, _) = rest.split_at_mut(reason.len());
        prefix.copy_from_slice(stage.as_bytes());
        suffix.copy_from_slice(reason.as_bytes());
        Message { bytes, len: stage.len() + reason.len() }
    }

    const fn messages(reason: &str) -> [Message; 7] {
        [
            join("misel's selection made machine code that does not verify", reason),
            join("misel's selection made machine code that does not verify (met by mra's input check: fast mode checks nothing before it)", reason),
            join("misel mra was handed machine code that does not verify", reason),
            join("misel's pre-RA mopt made machine code that does not verify", reason),
            join("misel's pre-RA msched made machine code that does not verify", reason),
            join("misel mra rewrote the function into machine code that does not verify", reason),
            join("misel's post-RA machine code does not verify", reason),
        ]
    }

    let [selection, fast, full, mopt, msched, mra, post] = match err {
        MVerifyError::ColumnLengthMismatch => const { &messages(": ColumnLengthMismatch") },
        MVerifyError::EmptyFunction => const { &messages(": EmptyFunction") },
        MVerifyError::BlockOutOfBounds { .. } => const { &messages(": BlockOutOfBounds") },
        MVerifyError::DuplicateBlockInOrder { .. } => const { &messages(": DuplicateBlockInOrder") },
        MVerifyError::InvalidBlockRange { .. } => const { &messages(": InvalidBlockRange") },
        MVerifyError::InvalidCfgCsr { .. } => const { &messages(": InvalidCfgCsr") },
        MVerifyError::InvalidBranchTarget { .. } => const { &messages(": InvalidBranchTarget") },
        MVerifyError::InvalidTerminatorPlacement { .. } => const { &messages(": InvalidTerminatorPlacement (an instruction after a terminator)") },
        MVerifyError::MissingExitTerminator { .. } => const { &messages(": MissingExitTerminator (the last block falls off the function)") },
        MVerifyError::InvalidNoteChain { .. } => const { &messages(": InvalidNoteChain") },
        MVerifyError::UnloweredVReg { .. } => const { &messages(": UnloweredVReg") },
        MVerifyError::UnloweredParallelCopy { .. } => const { &messages(": UnloweredParallelCopy") },
        MVerifyError::InvalidParallelCopyRange { .. } => const { &messages(": InvalidParallelCopyRange") },
        MVerifyError::VRegOutOfBounds { .. } => const { &messages(": VRegOutOfBounds") },
        MVerifyError::VRegClassMismatch { .. } => const { &messages(": VRegClassMismatch (a vreg of the wrong register class for its operand)") },
        MVerifyError::InvalidPReg { .. } => const { &messages(": InvalidPReg") },
        MVerifyError::ReservedPlatformReg { .. } => const { &messages(": ReservedPlatformReg (x18)") },
        MVerifyError::IllegalPRegForOperand { .. } => const { &messages(": IllegalPRegForOperand (SP where the operand reads register 31 as XZR, XZR where it reads SP, or NZCV as a register)") },
        MVerifyError::InvalidEncodingOperand { .. } => const { &messages(": InvalidEncodingOperand (an immediate, shift or address mode AArch64 does not encode)") },
        MVerifyError::VFlagDefOnNonFlagWriter { .. } => const { &messages(": VFlagDefOnNonFlagWriter") },
        MVerifyError::VFlagUseOnNonFlagReader { .. } => const { &messages(": VFlagUseOnNonFlagReader") },
        MVerifyError::OverlappingLiveVFlags { .. } => const { &messages(": OverlappingLiveVFlags (flags read after another flag write in the block)") },
        MVerifyError::UndefinedVFlagUse { .. } => const { &messages(": UndefinedVFlagUse (flags read with no write earlier in the block)") },
        MVerifyError::BuilderLimit => const { &messages(": BuilderLimit") },
    };
    let message = match stage {
        VerifyStage::Selected => selection,
        VerifyStage::MraInputFast => fast,
        VerifyStage::MraInputFull => full,
        VerifyStage::AfterMoptPre => mopt,
        VerifyStage::AfterMschedPre => msched,
        VerifyStage::MraOutput => mra,
        VerifyStage::PostRa => post,
    };
    let Some(text) = message.bytes.get(..message.len) else {
        return "misel verifier diagnostic length exceeds its buffer";
    };
    core::str::from_utf8(text).unwrap_or("invalid misel verifier diagnostic")
}

/// The machine instruction an `mverify` refusal names, where it names one.
const fn mverify_inst(err: MVerifyError) -> Option<MInst> {
    match err {
        MVerifyError::BuilderLimit
        | MVerifyError::ColumnLengthMismatch
        | MVerifyError::EmptyFunction
        | MVerifyError::BlockOutOfBounds { .. }
        | MVerifyError::DuplicateBlockInOrder { .. }
        | MVerifyError::InvalidBlockRange { .. }
        | MVerifyError::InvalidCfgCsr { .. }
        | MVerifyError::MissingExitTerminator { .. } => None,
        MVerifyError::InvalidBranchTarget { inst, .. }
        | MVerifyError::InvalidTerminatorPlacement { inst, .. }
        | MVerifyError::InvalidNoteChain { inst, .. }
        | MVerifyError::UnloweredVReg { inst, .. }
        | MVerifyError::UnloweredParallelCopy { inst }
        | MVerifyError::InvalidParallelCopyRange { inst }
        | MVerifyError::VRegOutOfBounds { inst, .. }
        | MVerifyError::VRegClassMismatch { inst, .. }
        | MVerifyError::InvalidPReg { inst, .. }
        | MVerifyError::ReservedPlatformReg { inst, .. }
        | MVerifyError::IllegalPRegForOperand { inst, .. }
        | MVerifyError::InvalidEncodingOperand { inst }
        | MVerifyError::VFlagDefOnNonFlagWriter { inst, .. }
        | MVerifyError::VFlagUseOnNonFlagReader { inst, .. }
        | MVerifyError::OverlappingLiveVFlags { inst, .. }
        | MVerifyError::UndefinedVFlagUse { inst, .. } => Some(inst),
    }
}

/// `err`, met at `stage`, as `misel`'s refusal: the stage and the variant named, and the LIR
/// instruction the machine instruction it names was selected for when `origin` still numbers
/// the function's instructions.
pub(super) fn mverify_refusal(stage: VerifyStage, err: MVerifyError, origin: Option<&LirOrigin<'_>>) -> TierError {
    let inst = match (origin, mverify_inst(err)) {
        (Some(origin), Some(m)) => origin.lir_inst_of(m),
        (None, _) | (Some(_), None) => None,
    };
    TierError::Refused { tier: TIER, inst, what: mverify_what(stage, err) }
}

/// `mra`'s refusal as `misel`'s, every variant named. `origin` is the selection's numbering when
/// no pass renumbered the function before `mra` (fast mode): a variant naming an input `MInst`
/// then names the LIR instruction it was selected for.
pub(super) fn map_mra_err(err: MRaError, fast_mode: bool, origin: Option<&LirOrigin<'_>>) -> TierError {
    let at = |m: MInst| origin.and_then(|o| o.lir_inst_of(m));
    let refused = |inst: Option<u32>, what: &'static str| TierError::Refused { tier: TIER, inst, what };
    match err {
        MRaError::InputMalformed(e) => {
            let stage = if fast_mode { VerifyStage::MraInputFast } else { VerifyStage::MraInputFull };
            mverify_refusal(stage, e, origin)
        }
        MRaError::OutputMalformed(e) => mverify_refusal(VerifyStage::MraOutput, e, None),
        MRaError::NotInSsa => refused(None, "misel mra: the function handed in is not in SSA form (NotInSsa)"),
        MRaError::FunctionTooLarge => TierError::TooLarge {
            tier: TIER,
            what: "misel mra: an instruction, range or register index past u32 (FunctionTooLarge)",
        },
        MRaError::InvalidSpillOffset { .. } => TierError::TooLarge {
            tier: TIER,
            what: "misel mra: a spill slot offset past its limit, or an invalid spill base register or alignment (InvalidSpillOffset)",
        },
        MRaError::ClobberedSpillBase { reg } => refused(None, match reg {
            PReg::Sp => "misel mra: clobbered SP spill base (ClobberedSpillBase)",
            PReg::X28 => "misel mra: clobbered X28 dynamic frame spill base (ClobberedSpillBase)",
            PReg::Gpr(_) | PReg::V(_) | PReg::Xzr | PReg::Nzcv => {
                "misel mra: clobbered spill base register (ClobberedSpillBase)"
            }
        }),
        MRaError::UnsupportedVRegClass { .. } => {
            refused(None, "misel mra: a live vreg of class Nzcv, which has no register or spill form (UnsupportedVRegClass)")
        }
        MRaError::InvalidParallelCopy { inst } => refused(
            at(inst),
            "misel mra: a ParallelCopy with a duplicate destination, mismatched banks or an illegal register (InvalidParallelCopy)",
        ),
        MRaError::LivenessDidNotConverge { phase: LivenessPhase::PhysDefReach, .. } => refused(
            None,
            "misel mra: the physical-register reach dataflow passed its lattice height (LivenessDidNotConverge: a dataflow bug)",
        ),
        MRaError::LivenessDidNotConverge { phase: LivenessPhase::PhysLive, .. } => refused(
            None,
            "misel mra: the physical-register liveness worklist passed its lattice height (LivenessDidNotConverge: a dataflow bug)",
        ),
        MRaError::SpillScratchExhausted { inst } => refused(
            at(inst),
            "misel mra: one instruction needs more spilled operands than the reserved scratch registers (SpillScratchExhausted)",
        ),
        MRaError::UndefinedVReg { .. } => refused(None, "misel mra: a vreg used with no definition (UndefinedVReg)"),
        MRaError::UninitializedSpillSlot { .. } => {
            refused(None, "misel mra: a spill slot read that no store writes (UninitializedSpillSlot)")
        }
        MRaError::MissingCallClobbers { inst, .. } => {
            refused(at(inst), "misel mra: a call instruction has no CallClobbers row (MissingCallClobbers)")
        }
    }
}

pub(super) fn map_encode_err(err: MEncodeError) -> TierError {
    match err {
        MEncodeError::BranchOutOfRange { .. }
        | MEncodeError::RelaxationDidNotConverge
        | MEncodeError::CodeTooLarge => TierError::TooLarge {
            tier: TIER,
            what: "encoded AArch64 machine code",
        },
        MEncodeError::SfiMetering { word, what } => TierError::Refused {
            tier: TIER,
            inst: Some(word),
            what,
        },
        MEncodeError::StillInSsa
        | MEncodeError::VerifyFailed(_)
        | MEncodeError::UnloweredVReg { .. }
        | MEncodeError::UnloweredParallelCopy { .. }
        | MEncodeError::IllegalPReg { .. }
        | MEncodeError::InvalidOperand { .. } => TierError::Refused {
            tier: TIER,
            inst: None,
            what: "misel binary encoding failed",
        },
    }
}

// -----------------------------------------------------------------------------
// Type & ABI Classification Helpers
// -----------------------------------------------------------------------------

#[inline]
pub(super) const fn is_supported_scalar(ty: Ty) -> bool {
    is_scalar_int_or_ptr(ty) || is_scalar_fp(ty)
}

use crate::lower_shared::{A64Shuffle, VectorAlu, vector_alu};
pub(super) use crate::lower_shared::{
    BitcastMove, ConversionAction, ConversionPlan, ConversionShape, InputClean,
    emit_vec_bitmask_raw, int_vec_elem_size, mask_size, supports_bitmask,
};
#[cfg(test)]
pub(super) use blaze_lir::ConversionOp;
#[cfg(test)]
pub(super) use crate::lower_shared::ConversionReject;

/// True for sub-128-bit fixed integer vectors (`16`/`32`/`64` bits: `<2 x i8>`, `<4 x i8>`,
/// `<8 x i8>`, `<2 x i16>`, `<4 x i16>`, `<2 x i32>`) used by widening loads and narrowing stores.
#[inline]
const fn is_narrow_int_vec(ty: Ty) -> bool {
    int_vec_elem_size(ty).is_some() && ty.bits(64) < 128
}

/// NEON TBL copies the common bytes of each lane and zero-fills padding with index 0xff.
/// Sext alone aligns them high for the following arithmetic shift. Narrow results always
/// fit in the low half, as do some widening results. Mirror that half for D-register uses.
fn vec_resize_tbl_idx(lanes: u32, src_sz: u8, dst_sz: u8, high_align: bool) -> [u8; 16] {
    let mut idx = [0xffu8; 16];
    let src_b = 1usize << usize::from(src_sz);
    let dst_b = 1usize << usize::from(dst_sz);
    let pad = if high_align { dst_b.saturating_sub(src_b) } else { 0 };
    let n = usize::try_from(lanes).unwrap_or(0);
    let common = src_b.min(dst_b);
    for lane in 0..n {
        for byte in 0..common {
            let dst_pos = lane * dst_b + pad + byte;
            let src_pos = lane * src_b + byte;
            if let (Some(slot), Ok(sb)) = (idx.get_mut(dst_pos), u8::try_from(src_pos)) {
                *slot = sb;
            }
        }
    }
    if src_b > dst_b || n * dst_b <= 8 {
        idx.copy_within(..8, 8);
    }
    idx
}

/// True for 128-bit values lowered in a single NEON `Q128` (`Vec128`) register:
/// 128-bit fixed SIMD vectors and `Ty::I128` (16-byte load/store/copy/bitcast/select).
#[inline]
pub(super) const fn is_q128_ty(ty: Ty) -> bool {
    is_vec128(ty) || matches!(ty, Ty::I128)
}

#[inline]
pub(super) fn is_supported_value_ty(ty: Ty) -> bool {
    vreg_class_for_ty(ty).is_some()
}

/// Classifies a supported 128-bit `Op::Splat` target vector type.
#[derive(Clone, Copy)]
pub(crate) enum SplatKind {
    /// Integer or pointer lane (`I8`/`I16`/`I32`/`I64`/`PTR`) -> `VecAluOp::DupGen`.
    Int { elem_size: u8 },
    /// Scalar float lane (`F32`/`F64`) -> `VecAluOp::DupElem0`.
    Float { elem_size: u8 },
    /// Single 128-bit lane (`<1 x i128>`) aliases a Q register or packs a scalar pair.
    Identity128,
}

#[inline]
pub(super) const fn splat_kind_for_ty(ty: Ty) -> Option<SplatKind> {
    if !is_vec128(ty) {
        return None;
    }
    let lane = ty.lane();
    if matches!(lane, Ty::I128) {
        Some(SplatKind::Identity128)
    } else if matches!(lane, Ty::F32 | Ty::F64) {
        Some(SplatKind::Float { elem_size: if matches!(lane, Ty::F32) { 2 } else { 3 } })
    } else if matches!(lane, Ty::PTR) {
        Some(SplatKind::Int { elem_size: 3 })
    } else if let Some(elem_size) = int_vec_elem_size(ty) {
        Some(SplatKind::Int { elem_size })
    } else {
        None
    }
}

/// True when two SSA `VRegClass`es can safely share one zero-instruction aliased `VReg`
/// (`Gpr32`/`Gpr64` share the GPR bank and 64-bit spill slots; FP/Vec classes match strictly).
#[inline]
const fn vreg_classes_alias_compat(a: VRegClass, b: VRegClass) -> bool {
    (a.is_gpr() && b.is_gpr())
        || matches!(
            (a, b),
            (VRegClass::Fp32, VRegClass::Fp32)
                | (VRegClass::Fp64, VRegClass::Fp64)
                | (VRegClass::Vec128, VRegClass::Vec128)
        )
}

/// Scalar and full-Q values can load directly into their register bank.
/// Short vectors transfer exactly their payload through a GPR.
#[inline]
const fn value_storage(ty: Ty) -> Option<(VRegClass, MemSize)> {
    if matches!(ty, Ty::I1 | Ty::I8) {
        Some((VRegClass::Gpr32, MemSize::B8))
    } else if matches!(ty, Ty::I16) {
        Some((VRegClass::Gpr32, MemSize::H16))
    } else if matches!(ty, Ty::I32) {
        Some((VRegClass::Gpr32, MemSize::W32))
    } else if matches!(ty, Ty::I64 | Ty::PTR) {
        Some((VRegClass::Gpr64, MemSize::X64))
    } else if matches!(ty, Ty::F32) {
        Some((VRegClass::Fp32, MemSize::S32))
    } else if matches!(ty, Ty::F64) {
        Some((VRegClass::Fp64, MemSize::D64))
    } else if is_q128_ty(ty) {
        Some((VRegClass::Vec128, MemSize::Q128))
    } else {
        None
    }
}

#[inline]
pub(super) fn vreg_class_for_ty(ty: Ty) -> Option<VRegClass> {
    if ty.is_vector() {
        conversion_vector_kind(ty).map(|_| VRegClass::Vec128)
    } else {
        value_storage(ty).map(|(class, _)| class)
    }
}

#[inline]
pub(super) const fn mem_size_for_ty(ty: Ty) -> Option<MemSize> {
    match value_storage(ty) {
        Some((_, size)) => Some(size),
        None => None,
    }
}

#[inline]
fn is_internal_fast_call(calls: &[u32], inst: usize) -> bool {
    !calls.is_empty() && u32_of(inst).is_some_and(|id| calls.binary_search(&id).is_ok())
}

fn plan_argument(
    walk: &mut AbiWalk,
    view: &View<'_>,
    param: &blaze_lir::func::ParamRec,
    inst: Option<usize>,
) -> Result<ArgumentPlan, TierError> {
    walk.next_param(param, view.param_facts).map_err(|err| refuse(inst, err.why()))
}

/// Where a signature [`check_sig_c_abi`] validates is used (governs C-variadic support).
#[derive(Clone, Copy, PartialEq, Eq)]
enum SigSite {
    Definition,
    Call,
    TailCall,
}

/// Validates and plans C-variadic arguments (`args[sig.params.len()..]`) using the canonical
/// `pass::variadic::place_of` rule, returning `(regs_after_named, named_end, var_slots)`.
fn plan_variadic_args(
    view: &View<'_>,
    sig_params: &[blaze_lir::func::ParamRec],
    args: blaze_lir::op::Values<'_>,
    machine: Machine,
    inst: usize,
) -> Result<(Regs, u32, u32), TierError> {
    let pass_os = super::to_pass_os(machine)?;
    let mut regs = Regs::new(pass_os);
    let mut named = AbiWalk::new(machine.os, false);
    for p in sig_params {
        let plan = plan_argument(&mut named, view, p, Some(inst))?;
        if !matches!(plan, ArgumentPlan::Sret) {
            let ty = Ty(p.ty);
            let _ = regs.next(if ty.is_vector() { Ty::F128 } else { ty });
        }
    }
    let named_end = named.stack.raw_end();
    let mut walk = regs;
    let mut slots = 0u32;
    for arg_val in args.iter().skip(sig_params.len()) {
        variadic::place_of(pass_os, &mut walk, &mut slots, view.ty(arg_val))
            .map_err(|why| refuse(Some(inst), why.why()))?;
    }
    if variadic::call_area(named_end, slots) >= FRAME_LIMIT / 2 {
        return Err(TierError::TooLarge { tier: TIER, what: "stacked call argument area" });
    }
    Ok((regs, named_end, slots))
}

// -----------------------------------------------------------------------------
// Stage 1: Strict Subset Checker (`check_misel_subset`)
// -----------------------------------------------------------------------------

fn refuse(inst: Option<usize>, what: &'static str) -> TierError {
    TierError::Refused {
        tier: TIER,
        inst: inst.and_then(u32_of),
        what,
    }
}

/// The ABI leaf check recognizes scalar i128 conversions only. A singleton
/// vector uses the same compiler-rt call, so reject it before either selector
/// can commit to a preserve-all frame.
pub(super) fn plan_a64_conversion(
    op: Op, src: Ty, dst: Ty, preserve_all_cold: bool,
) -> Result<ConversionPlan, &'static str> {
    let plan = ConversionPlan::plan_op(op, src, dst).map_err(|reason| reason.why())?;
    if preserve_all_cold && src.is_vector()
        && matches!(plan.action, ConversionAction::I128ToFloat { .. } | ConversionAction::FloatToI128 { .. })
    {
        return Err("vector i128 conversion requires a C ABI call under ColdPreserveAll");
    }
    Ok(plan)
}

fn emit_parallel_copy(mfunc: &mut MFunc<'_>, pairs: &[(MReg, MReg)]) -> Result<(), TierError> {
    mfunc.try_push_parallel_copy(pairs, MInstFlags::NONE)
        .ok_or(TierError::TooLarge { tier: TIER, what: "misel: parallel copy exceeds encoding limits" })?;
    Ok(())
}

/// Returns whether the admitted signature uses carry. At call sites, check arity
/// first so the parameter walk is bounded by that call's operand count.
fn check_sig_c_abi(
    view: &View<'_>,
    sig_rec: SigRec,
    params: &[blaze_lir::func::ParamRec],
    rets: &[blaze_lir::func::ParamRec],
    os: Os,
    max_rets: usize,
    internal_fast: bool,
    site: SigSite,
    inst: Option<usize>,
) -> Result<bool, TierError> {
    let sig = blaze_lir::func::Sig { conv: sig_rec.conv, bits: sig_rec.bits, params, rets };
    let carry = sig.is_blaze_result();
    if Conv::from_byte(sig.conv) != Some(Conv::C) && (internal_fast || !carry) {
        return Err(refuse(inst, "unsupported AArch64 calling convention or result shape"));
    }
    if (sig_rec.bits & SigRec::VARIADIC) != 0 {
        match site {
            SigSite::Call if !internal_fast => {}
            SigSite::Call => return Err(refuse(inst, "InternalFast on variadic call")),
            SigSite::Definition => return Err(refuse(inst, variadic::VARIADIC_DEFINITION)),
            SigSite::TailCall => return Err(refuse(inst, "a variadic tail call")),
        }
    }
    let mut walk = AbiWalk::new(os, internal_fast);
    for p in params {
        let plan = plan_argument(&mut walk, view, p, inst)?;
        if !is_supported_value_ty(Ty(p.ty)) {
            return Err(refuse(inst, "unsupported parameter type"));
        }
        if site == SigSite::TailCall {
            plan.tail_loc().map_err(|err| refuse(inst, err.why()))?;
        }
    }
    walk.check_areas().map_err(|err| TierError::TooLarge { tier: TIER, what: err.why() })?;
    let rets = sig.register_returns(carry);
    if rets.len() > max_rets {
        return Err(refuse(inst, "more than supported direct return values"));
    }
    ArgumentPlan::check_returns(rets).map_err(|err| refuse(inst, err.why()))?;
    let mut gpr_rets: u8 = 0;
    let mut fp_rets: u8 = 0;
    for r in rets {
        let ty = Ty(r.ty);
        if ty == Ty::I128 {
            if rets.len() != 1 {
                return Err(refuse(inst, "i128 in multi-value return"));
            }
            gpr_rets = gpr_rets.saturating_add(2);
        } else if is_scalar_int_or_ptr(ty) {
            if gpr_rets >= 8 {
                return Err(refuse(inst, "more than 8 GPR return values"));
            }
            gpr_rets += 1;
        } else if is_scalar_fp(ty) || conversion_vector_kind(ty).is_some() {
            if fp_rets >= 8 {
                return Err(refuse(inst, "more than 8 FP return values"));
            }
            fp_rets += 1;
        } else {
            return Err(refuse(inst, "unsupported return type"));
        }
    }
    Ok(carry)
}

/// Decodes an AArch64 hardware CRC32 / CRC32C target intrinsic name into
/// `(castagnoli, size_log2, requires_machine_crc32_flag)`.
///
/// `blaze.a64.crc32*` intrinsics synthesized by mid-end passes require `Machine::CRC32`, whereas
/// `llvm.aarch64.crc32*` intrinsics come from `core::arch::aarch64::__crc32*` calls already gated
/// by `#[target_feature(enable = "crc")]` (supporting both Apple Silicon and runtime-dispatched
/// ARM64 Linux `+crc`).
const fn crc32_intrinsic_spec(name: &[u8]) -> Option<(bool, u8, bool)> {
    match name {
        b"blaze.a64.crc32b" => Some((false, 0, true)),
        b"blaze.a64.crc32h" => Some((false, 1, true)),
        b"blaze.a64.crc32w" => Some((false, 2, true)),
        b"blaze.a64.crc32x" => Some((false, 3, true)),
        b"blaze.a64.crc32cb" => Some((true, 0, true)),
        b"blaze.a64.crc32ch" => Some((true, 1, true)),
        b"blaze.a64.crc32cw" => Some((true, 2, true)),
        b"blaze.a64.crc32cx" => Some((true, 3, true)),
        b"llvm.aarch64.crc32b" => Some((false, 0, false)),
        b"llvm.aarch64.crc32h" => Some((false, 1, false)),
        b"llvm.aarch64.crc32w" => Some((false, 2, false)),
        b"llvm.aarch64.crc32x" => Some((false, 3, false)),
        b"llvm.aarch64.crc32cb" => Some((true, 0, false)),
        b"llvm.aarch64.crc32ch" => Some((true, 1, false)),
        b"llvm.aarch64.crc32cw" => Some((true, 2, false)),
        b"llvm.aarch64.crc32cx" => Some((true, 3, false)),
        _ => None,
    }
}

/// ARMv8-A Cryptographic Extension SHA-256 instruction selector for `Op::TargetIntrinsic`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sha256Intrinsic {
    H,
    H2,
    Su0,
    Su1,
}

/// Decodes an AArch64 hardware SHA-256 target intrinsic name into
/// `(kind, requires_machine_sha2_flag)`.
///
/// `blaze.a64.sha256*` requires `Machine::SHA2`, whereas `llvm.aarch64.crypto.sha256*` comes from
/// `core::arch::aarch64::vsha256*` calls already gated by `#[target_feature(enable = "sha2")]`.
const fn sha256_intrinsic_spec(name: &[u8]) -> Option<(Sha256Intrinsic, bool)> {
    match name {
        b"blaze.a64.sha256h" => Some((Sha256Intrinsic::H, true)),
        b"blaze.a64.sha256h2" => Some((Sha256Intrinsic::H2, true)),
        b"blaze.a64.sha256su0" => Some((Sha256Intrinsic::Su0, true)),
        b"blaze.a64.sha256su1" => Some((Sha256Intrinsic::Su1, true)),
        b"llvm.aarch64.crypto.sha256h" => Some((Sha256Intrinsic::H, false)),
        b"llvm.aarch64.crypto.sha256h2" => Some((Sha256Intrinsic::H2, false)),
        b"llvm.aarch64.crypto.sha256su0" => Some((Sha256Intrinsic::Su0, false)),
        b"llvm.aarch64.crypto.sha256su1" => Some((Sha256Intrinsic::Su1, false)),
        _ => None,
    }
}

fn sme2_gemm_stub(name: &[u8]) -> Option<LocalStubKind> {
    match name {
        b"blaze.sme2.gemm_f32" => Some(LocalStubKind::Sme2GemmF32),
        b"blaze.sme2.gemm_f64" => Some(LocalStubKind::Sme2GemmF64),
        b"blaze.sme2.gemm_i8_i32" => Some(LocalStubKind::Sme2GemmI8I32),
        b"blaze.sme2.gemm_u8_u32" => Some(LocalStubKind::Sme2GemmU8U32),
        b"blaze.sme2.gemm_bf16_f32" => Some(LocalStubKind::Sme2GemmBf16F32),
        b"blaze.sme2.gemm_f16_f32" => Some(LocalStubKind::Sme2GemmF16F32),
        _ => None,
    }
}

enum NeonIntrinsic {
    Tbl16,
    Tbl64,
    Dot(VecAluOp),
    Widen(VecAluOp),
    Narrow(VecAluOp),
    UnpackI4Lo,
    UnpackU4Lo,
    UnpackHi(VecAluOp, &'static str),
}

fn neon_intrinsic(name: &[u8]) -> Option<NeonIntrinsic> {
    Some(match name {
        b"blaze.neon.tbl16" => NeonIntrinsic::Tbl16,
        b"blaze.neon.tbl64" => NeonIntrinsic::Tbl64,
        b"blaze.neon.sdot" => NeonIntrinsic::Dot(VecAluOp::Sdot),
        b"blaze.neon.udot" => NeonIntrinsic::Dot(VecAluOp::Udot),
        b"blaze.neon.fcvtl.4h" => NeonIntrinsic::Widen(VecAluOp::Fcvtl4h),
        b"blaze.neon.fcvtl2.8h" => NeonIntrinsic::Widen(VecAluOp::Fcvtl2_8h),
        b"blaze.neon.bf16.widen.lo" => NeonIntrinsic::Widen(VecAluOp::Shll4h16),
        b"blaze.neon.bf16.widen.hi" => NeonIntrinsic::Widen(VecAluOp::Shll2_8h16),
        b"blaze.neon.fcvtn.4s" => NeonIntrinsic::Narrow(VecAluOp::Fcvtn4s),
        b"blaze.neon.bfcvtn.4s" => NeonIntrinsic::Narrow(VecAluOp::Bfcvtn4s),
        b"blaze.neon.unpack.i4.lo" => NeonIntrinsic::UnpackI4Lo,
        b"blaze.neon.unpack.u4.lo" => NeonIntrinsic::UnpackU4Lo,
        b"blaze.neon.unpack.i4.hi" => {
            NeonIntrinsic::UnpackHi(VecAluOp::SshrImm { shift: 4 }, "unpack.i4.hi missing arg")
        }
        b"blaze.neon.unpack.u4.hi" => {
            NeonIntrinsic::UnpackHi(VecAluOp::UshrImm { shift: 4 }, "unpack.u4.hi missing arg")
        }
        _ => return None,
    })
}

fn is_gpr_int(ty: Ty) -> bool {
    is_scalar_int_or_ptr(ty) && ty != Ty::PTR
}

fn is_misel_int(ty: Ty) -> bool {
    is_gpr_int(ty) || ty == Ty::I128
}

/// Sub-Q loads and stores must touch only the payload bytes. Predicate
/// registers have expanded lanes and no standalone memory representation.
pub(super) fn memory_access_ty(ty: Ty) -> Option<Ty> {
    vreg_class_for_ty(ty)?;
    if !ty.is_vector() || is_vec128(ty) {
        Some(ty)
    } else if ty.lane() == Ty::I1 {
        None
    } else {
        Ty::int(ty.bits(64))
    }
}

/// Validates that every op, type, signature, slot, and external reference in `view` is within
/// `misel`'s supported subset. Returns a typed [`TierError`] for anything unsupported.
pub(crate) fn check_misel_subset(
    view: &View<'_>,
    names: &dyn Names,
    opts: MIseOpts<'_>,
) -> Result<(), TierError> {
    let machine = opts.machine;
    super::to_pass_os(machine)?;
    if machine.arch != Arch::Arm64 {
        return Err(TierError::Machine { tier: TIER, machine });
    }
    if view.head.ptr_bits != 64 {
        return Err(refuse(None, "non-64-bit pointer width"));
    }
    if view.blocks() == 0 {
        return Err(refuse(None, "empty function"));
    }
    let Some(&fn_sig_rec) = view.sigs.get(to_idx(view.head.sig)) else {
        return Err(refuse(None, "missing function signature"));
    };
    let fn_sig = view.sig(SigId(view.head.sig));
    let entry_carry = check_sig_c_abi(
        view,
        fn_sig_rec,
        fn_sig.params,
        fn_sig.rets,
        machine.os,
        16,
        opts.internal_fast,
        SigSite::Definition,
        None,
    )?;
    if entry_carry && (opts.preserve_all_cold || opts.sfi.is_some()) {
        return Err(refuse(None, "BlazeResult requires an uninstrumented platform frame"));
    }

    let mut has_landing_blocks = false;
    for b in 0..view.blocks() {
        let Some(b_u32) = u32_of(b) else {
            return Err(TierError::TooLarge { tier: TIER, what: "block count" });
        };
        let blk = Block(b_u32);
        match view.block_kind(blk) {
            BlockKind::Normal | BlockKind::Cold => {}
            BlockKind::Cleanup | BlockKind::Catch | BlockKind::Terminate => {
                has_landing_blocks = true;
                let params = view.params(blk);
                if params.len() != 1 || ty_at(view, params.start) != Ty::PTR {
                    return Err(refuse(None, "unwind landing block without single ptr param"));
                }
            }
        }
    }
    if opts.internal_fast && has_landing_blocks {
        return Err(refuse(None, "InternalFast on function with unwind landing blocks"));
    }

    for slot in view.slots {
        if slot.align > MOST_SLOT_ALIGN {
            return Err(refuse(None, "stack slot alignment > 4 KiB"));
        }
    }

    let has_crc32 = (machine.features & Machine::CRC32) != 0;
    let has_sha2 = (machine.features & Machine::SHA2) != 0;
    for inst in 0..view.len() {
        let op = view.op(inst);
        let res_ty = ty_at(view, inst);
        let flags = view.flags(inst);
        let require = |ok: bool, why: &'static str| {
            if ok { Ok(()) } else { Err(refuse(Some(inst), why)) }
        };
        let check_name = |outside: Outside, c_error: Option<&'static str>| {
            match names.name(outside) {
                None => Err(TierError::NoName { tier: TIER, of: outside }),
                Some(Named::Symbol(_)) => Ok(()),
                Some(Named::WeakC(_)) if matches!(outside, Outside::TlsDesc | Outside::TlsGetter) => {
                    Err(refuse(Some(inst), "weak indexed TLS runtime symbol"))
                }
                Some(Named::C(_) | Named::WeakC(_)) => match c_error {
                    Some(why) => Err(refuse(Some(inst), why)),
                    None => Ok(()),
                },
            }
        };
        let honoured = if matches!(op, Op::Load | Op::Store) {
            Flags::VOLATILE.0
        } else if matches!(op, Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence) {
            0xff
        } else {
            0
        };
        require(op.info().flags.meanings_only(flags).0 & !honoured == 0, "unhonoured meaning flag")?;
        let mut o = view.operands(inst);

        match op.legal_op() {
            LegalOp::Param => require(is_supported_value_ty(res_ty), "unsupported param type")?,
            LegalOp::Iconst => require(is_misel_int(res_ty), "unsupported iconst type")?,
            LegalOp::IconstWide => {
                if res_ty == Ty::I128 {
                    require(o.constant().len() == 4, "non-4-word i128 iconst_wide")?;
                } else {
                    require(res_ty == Ty::I64, "unsupported iconst_wide type")?;
                }
            }
            LegalOp::Fconst => require(res_ty == Ty::F32, "unsupported fconst type (e.g. f16)")?,
            LegalOp::FconstWide => require(res_ty == Ty::F64, "unsupported fconst_wide type (e.g. f128)")?,
            LegalOp::Null => require(res_ty == Ty::PTR, "non-ptr null")?,
            LegalOp::Uninit | LegalOp::Freeze => require(
                is_supported_value_ty(res_ty),
                "unsupported uninit/freeze type",
            )?,
            LegalOp::Assume | LegalOp::SlotLive | LegalOp::SlotDead | LegalOp::Jump | LegalOp::Unreachable => {}
            LegalOp::Trap => require(o.imm() < BRK_DIV_ZERO, "trap code in reserved range")?,
            LegalOp::Add
            | LegalOp::Sub
            | LegalOp::Mul
            | LegalOp::Neg
            | LegalOp::And
            | LegalOp::Or
            | LegalOp::Xor
            | LegalOp::Not
            | LegalOp::Shl
            | LegalOp::Lshr
            | LegalOp::Ashr
            | LegalOp::Udiv
            | LegalOp::Sdiv
            | LegalOp::Urem
            | LegalOp::Srem
            | LegalOp::UaddSat
            | LegalOp::UsubSat
            | LegalOp::SaddSat
            | LegalOp::SsubSat => {
                if !is_misel_int(res_ty) && vector_alu(op, res_ty).is_none() {
                    return Err(refuse(Some(inst), "integer op on unsupported type"));
                }
            }
            LegalOp::Umulhi
            | LegalOp::Smulhi
            | LegalOp::Rotl
            | LegalOp::Rotr
            | LegalOp::Clz
            | LegalOp::Ctz
            | LegalOp::Popcnt
            | LegalOp::Bswap
            | LegalOp::Bitrev
            | LegalOp::Umin
            | LegalOp::Umax
            | LegalOp::Smin
            | LegalOp::Smax => {
                if !is_gpr_int(res_ty)
                    && vector_alu(op, res_ty).is_none()
                    && !(res_ty == Ty::I128
                        && matches!(op, Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Rotl | Op::Rotr))
                {
                    return Err(refuse(Some(inst), "integer op on unsupported type"));
                }
            }
            LegalOp::UaddOverflow
            | LegalOp::UsubOverflow
            | LegalOp::SaddOverflow
            | LegalOp::SsubOverflow
            | LegalOp::UmulOverflow
            | LegalOp::SmulOverflow => {
                let a = o.value();
                let b = o.value();
                let op_ty = view.ty(a);
                if !is_gpr_int(op_ty)
                    || view.ty(b) != op_ty
                    || view.members(res_ty) != [op_ty.0, Ty::I1.0]
                {
                    return Err(refuse(Some(inst), "overflow op on unsupported type"));
                }
            }
            LegalOp::Project => {
                let src = o.value();
                let field = o.imm();
                let src_op = view.op(src.index());
                let is_ovf = matches!(
                    src_op,
                    Op::UaddOverflow
                        | Op::UsubOverflow
                        | Op::SaddOverflow
                        | Op::SsubOverflow
                        | Op::UmulOverflow
                        | Op::SmulOverflow
                        | Op::Cmpxchg
                );
                let is_call = matches!(
                    src_op,
                    Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect
                );
                let field_ok = if is_ovf {
                    field <= 1
                } else if is_call {
                    to_idx(field) < view.members(view.ty(src)).len()
                } else {
                    false
                };
                if !field_ok || !(is_supported_scalar(res_ty) || (is_call && conversion_vector_kind(res_ty).is_some())) {
                    return Err(refuse(Some(inst), "project of unsupported source or field"));
                }
            }
            LegalOp::DataAddr => {
                require(res_ty == Ty::PTR, "non-ptr data_addr")?;
                let Some(ref_rec) = view.refs.get(o.reference().index()) else {
                    return Err(refuse(Some(inst), "data_addr ref out of bounds"));
                };
                match RefKind::from_word(ref_rec.kind) {
                    Some(RefKind::Static) => check_name(Outside::Static(ref_rec.place), None)?,
                    Some(RefKind::Vtable) => check_name(Outside::Vtable(ref_rec.place), Some("C name for vtable"))?,
                    Some(RefKind::Data) => {
                        let row = ref_rec.place;
                        let Some(&data) = view.datas.get(to_idx(row)) else {
                            return Err(refuse(Some(inst), "missing data row"));
                        };
                        if data.align > u32::from(MOST_PART_ALIGN) {
                            return Err(refuse(Some(inst), "data align > 4 KiB"));
                        }
                        for p in view.data_positions_of(DataId(row)) {
                            if blaze_lir::PositionField::from_word(p.field).is_none() {
                                return Err(refuse(Some(inst), "unknown data position field"));
                            }
                            let end = u64::from(p.offset).saturating_add(4);
                            if end > u64::from(data.bytes_len) {
                                return Err(refuse(Some(inst), "data position past row end"));
                            }
                        }
                        for r in view.data_relocs_of(DataId(row)) {
                            let Some(target) = view.refs.get(RefId(r.target).index()).copied() else {
                                return Err(refuse(Some(inst), "data reloc target out of bounds"));
                            };
                            match RefKind::from_word(target.kind) {
                                Some(RefKind::Static) => check_name(Outside::Static(target.place), None)?,
                                Some(RefKind::Vtable) => {
                                    check_name(Outside::Vtable(target.place), Some("C name for vtable in data"))?;
                                }
                                Some(RefKind::Func) => check_name(Outside::Func(target.place), None)?,
                                Some(RefKind::Data) => {}
                                Some(RefKind::Tls) | None => {
                                    return Err(refuse(Some(inst), "tls reloc in data"));
                                }
                            }
                            if r.offset % 8 != 0
                                || u64::from(r.offset).saturating_add(8) > u64::from(data.bytes_len)
                            {
                                return Err(refuse(Some(inst), "invalid data reloc offset"));
                            }
                        }
                    }
                    Some(RefKind::Func | RefKind::Tls) | None => {
                        return Err(refuse(Some(inst), "unsupported data_addr kind"));
                    }
                }
            }
            LegalOp::FuncAddr | LegalOp::TlsAddr => {
                let tls = op == Op::TlsAddr;
                let (bad_ty, bad_ref) = if tls {
                    ("non-ptr tls_addr", "tls_addr ref out of bounds")
                } else {
                    ("non-ptr func_addr", "func_addr ref out of bounds")
                };
                require(res_ty == Ty::PTR, bad_ty)?;
                let Some(target) = view.refs.get(o.reference().index()) else {
                    return Err(refuse(Some(inst), bad_ref));
                };
                let kind = RefKind::from_word(target.kind);
                if tls {
                    require(machine.os != Os::Device, "indexed TLS requires a host thread pointer")?;
                    require(kind == Some(RefKind::Tls), "non-tls tls_addr")?;
                    check_name(Outside::TlsDesc, None)?;
                    check_name(Outside::Tls(target.place), Some("C name for indexed TLS slot"))?;
                    check_name(Outside::TlsGetter, None)?;
                } else {
                    require(kind == Some(RefKind::Func), "non-func func_addr")?;
                    check_name(Outside::Func(target.place), None)?;
                }
            }
            LegalOp::AtomicLoad => {
                let ptr = o.value();
                if view.ty(ptr) != Ty::PTR || !is_scalar_int_or_ptr(res_ty) {
                    return Err(refuse(Some(inst), "unsupported atomic_load type"));
                }
            }
            LegalOp::AtomicStore => {
                let val = o.value();
                let ptr = o.value();
                if view.ty(ptr) != Ty::PTR || !is_scalar_int_or_ptr(view.ty(val)) {
                    return Err(refuse(Some(inst), "unsupported atomic_store type"));
                }
            }
            LegalOp::AtomicRmw => {
                let _kind = o.rmw();
                let ptr = o.value();
                let val = o.value();
                if view.ty(ptr) != Ty::PTR || !is_scalar_int_or_ptr(res_ty) || view.ty(val) != res_ty {
                    return Err(refuse(Some(inst), "unsupported atomic_rmw type"));
                }
            }
            LegalOp::Cmpxchg => {
                let ptr = o.value();
                let exp = o.value();
                let new_v = o.value();
                let val_ty = view.ty(exp);
                if view.ty(ptr) != Ty::PTR
                    || !is_scalar_int_or_ptr(val_ty)
                    || view.ty(new_v) != val_ty
                    || view.members(res_ty) != [val_ty.0, Ty::I1.0]
                {
                    return Err(refuse(Some(inst), "unsupported cmpxchg"));
                }
            }
            LegalOp::Fence => {}
            LegalOp::TargetIntrinsic => {
                let intr_id = o.intrinsic();
                let args = o.values();
                let name = view.intrinsic_name(intr_id);
                let crc32_ok = crc32_intrinsic_spec(name).is_some_and(|(_, size, needs_flag)| {
                    (!needs_flag || has_crc32)
                        && args.len() == 2
                        && res_ty == Ty::I32
                        && args.iter().next().is_some_and(|a0| view.ty(a0) == Ty::I32)
                        && args.iter().nth(1).is_some_and(|a1| {
                            let dt = view.ty(a1);
                            match size {
                                0 => dt == Ty::I32 || dt == Ty::I8,
                                1 => dt == Ty::I32 || dt == Ty::I16,
                                2 => dt == Ty::I32,
                                _ => dt == Ty::I64,
                            }
                        })
                });
                let sha256_ok = sha256_intrinsic_spec(name).is_some_and(|(kind, needs_flag)| {
                    let arity = if kind == Sha256Intrinsic::Su0 { 2 } else { 3 };
                    (!needs_flag || has_sha2)
                        && args.len() == arity
                        && matches!(splat_kind_for_ty(res_ty), Some(SplatKind::Int { elem_size: 2 }))
                        && args
                            .iter()
                            .all(|a| matches!(splat_kind_for_ty(view.ty(a)), Some(SplatKind::Int { elem_size: 2 })))
                });
                let sme2_gemm_ok = sme2_gemm_stub(name).is_some() && args.len() == 7 && res_ty == Ty::NONE;
                let sme2_epilogue_scale_ok = args.iter().nth(4).is_some_and(|scale| {
                    let st = view.ty(scale);
                    st == Ty::F32 || is_scalar_int_or_ptr(st)
                });
                let sme2_epilogue_ok = res_ty == Ty::NONE
                    && sme2_epilogue_scale_ok
                    && ((name == b"blaze.sme2.epilogue_f32"
                        && (args.len() == 5
                            || (args.len() == 6
                                && args
                                    .iter()
                                    .nth(5)
                                    .and_then(|v| view_iconst_u64(view, v))
                                    .is_some())))
                        || (name == b"blaze.sme2.epilogue_f32_relu" && args.len() == 5));
                let sme2_ok = sme2_gemm_ok || sme2_epilogue_ok;
                let vec_kind = splat_kind_for_ty(res_ty);
                let neon_ok = neon_intrinsic(name).is_some_and(|intrinsic| {
                    let byte_lanes = matches!(vec_kind, Some(SplatKind::Int { elem_size: 0 }));
                    match intrinsic {
                        NeonIntrinsic::Tbl16 => byte_lanes && args.len() == 2,
                        NeonIntrinsic::Tbl64 => byte_lanes && args.len() == 5,
                        NeonIntrinsic::UnpackI4Lo | NeonIntrinsic::UnpackU4Lo | NeonIntrinsic::UnpackHi(..) => {
                            byte_lanes && args.len() == 1
                        }
                        NeonIntrinsic::Dot(_) => {
                            machine.features & Machine::DOTPROD != 0
                                && matches!(vec_kind, Some(SplatKind::Int { elem_size: 2 }))
                                && args.len() == 3
                        }
                        NeonIntrinsic::Narrow(_) => {
                            matches!(vec_kind, Some(SplatKind::Int { elem_size: 1 })) && args.len() == 1
                        }
                        NeonIntrinsic::Widen(_) => {
                            matches!(vec_kind, Some(SplatKind::Float { elem_size: 2 })) && args.len() == 1
                        }
                    }
                });
                let ok = (name == b"blaze.prefetch.r1"
                    && args.len() == 1
                    && res_ty == Ty::NONE
                    && args.iter().next().is_some_and(|ptr| view.ty(ptr) == Ty::PTR))
                    || crc32_ok
                    || sha256_ok
                    || sme2_ok
                    || neon_ok;
                require(ok, "unsupported target_intrinsic")?;
            }
            LegalOp::Switch => require(is_misel_int(view.ty(o.value())), "switch on unsupported scrutinee type")?,
            LegalOp::Icmp => {
                let _cond = o.int_cond();
                let a = o.value();
                let a_ty = view.ty(a);
                let scalar_ok = res_ty == Ty::I1 && (is_scalar_int_or_ptr(a_ty) || a_ty == Ty::I128);
                let vec_ok = mask_size(res_ty).is_some()
                    && matches!(conversion_vector_kind(a_ty), Some(SplatKind::Int { .. }))
                    && res_ty.lanes() == a_ty.lanes();
                require(scalar_ok || vec_ok, "icmp on unsupported type")?;
            }
            LegalOp::Fcmp => {
                let _cond = o.float_cond();
                let a = o.value();
                let ty = view.ty(a);
                let scalar = res_ty == Ty::I1 && is_scalar_fp(ty);
                let vector = mask_size(res_ty).is_some() && res_ty.lanes() == ty.lanes()
                    && matches!(conversion_vector_kind(ty), Some(SplatKind::Float { .. }));
                require(scalar || vector, "fcmp on unsupported type")?;
            }
            LegalOp::Select => {
                let cond = o.value();
                let cond_ty = view.ty(cond);
                let scalar_ok = cond_ty == Ty::I1 && is_supported_value_ty(res_ty);
                let vec_ok = mask_size(cond_ty).is_some()
                    && conversion_vector_kind(res_ty).is_some()
                    && cond_ty.lanes() == res_ty.lanes();
                require(scalar_ok || vec_ok, "select on unsupported type")?;
            }
            LegalOp::Splat => {
                let a = o.value();
                if conversion_vector_kind(res_ty).is_none() || view.ty(a) != res_ty.lane() {
                    return Err(refuse(Some(inst), "splat on unsupported vector type"));
                }
            }
            LegalOp::Bitmask => {
                let a = o.value();
                let src_ty = view.ty(a);
                let ok = supports_bitmask(src_ty, res_ty);
                require(ok, "bitmask on unsupported vector mask or result type")?;
            }
            LegalOp::Vconst => require(
                vec_constant_bytes(res_ty, o.constant()).is_some(), "invalid vector constant",
            )?,
            LegalOp::Fcopysign => require(
                is_scalar_fp(res_ty) || matches!(conversion_vector_kind(res_ty), Some(SplatKind::Float { .. })),
                "invalid copysign type",
            )?,
            LegalOp::ReduceAdd | LegalOp::ReduceMul | LegalOp::ReduceAnd | LegalOp::ReduceOr | LegalOp::ReduceXor
            | LegalOp::ReduceUmin | LegalOp::ReduceUmax | LegalOp::ReduceSmin | LegalOp::ReduceSmax => {
                let ty = view.ty(o.value());
                require(
                    matches!(conversion_vector_kind(ty), Some(SplatKind::Int { .. }))
                        && res_ty == ty.lane() && is_gpr_int(res_ty) && res_ty != Ty::I1,
                    "invalid integer reduction lanes",
                )?;
            }
            LegalOp::ReduceFadd | LegalOp::ReduceFmul | LegalOp::ReduceFmin | LegalOp::ReduceFmax => {
                if matches!(op, Op::ReduceFadd | Op::ReduceFmul) {
                    require(view.ty(o.value()) == res_ty, "invalid reduction initializer")?;
                }
                let ty = view.ty(o.value());
                require(
                    matches!(conversion_vector_kind(ty), Some(SplatKind::Float { .. })) && res_ty == ty.lane(),
                    "invalid floating-point reduction lanes",
                )?;
            }
            LegalOp::Extract => {
                let a = o.value();
                let lane = o.imm();
                let src_ty = view.ty(a);
                let ok = conversion_vector_kind(src_ty).is_some()
                    && res_ty == src_ty.lane()
                    && lane < src_ty.lanes();
                require(ok, "vector extract on unsupported type or lane")?;
            }
            LegalOp::Insert => {
                let vec_v = o.value();
                let val_v = o.value();
                let lane = o.imm();
                let ok = conversion_vector_kind(res_ty).is_some()
                    && view.ty(vec_v) == res_ty
                    && view.ty(val_v) == res_ty.lane()
                    && lane < res_ty.lanes();
                require(ok, "vector insert on unsupported type or lane")?;
            }
            LegalOp::Shuffle => {
                let a = o.value();
                let b = o.value();
                let mask = o.mask();
                require(A64Shuffle::plan(view.ty(a), view.ty(b), res_ty, mask).is_some(),
                    "shuffle on unsupported vector type or mask")?;
            }
            LegalOp::Swizzle => {
                let a = o.value();
                let idx = o.value();
                let ok = is_vec128(res_ty)
                    && res_ty.lanes() == 16
                    && view.ty(a) == res_ty
                    && view.ty(idx) == res_ty;
                require(ok, "swizzle on unsupported vector type")?;
            }
            LegalOp::Conversion(_) => {
                plan_a64_conversion(op, view.ty(o.value()), res_ty, opts.preserve_all_cold)
                    .map_err(|why| refuse(Some(inst), why))?;
            }
            LegalOp::PtrAddr | LegalOp::Expose => require(
                view.ty(o.value()) == Ty::PTR && res_ty == Ty::I64,
                "ptr_addr/expose on unsupported type",
            )?,
            LegalOp::FromExposed => require(
                view.ty(o.value()) == Ty::I64 && res_ty == Ty::PTR,
                "from_exposed on unsupported type",
            )?,
            LegalOp::PtrWithAddr => {
                let p = o.value();
                let a = o.value();
                require(
                    view.ty(p) == Ty::PTR && view.ty(a) == Ty::I64 && res_ty == Ty::PTR,
                    "ptr_with_addr on unsupported type",
                )?;
            }
            LegalOp::PtrAdd => {
                let p = o.value();
                let off = o.value();
                require(view.ty(p) == Ty::PTR && is_gpr_int(view.ty(off)), "ptr_add on unsupported type")?;
            }
            LegalOp::SlotAddr => require(o.slot().index() < view.slots.len(), "slot_addr out of bounds")?,
            LegalOp::Load => require(
                view.ty(o.value()) == Ty::PTR && memory_access_ty(res_ty).is_some(),
                "load of unsupported type",
            )?,
            LegalOp::Store => {
                let val = o.value();
                let ptr = o.value();
                let val_ty = view.ty(val);
                require(view.ty(ptr) == Ty::PTR && memory_access_ty(val_ty).is_some(), "store of unsupported type")?;
            }
            LegalOp::Memcpy | LegalOp::Memmove | LegalOp::Memset => {
                let dst = o.value();
                let src_or_byte = o.value();
                let len = o.value();
                if view.ty(dst) != Ty::PTR || !is_gpr_int(view.ty(len)) {
                    return Err(refuse(Some(inst), "bulk memop on unsupported type"));
                }
                if op == Op::Memset {
                    if view.ty(src_or_byte) != Ty::I8 {
                        return Err(refuse(Some(inst), "memset byte is not i8"));
                    }
                } else if view.ty(src_or_byte) != Ty::PTR {
                    return Err(refuse(Some(inst), "memcpy/memmove src is not ptr"));
                }
            }
            LegalOp::Memcmp => {
                let a = o.value();
                let b = o.value();
                let len = o.value();
                if view.ty(a) != Ty::PTR
                    || view.ty(b) != Ty::PTR
                    || !is_gpr_int(view.ty(len))
                    || res_ty != Ty::I32
                {
                    return Err(refuse(Some(inst), "memcmp on unsupported type"));
                }
            }
            LegalOp::Fadd
            | LegalOp::Fsub
            | LegalOp::Fmul
            | LegalOp::Fdiv
            | LegalOp::Frem
            | LegalOp::Fneg
            | LegalOp::Fabs
            | LegalOp::Sqrt
            | LegalOp::Floor
            | LegalOp::Ceil
            | LegalOp::Ftrunc
            | LegalOp::Nearest
            | LegalOp::Fround
            | LegalOp::FminNum
            | LegalOp::FmaxNum
            | LegalOp::Fminimum
            | LegalOp::Fmaximum
            | LegalOp::Fma
            | LegalOp::Fmuladd => {
                if !is_scalar_fp(res_ty) && vector_alu(op, res_ty).is_none() {
                    return Err(refuse(Some(inst), "float op on unsupported type"));
                }
            }
            LegalOp::Br => require(view.ty(o.value()) == Ty::I1, "br condition is not i1")?,
            LegalOp::Return => require(o.values().len() == fn_sig.rets.len(), "return arity mismatch")?,
            LegalOp::Call | LegalOp::CallIndirect | LegalOp::Invoke | LegalOp::InvokeIndirect
            | LegalOp::TailCall | LegalOp::TailCallIndirect => {
                let indirect = matches!(op, Op::CallIndirect | Op::InvokeIndirect | Op::TailCallIndirect);
                let invoke = matches!(op, Op::Invoke | Op::InvokeIndirect);
                let tail = matches!(op, Op::TailCall | Op::TailCallIndirect);
                let callee = if indirect {
                    CallCallee::Indirect(o.value())
                } else {
                    CallCallee::Direct(o.reference())
                };
                let sig_id = o.sig();
                let unwind = if invoke {
                    let _ = o.block();
                    Some(o.block())
                } else {
                    None
                };
                let args = o.values();
                if tail && (opts.preserve_all_cold || opts.internal_fast
                    || (!indirect && is_internal_fast_call(opts.internal_fast_calls, inst)))
                {
                    return Err(refuse(Some(inst), if indirect {
                        "tail_call_indirect with non-C ABI mode"
                    } else {
                        "tail_call with non-C ABI mode"
                    }));
                }

                // Only a direct, non-tail call can use InternalFast.
                let call_fast = match callee {
                    CallCallee::Direct(id) => {
                        let (bad_ref, bad_kind) = if tail {
                            ("tail_call ref out of bounds", "tail_call target is not RefKind::Func")
                        } else if invoke {
                            ("invoke ref out of bounds", "invoke target is not RefKind::Func")
                        } else {
                            ("call ref out of bounds", "call target is not RefKind::Func")
                        };
                        let Some(target) = view.refs.get(id.index()) else {
                            return Err(refuse(Some(inst), bad_ref));
                        };
                        require(RefKind::from_word(target.kind) == Some(RefKind::Func), bad_kind)?;
                        let fast = !tail && is_internal_fast_call(opts.internal_fast_calls, inst);
                        let c_error = if !fast {
                            None
                        } else if invoke {
                            Some("InternalFast on extern C invoke")
                        } else {
                            Some("InternalFast on extern C call")
                        };
                        check_name(Outside::Func(target.place), c_error)?;
                        fast
                    }
                    CallCallee::Indirect(ptr) => {
                        require(view.ty(ptr) == Ty::PTR, if tail {
                            "tail_call_indirect target is not ptr"
                        } else if invoke {
                            "invoke_indirect target is not ptr"
                        } else {
                            "call_indirect target is not ptr"
                        })?;
                        false
                    }
                };
                if let Some(block) = unwind {
                    require(view.block_kind(block).is_landing(), if indirect {
                        "invoke_indirect unwind target is not a landing block"
                    } else {
                        "invoke unwind target is not a landing block"
                    })?;
                }
                let (bad_sig, bad_count) = match (tail, invoke, indirect) {
                    (true, _, false) => ("tail_call signature out of bounds", "tail_call argument count mismatch"),
                    (true, _, true) => ("tail_call_indirect signature out of bounds", "tail_call_indirect argument count mismatch"),
                    (false, true, false) => ("invoke signature out of bounds", "invoke argument count mismatch"),
                    (false, true, true) => ("invoke_indirect signature out of bounds", "invoke_indirect argument count mismatch"),
                    (false, false, false) => ("call signature out of bounds", "call argument count mismatch"),
                    (false, false, true) => ("call_indirect signature out of bounds", "call_indirect argument count mismatch"),
                };
                let Some(&sig_rec) = view.sigs.get(sig_id.index()) else {
                    return Err(refuse(Some(inst), bad_sig));
                };
                let sig = view.sig(sig_id);
                let site = if tail { SigSite::TailCall } else { SigSite::Call };
                let variadic = (sig_rec.bits & SigRec::VARIADIC) != 0;
                require(args.len() == sig.params.len() || (variadic && args.len() > sig.params.len()), bad_count)?;
                let carry = check_sig_c_abi(
                    view, sig_rec, sig.params, sig.rets, machine.os, 16, call_fast, site, Some(inst),
                )?;
                require(opts.sfi.is_none() || !carry, "BlazeResult across SFI boundary")?;
                // check_sig_c_abi rejects variadic tail calls.
                if variadic {
                    let _ = plan_variadic_args(view, sig.params, args, machine, inst)?;
                }
                if tail {
                    let bad_ret = if indirect {
                        "tail_call_indirect return signature mismatch"
                    } else {
                        "tail_call return signature mismatch"
                    };
                    let rets_match = carry == entry_carry && sig.rets.len() == fn_sig.rets.len()
                        && sig.rets.iter().zip(fn_sig.rets.iter())
                            .all(|(a, b)| a.ty == b.ty && a.kind == b.kind && a.ext == b.ext);
                    require(rets_match, bad_ret)?;
                }
            }
            LegalOp::Resume => require(view.ty(o.value()) == Ty::PTR, "resume operand is not ptr")?,
            LegalOp::DynAlloca => {
                let size = o.value();
                let align = o.value();
                require(
                    res_ty == Ty::PTR && view.ty(size) == Ty::I64 && view.ty(align) == Ty::I64,
                    "dyn_alloca operand/result type",
                )?;
            }
            LegalOp::StackSave => require(res_ty == Ty::PTR, "stack_save result is not ptr")?,
            LegalOp::StackRestore => require(view.ty(o.value()) == Ty::PTR, "stack_restore operand is not ptr")?,
            LegalOp::Asm | LegalOp::AsmBr | LegalOp::FrameAddress | LegalOp::ReturnAddress
            | LegalOp::StackPointer | LegalOp::NonCpu(_) => {
                return Err(refuse(Some(inst), op.name()));
            }
        }
    }

    Ok(())
}

// -----------------------------------------------------------------------------
// Stage 2: Target Table, Pre-Analysis & Pattern Recognition
// -----------------------------------------------------------------------------

/// Deduplicated external target & C-name table built during selection.
pub(super) struct TargetTable<'a> {
    pub(super) targets: ScratchVecGuard<'a, Target>,
    pub(super) names: ScratchVecGuard<'a, (Symbol, u32, u32)>,
    pub(super) text: ScratchVecGuard<'a, u8>,
}

impl<'a> TargetTable<'a> {
    pub(super) fn new(alloc: Alloc<'a>) -> Self {
        Self {
            targets: guard_scratch(blaze_own::cap::Vec::new(), alloc),
            names: guard_scratch(blaze_own::cap::Vec::new(), alloc),
            text: guard_scratch(blaze_own::cap::Vec::new(), alloc),
        }
    }

    pub(super) fn intern_target(&mut self, target: Target) -> Result<u32, TierError> {
        for (i, &existing) in self.targets.as_slice().iter().enumerate() {
            if existing == target {
                return u32_of(i).ok_or(TierError::TooLarge { tier: TIER, what: "targets" });
            }
        }
        let idx = u32_of(self.targets.len())
            .ok_or(TierError::TooLarge { tier: TIER, what: "targets" })?;
        with alloc = self.targets.allocator() { self.targets.0.push(target); }
        Ok(idx)
    }

    pub(super) fn intern_c_name(&mut self, c_name: &str) -> Result<u32, TierError> {
        self.intern_c_name_in_space(c_name, Space::Outside)
    }

    fn intern_c_name_in_space(&mut self, c_name: &str, space: Space) -> Result<u32, TierError> {
        let sym = Symbol::of_name(c_name);
        let mut have_name = false;
        for &(existing_sym, _, _) in self.names.as_slice().iter() {
            if existing_sym == sym {
                have_name = true;
                break;
            }
        }
        if !have_name {
            let start = u32_of(self.text.len())
                .ok_or(TierError::TooLarge { tier: TIER, what: "outside name text" })?;
            let len = u32_of(c_name.len())
                .ok_or(TierError::TooLarge { tier: TIER, what: "outside name text" })?;
            with alloc = self.text.allocator() {
                self.text.0.extend_from_slice(c_name.as_bytes());
                self.names.0.push((sym, start, len));
            }
        }
        self.intern_target(Target { space, symbol: sym })
    }

    pub(super) fn intern_outside(
        &mut self,
        of: Outside,
        space: Space,
        allow_c_name: bool,
        names: &dyn Names,
        inst: usize,
    ) -> Result<u32, TierError> {
        let Some(named) = names.name(of) else {
            return Err(TierError::NoName { tier: TIER, of });
        };
        match named {
            Named::Symbol(sym) => self.intern_target(Target { space, symbol: sym }),
            Named::C(c_name) => {
                if !allow_c_name {
                    return Err(refuse(Some(inst), "C name for non-func/static"));
                }
                self.intern_c_name_in_space(c_name, Space::Outside)
            }
            Named::WeakC(_) if matches!(of, Outside::TlsDesc | Outside::TlsGetter) => {
                Err(refuse(Some(inst), "weak indexed TLS runtime symbol"))
            }
            Named::WeakC(c_name) => {
                if !allow_c_name {
                    return Err(refuse(Some(inst), "C name for non-func/static"));
                }
                self.intern_c_name_in_space(c_name, Space::WeakOutside)
            }
        }
    }

    pub(super) fn intern_outside_func(&mut self, place: u32, names: &dyn Names) -> Result<u32, TierError> {
        let outside = Outside::Func(place);
        let Some(named) = names.name(outside) else {
            return Err(TierError::NoName { tier: TIER, of: outside });
        };
        match named {
            Named::Symbol(sym) => self.intern_target(Target { space: Space::Func, symbol: sym }),
            Named::C(c_name) => self.intern_c_name_in_space(c_name, Space::Outside),
            Named::WeakC(c_name) => self.intern_c_name_in_space(c_name, Space::WeakOutside),
        }
    }
}

/// Accumulated read-only data (`relro`), internal pointer words, and source-position slots.
pub(super) struct RelroData<'a> {
    pub(super) relro: ScratchVecGuard<'a, u8>,
    pub(super) relro_align: u8,
    pub(super) words: ScratchVecGuard<'a, Word>,
    pub(super) position_slots: ScratchVecGuard<'a, PositionRow>,
}

impl<'a> RelroData<'a> {
    pub(super) fn new(alloc: Alloc<'a>) -> Self {
        Self {
            relro: guard_scratch(blaze_own::cap::Vec::new(), alloc),
            relro_align: 0,
            words: guard_scratch(blaze_own::cap::Vec::new(), alloc),
            position_slots: guard_scratch(blaze_own::cap::Vec::new(), alloc),
        }
    }
}

/// Matched single-block instruction-selection pattern for one LIR instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SelPattern {
    None,
    /// Widening operations use NONE_U32 when no accumulator was folded.
    Mull { a: u32, b: u32, acc: u32, signed: bool, high: bool },
    Addlp { src: u32, acc: u32, signed: bool, exclusive: bool },
    DotOnes { src: u32, acc: u32, signed: bool },
    /// `Add(acc, Mul(a, b))` -> `MOp::Madd`.
    Madd { a: u32, b: u32, acc: u32 },
    /// `Sub(acc, Mul(a, b))` -> `MOp::Msub`.
    Msub { a: u32, b: u32, acc: u32 },
    /// `Fadd(CONTRACT, acc, Fmul(CONTRACT, a, b))` -> `FpAluOp::Madd`.
    Fmadd { a: u32, b: u32, acc: u32 },
    /// `Fsub(CONTRACT, acc, Fmul(CONTRACT, a, b))` -> `FpAluOp::Msub`.
    Fmsub { a: u32, b: u32, acc: u32 },
    /// `Add/Sub/And/Or/Xor(lhs, Shl/Lshr/Ashr(rhs, k))` -> shifted-register op.
    ShiftedBin { lhs: u32, rhs: u32, shift: MShift },
    /// `Add/Sub(lhs, Zext/Sext(rhs))` -> `AddExt`/`SubExt`.
    ExtAddSub { lhs: u32, rhs: u32, ext: MExt },
    /// `And/Or/Xor(lhs, Not(rhs))` -> `LogicalReg { invert_rm: true }`.
    LogicalNot { lhs: u32, rhs: u32 },
    /// `And(Lshr(x, s), (1<<w)-1)` -> single `Ubfm`.
    Ubfx { x: u32, immr: u8, imms: u8 },
    /// `Or(And(dst, !mask), And(src, mask))` -> `Bfxil { lsb: 0, width }`.
    Bfxil { dst: u32, src: u32, width: u8 },
    /// `Load`/`Store` with folded `SlotAddr` (`[SP, #off]`).
    MemSp { off: i32 },
    /// `Load`/`Store` with folded `PtrAdd(base, const_off)`.
    MemBaseOff { base: u32, off: i32 },
    /// `Load`/`Store` with folded `PtrAdd(base, Shl(idx, shift))` or `PtrAdd(base, idx)`.
    MemScaledIdx { base: u32, idx: u32, shift: u8 },
    /// `Load`/`Store` with folded `PtrAdd(base, Shl(Zext(i32->i64, idx), shift))` or `PtrAdd(base, Zext(i32->i64, idx))`.
    MemUxtwIdx { base: u32, idx: u32, shift: u8 },
    /// `Icmp(Eq | Ne, And(x, mask_const), 0)` with folded single-use `And` -> `Tbz`/`Tbnz` or `TstImm`.
    IcmpTstImm { x: u32, mask_val: u32 },
}

/// Extracts `(offset, MemSize)` for an `Op::Load` or `Op::Store` instruction.
#[inline]
fn load_store_off_size(view: &View<'_>, inst: usize) -> Option<(i32, MemSize)> {
    let op = view.op(inst);
    let mut o = view.operands(inst);
    let (off, mem_ty) = if op == Op::Load {
        let _ptr = o.value();
        (o.offset(), ty_at(view, inst))
    } else if op == Op::Store {
        let val = o.value();
        let _ptr = o.value();
        (o.offset(), view.ty(val))
    } else {
        return None;
    };
    let size = mem_size_for_ty(memory_access_ty(mem_ty)?)?;
    Some((off, size))
}

/// Zero-`as` check whether `off` fits AArch64 `AddrMode::BaseOff` for `size`.
#[inline]
pub(super) fn fits_base_off_checked(off: i64, size: MemSize) -> Option<i32> {
    let off32 = i32::try_from(off).ok()?;
    let bytes = i32_of(size.byte_size())?;
    let scaled_ok = off32 >= 0 && (off32 % bytes) == 0 && (off32 / bytes) <= 4095;
    let unscaled_ok = (-256..=255).contains(&off32);
    if scaled_ok || unscaled_ok { Some(off32) } else { None }
}

/// Checks if `val` fits AArch64 `AddImm` / `SubImm` (`imm12` optionally shifted left by 12).
#[inline]
pub(super) fn encode_add_sub_imm12(val: u64) -> Option<(u16, bool)> {
    if val <= 0xfff {
        u16::try_from(val).ok().map(|v| (v, false))
    } else if (val & 0xfff) == 0 && (val >> 12) <= 0xfff {
        u16::try_from(val >> 12).ok().map(|v| (v, true))
    } else {
        None
    }
}

/// Put a lone constant on the right for immediate compares and zero branches.
#[inline]
fn canonical_icmp(
    cond: IntCond,
    a: Value,
    b: Value,
    constants: &[Option<u64>],
) -> (IntCond, Value, Value, Option<u64>) {
    let rhs = at(constants, b.index(), None);
    if rhs.is_none() {
        if let Some(lhs) = at(constants, a.index(), None) {
            return (cond.swap(), b, a, Some(lhs));
        }
    }
    (cond, a, b, rhs)
}

/// For commutative operations, accept exactly one constant on either side.
#[inline]
fn single_const_operand(a: Value, b: Value, constants: &[Option<u64>]) -> Option<(Value, Value, u64)> {
    match (at(constants, a.index(), None), at(constants, b.index(), None)) {
        (Some(c), None) => Some((b, a, c)),
        (None, Some(c)) => Some((a, b, c)),
        (None, None) | (Some(_), Some(_)) => None,
    }
}

/// Single step of shift-amount mask/cast peeling for hardware-masked AArch64 shifts (`ShiftVar`).
/// Peels:
/// - `Op::And(a, b)` / `Op::And(b, a)` where one operand is a constant `m` with `(m & mask) == mask`
///   and the other is non-constant (on integer width `>= 8` bits).
/// - `Op::Trunc` / `Op::Zext` whose source and destination integer widths are `>= 8` bits.
fn peel_shift_mask_step(
    view: &View<'_>,
    const_u64: &[Option<u64>],
    idx: usize,
    mask: u64,
) -> Option<usize> {
    if idx >= view.len() {
        return None;
    }
    let dst_bits = int_bits(ty_at(view, idx));
    if dst_bits < 8 {
        return None;
    }
    let op = view.op(idx);
    if op == Op::And {
        let mut o = view.operands(idx);
        let (x, _, m) = single_const_operand(o.value(), o.value(), const_u64)?;
        return ((m & mask) == mask).then_some(x.index());
    }
    if matches!(op, Op::Trunc | Op::Zext) {
        let src = view.operands(idx).value();
        let Ok(ConversionPlan { shape: ConversionShape::Scalar, .. }) =
            ConversionPlan::plan_op(op, view.ty(src), ty_at(view, idx)) else { return None };
        return (int_bits(view.ty(src)) >= 8).then_some(src.index());
    }
    None
}

/// Peels redundant shift-amount masks (`And(_, m)` with `(m & mask) == mask`) and width-preserving
/// `Trunc`/`Zext` (`src_bits >= 8`) in a bounded non-recursive loop (`<= 4` steps).
fn peel_shift_mask(
    view: &View<'_>,
    const_u64: &[Option<u64>],
    rhs: usize,
    mask: u64,
) -> usize {
    let mut cur = rhs;
    for _ in 0..4 {
        let Some(next) = peel_shift_mask_step(view, const_u64, cur, mask) else {
            break;
        };
        cur = next;
    }
    cur
}

/// Single step of same-block boolean condition peeling for `Op::Br` / `Op::Select`.
/// Returns `(inner_idx, inverted, optional_middle_zext_idx)`.
fn peel_bool_cond_step(
    view: &View<'_>,
    const_u64: &[Option<u64>],
    inst_block: &[u32],
    idx: usize,
    cur_b: u32,
) -> Option<(usize, bool, Option<usize>)> {
    if idx >= view.len() || inst_block.get(idx).copied() != Some(cur_b) {
        return None;
    }
    let op = view.op(idx);
    if matches!(op, Op::Freeze | Op::Not) {
        let x = view.operands(idx).value();
        return (view.ty(x) == Ty::I1 && at(const_u64, x.index(), None).is_none())
            .then_some((x.index(), op == Op::Not, None));
    }
    if op == Op::Xor && ty_at(view, idx) == Ty::I1 {
        let mut o = view.operands(idx);
        let (other, _, c) = single_const_operand(o.value(), o.value(), const_u64)?;
        return Some((other.index(), c & 1 == 1, None));
    }
    if op != Op::Icmp {
        return None;
    }
    let mut o = view.operands(idx);
    let ic = o.int_cond();
    if !matches!(ic, IntCond::Eq | IntCond::Ne) {
        return None;
    }
    let (a, _, c_raw) = single_const_operand(o.value(), o.value(), const_u64)?;
    let ai = a.index();
    let cmp_bits = int_bits(view.ty(a));
    if cmp_bits == 0 {
        return None;
    }
    let c = c_raw & bit_mask(cmp_bits);
    if c != 0 && c != 1 {
        return None;
    }
    let inv = (ic == IntCond::Eq) ^ (c == 1);
    if view.ty(a) == Ty::I1 {
        return Some((ai, inv, None));
    }
    if view.op(ai) == Op::Zext && inst_block.get(ai).copied() == Some(cur_b) {
        let inner = view.operands(ai).value();
        let Ok(ConversionPlan { shape: ConversionShape::Scalar, clean: InputClean::Zero { bits: 1 }, .. }) =
            ConversionPlan::plan_op(Op::Zext, view.ty(inner), view.ty(a)) else { return None };
        if const_u64.get(inner.index()).copied().flatten().is_none() {
            return Some((inner.index(), inv, Some(ai)));
        }
    }
    None
}

/// Peels up to 4 same-block boolean wrapper steps from `cond`, returning `(inner, inverted)`.
fn peel_bool_cond(
    view: &View<'_>,
    const_u64: &[Option<u64>],
    inst_block: &[u32],
    cond: Value,
    cur_b: u32,
) -> (Value, bool) {
    let mut cur = cond.index();
    let mut inv = false;
    for _ in 0..4 {
        let Some((next, step_inv, _mid)) =
            peel_bool_cond_step(view, const_u64, inst_block, cur, cur_b)
        else {
            break;
        };
        cur = next;
        inv ^= step_inv;
    }
    (Value(u32_of(cur).unwrap_or(cond.0)), inv)
}

#[inline]
pub(super) const fn int_cond_to_mcond(c: IntCond) -> MCond {
    match c {
        IntCond::Eq => MCond::Eq,
        IntCond::Ne => MCond::Ne,
        IntCond::Ult => MCond::Lo,
        IntCond::Ule => MCond::Ls,
        IntCond::Ugt => MCond::Hi,
        IntCond::Uge => MCond::Hs,
        IntCond::Slt => MCond::Lt,
        IntCond::Sle => MCond::Le,
        IntCond::Sgt => MCond::Gt,
        IntCond::Sge => MCond::Ge,
    }
}

#[inline]
pub(super) const fn float_cond_to_mcond(c: FloatCond) -> Option<MCond> {
    match c {
        FloatCond::Oeq => Some(MCond::Eq),
        FloatCond::Une => Some(MCond::Ne),
        FloatCond::Olt => Some(MCond::Mi),
        FloatCond::Ole => Some(MCond::Ls),
        FloatCond::Ogt => Some(MCond::Gt),
        FloatCond::Oge => Some(MCond::Ge),
        FloatCond::Ord => Some(MCond::Vc),
        FloatCond::Uno => Some(MCond::Vs),
        FloatCond::Ult => Some(MCond::Lt),
        FloatCond::Ule => Some(MCond::Le),
        FloatCond::Ugt => Some(MCond::Hi),
        FloatCond::Uge => Some(MCond::Pl),
        FloatCond::False | FloatCond::True | FloatCond::One | FloatCond::Ueq => None,
    }
}

/// The clobbers of the direct call at `lir_inst`: its callee's summary from `table`, or for a
/// callee with none the bound every convention keeps within (`super::UNSUMMARISED_CALLEE_CLOBBERS`
/// says why that is not a guess at the callee's ABI).
pub(super) fn lookup_lir_call_clobbers(table: &[(u32, CallClobbers)], lir_inst: u32) -> CallClobbers {
    match table.binary_search_by_key(&lir_inst, |&(idx, _)| idx) {
        Ok(pos) => table.get(pos).map_or(super::UNSUMMARISED_CALLEE_CLOBBERS, |row| row.1),
        Err(_) => super::UNSUMMARISED_CALLEE_CLOBBERS,
    }
}

/// Converts a LIR block's `BlockLayout` frequency/cold/depth info into a `mra` block weight.
#[inline]
fn mra_weight_for_lir_block(layout: &BlockLayout<'_>, lir_b: usize) -> u32 {
    if layout.is_cold().get(lir_b).copied().unwrap_or(false) {
        return 1;
    }
    let depth = layout.loop_depth().get(lir_b).copied().unwrap_or(0);
    let freq = layout.block_freq().get(lir_b).copied().unwrap_or(1024);
    if depth > 0 {
        let scaled = freq >> 9;
        let clamped = scaled.clamp(8, 1_000_000);
        u32::try_from(clamped).unwrap_or(1_000_000)
    } else if layout.is_terminal_exit().get(lir_b).copied().unwrap_or(false) {
        1
    } else {
        2
    }
}

// -----------------------------------------------------------------------------
// Stage 3: Pure SSA `VReg` + `VFlag` + `ParallelCopy` Selector
// -----------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub(super) struct IncomingStackParam {
    pub(super) caller_off: u32,
    pub(super) size: MemSize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct LiveIntCmp {
    lhs: u32,
    rhs: u32,
    rhs_const: Option<u64>,
    bits: u32,
    signed_narrow: bool,
}

#[derive(Clone, Copy)]
struct LiveCmp {
    lir_cmp: u32,
    vflag: u32,
    cond: MCond,
    int_cmp: Option<LiveIntCmp>,
}

#[derive(Clone, Copy)]
pub(super) struct OsrHeaderSpec {
    lir_blk: u32,
    mblk: MBlock,
    live_start: u32,
    live_len: u32,
}

#[derive(Clone, Copy)]
struct DeferredOsrStore {
    cell_off: u32,
    src: MReg,
    ty: Ty,
}

#[derive(Clone, Copy)]
struct DeferredEdgeSplit {
    split_blk: MBlock,
    target_blk: MBlock,
    // Both flat buffers are consumed in split order, including empty ranges.
    copy_len: u16,
    osr_store_len: u16,
    emit_osr_poll: bool,
}

const _: () = assert!(core::mem::size_of::<DeferredEdgeSplit>() == 16);

#[derive(Clone, Copy)]
enum CallCallee {
    Direct(RefId),
    Indirect(Value),
}

struct SelectOut<'a> {
    mfunc: MFunc<'a>,
    /// Which LIR instruction each run of `mfunc`'s instructions was selected for, until a pass
    /// renumbers them.
    origin: LirOrigin<'a>,
    targets: TargetTable<'a>,
    relro: RelroData<'a>,
    trap_kinds: ScratchVecGuard<'a, (TrapKind, u32, Held)>,
    unwind_entries: ScratchVecGuard<'a, Option<(MBlock, blaze_code::unwind::Action)>>,
    block_weights: ScratchVecGuard<'a, u32>,
    incoming_stack_params: ScratchVecGuard<'a, IncomingStackParam>,
    slot_off: ScratchVecGuard<'a, u32>,
    osr_headers: ScratchVecGuard<'a, OsrHeaderSpec>,
    osr_live_keys: ScratchVecGuard<'a, u32>,
    osr_cell_off: ScratchVecGuard<'a, u32>,
    osr_poll_target: Option<u32>,
    spill_base_off: u32,
    most_slot_align: u32,
    has_calls: bool,
    has_landing_blocks: bool,
    has_dyn_alloca: bool,
    uses_fp: bool,
    ret_gpr_mask: u32,
    ret_fp_mask: u32,
}

/// Bit-packed per-LIR-instruction boolean flags for [`Selector`].
#[derive(Clone, Copy)]
struct SelInstFlags(u8);

impl SelInstFlags {
    const NONE: Self = Self(0);
    /// Whether producer emission is skipped (lazy const or folded into a consumer).
    const SKIP: u8 = 1 << 0;
    /// Whether `Icmp`/`Fcmp` has ALL uses as `Br`/`Select` in its own block.
    const CMP_ALL_FUSED: u8 = 1 << 1;
    /// Whether a `Ty::I128` instruction is represented as `Vec128` (`Q128`) rather than `i128_pair`.
    const I128_IS_Q128: u8 = 1 << 2;
    /// Whether `Op::Call` / `Op::CallIndirect` was promoted to an implicit tail call (`b` / `br`)
    /// by `release_opts::detect_tail_calls` (its immediately following `Op::Return` is `SKIP`ped).
    const IMPLICIT_TAIL_CALL: u8 = 1 << 3;

    #[inline]
    const fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }

    #[inline]
    fn set(&mut self, bit: u8) {
        self.0 |= bit;
    }
}

#[inline]
fn flag_at(flags: &[SelInstFlags], i: usize, bit: u8, default: bool) -> bool {
    flags.get(i).map_or(default, |f| f.has(bit))
}

#[inline]
fn set_flag(flags: &mut [SelInstFlags], i: usize, bit: u8) {
    if let Some(f) = flags.get_mut(i) {
        f.set(bit);
    }
}

blaze_own::soa! {
    unmanaged
    /// Per-LIR-instruction analysis & pattern-matching state (shared with [`match_patterns`]).
    #[derive(Clone, Copy)]
    struct InstSelRow, InstSelSoa, InstSelRef {
        inst_block: u32 => inst_blocks / inst_blocks_mut,
        const_u64: Option<u64> => const_u64s / const_u64s_mut,
        use_count: u32 => use_counts / use_counts_mut,
        flags: SelInstFlags => flags / flags_mut,
        pattern: SelPattern => patterns / patterns_mut,
    }
}

blaze_own::soa! {
    unmanaged
    /// The result type distinguishes i128 halves from overflow/cmpxchg value and flag.
    /// Only calls use a return offset and only Unreachable uses a trap ordinal.
    #[derive(Clone, Copy)]
    struct InstLowerRow, InstLowerSoa, InstLowerRef {
        val_vreg: u32 => val_vregs / val_vregs_mut,
        result_pair: (u32, u32) => result_pairs / result_pairs_mut,
        site_index: u32 => site_indices / site_indices_mut,
    }
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<SelPattern>() == 16);
const _: () = assert!(core::mem::size_of::<InstLowerRow>() == 16);

blaze_own::soa! {
    unmanaged
    /// Per-LIR-block entry `MBlock` and cleanup reachability flag.
    #[derive(Clone, Copy)]
    struct BlockSelRow, BlockSelSoa, BlockSelRef {
        mblock: MBlock => mblocks / mblocks_mut,
        is_cleanup: bool => is_cleanups / is_cleanups_mut,
    }
}

// -----------------------------------------------------------------------------
// Shared AArch64 Scalar Op-Lowering Primitives (Rule 30: one canonical home
// generic over `<S: MInstSink>` shared by `misel::Selector` (Opt `MFunc`) and
// `misel::emit_tpde_stream_a64` (zero-`MFunc` Fast `DirectEncodeSink`)).
// -----------------------------------------------------------------------------

fn scalar_gpr(wide: bool) -> VRegClass {
    if wide { VRegClass::Gpr64 } else { VRegClass::Gpr32 }
}

fn emit_plain<'a, S: MInstSink<'a>>(sink: &mut S, op: MOp) -> Result<(), S::Error> {
    sink.emit_inst(op, MInstFlags::NONE, &[])
}

/// Narrow results need a scratch register for the instruction before the final mask.
fn scalar_raw_dst<'a, S: MInstSink<'a>>(sink: &mut S, dst: VReg, bits: u32) -> MReg {
    MReg::V(if bits < 32 { sink.alloc_temp_vreg(VRegClass::Gpr32, 1) } else { dst })
}

/// Emits a fresh `VReg` holding integer constant `imm` (`wide` = 64-bit) with `REMATERIALIZABLE`
/// and exact expected use count `uses` for streaming sinks.
fn emit_materialize_int_const_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    imm: u64,
    wide: bool,
    uses: u32,
) -> Result<VReg, S::Error> {
    let cls = scalar_gpr(wide);
    let v = sink.alloc_temp_vreg(cls, uses);
    sink.emit_inst(MOp::MovImm { dst: MReg::V(v), imm, wide }, MInstFlags::REMATERIALIZABLE, &[])?;
    Ok(v)
}

/// Emits a fresh `VReg` holding integer constant `imm` (`wide` = 64-bit) with `REMATERIALIZABLE`.
pub(crate) fn emit_materialize_int_const(mfunc: &mut MFunc<'_>, imm: u64, wide: bool) -> VReg {
    let Ok(v) = emit_materialize_int_const_sink(&mut MFuncRefSink::new(mfunc), imm, wide, 1);
    v
}

/// Emits a fresh `VReg` holding float constant bits (`double` = f64).
pub(super) fn emit_materialize_fp_const(mfunc: &mut MFunc<'_>, bits: u64, double: bool) -> VReg {
    let cls = if double { VRegClass::Fp64 } else { VRegClass::Fp32 };
    let dst = mfunc.alloc_vreg(cls);
    let rn = if bits == 0 { MReg::XZR } else { MReg::V(emit_materialize_int_const(mfunc, bits, double)) };
    mfunc.push_inst(
        MOp::FpAlu { op: FpAluOp::MovFromGpr, dst: MReg::V(dst), rn, rm: None, ra: None, double },
        MInstFlags::NONE,
    );
    dst
}

/// Emits `dst = base + off` for any frame offset ([`super::FrameOffForm`]) into any [`MInstSink`].
fn emit_base_plus_off_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    base: MReg,
    dst: MReg,
    off: u32,
) -> Result<(), S::Error> {
    let form = super::FrameOffForm::of(off);
    let mid = match form {
        super::FrameOffForm::HighLow(..) => MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr64, 1)),
        super::FrameOffForm::Reg(_) => MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, 1)),
        super::FrameOffForm::Low(_) | super::FrameOffForm::High(_) => dst,
    };
    let (ops, len) = super::frame_off_ops(dst, base, off, mid, false);
    let flags = if base == MReg::SP && !form.needs_mid() { MInstFlags::REMATERIALIZABLE } else { MInstFlags::NONE };
    for &op in ops.iter().take(len) {
        sink.emit_inst(op, flags, &[])?;
    }
    Ok(())
}

/// Emits `dst = SP + off` for any frame offset ([`super::FrameOffForm`]) into any [`MInstSink`].
fn emit_sp_plus_off_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: MReg,
    off: u32,
) -> Result<(), S::Error> {
    emit_base_plus_off_sink(sink, MReg::SP, dst, off)
}

/// Emits `dst = base + off` for any frame offset ([`super::FrameOffForm`]).
pub(super) fn emit_base_plus_off_raw(mfunc: &mut MFunc<'_>, base: MReg, dst: MReg, off: u32) {
    let Ok(()) = emit_base_plus_off_sink(&mut MFuncRefSink::new(mfunc), base, dst, off);
}

/// Emits `dst = SP + off` for any frame offset ([`super::FrameOffForm`]): one `AddImm`
/// (marked `REMATERIALIZABLE`) when it encodes, else two instructions through a fresh vreg.
pub(super) fn emit_sp_plus_off_raw(mfunc: &mut MFunc<'_>, dst: MReg, off: u32) {
    emit_base_plus_off_raw(mfunc, MReg::SP, dst, off);
}

/// Emits `dst = base + off` (signed 64-bit byte offset) into any [`MInstSink`].
fn emit_ptr_add_const_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: MReg,
    base: MReg,
    off: i64,
) -> Result<(), S::Error> {
    if base == MReg::SP {
        if let Ok(frame_off) = u32::try_from(off) {
            return emit_sp_plus_off_sink(sink, dst, frame_off);
        }
        let sp_copy = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr64, 1));
        emit_sp_plus_off_sink(sink, sp_copy, 0)?;
        return emit_ptr_add_const_sink(sink, dst, sp_copy, off);
    }
    if off == 0 {
        return emit_plain(sink, MOp::Mov { dst, src: base, wide: true });
    }
    if let Some((imm12, shift12)) = encode_add_sub_imm12(off.unsigned_abs()) {
        let op = if off > 0 {
            MOp::AddImm { dst, rn: base, imm12, shift12, wide: true, sets_flags: false }
        } else {
            MOp::SubImm { dst, rn: base, imm12, shift12, wide: true, sets_flags: false }
        };
        return emit_plain(sink, op);
    }
    let rm = MReg::V(emit_materialize_int_const_sink(sink, off.cast_unsigned(), true, 1)?);
    emit_plain(sink, MOp::AddReg { dst, rn: base, rm, shift: None, wide: true, sets_flags: false })
}

/// Emits `dst = base + off` (signed 64-bit byte offset), choosing `AddImm`/`SubImm` when small.
pub(super) fn emit_ptr_add_const_raw(mfunc: &mut MFunc<'_>, dst: MReg, base: MReg, off: i64) {
    let Ok(()) = emit_ptr_add_const_sink(&mut MFuncRefSink::new(mfunc), dst, base, off);
}

/// Masks `src` to low `bits` (`1`, `8`, or `16`), writing into `dst` (32-bit zero-extended).
fn emit_narrow_mask_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: MReg,
    src: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    if bits < 32 {
        let imms = u8_of(bits - 1).unwrap_or(7);
        emit_plain(sink, MOp::Ubfm { dst, rn: src, immr: 0, imms, wide: false })?;
    }
    Ok(())
}

/// Masks `src` to low `bits` (`1`, `8`, or `16`), writing into `dst` (32-bit zero-extended).
pub(crate) fn emit_narrow_mask_raw(mfunc: &mut MFunc<'_>, dst: MReg, src: MReg, bits: u32) {
    let Ok(()) = emit_narrow_mask_sink(&mut MFuncRefSink::new(mfunc), dst, src, bits);
}

/// Sign-extends `src` from `from_bits` (`1`, `8`, `16`, or `32`) into a fresh `VReg` of `wide`
/// with exact expected use count `uses`.
fn emit_sign_extend_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    src: MReg,
    from_bits: u32,
    wide: bool,
    uses: u32,
) -> Result<MReg, S::Error> {
    let target_bits = if wide { 64 } else { 32 };
    if from_bits >= target_bits {
        return Ok(src);
    }
    let cls = scalar_gpr(wide);
    let tmp = sink.alloc_temp_vreg(cls, uses);
    let imms = u8_of(from_bits - 1).unwrap_or(7);
    emit_plain(sink, MOp::Sbfm { dst: MReg::V(tmp), rn: src, immr: 0, imms, wide })?;
    Ok(MReg::V(tmp))
}

/// Sign-extends `src` from `from_bits` (`1`, `8`, `16`, or `32`) into a fresh `VReg` of `wide`.
pub(super) fn emit_sign_extend_raw(mfunc: &mut MFunc<'_>, src: MReg, from_bits: u32, wide: bool) -> MReg {
    let Ok(r) = emit_sign_extend_sink(&mut MFuncRefSink::new(mfunc), src, from_bits, wide, 1);
    r
}

/// Narrow SSA integers already satisfy Zext. Widen signed arguments and returns
/// only at the ABI boundary, leaving the original value available to other uses.
fn emit_abi_value_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    src: MReg,
    param: &ParamRec,
) -> Result<MReg, S::Error> {
    let bits = int_bits(Ty(param.ty));
    if bits != 0 && Ext::from_byte(param.ext) == Some(Ext::Sext) {
        emit_sign_extend_sink(sink, src, bits, true, 1)
    } else {
        Ok(src)
    }
}

pub(super) fn emit_abi_value_raw(mfunc: &mut MFunc<'_>, src: MReg, param: &ParamRec) -> MReg {
    let Ok(value) = emit_abi_value_sink(&mut MFuncRefSink::new(mfunc), src, param);
    value
}

fn emit_signed_pair<'a, S: MInstSink<'a>>(
    sink: &mut S,
    a: MReg,
    b: MReg,
    bits: u32,
    wide: bool,
) -> Result<(MReg, MReg), S::Error> {
    let lhs = emit_sign_extend_sink(sink, a, bits, wide, 1)?;
    let rhs = emit_sign_extend_sink(sink, b, bits, wide, 1)?;
    Ok((lhs, rhs))
}

/// Sign-extends `src` from `from_bits` to `to_bits`, maintaining zero-extended upper bits for
/// narrow destination types (`to_bits < 32`).
fn emit_scalar_sext_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    src: MReg,
    from_bits: u32,
    to_bits: u32,
) -> Result<(), S::Error> {
    let imms = u8_of(from_bits - 1).unwrap_or(7);
    emit_signed_extract(sink, dst, src, 0, imms, to_bits)
}

fn emit_signed_extract<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    rn: MReg,
    immr: u8,
    imms: u8,
    bits: u32,
) -> Result<(), S::Error> {
    let raw = scalar_raw_dst(sink, dst, bits);
    emit_plain(sink, MOp::Sbfm { dst: raw, rn, immr, imms, wide: bits == 64 })?;
    emit_narrow_mask_sink(sink, MReg::V(dst), raw, bits)
}

/// Computes `[SP + off]` `AddrMode` for a stack store/load of `size`, materializing base if far.
fn emit_addr_sp_off_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    off: u32,
    size: MemSize,
) -> Result<AddrMode, S::Error> {
    emit_addr_base_off_sink(sink, MReg::SP, i64::from(off), size)
}

/// Computes `[SP + off]` `AddrMode` for a stack store/load of `size`, materializing base if far.
pub(super) fn emit_addr_sp_off_raw(mfunc: &mut MFunc<'_>, off: u32, size: MemSize) -> AddrMode {
    let Ok(addr) = emit_addr_sp_off_sink(&mut MFuncRefSink::new(mfunc), off, size);
    addr
}

/// Computes `[base + off]` `AddrMode` for `size`, materializing `base + off` if out of range.
fn emit_addr_base_off_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    base: MReg,
    off: i64,
    size: MemSize,
) -> Result<AddrMode, S::Error> {
    if let Some(off_i32) = fits_base_off_checked(off, size) {
        Ok(AddrMode::BaseOff { base, off: off_i32 })
    } else {
        let tmp = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
        emit_ptr_add_const_sink(sink, MReg::V(tmp), base, off)?;
        Ok(AddrMode::BaseOff { base: MReg::V(tmp), off: 0 })
    }
}

/// Computes `[base + off]` `AddrMode` for `size`, materializing `base + off` if out of range.
pub(super) fn emit_addr_base_off_raw(mfunc: &mut MFunc<'_>, base: MReg, off: i64, size: MemSize) -> AddrMode {
    let Ok(addr) = emit_addr_base_off_sink(&mut MFuncRefSink::new(mfunc), base, off, size);
    addr
}

/// All GOT references use the same pinned pair. Calls load back into the page register.
fn emit_got_load_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    base: MReg,
    dst: MReg,
    target: u32,
) -> Result<(), S::Error> {
    sink.emit_inst(
        MOp::Adrp { dst: base },
        MInstFlags::PINNED,
        &[MNoteKind::Reloc { kind: RelocKind::GotPage21, target, addend: 0 }],
    )?;
    sink.emit_inst(
        MOp::Ldr { dst, addr: AddrMode::BaseOff { base, off: 0 }, size: MemSize::X64, signed: false },
        MInstFlags::MEM_READ.union(MInstFlags::PINNED),
        &[MNoteKind::Reloc { kind: RelocKind::GotPageOff12, target, addend: 0 }],
    )
}

/// Emits an adjacent `PINNED` GOT address-load pair (`adrp x17` + `ldr dst, [x17, #0]`).
pub(super) fn emit_got_load_addr_raw(mfunc: &mut MFunc<'_>, dst: VReg, target: u32) {
    let Ok(()) = emit_got_load_sink(&mut MFuncRefSink::new(mfunc), MReg::p(PReg::X17), MReg::V(dst), target);
}

/// Emits an adjacent `PINNED` `OWN_RELRO` address pair (`adrp x17` + `add dst, x17, #lo12`).
pub(super) fn emit_relro_addr_raw(mfunc: &mut MFunc<'_>, dst: VReg, relro_off: u32) {
    let Ok(()) = emit_relro_addr_sink(&mut MFuncRefSink::new(mfunc), dst, relro_off);
}

fn emit_relro_addr_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    relro_off: u32,
) -> Result<(), S::Error> {
    let addend = i64::from(relro_off);
    sink.emit_inst(
        MOp::Adrp { dst: MReg::p(PReg::X17) },
        MInstFlags::PINNED,
        &[MNoteKind::Reloc { kind: RelocKind::Page21, target: OWN_RELRO, addend }],
    )?;
    sink.emit_inst(
        MOp::AddLo12 { dst: MReg::V(dst), rn: MReg::p(PReg::X17) },
        MInstFlags::PINNED,
        &[MNoteKind::Reloc { kind: RelocKind::PageOff12 { scale: 0 }, target: OWN_RELRO, addend }],
    )
}

/// Emits a direct call sequence (`DirectBl` or `GotSlot`) to `target_id` with `clobbers` into
/// any [`MInstSink`].
fn emit_direct_call_site_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    call_mode: CallMode,
    target_id: u32,
    clobbers: CallClobbers,
) -> Result<(), S::Error> {
    let clobber_note = MNoteKind::CallClobbers { mask: clobbers.clobbered.0 };
    match call_mode {
        CallMode::DirectBl => sink.emit_inst(
            MOp::Bl,
            MInstFlags::CALL.union(MInstFlags::PINNED),
            &[MNoteKind::Reloc { kind: RelocKind::Branch26, target: target_id, addend: 0 }, clobber_note],
        ),
        CallMode::GotSlot => {
            let target = MReg::p(PReg::X16);
            emit_got_load_sink(sink, target, target, target_id)?;
            sink.emit_inst(
                MOp::Blr { target },
                MInstFlags::CALL.union(MInstFlags::PINNED),
                &[clobber_note],
            )
        }
    }
}

/// Emits a direct call sequence (`DirectBl` or `GotSlot`) to `target_id` with `clobbers`.
pub(super) fn emit_direct_call_site_raw(
    mfunc: &mut MFunc<'_>,
    call_mode: CallMode,
    target_id: u32,
    clobbers: CallClobbers,
) -> MInst {
    let mut sink = MFuncRefSink::new(mfunc);
    let Ok(()) = emit_direct_call_site_sink(&mut sink, call_mode, target_id, clobbers);
    sink.last_inst.unwrap_or(MInst(0))
}

fn emit_selector_call_site_raw(
    mfunc: &mut MFunc<'_>,
    sfi: Option<super::SfiEmitConfig>,
    call_mode: CallMode,
    target_id: u32,
    clobbers: CallClobbers,
) -> MInst {
    if let Some(sfi) = sfi {
        // Lean-4-verified AArch64 hostcall trampoline: `ldr x16, [x23, #(slot * 8)]; blr x16`.
        let slot_off = i32::try_from((target_id & 0xfff).saturating_mul(8)).unwrap_or(0);
        let _ = mfunc.push_inst(
            MOp::Ldr {
                dst: MReg::p(PReg::X16),
                addr: AddrMode::BaseOff { base: MReg::gpr(sfi.hostcall_reg), off: slot_off },
                size: MemSize::X64,
                signed: false,
            },
            MInstFlags::MEM_READ.union(MInstFlags::PINNED),
        );
        let call_mi = mfunc.push_inst(
            MOp::Blr { target: MReg::p(PReg::X16) },
            MInstFlags::CALL.union(MInstFlags::PINNED),
        );
        mfunc.attach_note(call_mi, MNoteKind::CallClobbers { mask: clobbers.clobbered.0 });
        return call_mi;
    }
    emit_direct_call_site_raw(mfunc, call_mode, target_id, clobbers)
}

/// Emits the terminating branch after its argument parallel copy. X9 survives frame teardown,
/// which can use X16 for large stack adjustments.
pub(super) fn emit_tail_call_site_raw(
    mfunc: &mut MFunc<'_>,
    call_mode: CallMode,
    direct_target: Option<u32>,
    clobbers: CallClobbers,
) {
    let flags = MInstFlags::TERMINATOR.union(MInstFlags::CALL).union(MInstFlags::PINNED);
    let target_reg = MReg::p(PReg::X9);
    let branch = match (direct_target, call_mode) {
        (Some(target), CallMode::DirectBl) => {
            let branch = mfunc.push_inst(MOp::BExt, flags);
            mfunc.attach_note(branch, MNoteKind::Reloc { kind: RelocKind::Branch26, target, addend: 0 });
            branch
        }
        (Some(target), CallMode::GotSlot) => {
            let Ok(()) = emit_got_load_sink(&mut MFuncRefSink::new(mfunc), target_reg, target_reg, target);
            mfunc.push_inst(MOp::Br { target: target_reg }, flags)
        }
        (None, _) => mfunc.push_inst(MOp::Br { target: target_reg }, flags),
    };
    mfunc.attach_note(branch, MNoteKind::CallClobbers { mask: clobbers.clobbered.0 });
}

/// Wrapping arithmetic can reverse the operation for a negated immediate. Flag users
/// must encode the original value instead so carry and overflow keep their meaning.
fn scalar_add_sub_imm(c: u64, bits: u32, is_sub: bool) -> Option<((u16, bool), bool)> {
    let mask = bit_mask(bits);
    let masked = c & mask;
    if let Some(imm) = encode_add_sub_imm12(masked) {
        return Some((imm, is_sub));
    }
    let neg = 0u64.wrapping_sub(masked) & mask;
    Some((encode_add_sub_imm12(neg)?, !is_sub))
}

fn scalar_add_sub_op(
    dst: MReg,
    (rn, rm): (MReg, MReg),
    imm: Option<(u16, bool)>,
    wide: bool,
    is_sub: bool,
    sets_flags: bool,
) -> MOp {
    match (is_sub, imm) {
        (true, Some((imm12, shift12))) => MOp::SubImm { dst, rn, imm12, shift12, wide, sets_flags },
        (false, Some((imm12, shift12))) => MOp::AddImm { dst, rn, imm12, shift12, wide, sets_flags },
        (true, None) => MOp::SubReg { dst, rn, rm, shift: None, wide, sets_flags },
        (false, None) => MOp::AddReg { dst, rn, rm, shift: None, wide, sets_flags },
    }
}

/// Shared scalar integer `Add`/`Sub` (with optional RHS immediate `imm12` / negated `imm12`
/// and narrow-width zero-extension mask) over any [`MInstSink`].
fn emit_scalar_add_sub_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    lhs: MReg,
    rhs: MReg,
    rhs_const: Option<u64>,
    bits: u32,
    is_sub: bool,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    let raw = scalar_raw_dst(sink, dst, bits);
    let (imm, subtract) = match rhs_const.and_then(|c| scalar_add_sub_imm(c, bits, is_sub)) {
        Some((encoded, sub)) => (Some(encoded), sub),
        None => (None, is_sub),
    };
    emit_plain(sink, scalar_add_sub_op(raw, (lhs, rhs), imm, wide, subtract, false))?;
    emit_narrow_mask_sink(sink, MReg::V(dst), raw, bits)
}

/// Shared scalar integer `Add`/`Sub` (with optional RHS immediate `imm12` / negated `imm12`
/// and narrow-width zero-extension mask).
pub(super) fn emit_scalar_add_sub_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    lhs: MReg,
    rhs: MReg,
    rhs_const: Option<u64>,
    bits: u32,
    is_sub: bool,
) {
    let Ok(()) = emit_scalar_add_sub_sink(
        &mut MFuncRefSink::new(mfunc),
        dst,
        lhs,
        rhs,
        rhs_const,
        bits,
        is_sub,
    );
}

/// Shared scalar integer `Mul` (with narrow-width zero-extension mask) over any [`MInstSink`].
fn emit_scalar_mul_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    lhs: MReg,
    rhs: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    let raw = scalar_raw_dst(sink, dst, bits);
    emit_plain(sink, MOp::Mul { dst: raw, rn: lhs, rm: rhs, wide: bits == 64 })?;
    emit_narrow_mask_sink(sink, MReg::V(dst), raw, bits)
}

/// Shared scalar integer `Mul` (with narrow-width zero-extension mask).
pub(super) fn emit_scalar_mul_raw(mfunc: &mut MFunc<'_>, dst: VReg, lhs: MReg, rhs: MReg, bits: u32) {
    let Ok(()) = emit_scalar_mul_sink(&mut MFuncRefSink::new(mfunc), dst, lhs, rhs, bits);
}

/// Shared scalar integer `Umulhi`/`Smulhi` over any [`MInstSink`].
fn emit_scalar_umulhi_smulhi_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    signed: bool,
    ar_raw: MReg,
    br_raw: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    if bits == 64 {
        let mop = if signed {
            MOp::Smulh { dst: MReg::V(dst), rn: ar_raw, rm: br_raw }
        } else {
            MOp::Umulh { dst: MReg::V(dst), rn: ar_raw, rm: br_raw }
        };
        emit_plain(sink, mop)
    } else if bits == 1 {
        sink.emit_inst(
            MOp::MovImm { dst: MReg::V(dst), imm: 0, wide: false },
            MInstFlags::REMATERIALIZABLE,
            &[],
        )
    } else {
        let (ar, br) = if signed {
            emit_signed_pair(sink, ar_raw, br_raw, bits, true)?
        } else {
            (ar_raw, br_raw)
        };
        let prod = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
        emit_plain(sink, MOp::Mul { dst: MReg::V(prod), rn: ar, rm: br, wide: true })?;
        let immr = u8_of(bits).unwrap_or(32);
        let imms = u8_of(bits * 2 - 1).unwrap_or(63);
        emit_plain(sink, MOp::Ubfm { dst: MReg::V(dst), rn: MReg::V(prod), immr, imms, wide: true })
    }
}

/// Shared scalar integer `Umulhi`/`Smulhi` (with narrow-width sign/zero extension).
pub(super) fn emit_scalar_umulhi_smulhi_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    signed: bool,
    lhs: MReg,
    rhs: MReg,
    bits: u32,
) {
    let Ok(()) = emit_scalar_umulhi_smulhi_sink(&mut MFuncRefSink::new(mfunc), dst, signed, lhs, rhs, bits);
}

/// Shared scalar integer `Neg` (`0 - src` with narrow-width mask) over any [`MInstSink`].
fn emit_scalar_neg_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    src: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    emit_scalar_add_sub_sink(sink, dst, MReg::XZR, src, None, bits, true)
}

/// Shared scalar integer `Neg` (`0 - src` with narrow-width mask).
pub(super) fn emit_scalar_neg_raw(mfunc: &mut MFunc<'_>, dst: VReg, src: MReg, bits: u32) {
    let Ok(()) = emit_scalar_neg_sink(&mut MFuncRefSink::new(mfunc), dst, src, bits);
}

/// Shared scalar integer `Not` (bitwise complement, keeping `I1`/`I8`/`I16` zero-extended) over
/// any [`MInstSink`].
fn emit_scalar_not_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    src: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    if bits == 1 {
        emit_plain(sink, MOp::LogicalImm { dst: MReg::V(dst), rn: src, imm: 1, kind: LogicalKind::Eor, wide: false })
    } else {
        let raw = scalar_raw_dst(sink, dst, bits);
        emit_plain(sink, MOp::Mvn { dst: raw, rm: src, shift: None, wide })?;
        emit_narrow_mask_sink(sink, MReg::V(dst), raw, bits)
    }
}

/// Shared scalar integer `Not` (bitwise complement, keeping `I1`/`I8`/`I16` zero-extended).
pub(super) fn emit_scalar_not_raw(mfunc: &mut MFunc<'_>, dst: VReg, src: MReg, bits: u32) {
    let Ok(()) = emit_scalar_not_sink(&mut MFuncRefSink::new(mfunc), dst, src, bits);
}

/// Shared scalar bitwise logical (`And`/`Or`/`Xor`) with `Ubfm` / `LogicalImm` fast paths over
/// any [`MInstSink`].
fn emit_scalar_logical_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    kind: LogicalKind,
    lhs: MReg,
    rhs: MReg,
    rhs_const: Option<u64>,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    if let Some(c) = rhs_const {
        let masked = c & bit_mask(bits);
        if kind == LogicalKind::And {
            if masked == 0 {
                return sink.emit_inst(
                    MOp::MovImm { dst: MReg::V(dst), imm: 0, wide },
                    MInstFlags::REMATERIALIZABLE,
                    &[],
                );
            }
            if masked == 0xff || masked == 0xffff || (wide && masked == 0xffff_ffff) {
                let imms: u8 = if masked == 0xff { 7 } else if masked == 0xffff { 15 } else { 31 };
                return emit_plain(sink, MOp::Ubfm { dst: MReg::V(dst), rn: lhs, immr: 0, imms, wide: false });
            }
        }
        let enc_w = if wide { 64 } else { 32 };
        if enc::logical_imm(masked, enc_w).is_some() {
            return emit_plain(sink, MOp::LogicalImm { dst: MReg::V(dst), rn: lhs, imm: masked, kind, wide });
        }
    }
    sink.emit_inst(
        MOp::LogicalReg {
            dst: MReg::V(dst),
            rn: lhs,
            rm: rhs,
            shift: None,
            invert_rm: false,
            kind,
            wide,
        },
        MInstFlags::NONE,
        &[],
    )
}

/// Shared scalar bitwise logical (`And`/`Or`/`Xor`) with `Ubfm` / `LogicalImm` fast paths.
pub(super) fn emit_scalar_logical_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    kind: LogicalKind,
    lhs: MReg,
    rhs: MReg,
    rhs_const: Option<u64>,
    bits: u32,
) {
    let Ok(()) = emit_scalar_logical_sink(
        &mut MFuncRefSink::new(mfunc),
        dst,
        kind,
        lhs,
        rhs,
        rhs_const,
        bits,
    );
}

/// Shared constant scalar shift (`Shl`/`Lshr`/`Ashr`) via single `Ubfm`/`Sbfm` over any
/// [`MInstSink`].
fn emit_scalar_shift_const_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    op: Op,
    lhs: MReg,
    amt: u32,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    let (immr, imms) = if op == Op::Shl {
        let reg_w = if wide { 64 } else { 32 };
        (u8_of((reg_w - amt) & (reg_w - 1)).unwrap_or(0), u8_of((bits - 1) - amt).unwrap_or(0))
    } else {
        (u8_of(amt).unwrap_or(0), u8_of(bits - 1).unwrap_or(31))
    };
    if matches!(op, Op::Shl | Op::Lshr) {
        emit_plain(sink, MOp::Ubfm { dst: MReg::V(dst), rn: lhs, immr, imms, wide })
    } else {
        emit_signed_extract(sink, dst, lhs, immr, imms, bits)
    }
}

/// Shared constant scalar shift (`Shl`/`Lshr`/`Ashr`) via single `Ubfm`/`Sbfm`.
pub(super) fn emit_scalar_shift_const_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    op: Op,
    lhs: MReg,
    amt: u32,
    bits: u32,
) {
    let Ok(()) = emit_scalar_shift_const_sink(&mut MFuncRefSink::new(mfunc), dst, op, lhs, amt, bits);
}

/// Shared variable scalar shift (`Shl`/`Lshr`/`Ashr`), keeping narrow `I8`/`I16` masked over any
/// [`MInstSink`].
fn emit_scalar_shift_var_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    op: Op,
    lhs: MReg,
    rhs: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    let br = if bits < 32 { emit_masked_shift_count(sink, rhs, bits, 1)? } else { rhs };
    let ar = if op == Op::Ashr && bits < 32 {
        emit_sign_extend_sink(sink, lhs, bits, false, 1)?
    } else {
        lhs
    };
    let kind = if op == Op::Shl {
        ShiftKind::Lsl
    } else if op == Op::Lshr {
        ShiftKind::Lsr
    } else {
        ShiftKind::Asr
    };
    let needs_mask = bits < 32 && matches!(op, Op::Shl | Op::Ashr);
    let raw = if needs_mask { sink.alloc_temp_vreg(VRegClass::Gpr32, 1) } else { dst };
    emit_plain(sink, MOp::ShiftVar { dst: MReg::V(raw), rn: ar, rm: br, kind, wide })?;
    if needs_mask {
        emit_narrow_mask_sink(sink, MReg::V(dst), MReg::V(raw), bits)?;
    }
    Ok(())
}

fn emit_masked_shift_count<'a, S: MInstSink<'a>>(
    sink: &mut S,
    rn: MReg,
    bits: u32,
    uses: u32,
) -> Result<MReg, S::Error> {
    let dst = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, uses));
    let imm = u64::from(bits - 1);
    emit_plain(sink, MOp::LogicalImm { dst, rn, imm, kind: LogicalKind::And, wide: false })?;
    Ok(dst)
}

/// Shared variable scalar shift (`Shl`/`Lshr`/`Ashr`), keeping narrow `I8`/`I16` masked.
pub(super) fn emit_scalar_shift_var_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    op: Op,
    lhs: MReg,
    rhs: MReg,
    bits: u32,
) {
    let Ok(()) = emit_scalar_shift_var_sink(&mut MFuncRefSink::new(mfunc), dst, op, lhs, rhs, bits);
}

/// Shared constant scalar rotate (`rotr_k` in `1..bits`) over any [`MInstSink`].
fn emit_scalar_rotate_const_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    ar: MReg,
    rotr_k: u32,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    // Both 32/64-bit `Extr(ar, ar)` and narrow `Ubfm(lo) + Ubfm(hi)` read `ar` twice.
    sink.note_extra_uses(ar, 1);
    if bits == 32 || bits == 64 {
        let lsb = u8_of(rotr_k).unwrap_or(0);
        emit_plain(sink, MOp::Extr { dst: MReg::V(dst), rn: ar, rm: ar, lsb, wide })
    } else {
        let lo = sink.alloc_temp_vreg(VRegClass::Gpr32, 1);
        sink.emit_inst(
            MOp::Ubfm {
                dst: MReg::V(lo),
                rn: ar,
                immr: u8_of(rotr_k).unwrap_or(0),
                imms: u8_of(bits - 1).unwrap_or(7),
                wide: false,
            },
            MInstFlags::NONE,
            &[],
        )?;
        let shl_k = bits - rotr_k;
        let hi = sink.alloc_temp_vreg(VRegClass::Gpr32, 1);
        sink.emit_inst(
            MOp::Ubfm {
                dst: MReg::V(hi),
                rn: ar,
                immr: u8_of(32 - shl_k).unwrap_or(0),
                imms: u8_of((bits - 1) - shl_k).unwrap_or(0),
                wide: false,
            },
            MInstFlags::NONE,
            &[],
        )?;
        emit_scalar_logical_sink(sink, dst, LogicalKind::Orr, MReg::V(lo), MReg::V(hi), None, 32)
    }
}

/// Shared variable scalar rotate (`Rotl`/`Rotr`) over any [`MInstSink`].
fn emit_scalar_rotate_var_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    op: Op,
    ar: MReg,
    br: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    if bits == 32 || bits == 64 {
        let amt = if op == Op::Rotl {
            let neg = sink.alloc_temp_vreg(scalar_gpr(wide), 1);
            emit_scalar_neg_sink(sink, neg, br, bits)?;
            MReg::V(neg)
        } else {
            br
        };
        emit_plain(sink, MOp::ShiftVar { dst: MReg::V(dst), rn: ar, rm: amt, kind: ShiftKind::Ror, wide })
    } else {
        let masked = emit_masked_shift_count(sink, br, bits, 2)?;
        let w_const = emit_materialize_int_const_sink(sink, u64::from(bits), false, 1)?;
        let comp = sink.alloc_temp_vreg(VRegClass::Gpr32, 1);
        emit_scalar_add_sub_sink(sink, comp, MReg::V(w_const), masked, None, 32, true)?;
        sink.note_extra_uses(ar, 1);
        let p1 = sink.alloc_temp_vreg(VRegClass::Gpr32, 1);
        let p2 = sink.alloc_temp_vreg(VRegClass::Gpr32, 1);
        let (k1, k2) = if op == Op::Rotl {
            (ShiftKind::Lsl, ShiftKind::Lsr)
        } else {
            (ShiftKind::Lsr, ShiftKind::Lsl)
        };
        emit_plain(sink, MOp::ShiftVar { dst: MReg::V(p1), rn: ar, rm: masked, kind: k1, wide: false })?;
        emit_plain(sink, MOp::ShiftVar { dst: MReg::V(p2), rn: ar, rm: MReg::V(comp), kind: k2, wide: false })?;
        let comb = sink.alloc_temp_vreg(VRegClass::Gpr32, 1);
        emit_scalar_logical_sink(sink, comb, LogicalKind::Orr, MReg::V(p1), MReg::V(p2), None, 32)?;
        emit_narrow_mask_sink(sink, MReg::V(dst), MReg::V(comb), bits)
    }
}

/// Shared constant scalar rotate (`rotr_k` in `1..bits`).
pub(super) fn emit_scalar_rotate_const_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    ar: MReg,
    rotr_k: u32,
    bits: u32,
) {
    let Ok(()) = emit_scalar_rotate_const_sink(&mut MFuncRefSink::new(mfunc), dst, ar, rotr_k, bits);
}

/// Shared variable scalar rotate (`Rotl`/`Rotr`).
pub(crate) fn emit_scalar_rotate_var_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    op: Op,
    ar: MReg,
    br: MReg,
    bits: u32,
) {
    let Ok(()) = emit_scalar_rotate_var_sink(&mut MFuncRefSink::new(mfunc), dst, op, ar, br, bits);
}

/// Shared scalar integer `Clz`/`Ctz`/`Popcnt`/`Bswap`/`Bitrev` over any [`MInstSink`].
fn emit_scalar_bitop_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    op: Op,
    ar: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    if matches!(op, Op::Clz | Op::Ctz) {
        if bits == 1 {
            return emit_scalar_not_sink(sink, dst, ar, bits);
        }
        let rn = if op == Op::Ctz {
            let src = if bits < 32 {
                // The guard bit makes ctz(0) equal to the narrow width.
                let guarded = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, 1));
                emit_plain(sink, MOp::LogicalImm {
                    dst: guarded, rn: ar, imm: 1u64 << bits, kind: LogicalKind::Orr, wide: false,
                })?;
                guarded
            } else {
                ar
            };
            let rev = MReg::V(sink.alloc_temp_vreg(scalar_gpr(wide), 1));
            emit_plain(sink, MOp::Rbit { dst: rev, rn: src, wide })?;
            rev
        } else {
            ar
        };
        if op == Op::Clz && bits < 32 {
            let tmp = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, 1));
            emit_plain(sink, MOp::Clz { dst: tmp, rn, wide })?;
            return emit_plain(sink, MOp::SubImm {
                dst: MReg::V(dst), rn: tmp, imm12: u16_of(32 - bits).unwrap_or(24),
                shift12: false, wide: false, sets_flags: false,
            });
        }
        return emit_plain(sink, MOp::Clz { dst: MReg::V(dst), rn, wide });
    }
    if op == Op::Popcnt {
        let v30 = MReg::vec(30);
        let v30_mask = 1u32 << 30;
        // FMOV S,W clears the high lanes before CNT. ADDV B clears all but the result byte.
        sink.emit_inst(
            MOp::FpAlu { op: FpAluOp::MovFromGpr, dst: v30, rn: ar, rm: None, ra: None, double: wide },
            MInstFlags::PINNED,
            &[],
        )?;
        for word in [enc::cnt_8b(30, 30), enc::addv_8b(30, 30)] {
            sink.emit_inst(
                MOp::RawWord {
                    word,
                    defs_gpr: 0,
                    uses_gpr: 0,
                    defs_fp: v30_mask,
                    uses_fp: v30_mask,
                    writes_flags: false,
                    reads_flags: false,
                    is_mem_barrier: false,
                },
                MInstFlags::PINNED,
                &[],
            )?;
        }
        return sink.emit_inst(
            MOp::FpAlu { op: FpAluOp::MovToGpr, dst: MReg::V(dst), rn: v30, rm: None, ra: None, double: true },
            MInstFlags::PINNED,
            &[],
        );
    }

    let bytes = op == Op::Bswap;
    if bits == 1 || (bytes && bits <= 8) {
        return emit_plain(sink, MOp::Mov { dst: MReg::V(dst), src: ar, wide: false });
    }
    let extract = if bytes { bits == 16 } else { bits < 32 };
    let raw = MReg::V(if extract { sink.alloc_temp_vreg(VRegClass::Gpr32, 1) } else { dst });
    let reverse = if bytes {
        MOp::Rev { dst: raw, rn: ar, wide }
    } else {
        MOp::Rbit { dst: raw, rn: ar, wide }
    };
    emit_plain(sink, reverse)?;
    if extract {
        let immr = u8_of(32 - bits).unwrap_or(24);
        emit_plain(sink, MOp::Ubfm { dst: MReg::V(dst), rn: raw, immr, imms: 31, wide: false })?;
    }
    Ok(())
}

/// Shared scalar integer `Clz`/`Ctz`/`Popcnt`/`Bswap`/`Bitrev`.
pub(super) fn emit_scalar_bitop_raw(mfunc: &mut MFunc<'_>, dst: VReg, op: Op, ar: MReg, bits: u32) {
    let Ok(()) = emit_scalar_bitop_sink(&mut MFuncRefSink::new(mfunc), dst, op, ar, bits);
}

/// Shared scalar integer `Umin`/`Umax`/`Smin`/`Smax` over any [`MInstSink`].
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 minmax emitter shared by misel::Selector and DirectEncodeSink"
)]
fn emit_scalar_minmax_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    next_vflag: &mut u32,
    dst: VReg,
    op: Op,
    ar_raw: MReg,
    br_raw: MReg,
    bits: u32,
    has_cssc: bool,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    let (rn, rm, out) = (ar_raw, br_raw, MReg::V(dst));
    let (native, cond) = if op == Op::Umin {
        (MOp::Umin { dst: out, rn, rm, wide }, MCond::Lo)
    } else if op == Op::Umax {
        (MOp::Umax { dst: out, rn, rm, wide }, MCond::Hi)
    } else if op == Op::Smin {
        (MOp::Smin { dst: out, rn, rm, wide }, MCond::Lt)
    } else {
        (MOp::Smax { dst: out, rn, rm, wide }, MCond::Gt)
    };
    if has_cssc && (bits == 32 || bits == 64) {
        return emit_plain(sink, native);
    }
    // Non-CSSC reads each operand twice (comparison/sign extension and selection).
    sink.note_extra_uses(rn, 1);
    sink.note_extra_uses(rm, 1);
    let (cmp_a, cmp_b) = if matches!(op, Op::Smin | Op::Smax) && bits < 32 {
        emit_signed_pair(sink, rn, rm, bits, false)?
    } else {
        (rn, rm)
    };
    let vf = emit_scalar_flag_def(sink, next_vflag, MOp::CmpReg { rn: cmp_a, rm: cmp_b, shift: None, wide })?;
    emit_scalar_flag_use(sink, vf, MOp::Csel { dst: out, rn, rm, cond, wide })
}

/// Shared scalar integer `Umin`/`Umax`/`Smin`/`Smax`.
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 minmax emitter shared by misel::Selector and DirectEncodeSink"
)]
pub(super) fn emit_scalar_minmax_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    dst: VReg,
    op: Op,
    ar_raw: MReg,
    br_raw: MReg,
    bits: u32,
    has_cssc: bool,
) {
    let Ok(()) = emit_scalar_minmax_sink(
        &mut MFuncRefSink::new(mfunc),
        next_vflag,
        dst,
        op,
        ar_raw,
        br_raw,
        bits,
        has_cssc,
    );
}

fn emit_scalar_flag_def<'a, S: MInstSink<'a>>(
    sink: &mut S,
    next_vflag: &mut u32,
    op: MOp,
) -> Result<u32, S::Error> {
    let vf = *next_vflag;
    *next_vflag = next_vflag.saturating_add(1);
    emit_plain(sink, op)?;
    sink.set_vflag_def(vf);
    Ok(vf)
}

fn emit_scalar_flag_use<'a, S: MInstSink<'a>>(sink: &mut S, vf: u32, op: MOp) -> Result<(), S::Error> {
    emit_plain(sink, op)?;
    sink.set_vflag_use(vf);
    Ok(())
}

/// Clamp a 32-bit intermediate from saturating arithmetic or float conversion.
/// Each bound is read by both the comparison and its conditional select.
fn emit_unsigned_clamp<'a, S: MInstSink<'a>>(
    sink: &mut S,
    next_vflag: &mut u32,
    dst: VReg,
    raw: MReg,
    max: u64,
) -> Result<(), S::Error> {
    let bound = MReg::V(emit_materialize_int_const_sink(sink, max, false, 2)?);
    let cmp = MOp::CmpReg { rn: raw, rm: bound, shift: None, wide: false };
    let vf = emit_scalar_flag_def(sink, next_vflag, cmp)?;
    let select = MOp::Csel { dst: MReg::V(dst), rn: bound, rm: raw, cond: MCond::Hi, wide: false };
    emit_scalar_flag_use(sink, vf, select)
}

fn emit_signed_clamp<'a, S: MInstSink<'a>>(
    sink: &mut S,
    next_vflag: &mut u32,
    dst: VReg,
    raw: MReg,
    bits: u32,
) -> Result<(), S::Error> {
    let sign = 1u64 << (bits - 1);
    let max = MReg::V(emit_materialize_int_const_sink(sink, sign - 1, false, 2)?);
    let min = MReg::V(emit_materialize_int_const_sink(sink, 0u64.wrapping_sub(sign) & 0xffff_ffff, false, 2)?);
    let mut value = raw;
    for (bound, cond, uses) in [(max, MCond::Gt, 2), (min, MCond::Lt, 1)] {
        let cmp = MOp::CmpReg { rn: value, rm: bound, shift: None, wide: false };
        let vf = emit_scalar_flag_def(sink, next_vflag, cmp)?;
        let out = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, uses));
        let select = MOp::Csel { dst: out, rn: bound, rm: value, cond, wide: false };
        emit_scalar_flag_use(sink, vf, select)?;
        value = out;
    }
    emit_narrow_mask_sink(sink, MReg::V(dst), value, bits)
}

/// Shared scalar saturating arithmetic (`UsubSat`/`UaddSat`/`SaddSat`/`SsubSat`) across
/// `I1`/`I8`/`I16`/`I32`/`I64` over any [`MInstSink`].
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 saturating-ALU emitter shared by misel::Selector and DirectEncodeSink"
)]
fn emit_scalar_sat_arith_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    next_vflag: &mut u32,
    dst: VReg,
    op: Op,
    ar: MReg,
    br: MReg,
    b_const: Option<u64>,
    bits: u32,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    let native = bits == 32 || bits == 64;
    let cls = scalar_gpr(wide);
    let out = MReg::V(dst);
    if op == Op::UsubSat || (op == Op::UaddSat && native) {
        let tmp = MReg::V(sink.alloc_temp_vreg(cls, 1));
        let sub = op == Op::UsubSat;
        let imm = b_const.and_then(|c| encode_add_sub_imm12(c & bit_mask(bits)));
        let arith = scalar_add_sub_op(tmp, (ar, br), imm, wide, sub, true);
        let vf = emit_scalar_flag_def(sink, next_vflag, arith)?;
        let select = if sub {
            MOp::Csel { dst: out, rn: MReg::XZR, rm: tmp, cond: MCond::Lo, wide }
        } else {
            MOp::Csinv { dst: out, rn: tmp, rm: MReg::XZR, cond: MCond::Lo, wide }
        };
        return emit_scalar_flag_use(sink, vf, select);
    }
    if op == Op::UaddSat {
        let sum = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, 2));
        emit_plain(sink, MOp::AddReg { dst: sum, rn: ar, rm: br, shift: None, wide: false, sets_flags: false })?;
        return emit_unsigned_clamp(sink, next_vflag, dst, sum, bit_mask(bits));
    }

    let sub = op != Op::SaddSat;
    if native && matches!(op, Op::SaddSat | Op::SsubSat) {
        let raw = MReg::V(sink.alloc_temp_vreg(cls, 2));
        let arith = scalar_add_sub_op(raw, (ar, br), None, wide, sub, true);
        let vf = emit_scalar_flag_def(sink, next_vflag, arith)?;
        let top = u8_of(bits - 1).unwrap_or(63);
        let sign_mask = MReg::V(sink.alloc_temp_vreg(cls, 1));
        emit_plain(sink, MOp::Sbfm { dst: sign_mask, rn: raw, immr: top, imms: top, wide })?;
        let bound = MReg::V(sink.alloc_temp_vreg(cls, 1));
        let imm = 1u64 << (bits - 1);
        emit_plain(sink, MOp::LogicalImm { dst: bound, rn: sign_mask, imm, kind: LogicalKind::Eor, wide })?;
        let select = MOp::Csel { dst: out, rn: bound, rm: raw, cond: MCond::Vs, wide };
        return emit_scalar_flag_use(sink, vf, select);
    }
    let operands = emit_signed_pair(sink, ar, br, bits, false)?;
    let raw = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, 2));
    emit_plain(sink, scalar_add_sub_op(raw, operands, None, false, sub, false))?;
    emit_signed_clamp(sink, next_vflag, dst, raw, bits)
}

/// Shared scalar saturating arithmetic (`UsubSat`/`UaddSat`/`SaddSat`/`SsubSat`).
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 saturating-ALU emitter shared by misel::Selector and DirectFastIselSink"
)]
pub(super) fn emit_scalar_sat_arith_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    dst: VReg,
    op: Op,
    ar: MReg,
    br: MReg,
    b_const: Option<u64>,
    bits: u32,
) {
    let Ok(()) = emit_scalar_sat_arith_sink(
        &mut MFuncRefSink::new(mfunc),
        next_vflag,
        dst,
        op,
        ar,
        br,
        b_const,
        bits,
    );
}

/// Shared scalar integer `Udiv`/`Sdiv`/`Urem`/`Srem` with optional div-zero and `MIN / -1` traps
/// over any [`MInstSink`].
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 div/rem emitter shared by misel::Selector and DirectEncodeSink"
)]
fn emit_scalar_div_rem_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    next_vflag: &mut u32,
    dst: VReg,
    op: Op,
    a_raw: MReg,
    b_raw: MReg,
    bits: u32,
    zero_trap_blk: Option<MBlock>,
    ovf_trap_blk: Option<MBlock>,
    after_zero_blk: Option<MBlock>,
    after_ovf_blk: Option<MBlock>,
) -> Result<(), S::Error> {
    let wide = bits == 64;
    let cls = scalar_gpr(wide);
    let signed = matches!(op, Op::Sdiv | Op::Srem);
    let is_rem = matches!(op, Op::Urem | Op::Srem);

    let a_reads = u32::from(ovf_trap_blk.is_some()) + 1 + u32::from(is_rem);
    let b_reads =
        u32::from(zero_trap_blk.is_some()) + u32::from(ovf_trap_blk.is_some()) + 1 + u32::from(is_rem);

    let (ar, br) = if signed && bits < 32 {
        (
            emit_sign_extend_sink(sink, a_raw, bits, false, a_reads)?,
            emit_sign_extend_sink(sink, b_raw, bits, false, b_reads)?,
        )
    } else {
        sink.note_extra_uses(a_raw, a_reads.saturating_sub(1));
        sink.note_extra_uses(b_raw, b_reads.saturating_sub(1));
        (a_raw, b_raw)
    };

    if let Some(trap_blk) = zero_trap_blk {
        sink.emit_inst(MOp::Cbz { rt: br, target: trap_blk, wide }, MInstFlags::TERMINATOR, &[])?;
        if let Some(next_blk) = after_zero_blk {
            sink.end_block()?;
            sink.begin_block(next_blk, false)?;
        }
    }

    if let Some(trap_blk) = ovf_trap_blk {
        let b_plus_1 = MReg::V(sink.alloc_temp_vreg(cls, 1));
        emit_plain(sink, MOp::AddImm { dst: b_plus_1, rn: br, imm12: 1, shift12: false, wide, sets_flags: false })?;
        let min_val: u64 = if bits == 64 {
            1u64 << 63
        } else {
            let min_narrow = 1u64 << (bits - 1);
            sign_extend_u64(min_narrow, bits).cast_unsigned() & 0xffff_ffff
        };
        let min_v = emit_materialize_int_const_sink(sink, min_val, wide, 1)?;
        let cmp = MOp::CmpImm { rn: b_plus_1, imm12: 0, shift12: false, wide };
        let vf1 = emit_scalar_flag_def(sink, next_vflag, cmp)?;
        let vf2 = *next_vflag;
        *next_vflag = next_vflag.saturating_add(1);
        emit_plain(sink, MOp::CcmpReg { rn: ar, rm: MReg::V(min_v), nzcv: 0, cond: MCond::Eq, wide })?;
        sink.set_vflag_use(vf1);
        sink.set_vflag_def(vf2);
        sink.emit_inst(MOp::BCond { cond: MCond::Eq, target: trap_blk }, MInstFlags::TERMINATOR, &[])?;
        sink.set_vflag_use(vf2);
        if let Some(next_blk) = after_ovf_blk {
            sink.end_block()?;
            sink.begin_block(next_blk, false)?;
        }
    }

    let needs_mask = bits < 32 && signed;
    let quot = if !is_rem && !needs_mask {
        dst
    } else {
        sink.alloc_temp_vreg(cls, 1)
    };
    let div_op = if signed {
        MOp::Sdiv { dst: MReg::V(quot), rn: ar, rm: br, wide }
    } else {
        MOp::Udiv { dst: MReg::V(quot), rn: ar, rm: br, wide }
    };
    emit_plain(sink, div_op)?;

    let raw = if is_rem {
        let rem = if !needs_mask { dst } else { sink.alloc_temp_vreg(cls, 1) };
        emit_plain(sink, MOp::Msub { dst: MReg::V(rem), rn: MReg::V(quot), rm: br, ra: ar, wide })?;
        rem
    } else {
        quot
    };

    if needs_mask {
        emit_narrow_mask_sink(sink, MReg::V(dst), MReg::V(raw), bits)?;
    }
    Ok(())
}

/// Shared scalar `Icmp` flag emission (`CmpImm` / `CmpReg`, handling narrow signed extension)
/// over any [`MInstSink`].
fn emit_scalar_icmp_flags_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    next_vflag: &mut u32,
    cond: IntCond,
    a_reg: MReg,
    b_reg: MReg,
    b_const: Option<u64>,
    bits: u32,
) -> Result<(u32, MCond), S::Error> {
    let wide = bits == 64;
    let signed = crate::pass::is_signed(cond);
    let vf = *next_vflag;
    *next_vflag = next_vflag.saturating_add(1);
    if signed && bits < 32 {
        let (a_s, b_s) = emit_signed_pair(sink, a_reg, b_reg, bits, false)?;
        emit_plain(sink, MOp::CmpReg { rn: a_s, rm: b_s, shift: None, wide: false })?;
    } else if let Some((imm12, shift12)) = b_const.and_then(|imm| encode_add_sub_imm12(imm & bit_mask(bits))) {
        emit_plain(sink, MOp::CmpImm { rn: a_reg, imm12, shift12, wide })?;
    } else {
        emit_plain(sink, MOp::CmpReg { rn: a_reg, rm: b_reg, shift: None, wide })?;
    }
    sink.set_vflag_def(vf);
    Ok((vf, int_cond_to_mcond(cond)))
}

/// Shared scalar `Icmp` flag emission (`CmpImm` / `CmpReg`, handling narrow signed extension).
pub(super) fn emit_scalar_icmp_flags_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    cond: IntCond,
    a_reg: MReg,
    b_reg: MReg,
    b_const: Option<u64>,
    bits: u32,
) -> (u32, MCond) {
    let Ok(res) = emit_scalar_icmp_flags_sink(
        &mut MFuncRefSink::new(mfunc),
        next_vflag,
        cond,
        a_reg,
        b_reg,
        b_const,
        bits,
    );
    res
}

/// Shared `cset dst, cond` from virtual flag `vflag` over any [`MInstSink`].
fn emit_cset_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    vflag: u32,
    cond: MCond,
) -> Result<(), S::Error> {
    let op = MOp::Csinc { dst: MReg::V(dst), rn: MReg::XZR, rm: MReg::XZR, cond: cond.invert(), wide: false };
    emit_scalar_flag_use(sink, vflag, op)
}

/// Shared `cset dst, cond` from virtual flag `vflag`.
pub(super) fn emit_cset_raw(mfunc: &mut MFunc<'_>, dst: VReg, vflag: u32, cond: MCond) {
    let Ok(()) = emit_cset_sink(&mut MFuncRefSink::new(mfunc), dst, vflag, cond);
}

/// TST clears C, CMP of equal registers sets it. A dynamic tag must be a real
/// GPR because CMP immediate interprets register 31 as SP.
pub(super) fn result_carry_op(tag: MReg, constant: Option<u64>) -> MOp {
    match constant {
        Some(0) => MOp::TstReg { rn: MReg::XZR, rm: MReg::XZR, wide: false },
        Some(_) => MOp::CmpReg { rn: MReg::XZR, rm: MReg::XZR, shift: None, wide: false },
        None => MOp::CmpImm { rn: tag, imm12: 1, shift12: false, wide: false },
    }
}

// Partial vectors still need Q registers for lane inserts and table lookups.
pub(crate) fn conversion_vector_kind(ty: Ty) -> Option<SplatKind> {
    if ty.form() != Form::Vector || ty.bits(64) > 128 || ty.lanes() > 16 {
        return None;
    }
    let lane = ty.lane();
    if lane == Ty::I1 {
        let elem_size = mask_size(ty)?;
        Some(SplatKind::Int { elem_size })
    } else if lane == Ty::I128 {
        Some(SplatKind::Identity128)
    } else if is_scalar_fp(lane) {
        Some(SplatKind::Float { elem_size: if lane == Ty::F64 { 3 } else { 2 } })
    } else if is_scalar_int_or_ptr(lane) {
        Some(SplatKind::Int { elem_size: u8_of(int_bits(lane).trailing_zeros().checked_sub(3)?)? })
    } else {
        None
    }
}

pub(super) fn canonical_mask_lane(mfunc: &mut MFunc<'_>, src: MReg, elem_size: u8) -> MReg {
    emit_sign_extend_raw(mfunc, src, 1, elem_size == 3)
}

// Every byte of a predicate lane is identical. Replicate its first byte
// when changing between packed arithmetic and full-width predicate lanes.
pub(super) fn resize_mask(mfunc: &mut MFunc<'_>, src: MReg, lanes: u32, from_size: u8, to_size: u8) -> Option<MReg> {
    if lanes == 0 || from_size > 4 || to_size > 4 || lanes > (16 >> from_size.max(to_size)) {
        return None;
    }
    if from_size == to_size {
        return Some(src);
    }
    // Both byte offsets are below 16 by the checked vector widths above.
    let mut indices = [0xff; 16];
    for lane in 0..lanes {
        indices.get_mut(to_idx(lane << to_size)..to_idx((lane + 1) << to_size))?
            .fill(u8_of(lane << from_size)?);
    }
    let idx = materialize_vec16_bytes_raw(mfunc, indices);
    let dst = MReg::V(mfunc.alloc_vreg(VRegClass::Vec128));
    mfunc.push_inst(
        MOp::VecAlu { op: VecAluOp::Tbl1, dst, rn: src, rm: Some(MReg::V(idx)), elem_size: 0 },
        MInstFlags::NONE,
    );
    Some(dst)
}

/// Both selectors keep partial vectors in the low lanes of Q. Bitcasts and
/// compiler-rt pair conversions are handled before entering this emitter.
pub(super) fn emit_vec_conversion_lanes_raw(
    mfunc: &mut MFunc<'_>, next_vflag: &mut u32, plan: ConversionPlan,
    src_ty: Ty, dst_ty: Ty, source: MReg,
) -> Result<MReg, &'static str> {
    let signed = matches!(plan.action, ConversionAction::Extend { signed: true, .. });
    match plan.shape {
        ConversionShape::Mask { from, to } => {
            let mask = resize_mask(mfunc, source, dst_ty.lanes(), from, to)
                .ok_or("invalid mask dimensions")?;
            if signed {
                return Ok(mask);
            }
            let one = emit_materialize_int_const(mfunc, 1, to == 3);
            let ones = mfunc.alloc_vreg(VRegClass::Vec128);
            emit_vec_splat_raw(mfunc, ones, MReg::V(one), SplatKind::Int { elem_size: to });
            let dst = mfunc.alloc_vreg(VRegClass::Vec128);
            push_vec_alu(mfunc, dst, VecAluOp::And, mask, Some(MReg::V(ones)), 0);
            return Ok(MReg::V(dst));
        }
        ConversionShape::Shuffle { from, to } => {
            let bytes = vec_resize_tbl_idx(dst_ty.lanes(), from, to, signed);
            let idx = materialize_vec16_bytes_raw(mfunc, bytes);
            let shuffled = mfunc.alloc_vreg(VRegClass::Vec128);
            push_vec_alu(mfunc, shuffled, VecAluOp::Tbl1, source, Some(MReg::V(idx)), 0);
            if !signed {
                return Ok(MReg::V(shuffled));
            }
            let shift = (8u8 << to).checked_sub(8u8 << from).ok_or("invalid sign extension")?;
            let dst = mfunc.alloc_vreg(VRegClass::Vec128);
            push_vec_alu(mfunc, dst, VecAluOp::SshrImm { shift }, MReg::V(shuffled), None, to);
            return Ok(MReg::V(dst));
        }
        ConversionShape::Lanes => {}
        ConversionShape::Scalar | ConversionShape::VectorBits => return Err("expected lane conversion"),
    }
    let (src, dst) = (src_ty.lane(), dst_ty.lane());
    let from = conversion_vector_kind(src_ty).ok_or("invalid conversion source vector")?;
    let to = conversion_vector_kind(dst_ty).ok_or("invalid conversion result vector")?;
    // Only truncation reaches this path with a wide source. Read the low word.
    let (class, extract) = match from {
        SplatKind::Identity128 => (VRegClass::Gpr64, SplatKind::Int { elem_size: 3 }),
        SplatKind::Int { .. } | SplatKind::Float { .. } => (
            vreg_class_for_ty(src).ok_or("invalid scalar lane")?, from,
        ),
    };
    let result = mfunc.alloc_vreg(VRegClass::Vec128);
    let lanes = u8_of(dst_ty.lanes()).ok_or("invalid fixed NEON lanes")?;
    for lane in 0..lanes {
        let tmp = mfunc.alloc_vreg(class);
        emit_vec_extract_raw(mfunc, tmp, source, extract, lane);
        let mut value = emit_conversion_lane(mfunc, next_vflag, plan, src, dst, MReg::V(tmp))
            .ok_or("invalid lane conversion")?;
        let (insert, elem_size) = match to {
            SplatKind::Int { elem_size } => {
                if dst == Ty::I1 {
                    value = canonical_mask_lane(mfunc, value, elem_size);
                }
                (VecAluOp::InsGpr { lane }, elem_size)
            }
            SplatKind::Float { elem_size } => (VecAluOp::InsElem0 { lane }, elem_size),
            SplatKind::Identity128 => return Err("unexpected wide conversion result"),
        };
        if lane == 0 {
            emit_vec_splat_raw(mfunc, result, value, to);
        } else {
            push_vec_alu(mfunc, result, insert, value, None, elem_size);
        }
    }
    Ok(MReg::V(result))
}

/// Shared native conversion of one scalar or extracted lane. The low word of
/// an i128 extension is cleaned here too, before its sign is replicated.
pub(super) fn emit_conversion_lane(
    mfunc: &mut MFunc<'_>, next_vflag: &mut u32, plan: ConversionPlan,
    src: Ty, dst: Ty, input: MReg,
) -> Option<MReg> {
    let rn = match plan.clean {
        InputClean::None => input,
        InputClean::Sign { bits, wide } => emit_sign_extend_raw(mfunc, input, bits, wide),
        InputClean::Zero { bits } => {
            let dst = mfunc.alloc_vreg(VRegClass::Gpr32);
            let Ok(()) = emit_narrow_copy(&mut MFuncRefSink::new(mfunc), dst, input, bits);
            MReg::V(dst)
        }
    };
    Some(match plan.action {
        ConversionAction::Extend { to, .. } if to >= 32 => rn,
        ConversionAction::Truncate { to: 64 } => rn,
        ConversionAction::Extend { to, .. } | ConversionAction::Truncate { to } => {
            let result = mfunc.alloc_vreg(VRegClass::Gpr32);
            let Ok(()) = emit_narrow_copy(&mut MFuncRefSink::new(mfunc), result, rn, to);
            MReg::V(result)
        }
        ConversionAction::Float(op) => {
            let result = MReg::V(mfunc.alloc_vreg(vreg_class_for_ty(dst)?));
            mfunc.push_inst(
                MOp::FpAlu { op, dst: result, rn, rm: None, ra: None, double: dst == Ty::F64 },
                MInstFlags::NONE,
            );
            result
        }
        ConversionAction::FloatToInt { op, bits } => {
            let result = mfunc.alloc_vreg(scalar_gpr(bits == 64));
            emit_scalar_fp_to_int_raw(mfunc, next_vflag, result, op, rn, src == Ty::F64, bits);
            MReg::V(result)
        }
        ConversionAction::Bitcast(_) | ConversionAction::I128ToFloat { .. }
        | ConversionAction::FloatToI128 { .. } => return None,
    })
}

pub(super) fn extension_high_word(mfunc: &mut MFunc<'_>, lo: MReg, signed: bool) -> MReg {
    if signed { word_sign_mask(mfunc, lo) } else { MReg::XZR }
}

/// Shared scalar saturating `FptoSi` / `FptoUi` (32/64-bit native, 1/8/16-bit clamped).
fn emit_scalar_fp_to_int_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    dst: VReg,
    fp_op: FpAluOp,
    ar: MReg,
    double: bool,
    dst_bits: u32,
) {
    let signed = matches!(fp_op, FpAluOp::Fcvtzs { .. });
    let native = dst_bits == 32 || dst_bits == 64;
    let raw = MReg::V(if native { dst } else { mfunc.alloc_vreg(VRegClass::Gpr32) });
    mfunc.push_inst(
        MOp::FpAlu { op: fp_op, dst: raw, rn: ar, rm: None, ra: None, double },
        MInstFlags::NONE,
    );
    if !native {
        let mut sink = MFuncRefSink::new(mfunc);
        let Ok(()) = if signed {
            emit_signed_clamp(&mut sink, next_vflag, dst, raw, dst_bits)
        } else {
            emit_unsigned_clamp(&mut sink, next_vflag, dst, raw, (1u64 << dst_bits) - 1)
        };
    }
}

/// Shared scalar `Load` (masking `I1` to low bit and attaching `MNoteKind::Volatile`) over any
/// [`MInstSink`].
fn emit_scalar_load_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    dst: VReg,
    addr: AddrMode,
    ty: Ty,
    is_vol: bool,
) -> Result<(), S::Error> {
    let mflags = if is_vol { MInstFlags::MEM_READ.union(MInstFlags::VOLATILE) } else { MInstFlags::MEM_READ };
    let vol_notes: &[MNoteKind] = if is_vol { &[MNoteKind::Volatile] } else { &[] };
    let (raw, size) = if ty == Ty::I1 {
        (MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr32, 1)), MemSize::B8)
    } else {
        (MReg::V(dst), mem_size_for_ty(ty).unwrap_or(MemSize::X64))
    };
    sink.emit_inst(MOp::Ldr { dst: raw, addr, size, signed: false }, mflags, vol_notes)?;
    if ty == Ty::I1 {
        let mask = MOp::LogicalImm { dst: MReg::V(dst), rn: raw, imm: 1, kind: LogicalKind::And, wide: false };
        emit_plain(sink, mask)?;
    }
    Ok(())
}

/// Extracts the little-endian scalar halves of a Q register.
pub(super) fn emit_i128_unpack_raw(mfunc: &mut MFunc<'_>, (lo, hi): (VReg, VReg), q: MReg) {
    for (lane, dst) in [(0, lo), (1, hi)] {
        mfunc.push_inst(
            MOp::VecAlu { op: VecAluOp::UmovLane { lane }, dst: MReg::V(dst), rn: q, rm: None, elem_size: 3 },
            MInstFlags::NONE,
        );
    }
}

/// Packs a scalar pair into a Q register. InsGpr is tied by is_rmw, so it
/// reads the low lane from the same destination written by DupGen.
pub(super) fn emit_i128_pack_raw(mfunc: &mut MFunc<'_>, dst: VReg, (lo, hi): (MReg, MReg)) {
    mfunc.push_inst(
        MOp::VecAlu { op: VecAluOp::DupGen, dst: MReg::V(dst), rn: lo, rm: None, elem_size: 3 },
        MInstFlags::NONE,
    );
    mfunc.push_inst(
        MOp::VecAlu { op: VecAluOp::InsGpr { lane: 1 }, dst: MReg::V(dst), rn: hi, rm: None, elem_size: 3 },
        MInstFlags::NONE,
    );
}

/// Shared pair ALU and modulo-128 shifts for both instruction selectors.
pub(super) fn emit_i128_alu_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    (dst_lo, dst_hi): (VReg, VReg),
    op: Op,
    (a_lo, a_hi): (MReg, MReg),
    (b_lo, b_hi): (MReg, MReg),
    const_k: Option<u64>,
) -> Result<(), &'static str> {
    let dst = (dst_lo, dst_hi);
    let a = (a_lo, a_hi);
    let b = (b_lo, b_hi);
    if matches!(op, Op::Add | Op::Sub | Op::Neg) {
        let (lhs, rhs) = if op == Op::Neg { ((MReg::XZR, MReg::XZR), a) } else { (a, b) };
        let (hi_op, vf) = begin_i128_carry(
            mfunc, next_vflag, (MReg::V(dst_lo), MReg::V(dst_hi)), lhs, rhs, op != Op::Add, false,
        );
        let mi = mfunc.push_inst(hi_op, MInstFlags::NONE);
        mfunc.set_vflag_use(mi, vf);
    } else if matches!(op, Op::And | Op::Or | Op::Xor | Op::Not) {
        for (out, rn, rm) in [(dst_lo, a_lo, b_lo), (dst_hi, a_hi, b_hi)] {
            if op == Op::Not {
                mfunc.push_inst(
                    MOp::Mvn { dst: MReg::V(out), rm: rn, shift: None, wide: true },
                    MInstFlags::NONE,
                );
            } else {
                let kind = if op == Op::And {
                    LogicalKind::And
                } else if op == Op::Or {
                    LogicalKind::Orr
                } else {
                    LogicalKind::Eor
                };
                push_word_logical(mfunc, MReg::V(out), kind, rn, rm);
            }
        }
    } else if op == Op::Mul {
        mfunc.push_inst(
            MOp::Mul { dst: MReg::V(dst_lo), rn: a_lo, rm: b_lo, wide: true },
            MInstFlags::NONE,
        );
        let hi0 = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
        mfunc.push_inst(MOp::Umulh { dst: hi0, rn: a_lo, rm: b_lo }, MInstFlags::NONE);
        let hi1 = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
        for (out, rn, rm, ra) in [(hi1, a_lo, b_hi, hi0), (MReg::V(dst_hi), a_hi, b_lo, hi1)] {
            mfunc.push_inst(MOp::Madd { dst: out, rn, rm, ra, wide: true }, MInstFlags::NONE);
        }
    } else if matches!(op, Op::Shl | Op::Lshr | Op::Ashr) {
        if let Some(k) = const_k {
            emit_i128_shift_const(mfunc, dst, op, a, trunc_u8(k & 127));
        } else {
            emit_i128_shift_var(mfunc, next_vflag, dst, op, a, b_lo);
        }
    } else if matches!(op, Op::Bswap | Op::Bitrev) {
        emit_scalar_bitop_raw(mfunc, dst_lo, op, a_hi, 64);
        emit_scalar_bitop_raw(mfunc, dst_hi, op, a_lo, 64);
    } else if matches!(op, Op::Clz | Op::Ctz | Op::Popcnt) {
        let (first, second) = if op == Op::Clz { (a_hi, a_lo) } else { (a_lo, a_hi) };
        let first_count = mfunc.alloc_vreg(VRegClass::Gpr64);
        let second_count = mfunc.alloc_vreg(VRegClass::Gpr64);
        emit_scalar_bitop_raw(mfunc, first_count, op, first, 64);
        emit_scalar_bitop_raw(mfunc, second_count, op, second, 64);
        if op == Op::Popcnt {
            mfunc.push_inst(MOp::AddReg {
                dst: MReg::V(dst_lo), rn: MReg::V(first_count), rm: MReg::V(second_count),
                shift: None, wide: true, sets_flags: false,
            }, MInstFlags::NONE);
        } else {
            let extended = mfunc.alloc_vreg(VRegClass::Gpr64);
            mfunc.push_inst(MOp::AddImm {
                dst: MReg::V(extended), rn: MReg::V(second_count), imm12: 64,
                shift12: false, wide: true, sets_flags: false,
            }, MInstFlags::NONE);
            let vf = cmp_word_zero(mfunc, next_vflag, first);
            select_word(mfunc, dst_lo, MReg::V(extended), MReg::V(first_count), MCond::Eq, vf);
        }
        mfunc.push_inst(MOp::Mov { dst: MReg::V(dst_hi), src: MReg::XZR, wide: true }, MInstFlags::NONE);
    } else if matches!(op, Op::Rotl | Op::Rotr) {
        let (forward, reverse) = if op == Op::Rotl { (Op::Shl, Op::Lshr) } else { (Op::Lshr, Op::Shl) };
        let neg_k = const_k.map(|k| k.wrapping_neg() & 127);
        let neg_reg = if neg_k.is_some() {
            MReg::XZR
        } else {
            let neg = mfunc.alloc_vreg(VRegClass::Gpr64);
            emit_scalar_neg_raw(mfunc, neg, b_lo, 64);
            MReg::V(neg)
        };
        // Both shifts are modulo 128. At count zero their OR is the original input.
        let fst = alloc_word_pair(mfunc);
        let snd = alloc_word_pair(mfunc);
        emit_i128_alu_raw(mfunc, next_vflag, fst, forward, a, b, const_k)?;
        emit_i128_alu_raw(mfunc, next_vflag, snd, reverse, a, (neg_reg, MReg::XZR), neg_k)?;
        emit_i128_alu_raw(
            mfunc, next_vflag, dst, Op::Or,
            (MReg::V(fst.0), MReg::V(fst.1)), (MReg::V(snd.0), MReg::V(snd.1)), None,
        )?;
    } else {
        return Err("unsupported I128 ALU operation");
    }
    Ok(())
}

fn emit_i128_shift_const(
    mf: &mut MFunc<'_>, (lo, hi): (VReg, VReg), op: Op, (a_lo, a_hi): (MReg, MReg), count: u8,
) {
    let shift = |func: &mut MFunc<'_>, dst, rn, amount| {
        let inst = if amount == 0 {
            MOp::Mov { dst, src: rn, wide: true }
        } else if op == Op::Shl {
            MOp::Ubfm { dst, rn, immr: 64 - amount, imms: 63 - amount, wide: true }
        } else if op == Op::Ashr {
            MOp::Sbfm { dst, rn, immr: amount, imms: 63, wide: true }
        } else {
            MOp::Ubfm { dst, rn, immr: amount, imms: 63, wide: true }
        };
        func.push_inst(inst, MInstFlags::NONE);
    };
    let zero = |func: &mut MFunc<'_>, dst| {
        func.push_inst(MOp::MovImm { dst, imm: 0, wide: true }, MInstFlags::REMATERIALIZABLE);
    };
    let extract = |func: &mut MFunc<'_>, dst, lsb| {
        func.push_inst(MOp::Extr { dst, rn: a_hi, rm: a_lo, lsb, wide: true }, MInstFlags::NONE);
    };
    let low = MReg::V(lo);
    let high = MReg::V(hi);
    if count == 0 {
        shift(mf, low, a_lo, 0);
        shift(mf, high, a_hi, 0);
    } else if count < 64 {
        if op == Op::Shl {
            shift(mf, low, a_lo, count);
            extract(mf, high, 64 - count);
        } else {
            extract(mf, low, count);
            shift(mf, high, a_hi, count);
        }
    } else if op == Op::Shl {
        zero(mf, low);
        shift(mf, high, a_lo, count - 64);
    } else {
        shift(mf, low, a_hi, count - 64);
        if op == Op::Ashr {
            shift(mf, high, a_hi, 63);
        } else {
            zero(mf, high);
        }
    }
}

fn emit_i128_shift_var(
    mf: &mut MFunc<'_>, next_vflag: &mut u32, (lo, hi): (VReg, VReg),
    op: Op, (a_lo, a_hi): (MReg, MReg), count: MReg,
) {
    let shift = |func: &mut MFunc<'_>, rn, rm, kind| {
        let dst = MReg::V(func.alloc_vreg(VRegClass::Gpr64));
        func.push_inst(MOp::ShiftVar { dst, rn, rm, kind, wide: true }, MInstFlags::NONE);
        dst
    };
    let left = op == Op::Shl;
    let (low_kind, high_kind) = if left {
        (ShiftKind::Lsl, ShiftKind::Lsl)
    } else if op == Op::Ashr {
        (ShiftKind::Lsr, ShiftKind::Asr)
    } else {
        (ShiftKind::Lsr, ShiftKind::Lsr)
    };
    let inverse = MReg::V(mf.alloc_vreg(VRegClass::Gpr64));
    mf.push_inst(MOp::Mvn { dst: inverse, rm: count, shift: None, wide: true }, MInstFlags::NONE);
    let low = shift(mf, a_lo, count, low_kind);
    let high = shift(mf, a_hi, count, high_kind);

    // Shift the crossing bits by 1 then by (~count & 63). A multiple of 64 carries no bits.
    let (rn, immr, imms, carry_kind, base) = if left {
        (a_lo, 1, 63, ShiftKind::Lsr, high)
    } else {
        (a_hi, 63, 62, ShiftKind::Lsl, low)
    };
    let first = MReg::V(mf.alloc_vreg(VRegClass::Gpr64));
    mf.push_inst(MOp::Ubfm { dst: first, rn, immr, imms, wide: true }, MInstFlags::NONE);
    let carry = shift(mf, first, inverse, carry_kind);
    let merged = word_logical(mf, LogicalKind::Orr, base, carry);
    let fill = if op == Op::Ashr { word_sign_mask(mf, a_hi) } else { MReg::XZR };
    let (_, vf) = push_flag_writer_raw(
        mf, next_vflag, MOp::TstImm { rn: count, imm: 64, wide: true }, MInstFlags::NONE,
    );
    let (big, small) = if left { ((fill, low), (low, merged)) } else { ((high, fill), (merged, high)) };
    select_word(mf, lo, big.0, small.0, MCond::Ne, vf);
    select_word(mf, hi, big.1, small.1, MCond::Ne, vf);
}

pub(super) fn i128_div_rem_name(op: Op) -> Option<&'static str> {
    if op == Op::Udiv {
        Some("__udivti3")
    } else if op == Op::Urem {
        Some("__umodti3")
    } else if op == Op::Sdiv {
        Some("__divti3")
    } else if op == Op::Srem {
        Some("__modti3")
    } else {
        None
    }
}

pub(super) use crate::lower_shared::{fp_to_i128_name, i128_to_fp_name};

/// Shared `SitoFp`/`UitoFp` from `i128` (`x0:x1`) to `f32`/`f64` (`s0`/`d0`) via compiler-rt.
pub(super) fn emit_i128_to_fp_raw<'a>(
    mfunc: &mut MFunc<'a>,
    emit_call: impl FnOnce(&mut MFunc<'a>),
    dst: VReg,
    (src_lo, src_hi): (MReg, MReg),
    double: bool,
) {
    mfunc.push_parallel_copy(
        &[(MReg::gpr(0), src_lo), (MReg::gpr(1), src_hi)],
        MInstFlags::NONE,
    );
    emit_call(mfunc);
    mfunc.push_inst(
        MOp::FpAlu {
            op: FpAluOp::Mov,
            dst: MReg::V(dst),
            rn: MReg::vec(0),
            rm: None,
            ra: None,
            double,
        },
        MInstFlags::NONE,
    );
}

/// Shared saturating (or `IN_RANGE`) `FptoSi`/`FptoUi` from `f32`/`f64` to `i128` (`x0:x1`)
/// via compiler-rt, matching `blaze_lir::eval` and `pass/runtime.rs` bit-for-bit.
#[expect(clippy::too_many_arguments, reason = "shared machine lowering takes each selector's state")]
pub(super) fn emit_fp_to_i128_raw<'a>(
    mfunc: &mut MFunc<'a>,
    cur_blk: &mut MBlock,
    next_vflag: &mut u32,
    mut new_block: impl FnMut(&mut MFunc<'a>, u32) -> MBlock,
    weight: u32,
    emit_call: impl FnOnce(&mut MFunc<'a>),
    (dst_lo, dst_hi): (VReg, VReg),
    signed: bool,
    flags: Flags,
    ar: MReg,
    double: bool,
) {
    let convert = |mf: &mut MFunc<'a>| {
        mf.push_parallel_copy(&[(MReg::vec(0), ar)], MInstFlags::NONE);
        emit_call(mf);
        copy_i128_return(mf, dst_lo, dst_hi);
    };
    if flags.contains(Flags::IN_RANGE) {
        convert(mfunc);
        return;
    }

    const F64_2_128: u64 = (1023 + 128) << 52;
    const F64_2_127: u64 = (1023 + 127) << 52;
    const F64_NEG_2_127: u64 = (1 << 63) | F64_2_127;
    const F64_ONE: u64 = 1023 << 52;
    const F32_INF: u64 = 0xff << 23;
    const F32_2_127: u64 = (127 + 127) << 23;
    const F32_NEG_2_127: u64 = (1 << 31) | F32_2_127;
    const F32_ONE: u64 = 127 << 23;

    let emit_sat_block = |mf: &mut MFunc<'a>, blk: MBlock, done_blk: MBlock, lo: u64, hi: u64| {
        mf.begin_block(blk);
        let lo_reg = if lo == 0 {
            MReg::XZR
        } else {
            MReg::V(emit_materialize_int_const(mf, lo, true))
        };
        let hi_reg = if hi == 0 {
            MReg::XZR
        } else if hi == lo {
            lo_reg
        } else {
            MReg::V(emit_materialize_int_const(mf, hi, true))
        };
        mf.push_parallel_copy(
            &[(MReg::V(dst_lo), lo_reg), (MReg::V(dst_hi), hi_reg)],
            MInstFlags::NONE,
        );
        mf.push_inst(MOp::B { target: done_blk }, MInstFlags::TERMINATOR);
        mf.end_block(blk);
    };

    let call_blk = new_block(mfunc, weight);
    let zero_blk = new_block(mfunc, 1);
    let max_blk = new_block(mfunc, 1);
    let done_blk = new_block(mfunc, weight);
    let chk_hi_blk = new_block(mfunc, weight);
    let mut branch = |mf: &mut MFunc<'a>, from, rm, cond, target, otherwise| {
        let (_, vf) = push_flag_writer_raw(
            mf, next_vflag, MOp::FpCmp { rn: ar, rm, double }, MInstFlags::NONE,
        );
        let br = mf.push_inst(MOp::BCond { cond, target }, MInstFlags::TERMINATOR);
        mf.set_vflag_use(br, vf);
        mf.push_inst(MOp::B { target: otherwise }, MInstFlags::TERMINATOR);
        mf.end_block(from);
    };
    let constant = |mf: &mut MFunc<'a>, f64_bits, f32_bits| {
        MReg::V(emit_materialize_fp_const(mf, if double { f64_bits } else { f32_bits }, double))
    };
    if signed {
        let chk_lo_blk = new_block(mfunc, weight);
        let min_blk = new_block(mfunc, 1);

        // Unordered with itself -> 0. Clamp ordered values at +/- 2^127.
        branch(mfunc, *cur_blk, ar, MCond::Vs, zero_blk, chk_hi_blk);
        mfunc.begin_block(chk_hi_blk);
        let hi = constant(mfunc, F64_2_127, F32_2_127);
        branch(mfunc, chk_hi_blk, hi, MCond::Ge, max_blk, chk_lo_blk);
        mfunc.begin_block(chk_lo_blk);
        let lo = constant(mfunc, F64_NEG_2_127, F32_NEG_2_127);
        branch(mfunc, chk_lo_blk, lo, MCond::Le, min_blk, call_blk);

        emit_sat_block(mfunc, zero_blk, done_blk, 0, 0);
        emit_sat_block(mfunc, max_blk, done_blk, u64::MAX, u64::MAX >> 1);
        emit_sat_block(mfunc, min_blk, done_blk, 0, 1u64 << 63);
    } else {
        // FCMP Lt (N != V) covers both x < 1 and unordered NaN.
        let one = constant(mfunc, F64_ONE, F32_ONE);
        branch(mfunc, *cur_blk, one, MCond::Lt, zero_blk, chk_hi_blk);
        mfunc.begin_block(chk_hi_blk);
        let hi = constant(mfunc, F64_2_128, F32_INF);
        branch(mfunc, chk_hi_blk, hi, MCond::Ge, max_blk, call_blk);

        emit_sat_block(mfunc, zero_blk, done_blk, 0, 0);
        emit_sat_block(mfunc, max_blk, done_blk, u64::MAX, u64::MAX);
    }

    mfunc.begin_block(call_blk);
    convert(mfunc);
    mfunc.push_inst(MOp::B { target: done_blk }, MInstFlags::TERMINATOR);
    mfunc.end_block(call_blk);

    mfunc.begin_block(done_blk);
    *cur_blk = done_blk;
}

fn copy_i128_return(mfunc: &mut MFunc<'_>, dst_lo: VReg, dst_hi: VReg) {
    mfunc.push_parallel_copy(
        &[(MReg::V(dst_lo), MReg::gpr(0)), (MReg::V(dst_hi), MReg::gpr(1))],
        MInstFlags::NONE,
    );
}

/// Emits the I128 division traps and the compiler-rt C-ABI call.
#[expect(clippy::too_many_arguments, reason = "shared machine lowering takes each selector's state")]
pub(super) fn emit_i128_div_rem_raw<'a>(
    mfunc: &mut MFunc<'a>,
    cur_blk: &mut MBlock,
    next_vflag: &mut u32,
    mut new_block: impl FnMut(&mut MFunc<'a>, u32) -> MBlock,
    weight: u32,
    (zero_trap, ovf_trap): (MBlock, Option<MBlock>),
    emit_call: impl FnOnce(&mut MFunc<'a>),
    (dst_lo, dst_hi): (VReg, VReg),
    (a_lo, a_hi): (MReg, MReg),
    (b_lo, b_hi): (MReg, MReg),
) {
    // Trap on zero divisor (`BRK_DIV_ZERO`).
    let nz = word_logical(mfunc, LogicalKind::Orr, b_lo, b_hi);
    mfunc.push_inst(
        MOp::Cbz { rt: nz, target: zero_trap, wide: true },
        MInstFlags::TERMINATOR,
    );
    mfunc.end_block(*cur_blk);
    let cont = new_block(mfunc, weight);
    mfunc.begin_block(cont);
    *cur_blk = cont;

    if let Some(overflow) = ovf_trap {
        // Trap on `i128::MIN / -1` (`BRK_DIV_OVERFLOW`).
        let all_ones = word_logical(mfunc, LogicalKind::And, b_lo, b_hi);
        let (_, vf) = push_flag_writer_raw(mfunc, next_vflag,
            MOp::AddImm {
                dst: MReg::XZR,
                rn: all_ones,
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: true,
            },
            MInstFlags::NONE,
        );
        let call_blk = new_block(mfunc, weight);
        let chk_min_blk = new_block(mfunc, 1);
        let br_ok = mfunc.push_inst(
            MOp::BCond { cond: MCond::Ne, target: call_blk },
            MInstFlags::TERMINATOR,
        );
        mfunc.set_vflag_use(br_ok, vf);
        mfunc.push_inst(MOp::B { target: chk_min_blk }, MInstFlags::TERMINATOR);
        mfunc.end_block(*cur_blk);

        mfunc.begin_block(chk_min_blk);
        *cur_blk = chk_min_blk;
        let min_hi = emit_materialize_int_const(mfunc, 0x8000_0000_0000_0000u64, true);
        let x_hi = word_logical(mfunc, LogicalKind::Eor, a_hi, MReg::V(min_hi));
        let is_min = word_logical(mfunc, LogicalKind::Orr, x_hi, a_lo);
        mfunc.push_inst(
            MOp::Cbz { rt: is_min, target: overflow, wide: true },
            MInstFlags::TERMINATOR,
        );
        mfunc.push_inst(MOp::B { target: call_blk }, MInstFlags::TERMINATOR);
        mfunc.end_block(chk_min_blk);

        mfunc.begin_block(call_blk);
        *cur_blk = call_blk;
    }

    mfunc.push_parallel_copy(
        &[(MReg::gpr(0), a_lo), (MReg::gpr(1), a_hi), (MReg::gpr(2), b_lo), (MReg::gpr(3), b_hi)],
        MInstFlags::NONE,
    );
    emit_call(mfunc);
    copy_i128_return(mfunc, dst_lo, dst_hi);
}

/// Emits a two-word carry chain followed by branchless saturation.
pub(super) fn emit_i128_sat_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    (dst_lo, dst_hi): (VReg, VReg),
    op: Op,
    (a_lo, a_hi): (MReg, MReg),
    (b_lo, b_hi): (MReg, MReg),
) -> Result<(), &'static str> {
    let is_add = matches!(op, Op::UaddSat | Op::SaddSat);

    // Precompute clamping bounds BEFORE the flag-setting carry chain so NZCV stays contiguous.
    let (clamp_lo, clamp_hi, clamp_cond) = if op == Op::UaddSat {
        let ones = MReg::V(emit_materialize_int_const(mfunc, u64::MAX, true));
        (ones, ones, MCond::Hs)
    } else if op == Op::UsubSat {
        (MReg::XZR, MReg::XZR, MCond::Lo)
    } else if matches!(op, Op::SaddSat | Op::SsubSat) {
        let mask = word_sign_mask(mfunc, a_hi);
        let bound_lo = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
        mfunc.push_inst(
            MOp::Mvn { dst: bound_lo, rm: mask, shift: None, wide: true },
            MInstFlags::NONE,
        );
        let sign_bit = emit_materialize_int_const(mfunc, 0x8000_0000_0000_0000u64, true);
        let bound_hi = word_logical(mfunc, LogicalKind::Eor, bound_lo, MReg::V(sign_bit));
        (bound_lo, bound_hi, MCond::Vs)
    } else {
        return Err("expected an I128 saturating add or subtract");
    };

    let (raw_lo, raw_hi) = alloc_word_pair(mfunc);
    let vf = emit_i128_carry_chain(
        mfunc, next_vflag, (raw_lo, raw_hi), (a_lo, a_hi), (b_lo, b_hi), !is_add,
    );
    for (dst, clamp, raw) in [(dst_lo, clamp_lo, raw_lo), (dst_hi, clamp_hi, raw_hi)] {
        select_word(mfunc, dst, clamp, MReg::V(raw), clamp_cond, vf);
    }
    Ok(())
}

fn alloc_word_pair(mf: &mut MFunc<'_>) -> (VReg, VReg) {
    (mf.alloc_vreg(VRegClass::Gpr64), mf.alloc_vreg(VRegClass::Gpr64))
}

fn push_word_logical(mf: &mut MFunc<'_>, dst: MReg, kind: LogicalKind, rn: MReg, rm: MReg) {
    mf.push_inst(
        MOp::LogicalReg { dst, rn, rm, shift: None, invert_rm: false, kind, wide: true },
        MInstFlags::NONE,
    );
}

fn word_logical(mf: &mut MFunc<'_>, kind: LogicalKind, rn: MReg, rm: MReg) -> MReg {
    let dst = MReg::V(mf.alloc_vreg(VRegClass::Gpr64));
    push_word_logical(mf, dst, kind, rn, rm);
    dst
}

fn word_sign_mask(mf: &mut MFunc<'_>, rn: MReg) -> MReg {
    let dst = MReg::V(mf.alloc_vreg(VRegClass::Gpr64));
    mf.push_inst(MOp::Sbfm { dst, rn, immr: 63, imms: 63, wide: true }, MInstFlags::NONE);
    dst
}

fn select_word(mf: &mut MFunc<'_>, dst: VReg, rn: MReg, rm: MReg, cond: MCond, vf: u32) {
    let mi = mf.push_inst(MOp::Csel { dst: MReg::V(dst), rn, rm, cond, wide: true }, MInstFlags::NONE);
    mf.set_vflag_use(mi, vf);
}

fn cmp_word_zero(mf: &mut MFunc<'_>, next_vflag: &mut u32, rn: MReg) -> u32 {
    // Register 31 in CMP-immediate names SP, even when the input is a known zero.
    if rn == MReg::XZR {
        return push_cmp_reg(mf, next_vflag, rn, MReg::XZR, true);
    }
    let (_, vf) = push_flag_writer_raw(
        mf, next_vflag, MOp::CmpImm { rn, imm12: 0, shift12: false, wide: true }, MInstFlags::NONE,
    );
    vf
}

/// Emit the low word and return the high operation and the carry it consumes.
/// Only checked arithmetic and comparisons define flags on the high word.
fn begin_i128_carry(
    mf: &mut MFunc<'_>, next_vflag: &mut u32, (dst, high): (MReg, MReg),
    (rn, a_hi): (MReg, MReg), (rm, b_hi): (MReg, MReg), is_sub: bool, sets_flags: bool,
) -> (MOp, u32) {
    let low = if is_sub {
        MOp::SubReg { dst, rn, rm, shift: None, wide: true, sets_flags: true }
    } else {
        MOp::AddReg { dst, rn, rm, shift: None, wide: true, sets_flags: true }
    };
    let (_, carry) = push_flag_writer_raw(mf, next_vflag, low, MInstFlags::NONE);
    (MOp::CarryAddSub { dst: high, rn: a_hi, rm: b_hi, is_sub, sets_flags }, carry)
}

fn emit_i128_carry_chain(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    (dst_lo, dst_hi): (VReg, VReg),
    (a_lo, a_hi): (MReg, MReg),
    (b_lo, b_hi): (MReg, MReg),
    is_sub: bool,
) -> u32 {
    let (high, vf0) = begin_i128_carry(
        mfunc, next_vflag, (MReg::V(dst_lo), MReg::V(dst_hi)), (a_lo, a_hi), (b_lo, b_hi), is_sub, true,
    );
    let (hi_mi, vf1) = push_flag_writer_raw(mfunc, next_vflag, high, MInstFlags::NONE);
    mfunc.set_vflag_use(hi_mi, vf0);
    vf1
}

fn push_flag_writer_raw(mfunc: &mut MFunc<'_>, next_vflag: &mut u32, op: MOp, flags: MInstFlags) -> (MInst, u32) {
    let vf = *next_vflag;
    *next_vflag = next_vflag.saturating_add(1);
    let mi = mfunc.push_inst(op, flags);
    mfunc.set_vflag_def(mi, vf);
    (mi, vf)
}

pub(super) fn emit_i128_overflow_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    dst: (VReg, VReg, VReg),
    op: Op,
    a: (MReg, MReg),
    b: (MReg, MReg),
) -> Result<(), &'static str> {
    let (lo, hi, flag) = dst;
    let cond = if op == Op::UaddOverflow {
        MCond::Hs
    } else if op == Op::UsubOverflow {
        MCond::Lo
    } else if matches!(op, Op::SaddOverflow | Op::SsubOverflow) {
        MCond::Vs
    } else if matches!(op, Op::UmulOverflow | Op::SmulOverflow) {
        emit_i128_mul_overflow(mfunc, next_vflag, dst, a, b, op == Op::SmulOverflow);
        return Ok(());
    } else {
        return Err("expected an I128 overflow operation");
    };
    let sub = matches!(op, Op::UsubOverflow | Op::SsubOverflow);
    let vf = emit_i128_carry_chain(mfunc, next_vflag, (lo, hi), a, b, sub);
    emit_cset_raw(mfunc, flag, vf, cond);
    Ok(())
}

fn emit_i128_mul_overflow(
    mf: &mut MFunc<'_>,
    next_vflag: &mut u32,
    (lo, hi, flag): (VReg, VReg, VReg),
    a: (MReg, MReg),
    b: (MReg, MReg),
    signed: bool,
) {
    let negate_if = |func: &mut MFunc<'_>, flags: &mut u32, out, value: (MReg, MReg), mask| {
        let low = word_logical(func, LogicalKind::Eor, value.0, mask);
        let high = word_logical(func, LogicalKind::Eor, value.1, mask);
        emit_i128_carry_chain(func, flags, out, (low, high), (mask, mask), true);
    };
    let (lhs, rhs, product, mask) = if signed {
        let ma = word_sign_mask(mf, a.1);
        let mb = word_sign_mask(mf, b.1);
        let pa = alloc_word_pair(mf);
        let pb = alloc_word_pair(mf);
        negate_if(mf, next_vflag, pa, a, ma);
        negate_if(mf, next_vflag, pb, b, mb);
        (
            (MReg::V(pa.0), MReg::V(pa.1)),
            (MReg::V(pb.0), MReg::V(pb.1)),
            alloc_word_pair(mf),
            word_logical(mf, LogicalKind::Eor, ma, mb),
        )
    } else {
        (a, b, (lo, hi), MReg::XZR)
    };

    let mul = |func: &mut MFunc<'_>, rn, rm, high| {
        let dst = MReg::V(func.alloc_vreg(VRegClass::Gpr64));
        let op = if high { MOp::Umulh { dst, rn, rm } } else { MOp::Mul { dst, rn, rm, wide: true } };
        func.push_inst(op, MInstFlags::NONE);
        dst
    };
    mf.push_inst(MOp::Mul { dst: MReg::V(product.0), rn: lhs.0, rm: rhs.0, wide: true }, MInstFlags::NONE);
    let low_high = mul(mf, lhs.0, rhs.0, true);
    let cross_a = mul(mf, lhs.0, rhs.1, false);
    let cross_b = mul(mf, lhs.1, rhs.0, false);
    let mid = MReg::V(mf.alloc_vreg(VRegClass::Gpr64));
    let mut excess = MReg::XZR;
    // All contributions above bit 127 are nonnegative. Any nonzero contribution overflows.
    for (dst, rn, rm) in [(mid, low_high, cross_a), (MReg::V(product.1), mid, cross_b)] {
        let (_, vf) = push_flag_writer_raw(
            mf, next_vflag,
            MOp::AddReg { dst, rn, rm, shift: None, wide: true, sets_flags: true },
            MInstFlags::NONE,
        );
        let carry = mf.alloc_vreg(VRegClass::Gpr64);
        let adc = mf.push_inst(
            MOp::CarryAddSub { dst: MReg::V(carry), rn: MReg::XZR, rm: MReg::XZR, is_sub: false, sets_flags: false },
            MInstFlags::NONE,
        );
        mf.set_vflag_use(adc, vf);
        excess = word_logical(mf, LogicalKind::Orr, excess, MReg::V(carry));
    }
    for word in [
        mul(mf, lhs.0, rhs.1, true), mul(mf, lhs.1, rhs.0, true),
        mul(mf, lhs.1, rhs.1, false), mul(mf, lhs.1, rhs.1, true),
    ] {
        excess = word_logical(mf, LogicalKind::Orr, excess, word);
    }
    if signed {
        let value = (MReg::V(product.0), MReg::V(product.1));
        negate_if(mf, next_vflag, (lo, hi), value, mask);
        // A nonzero wrapped result whose sign differs from the intended sign is out of range.
        // A wrapped zero with nonzero exact magnitude already has a nonzero excess word.
        let result_sign = word_sign_mask(mf, MReg::V(hi));
        let mismatch = word_logical(mf, LogicalKind::Eor, result_sign, mask);
        let nonzero = word_logical(mf, LogicalKind::Orr, MReg::V(lo), MReg::V(hi));
        let signed_excess = word_logical(mf, LogicalKind::And, mismatch, nonzero);
        excess = word_logical(mf, LogicalKind::Orr, excess, signed_excess);
    }
    let vf = cmp_word_zero(mf, next_vflag, excess);
    emit_cset_raw(mf, flag, vf, MCond::Ne);
}

/// Shared full-width equality and signed/unsigned ordered comparison.
pub(super) fn emit_i128_icmp_flags_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    cond: IntCond,
    (a_lo, a_hi): (MReg, MReg),
    (b_lo, b_hi): (MReg, MReg),
) -> (u32, MCond) {
    let a = (a_lo, a_hi);
    let b = (b_lo, b_hi);
    // SBCS sets Z for the high word alone. Test full-width equality separately
    // and swap operands for > and <= so ordered comparisons never depend on Z.
    let (lhs, rhs, mc) = match cond {
        IntCond::Eq | IntCond::Ne => {
            let lo = word_logical(mfunc, LogicalKind::Eor, a_lo, b_lo);
            let hi = word_logical(mfunc, LogicalKind::Eor, a_hi, b_hi);
            let diff = word_logical(mfunc, LogicalKind::Orr, lo, hi);
            return (cmp_word_zero(mfunc, next_vflag, diff), int_cond_to_mcond(cond));
        }
        IntCond::Ult => (a, b, MCond::Lo),
        IntCond::Uge => (a, b, MCond::Hs),
        IntCond::Ugt => (b, a, MCond::Lo),
        IntCond::Ule => (b, a, MCond::Hs),
        IntCond::Slt => (a, b, MCond::Lt),
        IntCond::Sge => (a, b, MCond::Ge),
        IntCond::Sgt => (b, a, MCond::Lt),
        IntCond::Sle => (b, a, MCond::Ge),
    };
    let (high, carry) = begin_i128_carry(
        mfunc, next_vflag, (MReg::XZR, MReg::XZR), lhs, rhs, true, true,
    );
    let vf = *next_vflag;
    *next_vflag = next_vflag.saturating_add(1);
    let mi = mfunc.push_inst(high, MInstFlags::NONE);
    mfunc.set_vflag_use(mi, carry);
    mfunc.set_vflag_def(mi, vf);
    (vf, mc)
}

fn push_vec_zero(mfunc: &mut MFunc<'_>, dst: VReg) {
    mfunc.push_inst(
        MOp::VecAlu { op: VecAluOp::Zero, dst: MReg::V(dst), rn: MReg::vec(0), rm: None, elem_size: 0 },
        MInstFlags::REMATERIALIZABLE,
    );
}

pub(crate) fn push_vec_alu(
    mfunc: &mut MFunc<'_>, dst: VReg, op: VecAluOp, rn: MReg, rm: Option<MReg>, elem_size: u8,
) {
    mfunc.push_inst(MOp::VecAlu { op, dst: MReg::V(dst), rn, rm, elem_size }, MInstFlags::NONE);
}

/// Copy the sign bit without modifying NaN payloads or signed zero.
pub(super) fn emit_fcopysign_raw(mfunc: &mut MFunc<'_>, dst: VReg, ty: Ty, lhs: MReg, rhs: MReg) {
    let double = ty.lane() == Ty::F64;
    let sign_bit = if double { 1u64 << 63 } else { 1u64 << 31 };
    if ty.is_vector() {
        let bits = emit_materialize_int_const(mfunc, sign_bit, double);
        let kind = SplatKind::Int { elem_size: if double { 3 } else { 2 } };
        emit_vec_splat_raw(mfunc, dst, MReg::V(bits), kind);
        push_vec_alu(mfunc, dst, VecAluOp::Bsl, rhs, Some(lhs), 0);
        return;
    }
    let cls = if double { VRegClass::Gpr64 } else { VRegClass::Gpr32 };
    let magnitude = MReg::V(mfunc.alloc_vreg(cls));
    let sign = MReg::V(mfunc.alloc_vreg(cls));
    for (dst, rn) in [(magnitude, lhs), (sign, rhs)] {
        mfunc.push_inst(
            MOp::FpAlu { op: FpAluOp::MovToGpr, dst, rn, rm: None, ra: None, double },
            MInstFlags::NONE,
        );
    }
    let magnitude_mask = sign_bit - 1;
    let mag_bits = MReg::V(mfunc.alloc_vreg(cls));
    let sign_bits = MReg::V(mfunc.alloc_vreg(cls));
    for (dst, rn, imm) in [(mag_bits, magnitude, magnitude_mask), (sign_bits, sign, sign_bit)] {
        mfunc.push_inst(
            MOp::LogicalImm { dst, rn, imm, kind: LogicalKind::And, wide: double },
            MInstFlags::NONE,
        );
    }
    let merged = MReg::V(mfunc.alloc_vreg(cls));
    mfunc.push_inst(
        MOp::LogicalReg {
            dst: merged, rn: mag_bits, rm: sign_bits, shift: None,
            invert_rm: false, kind: LogicalKind::Orr, wide: double,
        },
        MInstFlags::NONE,
    );
    mfunc.push_inst(
        MOp::FpAlu { op: FpAluOp::MovFromGpr, dst: MReg::V(dst), rn: merged, rm: None, ra: None, double },
        MInstFlags::NONE,
    );
}

/// Only whole-Q vectors may include all physical lanes in a horizontal operation.
pub(super) fn emit_int_reduce_raw(
    mfunc: &mut MFunc<'_>, dst: VReg, op: Op, vec_ty: Ty, src: MReg,
) -> Result<(), &'static str> {
    let binary = op.reduction_scalar_op().ok_or("invalid integer reduction")?;
    let Some(kind @ SplatKind::Int { elem_size }) = conversion_vector_kind(vec_ty) else {
        return Err("invalid integer reduction lanes");
    };
    let mut acc = src;
    if is_vec128(vec_ty) && (binary == Op::Add || (binary == Op::Umin && elem_size == 0)) {
        let red = if binary == Op::Umin {
            VecAluOp::UminvB
        } else if elem_size == 3 {
            VecAluOp::AddpD
        } else {
            VecAluOp::Addv
        };
        let reduced = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_alu(mfunc, reduced, red, src, None, elem_size);
        acc = MReg::V(reduced);
    } else {
        // At each step fold the upper half of the live lanes onto the lower half.
        let alu = vector_alu(binary, vec_ty).ok_or("invalid integer reduction operation")?;
        let mut lanes = vec_ty.lanes();
        while lanes > 1 {
            lanes /= 2;
            let imm4 = u8_of(lanes << elem_size).ok_or("reduction offset exceeds EXT immediate")?;
            let shifted = mfunc.alloc_vreg(VRegClass::Vec128);
            push_vec_alu(mfunc, shifted, VecAluOp::Ext { imm4 }, acc, Some(acc), 0);
            let next = mfunc.alloc_vreg(VRegClass::Vec128);
            let rhs = MReg::V(shifted);
            alu.emit(mfunc, next, binary, vec_ty, acc, Some(rhs), None, None, false)?;
            acc = MReg::V(next);
        }
    }
    emit_vec_extract_raw(mfunc, dst, acc, kind, 0);
    Ok(())
}

pub(super) fn emit_fp_reduce_raw(
    mfunc: &mut MFunc<'_>, fp: FpAluOp, vec_ty: Ty, vector: MReg, init: Option<MReg>, reassoc: bool,
) -> Result<MReg, &'static str> {
    let Some(kind @ SplatKind::Float { elem_size }) = conversion_vector_kind(vec_ty) else {
        return Err("invalid floating-point reduction lanes");
    };
    let double = elem_size == 3;
    let cls = if double { VRegClass::Fp64 } else { VRegClass::Fp32 };
    let combine = |mf: &mut MFunc<'_>, rn, rm| {
        let dst = MReg::V(mf.alloc_vreg(cls));
        mf.push_inst(MOp::FpAlu { op: fp, dst, rn, rm: Some(rm), ra: None, double }, MInstFlags::NONE);
        dst
    };
    if reassoc && fp == FpAluOp::Add && is_vec128(vec_ty) {
        let init = init.ok_or("missing ordered reduction input")?;
        let pair = if double {
            vector
        } else {
            let tmp = mfunc.alloc_vreg(VRegClass::Vec128);
            push_vec_alu(mfunc, tmp, VecAluOp::FaddpV, vector, Some(vector), 2);
            MReg::V(tmp)
        };
        let sum = mfunc.alloc_vreg(cls);
        push_vec_alu(mfunc, sum, VecAluOp::FaddpScalar, pair, None, elem_size);
        return Ok(combine(mfunc, init, MReg::V(sum)));
    }
    let vector = if init.is_none() && vec_ty.lanes() > 1 {
        quiet_numeric_operand(mfunc, vector, vec_ty)
    } else {
        vector
    };
    let mut acc = init;
    for lane in 0..vec_ty.lanes() {
        let value = mfunc.alloc_vreg(cls);
        emit_vec_extract_raw(mfunc, value, vector, kind, u8_of(lane).ok_or("invalid float lane")?);
        acc = Some(if let Some(rn) = acc {
            combine(mfunc, rn, MReg::V(value))
        } else {
            MReg::V(value)
        });
    }
    acc.ok_or("empty floating-point reduction")
}

/// FMINNM/FMAXNM propagate signaling NaNs opposite a number. FMIN(x, x)
/// quiets them without changing numbers (including signed zero) or the source SSA value.
pub(crate) fn quiet_numeric_operand(mfunc: &mut MFunc<'_>, src: MReg, ty: Ty) -> MReg {
    let double = ty.lane() == Ty::F64;
    if ty.is_vector() {
        let dst = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_alu(mfunc, dst, VecAluOp::Fmin, src, Some(src), if double { 3 } else { 2 });
        MReg::V(dst)
    } else {
        let dst = MReg::V(mfunc.alloc_vreg(if double { VRegClass::Fp64 } else { VRegClass::Fp32 }));
        mfunc.push_inst(
            MOp::FpAlu { op: FpAluOp::Fmin, dst, rn: src, rm: Some(src), ra: None, double },
            MInstFlags::NONE,
        );
        dst
    }
}

pub(super) fn emit_vec_splat_raw(mfunc: &mut MFunc<'_>, dst: VReg, source: MReg, kind: SplatKind) {
    let (op, elem_size) = match kind {
        SplatKind::Int { elem_size } => (VecAluOp::DupGen, elem_size),
        SplatKind::Float { elem_size } => (VecAluOp::DupElem0, elem_size),
        SplatKind::Identity128 => (VecAluOp::Mov, 0),
    };
    push_vec_alu(mfunc, dst, op, source, None, elem_size);
}

pub(super) fn emit_q128_select_raw(
    mfunc: &mut MFunc<'_>, dst: VReg, tr: MReg, fr: MReg, vf: u32, cond: MCond,
) {
    let mask = mfunc.alloc_vreg(VRegClass::Gpr64);
    let cs = mfunc.push_inst(
        MOp::Csinv { dst: MReg::V(mask), rn: MReg::XZR, rm: MReg::XZR, cond: cond.invert(), wide: true },
        MInstFlags::NONE,
    );
    mfunc.set_vflag_use(cs, vf);
    emit_vec_splat_raw(mfunc, dst, MReg::V(mask), SplatKind::Int { elem_size: 3 });
    push_vec_alu(mfunc, dst, VecAluOp::Bsl, tr, Some(fr), 0);
}

fn splat_u64_word(mfunc: &mut MFunc<'_>, word: u64) -> VReg {
    let gpr = emit_materialize_int_const(mfunc, word, true);
    let dst = mfunc.alloc_vreg(VRegClass::Vec128);
    push_vec_alu(mfunc, dst, VecAluOp::DupGen, MReg::V(gpr), None, 3);
    dst
}

pub(super) fn vec_constant_bytes(ty: Ty, words: &[u32]) -> Option<[u8; 16]> {
    conversion_vector_kind(ty)?;
    if words.is_empty() || words.len() != to_idx(ty.const_words()) {
        return None;
    }
    let mut bytes = [0; 16];
    if ty.lane() == Ty::I1 {
        let width = 1usize << mask_size(ty)?;
        let bits = *words.first()?;
        for (i, lane) in bytes.chunks_exact_mut(width).take(to_idx(ty.lanes())).enumerate() {
            if bits & (1 << i) != 0 {
                lane.fill(0xff);
            }
        }
    } else {
        for (chunk, word) in bytes.chunks_exact_mut(4).zip(words) {
            chunk.copy_from_slice(&word.to_le_bytes());
        }
    }
    Some(bytes)
}

pub(crate) fn materialize_vec16_bytes_raw(mfunc: &mut MFunc<'_>, bytes: [u8; 16]) -> VReg {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = bytes;
    let lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
    let hi = u64::from_le_bytes([i, j, k, l, m, n, o, p]);
    if lo == 0 && hi == 0 {
        let v = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_zero(mfunc, v);
        return v;
    }
    let v_lo = splat_u64_word(mfunc, lo);
    if lo == hi {
        return v_lo;
    }
    let v_hi = splat_u64_word(mfunc, hi);
    let dst = mfunc.alloc_vreg(VRegClass::Vec128);
    push_vec_alu(mfunc, dst, VecAluOp::Ext { imm4: 8 }, MReg::V(v_lo), Some(MReg::V(v_hi)), 0);
    dst
}

pub(crate) fn emit_vec_extract_raw(mfunc: &mut MFunc<'_>, dst: VReg, src_r: MReg, kind: SplatKind, lane: u8) {
    let (op, rm, size) = match kind {
        SplatKind::Int { elem_size } => (VecAluOp::UmovLane { lane }, None, elem_size),
        SplatKind::Float { .. } if lane == 0 => (VecAluOp::Mov, None, 0),
        SplatKind::Float { elem_size } => (VecAluOp::Ext { imm4: lane << elem_size }, Some(src_r), 0),
        SplatKind::Identity128 => (VecAluOp::Mov, None, 0),
    };
    push_vec_alu(mfunc, dst, op, src_r, rm, size);
}

pub(super) fn emit_vec_insert_raw(mfunc: &mut MFunc<'_>, dst: VReg, vs: MReg, lane_value: MReg, kind: SplatKind, lane_u8: u8) {
    let (op, size) = match kind {
        SplatKind::Int { elem_size } => (VecAluOp::InsGpr { lane: lane_u8 }, elem_size),
        SplatKind::Float { elem_size } => (VecAluOp::InsElem0 { lane: lane_u8 }, elem_size),
        SplatKind::Identity128 => return push_vec_alu(mfunc, dst, VecAluOp::Mov, lane_value, None, 0),
    };
    push_vec_alu(mfunc, dst, VecAluOp::Mov, vs, None, 0);
    push_vec_alu(mfunc, dst, op, lane_value, None, size);
}

pub(super) fn emit_fcmp_bool(mfunc: &mut MFunc<'_>, next_vflag: &mut u32, dst: VReg, fc: FloatCond, rn: MReg, rm: MReg, double: bool) {
    if matches!(fc, FloatCond::False | FloatCond::True) {
        mfunc.push_inst(
            MOp::MovImm { dst: MReg::V(dst), imm: u64::from(fc == FloatCond::True), wide: false },
            MInstFlags::REMATERIALIZABLE,
        );
        return;
    }
    let (_, vf) = push_flag_writer_raw(mfunc, next_vflag, MOp::FpCmp { rn, rm, double }, MInstFlags::NONE);
    if let Some(mc) = float_cond_to_mcond(fc) {
        emit_cset_raw(mfunc, dst, vf, mc);
        return;
    }
    // Ordered unequal = less or greater. Unordered equal = equal or NaN.
    let (c1, c2) = if fc == FloatCond::One { (MCond::Mi, MCond::Gt) } else { (MCond::Eq, MCond::Vs) };
    let t1 = mfunc.alloc_vreg(VRegClass::Gpr32);
    emit_cset_raw(mfunc, t1, vf, c1);
    let t2 = mfunc.alloc_vreg(VRegClass::Gpr32);
    emit_cset_raw(mfunc, t2, vf, c2);
    mfunc.push_inst(
        MOp::LogicalReg {
            dst: MReg::V(dst), rn: MReg::V(t1), rm: MReg::V(t2), shift: None,
            invert_rm: false, kind: LogicalKind::Orr, wide: false,
        },
        MInstFlags::NONE,
    );
}

pub(super) fn emit_vec_fcmp_raw(
    mfunc: &mut MFunc<'_>, next_vflag: &mut u32, dst: VReg, fc: FloatCond,
    ty: Ty, (ar, br): (MReg, MReg), mask: Ty,
) -> Result<(), &'static str> {
    let Some(kind @ SplatKind::Float { elem_size }) = conversion_vector_kind(ty) else {
        return Err("invalid fcmp lanes");
    };
    let double = elem_size == 3;
    let class = if double { VRegClass::Fp64 } else { VRegClass::Fp32 };
    let size = mask_size(mask).ok_or("invalid fcmp mask")?;
    let lanes = u8_of(ty.lanes()).ok_or("invalid fixed SIMD width")?;
    for lane in 0..lanes {
        let lhs = mfunc.alloc_vreg(class);
        let rhs = mfunc.alloc_vreg(class);
        emit_vec_extract_raw(mfunc, lhs, ar, kind, lane);
        emit_vec_extract_raw(mfunc, rhs, br, kind, lane);
        let bit = mfunc.alloc_vreg(VRegClass::Gpr32);
        emit_fcmp_bool(mfunc, next_vflag, bit, fc, MReg::V(lhs), MReg::V(rhs), double);
        let value = canonical_mask_lane(mfunc, MReg::V(bit), size);
        let insert = if lane == 0 { VecAluOp::DupGen } else { VecAluOp::InsGpr { lane } };
        push_vec_alu(mfunc, dst, insert, value, None, size);
    }
    Ok(())
}

pub(super) fn emit_vec_icmp_raw(mfunc: &mut MFunc<'_>, dst: VReg, ic: IntCond, ar: MReg, br: MReg, elem_size: u8) {
    let (vec_op, rn, rm, invert) = match ic {
        IntCond::Eq => (VecAluOp::Cmeq, ar, br, false),
        IntCond::Ne => (VecAluOp::Cmeq, ar, br, true),
        IntCond::Sgt => (VecAluOp::Cmgt, ar, br, false),
        IntCond::Sge => (VecAluOp::Cmge, ar, br, false),
        IntCond::Slt => (VecAluOp::Cmgt, br, ar, false),
        IntCond::Sle => (VecAluOp::Cmge, br, ar, false),
        IntCond::Ugt => (VecAluOp::Cmhi, ar, br, false),
        IntCond::Uge => (VecAluOp::Cmhs, ar, br, false),
        IntCond::Ult => (VecAluOp::Cmhi, br, ar, false),
        IntCond::Ule => (VecAluOp::Cmhs, br, ar, false),
    };
    let cmp_dst = if invert { mfunc.alloc_vreg(VRegClass::Vec128) } else { dst };
    push_vec_alu(mfunc, cmp_dst, vec_op, rn, Some(rm), elem_size);
    if invert {
        push_vec_alu(mfunc, dst, VecAluOp::Not, MReg::V(cmp_dst), None, 0);
    }
}

fn materialize_vec16_bytes_cached<'a>(
    mfunc: &mut MFunc<'a>,
    cache: &mut ScratchVecGuard<'a, ([u8; 16], MBlock, VReg)>,
    block: MBlock,
    bytes: [u8; 16],
) -> VReg {
    if let Some(&(_, _, cached)) = cache.as_slice()
        .iter()
        .rev()
        .take(8)
        .find(|&&(b, blk, _)| blk == block && b == bytes)
    {
        return cached;
    }
    let v = materialize_vec16_bytes_raw(mfunc, bytes);
    if cache.as_slice().last().is_some_and(|&(_, blk, _)| blk != block) {
        cache.0.clear();
    }
    if cache.len() < 16 {
        with alloc = cache.allocator() { cache.0.push((bytes, block, v)); }
    }
    v
}

pub(super) fn emit_vec_shuffle_raw<'a>(
    mfunc: &mut MFunc<'a>,
    ar: MReg,
    br: MReg,
    byte_idx: [u8; 16],
    mut materialize: impl FnMut(&mut MFunc<'a>, [u8; 16]) -> VReg,
) -> MReg {
    // A contiguous window into a || b (wrapping at 32) is an alias or one EXT.
    let [start, ..] = byte_idx;
    if byte_idx.iter().zip(0u8..16).all(|(&v, k)| v == (start + k) % 32) {
        let (rn, rm) = if start < 16 { (ar, br) } else { (br, ar) };
        let imm4 = start % 16;
        if imm4 == 0 {
            return rn;
        }
        let dst = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_alu(mfunc, dst, VecAluOp::Ext { imm4 }, rn, Some(rm), 0);
        return MReg::V(dst);
    }

    let all_a = byte_idx.iter().all(|&v| v < 16);
    let all_b = byte_idx.iter().all(|&v| v >= 16);
    let dst = mfunc.alloc_vreg(VRegClass::Vec128);
    if all_a || all_b {
        let (src, indices) = if all_a {
            (ar, byte_idx)
        } else {
            (br, byte_idx.map(|v| v - 16))
        };
        // REV reverses lanes within each group, preserving bytes within a lane.
        // Thus index k maps to k XOR (group_bytes - lane_bytes).
        let [xor, ..] = indices;
        let reverse = match xor {
            1 => Some((VecAluOp::Rev16, 0)),
            2 => Some((VecAluOp::Rev32, 1)),
            3 => Some((VecAluOp::Rev32, 0)),
            4 => Some((VecAluOp::Rev64, 2)),
            6 => Some((VecAluOp::Rev64, 1)),
            7 => Some((VecAluOp::Rev64, 0)),
            _ => None,
        };
        match reverse {
            Some((op, size)) if indices.iter().zip(0u8..16).all(|(&v, k)| v == (k ^ xor)) => {
                push_vec_alu(mfunc, dst, op, src, None, size);
            }
            Some(_) | None => {
                let idx = materialize(mfunc, indices);
                push_vec_alu(mfunc, dst, VecAluOp::Tbl1, src, Some(MReg::V(idx)), 0);
            }
        }
    } else {
        // Two independent TBL1s avoid consecutive-register constraints. Out-of-range
        // indices zero the bytes supplied by the other table.
        let mut a_idx = [0xffu8; 16];
        let mut b_idx = [0xffu8; 16];
        for ((&v, a_slot), b_slot) in byte_idx.iter().zip(a_idx.iter_mut()).zip(b_idx.iter_mut()) {
            if v < 16 {
                *a_slot = v;
            } else {
                *b_slot = v - 16;
            }
        }
        let va_idx = materialize(mfunc, a_idx);
        let vb_idx = materialize(mfunc, b_idx);
        let ta = mfunc.alloc_vreg(VRegClass::Vec128);
        let tb = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_alu(mfunc, ta, VecAluOp::Tbl1, ar, Some(MReg::V(va_idx)), 0);
        push_vec_alu(mfunc, tb, VecAluOp::Tbl1, br, Some(MReg::V(vb_idx)), 0);
        push_vec_alu(mfunc, dst, VecAluOp::Orr, MReg::V(ta), Some(MReg::V(tb)), 0);
    }
    MReg::V(dst)
}

/// Shared scalar `Load` (masking `I1` to low bit and attaching `MNoteKind::Volatile`).
pub(super) fn emit_scalar_load_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    addr: AddrMode,
    ty: Ty,
    is_vol: bool,
) {
    let Ok(()) = emit_scalar_load_sink(&mut MFuncRefSink::new(mfunc), dst, addr, ty, is_vol);
}

/// Shared scalar `Store` (attaching `MNoteKind::Volatile` when requested) over any [`MInstSink`].
fn emit_scalar_store_sink<'a, S: MInstSink<'a>>(
    sink: &mut S,
    val: MReg,
    addr: AddrMode,
    ty: Ty,
    is_vol: bool,
) -> Result<(), S::Error> {
    let size = mem_size_for_ty(ty).unwrap_or(MemSize::X64);
    let mflags = if is_vol { MInstFlags::MEM_WRITE.union(MInstFlags::VOLATILE) } else { MInstFlags::MEM_WRITE };
    let vol_notes: &[MNoteKind] = if is_vol { &[MNoteKind::Volatile] } else { &[] };
    sink.emit_inst(MOp::Str { src: val, addr, size }, mflags, vol_notes)
}

/// Shared scalar `Store` (attaching `MNoteKind::Volatile` when requested).
pub(super) fn emit_scalar_store_raw(
    mfunc: &mut MFunc<'_>,
    val: MReg,
    addr: AddrMode,
    ty: Ty,
    is_vol: bool,
) {
    let Ok(()) = emit_scalar_store_sink(&mut MFuncRefSink::new(mfunc), val, addr, ty, is_vol);
}

// Descending widths leave at most one piece of each scalar size after the Q stores.
const BULK_PIECES: [(u8, MemSize, VRegClass); 5] = [
    (16, MemSize::Q128, VRegClass::Vec128),
    (8, MemSize::X64, VRegClass::Gpr64),
    (4, MemSize::W32, VRegClass::Gpr32),
    (2, MemSize::H16, VRegClass::Gpr32),
    (1, MemSize::B8, VRegClass::Gpr32),
];

/// At most seven full words plus a 4/2/1-byte tail, or eight full words.
pub(crate) fn tpde_bulk_len(view: &View<'_>, value: Value) -> Option<u32> {
    let len = u32::try_from(view_iconst_u64(view, value)?).ok()?;
    (len <= 64).then_some(len)
}

/// Read every piece before the first store so overlapping moves need no direction test.
/// No overread, vector register or implicit libc dependency, even for odd sizes.
fn emit_tpde_bulk(
    sink: &mut DirectEncodeSink<'_>,
    dst: MReg,
    src: MReg,
    mut len: u32,
    fill: bool,
) -> Result<(), TierError> {
    if len == 0 {
        return Ok(());
    }
    let count = len / 8 + (len % 8).count_ones();
    sink.note_extra_uses(dst, count - 1);
    let mut repeated = src;
    if !fill {
        sink.note_extra_uses(src, count - 1);
    } else if len > 1 && src != MReg::XZR {
        // Memset's byte operand is a canonical zero-extended I8.
        let ones = emit_materialize_int_const_sink(sink, 0x0101_0101_0101_0101, true, 1)?;
        repeated = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr64, count));
        emit_plain(sink, MOp::Mul { dst: repeated, rn: src, rm: MReg::V(ones), wide: true })?;
    }
    let mut pieces = [(0, MemSize::B8, MReg::XZR); 10];
    let mut off = 0;
    let mut used = 0;
    for &(bytes, size, class) in BULK_PIECES.iter().skip(1) {
        while len >= u32::from(bytes) {
            let value = if fill {
                repeated
            } else {
                let tmp = MReg::V(sink.alloc_temp_vreg(class, 1));
                let addr = AddrMode::BaseOff { base: src, off };
                sink.emit_inst(MOp::Ldr { dst: tmp, addr, size, signed: false }, MInstFlags::MEM_READ, &[])?;
                tmp
            };
            *pieces.get_mut(used).ok_or(TierError::TooLarge {
                tier: TierName::Fast, what: "inline bulk piece count",
            })? = (off, size, value);
            used += 1;
            off += i32::from(bytes);
            len -= u32::from(bytes);
        }
    }
    for &(off, size, src) in pieces.iter().take(used) {
        let addr = AddrMode::BaseOff { base: dst, off };
        sink.emit_inst(MOp::Str { src, addr, size }, MInstFlags::MEM_WRITE, &[])?;
    }
    Ok(())
}

fn push_bulk_store(mfunc: &mut MFunc<'_>, base: MReg, off: i32, size: MemSize, src: MReg) {
    mfunc.push_inst(
        MOp::Str { src, addr: AddrMode::BaseOff { base, off }, size },
        MInstFlags::MEM_WRITE,
    );
}

/// The consumer either stores each piece immediately or saves it for an overlapping move.
fn load_bulk_pieces<'a>(
    mfunc: &mut MFunc<'a>,
    base: MReg,
    mut rem: u64,
    mut consume: impl FnMut(&mut MFunc<'a>, i32, MemSize, VReg),
) {
    let mut off = 0;
    for (bytes, size, class) in BULK_PIECES {
        while rem >= u64::from(bytes) {
            let tmp = mfunc.alloc_vreg(class);
            mfunc.push_inst(
                MOp::Ldr { dst: MReg::V(tmp), addr: AddrMode::BaseOff { base, off }, size, signed: false },
                MInstFlags::MEM_READ,
            );
            consume(mfunc, off, size, tmp);
            off += i32::from(bytes);
            rem -= u64::from(bytes);
        }
    }
}

/// Shared inline constant-length `Memcpy` (`len <= INLINE_BULK_MAX`).
pub(super) fn emit_const_memcpy_inline_raw(mfunc: &mut MFunc<'_>, dst: MReg, src: MReg, len: u64) {
    load_bulk_pieces(mfunc, src, len, |func, off, size, tmp| {
        push_bulk_store(func, dst, off, size, MReg::V(tmp));
    });
}

/// Overlap-safe `Memmove` (`len <= INLINE_MEMMOVE_MAX`) loads all pieces before storing any.
pub(super) fn emit_const_memmove_inline_raw(mfunc: &mut MFunc<'_>, dst: MReg, src: MReg, len: u64) -> Result<(), &'static str> {
    if len > INLINE_MEMMOVE_MAX {
        return Err("inline memmove exceeds its register buffer");
    }
    // Each full Q consumes 16 bytes. The tail uses at most one of each smaller size.
    const MAX_PIECES: usize = blaze_own::blaze_int::Cast::<u64, usize>::truncate(INLINE_MEMMOVE_MAX / 16) + BULK_PIECES.len() - 1;
    let mut pieces = [(0i32, MemSize::B8, VReg(0)); MAX_PIECES];
    let mut count = 0usize;
    load_bulk_pieces(mfunc, src, len, |_, off, size, tmp| {
        if let Some(piece) = pieces.get_mut(count) {
            *piece = (off, size, tmp);
        }
        count += 1;
    });
    for &(off, size, tmp) in pieces.get(..count).ok_or("inline memmove piece count exceeds buffer")? {
        push_bulk_store(mfunc, dst, off, size, MReg::V(tmp));
    }
    Ok(())
}

fn memset_byte(mfunc: &mut MFunc<'_>, byte_reg: MReg, byte_const: Option<u64>) -> MReg {
    if let Some(c) = byte_const {
        MReg::V(emit_materialize_int_const(mfunc, c & 0xff, false))
    } else {
        byte_reg
    }
}

/// Shared inline constant-length `Memset` (`len <= INLINE_BULK_MAX`) using NEON Q128 + GPR stores.
pub(super) fn emit_const_memset_inline_raw(
    mfunc: &mut MFunc<'_>,
    dst: MReg,
    byte_reg: MReg,
    byte_const: Option<u64>,
    len: u64,
) {
    let is_zero = byte_const == Some(0);
    let mut off = 0;
    let mut rem = len;
    let mut v_fill = None;
    if rem >= 16 {
        let vf = mfunc.alloc_vreg(VRegClass::Vec128);
        if is_zero {
            push_vec_zero(mfunc, vf);
        } else {
            let src = memset_byte(mfunc, byte_reg, byte_const);
            push_vec_alu(mfunc, vf, VecAluOp::DupGen, src, None, 0);
        }
        v_fill = Some(vf);
        while rem >= 16 {
            push_bulk_store(mfunc, dst, off, MemSize::Q128, MReg::V(vf));
            off += 16;
            rem -= 16;
        }
    }

    if rem == 0 {
        return;
    }
    const ONES: u64 = 0x0101_0101_0101_0101;
    let g_fill = if is_zero {
        MReg::XZR
    } else if rem == 1 {
        memset_byte(mfunc, byte_reg, byte_const)
    } else if let Some(vf) = v_fill {
        let g = mfunc.alloc_vreg(VRegClass::Gpr64);
        push_vec_alu(mfunc, g, VecAluOp::UmovLane { lane: 0 }, MReg::V(vf), None, 3);
        MReg::V(g)
    } else if let Some(b_c) = byte_const {
        let rep = (b_c & 0xff).wrapping_mul(ONES);
        MReg::V(emit_materialize_int_const(mfunc, rep, true))
    } else {
        let ones = emit_materialize_int_const(mfunc, ONES, true);
        let g = mfunc.alloc_vreg(VRegClass::Gpr64);
        mfunc.push_inst(
            MOp::Mul { dst: MReg::V(g), rn: byte_reg, rm: MReg::V(ones), wide: true },
            MInstFlags::NONE,
        );
        MReg::V(g)
    };
    for (bytes, size, _) in BULK_PIECES {
        if rem >= u64::from(bytes) {
            push_bulk_store(mfunc, dst, off, size, g_fill);
            off += i32::from(bytes);
            rem -= u64::from(bytes);
        }
    }
}

/// Shared scalar `{T, i1}` overflow arithmetic (`UaddOverflow`..`SmulOverflow`) across `I1..=I64`.
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 overflow emitter shared by misel::Selector and DirectFastIselSink"
)]
pub(super) fn emit_scalar_overflow_raw(
    mfunc: &mut MFunc<'_>,
    next_vflag: &mut u32,
    val_v: VReg,
    flag_v: VReg,
    op: Op,
    ar: MReg,
    br: MReg,
    b_imm12: Option<(u16, bool)>,
    w: u32,
) {
    let wide = w == 64;
    let dst = MReg::V(val_v);
    let native = matches!(w, 32 | 64);
    // Unsigned subtraction reports borrow even for zero-extended subword operands.
    if op == Op::UsubOverflow
        || (native && matches!(op, Op::UaddOverflow | Op::SaddOverflow | Op::SsubOverflow))
    {
        let raw = if w < 32 { MReg::V(mfunc.alloc_vreg(VRegClass::Gpr32)) } else { dst };
        let (imm, cond) = if op == Op::UsubOverflow {
            (b_imm12, MCond::Lo)
        } else if op == Op::UaddOverflow {
            (b_imm12, MCond::Hs)
        } else {
            (None, MCond::Vs)
        };
        let sub = matches!(op, Op::UsubOverflow | Op::SsubOverflow);
        let arith = scalar_add_sub_op(raw, (ar, br), imm, wide, sub, true);
        emit_overflow_flag(mfunc, next_vflag, flag_v, arith, cond);
        if w < 32 {
            emit_narrow_mask_raw(mfunc, dst, raw, w);
        }
    } else if op == Op::UaddOverflow {
        let raw = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr32));
        mfunc.push_inst(scalar_add_sub_op(raw, (ar, br), None, false, false, false), MInstFlags::NONE);
        emit_narrow_mask_raw(mfunc, dst, raw, w);
        let immr = u8_of(w).unwrap_or(8);
        mfunc.push_inst(
            MOp::Ubfm { dst: MReg::V(flag_v), rn: raw, immr, imms: 31, wide: false },
            MInstFlags::NONE,
        );
    } else if wide && matches!(op, Op::UmulOverflow | Op::SmulOverflow) {
        let hi = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
        mfunc.push_inst(MOp::Mul { dst, rn: ar, rm: br, wide: true }, MInstFlags::NONE);
        let cmp = if op == Op::UmulOverflow {
            mfunc.push_inst(MOp::Umulh { dst: hi, rn: ar, rm: br }, MInstFlags::NONE);
            MOp::CmpImm { rn: hi, imm12: 0, shift12: false, wide: true }
        } else {
            mfunc.push_inst(MOp::Smulh { dst: hi, rn: ar, rm: br }, MInstFlags::NONE);
            let sign = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
            mfunc.push_inst(
                MOp::Sbfm { dst: sign, rn: dst, immr: 63, imms: 63, wide: true },
                MInstFlags::NONE,
            );
            MOp::CmpReg { rn: hi, rm: sign, shift: None, wide: true }
        };
        emit_overflow_flag(mfunc, next_vflag, flag_v, cmp, MCond::Ne);
    } else if op == Op::UmulOverflow {
        let prod_wide = w == 32;
        let prod = MReg::V(mfunc.alloc_vreg(if prod_wide { VRegClass::Gpr64 } else { VRegClass::Gpr32 }));
        mfunc.push_inst(MOp::Mul { dst: prod, rn: ar, rm: br, wide: prod_wide }, MInstFlags::NONE);
        let cmp = if prod_wide {
            mfunc.push_inst(MOp::Mov { dst, src: prod, wide: false }, MInstFlags::NONE);
            let hi = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
            mfunc.push_inst(
                MOp::Ubfm { dst: hi, rn: prod, immr: 32, imms: 63, wide: true },
                MInstFlags::NONE,
            );
            MOp::CmpImm { rn: hi, imm12: 0, shift12: false, wide: true }
        } else {
            emit_narrow_mask_raw(mfunc, dst, prod, w);
            MOp::CmpReg { rn: prod, rm: dst, shift: None, wide: false }
        };
        emit_overflow_flag(mfunc, next_vflag, flag_v, cmp, MCond::Ne);
    } else {
        // Signed narrow arithmetic overflows if sign-extending the truncated result changes it.
        let full = op == Op::SmulOverflow && w == 32;
        let rn = emit_sign_extend_raw(mfunc, ar, w, full);
        let rm = emit_sign_extend_raw(mfunc, br, w, full);
        let raw = MReg::V(mfunc.alloc_vreg(if full { VRegClass::Gpr64 } else { VRegClass::Gpr32 }));
        let arith = if matches!(op, Op::SaddOverflow | Op::SsubOverflow) {
            scalar_add_sub_op(raw, (rn, rm), None, false, op == Op::SsubOverflow, false)
        } else {
            MOp::Mul { dst: raw, rn, rm, wide: full }
        };
        mfunc.push_inst(arith, MInstFlags::NONE);
        let sext = emit_sign_extend_raw(mfunc, raw, w, full);
        let cmp = MOp::CmpReg { rn: raw, rm: sext, shift: None, wide: full };
        emit_overflow_flag(mfunc, next_vflag, flag_v, cmp, MCond::Ne);
        if full {
            mfunc.push_inst(MOp::Mov { dst, src: raw, wide: false }, MInstFlags::NONE);
        } else {
            emit_narrow_mask_raw(mfunc, dst, raw, w);
        }
    }
}

fn emit_overflow_flag(mfunc: &mut MFunc<'_>, next_vflag: &mut u32, flag: VReg, op: MOp, cond: MCond) {
    let (_, vf) = push_flag_writer_raw(mfunc, next_vflag, op, MInstFlags::NONE);
    emit_cset_raw(mfunc, flag, vf, cond);
}

fn push_atomic(mfunc: &mut MFunc<'_>, op: MOp, access: MInstFlags) {
    let mi = mfunc.push_inst(op, access.union(MInstFlags::VOLATILE).union(MInstFlags::PINNED));
    mfunc.attach_note(mi, MNoteKind::Volatile);
}

/// Shared `Op::AtomicLoad` lowering (Relaxed -> volatile `ldr`; Acquire/SeqCst -> `ldar`).
pub(super) fn emit_atomic_load_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    ptr_r: MReg,
    size: MemSize,
    bits: u32,
    flags: Flags,
) {
    let result = if bits == 1 { MReg::V(mfunc.alloc_vreg(VRegClass::Gpr32)) } else { MReg::V(dst) };
    if matches!(flags.ordering(), Some(Ordering::Relaxed) | None) {
        let addr = AddrMode::BaseOff { base: ptr_r, off: 0 };
        push_atomic(mfunc, MOp::Ldr { dst: result, addr, size, signed: false }, MInstFlags::MEM_READ);
    } else {
        let op = MOp::Ldar { dst: result, base: ptr_r, size };
        push_atomic(mfunc, op, MInstFlags::MEM_READ.union(MInstFlags::MEM_BARRIER));
    }
    if bits == 1 {
        emit_narrow_mask_raw(mfunc, MReg::V(dst), result, 1);
    }
}

/// Physical byte stores must never publish i1 padding, even after NAND or overflow.
fn atomic_store_value(mfunc: &mut MFunc<'_>, src: MReg, bits: u32) -> MReg {
    if bits != 1 {
        return src;
    }
    let dst = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr32));
    emit_narrow_mask_raw(mfunc, dst, src, 1);
    dst
}

/// Shared `Op::AtomicStore` lowering (Relaxed -> volatile `str`; Release/SeqCst -> `stlr`).
pub(super) fn emit_atomic_store_raw(
    mfunc: &mut MFunc<'_>,
    val_r: MReg,
    ptr_r: MReg,
    size: MemSize,
    bits: u32,
    flags: Flags,
) {
    let val_r = atomic_store_value(mfunc, val_r, bits);
    if matches!(flags.ordering(), Some(Ordering::Relaxed) | None) {
        let addr = AddrMode::BaseOff { base: ptr_r, off: 0 };
        push_atomic(mfunc, MOp::Str { src: val_r, addr, size }, MInstFlags::MEM_WRITE);
    } else {
        let op = MOp::Stlr { src: val_r, base: ptr_r, size };
        push_atomic(mfunc, op, MInstFlags::MEM_WRITE.union(MInstFlags::MEM_BARRIER));
    }
}

/// Shared `Op::Fence` lowering (`dmb ishld` / `dmb ish` / compiler barrier).
pub(super) fn emit_fence_raw(mfunc: &mut MFunc<'_>, flags: Flags) {
    if flags.contains(Flags::SINGLE_THREAD) {
        mfunc.push_inst(MOp::Nop, MInstFlags::MEM_BARRIER.union(MInstFlags::PINNED));
        return;
    }
    let ord = flags.ordering();
    let barrier = if matches!(ord, Some(Ordering::Acquire)) {
        Barrier::IshLd
    } else if matches!(ord, Some(Ordering::Release | Ordering::AcqRel | Ordering::SeqCst)) {
        Barrier::Ish
    } else {
        return;
    };
    push_atomic_barrier(mfunc, enc::dmb(barrier));
}

fn push_atomic_barrier(mfunc: &mut MFunc<'_>, word: u32) {
    mfunc.push_inst(
        MOp::RawWord {
            word,
            defs_gpr: 0,
            uses_gpr: 0,
            defs_fp: 0,
            uses_fp: 0,
            writes_flags: false,
            reads_flags: false,
            is_mem_barrier: true,
        },
        MInstFlags::MEM_BARRIER.union(MInstFlags::PINNED),
    );
}

fn rmw_order(flags: Flags) -> (bool, bool) {
    let ord = flags.ordering().unwrap_or(Ordering::SeqCst);
    let acq = matches!(ord, Ordering::Acquire | Ordering::AcqRel | Ordering::SeqCst);
    let rel = matches!(ord, Ordering::Release | Ordering::AcqRel | Ordering::SeqCst);
    (acq, rel)
}

fn push_lse(mfunc: &mut MFunc<'_>, op: MOp) {
    let access = MInstFlags::MEM_READ.union(MInstFlags::MEM_WRITE).union(MInstFlags::MEM_BARRIER);
    push_atomic(mfunc, op, access);
}

fn push_store_exclusive(
    mfunc: &mut MFunc<'_>,
    src: MReg,
    base: MReg,
    size: MemSize,
    rel: bool,
    retry: MBlock,
) {
    let status = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr32));
    let store = MOp::Stxr { status, src, base, size, rel };
    push_atomic(mfunc, store, MInstFlags::MEM_WRITE.union(MInstFlags::MEM_BARRIER));
    mfunc.push_inst(MOp::Cbnz { rt: status, target: retry, wide: false }, MInstFlags::TERMINATOR);
}

// A success path can jump to the join while the failure block comes next in layout.
fn finish_and_begin(mfunc: &mut MFunc<'_>, cur: &mut MBlock, target: MBlock, next: MBlock) {
    mfunc.push_inst(MOp::B { target }, MInstFlags::TERMINATOR);
    mfunc.end_block(*cur);
    mfunc.begin_block(next);
    *cur = next;
}

fn push_cmp_reg(mfunc: &mut MFunc<'_>, next_vflag: &mut u32, rn: MReg, rm: MReg, wide: bool) -> u32 {
    let op = MOp::CmpReg { rn, rm, shift: None, wide };
    push_flag_writer_raw(mfunc, next_vflag, op, MInstFlags::NONE).1
}

/// Shared `Op::AtomicRmw` lowering (single-instruction FEAT_LSE except `i1` and `Nand`,
/// else pure-SSA `ldxr`/`stxr` LL/SC loop).
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 atomic-RMW emitter shared by misel::Selector and DirectFastIselSink"
)]
pub(super) fn emit_atomic_rmw_raw(
    mfunc: &mut MFunc<'_>,
    cur_blk: &mut MBlock,
    next_vflag: &mut u32,
    mut alloc_block: impl FnMut(&mut MFunc<'_>) -> MBlock,
    dst: VReg,
    kind: AtomicRmw,
    ptr_r: MReg,
    val_r: MReg,
    size: MemSize,
    bits: u32,
    flags: Flags,
    has_lse: bool,
) {
    let (acq, rel) = rmw_order(flags);
    let is_64 = bits == 64;
    let cls = if is_64 { VRegClass::Gpr64 } else { VRegClass::Gpr32 };
    let old = MReg::V(dst);

    let lse = if has_lse && bits != 1 {
        match kind {
            AtomicRmw::Xchg => Some((MLseOp::Swp, val_r)),
            AtomicRmw::Add => Some((MLseOp::Add, val_r)),
            AtomicRmw::Sub => {
                let neg = MReg::V(mfunc.alloc_vreg(cls));
                let sub = scalar_add_sub_op(neg, (MReg::XZR, val_r), None, is_64, true, false);
                mfunc.push_inst(sub, MInstFlags::NONE);
                Some((MLseOp::Add, neg))
            }
            AtomicRmw::And => {
                let inv = MReg::V(mfunc.alloc_vreg(cls));
                mfunc.push_inst(MOp::Mvn { dst: inv, rm: val_r, shift: None, wide: is_64 }, MInstFlags::NONE);
                Some((MLseOp::Clr, inv))
            }
            AtomicRmw::Or => Some((MLseOp::Set, val_r)),
            AtomicRmw::Xor => Some((MLseOp::Eor, val_r)),
            AtomicRmw::Max => Some((MLseOp::Smax, val_r)),
            AtomicRmw::Min => Some((MLseOp::Smin, val_r)),
            AtomicRmw::Umax => Some((MLseOp::Umax, val_r)),
            AtomicRmw::Umin => Some((MLseOp::Umin, val_r)),
            AtomicRmw::Nand => None,
        }
    } else {
        None
    };
    if let Some((lse_op, eff_val)) = lse {
        push_lse(mfunc, MOp::LseRmw { op: lse_op, dst: old, val: eff_val, base: ptr_r, size, acq, rel });
        return;
    }

    // Unlike signed compares (extended below), unsigned compares read the full
    // register. Ignore bits outside the operand's logical width.
    let val_r = if bits < 32 && matches!(kind, AtomicRmw::Umin | AtomicRmw::Umax) {
        let narrow = MReg::V(mfunc.alloc_vreg(cls));
        emit_narrow_mask_raw(mfunc, narrow, val_r, bits);
        narrow
    } else {
        val_r
    };
    let retry_blk = alloc_block(mfunc);
    let done_blk = alloc_block(mfunc);
    finish_and_begin(mfunc, cur_blk, retry_blk, retry_blk);
    let raw = if bits == 1 { MReg::V(mfunc.alloc_vreg(cls)) } else { old };
    push_atomic(mfunc, MOp::Ldxr { dst: raw, base: ptr_r, size, acq }, MInstFlags::MEM_READ);
    if bits == 1 {
        emit_narrow_mask_raw(mfunc, old, raw, 1);
    }

    let new_r: MReg = match kind {
        AtomicRmw::Xchg => val_r,
        AtomicRmw::Add | AtomicRmw::Sub => {
            let result = MReg::V(mfunc.alloc_vreg(cls));
            let op = scalar_add_sub_op(result, (old, val_r), None, is_64, kind == AtomicRmw::Sub, false);
            mfunc.push_inst(op, MInstFlags::NONE);
            result
        }
        AtomicRmw::And | AtomicRmw::Or | AtomicRmw::Xor | AtomicRmw::Nand => {
            let lk = if kind == AtomicRmw::Or {
                LogicalKind::Orr
            } else if kind == AtomicRmw::Xor {
                LogicalKind::Eor
            } else {
                LogicalKind::And
            };
            let result = MReg::V(mfunc.alloc_vreg(cls));
            mfunc.push_inst(
                MOp::LogicalReg { dst: result, rn: old, rm: val_r, shift: None, invert_rm: false, kind: lk, wide: is_64 },
                MInstFlags::NONE,
            );
            if kind == AtomicRmw::Nand {
                let inv = MReg::V(mfunc.alloc_vreg(cls));
                mfunc.push_inst(MOp::Mvn { dst: inv, rm: result, shift: None, wide: is_64 }, MInstFlags::NONE);
                inv
            } else {
                result
            }
        }
        AtomicRmw::Max | AtomicRmw::Min | AtomicRmw::Umax | AtomicRmw::Umin => {
            let signed = matches!(kind, AtomicRmw::Max | AtomicRmw::Min);
            let max = matches!(kind, AtomicRmw::Max | AtomicRmw::Umax);
            let cond = match (signed, max) {
                (true, true) => MCond::Gt,
                (true, false) => MCond::Lt,
                (false, true) => MCond::Hi,
                (false, false) => MCond::Lo,
            };
            let (lhs, rhs) = if signed && bits < 64 {
                (emit_sign_extend_raw(mfunc, old, bits, true), emit_sign_extend_raw(mfunc, val_r, bits, true))
            } else {
                (old, val_r)
            };
            let cmp_wide = is_64 || (signed && bits < 64);
            let vf = push_cmp_reg(mfunc, next_vflag, lhs, rhs, cmp_wide);
            let result = MReg::V(mfunc.alloc_vreg(cls));
            let op = MOp::Csel { dst: result, rn: old, rm: val_r, cond, wide: is_64 };
            let cs = mfunc.push_inst(op, MInstFlags::NONE);
            mfunc.set_vflag_use(cs, vf);
            result
        }
    };
    let new_r = atomic_store_value(mfunc, new_r, bits);
    push_store_exclusive(mfunc, new_r, ptr_r, size, rel, retry_blk);
    finish_and_begin(mfunc, cur_blk, done_blk, done_blk);
}

/// Shared `Op::Cmpxchg` lowering producing `(old_v, ok_v)` via FEAT_LSE `cas` or LL/SC loop.
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 cmpxchg emitter shared by misel::Selector and DirectFastIselSink"
)]
pub(super) fn emit_cmpxchg_raw(
    mfunc: &mut MFunc<'_>,
    cur_blk: &mut MBlock,
    next_vflag: &mut u32,
    mut alloc_block: impl FnMut(&mut MFunc<'_>) -> MBlock,
    old_v: VReg,
    ok_v: VReg,
    ptr_r: MReg,
    exp_raw: MReg,
    new_r: MReg,
    size: MemSize,
    vbits: u32,
    flags: Flags,
    has_lse: bool,
) {
    let (succ_acq, rel) = rmw_order(flags);
    let fail = flags.failure().unwrap_or(Ordering::Relaxed);
    let acq = succ_acq || matches!(fail, Ordering::Acquire | Ordering::SeqCst);
    let is_64 = vbits == 64;
    let cls = if is_64 { VRegClass::Gpr64 } else { VRegClass::Gpr32 };

    let old = MReg::V(old_v);
    let exp_narrow = if vbits <= 32 {
        let narrow = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr32));
        emit_atomic_copy(mfunc, narrow, exp_raw, vbits);
        narrow
    } else {
        exp_raw
    };

    // CASB compares padding too, so i1 compares must use a masked exclusive load.
    let new_r = atomic_store_value(mfunc, new_r, vbits);
    if has_lse && vbits != 1 {
        let cas = MReg::V(mfunc.alloc_vreg(cls));
        mfunc.push_inst(MOp::Mov { dst: cas, src: exp_narrow, wide: is_64 }, MInstFlags::NONE);
        push_lse(mfunc, MOp::LseCas { dst_expected: cas, new_val: new_r, base: ptr_r, size, acq, rel });
        emit_atomic_copy(mfunc, old, cas, vbits);
        let vf = push_cmp_reg(mfunc, next_vflag, old, exp_narrow, is_64);
        emit_cset_raw(mfunc, ok_v, vf, MCond::Eq);
        return;
    }

    let retry_blk = alloc_block(mfunc);
    let store_blk = alloc_block(mfunc);
    let succ_blk = alloc_block(mfunc);
    let fail_blk = alloc_block(mfunc);
    let done_blk = alloc_block(mfunc);
    finish_and_begin(mfunc, cur_blk, retry_blk, retry_blk);
    let ld_dst = if vbits < 32 { MReg::V(mfunc.alloc_vreg(VRegClass::Gpr32)) } else { old };
    push_atomic(mfunc, MOp::Ldxr { dst: ld_dst, base: ptr_r, size, acq }, MInstFlags::MEM_READ);
    if vbits < 32 {
        emit_narrow_mask_raw(mfunc, old, ld_dst, vbits);
    }
    let vf = push_cmp_reg(mfunc, next_vflag, old, exp_narrow, is_64);
    let br_ne = mfunc.push_inst(MOp::BCond { cond: MCond::Ne, target: fail_blk }, MInstFlags::TERMINATOR);
    mfunc.set_vflag_use(br_ne, vf);
    finish_and_begin(mfunc, cur_blk, store_blk, store_blk);
    push_store_exclusive(mfunc, new_r, ptr_r, size, rel, retry_blk);
    finish_and_begin(mfunc, cur_blk, succ_blk, succ_blk);
    let one_v = emit_materialize_int_const(mfunc, 1, false);
    mfunc.push_parallel_copy(&[(MReg::V(ok_v), MReg::V(one_v))], MInstFlags::NONE);
    finish_and_begin(mfunc, cur_blk, done_blk, fail_blk);
    push_atomic_barrier(mfunc, 0xd503_3f5f); // `clrex`
    mfunc.push_parallel_copy(&[(MReg::V(ok_v), MReg::XZR)], MInstFlags::NONE);
    finish_and_begin(mfunc, cur_blk, done_blk, done_blk);
}

fn emit_atomic_copy(mfunc: &mut MFunc<'_>, dst: MReg, src: MReg, bits: u32) {
    if bits < 32 {
        emit_narrow_mask_raw(mfunc, dst, src, bits);
    } else {
        mfunc.push_inst(MOp::Mov { dst, src, wide: bits == 64 }, MInstFlags::NONE);
    }
}

/// Shared `Op::TlsAddr` indexed fast-path + `Outside::TlsGetter` slow-path lowering.
#[expect(
    clippy::too_many_arguments,
    reason = "flat stateless AArch64 TLS emitter shared by misel::Selector and DirectFastIselSink"
)]
pub(super) fn emit_tls_addr_raw(
    mfunc: &mut MFunc<'_>,
    cur_blk: &mut MBlock,
    next_vflag: &mut u32,
    mut alloc_block: impl FnMut(&mut MFunc<'_>, bool) -> MBlock,
    targets: &mut TargetTable<'_>,
    names: &dyn Names,
    os: Os,
    inst: usize,
    ref_place: u32,
    res_v: VReg,
) -> Result<(), TierError> {
    let mrs_word = match os {
        Os::MacOs => enc::mrs_tpidrro_el0(enc::X16),
        Os::Linux => enc_tls::mrs_tpidr_el0(enc::X16),
        Os::Device => return Err(refuse(Some(inst), "indexed TLS requires a host thread pointer")),
    };
    let desc_t = targets.intern_outside(Outside::TlsDesc, Space::Static, true, names, inst)?;
    let idx_t = targets.intern_outside(Outside::Tls(ref_place), Space::Tls, false, names, inst)?;
    let getter_t = targets.intern_outside(Outside::TlsGetter, Space::Func, true, names, inst)?;

    let desc_v = mfunc.alloc_vreg(VRegClass::Gpr64);
    emit_got_load_addr_raw(mfunc, desc_v, desc_t);

    let root_raw = tls_load_word(mfunc, AddrMode::BaseOff { base: MReg::V(desc_v), off: blaze_code::tls::DESC_ROOT });
    let root_off = tls_mask_word(mfunc, root_raw, !blaze_code::tls::ROOT_OWN);
    mfunc.push_inst(
        MOp::RawWord {
            word: mrs_word,
            defs_gpr: 1u32 << 16,
            uses_gpr: 0,
            defs_fp: 0,
            uses_fp: 0,
            writes_flags: false,
            reads_flags: false,
            is_mem_barrier: false,
        },
        MInstFlags::PINNED,
    );
    let tp_raw = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
    mfunc.push_inst(MOp::Mov { dst: tp_raw, src: MReg::p(PReg::X16), wide: true }, MInstFlags::PINNED);
    let tp_base = if os == Os::MacOs { tls_mask_word(mfunc, tp_raw, !7u64) } else { tp_raw };

    let root_slot = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
    let add = scalar_add_sub_op(root_slot, (tp_base, root_off), None, true, false, false);
    mfunc.push_inst(add, MInstFlags::NONE);
    let table = tls_load_word(mfunc, AddrMode::BaseOff { base: root_slot, off: 0 });
    let idx_v = mfunc.alloc_vreg(VRegClass::Gpr64);
    emit_got_load_addr_raw(mfunc, idx_v, idx_t);

    let chk_len_blk = alloc_block(mfunc, false);
    let load_slot_blk = alloc_block(mfunc, false);
    let fast_ok_blk = alloc_block(mfunc, false);
    let slow_blk = alloc_block(mfunc, true);
    let join_blk = alloc_block(mfunc, false);

    mfunc.push_inst(MOp::Cbz { rt: table, target: slow_blk, wide: true }, MInstFlags::TERMINATOR);
    finish_and_begin(mfunc, cur_blk, chk_len_blk, chk_len_blk);

    let len = tls_load_word(mfunc, AddrMode::BaseOff { base: table, off: blaze_code::tls::TABLE_LEN });
    let vf = push_cmp_reg(mfunc, next_vflag, MReg::V(idx_v), len, true);
    let br_hs = mfunc.push_inst(MOp::BCond { cond: MCond::Hs, target: slow_blk }, MInstFlags::TERMINATOR);
    mfunc.set_vflag_use(br_hs, vf);
    finish_and_begin(mfunc, cur_blk, load_slot_blk, load_slot_blk);

    let slots = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
    let Ok(imm12) = u16::try_from(blaze_code::tls::TABLE_SLOTS) else {
        return Err(refuse(Some(inst), "indexed TLS slot offset outside u16"));
    };
    if imm12 > 4095 {
        return Err(refuse(Some(inst), "indexed TLS slot offset exceeds ADD immediate"));
    }
    mfunc.push_inst(
        MOp::AddImm { dst: slots, rn: table, imm12, shift12: false, wide: true, sets_flags: false },
        MInstFlags::NONE,
    );
    let fast_ptr = tls_load_word(mfunc, AddrMode::ScaledIdx { base: slots, idx: MReg::V(idx_v), shift: 3 });
    mfunc.push_inst(MOp::Cbz { rt: fast_ptr, target: slow_blk, wide: true }, MInstFlags::TERMINATOR);
    finish_and_begin(mfunc, cur_blk, fast_ok_blk, fast_ok_blk);
    mfunc.push_parallel_copy(&[(MReg::V(res_v), fast_ptr)], MInstFlags::NONE);
    finish_and_begin(mfunc, cur_blk, join_blk, slow_blk);

    mfunc.push_parallel_copy(
        &[(MReg::gpr(0), MReg::V(desc_v)), (MReg::gpr(1), MReg::V(idx_v)), (MReg::gpr(2), root_slot)],
        MInstFlags::NONE,
    );
    let _ = emit_direct_call_site_raw(mfunc, CallMode::GotSlot, getter_t, CallClobbers::C_ABI_ARM64);
    mfunc.push_parallel_copy(&[(MReg::V(res_v), MReg::gpr(0))], MInstFlags::NONE);
    finish_and_begin(mfunc, cur_blk, join_blk, join_blk);
    Ok(())
}

fn tls_load_word(mfunc: &mut MFunc<'_>, addr: AddrMode) -> MReg {
    let dst = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
    mfunc.push_inst(MOp::Ldr { dst, addr, size: MemSize::X64, signed: false }, MInstFlags::MEM_READ);
    dst
}

fn tls_mask_word(mfunc: &mut MFunc<'_>, rn: MReg, imm: u64) -> MReg {
    let dst = MReg::V(mfunc.alloc_vreg(VRegClass::Gpr64));
    mfunc.push_inst(MOp::LogicalImm { dst, rn, imm, kind: LogicalKind::And, wide: true }, MInstFlags::NONE);
    dst
}

struct Selector<'a, 'v, 's, 'id> {
    view: &'v View<'v>,
    entry_carry: bool,
    names: &'v dyn Names,
    opts: MIseOpts<'v>,
    alloc: Alloc<'a>,
    mfunc: MFunc<'a>,
    /// Which LIR instruction each run of `mfunc`'s instructions was selected for.
    origin: LirOrigin<'a>,
    targets: TargetTable<'a>,
    relro: RelroData<'a>,
    balloc: &'s blaze_own::BrandedAlloc<'id, Alloc<'a>>,
    data_relro_off: &'s mut [Option<u32>],
    trap_kinds: ScratchVecGuard<'a, (TrapKind, u32, Held)>,
    unwind_entries: ScratchVecGuard<'a, Option<(MBlock, blaze_code::unwind::Action)>>,
    sole_switch_default: ScratchVecGuard<'a, u32>,
    block_weights: ScratchVecGuard<'a, u32>,
    incoming_stack_params: ScratchVecGuard<'a, IncomingStackParam>,
    /// Per LIR block: entry `MBlock` and cleanup-reachability flag.
    block_sel: &'s mut BlockSelSoa<'id>,
    /// Per LIR instruction: owning block, <=64-bit const, use count, packed flags, and pattern.
    inst_sel: &'s mut InstSelSoa<'id>,
    /// Per LIR instruction: assigned SSA registers and call/trap metadata.
    inst_lower: &'s mut InstLowerSoa<'id>,
    /// Flat SSA `VReg` ids for multi-return call/invoke results (indexed by `site_index[inst] + field`).
    call_ret_vregs: &'s mut cap::BrandedVec<'id, u32>,
    /// Per LIR stack slot: byte offset from `SP` (final before `mra`).
    slot_off: ScratchVecGuard<'a, u32>,
    /// Base `SP`-relative byte offset of the outgoing `ParamKind::Byval` copy area.
    byval_base_off: u32,
    /// Outgoing stacked call-argument area at `[SP + 0..outgoing_args_bytes)`.
    outgoing_args_bytes: u32,
    /// Currently open `MBlock` during lowering.
    cur_blk: MBlock,
    /// Currently lowering LIR block index.
    cur_lir_blk: u32,
    /// Weight of the currently open LIR block (applied to any intra-block splits).
    cur_weight: u32,
    /// Next unique virtual flag ID.
    next_vflag: u32,
    /// Per-block cache of materialized 16-byte vector constants (`(bytes, cur_blk, vreg)`).
    block_vec16_consts: ScratchVecGuard<'a, ([u8; 16], MBlock, VReg)>,
    /// Live condition flags in the current `MBlock` (for sharing across contiguous sibling `Select`s).
    live_cmp: Option<LiveCmp>,
    /// Deferred non-fallthrough `Br` edge-split blocks emitted at the end of `block_order`.
    deferred_splits: &'s mut cap::BrandedVec<'id, DeferredEdgeSplit>,
    /// Scratch storage for deferred split copy pairs.
    deferred_pairs: &'s mut cap::BrandedVec<'id, (MReg, MReg)>,
    /// Scratch storage for deferred OSR back-edge param cell stores.
    deferred_osr_stores: &'s mut cap::BrandedVec<'id, DeferredOsrStore>,
    /// Per LIR block: index in `reachable_order` (`NONE_U32` if unreachable), for back-edge checks.
    ord_pos: &'s [u32],
    /// Per LIR block: `true` if the block is an OSR-polled loop header.
    is_osr_hdr: ScratchVecGuard<'a, bool>,
    /// Per LIR instruction: `SP`-relative byte offset of its 8-byte OSR cell (`NONE_U32` if none).
    osr_cell_off: ScratchVecGuard<'a, u32>,
    /// Interned `Space::Outside` target index for `blaze_poll_page`, once any poll is emitted.
    osr_poll_target: Option<u32>,
    /// Lazily created cold trap block for div-by-zero.
    div_zero_trap_blk: Option<MBlock>,
    /// Lazily created cold trap block for signed div overflow (`MIN / -1`).
    div_ovf_trap_blk: Option<MBlock>,
    /// Whether any call (`Op::Call`/`CallIndirect`/`Invoke`/`InvokeIndirect`/`Resume` or runtime bulk) was emitted.
    has_calls: bool,
    /// Whether the function has any unwind landing block (`Cleanup | Catch | Terminate`).
    has_landing_blocks: bool,
    /// Whether the function contains any dynamic stack allocation (`Op::DynAlloca` / `StackSave` / `StackRestore`).
    has_dyn_alloca: bool,
}

impl<'a, 'v, 's, 'id> Selector<'a, 'v, 's, 'id> {
    #[inline]
    fn push_op(&mut self, op: MOp, flags: MInstFlags) -> MInst {
        if op.writes_flags() {
            self.live_cmp = None;
        }
        self.mfunc.push_inst(op, flags)
    }

    #[inline]
    fn push_flag_writer(&mut self, op: MOp, flags: MInstFlags) -> (MInst, u32) {
        self.live_cmp = None;
        push_flag_writer_raw(&mut self.mfunc, &mut self.next_vflag, op, flags)
    }

    #[inline]
    fn new_mblock(&mut self, align16: bool, weight: u32) -> MBlock {
        Self::weighted_block(&mut self.mfunc, &mut self.block_weights, align16, weight)
    }

    #[inline]
    fn is_osr_back_edge(&self, target_lir_blk: Block) -> bool {
        let tgt = target_lir_blk.index();
        if !at(self.is_osr_hdr.as_slice(), tgt, false) {
            return false;
        }
        let cur_p = at(self.ord_pos, to_idx(self.cur_lir_blk), NONE_U32);
        let tgt_p = at(self.ord_pos, tgt, NONE_U32);
        cur_p != NONE_U32 && tgt_p != NONE_U32 && tgt_p <= cur_p
    }

    /// Stores a single OSR-passable value into its zero-extended 8-byte stack cell `[SP + cell_off]`.
    fn emit_store_osr_cell(&mut self, cell_off: u32, src: MReg, ty: Ty) {
        let size = if ty == Ty::F64 {
            MemSize::D64
        } else if ty == Ty::F32 {
            MemSize::S32
        } else if int_bits(ty) == 64 {
            MemSize::X64
        } else {
            MemSize::W32
        };
        let flags = MInstFlags::MEM_WRITE.union(MInstFlags::PINNED);
        let addr = self.addr_sp_off(cell_off, size);
        self.push_op(MOp::Str { src, addr, size }, flags);
        if matches!(size, MemSize::S32 | MemSize::W32) {
            let high = self.addr_sp_off(cell_off.saturating_add(4), MemSize::W32);
            self.push_op(MOp::Str { src: MReg::XZR, addr: high, size: MemSize::W32 }, flags);
        }
    }

    /// Collects the OSR back-edge param stores for an edge entering `target_lir_blk` with `args`.
    /// Must be called while the dominating source block is open so lazy constants dominate!
    fn collect_osr_edge_stores(
        &mut self,
        target_lir_blk: Block,
        args: blaze_lir::op::Values<'_>,
        out: &mut ScratchVecGuard<'a, DeferredOsrStore>,
    ) {
        out.0.clear();
        for (param_inst, arg_val) in self.view.params(target_lir_blk).zip(args.iter()) {
            let cell_off = at(self.osr_cell_off.as_slice(), param_inst, NONE_U32);
            if cell_off == NONE_U32 {
                continue;
            }
            let ty = ty_at(self.view, param_inst);
            let src = self.get_val(arg_val, !is_scalar_fp(ty));
            with alloc = out.allocator() { out.0.push(DeferredOsrStore { cell_off, src, ty }); }
        }
    }

    /// Emits the 2-instruction AArch64 back-edge OSR poll:
    /// `adrp x16, blaze_poll_page@PAGE; ldr xzr, [x16, blaze_poll_page@PAGEOFF]`.
    fn emit_osr_poll(&mut self) -> Result<(), TierError> {
        let tid = match self.osr_poll_target {
            Some(t) => t,
            None => {
                let t = self.targets.intern_c_name(OSR_POLL_SYMBOL)?;
                self.osr_poll_target = Some(t);
                t
            }
        };
        let adrp = self.push_op(MOp::Adrp { dst: MReg::p(PReg::X16) }, MInstFlags::PINNED);
        self.mfunc.attach_note(
            adrp,
            MNoteKind::Reloc { kind: RelocKind::Page21, target: tid, addend: 0 },
        );
        let ldr = self.push_op(
            MOp::Ldr {
                dst: MReg::XZR,
                addr: AddrMode::BaseOff { base: MReg::p(PReg::X16), off: 0 },
                size: MemSize::X64,
                signed: false,
            },
            MInstFlags::MEM_READ.union(MInstFlags::PINNED),
        );
        self.mfunc.attach_note(
            ldr,
            MNoteKind::Reloc { kind: RelocKind::PageOff12 { scale: 3 }, target: tid, addend: 0 },
        );
        Ok(())
    }

    /// Emits a fresh `VReg` holding integer constant `imm` (`wide` = 64-bit) with `REMATERIALIZABLE`.
    fn materialize_int_const(&mut self, imm: u64, wide: bool) -> VReg {
        emit_materialize_int_const(&mut self.mfunc, imm, wide)
    }

    /// Emits a fresh `VReg` holding float constant bits (`double` = f64).
    fn materialize_fp_const(&mut self, bits: u64, double: bool) -> VReg {
        emit_materialize_fp_const(&mut self.mfunc, bits, double)
    }

    #[inline]
    fn const_u64(&self, val: Value) -> Option<u64> {
        self.inst_sel.const_u64s().get(val.index()).copied().flatten()
    }

    /// Returns an `MReg` for LIR value `val`, materializing constants on demand into a fresh `VReg`
    /// (preserving SSA dominance across blocks) or returning `MReg::XZR` if `allow_xzr && const == 0`.
    fn get_val(&mut self, val: Value, allow_xzr: bool) -> MReg {
        let idx = val.index();
        let existing = self.inst_lower.val_vregs().get(idx).copied().unwrap_or(NONE_U32);
        if existing != NONE_U32 {
            return MReg::V(VReg(existing));
        }
        let ty = self.view.ty(val);
        if let Some(c) = self.const_u64(val) {
            if allow_xzr && c == 0 {
                return MReg::XZR;
            }
            let wide = int_bits(ty) == 64;
            return MReg::V(self.materialize_int_const(c, wide));
        }
        if let Some(bits) = view_fconst_bits(self.view, idx) {
            return MReg::V(self.materialize_fp_const(bits, ty == Ty::F64));
        }
        if self.view.op(idx) == Op::Uninit {
            if ty.is_vector() || ty == Ty::I128 {
                let v = self.mfunc.alloc_vreg(VRegClass::Vec128);
                push_vec_zero(&mut self.mfunc, v);
                return MReg::V(v);
            } else if is_scalar_fp(ty) {
                return MReg::V(self.materialize_fp_const(0, ty == Ty::F64));
            } else if allow_xzr {
                return MReg::XZR;
            } else {
                return MReg::V(self.materialize_int_const(0, int_bits(ty) == 64));
            }
        }
        // Forward reference when Ext-TSP `layout.order` lowers a dominated block before its
        // dominator: pre-allocate the SSA `VReg` and record it in `self.val_vreg[idx]` so the
        // defining instruction reuses and defines the exact same `VReg`.
        MReg::V(self.alloc_new_result(idx, ty))
    }

    /// Materializes a 16-byte constant vector in a `Vec128` virtual register using `movi #0`
    /// (all zero), `mov` + `dup.2d` (matching 64-bit halves), or `dup.2d` + `ext.16b #8`,
    /// reusing an already-materialized constant within the same `MBlock`.
    fn materialize_vec16_bytes(&mut self, bytes: [u8; 16]) -> VReg {
        materialize_vec16_bytes_cached(&mut self.mfunc, &mut self.block_vec16_consts, self.cur_blk, bytes)
    }

    /// Evaluates a compile-time constant uniform integer vector splat (including constant-folded
    /// `And`/`Or`/`Xor`/`Add`/`Sub`/`Neg` chains like `Simd::rotate_right`'s `Splat(12) & Splat(31)`).
    fn const_vec_splat_u64(&self, root: Value, elem_bits: u64, start_depth: u8) -> Option<u64> {
        enum Bin { And, Or, Xor, Add, Sub }
        enum Step {
            Eval(Value, u8),
            Neg,
            Binary(Bin),
        }
        let mask = if elem_bits >= 64 { u64::MAX } else { (1u64 << elem_bits) - 1 };
        let mut work = [const { None::<Step> }; 32];
        let mut wlen = 0usize;
        let mut vals = [0u64; 32];
        let mut vlen = 0usize;
        if let Some(slot) = work.get_mut(wlen) {
            *slot = Some(Step::Eval(root, start_depth));
            wlen += 1;
        }
        while wlen > 0 {
            wlen -= 1;
            let step = work.get_mut(wlen)?.take()?;
            match step {
                Step::Eval(val, depth) => {
                    if depth > 4 {
                        return None;
                    }
                    let idx = val.index();
                    let op = self.view.op(idx);
                    if op == Op::Splat {
                        let scalar = self.view.operands(idx).value();
                        *vals.get_mut(vlen)? = self.const_u64(scalar)? & mask;
                        vlen += 1;
                        continue;
                    }
                    let inner = if op == Op::Bitcast {
                        let value = self.view.operands(idx).value();
                        let ty = self.view.ty(value);
                        let Ok(ConversionPlan { shape: ConversionShape::VectorBits, .. }) =
                            ConversionPlan::plan_op(op, ty, self.view.ty(val)) else { return None };
                        if !ty.is_vector() || u64::from(ty.elem().bits(64)) != elem_bits {
                            return None;
                        }
                        value
                    } else if op == Op::Neg {
                        *work.get_mut(wlen)? = Some(Step::Neg);
                        wlen += 1;
                        self.view.operands(idx).value()
                    } else {
                        let bin = if op == Op::And { Bin::And }
                            else if op == Op::Or { Bin::Or }
                            else if op == Op::Xor { Bin::Xor }
                            else if op == Op::Add { Bin::Add }
                            else if op == Op::Sub { Bin::Sub }
                            else { return None };
                        let mut operands = self.view.operands(idx);
                        let lhs = operands.value();
                        let rhs = operands.value();
                        *work.get_mut(wlen)? = Some(Step::Binary(bin));
                        wlen += 1;
                        *work.get_mut(wlen)? = Some(Step::Eval(rhs, depth + 1));
                        wlen += 1;
                        lhs
                    };
                    *work.get_mut(wlen)? = Some(Step::Eval(inner, depth + 1));
                    wlen += 1;
                }
                Step::Neg => {
                    let x = *vals.get(vlen.checked_sub(1)?)?;
                    *vals.get_mut(vlen - 1)? = 0u64.wrapping_sub(x) & mask;
                }
                Step::Binary(op) => {
                    let bv = *vals.get(vlen.checked_sub(1)?)?;
                    vlen -= 1;
                    let av = *vals.get(vlen.checked_sub(1)?)?;
                    let res = match op {
                        Bin::And => av & bv,
                        Bin::Or => av | bv,
                        Bin::Xor => av ^ bv,
                        Bin::Add => av.wrapping_add(bv),
                        Bin::Sub => av.wrapping_sub(bv),
                    };
                    *vals.get_mut(vlen - 1)? = res & mask;
                }
            }
        }
        vals.first().copied().filter(|_| vlen == 1)
    }

    /// Allocates (or reuses a forward-preallocated) destination `VReg` for LIR instruction `inst`.
    fn alloc_res_vreg(&mut self, inst: usize, ty: Ty) -> VReg {
        if let Some(&existing) = self.inst_lower.val_vregs().get(inst) {
            if existing != NONE_U32 {
                return VReg(existing);
            }
        }
        self.alloc_new_result(inst, ty)
    }

    fn alloc_new_result(&mut self, inst: usize, ty: Ty) -> VReg {
        let cls = vreg_class_for_ty(ty).unwrap_or(VRegClass::Gpr64);
        let v = self.mfunc.alloc_vreg(cls);
        if let Some(slot) = self.inst_lower.val_vregs_mut().get_mut(inst) {
            *slot = v.0;
        }
        v
    }

    /// Binds LIR instruction `inst` (of type `ty`) as a zero-instruction alias of `src` when
    /// `self.val_vreg[inst]` has not already been forward-preallocated and `src` is a compatible
    /// `VReg`; otherwise emits a bank-matched register move into `alloc_res_vreg(inst, ty)`.
    fn bind_alias_vreg(&mut self, inst: usize, src: MReg, ty: Ty) {
        let dst_cls = vreg_class_for_ty(ty).unwrap_or(VRegClass::Gpr64);
        let existing = self.inst_lower.val_vregs().get(inst).copied().unwrap_or(NONE_U32);
        if let (NONE_U32, MReg::V(sv)) = (existing, src) {
            if self
                .mfunc
                .vreg_class()
                .get(to_idx(sv.0))
                .copied()
                .is_some_and(|sc| vreg_classes_alias_compat(sc, dst_cls))
            {
                if let Some(slot) = self.inst_lower.val_vregs_mut().get_mut(inst) {
                    *slot = sv.0;
                }
                return;
            }
        }
        let dst = MReg::V(self.alloc_res_vreg(inst, ty));
        if dst == src {
            return;
        }
        let op = match dst_cls {
            VRegClass::Vec128 => MOp::VecAlu {
                op: VecAluOp::Mov, dst, rn: src, rm: None, elem_size: 0,
            },
            VRegClass::Fp32 | VRegClass::Fp64 => MOp::FpAlu {
                op: FpAluOp::Mov, dst, rn: src, rm: None, ra: None,
                double: matches!(dst_cls, VRegClass::Fp64),
            },
            VRegClass::Gpr32 | VRegClass::Gpr64 | VRegClass::Nzcv => MOp::Mov { dst, src, wide: true },
        };
        self.push_op(op, MInstFlags::NONE);
    }

    /// Lazily gets or pre-allocates `(val_vreg, flag_vreg)` for an overflow instruction so
    /// `Op::Project` and `lower_overflow` always share the exact same SSA `VReg`s regardless of
    /// Ext-TSP `layout.order`.
    fn get_or_alloc_ovf_pair(&mut self, ovf_inst: usize) -> (u32, u32) {
        if let Some(&(v0, v1)) = self.inst_lower.result_pairs().get(ovf_inst) {
            if v0 != NONE_U32 && v1 != NONE_U32 {
                return (v0, v1);
            }
        }
        if ovf_inst >= self.view.len() {
            return (NONE_U32, NONE_U32);
        }
        let op = self.view.op(ovf_inst);
        if !matches!(
            op,
            Op::UaddOverflow
                | Op::UsubOverflow
                | Op::SaddOverflow
                | Op::SsubOverflow
                | Op::UmulOverflow
                | Op::SmulOverflow
                | Op::Cmpxchg
        ) {
            return (NONE_U32, NONE_U32);
        }
        let mut o = self.view.operands(ovf_inst);
        if op == Op::Cmpxchg {
            let _ptr = o.value();
        }
        let a = o.value();
        let op_ty = self.view.ty(a);
        let val_cls = vreg_class_for_ty(op_ty).unwrap_or(VRegClass::Gpr64);
        let val_v = self.mfunc.alloc_vreg(val_cls);
        let flag_v = self.mfunc.alloc_vreg(VRegClass::Gpr32);
        if let Some(slot) = self.inst_lower.result_pairs_mut().get_mut(ovf_inst) {
            *slot = (val_v.0, flag_v.0);
        }
        (val_v.0, flag_v.0)
    }

    /// Lazily gets or pre-allocates the SSA `VReg` for projected return `field` of a multi-return
    /// `Call` / `CallIndirect` / `Invoke` / `InvokeIndirect` instruction so `Op::Project` and
    /// `lower_call` always share exact SSA `VReg`s regardless of Ext-TSP `layout.order`.
    fn get_or_alloc_call_ret_vreg(&mut self, call_inst: usize, field: usize) -> Option<u32> {
        if call_inst >= self.view.len() {
            return None;
        }
        let op = self.view.op(call_inst);
        if !matches!(op, Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect) {
            return None;
        }
        let res_ty = ty_at(self.view, call_inst);
        let members = self.view.members(res_ty);
        if members.len() < 2 || field >= members.len() {
            return None;
        }
        let existing = self.inst_lower.site_indices().get(call_inst).copied().unwrap_or(NONE_U32);
        let base = if existing != NONE_U32 {
            existing
        } else {
            // Reserve NONE_U32 and reject the whole range before allocating any registers.
            let start = u32_of(self.call_ret_vregs.len())?;
            start.checked_add(u32_of(members.len())?)?;
            for &m_raw in members {
                let cls = vreg_class_for_ty(Ty(m_raw)).unwrap_or(VRegClass::Gpr64);
                let v = self.mfunc.alloc_vreg(cls);
                self.call_ret_vregs.push(self.balloc, v.0);
            }
            if let Some(slot) = self.inst_lower.site_indices_mut().get_mut(call_inst) {
                *slot = start;
            }
            start
        };
        let idx = to_idx(base).checked_add(field)?;
        self.call_ret_vregs.get(idx).copied()
    }

    /// Appends an unwind row entry and attaches `MNoteKind::Unwind` to `call_inst`.
    fn attach_unwind_row(
        &mut self,
        call_inst: MInst,
        entry: Option<(MBlock, blaze_code::unwind::Action)>,
    ) -> Result<(), TierError> {
        let unwind_idx = u32_of(self.unwind_entries.len()).ok_or(TierError::TooLarge {
            tier: TIER,
            what: "unwind table rows",
        })?;
        with alloc = self.alloc { self.unwind_entries.0.push(entry); }
        self.mfunc.attach_note(call_inst, MNoteKind::Unwind { unwind_idx });
        Ok(())
    }

    /// Fixed frame base register: `X28` when the function moves `SP` dynamically (`Op::DynAlloca`),
    /// `SP` otherwise.
    #[inline]
    const fn frame_base_reg(&self) -> MReg {
        if self.has_dyn_alloca { MReg::p(PReg::X28) } else { MReg::SP }
    }

    /// Emits `dst = frame_base + off` for any frame offset ([`super::FrameOffForm`]).
    fn emit_sp_plus_off(&mut self, dst: MReg, off: u32) {
        let base = self.frame_base_reg();
        emit_base_plus_off_raw(&mut self.mfunc, base, dst, off);
    }

    /// Emits `dst = rn + off` (signed 64-bit byte offset), choosing `AddImm`/`SubImm` when small.
    /// `SP` as `base` takes the frame-offset forms: `mov` and the shifted-register `add` this
    /// falls to for a far offset read register 31 as `XZR`, never `SP`.
    fn emit_ptr_add_const(&mut self, dst: MReg, base: MReg, off: i64) {
        emit_ptr_add_const_raw(&mut self.mfunc, dst, base, off);
    }

    /// Masks `src` to low `bits` (`1`, `8`, or `16`), writing into `dst` (32-bit zero-extended).
    fn emit_narrow_mask(&mut self, dst: MReg, src: MReg, bits: u32) {
        emit_narrow_mask_raw(&mut self.mfunc, dst, src, bits);
    }

    /// Sign-extends `src` from `from_bits` (`1`, `8`, `16`, or `32`) into a fresh `VReg` of `wide`.
    fn sign_extend_operand(&mut self, src: MReg, from_bits: u32, wide: bool) -> MReg {
        emit_sign_extend_raw(&mut self.mfunc, src, from_bits, wide)
    }

    /// Computes `[SP + off]` `AddrMode` for a stack store/load of `size`, materializing base if far.
    fn addr_sp_off(&mut self, off: u32, size: MemSize) -> AddrMode {
        emit_addr_sp_off_raw(&mut self.mfunc, off, size)
    }

    /// Computes `[base + off]` `AddrMode` for `size`, materializing `base + off` if out of range.
    fn addr_base_off(&mut self, base: MReg, off: i64, size: MemSize) -> AddrMode {
        emit_addr_base_off_raw(&mut self.mfunc, base, off, size)
    }

    /// `[base + off]` and `[base + off + 8]` for the two `X64` halves of an `I128` access: both
    /// direct when both encode, else `base + off` formed once (`base` may be `SP`) and the halves
    /// at `+0`/`+8` from it (so Pass 3 can still pair them into one `Stp`).
    fn addr_pair_x64(&mut self, base: MReg, off: i64) -> (AddrMode, AddrMode) {
        let hi_off = off.saturating_add(8);
        if let (Some(lo), Some(hi)) =
            (fits_base_off_checked(off, MemSize::X64), fits_base_off_checked(hi_off, MemSize::X64))
        {
            return (AddrMode::BaseOff { base, off: lo }, AddrMode::BaseOff { base, off: hi });
        }
        let tmp = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
        self.emit_ptr_add_const(tmp, base, off);
        (AddrMode::BaseOff { base: tmp, off: 0 }, AddrMode::BaseOff { base: tmp, off: 8 })
    }

    /// Lazily gets or creates the cold trap block for div-by-zero (`BRK_DIV_ZERO`).
    fn get_div_zero_trap(&mut self) -> MBlock {
        if let Some(blk) = self.div_zero_trap_blk {
            blk
        } else {
            let blk = self.new_mblock(false, 1);
            self.div_zero_trap_blk = Some(blk);
            blk
        }
    }

    /// Lazily gets or creates the cold trap block for signed div overflow (`BRK_DIV_OVERFLOW`).
    fn get_div_ovf_trap(&mut self) -> MBlock {
        if let Some(blk) = self.div_ovf_trap_blk {
            blk
        } else {
            let blk = self.new_mblock(false, 1);
            self.div_ovf_trap_blk = Some(blk);
            blk
        }
    }

    /// Attempts to reuse currently live NZCV flags from an earlier compatible `CmpImm`/`CmpReg`
    /// on the same canonical operands (in either order, for any compatible `IntCond`).
    fn try_reuse_live_icmp(
        &self,
        cond: IntCond,
        a_val: Value,
        b_val: Value,
    ) -> Option<(u32, MCond)> {
        let live = self.live_cmp?;
        let live_ic = live.int_cmp?;
        let bits = int_bits(self.view.ty(a_val));
        let signed_narrow = bits < 32 && crate::pass::is_signed(cond);
        if bits != live_ic.bits || signed_narrow != live_ic.signed_narrow {
            return None;
        }
        let (c, a_val, b_val, rhs) = canonical_icmp(cond, a_val, b_val, self.inst_sel.const_u64s());
        let b_const_now = rhs.map(|v| v & bit_mask(bits));
        if let Some(imm) = b_const_now {
            if live_ic.rhs_const == Some(imm) && live_ic.lhs == a_val.0 {
                return Some((live.vflag, int_cond_to_mcond(c)));
            }
            return None;
        }
        if live_ic.rhs_const.is_some() {
            return None;
        }
        if live_ic.lhs == a_val.0 && live_ic.rhs == b_val.0 {
            Some((live.vflag, int_cond_to_mcond(c)))
        } else if live_ic.lhs == b_val.0 && live_ic.rhs == a_val.0 {
            Some((live.vflag, int_cond_to_mcond(c.swap())))
        } else {
            None
        }
    }

    /// The folded And has no register. Its consumer must test the input directly.
    fn folded_test(&self, cmp: usize, bits: u32) -> Option<(Value, u64)> {
        let SelPattern::IcmpTstImm { x, mask_val } = self.inst_sel.patterns().get(cmp).copied()? else {
            return None;
        };
        Some((Value(x), self.const_u64(Value(mask_val)).unwrap_or(0) & bit_mask(bits)))
    }

    /// An unfused And may still be tested at a use. The TstImm caller
    /// requires a local definition, whereas a bit branch may cross blocks.
    fn and_test(&self, val: Value, bits: u32) -> Option<(Value, u64)> {
        let i = val.index();
        if self.view.op(i) != Op::And || flag_at(self.inst_sel.flags(), i, SelInstFlags::SKIP, false)
            || self.inst_sel.patterns().get(i).copied() != Some(SelPattern::None)
        {
            return None;
        }
        let mut operands = self.view.operands(i);
        let a = operands.value();
        let b = operands.value();
        let (x, mask) = if let Some(c) = self.const_u64(b) {
            (a, c)
        } else {
            (b, self.const_u64(a)?)
        };
        if flag_at(self.inst_sel.flags(), x.index(), SelInstFlags::SKIP, false) {
            return None;
        }
        Some((x, mask & bit_mask(bits)))
    }

    /// Emits a `CmpImm`/`CmpReg`/`TstImm`/`TstReg` for `Icmp(cond, a, b)` and returns
    /// `(vflag, MCond, Option<LiveIntCmp>)`.
    fn emit_icmp_flags(
        &mut self,
        icmp_inst: usize,
        cond: IntCond,
        a_val: Value,
        b_val: Value,
    ) -> (u32, MCond, Option<LiveIntCmp>) {
        let op_ty = self.view.ty(a_val);
        if op_ty == Ty::I128 {
            let ar = self.get_i128_pair(a_val, true);
            let br = self.get_i128_pair(b_val, true);
            self.live_cmp = None;
            let (vf, mc) = emit_i128_icmp_flags_raw(&mut self.mfunc, &mut self.next_vflag, cond, ar, br);
            return (vf, mc, None);
        }

        let bits = int_bits(op_ty);
        let wide = bits == 64;
        let signed = crate::pass::is_signed(cond);
        let (c, a_val, b_val, b_const_now) =
            canonical_icmp(cond, a_val, b_val, self.inst_sel.const_u64s());

        if matches!(c, IntCond::Eq | IntCond::Ne) {
            let test = self.folded_test(icmp_inst, bits).or_else(|| {
                if b_const_now != Some(0)
                    || self.inst_sel.inst_blocks().get(a_val.index()).copied() != Some(self.cur_lir_blk)
                {
                    return None;
                }
                let (x, mask) = self.and_test(a_val, bits)?;
                enc::logical_imm(mask, if wide { 64 } else { 32 })?;
                Some((x, mask))
            });
            if let Some((x, imm)) = test {
                let rn = self.get_val(x, false);
                let (_, vf) = self.push_flag_writer(MOp::TstImm { rn, imm, wide }, MInstFlags::NONE);
                return (vf, int_cond_to_mcond(c), None);
            }
        }

        let live_key = LiveIntCmp {
            lhs: a_val.0,
            rhs: b_val.0,
            rhs_const: b_const_now.map(|v| v & bit_mask(bits)),
            bits,
            signed_narrow: signed && bits < 32,
        };

        let imm = b_const_now.filter(|&v| {
            !live_key.signed_narrow && encode_add_sub_imm12(v & bit_mask(bits)).is_some()
        });
        let ar = self.get_val(a_val, false);
        let br = if imm.is_some() { MReg::XZR } else { self.get_val(b_val, !live_key.signed_narrow) };
        self.live_cmp = None;
        let (vf, mc) = emit_scalar_icmp_flags_raw(
            &mut self.mfunc, &mut self.next_vflag, c, ar, br, imm, bits,
        );
        (vf, mc, Some(live_key))
    }

    /// Emits `FpCmp` for a single-condition `Fcmp`, returning `(vflag, MCond)`.
    fn emit_fcmp_flags(&mut self, cond: FloatCond, a_val: Value, b_val: Value) -> Option<(u32, MCond)> {
        let mc = float_cond_to_mcond(cond)?;
        let double = self.view.ty(a_val) == Ty::F64;
        let a_reg = self.get_val(a_val, false);
        let b_reg = self.get_val(b_val, false);
        let (_, vf) = self.push_flag_writer(
            MOp::FpCmp { rn: a_reg, rm: b_reg, double },
            MInstFlags::NONE,
        );
        Some((vf, mc))
    }

    /// Ensures live flags for LIR condition `cond_val` (reusing `self.live_cmp` across
    /// non-flag-clobbering ops and compatible sibling `Icmp`s, or emitting a fresh `Cmp`/`FpCmp`).
    fn ensure_cond_flags(&mut self, cond_val: Value) -> (u32, MCond) {
        if let Some(live) = self.live_cmp.filter(|live| live.lir_cmp == cond_val.0) {
            return (live.vflag, live.cond);
        }

        let (eff_val, inverted) = peel_bool_cond(
            self.view,
            self.inst_sel.const_u64s(),
            self.inst_sel.inst_blocks(),
            cond_val,
            self.cur_lir_blk,
        );
        let apply_inv = |mc: MCond| if inverted { mc.invert() } else { mc };

        let ci = eff_val.index();
        if let Some(live) = self.live_cmp.filter(|live| live.lir_cmp == eff_val.0) {
            return (live.vflag, apply_inv(live.cond));
        }

        let op = self.view.op(ci);
        let fused = self.inst_sel.inst_blocks().get(ci).copied() == Some(self.cur_lir_blk)
            && flag_at(self.inst_sel.flags(), ci, SelInstFlags::CMP_ALL_FUSED, false);
        let comparison = if op == Op::Icmp {
            let mut o = self.view.operands(ci);
            let ic = o.int_cond();
            let a = o.value();
            let b = o.value();
            if let Some((vf, mc)) = self.try_reuse_live_icmp(ic, a, b) {
                return (vf, apply_inv(mc));
            }
            fused.then(|| self.emit_icmp_flags(ci, ic, a, b))
        } else if op == Op::Fcmp && fused {
            let mut o = self.view.operands(ci);
            let fc = o.float_cond();
            let a = o.value();
            let b = o.value();
            self.emit_fcmp_flags(fc, a, b).map(|(vf, mc)| (vf, mc, None))
        } else {
            None
        };

        // Cache the original condition, applying inversion only for this use.
        let (vflag, cond, int_cmp) = comparison.unwrap_or_else(|| {
            let rn = self.get_val(eff_val, false);
            let (_, vf) = self.push_flag_writer(
                MOp::CmpImm { rn, imm12: 0, shift12: false, wide: false },
                MInstFlags::NONE,
            );
            (vf, MCond::Ne, None)
        });
        self.live_cmp = Some(LiveCmp { lir_cmp: eff_val.0, vflag, cond, int_cmp });
        (vflag, apply_inv(cond))
    }

    /// Emits a direct call sequence (`DirectBl` or `GotSlot`) to `target_id` with `clobbers`,
    /// attaching `MNoteKind::CallClobbers` directly to the emitted `Bl` / `Blr` instruction so
    /// pre-RA `mopt` block relocations and `msched` can never desynchronize IPRA clobbers.
    fn emit_direct_call_site(&mut self, target_id: u32, clobbers: CallClobbers) -> MInst {
        self.has_calls = true;
        self.live_cmp = None;
        emit_selector_call_site_raw(&mut self.mfunc, self.opts.sfi, self.opts.call_mode, target_id, clobbers)
    }

    /// Emits a C runtime call (`memcpy` / `memmove` / `memset`) taking pre-lowered `(X0, X1, X2)`.
    fn emit_c_bulk_call_regs(&mut self, name: &str, r0: MReg, r1: MReg, r2: MReg) -> Result<(), TierError> {
        let target_id = self.targets.intern_c_name(name)?;
        let pairs = [
            (MReg::p(PReg::X0), r0),
            (MReg::p(PReg::X1), r1),
            (MReg::p(PReg::X2), r2),
        ];
        emit_parallel_copy(&mut self.mfunc, &pairs)?;
        let _ = self.emit_direct_call_site(target_id, CallClobbers::C_ABI_ARM64);
        Ok(())
    }

    /// Emits a C runtime call (`memcpy` / `memmove` / `memset`) taking `(X0, X1, X2)`.
    fn emit_c_bulk_call(&mut self, name: &str, a0: Value, a1: Value, a2: Value) -> Result<(), TierError> {
        let r0 = self.get_val(a0, true);
        let r1 = self.get_val(a1, true);
        let r2 = self.get_val(a2, true);
        self.emit_c_bulk_call_regs(name, r0, r1, r2)
    }

    /// Emits a non-overlapping fixed-length byte copy from `src_r` to `dst_r` (inline Q128/GPR
    /// up to `INLINE_BULK_MAX`, or a C `memcpy` call above that).
    fn emit_const_memcpy_regs(&mut self, dst_r: MReg, src_r: MReg, n: u64) -> Result<(), TierError> {
        if n == 0 {
            return Ok(());
        }
        if n <= INLINE_BULK_MAX {
            emit_const_memcpy_inline_raw(&mut self.mfunc, dst_r, src_r, n);
            return Ok(());
        }
        let len_v = self.materialize_int_const(n, true);
        self.emit_c_bulk_call_regs("memcpy", dst_r, src_r, MReg::V(len_v))
    }

    /// Allocates a `(lo, hi)` `Gpr64` SSA `VReg` pair for `Ty::I128` instruction `inst`.
    fn alloc_i128_pair(&mut self, inst: usize) -> (VReg, VReg) {
        let cur = at(self.inst_lower.result_pairs(), inst, (NONE_U32, NONE_U32));
        if cur.0 != NONE_U32 {
            return (VReg(cur.0), VReg(cur.1));
        }
        let (lo, hi) = alloc_word_pair(&mut self.mfunc);
        set(self.inst_lower.result_pairs_mut(), inst, (lo.0, hi.0));
        (lo, hi)
    }

    /// Binds `Ty::I128` instruction `inst` to `(lo, hi)`, aliasing zero-cost when `inst` has NOT
    /// been forward-preallocated by a non-RPO block and both halves are `Gpr64` `VReg`s, or
    /// emitting 64-bit `Mov`s into `alloc_i128_pair(inst)` otherwise.
    fn bind_i128_pair(&mut self, inst: usize, lo: MReg, hi: MReg) {
        let existing = at(self.inst_lower.result_pairs(), inst, (NONE_U32, NONE_U32));
        if let (NONE_U32, MReg::V(lv), MReg::V(hv)) = (existing.0, lo, hi) {
            if self.mfunc.vreg_class().get(to_idx(lv.0)).copied() == Some(VRegClass::Gpr64)
                && self.mfunc.vreg_class().get(to_idx(hv.0)).copied() == Some(VRegClass::Gpr64)
            {
                set(self.inst_lower.result_pairs_mut(), inst, (lv.0, hv.0));
                return;
            }
        }
        let (dst_lo, dst_hi) = self.alloc_i128_pair(inst);
        if MReg::V(dst_lo) != lo {
            self.push_op(MOp::Mov { dst: MReg::V(dst_lo), src: lo, wide: true }, MInstFlags::NONE);
        }
        if MReg::V(dst_hi) != hi {
            self.push_op(MOp::Mov { dst: MReg::V(dst_hi), src: hi, wide: true }, MInstFlags::NONE);
        }
    }

    #[inline]
    fn i128_has_q128(&self, val: Value) -> bool {
        flag_at(self.inst_sel.flags(), val.index(), SelInstFlags::I128_IS_Q128, false)
    }

    fn pack_i128_vector(&mut self, inst: usize, res_ty: Ty, a: Value) {
        let pair = self.get_i128_pair(a, true);
        let dst = self.alloc_res_vreg(inst, res_ty);
        emit_i128_pack_raw(&mut self.mfunc, dst, pair);
    }

    /// Returns `(lo, hi)` 64-bit GPR operands for a `Ty::I128` LIR value, lazily materializing
    /// 128-bit constants, extracting 64-bit lanes from `Q128` loads via `umov`, or forward
    /// pre-allocating `i128_pair[idx]` when Ext-TSP lowers a dominated block before its dominator.
    fn get_i128_pair(&mut self, val: Value, allow_xzr: bool) -> (MReg, MReg) {
        let idx = val.index();
        if let Some((lo_c, hi_c)) = extract_const_i128(self.view, idx) {
            let lo = if allow_xzr && lo_c == 0 {
                MReg::XZR
            } else {
                MReg::V(self.materialize_int_const(lo_c, true))
            };
            let hi = if allow_xzr && hi_c == 0 {
                MReg::XZR
            } else {
                MReg::V(self.materialize_int_const(hi_c, true))
            };
            return (lo, hi);
        }
        if self.view.op(idx) == Op::Uninit {
            if allow_xzr {
                return (MReg::XZR, MReg::XZR);
            }
            let z = self.materialize_int_const(0, true);
            return (MReg::V(z), MReg::V(z));
        }
        if self.view.ty(val).is_vector() || self.i128_has_q128(val) {
            let q = self.get_val(val, false);
            let (lo, hi) = alloc_word_pair(&mut self.mfunc);
            emit_i128_unpack_raw(&mut self.mfunc, (lo, hi), q);
            return (MReg::V(lo), MReg::V(hi));
        }
        let (lo, hi) = self.alloc_i128_pair(idx);
        (MReg::V(lo), MReg::V(hi))
    }

    /// Lowers a `Ty::I128` scalar-pair ALU or shift instruction.
    fn lower_i128_alu(&mut self, inst: usize, op: Op, a: Value, b_opt: Option<Value>) -> Result<(), TierError> {
        let ar = self.get_i128_pair(a, true);
        let b = b_opt.unwrap_or(a);
        let const_k = if self.view.ty(b) == Ty::I128 {
            extract_const_i128(self.view, b.index()).map(|(lo, _)| lo & 127)
        } else {
            self.inst_sel.const_u64s().get(b.index()).copied().flatten().map(|v| v & 127)
        };
        let br = if b_opt.is_none()
            || (matches!(op, Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr) && const_k.is_some())
        {
            (MReg::XZR, MReg::XZR)
        } else if self.view.ty(b) == Ty::I128 {
            self.get_i128_pair(b, true)
        } else {
            (self.get_val(b, true), MReg::XZR)
        };
        let dst = self.alloc_i128_pair(inst);
        self.live_cmp = None;
        emit_i128_alu_raw(&mut self.mfunc, &mut self.next_vflag, dst, op, ar, br, const_k)
            .map_err(|why| refuse(Some(inst), why))
    }

    /// Lowers a `Ty::I128` scalar-pair store as two adjacent 64-bit `Str`s (paired into `Stp` by Pass 3).
    fn lower_i128_store(&mut self, val: Value, ptr: Value, off: i32, pat: SelPattern) {
        let (lo, hi) = self.get_i128_pair(val, true);
        let (addr_lo, addr_hi) = match pat {
            // `MemSp` was matched at `Q128` (scaled reach 65520): past the `X64` reach of 32760
            // the halves' address is formed once from `SP`.
            SelPattern::MemSp { off: sp_off } => self.addr_pair_x64(self.frame_base_reg(), i64::from(sp_off)),
            SelPattern::MemBaseOff { base, off: comb_off } => {
                let br = self.get_val(Value(base), false);
                self.addr_pair_x64(br, i64::from(comb_off))
            }
            SelPattern::MemUxtwIdx { base, idx, shift } | SelPattern::MemScaledIdx { base, idx, shift } => {
                let uxtw = matches!(pat, SelPattern::MemUxtwIdx { .. });
                let rn = self.get_val(Value(base), false);
                let index = self.get_val(Value(idx), true);
                let dst = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
                let add = if uxtw && shift == 0 {
                    MOp::AddExt { dst, rn, rm: index, ext: MExt::Uxtw, wide: true, sets_flags: false }
                } else {
                    let rm = if uxtw {
                        let z = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
                        self.push_op(
                            MOp::Ubfm { dst: z, rn: index, immr: 0, imms: 31, wide: false },
                            MInstFlags::NONE,
                        );
                        z
                    } else {
                        index
                    };
                    let scale = if shift == 0 { None } else { Some(MShift::Lsl(shift)) };
                    MOp::AddReg { dst, rn, rm, shift: scale, wide: true, sets_flags: false }
                };
                self.push_op(add, MInstFlags::NONE);
                (AddrMode::BaseOff { base: dst, off: 0 }, AddrMode::BaseOff { base: dst, off: 8 })
            }
            SelPattern::None | SelPattern::Madd { .. } | SelPattern::Msub { .. }
            | SelPattern::Mull { .. } | SelPattern::Addlp { .. } | SelPattern::DotOnes { .. }
            | SelPattern::Fmadd { .. } | SelPattern::Fmsub { .. } | SelPattern::ShiftedBin { .. }
            | SelPattern::ExtAddSub { .. } | SelPattern::LogicalNot { .. } | SelPattern::Ubfx { .. }
            | SelPattern::Bfxil { .. } | SelPattern::IcmpTstImm { .. } => {
                let br = self.get_val(ptr, false);
                self.addr_pair_x64(br, i64::from(off))
            }
        };
        self.push_op(MOp::Str { src: lo, addr: addr_lo, size: MemSize::X64 }, MInstFlags::MEM_WRITE);
        self.push_op(MOp::Str { src: hi, addr: addr_hi, size: MemSize::X64 }, MInstFlags::MEM_WRITE);
    }

    /// A switch with a known target branches directly, including OSR work on that edge.
    fn emit_switch_target(
        &mut self,
        tgt: blaze_lir::op::Target<'_>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let def_mblk = at(self.block_sel.mblocks(), tgt.block.index(), MBlock(0));
        let is_poll = self.is_osr_back_edge(tgt.block);
        if is_poll {
            let mut osr_stores = guard_scratch(cap::Vec::new(), self.alloc);
            self.collect_osr_edge_stores(tgt.block, tgt.args, &mut osr_stores);
            for &st in osr_stores.as_slice().iter() {
                self.emit_store_osr_cell(st.cell_off, st.src, st.ty);
            }
        }
        self.build_edge_copy_pairs(tgt.block, tgt.args, scratch_pairs)?;
        if !scratch_pairs.is_empty() {
            emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
        }
        if is_poll {
            self.emit_osr_poll()?;
        }
        self.push_op(MOp::B { target: def_mblk }, MInstFlags::TERMINATOR);
        Ok(())
    }

    fn switch_half_diff(&mut self, src: MReg, constant: u64) -> MReg {
        if constant == 0 {
            return src;
        }
        let rhs = MReg::V(self.materialize_int_const(constant, true));
        word_logical(&mut self.mfunc, LogicalKind::Eor, src, rhs)
    }

    /// Lowers `Op::Switch` on a `Ty::I128` scrutinee via `(lo ^ c_lo) | (hi ^ c_hi) == 0` chain.
    fn lower_switch_i128(
        &mut self,
        scrut: Value,
        default_tgt: blaze_lir::op::Target<'_>,
        cases: blaze_lir::op::Cases<'_>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let (sr_lo, sr_hi) = self.get_i128_pair(scrut, true);
        let mut resolved = guard_scratch(cap::Vec::new(), self.alloc);
        for (words, tgt) in cases {
            let lo = iconst_word_pair(words, 0);
            let hi = iconst_word_pair(words, 2);
            let mblk = self.resolve_deferred_edge(tgt.block, tgt.args, scratch_pairs)?;
            with alloc = self.alloc { resolved.0.push(((lo, hi), mblk)); }
        }
        if resolved.is_empty() {
            return self.emit_switch_target(default_tgt, scratch_pairs);
        }
        let def_mblk = self.resolve_deferred_edge(default_tgt.block, default_tgt.args, scratch_pairs)?;
        let n = resolved.len();
        for (k, &((c_lo, c_hi), ctgt)) in resolved.as_slice().iter().enumerate() {
            let is_last = k + 1 == n;
            let fall_blk = if is_last {
                def_mblk
            } else {
                self.new_mblock(false, self.cur_weight)
            };
            let d_lo = self.switch_half_diff(sr_lo, c_lo);
            let d_hi = self.switch_half_diff(sr_hi, c_hi);
            let diff = word_logical(&mut self.mfunc, LogicalKind::Orr, d_lo, d_hi);
            self.branch_zero(diff, true, true, ctgt, fall_blk);
            if !is_last {
                self.begin_switch_block(fall_blk);
            }
        }
        Ok(())
    }

    /// Builds `ParallelCopy` pairs for target block `target_lir_blk` with arguments `args`,
    /// omitting dead parameters (`use_count == 0`).
    fn build_edge_copy_pairs(
        &mut self,
        target_lir_blk: Block,
        args: blaze_lir::op::Values<'_>,
        out_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        out_pairs.0.clear();
        let param_range = self.view.params(target_lir_blk);
        for (param_inst, arg_val) in param_range.zip(args.iter()) {
            if self.inst_sel.use_counts().get(param_inst).copied().unwrap_or(0) == 0 {
                continue;
            }
            if ty_at(self.view, param_inst) == Ty::I128 {
                let (dst_lo, dst_hi) = at(self.inst_lower.result_pairs(), param_inst, (NONE_U32, NONE_U32));
                if dst_lo == NONE_U32 {
                    continue;
                }
                let (src_lo, src_hi) = self.get_i128_pair(arg_val, true);
                let d_lo = MReg::V(VReg(dst_lo));
                let d_hi = MReg::V(VReg(dst_hi));
                if d_lo != src_lo {
                    with alloc = out_pairs.allocator() { out_pairs.0.push((d_lo, src_lo)); }
                }
                if d_hi != src_hi {
                    with alloc = out_pairs.allocator() { out_pairs.0.push((d_hi, src_hi)); }
                }
                continue;
            }
            let dst_v = self.inst_lower.val_vregs().get(param_inst).copied().unwrap_or(NONE_U32);
            if dst_v == NONE_U32 {
                continue;
            }
            let src_reg = self.get_val(arg_val, true);
            let dst_reg = MReg::V(VReg(dst_v));
            if dst_reg != src_reg {
                with alloc = out_pairs.allocator() { out_pairs.0.push((dst_reg, src_reg)); }
            }
        }
        // An i128 argument can require two copies. ParallelCopy has a u16
        // length and splitting the simultaneous assignment can break cycles.
        if out_pairs.len() > usize::from(u16::MAX) {
            return Err(refuse(None, "too many parallel copies on a block edge"));
        }
        Ok(())
    }

    /// Emits a `Select` instruction, handling constant shortcuts, materialized `I1` zero-cost
    /// aliasing, `Csinc`/`Csinv`/`Csneg` fusion, and contiguous sibling `VFlag` reuse.
    fn lower_select(&mut self, inst: usize, cond_val: Value, t_val: Value, f_val: Value) {
        let res_ty = ty_at(self.view, inst);

        // Identical arms: `Select(c, x, x)` -> alias `x`!
        if t_val == f_val {
            if res_ty == Ty::I128 && !self.i128_has_q128(t_val) {
                let (lo, hi) = self.get_i128_pair(t_val, true);
                self.bind_i128_pair(inst, lo, hi);
                return;
            }
            let src = self.get_val(t_val, false);
            self.bind_alias_vreg(inst, src, res_ty);
            return;
        }

        // Scalar-pair `I128` select -> two `csel`s (avoids cross-bank NEON `dup`/`bsl`).
        if res_ty == Ty::I128 && !(self.i128_has_q128(t_val) && self.i128_has_q128(f_val)) {
            let (t_lo, t_hi) = self.get_i128_pair(t_val, true);
            let (f_lo, f_hi) = self.get_i128_pair(f_val, true);
            let (vf, mc) = self.ensure_cond_flags(cond_val);
            let (dst_lo, dst_hi) = self.alloc_i128_pair(inst);
            select_word(&mut self.mfunc, dst_lo, t_lo, f_lo, mc, vf);
            select_word(&mut self.mfunc, dst_hi, t_hi, f_hi, mc, vf);
            return;
        }

        // Scalar condition selecting a Q register.
        if res_ty.is_vector() || res_ty == Ty::I128 {
            let tr = self.get_val(t_val, false);
            let fr = self.get_val(f_val, false);
            let (vf, mc) = self.ensure_cond_flags(cond_val);
            let dst = self.alloc_res_vreg(inst, res_ty);
            emit_q128_select_raw(&mut self.mfunc, dst, tr, fr, vf, mc);
            return;
        }

        let t_const = self.const_u64(t_val);
        let f_const = self.const_u64(f_val);

        // SFI mode: always emit 64-bit `CSEL` (in Lean's verified subset), plus `CSDB` barrier on
        // Spectre v1 SLH clamps (`Flags::UNPREDICTABLE` from `tenant_cert::harden_spectre`).
        if let Some(sfi) = self.opts.sfi.filter(|_| is_scalar_int_or_ptr(res_ty)) {
            let tr = self.get_val(t_val, true);
            let fr = self.get_val(f_val, true);
            let (vf, mc) = self.ensure_cond_flags(cond_val);
            let dst = self.alloc_res_vreg(inst, res_ty);
            let mi = self.push_op(
                MOp::Csel { dst: MReg::V(dst), rn: tr, rm: fr, cond: mc, wide: true },
                MInstFlags::PINNED,
            );
            self.mfunc.set_vflag_use(mi, vf);
            if sfi.uses_slh_mem_guard() && self.view.flags(inst).contains(Flags::UNPREDICTABLE) {
                self.push_op(
                    MOp::RawWord {
                        word: crate::aarch64_spectre::CSDB,
                        defs_gpr: 0,
                        uses_gpr: 0,
                        defs_fp: 0,
                        uses_fp: 0,
                        writes_flags: false,
                        reads_flags: false,
                        is_mem_barrier: true,
                    },
                    MInstFlags::PINNED,
                );
            }
            return;
        }

        // Identical constant arms: `Select(c, k, k)` -> `MovImm k`!
        if let Some(tc) = t_const.filter(|&tc| Some(tc) == f_const && is_scalar_int_or_ptr(res_ty)) {
            let dst = self.alloc_res_vreg(inst, res_ty);
            self.push_op(
                MOp::MovImm { dst: MReg::V(dst), imm: tc, wide: int_bits(res_ty) == 64 },
                MInstFlags::REMATERIALIZABLE,
            );
            return;
        }

        // Materialized `I1` shortcuts:
        // - `Select(cond_i1, 1, 0)` -> zero-cost alias (NO `cmp #0; cset ne`!)
        // - `Select(cond_i1, 0, 1)` -> `eor rd, rc, #1`!
        let cond_reg = at(self.inst_lower.val_vregs(), cond_val.index(), NONE_U32);
        if cond_reg != NONE_U32
            && !flag_at(self.inst_sel.flags(), cond_val.index(), SelInstFlags::SKIP, false)
            && !flag_at(self.inst_sel.flags(), cond_val.index(), SelInstFlags::CMP_ALL_FUSED, false)
            && self.live_cmp.map_or(true, |lc| lc.lir_cmp != cond_val.0)
            && is_scalar_int_or_ptr(res_ty)
        {
            let cv = MReg::V(VReg(cond_reg));
            if t_const == Some(1) && f_const == Some(0) {
                self.bind_alias_vreg(inst, cv, res_ty);
                return;
            }
            if t_const == Some(0) && f_const == Some(1) {
                let dst = self.alloc_res_vreg(inst, res_ty);
                self.push_op(
                    MOp::LogicalImm {
                        dst: MReg::V(dst),
                        rn: cv,
                        imm: 1,
                        kind: LogicalKind::Eor,
                        wide: int_bits(res_ty) == 64,
                    },
                    MInstFlags::NONE,
                );
                return;
            }
        }

        // Scalar FP select -> `Fcsel`.
        if is_scalar_fp(res_ty) {
            let double = res_ty == Ty::F64;
            let tr = self.get_val(t_val, false);
            let fr = self.get_val(f_val, false);
            let (vf, mc) = self.ensure_cond_flags(cond_val);
            let dst = self.alloc_res_vreg(inst, res_ty);
            let mi = self.push_op(
                MOp::Fcsel { dst: MReg::V(dst), rn: tr, rm: fr, cond: mc, double },
                MInstFlags::NONE,
            );
            self.mfunc.set_vflag_use(mi, vf);
            return;
        }

        // AArch64 transforms the false operand. Invert the condition when the
        // transformed value was the true arm. Keep the original fusion priority.
        enum SelectOp { Plain, Inc, Inv, Neg }
        let bits = int_bits(res_ty);
        let wide = bits == 64;
        let full = bits == 32 || wide;
        let ones = Some(bit_mask(bits));
        let (kind, base, invert) = if t_const == Some(1) && f_const == Some(0) {
            (SelectOp::Inc, None, true)
        } else if t_const == Some(0) && f_const == Some(1) {
            (SelectOp::Inc, None, false)
        } else if full && t_const == ones && f_const == Some(0) {
            (SelectOp::Inv, None, true)
        } else if full && t_const == Some(0) && f_const == ones {
            (SelectOp::Inv, None, false)
        } else if full && self.is_add_one_of(t_val, f_val) {
            (SelectOp::Inc, Some(f_val), true)
        } else if full && self.is_add_one_of(f_val, t_val) {
            (SelectOp::Inc, Some(t_val), false)
        } else if full && self.is_unary_of(Op::Neg, t_val, f_val) {
            (SelectOp::Neg, Some(f_val), true)
        } else if full && self.is_unary_of(Op::Neg, f_val, t_val) {
            (SelectOp::Neg, Some(t_val), false)
        } else if full && self.is_unary_of(Op::Not, t_val, f_val) {
            (SelectOp::Inv, Some(f_val), true)
        } else if full && self.is_unary_of(Op::Not, f_val, t_val) {
            (SelectOp::Inv, Some(t_val), false)
        } else {
            (SelectOp::Plain, Some(t_val), false)
        };

        // Materialize before flags to keep Cmp adjacent to the select. A fused
        // operation reads its base once, or uses XZR for a constant pair.
        let rn = match base {
            Some(value) => self.get_val(value, true),
            None => MReg::XZR,
        };
        let rm = if matches!(kind, SelectOp::Plain) { self.get_val(f_val, true) } else { rn };
        let (vf, mc) = self.ensure_cond_flags(cond_val);
        let dst = MReg::V(self.alloc_res_vreg(inst, res_ty));
        let cond = if invert { mc.invert() } else { mc };
        let op = match kind {
            SelectOp::Plain => MOp::Csel { dst, rn, rm, cond, wide },
            SelectOp::Inc => MOp::Csinc { dst, rn, rm, cond, wide },
            SelectOp::Inv => MOp::Csinv { dst, rn, rm, cond, wide },
            SelectOp::Neg => MOp::Csneg { dst, rn, rm, cond, wide },
        };
        let mi = self.push_op(op, MInstFlags::NONE);
        self.mfunc.set_vflag_use(mi, vf);
    }

    fn is_add_one_of(&self, cand: Value, other: Value) -> bool {
        if self.view.op(cand.index()) != Op::Add {
            return false;
        }
        let mut o = self.view.operands(cand.index());
        let a = o.value();
        let b = o.value();
        (a == other && self.const_u64(b) == Some(1)) || (b == other && self.const_u64(a) == Some(1))
    }

    fn is_unary_of(&self, op: Op, cand: Value, other: Value) -> bool {
        self.view.op(cand.index()) == op && self.view.operands(cand.index()).value() == other
    }

    fn defer_split(
        &mut self,
        split_blk: MBlock,
        target_blk: MBlock,
        pairs: &[(MReg, MReg)],
        stores: &[DeferredOsrStore],
        emit_osr_poll: bool,
    ) -> Result<(), TierError> {
        let Ok(copy_len) = u16::try_from(pairs.len()) else {
            return Err(refuse(None, "parallel copies on a block edge exceed u16"));
        };
        let Ok(osr_store_len) = u16::try_from(stores.len()) else {
            return Err(refuse(None, "OSR stores on a block edge exceed u16"));
        };
        self.deferred_pairs.extend_from_slice(self.balloc, pairs);
        self.deferred_osr_stores.extend_from_slice(self.balloc, stores);
        self.deferred_splits.push(self.balloc, DeferredEdgeSplit {
            split_blk,
            target_blk,
            copy_len,
            osr_store_len,
            emit_osr_poll,
        });
        Ok(())
    }

    /// Emits `Op::Br(cond, then_tgt, else_tgt)` with `Tbz`/`Tbnz`, `Cbz`/`Cbnz`, fused `Cmp+BCond`,
    /// clean SSA `ParallelCopy` edge splitting, and OSR back-edge poll splitting.
    fn lower_br(
        &mut self,
        cond_val: Value,
        then_tgt: blaze_lir::op::Target<'_>,
        else_tgt: blaze_lir::op::Target<'_>,
        next_lir_blk: Option<usize>,
    ) -> Result<(), TierError> {
        let then_orig = at(self.block_sel.mblocks(), then_tgt.block.index(), MBlock(0));
        let else_orig = at(self.block_sel.mblocks(), else_tgt.block.index(), MBlock(0));
        let then_poll = self.is_osr_back_edge(then_tgt.block);
        let else_poll = self.is_osr_back_edge(else_tgt.block);

        let mut then_pairs = guard_scratch(cap::Vec::new(), self.alloc);
        let mut else_pairs = guard_scratch(cap::Vec::new(), self.alloc);
        let mut then_stores = guard_scratch(cap::Vec::new(), self.alloc);
        let mut else_stores = guard_scratch(cap::Vec::new(), self.alloc);
        if then_poll {
            self.collect_osr_edge_stores(then_tgt.block, then_tgt.args, &mut then_stores);
        }
        if else_poll {
            self.collect_osr_edge_stores(else_tgt.block, else_tgt.args, &mut else_stores);
        }
        self.build_edge_copy_pairs(then_tgt.block, then_tgt.args, &mut then_pairs)?;
        self.build_edge_copy_pairs(else_tgt.block, else_tgt.args, &mut else_pairs)?;

        // Process the then edge first, including when both edges fall through
        // to the same target. At most one split can follow the current block.
        let mut inline_split = None;
        let mut then_eff = then_orig;
        let mut else_eff = else_orig;
        for (block, target, pairs, stores, poll, effective) in [
            (then_tgt.block, then_orig, then_pairs, then_stores, then_poll, &mut then_eff),
            (else_tgt.block, else_orig, else_pairs, else_stores, else_poll, &mut else_eff),
        ] {
            if pairs.is_empty() && !poll {
                continue;
            }
            let split = self.new_mblock(false, self.cur_weight);
            if next_lir_blk == Some(block.index()) && inline_split.is_none() {
                inline_split = Some((split, target, pairs, stores, poll));
            } else {
                self.defer_split(split, target, pairs.as_slice(), stores.as_slice(), poll)?;
            }
            *effective = split;
        }
        self.emit_br_terminator(cond_val, then_eff, else_eff);

        // If we chose an inline fallthrough split block, emit it right now so `cur_blk` falls
        // directly into the `ParallelCopy` and then straight into its target block!
        if let Some((split_blk, target_blk, pairs, stores, do_poll)) = inline_split {
            self.mfunc.end_block(self.cur_blk);
            self.mfunc.begin_block(split_blk);
            self.cur_blk = split_blk;
            self.live_cmp = None;
            for &st in stores.as_slice().iter() {
                self.emit_store_osr_cell(st.cell_off, st.src, st.ty);
            }
            if !pairs.is_empty() {
                emit_parallel_copy(&mut self.mfunc, pairs.as_slice())?;
            }
            if do_poll {
                self.emit_osr_poll()?;
            }
            self.push_op(MOp::B { target: target_blk }, MInstFlags::TERMINATOR);
        }
        Ok(())
    }

    fn branch_flags(&mut self, vf: u32, cond: MCond, target: MBlock, fall: MBlock) {
        let br = self.push_op(MOp::BCond { cond, target }, MInstFlags::TERMINATOR);
        self.mfunc.set_vflag_use(br, vf);
        self.push_op(MOp::B { target: fall }, MInstFlags::TERMINATOR);
    }

    fn branch_known(&mut self, val: Value, inverted: bool, then_blk: MBlock, else_blk: MBlock) -> bool {
        if let Some(c) = self.const_u64(val) {
            let target = if ((c & 1) != 0) ^ inverted { then_blk } else { else_blk };
            self.push_op(MOp::B { target }, MInstFlags::TERMINATOR);
            return true;
        }
        if let Some(live) = self.live_cmp.filter(|cmp| cmp.lir_cmp == val.0) {
            let cond = if inverted { live.cond.invert() } else { live.cond };
            self.branch_flags(live.vflag, cond, then_blk, else_blk);
            return true;
        }
        false
    }

    fn branch_zero(&mut self, rt: MReg, zero: bool, wide: bool, target: MBlock, fall: MBlock) {
        let op = if zero { MOp::Cbz { rt, target, wide } } else { MOp::Cbnz { rt, target, wide } };
        self.push_op(op, MInstFlags::TERMINATOR);
        self.push_op(MOp::B { target: fall }, MInstFlags::TERMINATOR);
    }

    fn emit_br_terminator(&mut self, cond_val: Value, then_blk: MBlock, else_blk: MBlock) {
        if self.branch_known(cond_val, false, then_blk, else_blk) {
            return;
        }

        let (eff_val, inverted) = peel_bool_cond(
            self.view,
            self.inst_sel.const_u64s(),
            self.inst_sel.inst_blocks(),
            cond_val,
            self.cur_lir_blk,
        );
        let ci = eff_val.index();

        if self.branch_known(eff_val, inverted, then_blk, else_blk) {
            return;
        }

        let op = self.view.op(ci);
        let in_cur_block = self.inst_sel.inst_blocks().get(ci).copied() == Some(self.cur_lir_blk);
        if op == Op::Icmp {
            let mut o = self.view.operands(ci);
            let mut ic = o.int_cond();
            let a = o.value();
            let b = o.value();
            if inverted {
                ic = ic.invert();
            }
            if let Some((vf, mc)) = self.try_reuse_live_icmp(ic, a, b) {
                self.branch_flags(vf, mc, then_blk, else_blk);
                return;
            }
            if in_cur_block {
                let (ic, a, b, rhs) = canonical_icmp(ic, a, b, self.inst_sel.const_u64s());
                let rhs_zero = self.view.ty(a) != Ty::I128 && rhs == Some(0);
                if rhs_zero && matches!(ic, IntCond::Eq | IntCond::Ne) {
                    let op_bits = int_bits(self.view.ty(a));
                    let wide = op_bits == 64;

                    // A single-bit test works for folded and multi-use masks.
                    // Only a folded mask replaces the And for a general TstImm.
                    let folded = self.folded_test(ci, op_bits);
                    if let Some((x, imm)) = folded.or_else(|| self.and_test(a, op_bits)) {
                        if imm != 0 && (imm & (imm - 1)) == 0 {
                            let bit = u8_of(imm.trailing_zeros()).unwrap_or(0);
                            if u32::from(bit) < op_bits && bit <= 63 {
                                let rt = self.get_val(x, false);
                                let test = if ic == IntCond::Eq {
                                    MOp::Tbz { rt, bit, target: then_blk }
                                } else {
                                    MOp::Tbnz { rt, bit, target: then_blk }
                                };
                                self.push_op(test, MInstFlags::TERMINATOR);
                                self.push_op(MOp::B { target: else_blk }, MInstFlags::TERMINATOR);
                                return;
                            }
                        }
                        if folded.is_some() {
                            let rn = self.get_val(x, false);
                            let (_, vf) = self.push_flag_writer(MOp::TstImm { rn, imm, wide }, MInstFlags::NONE);
                            self.branch_flags(vf, int_cond_to_mcond(ic), then_blk, else_blk);
                            return;
                        }
                    }
                    let ar = self.get_val(a, false);
                    self.branch_zero(ar, ic == IntCond::Eq, wide, then_blk, else_blk);
                    return;
                }

                let (vf, mc, _int_cmp) = self.emit_icmp_flags(ci, ic, a, b);
                self.branch_flags(vf, mc, then_blk, else_blk);
                return;
            }
        }

        if op == Op::Fcmp && in_cur_block {
            let mut o = self.view.operands(ci);
            let fc = o.float_cond();
            let a = o.value();
            let b = o.value();
            if matches!(fc, FloatCond::False | FloatCond::True) {
                let target = if matches!(fc, FloatCond::True) ^ inverted { then_blk } else { else_blk };
                self.push_op(MOp::B { target }, MInstFlags::TERMINATOR);
                return;
            }
            if let Some((vf, mc)) = self.emit_fcmp_flags(fc, a, b) {
                let cond = if inverted { mc.invert() } else { mc };
                self.branch_flags(vf, cond, then_blk, else_blk);
                return;
            }
        }

        let cond_reg = self.get_val(eff_val, false);
        self.branch_zero(cond_reg, inverted, false, then_blk, else_blk);
    }

    fn push_fp_alu(
        &mut self,
        op: FpAluOp,
        dst: VReg,
        rn: MReg,
        rm: Option<MReg>,
        ra: Option<MReg>,
        double: bool,
    ) {
        self.push_op(MOp::FpAlu { op, dst: MReg::V(dst), rn, rm, ra, double }, MInstFlags::NONE);
    }

    fn lower_fp_unary(&mut self, inst: usize, ty: Ty, op: FpAluOp, src: Value) {
        let rn = self.get_val(src, false);
        let dst = self.alloc_res_vreg(inst, ty);
        self.push_fp_alu(op, dst, rn, None, None, ty == Ty::F64);
    }

    fn lower_fp_binary(
        &mut self,
        inst: usize,
        ty: Ty,
        op: FpAluOp,
        pat: SelPattern,
        lhs: Value,
        rhs: Value,
    ) {
        let (fp_op, a, b, acc) = if let SelPattern::Fmadd { a, b, acc } = pat {
            (FpAluOp::Madd, Value(a), Value(b), Some(Value(acc)))
        } else if let SelPattern::Fmsub { a, b, acc } = pat {
            (FpAluOp::Msub, Value(a), Value(b), Some(Value(acc)))
        } else {
            (op, lhs, rhs, None)
        };
        let rn = self.get_val(a, false);
        let rm = self.get_val(b, false);
        let (rn, rm) = if matches!(fp_op, FpAluOp::FminNm | FpAluOp::FmaxNm) {
            (quiet_numeric_operand(&mut self.mfunc, rn, ty), quiet_numeric_operand(&mut self.mfunc, rm, ty))
        } else {
            (rn, rm)
        };
        let ra = acc.map(|v| self.get_val(v, false));
        let dst = self.alloc_res_vreg(inst, ty);
        self.push_fp_alu(fp_op, dst, rn, Some(rm), ra, ty == Ty::F64);
    }

    /// A u32 splat, or an AND with one, leaves both high half-lanes clear.
    fn vec_lanes_fit_u32(&self, v: Value) -> bool {
        let is_u32_splat = |m: Value| {
            if self.view.op(m.index()) != Op::Splat {
                return false;
            }
            let src = self.view.operands(m.index()).value();
            self.const_u64(src).is_some_and(|c| c <= u64::from(u32::MAX))
        };
        if self.view.op(v.index()) == Op::And {
            let mut args = self.view.operands(v.index());
            let lhs = args.value();
            let rhs = args.value();
            is_u32_splat(lhs) || is_u32_splat(rhs)
        } else {
            is_u32_splat(v)
        }
    }

    fn vec_accumulator(&mut self, inst: usize, ty: Ty, acc: u32) -> VReg {
        let dst = self.alloc_res_vreg(inst, ty);
        if acc != NONE_U32 {
            let initial = self.get_val(Value(acc), false);
            push_vec_alu(&mut self.mfunc, dst, VecAluOp::Mov, initial, None, 0);
        }
        dst
    }

    /// Lowers a single LIR instruction `inst` inside LIR block `lir_b`.
    fn lower_inst(
        &mut self,
        inst: usize,
        next_lir_blk: Option<usize>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        if flag_at(self.inst_sel.flags(), inst, SelInstFlags::SKIP, false) {
            return Ok(());
        }

        let op = self.view.op(inst);
        let res_ty = ty_at(self.view, inst);
        let flags = self.view.flags(inst);
        let pat = at(self.inst_sel.patterns(), inst, SelPattern::None);
        let mut o = self.view.operands(inst);

        // Copy the accumulator before the destructive update. Its SSA value may stay live.
        if let SelPattern::Mull { a, b, acc, signed, high } = pat {
            let rn = self.get_val(Value(a), false);
            let rm = self.get_val(Value(b), false);
            let dst = self.vec_accumulator(inst, res_ty, acc);
            let long = VecAluOp::Mull { signed, high, accumulate: acc != NONE_U32 };
            let size = int_vec_elem_size(res_ty).and_then(|size| size.checked_sub(1))
                .ok_or_else(|| refuse(Some(inst), "invalid widening result width"))?;
            push_vec_alu(&mut self.mfunc, dst, long, rn, Some(rm), size);
            return Ok(());
        }
        if let SelPattern::Addlp { src, acc, signed, .. } = pat {
            let rn = self.get_val(Value(src), false);
            let dst = self.vec_accumulator(inst, res_ty, acc);
            let pair = VecAluOp::Addlp { signed, accumulate: acc != NONE_U32 };
            let size = int_vec_elem_size(res_ty).and_then(|size| size.checked_sub(1))
                .ok_or_else(|| refuse(Some(inst), "invalid widening result width"))?;
            push_vec_alu(&mut self.mfunc, dst, pair, rn, None, size);
            return Ok(());
        }
        if let SelPattern::DotOnes { src, acc, signed } = pat {
            let rn = self.get_val(Value(src), false);
            let ones = self.mfunc.alloc_vreg(VRegClass::Vec128);
            self.push_op(
                MOp::VecAlu {
                    op: VecAluOp::MoviImm { imm8: 1 }, dst: MReg::V(ones),
                    rn: MReg::vec(0), rm: None, elem_size: 0,
                },
                MInstFlags::REMATERIALIZABLE,
            );
            let dst = self.vec_accumulator(inst, res_ty, acc);
            let dot = if signed { VecAluOp::Sdot } else { VecAluOp::Udot };
            push_vec_alu(&mut self.mfunc, dst, dot, rn, Some(MReg::V(ones)), 2);
            return Ok(());
        }

        if let Some(plan) = vector_alu(op, res_ty) {
            let dst = self.alloc_res_vreg(inst, res_ty);
            let a = o.value();
            let rn = self.get_val(a, false);
            let arity = op.info().layout.fields().len();
            let (rm, const_shift, both_fit_u32) = if arity == 1 {
                (None, None, false)
            } else {
                let b = o.value();
                let const_shift = if matches!(op, Op::Shl | Op::Lshr | Op::Ashr) {
                    let elem_bits = u64::from(res_ty.lane().bits(64));
                    self.const_vec_splat_u64(b, elem_bits, 0).filter(|&k| k < elem_bits)
                } else {
                    None
                };
                let both_fit = matches!(plan, VectorAlu::Mul64)
                    && self.vec_lanes_fit_u32(a) && self.vec_lanes_fit_u32(b);
                (const_shift.is_none().then(|| self.get_val(b, false)), const_shift, both_fit)
            };
            let ra = (arity == 3).then(|| self.get_val(o.value(), false));
            plan.emit(&mut self.mfunc, dst, op, res_ty, rn, rm, ra, const_shift, both_fit_u32)
                .map_err(|why| refuse(Some(inst), why))?;
            return Ok(());
        }

        match op.legal_op() {
            LegalOp::Add
            | LegalOp::Sub
            | LegalOp::Mul
            | LegalOp::And
            | LegalOp::Or
            | LegalOp::Xor
            | LegalOp::Shl
            | LegalOp::Lshr
            | LegalOp::Ashr
            | LegalOp::Rotl
            | LegalOp::Rotr if res_ty == Ty::I128 => {
                self.lower_i128_alu(inst, op, o.value(), Some(o.value()))?;
            }
            LegalOp::Udiv | LegalOp::Sdiv | LegalOp::Urem | LegalOp::Srem if res_ty == Ty::I128 => {
                self.lower_i128_div_rem(inst, op, o.value(), o.value())?;
            }
            LegalOp::UaddSat | LegalOp::UsubSat | LegalOp::SaddSat | LegalOp::SsubSat if res_ty == Ty::I128 => {
                self.lower_i128_sat(inst, op, o.value(), o.value())?;
            }
            LegalOp::Neg | LegalOp::Not | LegalOp::Clz | LegalOp::Ctz | LegalOp::Popcnt | LegalOp::Bswap | LegalOp::Bitrev
                if res_ty == Ty::I128 =>
            {
                self.lower_i128_alu(inst, op, o.value(), None)?;
            }
            LegalOp::Param
            | LegalOp::Iconst
            | LegalOp::IconstWide
            | LegalOp::Fconst
            | LegalOp::FconstWide
            | LegalOp::Null
            | LegalOp::Uninit
            | LegalOp::Assume
            | LegalOp::SlotLive
            | LegalOp::SlotDead => {}

            LegalOp::Freeze | LegalOp::PtrAddr | LegalOp::Expose | LegalOp::FromExposed | LegalOp::PtrWithAddr => {
                if op == Op::PtrWithAddr {
                    let _ptr = o.value();
                }
                let a = o.value();
                if op == Op::Freeze && res_ty == Ty::I128 && !self.i128_has_q128(a) {
                    let (lo, hi) = self.get_i128_pair(a, true);
                    self.bind_i128_pair(inst, lo, hi);
                } else {
                    let ar = self.get_val(a, false);
                    self.bind_alias_vreg(inst, ar, res_ty);
                }
            }

            LegalOp::SlotAddr => {
                let slot = o.slot();
                let off = at(self.slot_off.as_slice(), slot.index(), 0);
                let dst = self.alloc_res_vreg(inst, Ty::PTR);
                self.emit_sp_plus_off(MReg::V(dst), off);
            }

            LegalOp::StackSave => {
                let dst = self.alloc_res_vreg(inst, Ty::PTR);
                self.push_op(MOp::MovSp { dst: MReg::V(dst), src: MReg::SP }, MInstFlags::PINNED);
            }

            LegalOp::StackRestore => {
                let saved = self.get_val(o.value(), false);
                self.push_op(
                    MOp::MovSp { dst: MReg::SP, src: saved },
                    MInstFlags::PINNED.union(MInstFlags::MEM_WRITE),
                );
            }

            LegalOp::DynAlloca => {
                let size_v = self.get_val(o.value(), false);
                let align_v = self.get_val(o.value(), false);
                let dst = self.alloc_res_vreg(inst, Ty::PTR);
                self.lower_dyn_alloca(dst, size_v, align_v);
            }

            LegalOp::PtrAdd => {
                let p = o.value();
                let by = o.value();
                let base = self.get_val(p, false);
                let by_bits = int_bits(self.view.ty(by));
                if let Some(c) = self.inst_sel.const_u64s().get(by.index()).copied().flatten() {
                    let signed_off = sign_extend_u64(c, by_bits);
                    if signed_off == 0 {
                        self.bind_alias_vreg(inst, base, Ty::PTR);
                        return Ok(());
                    }
                    let dst = self.alloc_res_vreg(inst, Ty::PTR);
                    self.emit_ptr_add_const(MReg::V(dst), base, signed_off);
                } else {
                    let (rn, rm, shift) = if let SelPattern::ShiftedBin { lhs, rhs, shift } = pat {
                        (self.get_val(Value(lhs), false), self.get_val(Value(rhs), false), Some(shift))
                    } else if by_bits == 64 || by_bits == 32 {
                        (base, self.get_val(by, true), None)
                    } else {
                        let raw = self.get_val(by, false);
                        (base, self.sign_extend_operand(raw, by_bits, true), None)
                    };
                    let dst = MReg::V(self.alloc_res_vreg(inst, Ty::PTR));
                    let add = if by_bits == 32 && shift.is_none() {
                        MOp::AddExt { dst, rn, rm, ext: MExt::Sxtw, wide: true, sets_flags: false }
                    } else {
                        MOp::AddReg { dst, rn, rm, shift, wide: true, sets_flags: false }
                    };
                    self.push_op(add, MInstFlags::NONE);
                }
            }

            LegalOp::Add | LegalOp::Sub => self.lower_add_sub(inst, op, o.value(), o.value(), res_ty, pat),

            LegalOp::Mul => {
                let a = o.value();
                let b = o.value();
                let ar = self.get_val(a, true);
                let br = self.get_val(b, true);
                let dst = self.alloc_res_vreg(inst, res_ty);
                emit_scalar_mul_raw(&mut self.mfunc, dst, ar, br, int_bits(res_ty));
            }

            LegalOp::Umulhi | LegalOp::Smulhi => {
                let a = o.value();
                let b = o.value();
                let bits = int_bits(res_ty);
                let ar = self.get_val(a, bits == 64);
                let br = self.get_val(b, bits == 64);
                let dst = self.alloc_res_vreg(inst, res_ty);
                let Ok(()) = emit_scalar_umulhi_smulhi_sink(
                    &mut MFuncRefSink::new(&mut self.mfunc),
                    dst,
                    op == Op::Smulhi,
                    ar,
                    br,
                    bits,
                );
            }

            LegalOp::Udiv | LegalOp::Sdiv | LegalOp::Urem | LegalOp::Srem => {
                self.lower_div_rem(inst, op, flags, o.value(), o.value(), res_ty);
            }

            LegalOp::Neg => {
                let a = o.value();
                let ar = self.get_val(a, true);
                let dst = self.alloc_res_vreg(inst, res_ty);
                emit_scalar_neg_raw(&mut self.mfunc, dst, ar, int_bits(res_ty));
            }

            LegalOp::And | LegalOp::Or | LegalOp::Xor => {
                self.lower_logical(inst, op, o.value(), o.value(), res_ty, pat);
            }

            LegalOp::Not => {
                let a = o.value();
                let ar = self.get_val(a, true);
                let dst = self.alloc_res_vreg(inst, res_ty);
                emit_scalar_not_raw(&mut self.mfunc, dst, ar, int_bits(res_ty));
            }

            LegalOp::Shl | LegalOp::Lshr | LegalOp::Ashr | LegalOp::Rotl | LegalOp::Rotr => {
                self.lower_shift_rotate(inst, op, o.value(), o.value(), res_ty);
            }

            LegalOp::Clz | LegalOp::Ctz | LegalOp::Popcnt | LegalOp::Bswap | LegalOp::Bitrev => {
                self.lower_bitop(inst, op, o.value(), res_ty);
            }

            LegalOp::Umin | LegalOp::Umax | LegalOp::Smin | LegalOp::Smax => {
                self.lower_minmax(inst, op, o.value(), o.value(), res_ty);
            }

            LegalOp::UaddSat | LegalOp::UsubSat | LegalOp::SaddSat | LegalOp::SsubSat => {
                self.lower_sat_arith(inst, op, o.value(), o.value(), res_ty);
            }

            LegalOp::UaddOverflow
            | LegalOp::UsubOverflow
            | LegalOp::SaddOverflow
            | LegalOp::SsubOverflow
            | LegalOp::UmulOverflow
            | LegalOp::SmulOverflow => {
                self.lower_overflow(inst, op, o.value(), o.value());
            }

            LegalOp::Project => {
                let src = o.value();
                let field = o.imm();
                let src_op = self.view.op(src.index());
                let aliased = if matches!(
                    src_op,
                    Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect
                ) {
                    self.get_or_alloc_call_ret_vreg(src.index(), to_idx(field)).unwrap_or(NONE_U32)
                } else {
                    let (v0, v1) = self.get_or_alloc_ovf_pair(src.index());
                    if field == 0 { v0 } else { v1 }
                };
                if aliased != NONE_U32 {
                    self.bind_alias_vreg(inst, MReg::V(VReg(aliased)), res_ty);
                } else {
                    return Err(refuse(Some(inst), "project of unsupported source"));
                }
            }

            LegalOp::DataAddr => {
                if at(self.inst_sel.use_counts(), inst, 0) == 0 {
                    return Ok(());
                }
                let ref_id = o.reference();
                let ref_rec = self.view.reference(ref_id);
                let dst = self.alloc_res_vreg(inst, Ty::PTR);
                let kind = RefKind::from_word(ref_rec.kind);
                if let Some(RefKind::Data) = kind {
                    let off = self.place_data_row(ref_rec.place, inst)?;
                    self.emit_relro_addr(dst, off);
                } else {
                    let (outside, space, is_static) = if let Some(RefKind::Static) = kind {
                        (Outside::Static(ref_rec.place), Space::Static, true)
                    } else if let Some(RefKind::Vtable) = kind {
                        (Outside::Vtable(ref_rec.place), Space::Vtable, false)
                    } else {
                        return Err(refuse(Some(inst), "unsupported data_addr kind"));
                    };
                    let target = self.targets.intern_outside(outside, space, is_static, self.names, inst)?;
                    self.emit_got_load_addr(dst, target);
                }
            }

            LegalOp::FuncAddr => {
                if at(self.inst_sel.use_counts(), inst, 0) == 0 {
                    return Ok(());
                }
                let ref_id = o.reference();
                let ref_rec = self.view.reference(ref_id);
                let target = self.targets.intern_outside_func(ref_rec.place, self.names)?;
                let dst = self.alloc_res_vreg(inst, Ty::PTR);
                self.emit_got_load_addr(dst, target);
            }

            LegalOp::TlsAddr => {
                self.lower_tls_addr(inst, o.reference(), scratch_pairs)?;
            }

            LegalOp::AtomicLoad => {
                let ptr = o.value();
                self.lower_atomic_load(inst, ptr, res_ty, flags)?;
            }

            LegalOp::AtomicStore => {
                let val = o.value();
                let ptr = o.value();
                self.lower_atomic_store(inst, val, ptr, flags)?;
            }

            LegalOp::AtomicRmw => {
                let kind = o.rmw();
                let ptr = o.value();
                let val = o.value();
                self.lower_atomic_rmw(inst, kind, ptr, val, res_ty, flags)?;
            }

            LegalOp::Cmpxchg => {
                let ptr = o.value();
                let exp = o.value();
                let new_v = o.value();
                self.lower_cmpxchg(inst, ptr, exp, new_v, flags)?;
            }

            LegalOp::Fence => {
                self.lower_fence(flags);
            }

            LegalOp::TargetIntrinsic => {
                let intr_id = o.intrinsic();
                let args = o.values();
                self.lower_target_intrinsic(inst, intr_id, args, res_ty, scratch_pairs)?;
            }

            LegalOp::Insert => {
                let vec_v = o.value();
                let val_v = o.value();
                let lane = o.imm();
                self.lower_vec_insert(inst, vec_v, val_v, lane, res_ty)?;
            }

            LegalOp::Icmp => {
                if let Some(mask) = mask_size(res_ty) {
                    let ic = o.int_cond();
                    let a = o.value();
                    let b = o.value();
                    let ar = self.get_val(a, false);
                    let br = self.get_val(b, false);
                    let Some(SplatKind::Int { elem_size }) = conversion_vector_kind(self.view.ty(a)) else {
                        return Err(refuse(Some(inst), "invalid compare lanes"));
                    };
                    let cmp = self.mfunc.alloc_vreg(VRegClass::Vec128);
                    emit_vec_icmp_raw(&mut self.mfunc, cmp, ic, ar, br, elem_size);
                    let result = resize_mask(&mut self.mfunc, MReg::V(cmp), res_ty.lanes(), elem_size, mask)
                        .ok_or_else(|| refuse(Some(inst), "invalid compare mask"))?;
                    self.bind_alias_vreg(inst, result, res_ty);
                    return Ok(());
                }
                if flag_at(self.inst_sel.flags(), inst, SelInstFlags::CMP_ALL_FUSED, false) {
                    return Ok(());
                }
                let ic = o.int_cond();
                let a = o.value();
                let b = o.value();
                let (vf, mc) = if let Some((lvf, lmc)) = self.try_reuse_live_icmp(ic, a, b) {
                    (lvf, lmc)
                } else {
                    let (vf, mc, int_cmp) = self.emit_icmp_flags(inst, ic, a, b);
                    // Keep flags live across non-flag-clobbering ops for sibling `Select`/`Br`/`Icmp`!
                    self.live_cmp = Some(LiveCmp {
                        lir_cmp: u32_of(inst).unwrap_or(NONE_U32),
                        vflag: vf,
                        cond: mc,
                        int_cmp,
                    });
                    (vf, mc)
                };
                let dst = self.alloc_res_vreg(inst, Ty::I1);
                emit_cset_raw(&mut self.mfunc, dst, vf, mc);
            }

            LegalOp::Fcmp => {
                if flag_at(self.inst_sel.flags(), inst, SelInstFlags::CMP_ALL_FUSED, false) {
                    return Ok(());
                }
                let fc = o.float_cond();
                let a = o.value();
                let b = o.value();
                if res_ty.is_vector() {
                    self.live_cmp = None;
                    let ar = self.get_val(a, false);
                    let br = self.get_val(b, false);
                    let dst = self.alloc_res_vreg(inst, res_ty);
                    emit_vec_fcmp_raw(
                        &mut self.mfunc, &mut self.next_vflag, dst, fc, self.view.ty(a), (ar, br), res_ty,
                    ).map_err(|why| refuse(Some(inst), why))?;
                    return Ok(());
                }
                match fc {
                    FloatCond::False | FloatCond::True => {
                        let dst = self.alloc_res_vreg(inst, Ty::I1);
                        let imm = if fc == FloatCond::True { 1 } else { 0 };
                        self.push_op(
                            MOp::MovImm { dst: MReg::V(dst), imm, wide: false },
                            MInstFlags::REMATERIALIZABLE,
                        );
                    }
                    FloatCond::One | FloatCond::Ueq => {
                        let double = self.view.ty(a) == Ty::F64;
                        let ar = self.get_val(a, false);
                        let br = self.get_val(b, false);
                        let (_, vf) = self.push_flag_writer(
                            MOp::FpCmp { rn: ar, rm: br, double },
                            MInstFlags::NONE,
                        );
                        let (c1, c2) = if fc == FloatCond::One {
                            (MCond::Mi, MCond::Gt)
                        } else {
                            (MCond::Eq, MCond::Vs)
                        };
                        let t1 = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                        emit_cset_raw(&mut self.mfunc, t1, vf, c1);
                        let t2 = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                        emit_cset_raw(&mut self.mfunc, t2, vf, c2);
                        let dst = self.alloc_res_vreg(inst, Ty::I1);
                        self.push_op(
                            MOp::LogicalReg {
                                dst: MReg::V(dst),
                                rn: MReg::V(t1),
                                rm: MReg::V(t2),
                                shift: None,
                                invert_rm: false,
                                kind: LogicalKind::Orr,
                                wide: false,
                            },
                            MInstFlags::NONE,
                        );
                    }
                    FloatCond::Oeq | FloatCond::Une | FloatCond::Olt | FloatCond::Ole
                    | FloatCond::Ogt | FloatCond::Oge | FloatCond::Ord | FloatCond::Uno
                    | FloatCond::Ult | FloatCond::Ule | FloatCond::Ugt | FloatCond::Uge => {
                        if let Some((vf, mc)) = self.emit_fcmp_flags(fc, a, b) {
                            let dst = self.alloc_res_vreg(inst, Ty::I1);
                            emit_cset_raw(&mut self.mfunc, dst, vf, mc);
                            self.live_cmp = Some(LiveCmp {
                                lir_cmp: u32_of(inst).unwrap_or(NONE_U32),
                                vflag: vf,
                                cond: mc,
                                int_cmp: None,
                            });
                        }
                    }
                }
            }

            LegalOp::Select => {
                let c = o.value();
                let t = o.value();
                let f = o.value();
                if let Some(from) = mask_size(self.view.ty(c)) {
                    let to = match conversion_vector_kind(res_ty) {
                        Some(SplatKind::Int { elem_size } | SplatKind::Float { elem_size }) => elem_size,
                        Some(SplatKind::Identity128) => 4,
                        None => return Err(refuse(Some(inst), "invalid vector select")),
                    };
                    let cr = self.get_val(c, false);
                    let tr = self.get_val(t, false);
                    let fr = self.get_val(f, false);
                    let mask = resize_mask(&mut self.mfunc, cr, res_ty.lanes(), from, to)
                        .ok_or_else(|| refuse(Some(inst), "invalid select mask"))?;
                    let dst = self.alloc_res_vreg(inst, res_ty);
                    push_vec_alu(&mut self.mfunc, dst, VecAluOp::Mov, mask, None, 0);
                    push_vec_alu(&mut self.mfunc, dst, VecAluOp::Bsl, tr, Some(fr), 0);
                } else {
                    self.lower_select(inst, c, t, f);
                }
            }

            LegalOp::Conversion(_) => {
                let a = o.value();
                let src_ty = self.view.ty(a);
                let plan = plan_a64_conversion(op, src_ty, res_ty, self.opts.preserve_all_cold)
                    .map_err(|why| refuse(Some(inst), why))?;
                if matches!(plan.action, ConversionAction::FloatToInt { bits: 1 | 8 | 16, .. }) {
                    self.live_cmp = None;
                }
                match plan.action {
                    ConversionAction::Bitcast(transfer) => {
                        if src_ty == Ty::I128 && !self.i128_has_q128(a) {
                            if res_ty == Ty::I128 {
                                let pair = self.get_i128_pair(a, true);
                                self.bind_i128_pair(inst, pair.0, pair.1);
                            } else {
                                self.pack_i128_vector(inst, res_ty, a);
                            }
                        } else {
                            let ar = self.get_val(a, false);
                            match transfer {
                                BitcastMove::Alias if src_ty.is_vector() && is_scalar_fp(res_ty) => {
                                    let dst = self.alloc_res_vreg(inst, res_ty);
                                    push_vec_alu(&mut self.mfunc, dst, VecAluOp::Mov, ar, None, 0);
                                }
                                BitcastMove::Alias => self.bind_alias_vreg(inst, ar, res_ty),
                                BitcastMove::Scalar(op) => {
                                    let dst = self.alloc_res_vreg(inst, res_ty);
                                    self.push_fp_alu(op, dst, ar, None, None, res_ty.bits(64) == 64);
                                }
                                BitcastMove::Vector { from_gpr, elem_size } => {
                                    let dst = self.alloc_res_vreg(inst, res_ty);
                                    let kind = SplatKind::Int { elem_size };
                                    if from_gpr {
                                        emit_vec_splat_raw(&mut self.mfunc, dst, ar, kind);
                                    } else {
                                        emit_vec_extract_raw(&mut self.mfunc, dst, ar, kind, 0);
                                    }
                                }
                            }
                        }
                    }
                    ConversionAction::I128ToFloat { signed } => self.lower_i128_to_fp(inst, signed, a, res_ty)?,
                    ConversionAction::FloatToI128 { signed } => {
                        self.lower_fp_to_i128(inst, signed, self.view.flags(inst), a)?;
                    }
                    ConversionAction::Extend { .. } | ConversionAction::Truncate { .. }
                    | ConversionAction::Float(_) | ConversionAction::FloatToInt { .. } => {
                        if src_ty.is_vector() {
                            let ar = self.get_val(a, false);
                            let result = if let ConversionAction::Extend { to: 128, signed } = plan.action {
                                let lane = self.conversion_input_lane(inst, src_ty, ar)?;
                                let lo = emit_conversion_lane(
                                    &mut self.mfunc, &mut self.next_vflag, plan, src_ty.lane(), Ty::I128, lane,
                                ).ok_or_else(|| refuse(Some(inst), "invalid wide extension"))?;
                                let hi = extension_high_word(&mut self.mfunc, lo, signed);
                                let dst = self.mfunc.alloc_vreg(VRegClass::Vec128);
                                emit_i128_pack_raw(&mut self.mfunc, dst, (lo, hi));
                                MReg::V(dst)
                            } else {
                                emit_vec_conversion_lanes_raw(
                                    &mut self.mfunc, &mut self.next_vflag, plan, src_ty, res_ty, ar,
                                ).map_err(|why| refuse(Some(inst), why))?
                            };
                            self.bind_alias_vreg(inst, result, res_ty);
                            return Ok(());
                        }
                        if let ConversionAction::Truncate { to } = plan.action {
                            if self.value_fits_zero_extended_bits(a, to) {
                                let ar = self.get_val(a, false);
                                self.bind_alias_vreg(inst, ar, res_ty);
                                return Ok(());
                            }
                        }
                        let ar = if src_ty == Ty::I128 {
                            self.get_i128_pair(a, false).0
                        } else {
                            self.get_val(a, false)
                        };
                        let result = emit_conversion_lane(
                            &mut self.mfunc, &mut self.next_vflag, plan, src_ty, res_ty, ar,
                        ).ok_or_else(|| refuse(Some(inst), "unsupported native lane conversion"))?;
                        if let ConversionAction::Extend { to: 128, signed } = plan.action {
                            let hi = extension_high_word(&mut self.mfunc, result, signed);
                            self.bind_i128_pair(inst, result, hi);
                        } else {
                            self.bind_alias_vreg(inst, result, res_ty);
                        }
                    }
                }
            }

            LegalOp::Splat => {
                let a = o.value();
                let Some(kind) = conversion_vector_kind(res_ty) else {
                    return Err(refuse(Some(inst), "splat on unsupported vector type"));
                };
                let (zero, allow_zero_reg) = match kind {
                    SplatKind::Int { .. } => (
                        self.inst_sel.const_u64s().get(a.index()).copied().flatten() == Some(0),
                        true,
                    ),
                    SplatKind::Float { .. } => (
                        view_fconst_bits(self.view, a.index()) == Some(0),
                        false,
                    ),
                    SplatKind::Identity128 => {
                        self.bind_single_i128_lane(inst, res_ty, a);
                        return Ok(());
                    }
                };
                let dst = self.alloc_res_vreg(inst, res_ty);
                if zero {
                    self.push_op(
                        MOp::VecAlu {
                            op: VecAluOp::Zero,
                            dst: MReg::V(dst),
                            rn: MReg::vec(0),
                            rm: None,
                            elem_size: 0,
                        },
                        MInstFlags::REMATERIALIZABLE,
                    );
                } else {
                    let mut sr = self.get_val(a, allow_zero_reg);
                    if let Some(size) = mask_size(res_ty) {
                        sr = canonical_mask_lane(&mut self.mfunc, sr, size);
                    }
                    emit_vec_splat_raw(&mut self.mfunc, dst, sr, kind);
                }
            }

            LegalOp::Bitmask => {
                let a = o.value();
                let src_ty = self.view.ty(a);
                let mask_r = self.get_val(a, false);
                let dst = if res_ty == Ty::I128 {
                    let (lo, hi) = self.alloc_i128_pair(inst);
                    (lo, Some(hi))
                } else {
                    (self.alloc_res_vreg(inst, res_ty), None)
                };
                emit_vec_bitmask_raw(&mut self.mfunc, dst, mask_r, src_ty)
                    .map_err(|why| refuse(Some(inst), why))?;
            }

            LegalOp::Vconst => {
                let bytes = vec_constant_bytes(res_ty, o.constant())
                    .ok_or_else(|| refuse(Some(inst), "invalid vector constant"))?;
                let reg = self.materialize_vec16_bytes(bytes);
                self.bind_alias_vreg(inst, MReg::V(reg), res_ty);
            }
            LegalOp::Fcopysign => {
                let lhs = self.get_val(o.value(), false);
                let rhs = self.get_val(o.value(), false);
                let dst = self.alloc_res_vreg(inst, res_ty);
                emit_fcopysign_raw(&mut self.mfunc, dst, res_ty, lhs, rhs);
            }
            LegalOp::ReduceAdd | LegalOp::ReduceMul | LegalOp::ReduceAnd | LegalOp::ReduceOr | LegalOp::ReduceXor
            | LegalOp::ReduceUmin | LegalOp::ReduceUmax | LegalOp::ReduceSmin | LegalOp::ReduceSmax => {
                let a = o.value();
                let src = self.get_val(a, false);
                let dst = self.alloc_res_vreg(inst, res_ty);
                emit_int_reduce_raw(&mut self.mfunc, dst, op, self.view.ty(a), src)
                    .map_err(|why| refuse(Some(inst), why))?;
            }
            LegalOp::ReduceFadd | LegalOp::ReduceFmul | LegalOp::ReduceFmin | LegalOp::ReduceFmax => {
                let (fp, init) = if op == Op::ReduceFadd {
                    (FpAluOp::Add, Some(self.get_val(o.value(), false)))
                } else if op == Op::ReduceFmul {
                    (FpAluOp::Mul, Some(self.get_val(o.value(), false)))
                } else if op == Op::ReduceFmin {
                    (FpAluOp::FminNm, None)
                } else {
                    (FpAluOp::FmaxNm, None)
                };
                let a = o.value();
                let src = self.get_val(a, false);
                let result = emit_fp_reduce_raw(
                    &mut self.mfunc, fp, self.view.ty(a), src, init, flags.contains(Flags::REASSOC),
                ).map_err(|why| refuse(Some(inst), why))?;
                self.bind_alias_vreg(inst, result, res_ty);
            }
            LegalOp::Extract => {
                let a = o.value();
                let lane = u8_of(o.imm()).ok_or_else(|| refuse(Some(inst), "invalid extract lane"))?;
                let Some(kind) = conversion_vector_kind(self.view.ty(a)) else {
                    return Err(refuse(Some(inst), "vector extract on unsupported type"));
                };
                let src = self.get_val(a, false);
                if matches!(kind, SplatKind::Identity128) {
                    // The selection walk marks this I128_IS_Q128. Pair consumers unpack lazily.
                    self.bind_alias_vreg(inst, src, res_ty);
                    return Ok(());
                }
                let dst = self.alloc_res_vreg(inst, res_ty);
                if res_ty == Ty::I1 {
                    let cls = if matches!(kind, SplatKind::Int { elem_size: 3 }) {
                        VRegClass::Gpr64
                    } else {
                        VRegClass::Gpr32
                    };
                    let tmp = self.mfunc.alloc_vreg(cls);
                    emit_vec_extract_raw(&mut self.mfunc, tmp, src, kind, lane);
                    emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst), MReg::V(tmp), 1);
                } else {
                    emit_vec_extract_raw(&mut self.mfunc, dst, src, kind, lane);
                }
            }

            LegalOp::Shuffle => {
                let a = o.value();
                let b = o.value();
                let mask = o.mask();
                let ar = self.get_val(a, false);
                let br = self.get_val(b, false);
                let indices = A64Shuffle::plan(self.view.ty(a), self.view.ty(b), res_ty, mask)
                    .and_then(A64Shuffle::byte_indices)
                    .ok_or_else(|| refuse(Some(inst), "invalid shuffle operands"))?;
                let cache = &mut self.block_vec16_consts;
                let block = self.cur_blk;
                let result = emit_vec_shuffle_raw(&mut self.mfunc, ar, br, indices, |mfunc, bytes| {
                    materialize_vec16_bytes_cached(mfunc, cache, block, bytes)
                });
                self.bind_alias_vreg(inst, result, res_ty);
            }

            LegalOp::Swizzle => {
                let a = o.value();
                let idx = o.value();
                let ar = self.get_val(a, false);
                let ir = self.get_val(idx, false);
                let dst = self.alloc_res_vreg(inst, res_ty);
                push_vec_alu(&mut self.mfunc, dst, VecAluOp::Tbl1, ar, Some(ir), 0);
            }

            LegalOp::Load | LegalOp::Store => {
                if self.opts.sfi.is_some() {
                    self.live_cmp = None;
                }
                let value = if op == Op::Store { Some(o.value()) } else { None };
                let ptr = o.value();
                let off = o.offset();
                let ty = value.map_or(res_ty, |val| self.view.ty(val));
                let is_vol = flags.contains(Flags::VOLATILE);
                if let Some(val) = value {
                    if ty == Ty::I128 && !self.i128_has_q128(val) {
                        if is_vol {
                            // A pair of volatile stores would expose two accesses.
                            let pair = self.get_i128_pair(val, true);
                            let q = self.mfunc.alloc_vreg(VRegClass::Vec128);
                            emit_i128_pack_raw(&mut self.mfunc, q, pair);
                            let addr = self.select_mem_addr(ptr, off, MemSize::Q128, pat);
                            emit_scalar_store_raw(&mut self.mfunc, MReg::V(q), addr, ty, true);
                        } else {
                            self.lower_i128_store(val, ptr, off, pat);
                        }
                        return Ok(());
                    }
                }
                let access = memory_access_ty(ty).ok_or_else(|| refuse(Some(inst), "invalid memory type"))?;
                let size = mem_size_for_ty(access).ok_or_else(|| refuse(Some(inst), "invalid memory width"))?;
                let addr = self.select_mem_addr(ptr, off, size, pat);
                if access != ty {
                    let elem_size = u8_of(access.bits(64).trailing_zeros().saturating_sub(3))
                        .ok_or_else(|| refuse(Some(inst), "invalid vector payload width"))?;
                    let kind = SplatKind::Int { elem_size };
                    let raw = self.mfunc.alloc_vreg(scalar_gpr(access == Ty::I64));
                    if let Some(val) = value {
                        let source = self.get_val(val, false);
                        emit_vec_extract_raw(&mut self.mfunc, raw, source, kind, 0);
                        emit_scalar_store_raw(&mut self.mfunc, MReg::V(raw), addr, access, is_vol);
                    } else {
                        emit_scalar_load_raw(&mut self.mfunc, raw, addr, access, is_vol);
                        let dst = self.alloc_res_vreg(inst, ty);
                        emit_vec_splat_raw(&mut self.mfunc, dst, MReg::V(raw), kind);
                    }
                } else if let Some(val) = value {
                    let src = self.get_val(val, !size.is_fp_or_vec());
                    emit_scalar_store_raw(&mut self.mfunc, src, addr, ty, is_vol);
                } else {
                    let dst = self.alloc_res_vreg(inst, ty);
                    emit_scalar_load_raw(&mut self.mfunc, dst, addr, ty, is_vol);
                }
            }

            LegalOp::Memcpy | LegalOp::Memmove | LegalOp::Memset => {
                self.lower_bulk(op, flags, o.value(), o.value(), o.value())?;
            }

            LegalOp::Memcmp => {
                let a = o.value();
                let b = o.value();
                let len = o.value();
                let dst = self.alloc_res_vreg(inst, res_ty);
                if self.inst_sel.const_u64s().get(len.index()).copied().flatten() == Some(0) {
                    self.push_op(
                        MOp::MovImm { dst: MReg::V(dst), imm: 0, wide: false },
                        MInstFlags::NONE,
                    );
                } else {
                    self.emit_c_bulk_call("memcmp", a, b, len)?;
                    self.push_op(
                        MOp::Mov { dst: MReg::V(dst), src: MReg::p(PReg::X0), wide: false },
                        MInstFlags::NONE,
                    );
                }
            }

            LegalOp::Fadd => self.lower_fp_binary(inst, res_ty, FpAluOp::Add, pat, o.value(), o.value()),
            LegalOp::Fsub => self.lower_fp_binary(inst, res_ty, FpAluOp::Sub, pat, o.value(), o.value()),
            LegalOp::Fmul => self.lower_fp_binary(inst, res_ty, FpAluOp::Mul, pat, o.value(), o.value()),
            LegalOp::Fdiv => self.lower_fp_binary(inst, res_ty, FpAluOp::Div, pat, o.value(), o.value()),
            LegalOp::FminNum => self.lower_fp_binary(inst, res_ty, FpAluOp::FminNm, pat, o.value(), o.value()),
            LegalOp::FmaxNum => self.lower_fp_binary(inst, res_ty, FpAluOp::FmaxNm, pat, o.value(), o.value()),
            LegalOp::Fminimum => self.lower_fp_binary(inst, res_ty, FpAluOp::Fmin, pat, o.value(), o.value()),
            LegalOp::Fmaximum => self.lower_fp_binary(inst, res_ty, FpAluOp::Fmax, pat, o.value(), o.value()),

            LegalOp::Frem => {
                let a = o.value();
                let b = o.value();
                self.lower_frem(inst, a, b, res_ty, scratch_pairs)?;
            }

            LegalOp::Fneg => self.lower_fp_unary(inst, res_ty, FpAluOp::Neg, o.value()),
            LegalOp::Fabs => self.lower_fp_unary(inst, res_ty, FpAluOp::Abs, o.value()),
            LegalOp::Sqrt => self.lower_fp_unary(inst, res_ty, FpAluOp::Sqrt, o.value()),
            LegalOp::Floor => self.lower_fp_unary(inst, res_ty, FpAluOp::RintM, o.value()),
            LegalOp::Ceil => self.lower_fp_unary(inst, res_ty, FpAluOp::RintP, o.value()),
            LegalOp::Ftrunc => self.lower_fp_unary(inst, res_ty, FpAluOp::RintZ, o.value()),
            LegalOp::Nearest => self.lower_fp_unary(inst, res_ty, FpAluOp::RintN, o.value()),
            LegalOp::Fround => self.lower_fp_unary(inst, res_ty, FpAluOp::RintA, o.value()),

            LegalOp::Fma | LegalOp::Fmuladd => {
                let a = o.value();
                let b = o.value();
                let c = o.value();
                let ar = self.get_val(a, false);
                let br = self.get_val(b, false);
                let cr = self.get_val(c, false);
                let dst = self.alloc_res_vreg(inst, res_ty);
                self.push_fp_alu(FpAluOp::Madd, dst, ar, Some(br), Some(cr), res_ty == Ty::F64);
            }

            LegalOp::Call | LegalOp::CallIndirect | LegalOp::Invoke | LegalOp::InvokeIndirect
            | LegalOp::TailCall | LegalOp::TailCallIndirect => {
                let callee = if matches!(op, Op::Call | Op::Invoke | Op::TailCall) {
                    CallCallee::Direct(o.reference())
                } else {
                    CallCallee::Indirect(o.value())
                };
                let sig_id = o.sig();
                let edges = if matches!(op, Op::Invoke | Op::InvokeIndirect) {
                    Some((o.block(), o.block()))
                } else {
                    None
                };
                let args = o.values();
                let tail = matches!(op, Op::TailCall | Op::TailCallIndirect)
                    || (edges.is_none()
                        && flag_at(self.inst_sel.flags(), inst, SelInstFlags::IMPLICIT_TAIL_CALL, false));
                if tail {
                    self.lower_tail_call(inst, callee, sig_id, args, scratch_pairs)?;
                } else {
                    self.lower_call(inst, callee, sig_id, args, res_ty, edges, scratch_pairs)?;
                }
            }

            LegalOp::Resume => {
                let exc = o.value();
                let exc_r = self.get_val(exc, true);
                self.mfunc.push_parallel_copy(&[(MReg::gpr(0), exc_r)], MInstFlags::NONE);
                let target_id = self.targets.intern_c_name("_Unwind_Resume")?;
                let call_mi = self.emit_direct_call_site(target_id, CallClobbers::C_ABI_ARM64);
                // `_Unwind_Resume` ALWAYS gets a `Continue` row (libunwind phase 2 queries this site!).
                self.attach_unwind_row(call_mi, None)?;
                let imm = u16_of(BRK_UNREACHABLE).ok_or_else(|| refuse(Some(inst), "trap code exceeds BRK immediate"))?;
                self.push_op(
                    MOp::Brk { imm },
                    MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP).union(MInstFlags::COLD),
                );
            }

            LegalOp::Jump => {
                let tgt = o.target();
                let dst_mblk = at(self.block_sel.mblocks(), tgt.block.index(), MBlock(0));
                let is_poll = self.is_osr_back_edge(tgt.block);
                if is_poll {
                    let mut osr_stores = guard_scratch(cap::Vec::new(), self.alloc);
                    self.collect_osr_edge_stores(tgt.block, tgt.args, &mut osr_stores);
                    for &st in osr_stores.as_slice().iter() {
                        self.emit_store_osr_cell(st.cell_off, st.src, st.ty);
                    }
                }
                self.build_edge_copy_pairs(tgt.block, tgt.args, scratch_pairs)?;
                if !scratch_pairs.is_empty() {
                    emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
                }
                if is_poll {
                    self.emit_osr_poll()?;
                }
                self.push_op(MOp::B { target: dst_mblk }, MInstFlags::TERMINATOR);
            }

            LegalOp::Br => {
                let cond_val = o.value();
                let then_tgt = o.target();
                let else_tgt = o.target();
                self.lower_br(cond_val, then_tgt, else_tgt, next_lir_blk)?;
            }

            LegalOp::Switch => {
                let scrut = o.value();
                let default_tgt = o.target();
                let cases = o.cases(scrut);
                self.lower_switch(scrut, default_tgt, cases, scratch_pairs)?;
            }

            LegalOp::Return => {
                let vals = o.values();
                scratch_pairs.0.clear();
                let mut gpr_r: u8 = 0;
                let mut fp_r: u8 = 0;
                let sig = self.view.sig(SigId(self.view.head.sig));
                let mut carry_op = None;
                for (field, (rv, ret)) in vals.iter().zip(sig.rets).enumerate() {
                    if self.entry_carry && field + 1 == sig.rets.len() {
                        let constant = self.const_u64(rv);
                        let tag = if constant.is_some() { MReg::XZR } else { self.get_val(rv, false) };
                        carry_op = Some(result_carry_op(tag, constant));
                        continue;
                    }
                    let ty = self.view.ty(rv);
                    if ty == Ty::I128 {
                        let (lo, hi) = self.get_i128_pair(rv, true);
                        with alloc = scratch_pairs.allocator() {
                            scratch_pairs.0.push((MReg::gpr(gpr_r), lo));
                            scratch_pairs.0.push((MReg::gpr(gpr_r + 1), hi));
                        }
                        gpr_r += 2;
                    } else if is_scalar_fp(ty) || ty.is_vector() {
                        let sr = self.get_val(rv, false);
                        with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::vec(fp_r), sr)); }
                        fp_r += 1;
                    } else {
                        let src = self.get_val(rv, true);
                        let sr = emit_abi_value_raw(&mut self.mfunc, src, ret);
                        with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::gpr(gpr_r), sr)); }
                        gpr_r += 1;
                    }
                }
                if let Some(op) = carry_op {
                    // Consume the tag before assigning X0. Copies and restores preserve NZCV.
                    self.push_op(op, MInstFlags::PINNED);
                }
                if !scratch_pairs.is_empty() {
                    emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
                }
                self.push_op(MOp::Ret, MInstFlags::TERMINATOR);
            }

            LegalOp::Unreachable => {
                let imm = u16_of(BRK_UNREACHABLE).ok_or_else(|| refuse(Some(inst), "trap code exceeds BRK immediate"))?;
                let trap_idx = u32_of(self.trap_kinds.len())
                    .ok_or(TierError::TooLarge { tier: TIER, what: "trap table rows" })?;
                let ord = self.inst_lower.site_indices().get(inst).copied()
                    .filter(|&o| o != NONE_U32)
                    .ok_or_else(|| refuse(Some(inst), "missing unreachable ordinal"))?;
                let mut held = Held::Unknown;
                let blk = Block(*self.inst_sel.inst_blocks().get(inst)
                    .ok_or_else(|| refuse(Some(inst), "missing unreachable block"))?);
                let switch_term = at(self.sole_switch_default.as_slice(), to_idx(blk.0), NONE_U32);
                if self.view.block(blk).start == inst && switch_term != NONE_U32 {
                    let scrut = self.view.operands(to_idx(switch_term)).value();
                    if self.view.ty(scrut) != Ty::I128 {
                        let sr = self.get_val(scrut, false);
                        scratch_pairs.0.clear();
                        with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::gpr(9), sr)); }
                        emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
                        held = Held::Reg(9);
                    }
                }
                with alloc = self.alloc { self.trap_kinds.0.push((TrapKind::Intrinsic, ord, held)); }
                let mi = self.push_op(
                    MOp::Brk { imm },
                    MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP),
                );
                self.mfunc.attach_note(mi, MNoteKind::Trap { trap_idx });
            }

            LegalOp::Trap => {
                let code = o.imm();
                let imm = u16_of(code).ok_or_else(|| refuse(Some(inst), "trap code exceeds BRK immediate"))?;
                self.push_op(
                    MOp::Brk { imm },
                    MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP),
                );
            }

            LegalOp::Asm | LegalOp::AsmBr | LegalOp::FrameAddress | LegalOp::ReturnAddress
            | LegalOp::StackPointer | LegalOp::NonCpu(_) => return Err(refuse(Some(inst), op.name())),
        }

        Ok(())
    }

    fn select_mem_addr(&mut self, ptr: Value, off: i32, size: MemSize, pat: SelPattern) -> AddrMode {
        if let SelPattern::MemSp { off: sp_off } = pat {
            AddrMode::BaseOff { base: self.frame_base_reg(), off: sp_off }
        } else if let SelPattern::MemBaseOff { base, off: comb_off } = pat {
            AddrMode::BaseOff { base: self.get_val(Value(base), false), off: comb_off }
        } else if let SelPattern::MemScaledIdx { base, idx, shift }
            | SelPattern::MemUxtwIdx { base, idx, shift } = pat
        {
            let br = self.get_val(Value(base), false);
            let ir = self.get_val(Value(idx), true);
            if matches!(pat, SelPattern::MemUxtwIdx { .. }) {
                AddrMode::UxtwIdx { base: br, idx: ir, shift }
            } else {
                AddrMode::ScaledIdx { base: br, idx: ir, shift }
            }
        } else {
            let br = self.get_val(ptr, false);
            self.addr_base_off(br, i64::from(off), size)
        }
    }

    fn alias_result(&mut self, inst: usize, src: Value, ty: Ty) {
        let reg = self.get_val(src, false);
        self.bind_alias_vreg(inst, reg, ty);
    }

    /// Prefer a constant RHS without reordering two constants.
    fn immediate_rhs(&self, a: Value, b: Value, commute: bool) -> (Value, Value, Option<u64>) {
        let rhs = self.const_u64(b);
        if !commute || rhs.is_some() {
            return (a, b, rhs);
        }
        if let Some(lhs) = self.const_u64(a) {
            return (b, a, Some(lhs));
        }
        (a, b, rhs)
    }

    fn lower_add_sub(&mut self, inst: usize, op: Op, a: Value, b: Value, res_ty: Ty, pat: SelPattern) {
        let bits = int_bits(res_ty);
        let wide = bits == 64;
        let sub = op == Op::Sub;
        let fused = if let (false, SelPattern::Madd { a: ma, b: mb, acc })
            | (true, SelPattern::Msub { a: ma, b: mb, acc }) = (sub, pat)
        {
            let rn = self.get_val(Value(ma), true);
            let rm = self.get_val(Value(mb), true);
            let ra = self.get_val(Value(acc), true);
            let dst = MReg::V(self.alloc_res_vreg(inst, res_ty));
            if sub {
                MOp::Msub { dst, rn, rm, ra, wide }
            } else {
                MOp::Madd { dst, rn, rm, ra, wide }
            }
        } else if let SelPattern::ShiftedBin { lhs, rhs, shift } = pat {
            let rn = self.get_val(Value(lhs), true);
            let rm = self.get_val(Value(rhs), true);
            let dst = MReg::V(self.alloc_res_vreg(inst, res_ty));
            if sub {
                MOp::SubReg { dst, rn, rm, shift: Some(shift), wide, sets_flags: false }
            } else {
                MOp::AddReg { dst, rn, rm, shift: Some(shift), wide, sets_flags: false }
            }
        } else if let SelPattern::ExtAddSub { lhs, rhs, ext } = pat {
            let rn = self.get_val(Value(lhs), false);
            let rm = self.get_val(Value(rhs), true);
            let dst = MReg::V(self.alloc_res_vreg(inst, res_ty));
            if sub {
                MOp::SubExt { dst, rn, rm, ext, wide: true, sets_flags: false }
            } else {
                MOp::AddExt { dst, rn, rm, ext, wide: true, sets_flags: false }
            }
        } else {
            let (lhs, rhs, imm) = self.immediate_rhs(a, b, !sub);
            let mask = bit_mask(bits);
            if imm.is_some_and(|c| c & mask == 0) {
                return self.alias_result(inst, lhs, res_ty);
            }
            let rhs_const = imm.filter(|&c| scalar_add_sub_imm(c, bits, sub).is_some());
            let (ar, br) = self.arithmetic_regs(lhs, rhs, rhs_const.is_some(), true);
            let dst = self.alloc_res_vreg(inst, res_ty);
            return emit_scalar_add_sub_raw(&mut self.mfunc, dst, ar, br, rhs_const, bits, sub);
        };
        self.push_op(fused, MInstFlags::NONE);
    }

    fn lower_logical(&mut self, inst: usize, op: Op, a: Value, b: Value, res_ty: Ty, pat: SelPattern) {
        let bits = int_bits(res_ty);
        let wide = bits == 64;
        let kind = scalar_logical_kind(op);

        if let SelPattern::Ubfx { x, immr, imms } = pat {
            let rn = self.get_val(Value(x), true);
            let dst = MReg::V(self.alloc_res_vreg(inst, res_ty));
            self.push_op(MOp::Ubfm { dst, rn, immr, imms, wide }, MInstFlags::NONE);
        } else if let SelPattern::Bfxil { dst: old, src, width } = pat {
            let dr = self.get_val(Value(old), true);
            let rn = self.get_val(Value(src), true);
            let dst = MReg::V(self.alloc_res_vreg(inst, res_ty));
            self.push_op(MOp::Mov { dst, src: dr, wide }, MInstFlags::NONE);
            self.push_op(MOp::Bfxil { dst, rn, lsb: 0, width, wide }, MInstFlags::NONE);
        } else if let SelPattern::LogicalNot { lhs, rhs } | SelPattern::ShiftedBin { lhs, rhs, .. } = pat {
            let rn = self.get_val(Value(lhs), true);
            let rm = self.get_val(Value(rhs), true);
            let dst = MReg::V(self.alloc_res_vreg(inst, res_ty));
            let shift = if let SelPattern::ShiftedBin { shift: amount, .. } = pat {
                Some(amount)
            } else {
                None
            };
            self.push_op(
                MOp::LogicalReg { dst, rn, rm, shift, invert_rm: shift.is_none(), kind, wide },
                MInstFlags::NONE,
            );
        } else {
            let (lhs, rhs, imm) = self.immediate_rhs(a, b, true);
            let mask = bit_mask(bits);
            let identity = if op == Op::And { mask } else { 0 };
            if imm.is_some_and(|c| c & mask == identity) {
                return self.alias_result(inst, lhs, res_ty);
            }
            let rhs_const = imm.filter(|&c| scalar_logical_imm(kind, c, bits));
            let ar = self.get_val(lhs, true);
            let br = if rhs_const.is_some() { MReg::XZR } else { self.get_val(rhs, true) };
            let dst = self.alloc_res_vreg(inst, res_ty);
            emit_scalar_logical_raw(&mut self.mfunc, dst, kind, ar, br, rhs_const, bits);
        }
    }

    fn lower_shift_rotate(&mut self, inst: usize, op: Op, a: Value, b: Value, res_ty: Ty) {
        let bits = int_bits(res_ty);
        if bits == 1 {
            return self.alias_result(inst, a, res_ty);
        }
        let rotate = matches!(op, Op::Rotl | Op::Rotr);
        if let Some(c) = self.const_u64(b) {
            let amt = scalar_shift_amount(op, c, bits);
            if amt == 0 {
                return self.alias_result(inst, a, res_ty);
            }
            let ar = self.get_val(a, true);
            let dst = self.alloc_res_vreg(inst, res_ty);
            if rotate {
                emit_scalar_rotate_const_raw(&mut self.mfunc, dst, ar, amt, bits);
            } else {
                emit_scalar_shift_const_raw(&mut self.mfunc, dst, op, ar, amt, bits);
            }
            return;
        }

        // Peel masks and casts already enforced by the hardware shift amount.
        let req_mask = u64::from(bits - 1);
        let peeled = peel_shift_mask(self.view, self.inst_sel.const_u64s(), b.index(), req_mask);
        let ar = self.get_val(a, true);
        let br = self.get_val(Value(u32_of(peeled).unwrap_or(b.0)), true);
        let dst = self.alloc_res_vreg(inst, res_ty);
        if rotate {
            emit_scalar_rotate_var_raw(&mut self.mfunc, dst, op, ar, br, bits);
        } else {
            emit_scalar_shift_var_raw(&mut self.mfunc, dst, op, ar, br, bits);
        }
    }

    fn lower_div_rem(
        &mut self,
        inst: usize,
        op: Op,
        flags: Flags,
        a: Value,
        b: Value,
        res_ty: Ty,
    ) {
        let bits = int_bits(res_ty);
        let a_raw = self.get_val(a, false);
        let b_raw = self.get_val(b, false);
        let zero_trap_blk = if !flags.contains(Flags::NONZERO) {
            Some(self.get_div_zero_trap())
        } else {
            None
        };
        let ovf_trap_blk = if op == Op::Sdiv && !flags.contains(Flags::NSW) {
            Some(self.get_div_ovf_trap())
        } else {
            None
        };
        let after_zero_blk = zero_trap_blk.map(|_| self.new_mblock(false, self.cur_weight));
        let after_ovf_blk = ovf_trap_blk.map(|_| self.new_mblock(false, self.cur_weight));
        let dst = self.alloc_res_vreg(inst, res_ty);
        if ovf_trap_blk.is_some() || zero_trap_blk.is_some() {
            self.live_cmp = None;
        }
        let mut sink = MFuncRefSink::new_in_block(&mut self.mfunc, self.cur_blk);
        let Ok(()) = emit_scalar_div_rem_sink(
            &mut sink,
            &mut self.next_vflag,
            dst,
            op,
            a_raw,
            b_raw,
            bits,
            zero_trap_blk,
            ovf_trap_blk,
            after_zero_blk,
            after_ovf_blk,
        );
        if let Some(blk) = sink.cur_block {
            self.cur_blk = blk;
        }
    }

    fn lower_bitop(&mut self, inst: usize, op: Op, a: Value, res_ty: Ty) {
        let bits = int_bits(res_ty);
        if (op == Op::Bswap && bits <= 8) || (op == Op::Bitrev && bits == 1) {
            return self.alias_result(inst, a, res_ty);
        }
        let ar = self.get_val(a, true);
        let dst = self.alloc_res_vreg(inst, res_ty);
        emit_scalar_bitop_raw(&mut self.mfunc, dst, op, ar, bits);
    }

    fn lower_minmax(&mut self, inst: usize, op: Op, a: Value, b: Value, res_ty: Ty) {
        let bits = int_bits(res_ty);
        let has_cssc = (self.opts.machine.features & Machine::CSSC) != 0;
        let ar_raw = self.get_val(a, true);
        let br_raw = self.get_val(b, true);
        let dst = self.alloc_res_vreg(inst, res_ty);
        if !(has_cssc && (bits == 32 || bits == 64)) {
            self.live_cmp = None;
        }
        emit_scalar_minmax_raw(
            &mut self.mfunc,
            &mut self.next_vflag,
            dst,
            op,
            ar_raw,
            br_raw,
            bits,
            has_cssc,
        );
    }

    /// Returns `true` if `val` is statically guaranteed to already have bits `[63:to_bits]` all zero,
    /// allowing `Op::Trunc` to zero-cost alias `val`'s SSA `VReg` without emitting `mov`/`and`.
    fn value_fits_zero_extended_bits(&self, val: Value, to_bits: u32) -> bool {
        let vi = val.index();
        let src_bits = int_bits(self.view.ty(val));
        if src_bits == 0 || to_bits == 0 {
            return false;
        }
        if src_bits <= to_bits {
            return true;
        }
        let target_mask = bit_mask(to_bits);
        if let Some(c) = self.const_u64(val) {
            return (c & !target_mask) == 0;
        }
        let op = self.view.op(vi);
        if op == Op::Lshr {
            let mut o = self.view.operands(vi);
            let _lhs = o.value();
            self.const_u64(o.value()).is_some_and(|k| {
                let amt = trunc_u32(k) & (src_bits - 1);
                src_bits - amt <= to_bits
            })
        } else if op == Op::Zext {
            let inner = self.view.operands(vi).value();
            let plan = ConversionPlan::plan_op(op, self.view.ty(inner), self.view.ty(val));
            matches!(plan, Ok(ConversionPlan { clean: InputClean::Zero { bits }, .. }) if bits <= to_bits)
        } else if op == Op::And {
            let mut o = self.view.operands(vi);
            let x = o.value();
            let y = o.value();
            let high = bit_mask(src_bits) & !target_mask;
            let clears_high = |v| self.const_u64(v).is_some_and(|c| c & high == 0);
            clears_high(x) || clears_high(y)
        } else {
            matches!(op, Op::Clz | Op::Ctz | Op::Popcnt) && to_bits >= 8
        }
    }

    /// Add/sub immediate forms read SP, not ZR, for register 31 in the first operand.
    fn arithmetic_regs(&mut self, a: Value, b: Value, immediate: bool, allow_zr: bool) -> (MReg, MReg) {
        let ar = self.get_val(a, !immediate && allow_zr);
        let br = if immediate { MReg::XZR } else { self.get_val(b, allow_zr) };
        (ar, br)
    }

    /// Saturating and overflow operations can only use an unnegated unsigned immediate.
    fn unsigned_rhs(&self, op: Op, b: Value, bits: u32) -> Option<u64> {
        if matches!(op, Op::UsubSat | Op::UsubOverflow)
            || (matches!(op, Op::UaddSat | Op::UaddOverflow) && matches!(bits, 32 | 64))
        {
            self.const_u64(b)
        } else {
            None
        }
    }

    /// Lowers saturating integer arithmetic (`UsubSat`, `UaddSat`, `SaddSat`, `SsubSat`) across
    /// `I1`, `I8`, `I16`, `I32`, and `I64`, preserving `misel`'s zero-extended narrow SSA invariant.
    fn lower_sat_arith(&mut self, inst: usize, op: Op, a: Value, b: Value, res_ty: Ty) {
        let bits = int_bits(res_ty);
        let b_const = self.unsigned_rhs(op, b, bits)
            .filter(|&c| encode_add_sub_imm12(c & bit_mask(bits)).is_some());
        let allow_zr = bits >= 32 || matches!(op, Op::UaddSat | Op::UsubSat);
        let (ar, br) = self.arithmetic_regs(a, b, b_const.is_some(), allow_zr);
        let dst = self.alloc_res_vreg(inst, res_ty);
        self.live_cmp = None;
        let Ok(()) = emit_scalar_sat_arith_sink(
            &mut MFuncRefSink::new(&mut self.mfunc),
            &mut self.next_vflag,
            dst,
            op,
            ar,
            br,
            b_const,
            bits,
        );
    }

    /// Lowers `{T, i1}` overflow ops (`UaddOverflow`, `UsubOverflow`, `SaddOverflow`,
    /// `SsubOverflow`, `UmulOverflow`, `SmulOverflow`) across `I1..=I64`, reusing or allocating
    /// `(val_v, flag_v)` via `get_or_alloc_ovf_pair(inst)` for zero-instruction `Op::Project`.
    fn lower_overflow(&mut self, inst: usize, op: Op, a: Value, b: Value) {
        let op_ty = self.view.ty(a);
        let w = int_bits(op_ty);
        let (val_id, flag_id) = self.get_or_alloc_ovf_pair(inst);
        let val_v = VReg(val_id);
        let flag_v = VReg(flag_id);
        let b_imm12 = self.unsigned_rhs(op, b, w)
            .and_then(|c| encode_add_sub_imm12(c & bit_mask(w)));
        let needs_sext = matches!(op, Op::SaddOverflow | Op::SsubOverflow if w < 32)
            || matches!(op, Op::SmulOverflow if w <= 32);
        let (ar, br) = self.arithmetic_regs(a, b, b_imm12.is_some(), !needs_sext);
        if op != Op::UaddOverflow || w >= 32 {
            self.live_cmp = None;
        }
        emit_scalar_overflow_raw(
            &mut self.mfunc,
            &mut self.next_vflag,
            val_v,
            flag_v,
            op,
            ar,
            br,
            b_imm12,
            w,
        );
    }

    /// Emits an adjacent `PINNED` GOT address-load pair (`adrp x17` + `ldr dst, [x17, #0]`) for
    /// `Static` / `Func` / `Vtable` addresses. Using reserved `X17` for `Adrp` guarantees `n.at == r.at + 4`
    /// even under register spilling, and avoids `SiteKind::Call` misclassification.
    fn emit_got_load_addr(&mut self, dst: VReg, target: u32) {
        emit_got_load_addr_raw(&mut self.mfunc, dst, target);
    }

    /// Emits an adjacent `PINNED` `OWN_RELRO` address pair (`adrp x17` + `add dst, x17, #lo12`).
    fn emit_relro_addr(&mut self, dst: VReg, relro_off: u32) {
        emit_relro_addr_raw(&mut self.mfunc, dst, relro_off);
    }

    fn place_data_row(&mut self, root_row: u32, inst: usize) -> Result<u32, TierError> {
        super::lir_helpers::place_data_rows(
            root_row,
            &self.view.tables(),
            self.names,
            self.data_relro_off,
            super::lir_helpers::DataOutput::Selected(&mut self.relro, &mut self.targets),
            inst,
            self.alloc,
        ).map_err(|err| err.into_tier(inst))
    }

    /// Resolves a CFG target edge `(target_lir_blk, args)` to an `MBlock`, allocating a deferred
    /// edge-split block with `ParallelCopy` when the edge carries live block arguments.
    /// Must be called while the dominating branch block is still open so lazy constants dominate!
    fn resolve_deferred_edge(
        &mut self,
        target_lir_blk: Block,
        args: blaze_lir::op::Values<'_>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<MBlock, TierError> {
        let orig = at(self.block_sel.mblocks(), target_lir_blk.index(), MBlock(0));
        let is_poll = self.is_osr_back_edge(target_lir_blk);
        let mut osr_stores = guard_scratch(cap::Vec::new(), self.alloc);
        if is_poll {
            self.collect_osr_edge_stores(target_lir_blk, args, &mut osr_stores);
        }
        self.build_edge_copy_pairs(target_lir_blk, args, scratch_pairs)?;
        if scratch_pairs.is_empty() && !is_poll {
            return Ok(orig);
        }
        let split = self.new_mblock(false, self.cur_weight);
        self.defer_split(split, orig, scratch_pairs.as_slice(), osr_stores.as_slice(), is_poll)?;
        Ok(split)
    }

    fn begin_switch_block(&mut self, block: MBlock) {
        self.mfunc.end_block(self.cur_blk);
        self.mfunc.begin_block(block);
        self.cur_blk = block;
        self.live_cmp = None;
    }

    /// Test a leaf for equality or split a search range at an unsigned pivot.
    fn emit_switch_branch(
        &mut self,
        rn: MReg,
        wide: bool,
        val: u64,
        cond: MCond,
        target: MBlock,
        fall: MBlock,
    ) {
        if val == 0 && matches!(cond, MCond::Eq) {
            self.push_op(MOp::Cbz { rt: rn, target, wide }, MInstFlags::TERMINATOR);
        } else {
            let cmp = if let Some((imm12, shift12)) = encode_add_sub_imm12(val) {
                MOp::CmpImm { rn, imm12, shift12, wide }
            } else {
                let rm = MReg::V(self.materialize_int_const(val, wide));
                MOp::CmpReg { rn, rm, shift: None, wide }
            };
            let (_, vf) = self.push_flag_writer(cmp, MInstFlags::NONE);
            let br = self.push_op(MOp::BCond { cond, target }, MInstFlags::TERMINATOR);
            self.mfunc.set_vflag_use(br, vf);
        }
        self.push_op(MOp::B { target: fall }, MInstFlags::TERMINATOR);
    }

    /// Lowers `Op::Switch(scrut, default_tgt, cases)` iteratively (zero recursion) into an SSA
    /// compare-branch chain (<= 4 cases) or `O(log N)` binary-search dispatch tree (> 4 cases),
    /// handling all target edge `ParallelCopy` arguments cleanly.
    fn lower_switch(
        &mut self,
        scrut: Value,
        default_tgt: blaze_lir::op::Target<'_>,
        cases: blaze_lir::op::Cases<'_>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        if self.view.ty(scrut) == Ty::I128 {
            return self.lower_switch_i128(scrut, default_tgt, cases, scratch_pairs);
        }
        let scrut_bits = int_bits(self.view.ty(scrut));
        let wide = scrut_bits == 64;

        // Constant scrutinee fast path: branch directly to the matching case or default.
        if let Some(const_scrut) = self.const_u64(scrut) {
            let masked_scrut = const_scrut & bit_mask(scrut_bits);
            for (words, tgt) in cases {
                if iconst_word_pair(words, 0) == masked_scrut {
                    return self.emit_switch_target(tgt, scratch_pairs);
                }
            }
            return self.emit_switch_target(default_tgt, scratch_pairs);
        }

        // Materialize scrutinee & all deferred edge-copy arguments in the dominating `cur_blk`
        // BEFORE splitting into dispatch blocks so every SSA value strictly dominates its uses!
        let scrut_reg = self.get_val(scrut, false);
        let mut resolved = guard_scratch(cap::Vec::new(), self.alloc);
        for (words, tgt) in cases {
            let val = iconst_word_pair(words, 0);
            let mblk = self.resolve_deferred_edge(tgt.block, tgt.args, scratch_pairs)?;
            with alloc = self.alloc { resolved.0.push((val, mblk)); }
        }
        if resolved.is_empty() {
            return self.emit_switch_target(default_tgt, scratch_pairs);
        }

        let def_mblk = self.resolve_deferred_edge(default_tgt.block, default_tgt.args, scratch_pairs)?;
        resolved.as_mut_slice().sort_unstable_by_key(|&(v, _)| v);

        // Iterative worklist `(blk, lo, hi)` for binary search (`hi - lo > 4`) + linear leaf (`<= 4`).
        // The first item runs in the already-open `self.cur_blk`; the last emitted block stays open
        // for `select_mfunc_ssa` to call `end_block(self.cur_blk)`.
        let mut work = guard_scratch(cap::Vec::new(), self.alloc);
        let mut cur_lo = 0usize;
        let mut cur_hi = resolved.len();
        loop {
            if cur_hi - cur_lo <= 4 {
                for k in cur_lo..cur_hi {
                    let Some(&(cv, ctgt)) = resolved.as_slice().get(k) else {
                        continue;
                    };
                    let is_last = k + 1 == cur_hi;
                    let fall_blk = if is_last {
                        def_mblk
                    } else {
                        self.new_mblock(false, self.cur_weight)
                    };
                    self.emit_switch_branch(scrut_reg, wide, cv, MCond::Eq, ctgt, fall_blk);
                    if !is_last {
                        self.begin_switch_block(fall_blk);
                    }
                }
            } else {
                let mid = cur_lo + (cur_hi - cur_lo) / 2;
                let pivot = resolved.as_slice().get(mid).map_or(0, |&(v, _)| v);
                let lo_blk = self.new_mblock(false, self.cur_weight);
                let hi_blk = self.new_mblock(false, self.cur_weight);
                self.emit_switch_branch(scrut_reg, wide, pivot, MCond::Lo, lo_blk, hi_blk);
                with alloc = self.alloc {
                    work.0.push((hi_blk, mid, cur_hi));
                    work.0.push((lo_blk, cur_lo, mid));
                }
            }

            let Some((next_blk, next_lo, next_hi)) = work.0.pop() else {
                break;
            };
            self.begin_switch_block(next_blk);
            cur_lo = next_lo;
            cur_hi = next_hi;
        }
        Ok(())
    }

    /// Finish the current block with a branch and start the next block in emission order.
    fn branch_and_begin(&mut self, target: MBlock, next: MBlock) {
        self.push_op(MOp::B { target }, MInstFlags::TERMINATOR);
        self.mfunc.end_block(self.cur_blk);
        self.mfunc.begin_block(next);
        self.cur_blk = next;
        self.live_cmp = None;
    }

    fn alloca_alignment(&mut self, align: MReg, minimum: u16, cond: MCond) -> VReg {
        let rm = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
        self.push_op(MOp::MovImm { dst: rm, imm: u64::from(minimum), wide: true }, MInstFlags::NONE);
        let (_, vf) = self.push_flag_writer(
            MOp::CmpImm { rn: align, imm12: minimum, shift12: false, wide: true },
            MInstFlags::NONE,
        );
        let dst = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        let select = self.push_op(
            MOp::Csel { dst: MReg::V(dst), rn: align, rm, cond, wide: true },
            MInstFlags::NONE,
        );
        self.mfunc.set_vflag_use(select, vf);
        dst
    }

    fn commit_and_probe_sp(&mut self, next_sp: VReg) {
        self.push_op(
            MOp::MovSp { dst: MReg::SP, src: MReg::V(next_sp) },
            MInstFlags::PINNED.union(MInstFlags::MEM_WRITE),
        );
        self.push_op(
            MOp::Str {
                src: MReg::XZR,
                addr: AddrMode::BaseOff { base: MReg::SP, off: 0 },
                size: MemSize::X64,
            },
            MInstFlags::PINNED.union(MInstFlags::MEM_WRITE),
        );
    }

    /// Lowers `Op::DynAlloca(size_v, align_v) -> dst` on AArch64:
    /// - ZST (`size == 0`): returns `max(align, 1)` without modifying `SP`.
    /// - Non-zero (`size > 0`): aligns `(SP - size)` down to `max(align, 16)` (preserving AArch64
    ///   16-byte hardware SP alignment + arbitrary over-alignment `align > 16`), reserves
    ///   `outgoing_args_bytes` below the buffer when needed, and probes every 4 KiB guard page.
    fn lower_dyn_alloca(&mut self, dst: VReg, size_v: MReg, align_v: MReg) {
        self.live_cmp = None;
        let zst_blk = self.new_mblock(false, 1);
        let alloc_blk = self.new_mblock(false, self.cur_weight);
        let overflow = self.new_mblock(false, 1);
        let align_blk = self.new_mblock(false, self.cur_weight);
        let probe_loop = self.new_mblock(false, 1);
        let probe_step = self.new_mblock(false, 1);
        let probe_done = self.new_mblock(false, self.cur_weight);
        let join_blk = self.new_mblock(false, self.cur_weight);

        // cur_blk: branch to ZST fast path when size == 0.
        self.push_op(MOp::Cbz { rt: size_v, target: zst_blk, wide: true }, MInstFlags::TERMINATOR);
        self.branch_and_begin(alloc_blk, zst_blk);

        // zst_blk: return max(align, 1) as a non-null aligned dangling pointer, leaving SP intact.
        let zst_ptr = self.alloca_alignment(align_v, 1, MCond::Hs);
        self.mfunc.push_parallel_copy(&[(MReg::V(dst), MReg::V(zst_ptr))], MInstFlags::NONE);
        self.branch_and_begin(join_blk, alloc_blk);

        // alloc_blk: compute eff_align = max(align, 16), aligned_ptr = (SP - size) & !(eff_align - 1).
        let eff_align = self.alloca_alignment(align_v, 16, MCond::Hi);
        let mask = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        self.push_op(
            MOp::SubImm {
                dst: MReg::V(mask),
                rn: MReg::V(eff_align),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let cur_sp = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        self.push_op(MOp::MovSp { dst: MReg::V(cur_sp), src: MReg::SP }, MInstFlags::PINNED);
        let raw_sp = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        let (_, size_flags) = self.push_flag_writer(
            MOp::SubReg {
                dst: MReg::V(raw_sp),
                rn: MReg::V(cur_sp),
                rm: size_v,
                shift: None,
                wide: true,
                sets_flags: true,
            },
            MInstFlags::NONE,
        );
        // A wrapped address could otherwise move SP upwards and skip the guard.
        let underflow = self.push_op(
            MOp::BCond { cond: MCond::Ls, target: overflow },
            MInstFlags::TERMINATOR,
        );
        self.mfunc.set_vflag_use(underflow, size_flags);
        self.branch_and_begin(align_blk, overflow);
        self.push_op(MOp::Udf, MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP).union(MInstFlags::COLD));
        self.begin_switch_block(align_blk);
        let aligned_ptr = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        self.push_op(
            MOp::LogicalReg {
                dst: MReg::V(aligned_ptr),
                rn: MReg::V(raw_sp),
                rm: MReg::V(mask),
                shift: None,
                invert_rm: true,
                kind: LogicalKind::And,
                wide: true,
            },
            MInstFlags::NONE,
        );
        let final_sp = if self.outgoing_args_bytes == 0 {
            self.push_op(
                MOp::Cbz { rt: MReg::V(aligned_ptr), target: overflow, wide: true },
                MInstFlags::TERMINATOR,
            );
            aligned_ptr
        } else {
            let fsp = self.mfunc.alloc_vreg(VRegClass::Gpr64);
            let reserve = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
            self.push_op(
                MOp::MovImm { dst: reserve, imm: u64::from(self.outgoing_args_bytes), wide: true },
                MInstFlags::NONE,
            );
            let (_, flags) = self.push_flag_writer(
                MOp::SubReg {
                    dst: MReg::V(fsp), rn: MReg::V(aligned_ptr), rm: reserve,
                    shift: None, wide: true, sets_flags: true,
                },
                MInstFlags::NONE,
            );
            let underflow = self.push_op(
                MOp::BCond { cond: MCond::Ls, target: overflow },
                MInstFlags::TERMINATOR,
            );
            self.mfunc.set_vflag_use(underflow, flags);
            fsp
        };
        self.branch_and_begin(probe_loop, probe_loop);

        // Compare the remaining distance before subtracting a page.
        let current = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
        let remaining = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
        self.push_op(MOp::MovSp { dst: current, src: MReg::SP }, MInstFlags::PINNED);
        self.push_op(
            MOp::SubReg {
                dst: remaining, rn: current, rm: MReg::V(final_sp),
                shift: None, wide: true, sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let (_, vf_pr) = self.push_flag_writer(
            MOp::CmpImm { rn: remaining, imm12: 1, shift12: true, wide: true },
            MInstFlags::NONE,
        );
        let br_done = self.push_op(MOp::BCond { cond: MCond::Ls, target: probe_done }, MInstFlags::TERMINATOR);
        self.mfunc.set_vflag_use(br_done, vf_pr);
        self.branch_and_begin(probe_step, probe_step);

        let next_sp = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        self.push_op(
            MOp::SubImm {
                dst: MReg::V(next_sp),
                rn: MReg::SP,
                imm12: 1,
                shift12: true,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::PINNED,
        );

        // probe_step: commit 4 KiB step and touch the new guard page.
        self.commit_and_probe_sp(next_sp);
        self.branch_and_begin(probe_loop, probe_done);

        // probe_done: commit final SP (<= 4096B below last probe) and touch the lowest word.
        self.commit_and_probe_sp(final_sp);
        self.mfunc.push_parallel_copy(&[(MReg::V(dst), MReg::V(aligned_ptr))], MInstFlags::NONE);
        self.branch_and_begin(join_blk, join_blk);
    }

    fn lower_bulk(
        &mut self,
        op: Op,
        flags: Flags,
        dst_val: Value,
        src_val: Value,
        len_val: Value,
    ) -> Result<(), TierError> {
        if flags.contains(Flags::VOLATILE) {
            return Err(refuse(None, "volatile bulk memory operation"));
        }
        let const_len = self.const_u64(len_val);
        if const_len == Some(0) {
            return Ok(());
        }

        let (name, limit) = if op == Op::Memcpy {
            ("memcpy", INLINE_BULK_MAX)
        } else if op == Op::Memmove {
            ("memmove", INLINE_MEMMOVE_MAX)
        } else {
            ("memset", INLINE_BULK_MAX)
        };
        let Some(n) = const_len.filter(|&len| len <= limit) else {
            return self.emit_c_bulk_call(name, dst_val, src_val, len_val);
        };
        let dst_r = self.get_val(dst_val, false);
        if op == Op::Memcpy || op == Op::Memmove {
            let src_r = self.get_val(src_val, false);
            if op == Op::Memcpy {
                return self.emit_const_memcpy_regs(dst_r, src_r, n);
            }
            emit_const_memmove_inline_raw(&mut self.mfunc, dst_r, src_r, n)
                .map_err(|why| refuse(None, why))?;
        } else {
            let byte_const = self.const_u64(src_val);
            let byte_reg = if byte_const.is_some() { MReg::XZR } else { self.get_val(src_val, true) };
            emit_const_memset_inline_raw(&mut self.mfunc, dst_r, byte_reg, byte_const, n);
        }
        Ok(())
    }

    /// Lowering callbacks borrow the function and the parallel weights separately.
    fn weighted_block(
        mfunc: &mut MFunc<'_>,
        weights: &mut ScratchVecGuard<'_, u32>,
        align16: bool,
        weight: u32,
    ) -> MBlock {
        let block = mfunc.new_block(align16);
        with alloc = weights.allocator() { weights.0.push(weight); }
        block
    }

    fn lower_i128_div_rem(&mut self, inst: usize, op: Op, a: Value, b: Value) -> Result<(), TierError> {
        let name = i128_div_rem_name(op).ok_or_else(|| refuse(Some(inst), "invalid i128 division operation"))?;
        let target = self.targets.intern_c_name(name)?;
        let lhs = self.get_i128_pair(a, true);
        let rhs = self.get_i128_pair(b, true);
        let dst = self.alloc_i128_pair(inst);
        let zero_trap = self.get_div_zero_trap();
        let ovf_trap = (op == Op::Sdiv).then(|| self.get_div_ovf_trap());
        self.live_cmp = None;
        self.has_calls = true;
        let block_weights = &mut self.block_weights;
        let opts = self.opts;
        emit_i128_div_rem_raw(
            &mut self.mfunc, &mut self.cur_blk, &mut self.next_vflag,
            |mf, weight| Self::weighted_block(mf, block_weights, false, weight),
            self.cur_weight, (zero_trap, ovf_trap),
            |mf| { emit_selector_call_site_raw(mf, opts.sfi, opts.call_mode, target, CallClobbers::C_ABI_ARM64); },
            dst, lhs, rhs,
        );
        Ok(())
    }

    /// A conversion involving a 128-bit lane can have only one input lane.
    fn conversion_input_lane(&mut self, inst: usize, ty: Ty, input: MReg) -> Result<MReg, TierError> {
        if !ty.is_vector() {
            return Ok(input);
        }
        let kind = conversion_vector_kind(ty).ok_or_else(|| refuse(Some(inst), "invalid wide input"))?;
        let class = vreg_class_for_ty(ty.lane()).ok_or_else(|| refuse(Some(inst), "invalid input lane"))?;
        let lane = self.mfunc.alloc_vreg(class);
        emit_vec_extract_raw(&mut self.mfunc, lane, input, kind, 0);
        Ok(MReg::V(lane))
    }

    fn lower_i128_to_fp(&mut self, inst: usize, signed: bool, a: Value, res_ty: Ty) -> Result<(), TierError> {
        let double = res_ty.lane() == Ty::F64;
        let target = self.targets.intern_c_name(i128_to_fp_name(signed, double))?;
        let src = self.get_i128_pair(a, true);
        let dst = if res_ty.is_vector() {
            self.mfunc.alloc_vreg(if double { VRegClass::Fp64 } else { VRegClass::Fp32 })
        } else {
            self.alloc_res_vreg(inst, res_ty)
        };
        self.live_cmp = None;
        self.has_calls = true;
        let opts = self.opts;
        emit_i128_to_fp_raw(
            &mut self.mfunc,
            |mf| { emit_selector_call_site_raw(mf, opts.sfi, opts.call_mode, target, CallClobbers::C_ABI_ARM64); },
            dst,
            src,
            double,
        );
        if res_ty.is_vector() {
            self.bind_alias_vreg(inst, MReg::V(dst), res_ty);
        }
        Ok(())
    }

    fn lower_fp_to_i128(&mut self, inst: usize, signed: bool, flags: Flags, a: Value) -> Result<(), TierError> {
        let src_ty = self.view.ty(a);
        let double = src_ty.lane() == Ty::F64;
        let target = self.targets.intern_c_name(fp_to_i128_name(signed, double))?;
        let ar = self.get_val(a, false);
        let ar = self.conversion_input_lane(inst, src_ty, ar)?;
        let dst = if src_ty.is_vector() { alloc_word_pair(&mut self.mfunc) } else { self.alloc_i128_pair(inst) };
        self.live_cmp = None;
        self.has_calls = true;
        let block_weights = &mut self.block_weights;
        let opts = self.opts;
        emit_fp_to_i128_raw(
            &mut self.mfunc,
            &mut self.cur_blk,
            &mut self.next_vflag,
            |mf, weight| Self::weighted_block(mf, block_weights, false, weight),
            self.cur_weight,
            |mf| { emit_selector_call_site_raw(mf, opts.sfi, opts.call_mode, target, CallClobbers::C_ABI_ARM64); },
            dst,
            signed,
            flags,
            ar,
            double,
        );
        if src_ty.is_vector() {
            let result = self.alloc_res_vreg(inst, ty_at(self.view, inst));
            emit_i128_pack_raw(&mut self.mfunc, result, (MReg::V(dst.0), MReg::V(dst.1)));
        }
        Ok(())
    }

    fn lower_i128_sat(&mut self, inst: usize, op: Op, a: Value, b: Value) -> Result<(), TierError> {
        let lhs = self.get_i128_pair(a, true);
        let rhs = self.get_i128_pair(b, true);
        let dst = self.alloc_i128_pair(inst);
        self.live_cmp = None;
        emit_i128_sat_raw(&mut self.mfunc, &mut self.next_vflag, dst, op, lhs, rhs)
            .map_err(|why| refuse(Some(inst), why))
    }

    /// Lowers `Op::Frem` (`f32` -> `fmodf`, `f64` -> `fmod`).
    fn lower_frem(
        &mut self,
        inst: usize,
        a: Value,
        b: Value,
        res_ty: Ty,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let double = res_ty == Ty::F64;
        let ar = self.get_val(a, false);
        let br = self.get_val(b, false);
        let target_id = self.targets.intern_c_name(if double { "fmod" } else { "fmodf" })?;
        scratch_pairs.0.clear();
        with alloc = scratch_pairs.allocator() {
            scratch_pairs.0.push((MReg::vec(0), ar));
            scratch_pairs.0.push((MReg::vec(1), br));
        }
        emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
        let _ = self.emit_direct_call_site(target_id, CallClobbers::C_ABI_ARM64);
        let dst = self.alloc_res_vreg(inst, res_ty);
        self.push_fp_alu(FpAluOp::Mov, dst, MReg::vec(0), None, None, double);
        Ok(())
    }

    /// Lowers `Op::AtomicLoad` (Relaxed -> volatile `ldr`; Acquire/SeqCst -> `ldar`).
    fn lower_atomic_load(
        &mut self,
        inst: usize,
        ptr: Value,
        res_ty: Ty,
        flags: Flags,
    ) -> Result<(), TierError> {
        let size = mem_size_for_ty(res_ty).ok_or_else(|| refuse(Some(inst), "unsupported atomic_load size"))?;
        let ptr_r = self.get_val(ptr, false);
        let dst = self.alloc_res_vreg(inst, res_ty);
        emit_atomic_load_raw(&mut self.mfunc, dst, ptr_r, size, int_bits(res_ty), flags);
        Ok(())
    }

    /// Lowers `Op::AtomicStore` (Relaxed -> volatile `str`; Release/SeqCst -> `stlr`).
    fn lower_atomic_store(
        &mut self,
        inst: usize,
        val: Value,
        ptr: Value,
        flags: Flags,
    ) -> Result<(), TierError> {
        let val_ty = self.view.ty(val);
        let size = mem_size_for_ty(val_ty).ok_or_else(|| refuse(Some(inst), "unsupported atomic_store size"))?;
        let val_r = self.get_val(val, true);
        let ptr_r = self.get_val(ptr, false);
        emit_atomic_store_raw(&mut self.mfunc, val_r, ptr_r, size, int_bits(val_ty), flags);
        Ok(())
    }

    /// Lowers `Op::AtomicRmw` using single-instruction FEAT_LSE when available (except `i1` and `Nand`),
    /// and a pure-SSA `ldxr`/`stxr` LL/SC loop otherwise.
    fn lower_atomic_rmw(
        &mut self,
        inst: usize,
        kind: AtomicRmw,
        ptr: Value,
        val: Value,
        res_ty: Ty,
        flags: Flags,
    ) -> Result<(), TierError> {
        let size = mem_size_for_ty(res_ty).ok_or_else(|| refuse(Some(inst), "unsupported atomic_rmw size"))?;
        let has_lse = (self.opts.machine.features & Machine::LSE) != 0;
        let ptr_r = self.get_val(ptr, false);
        let val_r = self.get_val(val, true);
        let bits = int_bits(res_ty);
        let dst = self.alloc_res_vreg(inst, res_ty);
        let cur_weight = self.cur_weight;
        let block_weights = &mut self.block_weights;
        emit_atomic_rmw_raw(
            &mut self.mfunc,
            &mut self.cur_blk,
            &mut self.next_vflag,
            |mf| Self::weighted_block(mf, block_weights, false, cur_weight),
            dst,
            kind,
            ptr_r,
            val_r,
            size,
            bits,
            flags,
            has_lse,
        );
        if !has_lse || bits == 1 || kind == AtomicRmw::Nand {
            self.live_cmp = None;
        }
        Ok(())
    }

    /// Lowers `Op::Cmpxchg` producing `(old_val, ok_i1)` via `get_or_alloc_ovf_pair(inst)`:
    /// uses FEAT_LSE `cas` when available, else an LL/SC `ldxr`/`stxr` loop.
    fn lower_cmpxchg(
        &mut self,
        inst: usize,
        ptr: Value,
        exp: Value,
        new_v: Value,
        flags: Flags,
    ) -> Result<(), TierError> {
        let val_ty = self.view.ty(exp);
        let size = mem_size_for_ty(val_ty).ok_or_else(|| refuse(Some(inst), "unsupported cmpxchg size"))?;
        let has_lse = (self.opts.machine.features & Machine::LSE) != 0;
        let ptr_r = self.get_val(ptr, false);
        let exp_raw = self.get_val(exp, true);
        let new_r = self.get_val(new_v, true);
        let vbits = int_bits(val_ty);
        let (old_id, ok_id) = self.get_or_alloc_ovf_pair(inst);
        let cur_weight = self.cur_weight;
        let block_weights = &mut self.block_weights;
        self.live_cmp = None;
        emit_cmpxchg_raw(
            &mut self.mfunc,
            &mut self.cur_blk,
            &mut self.next_vflag,
            |mf| Self::weighted_block(mf, block_weights, false, cur_weight),
            VReg(old_id),
            VReg(ok_id),
            ptr_r,
            exp_raw,
            new_r,
            size,
            vbits,
            flags,
            has_lse,
        );
        Ok(())
    }

    /// Lowers `Op::Fence` (`dmb ishld` for Acquire, `dmb ish` for Release/AcqRel/SeqCst; compiler barrier for single-thread).
    fn lower_fence(&mut self, flags: Flags) {
        emit_fence_raw(&mut self.mfunc, flags);
    }

    /// Lowers `Op::TlsAddr` via the indexed thread-local fast-path + slow-path (`pass/tls_index.rs`):
    /// reads `tpidrro_el0` (macOS, low 3 bits masked) or `tpidr_el0` (Linux), probes the thread's
    /// slot table, and falls through to `Outside::TlsGetter` only on first thread access.
    fn lower_tls_addr(
        &mut self,
        inst: usize,
        ref_id: RefId,
        _scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let rec = self.view.reference(ref_id);
        let res_v = self.alloc_res_vreg(inst, Ty::PTR);
        let cur_weight = self.cur_weight;
        let block_weights = &mut self.block_weights;
        self.has_calls = true;
        self.live_cmp = None;
        emit_tls_addr_raw(
            &mut self.mfunc,
            &mut self.cur_blk,
            &mut self.next_vflag,
            |mf, is_cold| Self::weighted_block(mf, block_weights, false, if is_cold { 1 } else { cur_weight }),
            &mut self.targets,
            self.names,
            self.opts.machine.os,
            inst,
            rec.place,
            res_v,
        )
    }

    fn bind_single_i128_lane(&mut self, inst: usize, res_ty: Ty, value: Value) {
        if self.i128_has_q128(value) {
            let src = self.get_val(value, false);
            self.bind_alias_vreg(inst, src, res_ty);
        } else {
            self.pack_i128_vector(inst, res_ty, value);
        }
    }

    fn lower_vec_insert(&mut self, inst: usize, vec_v: Value, val_v: Value, lane: u32, res_ty: Ty) -> Result<(), TierError> {
        let kind = conversion_vector_kind(res_ty).ok_or_else(|| refuse(Some(inst), "invalid vector insert"))?;
        let lane = u8_of(lane).ok_or_else(|| refuse(Some(inst), "invalid insert lane"))?;
        if matches!(kind, SplatKind::Identity128) {
            self.bind_single_i128_lane(inst, res_ty, val_v);
            return Ok(());
        }
        let vs = self.get_val(vec_v, false);
        let mut lane_value = self.get_val(val_v, matches!(kind, SplatKind::Int { .. }));
        if let Some(size) = mask_size(res_ty) {
            lane_value = canonical_mask_lane(&mut self.mfunc, lane_value, size);
        }
        let dst = self.alloc_res_vreg(inst, res_ty);
        emit_vec_insert_raw(&mut self.mfunc, dst, vs, lane_value, kind, lane);
        Ok(())
    }

    fn push_c_abi_call(&mut self, op: MOp) -> MInst {
        self.has_calls = true;
        self.live_cmp = None;
        let call = self.push_op(op, MInstFlags::CALL.union(MInstFlags::PINNED));
        self.mfunc.attach_note(
            call,
            MNoteKind::CallClobbers { mask: CallClobbers::C_ABI_ARM64.clobbered.0 },
        );
        call
    }

    fn call_local_stub(&mut self, pairs: &[(MReg, MReg)], kind: LocalStubKind) -> Result<(), TierError> {
        emit_parallel_copy(&mut self.mfunc, pairs)?;
        let call = self.push_c_abi_call(MOp::Bl);
        self.mfunc.attach_note(call, MNoteKind::LocalStub { kind });
        Ok(())
    }

    /// Lowers `Op::TargetIntrinsic` (prefetch, CRC32, SME2 GEMM micro-kernels, and NEON intrinsics).
    fn lower_target_intrinsic(
        &mut self,
        inst: usize,
        intr_id: blaze_lir::func::IntrinsicId,
        args: blaze_lir::op::Values<'_>,
        res_ty: Ty,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let name = self.view.intrinsic_name(intr_id);
        let mut it = args.iter();
        if name == b"blaze.prefetch.r1" {
            if let Some(ptr_val) = it.next() {
                let ptr_reg = self.get_val(ptr_val, false);
                self.push_op(MOp::Prfm { base: ptr_reg, imm12: 0 }, MInstFlags::MEM_READ);
            }
            return Ok(());
        }
        if let Some((castagnoli, size, _)) = crc32_intrinsic_spec(name) {
            let (Some(a0), Some(a1)) = (it.next(), it.next()) else {
                return Err(refuse(Some(inst), "crc32 missing args"));
            };
            let rn = self.get_val(a0, true);
            let rm = self.get_val(a1, true);
            let dst = self.alloc_res_vreg(inst, Ty::I32);
            self.push_op(
                MOp::Crc32 { dst: MReg::V(dst), rn, rm, castagnoli, size },
                MInstFlags::NONE,
            );
            return Ok(());
        }
        if let Some((kind, _)) = sha256_intrinsic_spec(name) {
            let dst = self.alloc_res_vreg(inst, res_ty);
            let missing = if kind == Sha256Intrinsic::Su0 {
                "sha256su0 missing args"
            } else {
                "sha256 missing args"
            };
            let (Some(a0), Some(a1)) = (it.next(), it.next()) else {
                return Err(refuse(Some(inst), missing));
            };
            let a2 = if kind == Sha256Intrinsic::Su0 {
                None
            } else {
                Some(it.next().ok_or_else(|| refuse(Some(inst), missing))?)
            };
            let rd_in = self.get_val(a0, false);
            let rn = self.get_val(a1, false);
            let third = a2.map(|v| self.get_val(v, false));
            push_vec_alu(&mut self.mfunc, dst, VecAluOp::Mov, rd_in, None, 0);
            let op = match (kind, third) {
                (Sha256Intrinsic::Su0, None) => MOp::Sha256Su0 { dst: MReg::V(dst), rn },
                (Sha256Intrinsic::H, Some(rm)) => MOp::Sha256H { dst: MReg::V(dst), rn, rm },
                (Sha256Intrinsic::H2, Some(rm)) => MOp::Sha256H2 { dst: MReg::V(dst), rn, rm },
                (Sha256Intrinsic::Su1, Some(rm)) => MOp::Sha256Su1 { dst: MReg::V(dst), rn, rm },
                (Sha256Intrinsic::Su0, Some(_)) => return Err(refuse(Some(inst), "sha256su0 arity")),
                (Sha256Intrinsic::H | Sha256Intrinsic::H2 | Sha256Intrinsic::Su1, None) => {
                    return Err(refuse(Some(inst), missing));
                }
            };
            self.push_op(op, MInstFlags::NONE);
            return Ok(());
        }
        if let Some(stub_kind) = sme2_gemm_stub(name) {
            scratch_pairs.0.clear();
            for k in 0..7u8 {
                let Some(arg_val) = it.next() else {
                    return Err(refuse(Some(inst), "sme2 gemm missing args"));
                };
                let sr = self.get_val(arg_val, true);
                with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::gpr(k), sr)); }
            }
            self.call_local_stub(scratch_pairs.as_slice(), stub_kind)?;
            return Ok(());
        }
        if matches!(name, b"blaze.sme2.epilogue_f32" | b"blaze.sme2.epilogue_f32_relu") {
            let (Some(out_v), Some(src_v), Some(bias_v), Some(len_v), Some(scale_v)) =
                (it.next(), it.next(), it.next(), it.next(), it.next())
            else {
                return Err(refuse(Some(inst), "sme2 epilogue_f32 missing args"));
            };
            let apply_relu = if name == b"blaze.sme2.epilogue_f32_relu" {
                true
            } else if let Some(relu_v) = it.next() {
                let Some(flag) = self.const_u64(relu_v) else {
                    return Err(refuse(Some(inst), "sme2 epilogue_f32 relu flag must be constant"));
                };
                flag != 0
            } else {
                false
            };
            let stub_kind = if apply_relu {
                LocalStubKind::Sme2EpilogueF32Relu
            } else {
                LocalStubKind::Sme2EpilogueF32
            };
            let scale_reg = if self.view.ty(scale_v) == Ty::F32 {
                let sf = self.get_val(scale_v, false);
                let tmp = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                self.push_fp_alu(FpAluOp::MovToGpr, tmp, sf, None, None, false);
                MReg::V(tmp)
            } else {
                self.get_val(scale_v, true)
            };
            scratch_pairs.0.clear();
            with alloc = scratch_pairs.allocator() {
                scratch_pairs.0.push((MReg::gpr(0), self.get_val(out_v, true)));
                scratch_pairs.0.push((MReg::gpr(1), self.get_val(src_v, true)));
                scratch_pairs.0.push((MReg::gpr(2), self.get_val(bias_v, true)));
                scratch_pairs.0.push((MReg::gpr(3), self.get_val(len_v, true)));
                scratch_pairs.0.push((MReg::gpr(4), scale_reg));
            }
            self.call_local_stub(scratch_pairs.as_slice(), stub_kind)?;
            return Ok(());
        }

        let dst = self.alloc_res_vreg(inst, res_ty);
        let intrinsic = neon_intrinsic(name).ok_or_else(|| refuse(Some(inst), "unsupported target_intrinsic"))?;
        match intrinsic {
            NeonIntrinsic::Tbl16 => {
                let (Some(vt), Some(vi)) = (it.next(), it.next()) else {
                    return Err(refuse(Some(inst), "tbl16 missing args"));
                };
                let rn = self.get_val(vt, false);
                let rm = self.get_val(vi, false);
                push_vec_alu(&mut self.mfunc, dst, VecAluOp::Tbl1, rn, Some(rm), 0);
            }
            NeonIntrinsic::Tbl64 => {
                let (Some(v0), Some(v1), Some(v2), Some(v3), Some(vi)) =
                    (it.next(), it.next(), it.next(), it.next(), it.next())
                else {
                    return Err(refuse(Some(inst), "tbl64 missing args"));
                };
                let r0 = self.get_val(v0, false);
                let r1 = self.get_val(v1, false);
                let r2 = self.get_val(v2, false);
                let r3 = self.get_val(v3, false);
                let ri = self.get_val(vi, false);
                scratch_pairs.0.clear();
                with alloc = scratch_pairs.allocator() {
                    scratch_pairs.0.push((MReg::vec(16), r0));
                    scratch_pairs.0.push((MReg::vec(17), r1));
                    scratch_pairs.0.push((MReg::vec(18), r2));
                    scratch_pairs.0.push((MReg::vec(19), r3));
                    scratch_pairs.0.push((MReg::vec(20), ri));
                }
                emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
                self.push_op(
                    MOp::RawWord {
                        word: super::sme2::tbl4_16b(21, 16, 20),
                        defs_gpr: 0,
                        uses_gpr: 0,
                        defs_fp: 1u32 << 21,
                        uses_fp: (1u32 << 16) | (1u32 << 17) | (1u32 << 18) | (1u32 << 19) | (1u32 << 20),
                        writes_flags: false,
                        reads_flags: false,
                        is_mem_barrier: false,
                    },
                    MInstFlags::PINNED,
                );
                push_vec_alu(&mut self.mfunc, dst, VecAluOp::Mov, MReg::vec(21), None, 0);
            }
            NeonIntrinsic::Dot(dot_op) => {
                let (Some(vc), Some(va), Some(vb)) = (it.next(), it.next(), it.next()) else {
                    return Err(refuse(Some(inst), "dot missing args"));
                };
                let rc = self.get_val(vc, false);
                let ra = self.get_val(va, false);
                let rb = self.get_val(vb, false);
                push_vec_alu(&mut self.mfunc, dst, VecAluOp::Mov, rc, None, 0);
                push_vec_alu(&mut self.mfunc, dst, dot_op, ra, Some(rb), 2);
            }
            NeonIntrinsic::Widen(un_op) | NeonIntrinsic::Narrow(un_op) => {
                let Some(vn) = it.next() else {
                    return Err(refuse(Some(inst), "neon convert missing arg"));
                };
                let rn = self.get_val(vn, false);
                push_vec_alu(&mut self.mfunc, dst, un_op, rn, None, 2);
            }
            NeonIntrinsic::UnpackI4Lo => {
                let Some(vn) = it.next() else {
                    return Err(refuse(Some(inst), "unpack.i4.lo missing arg"));
                };
                let rn = self.get_val(vn, false);
                let shl = self.mfunc.alloc_vreg(VRegClass::Vec128);
                push_vec_alu(&mut self.mfunc, shl, VecAluOp::ShlImm { shift: 4 }, rn, None, 0);
                push_vec_alu(&mut self.mfunc, dst, VecAluOp::SshrImm { shift: 4 }, MReg::V(shl), None, 0);
            }
            NeonIntrinsic::UnpackU4Lo => {
                let Some(vn) = it.next() else {
                    return Err(refuse(Some(inst), "unpack.u4.lo missing arg"));
                };
                let rn = self.get_val(vn, false);
                let mask_v = self.mfunc.alloc_vreg(VRegClass::Vec128);
                self.push_op(
                    MOp::VecAlu { op: VecAluOp::MoviImm { imm8: 0x0f }, dst: MReg::V(mask_v), rn: MReg::vec(0), rm: None, elem_size: 0 },
                    MInstFlags::REMATERIALIZABLE,
                );
                push_vec_alu(&mut self.mfunc, dst, VecAluOp::And, rn, Some(MReg::V(mask_v)), 0);
            }
            NeonIntrinsic::UnpackHi(op, missing) => {
                let vn = it.next().ok_or_else(|| refuse(Some(inst), missing))?;
                let rn = self.get_val(vn, false);
                push_vec_alu(&mut self.mfunc, dst, op, rn, None, 0);
            }
        }
        Ok(())
    }

    /// Register arguments are simultaneous copies. Stack stores must precede those copies.
    fn place_call_arg(
        &mut self,
        loc: AbiLoc,
        arg_val: Value,
        param: Option<&ParamRec>,
        byval_reg: Option<MReg>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let scalar = |sel: &mut Self, allow_xzr| {
            if let Some(ptr) = byval_reg {
                return ptr;
            }
            let src = sel.get_val(arg_val, allow_xzr);
            match param {
                Some(rec) => emit_abi_value_raw(&mut sel.mfunc, src, rec),
                None => src, // Unnamed variadic arguments are already promoted.
            }
        };
        match loc {
            AbiLoc::Gpr(r) => {
                let sr = scalar(self, true);
                with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::gpr(r), sr)); }
            }
            AbiLoc::GprPair(r0, r1) => {
                let (lo, hi) = self.get_i128_pair(arg_val, true);
                with alloc = scratch_pairs.allocator() {
                    scratch_pairs.0.push((MReg::gpr(r0), lo));
                    scratch_pairs.0.push((MReg::gpr(r1), hi));
                }
            }
            AbiLoc::Fp(v) => {
                let sr = self.get_val(arg_val, false);
                with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::vec(v), sr)); }
            }
            AbiLoc::Stack { off, access } => {
                let size = mem_size_for_ty(access).ok_or_else(|| refuse(None, "invalid ABI stack access width"))?;
                let sr = scalar(self, !size.is_fp_or_vec());
                let sr = if size == MemSize::D64 && self.view.ty(arg_val).is_vector() {
                    let tmp = self.mfunc.alloc_vreg(VRegClass::Fp64);
                    push_vec_alu(&mut self.mfunc, tmp, VecAluOp::Mov, sr, None, 0);
                    MReg::V(tmp)
                } else {
                    sr
                };
                let addr = self.addr_sp_off(off, size);
                self.push_op(MOp::Str { src: sr, addr, size }, MInstFlags::MEM_WRITE);
            }
            AbiLoc::Stack128 { off } => {
                let (lo, hi) = self.get_i128_pair(arg_val, true);
                let addr0 = self.addr_sp_off(off, MemSize::X64);
                self.push_op(MOp::Str { src: lo, addr: addr0, size: MemSize::X64 }, MInstFlags::MEM_WRITE);
                let addr1 = self.addr_sp_off(off.saturating_add(8), MemSize::X64);
                self.push_op(MOp::Str { src: hi, addr: addr1, size: MemSize::X64 }, MInstFlags::MEM_WRITE);
            }
        }
        Ok(())
    }

    fn call_clobbers_at(&self, inst: usize) -> CallClobbers {
        lookup_lir_call_clobbers(self.opts.call_clobbers, u32_of(inst).unwrap_or(NONE_U32))
    }

    /// Lowers a register-only C-ABI `Op::TailCall` / `Op::TailCallIndirect` by moving arguments
    /// into `X0..X8`/`V0..V7` via `ParallelCopy`, loading the callee address into `X9`, and
    /// terminating with `MOp::Br { target: X9 }` tagged `TERMINATOR | CALL | PINNED` (epilogue is
    /// inserted right before the `Br` in `insert_prologue_epilogue`).
    fn lower_tail_call(
        &mut self,
        inst: usize,
        callee: CallCallee,
        sig_id: SigId,
        args: blaze_lir::op::Values<'_>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let sig = self.view.sig(sig_id);
        scratch_pairs.0.clear();
        let mut walk = AbiWalk::new(self.opts.machine.os, false);
        for (param, arg_val) in sig.params.iter().zip(args.iter()) {
            let loc = plan_argument(&mut walk, self.view, param, Some(inst))?
                .tail_loc().map_err(|err| refuse(Some(inst), err.why()))?;
            self.place_call_arg(loc, arg_val, Some(param), None, scratch_pairs)?;
        }
        let (direct_target, clobbers) = match callee {
            CallCallee::Indirect(callee_val) => {
                let target = self.get_val(callee_val, false);
                with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::p(PReg::X9), target)); }
                (None, CallClobbers::C_ABI_ARM64)
            }
            CallCallee::Direct(ref_id) => {
                let ref_rec = self.view.reference(ref_id);
                let target = self.targets.intern_outside_func(ref_rec.place, self.names)?;
                (Some(target), self.call_clobbers_at(inst))
            }
        };
        if !scratch_pairs.is_empty() {
            emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
        }
        self.live_cmp = None;
        emit_tail_call_site_raw(&mut self.mfunc, self.opts.call_mode, direct_target, clobbers);
        Ok(())
    }

    fn lower_call(
        &mut self,
        inst: usize,
        callee: CallCallee,
        sig_id: SigId,
        args: blaze_lir::op::Values<'_>,
        res_ty: Ty,
        invoke: Option<(Block, Block)>,
        scratch_pairs: &mut ScratchVecGuard<'a, (MReg, MReg)>,
    ) -> Result<(), TierError> {
        let (direct_target, indirect_reg) = match callee {
            CallCallee::Direct(callee_ref) => {
                let rec = self.view.reference(callee_ref);
                (Some(self.targets.intern_outside_func(rec.place, self.names)?), None)
            }
            CallCallee::Indirect(ptr) => (None, Some(self.get_val(ptr, false))),
        };
        let sig = self.view.sig(sig_id);

        let call_fast = matches!(callee, CallCallee::Direct(_))
            && is_internal_fast_call(self.opts.internal_fast_calls, inst);

        // 0. Copy `ParamKind::Byval` arguments into this function's reserved outgoing byval area
        //    (`[SP + byval_base_off + ...]`) BEFORE storing stacked args or touching arg regs,
        //    because copies > `INLINE_BULK_MAX` invoke C `memcpy`.
        let mut byval_ptrs = guard_scratch(cap::Vec::new(), self.alloc);
        let mut copy_walk = AbiWalk::new(self.opts.machine.os, call_fast);
        for (arg_val, param) in args.iter().zip(sig.params.iter()) {
            let plan = plan_argument(&mut copy_walk, self.view, param, Some(inst))?;
            let ArgumentPlan::Byval { spec, offset, .. } = plan else {
                continue;
            };
            let copy_off = self.byval_base_off.checked_add(offset).ok_or(TierError::TooLarge {
                tier: TIER,
                what: "outgoing byval copies",
            })?;
            let dst_v = self.mfunc.alloc_vreg(VRegClass::Gpr64);
            self.emit_sp_plus_off(MReg::V(dst_v), copy_off);
            let src_r = self.get_val(arg_val, false);
            self.emit_const_memcpy_regs(MReg::V(dst_v), src_r, u64::from(spec.size))?;
            with alloc = self.alloc { byval_ptrs.0.push(MReg::V(dst_v)); }
        }

        let mut walk = AbiWalk::new(self.opts.machine.os, call_fast);
        scratch_pairs.0.clear();

        // Both walks visit the same byval parameters in signature order.
        let mut copies = byval_ptrs.as_slice().iter().copied();
        // 1. Store stack arguments first (at `[SP + out_off]`), collect register args for ParallelCopy.
        for (arg_val, param) in args.iter().zip(sig.params.iter()) {
            let plan = plan_argument(&mut walk, self.view, param, Some(inst))?;
            let byval_reg = if matches!(plan, ArgumentPlan::Byval { .. }) {
                Some(copies.next().ok_or_else(|| refuse(Some(inst), "missing byval copy"))?)
            } else {
                None
            };
            self.place_call_arg(plan.loc(), arg_val, Some(param), byval_reg, scratch_pairs)?;
        }

        // 1b. Place C-variadic `...` arguments (past `sig.params`) using `pass::variadic::place_of`.
        if args.len() > sig.params.len() {
            let (mut var_walk, named_end, _) =
                plan_variadic_args(self.view, sig.params, args, self.opts.machine, inst)?;
            let pass_os = super::to_pass_os(self.opts.machine)?;
            let base = variadic::slots_base(named_end);
            let mut slots = 0u32;
            for arg_val in args.iter().skip(sig.params.len()) {
                let arg_ty = self.view.ty(arg_val);
                let loc = match variadic::place_of(pass_os, &mut var_walk, &mut slots, arg_ty)
                    .map_err(|why| refuse(Some(inst), why.why()))?
                {
                    VarLoc::Reg(Loc::X(r)) => AbiLoc::Gpr(u8::try_from(r).unwrap_or(0)),
                    VarLoc::Reg(Loc::V(v, _)) => AbiLoc::Fp(u8::try_from(v).unwrap_or(0)),
                    VarLoc::Reg(Loc::Pair(_)) => {
                        return Err(refuse(Some(inst), variadic::VarRefusal::Wide.why()));
                    }
                    VarLoc::Slot(offset) => {
                        let access = if is_scalar_fp(arg_ty) { Ty::F64 } else { Ty::I64 };
                        AbiLoc::Stack { off: base.saturating_add(offset), access }
                    }
                };
                self.place_call_arg(loc, arg_val, None, None, scratch_pairs)?;
            }
        }

        // 2. Simultaneous register argument setup via `ParallelCopy`.
        if !scratch_pairs.is_empty() {
            emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
        }

        // 3. Emit `Bl` / `GotSlot` / indirect `Blr` with exact `CallClobbers`.
        //    Invokes and indirect calls always use full `C_ABI_ARM64` clobbers so unwinding
        //    (libunwind + personality routine) never clobbers a caller-saved live value.
        let call_mi = if let Some(target_id) = direct_target {
            let clob = if invoke.is_some() {
                CallClobbers::C_ABI_ARM64
            } else {
                self.call_clobbers_at(inst)
            };
            self.emit_direct_call_site(target_id, clob)
        } else if let Some(callee_reg) = indirect_reg {
            self.push_c_abi_call(MOp::Blr { target: callee_reg })
        } else {
            return Err(refuse(Some(inst), "missing call target"));
        };

        // 4. Attach side-band `MNoteKind::Unwind` row when unwinding is active in this function.
        if let Some((_, unwind_blk)) = invoke {
            let action = match self.view.block_kind(unwind_blk) {
                BlockKind::Cleanup => blaze_code::unwind::Action::Cleanup,
                BlockKind::Catch => blaze_code::unwind::Action::Catch,
                BlockKind::Terminate => blaze_code::unwind::Action::Terminate,
                BlockKind::Normal | BlockKind::Cold => {
                    return Err(refuse(Some(inst), "invoke unwind target is not a landing block"));
                }
            };
            let unwind_mblk = at(self.block_sel.mblocks(), unwind_blk.index(), MBlock(0));
            self.attach_unwind_row(call_mi, Some((unwind_mblk, action)))?;
        } else if self.has_landing_blocks
            && !self.block_sel.is_cleanups().get(to_idx(self.cur_lir_blk)).copied().unwrap_or(false)
        {
            // Ordinary calls outside cleanup blocks get a `Continue` row; calls inside cleanup
            // blocks intentionally get NO unwind row (Rust panic-in-drop aborts).
            self.attach_unwind_row(call_mi, None)?;
        }

        // 5. Copy return value(s) from `X0..X7` / `V0..V7` into SSA destination `VReg`(s).
        let carry = Conv::from_byte(sig.conv) == Some(Conv::BlazeResult);
        if sig.rets.len() >= 2 {
            scratch_pairs.0.clear();
            let mut post_narrow: [(VReg, VReg, u32); 8] = [(VReg(0), VReg(0), 64); 8];
            let mut n_narrow = 0usize;
            let mut gpr_r: u8 = 0;
            let mut fp_r: u8 = 0;
            for (field, r) in sig.register_returns(carry).iter().enumerate() {
                let ty = Ty(r.ty);
                let Some(dst_id) = self.get_or_alloc_call_ret_vreg(inst, field) else {
                    return Err(refuse(Some(inst), "multi-return call vreg allocation failed"));
                };
                let dst_v = VReg(dst_id);
                if is_scalar_fp(ty) || ty.is_vector() {
                    with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::V(dst_v), MReg::vec(fp_r))); }
                    fp_r += 1;
                } else {
                    let bits = int_bits(ty);
                    if bits == 64 {
                        with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::V(dst_v), MReg::gpr(gpr_r))); }
                    } else {
                        let raw_v = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                        with alloc = scratch_pairs.allocator() { scratch_pairs.0.push((MReg::V(raw_v), MReg::gpr(gpr_r))); }
                        if n_narrow < post_narrow.len() {
                            set(&mut post_narrow, n_narrow, (dst_v, raw_v, bits));
                            n_narrow += 1;
                        }
                    }
                    gpr_r += 1;
                }
            }
            if !scratch_pairs.is_empty() {
                emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
            }
            for &(dst_v, raw_v, bits) in post_narrow.iter().take(n_narrow) {
                if bits == 32 {
                    self.push_op(
                        MOp::Mov { dst: MReg::V(dst_v), src: MReg::V(raw_v), wide: false },
                        MInstFlags::NONE,
                    );
                } else {
                    self.emit_narrow_mask(MReg::V(dst_v), MReg::V(raw_v), bits);
                }
            }
        } else if carry {
            // A void Ok has only the carry result, captured below.
        } else if res_ty == Ty::I128 {
            let (dst_lo, dst_hi) = self.alloc_i128_pair(inst);
            scratch_pairs.0.clear();
            with alloc = scratch_pairs.allocator() {
                scratch_pairs.0.push((MReg::V(dst_lo), MReg::gpr(0)));
                scratch_pairs.0.push((MReg::V(dst_hi), MReg::gpr(1)));
            }
            emit_parallel_copy(&mut self.mfunc, scratch_pairs.as_slice())?;
        } else if res_ty.is_vector() {
            self.bind_alias_vreg(inst, MReg::vec(0), res_ty);
        } else if res_ty != Ty::NONE {
            let dst = self.alloc_res_vreg(inst, res_ty);
            if is_scalar_fp(res_ty) {
                self.push_fp_alu(FpAluOp::Mov, dst, MReg::vec(0), None, None, res_ty == Ty::F64);
            } else {
                let bits = int_bits(res_ty);
                if bits < 32 {
                    self.emit_narrow_mask(MReg::V(dst), MReg::p(PReg::X0), bits);
                } else {
                    self.push_op(
                        MOp::Mov { dst: MReg::V(dst), src: MReg::p(PReg::X0), wide: bits == 64 },
                        MInstFlags::NONE,
                    );
                }
            }
        }

        if carry {
            // Copy X0 before allocating a destination for CSET. The parallel copy
            // and narrow masks above preserve NZCV. Track the BL/BLR dependency
            // so scheduling cannot insert an intervening flag writer.
            let vflag = self.next_vflag;
            self.next_vflag = vflag.saturating_add(1);
            self.mfunc.set_vflag_def(call_mi, vflag);
            if let Some(lir_cmp) = result_branch(self.view, self.inst_sel.use_counts(), inst, sig.rets.len()) {
                self.live_cmp = Some(LiveCmp { lir_cmp, vflag, cond: MCond::Hs, int_cmp: None });
            } else {
                let dst = if sig.rets.len() == 1 {
                    self.alloc_res_vreg(inst, Ty::I1)
                } else {
                    VReg(self.get_or_alloc_call_ret_vreg(inst, 1)
                        .ok_or_else(|| refuse(Some(inst), "missing BlazeResult carry projection"))?)
                };
                emit_cset_raw(&mut self.mfunc, dst, vflag, MCond::Hs);
            }
        }

        // 6. Terminate `Op::Invoke` / `Op::InvokeIndirect` with branch to its normal successor.
        //    Any OSR live-cell store for the invoke's return value (and any back-edge poll) MUST
        //    be emitted here on the normal-return path BEFORE the terminating `B normal_mblk`.
        if let Some((normal_blk, _)) = invoke {
            let cell_off = at(self.osr_cell_off.as_slice(), inst, NONE_U32);
            if cell_off != NONE_U32 && res_ty != Ty::NONE {
                let sr = self.get_val(Value(u32_of(inst).unwrap_or(0)), !is_scalar_fp(res_ty));
                self.emit_store_osr_cell(cell_off, sr, res_ty);
            }
            let normal_mblk = at(self.block_sel.mblocks(), normal_blk.index(), MBlock(0));
            if self.is_osr_back_edge(normal_blk) {
                self.emit_osr_poll()?;
            }
            self.push_op(MOp::B { target: normal_mblk }, MInstFlags::TERMINATOR);
        }
        Ok(())
    }
}

const MAX_ADDR_FOLD_USES: usize = 4;

blaze_own::soa! {
    unmanaged
    /// Single-slab scratch for [`match_patterns`] (reuses `peel_child` across Passes A1/A2 and
    /// `aux_count` across Passes A1 `fused_cmp_uses` / B1 `slot_folded`).
    #[derive(Clone, Copy)]
    struct PatternScratchRow, PatternScratchSoa, PatternScratchRef {
        peel_child: u32 => peel_children / peel_children_mut,
        aux_count: u32 => aux_counts / aux_counts_mut,
        ptr_use_len: u8 => ptr_use_lens / ptr_use_lens_mut,
        ptr_uses: [u32; MAX_ADDR_FOLD_USES] => ptr_uses / ptr_uses_mut,
    }
}

/// Identify the lanes of one 128 -> 64 shuffle, including masks indexing either
/// copy of the same operand. Count both operands when checking for other users.
fn shuffle_projection(view: &View<'_>, v: Value, step: u32) -> Option<(Value, u32, u32)> {
    if view.op(v.index()) != Op::Shuffle {
        return None;
    }
    let mut o = view.operands(v.index());
    let a = o.value();
    let b = o.value();
    let lanes = view.ty(a).lanes();
    let mask = o.mask();
    let first = *mask.first()?;
    let src = if first < lanes { a } else { b };
    let start = first % lanes;
    for (i, &lane) in mask.iter().enumerate() {
        let input = if lane < lanes { a } else { b };
        if input != src || lane % lanes != start + u32_of(i)? * step {
            return None;
        }
    }
    Some((src, start, if a == b { 2 } else { 1 }))
}

/// Match bottom-up so a later add can take over an already selected long
/// operation. Only elide pure intermediates whose uses we have accounted for.
fn match_neon_long(
    view: &View<'_>,
    inst: usize,
    blocks: &[u32],
    uses: &[u32],
    flags: &mut [SelInstFlags],
    patterns: &[SelPattern],
    dotprod: bool,
) -> Option<SelPattern> {
    let ty = ty_at(view, inst);
    if !matches!(int_vec_elem_size(ty), Some(1..=3)) {
        return None;
    }
    let mut o = view.operands(inst);
    let x = o.value();
    let y = o.value();
    let same_block = |v: Value| blocks.get(v.index()) == blocks.get(inst);
    let single = |v: Value| same_block(v) && uses.get(v.index()) == Some(&1);
    let mul = view.op(inst) == Op::Mul;
    if !mul {
        for (p, other) in [(y, x), (x, y)] {
            if !single(p) || flag_at(flags, p.index(), SelInstFlags::SKIP, true) {
                continue;
            }
            let inner = at(patterns, p.index(), SelPattern::None);
            let acc = other.0;
            if let SelPattern::Mull { a, b, acc: NONE_U32, signed, high } = inner {
                set_flag(flags, p.index(), SelInstFlags::SKIP);
                return Some(SelPattern::Mull { a, b, acc, signed, high });
            }
            if let SelPattern::Addlp { src, acc: NONE_U32, signed, exclusive } = inner {
                set_flag(flags, p.index(), SelInstFlags::SKIP);
                // A sum of two bytes is exact in a halfword for either sign.
                // With equal extensions the next sum is a dot product by ones.
                if dotprod && exclusive && ty.lane() == Ty::I32 {
                    let lower = at(patterns, to_idx(src), SelPattern::None);
                    if let SelPattern::Addlp { src: bytes, acc: NONE_U32, signed: low_signed, .. } = lower {
                        if low_signed == signed {
                            set_flag(flags, to_idx(src), SelInstFlags::SKIP);
                            return Some(SelPattern::DotOnes { src: bytes, acc, signed });
                        }
                    }
                }
                return Some(SelPattern::Addlp { src, acc, signed, exclusive: false });
            }
        }
    }

    let ext = view.op(x.index());
    let square = mul && x == y && same_block(x) && uses.get(x.index()) == Some(&2);
    if !matches!(ext, Op::Zext | Op::Sext) || view.op(y.index()) != ext || !(square || single(x) && single(y)) {
        return None;
    }
    let a = view.operands(x.index()).value();
    let Ok(ConversionPlan { action: ConversionAction::Extend { signed, .. }, .. }) =
        ConversionPlan::plan_op(ext, view.ty(a), ty) else { return None };
    let b = view.operands(y.index()).value();
    if !is_narrow_int_vec(view.ty(a)) || view.ty(a).bits(64) != 64 || view.ty(b) != view.ty(a) {
        return None;
    }

    let acc = NONE_U32;
    let step = if mul { 1 } else { 2 };
    let projections = shuffle_projection(view, a, step).zip(shuffle_projection(view, b, step));
    if let Some(((lhs, i, nu), (rhs, j, nv))) = projections {
        if single(a) && single(b) {
            let pat = if mul && i == j && (i == 0 || i == ty.lanes()) {
                Some(SelPattern::Mull { a: lhs.0, b: rhs.0, acc, signed, high: i != 0 })
            } else if !mul && lhs == rhs && matches!((i, j), (0, 1) | (1, 0)) {
                let exclusive = same_block(lhs) && uses.get(lhs.index()) == Some(&(nu + nv));
                Some(SelPattern::Addlp { src: lhs.0, acc, signed, exclusive })
            } else {
                None
            };
            if pat.is_some() {
                for v in [x, y, a, b] {
                    set_flag(flags, v.index(), SelInstFlags::SKIP);
                }
                return pat;
            }
        }
    }
    // Arbitrary narrow inputs (including D loads and unmatched shuffles)
    // already occupy the low halves read by the non-2 instruction.
    if mul {
        set_flag(flags, x.index(), SelInstFlags::SKIP);
        set_flag(flags, y.index(), SelInstFlags::SKIP);
        return Some(SelPattern::Mull { a: a.0, b: b.0, acc, signed, high: false });
    }
    None
}

/// Scans same-block instruction patterns (`Madd`, `Msub`, shifted ALU, `AddExt`/`SubExt`,
/// `LogicalNot`, `Ubfx`, `BaseOff`/`ScaledIdx`/`SlotAddr` addressing modes, fused `Icmp`/`Fcmp`,
/// boolean condition wrapper peeling, and hardware-masked shift-amount mask elision).
fn match_patterns<'id>(
    view: &View<'_>,
    inst_sel: &mut InstSelSoa<'_>,
    slot_off: &[u32],
    dotprod: bool,
    balloc: &blaze_own::BrandedAlloc<'id, Alloc<'_>>,
) {
    let n = view.len();
    let (inst_block, const_u64, use_count, flags, pattern) = inst_sel.columns_mut();
    let inst_block: &[u32] = inst_block;
    let const_u64: &[Option<u64>] = const_u64;

    let mut scratch = blaze_own::LinearGuard::new(
        PatternScratchSoa::from_elem_in(
            balloc,
            PatternScratchRow {
                peel_child: NONE_U32,
                aux_count: 0,
                ptr_use_len: 0,
                ptr_uses: [NONE_U32; MAX_ADDR_FOLD_USES],
            },
            n,
        ),
        |v| v.free(balloc),
    );
    let (peel_child, aux_count, ptr_use_len, ptr_uses) = scratch.columns_mut();

    // Pass A1: Peel same-block boolean wrappers on `Br` / `Select`, skip dead wrappers, and
    // identify `Icmp` / single-cond `Fcmp` whose EVERY live use is a same-block `Br` or `Select`.
    for inst in 0..n {
        let b = at(inst_block, inst, 0);
        let op = view.op(inst);
        let c = if op == Op::Br {
            view.operands(inst).value()
        } else if op == Op::Select {
            let mut o = view.operands(inst);
            let cond = o.value();
            let t = o.value();
            let f = o.value();
            if view.ty(cond) != Ty::I1 || t == cond || f == cond {
                continue;
            }
            cond
        } else {
            continue;
        };
        let ci = c.index();
        if inst_block.get(ci) != Some(&b) {
            continue;
        }
        let mut cur = ci;
        for _ in 0..4 {
            let Some((next, _inv, mid_opt)) =
                peel_bool_cond_step(view, const_u64, inst_block, cur, b)
            else {
                break;
            };
            if let Some(mid) = mid_opt {
                set(peel_child, cur, u32_of(mid).unwrap_or(NONE_U32));
                set(peel_child, mid, u32_of(next).unwrap_or(NONE_U32));
            } else {
                set(peel_child, cur, u32_of(next).unwrap_or(NONE_U32));
            }
            cur = next;
        }
        if cur != ci {
            sat_dec_u32(use_count, ci, 1);
            sat_inc_u32(use_count, cur, 1);
        }
        if inst_block.get(cur) == Some(&b) {
            sat_inc_u32(aux_count, cur, 1);
        }
    }
    skip_peeled(peel_child, flags, use_count, 8);
    for inst in 0..n {
        if flag_at(flags, inst, SelInstFlags::SKIP, false) {
            continue;
        }
        let op = view.op(inst);
        let is_fusible_cmp = (op == Op::Icmp || op == Op::Fcmp)
            && ty_at(view, inst) == Ty::I1
            && (op == Op::Icmp || float_cond_to_mcond(view.operands(inst).float_cond()).is_some());
        let uc = at(use_count, inst, 0);
        if is_fusible_cmp && uc > 0 && at(aux_count, inst, 0) == uc {
            set_flag(flags, inst, SelInstFlags::CMP_ALL_FUSED);
        }
    }

    // Pass A2: Shift-amount mask/cast elision for hardware-masked AArch64 variable shifts/rotates.
    // Marks any `Op::And` / `Op::Trunc` / `Op::Zext` whose live uses are ALL peeled shift counts
    // as `SKIP` BEFORE Pass B1/B2 so dead `and #0x3f` / `and #0x1f` are never emitted.
    peel_child.fill(NONE_U32);
    for inst in 0..n {
        if flag_at(flags, inst, SelInstFlags::SKIP, false) {
            continue;
        }
        let op = view.op(inst);
        if !matches!(op, Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr) {
            continue;
        }
        let shift_ty = ty_at(view, inst);
        if !is_scalar_int_or_ptr(shift_ty) || shift_ty == Ty::PTR {
            continue;
        }
        let bits = int_bits(shift_ty);
        if bits < 8 {
            continue;
        }
        let mut o = view.operands(inst);
        let _lhs = o.value();
        let rhs = o.value();
        let ri = rhs.index();
        if at(const_u64, ri, None).is_some() {
            continue;
        }
        let req_mask = u64::from(bits - 1);
        let mut cur = ri;
        for _ in 0..4 {
            let Some(next) = peel_shift_mask_step(view, const_u64, cur, req_mask) else {
                break;
            };
            set(peel_child, cur, u32_of(next).unwrap_or(NONE_U32));
            cur = next;
        }
        if cur != ri {
            sat_dec_u32(use_count, ri, 1);
            sat_inc_u32(use_count, cur, 1);
        }
    }
    skip_peeled(peel_child, flags, use_count, 4);

    // Pass B1: Match `Load`/`Store` addressing modes BEFORE ALU/`PtrAdd` patterns so both
    // single-use and multi-use (`<= 4`, e.g. `Load` + `Store` to the same hash slot) same-block
    // `PtrAdd(base, const_off)` / `PtrAdd(base, Shl/Mul(idx, scale))` / `PtrAdd(base, idx)` fold
    // directly into `AddrMode::BaseOff` / `AddrMode::ScaledIdx` with zero extra `add`!
    const MAX_ADDR_FOLD_USES_U32: u32 = 4;
    aux_count.fill(0);

    for inst in 0..n {
        if flag_at(flags, inst, SelInstFlags::SKIP, false) {
            continue;
        }
        let op = view.op(inst);
        if !matches!(op, Op::Load | Op::Store) {
            continue;
        }
        let b = at(inst_block, inst, 0);
        let res_ty = ty_at(view, inst);
        let mut o = view.operands(inst);
        let (ptr, off, mem_ty) = if op == Op::Load {
            (o.value(), o.offset(), res_ty)
        } else {
            let v = o.value();
            let p = o.value();
            (p, o.offset(), view.ty(v))
        };
        let Some(size) = memory_access_ty(mem_ty).and_then(mem_size_for_ty) else {
            continue;
        };
        let pi = ptr.index();
        if pi >= n || flag_at(flags, pi, SelInstFlags::SKIP, true) {
            continue;
        }
        let producer = view.op(pi);
        if producer == Op::SlotAddr {
            let slot = view.operands(pi).slot();
            let total = i64::from(at(slot_off, slot.index(), 0)) + i64::from(off);
            if let Some(sp_off) = fits_base_off_checked(total, size) {
                set(pattern, inst, SelPattern::MemSp { off: sp_off });
                sat_inc_u32(aux_count, pi, 1);
            }
        } else if producer == Op::PtrAdd {
            let pi_uc = at(use_count, pi, 0);
            if inst_block.get(pi) == Some(&b)
                && at(pattern, pi, SelPattern::None) == SelPattern::None
                && pi_uc >= 1
                && pi_uc <= MAX_ADDR_FOLD_USES_U32
            {
                let slot = usize::from(at(ptr_use_len, pi, 0));
                if slot < MAX_ADDR_FOLD_USES {
                    if let Some(row) = ptr_uses.get_mut(pi) {
                        set(row, slot, u32_of(inst).unwrap_or(NONE_U32));
                    }
                    if let Some(len_slot) = ptr_use_len.get_mut(pi) {
                        *len_slot = len_slot.saturating_add(1);
                    }
                }
            }
        }
    }

    for pi in 0..n {
        let uc = at(use_count, pi, 0);
        if !flag_at(flags, pi, SelInstFlags::SKIP, true)
            && view.op(pi) == Op::SlotAddr
            && uc > 0
            && at(aux_count, pi, 0) == uc
        {
            set_flag(flags, pi, SelInstFlags::SKIP);
        }
    }

    for pi in 0..n {
        let k_u8 = at(ptr_use_len, pi, 0);
        let k = usize::from(k_u8);
        let k_u32 = u32::from(k_u8);
        if k == 0
            || flag_at(flags, pi, SelInstFlags::SKIP, true)
            || at(pattern, pi, SelPattern::None) != SelPattern::None
            || k_u32 != at(use_count, pi, 0)
        {
            continue;
        }
        let b = at(inst_block, pi, 0);
        let ptr_row = at(ptr_uses, pi, [NONE_U32; MAX_ADDR_FOLD_USES]);
        let mut po = view.operands(pi);
        let base = po.value();
        let by = po.value();
        let by_bits = int_bits(view.ty(by));

        if let Some(c) = at(const_u64, by.index(), None) {
            let delta = sign_extend_u64(c, by_bits);
            let mut comb_offs = [0i32; MAX_ADDR_FOLD_USES];
            let mut all_fit = true;
            for j in 0..k {
                let u = to_idx(at(&ptr_row, j, NONE_U32));
                let combined = load_store_off_size(view, u).and_then(|(off, size)| {
                    fits_base_off_checked(delta.checked_add(i64::from(off))?, size)
                });
                if let Some(comb_off) = combined {
                    set(&mut comb_offs, j, comb_off);
                } else {
                    all_fit = false;
                    break;
                }
            }
            if all_fit {
                for j in 0..k {
                    let u = to_idx(at(&ptr_row, j, NONE_U32));
                    set(
                        pattern,
                        u,
                        SelPattern::MemBaseOff { base: base.0, off: at(&comb_offs, j, 0) },
                    );
                }
                set_flag(flags, pi, SelInstFlags::SKIP);
                sat_inc_u32(use_count, base.index(), k_u32 - 1);
                sat_dec_u32(use_count, by.index(), 1);
            }
        } else if by_bits == 64 {
            let mut all_zero_off = true;
            let mut sizes = [MemSize::B8; MAX_ADDR_FOLD_USES];
            for j in 0..k {
                let u = to_idx(at(&ptr_row, j, NONE_U32));
                if let Some((0, size)) = load_store_off_size(view, u) {
                    set(&mut sizes, j, size);
                } else {
                    all_zero_off = false;
                    break;
                }
            }
            if !all_zero_off {
                continue;
            }

            let bi = by.index();
            let scale = if bi < n
                && !flag_at(flags, bi, SelInstFlags::SKIP, true)
                && inst_block.get(bi) == Some(&b)
                && at(use_count, bi, 0) >= 1
            {
                match_addr_scale(view, bi, const_u64, flags)
            } else {
                None
            };
            let (idx, shift, scale_val) = match scale {
                Some((src, sh, val)) if sh == 0 || sizes.iter().take(k).all(|sz| sh == sz.scale_shift()) => {
                    (src, sh, Some(val))
                }
                Some(_) | None => (by, 0, None),
            };

            // UXTW can absorb a zero extension with or without a folded scale.
            let ii = idx.index();
            let inner = if ii < n && view.op(ii) == Op::Zext
                && inst_block.get(ii) == Some(&b)
                && !flag_at(flags, ii, SelInstFlags::SKIP, true)
            {
                let src = view.operands(ii).value();
                let plan = ConversionPlan::plan_op(Op::Zext, view.ty(src), view.ty(idx));
                if matches!(plan, Ok(ConversionPlan { clean: InputClean::Zero { bits: 32 }, .. }))
                    && src.index() < n
                    && !flag_at(flags, src.index(), SelInstFlags::SKIP, true)
                {
                    Some(src)
                } else {
                    None
                }
            } else {
                None
            };
            let addr = if let Some(idx32) = inner {
                SelPattern::MemUxtwIdx { base: base.0, idx: idx32.0, shift }
            } else {
                SelPattern::MemScaledIdx { base: base.0, idx: idx.0, shift }
            };
            for j in 0..k {
                set(pattern, to_idx(at(&ptr_row, j, NONE_U32)), addr);
            }
            set_flag(flags, pi, SelInstFlags::SKIP);
            sat_inc_u32(use_count, base.index(), k_u32 - 1);

            // A dead producer releases one use of its input. A live scale
            // keeps the extension live too, so add all k new uses then.
            let scale_dead = scale_val.is_some() && drop_addr_use(bi, flags, use_count);
            let replaced = scale_val.is_none() || scale_dead;
            if let (Some(c), true) = (scale_val, scale_dead) {
                sat_dec_u32(use_count, c.index(), 1);
            }
            if let Some(idx32) = inner {
                let ext_dead = replaced && drop_addr_use(ii, flags, use_count);
                sat_inc_u32(use_count, idx32.index(), k_u32 - u32::from(ext_dead));
            } else {
                sat_inc_u32(use_count, ii, k_u32 - u32::from(replaced));
            }
        }
    }

    // Freeze `use_count` as immutable for Pass B2/B3 pattern matching.
    let use_count: &[u32] = use_count;

    // Helper closure: true iff producer `p` is single-use, same-block, not already skipped, and
    // has not already fused any of its own operands into a `SelPattern` (otherwise folding `p`
    // into a parent pattern would reference `p`'s already-SKIPped operands -> `UndefinedVReg`).
    let can_fold = |p: usize, cur_b: u32, fl: &[SelInstFlags], pat: &[SelPattern]| -> bool {
        p < n
            && use_count.get(p) == Some(&1)
            && inst_block.get(p) == Some(&cur_b)
            && !flag_at(fl, p, SelInstFlags::SKIP, true)
            && at(pat, p, SelPattern::None) == SelPattern::None
    };

    // Pass B2: Match ALU & standalone `PtrAdd` fusions in forward order.
    'select: for inst in 0..n {
        if flag_at(flags, inst, SelInstFlags::SKIP, false) {
            continue;
        }
        let b = at(inst_block, inst, 0);
        let op = view.op(inst);
        let res_ty = ty_at(view, inst);
        if res_ty.is_vector() || res_ty == Ty::I128 {
            if is_vec128(res_ty) && matches!(op, Op::Add | Op::Mul) {
                if let Some(long) = match_neon_long(view, inst, inst_block, use_count, flags, pattern, dotprod) {
                    set(pattern, inst, long);
                }
            }
            continue;
        }
        let width = int_bits(res_ty);
        let fp = matches!(op, Op::Fadd | Op::Fsub);
        let arithmetic = matches!(op, Op::Add | Op::Sub);
        let logical = matches!(op, Op::And | Op::Or | Op::Xor);
        if fp {
            if !is_scalar_fp(res_ty) || !Flags::contains(view.flags(inst), Flags::CONTRACT) {
                continue;
            }
        } else if op != Op::PtrAdd && (!(arithmetic || logical) || !matches!(width, 32 | 64)) {
            continue;
        }
        let mut o = view.operands(inst);
        let lhs = o.value();
        let rhs = o.value();
        let bits = if op == Op::PtrAdd { int_bits(view.ty(rhs)) } else { width };
        if op == Op::PtrAdd && bits != 64 {
            continue;
        }

        // Try the right operand first. Subtraction and pointer addition cannot swap.
        let pairs = [(rhs, lhs), (lhs, rhs)];
        let sub = matches!(op, Op::Sub | Op::Fsub);
        let count = if sub || op == Op::PtrAdd { 1 } else { 2 };
        if arithmetic || fp {
            let mul = if fp { Op::Fmul } else { Op::Mul };
            for &(candidate, accumulator) in pairs.iter().take(count) {
                let mi = candidate.index();
                if view.op(mi) == mul
                    && (!fp || Flags::contains(view.flags(mi), Flags::CONTRACT))
                    && can_fold(mi, b, flags, pattern)
                {
                    let mut mo = view.operands(mi);
                    let a = mo.value().0;
                    let factor = mo.value().0;
                    let acc = accumulator.0;
                    let fused = match (fp, sub) {
                        (false, false) => SelPattern::Madd { a, b: factor, acc },
                        (false, true) => SelPattern::Msub { a, b: factor, acc },
                        (true, false) => SelPattern::Fmadd { a, b: factor, acc },
                        (true, true) => SelPattern::Fmsub { a, b: factor, acc },
                    };
                    set(pattern, inst, fused);
                    set_flag(flags, mi, SelInstFlags::SKIP);
                    continue 'select;
                }
            }
            if fp {
                continue;
            }
        }

        // Bitfield extracts try a logical right shift in the left operand first.
        if op == Op::And {
            for (candidate, mask) in [(lhs, rhs), (rhs, lhs)] {
                let si = candidate.index();
                if view.op(si) != Op::Lshr || !can_fold(si, b, flags, pattern) {
                    continue;
                }
                let Some(c) = at(const_u64, mask.index(), None) else {
                    continue;
                };
                let m = c & bit_mask(bits);
                if m == 0 || (m & m.wrapping_add(1)) != 0 {
                    continue;
                }
                let w = m.count_ones();
                let mut so = view.operands(si);
                let x = so.value();
                if let Some(amount) = at(const_u64, so.value().index(), None) {
                    let s = trunc_u32(amount) & (bits - 1);
                    if s + w <= bits {
                        let immr = u8_of(s).unwrap_or(0);
                        let imms = u8_of(s + w - 1).unwrap_or(0);
                        set(pattern, inst, SelPattern::Ubfx { x: x.0, immr, imms });
                        set_flag(flags, si, SelInstFlags::SKIP);
                        continue 'select;
                    }
                }
            }
        }

        // Or(And(dst, !mask), And(src, mask)) -> bfxil dst, src, #0, #width.
        if op == Op::Or {
            let li = lhs.index();
            let ri = rhs.index();
            let and_operand = |i: usize| {
                if view.op(i) == Op::And && can_fold(i, b, flags, pattern) {
                    live_and_const(view, i, const_u64, flags)
                } else {
                    None
                }
            };
            if let (Some((lv, _, lc)), Some((rv, _, rc))) = (and_operand(li), and_operand(ri)) {
                let full = bit_mask(bits);
                let lm = lc & full;
                let rm = rc & full;
                for (dst, inverse, src, mask) in [(lv, lm, rv, rm), (rv, rm, lv, lm)] {
                    if mask != 0 && mask != full && (mask & mask.wrapping_add(1)) == 0
                        && inverse == (!mask & full)
                    {
                        let width_bits = u8_of(mask.count_ones()).unwrap_or(0);
                        if width_bits > 0 {
                            set(pattern, inst, SelPattern::Bfxil { dst: dst.0, src: src.0, width: width_bits });
                            set_flag(flags, li, SelInstFlags::SKIP);
                            set_flag(flags, ri, SelInstFlags::SKIP);
                            continue 'select;
                        }
                    }
                }
            }
        }

        if logical {
            for (candidate, other) in pairs {
                let ni = candidate.index();
                if view.op(ni) == Op::Not && can_fold(ni, b, flags, pattern) {
                    let inner = view.operands(ni).value();
                    set(pattern, inst, SelPattern::LogicalNot { lhs: other.0, rhs: inner.0 });
                    set_flag(flags, ni, SelInstFlags::SKIP);
                    continue 'select;
                }
            }
        }

        // Prefer a shift on either side over an extension on either side.
        for &(candidate, other) in pairs.iter().take(count) {
            let ci = candidate.index();
            if !can_fold(ci, b, flags, pattern) {
                continue;
            }
            if let Some((src, shift)) = match_shifted_operand(view, ci, bits, const_u64, flags) {
                set(pattern, inst, SelPattern::ShiftedBin { lhs: other.0, rhs: src.0, shift });
                set_flag(flags, ci, SelInstFlags::SKIP);
                continue 'select;
            }
        }
        if arithmetic && bits == 64 {
            for &(candidate, other) in pairs.iter().take(count) {
                let ci = candidate.index();
                if at(const_u64, other.index(), None).is_some() || !can_fold(ci, b, flags, pattern) {
                    continue;
                }
                if let Some((src, ext)) = match_ext_operand(view, ci, flags) {
                    set(pattern, inst, SelPattern::ExtAddSub { lhs: other.0, rhs: src.0, ext });
                    set_flag(flags, ci, SelInstFlags::SKIP);
                    break;
                }
            }
        }
    }

    // Pass B3: Fuse single-use `Icmp(Eq | Ne, And(x, mask_const), 0)` into `SelPattern::IcmpTstImm`
    // (`Tbz`/`Tbnz` for single-bit masks, `TstImm` + `BCond`/`Csel` for general logical bitmasks)
    // and mark the dead `And` skipped so neither `and` nor an extra temp register is emitted!
    for inst in 0..n {
        if flag_at(flags, inst, SelInstFlags::SKIP, false) || view.op(inst) != Op::Icmp || ty_at(view, inst) != Ty::I1 {
            continue;
        }
        let b = at(inst_block, inst, 0);
        let mut o = view.operands(inst);
        let ic = o.int_cond();
        if !matches!(ic, IntCond::Eq | IntCond::Ne) {
            continue;
        }
        let mut a = o.value();
        let mut bv = o.value();
        if at(const_u64, a.index(), None).is_some() && at(const_u64, bv.index(), None).is_none() {
            core::mem::swap(&mut a, &mut bv);
        }
        if at(const_u64, bv.index(), None) != Some(0) {
            continue;
        }
        let ai = a.index();
        let op_bits = int_bits(view.ty(a));
        if op_bits < 8 || !can_fold(ai, b, flags, pattern) || view.op(ai) != Op::And {
            continue;
        }
        let Some((x, y, mask_c)) = live_and_const(view, ai, const_u64, flags) else {
            continue;
        };
        let m = mask_c & bit_mask(op_bits);
        let cmp_w = if op_bits == 64 { 64 } else { 32 };
        if enc::logical_imm(m, cmp_w).is_some() {
            set(pattern, inst, SelPattern::IcmpTstImm { x: x.0, mask_val: y.0 });
            set_flag(flags, ai, SelInstFlags::SKIP);
        }
    }
}

/// Bound propagation by the peel depth (four steps, up to two nodes each).
fn skip_peeled(peel_child: &[u32], flags: &mut [SelInstFlags], use_count: &mut [u32], depth: usize) {
    let n = peel_child.len();
    for _ in 0..depth {
        let mut changed = false;
        for u in 0..n {
            let child = at(peel_child, u, NONE_U32);
            if child != NONE_U32 && !flag_at(flags, u, SelInstFlags::SKIP, true) && at(use_count, u, 0) == 0 {
                set_flag(flags, u, SelInstFlags::SKIP);
                let ci = to_idx(child);
                if ci < n {
                    sat_dec_u32(use_count, ci, 1);
                }
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

fn drop_addr_use(i: usize, flags: &mut [SelInstFlags], use_count: &mut [u32]) -> bool {
    sat_dec_u32(use_count, i, 1);
    if at(use_count, i, 0) != 0 {
        return false;
    }
    set_flag(flags, i, SelInstFlags::SKIP);
    true
}

/// Split a commutative operation with exactly one constant and one live input.
fn live_and_const(
    view: &View<'_>,
    inst: usize,
    const_u64: &[Option<u64>],
    flags: &[SelInstFlags],
) -> Option<(Value, Value, u64)> {
    let mut o = view.operands(inst);
    let (src, val, c) = single_const_operand(o.value(), o.value(), const_u64)?;
    if flag_at(flags, src.index(), SelInstFlags::SKIP, true) {
        return None;
    }
    Some((src, val, c))
}

fn match_addr_scale(
    view: &View<'_>,
    inst: usize,
    const_u64: &[Option<u64>],
    flags: &[SelInstFlags],
) -> Option<(Value, u8, Value)> {
    let op = view.op(inst);
    if op == Op::Shl {
        let mut o = view.operands(inst);
        let idx = o.value();
        let amount = o.value();
        if idx.index() < view.len()
            && (at(const_u64, idx.index(), None).is_some()
                || !flag_at(flags, idx.index(), SelInstFlags::SKIP, true))
        {
            let sh = at(const_u64, amount.index(), None)?;
            return Some((idx, trunc_u8(sh & 63), amount));
        }
    } else if op == Op::Mul {
        let (idx, val, c) = live_and_const(view, inst, const_u64, flags)?;
        if idx.index() < view.len() && c != 0 && (c & (c - 1)) == 0 && c <= 16 {
            return Some((idx, u8_of(c.trailing_zeros()).unwrap_or(0), val));
        }
    }
    None
}

fn match_shifted_operand(
    view: &View<'_>,
    ci: usize,
    bits: u32,
    const_u64: &[Option<u64>],
    flags: &[SelInstFlags],
) -> Option<(Value, MShift)> {
    let sop = view.op(ci);
    if !matches!(sop, Op::Shl | Op::Lshr | Op::Ashr) {
        return None;
    }
    let mut o = view.operands(ci);
    let src = o.value();
    let amt_v = o.value();
    if flag_at(flags, src.index(), SelInstFlags::SKIP, true) {
        return None;
    }
    let k = at(const_u64, amt_v.index(), None)?;
    let amt = u8_of(trunc_u32(k) & (bits - 1))?;
    let shift = if sop == Op::Shl {
        MShift::Lsl(amt)
    } else if sop == Op::Lshr {
        MShift::Lsr(amt)
    } else {
        MShift::Asr(amt)
    };
    Some((src, shift))
}

fn match_ext_operand(view: &View<'_>, ci: usize, flags: &[SelInstFlags]) -> Option<(Value, MExt)> {
    let op = view.op(ci);
    if !matches!(op, Op::Zext | Op::Sext) {
        return None;
    }
    let src = view.operands(ci).value();
    if flag_at(flags, src.index(), SelInstFlags::SKIP, true) {
        return None;
    }
    let Ok(ConversionPlan { shape: ConversionShape::Scalar, clean, .. }) =
        ConversionPlan::plan_op(op, view.ty(src), ty_at(view, ci)) else { return None };
    let ext = match clean {
        InputClean::Sign { bits: 32, wide: true } => MExt::Sxtw,
        InputClean::Zero { bits: 32 } => MExt::Uxtw,
        InputClean::Zero { bits: 16 } => MExt::Uxth,
        InputClean::Zero { bits: 8 } => MExt::Uxtb,
        InputClean::Sign { .. } | InputClean::Zero { .. } | InputClean::None => return None,
    };
    Some((src, ext))
}

/// Identifies OSR-eligible loop headers and allocates 8-byte stack cells for every live value
/// required at each header, advancing `cursor` and returning `(osr_headers, osr_live_keys,
/// is_osr_hdr, osr_cell_off)`.
fn plan_osr_loops<'a>(
    view: &View<'_>,
    reachable_order: &[usize],
    ord_pos: &[u32],
    inst_block: &[u32],
    cursor: &mut u32,
    alloc: Alloc<'a>,
) -> Result<(
    ScratchVecGuard<'a, OsrHeaderSpec>,
    ScratchVecGuard<'a, u32>,
    ScratchVecGuard<'a, bool>,
    ScratchVecGuard<'a, u32>,
), TierError> {
    use blaze_lir::loop_entry::{LoopEntryError, plan_osr_entries};

    let n_blocks = view.blocks();
    let n_insts = view.len();
    let mut osr_headers = guard_scratch(cap::Vec::new(), alloc);
    let mut osr_live_keys = guard_scratch(cap::Vec::new(), alloc);
    let mut is_osr_hdr = with alloc = alloc { scratch_vec(cap::Vec::from_elem(false, n_blocks)) };
    let mut osr_cell_off = with alloc = alloc { scratch_vec(cap::Vec::from_elem(NONE_U32, n_insts)) };

    let too_large = TierError::TooLarge { tier: TIER, what: "osr live map" };
    let plan_error = |error| {
        let refused = |inst, what| TierError::Refused { tier: TIER, inst, what };
        match error {
            LoopEntryError::TooLarge => too_large,
            LoopEntryError::Header { .. } => refused(None, "invalid OSR header"),
            LoopEntryError::EntryReached { .. } => refused(None, "OSR header reaches entry"),
            LoopEntryError::Unsorted { .. } => refused(None, "unsorted OSR live map"),
            LoopEntryError::Key { .. } => refused(None, "invalid OSR key"),
            LoopEntryError::Unpassable { value, .. } => refused(Some(value), "unpassable OSR value"),
            LoopEntryError::NotInMap { .. } => refused(None, "incomplete OSR live map"),
            LoopEntryError::RowSlotOperand { inst } => refused(Some(inst), "unsupported OSR slot use"),
            LoopEntryError::Variadic => refused(None, "variadic OSR function"),
            LoopEntryError::Output(why) => refused(None, why.rule),
        }
    };
    let plan = plan_osr_entries(view, reachable_order, ord_pos, inst_block, OSR_MAX_LIVE, alloc)
        .map_err(plan_error)?;

    // Stage offsets by row. A header that runs out of frame space must leave
    // even its first fresh cell available to later, smaller headers.
    let mut offsets = [NONE_U32; OSR_MAX_LIVE];
    'headers: for entry in plan.entries() {
        let (desc, keys) = entry.map_err(plan_error)?;
        let staged = offsets.get_mut(..keys.len()).ok_or(too_large)?;
        let mut next_cursor = *cursor;
        for (key, offset) in keys.iter().zip(staged.iter_mut()) {
            let vi = to_idx(key.0);
            *offset = NONE_U32;
            if vi < n_insts && at(osr_cell_off.as_slice(), vi, NONE_U32) == NONE_U32 {
                let Some(aligned) = align_up_u32(next_cursor, 8) else { continue 'headers };
                let Some(end) = aligned.checked_add(8) else { continue 'headers };
                *offset = aligned;
                next_cursor = end;
            }
        }

        // Skipped headers leave no gap in the emitted row table.
        let live_start = u32_of(osr_live_keys.len()).ok_or(too_large)?;
        *cursor = next_cursor;
        set(is_osr_hdr.as_mut_slice(), to_idx(desc.header.0), true);
        with alloc = alloc {
            for (key, &offset) in keys.iter().zip(staged.iter()) {
                if offset != NONE_U32 {
                    set(osr_cell_off.as_mut_slice(), to_idx(key.0), offset);
                }
                osr_live_keys.0.push(key.0);
            }
            osr_headers.0.push(OsrHeaderSpec {
                lir_blk: desc.header.0,
                mblk: MBlock(0),
                live_start,
                live_len: desc.live_len,
            });
        }
    }

    Ok((osr_headers, osr_live_keys, is_osr_hdr, osr_cell_off))
}

/// Lowers verified LIR into a complete SSA [`MFunc`] with `VReg`s, explicit `VFlag`s,
/// `ParallelCopy` edge moves, and attached `MNote` metadata.
fn select_mfunc_ssa<'a>(
    view: &View<'_>,
    names: &dyn Names,
    layout: &BlockLayout<'_>,
    opts: MIseOpts<'_>,
    emit_osr_polls: bool,
    alloc: Alloc<'a>,
) -> Result<SelectOut<'a>, TierError> {
    let n_insts = view.len();
    let n_blocks = view.blocks();

    // 1. Compute max outgoing call stacked-argument bytes and outgoing `byval` area (16B aligned).
    let mut outgoing_args_bytes: u32 = 0;
    let mut outgoing_byval_bytes: u32 = 0;
    for inst in 0..n_insts {
        let op = view.op(inst);
        if !matches!(op, Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect) {
            continue;
        }
        let mut operands = view.operands(inst);
        let direct = matches!(op, Op::Call | Op::Invoke);
        if direct {
            operands.reference();
        } else {
            operands.value();
        }
        let sig_id = operands.sig();
        if matches!(op, Op::Invoke | Op::InvokeIndirect) {
            operands.block();
            operands.block();
        }
        let call_args = operands.values();
        let call_fast = direct && is_internal_fast_call(opts.internal_fast_calls, inst);
        let sig = view.sig(sig_id);
        let mut walk = AbiWalk::new(opts.machine.os, call_fast);
        for p in sig.params {
            plan_argument(&mut walk, view, p, Some(inst))?;
        }
        let need = if call_args.len() > sig.params.len() {
            let (_, named_end, var_slots) =
                plan_variadic_args(view, sig.params, call_args, opts.machine, inst)?;
            variadic::call_area(named_end, var_slots)
        } else {
            walk.stack.aligned16().ok_or(TierError::TooLarge {
                tier: TIER,
                what: "outgoing call stack arguments",
            })?
        };
        if need > outgoing_args_bytes {
            outgoing_args_bytes = need;
        }
        let need_byval = align_up_u32(walk.byval_bytes.unwrap_or(0), 16).ok_or(TierError::TooLarge {
            tier: TIER,
            what: "outgoing byval copies",
        })?;
        if need_byval > outgoing_byval_bytes {
            outgoing_byval_bytes = need_byval;
        }
    }

    // 2. Reserve outgoing `byval` copies at `[outgoing_args_bytes .. byval_end)`, then pack local
    //    stack slots starting at `byval_end` -> `spill_base_off` (16B aligned).
    let byval_base_off = outgoing_args_bytes;
    let byval_end = byval_base_off
        .checked_add(outgoing_byval_bytes)
        .ok_or(TierError::TooLarge {
            tier: TIER,
            what: "outgoing byval copies",
        })?;
    let (slot_off, mut cursor, alignment) =
        layout_local_slots(*view, byval_end, u64::from(u32::MAX), TIER, alloc)?;
    let Ok(most_slot_align) = u32::try_from(alignment) else {
        return Err(TierError::TooLarge { tier: TIER, what: "local stack alignment exceeds u32" });
    };
    // `spill_base_off` is finalized after `plan_osr_loops` reserves any OSR live-value cells.

    blaze_own::BrandedAlloc::scope(alloc, |balloc| -> Result<SelectOut<'a>, TierError> {

    // 3. Populate per-instruction metadata (`inst_sel`, `inst_lower`) in two single-slab SoAs.
    let mut inst_sel = blaze_own::LinearGuard::new(
        InstSelSoa::from_elem_in(
            balloc,
            InstSelRow {
                inst_block: 0,
                const_u64: None,
                use_count: 0,
                flags: SelInstFlags::NONE,
                pattern: SelPattern::None,
            },
            n_insts,
        ),
        |v| v.free(balloc),
    );
    let mut inst_lower = blaze_own::LinearGuard::new(
        InstLowerSoa::from_elem_in(
            balloc,
            InstLowerRow {
                val_vreg: NONE_U32,
                result_pair: (NONE_U32, NONE_U32),
                site_index: NONE_U32,
            },
            n_insts,
        ),
        |v| v.free(balloc),
    );
    {
        let (inst_block, const_u64, _, flags, _pattern) = inst_sel.columns_mut();
        let unreach_ord = inst_lower.site_indices_mut();
        for b in 0..n_blocks {
            let b_u32 = u32_of(b).unwrap_or(0);
            for inst in view.block(Block(b_u32)) {
                set(inst_block, inst, b_u32);
            }
        }
        let mut next_unreach: u32 = 0;
        for inst in 0..n_insts {
            let op = view.op(inst);
            let ty = ty_at(view, inst);
            if op == Op::Unreachable {
                let ord = next_unreach;
                next_unreach = ord.checked_add(1).ok_or_else(|| refuse(Some(inst), "too many trap ordinals"))?;
                set(unreach_ord, inst, ord);
                continue;
            }
            if op == Op::Iconst {
                if ty != Ty::I128 {
                    let raw = view.operands(inst).imm();
                    set(const_u64, inst, Some(scalar_iconst_bits(raw, int_bits(ty))));
                }
            } else if op == Op::IconstWide {
                if ty != Ty::I128 {
                    let words = view.operands(inst).constant();
                    set(const_u64, inst, Some(iconst_word_pair(words, 0)));
                }
            } else if op == Op::Null {
                set(const_u64, inst, Some(0));
            } else if !matches!(op, Op::Fconst | Op::FconstWide | Op::Uninit) {
                continue;
            }
            set_flag(flags, inst, SelInstFlags::SKIP);
        }
    }

    // Compute CFG reachability from entry block `0` (including both normal and unwind edges of
    // `Op::Invoke`/`Op::InvokeIndirect`) BEFORE `plan_osr_loops` and `match_patterns` so:
    // 1. Dead/unreachable blocks left in unoptimized LIR (e.g. orphaned `Cleanup` blocks under
    //    `EmitProfile::Fast` after drop elaboration) are never lowered into `MFunc` with
    //    0-predecessor `Op::Param` `VReg`s (`UndefinedVReg`).
    // 2. `plan_osr_loops` runs BEFORE `match_patterns` and accounts for every non-constant OSR
    //    cell store as a real consumer in `use_count`, preventing `match_patterns` from marking
    //    any OSR-live instruction `SKIP` or `CMP_ALL_FUSED` (or skipping its transitive children).
    let mut reachable_blk = LinearGuard::new(cap::BrandedVec::from_elem_in(balloc, false, n_blocks), |v| v.free(balloc));
    if n_blocks > 0 {
        let mut work = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n_blocks.min(256))) };
        set(&mut reachable_blk, 0, true);
        with alloc = alloc { work.0.push(Block(0)); }
        let (_, constants, _, flags, _) = inst_sel.columns_mut();
        // Verified SSA definitions dominate their uses. Every discovery path
        // passes through the defining block first, and instructions within a
        // block are in definition order. Block parameters start fresh pairs
        // even on back edges, so one entry walk suffices in any layout.
        mark_selection_blocks(view, &mut reachable_blk, &mut work, SelectionWalk::Entry(constants), |blk| {
            for inst in view.block(blk) {
                if ty_at(view, inst) != Ty::I128 {
                    continue;
                }
                let op = view.op(inst);
                let mut o = view.operands(inst);
                let is_q = if matches!(op, Op::Freeze | Op::Bitcast | Op::Extract) {
                    let src = o.value();
                    view.ty(src).is_vector() || flag_at(flags, src.index(), SelInstFlags::I128_IS_Q128, false)
                } else if op == Op::Select {
                    let _cond = o.value();
                    let t = o.value();
                    let f = o.value();
                    flag_at(flags, t.index(), SelInstFlags::I128_IS_Q128, false)
                        && flag_at(flags, f.index(), SelInstFlags::I128_IS_Q128, false)
                } else {
                    op == Op::Load
                };
                if is_q {
                    set_flag(flags, inst, SelInstFlags::I128_IS_Q128);
                }
            }
        });
    }

    let mut reachable_order = LinearGuard::new(
        cap::BrandedVec::with_capacity_in(balloc, layout.order().len()), |v| v.free(balloc),
    );
    let mut ord_pos = LinearGuard::new(cap::BrandedVec::from_elem_in(balloc, NONE_U32, n_blocks), |v| v.free(balloc));
    for &b in layout.order().iter() {
        if at(&reachable_blk, b, false) {
            let pos = u32_of(reachable_order.len()).unwrap_or(NONE_U32);
            set(&mut ord_pos, b, pos);
            reachable_order.push(balloc, b);
        }
    }

    // OSR cells and slot descriptors encode fixed offsets from the current SP.
    // A dynamic frame keeps its fixed storage at X28. A poll after DynAlloca
    // would write into the allocation and report the wrong slot addresses.
    let has_dyn_alloca = (0..n_insts)
        .any(|i| matches!(view.op(i), Op::DynAlloca | Op::StackSave | Op::StackRestore));
    let (mut osr_headers, osr_live_keys, is_osr_hdr, osr_cell_off) = if emit_osr_polls && !has_dyn_alloca {
        plan_osr_loops(
            view,
            &reachable_order,
            &ord_pos,
            inst_sel.inst_blocks(),
            &mut cursor,
            alloc,
        )?
    } else {
        (
            guard_scratch(cap::Vec::new(), alloc),
            guard_scratch(cap::Vec::new(), alloc),
            with alloc = alloc { scratch_vec(cap::Vec::from_elem(false, n_blocks)) },
            with alloc = alloc { scratch_vec(cap::Vec::from_elem(NONE_U32, n_insts)) },
        )
    };

    // Rewrite machine memory-address uses after planning OSR against the original LIR. OSR
    // cells use the original values and keep their defining chain live. SFI's software guards
    // also use canonical addresses.
    let addresses = if opts.machine.arch == Arch::Arm64 && opts.sfi.is_none() {
        A64MemOperands::new(*view, osr_live_keys.as_slice(), alloc)
    } else {
        None
    };
    let selected_view = addresses.as_ref().map_or(*view, |a| a.view(*view));
    let view = &selected_view;
    {
        let (_, _, use_count, flags, _) = inst_sel.columns_mut();
        for inst in 0..view.len() {
            for_each_use(view, inst, |v| sat_inc_u32(use_count, to_idx(v), 1));
        }
        if addresses.is_some() {
            for inst in 0..n_insts {
                if view.op(inst) == Op::Uninit {
                    set_flag(flags, inst, SelInstFlags::SKIP);
                }
            }
        }
    }

    // Account for every non-constant OSR cell store as a real use BEFORE `match_patterns` runs so
    // no pattern can fold, fuse (`CMP_ALL_FUSED`), or elide (`SKIP` / `use_count == 0`) an
    // OSR-live instruction (or leave its transitive children skipped).
    if !osr_headers.is_empty() {
        let (_, const_u64, use_count, _, _) = inst_sel.columns_mut();
        for inst in 0..n_insts {
            if at(osr_cell_off.as_slice(), inst, NONE_U32) != NONE_U32
                && at(const_u64, inst, None).is_none()
                && !matches!(view.op(inst), Op::Fconst | Op::FconstWide | Op::Uninit)
            {
                sat_inc_u32(use_count, inst, 1);
            }
        }
    }

    match_patterns(view, &mut *inst_sel, slot_off.as_slice(), opts.machine.features & Machine::DOTPROD != 0, balloc);

    // 4. Create `MFunc`, pre-allocate entry `MBlock`s and block-parameter `VReg`s.
    let fn_sig = view.sig(SigId(view.head.sig));
    let entry_carry = Conv::from_byte(fn_sig.conv) == Some(Conv::BlazeResult);
    let mut ret_gpr_mask: u32 = 0;
    let mut ret_fp_mask: u32 = 0;
    {
        let mut gr: u8 = 0;
        let mut fr: u8 = 0;
        for r in fn_sig.register_returns(entry_carry) {
            let ty = Ty(r.ty);
            if ty == Ty::I128 {
                ret_gpr_mask |= (1u32 << u32::from(gr)) | (1u32 << u32::from(gr + 1));
                gr += 2;
            } else if is_scalar_fp(ty) || ty.is_vector() {
                ret_fp_mask |= 1u32 << u32::from(fr);
                fr += 1;
            } else {
                ret_gpr_mask |= 1u32 << u32::from(gr);
                gr += 1;
            }
        }
    }

    let mut mfunc = MFunc::with_full_capacity(
        MFuncOpts {
            os: opts.machine.os,
            is_ssa: true,
            ret_live_gprs: (DEFAULT_RET_LIVE_GPRS & !0xff) | ret_gpr_mask,
            alloc,
        },
        n_insts.saturating_mul(2).saturating_add(n_blocks.saturating_mul(2)).saturating_add(32),
        n_blocks.saturating_add(n_blocks / 4).saturating_add(8),
        n_insts / 8,
        n_insts.saturating_add(n_blocks),
        n_blocks.saturating_mul(2),
    );
    mfunc.ret_live_fps = ret_fp_mask;

    // Identify unwind landing blocks and all blocks reachable from `Cleanup | Terminate` via
    // ordinary edges (`is_cleanup`: calls inside cleanup code get NO unwind row).
    let mut block_sel = blaze_own::LinearGuard::new(
        BlockSelSoa::from_elem_in(
            balloc,
            BlockSelRow { mblock: MBlock(0), is_cleanup: false },
            n_blocks,
        ),
        |v| v.free(balloc),
    );
    let has_landing_blocks = mark_cleanup_blocks(
        view, block_sel.is_cleanups_mut(), |b| at(&reachable_blk, b, false), alloc,
    )?;

    // Implicit Tail-Call Optimization (`r = call f(args); return r` -> `b f` / `br x9`):
    // enabled under standard C ABI when local stack slots provably do not escape, including
    // fast-mode `DirectBl` export wrappers (turning tiny wrappers into a single `b target`).
    if (!opts.fast_mode || opts.call_mode == CallMode::DirectBl)
        && !opts.internal_fast
        && !opts.preserve_all_cold
        && opts.sfi.is_none()
        && !has_landing_blocks
        && (0..n_insts).any(|i| matches!(view.op(i), Op::Call | Op::CallIndirect))
    {
        let emit_os = super::to_pass_os(opts.machine)?;
        let tail_calls = super::release_opts::detect_tail_calls(
            view,
            opts.call_mode == CallMode::DirectBl,
            emit_os,
            alloc,
        );
        let flags = inst_sel.flags_mut();
        for inst in 0..n_insts {
            if !tail_calls.as_slice().get(inst).copied().unwrap_or(false) {
                continue;
            }
            if !matches!(view.op(inst), Op::Call | Op::CallIndirect) {
                continue;
            }
            if u32_of(inst).is_some_and(|i| opts.internal_fast_calls.binary_search(&i).is_ok()) {
                continue;
            }
            if inst + 1 < n_insts
                && view.op(inst + 1) == Op::Return
                && at(osr_cell_off.as_slice(), inst, NONE_U32) == NONE_U32
            {
                set_flag(flags, inst, SelInstFlags::IMPLICIT_TAIL_CALL);
                set_flag(flags, inst + 1, SelInstFlags::SKIP);
            }
        }
    }

    let spill_base_off = align_up_u32(cursor, 16).ok_or(TierError::TooLarge {
        tier: TIER,
        what: "stack frame",
    })?;

    let mut data_relro_off = LinearGuard::new(
        cap::BrandedVec::from_elem_in(balloc, None, view.datas.len()), |v| v.free(balloc),
    );
    let mut call_ret_vregs = LinearGuard::new(cap::BrandedVec::new(), |v| v.free(balloc));
    let mut deferred_splits = LinearGuard::new(cap::BrandedVec::new(), |v| v.free(balloc));
    let mut deferred_pairs = LinearGuard::new(cap::BrandedVec::new(), |v| v.free(balloc));
    let mut deferred_osr_stores = LinearGuard::new(cap::BrandedVec::new(), |v| v.free(balloc));

    let mut sel = Selector {
        view,
        entry_carry,
        names,
        opts,
        alloc,
        mfunc,
        origin: LirOrigin {
            rows: with alloc = alloc {
                scratch_vec(cap::Vec::with_capacity(n_insts.saturating_add(n_blocks).saturating_add(1)))
            },
        },
        targets: TargetTable::new(alloc),
        relro: RelroData::new(alloc),
        balloc,
        data_relro_off: &mut data_relro_off,
        trap_kinds: guard_scratch(cap::Vec::new(), alloc),
        unwind_entries: guard_scratch(cap::Vec::new(), alloc),
        sole_switch_default: crate::pass::frame::sole_switch_defaults(*view, alloc),
        block_weights: with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n_blocks.saturating_mul(2))) },
        incoming_stack_params: guard_scratch(cap::Vec::new(), alloc),
        block_sel: &mut *block_sel,
        inst_sel: &mut *inst_sel,
        inst_lower: &mut *inst_lower,
        call_ret_vregs: &mut call_ret_vregs,
        slot_off,
        byval_base_off,
        outgoing_args_bytes,
        cur_blk: MBlock(0),
        cur_lir_blk: 0,
        cur_weight: 1,
        next_vflag: 0,
        block_vec16_consts: guard_scratch(cap::Vec::new(), alloc),
        live_cmp: None,
        deferred_splits: &mut deferred_splits,
        deferred_pairs: &mut deferred_pairs,
        deferred_osr_stores: &mut deferred_osr_stores,
        ord_pos: &ord_pos,
        is_osr_hdr,
        osr_cell_off,
        osr_poll_target: None,
        div_zero_trap_blk: None,
        div_ovf_trap_blk: None,
        has_calls: has_landing_blocks,
        has_landing_blocks,
        has_dyn_alloca,
    };

    for b in 0..n_blocks {
        if !at(&reachable_blk, b, false) {
            continue;
        }
        let align16 = layout.is_loop_hdr().get(b).copied().unwrap_or(false)
            || at(sel.is_osr_hdr.as_slice(), b, false);
        let weight = mra_weight_for_lir_block(layout, b);
        let mblk = sel.new_mblock(align16, weight);
        set(sel.block_sel.mblocks_mut(), b, mblk);

        // Pre-allocate one SSA `VReg` (or `Gpr64` pair for `Ty::I128` block phis) per LIR `Op::Param`.
        let b_u32 = u32_of(b).unwrap_or(0);
        for p_inst in view.params(Block(b_u32)) {
            let ty = ty_at(view, p_inst);
            if ty == Ty::I128 {
                let _ = sel.alloc_i128_pair(p_inst);
            } else {
                let _ = sel.alloc_res_vreg(p_inst, ty);
            }
        }
    }

    for hdr in osr_headers.as_mut_slice().iter_mut() {
        hdr.mblk = at(sel.block_sel.mblocks(), to_idx(hdr.lir_blk), MBlock(0));
    }

    // 5. Lower every reachable LIR block in Ext-TSP `layout.order`.
    let mut scratch_pairs = guard_scratch(cap::Vec::new(), alloc);
    let n_ord = reachable_order.len();
    for ord_idx in 0..n_ord {
        let Some(&lir_b) = reachable_order.get(ord_idx) else {
            continue;
        };
        let next_lir = reachable_order.get(ord_idx + 1).copied();
        let entry_mblk = at(sel.block_sel.mblocks(), lir_b, MBlock(0));
        sel.cur_blk = entry_mblk;
        sel.cur_lir_blk = u32_of(lir_b).unwrap_or(0);
        sel.cur_weight = mra_weight_for_lir_block(layout, lir_b);
        sel.live_cmp = None;
        sel.mfunc.begin_block(entry_mblk);
        // The block's entry copies (parameters, the landing pad's exception pointer) are no
        // one LIR instruction's.
        sel.origin.mark(sel.mfunc.ops.len(), NONE_U32);

        // Entry block: lower incoming register & stack parameters cleanly!
        if lir_b == 0 {
            let mut walk = AbiWalk::new(opts.machine.os, opts.internal_fast);
            let mut reg_param_copies = LinearGuard::new(cap::BrandedVec::new(), |v| v.free(balloc));
            let mut post_narrow = LinearGuard::new(cap::BrandedVec::new(), |v| v.free(balloc));
            let mut stack_loads = LinearGuard::new(cap::BrandedVec::new(), |v| v.free(balloc));

            for (p_inst, p_rec) in view.params(Block(0)).zip(fn_sig.params.iter()) {
                let ty = Ty(p_rec.ty);
                let loc = plan_argument(&mut walk, view, p_rec, Some(p_inst))?.loc();
                if at(sel.inst_sel.use_counts(), p_inst, 0) == 0 {
                    continue;
                }
                if ty == Ty::I128 {
                    let (lo_id, hi_id) = at(sel.inst_lower.result_pairs(), p_inst, (NONE_U32, NONE_U32));
                    let dst_lo = VReg(lo_id);
                    let dst_hi = VReg(hi_id);
                    match loc {
                        AbiLoc::GprPair(r0, r1) => {
                            reg_param_copies.push(balloc, (MReg::V(dst_lo), MReg::gpr(r0)));
                            reg_param_copies.push(balloc, (MReg::V(dst_hi), MReg::gpr(r1)));
                        }
                        AbiLoc::Stack128 { off } => {
                            stack_loads.push(balloc, (dst_lo, off, MemSize::X64, 64));
                            stack_loads.push(balloc, (dst_hi, off.saturating_add(8), MemSize::X64, 64));
                        }
                        AbiLoc::Gpr(_) | AbiLoc::Fp(_) | AbiLoc::Stack { .. } => {
                            return Err(refuse(Some(p_inst), "unexpected i128 entry param loc"));
                        }
                    }
                    continue;
                }
                let dst_v = VReg(at(sel.inst_lower.val_vregs(), p_inst, NONE_U32));
                match loc {
                    AbiLoc::Gpr(r) => {
                        let bits = int_bits(ty);
                        if bits == 64 {
                            reg_param_copies.push(balloc, (MReg::V(dst_v), MReg::gpr(r)));
                        } else {
                            let raw_v = sel.mfunc.alloc_vreg(VRegClass::Gpr32);
                            reg_param_copies.push(balloc, (MReg::V(raw_v), MReg::gpr(r)));
                            post_narrow.push(balloc, (dst_v, raw_v, bits));
                        }
                    }
                    AbiLoc::Fp(v) => {
                        reg_param_copies.push(balloc, (MReg::V(dst_v), MReg::vec(v)));
                    }
                    AbiLoc::Stack { off, access } => {
                        let size = mem_size_for_ty(access).ok_or_else(|| refuse(Some(p_inst), "invalid ABI stack access width"))?;
                        let bits = if is_scalar_fp(ty) { 64 } else { int_bits(ty) };
                        stack_loads.push(balloc, (dst_v, off, size, bits));
                    }
                    AbiLoc::GprPair(_, _) | AbiLoc::Stack128 { .. } => {
                        return Err(refuse(Some(p_inst), "unexpected pair loc for scalar param"));
                    }
                }
            }

            if !reg_param_copies.is_empty() {
                emit_parallel_copy(&mut sel.mfunc, &reg_param_copies)?;
            }
            for &(dst_v, raw_v, bits) in post_narrow.iter() {
                let Ok(()) = emit_narrow_copy(
                    &mut MFuncRefSink::new(&mut sel.mfunc), dst_v, MReg::V(raw_v), bits,
                );
            }
            for &(dst_v, caller_off, size, bits) in stack_loads.iter() {
                with alloc = alloc { sel.incoming_stack_params.0.push(IncomingStackParam { caller_off, size }); }
                let needs_mask = !size.is_fp_or_vec() && bits < 64 && (bits < 32 || size == MemSize::X64);
                let short = size == MemSize::D64
                    && sel.mfunc.vreg_class().get(to_idx(dst_v.0)) == Some(&VRegClass::Vec128);
                let load_dst = if needs_mask {
                    sel.mfunc.alloc_vreg(VRegClass::Gpr32)
                } else if short {
                    sel.mfunc.alloc_vreg(VRegClass::Fp64)
                } else {
                    dst_v
                };
                // Placeholder `[SP, #0]` with `PINNED` — patched to `[SP, #frame_size + caller_off]`
                // in `insert_prologue_epilogue` once final `frame_size` is known!
                sel.push_op(
                    MOp::Ldr {
                        dst: MReg::V(load_dst),
                        addr: AddrMode::BaseOff { base: MReg::SP, off: 0 },
                        size,
                        signed: false,
                    },
                    MInstFlags::MEM_READ.union(MInstFlags::PINNED),
                );
                if short {
                    push_vec_alu(&mut sel.mfunc, dst_v, VecAluOp::Mov, MReg::V(load_dst), None, 0);
                } else if needs_mask {
                    let Ok(()) = emit_narrow_copy(
                        &mut MFuncRefSink::new(&mut sel.mfunc), dst_v, MReg::V(load_dst), bits,
                    );
                }
            }
        }

        let b_u32 = u32_of(lir_b).unwrap_or(0);
        let is_landing = view.block_kind(Block(b_u32)).is_landing();
        if is_landing {
            let params = view.params(Block(b_u32));
            if params.len() == 1 {
                let p_inst = params.start;
                if at(sel.inst_sel.use_counts(), p_inst, 0) > 0 {
                    let dst_v = VReg(at(sel.inst_lower.val_vregs(), p_inst, NONE_U32));
                    sel.mfunc.push_parallel_copy(&[(MReg::V(dst_v), MReg::gpr(0))], MInstFlags::NONE);
                }
            }
        }

        // Record block-parameter OSR cells at block entry (covers entry params and outer-loop
        // header params live into inner loops).
        if !osr_headers.is_empty() {
            for p_inst in view.params(Block(b_u32)) {
                let cell_off = at(sel.osr_cell_off.as_slice(), p_inst, NONE_U32);
                if cell_off != NONE_U32 {
                    let v = at(sel.inst_lower.val_vregs(), p_inst, NONE_U32);
                    if v != NONE_U32 && at(sel.inst_sel.use_counts(), p_inst, 0) > 0 {
                        let ty = ty_at(view, p_inst);
                        sel.emit_store_osr_cell(cell_off, MReg::V(VReg(v)), ty);
                    }
                }
            }
        }

        let range = view.block(Block(b_u32));
        let start_inst = view.params(Block(b_u32)).end;
        for inst in start_inst..range.end {
            sel.origin.mark(sel.mfunc.ops.len(), u32_of(inst).unwrap_or(NONE_U32));
            sel.lower_inst(inst, next_lir, &mut scratch_pairs)?;
            // `Op::Invoke` / `Op::InvokeIndirect` terminate `cur_blk` with `B normal_mblk`, so
            // `lower_call` already emitted their OSR cell store before that terminator.
            if !osr_headers.is_empty() && !matches!(view.op(inst), Op::Invoke | Op::InvokeIndirect) {
                let cell_off = at(sel.osr_cell_off.as_slice(), inst, NONE_U32);
                if cell_off != NONE_U32 {
                    let ty = ty_at(view, inst);
                    let sr = sel.get_val(Value(u32_of(inst).unwrap_or(0)), !is_scalar_fp(ty));
                    sel.emit_store_osr_cell(cell_off, sr, ty);
                }
            }
        }

        sel.mfunc.end_block(sel.cur_blk);
        if is_landing {
            // Pin the first non-ParallelCopy instruction of the landing block so `mopt` never
            // folds away or empties the landing pad target.
            let lp_range = sel.mfunc.block_inst_range(entry_mblk);
            for mi in lp_range {
                if sel.mfunc.ops.get(mi).is_some_and(|op| !matches!(op, MOp::ParallelCopy { .. })) {
                    with alloc = sel.mfunc.allocator() {
                        if let Some(fl) = sel.mfunc.flags.get_mut_at(mi) {
                            *fl = fl.union(MInstFlags::PINNED);
                        }
                    }
                    break;
                }
            }
        }
    }

    // 6. Emit deferred non-fallthrough `Br` edge-split blocks at the tail (no one LIR
    // instruction's code, nor are the trap blocks after them).
    sel.origin.mark(sel.mfunc.ops.len(), NONE_U32);
    let n_splits = sel.deferred_splits.len();
    let mut os = 0usize;
    let mut ps = 0usize;
    for si in 0..n_splits {
        let sp = *sel.deferred_splits.get(si)
            .ok_or_else(|| refuse(None, "missing deferred split"))?;
        sel.mfunc.begin_block(sp.split_blk);
        sel.cur_blk = sp.split_blk;
        sel.live_cmp = None;
        let oe = os.checked_add(usize::from(sp.osr_store_len))
            .filter(|&end| end <= sel.deferred_osr_stores.len())
            .ok_or_else(|| refuse(None, "invalid deferred OSR store range"))?;
        for k in os..oe {
            let st = *sel.deferred_osr_stores.get(k)
                .ok_or_else(|| refuse(None, "missing deferred OSR store"))?;
            sel.emit_store_osr_cell(st.cell_off, st.src, st.ty);
        }
        os = oe;
        if sp.copy_len != 0 {
            let end = ps.checked_add(usize::from(sp.copy_len))
                .ok_or_else(|| refuse(None, "deferred parallel copy offset overflow"))?;
            let pairs = sel.deferred_pairs.get(ps..end)
                .ok_or_else(|| refuse(None, "invalid deferred parallel copy range"))?;
            emit_parallel_copy(&mut sel.mfunc, pairs)?;
            ps = end;
        }
        if sp.emit_osr_poll {
            sel.emit_osr_poll()?;
        }
        sel.mfunc.push_inst(MOp::B { target: sp.target_blk }, MInstFlags::TERMINATOR);
        sel.mfunc.end_block(sp.split_blk);
    }

    // 7. Emit lazily created cold div-by-zero / div-overflow trap blocks at the very tail.
    for (trap, imm) in division_traps(sel.div_zero_trap_blk, sel.div_ovf_trap_blk) {
        if let Some(blk) = trap {
            sel.mfunc.begin_block(blk);
            sel.mfunc.push_inst(
                MOp::Brk { imm },
                MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP).union(MInstFlags::COLD),
            );
            sel.mfunc.end_block(blk);
        }
    }

    if sel.unwind_entries.is_empty() {
        sel.mfunc.rebuild_cfg(alloc);
    } else {
        add_unwind_cfg_edges(&mut sel.mfunc, sel.unwind_entries.as_slice(), alloc);
    }

    Ok(SelectOut {
        mfunc: sel.mfunc,
        origin: sel.origin,
        targets: sel.targets,
        relro: sel.relro,
        trap_kinds: sel.trap_kinds,
        unwind_entries: sel.unwind_entries,
        block_weights: sel.block_weights,
        incoming_stack_params: sel.incoming_stack_params,
        slot_off: sel.slot_off,
        osr_headers,
        osr_live_keys,
        osr_cell_off: sel.osr_cell_off,
        osr_poll_target: sel.osr_poll_target,
        spill_base_off,
        most_slot_align,
        has_calls: sel.has_calls,
        has_landing_blocks: sel.has_landing_blocks,
        has_dyn_alloca: sel.has_dyn_alloca,
        uses_fp: most_slot_align > 16 || sel.has_dyn_alloca,
        ret_gpr_mask,
        ret_fp_mask,
    })
    })
}

#[derive(Clone, Copy)]
enum SelectionWalk<'a> {
    /// Follow unwind edges and prune switches with known scalar scrutinees.
    Entry(&'a [Option<u64>]),
    /// Follow every ordinary edge, including all switch arms.
    Cleanup,
}

/// Mark ordinary successors of cleanups and terminate pads, but never follow
/// an invoke's exceptional edge into a catch. Return whether any pad exists.
pub(super) fn mark_cleanup_blocks(
    view: &View<'_>,
    marked: &mut [bool],
    reachable: impl Fn(usize) -> bool,
    alloc: Alloc<'_>,
) -> Result<bool, TierError> {
    let mut has_landing = false;
    let mut work = guard_scratch(cap::Vec::new(), alloc);
    for (b, mark) in marked.iter_mut().enumerate() {
        if reachable(b) {
            let block = Block(u32_of(b).ok_or(TierError::TooLarge { tier: TIER, what: "LIR block index exceeds u32" })?);
            let kind = view.block_kind(block);
            has_landing |= kind.is_landing();
            if matches!(kind, BlockKind::Cleanup | BlockKind::Terminate) {
                *mark = true;
                with alloc = alloc { work.0.push(block); }
            }
        }
    }
    mark_selection_blocks(view, marked, &mut work, SelectionWalk::Cleanup, |_| {});
    Ok(has_landing)
}

fn mark_selection_blocks(
    view: &View<'_>,
    marked: &mut [bool],
    work: &mut ScratchVecGuard<'_, Block>,
    walk: SelectionWalk<'_>,
    mut visit_block: impl FnMut(Block),
) {
    while let Some(blk) = work.0.pop() {
        visit_block(blk);
        let term = view.terminator(blk);
        let op = view.op(term);
        let mut o = view.operands(term);
        let mut visit = |next: Block| {
            if !at(marked, next.index(), true) {
                set(marked, next.index(), true);
                with alloc = work.allocator() { work.0.push(next); }
            }
        };
        if op == Op::Jump {
            visit(o.target().block);
        } else if op == Op::Br {
            o.value();
            visit(o.target().block);
            visit(o.target().block);
        } else if op == Op::Switch {
            let scrut = o.value();
            let default = o.target().block;
            let cases = o.cases(scrut);
            let constant = match walk {
                SelectionWalk::Entry(constants) if view.ty(scrut) != Ty::I128 => {
                    at(constants, scrut.index(), None)
                }
                SelectionWalk::Entry(_) | SelectionWalk::Cleanup => None,
            };
            if let Some(value) = constant {
                let masked = value & bit_mask(int_bits(view.ty(scrut)));
                let mut chosen = default;
                for (words, tgt) in cases {
                    if iconst_word_pair(words, 0) == masked {
                        chosen = tgt.block;
                        break;
                    }
                }
                visit(chosen);
            } else {
                visit(default);
                for (_, tgt) in cases {
                    visit(tgt.block);
                }
            }
        } else if matches!(op, Op::Invoke | Op::InvokeIndirect) {
            if op == Op::Invoke {
                o.reference();
            } else {
                o.value();
            }
            o.sig();
            visit(o.block());
            if matches!(walk, SelectionWalk::Entry(_)) {
                visit(o.block());
            }
        }
    }
}

/// Augments `func`'s CSR CFG (`block_succs_*` / `block_preds_*`) with exceptional `(call_blk -> lp_blk)`
/// edges derived from attached `MNoteKind::Unwind` notes so `mra` backward liveness preserves every
/// `VReg` live into an unwind landing block across `Op::Invoke` / `Op::InvokeIndirect`.
fn add_unwind_cfg_edges<'a>(
    func: &mut MFunc<'a>,
    unwind_entries: &[Option<(MBlock, blaze_code::unwind::Action)>],
    alloc: Alloc<'a>,
) {
    func.rebuild_cfg(alloc);
    let n_blocks = func.block_insts.len();
    if n_blocks == 0 || unwind_entries.is_empty() {
        return;
    }

    let n_notes = func.notes().len();
    let mut extra_edges = guard_scratch(cap::Vec::new(), alloc);
    // Each source is visited once. Stamp destinations with their latest source
    // to deduplicate ordinary and exceptional edges without rescanning either.
    let mut last_source = with alloc = alloc { scratch_vec(cap::Vec::from_elem(NONE_U32, n_blocks)) };
    for &blk in func.block_order.iter() {
        let b_idx = to_idx(blk.0);
        if b_idx >= n_blocks {
            continue;
        }
        for &succ in func.block_succs(blk) {
            set(last_source.as_mut_slice(), to_idx(succ.0), blk.0);
        }
        let range = func.block_inst_range(blk);
        for i in range {
            let mut cur_note = func.note_idx.get(i).copied().unwrap_or(NO_NOTE);
            let mut steps = 0usize;
            while cur_note != NO_NOTE && steps < n_notes {
                let Some(&note) = func.notes().get(to_idx(cur_note)) else {
                    break;
                };
                cur_note = note.next;
                steps += 1;
                let MNoteKind::Unwind { unwind_idx } = note.kind else {
                    continue;
                };
                let Some(&Some((lp_blk, _))) = unwind_entries.get(to_idx(unwind_idx)) else {
                    continue;
                };
                let di = to_idx(lp_blk.0);
                if di < n_blocks && at(last_source.as_slice(), di, NONE_U32) != blk.0 {
                    set(last_source.as_mut_slice(), di, blk.0);
                    with alloc = alloc { extra_edges.0.push((blk.0, lp_blk.0)); }
                }
            }
        }
    }

    if extra_edges.is_empty() {
        return;
    }

    let mut succ_counts = last_source;
    succ_counts.as_mut_slice().fill(0);
    let mut pred_counts = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, n_blocks)) };
    for b in 0..n_blocks {
        let Some(b_u32) = u32_of(b) else {
            return;
        };
        for &s in func.block_succs(MBlock(b_u32)) {
            let si = to_idx(s.0);
            if si < n_blocks {
                sat_inc_u32(succ_counts.as_mut_slice(), b, 1);
                sat_inc_u32(pred_counts.as_mut_slice(), si, 1);
            }
        }
    }
    for &(src, dst) in extra_edges.as_slice().iter() {
        let bi = to_idx(src);
        let di = to_idx(dst);
        if bi < n_blocks && di < n_blocks {
            sat_inc_u32(succ_counts.as_mut_slice(), bi, 1);
            sat_inc_u32(pred_counts.as_mut_slice(), di, 1);
        }
    }

    let owner = func.allocator();
    let mut succ_off = with alloc = owner { scratch_vec(cap::Vec::with_capacity(n_blocks + 1)) };
    let mut pred_off = with alloc = owner { scratch_vec(cap::Vec::with_capacity(n_blocks + 1)) };
    let mut s_total: u32 = 0;
    let mut p_total: u32 = 0;
    for b in 0..n_blocks {
        with alloc = owner {
            succ_off.0.push(s_total);
            pred_off.0.push(p_total);
        }
        s_total = s_total.saturating_add(at(succ_counts.as_slice(), b, 0));
        p_total = p_total.saturating_add(at(pred_counts.as_slice(), b, 0));
    }
    with alloc = owner {
        succ_off.0.push(s_total);
        pred_off.0.push(p_total);
    }

    let mut succ_cur = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, n_blocks)) };
    let mut pred_cur = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, n_blocks)) };
    for b in 0..n_blocks {
        set(succ_cur.as_mut_slice(), b, at(succ_off.as_slice(), b, 0));
        set(pred_cur.as_mut_slice(), b, at(pred_off.as_slice(), b, 0));
    }

    let mut succ_data = with alloc = owner { scratch_vec(cap::Vec::from_elem(MBlock(0), to_idx(s_total))) };
    let mut pred_data = with alloc = owner { scratch_vec(cap::Vec::from_elem(MBlock(0), to_idx(p_total))) };

    for b in 0..n_blocks {
        let Some(b_u32) = u32_of(b) else {
            return;
        };
        let src_blk = MBlock(b_u32);
        for &dst_blk in func.block_succs(src_blk) {
            let di = to_idx(dst_blk.0);
            if di < n_blocks {
                let sp = to_idx(at(succ_cur.as_slice(), b, 0));
                if sp < succ_data.len() {
                    set(succ_data.as_mut_slice(), sp, dst_blk);
                    sat_inc_u32(succ_cur.as_mut_slice(), b, 1);
                }
                let pp = to_idx(at(pred_cur.as_slice(), di, 0));
                if pp < pred_data.len() {
                    set(pred_data.as_mut_slice(), pp, src_blk);
                    sat_inc_u32(pred_cur.as_mut_slice(), di, 1);
                }
            }
        }
    }
    for &(src, dst) in extra_edges.as_slice().iter() {
        let bi = to_idx(src);
        let di = to_idx(dst);
        if bi < n_blocks && di < n_blocks {
            let sp = to_idx(at(succ_cur.as_slice(), bi, 0));
            if sp < succ_data.len() {
                set(succ_data.as_mut_slice(), sp, MBlock(dst));
                sat_inc_u32(succ_cur.as_mut_slice(), bi, 1);
            }
            let pp = to_idx(at(pred_cur.as_slice(), di, 0));
            if pp < pred_data.len() {
                set(pred_data.as_mut_slice(), pp, MBlock(src));
                sat_inc_u32(pred_cur.as_mut_slice(), di, 1);
            }
        }
    }

    // The guards now own and release the previous CFG buffers.
    with alloc = owner {
        blaze_own::swap_linear(&mut func.block_succs_off, &mut succ_off.0);
        blaze_own::swap_linear(&mut func.block_succs_data, &mut succ_data.0);
        blaze_own::swap_linear(&mut func.block_preds_off, &mut pred_off.0);
        blaze_own::swap_linear(&mut func.block_preds_data, &mut pred_data.0);
    }
}

// -----------------------------------------------------------------------------
// Stage 4: IPRA Call-Site Clobber Binding (post pre-RA mopt/msched)
// -----------------------------------------------------------------------------

pub(super) fn bind_call_clobbers<'a>(
    func: &MFunc<'_>,
    alloc: Alloc<'a>,
) -> Result<ScratchVecGuard<'a, (u32, CallClobbers)>, TierError> {
    let mut bound = guard_scratch(cap::Vec::new(), alloc);
    let n_notes = func.notes().len();
    for &blk in func.block_order.iter() {
        let range = func.block_inst_range(blk);
        for i in range {
            let is_call = func.flags.get(i).is_some_and(|fl| fl.contains(MInstFlags::CALL))
                || func.ops.get(i).is_some_and(|op| matches!(op, MOp::Bl | MOp::BExt | MOp::Blr { .. }));
            if is_call {
                let mut found_mask: Option<u64> = None;
                let mut cur_note = func.note_idx.get(i).copied().unwrap_or(NO_NOTE);
                let mut steps = 0usize;
                while cur_note != NO_NOTE && steps < n_notes {
                    let Some(&note) = func.notes().get(to_idx(cur_note)) else {
                        break;
                    };
                    if let MNoteKind::CallClobbers { mask } = note.kind {
                        found_mask = Some(mask);
                        break;
                    }
                    cur_note = note.next;
                    steps += 1;
                }
                let Some(mask) = found_mask else {
                    return Err(TierError::Refused {
                        tier: TIER,
                        inst: None,
                        what: "misel call instruction missing MNoteKind::CallClobbers note",
                    });
                };
                // Always reserve X16/X17 (linker veneers / GotSlot scratch) and X30 (LR).
                let clob = CallClobbers {
                    clobbered: RegSet(mask | (1u64 << 16) | (1u64 << 17) | (1u64 << 30)),
                };
                let idx_u32 = u32_of(i)
                    .ok_or(TierError::TooLarge { tier: TIER, what: "instruction count" })?;
                with alloc = alloc { bound.0.push((idx_u32, clob)); }
            }
        }
    }
    bound.as_mut_slice().sort_unstable_by_key(|&(idx, _)| idx);
    Ok(bound)
}

// -----------------------------------------------------------------------------
// Stage 5: Exact Prologue / Epilogue Lowering & Incoming Stack-Arg Patching
// -----------------------------------------------------------------------------

pub(super) struct FrameOut {
    pub(super) final_clobbers: CallClobbers,
    pub(super) layout: FrameLayout,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<FrameOut>() == 16);

#[derive(Clone, Copy)]
struct SaveEntry {
    off: u32,
    // The width already selects the register bank.
    first: u8,
    second: Option<u8>,
    size: MemSize,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<SaveEntry>() == 8);

fn save_reg(size: MemSize, number: u8) -> MReg {
    if size == MemSize::X64 { MReg::gpr(number) } else { MReg::vec(number) }
}

/// Pack each register bank in pairs with a single trailing register for an odd count.
fn layout_saves(
    entries: &mut ScratchVecGuard<'_, SaveEntry>,
    mut cursor: u32,
    gprs: &[u8],
    fps: &[u8],
    fp_size: MemSize,
) -> Result<u32, TierError> {
    for (regs, size) in [(gprs, MemSize::X64), (fps, fp_size)] {
        let step = size.byte_size();
        if size != MemSize::X64 && !regs.is_empty() {
            cursor = align_up_u32(cursor, step)
                .ok_or(TierError::TooLarge { tier: TIER, what: "stack frame" })?;
        }
        let mut remaining = regs.iter().copied();
        while let Some(r) = remaining.next() {
            let second = remaining.next();
            with alloc = entries.allocator() {
                entries.0.push(SaveEntry { first: r, second, off: cursor, size });
            }
            cursor = cursor
                .checked_add(if second.is_some() { step.saturating_mul(2) } else { step })
                .ok_or(TierError::TooLarge { tier: TIER, what: "stack frame" })?;
        }
    }
    align_up_u32(cursor, 16).ok_or(TierError::TooLarge { tier: TIER, what: "stack frame" })
}

/// `sp -= bytes` (`is_sub`) or `sp += bytes`, any `u32` ([`super::FrameOffForm`]): below 16 MiB
/// through `SP` alone, from 16 MiB through `X16` (free in a prologue and an epilogue: `IP0`
/// holds no argument and no return value).
fn push_sp_adjust(func: &mut MFunc<'_>, is_sub: bool, bytes: u32) {
    if bytes == 0 {
        return;
    }
    let mid = if matches!(super::FrameOffForm::of(bytes), super::FrameOffForm::Reg(_)) {
        MReg::p(PReg::X16)
    } else {
        MReg::SP
    };
    let (ops, len) = super::frame_off_ops(MReg::SP, MReg::SP, bytes, mid, is_sub);
    for &op in ops.iter().take(len) {
        func.push_inst(op, MInstFlags::PINNED);
    }
}

/// Emits a single `Ldr`/`Str` at `[base + off]` (`SP` or `FP`) using `X16` if `off` exceeds `BaseOff` range.
fn push_base_mem_single(
    func: &mut MFunc<'_>,
    base: MReg,
    is_load: bool,
    reg: MReg,
    off: u32,
    size: MemSize,
    extra_flags: MInstFlags,
) {
    let fl = if is_load {
        MInstFlags::MEM_READ.union(extra_flags)
    } else {
        MInstFlags::MEM_WRITE.union(extra_flags)
    };
    let addr = if let Some(off32) = fits_base_off_checked(i64::from(off), size) {
        AddrMode::BaseOff { base, off: off32 }
    } else {
        let x16 = MReg::p(PReg::X16);
        let (ops, len) = super::frame_off_ops(x16, base, off, x16, false);
        for &op in ops.iter().take(len) {
            func.push_inst(op, extra_flags);
        }
        AddrMode::BaseOff { base: x16, off: 0 }
    };
    let op = if is_load {
        MOp::Ldr { dst: reg, addr, size, signed: false }
    } else {
        MOp::Str { src: reg, addr, size }
    };
    func.push_inst(op, fl);
}

fn push_stack_probe(func: &mut MFunc<'_>) {
    func.push_inst(
        MOp::Str {
            src: MReg::XZR,
            addr: AddrMode::BaseOff { base: MReg::SP, off: 0 },
            size: MemSize::X64,
        },
        MInstFlags::MEM_WRITE.union(MInstFlags::PINNED),
    );
}

fn push_page_sub(func: &mut MFunc<'_>, reg: MReg) {
    func.push_inst(
        MOp::SubImm { dst: reg, rn: reg, imm12: 1, shift12: true, wide: true, sets_flags: false },
        MInstFlags::PINNED,
    );
}

/// Emits `sub sp, sp, #bytes` with inline 4 KiB stack-guard probing whenever `total_drop > PROBE_STEP`.
/// Returns the active entry block (identical to `cur_blk` unless a multi-page probe loop block was added).
fn push_sp_sub_probed(
    func: &mut MFunc<'_>,
    cur_blk: MBlock,
    bytes: u32,
    total_drop: u32,
) -> MBlock {
    if bytes == 0 {
        return cur_blk;
    }
    if total_drop <= PROBE_STEP {
        push_sp_adjust(func, true, bytes);
        return cur_blk;
    }
    let pages = bytes / PROBE_STEP;
    let rem = bytes % PROBE_STEP;
    let active_blk = if pages <= 16 {
        for _ in 0..pages {
            push_page_sub(func, MReg::SP);
            push_stack_probe(func);
        }
        cur_blk
    } else {
        // Large frame (> 64 KiB): emit a compact 6-instruction `X17` probe loop block.
        let probe_blk = func.new_block(false);
        let cont_blk = func.new_block(false);
        let page_bytes = u64::from(pages).saturating_mul(u64::from(PROBE_STEP));
        func.push_inst(
            MOp::MovImm { dst: MReg::p(PReg::X17), imm: page_bytes, wide: true },
            MInstFlags::PINNED,
        );
        func.push_inst(
            MOp::B { target: probe_blk },
            MInstFlags::TERMINATOR.union(MInstFlags::PINNED),
        );
        func.end_block(cur_blk);

        func.begin_block(probe_blk);
        push_page_sub(func, MReg::SP);
        push_stack_probe(func);
        push_page_sub(func, MReg::p(PReg::X17));
        func.push_inst(
            MOp::Cbnz { rt: MReg::p(PReg::X17), target: probe_blk, wide: true },
            MInstFlags::TERMINATOR.union(MInstFlags::PINNED),
        );
        func.push_inst(
            MOp::B { target: cont_blk },
            MInstFlags::TERMINATOR.union(MInstFlags::PINNED),
        );
        func.end_block(probe_blk);

        func.begin_block(cont_blk);
        cont_blk
    };
    if rem > 0 {
        push_sp_adjust(func, true, rem);
        push_stack_probe(func);
    }
    active_blk
}

#[inline]
fn fits_pair_off(off: u32, size: MemSize) -> Option<i16> {
    let bytes = size.byte_size();
    if off % bytes != 0 {
        return None;
    }
    let scaled = off / bytes;
    if scaled <= 63 {
        i16::try_from(off).ok()
    } else {
        None
    }
}

/// A fixed SP offset leaves SP unchanged. Canonical unwind pairs instead
/// pre-decrement on save and post-increment on restore, always by 16 bytes.
fn push_frame_pair(
    func: &mut MFunc<'_>,
    first: MReg,
    second: MReg,
    size: MemSize,
    fixed_off: Option<i16>,
    restore: bool,
) {
    let (op, flags) = if restore {
        (MOp::Ldp {
            dst0: first, dst1: second, base: MReg::SP, off: fixed_off.unwrap_or(16),
            size, post_idx: fixed_off.is_none(), pre_idx: false,
        }, MInstFlags::MEM_READ)
    } else {
        (MOp::Stp {
            src0: first, src1: second, base: MReg::SP, off: fixed_off.unwrap_or(-16),
            size, post_idx: false, pre_idx: fixed_off.is_none(),
        }, MInstFlags::MEM_WRITE)
    };
    func.push_inst(op, flags.union(MInstFlags::PINNED));
}

fn emit_save_entries(func: &mut MFunc<'_>, entries: &[SaveEntry], restore: bool) {
    for &SaveEntry { first, second, off, size } in entries {
        let first = save_reg(size, first);
        let second = second.map(|n| save_reg(size, n));
        if let (Some(r), Some(offset)) = (second, fits_pair_off(off, size)) {
            push_frame_pair(func, first, r, size, Some(offset), restore);
            continue;
        }
        push_base_mem_single(func, MReg::SP, restore, first, off, size, MInstFlags::PINNED);
        if let Some(r) = second {
            let next = off.saturating_add(size.byte_size());
            push_base_mem_single(func, MReg::SP, restore, r, next, size, MInstFlags::PINNED);
        }
    }
}

fn unwind_pairs(pairs: &[(u8, u8)], saved: u32) -> (u8, u32) {
    let mut selected = 0u8;
    let mut regs = 0u32;
    for (k, &(lo, hi)) in pairs.iter().enumerate() {
        let bits = (1u32 << u32::from(lo)) | (1u32 << u32::from(hi));
        if saved & bits != 0 {
            selected |= 1u8 << u8::try_from(k).unwrap_or(0);
            regs |= bits;
        }
    }
    (selected, regs)
}

fn emit_unwind_pairs(func: &mut MFunc<'_>, frame: &blaze_code::unwind::Frame, restore: bool) {
    let fp = MReg::p(PReg::FP);
    let lr = MReg::p(PReg::LR);
    if !restore {
        push_frame_pair(func, fp, lr, MemSize::X64, None, false);
        func.push_inst(
            MOp::AddImm { dst: fp, rn: MReg::SP, imm12: 0, shift12: false, wide: true, sets_flags: false },
            MInstFlags::PINNED,
        );
    }
    let x_regs: &[(u8, u8)] = &a64_abi::UNWIND_X_PAIRS;
    let d_regs: &[(u8, u8)] = &a64_abi::UNWIND_D_PAIRS;
    let x = (frame.x_pairs, x_regs, MemSize::X64);
    let d = (frame.d_pairs, d_regs, MemSize::D64);
    let banks = if restore { [d, x] } else { [x, d] };
    for (mask, pairs, size) in banks {
        let mut emit = |k: usize, lo: u8, hi: u8| {
            if mask & (1u8 << u8::try_from(k).unwrap_or(0)) != 0 {
                push_frame_pair(func, save_reg(size, hi), save_reg(size, lo), size, None, restore);
            }
        };
        if restore {
            for (k, &(lo, hi)) in pairs.iter().enumerate().rev() {
                emit(k, lo, hi);
            }
        } else {
            for (k, &(lo, hi)) in pairs.iter().enumerate() {
                emit(k, lo, hi);
            }
        }
    }
    if restore {
        push_frame_pair(func, fp, lr, MemSize::X64, None, true);
    }
}

fn is_frame_exit(op: MOp, flags: MInstFlags) -> bool {
    matches!(op, MOp::Ret | MOp::BExt)
        || (matches!(op, MOp::Br { .. }) && flags.contains(MInstFlags::CALL))
}

/// Inserts exact callee-saved `Stp`/`Ldp` + `SP` prologue/epilogue and patches incoming stack-arg
/// loads to `[SP, #frame_size + caller_off]`, preserving every attached `MNote` chain.
#[expect(clippy::too_many_arguments, reason = "explicit AAPCS64 frame/prologue parameters shared by misel and direct_isel")]
pub(super) fn insert_prologue_epilogue<'a>(
    func: &mut MFunc<'a>,
    mra_out: &MRaOut,
    spill_base_off: u32,
    most_slot_align: u32,
    has_calls: bool,
    has_osr_loops: bool,
    has_dyn_alloca: bool,
    preserve_all_cold: bool,
    ret_gpr_mask: u32,
    ret_fp_mask: u32,
    incoming_stack_params: &[IncomingStackParam],
    alloc: Alloc<'a>,
) -> Result<FrameOut, TierError> {
    let needs_dynamic_align = most_slot_align > 16;
    let fp_anchored_sp = needs_dynamic_align || has_dyn_alloca;
    // 1. Collect registers to save/restore.
    let mut gprs_to_save = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(30)) };
    let mut fps_to_save = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(32)) };
    let mut saved_gpr_mask: u32 = 0;
    let mut saved_fp_mask: u32 = 0;

    if preserve_all_cold {
        let touched_gprs = trunc_u32(mra_out.clobbers.clobbered.0);
        let touched_fps = trunc_u32(mra_out.clobbers.clobbered.0 >> 32);
        for r in 0u8..=28u8 {
            if matches!(r, 16 | 17 | 18) {
                continue;
            }
            let bit = 1u32 << u32::from(r);
            if (touched_gprs & bit) != 0 && (ret_gpr_mask & bit) == 0 {
                with alloc = alloc { gprs_to_save.0.push(r); }
                saved_gpr_mask |= bit;
            }
        }
        if !has_calls {
            if (touched_gprs & (1u32 << 29)) != 0 {
                with alloc = alloc { gprs_to_save.0.push(29); }
                saved_gpr_mask |= 1u32 << 29;
            }
            if (touched_gprs & (1u32 << 30)) != 0 {
                with alloc = alloc { gprs_to_save.0.push(30); }
                saved_gpr_mask |= 1u32 << 30;
            }
        }
        for v in 0u8..=31u8 {
            let bit = 1u32 << u32::from(v);
            if (touched_fps & bit) != 0 && (ret_fp_mask & bit) == 0 {
                with alloc = alloc { fps_to_save.0.push(v); }
                saved_fp_mask |= bit;
            }
        }
    } else {
        for &r in &a64_abi::CALLEE_SAVED_GPRS {
            let bit = 1u32 << u32::from(r);
            if (mra_out.used_callee_saved_gprs & bit) != 0 {
                with alloc = alloc { gprs_to_save.0.push(r); }
                saved_gpr_mask |= bit;
            }
        }
        if !has_calls {
            for r in [29u8, 30u8] {
                let bit = 1u32 << u32::from(r);
                if (mra_out.used_callee_saved_gprs & bit) != 0 {
                    with alloc = alloc { gprs_to_save.0.push(r); }
                    saved_gpr_mask |= bit;
                }
            }
        }
        for &v in &a64_abi::CALLEE_SAVED_FPS {
            let bit = 1u32 << u32::from(v);
            if (mra_out.used_callee_saved_fps & bit) != 0 {
                with alloc = alloc { fps_to_save.0.push(v); }
                saved_fp_mask |= bit;
            }
        }
    }

    // 2. Lay out save area above `[0 .. spill_base_off + mra_out.spill_bytes)`.
    let saved_base = spill_base_off
        .checked_add(mra_out.spill_bytes)
        .ok_or(TierError::TooLarge { tier: TIER, what: "stack frame" })?;
    // Leaf saves are individual. Canonical unwind frames use whole pairs below.
    let mut save_entries = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(32)) };
    let fp_lr_bits = (1u32 << 29) | (1u32 << 30);
    let saved_mask = |gprs: u32, fps: u32| u64::from(gprs) | (u64::from(fps) << 32);

    // For calling functions (`has_calls`), over-aligned frames (`most_slot_align > 16`),
    // dynamic-alloca frames (`has_dyn_alloca`), or OSR-polled fast-tier functions (`has_osr_loops`,
    // which `poll.rs::loop_exit` unwinds through the canonical FP-anchored frame record!), emit
    // the canonical ARM64 compact-unwind frame:
    // `stp x29, x30, [sp, #-16]!`; `add x29, sp, #0`; `stp x(20+2k), x(19+2k), [sp, #-16]!`;
    // `stp d(9+2k), d(8+2k), [sp, #-16]!`; `sub sp, sp, #local_and_cold_bytes`.
    let (layout, local_bytes, saved) = if has_calls || fp_anchored_sp || has_osr_loops {
        if has_dyn_alloca {
            saved_gpr_mask |= 1u32 << 28;
        }
        let (x_pairs, x_regs) = unwind_pairs(&a64_abi::UNWIND_X_PAIRS, saved_gpr_mask);
        let (d_pairs, d_regs) = unwind_pairs(
            &a64_abi::UNWIND_D_PAIRS,
            if preserve_all_cold { 0 } else { saved_fp_mask },
        );
        let mut canonical_saved_gpr_mask = fp_lr_bits | x_regs;
        let local_bytes = if preserve_all_cold {
            let mut extra_gprs = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(gprs_to_save.len())) };
            for &r in gprs_to_save.as_slice().iter() {
                if (canonical_saved_gpr_mask & (1u32 << u32::from(r))) == 0 {
                    with alloc = alloc { extra_gprs.0.push(r); }
                    canonical_saved_gpr_mask |= 1u32 << u32::from(r);
                }
            }
            layout_saves(&mut save_entries, saved_base, extra_gprs.as_slice(), fps_to_save.as_slice(), MemSize::Q128)?
        } else {
            align_up_u32(saved_base, 16)
                .ok_or(TierError::TooLarge { tier: TIER, what: "stack frame" })?
        };
        let saved = saved_mask(canonical_saved_gpr_mask, if preserve_all_cold { saved_fp_mask } else { d_regs });
        let frame = blaze_code::unwind::Frame { x_pairs, d_pairs };
        let layout = FrameLayout::framed(frame, local_bytes, most_slot_align.saturating_sub(16))?;
        (layout, local_bytes, saved)
    } else {
        let fp_save_size = if preserve_all_cold { MemSize::Q128 } else { MemSize::D64 };
        let local_bytes = layout_saves(&mut save_entries, saved_base, gprs_to_save.as_slice(), fps_to_save.as_slice(), fp_save_size)?;
        if local_bytes == 0 && incoming_stack_params.is_empty() {
            return Ok(FrameOut { layout: FrameLayout::frameless(), final_clobbers: mra_out.clobbers });
        }
        (FrameLayout::leaf(local_bytes), local_bytes, saved_mask(saved_gpr_mask, saved_fp_mask))
    };
    let total_drop = layout.stack_drop().bytes();
    let saved_below_fp = u16::try_from(layout.saved_below_fp())
        .map_err(|_| TierError::TooLarge { tier: TIER, what: "saved register area" })?;

    // Leaf and unwind frames use the same entry placeholders and tail-call exits.
    let exit_count = func.ops.iter().enumerate()
        .filter(|&(i, op)| is_frame_exit(*op, at(&func.flags, i, MInstFlags::NONE)))
        .count();
    let per_exit_insts = to_idx(layout.pair_count())
        .saturating_add(save_entries.len().saturating_mul(4))
        .saturating_add(6);
    let extra_insts = per_exit_insts
        .saturating_mul(exit_count.saturating_add(1))
        .saturating_add(incoming_stack_params.len().saturating_mul(4))
        .saturating_add(64);
    let mut framed = MFunc::with_rebuild_capacity(func, false, extra_insts, 4, alloc);
    // Preserve every `MNote` node verbatim so `note_idx` links stay 100% intact!
    for &note in func.notes().iter() {
        framed.push_note(note);
    }
    for &align in func.block_align16.iter() {
        framed.new_block(align);
    }

    // RA never sees frame code. Count definitions in just the inserted ranges,
    // including scratch registers for probes, alignment and large offsets.
    let mut writes = mra_out.clobbers.clobbered.0;
    let mut record_frame_writes = |out: &MFunc<'_>, start: usize| {
        for op in out.ops.iter().skip(start) {
            let (_, defs) = super::mra::explicit_phys_masks(op, &out.copy_pairs);
            writes |= defs;
        }
    };
    let mut patched_stack_params = 0usize;
    for (ord_pos, &blk) in func.block_order.iter().enumerate() {
        framed.begin_block(blk);
        let mut active_blk = blk;

        if ord_pos == 0 {
            let start = framed.ops.len();
            // A caller may leave up to 4080 bytes untouched below its last probe.
            // A leaf without the FP/LR push must touch its first 16 bytes too.
            let remaining = if let Some(frame) = &layout.unwind_frame() {
                emit_unwind_pairs(&mut framed, frame, false);
                local_bytes
            } else if local_bytes > 16 {
                push_frame_pair(&mut framed, MReg::XZR, MReg::XZR, MemSize::X64, None, false);
                local_bytes - 16
            } else {
                local_bytes
            };
            active_blk = push_sp_sub_probed(&mut framed, active_blk, remaining, total_drop);
            if needs_dynamic_align {
                let align_mask = !(u64::from(most_slot_align) - 1);
                framed.push_inst(
                    MOp::MovSp { dst: MReg::p(PReg::X16), src: MReg::SP },
                    MInstFlags::PINNED,
                );
                framed.push_inst(
                    MOp::LogicalImm {
                        dst: MReg::SP,
                        rn: MReg::p(PReg::X16),
                        imm: align_mask,
                        kind: LogicalKind::And,
                        wide: true,
                    },
                    MInstFlags::PINNED,
                );
                if total_drop > PROBE_STEP || has_dyn_alloca {
                    // Rounding may leave SP unchanged. A zero-sized aligned
                    // local can then share this address with a saved pair.
                    push_base_mem_single(
                        &mut framed, MReg::SP, true, MReg::XZR, 0, MemSize::X64, MInstFlags::PINNED,
                    );
                }
            }
            if has_dyn_alloca {
                // A dynamic allocation can immediately descend a whole page.
                // Large frames already touched the bottom in the probing path.
                if total_drop <= PROBE_STEP && local_bytes != 0 && !needs_dynamic_align {
                    push_stack_probe(&mut framed);
                }
                framed.push_inst(
                    MOp::MovSp { dst: MReg::p(PReg::X28), src: MReg::SP },
                    MInstFlags::PINNED,
                );
            }
            emit_save_entries(&mut framed, save_entries.as_slice(), false);
            record_frame_writes(&framed, start);
        }

        let range = func.block_inst_range(blk);
        for i in range {
            let &op = func.ops.get(i).ok_or_else(|| refuse(None, "missing frame instruction"))?;
            let &fl = func.flags.get(i).ok_or_else(|| refuse(None, "missing frame instruction flags"))?;

            // Patch incoming stacked-parameter placeholder loads in entry block.
            if let MOp::Ldr {
                dst,
                addr: AddrMode::BaseOff { base: MReg::SP, off: 0 },
                size,
                signed: false,
            } = op {
                let param = incoming_stack_params.get(patched_stack_params).filter(|p| {
                    ord_pos == 0 && MInstFlags::contains(fl, MInstFlags::PINNED) && p.size == size
                });
                if let Some(p) = param {
                    let (base, bias) = if fp_anchored_sp { (MReg::p(PReg::FP), 16u32) } else { (MReg::SP, total_drop) };
                    let off = bias.checked_add(p.caller_off)
                        .ok_or(TierError::TooLarge { tier: TIER, what: "incoming stack param offset" })?;
                    let start = framed.ops.len();
                    push_base_mem_single(&mut framed, base, true, dst, off, size, MInstFlags::NONE);
                    record_frame_writes(&framed, start);
                    patched_stack_params += 1;
                    continue;
                }
            }

            if is_frame_exit(op, fl) {
                let start = framed.ops.len();
                if has_dyn_alloca {
                    framed.push_inst(
                        MOp::MovSp { dst: MReg::SP, src: MReg::p(PReg::X28) },
                        MInstFlags::PINNED,
                    );
                }
                emit_save_entries(&mut framed, save_entries.as_slice(), true);
                if fp_anchored_sp {
                    if saved_below_fp == 0 {
                        framed.push_inst(
                            MOp::MovSp { dst: MReg::SP, src: MReg::p(PReg::FP) },
                            MInstFlags::PINNED,
                        );
                    } else {
                        framed.push_inst(
                            MOp::SubImm {
                                dst: MReg::SP,
                                rn: MReg::p(PReg::FP),
                                imm12: saved_below_fp,
                                shift12: false,
                                wide: true,
                                sets_flags: false,
                            },
                            MInstFlags::PINNED,
                        );
                    }
                } else if local_bytes > 0 {
                    push_sp_adjust(&mut framed, false, local_bytes);
                }
                if let Some(frame) = &layout.unwind_frame() {
                    emit_unwind_pairs(&mut framed, frame, true);
                }
                record_frame_writes(&framed, start);
            }

            framed.copy_inst_from(func, i).ok_or_else(|| {
                if framed.ops.len() >= to_idx(NONE_U32) {
                    TierError::TooLarge { tier: TIER, what: "framed instruction ID exceeds encoding limits" }
                } else {
                    refuse(None, "missing frame instruction metadata")
                }
            })?;
        }

        framed.end_block(active_blk);
    }

    framed.rebuild_cfg(alloc);
    *func = framed;

    let final_clobbers = CallClobbers { clobbered: RegSet(writes & !saved) };
    Ok(FrameOut { layout, final_clobbers })
}

// -----------------------------------------------------------------------------
// Stage 5.5: Lean-4-Verified AArch64 SFI + Spectre + Fuel Lowering Pass
// -----------------------------------------------------------------------------

#[inline]
fn push_sfi_raw_barrier(out: &mut MFunc<'_>, word: u32) {
    out.push_inst(
        MOp::RawWord {
            word,
            defs_gpr: 0,
            uses_gpr: 0,
            defs_fp: 0,
            uses_fp: 0,
            writes_flags: false,
            reads_flags: false,
            is_mem_barrier: true,
        },
        MInstFlags::PINNED,
    );
}

/// Emits 1..=4 strictly 64-bit `MOVZ`/`MOVK` raw words (never `MOVN` or `ORR #imm`) into `rd`,
/// staying 100% inside Lean 4's verified `Armv8Isa.decode` subset.
fn push_sfi_mov_imm64(out: &mut MFunc<'_>, writes: &mut RegSet, rd: u8, imm: u64) {
    if matches!(rd, 16 | 17) {
        *writes = writes.with(Reg(rd));
    }
    let rd_u32 = u32::from(rd & 31);
    let defs_gpr = if rd < 31 { 1u32 << rd_u32 } else { 0 };
    let mut emitted_first = false;
    for hw in 0u32..4u32 {
        let shift = hw * 16;
        let chunk = u32::try_from((imm >> shift) & 0xffff).unwrap_or(0);
        if chunk != 0 || (hw == 3 && !emitted_first) {
            let word = if !emitted_first {
                emitted_first = true;
                enc::movz(rd_u32, chunk, hw)
            } else {
                enc::movk(rd_u32, chunk, hw)
            };
            out.push_inst(
                MOp::RawWord {
                    word,
                    defs_gpr,
                    uses_gpr: 0,
                    defs_fp: 0,
                    uses_fp: 0,
                    writes_flags: false,
                    reads_flags: false,
                    is_mem_barrier: false,
                },
                MInstFlags::PINNED,
            );
        }
    }
}

#[inline]
const fn sfi_preg_gpr_num(p: PReg) -> u8 {
    match p {
        PReg::Gpr(r) => r,
        PReg::Xzr | PReg::Sp => 31,
        PReg::V(_) | PReg::Nzcv => 17,
    }
}

#[inline]
fn sfi_mreg_uses_preg(r: MReg, p: PReg) -> bool {
    matches!(r, MReg::P(x) if x == p)
}

#[inline]
fn sfi_addr_uses_preg(addr: AddrMode, p: PReg) -> bool {
    match addr {
        AddrMode::BaseOff { base, .. } | AddrMode::PostIdx { base, .. } | AddrMode::PreIdx { base, .. } => {
            sfi_mreg_uses_preg(base, p)
        }
        AddrMode::ScaledIdx { base, idx, .. } | AddrMode::UxtwIdx { base, idx, .. } => {
            sfi_mreg_uses_preg(base, p) || sfi_mreg_uses_preg(idx, p)
        }
    }
}

fn sfi_logical(dst: MReg, rn: MReg, rm: MReg, kind: LogicalKind) -> MOp {
    MOp::LogicalReg { dst, rn, rm, shift: None, invert_rm: false, kind, wide: true }
}

fn push_sfi_add(out: &mut MFunc<'_>, dst: MReg, rn: MReg, rm: MReg) {
    out.push_inst(
        MOp::AddReg { dst, rn, rm, shift: None, wide: true, sets_flags: false },
        MInstFlags::PINNED,
    );
}

/// Emits SFI tenant addressing according to `sfi.spectre_mode`:
/// - `SpectreMitigationMode::Uxtw4GiB`: LFI-style zero-mask `[x26, wN, uxtw]` (`S = 0`,
///   `option = 0b010`) with zero preceding `and` instruction and zero 4-word SLH sequence.
/// - `SpectreMitigationMode::AndMaskPht`: Monocle dataflow `and scratch, <addr>, x25` returning
///   `[x26, scratch]` (`shift: 0`) without the 4-word SLH sequence.
/// - `SpectreMitigationMode::CselSlh`: `and scratch, <addr>, x25` + the exact Lean-4 4-word
///   Spectre v1 SLH bounds guard (`cmp scratch, x24; b.hs trap_blk; csel scratch, scratch, xzr, lo;
///   csdb`), returning `[x26, scratch]` (`shift: 0`).
fn emit_sfi_tenant_addr(
    out: &mut MFunc<'_>,
    writes: &mut RegSet,
    active_blk: &mut MBlock,
    sfi: super::SfiEmitConfig,
    addr: AddrMode,
    scratch: PReg,
    trap_blk: Option<MBlock>,
) -> AddrMode {
    let start = out.ops.len();
    let sc = MReg::p(scratch);
    let mask_reg = MReg::gpr(sfi.slice_mask_reg);
    let base_reg = MReg::gpr(sfi.slice_base_reg);

    let uxtw = matches!(sfi.spectre_mode, crate::aarch64_spectre::SpectreMitigationMode::Uxtw4GiB);
    let direct_idx = |reg: MReg| {
        reg == MReg::XZR
            || matches!(reg, MReg::P(PReg::Gpr(n)) if !matches!(n, 23..=27 | 30) && n != sfi.slice_base_reg)
    };
    let scratch_num = sfi_preg_gpr_num(scratch);
    // Pre/post-indexed operands use the unadjusted base for the tenant index.
    let index = match addr {
        AddrMode::BaseOff { base, .. } | AddrMode::PreIdx { base, .. } | AddrMode::PostIdx { base, .. } => {
            let off = if let AddrMode::BaseOff { off: delta, .. } = addr { delta } else { 0 };
            let rn = if uxtw && base == base_reg { MReg::XZR } else { base };
            if off == 0 && (!uxtw || direct_idx(rn)) {
                rn
            } else if rn == MReg::XZR {
                // ADD/SUB immediate interpret register 31 as SP, never as zero.
                push_sfi_mov_imm64(out, writes, scratch_num, i64::from(off).cast_unsigned());
                sc
            } else if matches!(off, 0..=4095) {
                let imm12 = u16::try_from(off).unwrap_or(0);
                out.push_inst(
                    MOp::AddImm { dst: sc, rn, imm12, shift12: false, wide: true, sets_flags: false },
                    MInstFlags::PINNED,
                );
                sc
            } else if matches!(off, -4095..=-1) {
                let imm12 = u16::try_from(-off).unwrap_or(0);
                out.push_inst(
                    MOp::SubImm { dst: sc, rn, imm12, shift12: false, wide: true, sets_flags: false },
                    MInstFlags::PINNED,
                );
                sc
            } else {
                push_sfi_mov_imm64(out, writes, scratch_num, i64::from(off).cast_unsigned());
                push_sfi_add(out, sc, rn, sc);
                sc
            }
        }
        AddrMode::ScaledIdx { base, idx, shift: 0 } => {
            if base == base_reg && (!uxtw || direct_idx(idx)) {
                idx
            } else {
                let rn = if base == base_reg { MReg::XZR } else { base };
                push_sfi_add(out, sc, rn, idx);
                sc
            }
        }
        AddrMode::ScaledIdx { base, idx, shift } => {
            push_sfi_mov_imm64(out, writes, scratch_num, u64::from(shift));
            out.push_inst(
                MOp::ShiftVar { dst: sc, rn: idx, rm: sc, kind: ShiftKind::Lsl, wide: true },
                MInstFlags::PINNED,
            );
            // Masked addressing includes the slice base before masking a shifted index.
            if !uxtw || base != base_reg {
                push_sfi_add(out, sc, base, sc);
            }
            sc
        }
        AddrMode::UxtwIdx { base, idx, shift } => {
            if uxtw && shift == 0 && base == base_reg && direct_idx(idx) {
                idx
            } else {
                push_sfi_mov_imm64(out, writes, scratch_num, 0xffff_ffff);
                out.push_inst(sfi_logical(sc, idx, sc, LogicalKind::And), MInstFlags::PINNED);
                for _ in 0..shift {
                    push_sfi_add(out, sc, sc, sc);
                }
                if base != base_reg {
                    push_sfi_add(out, sc, base, sc);
                }
                sc
            }
        }
    };
    // A direct UXTW index needs no scratch write.
    if !uxtw || out.ops.len() != start {
        *writes = writes.with(Reg(scratch_num));
    }
    if uxtw {
        return AddrMode::UxtwIdx { base: base_reg, idx: index, shift: 0 };
    }
    out.push_inst(sfi_logical(sc, index, mask_reg, LogicalKind::And), MInstFlags::PINNED);

    if let (true, Some(tblk)) = (sfi.uses_slh_mem_guard(), trap_blk) {
        // Lean-4 verified 4-word Spectre v1 SLH bounds guard:
        // `cmp scratch, x24; b.hs trap_blk; csel scratch, scratch, xzr, lo; csdb`
        out.push_inst(
            MOp::CmpReg {
                rn: sc,
                rm: MReg::gpr(sfi.slice_len_reg),
                shift: None,
                wide: true,
            },
            MInstFlags::PINNED,
        );
        out.push_inst(
            MOp::BCond { cond: MCond::Hs, target: tblk },
            MInstFlags::TERMINATOR.union(MInstFlags::PINNED),
        );
        // Split cleanly into an immediate fallthrough block (`align16 = false`, 0 padding words)
        // so `mverify` sees `b.hs` as block terminator while `csel; csdb; ldr/str` stay bit-adjacent.
        out.end_block(*active_blk);
        let cont = out.new_block(false);
        out.begin_block(cont);
        *active_blk = cont;
        out.push_inst(
            MOp::Csel {
                dst: sc,
                rn: sc,
                rm: MReg::XZR,
                cond: MCond::Lo,
                wide: true,
            },
            MInstFlags::PINNED,
        );
        push_sfi_raw_barrier(out, crate::aarch64_spectre::CSDB);
    }

    AddrMode::ScaledIdx { base: base_reg, idx: sc, shift: 0 }
}

fn push_sfi_barriers(out: &mut MFunc<'_>, bytes: &[u8]) {
    for chunk in bytes.chunks_exact(4) {
        if let &[a, b, c, d] = chunk {
            push_sfi_raw_barrier(out, u32::from_le_bytes([a, b, c, d]));
        }
    }
}

fn sfi_shifted_operand(out: &mut MFunc<'_>, writes: &mut RegSet, rm: MReg, shift: Option<MShift>) -> MReg {
    let Some(sh) = shift else { return rm };
    let kind = match sh {
        MShift::Lsl(_) => ShiftKind::Lsl,
        MShift::Lsr(_) => ShiftKind::Lsr,
        MShift::Asr(_) => ShiftKind::Asr,
    };
    let tmp = MReg::p(PReg::X17);
    push_sfi_mov_imm64(out, writes, 17, u64::from(sh.amount()));
    out.push_inst(MOp::ShiftVar { dst: tmp, rn: rm, rm: tmp, kind, wide: true }, MInstFlags::PINNED);
    tmp
}

/// ANDS and TST both set flags by comparing the masked result against zero.
fn push_sfi_test(out: &mut MFunc<'_>, writes: &mut RegSet, dst: MReg, rn: MReg, rm: MReg) {
    *writes = writes.with(Reg(17));
    let tmp = MReg::p(PReg::X17);
    out.push_inst(sfi_logical(tmp, rn, rm, LogicalKind::And), MInstFlags::PINNED);
    if dst != MReg::XZR {
        out.push_inst(MOp::Mov { dst, src: tmp, wide: true }, MInstFlags::PINNED);
    }
    out.push_inst(MOp::CmpImm { rn: tmp, imm12: 0, shift12: false, wide: true }, MInstFlags::PINNED);
}

fn push_sfi_fuel_guard(out: &mut MFunc<'_>, fuel: MReg, weight: u16, trap: MBlock) {
    out.push_inst(
        MOp::SubImm { dst: fuel, rn: fuel, imm12: weight, shift12: false, wide: true, sets_flags: true },
        MInstFlags::PINNED,
    );
    out.push_inst(
        MOp::BCond { cond: MCond::Le, target: trap },
        MInstFlags::TERMINATOR.union(MInstFlags::PINNED),
    );
}

/// Post-RA Lean-4 SFI hardening pass over a physical [`MFunc`]:
/// 1. Prepends `aarch64_spectre::emit_tenant_entry_barrier` (`BTI c` + `MSR SSBS #0` + `SB`) at
///    word 0 of entry block, and `emit_tenant_exit_barrier` (`MSR SSBS #1` + `SB`) before `Ret`.
/// 2. Preserves stack `[sp, #imm]` accesses and verified `ldr x16, [x23, #imm]; blr x16` hostcall
///    trampolines; hardens EVERY other `Ldr`/`Str` with SFI masking (`and x17, ..., x25`) +
///    Spectre v1 SLH (`cmp x17, x24; b.hs trap; csel x17, x17, xzr, lo; csdb`) + `[x26, x17]`.
/// 3. Normalizes instructions (`MovImm`, `LogicalImm`, `Csinc`/`Csinv`/`Csneg`, `Tbz`/`Tbnz`,
///    `TstImm`/`TstReg`, `Ubfm` shifts, shifted ALU, 32-bit `W` ALU) into Lean 4's verified
///    64-bit `Armv8Isa.decode` subset.
/// 4. The default SFI ABI meters backward branches with signed `b.le` guards and conditional
///    backedge trampolines. Instruction-metered SFI adds unsigned guards after final encoding,
///    where each hardened block's actual instruction count is known.
///
/// Return all scratch and fuel registers written by SFI after register allocation.
fn lower_sfi_mfunc<'a>(
    func: &mut MFunc<'a>,
    sfi: super::SfiEmitConfig,
    #[cfg(feature = "sfi")] metering: &mut Option<super::sfi_meter::Metering>,
    alloc: Alloc<'a>,
) -> Result<RegSet, TierError> {
    #[cfg(not(feature = "sfi"))]
    if sfi.instruction_metering {
        return Err(TierError::Refused {
            tier: TIER,
            inst: None,
            what: "SFI instruction metering requires the `sfi` feature",
        });
    }
    #[cfg(feature = "sfi")]
    let metered_policy = if sfi.instruction_metering {
        Some(super::sfi_meter::verify_policy(sfi)?)
    } else {
        None
    };
    let n_blocks = func.block_insts.len();
    let mut ord_pos = with alloc = alloc { scratch_vec(cap::Vec::from_elem(u32::MAX, n_blocks)) };
    for (pos, &blk) in func.block_order.iter().enumerate() {
        if let Some(slot) = ord_pos.as_mut_slice().get_mut(to_idx(blk.0)) {
            *slot = u32_of(pos).unwrap_or(u32::MAX);
        }
    }

    let is_backedge = |target: MBlock, pos: u32| {
        !sfi.instruction_metering && ord_pos.as_slice().get(to_idx(target.0)).copied().unwrap_or(u32::MAX) <= pos
    };
    let is_sp_stack_addr = |addr: AddrMode, size: MemSize| {
        matches!(addr, AddrMode::BaseOff { base: MReg::SP, off } if off >= 0
            && ((size == MemSize::X64 && off % 8 == 0 && off / 8 <= 4095)
                || (size == MemSize::B8 && off <= 4095)))
    };

    let is_hostcall_ldr = |op: MOp, next_op: Option<MOp>| -> bool {
        matches!(
            (op, next_op),
            (
                MOp::Ldr {
                    dst: MReg::P(PReg::X16),
                    addr: AddrMode::BaseOff { base: MReg::P(PReg::Gpr(b)), off },
                    size: MemSize::X64,
                    signed: false,
                },
                Some(MOp::Blr { target: MReg::P(PReg::X16) }),
            ) if b == sfi.hostcall_reg && off >= 0 && (off % 8) == 0 && (off / 8) <= 4095
        )
    };

    // Pre-scan to determine whether the shared cold trap block is needed.
    let mut need_trap_blk = false;
    let fuel = Reg(sfi.fuel_reg);
    let mut writes = if sfi.instruction_metering { RegSet::EMPTY.with(fuel) } else { RegSet::EMPTY };
    let mut extra_sfi_insts = 64usize;
    let mut extra_sfi_blocks = 4usize;
    let mut pending_backedge_cap = 0usize;
    for (pos, &blk) in func.block_order.iter().enumerate() {
        let cur_p = u32_of(pos).unwrap_or(u32::MAX);
        let range = func.block_inst_range(blk);
        for i in range.start..range.end {
            let Some(&op) = func.ops.get(i) else {
                continue;
            };
            let next_op = if i + 1 < range.end { func.ops.get(i + 1).copied() } else { None };
            if let MOp::B { target }
                | MOp::BCond { target, .. }
                | MOp::Cbz { target, .. }
                | MOp::Cbnz { target, .. }
                | MOp::Tbz { target, .. }
                | MOp::Tbnz { target, .. } = op
            {
                if is_backedge(target, cur_p) {
                    writes = writes.with(fuel);
                    need_trap_blk = true;
                    extra_sfi_insts = extra_sfi_insts.saturating_add(8);
                    if !matches!(op, MOp::B { .. }) {
                        extra_sfi_blocks = extra_sfi_blocks.saturating_add(1);
                        pending_backedge_cap = pending_backedge_cap.saturating_add(1);
                    }
                }
            } else if let MOp::Ldr { addr, size, .. } | MOp::Str { addr, size, .. } = op {
                extra_sfi_insts = extra_sfi_insts.saturating_add(10);
                if sfi.uses_slh_mem_guard() && !is_sp_stack_addr(addr, size) && !is_hostcall_ldr(op, next_op) {
                    need_trap_blk = true;
                }
            } else if matches!(op, MOp::MovImm { .. } | MOp::Ret) {
                extra_sfi_insts = extra_sfi_insts.saturating_add(8);
            } else if matches!(op, MOp::Mov { wide: false, .. }) {
                extra_sfi_insts = extra_sfi_insts.saturating_add(2);
            }
        }
    }

    let mut framed = MFunc::with_rebuild_capacity(func, false, extra_sfi_insts, extra_sfi_blocks, alloc);
    for &note in func.notes().iter() {
        framed.push_note(note);
    }
    for _ in 0..n_blocks {
        framed.new_block(false);
    }
    let trap_blk = if need_trap_blk { Some(framed.new_block(false)) } else { None };

    // Pending conditional backward-branch trampolines: `(trampoline_blk, orig_target, fuel_weight)`.
    let mut pending_backedges = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(pending_backedge_cap)) };

    let (entry_bytes, exit_bytes) = with alloc = alloc {
        let mut entry = scratch_vec(cap::Vec::with_capacity(12));
        let mut exit = scratch_vec(cap::Vec::new());
        crate::aarch64_spectre::emit_tenant_entry_barrier(&mut entry.0, sfi.policy);
        crate::aarch64_spectre::emit_tenant_exit_barrier(&mut exit.0, sfi.policy);
        (entry, exit)
    };

    for (pos, &blk) in func.block_order.iter().enumerate() {
        let cur_p = u32_of(pos).unwrap_or(u32::MAX);
        let range = func.block_inst_range(blk);
        let blk_weight = u16::try_from((range.end.saturating_sub(range.start)).clamp(1, 4095)).unwrap_or(1);

        framed.begin_block(blk);
        let mut active_blk = blk;

        // 1. Entry hardening barrier at word 0 of entry block (`ord_pos == 0`).
        if pos == 0 {
            push_sfi_barriers(&mut framed, entry_bytes.as_slice());
        }

        let mut branch_target = |out: &mut MFunc<'_>, target: MBlock| {
            if is_backedge(target, cur_p) {
                let trampoline = out.new_block(false);
                with alloc = alloc { pending_backedges.0.push((trampoline, target, blk_weight)); }
                trampoline
            } else {
                target
            }
        };

        for i in range.start..range.end {
            let Some(&op) = func.ops.get(i) else {
                continue;
            };
            let prev_op = if i > range.start { func.ops.get(i - 1).copied() } else { None };
            let next_op = if i + 1 < range.end { func.ops.get(i + 1).copied() } else { None };
            let fl = at(&func.flags, i, MInstFlags::NONE);
            let note = at(&func.note_idx, i, NO_NOTE);

            // Keep notes on the final replacement only. Fully expanded pinned
            // sequences (constants, ANDS and TST) have no note-bearing tail.
            let tmp = MReg::p(PReg::X17);
            let replacement = match op {
                MOp::Ret => {
                    push_sfi_barriers(&mut framed, exit_bytes.as_slice());
                    op
                }
                MOp::MovImm { dst, imm, wide } => {
                    let rd = match dst {
                        MReg::P(p) => sfi_preg_gpr_num(p),
                        MReg::V(_) => 17,
                    };
                    push_sfi_mov_imm64(&mut framed, &mut writes, rd, if wide { imm } else { imm & 0xffff_ffff });
                    continue;
                }
                MOp::Mov { wide: true, .. } => op,
                MOp::Mov { dst, src, wide: false } => {
                    // Preserve the W write's zero-extension using only verified 64-bit operations.
                    let scratch = if src == tmp { PReg::X16 } else { PReg::X17 };
                    push_sfi_mov_imm64(&mut framed, &mut writes, sfi_preg_gpr_num(scratch), u64::from(u32::MAX));
                    sfi_logical(dst, src, MReg::p(scratch), LogicalKind::And)
                }
                MOp::AddImm { dst, rn, imm12, shift12, sets_flags, .. } => {
                    MOp::AddImm { dst, rn, imm12, shift12, wide: true, sets_flags }
                }
                MOp::SubImm { dst, rn, imm12, shift12, sets_flags, .. } => {
                    MOp::SubImm { dst, rn, imm12, shift12, wide: true, sets_flags }
                }
                MOp::AddReg { dst, rn, rm, shift, sets_flags, .. } => {
                    let rhs = sfi_shifted_operand(&mut framed, &mut writes, rm, shift);
                    MOp::AddReg { dst, rn, rm: rhs, shift: None, wide: true, sets_flags }
                }
                MOp::SubReg { dst, rn, rm, shift, sets_flags, .. } => {
                    let rhs = sfi_shifted_operand(&mut framed, &mut writes, rm, shift);
                    MOp::SubReg { dst, rn, rm: rhs, shift: None, wide: true, sets_flags }
                }
                MOp::LogicalImm { dst, rn, imm, kind, wide } => {
                    push_sfi_mov_imm64(&mut framed, &mut writes, 17, if wide { imm } else { imm & 0xffff_ffff });
                    match kind {
                        LogicalKind::Ands => {
                            push_sfi_test(&mut framed, &mut writes, dst, rn, tmp);
                            continue;
                        }
                        LogicalKind::And | LogicalKind::Orr | LogicalKind::Eor => sfi_logical(dst, rn, tmp, kind),
                    }
                }
                MOp::LogicalReg { dst, rn, rm, shift, invert_rm, kind, .. } => {
                    let mut rhs = sfi_shifted_operand(&mut framed, &mut writes, rm, shift);
                    if invert_rm {
                        let scratch = if rhs == tmp { PReg::X16 } else { PReg::X17 };
                        push_sfi_mov_imm64(&mut framed, &mut writes, sfi_preg_gpr_num(scratch), u64::MAX);
                        framed.push_inst(
                            sfi_logical(tmp, rhs, MReg::p(scratch), LogicalKind::Eor),
                            MInstFlags::PINNED,
                        );
                        writes = writes.with(Reg(17));
                        rhs = tmp;
                    }
                    match kind {
                        LogicalKind::Ands => {
                            push_sfi_test(&mut framed, &mut writes, dst, rn, rhs);
                            continue;
                        }
                        LogicalKind::And | LogicalKind::Orr | LogicalKind::Eor => sfi_logical(dst, rn, rhs, kind),
                    }
                }
                MOp::ShiftVar { dst, rn, rm, kind, .. } => MOp::ShiftVar { dst, rn, rm, kind, wide: true },
                MOp::Ubfm { dst, rn, immr, imms, wide } => {
                    let bits = if wide { 64u8 } else { 32u8 };
                    if imms == bits - 1 {
                        push_sfi_mov_imm64(&mut framed, &mut writes, 17, u64::from(immr));
                        MOp::ShiftVar { dst, rn, rm: tmp, kind: ShiftKind::Lsr, wide: true }
                    } else if imms.wrapping_add(1) == immr {
                        push_sfi_mov_imm64(&mut framed, &mut writes, 17, u64::from(bits.saturating_sub(immr)));
                        MOp::ShiftVar { dst, rn, rm: tmp, kind: ShiftKind::Lsl, wide: true }
                    } else if immr == 0 {
                        let width = u32::from(imms) + 1;
                        let mask = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
                        push_sfi_mov_imm64(&mut framed, &mut writes, 17, mask);
                        sfi_logical(dst, rn, tmp, LogicalKind::And)
                    } else {
                        MOp::Ubfm { dst, rn, immr, imms, wide: true }
                    }
                }
                MOp::Mul { dst, rn, rm, .. } => MOp::Mul { dst, rn, rm, wide: true },
                MOp::Madd { dst, rn, rm, ra, .. } => MOp::Madd { dst, rn, rm, ra, wide: true },
                MOp::Udiv { dst, rn, rm, .. } => MOp::Udiv { dst, rn, rm, wide: true },
                MOp::Sdiv { dst, rn, rm, .. } => MOp::Sdiv { dst, rn, rm, wide: true },
                MOp::CmpImm { rn, imm12, shift12, .. } => MOp::CmpImm { rn, imm12, shift12, wide: true },
                MOp::CmpReg { rn, rm, shift, .. } => {
                    let rhs = sfi_shifted_operand(&mut framed, &mut writes, rm, shift);
                    MOp::CmpReg { rn, rm: rhs, shift: None, wide: true }
                }
                MOp::TstImm { rn, imm, wide } => {
                    push_sfi_mov_imm64(&mut framed, &mut writes, 17, if wide { imm } else { imm & 0xffff_ffff });
                    push_sfi_test(&mut framed, &mut writes, MReg::XZR, rn, tmp);
                    continue;
                }
                MOp::TstReg { rn, rm, .. } => {
                    push_sfi_test(&mut framed, &mut writes, MReg::XZR, rn, rm);
                    continue;
                }
                MOp::Csel { dst, rn, rm, cond, .. } => MOp::Csel { dst, rn, rm, cond, wide: true },
                MOp::Csinc { dst, rn, rm, cond, .. } => {
                    if rm == MReg::XZR {
                        push_sfi_mov_imm64(&mut framed, &mut writes, 17, 1);
                    } else {
                        writes = writes.with(Reg(17));
                        framed.push_inst(
                            MOp::AddImm { dst: tmp, rn: rm, imm12: 1, shift12: false, wide: true, sets_flags: false },
                            MInstFlags::PINNED,
                        );
                    }
                    MOp::Csel { dst, rn, rm: tmp, cond, wide: true }
                }
                MOp::Csinv { dst, rn, rm, cond, .. } => {
                    push_sfi_mov_imm64(&mut framed, &mut writes, 17, u64::MAX);
                    if rm != MReg::XZR {
                        framed.push_inst(sfi_logical(tmp, rm, tmp, LogicalKind::Eor), MInstFlags::PINNED);
                    }
                    MOp::Csel { dst, rn, rm: tmp, cond, wide: true }
                }
                MOp::Csneg { dst, rn, rm, cond, .. } => {
                    writes = writes.with(Reg(17));
                    framed.push_inst(
                        MOp::SubReg { dst: tmp, rn: MReg::XZR, rm, shift: None, wide: true, sets_flags: false },
                        MInstFlags::PINNED,
                    );
                    MOp::Csel { dst, rn, rm: tmp, cond, wide: true }
                }
                MOp::Ldr { dst: reg, addr, size, .. } | MOp::Str { src: reg, addr, size } => {
                    if is_sp_stack_addr(addr, size) || is_hostcall_ldr(op, next_op) {
                        op
                    } else {
                        if matches!(op, MOp::Ldr { signed: true, .. }) {
                            return Err(refuse(None, "SFI tenant signed loads are not supported"));
                        }
                        match size {
                            MemSize::X64 => {}
                            MemSize::B8 | MemSize::H16 | MemSize::W32 => {
                                if sfi.uses_slh_mem_guard() {
                                    return Err(refuse(None, "SFI SLH requires 64-bit tenant accesses"));
                                }
                            }
                            MemSize::S32 | MemSize::D64 | MemSize::Q128 => {
                                return Err(refuse(None, "SFI tenant FP and vector accesses are not supported"));
                            }
                        }
                        let store = matches!(op, MOp::Str { .. });
                        let scratch = if (store && sfi_mreg_uses_preg(reg, PReg::X17))
                            || sfi_addr_uses_preg(addr, PReg::X17)
                        {
                            PReg::X16
                        } else {
                            PReg::X17
                        };
                        let safe_addr = emit_sfi_tenant_addr(
                            &mut framed, &mut writes, &mut active_blk, sfi, addr, scratch, trap_blk,
                        );
                        if store {
                            MOp::Str { src: reg, addr: safe_addr, size }
                        } else {
                            MOp::Ldr { dst: reg, addr: safe_addr, size, signed: false }
                        }
                    }
                }
                MOp::B { target } => {
                    if let (true, Some(tblk)) = (is_backedge(target, cur_p), trap_blk) {
                        push_sfi_fuel_guard(&mut framed, MReg::gpr(sfi.fuel_reg), blk_weight, tblk);
                    }
                    op
                }
                MOp::BCond { cond, target } => MOp::BCond { cond, target: branch_target(&mut framed, target) },
                MOp::Cbz { rt, target, .. } => MOp::Cbz { rt, target: branch_target(&mut framed, target), wide: true },
                MOp::Cbnz { rt, target, .. } => MOp::Cbnz { rt, target: branch_target(&mut framed, target), wide: true },
                MOp::Tbz { rt, bit, target } | MOp::Tbnz { rt, bit, target } => {
                    push_sfi_mov_imm64(&mut framed, &mut writes, 17, 1u64 << (bit & 63));
                    framed.push_inst(sfi_logical(tmp, rt, tmp, LogicalKind::And), MInstFlags::PINNED);
                    let eff_target = branch_target(&mut framed, target);
                    if matches!(op, MOp::Tbz { .. }) {
                        MOp::Cbz { rt: tmp, target: eff_target, wide: true }
                    } else {
                        MOp::Cbnz { rt: tmp, target: eff_target, wide: true }
                    }
                }
                // Both halves of the hostcall must be adjacent in the same block.
                MOp::Blr { target: MReg::P(PReg::X16) }
                    if prev_op.is_some_and(|prev| is_hostcall_ldr(prev, Some(op))) => op,
                MOp::Blr { .. } | MOp::Br { .. } | MOp::Bl | MOp::BExt => {
                    return Err(refuse(None, "SFI only permits hostcall trampolines for external control flow"));
                }
                MOp::Adrp { .. } | MOp::AdrTable { .. } => {
                    return Err(refuse(None, "SFI address materialization is not supported"));
                }
                MOp::Ldp { base: MReg::SP, size: MemSize::X64, .. }
                | MOp::Stp { base: MReg::SP, size: MemSize::X64, .. } => op,
                MOp::Ldp { .. } | MOp::Stp { .. } => {
                    return Err(refuse(None, "SFI only permits 64-bit integer stack pairs"));
                }
                MOp::Ldar { .. } | MOp::Ldxr { .. } | MOp::Stlr { .. }
                | MOp::Stxr { .. } | MOp::LseRmw { .. } | MOp::LseCas { .. } => {
                    return Err(refuse(None, "SFI unguarded atomic accesses are not supported"));
                }
                // Instructions passed through unchanged by the SFI normalization step.
                MOp::MovSp { .. } | MOp::Mvn { .. } | MOp::Sbfm { .. } | MOp::Rbit { .. }
                | MOp::Clz { .. } | MOp::Rev { .. } | MOp::CcmpImm { .. } | MOp::AddLo12 { .. }
                | MOp::Prfm { .. } | MOp::Crc32 { .. } | MOp::Sha256H { .. } | MOp::Sha256H2 { .. }
                | MOp::Sha256Su1 { .. } | MOp::Sha256Su0 { .. } | MOp::Bfxil { .. } | MOp::AddExt { .. }
                | MOp::SubExt { .. } | MOp::Extr { .. } | MOp::Umulh { .. } | MOp::Smulh { .. }
                | MOp::CarryAddSub { .. } | MOp::Umin { .. } | MOp::Umax { .. } | MOp::Smin { .. }
                | MOp::Smax { .. } | MOp::CcmpReg { .. } | MOp::FpCmp { .. } | MOp::Fcsel { .. }
                | MOp::Msub { .. } | MOp::FpAlu { .. } | MOp::VecAlu { .. } | MOp::ParallelCopy { .. }
                | MOp::Brk { .. } | MOp::Udf | MOp::Nop | MOp::RawWord { .. } => op,
            };
            let mi = framed.push_inst(replacement, fl);
            if note != NO_NOTE {
                with alloc = framed.allocator() {
                    set(framed.note_idx.as_mut_slice(), to_idx(mi.0), note);
                }
            }
        }

        framed.end_block(active_blk);
    }

    // Emit conditional backward-branch fuel trampolines before the shared cold trap block.
    if let Some(tblk) = trap_blk {
        for &(be_blk, orig_target, weight) in pending_backedges.as_slice().iter() {
            framed.begin_block(be_blk);
            push_sfi_fuel_guard(&mut framed, MReg::gpr(sfi.fuel_reg), weight, tblk);
            framed.push_inst(
                MOp::B { target: orig_target },
                MInstFlags::TERMINATOR.union(MInstFlags::PINNED),
            );
            framed.end_block(be_blk);
        }

        framed.begin_block(tblk);
        let trap = if sfi.instruction_metering {
            blaze_code::trap::UNREACHABLE
        } else {
            blaze_code::trap::OUT_OF_FUEL
        };
        framed.push_inst(
            MOp::Brk { imm: u16_of(trap).ok_or_else(|| refuse(None, "SFI trap exceeds BRK immediate"))? },
            MInstFlags::PINNED,
        );
        framed.end_block(tblk);
    }

    framed.rebuild_cfg(alloc);
    *func = framed;
    #[cfg(feature = "sfi")]
    if let Some(policy) = metered_policy {
        *metering = Some(super::sfi_meter::Metering {
            policy,
            entry_words: entry_bytes.len() / 4,
            bounds_trap: trap_blk,
        });
    }
    Ok(writes)
}

// -----------------------------------------------------------------------------
// Stage 6: Convert `EncodedMFunc` -> `Emitted<'a>`
// -----------------------------------------------------------------------------

#[expect(clippy::too_many_arguments, reason = "build_emitted assembles Emitted from flat pipeline outputs")]
pub(super) fn build_emitted<'a>(
    mfunc: &MFunc<'_>,
    encoded: &EncodedMFunc<'a>,
    layout: FrameLayout,
    mut targets: TargetTable<'a>,
    mut relro: RelroData<'a>,
    trap_kinds: &[(TrapKind, u32, Held)],
    unwind_entries: &[Option<(MBlock, blaze_code::unwind::Action)>],
    osr_headers: &[OsrHeaderSpec],
    osr_live_keys: &[u32],
    osr_cell_off: &[u32],
    slot_off: &[u32],
    osr_poll_target: Option<u32>,
    view_len: usize,
    alloc: Alloc<'a>,
) -> Result<Emitted<'a>, TierError> {
    let mut out = Emitted::new_in(alloc);
    // The record stores bytes below FP separately from the compact unwind descriptor.
    out.frame = layout.below_fp().bytes();
    out.unwind_frame = layout.unwind_frame();
    blaze_own::swap_linear(&mut out.targets, &mut targets.targets.0);
    blaze_own::swap_linear(&mut out.names, &mut targets.names.0);
    blaze_own::swap_linear(&mut out.text, &mut targets.text.0);
    blaze_own::swap_linear(&mut out.relro, &mut relro.relro.0);
    out.relro_align = out.relro_align.max(relro.relro_align);
    blaze_own::swap_linear(&mut out.words, &mut relro.words.0);
    blaze_own::swap_linear(&mut out.position_slots, &mut relro.position_slots.0);

    with alloc = alloc {
        out.code.reserve(encoded.words.len().saturating_mul(4));
        for &w in encoded.words.iter() {
            for b in w.to_le_bytes() {
                out.code.push(b);
            }
        }

        out.relocs.reserve(encoded.reloc_byte_offs.len());
        for &r in encoded.reloc_byte_offs.iter() {
            out.relocs.push(Reloc {
                at: r.byte_off,
                in_relro: false,
                kind: r.kind,
                target: r.target,
                addend: r.addend,
            });
        }
        out.relocs.sort_unstable_by_key(|r| r.at);

        out.traps.reserve(encoded.trap_byte_offs.len());
        for &t in encoded.trap_byte_offs.iter() {
            let (kind, ord, held) = trap_kinds
                .get(to_idx(t.trap_idx))
                .copied()
                .ok_or(TierError::Refused {
                    tier: TIER,
                    inst: None,
                    what: "trap note index out of bounds",
                })?;
            out.traps.push(TrapRow {
                at: t.byte_off,
                kind,
                site: Some((0, ord)),
                held,
                subject: None,
            });
        }
        out.traps.sort_unstable_by_key(|t| t.at);

        if !encoded.unwind_byte_offs.is_empty() {
            out.unwind.reserve(encoded.unwind_byte_offs.len());
            out.pads.reserve(encoded.unwind_byte_offs.len());
            for &u in encoded.unwind_byte_offs.iter() {
                let entry = unwind_entries
                    .get(to_idx(u.unwind_idx))
                    .copied()
                    .ok_or(TierError::Refused {
                        tier: TIER,
                        inst: None,
                        what: "unwind note index out of bounds",
                    })?;
                let row = match entry {
                    None => blaze_code::unwind::Row {
                        start: u.byte_off,
                        len: 4,
                        landing: 0,
                        action: blaze_code::unwind::Action::Continue,
                    },
                    Some((lp_blk, action)) => {
                        let word_off = encoded
                            .block_word_off
                            .get(to_idx(lp_blk.0))
                            .copied()
                            .ok_or(TierError::Refused {
                                tier: TIER,
                                inst: None,
                                what: "unwind landing block out of bounds",
                            })?;
                        let landing = word_off
                            .checked_mul(4)
                            .ok_or(TierError::TooLarge { tier: TIER, what: "unwind landing offset" })?;
                        blaze_code::unwind::Row {
                            start: u.byte_off,
                            len: 4,
                            landing,
                            action,
                        }
                    }
                };
                out.unwind.push(row);
            }
            out.unwind.sort_unstable_by_key(|r| r.start);
            for &row in out.unwind.iter() {
                out.pads.push(row.pad());
            }
        }
    }

    if let Some(poll_tid) = osr_poll_target.filter(|_| !osr_headers.is_empty()) {
        let code_len = u32_of(out.code.len()).unwrap_or(u32::MAX);
        let view_len_u32 = u32_of(view_len).unwrap_or(u32::MAX);
        let block_offset = |blk: MBlock| {
            encoded.block_word_off.get(to_idx(blk.0)).and_then(|word| word.checked_mul(4))
        };

        // 1. Resolve each OSR loop header's code byte offset and sort strictly ascending by `at`.
        let mut resolved_hdrs = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(osr_headers.len())) };
        for (idx, hdr) in osr_headers.iter().enumerate() {
            if let Some(byte_off) = block_offset(hdr.mblk).filter(|&off| off < code_len) {
                with alloc = alloc { resolved_hdrs.0.push((byte_off, idx)); }
            }
        }
        // Co-located headers share one record. Keep the first in OSR discovery order.
        resolved_hdrs.as_mut_slice().sort_unstable();

        let mut hdr_mblks = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(resolved_hdrs.len())) };
        let mut prev_at: Option<u32> = None;
        for &(at_off, orig_idx) in resolved_hdrs.as_slice().iter() {
            if prev_at == Some(at_off) {
                continue;
            }
            prev_at = Some(at_off);
            let hdr = osr_headers.get(orig_idx).ok_or_else(|| refuse(None, "missing OSR header"))?;
            let first = u32_of(out.live.len()).ok_or(TierError::TooLarge {
                tier: TIER,
                what: "osr live rows",
            })?;
            let ls = to_idx(hdr.live_start);
            let le = ls.saturating_add(to_idx(hdr.live_len)).min(osr_live_keys.len());
            for &key in osr_live_keys.get(ls..le).unwrap_or(&[]) {
                if key < view_len_u32 {
                    let sp_offset = at(osr_cell_off, to_idx(key), NONE_U32);
                    if sp_offset != NONE_U32 {
                        with alloc = alloc { out.live.push(Live { value: key, place: Place::Cell { sp_offset } }); }
                    }
                } else {
                    let slot_idx = to_idx(key - view_len_u32);
                    if let Some(&sp_offset) = slot_off.get(slot_idx) {
                        with alloc = alloc { out.live.push(Live { value: key, place: Place::Slot { sp_offset } }); }
                    }
                }
            }
            let count = u32_of(out.live.len()).unwrap_or(first).saturating_sub(first);
            let loop_idx = u32_of(out.loops.len()).ok_or(TierError::TooLarge {
                tier: TIER,
                what: "osr loop headers",
            })?;
            with alloc = alloc { out.loops.push(LoopHeader { at: at_off, first, count }); }
            with alloc = alloc { hdr_mblks.0.push((hdr.mblk, loop_idx)); }
        }

        // Duplicate headers retain the first loop emitted for that block.
        hdr_mblks.as_mut_slice().sort_unstable_by_key(|&(block, index)| (block.0, index));

        // 2. Map each `RelocKind::Page21` targeting `blaze_poll_page` back to its containing
        //    `MBlock`'s branch target header index (`Poll { at, header }`).
        let mut block_spans = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(mfunc.block_order.len())) };
        for (ord_i, &blk) in mfunc.block_order.iter().enumerate() {
            if let Some(byte_off) = block_offset(blk) {
                with alloc = alloc { block_spans.0.push((byte_off, ord_i, blk)); }
            }
        }
        block_spans.as_mut_slice().sort_unstable_by_key(|&(start, ord_i, _)| (start, ord_i));

        for &r in encoded.reloc_byte_offs.iter() {
            if r.kind != RelocKind::Page21 || r.target != poll_tid || r.byte_off + 8 > code_len {
                continue;
            }
            let pos = block_spans.as_slice().partition_point(|&(start, _, _)| start <= r.byte_off);
            let Some(&(_, ord_i, blk)) = pos.checked_sub(1).and_then(|i| block_spans.as_slice().get(i)) else {
                continue;
            };
            let range = mfunc.block_inst_range(blk);
            let mut target_mblk: Option<MBlock> = None;
            for mi in range.rev() {
                if let Some(&MOp::B { target }) = mfunc.ops.get(mi) {
                    target_mblk = Some(target);
                    break;
                }
            }
            if target_mblk.is_none() {
                target_mblk = mfunc.block_order.get(ord_i + 1).copied();
            }
            let Some(target) = target_mblk else { continue };
            let index = hdr_mblks.as_slice().partition_point(|&(block, _)| block.0 < target.0);
            if let Some(&(_, header)) = hdr_mblks.as_slice().get(index).filter(|&&(block, _)| block == target) {
                with alloc = alloc { out.polls.push(Poll { at: r.byte_off, header }); }
            }
        }
        out.polls.sort_unstable_by_key(|p| p.at);
    }

    Ok(out)
}

// -----------------------------------------------------------------------------
// Differential & Apple Silicon Hardware Self-Verification Tests
// (Uses `blaze_own::testing::heap().alloc()`, NO `Global` / NO `std::`)
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use crate::opt::tests::{must_ok, must_ok_msg, must_some, must_some_msg};
    use blaze_code::record::{OWN_RELRO, Symbol};
    use blaze_lir::{
        Flags, FloatCond, IntCond, Op, Ordering, Ty,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::{BlockKind, Conv, ParamKind, RefKind, SlotKind},
        ty::Scalar,
        verify,
    };
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    use blaze_lir::eval::{self, Outcome, Val};
    use blaze_own::{Alloc, Vec};
    use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RelocKind, RoutinePlaces, TierError};

    use super::{CallMode, MIseOpts, emit_mfunc_ssa_a64};
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    use crate::opt::tests::Aligned16;

    struct NoNames;
    impl Names for NoNames {
        fn name(&self, _of: Outside) -> Option<Named<'_>> {
            None
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    const MAC_ARM64: Machine = Machine {
        arch: Arch::Arm64,
        os: Os::MacOs,
        features: Machine::LSE,
    };

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn default_opts() -> MIseOpts<'static> {
        MIseOpts {
            machine: MAC_ARM64,
            call_mode: CallMode::DirectBl,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: false,
            sfi: None,
        }
    }

    #[test]
    fn blaze_result_returns_carry_without_a_tag_register() {
        use crate::enc::{ZR, ands, cmp, sf};

        let alloc = test_alloc();
        for with_ok in [false, true] {
            for is_err in [false, true] {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let flag = Param::of(Ty::I1);
                let returns = [Param::of(Ty::I32), flag];
                let sig = b.sig(Conv::BlazeResult, Variadic::No, &[Param::of(Ty::PTR)],
                    if with_ok { &returns } else { core::slice::from_ref(&flag) });
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let cold = b.param(Ty::PTR);
                let tag = b.iconst(Ty::I1, u128::from(is_err));
                if is_err {
                    let payload = b.iconst(Ty::I64, 17);
                    b.store(Flags::NONE, payload, cold, 4088, MemAttrs::aligned(3));
                }
                if with_ok {
                    let ok = b.iconst(Ty::I32, 42);
                    b.ret(&[ok, tag]);
                } else {
                    b.ret(&[tag]);
                }
                let f = must_ok(b.finish_checked());
                let verified = must_ok(verify(f.view()));
                let (code, _, _) = must_ok(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc));
                let expected = sf(false, if is_err { cmp(ZR, ZR) } else { ands(ZR, ZR, ZR) });
                assert!(code.code.chunks_exact(4).any(|word| word == expected.to_le_bytes()));
                if !with_ok && !is_err {
                    assert_eq!(code.code.len(), 8, "void success only clears C and returns");
                }
            }
        }
    }

    #[test]
    fn blaze_result_caller_branches_on_carry_or_captures_it() {
        use super::{MCond, MOp};
        use crate::enc::{self, Cond};

        let alloc = test_alloc();
        for branch in [false, true] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I1)]);
            let callee = b.sig(Conv::BlazeResult, Variadic::No, &[Param::of(Ty::PTR)],
                &[Param::of(Ty::I32), Param::of(Ty::I1)]);
            b.set_signature(sig);
            let slot = b.slot(4096, 3, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let target = b.param(Ty::PTR);
            let ptr = b.slot_addr(slot);
            let result = b.call_indirect(Flags::NONE, target, callee, &[ptr]);
            let tag = b.project(result, 1);
            if branch {
                let err = b.create_block(BlockKind::Cold);
                let ok = b.create_block(BlockKind::Normal);
                b.br(Flags::NONE, tag, (err, &[]), (ok, &[]));
                b.begin(err);
                let one = b.iconst(Ty::I1, 1);
                b.ret(&[one]);
                b.begin(ok);
                let zero = b.iconst(Ty::I1, 0);
                b.ret(&[zero]);
            } else {
                b.ret(&[tag]);
            }
            let f = must_ok(b.finish_checked());
            let verified = must_ok(verify(f.view()));
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc));
            let ops = sel.mfunc.ops.as_slice();
            assert_eq!(ops.iter().any(|op| matches!(op, MOp::BCond { cond: MCond::Hs, .. })), branch);
            assert_eq!(ops.iter().any(|op| matches!(op, MOp::Csinc { cond: MCond::Lo, .. })), !branch);
            let (emitted, _, _) = must_ok(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc));
            assert!(!emitted.code.is_empty());
            let (stream, _) = must_ok(super::emit_tpde_stream_a64(
                verified, &NoNames, MAC_ARM64, CallMode::GotSlot, alloc,
            ));
            let mut reads_carry = false;
            let mut carry_branches = 0u32;
            let words = stream.code.chunks_exact(4)
                .map(|bytes| u32::from_le_bytes(must_ok(bytes.try_into())));
            let word_at = |pc: usize| must_some(words.clone().nth(pc));
            for (pc, word) in words.clone().enumerate() {
                reads_carry |= word & !31 == enc::sf(false, enc::cset(0, Cond::Hs));
                let opcode = word & 0xff00_001f;
                if opcode != enc::b_cond(Cond::Hs, 0) && opcode != enc::b_cond(Cond::Lo, 0) {
                    continue;
                }
                carry_branches += 1;
                // Sign-extend bits 23..5 in instruction units, relative to the branch itself.
                let displacement = (word << 8).cast_signed() >> 13;
                let target = must_some(pc.checked_add_signed(must_ok(isize::try_from(displacement))));
                let (err, ok) = if opcode == enc::b_cond(Cond::Hs, 0) {
                    (target, pc + 1)
                } else {
                    (pc + 1, target)
                };
                let rd = word_at(err) & 31;
                assert_eq!(word_at(err), enc::movz_w(rd, 1), "carry set must return one");
                assert_ne!(rd, enc::ZR);
                if rd != 0 {
                    assert_eq!(word_at(err + 1), enc::mov(0, rd));
                }
                assert_eq!(word_at(ok), enc::mov(0, enc::ZR), "carry clear must return zero");
            }
            assert_eq!(reads_carry, !branch);
            assert_eq!(carry_branches, u32::from(branch));
        }
    }

    #[test]
    fn preserve_all_refuses_singleton_i128_runtime_conversions() {
        use crate::opt::direct_isel::{DirectFastIselSink, DirectIselError, DirectIselOpts, direct_op_admission};
        use crate::opt::tests::conversion_leaf;

        let alloc = test_alloc();
        let wide = must_some(Ty::vector(Scalar::I128, 1));
        let opts = MIseOpts { preserve_all_cold: true, ..default_opts() };
        for elem in [Scalar::F32, Scalar::F64] {
            let fp = must_some(Ty::vector(elem, 1));
            for (op, src, dst) in [
                (Op::SitoFp, wide, fp), (Op::UitoFp, wide, fp),
                (Op::FptoSi, fp, wide), (Op::FptoUi, fp, wide),
            ] {
                let mut full = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                conversion_leaf(&mut full, Conv::C, op, src, dst, Flags::NONE);
                let function = must_ok(full.finish_verified());
                let view = function.verified().view();
                must_ok(super::check_misel_subset(&view, &NoNames, default_opts()));
                let reason = crate::test_support::must_err(super::plan_a64_conversion(op, src, dst, true));
                for has_tls in [false, true] {
                    assert_eq!(direct_op_admission(op, dst, 0, &[], |_| src, has_tls), Err(reason));
                }
                let refusal = super::check_misel_subset(&view, &NoNames, opts);
                assert!(matches!(refusal, Err(TierError::Refused { inst: Some(1), .. })), "{refusal:?}");

                let mut direct = DirectIselOpts::new(MAC_ARM64, CallMode::GotSlot);
                direct.preserve_all_cold = true;
                let sink = DirectFastIselSink::new(&NoNames, direct, alloc);
                let mut stream = Builder::with_sink(64, alloc, sink);
                conversion_leaf(&mut stream, Conv::C, op, src, dst, Flags::NONE);
                assert!(matches!(
                    must_ok(stream.finish_sink()),
                    Err(DirectIselError::UnsupportedOp { op: rejected, inst: 1, what }) if rejected == op && what == reason
                ));
            }
        }
    }

    #[test]
    fn numeric_minmax_quiets_both_inputs_before_combining() {
        use super::{FpAluOp, MOp, VecAluOp};
        let alloc = test_alloc();
        for (scalar, vector, snan) in [
            (Ty::F32, must_some(Ty::vector(Scalar::F32, 4)), 0x7f80_0001u128),
            (Ty::F64, must_some(Ty::vector(Scalar::F64, 2)), 0x7ff0_0000_0000_0001u128),
        ] {
            for (op, fp, neon) in [
                (Op::FminNum, FpAluOp::FminNm, VecAluOp::FminNm),
                (Op::FmaxNum, FpAluOp::FmaxNm, VecAluOp::FmaxNm),
            ] {
                for ty in [scalar, vector] {
                    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(scalar)]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let p = b.param(Ty::PTR);
                    let x = b.load(ty, Flags::NONE, p, 0, MemAttrs::aligned(2));
                    let y = if ty.is_vector() {
                        b.load(ty, Flags::NONE, p, 16, MemAttrs::aligned(2))
                    } else {
                        b.fconst(ty, snan)
                    };
                    let z = b.binary(op, Flags::NONE, x, y);
                    let result = if ty.is_vector() { b.extract(z, 0) } else { z };
                    b.ret(&[result]);
                    let func = must_ok(b.finish_checked());
                    let verified = must_ok(verify(func.view()));
                    let view = verified.view();
                    let layout = super::compute_block_layout(&view, alloc);
                    let sel = must_ok(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc));
                    let mut steps = sel.mfunc.ops.iter().filter_map(|inst| {
                        if let MOp::FpAlu { op, dst, rn, rm: Some(rm), double, .. } = *inst {
                            if !ty.is_vector() && (op == fp || op == FpAluOp::Fmin) {
                                assert_eq!(double, scalar == Ty::F64);
                                return Some((op == fp, dst, rn, rm));
                            }
                        }
                        if let MOp::VecAlu { op, dst, rn, rm: Some(rm), elem_size } = *inst {
                            if ty.is_vector() && (op == neon || op == VecAluOp::Fmin) {
                                assert_eq!(elem_size, if scalar == Ty::F64 { 3 } else { 2 });
                                return Some((op == neon, dst, rn, rm));
                            }
                        }
                        None
                    });
                    let (first, a, x0, x1) = must_some(steps.next());
                    let (second, b, y0, y1) = must_some(steps.next());
                    assert!(!first && !second);
                    assert_eq!(x0, x1);
                    assert_eq!(y0, y1);
                    assert_ne!(x0, y0);
                    let (combine, _, lhs, rhs) = must_some(steps.next());
                    assert!(combine);
                    assert_eq!((lhs, rhs), (a, b));
                    assert!(steps.next().is_none());
                }
            }
        }
    }

    #[test]
    fn spill_base_clobber_is_a_register_refusal_not_an_offset_limit() {
        use super::{MRaError, PReg, map_mra_err};
        for fast in [false, true] {
            for (reg, name) in [(PReg::Sp, "SP"), (PReg::X28, "X28")] {
                let err = map_mra_err(MRaError::ClobberedSpillBase { reg }, fast, None);
                let TierError::Refused { what, .. } = err else { panic!("expected clobber refusal") };
                assert!(what.contains(name) && what.contains("ClobberedSpillBase"));
            }
            let limit = map_mra_err(MRaError::InvalidSpillOffset { off: u32::MAX }, fast, None);
            assert!(matches!(limit, TierError::TooLarge { .. }));
        }
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn eval_u64(view: blaze_lir::View<'_>, args: &[u64], alloc: Alloc<'static>) -> u64 {
        let mut vals: Vec<Val, Alloc<'static>> = Vec::with_capacity_in(args.len(), alloc);
        for &a in args {
            vals.push(Val::Int(u128::from(a)));
        }
        match must_ok_msg(eval::run_in(view, &vals, 200_000, alloc), "LIR evaluator must succeed") {
            Outcome::Returned(out) => match out[0] {
                Val::Int(n) => {
                    let lo = n.to_le_bytes();
                    u64::from_le_bytes([lo[0], lo[1], lo[2], lo[3], lo[4], lo[5], lo[6], lo[7]])
                }
                other @ (Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. }) => {
                    panic!("expected Val::Int return, got {other:?}")
                }
            },
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("unexpected evaluator outcome: {other:?}")
            }
        }
    }

    /// Deterministic xorshift64 PRNG (Rule 25 & Rule 75: explicit seed, zero ambient randomness).
    struct Rng(u64);
    impl Rng {
        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        fn next_usize(&mut self, bound: usize) -> usize {
            if bound <= 1 {
                return 0;
            }
            let b64 = u64::try_from(bound).unwrap_or(1);
            usize::try_from(self.next_u64() % b64).unwrap_or(0)
        }
    }

    #[test]
    fn misel_pipeline_runs_loop_branch_select_and_slot_on_apple_silicon() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let slot = b.slot(32, 3, SlotKind::Temp);

        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        // Entry: initialize slot[0..32], jump to loop header `(i=0, acc=a, prev=bv)`.
        b.begin(entry);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let n = b.param(Ty::I64);
        let sp = b.slot_addr(slot);
        let k0 = b.iconst(Ty::I64, 0);
        let k8 = b.iconst(Ty::I64, 8);
        b.store(Flags::NONE, a, sp, 0, MemAttrs::aligned(3));
        let sp8 = b.ptr_add(Flags::NONE, sp, k8);
        b.store(Flags::NONE, bv, sp8, 0, MemAttrs::aligned(3));
        b.jump((header, &[k0, a, bv]));

        // Loop header: `if i < n -> body else -> exit`.
        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let prev = b.param(Ty::I64);
        let lt = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, lt, (body, &[]), (exit, &[]));

        // Loop body: exercises `Madd`, shifted `Add`, `Umin`, contiguous `Select`, slot `Load`/`Store`,
        // and cyclic `(acc, prev) = (next_acc, acc)` `ParallelCopy`!
        b.begin(body);
        let k1 = b.iconst(Ty::I64, 1);
        let k3 = b.iconst(Ty::I64, 3);
        let loaded = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
        let prod = b.binary(Op::Mul, Flags::NONE, i, k3);
        let ma = b.binary(Op::Add, Flags::NONE, prod, acc);
        let sh = b.binary(Op::Shl, Flags::NONE, prev, k1);
        let shifted = b.binary(Op::Add, Flags::NONE, ma, sh);
        let cmp_hi = b.icmp(IntCond::Ugt, shifted, loaded);
        let sel1 = b.select(Flags::NONE, cmp_hi, shifted, loaded);
        let sel2 = b.select(Flags::NONE, cmp_hi, prev, i);
        let next_acc = b.binary(Op::Xor, Flags::NONE, sel1, sel2);
        b.store(Flags::NONE, next_acc, sp, 0, MemAttrs::aligned(3));
        let next_i = b.binary(Op::Add, Flags::NONE, i, k1);
        b.jump((header, &[next_i, next_acc, acc]));

        b.begin(exit);
        let s0 = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
        let s1 = b.load(Ty::I64, Flags::NONE, sp, 8, MemAttrs::aligned(3));
        let total = b.binary(Op::Add, Flags::NONE, acc, s0);
        let out = b.binary(Op::Add, Flags::NONE, total, s1);
        b.ret(&[out]);

        let func = must_ok_msg(b.finish_checked(), "loop+branch+select+slot LIR builds");
        let verified = must_ok_msg(verify(func.view()), "LIR must verify");
        let (emitted, _clobbers, stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel V3 pipeline must emit cleanly");

        assert!(!emitted.code.is_empty(), "emitted code must be non-empty");
        assert!(
            emitted.unwind_frame.map(blaze_code::unwind::Frame::word).transpose().is_ok(),
            "emitted frame word must be a valid blaze_code::unwind::Frame"
        );
        assert!(stats.mra.vregs_allocated > 0, "mra must allocate vregs");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function with signature `extern "C" fn(u64, u64, u64) -> u64`.
            let f: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
            for &(av, bval, nv) in &[
                (0u64, 0u64, 0u64),
                (5, 9, 1),
                (17, 42, 10),
                (0x1234_5678, 0x9abc_def0, 25),
            ] {
                let got = f(av, bval, nv);
                let want = eval_u64(func.view(), &[av, bval, nv], alloc);
                assert_eq!(got, want, "misel loop/select/slot diverged on ({av}, {bval}, {nv})");
            }
        }
    }

    #[test]
    fn misel_pipeline_handles_high_pressure_spills_and_remat_on_apple_silicon() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);

        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);

        // Create 36 simultaneously live values (> 27 allocatable GPRs) + 8 rematerializable constants
        // to force genuine spills, callee-saved register saves/restores, and rematerialization!
        let mut live: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(36, alloc);
        let mut remat_consts: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(8, alloc);
        for k in 0u64..8u64 {
            remat_consts.push(b.iconst(Ty::I64, u128::from(0x1111_0000u64 + k * 37)));
        }

        let mut cur = x;
        for i in 0u64..36u64 {
            let ci = b.iconst(Ty::I64, u128::from(i.wrapping_mul(13).wrapping_add(7)));
            let step = if (i & 1) == 0 {
                b.binary(Op::Add, Flags::NONE, cur, ci)
            } else {
                b.binary(Op::Xor, Flags::NONE, cur, y)
            };
            let mixed = b.binary(Op::Mul, Flags::NONE, step, ci);
            live.push(mixed);
            cur = mixed;
        }

        // Consume all 36 simultaneously live values AND all 8 constants in reverse order so every
        // interval overlaps at the peak!
        let mut acc = cur;
        for i in (0usize..36usize).rev() {
            let v = live[i];
            let rc = remat_consts[i & 7];
            let t = b.binary(Op::Add, Flags::NONE, acc, v);
            acc = b.binary(Op::Xor, Flags::NONE, t, rc);
        }
        b.ret(&[acc]);

        let func = must_ok_msg(b.finish_checked(), "high-pressure LIR builds");
        let verified = must_ok_msg(verify(func.view()), "high-pressure LIR verifies");
        let (emitted, _clobbers, stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must handle 36-live spill+remat cleanly");

        assert!(stats.mra.spill_slots_used > 0, "36 live GPRs must exercise stack spills");
        assert!(
            emitted.unwind_frame.map(blaze_code::unwind::Frame::word).transpose().is_ok(),
            "spilled function must emit a valid blaze_code::unwind::Frame word"
        );

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function with signature `extern "C" fn(u64, u64) -> u64`.
            let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
            for &(xv, yv) in &[
                (0u64, 0u64),
                (1, 2),
                (0xdead_beef_cafe_babe, 0x0123_4567_89ab_cdef),
                (u64::MAX, 42),
            ] {
                let got = f(xv, yv);
                let want = eval_u64(func.view(), &[xv, yv], alloc);
                assert_eq!(got, want, "high-pressure spill/remat diverged on ({xv:#x}, {yv:#x})");
            }
        }
    }

    #[test]
    fn misel_differential_matches_lir_evaluator_across_64_random_programs() {
        let alloc = test_alloc();
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);

        let int_conds = [
            IntCond::Eq,
            IntCond::Ne,
            IntCond::Ult,
            IntCond::Ule,
            IntCond::Ugt,
            IntCond::Uge,
            IntCond::Slt,
            IntCond::Sle,
            IntCond::Sgt,
            IntCond::Sge,
        ];

        for prog_idx in 0u64..64u64 {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                ],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);

            let has_loop = (prog_idx % 2) == 0;
            let has_slot = (prog_idx % 3) != 0;
            let has_narrow = (prog_idx % 2) == 1 || (prog_idx % 4) == 0;
            let slot = if has_slot {
                Some(b.slot(64, 3, SlotKind::Temp))
            } else {
                None
            };

            let entry = b.create_block(BlockKind::Normal);
            let header = if has_loop { Some(b.create_block(BlockKind::Normal)) } else { None };
            let body_a = if has_loop { Some(b.create_block(BlockKind::Normal)) } else { None };
            let body_b = if has_loop { Some(b.create_block(BlockKind::Normal)) } else { None };
            let exit = if has_loop { Some(b.create_block(BlockKind::Normal)) } else { None };

            b.begin(entry);
            let p0 = b.param(Ty::I64);
            let p1 = b.param(Ty::I64);
            let p2 = b.param(Ty::I64);
            let p3 = b.param(Ty::I64);

            let mut pool64: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(32, alloc);
            pool64.push(p0);
            pool64.push(p1);
            pool64.push(p2);
            pool64.push(p3);

            let slot_ptr = slot.map(|s| {
                let sp = b.slot_addr(s);
                b.store(Flags::NONE, p0, sp, 0, MemAttrs::aligned(3));
                b.store(Flags::NONE, p1, sp, 8, MemAttrs::aligned(3));
                b.store(Flags::NONE, p2, sp, 16, MemAttrs::aligned(3));
                b.store(Flags::NONE, p3, sp, 24, MemAttrs::aligned(3));
                sp
            });

            // Helper: emit a random straight-line mix of scalar, fused, narrow, bitwise, min/max,
            // select, and slot ops into `pool64`.
            let emit_random_ops = |b: &mut Builder<Alloc<'static>, Full>,
                                   rng: &mut Rng,
                                   pool: &mut Vec<blaze_lir::Value, Alloc<'static>>,
                                   sp_opt: Option<blaze_lir::Value>,
                                   do_narrow: bool,
                                   count: usize| {
                for _ in 0..count {
                    let x = pool[rng.next_usize(pool.len())];
                    let y = pool[rng.next_usize(pool.len())];
                    let z = pool[rng.next_usize(pool.len())];
                    let kind = rng.next_usize(18);
                    let res = match kind {
                        0 => {
                            // `Madd`: `Add(z, Mul(x, y))`
                            let m = b.binary(Op::Mul, Flags::NONE, x, y);
                            b.binary(Op::Add, Flags::NONE, m, z)
                        }
                        1 => {
                            // `Msub`: `Sub(z, Mul(x, y))`
                            let m = b.binary(Op::Mul, Flags::NONE, x, y);
                            b.binary(Op::Sub, Flags::NONE, z, m)
                        }
                        2 => {
                            // Shifted `Add` / `Sub`
                            let sh_amt = b.iconst(Ty::I64, u128::from((rng.next_u64() & 15) + 1));
                            let sh = if (rng.next_u64() & 1) == 0 {
                                b.binary(Op::Shl, Flags::NONE, y, sh_amt)
                            } else {
                                b.binary(Op::Lshr, Flags::NONE, y, sh_amt)
                            };
                            if (rng.next_u64() & 1) == 0 {
                                b.binary(Op::Add, Flags::NONE, x, sh)
                            } else {
                                b.binary(Op::Sub, Flags::NONE, x, sh)
                            }
                        }
                        3 => {
                            // `And/Or/Xor(x, Not(y))` (`bic`/`orn`/`eon`)
                            let ny = b.unary(Op::Not, Flags::NONE, y);
                            let bop = match rng.next_usize(3) {
                                0 => Op::And,
                                1 => Op::Or,
                                _ => Op::Xor,
                            };
                            b.binary(bop, Flags::NONE, x, ny)
                        }
                        4 => {
                            // `Ubfx`: `And(Lshr(x, s), (1 << w) - 1)`
                            let s = (rng.next_u64() & 31) + 1;
                            let w = (rng.next_u64() % 16) + 1;
                            let sv = b.iconst(Ty::I64, u128::from(s));
                            let mv = b.iconst(Ty::I64, u128::from((1u64 << w) - 1));
                            let shr = b.binary(Op::Lshr, Flags::NONE, x, sv);
                            b.binary(Op::And, Flags::NONE, shr, mv)
                        }
                        5 => {
                            // `Umin` / `Umax` / `Smin` / `Smax`
                            let mop = match rng.next_usize(4) {
                                0 => Op::Umin,
                                1 => Op::Umax,
                                2 => Op::Smin,
                                _ => Op::Smax,
                            };
                            b.binary(mop, Flags::NONE, x, y)
                        }
                        6 => {
                            // Fused `Icmp` + two contiguous sibling `Select`s!
                            let ic = int_conds[rng.next_usize(int_conds.len())];
                            let c = b.icmp(ic, x, y);
                            let s1 = b.select(Flags::NONE, c, x, z);
                            let s2 = b.select(Flags::NONE, c, z, y);
                            b.binary(Op::Add, Flags::NONE, s1, s2)
                        }
                        7 => {
                            // Materialized `I1` + `Select(c, 1, 0)` / `(0, 1)` + `Zext`
                            let ic = int_conds[rng.next_usize(int_conds.len())];
                            let c1 = b.icmp(ic, x, y);
                            let c2 = b.icmp(IntCond::Ne, y, z);
                            let both = b.binary(Op::And, Flags::NONE, c1, c2);
                            let k0 = b.iconst(Ty::I64, 0);
                            let k1 = b.iconst(Ty::I64, 1);
                            let s10 = b.select(Flags::NONE, both, k1, k0);
                            let s01 = b.select(Flags::NONE, both, k0, k1);
                            let k4 = b.iconst(Ty::I64, 4);
                            let sh = b.binary(Op::Shl, Flags::NONE, s01, k4);
                            b.binary(Op::Add, Flags::NONE, s10, sh)
                        }
                        8 => {
                            // Bitops: `Clz` / `Ctz` / `Popcnt` / `Bswap` / `Bitrev`
                            let uop = match rng.next_usize(5) {
                                0 => Op::Clz,
                                1 => Op::Ctz,
                                2 => Op::Popcnt,
                                3 => Op::Bswap,
                                _ => Op::Bitrev,
                            };
                            b.unary(uop, Flags::NONE, x)
                        }
                        9 => {
                            // `Rotl` / `Rotr` (constant & variable)
                            let rop = if (rng.next_u64() & 1) == 0 { Op::Rotl } else { Op::Rotr };
                            let amt = if (rng.next_u64() & 1) == 0 {
                                b.iconst(Ty::I64, u128::from((rng.next_u64() & 63).max(1)))
                            } else {
                                y
                            };
                            b.binary(rop, Flags::NONE, x, amt)
                        }
                        10 => {
                            // `Umulhi` / `Smulhi`
                            let mop = if (rng.next_u64() & 1) == 0 { Op::Umulhi } else { Op::Smulhi };
                            b.binary(mop, Flags::NONE, x, y)
                        }
                        11 => {
                            // Safe `Udiv` / `Urem` (divisor ORed with 1 so never zero)
                            let k1 = b.iconst(Ty::I64, 1);
                            let nz_y = b.binary(Op::Or, Flags::NONE, y, k1);
                            let dop = if (rng.next_u64() & 1) == 0 { Op::Udiv } else { Op::Urem };
                            b.binary(dop, Flags::NONE, x, nz_y)
                        }
                        12 => {
                            // `LogicalImm` & `AddImm`/`SubImm`
                            let imm = b.iconst(Ty::I64, u128::from((rng.next_u64() & 0xfff) | 1));
                            match rng.next_usize(4) {
                                0 => b.binary(Op::Add, Flags::NONE, x, imm),
                                1 => b.binary(Op::Sub, Flags::NONE, x, imm),
                                2 => b.binary(Op::Xor, Flags::NONE, x, imm),
                                _ => b.binary(Op::Or, Flags::NONE, x, imm),
                            }
                        }
                        13 | 14 if do_narrow => {
                            // Narrow `I8` / `I16` / `I32` arithmetic, shifts, `Sext`, `Zext`, `Icmp`!
                            let nty = match rng.next_usize(3) {
                                0 => Ty::I8,
                                1 => Ty::I16,
                                _ => Ty::I32,
                            };
                            let nx = b.convert(Op::Trunc, Flags::NONE, nty, x);
                            let ny = b.convert(Op::Trunc, Flags::NONE, nty, y);
                            let nres = match rng.next_usize(8) {
                                0 => b.binary(Op::Add, Flags::NONE, nx, ny),
                                1 => b.binary(Op::Sub, Flags::NONE, nx, ny),
                                2 => b.binary(Op::Mul, Flags::NONE, nx, ny),
                                3 => {
                                    let sh = b.iconst(nty, u128::from((rng.next_u64() % 7) + 1));
                                    b.binary(Op::Shl, Flags::NONE, nx, sh)
                                }
                                4 => {
                                    let sh = b.iconst(nty, u128::from((rng.next_u64() % 7) + 1));
                                    b.binary(Op::Lshr, Flags::NONE, nx, sh)
                                }
                                5 => {
                                    let sh = b.iconst(nty, u128::from((rng.next_u64() % 7) + 1));
                                    b.binary(Op::Ashr, Flags::NONE, nx, sh)
                                }
                                6 => b.binary(Op::Smin, Flags::NONE, nx, ny),
                                _ => {
                                    let ic = int_conds[rng.next_usize(int_conds.len())];
                                    let nc = b.icmp(ic, nx, ny);
                                    b.select(Flags::NONE, nc, nx, ny)
                                }
                            };
                            if (rng.next_u64() & 1) == 0 {
                                b.convert(Op::Zext, Flags::NONE, Ty::I64, nres)
                            } else {
                                b.convert(Op::Sext, Flags::NONE, Ty::I64, nres)
                            }
                        }
                        15 | 16 if sp_opt.is_some() => {
                            // Stack `Slot` store + load (both `BaseOff` and `ScaledIdx`!)
                            let sp = must_some_msg(sp_opt, "checked Some");
                            let idx = u64::try_from(rng.next_usize(4)).unwrap_or(0);
                            let off_i32 = i32::try_from(idx * 8).unwrap_or(0);
                            b.store(Flags::NONE, x, sp, off_i32, MemAttrs::aligned(3));
                            if (rng.next_u64() & 1) == 0 {
                                // `PtrAdd(sp, Shl(idx_masked, 3))` -> `ScaledIdx`!
                                let k3 = b.iconst(Ty::I64, 3);
                                let idx_m = b.binary(Op::And, Flags::NONE, y, k3);
                                let scaled = b.binary(Op::Shl, Flags::NONE, idx_m, k3);
                                let addr = b.ptr_add(Flags::NONE, sp, scaled);
                                b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3))
                            } else {
                                let k_off = b.iconst(Ty::I64, u128::from(idx * 8));
                                let addr = b.ptr_add(Flags::NONE, sp, k_off);
                                b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3))
                            }
                        }
                        _ => {
                            // General `Ashr` / `Lshr` / `Shl` / `Neg`
                            let vop = match rng.next_usize(3) {
                                0 => Op::Shl,
                                1 => Op::Lshr,
                                _ => Op::Ashr,
                            };
                            b.binary(vop, Flags::NONE, x, y)
                        }
                    };
                    pool.push(res);
                }
            };

            let entry_ops = 6 + rng.next_usize(8);
            emit_random_ops(&mut b, &mut rng, &mut pool64, slot_ptr, has_narrow, entry_ops);

            if let (Some(h_blk), Some(a_blk), Some(b_blk), Some(e_blk)) =
                (header, body_a, body_b, exit)
            {
                let trip = b.iconst(Ty::I64, u128::from((rng.next_u64() % 12) + 2));
                let init_acc = pool64[pool64.len() - 1];
                let init_alt = pool64[pool64.len() - 2];
                b.jump((h_blk, &[trip, init_acc, init_alt]));

                b.begin(h_blk);
                let rem = b.param(Ty::I64);
                let acc = b.param(Ty::I64);
                let alt = b.param(Ty::I64);
                let k0 = b.iconst(Ty::I64, 0);
                let done = b.icmp(IntCond::Eq, rem, k0);
                // Conditional branch with block arg on exit edge (tests `Br` edge splitting!).
                let k1 = b.iconst(Ty::I64, 1);
                let bit0 = b.binary(Op::And, Flags::NONE, acc, k1);
                let go_a = b.icmp(IntCond::Eq, bit0, k0);
                let mid_blk = b.create_block(BlockKind::Normal);
                b.br(Flags::NONE, done, (e_blk, &[acc]), (mid_blk, &[]));

                b.begin(mid_blk);
                b.br(Flags::NONE, go_a, (a_blk, &[acc]), (b_blk, &[alt]));

                // Arm A: random ops + loop back-edge swapping `(acc, alt)`!
                b.begin(a_blk);
                let arm_a_in = b.param(Ty::I64);
                let mut pool_a: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(16, alloc);
                pool_a.push(arm_a_in);
                pool_a.push(alt);
                pool_a.push(rem);
                pool_a.push(p2);
                emit_random_ops(&mut b, &mut rng, &mut pool_a, slot_ptr, has_narrow, 4);
                let next_acc_a = pool_a[pool_a.len() - 1];
                let next_rem_a = b.binary(Op::Sub, Flags::NONE, rem, k1);
                b.jump((h_blk, &[next_rem_a, next_acc_a, acc]));

                // Arm B: random ops + loop back-edge!
                b.begin(b_blk);
                let arm_b_in = b.param(Ty::I64);
                let mut pool_b: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(16, alloc);
                pool_b.push(arm_b_in);
                pool_b.push(acc);
                pool_b.push(rem);
                pool_b.push(p3);
                emit_random_ops(&mut b, &mut rng, &mut pool_b, slot_ptr, has_narrow, 4);
                let next_acc_b = pool_b[pool_b.len() - 1];
                let next_rem_b = b.binary(Op::Sub, Flags::NONE, rem, k1);
                b.jump((h_blk, &[next_rem_b, alt, next_acc_b]));

                b.begin(e_blk);
                let final_v = b.param(Ty::I64);
                let out_v = if let Some(sp) = slot_ptr {
                    let s0 = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
                    b.binary(Op::Xor, Flags::NONE, final_v, s0)
                } else {
                    final_v
                };
                b.ret(&[out_v]);
            } else {
                let mut final_v = pool64[pool64.len() - 1];
                if let Some(sp) = slot_ptr {
                    let s0 = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
                    final_v = b.binary(Op::Xor, Flags::NONE, final_v, s0);
                }
                b.ret(&[final_v]);
            }

            let func = b
                .finish_checked()
                .unwrap_or_else(|e| panic!("random program {prog_idx} failed build: {e:?}"));
            let verified = verify(func.view())
                .unwrap_or_else(|e| panic!("random program {prog_idx} failed verify: {e:?}"));

            let (emitted, _clobbers, _stats) =
                emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc)
                    .unwrap_or_else(|e| panic!("random program {prog_idx} failed misel: {e:?}"));

            assert!(!emitted.code.is_empty(), "program {prog_idx} produced empty code");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `(u64, u64, u64, u64) -> u64`.
                let f: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
                let test_inputs: [(u64, u64, u64, u64); 4] = [
                    (0, 1, 2, 3),
                    (7, 13, 29, 97),
                    (0xffff_ffff_ffff_fffe, 0x8000_0000_0000_0001, 0x00ff_00ff_00ff_00ff, 42),
                    (
                        rng.next_u64(),
                        rng.next_u64(),
                        rng.next_u64(),
                        rng.next_u64(),
                    ),
                ];
                for &(a0, a1, a2, a3) in &test_inputs {
                    let got = f(a0, a1, a2, a3);
                    let want = eval_u64(func.view(), &[a0, a1, a2, a3], alloc);
                    assert_eq!(
                        got, want,
                        "program {prog_idx} diverged on ({a0:#x}, {a1:#x}, {a2:#x}, {a3:#x})"
                    );
                }
            }
        }
    }

    #[test]
    fn misel_emits_copysign_fence_and_executes_fp_pipeline() {
        let alloc = test_alloc();

        // Both selectors use the same bit-preserving copysign emitter.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64), Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::F64);
            let y = b.param(Ty::F64);
            let c = b.binary(Op::Fcopysign, Flags::NONE, x, y);
            b.ret(&[c]);
            let func = must_ok_msg(b.finish_checked(), "fcopysign LIR builds");
            let verified = must_ok_msg(verify(func.view()), "fcopysign LIR verifies");
            let (emitted, _, _) = must_ok_msg(
                emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit Op::Fcopysign",
            );
            assert!(!emitted.code.is_empty());
        }
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            b.fence(Flags::NONE.with_ordering(Ordering::SeqCst));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "fence LIR builds");
            let verified = must_ok_msg(verify(func.view()), "fence LIR verifies");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit Op::Fence");
            assert!(!emitted.code.is_empty());
        }

        // 2. Scalar FP (`F64` arithmetic, `Fma`, `Fcmp`, `Select`, `FptoSi`, `SitoFp`) executes cleanly.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let fa = b.param(Ty::F64);
            let fb = b.param(Ty::F64);
            let n = b.param(Ty::I64);
            let fn_val = b.convert(Op::SitoFp, Flags::NONE, Ty::F64, n);
            let fma = b.ternary(Op::Fma, Flags::NONE, fa, fb, fn_val);
            let neg_fma = b.unary(Op::Fneg, Flags::NONE, fma);
            let cmp = b.fcmp(FloatCond::Ogt, fma, fb);
            let chosen = b.select(Flags::NONE, cmp, fma, neg_fma);
            let out = b.convert(Op::FptoSi, Flags::NONE, Ty::I64, chosen);
            b.ret(&[out]);

            let func = must_ok_msg(b.finish_checked(), "FP LIR builds");
            let verified = must_ok_msg(verify(func.view()), "FP LIR verifies");
            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel FP pipeline must emit cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `(f64, f64, i64) -> i64`.
                let f: extern "C" fn(f64, f64, i64) -> i64 = unsafe { exec.as_fn() };
                for &(a, bv, n_i) in &[(2.5f64, 4.0f64, 3i64), (-1.5, 2.0, -5), (0.0, 1.0, 10)] {
                    let got = f(a, bv, n_i);
                    let want = eval_u64(
                        func.view(),
                        &[a.to_bits(), bv.to_bits(), n_i.cast_unsigned()],
                        alloc,
                    ).cast_signed();
                    assert_eq!(got, want, "FP pipeline diverged on ({a}, {bv}, {n_i})");
                }
            }
        }
    }

    #[test]
    fn misel_extends_narrow_call_arguments_and_returns_at_the_abi_boundary() {
        use super::{Ext, MOp};
        let alloc = test_alloc();
        for ty in [Ty::I1, Ty::I8, Ty::I16, Ty::I32] {
            for ext in [Ext::Sext, Ext::Zext] {
                let lane = Param { ext, ..Param::of(ty) };
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), lane], &[lane]);
                let callee = b.sig(Conv::C, Variadic::No, &[lane; 9], &[lane]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let target = b.param(Ty::PTR);
                let x = b.param(ty);
                let result = b.call_indirect(Flags::NONE, target, callee, &[x; 9]);
                b.ret(&[result]);
                let func = must_ok(b.finish_checked());
                let verified = must_ok(verify(func.view()));
                let view = verified.view();
                let layout = super::compute_block_layout(&view, alloc);
                let sel = must_ok(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc));
                // Before optimization each of x0..x7, the stacked argument, and the
                // returned result has its own conversion from zero-extended SSA.
                let mut signed = 0;
                for &op in sel.mfunc.ops.iter() {
                    if let MOp::Sbfm { immr: 0, imms, wide: true, .. } = op {
                        assert_eq!(u32::from(imms) + 1, super::int_bits(ty));
                        signed += 1;
                    }
                }
                assert_eq!(signed, if ext == Ext::Sext { 10 } else { 0 }, "{ty:?} {ext:?}");
            }
        }
    }

    #[test]
    fn misel_sret_x8_incoming_and_outgoing_on_apple_silicon() {
        let alloc = test_alloc();

        // 1. Incoming `ParamKind::Sret` in `X8` + two `I64` args in `X0`, `X1`:
        // writes `{ a + b, a ^ b, a.saturating_sub(b) }` into the 24-byte struct at `X8`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sret_param = Param { kind: ParamKind::Sret, ..Param::of(Ty::PTR) };
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[sret_param, Param::of(Ty::I64), Param::of(Ty::I64)],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let out_ptr = b.param(Ty::PTR);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let sum = b.binary(Op::Add, Flags::NONE, a, bv);
            let xored = b.binary(Op::Xor, Flags::NONE, a, bv);
            let usub = b.binary(Op::UsubSat, Flags::NONE, a, bv);
            b.store(Flags::NONE, sum, out_ptr, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, xored, out_ptr, 8, MemAttrs::aligned(3));
            b.store(Flags::NONE, usub, out_ptr, 16, MemAttrs::aligned(3));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "sret callee LIR builds");
            let verified = must_ok_msg(verify(func.view()), "sret callee LIR verifies");
            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit sret callee cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                #[repr(C)]
                #[derive(PartialEq, Eq, Debug)]
                struct Out24 {
                    f0: u64,
                    f1: u64,
                    f2: u64,
                }
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function returning a 24-byte composite via `X8` (`sret`).
                let f: extern "C" fn(u64, u64) -> Out24 = unsafe { exec.as_fn() };
                for &(av, bval) in &[(10u64, 3u64), (3, 10), (0, 0), (u64::MAX, 42)] {
                    let got = f(av, bval);
                    let want = Out24 {
                        f0: av.wrapping_add(bval),
                        f1: av ^ bval,
                        f2: av.saturating_sub(bval),
                    };
                    assert_eq!(got, want, "sret X8 diverged on ({av:#x}, {bval:#x})");
                }
            }
        }

        // 2. Outgoing `Op::Call` with `ParamKind::Sret` + 8 regular GPR args (verifies `Sret`
        // uses `X8` without pushing the 8th regular GPR arg onto the stack!).
        {
            struct OneFuncNames;
            impl Names for OneFuncNames {
                fn name(&self, of: Outside) -> Option<Named<'_>> {
                    match of {
                        Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("test_sret_callee"))),
                        Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                        | Outside::TlsDesc | Outside::TlsGetter => None,
                    }
                }
                fn routines(&self) -> RoutinePlaces {
                    RoutinePlaces::NONE
                }
            }
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sret_param = Param { kind: ParamKind::Sret, ..Param::of(Ty::PTR) };
            let callee_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[
                    sret_param,
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                ],
                &[],
            );
            let caller_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(caller_sig);
            let slot = b.slot(24, 3, SlotKind::Temp);
            let callee_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let sp = b.slot_addr(slot);
            let _ = b.call(Flags::NONE, callee_ref, callee_sig, &[sp, x, x, x, x, x, x, x, x]);
            let v0 = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
            b.ret(&[v0]);

            let func = must_ok_msg(b.finish_checked(), "sret caller LIR builds");
            let verified = must_ok_msg(verify(func.view()), "sret caller LIR verifies");
            let mut opts = default_opts();
            opts.call_mode = CallMode::GotSlot;
            let (mut emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &OneFuncNames, opts, alloc), "misel must emit outgoing sret call cleanly");
            assert!(!emitted.code.is_empty());
            must_ok_msg(blaze_tier::record::declare(&mut emitted, &blaze_tier::record::BasicDeclares), "declare");
            must_ok_msg(blaze_tier::record::seal(emitted), "sret caller bzcode10 must seal");
        }
    }

    #[test]
    fn misel_saturating_arith_all_widths_matches_eval_on_apple_silicon() {
        let alloc = test_alloc();
        let ops = [Op::UsubSat, Op::UaddSat, Op::SaddSat, Op::SsubSat];
        let widths = [Ty::I8, Ty::I16, Ty::I32, Ty::I64];

        for &op in &ops {
            for &ty in &widths {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(Ty::I64), Param::of(Ty::I64)],
                    &[Param::of(Ty::I64)],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let a64 = b.param(Ty::I64);
                let b64 = b.param(Ty::I64);
                let (la, lb) = if ty == Ty::I64 {
                    (a64, b64)
                } else {
                    (
                        b.convert(Op::Trunc, Flags::NONE, ty, a64),
                        b.convert(Op::Trunc, Flags::NONE, ty, b64),
                    )
                };
                let sat = b.binary(op, Flags::NONE, la, lb);
                let out = if ty == Ty::I64 {
                    sat
                } else {
                    b.convert(Op::Zext, Flags::NONE, Ty::I64, sat)
                };
                b.ret(&[out]);

                let func = must_ok_msg(b.finish_checked(), "sat arith LIR builds");
                let verified = must_ok_msg(verify(func.view()), "sat arith LIR verifies");
                let (emitted, _clobbers, _stats) =
                    must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit saturating op");
                assert!(!emitted.code.is_empty());

                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                {
                    let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                    // SAFETY: Valid AAPCS64 function `(u64, u64) -> u64`.
                    let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
                    let edges: [u64; 14] = [
                        0,
                        1,
                        2,
                        100,
                        127,
                        128,
                        255,
                        32_767,
                        32_768,
                        65_535,
                        0x7fff_ffff,
                        0x8000_0000,
                        0xffff_ffff,
                        u64::MAX,
                    ];
                    let extra: [(u64, u64); 6] = [
                        (0x7fff_ffff_ffff_ffff, 1),
                        (0x8000_0000_0000_0000, 1),
                        (0x8000_0000_0000_0000, u64::MAX),
                        (0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000),
                        (0xffff_ffff_ffff_fffe, 5),
                        (5, 10),
                    ];
                    for &av in &edges {
                        for &bv in &edges {
                            let got = f(av, bv);
                            let want = eval_u64(func.view(), &[av, bv], alloc);
                            assert_eq!(
                                got, want,
                                "sat {op:?}/{ty:?} diverged on ({av:#x}, {bv:#x})"
                            );
                        }
                    }
                    for &(av, bv) in &extra {
                        let got = f(av, bv);
                        let want = eval_u64(func.view(), &[av, bv], alloc);
                        assert_eq!(
                            got, want,
                            "sat {op:?}/{ty:?} diverged on ({av:#x}, {bv:#x})"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn misel_overflow_and_project_all_widths_matches_eval_on_apple_silicon() {
        let alloc = test_alloc();
        let ops = [
            Op::UaddOverflow,
            Op::UsubOverflow,
            Op::SaddOverflow,
            Op::SsubOverflow,
            Op::UmulOverflow,
            Op::SmulOverflow,
        ];
        let widths = [Ty::I8, Ty::I16, Ty::I32, Ty::I64];

        for &op in &ops {
            for &ty in &widths {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(Ty::I64), Param::of(Ty::I64)],
                    &[Param::of(Ty::I64)],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let a64 = b.param(Ty::I64);
                let b64 = b.param(Ty::I64);
                let (la, lb) = if ty == Ty::I64 {
                    (a64, b64)
                } else {
                    (
                        b.convert(Op::Trunc, Flags::NONE, ty, a64),
                        b.convert(Op::Trunc, Flags::NONE, ty, b64),
                    )
                };
                let pair = b.overflow(op, la, lb);
                let val = b.project(pair, 0);
                let ovf = b.project(pair, 1);
                let val64 = if ty == Ty::I64 {
                    val
                } else {
                    b.convert(Op::Zext, Flags::NONE, Ty::I64, val)
                };
                let ovf64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, ovf);
                // Pack `(val64.rotate_left(1)) ^ (ovf64 * 0x5555)` to check BOTH projected value and flag!
                let k1 = b.iconst(Ty::I64, 1);
                let rot = b.binary(Op::Rotl, Flags::NONE, val64, k1);
                let tag = b.iconst(Ty::I64, 0x5555);
                let ovf_mix = b.binary(Op::Mul, Flags::NONE, ovf64, tag);
                let out = b.binary(Op::Xor, Flags::NONE, rot, ovf_mix);
                b.ret(&[out]);

                let func = must_ok_msg(b.finish_checked(), "overflow LIR builds");
                let verified = must_ok_msg(verify(func.view()), "overflow LIR verifies");
                let (emitted, _clobbers, _stats) =
                    must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit overflow + project");
                assert!(!emitted.code.is_empty());

                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                {
                    let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                    // SAFETY: Valid AAPCS64 function `(u64, u64) -> u64`.
                    let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
                    let vals: [u64; 12] = [
                        0,
                        1,
                        2,
                        16,
                        127,
                        128,
                        255,
                        32_768,
                        0x7fff_ffff,
                        0x8000_0000,
                        0x7fff_ffff_ffff_ffff,
                        u64::MAX,
                    ];
                    for &av in &vals {
                        for &bv in &vals {
                            let got = f(av, bv);
                            let want = eval_u64(func.view(), &[av, bv], alloc);
                            assert_eq!(
                                got, want,
                                "overflow {op:?}/{ty:?} diverged on ({av:#x}, {bv:#x})"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn misel_switch_linear_and_binary_with_edge_args_matches_eval_on_apple_silicon() {
        let alloc = test_alloc();

        // 10-case switch (> 4 -> exercises iterative binary search AND linear leaves AND edge ParallelCopy!).
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);
        let mut case_blks: Vec<blaze_lir::Block, Alloc<'static>> = Vec::with_capacity_in(10, alloc);
        for _ in 0..10 {
            case_blks.push(b.create_block(BlockKind::Normal));
        }
        let def_blk = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let scrut = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let k_def = b.iconst(Ty::I64, 999);
        let k_c0 = b.iconst(Ty::I64, 11);
        let k_c5 = b.iconst(Ty::I64, 55);
        let k_c9 = b.iconst(Ty::I64, 99);
        let case_keys: [u128; 10] = [0, 1, 3, 7, 15, 42, 100, 4096, 70_000, 0xdead_beef_0000_0001];
        let cases_arr: [(u128, (blaze_lir::Block, &[blaze_lir::Value])); 10] = [
            (case_keys[0], (case_blks[0], &[k_c0])),
            (case_keys[1], (case_blks[1], &[x])),
            (case_keys[2], (case_blks[2], &[])),
            (case_keys[3], (case_blks[3], &[])),
            (case_keys[4], (case_blks[4], &[])),
            (case_keys[5], (case_blks[5], &[k_c5])),
            (case_keys[6], (case_blks[6], &[])),
            (case_keys[7], (case_blks[7], &[])),
            (case_keys[8], (case_blks[8], &[])),
            (case_keys[9], (case_blks[9], &[k_c9])),
        ];
        b.switch(scrut, (def_blk, &[k_def]), &cases_arr);

        for idx in 0usize..10usize {
            b.begin(case_blks[idx]);
            let base = if matches!(idx, 0 | 1 | 5 | 9) {
                b.param(Ty::I64)
            } else {
                b.iconst(Ty::I64, u128::try_from((idx + 1) * 100).unwrap_or(0))
            };
            let res = b.binary(Op::Add, Flags::NONE, base, x);
            b.jump((join, &[res]));
        }
        b.begin(def_blk);
        let d_arg = b.param(Ty::I64);
        let d_res = b.binary(Op::Xor, Flags::NONE, d_arg, x);
        b.jump((join, &[d_res]));

        b.begin(join);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        let func = must_ok_msg(b.finish_checked(), "switch LIR builds");
        let verified = must_ok_msg(verify(func.view()), "switch LIR verifies");
        let (emitted, _clobbers, _stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit 10-case switch");
        assert!(!emitted.code.is_empty());

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function `(u64, u64) -> u64`.
            let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
            let probes: [u64; 17] = [
                0,
                1,
                2,
                3,
                5,
                7,
                15,
                16,
                42,
                99,
                100,
                4096,
                4097,
                70_000,
                0xdead_beef_0000_0000,
                0xdead_beef_0000_0001,
                u64::MAX,
            ];
            for &p in &probes {
                let got = f(p, 17);
                let want = eval_u64(func.view(), &[p, 17], alloc);
                assert_eq!(got, want, "switch diverged on scrut={p:#x}");
            }
        }
    }

    #[test]
    fn misel_data_addr_func_addr_and_relro_convert_to_code_record() {
        let alloc = test_alloc();
        struct TestNames;
        impl Names for TestNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Static(0) => Some(Named::Symbol(Symbol::of_name("test_static_0"))),
                    Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("test_func_0"))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let data_ref = b.data(&[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88], 3, &[]);
        let static_ref = b.reference(RefKind::Static, 0);
        let func_ref = b.reference(RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p_data = b.data_addr(data_ref);
        let p_static = b.data_addr(static_ref);
        let p_func = b.func_addr(func_ref);
        let a0 = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p_data);
        let a1 = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p_static);
        let a2 = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p_func);
        let s0 = b.binary(Op::Xor, Flags::NONE, a0, a1);
        let s1 = b.binary(Op::Xor, Flags::NONE, s0, a2);
        b.ret(&[s1]);

        let func = must_ok_msg(b.finish_checked(), "data_addr/func_addr LIR builds");
        let verified = must_ok_msg(verify(func.view()), "data_addr/func_addr LIR verifies");
        let mut opts = default_opts();
        opts.call_mode = CallMode::GotSlot;
        let (emitted, _clobbers, _stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &TestNames, opts, alloc), "misel must emit data_addr + func_addr cleanly");

        assert_eq!(&emitted.relro[..8], &[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]);
        assert_eq!(emitted.relocs.len(), 6, "expected 3 adjacent reloc pairs");
        assert_eq!(emitted.relocs[0].kind, RelocKind::Page21);
        assert_eq!(emitted.relocs[0].target, OWN_RELRO);
        assert_eq!(emitted.relocs[1].kind, RelocKind::PageOff12 { scale: 0 });
        assert_eq!(emitted.relocs[1].at, emitted.relocs[0].at + 4);
        assert_eq!(emitted.relocs[2].kind, RelocKind::GotPage21);
        assert_eq!(emitted.relocs[3].kind, RelocKind::GotPageOff12);
        assert_eq!(emitted.relocs[3].at, emitted.relocs[2].at + 4);
        assert_eq!(emitted.relocs[4].kind, RelocKind::GotPage21);
        assert_eq!(emitted.relocs[5].kind, RelocKind::GotPageOff12);
        assert_eq!(emitted.relocs[5].at, emitted.relocs[4].at + 4);

        let mut emitted = emitted;
        must_ok_msg(blaze_tier::record::declare(&mut emitted, &blaze_tier::record::BasicDeclares), "declare");
        assert!(blaze_tier::record::seal(emitted).is_ok(), "bzcode10 with Relro + GotPage relocs must seal");
    }

    #[test]
    fn misel_prefetch_intrinsic_and_trunc_zero_mov_alias_on_apple_silicon() {
        let alloc = test_alloc();

        // 1. `blaze.prefetch.r1` emits `prfm pldl1keep` and runs cleanly on a real pointer.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let intr_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let intr = b.intrinsic("blaze.prefetch.r1", intr_sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let _ = b.target_intrinsic(intr, &[ptr]);
            let val = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
            b.ret(&[val]);

            let func = must_ok_msg(b.finish_checked(), "prefetch LIR builds");
            let verified = must_ok_msg(verify(func.view()), "prefetch LIR verifies");
            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit blaze.prefetch.r1 cleanly");

            // Verify a `prfm pldl1keep, [xn, #0]` instruction (`0xf980_0000` with `Rt = 0`) is present!
            let mut saw_prfm = false;
            let mut off = 0usize;
            while off + 4 <= emitted.code.len() {
                let w = u32::from_le_bytes([
                    emitted.code[off],
                    emitted.code[off + 1],
                    emitted.code[off + 2],
                    emitted.code[off + 3],
                ]);
                if (w & 0xffc0_001f) == 0xf980_0000 {
                    saw_prfm = true;
                    break;
                }
                off += 4;
            }
            assert!(saw_prfm, "expected prfm pldl1keep in emitted machine code");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(*const u64) -> u64`.
                let f: extern "C" fn(*const u64) -> u64 = unsafe { exec.as_fn() };
                let sample: u64 = 0xcafe_babe_dead_beef;
                assert_eq!(f(&raw const sample), sample);
            }
        }

        // 2. `Op::Trunc(I64 -> I32)` after `Op::Lshr(..., 32)` aliases zero-cost (NO redundant `mov w, w`!).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let k32 = b.iconst(Ty::I64, 32);
            let hi = b.binary(Op::Lshr, Flags::NONE, x, k32);
            let tr = b.convert(Op::Trunc, Flags::NONE, Ty::I32, hi);
            b.ret(&[tr]);

            let func = must_ok_msg(b.finish_checked(), "lshr+trunc LIR builds");
            let verified = must_ok_msg(verify(func.view()), "lshr+trunc LIR verifies");
            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit lshr+trunc cleanly");

            // Exact 2 instructions: `lsr x0, x0, #32; ret` (8 bytes, ZERO redundant `mov w0, w0`!).
            assert_eq!(
                emitted.code.len(),
                8,
                "expected 2 instructions (`lsr` + `ret`), got {} bytes",
                emitted.code.len()
            );

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64) -> u32`.
                let f: extern "C" fn(u64) -> u32 = unsafe { exec.as_fn() };
                for &xv in &[0u64, 0x1234_5678_9abc_def0, u64::MAX, 0x8000_0001_0000_0000] {
                    let got = u64::from(f(xv));
                    let want = eval_u64(func.view(), &[xv], alloc);
                    assert_eq!(got, want, "lshr+trunc diverged on {xv:#x}");
                }
            }
        }
    }

    #[test]
    fn misel_out_of_order_dominator_layout_avoids_undefined_vreg_on_apple_silicon() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let b_def = b.create_block(BlockKind::Normal);
        let b_use = b.create_block(BlockKind::Cold);
        let b_alt = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let c = b.param(Ty::I64);
        b.jump((b_def, &[]));

        // `b_def` strictly dominates `b_use` and defines:
        // - a normal arithmetic VReg (`sum`),
        // - a zero-mov `Trunc(I64 -> I32)` alias (`tr`),
        // - a `FromExposed` + `PtrAddr` alias chain (`addr`),
        // - an `UaddOverflow` projected in `b_def` (`ovf1_val`),
        // - an `UaddOverflow` projected ONLY in `b_use` (`ovf2`, testing lazy `ovf_pair`),
        // - a materialized `Select(cmp, 1, 0)` I1 value (`sel_i1`).
        b.begin(b_def);
        let k0 = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        let k2 = b.iconst(Ty::I64, 2);
        let k32 = b.iconst(Ty::I64, 32);
        let sum = b.binary(Op::Add, Flags::NONE, a, bv);
        let hi = b.binary(Op::Lshr, Flags::NONE, sum, k32);
        let tr = b.convert(Op::Trunc, Flags::NONE, Ty::I32, hi);
        let p = b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, c);
        let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
        let ovf1 = b.overflow(Op::UaddOverflow, a, bv);
        let ovf1_val = b.project(ovf1, 0);
        let ovf2 = b.overflow(Op::UaddOverflow, bv, sum);
        let cmp = b.icmp(IntCond::Ugt, a, bv);
        let sel_i1 = b.select(Flags::NONE, cmp, k1, k0);
        let bit = b.binary(Op::And, Flags::NONE, sum, k2);
        let go_use = b.icmp(IntCond::Eq, bit, k0);
        b.br(Flags::NONE, go_use, (b_use, &[]), (b_alt, &[]));

        // `b_use` is laid out BEFORE `b_def` below to trigger forward VReg references on every form.
        b.begin(b_use);
        let tr64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, tr);
        let ovf2_val = b.project(ovf2, 0);
        let ovf2_flag = b.project(ovf2, 1);
        let ovf2_flag64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, ovf2_flag);
        let x0 = b.binary(Op::Xor, Flags::NONE, sum, tr64);
        let x1 = b.binary(Op::Xor, Flags::NONE, x0, addr);
        let x2 = b.binary(Op::Xor, Flags::NONE, x1, ovf1_val);
        let x3 = b.binary(Op::Xor, Flags::NONE, x2, ovf2_val);
        let x4 = b.binary(Op::Add, Flags::NONE, x3, ovf2_flag64);
        let out_use = b.binary(Op::Add, Flags::NONE, x4, sel_i1);
        b.ret(&[out_use]);

        b.begin(b_alt);
        let out_alt = b.binary(Op::Xor, Flags::NONE, sum, ovf1_val);
        b.ret(&[out_alt]);

        let func = must_ok_msg(b.finish_checked(), "out-of-order dominator LIR builds");
        let verified = must_ok_msg(verify(func.view()), "out-of-order dominator LIR verifies");

        // 1. Default full pipeline must succeed.
        let _ = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "default emit_mfunc_ssa_a64 must succeed");

        // 2. Hostile Ext-TSP layout: place `b_use` (block 2) BEFORE its dominator `b_def` (block 1)!
        let view = verified.view();
        let mut layout = super::compute_block_layout(&view, alloc);
        layout.order_mut().copy_from_slice(&[0, 2, 1, 3]);

        let mut sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa with dominated-before-dominator order must succeed");
        must_ok_msg(super::mverify(&sel.mfunc), "pre-mopt mverify must succeed");

        let target_model = super::TargetModel::from_machine(MAC_ARM64);
        let _ = super::optimize_mfunc(&mut sel.mfunc, alloc);
        must_ok_msg(super::mverify(&sel.mfunc), "post-mopt_pre mverify must succeed");
        let _ = super::schedule_mfunc(&mut sel.mfunc, target_model, alloc);
        must_ok_msg(super::mverify(&sel.mfunc), "post-msched_pre mverify must succeed");

        let mra_out = must_ok_msg(super::allocate_mfunc(
            &mut sel.mfunc,
            super::MRaOpts {
                allow_x29_leaf: !sel.has_calls && !sel.uses_fp,
                scratch_gpr_order: None,
                block_weights: sel.block_weights.as_slice(),
                call_clobbers: &[],
                spill_base_off: sel.spill_base_off,
                spill_base_reg: super::PReg::Sp,
                fast_mode: false,
                reserved_gprs: 0,
                verify_ir: true,
            },
            alloc,
        ), "mra must not fail with UndefinedVReg on dominated-before-dominator layout");

        let frame_info = must_ok_msg(super::insert_prologue_epilogue(
            &mut sel.mfunc,
            &mra_out,
            sel.spill_base_off,
            sel.most_slot_align,
            sel.has_calls,
            false,
            false,
            false,
            sel.ret_gpr_mask,
            sel.ret_fp_mask,
            sel.incoming_stack_params.as_slice(),
            alloc,
        ), "prologue/epilogue insertion must succeed");

        let _ = super::optimize_mfunc(&mut sel.mfunc, alloc);
        let _ = super::schedule_mfunc(&mut sel.mfunc, target_model, alloc);
        must_ok_msg(super::mverify(&sel.mfunc), "post-RA mverify must succeed");
        let encoded = must_ok_msg(crate::opt::mfunc::mencode(&sel.mfunc, alloc), "mencode must succeed");
        let emitted = must_ok_msg(super::build_emitted(
            &sel.mfunc,
            &encoded,
            frame_info.layout,
            sel.targets,
            sel.relro,
            sel.trap_kinds.as_slice(),
            sel.unwind_entries.as_slice(),
            &[],
            &[],
            &[],
            &[],
            None,
            view.len(),
            alloc,
        ), "build_emitted must succeed");
        assert!(!emitted.code.is_empty());

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, u64, u64) -> u64`.
            let f: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
            let cases: &[(u64, u64, u64)] = &[
                (0x1000_0000_0000_0004, 0x0000_0001_0000_0004, 0xdead_beef_cafe_0001), // b_use, a > b, no ovf
                (0x0000_0000_0000_0004, 0x2000_0000_0000_0004, 0x1234_5678_9abc_def0), // b_use, a <= b, no ovf
                (u64::MAX - 3, 4, 0xfeed_face_0000_0007),                                // b_use, ovf1 wraps, ovf2 wraps
                (0xffff_ffff_ffff_fff0, 0x8000_0000_0000_0010, 0x55aa_55aa_55aa_55aa), // b_use, ovf2 carries
                (1, 1, 0x9999_8888_7777_6666),                                          // b_alt (`sum & 2 != 0`)
            ];
            for &(av, bval, cv) in cases {
                let got = f(av, bval, cv);
                let want = eval_u64(func.view(), &[av, bval, cv], alloc);
                assert_eq!(got, want, "out-of-order dominator layout diverged on ({av:#x}, {bval:#x}, {cv:#x})");
            }
        }
    }

    #[test]
    fn misel_i128_block_param_and_q128_mixed_select() {
        let alloc = test_alloc();
        let vec_ty = must_some_msg(Ty::vector(Scalar::I64, 2), "<2 x i64>");
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let next = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let flag = b.param(Ty::I64);
        let src = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let vector = b.load(vec_ty, Flags::NONE, src, 0, MemAttrs::aligned(0));
        let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I128, vector);
        b.jump((next, &[bits]));

        b.begin(next);
        let pair = b.param(Ty::I128);
        let q = b.load(Ty::I128, Flags::NONE, src, 16, MemAttrs::aligned(0));
        let zero = b.iconst(Ty::I64, 0);
        let cond = b.icmp(IntCond::Ne, flag, zero);
        let picked = b.select(Flags::NONE, cond, pair, q);
        let result = b.convert(Op::Bitcast, Flags::NONE, vec_ty, picked);
        b.store(Flags::NONE, result, dst, 0, MemAttrs::aligned(0));
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "build mixed i128 select");
        let verified = must_ok_msg(verify(func.view()), "verify mixed i128 select");
        let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "emit mixed i128 select and pack");
        assert!(!emitted.code.is_empty());
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "map mixed select");
            // SAFETY: The C signature matches the LIR. Both loads and the store fit the arrays.
            let f: extern "C" fn(u64, *const u64, *mut u64) = unsafe { exec.as_fn() };
            let input: [u64; 4] = [
                0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 0x8000_0000_0000_0001, 0x7654_3210_abcd_ef01,
            ];
            for (flag, expected) in [(1, [input[0], input[1]]), (0, [input[2], input[3]])] {
                let mut output = [0u64; 2];
                f(flag, input.as_ptr(), output.as_mut_ptr());
                assert_eq!(output, expected, "mixed i128 select with flag {flag}");
            }
        }
    }

    #[test]
    fn volatile_i128_pair_store_and_unused_load_keep_their_full_width() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I128)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let pair = b.param(Ty::I128);
        b.store(Flags::VOLATILE, pair, ptr, 512, MemAttrs::aligned(0));
        let _unused = b.load(Ty::I128, Flags::VOLATILE, ptr, 512, MemAttrs::aligned(0));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "volatile i128 LIR");
        let view = func.view();
        let baseline = must_ok_msg(crate::tests::emitted(view, &[]), "baseline quad accesses");
        let (opt, _, _) = must_ok_msg(emit_mfunc_ssa_a64(must_ok(verify(view)), &NoNames, default_opts(), alloc), "optimized quad accesses");
        for bytes in [baseline.bytes.as_slice(), opt.code.as_slice()] {
            // Match the target displacement, excluding unrelated stack traffic.
            let mut accesses = bytes.chunks_exact(4).filter_map(|chunk| {
                let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]) & !0x3ff;
                (word == crate::enc::str_q(0, 0, 32) || word == crate::enc::ldr_q(0, 0, 32)).then_some(word)
            });
            assert_eq!(accesses.next(), Some(crate::enc::str_q(0, 0, 32)));
            assert_eq!(accesses.next(), Some(crate::enc::ldr_q(0, 0, 32)));
            assert_eq!(accesses.next(), None);
        }
        let x64 = must_ok_msg(crate::opt::x86_64::emit_opt_x64(view, &NoNames, CallMode::DirectBl, 0, false, alloc), "x86-64 volatile i128");
        // MOVDQU through a high scratch XMM always includes REX.
        let mut transfers = x64.code.windows(4).filter_map(|w| {
            (w[0] == 0xf3 && w[2] == 0x0f && matches!(w[3], 0x7f | 0x6f)).then_some(w[3])
        });
        assert_eq!(transfers.next(), Some(0x7f));
        assert_eq!(transfers.next(), Some(0x6f));
        assert_eq!(transfers.next(), None);
    }

    #[test]
    fn misel_i128_q128_load_store_select_and_vec128_splat_on_apple_silicon() {
        let alloc = test_alloc();
        let v16x8 = must_some_msg(Ty::vector(Scalar::I8, 16), "<16 x i8> valid");
        let v4x32 = must_some_msg(Ty::vector(Scalar::I32, 4), "<4 x i32> valid");
        let v2x64 = must_some_msg(Ty::vector(Scalar::I64, 2), "<2 x i64> valid");
        let v4xf32 = must_some_msg(Ty::vector(Scalar::F32, 4), "<4 x f32> valid");

        // 1. Pair adjacent unaligned I128 loads into `ldp q, q`. Keep separate `str q`
        //    stores to avoid partial forwarding and cache-line splits on Apple Silicon.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.param(Ty::PTR);
            let dst = b.param(Ty::PTR);
            let q0 = b.load(Ty::I128, Flags::NONE, src, 0, MemAttrs::aligned(0));
            let q1 = b.load(Ty::I128, Flags::NONE, src, 16, MemAttrs::aligned(0));
            b.store(Flags::NONE, q0, dst, 0, MemAttrs::aligned(0));
            b.store(Flags::NONE, q1, dst, 16, MemAttrs::aligned(0));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "i128 32B copy LIR builds");
            let verified = must_ok_msg(verify(func.view()), "i128 32B copy LIR verifies");
            let (emitted, _clobbers, stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit 16B/32B I128 load/store as Q128");
            assert!(!emitted.code.is_empty());
            assert!(
                stats.mopt_pre.pairs_formed + stats.mopt_post.pairs_formed >= 1,
                "expected adjacent Q128 loads to pair, got pre={} post={}",
                stats.mopt_pre.pairs_formed,
                stats.mopt_post.pairs_formed
            );
            let mut has_ldp_q = false;
            for chunk in emitted.code.chunks_exact(4) {
                let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
                // Bits 21:0 hold imm7 and the three registers. Reject STP in all addressing modes.
                let opcode = word & 0xffc0_0000;
                has_ldp_q |= opcode == 0xad40_0000;
                assert!(
                    !matches!(opcode, 0xad00_0000 | 0xad80_0000 | 0xac80_0000),
                    "unexpected Q128 STP instruction {word:#010x}"
                );
            }
            assert!(has_ldp_q, "expected Q128 LDP with signed offset");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(*const u8, *mut u8)`.
                let f: extern "C" fn(*const u8, *mut u8) = unsafe { exec.as_fn() };
                let mut src_buf = [0u8; 40];
                for (i, slot) in src_buf.iter_mut().enumerate() {
                    let b_val = u8::try_from((i.wrapping_mul(37).wrapping_add(13)) & 0xff).unwrap_or(0);
                    *slot = b_val;
                }
                let mut dst_buf = [0xaau8; 40];
                // Unaligned 1-byte offset to verify unaligned Q128 wild-copy semantics.
                f(src_buf.as_ptr().wrapping_add(1), dst_buf.as_mut_ptr().wrapping_add(1));
                assert_eq!(dst_buf[0], 0xaa, "byte before dst must remain untouched");
                assert_eq!(&dst_buf[1..33], &src_buf[1..33], "all 32 bytes must copy bit-for-bit");
                assert_eq!(&dst_buf[33..40], &[0xaa; 7], "trailing guard bytes must remain untouched");
            }
        }

        // 2. `Select` on `Ty::I128` + `Bitcast(I128 -> <16 x i8>)` + `Store(<16 x i8>)`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let cond_i64 = b.param(Ty::I64);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let k0 = b.iconst(Ty::I64, 0);
            let cond = b.icmp(IntCond::Ne, cond_i64, k0);
            let a128 = b.load(Ty::I128, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let b128 = b.load(Ty::I128, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let picked = b.select(Flags::NONE, cond, a128, b128);
            let as_vec = b.convert(Op::Bitcast, Flags::NONE, v16x8, picked);
            b.store(Flags::NONE, as_vec, pout, 0, MemAttrs::aligned(0));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "i128 select+bitcast LIR builds");
            let verified = must_ok_msg(verify(func.view()), "i128 select+bitcast LIR verifies");
            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit I128 select + bitcast cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, *const u8, *const u8, *mut u8)`.
                let f: extern "C" fn(u64, *const u8, *const u8, *mut u8) = unsafe { exec.as_fn() };
                let a_bytes: [u8; 16] =
                    [0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32, 0x10];
                let b_bytes: [u8; 16] =
                    [0xa5, 0x5a, 0xf0, 0x0f, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc];
                let mut out_bytes = [0u8; 16];
                f(1, a_bytes.as_ptr(), b_bytes.as_ptr(), out_bytes.as_mut_ptr());
                assert_eq!(out_bytes, a_bytes, "cond != 0 must select a128");
                f(0, a_bytes.as_ptr(), b_bytes.as_ptr(), out_bytes.as_mut_ptr());
                assert_eq!(out_bytes, b_bytes, "cond == 0 must select b128");
            }
        }

        // 3. `Op::Splat` for `<16 x i8>`, `<4 x i32>`, `<2 x i64>`, `<4 x f32>`, and constant-zero `<16 x i8>`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[
                    Param::of(Ty::I8),
                    Param::of(Ty::I32),
                    Param::of(Ty::I64),
                    Param::of(Ty::F32),
                    Param::of(Ty::PTR),
                ],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x8 = b.param(Ty::I8);
            let x32 = b.param(Ty::I32);
            let x64 = b.param(Ty::I64);
            let xf32 = b.param(Ty::F32);
            let out = b.param(Ty::PTR);
            let s8 = b.convert(Op::Splat, Flags::NONE, v16x8, x8);
            let s32 = b.convert(Op::Splat, Flags::NONE, v4x32, x32);
            let s64 = b.convert(Op::Splat, Flags::NONE, v2x64, x64);
            let sf32 = b.convert(Op::Splat, Flags::NONE, v4xf32, xf32);
            let z8 = b.iconst(Ty::I8, 0);
            let sz = b.convert(Op::Splat, Flags::NONE, v16x8, z8);
            b.store(Flags::NONE, s8, out, 0, MemAttrs::aligned(0));
            b.store(Flags::NONE, s32, out, 16, MemAttrs::aligned(0));
            b.store(Flags::NONE, s64, out, 32, MemAttrs::aligned(0));
            b.store(Flags::NONE, sf32, out, 48, MemAttrs::aligned(0));
            b.store(Flags::NONE, sz, out, 64, MemAttrs::aligned(0));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "splat LIR builds");
            let verified = must_ok_msg(verify(func.view()), "splat LIR verifies");
            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit Vec128 Op::Splat cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u8, u32, u64, f32, *mut u8)`.
                let f: extern "C" fn(u8, u32, u64, f32, *mut u8) = unsafe { exec.as_fn() };
                let mut out_buf = [0x55u8; 80];
                let lane8 = 0x3cu8;
                let lane32 = 0x1234_5678u32;
                let lane64 = 0x0123_4567_89ab_cdefu64;
                let lanef32 = 3.25f32;
                f(lane8, lane32, lane64, lanef32, out_buf.as_mut_ptr());

                assert_eq!(&out_buf[0..16], &[lane8; 16], "<16 x i8> splat mismatch");
                let b32 = lane32.to_le_bytes();
                for lane in 0..4usize {
                    let off = 16 + lane * 4;
                    assert_eq!(&out_buf[off..off + 4], &b32, "<4 x i32> splat lane {lane} mismatch");
                }
                let b64 = lane64.to_le_bytes();
                for lane in 0..2usize {
                    let off = 32 + lane * 8;
                    assert_eq!(&out_buf[off..off + 8], &b64, "<2 x i64> splat lane {lane} mismatch");
                }
                let bf32 = lanef32.to_le_bytes();
                for lane in 0..4usize {
                    let off = 48 + lane * 4;
                    assert_eq!(&out_buf[off..off + 4], &bf32, "<4 x f32> splat lane {lane} mismatch");
                }
                assert_eq!(&out_buf[64..80], &[0u8; 16], "zero-const <16 x i8> splat mismatch");
            }
        }

        // 4. A Q-register load can feed scalar-pair arithmetic, and the ABI carries i128 in x0:x1.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let x = b.load(Ty::I128, Flags::NONE, p, 0, MemAttrs::aligned(0));
            let s = b.binary(Op::Add, Flags::NONE, x, x);
            b.store(Flags::NONE, s, p, 0, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "i128 add LIR builds");
            let verified = must_ok_msg(verify(func.view()), "i128 add LIR verifies");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "emit i128 add after a Q-register load");
            assert!(!emitted.code.is_empty());
        }
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128)], &[Param::of(Ty::I128)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I128);
            b.ret(&[x]);
            let func = must_ok_msg(b.finish_checked(), "i128 sig LIR builds");
            let verified = must_ok_msg(verify(func.view()), "i128 sig LIR verifies");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "emit i128 argument and return");
            assert!(!emitted.code.is_empty());
        }
    }

    #[test]
    fn misel_i128_pair_bitcast_and_splat_preserve_both_halves() {
        const K: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
        let alloc = test_alloc();
        let cases: [(Op, Ty); 3] = [
            (Op::Bitcast, must_some_msg(Ty::vector(Scalar::I64, 2), "<2 x i64>")),
            (Op::Bitcast, must_some_msg(Ty::vector(Scalar::I8, 16), "<16 x i8>")),
            (Op::Splat, must_some_msg(Ty::vector(Scalar::I128, 1), "<1 x i128>")),
        ];
        for (op, ty) in cases {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I128);
            let dst = b.param(Ty::PTR);
            let k = b.iconst(Ty::I128, K);
            let sum = b.binary(Op::Add, Flags::NONE, x, k);
            for (src, offset) in [(x, 0i32), (sum, 16), (k, 32)] {
                let vector = b.convert(op, Flags::NONE, ty, src);
                b.store(Flags::NONE, vector, dst, offset, MemAttrs::aligned(4));
            }
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "build i128 to vector");
            let verified = must_ok_msg(verify(func.view()), "verify i128 to vector");
            let (emitted, _, _) = emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc)
                .unwrap_or_else(|e| panic!("emit i128 {op:?} to {ty:?}: {e:?}"));
            assert!(!emitted.code.is_empty());
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: The C signature takes x0:x1 and a pointer in x2 to three aligned stores.
                let f: extern "C" fn(u128, *mut u128) = unsafe { exec.as_fn() };
                let input: u128 = 0xaabb_ccdd_1122_3344_ffff_ffff_ffff_ffff;
                let mut out = [0u128; 3];
                f(input, out.as_mut_ptr());
                assert_eq!(out, [input, input.wrapping_add(K), K], "{op:?} to {ty:?}");
            }
        }
    }

    #[test]
    fn misel_return_masks_preserve_x19_through_sp_and_only_live_results() {
        let alloc = test_alloc();
        let vector = must_some_msg(Ty::vector(Scalar::I64, 2), "<2 x i64>");
        let cases: [(Option<Ty>, u32, u32); 4] = [
            (None, 0, 0),
            (Some(Ty::I64), 1, 0),
            (Some(Ty::I128), 3, 0),
            (Some(vector), 0, 1),
        ];
        for (ty, gprs, fps) in cases {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = match ty {
                None => b.sig(Conv::C, Variadic::No, &[], &[]),
                Some(t) => b.sig(Conv::C, Variadic::No, &[Param::of(t)], &[Param::of(t)]),
            };
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            if let Some(t) = ty {
                let arg = b.param(t);
                b.ret(&[arg]);
            } else {
                b.ret(&[]);
            }
            let func = must_ok_msg(b.finish_checked(), "build return");
            let verified = must_ok_msg(verify(func.view()), "verify return");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select return");
            assert_eq!((sel.ret_gpr_mask, sel.ret_fp_mask), (gprs, fps), "{ty:?}");
            assert_eq!(sel.mfunc.ret_live_gprs, 0xfff8_0000u32 | gprs, "{ty:?}");
            assert_eq!(sel.mfunc.ret_live_fps, fps, "{ty:?}");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "emit return");
            assert!(!emitted.code.is_empty());
        }
    }

    #[test]
    fn misel_i128_freeze_chain_in_reverse_block_order() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I128)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        let mut blocks = [entry; 10];
        for block in &mut blocks {
            *block = b.create_block(BlockKind::Normal);
        }
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let ty = must_some_msg(Ty::vector(Scalar::I64, 2), "<2 x i64>");
        let vector = b.load(ty, Flags::NONE, src, 0, MemAttrs::aligned(4));
        let scalar = b.convert(Op::Bitcast, Flags::NONE, Ty::I128, vector);
        b.jump((blocks[9], &[]));

        // Execution visits blocks 9..=0. Wire the forward references once their
        // definitions exist so each linear scan can propagate only one more freeze.
        let mut freezes = [scalar; 10];
        let mut next = exit;
        for (i, block) in blocks.into_iter().enumerate() {
            b.begin(block);
            freezes[i] = b.unary(Op::Freeze, Flags::NONE, scalar);
            b.jump((next, &[]));
            next = block;
        }
        b.begin(exit);
        let one = b.iconst(Ty::I128, 1);
        let sum = b.binary(Op::Add, Flags::NONE, freezes[0], one);
        b.ret(&[sum]);
        let mut func = must_ok_msg(b.finish_checked(), "build reverse freeze chain");
        for pair in freezes.windows(2) {
            func.data[pair[0].index()] = pair[1].0;
        }
        let verified = must_ok_msg(verify(func.view()), "verify reverse freeze chain");
        let view = verified.view();
        let mut layout = super::compute_block_layout(&view, alloc);
        layout.order_mut().sort_unstable();
        let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select freeze uses before their definitions");
        must_ok_msg(super::mverify(&sel.mfunc), "verify reverse freeze chain machine operands");
        let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "emit ten reverse-ordered freezes feeding a scalar add");
        assert!(!emitted.code.is_empty());
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
            // SAFETY: The C signature reads one aligned u128 and returns x0:x1.
            let f: extern "C" fn(*const u128) -> u128 = unsafe { exec.as_fn() };
            let input: u128 = 0x1357_9bdf_2468_ace0_ffff_ffff_ffff_ffff;
            assert_eq!(f(&input), input.wrapping_add(1));
        }
    }

    #[test]
    fn misel_vector_bitcast_to_i128_add_returns_both_halves() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I128)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let ty = must_some_msg(Ty::vector(Scalar::I64, 2), "<2 x i64>");
        let vector = b.load(ty, Flags::NONE, src, 0, MemAttrs::aligned(4));
        let scalar = b.convert(Op::Bitcast, Flags::NONE, Ty::I128, vector);
        let one = b.iconst(Ty::I128, 1);
        let sum = b.binary(Op::Add, Flags::NONE, scalar, one);
        b.ret(&[sum]);
        let func = must_ok_msg(b.finish_checked(), "build vector to i128 add");
        let verified = must_ok_msg(verify(func.view()), "verify vector to i128 add");
        let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "emit vector bitcast to i128 followed by scalar add");
        assert!(!emitted.code.is_empty());
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
            // SAFETY: The C signature reads one aligned u128 and returns the pair in x0:x1.
            let f: extern "C" fn(*const u128) -> u128 = unsafe { exec.as_fn() };
            let inputs: [u128; 3] = [
                0xfedc_ba98_7654_3210_0123_4567_89ab_cdef,
                0x0123_4567_89ab_cdef_ffff_ffff_ffff_ffff,
                u128::MAX,
            ];
            for input in inputs {
                assert_eq!(f(&input), input.wrapping_add(1));
            }
        }
    }

    #[test]
    fn misel_shift_mask_elision_eliminates_and_mask_and_matches_eval_on_apple_silicon() {
        let alloc = test_alloc();

        // 1. `Shl(x: i64, And(y: i64, 63))` emits ZERO `and #0x3f` and matches LIR eval.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let k63 = b.iconst(Ty::I64, 63);
            let masked = b.binary(Op::And, Flags::NONE, y, k63);
            let sh = b.binary(Op::Shl, Flags::NONE, x, masked);
            b.ret(&[sh]);

            let func = must_ok_msg(b.finish_checked(), "shl+and63 LIR builds");
            let verified = must_ok_msg(verify(func.view()), "shl+and63 LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");
            let and_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::LogicalImm { kind: super::LogicalKind::And, .. }))
                .count();
            assert_eq!(and_count, 0, "expected zero `and #0x3f` ops for Shl(x, And(y, 63))");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit shl+and63 cleanly");
            assert_eq!(
                emitted.code.len(),
                8,
                "expected exact 2 instructions (`lslv x0, x0, x1; ret`), got {} bytes",
                emitted.code.len()
            );

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, u64) -> u64`.
                let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
                for &(xv, yv) in &[
                    (0x0123_4567_89ab_cdefu64, 0u64),
                    (0x0123_4567_89ab_cdef, 1),
                    (0x0123_4567_89ab_cdef, 63),
                    (0x0123_4567_89ab_cdef, 64),
                    (0x0123_4567_89ab_cdef, 65),
                    (0xdead_beef_cafe_babe, 131),
                    (u64::MAX, u64::MAX),
                ] {
                    let got = f(xv, yv);
                    let want = eval_u64(func.view(), &[xv, yv], alloc);
                    assert_eq!(got, want, "Shl(x, And(y, 63)) diverged on ({xv:#x}, {yv:#x})");
                }
            }
        }

        // 2. `Lshr(x: i64, Zext(And(w: i32, 63)))` emits ZERO `and #0x3f` and matches LIR eval.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I32)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let w = b.param(Ty::I32);
            let k63 = b.iconst(Ty::I32, 63);
            let masked = b.binary(Op::And, Flags::NONE, w, k63);
            let ext = b.convert(Op::Zext, Flags::NONE, Ty::I64, masked);
            let sh = b.binary(Op::Lshr, Flags::NONE, x, ext);
            b.ret(&[sh]);

            let func = must_ok_msg(b.finish_checked(), "lshr+zext+and63 LIR builds");
            let verified = must_ok_msg(verify(func.view()), "lshr+zext+and63 LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");
            let and_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::LogicalImm { kind: super::LogicalKind::And, .. }))
                .count();
            assert_eq!(and_count, 0, "expected zero `and #0x3f` ops for Lshr(x, Zext(And(w, 63)))");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit lshr+zext+and63 cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, u32) -> u64`.
                let f: extern "C" fn(u64, u32) -> u64 = unsafe { exec.as_fn() };
                for &(xv, wv) in &[
                    (0xfedc_ba98_7654_3210u64, 0u32),
                    (0xfedc_ba98_7654_3210, 7),
                    (0xfedc_ba98_7654_3210, 31),
                    (0xfedc_ba98_7654_3210, 32),
                    (0xfedc_ba98_7654_3210, 63),
                    (0xfedc_ba98_7654_3210, 64),
                    (0xfedc_ba98_7654_3210, 129),
                    (0x8000_0000_0000_0001, u32::MAX),
                ] {
                    let got = f(xv, wv);
                    let want = eval_u64(func.view(), &[xv, u64::from(wv)], alloc);
                    assert_eq!(
                        got, want,
                        "Lshr(x, Zext(And(w, 63))) diverged on ({xv:#x}, {wv:#x})"
                    );
                }
            }
        }

        // 3. Narrower mask `Shl(x: i64, And(y: i64, 31))` MUST keep `and #31` (soundness guard!).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let k31 = b.iconst(Ty::I64, 31);
            let masked = b.binary(Op::And, Flags::NONE, y, k31);
            let sh = b.binary(Op::Shl, Flags::NONE, x, masked);
            b.ret(&[sh]);

            let func = must_ok_msg(b.finish_checked(), "shl+and31 LIR builds");
            let verified = must_ok_msg(verify(func.view()), "shl+and31 LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");
            let and_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| {
                    matches!(
                        op,
                        super::MOp::LogicalImm { kind: super::LogicalKind::And, imm: 31, .. }
                    )
                })
                .count();
            assert_eq!(and_count, 1, "narrow mask `and #31` on 64-bit shift must NOT be elided");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit shl+and31 cleanly");
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, u64) -> u64`.
                let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
                for &(xv, yv) in &[(1u64, 32u64), (7, 33), (0x1234, 63), (0xabcd, 31)] {
                    let got = f(xv, yv);
                    let want = eval_u64(func.view(), &[xv, yv], alloc);
                    assert_eq!(got, want, "Shl(x, And(y, 31)) diverged on ({xv:#x}, {yv:#x})");
                }
            }
        }
    }

    #[test]
    fn misel_shared_and_sibling_icmp_selects_emit_single_cmp_on_apple_silicon() {
        let alloc = test_alloc();

        // 1. Two `Select`s sharing the same `Icmp` separated by non-flag-clobbering ALU emit ONE `Cmp`.
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let tag = b.param(Ty::I64);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let k2 = b.iconst(Ty::I64, 2);
            let k4 = b.iconst(Ty::I64, 4);
            let k_ff = b.iconst(Ty::I64, 0xff);
            let is_two = b.icmp(IntCond::Eq, tag, k2);
            let sh = b.binary(Op::Lshr, Flags::NONE, a, k4);
            let s1 = b.select(Flags::NONE, is_two, sh, bv);
            let sum = b.binary(Op::Add, Flags::NONE, s1, a);
            let masked = b.binary(Op::And, Flags::NONE, sum, k_ff);
            let s2 = b.select(Flags::NONE, is_two, masked, bv);
            let out = b.binary(Op::Add, Flags::NONE, s1, s2);
            b.ret(&[out]);

            let func = must_ok_msg(b.finish_checked(), "shared-icmp select LIR builds");
            let verified = must_ok_msg(verify(func.view()), "shared-icmp select LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");
            let cmp_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::CmpImm { .. } | super::MOp::CmpReg { .. }))
                .count();
            assert_eq!(cmp_count, 1, "two Selects sharing one Icmp must emit only ONE Cmp");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit shared-icmp selects cleanly");
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, u64, u64) -> u64`.
                let f: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
                for &(t, av, bval) in &[(0u64, 0x1234u64, 99u64), (2, 0x1234, 99), (3, 7, 13), (2, u64::MAX, 5)] {
                    let got = f(t, av, bval);
                    let want = eval_u64(func.view(), &[t, av, bval], alloc);
                    assert_eq!(got, want, "shared-icmp selects diverged on ({t}, {av:#x}, {bval:#x})");
                }
            }
        }

        // 2. Sibling `Icmp(Eq, tag, 2)` and `Icmp(Ne, tag, 2)` separated by non-flag-clobbering
        //    ops reuse the SAME live NZCV flags (ZERO duplicate `cmp w, #2`!).
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let tag = b.param(Ty::I32);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let k2_a = b.iconst(Ty::I32, 2);
            let k2_b = b.iconst(Ty::I32, 2);
            let k8 = b.iconst(Ty::I64, 8);
            let eq2 = b.icmp(IntCond::Eq, tag, k2_a);
            let s1 = b.select(Flags::NONE, eq2, a, bv);
            let ne2 = b.icmp(IntCond::Ne, tag, k2_b);
            let shifted = b.binary(Op::Lshr, Flags::NONE, a, k8);
            let s2 = b.select(Flags::NONE, ne2, shifted, bv);
            let s3 = b.select(Flags::NONE, ne2, s1, s2);
            let out = b.binary(Op::Xor, Flags::NONE, s2, s3);
            b.ret(&[out]);

            let func = must_ok_msg(b.finish_checked(), "sibling-icmp LIR builds");
            let verified = must_ok_msg(verify(func.view()), "sibling-icmp LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");
            let cmp_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::CmpImm { .. } | super::MOp::CmpReg { .. }))
                .count();
            assert_eq!(
                cmp_count, 1,
                "sibling Icmp(Eq, tag, 2) and Icmp(Ne, tag, 2) must share ONE Cmp"
            );

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit sibling-icmp selects cleanly");
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u32, u64, u64) -> u64`.
                let f: extern "C" fn(u32, u64, u64) -> u64 = unsafe { exec.as_fn() };
                for &(t, av, bval) in &[(0u32, 0x123456u64, 42u64), (1, 99, 77), (2, 0x123456, 42), (3, 0xdead, 0xbeef)] {
                    let got = f(t, av, bval);
                    let want = eval_u64(func.view(), &[u64::from(t), av, bval], alloc);
                    assert_eq!(got, want, "sibling-icmp diverged on ({t}, {av:#x}, {bval:#x})");
                }
            }
        }
    }

    #[test]
    fn misel_br_of_icmp_across_load_fuses_to_cmp_bcond_on_apple_silicon() {
        let alloc = test_alloc();

        // Test BOTH direct `Br(Icmp(Ult, a, b))` AND inverted-wrapper `Br(Icmp(Eq, Icmp(Ult, a, b), 0))`
        // separated from the branch by an intervening `Load` (the `lz77_scan_fast_leaf` pattern).
        for wrap_invert in [false, true] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let slot = b.slot(16, 3, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            let bb_t = b.create_block(BlockKind::Normal);
            let bb_f = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let payload = b.param(Ty::I64);
            let sp = b.slot_addr(slot);
            b.store(Flags::NONE, payload, sp, 0, MemAttrs::aligned(3));
            let cmp = b.icmp(IntCond::Ult, a, bv);
            let loaded = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
            let br_cond = if wrap_invert {
                let k0 = b.iconst(Ty::I1, 0);
                b.icmp(IntCond::Eq, cmp, k0)
            } else {
                cmp
            };
            b.br(Flags::NONE, br_cond, (bb_t, &[]), (bb_f, &[]));

            b.begin(bb_t);
            let t_res = b.binary(Op::Add, Flags::NONE, loaded, a);
            b.ret(&[t_res]);

            b.begin(bb_f);
            let f_res = b.binary(Op::Xor, Flags::NONE, loaded, bv);
            b.ret(&[f_res]);

            let func = must_ok_msg(b.finish_checked(), "br+load+icmp LIR builds");
            let verified = must_ok_msg(verify(func.view()), "br+load+icmp LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");

            let csinc_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::Csinc { .. }))
                .count();
            let cbz_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::Cbz { .. } | super::MOp::Cbnz { .. }))
                .count();
            let bcond_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::BCond { .. }))
                .count();
            assert_eq!(csinc_count, 0, "wrap_invert={wrap_invert}: must emit ZERO cset/csinc");
            assert_eq!(cbz_count, 0, "wrap_invert={wrap_invert}: must emit ZERO cbz/cbnz");
            assert_eq!(bcond_count, 1, "wrap_invert={wrap_invert}: must fuse into Cmp + BCond");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit br+load+icmp cleanly");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, u64, u64) -> u64`.
                let f: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
                for &(av, bval, pv) in &[
                    (3u64, 10u64, 0x1000u64),
                    (10, 10, 0x2000),
                    (20, 10, 0x3000),
                    (0, u64::MAX, 0x55aa),
                    (u64::MAX, 0, 0xaa55),
                ] {
                    let got = f(av, bval, pv);
                    let want = eval_u64(func.view(), &[av, bval, pv], alloc);
                    assert_eq!(
                        got, want,
                        "br+load+icmp (wrap_invert={wrap_invert}) diverged on ({av}, {bval}, {pv:#x})"
                    );
                }
            }
        }
    }

    #[test]
    fn misel_internal_fast_12_gpr_args_zero_stack_loads_and_executes_on_apple_silicon() {
        let alloc = test_alloc();

        // 1. Build 12-GPR-arg `InternalFast` callee returning `sum_{k=0..12} p_k * (k + 1)`.
        let mut cb = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let callee_params = [Param::of(Ty::I64); 12];
        let callee_sig = cb.sig(Conv::C, Variadic::No, &callee_params, &[Param::of(Ty::I64)]);
        cb.set_signature(callee_sig);
        let c_entry = cb.create_block(BlockKind::Normal);
        cb.begin(c_entry);
        let mut pvals: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(12, alloc);
        for _ in 0..12 {
            pvals.push(cb.param(Ty::I64));
        }
        let mut acc = pvals[0];
        for k in 1usize..12usize {
            let weight = cb.iconst(Ty::I64, u128::try_from(k + 1).unwrap_or(1));
            let term = cb.binary(Op::Mul, Flags::NONE, pvals[k], weight);
            acc = cb.binary(Op::Add, Flags::NONE, acc, term);
        }
        cb.ret(&[acc]);

        let callee_func = must_ok_msg(cb.finish_checked(), "12-arg callee LIR builds");
        let callee_verified = must_ok_msg(verify(callee_func.view()), "12-arg callee LIR verifies");
        let callee_opts = MIseOpts {
            internal_fast: true,
            ..default_opts()
        };

        // Verify ZERO incoming stack params and ZERO `Ldr` instructions in the `InternalFast` callee!
        let callee_view = callee_verified.view();
        let callee_layout = super::compute_block_layout(&callee_view, alloc);
        let callee_sel = must_ok_msg(super::select_mfunc_ssa(&callee_view, &NoNames, &callee_layout, callee_opts, false, alloc), "InternalFast callee select_mfunc_ssa must succeed");
        assert!(
            callee_sel.incoming_stack_params.is_empty(),
            "12-GPR-arg InternalFast callee must have ZERO incoming stack params"
        );
        let callee_ldr_count = callee_sel
            .mfunc
            .ops
            .iter()
            .filter(|op| matches!(op, super::MOp::Ldr { .. } | super::MOp::Ldp { .. }))
            .count();
        assert_eq!(callee_ldr_count, 0, "12-GPR-arg InternalFast callee must emit ZERO stack loads");

        let (callee_emitted, _callee_clobbers, _callee_stats) =
            must_ok_msg(emit_mfunc_ssa_a64(callee_verified, &NoNames, callee_opts, alloc), "InternalFast 12-GPR-arg callee must emit cleanly");
        assert!(!callee_emitted.code.is_empty());

        // 2. Build AAPCS64 caller `extern "C" fn(a0, a1, a2, a3) -> u64` invoking the 12-arg
        //    `InternalFast` callee with ZERO outgoing stack-arg stores!
        struct InternalCalleeNames;
        impl Names for InternalCalleeNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("internal_fast_12_callee"))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }
        struct ExternCNames;
        impl Names for ExternCNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Func(0) => Some(Named::C("extern_c_fn")),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let mut caller_b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let caller_sig = caller_b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
            ],
            &[Param::of(Ty::I64)],
        );
        let call_sig = caller_b.sig(Conv::C, Variadic::No, &callee_params, &[Param::of(Ty::I64)]);
        caller_b.set_signature(caller_sig);
        let callee_ref = caller_b.reference(RefKind::Func, 0);
        let entry = caller_b.create_block(BlockKind::Normal);
        caller_b.begin(entry);
        let a0 = caller_b.param(Ty::I64);
        let a1 = caller_b.param(Ty::I64);
        let a2 = caller_b.param(Ty::I64);
        let a3 = caller_b.param(Ty::I64);
        let k1 = caller_b.iconst(Ty::I64, 1);
        let k2 = caller_b.iconst(Ty::I64, 2);
        let k3 = caller_b.iconst(Ty::I64, 3);
        let k5 = caller_b.iconst(Ty::I64, 5);
        let a4 = caller_b.binary(Op::Add, Flags::NONE, a0, k1);
        let a5 = caller_b.binary(Op::Add, Flags::NONE, a1, k2);
        let a6 = caller_b.binary(Op::Add, Flags::NONE, a2, k3);
        let a7 = caller_b.binary(Op::Add, Flags::NONE, a3, k5);
        let a8 = caller_b.binary(Op::Xor, Flags::NONE, a0, a1);
        let a9 = caller_b.binary(Op::Xor, Flags::NONE, a2, a3);
        let a10 = caller_b.binary(Op::Add, Flags::NONE, a0, a2);
        let a11 = caller_b.binary(Op::Add, Flags::NONE, a1, a3);
        let call_val = caller_b.call(
            Flags::NONE,
            callee_ref,
            call_sig,
            &[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11],
        );
        caller_b.ret(&[call_val]);

        let caller_func = must_ok_msg(caller_b.finish_checked(), "12-arg caller LIR builds");
        let caller_verified = must_ok_msg(verify(caller_func.view()), "12-arg caller LIR verifies");
        let fast_call_list = [call_val.0];
        let caller_opts = MIseOpts {
            internal_fast_calls: &fast_call_list,
            ..default_opts()
        };

        // Guard: marking an `extern "C"` (`Named::C`) call as `InternalFast` MUST be refused!
        assert!(
            matches!(
                emit_mfunc_ssa_a64(caller_verified, &ExternCNames, caller_opts, alloc),
                Err(TierError::Refused { .. })
            ),
            "InternalFast on extern C call must be refused"
        );

        let caller_view = caller_verified.view();
        let caller_layout = super::compute_block_layout(&caller_view, alloc);
        let caller_sel = must_ok_msg(super::select_mfunc_ssa(
            &caller_view,
            &InternalCalleeNames,
            &caller_layout,
            caller_opts,
            false,
            alloc,
        ), "InternalFast caller select_mfunc_ssa must succeed");
        assert_eq!(
            caller_sel.spill_base_off, 0,
            "12-GPR-arg InternalFast call must allocate ZERO outgoing stack-arg bytes"
        );
        let caller_str_count = caller_sel
            .mfunc
            .ops
            .iter()
            .filter(|op| matches!(op, super::MOp::Str { .. } | super::MOp::Stp { .. }))
            .count();
        assert_eq!(caller_str_count, 0, "12-GPR-arg InternalFast call must emit ZERO stack arg stores");

        let (caller_emitted, _caller_clobbers, _caller_stats) =
            must_ok_msg(emit_mfunc_ssa_a64(caller_verified, &InternalCalleeNames, caller_opts, alloc), "InternalFast caller must emit cleanly");
        assert_eq!(caller_emitted.relocs.len(), 1);
        assert_eq!(caller_emitted.relocs[0].kind, RelocKind::Branch26);

        // 3. Link caller (at offset 0) + callee (16B-aligned) and run end-to-end on Apple Silicon!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let callee_off = (caller_emitted.code.len() + 15) & !15;
            let total_len = callee_off + callee_emitted.code.len();
            let mut combined: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(total_len, alloc);
            for &byte in caller_emitted.code.iter() {
                combined.push(byte);
            }
            while combined.len() < callee_off {
                combined.push(0);
            }
            for &byte in callee_emitted.code.iter() {
                combined.push(byte);
            }

            let reloc_at = must_ok_msg(usize::try_from(caller_emitted.relocs[0].at), "reloc offset fits");
            let delta_bytes = must_some_msg(callee_off.checked_sub(reloc_at), "callee follows caller");
            let delta_words = must_ok_msg(i32::try_from(delta_bytes / 4), "Branch26 delta fits i32");
            let bl_word = crate::enc::bl(delta_words).to_le_bytes();
            combined[reloc_at..reloc_at + 4].copy_from_slice(&bl_word);

            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&combined, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 caller invoking our linked `InternalFast` callee.
            let f: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
            for &(v0, v1, v2, v3) in &[
                (1u64, 2u64, 3u64, 4u64),
                (10, 20, 30, 40),
                (0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888),
                (u64::MAX, 0, 42, 0xdead_beef),
            ] {
                let args: [u64; 12] = [
                    v0,
                    v1,
                    v2,
                    v3,
                    v0.wrapping_add(1),
                    v1.wrapping_add(2),
                    v2.wrapping_add(3),
                    v3.wrapping_add(5),
                    v0 ^ v1,
                    v2 ^ v3,
                    v0.wrapping_add(v2),
                    v1.wrapping_add(v3),
                ];
                let mut want = 0u64;
                for (k, &arg) in args.iter().enumerate() {
                    let w = u64::try_from(k + 1).unwrap_or(1);
                    want = want.wrapping_add(arg.wrapping_mul(w));
                }
                let got = f(v0, v1, v2, v3);
                assert_eq!(
                    got, want,
                    "InternalFast 12-GPR-arg call diverged on ({v0:#x}, {v1:#x}, {v2:#x}, {v3:#x})"
                );
            }
        }
    }

    #[test]
    fn misel_multi_use_scaled_idx_load_store_folds_zero_add_on_apple_silicon() {
        let alloc = test_alloc();

        // 1. Multi-use `ScaledIdx` (`use_count == 2`: `Load(p)` + `Store(p)`):
        //    `p = ptr_add(base, idx << 2); old = load(p); store(p, new); return old`
        //    must emit ZERO `AddReg`/`AddExt`/`Ubfm` and both `Ldr(ScaledIdx)` + `Str(ScaledIdx)`!
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I32)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let base = b.param(Ty::PTR);
            let idx = b.param(Ty::I64);
            let new_val = b.param(Ty::I32);
            let k2 = b.iconst(Ty::I64, 2);
            let byte_off = b.binary(Op::Shl, Flags::NONE, idx, k2);
            let p = b.ptr_add(Flags::NONE, base, byte_off);
            let old = b.load(Ty::I32, Flags::NONE, p, 0, MemAttrs::aligned(2));
            b.store(Flags::NONE, new_val, p, 0, MemAttrs::aligned(2));
            b.ret(&[old]);

            let func = must_ok_msg(b.finish_checked(), "multi-use scaled-idx LIR builds");
            let verified = must_ok_msg(verify(func.view()), "multi-use scaled-idx LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");

            let add_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::AddReg { .. } | super::MOp::AddExt { .. }))
                .count();
            let shift_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::Ubfm { .. }))
                .count();
            let ldr_scaled = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| {
                    matches!(
                        op,
                        super::MOp::Ldr {
                            addr: super::AddrMode::ScaledIdx { shift: 2, .. },
                            size: super::MemSize::W32,
                            ..
                        }
                    )
                })
                .count();
            let str_scaled = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| {
                    matches!(
                        op,
                        super::MOp::Str {
                            addr: super::AddrMode::ScaledIdx { shift: 2, .. },
                            size: super::MemSize::W32,
                            ..
                        }
                    )
                })
                .count();
            assert_eq!(add_count, 0, "multi-use Load+Store PtrAdd must emit ZERO AddReg/AddExt");
            assert_eq!(shift_count, 0, "folded Shl(idx, 2) must emit ZERO Ubfm/lsl");
            assert!(ldr_scaled >= 1, "expected >= 1 Ldr(ScaledIdx shift=2), got {ldr_scaled}");
            assert!(str_scaled >= 1, "expected >= 1 Str(ScaledIdx shift=2), got {str_scaled}");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit multi-use ScaledIdx cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(*mut u32, u64, u32) -> u32`.
                let f: extern "C" fn(*mut u32, u64, u32) -> u32 = unsafe { exec.as_fn() };
                let mut table: [u32; 8] = [10, 20, 30, 40, 50, 60, 70, 80];
                assert_eq!(f(table.as_mut_ptr(), 3, 0xdead_beef), 40);
                assert_eq!(table[3], 0xdead_beef);
                assert_eq!(f(table.as_mut_ptr(), 3, 999), 0xdead_beef);
                assert_eq!(table[3], 999);
                assert_eq!(f(table.as_mut_ptr(), 0, 111), 10);
                assert_eq!(table[0], 111);
                assert_eq!(f(table.as_mut_ptr(), 7, 777), 80);
                assert_eq!(table[7], 777);
                assert_eq!(table[1], 20);
                assert_eq!(table[6], 70);
            }
        }

        // 2. Multi-use `BaseOff` (`use_count == 2`: `Load(p)` + `Store(p)`):
        //    `p = ptr_add(base, 12); old = load(p); store(p, new); return old`
        //    must emit ZERO `AddImm`/`AddReg`/`AddExt` and fold both into `BaseOff { off: 12 }`!
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I32)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let base = b.param(Ty::PTR);
            let new_val = b.param(Ty::I32);
            let k12 = b.iconst(Ty::I64, 12);
            let p = b.ptr_add(Flags::NONE, base, k12);
            let old = b.load(Ty::I32, Flags::NONE, p, 0, MemAttrs::aligned(2));
            b.store(Flags::NONE, new_val, p, 0, MemAttrs::aligned(2));
            b.ret(&[old]);

            let func = must_ok_msg(b.finish_checked(), "multi-use base-off LIR builds");
            let verified = must_ok_msg(verify(func.view()), "multi-use base-off LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");

            let add_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| {
                    matches!(
                        op,
                        super::MOp::AddImm { .. }
                            | super::MOp::AddReg { .. }
                            | super::MOp::AddExt { .. }
                    )
                })
                .count();
            let ldr_base_off = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| {
                    matches!(
                        op,
                        super::MOp::Ldr {
                            addr: super::AddrMode::BaseOff { off: 12, .. },
                            size: super::MemSize::W32,
                            ..
                        }
                    )
                })
                .count();
            let str_base_off = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| {
                    matches!(
                        op,
                        super::MOp::Str {
                            addr: super::AddrMode::BaseOff { off: 12, .. },
                            size: super::MemSize::W32,
                            ..
                        }
                    )
                })
                .count();
            assert_eq!(add_count, 0, "multi-use Load+Store BaseOff must emit ZERO Add");
            assert!(ldr_base_off >= 1, "expected >= 1 Ldr(BaseOff off=12)");
            assert!(str_base_off >= 1, "expected >= 1 Str(BaseOff off=12)");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit multi-use BaseOff cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(*mut u32, u32) -> u32`.
                let f: extern "C" fn(*mut u32, u32) -> u32 = unsafe { exec.as_fn() };
                let mut table: [u32; 4] = [1, 2, 3, 4];
                assert_eq!(f(table.as_mut_ptr(), 42), 4);
                assert_eq!(table[3], 42);
                assert_eq!(f(table.as_mut_ptr(), 99), 42);
                assert_eq!(table[3], 99);
            }
        }

        // 3. Guard: if `p` is ALSO stored as a value operand (`Store(val=p, ptr=out_ptr)`),
        //    `p` MUST NOT be skipped!
        {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I32), Param::of(Ty::PTR)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let base = b.param(Ty::PTR);
            let idx = b.param(Ty::I64);
            let new_val = b.param(Ty::I32);
            let out_ptr = b.param(Ty::PTR);
            let k2 = b.iconst(Ty::I64, 2);
            let byte_off = b.binary(Op::Shl, Flags::NONE, idx, k2);
            let p = b.ptr_add(Flags::NONE, base, byte_off);
            let old = b.load(Ty::I32, Flags::NONE, p, 0, MemAttrs::aligned(2));
            b.store(Flags::NONE, new_val, p, 0, MemAttrs::aligned(2));
            b.store(Flags::NONE, p, out_ptr, 0, MemAttrs::aligned(3));
            b.ret(&[old]);

            let func = must_ok_msg(b.finish_checked(), "guarded ptr value-store LIR builds");
            let verified = must_ok_msg(verify(func.view()), "guarded ptr value-store LIR verifies");
            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit guarded ptr value-store cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(*mut u32, u64, u32, *mut *mut u32) -> u32`.
                let f: extern "C" fn(*mut u32, u64, u32, *mut *mut u32) -> u32 =
                    unsafe { exec.as_fn() };
                let mut table: [u32; 4] = [100, 200, 300, 400];
                let mut saved: *mut u32 = core::ptr::null_mut();
                assert_eq!(f(table.as_mut_ptr(), 2, 555, &mut saved), 300);
                assert_eq!(table[2], 555);
                assert_eq!(saved, table.as_mut_ptr().wrapping_add(2));
            }
        }
    }

    #[test]
    fn misel_and_mask_zero_branch_fuses_to_tst_imm_bcond_on_apple_silicon() {
        let alloc = test_alloc();
        const MASK: u64 = 0x00ff_ffff_ffff_ffff;

        for cond in [IntCond::Ne, IntCond::Eq] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let bb_t = b.create_block(BlockKind::Normal);
            let bb_f = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let x = b.param(Ty::I64);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let mask_v = b.iconst(Ty::I64, u128::from(MASK));
            let zero_v = b.iconst(Ty::I64, 0);
            let masked = b.binary(Op::And, Flags::NONE, x, mask_v);
            let cmp = b.icmp(cond, masked, zero_v);
            b.br(Flags::NONE, cmp, (bb_t, &[]), (bb_f, &[]));

            b.begin(bb_t);
            let t_res = b.binary(Op::Add, Flags::NONE, a, bv);
            b.ret(&[t_res]);

            b.begin(bb_f);
            let f_res = b.binary(Op::Xor, Flags::NONE, a, bv);
            b.ret(&[f_res]);

            let func = must_ok_msg(b.finish_checked(), "and-mask-zero branch LIR builds");
            let verified = must_ok_msg(verify(func.view()), "and-mask-zero branch LIR verifies");
            let view = verified.view();
            let layout = super::compute_block_layout(&view, alloc);
            let sel = must_ok_msg(super::select_mfunc_ssa(&view, &NoNames, &layout, default_opts(), false, alloc), "select_mfunc_ssa must succeed");

            let logical_imm_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::LogicalImm { .. }))
                .count();
            let tst_imm_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::TstImm { imm: MASK, wide: true, .. }))
                .count();
            let cbz_cbnz_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::Cbz { .. } | super::MOp::Cbnz { .. }))
                .count();
            let bcond_count = sel
                .mfunc
                .ops
                .iter()
                .filter(|op| matches!(op, super::MOp::BCond { .. }))
                .count();
            assert_eq!(logical_imm_count, 0, "cond={cond:?}: must emit ZERO LogicalImm (and)");
            assert!(tst_imm_count >= 1, "cond={cond:?}: must emit >= 1 TstImm");
            assert_eq!(cbz_cbnz_count, 0, "cond={cond:?}: must emit ZERO Cbz/Cbnz");
            assert_eq!(bcond_count, 1, "cond={cond:?}: must emit BCond fused with TstImm");

            let (emitted, _clobbers, _stats) =
                must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit TstImm+BCond cleanly");
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
                // SAFETY: Valid AAPCS64 function `extern "C" fn(u64, u64, u64) -> u64`.
                let f: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
                for &(xv, av, bval) in &[
                    (0u64, 100u64, 23u64),
                    (0xff00_0000_0000_0000, 100, 23),
                    (0x0100_0000_0000_0000, 0x1234, 0x5678),
                    (0x0080_0000_0000_0000, 0x1234, 0x5678),
                    (1, 77, 88),
                    (u64::MAX, 0xdead, 0xbeef),
                    (0xfe00_0000_0000_0001, 19, 41),
                ] {
                    let got = f(xv, av, bval);
                    let want = eval_u64(func.view(), &[xv, av, bval], alloc);
                    assert_eq!(
                        got, want,
                        "TstImm+BCond (cond={cond:?}) diverged on ({xv:#x}, {av:#x}, {bval:#x})"
                    );
                }
            }
        }
    }

    #[test]
    fn misel_call_indirect_executes_on_apple_silicon() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::PTR),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
            ],
            &[Param::of(Ty::I64)],
        );
        let callee_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cb = b.param(Ty::PTR);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let c = b.param(Ty::I64);
        // Permute arguments (passing `a` in `X2` while keeping `a` live across `Blr`!).
        let call_res = b.call_indirect(Flags::NONE, cb, callee_sig, &[bv, c, a]);
        let out = b.binary(Op::Add, Flags::NONE, call_res, a);
        b.ret(&[out]);

        let func = must_ok_msg(b.finish_checked(), "call_indirect LIR builds");
        let verified = must_ok_msg(verify(func.view()), "call_indirect LIR verifies");
        let (emitted, _clobbers, _stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit Op::CallIndirect cleanly");
        assert!(!emitted.code.is_empty());

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            extern "C" fn host_mix(x: u64, y: u64, z: u64) -> u64 {
                x.wrapping_mul(3)
                    .wrapping_add(y ^ 0x55aa)
                    .wrapping_add(z.rotate_left(7))
            }
            extern "C" fn host_sub_xor(x: u64, y: u64, z: u64) -> u64 {
                x.wrapping_sub(y) ^ z.wrapping_mul(17)
            }

            type HostCb = extern "C" fn(u64, u64, u64) -> u64;
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function taking `(HostCb, u64, u64, u64) -> u64`.
            let f: extern "C" fn(HostCb, u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
            for &(av, bval, cv) in &[
                (0u64, 0u64, 0u64),
                (7, 13, 29),
                (0x1234_5678, 0x9abc_def0, 0xdead_beef),
                (u64::MAX, 1, 42),
            ] {
                assert_eq!(
                    f(host_mix, av, bval, cv),
                    host_mix(bval, cv, av).wrapping_add(av),
                    "call_indirect(host_mix) diverged on ({av:#x}, {bval:#x}, {cv:#x})"
                );
                assert_eq!(
                    f(host_sub_xor, av, bval, cv),
                    host_sub_xor(bval, cv, av).wrapping_add(av),
                    "call_indirect(host_sub_xor) diverged on ({av:#x}, {bval:#x}, {cv:#x})"
                );
            }
        }
    }

    #[test]
    fn misel_multi_return_4_gprs_compiles_and_matches_eval() {
        let alloc = test_alloc();

        // 1. Callee returning 4 `Ty::I64` values in `X0..X3`: `(a + b, a - b, a ^ b, a * b)`.
        let mut cb = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let ret4 = [
            Param::of(Ty::I64),
            Param::of(Ty::I64),
            Param::of(Ty::I64),
            Param::of(Ty::I64),
        ];
        let callee_sig = cb.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &ret4,
        );
        cb.set_signature(callee_sig);
        let c_entry = cb.create_block(BlockKind::Normal);
        cb.begin(c_entry);
        let ca = cb.param(Ty::I64);
        let cbv = cb.param(Ty::I64);
        let r0 = cb.binary(Op::Add, Flags::NONE, ca, cbv);
        let r1 = cb.binary(Op::Sub, Flags::NONE, ca, cbv);
        let r2 = cb.binary(Op::Xor, Flags::NONE, ca, cbv);
        let r3 = cb.binary(Op::Mul, Flags::NONE, ca, cbv);
        cb.ret(&[r0, r1, r2, r3]);

        let callee_func = must_ok_msg(cb.finish_checked(), "4-return callee LIR builds");
        let callee_verified = must_ok_msg(verify(callee_func.view()), "4-return callee LIR verifies");
        let (callee_emitted, _callee_clobbers, _callee_stats) =
            must_ok_msg(emit_mfunc_ssa_a64(callee_verified, &NoNames, default_opts(), alloc), "misel must emit 4-GPR-return callee cleanly");
        assert!(!callee_emitted.code.is_empty());

        // 2. Caller invoking the 4-return callee and capturing all 4 results via `Op::Project`.
        struct MultiRetNames;
        impl Names for MultiRetNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("multi_ret_4_callee"))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let mut caller_b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let caller_sig = caller_b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let call_sig = caller_b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &ret4,
        );
        caller_b.set_signature(caller_sig);
        let callee_ref = caller_b.reference(RefKind::Func, 0);
        let entry = caller_b.create_block(BlockKind::Normal);
        caller_b.begin(entry);
        let a = caller_b.param(Ty::I64);
        let bv = caller_b.param(Ty::I64);
        let tuple = caller_b.call(Flags::NONE, callee_ref, call_sig, &[a, bv]);
        let p0 = caller_b.project(tuple, 0);
        let p1 = caller_b.project(tuple, 1);
        let p2 = caller_b.project(tuple, 2);
        let p3 = caller_b.project(tuple, 3);
        let k3 = caller_b.iconst(Ty::I64, 3);
        let k5 = caller_b.iconst(Ty::I64, 5);
        let k7 = caller_b.iconst(Ty::I64, 7);
        let t1 = caller_b.binary(Op::Mul, Flags::NONE, p1, k3);
        let t2 = caller_b.binary(Op::Mul, Flags::NONE, p2, k5);
        let t3 = caller_b.binary(Op::Mul, Flags::NONE, p3, k7);
        let s0 = caller_b.binary(Op::Add, Flags::NONE, p0, t1);
        let s1 = caller_b.binary(Op::Add, Flags::NONE, t2, t3);
        let out = caller_b.binary(Op::Add, Flags::NONE, s0, s1);
        caller_b.ret(&[out]);

        let caller_func = must_ok_msg(caller_b.finish_checked(), "4-return caller LIR builds");
        let caller_verified = must_ok_msg(verify(caller_func.view()), "4-return caller LIR verifies");
        let (caller_emitted, _caller_clobbers, _caller_stats) =
            must_ok_msg(emit_mfunc_ssa_a64(caller_verified, &MultiRetNames, default_opts(), alloc), "misel must emit 4-GPR-return caller+Project cleanly");
        assert_eq!(caller_emitted.relocs.len(), 1);
        assert_eq!(caller_emitted.relocs[0].kind, RelocKind::Branch26);

        // 3. Link caller + 4-return callee and verify against LIR evaluator on Apple Silicon!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let callee_off = (caller_emitted.code.len() + 15) & !15;
            let total_len = callee_off + callee_emitted.code.len();
            let mut combined: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(total_len, alloc);
            for &byte in caller_emitted.code.iter() {
                combined.push(byte);
            }
            while combined.len() < callee_off {
                combined.push(0);
            }
            for &byte in callee_emitted.code.iter() {
                combined.push(byte);
            }

            let reloc_at = must_ok_msg(usize::try_from(caller_emitted.relocs[0].at), "reloc offset fits");
            let delta_bytes = must_some_msg(callee_off.checked_sub(reloc_at), "callee follows caller");
            let delta_words = must_ok_msg(i32::try_from(delta_bytes / 4), "Branch26 delta fits i32");
            let bl_word = crate::enc::bl(delta_words).to_le_bytes();
            combined[reloc_at..reloc_at + 4].copy_from_slice(&bl_word);

            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&combined, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 caller invoking linked 4-GPR-return callee.
            let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
            for &(av, bval) in &[
                (0u64, 0u64),
                (17, 5),
                (5, 17),
                (0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321),
                (u64::MAX, 3),
            ] {
                let mut eval_args: Vec<Val, Alloc<'static>> = Vec::with_capacity_in(2, alloc);
                eval_args.push(Val::Int(u128::from(av)));
                eval_args.push(Val::Int(u128::from(bval)));
                let Outcome::Returned(rets) =
                    must_ok_msg(eval::run_in(callee_func.view(), &eval_args, 200_000, alloc), "4-return callee eval must succeed")
                else {
                    panic!("expected Outcome::Returned from 4-return callee");
                };
                assert_eq!(rets.len(), 4);
                let mut vals = [0u64; 4];
                for (k, rv) in rets.iter().enumerate() {
                    let Val::Int(n) = *rv else {
                        panic!("expected Val::Int return at {k}");
                    };
                    let b8 = n.to_le_bytes();
                    vals[k] = u64::from_le_bytes([b8[0], b8[1], b8[2], b8[3], b8[4], b8[5], b8[6], b8[7]]);
                }
                let want = vals[0]
                    .wrapping_add(vals[1].wrapping_mul(3))
                    .wrapping_add(vals[2].wrapping_mul(5))
                    .wrapping_add(vals[3].wrapping_mul(7));
                let got = f(av, bval);
                assert_eq!(got, want, "4-GPR multi-return diverged on ({av:#x}, {bval:#x})");
            }
        }
    }

    #[test]
    fn misel_hfa_4_f64_and_4_f32_call_indirect_executes() {
        let alloc = test_alloc();
        let ret4_f64 = [Param::of(Ty::F64); 4];
        let ret4_f32 = [Param::of(Ty::F32); 4];

        // 1. Callee taking 4 `f64`s (`d0..d3`) and returning transformed 4-`f64` HFA (`d0..d3`).
        let mut cb = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let callee_sig = cb.sig(Conv::C, Variadic::No, &ret4_f64, &ret4_f64);
        cb.set_signature(callee_sig);
        let ce = cb.create_block(BlockKind::Normal);
        cb.begin(ce);
        let p0 = cb.param(Ty::F64);
        let p1 = cb.param(Ty::F64);
        let p2 = cb.param(Ty::F64);
        let p3 = cb.param(Ty::F64);
        let c1 = cb.fconst(Ty::F64, u128::from(10.0f64.to_bits()));
        let c2 = cb.fconst(Ty::F64, u128::from(20.0f64.to_bits()));
        let c3 = cb.fconst(Ty::F64, u128::from(2.0f64.to_bits()));
        let c4 = cb.fconst(Ty::F64, u128::from(3.0f64.to_bits()));
        let r0 = cb.binary(Op::Fadd, Flags::NONE, p0, c1);
        let r1 = cb.binary(Op::Fadd, Flags::NONE, p1, c2);
        let r2 = cb.binary(Op::Fmul, Flags::NONE, p2, c3);
        let r3 = cb.binary(Op::Fmul, Flags::NONE, p3, c4);
        cb.ret(&[r0, r1, r2, r3]);
        let callee_func = must_ok_msg(cb.finish_checked(), "misel 4-f64 HFA callee LIR builds");
        let callee_verified = must_ok_msg(verify(callee_func.view()), "misel 4-f64 HFA callee verifies");
        let (callee_emitted, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(callee_verified, &NoNames, default_opts(), alloc), "misel must emit 4-f64 HFA callee cleanly");

        // 2. Caller calling callee via `Op::CallIndirect`, projecting all 4 `f64`s, storing to `out`.
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let caller_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        let call_sig = b.sig(Conv::C, Variadic::No, &ret4_f64, &ret4_f64);
        b.set_signature(caller_sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let fp = b.param(Ty::PTR);
        let src_ptr = b.param(Ty::PTR);
        let dst_ptr = b.param(Ty::PTR);
        let a0 = b.load(Ty::F64, Flags::NONE, src_ptr, 0, MemAttrs::aligned(3));
        let a1 = b.load(Ty::F64, Flags::NONE, src_ptr, 8, MemAttrs::aligned(3));
        let a2 = b.load(Ty::F64, Flags::NONE, src_ptr, 16, MemAttrs::aligned(3));
        let a3 = b.load(Ty::F64, Flags::NONE, src_ptr, 24, MemAttrs::aligned(3));
        let rect = b.call_indirect(Flags::NONE, fp, call_sig, &[a0, a1, a2, a3]);
        for k in 0..4u32 {
            let lane = b.project(rect, k);
            b.store(Flags::NONE, lane, dst_ptr, must_ok(i32::try_from(k * 8)), MemAttrs::aligned(3));
        }
        b.ret(&[]);
        let caller_func = must_ok_msg(b.finish_checked(), "misel 4-f64 HFA caller LIR builds");
        let caller_verified = must_ok_msg(verify(caller_func.view()), "misel 4-f64 HFA caller verifies");
        let (caller_emitted, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(caller_verified, &NoNames, default_opts(), alloc), "misel must emit 4-f64 HFA call_indirect caller cleanly");

        // 3. 4-`f32` HFA callee + indirect caller.
        let mut cb32 = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let c32_sig = cb32.sig(Conv::C, Variadic::No, &ret4_f32, &ret4_f32);
        cb32.set_signature(c32_sig);
        let ce32 = cb32.create_block(BlockKind::Normal);
        cb32.begin(ce32);
        let q0 = cb32.param(Ty::F32);
        let q1 = cb32.param(Ty::F32);
        let q2 = cb32.param(Ty::F32);
        let q3 = cb32.param(Ty::F32);
        let scale = cb32.fconst(Ty::F32, u128::from(2.5f32.to_bits()));
        let o0 = cb32.binary(Op::Fmul, Flags::NONE, q0, scale);
        let o1 = cb32.binary(Op::Fmul, Flags::NONE, q1, scale);
        let o2 = cb32.binary(Op::Fmul, Flags::NONE, q2, scale);
        let o3 = cb32.binary(Op::Fmul, Flags::NONE, q3, scale);
        cb32.ret(&[o0, o1, o2, o3]);
        let c32_func = must_ok_msg(cb32.finish_checked(), "misel 4-f32 HFA callee LIR builds");
        let c32_verified = must_ok_msg(verify(c32_func.view()), "misel 4-f32 HFA callee verifies");
        let (c32_emitted, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(c32_verified, &NoNames, default_opts(), alloc), "misel must emit 4-f32 HFA callee cleanly");

        let mut b32 = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let caller32_sig = b32.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        let call32_sig = b32.sig(Conv::C, Variadic::No, &ret4_f32, &ret4_f32);
        b32.set_signature(caller32_sig);
        let e32 = b32.create_block(BlockKind::Normal);
        b32.begin(e32);
        let fp32 = b32.param(Ty::PTR);
        let src32 = b32.param(Ty::PTR);
        let dst32 = b32.param(Ty::PTR);
        let x0 = b32.load(Ty::F32, Flags::NONE, src32, 0, MemAttrs::aligned(2));
        let x1 = b32.load(Ty::F32, Flags::NONE, src32, 4, MemAttrs::aligned(2));
        let x2 = b32.load(Ty::F32, Flags::NONE, src32, 8, MemAttrs::aligned(2));
        let x3 = b32.load(Ty::F32, Flags::NONE, src32, 12, MemAttrs::aligned(2));
        let tup32 = b32.call_indirect(Flags::NONE, fp32, call32_sig, &[x0, x1, x2, x3]);
        for k in 0..4u32 {
            let lane = b32.project(tup32, k);
            b32.store(Flags::NONE, lane, dst32, must_ok(i32::try_from(k * 4)), MemAttrs::aligned(2));
        }
        b32.ret(&[]);
        let caller32_func = must_ok_msg(b32.finish_checked(), "misel 4-f32 HFA caller LIR builds");
        let caller32_verified = must_ok_msg(verify(caller32_func.view()), "misel 4-f32 HFA caller verifies");
        let (caller32_emitted, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(caller32_verified, &NoNames, default_opts(), alloc), "misel must emit 4-f32 HFA call_indirect caller cleanly");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let callee_exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&callee_emitted.code, 0), "4-f64 callee exec maps");
            let caller_exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&caller_emitted.code, 0), "4-f64 caller exec maps");
            // SAFETY: Valid AAPCS64 indirect caller invoking valid AAPCS64 4-f64 HFA callee.
            let run_f64: extern "C" fn(usize, *const f64, *mut f64) = unsafe { caller_exec.as_fn() };
            let src = [1.0f64, 2.0, 3.0, 4.0];
            let mut dst = [0.0f64; 4];
            run_f64(must_ok_msg(usize::try_from(callee_exec.code_address()), "code address fits pointer"), src.as_ptr(), dst.as_mut_ptr());
            assert_eq!(dst, [11.0, 22.0, 6.0, 12.0], "misel 4-f64 HFA call_indirect mismatch");

            let c32_exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&c32_emitted.code, 0), "4-f32 callee exec maps");
            let caller32_exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&caller32_emitted.code, 0), "4-f32 caller exec maps");
            // SAFETY: Valid AAPCS64 indirect caller invoking valid AAPCS64 4-f32 HFA callee.
            let run_f32: extern "C" fn(usize, *const f32, *mut f32) = unsafe { caller32_exec.as_fn() };
            let src32 = [1.0f32, 2.0, 3.0, 4.0];
            let mut dst32 = [0.0f32; 4];
            run_f32(must_ok_msg(usize::try_from(c32_exec.code_address()), "code address fits pointer"), src32.as_ptr(), dst32.as_mut_ptr());
            assert_eq!(dst32, [2.5, 5.0, 7.5, 10.0], "misel 4-f32 HFA call_indirect mismatch");
        }
    }

    #[test]
    fn misel_invoke_cleanup_resume_emits_valid_unwind_table() {
        let alloc = test_alloc();
        struct UnwindNames;
        impl Names for UnwindNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("may_unwind_callee"))),
                    Outside::Func(1) => Some(Named::Symbol(Symbol::of_name("drop_cleanup_callee"))),
                    Outside::Func(2) => Some(Named::Symbol(Symbol::of_name("normal_post_callee"))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let fn_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let unary_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let drop_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
        b.set_signature(fn_sig);

        let may_unwind_ref = b.reference(RefKind::Func, 0);
        let drop_ref = b.reference(RefKind::Func, 1);
        let post_ref = b.reference(RefKind::Func, 2);

        let entry = b.create_block(BlockKind::Normal);
        let normal = b.create_block(BlockKind::Normal);
        let cleanup = b.create_block(BlockKind::Cleanup);

        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let live_val = b.binary(Op::Add, Flags::NONE, x, y);
        let inv_res = b.invoke(Flags::NONE, may_unwind_ref, unary_sig, &[x], normal, cleanup);

        b.begin(normal);
        let post_res = b.call(Flags::NONE, post_ref, unary_sig, &[inv_res]);
        let out = b.binary(Op::Add, Flags::NONE, post_res, live_val);
        b.ret(&[out]);

        b.begin(cleanup);
        let exc = b.param(Ty::PTR);
        let _ = b.call(Flags::NONE, drop_ref, drop_sig, &[live_val]);
        b.resume(exc);

        let func = must_ok_msg(b.finish_checked(), "invoke+cleanup+resume LIR builds");
        let verified = must_ok_msg(verify(func.view()), "invoke+cleanup+resume LIR verifies");

        // Callee-side `InternalFast` on a function with unwind landing blocks must be refused.
        let fast_opts = MIseOpts {
            internal_fast: true,
            ..default_opts()
        };
        assert!(
            matches!(
                emit_mfunc_ssa_a64(verified, &UnwindNames, fast_opts, alloc),
                Err(TierError::Refused { .. })
            ),
            "InternalFast callee with landing blocks must be refused"
        );

        let got_opts = MIseOpts {
            call_mode: CallMode::GotSlot,
            ..default_opts()
        };
        let (emitted, _clobbers, _stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &UnwindNames, got_opts, alloc), "misel must emit invoke+cleanup+resume cleanly");

        assert!(!emitted.code.is_empty());
        let frame = must_some_msg(emitted.unwind_frame, "unwinding function must populate unwind_frame");
        assert_ne!(must_ok_msg(frame.word(), "valid canonical unwind frame"), 0);
        // 3 rows: `invoke` (`Cleanup`), `post_ref` (`Continue`), `_Unwind_Resume` (`Continue`);
        // `drop_ref` inside `BlockKind::Cleanup` intentionally gets NO unwind row.
        assert_eq!(emitted.unwind.len(), 3, "expected 3 unwind rows, got {:?}", emitted.unwind);
        assert_eq!(emitted.pads.len(), 3, "expected 3 pads matching unwind rows");

        let mut cleanup_rows = 0usize;
        let mut continue_rows = 0usize;
        let code_len_u32 = must_ok_msg(u32::try_from(emitted.code.len()), "code len fits u32");
        for (idx, &row) in emitted.unwind.iter().enumerate() {
            assert_eq!(row.len, 4, "each ARM64 call unwind row must cover 4 bytes");
            assert_eq!(emitted.pads[idx], row.pad(), "pads[{idx}] must equal unwind[{idx}].pad()");
            if idx > 0 {
                assert!(
                    emitted.unwind[idx - 1].start < row.start,
                    "unwind rows must be strictly sorted by start offset"
                );
            }
            match row.action {
                blaze_code::unwind::Action::Cleanup => {
                    cleanup_rows += 1;
                    assert!(row.landing > 0, "Cleanup row must have non-zero landing byte offset");
                    assert_eq!(row.landing % 4, 0, "landing offset must be 4-byte aligned");
                    assert!(row.landing < code_len_u32, "landing offset must lie inside emitted code");
                }
                blaze_code::unwind::Action::Continue => {
                    continue_rows += 1;
                    assert_eq!(row.landing, 0, "Continue row must have landing == 0");
                }
                other @ (blaze_code::unwind::Action::Catch | blaze_code::unwind::Action::Terminate) => {
                    panic!("unexpected unwind action {other:?}")
                }
            }
        }
        assert_eq!(cleanup_rows, 1, "expected exactly 1 Action::Cleanup row");
        assert_eq!(continue_rows, 2, "expected exactly 2 Action::Continue rows");

        must_ok_msg(blaze_code::unwind::of_rows(emitted.unwind_frame, &emitted.unwind, code_len_u32), "blaze_code::unwind::of_rows must validate emitted unwind table");

        let mut emitted = emitted;
        must_ok_msg(blaze_tier::record::declare(&mut emitted, &blaze_tier::record::BasicDeclares), "declare");
        let sealed = must_ok_msg(blaze_tier::record::seal(emitted), "bzcode10 with unwind rows must seal cleanly");
        assert_eq!(sealed.record().unwind.len(), 3, "sealed bzcode10 must preserve all 3 unwind rows");
    }

    #[test]
    fn misel_v128_neon_alu_add_sub_mul_xor_executes_on_apple_silicon() {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let v4i32 = must_some_msg(Ty::vector(Scalar::I32, 4), "<4 x i32> valid");
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I32)],
            &[],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let k = b.param(Ty::I32);
        let v_src = b.load(v4i32, Flags::NONE, src, 0, MemAttrs::aligned(2));
        let v_k = b.convert(Op::Splat, Flags::NONE, v4i32, k);
        let v_add = b.binary(Op::Add, Flags::NONE, v_src, v_k);
        let v_xor = b.binary(Op::Xor, Flags::NONE, v_add, v_k);
        let v_mul = b.binary(Op::Mul, Flags::NONE, v_xor, v_k);
        b.store(Flags::NONE, v_mul, dst, 0, MemAttrs::aligned(2));
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "finish");
        let verified = must_ok_msg(verify(func.view()), "verify");
        let (emitted, _clob, _stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must compile V4xI32 NEON ALU natively");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec =
                must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
            // SAFETY: Valid AAPCS64 leaf function matching `(ptr, ptr, u32) -> ()`.
            let f: extern "C" fn(*const u32, *mut u32, u32) = unsafe { exec.as_fn() };
            let inp = [1u32, 10, 100, 0xffff_fffe];
            let mut out = [0u32; 4];
            let kv = 7u32;
            f(inp.as_ptr(), out.as_mut_ptr(), kv);
            for i in 0..4 {
                let want = (inp[i].wrapping_add(kv) ^ kv).wrapping_mul(kv);
                assert_eq!(out[i], want, "lane {i} mismatch");
            }
        }
        let _ = emitted;
    }

    #[test]
    fn misel_byval_incoming_and_outgoing_copy_semantics_on_apple_silicon() {
        let alloc = test_alloc();
        let mut byval_param = Param::of(Ty::PTR);
        byval_param.kind = ParamKind::Byval;
        byval_param.facts = blaze_lir::builder::Facts {
            size: 40,
            align: 3,
            ..blaze_lir::builder::Facts::default()
        };

        // 1. Callee: sums 5 x u64 from `byval` ptr and clobbers `[ptr + 0]` to verify caller's
        //    private copy isolates the caller's original buffer.
        let mut cb = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let callee_sig = cb.sig(Conv::C, Variadic::No, &[byval_param], &[Param::of(Ty::I64)]);
        cb.set_signature(callee_sig);
        let ce = cb.create_block(BlockKind::Normal);
        cb.begin(ce);
        let bp = cb.param(Ty::PTR);
        let mut sum = cb.load(Ty::I64, Flags::NONE, bp, 0, MemAttrs::aligned(3));
        for off in [8i32, 16, 24, 32] {
            let v = cb.load(Ty::I64, Flags::NONE, bp, off, MemAttrs::aligned(3));
            sum = cb.binary(Op::Add, Flags::NONE, sum, v);
        }
        let poison = cb.iconst(Ty::I64, 0xdead_beef_cafe_babe);
        cb.store(Flags::NONE, poison, bp, 0, MemAttrs::aligned(3));
        cb.ret(&[sum]);
        let callee_fn = must_ok_msg(cb.finish_checked(), "callee finish");
        let callee_ver = must_ok_msg(verify(callee_fn.view()), "callee verify");
        let (callee_emitted, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(callee_ver, &NoNames, default_opts(), alloc), "misel must compile incoming byval callee");

        // 2. Caller: takes `(callee_fn_ptr, src_ptr)` and calls `callee_fn_ptr(byval(40) src_ptr)`
        //    via `Op::CallIndirect`, returning the callee's sum.
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let caller_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(caller_sig);
        let call_sig = b.sig(Conv::C, Variadic::No, &[byval_param], &[Param::of(Ty::I64)]);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let fn_ptr = b.param(Ty::PTR);
        let src = b.param(Ty::PTR);
        let res = b.call_indirect(Flags::NONE, fn_ptr, call_sig, &[src]);
        b.ret(&[res]);
        let caller_fn = must_ok_msg(b.finish_checked(), "caller finish");
        let caller_ver = must_ok_msg(verify(caller_fn.view()), "caller verify");
        let (caller_emitted, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(caller_ver, &NoNames, default_opts(), alloc), "misel must compile outgoing byval caller");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let callee_exec =
                must_ok_msg(blaze_launch_rt::exec::Executable::new(&callee_emitted.code, 0), "callee map");
            let caller_exec =
                must_ok_msg(blaze_launch_rt::exec::Executable::new(&caller_emitted.code, 0), "caller map");
            // SAFETY: Valid AAPCS64 functions matching our LIR signatures.
            let callee_f: extern "C" fn(*mut u64) -> u64 = unsafe { callee_exec.as_fn() };
            let caller: extern "C" fn(extern "C" fn(*mut u64) -> u64, *const u64) -> u64 =
                unsafe { caller_exec.as_fn() };
            let buf = [10u64, 20, 30, 40, 50];
            let got = caller(callee_f, buf.as_ptr());
            assert_eq!(got, 150, "byval sum mismatch");
            assert_eq!(buf[0], 10, "byval copy must isolate caller's original buffer");
        }
        let _ = (callee_emitted, caller_emitted);
    }

    #[test]
    fn misel_i128_arith_cmp_shift_and_store_executes_on_apple_silicon() {
        let alloc = test_alloc();
        // Function `(a_ptr: ptr, b_ptr: ptr, out_ptr: ptr, shift: i32) -> i64`:
        // Loads 128-bit `a` and `b`, computes `sum = a + b`, `diff = a - b`, `prod = a * b`,
        // `shl_v = a << shift`, `shr_v = a >>_u shift`, `ashr_v = a >>_s shift`,
        // writes `(sum, diff, prod, shl_v, shr_v, ashr_v)` to `out_ptr`, and returns a bitmask
        // of all 10 `Icmp(a, b)` results (`Eq, Ne, Ult, Ule, Ugt, Uge, Slt, Sle, Sgt, Sge`).
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I32)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a_ptr = b.param(Ty::PTR);
        let b_ptr = b.param(Ty::PTR);
        let out_ptr = b.param(Ty::PTR);
        let sh = b.param(Ty::I32);
        let a = b.load(Ty::I128, Flags::NONE, a_ptr, 0, MemAttrs::aligned(3));
        let bv = b.load(Ty::I128, Flags::NONE, b_ptr, 0, MemAttrs::aligned(3));
        // Exercise small `Op::Iconst(Ty::I128)` (`-1i128` + `1u128` == 0) too!
        let neg1 = b.iconst(Ty::I128, u128::MAX);
        let pos1 = b.iconst(Ty::I128, 1);
        let zero128 = b.binary(Op::Add, Flags::NONE, neg1, pos1);
        let a = b.binary(Op::Add, Flags::NONE, a, zero128);
        let sh128 = b.convert(Op::Zext, Flags::NONE, Ty::I128, sh);
        let sum = b.binary(Op::Add, Flags::NONE, a, bv);
        let diff = b.binary(Op::Sub, Flags::NONE, a, bv);
        let prod = b.binary(Op::Mul, Flags::NONE, a, bv);
        let shl_v = b.binary(Op::Shl, Flags::NONE, a, sh128);
        let shr_v = b.binary(Op::Lshr, Flags::NONE, a, sh128);
        let ashr_v = b.binary(Op::Ashr, Flags::NONE, a, sh128);
        b.store(Flags::NONE, sum, out_ptr, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, diff, out_ptr, 16, MemAttrs::aligned(3));
        b.store(Flags::NONE, prod, out_ptr, 32, MemAttrs::aligned(3));
        b.store(Flags::NONE, shl_v, out_ptr, 48, MemAttrs::aligned(3));
        b.store(Flags::NONE, shr_v, out_ptr, 64, MemAttrs::aligned(3));
        b.store(Flags::NONE, ashr_v, out_ptr, 80, MemAttrs::aligned(3));

        let conds = [
            IntCond::Eq,
            IntCond::Ne,
            IntCond::Ult,
            IntCond::Ule,
            IntCond::Ugt,
            IntCond::Uge,
            IntCond::Slt,
            IntCond::Sle,
            IntCond::Sgt,
            IntCond::Sge,
        ];
        let mut mask = b.iconst(Ty::I64, 0);
        for (bit, &cond) in conds.iter().enumerate() {
            let cmp = b.icmp(cond, a, bv);
            let ext = b.convert(Op::Zext, Flags::NONE, Ty::I64, cmp);
            let k = b.iconst(Ty::I64, u128::try_from(bit).unwrap_or(0));
            let shifted = b.binary(Op::Shl, Flags::NONE, ext, k);
            mask = b.binary(Op::Or, Flags::NONE, mask, shifted);
        }
        b.ret(&[mask]);

        let func = must_ok_msg(b.finish_checked(), "i128 LIR finish");
        let verified = must_ok_msg(verify(func.view()), "i128 LIR verify");
        let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must compile Ty::I128 arithmetic/cmp/shift/store natively");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
            // SAFETY: Valid AAPCS64 leaf function matching `(ptr, ptr, ptr, u32) -> u64`.
            let f: extern "C" fn(*const u128, *const u128, *mut u128, u32) -> u64 =
                unsafe { exec.as_fn() };
            let cases: &[(u128, u128, u32)] = &[
                (0, 0, 0),
                (1, 0, 1),
                (0, 1, 63),
                (u128::MAX, 1, 64),
                (i128::MIN.cast_unsigned(), i128::MAX.cast_unsigned(), 65),
                (0x1234_5678_9abc_def0_fedc_ba98_7654_3210, 0x0000_0001_ffff_ffff_0000_0000_ffff_ffff, 17),
                (0x8000_0000_0000_0000_0000_0000_0000_0005, 0x8000_0000_0000_0000_0000_0000_0000_0005, 127),
            ];
            for &(av, bv, shv) in cases {
                let mut out = [0u128; 6];
                let got_mask = f(&av, &bv, out.as_mut_ptr(), shv);
                assert_eq!(out[0], av.wrapping_add(bv), "add mismatch for ({av:#x}, {bv:#x})");
                assert_eq!(out[1], av.wrapping_sub(bv), "sub mismatch for ({av:#x}, {bv:#x})");
                assert_eq!(out[2], av.wrapping_mul(bv), "mul mismatch for ({av:#x}, {bv:#x})");
                assert_eq!(out[3], av.wrapping_shl(shv), "shl mismatch for ({av:#x}, {shv})");
                assert_eq!(out[4], av.wrapping_shr(shv), "lshr mismatch for ({av:#x}, {shv})");
                assert_eq!(
                    out[5],
                    av.cast_signed().wrapping_shr(shv).cast_unsigned(),
                    "ashr mismatch for ({av:#x}, {shv})"
                );
                let sa = av.cast_signed();
                let sb = bv.cast_signed();
                let want_mask = u64::from(av == bv)
                    | (u64::from(av != bv) << 1)
                    | (u64::from(av < bv) << 2)
                    | (u64::from(av <= bv) << 3)
                    | (u64::from(av > bv) << 4)
                    | (u64::from(av >= bv) << 5)
                    | (u64::from(sa < sb) << 6)
                    | (u64::from(sa <= sb) << 7)
                    | (u64::from(sa > sb) << 8)
                    | (u64::from(sa >= sb) << 9);
                assert_eq!(got_mask, want_mask, "icmp mask mismatch for ({av:#x}, {bv:#x})");
            }
        }
        let _ = emitted;
    }

    #[test]
    fn overaligned_stack_slots_leaf_and_stacked_params_preserve_alignment_fp_and_callee_saved() {
        let alloc = blaze_own::testing::heap().alloc();

        for align_exp in [5u8, 6, 7, 8, 12] {
            let align_bytes = 1u64 << u32::from(align_exp);
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            // 10 i64 params: x0..x7 in regs + p8, p9 on caller's stack!
            let params = [Param::of(Ty::I64); 10];
            let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let s_small = b.slot(8, 3, SlotKind::Temp);
            let s_over = b.slot(64, align_exp, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ps = [
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
            ];
            let p_small = b.slot_addr(s_small);
            let p_over = b.slot_addr(s_over);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p_over);
            let mask = b.iconst(Ty::I64, u128::from(align_bytes - 1));
            let misalign = b.binary(Op::And, Flags::NONE, addr, mask);
            b.store(Flags::NONE, ps[8], p_small, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, ps[9], p_over, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, ps[0], p_over, 56, MemAttrs::aligned(3));
            let r_small = b.load(Ty::I64, Flags::NONE, p_small, 0, MemAttrs::aligned(3));
            let r_over0 = b.load(Ty::I64, Flags::NONE, p_over, 0, MemAttrs::aligned(3));
            let r_over56 = b.load(Ty::I64, Flags::NONE, p_over, 56, MemAttrs::aligned(3));
            // Sum all 10 params + slot round-trips + shifted misalignment (must be 0).
            let mut acc = b.binary(Op::Add, Flags::NONE, r_small, r_over0);
            acc = b.binary(Op::Add, Flags::NONE, acc, r_over56);
            for &pv in &ps[1..8] {
                acc = b.binary(Op::Add, Flags::NONE, acc, pv);
            }
            let shift32 = b.iconst(Ty::I64, 32);
            let mis_hi = b.binary(Op::Shl, Flags::NONE, misalign, shift32);
            let res = b.binary(Op::Or, Flags::NONE, acc, mis_hi);
            b.ret(&[res]);

            let func = must_ok_msg(b.finish_checked(), "overaligned LIR finish");
            let verified = must_ok_msg(verify(func.view()), "overaligned LIR verify");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must compile over-aligned stack slots up to 4 KiB");
            assert!(
                emitted.unwind_frame.is_some(),
                "over-aligned frame (align=2^{align_exp}) must emit canonical FP unwind frame"
            );

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(10 x i64) -> i64`.
                let f: extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 =
                    unsafe { exec.as_fn() };
                // Call with multiple stack depths to perturb caller SP mod `align_bytes`.
                #[inline(never)]
                fn call_with_depth(
                    depth: usize,
                    f: extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64,
                ) -> i64 {
                    let mut pad = [0u64; 3];
                    core::hint::black_box(&mut pad);
                    if depth > 0 {
                        call_with_depth(depth - 1, f)
                    } else {
                        f(1, 2, 3, 4, 5, 6, 7, 8, 100, 200)
                    }
                }
                for depth in 0..8 {
                    let got = call_with_depth(depth, f);
                    assert_eq!(
                        got, 336,
                        "align=2^{align_exp} depth={depth}: expected sum=336 and misalignment=0, got {got:#x}"
                    );
                }
            }
        }
    }

    #[test]
    fn overaligned_stack_frame_with_large_probed_sizes_executes_cleanly() {
        let alloc = blaze_own::testing::heap().alloc();

        // Test both unrolled probing (20 KiB) and multi-block probe loop (80 KiB).
        for slot_bytes in [20 * 1024u32, 80 * 1024u32] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let s_big = b.slot(slot_bytes, 6, SlotKind::Temp); // 64-byte aligned large slot
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let base = b.slot_addr(s_big);
            let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, base);
            let mask63 = b.iconst(Ty::I64, 63);
            let mis = b.binary(Op::And, Flags::NONE, addr, mask63);
            let last_off = b.iconst(Ty::I64, u128::from(slot_bytes - 8));
            let last_ptr = b.ptr_add(Flags::NONE, base, last_off);
            b.store(Flags::NONE, x, base, 0, MemAttrs::aligned(3));
            let k7 = b.iconst(Ty::I64, 7);
            let x2 = b.binary(Op::Add, Flags::NONE, x, k7);
            b.store(Flags::NONE, x2, last_ptr, 0, MemAttrs::aligned(3));
            let a = b.load(Ty::I64, Flags::NONE, base, 0, MemAttrs::aligned(3));
            let c = b.load(Ty::I64, Flags::NONE, last_ptr, 0, MemAttrs::aligned(3));
            let sum = b.binary(Op::Add, Flags::NONE, a, c);
            let k32 = b.iconst(Ty::I64, 32);
            let mis_hi = b.binary(Op::Shl, Flags::NONE, mis, k32);
            let res = b.binary(Op::Or, Flags::NONE, sum, mis_hi);
            b.ret(&[res]);

            let func = must_ok_msg(b.finish_checked(), "probed overaligned finish");
            let verified = must_ok_msg(verify(func.view()), "probed overaligned verify");
            let (emitted, clobbers, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must compile probed over-aligned large frames");
            assert!(clobbers.clobbers_gpr(16), "alignment writes X16");
            if slot_bytes == 80 * 1024 {
                assert!(clobbers.clobbers_gpr(17), "probe loop writes X17");
            }

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(i64) -> i64`.
                let f: extern "C" fn(i64) -> i64 = unsafe { exec.as_fn() };
                assert_eq!(f(20), 47, "slot_bytes={slot_bytes} mismatch");
            }
        }
    }

    #[test]
    fn overaligned_stack_slot_past_4kib_refuses_cleanly() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let s = b.slot(64, 13, SlotKind::Temp); // 8 KiB > 4 KiB limit
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.slot_addr(s);
        let a = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, p);
        b.ret(&[a]);
        let func = must_ok_msg(b.finish_checked(), "finish");
        let verified = must_ok_msg(verify(func.view()), "verify");
        let err = must_some_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc)
            .err(), "slot align > 4 KiB must refuse cleanly");
        assert!(matches!(err, TierError::Refused { what: "stack slot alignment > 4 KiB", .. }));
    }

    #[test]
    fn pre_opt_legalize_compiles_wide_512bit_vector_with_overaligned_slot_through_opt_misel() {
        let alloc = blaze_own::testing::heap().alloc();
        let v64 = must_some_msg(Ty::vector(blaze_lir::Scalar::I8, 64), "64x i8 vector ty");
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let slot = b.slot(64, 6, SlotKind::Temp); // 64-byte aligned slot matching simd_contains closure 3
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let dst = b.slot_addr(slot);
        let vec_val = b.load(v64, Flags::NONE, src, 0, MemAttrs::aligned(0));
        b.store(Flags::NONE, vec_val, dst, 0, MemAttrs::aligned(6));
        let b0 = b.load(Ty::I8, Flags::NONE, dst, 0, MemAttrs::aligned(0));
        let b63 = b.load(Ty::I8, Flags::NONE, dst, 63, MemAttrs::aligned(0));
        let e0 = b.convert(Op::Zext, Flags::NONE, Ty::I64, b0);
        let e63 = b.convert(Op::Zext, Flags::NONE, Ty::I64, b63);
        let sum = b.binary(Op::Add, Flags::NONE, e0, e63);
        b.ret(&[sum]);

        let func = must_ok_msg(b.finish_checked(), "512-bit vec LIR finish");
        let verified = must_ok_msg(verify(func.view()), "512-bit vec LIR verify");
        let machine = Machine {
            arch: Arch::Arm64,
            os: Os::MacOs,
            features: Machine::LSE | Machine::DOTPROD | Machine::CRC32,
        };
        let (rec, _insts, called, _clob) = must_ok_msg(crate::emit_opt_record_for_machine_with_abi(
            verified,
            &NoNames,
            &crate::RoutinePlaces::NONE,
            crate::OptRecordAbiOpts::for_machine(machine),
            &[],
            alloc,
        ), "opt must legalize 512-bit vector + overaligned slot cleanly");
        assert_eq!(called, crate::Called::NONE);
        // opt + SROA + misel collapses the 64-byte copy + 2-byte sum into compact register code
        // (whereas Reference emits >1.5 KB of stack-spilling loads/stores).
        assert!(
            rec.code.len() < 800,
            "expected compact opt/misel code for legalized 512-bit vector, got {} bytes",
            rec.code.len()
        );

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&rec.code, 0), "exec map");
            // SAFETY: Valid AAPCS64 function matching `(*const u8) -> i64`.
            let f: extern "C" fn(*const u8) -> i64 = unsafe { exec.as_fn() };
            let mut buf = [0u8; 64];
            buf[0] = 42;
            buf[63] = 99;
            assert_eq!(f(buf.as_ptr()), 141);
        }
    }

    #[test]
    fn neon_vector_icmp_sext_select_and_bitmask_all_widths_execute_correctly() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Exact `simd_contains` kernel: load two `<16 x i8>` chunks, `icmp eq` against two
        //    splats, `sext` to `<16 x i8>`, `and`, `icmp ne 0`, `bitmask -> u16`.
        {
            let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I8), Param::of(Ty::I8)],
                &[Param::of(Ty::I16)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p1 = b.param(Ty::PTR);
            let p2 = b.param(Ty::PTR);
            let c1 = b.param(Ty::I8);
            let c2 = b.param(Ty::I8);
            let v1 = b.load(v16, Flags::NONE, p1, 0, MemAttrs::aligned(0));
            let v2 = b.load(v16, Flags::NONE, p2, 0, MemAttrs::aligned(0));
            let s1 = b.convert(Op::Splat, Flags::NONE, v16, c1);
            let s2 = b.convert(Op::Splat, Flags::NONE, v16, c2);
            let m1 = b.icmp(IntCond::Eq, v1, s1);
            let m2 = b.icmp(IntCond::Eq, v2, s2);
            let e1 = b.convert(Op::Sext, Flags::NONE, v16, m1);
            let e2 = b.convert(Op::Sext, Flags::NONE, v16, m2);
            let both = b.binary(Op::And, Flags::NONE, e1, e2);
            let z0 = b.iconst(Ty::I8, 0);
            let vz = b.convert(Op::Splat, Flags::NONE, v16, z0);
            let nz = b.icmp(IntCond::Ne, both, vz);
            let mask = b.convert(Op::Bitmask, Flags::NONE, Ty::I16, nz);
            b.ret(&[mask]);

            let func = must_ok_msg(b.finish_checked(), "simd_contains kernel finish");
            let verified = must_ok_msg(verify(func.view()), "simd_contains kernel verify");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit native NEON icmp/sext/and/bitmask");
            // Compact pure-NEON code: ~20 instructions (<= 160 bytes), zero scalar loops!
            assert!(
                emitted.code.len() <= 160,
                "expected compact NEON kernel, got {} bytes",
                emitted.code.len()
            );

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*const u8, *const u8, u8, u8) -> u16`.
                let f: extern "C" fn(*const u8, *const u8, u8, u8) -> u16 = unsafe { exec.as_fn() };
                for bit in 0..16usize {
                    let mut a = [b'x'; 16];
                    let mut c = [b'y'; 16];
                    a[bit] = b'N';
                    c[bit] = b'Y';
                    // Add a false positive in `a` only at another lane.
                    a[(bit + 5) % 16] = b'N';
                    assert_eq!(f(a.as_ptr(), c.as_ptr(), b'N', b'Y'), 1u16 << bit);
                }
                let all_a = [b'N'; 16];
                let all_c = [b'Y'; 16];
                assert_eq!(f(all_a.as_ptr(), all_c.as_ptr(), b'N', b'Y'), 0xFFFF);
                assert_eq!(f(all_a.as_ptr(), all_c.as_ptr(), b'Z', b'Y'), 0);
            }
        }

        // 2. Test `Op::Bitmask` + `Op::Select` + `Op::Zext` + signed/unsigned `Icmp` for
        //    `<8 x i16>`, `<4 x i32>`, and `<2 x i64>`!
        for (scalar, lanes, expected_mask) in [
            (Scalar::I16, 8u32, 0b1010_0101u64),
            (Scalar::I32, 4u32, 0b1010u64),
            (Scalar::I64, 2u32, 0b10u64),
        ] {
            let vt = must_some_msg(Ty::vector(scalar, lanes), "vec ty");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let va = b.load(vt, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(vt, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            let m_gt = b.icmp(IntCond::Sgt, va, vb);
            let sel = b.select(Flags::NONE, m_gt, va, vb);
            let z = b.convert(Op::Zext, Flags::NONE, vt, m_gt);
            let combined = b.binary(Op::Add, Flags::NONE, sel, z);
            b.store(Flags::NONE, combined, pout, 0, MemAttrs::aligned(0));
            let bm = b.convert(Op::Bitmask, Flags::NONE, Ty::I64, m_gt);
            b.ret(&[bm]);

            let func = must_ok_msg(b.finish_checked(), "vec mask width finish");
            let verified = must_ok_msg(verify(func.view()), "vec mask width verify");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit vec icmp/select/zext/bitmask for all 128-bit widths");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*const u8, *const u8, *mut u8) -> u64`.
                let f: extern "C" fn(*const u8, *const u8, *mut u8) -> u64 = unsafe { exec.as_fn() };
                let mut a_bytes = [0u8; 16];
                let mut b_bytes = [0u8; 16];
                let mut out_bytes = [0u8; 16];
                match lanes {
                    8 => {
                        let a: [i16; 8] = [10, -5, 7, 3, -1, 20, 0, 100];
                        let bb: [i16; 8] = [5, 0, 2, 3, 0, 10, 1, -50];
                        for (i, &v) in a.iter().enumerate() {
                            a_bytes[i * 2..i * 2 + 2].copy_from_slice(&v.to_le_bytes());
                        }
                        for (i, &v) in bb.iter().enumerate() {
                            b_bytes[i * 2..i * 2 + 2].copy_from_slice(&v.to_le_bytes());
                        }
                        let got = f(a_bytes.as_ptr(), b_bytes.as_ptr(), out_bytes.as_mut_ptr());
                        assert_eq!(got, expected_mask, "lanes=8 bitmask mismatch");
                        let lane0 = i16::from_le_bytes([out_bytes[0], out_bytes[1]]);
                        let lane1 = i16::from_le_bytes([out_bytes[2], out_bytes[3]]);
                        assert_eq!(lane0, 11); // max(10, 5) + 1
                        assert_eq!(lane1, 0); // max(-5, 0) + 0
                    }
                    4 => {
                        let a: [i32; 4] = [-10, 50, 0, 99];
                        let bb: [i32; 4] = [0, 20, 5, -1];
                        for (i, &v) in a.iter().enumerate() {
                            a_bytes[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
                        }
                        for (i, &v) in bb.iter().enumerate() {
                            b_bytes[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
                        }
                        let got = f(a_bytes.as_ptr(), b_bytes.as_ptr(), out_bytes.as_mut_ptr());
                        assert_eq!(got, expected_mask, "lanes=4 bitmask mismatch");
                        let lane1 = i32::from_le_bytes(must_ok(out_bytes[4..8].try_into()));
                        assert_eq!(lane1, 51);
                    }
                    2 => {
                        let a: [i64; 2] = [-100, 200];
                        let bb: [i64; 2] = [0, 100];
                        for (i, &v) in a.iter().enumerate() {
                            a_bytes[i * 8..i * 8 + 8].copy_from_slice(&v.to_le_bytes());
                        }
                        for (i, &v) in bb.iter().enumerate() {
                            b_bytes[i * 8..i * 8 + 8].copy_from_slice(&v.to_le_bytes());
                        }
                        let got = f(a_bytes.as_ptr(), b_bytes.as_ptr(), out_bytes.as_mut_ptr());
                        assert_eq!(got, expected_mask, "lanes=2 bitmask mismatch");
                        let lane1 = i64::from_le_bytes(must_ok(out_bytes[8..16].try_into()));
                        assert_eq!(lane1, 201);
                    }
                    _ => unreachable!(),
                }
            }
        }

        // 3. Test NEON reductions (`ReduceAnd`, `ReduceOr`, `ReduceXor`, `ReduceAdd`,
        //    `ReduceUmin`, `ReduceUmax`, `ReduceSmin`, `ReduceSmax`) + `Extract` on `<16 x i8>`.
        {
            let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let v = b.load(v16, Flags::NONE, p, 0, MemAttrs::aligned(0));
            let r_and = b.convert(Op::ReduceAnd, Flags::NONE, Ty::I8, v);
            let r_or = b.convert(Op::ReduceOr, Flags::NONE, Ty::I8, v);
            let r_xor = b.convert(Op::ReduceXor, Flags::NONE, Ty::I8, v);
            let r_add = b.convert(Op::ReduceAdd, Flags::NONE, Ty::I8, v);
            let r_umin = b.convert(Op::ReduceUmin, Flags::NONE, Ty::I8, v);
            let r_umax = b.convert(Op::ReduceUmax, Flags::NONE, Ty::I8, v);
            let r_smin = b.convert(Op::ReduceSmin, Flags::NONE, Ty::I8, v);
            let r_ext = b.extract(v, 11);
            let parts = [r_and, r_or, r_xor, r_add, r_umin, r_umax, r_smin, r_ext];
            let mut acc = b.iconst(Ty::I64, 0);
            for (k, &pv) in parts.iter().enumerate() {
                let z = b.convert(Op::Zext, Flags::NONE, Ty::I64, pv);
                let sh = b.iconst(Ty::I64, blaze_own::blaze_int::Cast::<usize, u128>::widen(k * 8));
                let s = b.binary(Op::Shl, Flags::NONE, z, sh);
                acc = b.binary(Op::Or, Flags::NONE, acc, s);
            }
            b.ret(&[acc]);
            let func = must_ok_msg(b.finish_checked(), "neon reduce finish");
            let verified = must_ok_msg(verify(func.view()), "neon reduce verify");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit NEON reductions and extract");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*const u8) -> u64`.
                let f: extern "C" fn(*const u8) -> u64 = unsafe { exec.as_fn() };
                let data: [u8; 16] = [
                    0x81, 0x03, 0x05, 0x07, 0x09, 0x0b, 0x0d, 0x0f,
                    0x11, 0x13, 0x15, 0xab, 0x19, 0x1b, 0x1d, 0x7f,
                ];
                let got = f(data.as_ptr());
                let want_and = data.iter().copied().fold(0xffu8, |a, b| a & b);
                let want_or = data.iter().copied().fold(0x00u8, |a, b| a | b);
                let want_xor = data.iter().copied().fold(0x00u8, |a, b| a ^ b);
                let want_add = data.iter().copied().fold(0u8, u8::wrapping_add);
                let want_umin = must_some(data.iter().copied().min());
                let want_umax = must_some(data.iter().copied().max());
                let want_smin = must_some(data.iter().map(|&x| x.cast_signed()).min()).cast_unsigned();
                let want_ext = data[11];
                let want = u64::from_le_bytes([
                    want_and, want_or, want_xor, want_add, want_umin, want_umax, want_smin, want_ext,
                ]);
                assert_eq!(got, want, "NEON reduce/extract packed mismatch: got={got:#018x} want={want:#018x}");
            }
        }

        // 4. Test NEON `Op::Shuffle` across identity, `ext`, 1-vector splat/permute, and 2-vector
        //    mixed interleave on `<16 x i8>` and `<4 x i32>`.
        {
            let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pa = b.param(Ty::PTR);
            let pb = b.param(Ty::PTR);
            let pout = b.param(Ty::PTR);
            let va = b.load(v16, Flags::NONE, pa, 0, MemAttrs::aligned(0));
            let vb = b.load(v16, Flags::NONE, pb, 0, MemAttrs::aligned(0));
            // 4a: ext (shift by 5 across a||b)
            let s_ext = b.shuffle(v16, va, vb, &[5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]);
            // 4b: 1-vector broadcast lane 3
            let s_bcast = b.shuffle(v16, va, vb, &[3; 16]);
            // 4c: 2-vector mixed interleave (even lanes from a, odd lanes from b)
            let s_mix = b.shuffle(v16, va, vb, &[0, 17, 2, 19, 4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14, 31]);
            b.store(Flags::NONE, s_ext, pout, 0, MemAttrs::aligned(0));
            b.store(Flags::NONE, s_bcast, pout, 16, MemAttrs::aligned(0));
            b.store(Flags::NONE, s_mix, pout, 32, MemAttrs::aligned(0));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "neon shuffle finish");
            let verified = must_ok_msg(verify(func.view()), "neon shuffle verify");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit NEON shuffle for ext/broadcast/mixed");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*const u8, *const u8, *mut u8)`.
                let f: extern "C" fn(*const u8, *const u8, *mut u8) = unsafe { exec.as_fn() };
                let a: [u8; 16] = core::array::from_fn(|i| 10 + must_ok_msg(u8::try_from(i), "lane index"));
                let bb: [u8; 16] = core::array::from_fn(|i| 100 + must_ok_msg(u8::try_from(i), "lane index"));
                let mut out = [0u8; 48];
                f(a.as_ptr(), bb.as_ptr(), out.as_mut_ptr());
                let want_ext: [u8; 16] = [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 100, 101, 102, 103, 104];
                let want_bcast: [u8; 16] = [13; 16];
                let want_mix: [u8; 16] = [10, 101, 12, 103, 14, 105, 16, 107, 18, 109, 20, 111, 22, 113, 24, 115];
                assert_eq!(&out[0..16], &want_ext, "shuffle ext mismatch");
                assert_eq!(&out[16..32], &want_bcast, "shuffle broadcast mismatch");
                assert_eq!(&out[32..48], &want_mix, "shuffle mixed mismatch");
            }
        }

        // 5. Full opt (`EmitProfile::Opt`, `is_hot = true`) end-to-end test on an over-aligned
        //    (64 B) `simd_contains`-style kernel with intermediate stack temps + `icmp`/`sext`/
        //    `and`/`shuffle`/`reduce_and`/`bitmask`: verifies SROA + mid-end + `misel` emit
        //    compact pure-NEON code with `Called::NONE` (zero scalar legalization fallback).
        {
            let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I8), Param::of(Ty::I8)],
                &[Param::of(Ty::I16)],
            );
            b.set_signature(sig);
            let s_over = b.slot(64, 6, SlotKind::Temp); // 64-byte aligned slot
            let s_tmp = b.slot(16, 4, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p1 = b.param(Ty::PTR);
            let p2 = b.param(Ty::PTR);
            let c1 = b.param(Ty::I8);
            let c2 = b.param(Ty::I8);
            let a_over = b.slot_addr(s_over);
            let a_tmp = b.slot_addr(s_tmp);
            let v1 = b.load(v16, Flags::NONE, p1, 0, MemAttrs::aligned(0));
            let v2 = b.load(v16, Flags::NONE, p2, 0, MemAttrs::aligned(0));
            b.store(Flags::NONE, v1, a_over, 0, MemAttrs::aligned(6));
            let v1_r = b.load(v16, Flags::NONE, a_over, 0, MemAttrs::aligned(6));
            let s1 = b.convert(Op::Splat, Flags::NONE, v16, c1);
            let s2 = b.convert(Op::Splat, Flags::NONE, v16, c2);
            let m1 = b.icmp(IntCond::Eq, v1_r, s1);
            let m2 = b.icmp(IntCond::Eq, v2, s2);
            let e1 = b.convert(Op::Sext, Flags::NONE, v16, m1);
            let e2 = b.convert(Op::Sext, Flags::NONE, v16, m2);
            let both = b.binary(Op::And, Flags::NONE, e1, e2);
            b.store(Flags::NONE, both, a_tmp, 0, MemAttrs::aligned(4));
            let both_r = b.load(v16, Flags::NONE, a_tmp, 0, MemAttrs::aligned(4));
            let z0 = b.iconst(Ty::I8, 0);
            let vz = b.convert(Op::Splat, Flags::NONE, v16, z0);
            let nz = b.icmp(IntCond::Ne, both_r, vz);
            let mask = b.convert(Op::Bitmask, Flags::NONE, Ty::I16, nz);
            b.ret(&[mask]);

            let func = must_ok_msg(b.finish_checked(), "full opt simd_contains finish");
            let verified = must_ok_msg(verify(func.view()), "full opt simd_contains verify");
            let machine = Machine {
                arch: Arch::Arm64,
                os: Os::MacOs,
                features: Machine::LSE | Machine::DOTPROD | Machine::CRC32,
            };
            let mut opts = crate::OptRecordAbiOpts::for_machine(machine);
            opts.is_hot = true;
            let (rec, _insts, called, _clob) = must_ok_msg(crate::emit_opt_record_for_machine_with_abi(
                verified,
                &NoNames,
                &crate::RoutinePlaces::NONE,
                opts,
                &[],
                alloc,
            ), "full opt must compile overaligned NEON kernel cleanly");
            assert_eq!(called, crate::Called::NONE);
            assert!(
                rec.code.len() <= 200,
                "expected compact opt pure-NEON code (SROA + misel), got {} bytes",
                rec.code.len()
            );

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&rec.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*const u8, *const u8, u8, u8) -> u16`.
                let f: extern "C" fn(*const u8, *const u8, u8, u8) -> u16 = unsafe { exec.as_fn() };
                let mut a = [b'.'; 16];
                let mut c = [b'.'; 16];
                a[2] = b'A';
                c[2] = b'B';
                a[13] = b'A';
                c[13] = b'B';
                assert_eq!(f(a.as_ptr(), c.as_ptr(), b'A', b'B'), (1u16 << 2) | (1u16 << 13));
            }
        }
    }

    #[test]
    fn vec128_neg_shifts_and_128b_inline_memmove_execute_exact() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let machine = Machine {
            arch: Arch::Arm64,
            os: Os::MacOs,
            features: Machine::LSE | Machine::DOTPROD | Machine::CRC32,
        };

        // 1. Native 128-bit NEON vector `Neg`, immediate splat `Shl`/`Lshr`/`Ashr`, and dynamic
        //    vector `Shl`/`Lshr`/`Ashr` on `<4 x i32>` (including BLAKE3's `rotr(x, 12)` pattern).
        {
            let v4 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let in_p = b.param(Ty::PTR);
            let sh_p = b.param(Ty::PTR);
            let out_p = b.param(Ty::PTR);
            let x = b.load(v4, Flags::NONE, in_p, 0, MemAttrs::aligned(4));
            let s = b.load(v4, Flags::NONE, sh_p, 0, MemAttrs::aligned(4));
            // BLAKE3 immediate rotr 12: `(x >> 12) | (x << 20)`
            let c12 = b.iconst(Ty::I32, 12);
            let c20 = b.iconst(Ty::I32, 20);
            let s12 = b.convert(Op::Splat, Flags::NONE, v4, c12);
            let s20 = b.convert(Op::Splat, Flags::NONE, v4, c20);
            let r_shr = b.binary(Op::Lshr, Flags::IN_RANGE, x, s12);
            let r_shl = b.binary(Op::Shl, Flags::IN_RANGE, x, s20);
            let rotr12 = b.binary(Op::Or, Flags::NONE, r_shr, r_shl);
            let c5 = b.iconst(Ty::I32, 5);
            let s5 = b.convert(Op::Splat, Flags::NONE, v4, c5);
            let imm_ashr = b.binary(Op::Ashr, Flags::IN_RANGE, x, s5);
            let neg_x = b.unary(Op::Neg, Flags::NONE, x);
            let dyn_shl = b.binary(Op::Shl, Flags::IN_RANGE, x, s);
            let dyn_lshr = b.binary(Op::Lshr, Flags::IN_RANGE, x, s);
            let dyn_ashr = b.binary(Op::Ashr, Flags::IN_RANGE, x, s);
            b.store(Flags::NONE, rotr12, out_p, 0, MemAttrs::aligned(4));
            b.store(Flags::NONE, imm_ashr, out_p, 16, MemAttrs::aligned(4));
            b.store(Flags::NONE, neg_x, out_p, 32, MemAttrs::aligned(4));
            b.store(Flags::NONE, dyn_shl, out_p, 48, MemAttrs::aligned(4));
            b.store(Flags::NONE, dyn_lshr, out_p, 64, MemAttrs::aligned(4));
            b.store(Flags::NONE, dyn_ashr, out_p, 80, MemAttrs::aligned(4));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "vec shift finish");
            let verified = must_ok_msg(verify(func.view()), "vec shift verify");
            let (emitted, _clob, _stats) = must_ok_msg(emit_mfunc_ssa_a64(
                verified,
                &NoNames,
                MIseOpts {
                    machine,
                    call_mode: CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode: false,
                    sfi: None,
                },
                alloc,
            ), "misel must emit native NEON vec128 shifts and neg");
            assert!(emitted.relocs.is_empty(), "native NEON shifts must have zero relocs");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*const u32, *const u32, *mut u32)`.
                let f: extern "C" fn(*const u32, *const u32, *mut u32) = unsafe { exec.as_fn() };
                let input = &Aligned16([0x8000_1234u32, 0x7fff_abcd, 0x0000_0001, 0xffff_fffe]).0;
                let shifts = &Aligned16([0u32, 3, 15, 31]).0;
                let out = &mut Aligned16([0u32; 24]).0;
                f(input.as_ptr(), shifts.as_ptr(), out.as_mut_ptr());
                for i in 0..4 {
                    assert_eq!(out[i], input[i].rotate_right(12), "rotr12 lane {i}");
                    assert_eq!(out[4 + i], (input[i].cast_signed() >> 5).cast_unsigned(), "imm_ashr lane {i}");
                    assert_eq!(out[8 + i], input[i].wrapping_neg(), "neg lane {i}");
                    assert_eq!(out[12 + i], input[i] << shifts[i], "dyn_shl lane {i}");
                    assert_eq!(out[16 + i], input[i] >> shifts[i], "dyn_lshr lane {i}");
                    assert_eq!(out[20 + i], (input[i].cast_signed() >> shifts[i]).cast_unsigned(), "dyn_ashr lane {i}");
                }
            }
        }

        // 2. Overlap-safe inline `Op::Memmove` up to 128 bytes: zero C runtime calls (`relocs.is_empty()`),
        //    verified on both forward-overlapping (`dst = src + 8`) and backward-overlapping (`dst = src - 8`).
        for len in [64u64, 128u64] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let src = b.param(Ty::PTR);
            let n = b.iconst(Ty::I64, u128::from(len));
            b.bulk(Op::Memmove, Flags::NONE, dst, src, n, MemAttrs::aligned(0));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "inline memmove finish");
            let verified = must_ok_msg(verify(func.view()), "inline memmove verify");
            let (emitted, _clob, _stats) = must_ok_msg(emit_mfunc_ssa_a64(
                verified,
                &NoNames,
                MIseOpts {
                    machine,
                    call_mode: CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode: false,
                    sfi: None,
                },
                alloc,
            ), "misel must inline 64B/128B memmove");
            assert!(emitted.relocs.is_empty(), "len={len} memmove must be inline with zero relocs");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*mut u8, *const u8)`.
                let f: extern "C" fn(*mut u8, *const u8) = unsafe { exec.as_fn() };
                let n = must_ok_msg(usize::try_from(len), "memmove size");
                // Forward overlap: dst = buf + 16, src = buf + 8
                let mut buf = [0u8; 160];
                for (i, slot) in buf.iter_mut().enumerate() {
                    *slot = must_ok_msg(u8::try_from(i), "buffer index").wrapping_mul(7).wrapping_add(3);
                }
                let mut expect = buf;
                expect.copy_within(8..8 + n, 16);
                // Derive both overlapping pointers from one mutable borrow, just as
                // copy_within above uses a single buffer for both ranges.
                let base = buf.as_mut_ptr();
                f(base.wrapping_add(16), base.wrapping_add(8));
                assert_eq!(buf, expect, "forward overlapping {n}B memmove mismatch");
                // Backward overlap: dst = buf + 8, src = buf + 16
                let mut expect2 = buf;
                expect2.copy_within(16..16 + n, 8);
                let base = buf.as_mut_ptr();
                f(base.wrapping_add(8), base.wrapping_add(16));
                assert_eq!(buf, expect2, "backward overlapping {n}B memmove mismatch");
            }
        }

        // 3. Dead const-generic non-native vector arm (`match 4 { 2 => <2 x i32>, 4 => <4 x i32> }`)
        //    is pruned before `needs_pre_opt_legalize` so the live 128-bit NEON arm stays native.
        {
            let v2 = must_some_msg(Ty::vector(Scalar::I32, 2), "v2i32");
            let v4 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let [entry, dead_v2, live_v4] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let p_in = b.param(Ty::PTR);
            let p_out = b.param(Ty::PTR);
            let c4 = b.iconst(Ty::I64, 4);
            let c2 = b.iconst(Ty::I64, 2);
            let is_two = b.icmp(IntCond::Eq, c4, c2);
            b.br(Flags::NONE, is_two, (dead_v2, &[]), (live_v4, &[]));

            b.begin(dead_v2);
            let dv = b.load(v2, Flags::NONE, p_in, 0, MemAttrs::aligned(3));
            let dv2 = b.binary(Op::Add, Flags::NONE, dv, dv);
            b.store(Flags::NONE, dv2, p_out, 0, MemAttrs::aligned(3));
            b.ret(&[]);

            b.begin(live_v4);
            let lv = b.load(v4, Flags::NONE, p_in, 0, MemAttrs::aligned(4));
            let lv2 = b.binary(Op::Add, Flags::NONE, lv, lv);
            b.store(Flags::NONE, lv2, p_out, 0, MemAttrs::aligned(4));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "dead arm finish");
            let verified = must_ok_msg(verify(func.view()), "dead arm verify");
            let mut opts = crate::OptRecordAbiOpts::for_machine(machine);
            opts.is_hot = true;
            let (rec, _insts, called, _clob) = must_ok_msg(crate::emit_opt_record_for_machine_with_abi(
                verified,
                &NoNames,
                &crate::RoutinePlaces::NONE,
                opts,
                &[],
                alloc,
            ), "dead non-native arm must prune cleanly");
            assert_eq!(called, crate::Called::NONE);
            assert!(
                rec.code.len() <= 64,
                "expected compact 128-bit NEON code without scalar legalization, got {} bytes",
                rec.code.len()
            );
        }
    }

    #[test]
    fn misel_handles_memcmp_with_vec128_and_preserves_vec128_across_calls() {
        use blaze_lir::Scalar;

        let alloc = test_alloc();
        let machine = MAC_ARM64;

        // 1. `Op::Memcmp` + `<16 x i8>` in one function (`core::str::pattern::simd_contains` shape):
        //    `misel` must accept it directly (no fallback to `isel` / scalarization!).
        {
            let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let [entry, fallback, done] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let a = b.param(Ty::PTR);
            let bp = b.param(Ty::PTR);
            let n = b.param(Ty::I64);
            let va = b.load(v16, Flags::NONE, a, 0, MemAttrs::aligned(0));
            let vb = b.load(v16, Flags::NONE, bp, 0, MemAttrs::aligned(0));
            let diff = b.binary(Op::Xor, Flags::NONE, va, vb);
            let diff_i64 = b.convert(Op::Bitcast, Flags::NONE, must_some_msg(Ty::vector(Scalar::I64, 2), "v2i64"), diff);
            let lane0 = b.extract(diff_i64, 0);
            let z0 = b.iconst(Ty::I64, 0);
            let hit = b.icmp(IntCond::Eq, lane0, z0);
            b.br(Flags::NONE, hit, (fallback, &[]), (done, &[]));

            b.begin(fallback);
            let cmp = b.memcmp(a, bp, n, MemAttrs::aligned(0));
            b.ret(&[cmp]);

            b.begin(done);
            let neg1 = b.iconst(Ty::I32, u128::from(u32::MAX));
            b.ret(&[neg1]);

            let func = must_ok_msg(b.finish_checked(), "memcmp+vec128 finish");
            let verified = must_ok_msg(verify(func.view()), "memcmp+vec128 verify");
            let (emitted, _clob, _stats) = must_ok_msg(emit_mfunc_ssa_a64(
                verified,
                &NoNames,
                MIseOpts {
                    machine,
                    call_mode: CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode: false,
                    sfi: None,
                },
                alloc,
            ), "misel must accept Op::Memcmp alongside 128-bit NEON");
            assert_eq!(
                emitted.relocs.len(),
                1,
                "Op::Memcmp must emit exactly one C runtime relocation for memcmp"
            );
            assert!(
                emitted.code.len() <= 160,
                "expected compact NEON + memcmp code, got {} bytes",
                emitted.code.len()
            );
        }

        // 2. AAPCS64 soundness: a `Vec128` live across an external call MUST NOT be assigned to
        //    `V8..=V15` (whose upper 64 bits are caller-saved under AAPCS64!). Verify live on Apple Silicon
        //    with a callee that explicitly clobbers the upper 64 bits of `v8..=v15` while preserving `d8..=d15`.
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            // SAFETY: no prologue or epilogue may restore D8..D15 and thereby zero
            // the upper lanes. The body implements the complete AAPCS64 leaf below.
            #[unsafe(naked)]
            extern "C" fn clobber_upper_v8_to_v15() {
                // SAFETY: X9 is caller-saved. INS changes only caller-saved upper lanes,
                // preserving D8..D15. SP and LR are untouched, and RET returns via LR.
                core::arch::naked_asm!(
                    "mov x9, #0xbabe",
                    "movk x9, #0xcafe, lsl #16",
                    "movk x9, #0xbeef, lsl #32",
                    "movk x9, #0xdead, lsl #48",
                    "ins v8.d[1], x9",
                    "ins v9.d[1], x9",
                    "ins v10.d[1], x9",
                    "ins v11.d[1], x9",
                    "ins v12.d[1], x9",
                    "ins v13.d[1], x9",
                    "ins v14.d[1], x9",
                    "ins v15.d[1], x9",
                    "ret",
                )
            }

            let v4 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[],
            );
            b.set_signature(sig);
            let callee_sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.param(Ty::PTR);
            let dst = b.param(Ty::PTR);
            let fn_ptr = b.param(Ty::PTR);
            let mut vecs: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(4, alloc);
            for i in 0..4 {
                vecs.push(b.load(v4, Flags::NONE, src, i * 16, MemAttrs::aligned(4)));
            }
            let _ = b.call_indirect(Flags::NONE, fn_ptr, callee_sig, &[]);
            for (i, &v) in vecs.iter().enumerate() {
                b.store(Flags::NONE, v, dst, must_ok_msg(i32::try_from(i), "store index") * 16, MemAttrs::aligned(4));
            }
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "vec128 across call finish");
            let verified = must_ok_msg(verify(func.view()), "vec128 across call verify");
            let (emitted, _clob, _stats) = must_ok_msg(emit_mfunc_ssa_a64(
                verified,
                &NoNames,
                MIseOpts {
                    machine,
                    call_mode: CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode: false,
                    sfi: None,
                },
                alloc,
            ), "misel must spill vec128 across calls rather than using v8..=v15");
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
            // SAFETY: Valid AAPCS64 function matching `(*const u32, *mut u32, extern "C" fn())`.
            let f: extern "C" fn(*const u32, *mut u32, extern "C" fn()) = unsafe { exec.as_fn() };
            let input = &mut Aligned16([0u32; 16]).0;
            for (i, slot) in input.iter_mut().enumerate() {
                *slot = 0x1111_0001u32.wrapping_add(must_ok_msg(u32::try_from(i), "lane index").wrapping_mul(0x0102_0304));
            }
            let output = &mut Aligned16([0u32; 16]).0;
            f(input.as_ptr(), output.as_mut_ptr(), clobber_upper_v8_to_v15);
            assert_eq!(output, input, "upper 64 bits of live Vec128 were clobbered across AAPCS64 call!");
        }
    }

    #[test]
    fn opt_strips_dead_assume_tree_and_emits_neon_rev_and_masked_const_shifts() {
        use blaze_lir::Scalar;

        let alloc = test_alloc();
        let machine = MAC_ARM64;

        // 1. Dead `Op::Assume` proof tree (exact `core::simd::Mask::from_simd` pattern) must be
        //    stripped before machine lowering so zero dead NEON/cset instructions are emitted.
        {
            let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
            let v2i64 = must_some_msg(Ty::vector(Scalar::I64, 2), "v2i64");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.param(Ty::PTR);
            let dst = b.param(Ty::PTR);
            let v = b.load(v16, Flags::NONE, src, 0, MemAttrs::aligned(4));
            // Dead proof tree feeding ONLY `Op::Assume` (including `Op::ReduceAnd`, exact `Mask::from_simd` shape):
            let z8 = b.iconst(Ty::I8, 0);
            let ff8 = b.iconst(Ty::I8, 0xff);
            let vz = b.convert(Op::Splat, Flags::NONE, v16, z8);
            let vff = b.convert(Op::Splat, Flags::NONE, v16, ff8);
            let t1 = b.binary(Op::Xor, Flags::NONE, v, vz);
            let t2 = b.binary(Op::Xor, Flags::NONE, v, vff);
            let t3 = b.binary(Op::Or, Flags::NONE, t1, t2);
            let red = b.convert(Op::ReduceAnd, Flags::NONE, Ty::I8, t3);
            let cond = b.icmp(IntCond::Ne, red, z8);
            b.assume(cond);
            b.store(Flags::NONE, v, dst, 0, MemAttrs::aligned(4));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "assume strip finish");
            let verified = must_ok_msg(verify(func.view()), "assume strip verify");
            let mut opts = crate::OptRecordAbiOpts::for_machine(machine);
            opts.is_hot = true;
            let (rec, _insts, called, _clob) = must_ok_msg(crate::emit_opt_record_for_machine_with_abi(
                verified,
                &NoNames,
                &crate::RoutinePlaces::NONE,
                opts,
                &[],
                alloc,
            ), "opt emit with assume");
            assert_eq!(called, crate::Called::NONE);
            assert!(
                rec.code.len() <= 24,
                "dead Op::Assume proof tree should strip down to load+store+ret (<=24B), got {}B",
                rec.code.len()
            );
        }

        // 2. NEON `rev32.8h`, `rev32.16b`, `rev16.16b`, `rev64.4s` + masked constant splat shift
        //    (`Op::And(Op::Splat(12), Op::Splat(31))` -> `ushr.4s #12`) execute bit-exact on Mac.
        {
            let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
            let v4 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.param(Ty::PTR);
            let dst = b.param(Ty::PTR);
            let vb = b.load(v16, Flags::NONE, src, 0, MemAttrs::aligned(4));
            let r32_8h = b.shuffle(v16, vb, vb, &[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13]);
            let r32_16b = b.shuffle(v16, vb, vb, &[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12]);
            let r16_16b = b.shuffle(v16, vb, vb, &[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]);
            let r64_4s = b.shuffle(v16, vb, vb, &[4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11]);
            let vw = b.convert(Op::Bitcast, Flags::NONE, v4, vb);
            let k12 = b.iconst(Ty::I32, 12);
            let k31 = b.iconst(Ty::I32, 31);
            let s12 = b.convert(Op::Splat, Flags::NONE, v4, k12);
            let s31 = b.convert(Op::Splat, Flags::NONE, v4, k31);
            let masked = b.binary(Op::And, Flags::NONE, s12, s31);
            let shifted = b.binary(Op::Lshr, Flags::NONE, vw, masked);
            let variable = b.binary(Op::Lshr, Flags::NONE, vw, vw);

            b.store(Flags::NONE, r32_8h, dst, 0, MemAttrs::aligned(4));
            b.store(Flags::NONE, r32_16b, dst, 16, MemAttrs::aligned(4));
            b.store(Flags::NONE, r16_16b, dst, 32, MemAttrs::aligned(4));
            b.store(Flags::NONE, r64_4s, dst, 48, MemAttrs::aligned(4));
            b.store(Flags::NONE, shifted, dst, 64, MemAttrs::aligned(4));
            b.store(Flags::NONE, variable, dst, 80, MemAttrs::aligned(4));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "rev+shift finish");
            let verified = must_ok_msg(verify(func.view()), "rev+shift verify");
            let (emitted, _clob, _stats) = must_ok_msg(emit_mfunc_ssa_a64(
                verified,
                &NoNames,
                MIseOpts {
                    machine,
                    call_mode: CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode: false,
                    sfi: None,
                },
                alloc,
            ), "misel must lower rev32/rev16/rev64 and masked const shifts");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*const u32, *mut u32)` with 16-byte aligned buffers.
                let f: extern "C" fn(*const u32, *mut u32) = unsafe { exec.as_fn() };
                let input = Aligned16([0x0102_0304u32, 0x1122_3344, 0xaabb_ccdd, 0xfeed_face]);
                let mut out = Aligned16([0u32; 24]);
                f(input.0.as_ptr(), out.0.as_mut_ptr());
                for i in 0..4 {
                    assert_eq!(out.0[i], input.0[i].rotate_right(16), "rev32.8h lane {i}");
                    assert_eq!(out.0[4 + i], input.0[i].swap_bytes(), "rev32.16b lane {i}");
                    let [a, b, c, d] = input.0[i].to_le_bytes();
                    let lo = u32::from(u16::from_be_bytes([a, b]));
                    let hi = u32::from(u16::from_be_bytes([c, d]));
                    assert_eq!(out.0[8 + i], lo | (hi << 16), "rev16.16b lane {i}");
                    assert_eq!(out.0[16 + i], input.0[i] >> 12, "masked const ushr lane {i}");
                    assert_eq!(out.0[20 + i], input.0[i] >> (input.0[i] & 31), "variable ushr lane {i}");
                }
                assert_eq!(&out.0[12..16], &[input.0[1], input.0[0], input.0[3], input.0[2]], "rev64.4s");
            }
        }
    }

    #[test]
    fn misel_ipra_call_clobbers_survive_pre_ra_mopt_block_relocation() {
        use blaze_code::record::{Symbol, Target};
        use blaze_tier::{CallClobbers, RegSet};

        let alloc = test_alloc();
        const SYM_CLOB: Symbol = Symbol([0x11; 32]);
        const SYM_CLEAN: Symbol = Symbol([0x22; 32]);

        struct TwoCalleeNames;
        impl Names for TwoCalleeNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Func(0) => Some(Named::Symbol(SYM_CLOB)),
                    Outside::Func(1) => Some(Named::Symbol(SYM_CLEAN)),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }

            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        // Caller `(sel: i64, x: i64) -> i64`:
        // - `b_join(arg)` is a normal block placed before cold `b_cold_short` in initial layout.
        //   It keeps `saved = x + 0x1234` live across `call callee_clobbers_all(arg)` (full C ABI).
        // - `b_cold_short` is a cold short block (`<= 6` insts) that calls `callee_leaf_clean(x)`
        //   (narrow IPRA clobbers: only `x0`) and jumps directly to `b_join(v)`.
        // Pre-RA `mopt` Pass 4d relocates `b_cold_short` immediately before `b_join` in
        // `func.block_order`, swapping the two calls' order in `block_order`!
        // With `MNoteKind::CallClobbers` attached per-instruction, `callee_clobbers_all` keeps
        // its full `C_ABI_ARM64` clobbers so `saved` is allocated to a callee-saved register.
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let caller_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(caller_sig);
        let ref_clob = b.reference(RefKind::Func, 0);
        let ref_clean = b.reference(RefKind::Func, 1);

        let b_entry = b.create_block(BlockKind::Normal);
        let b_a = b.create_block(BlockKind::Normal);
        let b_ret_a = b.create_block(BlockKind::Normal);
        let b_b = b.create_block(BlockKind::Normal);
        let b_ret_b = b.create_block(BlockKind::Normal);
        let b_join = b.create_block(BlockKind::Normal);
        let b_cold_short = b.create_block(BlockKind::Cold);

        b.begin(b_entry);
        let sel = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let k0 = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        let k2 = b.iconst(Ty::I64, 2);
        let k_off = b.iconst(Ty::I64, 0x1234);
        let c0 = b.icmp(IntCond::Eq, sel, k0);
        b.br(Flags::NONE, c0, (b_a, &[]), (b_b, &[]));

        b.begin(b_a);
        let c1 = b.icmp(IntCond::Eq, sel, k1);
        b.br(Flags::NONE, c1, (b_ret_a, &[]), (b_join, &[x]));

        b.begin(b_ret_a);
        b.ret(&[x]);

        b.begin(b_b);
        let c2 = b.icmp(IntCond::Eq, sel, k2);
        b.br(Flags::NONE, c2, (b_ret_b, &[]), (b_cold_short, &[]));

        b.begin(b_ret_b);
        b.ret(&[x]);

        b.begin(b_join);
        let arg = b.param(Ty::I64);
        let saved = b.binary(Op::Add, Flags::NONE, x, k_off);
        let call_clob = b.call(Flags::NONE, ref_clob, callee_sig, &[arg]);
        let ans = b.binary(Op::Add, Flags::NONE, call_clob, saved);
        b.ret(&[ans]);

        b.begin(b_cold_short);
        let call_clean = b.call(Flags::NONE, ref_clean, callee_sig, &[x]);
        b.jump((b_join, &[call_clean]));

        let func = must_ok_msg(b.finish_checked(), "ipra reloc caller finish");
        let verified = must_ok_msg(verify(func.view()), "ipra reloc caller verify");

        // Locate the two LIR call indices and supply distinct IPRA CallClobbers:
        // - `call_clob` (`Outside::Func(0)`): full C ABI clobbers (`x0..x18`, `v0..v31`).
        // - `call_clean` (`Outside::Func(1)`): narrow clobbers (only `x0`).
        let mut call_clob_idx = None;
        let mut call_clean_idx = None;
        for i in 0..verified.view().len() {
            if verified.view().op(i) == Op::Call {
                let r = verified.view().operands(i).reference();
                let rec = verified.view().refs[r.index()];
                if rec.place == 0 {
                    call_clob_idx = Some(must_ok(u32::try_from(i)));
                } else if rec.place == 1 {
                    call_clean_idx = Some(must_ok(u32::try_from(i)));
                }
            }
        }
        let call_clob_idx = must_some_msg(call_clob_idx, "found call_clob");
        let call_clean_idx = must_some_msg(call_clean_idx, "found call_clean");
        let mut clob_table = [
            (call_clob_idx, CallClobbers::C_ABI_ARM64),
            (call_clean_idx, CallClobbers { clobbered: RegSet(1u64 << 0) }),
        ];
        clob_table.sort_unstable_by_key(|&(idx, _)| idx);

        let mut opts = default_opts();
        opts.call_clobbers = &clob_table;

        // First verify the test's causal precondition: pre-RA `mopt` Pass 4d actually swaps
        // `b_cold_short`'s call ahead of `b_join`'s call in `func.block_order`.
        {
            let layout = super::compute_block_layout(&verified.view(), alloc);
            let mut sel_out =
                must_ok_msg(super::select_mfunc_ssa(&verified.view(), &TwoCalleeNames, &layout, opts, false, alloc), "select_mfunc_ssa must succeed");
            let collect_call_reloc_targets = |mf: &crate::opt::mfunc::MFunc<'_>| -> [u32; 2] {
                let mut out = [u32::MAX; 2];
                let mut n = 0usize;
                for &blk in mf.block_order.iter() {
                    for i in mf.block_inst_range(blk) {
                        if matches!(mf.ops[i], crate::opt::mfunc::MOp::Bl) {
                            let mut cur = mf.note_idx[i];
                            while cur != crate::opt::mfunc::NO_NOTE {
                                let note = mf.notes()[must_ok(usize::try_from(cur))];
                                if let crate::opt::mfunc::MNoteKind::Reloc { target, .. } = note.kind {
                                    out[n] = target;
                                    n += 1;
                                }
                                cur = note.next;
                            }
                        }
                    }
                }
                assert_eq!(n, 2, "expected exactly 2 Bl calls");
                out
            };
            let before = collect_call_reloc_targets(&sel_out.mfunc);
            let _ = super::optimize_mfunc(&mut sel_out.mfunc, alloc);
            let after = collect_call_reloc_targets(&sel_out.mfunc);
            assert_ne!(
                before, after,
                "precondition failed: pre-RA mopt Pass 4d must reorder the two call blocks \
                 (before={before:?}, after={after:?})"
            );
        }

        let (caller_emitted, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &TwoCalleeNames, opts, alloc), "misel must emit IPRA caller cleanly");
        assert_eq!(caller_emitted.relocs.len(), 2);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            // Hand-assembled AArch64 callees:
            // - `callee_clobbers_all`: clobbers ALL caller-saved GPRs x1..x15 with poison and
            //   returns `x0 + 100`.
            // - `callee_leaf_clean`: returns `x0 + 7` touching ONLY `x0`.
            let mut clob_words: Vec<u32, Alloc<'static>> = Vec::new_in(alloc);
            for r in 1u32..=15u32 {
                clob_words.push(crate::enc::movz(r, 0xdead, 0));
            }
            clob_words.push(crate::enc::add_imm(0, 0, 100, false));
            clob_words.push(crate::enc::ret());

            let clean_words: [u32; 2] = [
                crate::enc::add_imm(0, 0, 7, false),
                crate::enc::ret(),
            ];

            let clob_off = (caller_emitted.code.len() + 15) & !15;
            let clean_off = (clob_off + clob_words.len() * 4 + 15) & !15;
            let total_len = clean_off + clean_words.len() * 4;
            let mut combined: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(total_len, alloc);
            for &byte in caller_emitted.code.iter() {
                combined.push(byte);
            }
            while combined.len() < clob_off {
                combined.push(0);
            }
            for &w in clob_words.iter() {
                for &b in &w.to_le_bytes() {
                    combined.push(b);
                }
            }
            while combined.len() < clean_off {
                combined.push(0);
            }
            for &w in clean_words.iter() {
                for &b in &w.to_le_bytes() {
                    combined.push(b);
                }
            }

            for rel in caller_emitted.relocs.iter() {
                assert_eq!(rel.kind, RelocKind::Branch26);
                let target_off = match caller_emitted.targets.get(must_ok(usize::try_from(rel.target))) {
                    Some(&Target { symbol: SYM_CLOB, .. }) => clob_off,
                    Some(&Target { symbol: SYM_CLEAN, .. }) => clean_off,
                    other @ (Some(_) | None) => panic!("unexpected reloc target: {other:?}"),
                };
                let reloc_at = must_ok_msg(usize::try_from(rel.at), "reloc offset fits");
                let delta_bytes = must_some_msg(target_off.checked_sub(reloc_at), "callee follows caller");
                let delta_words = must_ok_msg(i32::try_from(delta_bytes / 4), "Branch26 delta fits");
                let bl_word = crate::enc::bl(delta_words).to_le_bytes();
                combined[reloc_at..reloc_at + 4].copy_from_slice(&bl_word);
            }

            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&combined, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 caller linked with both callees.
            let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
            // `sel = 0` takes `b_a -> b_join(x)` directly: calls `callee_clobbers_all(x)` (= x + 100),
            // then adds `saved = x + 0x1234` => `2*x + 100 + 0x1234`.
            assert_eq!(
                f(0, 42),
                (42 + 100) + (42 + 0x1234),
                "saved value across callee_clobbers_all was clobbered after Pass 4d block relocation!"
            );
            // `sel = 3` takes `b_b -> b_cold_short -> b_join(x + 7)`:
            // calls `callee_leaf_clean(x)` (= x + 7), then `callee_clobbers_all(x + 7)` (= x + 107),
            // then adds `saved = x + 0x1234` => `2*x + 107 + 0x1234`.
            assert_eq!(
                f(3, 42),
                (42 + 7 + 100) + (42 + 0x1234),
                "saved value via cold relocated path was clobbered!"
            );
        }
    }

    #[test]
    fn misel_lowers_fp_extract_reduce_fadd_vec_widen_narrow_masks_and_tail_call() {
        let alloc = test_alloc();

        // 1. Floating-point `Op::Extract` (`<4 x f32>` lanes 0..4) + `Op::ReduceFadd` + vector `Op::Fma`.
        let fp_func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::F32)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let v4f32 = must_some_msg(Ty::vector(Scalar::F32, 4), "v4f32");
            let va = b.load(v4f32, Flags::NONE, p, 0, MemAttrs::aligned(2));
            let vb = b.load(v4f32, Flags::NONE, p, 16, MemAttrs::aligned(2));
            let vf = b.ternary(Op::Fma, Flags::NONE, va, vb, va);
            let l0 = b.extract(vf, 0);
            let l1 = b.extract(vf, 1);
            let l2 = b.extract(vf, 2);
            let l3 = b.extract(vf, 3);
            let s01 = b.binary(Op::Fadd, Flags::NONE, l0, l1);
            let s23 = b.binary(Op::Fadd, Flags::NONE, l2, l3);
            let sum_ext = b.binary(Op::Fadd, Flags::NONE, s01, s23);
            let z = b.fconst(Ty::F32, u128::from(0.0f32.to_bits()));
            let sum_red = b.reduce_ordered(Op::ReduceFadd, Flags::REASSOC, z, vf);
            let total = b.binary(Op::Fadd, Flags::NONE, sum_ext, sum_red);
            b.ret(&[total]);
            must_ok_msg(b.finish_checked(), "valid fp vector function")
        };
        let fp_ver = must_ok_msg(verify(fp_func.view()), "verify fp vector function");
        let (fp_em, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(fp_ver, &NoNames, default_opts(), alloc), "misel must emit FP Extract + ReduceFadd + vector FMA");
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&fp_em.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function `(ptr) -> f32`.
            let f: extern "C" fn(*const f32) -> f32 = unsafe { exec.as_fn() };
            let buf: [f32; 8] = [1.0, 2.0, 3.0, 4.0, 2.0, 3.0, 4.0, 5.0];
            // vf = [1*2+1, 2*3+2, 3*4+3, 4*5+4] = [3, 8, 15, 24] -> sum = 50 -> 2*sum = 100.
            assert_eq!(f(buf.as_ptr()), 100.0f32);
        }

        // 2. Mixed-width NEON vector `Zext` (`<4 x i8> -> <4 x i32>`), `Sext` (`<4 x i8> -> <4 x i32>`),
        //    `Trunc` (`<4 x i32> -> <4 x i8>`), and `<4 x i1>` mask combinators (`And`/`Or`/`Xor`/`Not`).
        let cast_func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.param(Ty::PTR);
            let dst = b.param(Ty::PTR);
            let v4i8 = must_some_msg(Ty::vector(Scalar::I8, 4), "v4i8");
            let v4i32 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
            let raw = b.load(v4i8, Flags::NONE, src, 0, MemAttrs::aligned(0));
            let vz = b.convert(Op::Zext, Flags::NONE, v4i32, raw);
            let vs = b.convert(Op::Sext, Flags::NONE, v4i32, raw);
            let c10 = b.iconst(Ty::I32, 10);
            let c200 = b.iconst(Ty::I32, 200);
            let s10 = b.convert(Op::Splat, Flags::NONE, v4i32, c10);
            let s200 = b.convert(Op::Splat, Flags::NONE, v4i32, c200);
            let m_ge = b.icmp(IntCond::Uge, vz, s10);
            let m_le = b.icmp(IntCond::Ule, vz, s200);
            let m_in = b.binary(Op::And, Flags::NONE, m_ge, m_le);
            let m_not = b.unary(Op::Not, Flags::NONE, m_in);
            let m_all = b.binary(Op::Or, Flags::NONE, m_in, m_not);
            let m_sel = b.binary(Op::Xor, Flags::NONE, m_all, m_not);
            let chosen = b.select(Flags::NONE, m_sel, vz, vs);
            let packed = b.convert(Op::Trunc, Flags::NONE, v4i8, chosen);
            b.store(Flags::NONE, packed, dst, 0, MemAttrs::aligned(0));
            let total = b.convert(Op::ReduceAdd, Flags::NONE, Ty::I32, chosen);
            b.ret(&[total]);
            must_ok_msg(b.finish_checked(), "valid vector cast/mask function")
        };
        let cast_ver = must_ok_msg(verify(cast_func.view()), "verify vector cast/mask function");
        let (cast_em, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(cast_ver, &NoNames, default_opts(), alloc), "misel must emit vector Zext/Sext/Trunc + mask combinators");
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&cast_em.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function `(ptr, ptr) -> i32`.
            let f: extern "C" fn(*const u8, *mut u8) -> i32 = unsafe { exec.as_fn() };
            // 5 -> outside [10,200] -> sext(5)=5; 50 -> in -> zext(50)=50;
            // 200 -> in -> zext(200)=200; 250 (-6i8) -> outside -> sext(-6)=-6.
            let inp: [u8; 4] = [5, 50, 200, 250];
            let mut out = [0u8; 4];
            let sum = f(inp.as_ptr(), out.as_mut_ptr());
            assert_eq!(sum, 5 + 50 + 200 - 6);
            assert_eq!(out, [5, 50, 200, 250]);
        }

        // 3. `Op::TailCallIndirect` (frameless indirect tail call passing register args).
        let tc_func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let own_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let callee_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(own_sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let fp = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let c1 = b.iconst(Ty::I64, 1);
            let x1 = b.binary(Op::Add, Flags::NONE, x, c1);
            b.tail_call_indirect(Flags::NONE, fp, callee_sig, &[x1, y]);
            must_ok_msg(b.finish_checked(), "valid tail_call_indirect function")
        };
        let tc_ver = must_ok_msg(verify(tc_func.view()), "verify tail_call_indirect function");
        let (tc_em, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(tc_ver, &NoNames, default_opts(), alloc), "misel must emit Op::TailCallIndirect");
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            extern "C" fn add_mul(a: u64, b: u64) -> u64 {
                a.wrapping_mul(3).wrapping_add(b)
            }
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&tc_em.code, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 function `(fn_ptr, u64, u64) -> u64`.
            let f: extern "C" fn(extern "C" fn(u64, u64) -> u64, u64, u64) -> u64 =
                unsafe { exec.as_fn() };
            assert_eq!(f(add_mul, 10, 5), 11 * 3 + 5);
        }
    }

    /// Names the two callees of `blaze_lir::random::pass_input` (`PURE_REF`, `LOG_REF`: places
    /// 0 and 1).
    struct PassCallees;
    impl Names for PassCallees {
        fn name(&self, of: Outside) -> Option<Named<'_>> {
            match of {
                Outside::Func(0) => Some(Named::Symbol(Symbol::of_name("pass_input_pure"))),
                Outside::Func(1) => Some(Named::Symbol(Symbol::of_name("pass_input_log"))),
                Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                | Outside::TlsDesc | Outside::TlsGetter => None,
            }
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    /// `a64_covers` answers `Yes(Misel)` exactly when `check_misel_subset` accepts (opt/mod.rs),
    /// and a refusal after it is `EmitError::Selector`, a hard error. So over every generated
    /// function of both corpora (`random::flat` over the whole integer core, and `pass_input`'s
    /// loops, switches, memory and calls), in both modes (fast mode is the tests' profile and
    /// runs no `mverify` of the selection before `mra`): accepted implies made. A failure
    /// prints the refusal, which names the stage, the `MVerifyError` or `MRaError` variant and
    /// (fast mode, selection) the LIR instruction. Counted: at least one flat function was
    /// accepted, so the check ran.
    #[test]
    fn every_function_misel_accepts_is_made_in_both_modes() {
        use blaze_sim::{Broke, Config, Tape};

        /// One generated function, both modes: accepted implies made; `accepted[corpus]` counts
        /// the accepted function-modes.
        fn one(view: blaze_lir::View<'_>, names: &dyn Names, accepted: &core::cell::Cell<[u32; 2]>, corpus: usize) -> Result<(), Broke> {
            let alloc = test_alloc();
            let verified = verify(view).map_err(|why| Broke::Harness(std::format!("the generator made LIR that does not verify: {why:?}")))?;
            let portable_linux = Machine { arch: Arch::Arm64, os: Os::Linux, features: 0 };
            for (machine, fast_mode) in [
                (MAC_ARM64, false),
                (MAC_ARM64, true),
                (portable_linux, false),
            ] {
                let opts = MIseOpts { machine, fast_mode, ..default_opts() };
                if super::check_misel_subset(&view, names, opts).is_err() {
                    continue;
                }
                let mut n = accepted.get();
                n[corpus] += 1;
                accepted.set(n);
                if let Err(refused) = emit_mfunc_ssa_a64(verified, names, opts, alloc) {
                    return Err(Broke::Oracle(std::format!(
                        "misel's subset check accepted the function (features {:#x}, fast_mode {fast_mode}) and misel refused it: {refused}\n{}",
                        machine.features,
                        blaze_lir::print(view)
                    )));
                }
            }
            Ok(())
        }

        let accepted = core::cell::Cell::new([0u32; 2]);
        blaze_sim::check(Config::cases(300), |tape: &Tape| {
            let func = blaze_lir::random::flat(tape, &blaze_lir::random::FULL, test_alloc())
                .map_err(|why| Broke::Harness(std::format!("flat: {why:?}")))?
                .into_func();
            one(func.view(), &NoNames, &accepted, 0)
        });
        blaze_sim::check(Config::cases(300), |tape: &Tape| {
            let input = blaze_lir::random::pass_input(tape, test_alloc())
                .map_err(|why| Broke::Harness(std::format!("pass_input: {why:?}")))?;
            one(input.func.view(), &PassCallees, &accepted, 1)
        });

        let [flat_n, pass_n] = accepted.get();
        std::eprintln!("misel accepted {flat_n} flat and {pass_n} pass_input function-modes; every one was made");
        // The proof the check ran; `pass_n` is printed (misel may refuse a whole corpus's forms).
        assert!(flat_n > 0, "misel accepted no flat function: {flat_n} flat, {pass_n} pass_input");
    }

    /// Calls the leaf `(u64, u64) -> u64` in `code` on a thread whose stack holds a frame past
    /// 16 MiB (a test thread's stack is smaller).
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn call2_on_big_stack(code: &[u8], a: u64, b: u64) -> u64 {
        std::thread::scope(|s| {
            must_ok_msg(must_ok_msg(std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(code, 0), "exec map");
                    // SAFETY: an AAPCS64 leaf `(u64, u64) -> u64` with no relocation or data.
                    let f: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };
                    f(a, b)
                }), "a thread for the run")
                .join(), "the run returns")
        })
    }

    /// The cause of `lower_node`'s refusal (store 2188, `IllegalPRegForOperand`, met by mra's
    /// input check in fast mode): an `I128` stored to a stack slot past the `X64` reach (32760)
    /// but inside the `Q128` one (65520) takes the `MemSp` pattern, and its two `X64` halves were
    /// each formed as `SP + off` by `emit_ptr_add_const`'s shifted-register `add`, which reads
    /// register 31 as `XZR`. Now the address is formed once through the frame-offset forms. Pads
    /// past 1 MiB and 16 MiB take the slot-address forms (`HighLow`, `Reg`). Both modes, run on
    /// hardware against the LIR evaluator. Removing `emit_ptr_add_const`'s `SP` branch fails the
    /// first two pads with the old refusal.
    #[test]
    fn i128_store_to_far_stack_slot_selects_verifies_and_runs() {
        let alloc = test_alloc();
        for pad in [40_000u32, 65_504, (1 << 20) + 48, (17 << 20) + 48] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let s_pad = b.slot(pad, 4, SlotKind::Temp);
            let s_wide = b.slot(16, 4, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let pad_p = b.slot_addr(s_pad);
            b.store(Flags::NONE, y, pad_p, 0, MemAttrs::aligned(3));
            let lo = b.convert(Op::Zext, Flags::NONE, Ty::I128, x);
            let hi = b.convert(Op::Zext, Flags::NONE, Ty::I128, y);
            let k64 = b.iconst(Ty::I128, 64);
            let hi_sh = b.binary(Op::Shl, Flags::NONE, hi, k64);
            let wide = b.binary(Op::Add, Flags::NONE, lo, hi_sh);
            let p = b.slot_addr(s_wide);
            b.store(Flags::NONE, wide, p, 0, MemAttrs::aligned(4));
            let got_lo = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let got_hi = b.load(Ty::I64, Flags::NONE, p, 8, MemAttrs::aligned(3));
            let got_pad = b.load(Ty::I64, Flags::NONE, pad_p, 0, MemAttrs::aligned(3));
            let k3 = b.iconst(Ty::I64, 3);
            let hi3 = b.binary(Op::Mul, Flags::NONE, got_hi, k3);
            let d = b.binary(Op::Sub, Flags::NONE, got_lo, hi3);
            let r = b.binary(Op::Add, Flags::NONE, d, got_pad);
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "far i128 store LIR finishes");
            let verified = must_ok_msg(verify(func.view()), "far i128 store LIR verifies");
            for fast_mode in [false, true] {
                let opts = MIseOpts { fast_mode, ..default_opts() };
                let made = emit_mfunc_ssa_a64(verified, &NoNames, opts, alloc);
                let (emitted, _, _) = made.unwrap_or_else(|e| {
                    panic!("pad {pad} fast_mode {fast_mode}: misel must select an i128 store to a far slot: {e}")
                });
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                for (xv, yv) in [(5u64, 3u64), (u64::MAX, 0x1234_5678_9abc_def0), (0, u64::MAX)] {
                    let want = eval_u64(func.view(), &[xv, yv], alloc);
                    assert_eq!(want, xv.wrapping_sub(yv.wrapping_mul(2)), "the evaluator: x - 3y + y");
                    let got = call2_on_big_stack(&emitted.code[..], xv, yv);
                    assert_eq!(got, want, "pad {pad} fast_mode {fast_mode}: ({xv:#x}, {yv:#x})");
                }
                #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
                let _ = emitted;
            }
        }
    }

    /// Control for the test above: the selection it replaced (`add xD, sp, xM`, the
    /// shifted-register form) does not verify, with the variant and numbers `lower_node` met.
    #[test]
    fn control_shifted_register_add_from_sp_does_not_verify() {
        use super::{MOp, MReg, PReg};
        let mut f = super::MFunc::new(super::MFuncOpts {
            os: Os::MacOs,
            is_ssa: true,
            ret_live_gprs: super::DEFAULT_RET_LIVE_GPRS,
            alloc: test_alloc(),
        });
        let off = f.alloc_vreg(super::VRegClass::Gpr64);
        let addr = f.alloc_vreg(super::VRegClass::Gpr64);
        let b0 = f.new_block(false);
        f.begin_block(b0);
        f.push_inst(MOp::MovImm { dst: MReg::V(off), imm: 40_000, wide: true }, super::MInstFlags::NONE);
        let bad = f.push_inst(
            MOp::AddReg { dst: MReg::V(addr), rn: MReg::SP, rm: MReg::V(off), shift: None, wide: true, sets_flags: false },
            super::MInstFlags::NONE,
        );
        f.push_inst(MOp::Ret, super::MInstFlags::TERMINATOR);
        f.end_block(b0);
        assert_eq!(
            super::mverify(&f),
            Err(super::MVerifyError::IllegalPRegForOperand {
                inst: bad,
                preg: PReg::Sp,
                expected: super::super::mfunc::OperandRole::GprOrZr,
            })
        );
    }

    /// Every frame-offset form ([`super::super::FrameOffForm`]) at its edges, adding and
    /// subtracting, from `SP` and from a general register: verifies, encodes, and on hardware
    /// computes exactly `off` (the function returns `(base + off) - base` or `base - (base - off)`).
    #[test]
    fn frame_offset_forms_verify_encode_and_compute_the_offset() {
        use super::super::{FrameOffForm, frame_off_ops};
        use super::{MOp, MReg, PReg};
        let alloc = test_alloc();
        let cases: [(u32, FrameOffForm); 10] = [
            (0, FrameOffForm::Low(0)),
            (4095, FrameOffForm::Low(4095)),
            (4096, FrameOffForm::High(1)),
            (4104, FrameOffForm::HighLow(1, 8)),
            (40_000, FrameOffForm::HighLow(9, 3136)),
            (0xfff000, FrameOffForm::High(0xfff)),
            (0xffffff, FrameOffForm::HighLow(0xfff, 0xfff)),
            (1 << 24, FrameOffForm::Reg(1 << 24)),
            ((17 << 20) + 48, FrameOffForm::Reg((17 << 20) + 48)),
            (u32::MAX & !15, FrameOffForm::Reg(u32::MAX & !15)),
        ];
        for (off, form) in cases {
            assert_eq!(FrameOffForm::of(off), form, "the form of {off:#x}");
            for from_sp in [true, false] {
                for is_sub in [false, true] {
                    let mut f = super::MFunc::new(super::MFuncOpts {
                        os: Os::MacOs,
                        is_ssa: false,
                        ret_live_gprs: super::DEFAULT_RET_LIVE_GPRS,
                        alloc,
                    });
                    let (x0, x1, x2) = (MReg::p(PReg::X0), MReg::p(PReg::X1), MReg::p(PReg::X2));
                    let b0 = f.new_block(false);
                    f.begin_block(b0);
                    // x1 = sp (`add x1, sp, #0`): the base read back.
                    let (copy, n) = frame_off_ops(x1, MReg::SP, 0, x1, false);
                    for &op in copy.iter().take(n) {
                        f.push_inst(op, super::MInstFlags::NONE);
                    }
                    let base = if from_sp { MReg::SP } else { x1 };
                    let (ops, len) = frame_off_ops(x0, base, off, x2, is_sub);
                    for &op in ops.iter().take(len) {
                        f.push_inst(op, super::MInstFlags::NONE);
                    }
                    let (rn, rm) = if is_sub { (x1, x0) } else { (x0, x1) };
                    f.push_inst(
                        MOp::SubReg { dst: x0, rn, rm, shift: None, wide: true, sets_flags: false },
                        super::MInstFlags::NONE,
                    );
                    f.push_inst(MOp::Ret, super::MInstFlags::TERMINATOR);
                    f.end_block(b0);
                    assert_eq!(super::mverify(&f), Ok(()), "{off:#x} from_sp {from_sp} is_sub {is_sub}: verifies");
                    let encoded = must_ok_msg(crate::opt::mfunc::mencode(&f, alloc), "the forms encode");
                    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                    {
                        let mut code: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(encoded.words.len() * 4, alloc);
                        for w in encoded.words.iter() {
                            code.extend_from_slice(&w.to_le_bytes());
                        }
                        let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&code[..], 0), "exec map");
                        // SAFETY: an AAPCS64 leaf `() -> u64` touching no memory.
                        let run: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
                        assert_eq!(run(), u64::from(off), "{off:#x} from_sp {from_sp} is_sub {is_sub}: computes off");
                    }
                    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
                    let _ = encoded;
                }
            }
        }
    }

    /// mra's spill slots past the 16 MiB its `add #hi, lsl #12` reached (its 16 MiB cap is gone):
    /// 40 products live at once over a 17 MiB local put the spill area past 16 MiB. Fast mode
    /// (no scheduler to shorten the live ranges) must spill; run against the evaluator.
    #[test]
    fn spills_past_a_17_mib_local_reach_their_slots() {
        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let s_big = b.slot((17 << 20) + 16, 4, SlotKind::Temp);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let big = b.slot_addr(s_big);
        b.store(Flags::NONE, y, big, 0, MemAttrs::aligned(3));
        let mut live: Vec<blaze_lir::Value, Alloc<'static>> = Vec::with_capacity_in(40, alloc);
        for i in 0..40u32 {
            let k = b.iconst(Ty::I64, u128::from(2 * i + 3));
            let xk = b.binary(Op::Mul, Flags::NONE, x, k);
            let v = b.binary(Op::Xor, Flags::NONE, xk, y);
            live.push(v);
        }
        let back = b.load(Ty::I64, Flags::NONE, big, 0, MemAttrs::aligned(3));
        let k3 = b.iconst(Ty::I64, 3);
        let mut r = back;
        for &v in live.iter() {
            let r3 = b.binary(Op::Mul, Flags::NONE, r, k3);
            r = b.binary(Op::Add, Flags::NONE, r3, v);
        }
        b.ret(&[r]);
        let func = must_ok_msg(b.finish_checked(), "spill LIR finishes");
        let verified = must_ok_msg(verify(func.view()), "spill LIR verifies");
        for fast_mode in [true, false] {
            let opts = MIseOpts { fast_mode, ..default_opts() };
            let made = emit_mfunc_ssa_a64(verified, &NoNames, opts, alloc);
            let (emitted, _, stats) = made.unwrap_or_else(|e| {
                panic!("fast_mode {fast_mode}: misel must spill past a 17 MiB local: {e}")
            });
            if fast_mode {
                assert!(stats.mra.spill_slots_used > 0, "the proof the far spill path ran: {stats:?}");
            }
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            for (xv, yv) in [(3u64, 5u64), (0xdead_beef_0000_0001, u64::MAX)] {
                let want = eval_u64(func.view(), &[xv, yv], alloc);
                let got = call2_on_big_stack(&emitted.code[..], xv, yv);
                assert_eq!(got, want, "fast_mode {fast_mode}: ({xv:#x}, {yv:#x})");
            }
            #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
            let _ = emitted;
        }
    }

    /// A frame of any size: a leaf whose big local spans 4 KiB, 32 KiB, 1 MiB and 17 MiB (past
    /// the 8 MiB the selector used to refuse as "local stack frame", the
    /// `large_body_with_many_closures_stays_within_small_bump_frame` refusal, and past the 16 MiB
    /// two `imm12`s reach), with a second local after it: both ends of the big one and the
    /// second are stored and loaded. Both modes, run on hardware against the evaluator.
    #[test]
    fn frames_past_4k_32k_1m_and_16m_store_and_load_at_both_ends() {
        let alloc = test_alloc();
        for big in [4096u32 + 16, (32 << 10) + 16, (1 << 20) + 16, (17 << 20) + 16] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let s_big = b.slot(big, 4, SlotKind::Temp);
            let s_after = b.slot(8, 3, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let first = b.slot_addr(s_big);
            let last_off = b.iconst(Ty::I64, u128::from(big - 8));
            let last = b.ptr_add(Flags::NONE, first, last_off);
            let after = b.slot_addr(s_after);
            let k7 = b.iconst(Ty::I64, 7);
            let x7 = b.binary(Op::Add, Flags::NONE, x, k7);
            b.store(Flags::NONE, x, first, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, x7, last, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, y, after, 0, MemAttrs::aligned(3));
            let a = b.load(Ty::I64, Flags::NONE, first, 0, MemAttrs::aligned(3));
            let c = b.load(Ty::I64, Flags::NONE, last, 0, MemAttrs::aligned(3));
            let e = b.load(Ty::I64, Flags::NONE, after, 0, MemAttrs::aligned(3));
            let ac = b.binary(Op::Add, Flags::NONE, a, c);
            let k5 = b.iconst(Ty::I64, 5);
            let e5 = b.binary(Op::Mul, Flags::NONE, e, k5);
            let r = b.binary(Op::Sub, Flags::NONE, ac, e5);
            b.ret(&[r]);
            let func = must_ok_msg(b.finish_checked(), "big-frame LIR finishes");
            let verified = must_ok_msg(verify(func.view()), "big-frame LIR verifies");
            for fast_mode in [false, true] {
                let opts = MIseOpts { fast_mode, ..default_opts() };
                let made = emit_mfunc_ssa_a64(verified, &NoNames, opts, alloc);
                let (emitted, _, _) = made.unwrap_or_else(|e| {
                    panic!("big {big} fast_mode {fast_mode}: misel must select a frame of any size: {e}")
                });
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                for (xv, yv) in [(20u64, 3u64), (u64::MAX - 3, 0x0123_4567_89ab_cdef)] {
                    let want = eval_u64(func.view(), &[xv, yv], alloc);
                    let closed = xv.wrapping_mul(2).wrapping_add(7).wrapping_sub(yv.wrapping_mul(5));
                    assert_eq!(want, closed, "the evaluator: 2x + 7 - 5y");
                    let got = call2_on_big_stack(&emitted.code[..], xv, yv);
                    assert_eq!(got, want, "big {big} fast_mode {fast_mode}: ({xv:#x}, {yv:#x})");
                }
                #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
                let _ = emitted;
            }
        }
    }

    /// Regression: an unreachable LIR block carrying `Op::Param`s (such as an orphaned `Cleanup`
    /// block left by drop elaboration under `EmitProfile::Fast`) must be skipped cleanly rather
    /// than failing `mra` with `UndefinedVReg`.
    #[test]
    fn unreachable_block_with_params_does_not_fail_mra() {
        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let dead = b.create_block(BlockKind::Cold);

        b.begin(entry);
        let x = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let r = b.binary(Op::Add, Flags::NONE, x, one);
        b.ret(&[r]);

        b.begin(dead);
        let dead_p = b.param(Ty::I64);
        let dead_k = b.iconst(Ty::I64, 9);
        let dead_r = b.binary(Op::Add, Flags::NONE, dead_p, dead_k);
        b.ret(&[dead_r]);

        let func = must_ok_msg(b.finish_checked(), "LIR with dead param block finishes");
        let verified = must_ok_msg(verify(func.view()), "LIR with dead param block verifies");
        for fast_mode in [false, true] {
            let opts = MIseOpts { fast_mode, ..default_opts() };
            let _ = emit_mfunc_ssa_a64(verified, &NoNames, opts, alloc).unwrap_or_else(|e| {
                panic!("fast_mode={fast_mode}: unreachable block with Op::Param must not fail mra: {e}")
            });
        }
    }

    #[test]
    #[cfg(feature = "sfi")]
    fn sfi_refuses_indirect_calls_unguarded_atomics_and_widened_stores() {
        let alloc = test_alloc();
        for (op, reason) in [
            (Op::CallIndirect, "SFI only permits hostcall trampolines for external control flow"),
            (Op::AtomicLoad, "SFI unguarded atomic accesses are not supported"),
            (Op::Store, "SFI SLH requires 64-bit tenant accesses"),
        ] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let result = if op == Op::CallIndirect {
                b.call_indirect(Flags::NONE, ptr, callee, &[])
            } else if op == Op::AtomicLoad {
                b.atomic_load(Ty::I64, Flags::NONE.with_ordering(Ordering::Acquire), ptr, MemAttrs::aligned(3))
            } else {
                let byte = b.iconst(Ty::I8, 42);
                b.store(Flags::NONE, byte, ptr, 0, MemAttrs::aligned(0));
                b.iconst(Ty::I64, 0)
            };
            b.ret(&[result]);
            let func = must_ok_msg(b.finish_checked(), "SFI refusal fixture builds");
            let verified = must_ok_msg(verify(func.view()), "SFI refusal fixture verifies");
            let emitted = crate::emit_sota_sfi_a64(
                verified, &NoNames, MAC_ARM64, crate::SfiEmitConfig::slh(), alloc,
            );
            assert!(matches!(emitted, Err(TierError::Refused { what, .. }) if what == reason), "{op:?}");
        }
    }

    #[test]
    #[cfg(feature = "sfi")]
    fn sfi_trunc_i32_then_zext_i64_clears_the_upper_word() {
        use blaze_lir::tenant_cert::SpectrePolicy;
        use blaze_sfi_verify::{SfiVerifyPolicy, verify_aarch64_blob};

        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let input = b.param(Ty::I64);
        let low = b.convert(Op::Trunc, Flags::NONE, Ty::I32, input);
        let result = b.convert(Op::Zext, Flags::NONE, Ty::I64, low);
        b.ret(&[result]);
        let func = must_ok(b.finish_checked());
        let verified = must_ok(verify(func.view()));
        let cfg = crate::SfiEmitConfig::new(SpectrePolicy::Off);
        let (emitted, clobbers, _) = must_ok(crate::emit_sota_sfi_a64(verified, &NoNames, MAC_ARM64, cfg, alloc));
        assert!(clobbers.clobbers_gpr(17));
        let mut words = Vec::with_capacity_in(emitted.code.len() / 4, alloc);
        for chunk in emitted.code.chunks_exact(4) {
            words.push(u32::from_le_bytes(must_ok(chunk.try_into())));
        }
        let _proof = must_ok(verify_aarch64_blob(words.as_slice(), SfiVerifyPolicy::Basic)
            .map_err(|err| (err.word_index(), err.word(), err.reason())));
        // Check the mask even on hosts that cannot execute AArch64 code.
        assert!(words.as_slice().windows(3).any(|window| matches!(window, [lo, hi, and]
            if *lo == crate::enc::movz(17, 0xffff, 0)
                && *hi == crate::enc::movk(17, 0xffff, 1)
                && *and & 0xffff_fc00 == 0x8a11_0000)));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec = must_ok(blaze_launch_rt::exec::Executable::new(&emitted.code, 0));
            // SAFETY: this verified C leaf takes and returns one u64 and uses no tenant memory.
            let run: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
            assert_eq!(run(0x1_0000_0001), 1);
            assert_eq!(run(u64::MAX), u64::from(u32::MAX));
        }
    }

    /// End-to-end compiler-to-verifier proof:
    /// 1. Builds a looping LIR tenant function reading/writing dynamic slice offsets with a
    ///    bounds check (`idx < len`).
    /// 2. Instruments it with `blaze_lir::fuel::instrument_fuel` +
    ///    `blaze_lir::tenant_cert::harden_spectre` (`Strict` and `Slh`).
    /// 3. Compiles through `sota` SFI mode (`emit_sota_sfi_a64` with `SfiEmitConfig`).
    /// 4. Passes the emitted raw AArch64 32-bit machine words DIRECTLY into the Lean-4-verified
    ///    `blaze_sfi_verify::verify_aarch64_blob` binary checker and proves `Ok(VerifiedAarch64Blob)`.
    #[test]
    #[cfg(feature = "sfi")]
    fn sfi_end_to_end_fuel_and_spectre_passes_lean_binary_verifier() {
        use blaze_lir::{
            fuel::{FuelConfig, FuelPolicy, instrument_fuel},
            tenant_cert::{SpectrePolicy, harden_spectre},
        };
        use blaze_sfi_verify::{SfiVerifyPolicy, verify_aarch64_blob};

        let alloc = test_alloc();
        let build_tenant_loop = || {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, header, body, exit, oob] = [(); 5].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let _fuel_ptr = b.param(Ty::PTR);
            let slice_ptr = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((header, &[zero, zero]));

            b.begin(header);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let in_bounds = b.icmp(IntCond::Ult, i, len);
            b.br(Flags::NONE, in_bounds, (body, &[]), (exit, &[]));

            b.begin(body);
            let k3 = b.iconst(Ty::I64, 3);
            let byte_off = b.binary(Op::Shl, Flags::NONE, i, k3);
            let in_slice = b.icmp(IntCond::Ult, byte_off, len);
            let elem_ptr = b.ptr_add(Flags::NONE, slice_ptr, byte_off);
            let val = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(3));
            let next_acc = b.binary(Op::Add, Flags::NONE, acc, val);
            b.store(Flags::NONE, next_acc, elem_ptr, 0, MemAttrs::aligned(3));
            let k1 = b.iconst(Ty::I64, 1);
            let next_i = b.binary(Op::Add, Flags::NONE, i, k1);
            b.br(Flags::NONE, in_slice, (header, &[next_i, next_acc]), (oob, &[]));

            b.begin(oob);
            b.trap(0xfe12);

            b.begin(exit);
            b.ret(&[acc]);

            must_ok_msg(b.finish_checked(), "tenant loop LIR finishes")
        };

        for (spectre_policy, verify_policy) in [
            (SpectrePolicy::Off, SfiVerifyPolicy::Basic),
            (SpectrePolicy::Slh, SfiVerifyPolicy::Slh),
            (SpectrePolicy::Strict, SfiVerifyPolicy::Strict),
        ] {
            let mut func = build_tenant_loop();
            let fuel_report = must_ok_msg(instrument_fuel(&mut func, FuelPolicy::Enabled(FuelConfig::trap_on_param(0))), "instrument_fuel must succeed");
            assert!(fuel_report.backedge_checks >= 1, "loop must receive backedge fuel guard");

            let spectre_report = must_ok_msg(harden_spectre(&mut func, spectre_policy), "harden_spectre must succeed");
            if spectre_policy.requires_slh() {
                assert!(
                    spectre_report.index_clamps_inserted + spectre_report.ptr_clamps_inserted >= 1,
                    "harden_spectre must clamp dynamic load"
                );
            }

            let verified = must_ok_msg(verify(func.view()), "hardened LIR must verify");
            let sfi_cfg = crate::SfiEmitConfig::new(spectre_policy);
            let (emitted, clobbers, _stats) =
                must_ok_msg(crate::emit_sota_sfi_a64(verified, &NoNames, MAC_ARM64, sfi_cfg, alloc), "emit_sota_sfi_a64 must succeed");

            // Pinned SFI ABI regs x23..x26 must NEVER be clobbered by register allocation!
            let pinned_mask = (1u64 << 23) | (1u64 << 24) | (1u64 << 25) | (1u64 << 26);
            assert_eq!(
                clobbers.clobbered.0 & pinned_mask,
                0,
                "SFI mode must reserve x23..x26 from general-purpose allocation"
            );
            assert!(clobbers.clobbers_gpr(sfi_cfg.fuel_reg), "backedge guards decrement fuel after RA");

            assert_eq!(emitted.code.len() % 4, 0, "AArch64 code must be 4-byte aligned");
            let mut words = Vec::with_capacity_in(emitted.code.len() / 4, alloc);
            for chunk in emitted.code.chunks_exact(4) {
                words.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
            }

            // Entry barrier verification matches aarch64_spectre constants bit-for-bit.
            if spectre_policy.requires_slh() {
                assert_eq!(words[0], crate::aarch64_spectre::BTI_C, "entry word 0 must be BTI c");
                assert!(
                    words.iter().any(|&w| w == crate::aarch64_spectre::CSDB),
                    "SLH/Strict SFI emission must contain CSDB barrier"
                );
            }
            if spectre_policy.requires_ssbs() {
                assert_eq!(words[1], crate::aarch64_spectre::MSR_SSBS_0, "entry word 1 must be MSR SSBS #0");
                assert!(
                    words.iter().any(|&w| w == crate::aarch64_spectre::MSR_SSBS_1),
                    "Strict SFI emission must re-enable SSBS before RET"
                );
            }

            // Master Lean-4 binary verifier check over raw emitted AArch64 words!
            let proof = verify_aarch64_blob(words.as_slice(), verify_policy).unwrap_or_else(|err| {
                panic!(
                    "SFI emitted AArch64 blob ({spectre_policy:?}) failed Lean-4 verifier at word {} (0x{:08x}): {}",
                    err.word_index(),
                    err.word(),
                    err.reason(),
                )
            });
            assert!(proof.fuel_check_count() >= 1, "loop must emit >= 1 verified x27 fuel guard");
            assert!(proof.tenant_mem_count() >= 2, "tenant load/store must emit >= 2 verified slice ops");
        }
    }

    /// End-to-end hostcall trampoline + default-unchanged proof:
    /// 1. Builds a LIR function calling an external hostcall (`Op::Call`) inside a loop with
    ///    tenant memory access.
    /// 2. Compiles in `SfiEmitConfig::strict()` mode -> verifies raw emitted AArch64 words pass
    ///    `blaze_sfi_verify::verify_aarch64_blob(Strict)` with `proof.hostcall_count() == 1`!
    /// 3. Compiles the exact same LIR with `sfi: None` -> confirms zero `BTI c` / zero
    ///    `MSR SSBS #0` (existing non-SFI emission is 100% unchanged).
    #[test]
    #[cfg(feature = "sfi")]
    fn sfi_end_to_end_hostcall_trampoline_passes_lean_binary_verifier() {
        use blaze_sfi_verify::{SfiVerifyPolicy, verify_aarch64_blob};

        struct HostcallNames;
        impl Names for HostcallNames {
            fn name(&self, outside: Outside) -> Option<Named<'_>> {
                match outside {
                    Outside::Func(0) => Some(Named::C("host_emit_token")),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let fn_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let hc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(fn_sig);
        let hc_ref = b.reference(RefKind::Func, 0);

        let [entry, loop_blk, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let slice_ptr = b.param(Ty::PTR);
        let count = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((loop_blk, &[zero, zero]));

        b.begin(loop_blk);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let v = b.load(Ty::I64, Flags::NONE, slice_ptr, 0, MemAttrs::aligned(3));
        let sum = b.binary(Op::Add, Flags::NONE, acc, v);
        let hc_res = b.call(Flags::NONE, hc_ref, hc_sig, &[sum]);
        b.store(Flags::NONE, hc_res, slice_ptr, 0, MemAttrs::aligned(3));
        let k1 = b.iconst(Ty::I64, 1);
        let next_i = b.binary(Op::Add, Flags::NONE, i, k1);
        let more = b.icmp(IntCond::Ult, next_i, count);
        b.br(Flags::NONE, more, (loop_blk, &[next_i, hc_res]), (exit, &[hc_res]));

        b.begin(exit);
        let final_acc = b.param(Ty::I64);
        b.ret(&[final_acc]);

        let func = must_ok_msg(b.finish_checked(), "hostcall loop LIR finishes");
        let verified = must_ok_msg(verify(func.view()), "hostcall loop LIR verifies");

        // 1. SFI Strict mode passes Lean-4 binary verifier with 1 verified x23 hostcall trampoline.
        let (em_sfi, _clob, _stats) =
            must_ok_msg(crate::emit_sota_sfi_a64(verified, &HostcallNames, MAC_ARM64, crate::SfiEmitConfig::strict(), alloc), "SFI hostcall emit must succeed");
        let mut sfi_words = Vec::with_capacity_in(em_sfi.code.len() / 4, alloc);
        for chunk in em_sfi.code.chunks_exact(4) {
            sfi_words.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        let proof = verify_aarch64_blob(sfi_words.as_slice(), SfiVerifyPolicy::Strict).unwrap_or_else(|err| {
            panic!(
                "SFI hostcall blob failed Lean-4 verifier at word {} (0x{:08x}): {}",
                err.word_index(),
                err.word(),
                err.reason(),
            )
        });
        assert_eq!(proof.hostcall_count(), 1, "must emit exactly 1 verified x23 hostcall trampoline");
        assert!(proof.fuel_check_count() >= 1, "loop backedge must emit >= 1 verified x27 fuel guard");
        assert!(proof.tenant_mem_count() >= 2, "slice load+store must emit >= 2 verified slice ops");

        // 2. Non-SFI default (`sfi: None`) leaves emission completely untouched (no BTI c / SSBS).
        let (em_plain, _clob_p, _stats_p) = must_ok_msg(emit_mfunc_ssa_a64(verified, &HostcallNames, default_opts(), alloc), "plain non-SFI emit must succeed");
        let mut plain_words = Vec::with_capacity_in(em_plain.code.len() / 4, alloc);
        for chunk in em_plain.code.chunks_exact(4) {
            plain_words.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        assert!(
            plain_words.iter().all(|&w| w != crate::aarch64_spectre::BTI_C && w != crate::aarch64_spectre::MSR_SSBS_0),
            "default non-SFI mode must not emit BTI c or MSR SSBS #0"
        );
    }

    #[test]
    fn arm64_hw_crc32c_and_sha256_emit_real_crypto_instructions_and_match_vectors() {
        let alloc = test_alloc();

        // 1. CRC32C: exercise all 4 Castagnoli widths (`crc32cx`, `crc32cw`, `crc32ch`, `crc32cb`)
        //    through `llvm.aarch64.crc32c*` intrinsics (available even without `Machine::CRC32`
        //    for runtime-dispatched `#[target_feature(enable = "crc")]` functions!).
        {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I64), Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I32)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let init = b.param(Ty::I32);
            let d64 = b.param(Ty::I64);
            let d32 = b.param(Ty::I32);
            let d16 = b.param(Ty::I32);
            let d8 = b.param(Ty::I32);
            let sig_x = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I64)], &[Param::of(Ty::I32)]);
            let sig_w = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
            let cx = b.intrinsic("llvm.aarch64.crc32cx", sig_x);
            let cw = b.intrinsic("llvm.aarch64.crc32cw", sig_w);
            let ch = b.intrinsic("llvm.aarch64.crc32ch", sig_w);
            let cb = b.intrinsic("llvm.aarch64.crc32cb", sig_w);
            let c1 = b.target_intrinsic(cx, &[init, d64]);
            let c2 = b.target_intrinsic(cw, &[c1, d32]);
            let c3 = b.target_intrinsic(ch, &[c2, d16]);
            let c4 = b.target_intrinsic(cb, &[c3, d8]);
            b.ret(&[c4]);

            let func = must_ok_msg(b.finish_checked(), "crc32c LIR finish");
            let verified = must_ok_msg(verify(func.view()), "crc32c LIR verify");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit ARM64 HW crc32cx/cw/ch/cb");
            let mut words = Vec::with_capacity_in(emitted.code.len() / 4, alloc);
            for chunk in emitted.code.chunks_exact(4) {
                words.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
            }
            assert!(words.iter().any(|&w| (w & 0xffe0_fc00) == 0x9ac0_5c00), "missing crc32cx word");
            assert!(words.iter().any(|&w| (w & 0xffe0_fc00) == 0x1ac0_5800), "missing crc32cw word");
            assert!(words.iter().any(|&w| (w & 0xffe0_fc00) == 0x1ac0_5400), "missing crc32ch word");
            assert!(words.iter().any(|&w| (w & 0xffe0_fc00) == 0x1ac0_5000), "missing crc32cb word");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(u32, u64, u32, u32, u32) -> u32`.
                let f: extern "C" fn(u32, u64, u32, u32, u32) -> u32 = unsafe { exec.as_fn() };
                // Check 15 bytes: b"12345678" (8B) + b"9abc" (4B) + b"de" (2B) + b"f" (1B).
                let payload = b"123456789abcdef";
                let w8 = u64::from_le_bytes([
                    payload[0], payload[1], payload[2], payload[3], payload[4], payload[5], payload[6], payload[7],
                ]);
                let w4 = u32::from_le_bytes([payload[8], payload[9], payload[10], payload[11]]);
                let w2 = u32::from(u16::from_le_bytes([payload[12], payload[13]]));
                let w1 = u32::from(payload[14]);
                let got = !f(!0u32, w8, w4, w2, w1);
                // Reference Castagnoli CRC-32C of b"123456789abcdef".
                let mut want = !0u32;
                for &byte in payload {
                    want ^= u32::from(byte);
                    for _ in 0..8 {
                        want = if (want & 1) != 0 { (want >> 1) ^ 0x82F6_3B78 } else { want >> 1 };
                    }
                }
                assert_eq!(got, !want, "hardware crc32cx+cw+ch+cb must match Castagnoli reference");
            }
        }

        // 2. SHA-256: full 64-round FIPS 180-4 compression via `llvm.aarch64.crypto.sha256{h,h2,su0,su1}`.
        {
            let v4 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let state_ptr = b.param(Ty::PTR);
            let block_ptr = b.param(Ty::PTR);
            let k_ptr = b.param(Ty::PTR);

            let sig3 = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(v4), Param::of(v4), Param::of(v4)],
                &[Param::of(v4)],
            );
            let sig2 = b.sig(Conv::C, Variadic::No, &[Param::of(v4), Param::of(v4)], &[Param::of(v4)]);
            let i_h = b.intrinsic("llvm.aarch64.crypto.sha256h", sig3);
            let i_h2 = b.intrinsic("llvm.aarch64.crypto.sha256h2", sig3);
            let i_su0 = b.intrinsic("llvm.aarch64.crypto.sha256su0", sig2);
            let i_su1 = b.intrinsic("llvm.aarch64.crypto.sha256su1", sig3);

            let abcd0 = b.load(v4, Flags::NONE, state_ptr, 0, MemAttrs::aligned(2));
            let efgh0 = b.load(v4, Flags::NONE, state_ptr, 16, MemAttrs::aligned(2));
            let mut w = [
                b.load(v4, Flags::NONE, block_ptr, 0, MemAttrs::aligned(2)),
                b.load(v4, Flags::NONE, block_ptr, 16, MemAttrs::aligned(2)),
                b.load(v4, Flags::NONE, block_ptr, 32, MemAttrs::aligned(2)),
                b.load(v4, Flags::NONE, block_ptr, 48, MemAttrs::aligned(2)),
            ];
            let mut abcd = abcd0;
            let mut efgh = efgh0;
            for group in 0usize..16 {
                let at = group % 4;
                if group >= 4 {
                    let early = b.target_intrinsic(i_su0, &[w[at], w[(at + 1) % 4]]);
                    w[at] = b.target_intrinsic(i_su1, &[early, w[(at + 2) % 4], w[(at + 3) % 4]]);
                }
                let k_off = must_ok_msg(i32::try_from(group * 16), "k_off fits i32");
                let kv = b.load(v4, Flags::NONE, k_ptr, k_off, MemAttrs::aligned(2));
                let wk = b.binary(Op::Add, Flags::NONE, w[at], kv);
                let abcd_prev = abcd;
                abcd = b.target_intrinsic(i_h, &[abcd, efgh, wk]);
                efgh = b.target_intrinsic(i_h2, &[efgh, abcd_prev, wk]);
            }
            let abcd_out = b.binary(Op::Add, Flags::NONE, abcd, abcd0);
            let efgh_out = b.binary(Op::Add, Flags::NONE, efgh, efgh0);
            b.store(Flags::NONE, abcd_out, state_ptr, 0, MemAttrs::aligned(2));
            b.store(Flags::NONE, efgh_out, state_ptr, 16, MemAttrs::aligned(2));
            b.ret(&[]);

            let func = must_ok_msg(b.finish_checked(), "sha256 LIR finish");
            let verified = must_ok_msg(verify(func.view()), "sha256 LIR verify");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must emit ARM64 HW sha256h/h2/su0/su1");

            let mut n_h = 0u32;
            let mut n_h2 = 0u32;
            let mut n_su0 = 0u32;
            let mut n_su1 = 0u32;
            for chunk in emitted.code.chunks_exact(4) {
                let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
                if (w & 0xffe0_fc00) == 0x5e00_4000 {
                    n_h += 1;
                } else if (w & 0xffe0_fc00) == 0x5e00_5000 {
                    n_h2 += 1;
                } else if (w & 0xffff_fc00) == 0x5e28_2800 {
                    n_su0 += 1;
                } else if (w & 0xffe0_fc00) == 0x5e00_6000 {
                    n_su1 += 1;
                }
            }
            assert_eq!(n_h, 16, "must emit 16 sha256h instructions");
            assert_eq!(n_h2, 16, "must emit 16 sha256h2 instructions");
            assert_eq!(n_su0, 12, "must emit 12 sha256su0 instructions");
            assert_eq!(n_su1, 12, "must emit 12 sha256su1 instructions");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&emitted.code, 0), "exec map");
                // SAFETY: Valid AAPCS64 function matching `(*mut u32, *const u32, *const u32) -> ()`.
                let f: extern "C" fn(*mut u32, *const u32, *const u32) = unsafe { exec.as_fn() };
                let mut state: [u32; 8] = [
                    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
                ];
                let k: [u32; 64] = [
                    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
                    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
                    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
                    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
                    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
                    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
                    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
                    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
                ];
                // Padded FIPS 180-4 B.1 block for b"abc": 0x61 0x62 0x63 0x80, zeros, 24 bits.
                let mut block = [0u32; 16];
                block[0] = 0x6162_6380;
                block[15] = 24;
                f(state.as_mut_ptr(), block.as_ptr(), k.as_ptr());
                assert_eq!(
                    state,
                    [
                        0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223,
                        0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad,
                    ],
                    "hardware SHA-256 block must match NIST FIPS 180-4 B.1 bit-for-bit"
                );
            }
        }

        // 3. `blaze.a64.sha256h` requires `Machine::SHA2` (refused without, accepted with).
        {
            let v4 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let a = b.load(v4, Flags::NONE, p, 0, MemAttrs::aligned(2));
            let c = b.load(v4, Flags::NONE, p, 16, MemAttrs::aligned(2));
            let w = b.load(v4, Flags::NONE, p, 32, MemAttrs::aligned(2));
            let sig3 = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(v4), Param::of(v4), Param::of(v4)],
                &[Param::of(v4)],
            );
            let i_h = b.intrinsic("blaze.a64.sha256h", sig3);
            let out = b.target_intrinsic(i_h, &[a, c, w]);
            b.store(Flags::NONE, out, p, 0, MemAttrs::aligned(2));
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "blaze.a64.sha256h LIR finish");
            let verified = must_ok_msg(verify(func.view()), "blaze.a64.sha256h LIR verify");

            assert!(
                emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc).is_err(),
                "blaze.a64.sha256h must be refused when Machine::SHA2 is unset"
            );
            let mut sha2_opts = default_opts();
            sha2_opts.machine.features |= Machine::SHA2;
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, sha2_opts, alloc), "blaze.a64.sha256h must emit when Machine::SHA2 is set");
            let has_sha256h = emitted.code.chunks_exact(4).any(|ch| {
                (u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]) & 0xffe0_fc00) == 0x5e00_4000
            });
            assert!(has_sha256h, "blaze.a64.sha256h must emit real sha256h instruction");
        }
    }

    /// Regression for the AArch64 portable AOT release LTO blocker (`UndefinedVReg` in `mra`):
    /// when `Machine::LSE` is unset (`features: 0`), `Op::Cmpxchg` and `Op::AtomicRmw` lower to
    /// LL/SC `MOp::Ldxr`/`MOp::Stxr`. Pre-RA `mopt` Pass 0a (`cse_global_multi_inst_mov_imm`) and
    /// Pass 1m (`mopt_global_wide_mov_ssa`) hoist/eliminate defining `MovImm`/`Mov` instructions
    /// and rewrite uses via `remap_op_vreg_uses`. Skipping `MOp::Stxr`'s `src`/`base` in
    /// `remap_op_vreg_uses` left `Stxr` reading a deleted `VReg` (`MRaError::UndefinedVReg`).
    #[test]
    fn portable_a64_llsc_stxr_with_hoisted_imm_and_wide_mov_does_not_fail_mra() {
        use blaze_lir::AtomicRmw;

        let alloc = test_alloc();
        let portable_linux_a64 = Machine { arch: Arch::Arm64, os: Os::Linux, features: 0 };

        // Case A: Pass 0a (`cse_global_multi_inst_mov_imm`) hoists a multi-instruction 64-bit
        // constant used as `Op::Cmpxchg` `new_val` and `Op::AtomicRmw(Xchg)` `val` -> `MOp::Stxr.src`.
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I32)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let next = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let exp = b.param(Ty::I64);
        let small = b.param(Ty::I32);
        let k_big1 = b.iconst(Ty::I64, 0x1234_5678_9abc_def0);
        let cx = b.cmpxchg(
            Flags::NONE.with_ordering(Ordering::AcqRel).with_failure(Ordering::Acquire),
            ptr,
            exp,
            k_big1,
            MemAttrs::aligned(3),
        );
        let old1 = b.project(cx, 0);
        // Case B: `u32 -> u64` zero-extend (`Mov { wide: false }` upgraded to `wide: true` by
        // `peephole_known_zero_upper32` then globally eliminated by `mopt_global_wide_mov_ssa`)
        // feeding `Op::AtomicRmw(Xchg)` -> `MOp::Stxr.src` in a second block.
        let one32 = b.iconst(Ty::I32, 1);
        let sum32 = b.binary(Op::Add, Flags::NONE, small, one32);
        let wide_val = b.convert(Op::Zext, Flags::NONE, Ty::I64, sum32);
        b.jump((next, &[]));

        b.begin(next);
        let k_big2 = b.iconst(Ty::I64, 0x1234_5678_9abc_def0);
        let old2 = b.atomic_rmw(
            AtomicRmw::Xchg,
            Flags::NONE.with_ordering(Ordering::SeqCst),
            ptr,
            k_big2,
            MemAttrs::aligned(3),
        );
        let old3 = b.atomic_rmw(
            AtomicRmw::Xchg,
            Flags::NONE.with_ordering(Ordering::SeqCst),
            ptr,
            wide_val,
            MemAttrs::aligned(3),
        );
        let old4 = b.atomic_rmw(
            AtomicRmw::Nand,
            Flags::NONE.with_ordering(Ordering::SeqCst),
            ptr,
            wide_val,
            MemAttrs::aligned(3),
        );
        let s1 = b.binary(Op::Add, Flags::NONE, old1, old2);
        let s2 = b.binary(Op::Add, Flags::NONE, s1, old3);
        let s3 = b.binary(Op::Add, Flags::NONE, s2, old4);
        b.ret(&[s3]);

        let func = must_ok_msg(b.finish_checked(), "portable LL/SC LIR builds");
        let verified = must_ok_msg(verify(func.view()), "portable LL/SC LIR verifies");

        for (machine, fast_mode) in [
            (portable_linux_a64, false),
            (portable_linux_a64, true),
            (MAC_ARM64, false),
        ] {
            let opts = MIseOpts { machine, fast_mode, ..default_opts() };
            let (emitted, _, _) = emit_mfunc_ssa_a64(verified, &NoNames, opts, alloc)
                .unwrap_or_else(|e| {
                    panic!(
                        "AArch64 (features={:#x}, fast_mode={fast_mode}) LL/SC Stxr must not fail mra: {e}",
                        machine.features
                    )
                });
            assert!(!emitted.code.is_empty());
        }
    }

    #[test]
    fn misel_bpg2_branch_weights_flip_emitted_a64_block_order() {
        use blaze_own::{DropWith, LinearGuard};

        use super::{emit_mfunc_ssa_a64_with_bpg2, emit_mfunc_ssa_a64_with_pgo};
        use blaze_bpg2::{Bpg2BodyKey, Bpg2Profile, BranchEntropyEntry};

        // Symmetric side-effecting diamond with distinct non-foldable 16-bit immediates
        // (`0x1357` in `arm_a` storing to `[ptr + 0]` vs `0x2469` in `arm_b` storing to `[ptr + 8]`):
        // flipping `BPG2` branch weights on `entry`'s `Op::Br` must flip which arm is laid out
        // first in the emitted AArch64 machine code (Rule 23: test the cause directly).
        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::PTR)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let arm_a = b.create_block(BlockKind::Normal);
        let arm_b = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond_x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let ptr = b.param(Ty::PTR);
        let c0 = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, cond_x, c0);
        b.br(Flags::NONE, is_zero, (arm_a, &[]), (arm_b, &[]));

        b.begin(arm_a);
        let k_a = b.iconst(Ty::I64, 0x1357);
        let a1 = b.binary(Op::Add, Flags::NONE, y, k_a);
        b.store(Flags::NONE, a1, ptr, 0, MemAttrs::aligned(3));
        let a2 = b.binary(Op::Xor, Flags::NONE, a1, k_a);
        b.jump((merge, &[a2]));

        b.begin(arm_b);
        let k_b = b.iconst(Ty::I64, 0x2469);
        let b1 = b.binary(Op::Add, Flags::NONE, y, k_b);
        b.store(Flags::NONE, b1, ptr, 8, MemAttrs::aligned(3));
        let b2 = b.binary(Op::Xor, Flags::NONE, b1, k_b);
        b.jump((merge, &[b2]));

        b.begin(merge);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        let func = must_ok_msg(b.finish_checked(), "bpg2 a64 diamond LIR builds");
        let verified = must_ok_msg(verify(func.view()), "bpg2 a64 diamond LIR verifies");
        let view = verified.view();
        let entry_br = must_ok_msg(u32::try_from(view.terminator(entry)), "entry br fits u32");
        let sym = Symbol::of_name("misel::bpg2_diamond");

        let prof_favor_a: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
            Bpg2Profile::new_in(
                &[BranchEntropyEntry {
                    body: sym.0,
                    br_inst: entry_br,
                    taken: 9_950,
                    not_taken: 50,
                    mispredicts: 10,
                }],
                &[],
                alloc,
            ),
            move |profile: Bpg2Profile| profile.drop_with(alloc),
        );
        let prof_favor_b: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
            Bpg2Profile::new_in(
                &[BranchEntropyEntry {
                    body: sym.0,
                    br_inst: entry_br,
                    taken: 50,
                    not_taken: 9_950,
                    mispredicts: 10,
                }],
                &[],
                alloc,
            ),
            move |profile: Bpg2Profile| profile.drop_with(alloc),
        );

        let (em_a, _, _) = must_ok_msg(emit_mfunc_ssa_a64_with_bpg2(
            verified,
            &NoNames,
            default_opts(),
            Some((prof_favor_a.as_view(), Bpg2BodyKey::from(sym))),
            alloc,
        ), "misel emit favoring arm_a succeeds");
        let (em_b, _, _) = must_ok_msg(emit_mfunc_ssa_a64_with_bpg2(
            verified,
            &NoNames,
            default_opts(),
            Some((prof_favor_b.as_view(), Bpg2BodyKey::from(sym))),
            alloc,
        ), "misel emit favoring arm_b succeeds");

        let find_movz_imm = |code: &[u8], imm16: u32| -> usize {
            code.chunks_exact(4)
                .position(|ch| {
                    let w = u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]);
                    (w & 0x7fe0_0000) == 0x5280_0000 && ((w >> 5) & 0xffff) == imm16
                })
                .unwrap_or_else(|| panic!("missing AArch64 MOVZ #{imm16:#x} in emitted code"))
        };

        let a_pos_a = find_movz_imm(&em_a.code, 0x1357);
        let a_pos_b = find_movz_imm(&em_a.code, 0x2469);
        assert!(
            a_pos_a < a_pos_b,
            "BPG2 favoring then-arm must emit arm_a (word {a_pos_a}) before arm_b (word {a_pos_b})"
        );

        let b_pos_a = find_movz_imm(&em_b.code, 0x1357);
        let b_pos_b = find_movz_imm(&em_b.code, 0x2469);
        assert!(
            b_pos_b < b_pos_a,
            "BPG2 favoring else-arm must emit arm_b (word {b_pos_b}) before arm_a (word {b_pos_a})"
        );
        assert_ne!(em_a.code.as_slice(), em_b.code.as_slice());

        // Callback entry point produces identical bytes to BPG2 entry point.
        let cb_favor_b = |src: usize, then_tgt: usize| -> Option<(u64, u64)> {
            if src == 0 && then_tgt == 1 { Some((50, 9_950)) } else { None }
        };
        let (em_cb, _, _) = must_ok_msg(emit_mfunc_ssa_a64_with_pgo(
            verified,
            &NoNames,
            default_opts(),
            Some(&cb_favor_b),
            alloc,
        ), "misel emit_with_pgo succeeds");
        assert_eq!(em_cb.code.as_slice(), em_b.code.as_slice());

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let exec_a = must_ok_msg(blaze_launch_rt::exec::Executable::new(&em_a.code, 0), "exec_a map");
            let exec_b = must_ok_msg(blaze_launch_rt::exec::Executable::new(&em_b.code, 0), "exec_b map");
            // SAFETY: Valid AAPCS64 function matching `(u64, u64, *mut u64) -> u64`.
            let fa: extern "C" fn(u64, u64, *mut u64) -> u64 = unsafe { exec_a.as_fn() };
            // SAFETY: Valid AAPCS64 function matching `(u64, u64, *mut u64) -> u64`.
            let fb: extern "C" fn(u64, u64, *mut u64) -> u64 = unsafe { exec_b.as_fn() };
            for &(cx, yv) in &[(0u64, 42u64), (1, 42), (0, 0x1234), (9, 0xabcd)] {
                let mut buf_a = [0u64; 2];
                let mut buf_b = [0u64; 2];
                let ra = fa(cx, yv, buf_a.as_mut_ptr());
                let rb = fb(cx, yv, buf_b.as_mut_ptr());
                assert_eq!(ra, rb, "flipped layout must preserve exact return value for ({cx}, {yv})");
                assert_eq!(buf_a, buf_b, "flipped layout must preserve exact memory writes");
            }
        }
    }

    #[test]
    #[cfg(feature = "sfi")]
    fn sfi_uxtw_4gib_and_and_mask_pht_pass_verifier_and_shrink_code_size() {
        use blaze_sfi_verify::{SfiVerifyPolicy, verify_aarch64_blob};

        let alloc = test_alloc();
        let build_mem_fn = || {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src_ptr = b.param(Ty::PTR);
            let dst_ptr = b.param(Ty::PTR);
            let addend = b.param(Ty::I64);
            let v64 = b.load(Ty::I64, Flags::NONE, src_ptr, 0, MemAttrs::aligned(3));
            let sum = b.binary(Op::Add, Flags::NONE, v64, addend);
            b.store(Flags::NONE, sum, dst_ptr, 0, MemAttrs::aligned(3));
            b.ret(&[sum]);
            must_ok_msg(b.finish_checked(), "sfi mem fn builds")
        };

        let func = build_mem_fn();
        let verified = must_ok_msg(verify(func.view()), "sfi mem fn verifies");

        let collect_words = |code: &[u8]| -> Vec<u32, Alloc<'static>> {
            assert_eq!(code.len() % 4, 0, "AArch64 code must be 4-byte aligned");
            let mut words = Vec::with_capacity_in(code.len() / 4, alloc);
            for ch in code.chunks_exact(4) {
                words.push(u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]));
            }
            words
        };

        let (em_uxtw, clob_uxtw, _) =
            must_ok_msg(crate::emit_sota_sfi_a64(verified, &NoNames, MAC_ARM64, crate::SfiEmitConfig::uxtw_4gib(), alloc), "Uxtw4GiB SFI emit must succeed");
        let (em_mask, clob_mask, _) = must_ok_msg(crate::emit_sota_sfi_a64(
            verified,
            &NoNames,
            MAC_ARM64,
            crate::SfiEmitConfig::and_mask_pht(),
            alloc,
        ), "AndMaskPht SFI emit must succeed");
        let (em_slh, _, _) =
            must_ok_msg(crate::emit_sota_sfi_a64(verified, &NoNames, MAC_ARM64, crate::SfiEmitConfig::slh(), alloc), "SLH SFI emit must succeed");

        let pinned_mask = (1u64 << 23) | (1u64 << 24) | (1u64 << 25) | (1u64 << 26);
        assert_eq!(clob_uxtw.clobbered.0 & pinned_mask, 0);
        assert_eq!(clob_mask.clobbered.0 & pinned_mask, 0);

        let uxtw_words = collect_words(&em_uxtw.code);
        let mask_words = collect_words(&em_mask.code);
        let slh_words = collect_words(&em_slh.code);

        let proof_uxtw =
            verify_aarch64_blob(uxtw_words.as_slice(), SfiVerifyPolicy::Uxtw4GiB).unwrap_or_else(|e| {
                panic!(
                    "Uxtw4GiB blob failed verifier at word {} (0x{:08x}): {}",
                    e.word_index(),
                    e.word(),
                    e.reason()
                )
            });
        let proof_mask = verify_aarch64_blob(mask_words.as_slice(), SfiVerifyPolicy::AndMaskPht)
            .unwrap_or_else(|e| {
                panic!(
                    "AndMaskPht blob failed verifier at word {} (0x{:08x}): {}",
                    e.word_index(),
                    e.word(),
                    e.reason()
                )
            });
        let proof_slh = verify_aarch64_blob(slh_words.as_slice(), SfiVerifyPolicy::Slh).unwrap_or_else(|e| {
            panic!(
                "SLH blob failed verifier at word {} (0x{:08x}): {}",
                e.word_index(),
                e.word(),
                e.reason()
            )
        });

        assert_eq!(proof_uxtw.tenant_mem_count(), 2, "Uxtw4GiB must verify load + store");
        assert_eq!(proof_mask.tenant_mem_count(), 2, "AndMaskPht must verify load + store");
        assert_eq!(proof_slh.tenant_mem_count(), 2, "SLH must verify load + store");

        // Zero-mask Uxtw4GiB must emit zero `and _, _, x25` instructions and strictly fewer words
        // than Monocle `AndMaskPht`, which in turn emits zero `CSDB` and strictly fewer words than `Slh`.
        let is_and_x25 = |w: u32| -> bool {
            (w & 0xffe0_fc00) == 0x8a00_0000 && ((w >> 16) & 31) == 25
        };
        assert!(
            !uxtw_words.iter().any(|&w| is_and_x25(w)),
            "Uxtw4GiB must emit ZERO `and _, _, x25` mask instructions"
        );
        assert!(
            mask_words.iter().filter(|&&w| is_and_x25(w)).count() >= 2,
            "AndMaskPht must guard both tenant accesses with `and _, _, x25`"
        );
        assert!(
            !uxtw_words.iter().any(|&w| w == crate::aarch64_spectre::CSDB),
            "Uxtw4GiB must not emit CSDB barriers"
        );
        assert!(
            !mask_words.iter().any(|&w| w == crate::aarch64_spectre::CSDB),
            "AndMaskPht must not emit 4-word SLH CSDB barriers"
        );
        assert!(
            uxtw_words.len() < mask_words.len(),
            "Uxtw4GiB ({} words) must be strictly smaller than AndMaskPht ({} words)",
            uxtw_words.len(),
            mask_words.len(),
        );
        assert!(
            mask_words.len() < slh_words.len(),
            "AndMaskPht ({} words) must be strictly smaller than SLH ({} words)",
            mask_words.len(),
            slh_words.len(),
        );

        // Also verify narrow `u8`/`u16`/`u32` tenant loads & stores pass both `Uxtw4GiB` and `AndMaskPht`.
        let mut bn: Builder<_, Full> = Builder::new_in(64, alloc);
        let nsig = bn.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
        bn.set_signature(nsig);
        let nentry = bn.create_block(BlockKind::Normal);
        bn.begin(nentry);
        let p0 = bn.param(Ty::PTR);
        let p1 = bn.param(Ty::PTR);
        let b8 = bn.load(Ty::I8, Flags::NONE, p0, 0, MemAttrs::aligned(0));
        bn.store(Flags::NONE, b8, p1, 0, MemAttrs::aligned(0));
        let w32 = bn.load(Ty::I32, Flags::NONE, p0, 0, MemAttrs::aligned(2));
        bn.store(Flags::NONE, w32, p1, 0, MemAttrs::aligned(2));
        bn.ret(&[w32]);
        let nfunc = must_ok_msg(bn.finish_checked(), "narrow sfi fn builds");
        let nver = must_ok_msg(verify(nfunc.view()), "narrow sfi fn verifies");

        for (label, cfg, pol) in [
            ("uxtw_4gib", crate::SfiEmitConfig::uxtw_4gib(), SfiVerifyPolicy::Uxtw4GiB),
            ("and_mask_pht", crate::SfiEmitConfig::and_mask_pht(), SfiVerifyPolicy::AndMaskPht),
        ] {
            let (em, _, _) = must_ok_msg(crate::emit_sota_sfi_a64(nver, &NoNames, MAC_ARM64, cfg, alloc), "narrow SFI emit succeeds");
            let ws = collect_words(&em.code);
            let proof = verify_aarch64_blob(ws.as_slice(), pol).unwrap_or_else(|e| {
                panic!(
                    "narrow SFI ({label}) failed verifier at word {} (0x{:08x}): {}",
                    e.word_index(),
                    e.word(),
                    e.reason()
                )
            });
            assert!(proof.tenant_mem_count() >= 4, "narrow SFI ({label}) must verify all 4 accesses");
        }
    }

    #[test]
    fn misel_lowers_sme2_widening_bf16_f16_and_multivec_epilogue_stubs() {
        let alloc = test_alloc();
        let collect_words = |code: &[u8]| -> Vec<u32, Alloc<'static>> {
            assert_eq!(code.len() % 4, 0);
            let mut words = Vec::with_capacity_in(code.len() / 4, alloc);
            for ch in code.chunks_exact(4) {
                words.push(u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]));
            }
            words
        };

        // 1. Widening `bf16 -> f32` (`BFMOPA`) and `f16 -> f32` (`FMOPA`) GEMM stubs.
        for (intr_name, expected_mask, expected_bits) in [
            ("blaze.sme2.gemm_bf16_f32", 0xffe0_001cu32, 0x8180_0000u32),
            ("blaze.sme2.gemm_f16_f32", 0xffe0_001cu32, 0x81a0_0000u32),
        ] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[
                    Param::of(Ty::PTR),
                    Param::of(Ty::PTR),
                    Param::of(Ty::PTR),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                ],
                &[],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let args = [
                b.param(Ty::PTR),
                b.param(Ty::PTR),
                b.param(Ty::PTR),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
                b.param(Ty::I64),
            ];
            let intr = b.intrinsic(intr_name, sig);
            let _ = b.target_intrinsic(intr, &args);
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "sme2 widening gemm LIR finishes");
            let verified = must_ok_msg(verify(func.view()), "sme2 widening gemm LIR verifies");
            let (emitted, _, _) = emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc)
                .unwrap_or_else(|e| panic!("misel must lower {intr_name}: {e:?}"));
            assert!(emitted.relocs.is_empty(), "{intr_name} must lower as local PC-relative stub");
            let words = collect_words(&emitted.code);
            assert!(
                words.contains(&super::super::sme2::smstart()),
                "{intr_name} stub missing smstart"
            );
            assert!(
                words.contains(&super::super::sme2::smstop()),
                "{intr_name} stub missing smstop"
            );
            assert!(
                words.iter().any(|&w| (w & expected_mask) == expected_bits),
                "{intr_name} stub missing widening outer-product instruction"
            );
        }

        // 2. Multi-vector 4V SME2 affine + optional ReLU epilogue (`blaze.sme2.epilogue_f32`
        //    with both 5-arg non-ReLU and 6-arg ReLU=1 forms).
        for with_relu in [false, true] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let fn_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[
                    Param::of(Ty::PTR),
                    Param::of(Ty::PTR),
                    Param::of(Ty::PTR),
                    Param::of(Ty::I64),
                    Param::of(Ty::F32),
                ],
                &[],
            );
            b.set_signature(fn_sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let out_p = b.param(Ty::PTR);
            let src_p = b.param(Ty::PTR);
            let bias_p = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let scale = b.param(Ty::F32);
            if with_relu {
                let intr_sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[
                        Param::of(Ty::PTR),
                        Param::of(Ty::PTR),
                        Param::of(Ty::PTR),
                        Param::of(Ty::I64),
                        Param::of(Ty::F32),
                        Param::of(Ty::I64),
                    ],
                    &[],
                );
                let relu_flag = b.iconst(Ty::I64, 1);
                let intr = b.intrinsic("blaze.sme2.epilogue_f32", intr_sig);
                let _ = b.target_intrinsic(intr, &[out_p, src_p, bias_p, len, scale, relu_flag]);
            } else {
                let intr = b.intrinsic("blaze.sme2.epilogue_f32", fn_sig);
                let _ = b.target_intrinsic(intr, &[out_p, src_p, bias_p, len, scale]);
            }
            b.ret(&[]);
            let func = must_ok_msg(b.finish_checked(), "sme2 epilogue LIR finishes");
            let verified = must_ok_msg(verify(func.view()), "sme2 epilogue LIR verifies");
            let (emitted, _, _) = must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "misel must lower blaze.sme2.epilogue_f32");
            assert!(emitted.relocs.is_empty(), "sme2 epilogue must emit as local PC-relative stub");
            let words = collect_words(&emitted.code);
            assert!(words.contains(&super::super::sme2::smstart()));
            assert!(words.contains(&super::super::sme2::smstop()));
            assert!(
                words.contains(&super::super::sme2::fmla_za_s_vgx4_single(0, 0, 0, 12)),
                "epilogue stub must use 4-vector FMLA ZA.S VGx4"
            );
            assert_eq!(
                words.contains(&super::super::sme2::fmax_s_x4_single(0, 13)),
                with_relu,
                "4-vector FMAX ReLU presence must match with_relu={with_relu}"
            );
        }
    }

    #[test]
    fn dynamic_stack_loop_has_no_fixed_sp_osr_cells() {
        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let done = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let n = b.param(Ty::I64);
        let size = b.iconst(Ty::I64, 16);
        let ptr = b.dyn_alloca(size, size);
        b.store(Flags::NONE, n, ptr, 0, MemAttrs::aligned(3));
        b.jump((header, &[n]));
        b.begin(header);
        let i = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let next = b.binary(Op::Sub, Flags::NONE, i, one);
        let repeat = b.icmp(IntCond::Ult, one, i);
        b.br(Flags::NONE, repeat, (header, &[next]), (done, &[]));
        b.begin(done);
        let saved = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
        b.ret(&[saved]);
        let func = must_ok(b.finish_checked());
        let opts = MIseOpts { fast_mode: true, call_mode: CallMode::GotSlot, ..default_opts() };
        let (out, _, _) = must_ok(emit_mfunc_ssa_a64(must_ok(verify(func.view())), &NoNames, opts, alloc));
        assert!(out.polls.is_empty() && out.loops.is_empty() && out.live.is_empty());
    }

    #[test]
    fn misel_fast_jit_emits_osr_backedge_poll_and_loop_live_map_and_seals() {
        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let slot = b.slot(16, 3, SlotKind::Temp);

        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let seed = b.param(Ty::I64);
        let sp = b.slot_addr(slot);
        b.store(Flags::NONE, seed, sp, 0, MemAttrs::aligned(3));
        let k0 = b.iconst(Ty::I64, 0);
        b.jump((header, &[k0, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let k1 = b.iconst(Ty::I64, 1);
        let sp_body = b.slot_addr(slot);
        let cur = b.load(Ty::I64, Flags::NONE, sp_body, 0, MemAttrs::aligned(3));
        let next_acc = b.binary(Op::Add, Flags::NONE, acc, cur);
        b.store(Flags::NONE, next_acc, sp_body, 0, MemAttrs::aligned(3));
        let next_i = b.binary(Op::Add, Flags::NONE, i, k1);
        b.jump((header, &[next_i, next_acc]));

        b.begin(exit);
        b.ret(&[acc]);

        let func = must_ok_msg(b.finish_checked(), "osr loop LIR builds");
        let verified = must_ok_msg(verify(func.view()), "osr loop LIR verifies");

        // 1. Default non-OSR (`fast_mode: false, DirectBl`) emits 0 polls and 0 loop headers.
        let (non_osr, _, _) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, default_opts(), alloc), "non-osr emit");
        assert!(non_osr.polls.is_empty(), "non-OSR opt mode must emit 0 polls");
        assert!(non_osr.loops.is_empty(), "non-OSR opt mode must emit 0 loop headers");

        // 2. JIT fast mode (`fast_mode: true, CallMode::GotSlot`) emits back-edge poll,
        //    canonical FP unwind frame, loop header, and sorted live map (Cell + Slot), and seals!
        let mut jit_fast = default_opts();
        jit_fast.fast_mode = true;
        jit_fast.call_mode = CallMode::GotSlot;
        let (emitted, _, stats) =
            must_ok_msg(emit_mfunc_ssa_a64(verified, &NoNames, jit_fast, alloc), "jit fast osr emit");
        assert!(stats.fast_path_hit);
        assert!(emitted.unwind_frame.is_some(), "OSR fast record must carry canonical FP unwind frame");
        assert_eq!(emitted.loops.len(), 1, "single loop must emit 1 LoopHeader");
        assert_eq!(emitted.polls.len(), 1, "single back-edge must emit 1 Poll");
        let poll = emitted.polls[0];
        assert_eq!(poll.header, 0);
        let hdr = emitted.loops[0];
        assert!(hdr.count >= 4, "loop header must list n, i, acc, and slot live rows");
        let has_cell = emitted.live.iter().any(|l| matches!(l.place, blaze_tier::Place::Cell { .. }));
        let has_slot = emitted.live.iter().any(|l| matches!(l.place, blaze_tier::Place::Slot { .. }));
        assert!(has_cell, "loop live map must contain Place::Cell entries");
        assert!(has_slot, "loop live map must contain Place::Slot entry for stack slot");

        // Poll site has Page21 at `poll.at` and PageOff12(scale=3) at `poll.at + 4` for `blaze_poll_page`.
        let has_p21 = emitted
            .relocs
            .iter()
            .any(|r| r.at == poll.at && r.kind == RelocKind::Page21);
        let has_po12 = emitted
            .relocs
            .iter()
            .any(|r| r.at == poll.at + 4 && r.kind == RelocKind::PageOff12 { scale: 3 });
        assert!(has_p21, "poll must have Page21 reloc at poll.at");
        assert!(has_po12, "poll must have PageOff12(scale=3) reloc at poll.at + 4");

        // Must pass `blaze_tier::record::seal` + `encode` + `read` with zero FormErrors!
        let sealed = must_ok_msg(blaze_tier::record::seal(emitted), "OSR emitted record must seal cleanly");
        let mut bytes = Vec::new_in(alloc);
        blaze_tier::record::encode(&sealed, &mut bytes);
        let view = must_ok_msg(blaze_tier::record::read(&bytes), "encoded OSR record must read cleanly");
        assert_eq!(view.polls(), 1);
        assert_eq!(view.loops(), 1);
    }

    #[test]
    fn osr_cell_overflow_leaves_space_for_a_smaller_header() {
        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let first = b.create_block(BlockKind::Normal);
        let second = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        b.jump((first, &[]));
        b.begin(first);
        let again = b.icmp(IntCond::Ult, x, y);
        b.br(Flags::NONE, again, (first, &[]), (second, &[]));
        b.begin(second);
        let zero = b.iconst(Ty::I64, 0);
        let repeat = b.icmp(IntCond::Eq, y, zero);
        b.br(Flags::NONE, repeat, (second, &[]), (exit, &[]));
        b.begin(exit);
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "OSR cell overflow fixture");
        let view = func.view();
        let mut defs = Vec::new_in(alloc);
        for block in [entry, first, second, exit] {
            for _ in view.block(block) {
                defs.push(block.0);
            }
        }

        // Only one aligned cell fits. The first header needs x and y, the second only y.
        let start = u32::MAX - 15;
        let mut cursor = start;
        let (headers, keys, selected, cells) = must_ok_msg(
            super::plan_osr_loops(&view, &[0, 1, 2, 3], &[0, 1, 2, 3], defs.as_slice(), &mut cursor, alloc),
            "OSR cell overflow planning",
        );
        assert_eq!(cursor, start + 8);
        assert_eq!(cells.as_slice().get(x.index()), Some(&super::NONE_U32));
        assert_eq!(cells.as_slice().get(y.index()), Some(&start));
        assert_eq!(selected.as_slice(), &[false, false, true, false]);
        assert_eq!(keys.as_slice(), &[y.0]);
        assert_eq!(headers.len(), 1);
        let header = must_some(headers.as_slice().first());
        assert_eq!((header.lir_blk, header.live_start, header.live_len), (second.0, 0, 1));
    }

    // Deliberately slow forward oracle. Cut a definition out of the graph to
    // distinguish enclosing definitions from unrelated earlier siblings.
    fn osr_flood(view: blaze_lir::View<'_>, header: u32, stop: Option<u32>) -> Vec<u32, Alloc<'static>> {
        let mut queue = Vec::new_in(test_alloc());
        queue.push(header);
        let mut head = 0;
        while let Some(&block) = queue.as_slice().get(head) {
            head += 1;
            blaze_lir::cfg::for_each_succ(&view, block, |dst| {
                if Some(dst) != stop && !queue.as_slice().contains(&dst) {
                    queue.push(dst);
                }
            });
        }
        queue
    }

    // All fixture blocks are reachable in layout order.
    fn check_osr_plan(view: blaze_lir::View<'_>, expected: usize) -> blaze_lir::loop_entry::OsrPlan<'static> {
        use blaze_lir::loop_entry::{LiveKey, is_passable_ty, plan_osr_entries};
        use blaze_lir::{Block, Value};
        use super::{OSR_MAX_LIVE, to_idx, u32_of};

        let alloc = test_alloc();
        let mut order = Vec::new_in(alloc);
        let mut positions = Vec::new_in(alloc);
        let mut defs = Vec::new_in(alloc);
        let mut headers = Vec::new_in(alloc);
        for b in 0..view.blocks() {
            let src = must_some(u32_of(b));
            order.push(b);
            positions.push(src);
            for _ in view.block(Block(src)) {
                defs.push(src);
            }
            blaze_lir::cfg::for_each_succ(&view, src, |dst| {
                if dst != 0 && dst <= src {
                    headers.push(dst);
                }
            });
        }
        assert_eq!(osr_flood(view, 0, None).len(), order.len());
        let plan = must_ok(plan_osr_entries(
            &view, order.as_slice(), positions.as_slice(), defs.as_slice(), OSR_MAX_LIVE, alloc,
        ));
        assert_eq!(plan.headers().len(), expected);
        let mut actual = plan.headers().iter();
        for &h in positions.as_slice() {
            if !headers.as_slice().contains(&h) {
                continue;
            }
            let region = osr_flood(view, h, None);
            if region.as_slice().contains(&0) {
                continue;
            }
            let mut keys = Vec::new_in(alloc);
            let n = must_some(u32_of(view.len()));
            for &b in region.as_slice() {
                for inst in view.block(Block(b)) {
                    if view.op(inst) == Op::SlotAddr {
                        keys.push(LiveKey(must_some(n.checked_add(view.operands(inst).slot().0))));
                        continue;
                    }
                    view.each_value(inst, |v| {
                        let vi = to_idx(v);
                        let def = *must_some(defs.as_slice().get(vi));
                        let header_param = def == h && view.params(Block(h)).contains(&vi);
                        let outside = !region.as_slice().contains(&def);
                        let enclosing = def != h && def != b && !outside
                            && osr_flood(view, h, Some(def)).as_slice().contains(&b);
                        if header_param || outside || enclosing {
                            keys.push(LiveKey(v));
                        }
                    });
                }
            }
            keys.as_mut_slice().sort_unstable();
            keys.dedup();
            if keys.len() > OSR_MAX_LIVE || keys.as_slice().iter().any(|k| {
                k.0 < n && !is_passable_ty(view.ty(Value(k.0)), view.head.ptr_bits)
            }) {
                continue;
            }
            let desc = *must_some(actual.next());
            assert_eq!(desc.header, Block(h));
            assert_eq!(must_ok(plan.live_keys(desc)), keys.as_slice());
            let _variant = must_ok_msg(plan.entry_variant(view, desc, alloc), "planned OSR variant verifies");
        }
        assert!(actual.next().is_none());
        plan
    }

    #[test]
    fn osr_nested_early_exit_and_unpassable_inner_live_in() {
        for ty in [Ty::I64, Ty::I128] {
            let mut b: Builder<_, Full> = Builder::new_in(64, test_alloc());
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(8, 3, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            let outer = b.create_block(BlockKind::Normal);
            let inner = b.create_block(BlockKind::Normal);
            let latch = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let n = b.param(Ty::I64);
            b.jump((outer, &[n, n]));
            b.begin(outer);
            let i = b.param(Ty::I64);
            let unused = b.param(Ty::I64);
            let one = b.iconst(Ty::I64, 1);
            let next = b.binary(Op::Sub, Flags::NONE, i, one);
            let limit = b.iconst(ty, 7);
            let early = b.icmp(IntCond::Ult, i, one);
            b.br(Flags::NONE, early, (exit, &[]), (inner, &[]));
            b.begin(inner);
            let addr = b.slot_addr(slot);
            b.store(Flags::NONE, i, addr, 0, MemAttrs::aligned(3));
            let zero = b.iconst(ty, 0);
            let repeat = b.icmp(IntCond::Eq, zero, limit);
            b.br(Flags::NONE, repeat, (inner, &[]), (latch, &[]));
            b.begin(latch);
            b.jump((outer, &[next, next]));
            b.begin(exit);
            b.ret(&[i]);
            let func = must_ok(b.finish_checked());
            let plan = check_osr_plan(func.view(), if ty == Ty::I64 { 2 } else { 1 });
            let outer_desc = *must_some(plan.headers().first());
            assert_eq!(outer_desc.header, outer);
            assert!(must_ok(plan.live_keys(outer_desc)).iter().any(|k| k.0 == i.0));
            assert!(plan.all_live_keys().iter().all(|k| k.0 != unused.0));
        }
    }

    #[test]
    fn osr_capacity_applies_after_local_definitions_kill_uses() {
        for external in [false, true] {
            let alloc = test_alloc();
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let header = b.create_block(BlockKind::Normal);
            let body = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            b.begin(entry);
            if !external {
                b.jump((header, &[]));
                b.begin(header);
            }
            let mut terms = Vec::new_in(alloc);
            for i in 0..=super::OSR_MAX_LIVE {
                let constant = b.iconst(Ty::I64, u128::from(must_some(super::u32_of(i))));
                // The constant dies locally. Only the sum crosses into the body.
                terms.push(b.binary(Op::Add, Flags::NONE, constant, constant));
            }
            if external {
                b.jump((header, &[]));
                b.begin(header);
            }
            b.jump((body, &[]));
            b.begin(body);
            let zero = b.iconst(Ty::I64, 0);
            let mut sum = zero;
            for &term in terms.as_slice() {
                sum = b.binary(Op::Add, Flags::NONE, sum, term);
            }
            let repeat = b.icmp(IntCond::Eq, sum, zero);
            b.br(Flags::NONE, repeat, (header, &[]), (exit, &[]));
            b.begin(exit);
            b.ret(&[sum]);
            let func = must_ok(b.finish_checked());
            let plan = check_osr_plan(func.view(), usize::from(!external));
            assert!(plan.all_live_keys().is_empty());
        }
    }

    fn sequential_osr_work(count: usize, dynamic: bool) -> u64 {
        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let slot = b.slot(8, 3, SlotKind::Temp);
        let entry = b.create_block(BlockKind::Normal);
        let mut header = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let n = b.param(Ty::I64);
        if dynamic {
            let size = b.iconst(Ty::I64, 16);
            let ptr = b.dyn_alloca(size, size);
            b.store(Flags::NONE, n, ptr, 0, MemAttrs::aligned(3));
        }
        b.jump((header, &[n]));
        for _ in 0..count {
            let after = b.create_block(BlockKind::Normal);
            b.begin(header);
            let i = b.param(Ty::I64);
            let addr = b.slot_addr(slot);
            b.store(Flags::NONE, i, addr, 0, MemAttrs::aligned(3));
            let one = b.iconst(Ty::I64, 1);
            let next = b.binary(Op::Sub, Flags::NONE, i, one);
            let repeat = b.icmp(IntCond::Ult, one, i);
            b.br(Flags::NONE, repeat, (header, &[next]), (after, &[n]));
            header = after;
        }
        b.begin(header);
        let result = b.param(Ty::I64);
        b.ret(&[result]);
        let func = must_ok(b.finish_checked());
        let view = func.view();
        // Dynamic frames are excluded by the selector before calling the LIR planner.
        let plan = check_osr_plan(view, count);
        let opts = MIseOpts { fast_mode: true, call_mode: CallMode::GotSlot, ..default_opts() };
        let (out, _, _) = must_ok(emit_mfunc_ssa_a64(must_ok(verify(view)), &NoNames, opts, alloc));
        let expected = if dynamic { 0 } else { count };
        assert_eq!(out.loops.len(), expected);
        assert_eq!(out.polls.len(), expected);
        assert_eq!(out.live.len(), 3 * expected);
        for (row, entry) in out.loops.iter().zip(plan.entries()) {
            let (_, keys) = must_ok(entry);
            let first = super::to_idx(row.first);
            let rows = must_some(out.live.as_slice().get(first..first + super::to_idx(row.count)));
            assert!(rows.iter().map(|r| r.value).eq(keys.iter().map(|k| k.0)));
        }
        let _sealed = must_ok(blaze_tier::record::seal(out));
        let work = plan.work();
        assert_eq!(work.insts_scanned, must_ok(u64::try_from(view.len() - view.block(entry).len())));
        work.blocks_visited + work.edges_traversed + work.insts_scanned + work.walk_steps
    }

    #[test]
    fn osr_sequential_fixed_width_scales_linearly_and_seals() {
        let small = f64::from(must_ok(u32::try_from(sequential_osr_work(10, false))));
        let large = f64::from(must_ok(u32::try_from(sequential_osr_work(100, false))));
        let exponent = (large / small).ln() / 10.0_f64.ln();
        assert!(exponent <= 1.15, "OSR work exponent {exponent}");
    }

    #[test]
    fn osr_dynamic_frames_suppress_all_sequential_headers() {
        sequential_osr_work(2, true);
    }

    /// Regression for `misel mra: UndefinedVReg` and `mverify: InvalidTerminatorPlacement` under
    /// fast-mode OSR (`fast_mode: true, CallMode::GotSlot`):
    /// 1. An `Op::Icmp` whose LIR uses are all fusible `Br`/`Select` (so `match_patterns` would
    ///    mark `CMP_ALL_FUSED`) AND that is live across an OSR loop header must still materialize
    ///    its result `VReg` before `emit_store_osr_cell` stores it.
    /// 2. A folded ALU/address op (`Op::Shl` / `Op::Add`) live across an OSR header must never
    ///    leave itself or its children `SKIP`ped.
    /// 3. An `Op::Invoke` returning a scalar value live across an OSR header must emit its OSR
    ///    cell store BEFORE the terminating `B normal_blk` (never after the terminator).
    #[test]
    fn misel_osr_fused_cmp_folded_alu_and_invoke_live_values_pass_mverify_and_mra() {
        use blaze_lir::builder::{Builder, Full, Param, Variadic};
        use blaze_lir::func::{Conv, RefKind};
        use blaze_lir::{BlockKind, Flags, IntCond, Op, Ty, verify};
        use blaze_tier::{Named, Names, Outside, RoutinePlaces};

        struct CalleeNames;
        impl Names for CalleeNames {
            fn name(&self, of: Outside) -> Option<Named<'_>> {
                match of {
                    Outside::Func(0) => Some(Named::C("test_osr_callee")),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_)
                    | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let fn_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(fn_sig);
        let callee = b.reference(RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        let outer_hdr = b.create_block(BlockKind::Normal);
        let after_invoke = b.create_block(BlockKind::Normal);
        let inner_hdr = b.create_block(BlockKind::Normal);
        let inner_body = b.create_block(BlockKind::Normal);
        let outer_latch = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        let cleanup = b.create_block(BlockKind::Cleanup);

        // Entry: invoke a callee whose return value `inv_val` is live across both loops,
        // compute a fused-candidate `Icmp` used by `Br` AND `Select` inside the loop, and
        // compute a shifted ALU expression live into the loop.
        b.begin(entry);
        let n = b.param(Ty::I64);
        let seed = b.param(Ty::I64);
        let inv_val = b.invoke(Flags::NONE, callee, callee_sig, &[seed], after_invoke, cleanup);

        b.begin(after_invoke);
        let k0 = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        let k2 = b.iconst(Ty::I64, 2);
        let sh = b.binary(Op::Shl, Flags::NONE, inv_val, k2);
        let base_acc = b.binary(Op::Add, Flags::NONE, sh, seed);
        let init_cmp = b.icmp(IntCond::Eq, n, k1);
        b.br(Flags::NONE, init_cmp, (outer_hdr, &[k0, base_acc]), (exit, &[base_acc]));

        // Outer loop enclosing an inner loop; `outer_cmp` is used only by `Br` in `outer_hdr`,
        // exercising both enclosing-block same-block cmp (`def_b == b`) and cross-loop `init_cmp`.
        b.begin(outer_hdr);
        let oi = b.param(Ty::I64);
        let oacc = b.param(Ty::I64);
        let outer_cmp = b.icmp(IntCond::Ult, oi, n);
        b.br(Flags::NONE, outer_cmp, (inner_hdr, &[k0, oacc]), (exit, &[oacc]));

        b.begin(inner_hdr);
        let ii = b.param(Ty::I64);
        let iacc = b.param(Ty::I64);
        let inner_cmp = b.icmp(IntCond::Ult, ii, n);
        b.br(Flags::NONE, inner_cmp, (inner_body, &[]), (outer_latch, &[iacc]));

        b.begin(inner_body);
        // Uses `init_cmp` (a `Select` consumer — same fusible kind as `Br`), `inv_val`, and `sh`.
        let step = b.select(Flags::NONE, init_cmp, inv_val, sh);
        let next_iacc = b.binary(Op::Add, Flags::NONE, iacc, step);
        let next_ii = b.binary(Op::Add, Flags::NONE, ii, k1);
        b.jump((inner_hdr, &[next_ii, next_iacc]));

        b.begin(outer_latch);
        let latch_acc = b.param(Ty::I64);
        let next_oi = b.binary(Op::Add, Flags::NONE, oi, k1);
        b.jump((outer_hdr, &[next_oi, latch_acc]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        b.begin(cleanup);
        let exc = b.param(Ty::PTR);
        b.resume(exc);

        let func = must_ok_msg(b.finish_checked(), "osr regression LIR builds");
        let verified = must_ok_msg(verify(func.view()), "osr regression LIR verifies");

        let mut jit_fast = default_opts();
        jit_fast.fast_mode = true;
        jit_fast.call_mode = CallMode::GotSlot;
        let (emitted, _, stats) =
            must_ok_msg(super::emit_mfunc_ssa_a64_with_verify(verified, &CalleeNames, jit_fast, true, alloc), "fast-mode OSR with fused cmp + folded ALU + invoke must pass mverify and mra");
        assert!(stats.fast_path_hit);
        assert!(!emitted.loops.is_empty(), "must emit OSR loop headers");
        assert!(!emitted.polls.is_empty(), "must emit OSR back-edge polls");
        let sealed = must_ok_msg(blaze_tier::record::seal(emitted), "OSR regression record must seal");
        let mut bytes = Vec::new_in(alloc);
        blaze_tier::record::encode(&sealed, &mut bytes);
        let view = must_ok_msg(blaze_tier::record::read(&bytes), "encoded OSR regression record must read");
        assert!(view.polls() >= 2);
    }

    /// Targeted regression specifically reproducing `MRaError::UndefinedVReg` on a release-mode
    /// (`verify_intermediate = false`) fast-mode OSR function where an `Op::Icmp` is marked
    /// `SelInstFlags::CMP_ALL_FUSED` by `match_patterns` (all LIR uses are `Br`) yet selected as
    /// OSR-live by `plan_osr_loops` (both enclosing-block `Icmp` and cross-loop `Icmp` + `Select`).
    #[test]
    fn misel_osr_fused_icmp_does_not_fail_undefined_vreg() {
        use blaze_lir::builder::{Builder, Full, Param, Variadic};
        use blaze_lir::func::Conv;
        use blaze_lir::{BlockKind, Flags, IntCond, Op, Ty, verify};

        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let fn_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(fn_sig);

        let entry = b.create_block(BlockKind::Normal);
        let outer_hdr = b.create_block(BlockKind::Normal);
        let inner_hdr = b.create_block(BlockKind::Normal);
        let inner_body = b.create_block(BlockKind::Normal);
        let outer_latch = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let seed = b.param(Ty::I64);
        let k0 = b.iconst(Ty::I64, 0);
        let k1 = b.iconst(Ty::I64, 1);
        b.jump((outer_hdr, &[k0, seed]));

        b.begin(outer_hdr);
        let oi = b.param(Ty::I64);
        let oacc = b.param(Ty::I64);
        // Same-block `Icmp` used solely by `Br` in an enclosing outer loop header (`CMP_ALL_FUSED`).
        let outer_cmp = b.icmp(IntCond::Ult, oi, n);
        b.br(Flags::NONE, outer_cmp, (inner_hdr, &[k0, oacc]), (exit, &[oacc]));

        b.begin(inner_hdr);
        let ii = b.param(Ty::I64);
        let iacc = b.param(Ty::I64);
        let inner_cmp = b.icmp(IntCond::Ult, ii, n);
        b.br(Flags::NONE, inner_cmp, (inner_body, &[]), (outer_latch, &[iacc]));

        b.begin(inner_body);
        let next_iacc = b.binary(Op::Add, Flags::NONE, iacc, ii);
        let next_ii = b.binary(Op::Add, Flags::NONE, ii, k1);
        b.jump((inner_hdr, &[next_ii, next_iacc]));

        b.begin(outer_latch);
        let latch_acc = b.param(Ty::I64);
        let next_oi = b.binary(Op::Add, Flags::NONE, oi, k1);
        b.jump((outer_hdr, &[next_oi, latch_acc]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let func = must_ok_msg(b.finish_checked(), "nested OSR LIR builds");
        let verified = must_ok_msg(verify(func.view()), "nested OSR LIR verifies");

        let mut jit_fast = default_opts();
        jit_fast.fast_mode = true;
        jit_fast.call_mode = CallMode::GotSlot;
        let (emitted, _, stats) =
            must_ok_msg(super::emit_mfunc_ssa_a64_with_verify(verified, &NoNames, jit_fast, false, alloc), "fast-mode OSR nested loop with fused Icmp must not fail UndefinedVReg");
        assert!(stats.fast_path_hit);
        assert_eq!(emitted.loops.len(), 2);
        assert_eq!(emitted.polls.len(), 2);
    }

    #[derive(Clone, Copy, Debug)]
    enum LongOp {
        MulNarrow,
        Mul { high: bool },
        Pair,
        Dot,
    }

    fn widening_shuffle(
        b: &mut Builder<Alloc<'static>, Full>,
        input: blaze_lir::Value,
        wide: Ty,
        ext: Op,
        start: u32,
        stride: u32,
    ) -> blaze_lir::Value {
        let narrow = must_some_msg(Ty::vector(b.ty(input).elem(), wide.lanes()), "half vector");
        let mut mask = [0u32; 8];
        let lanes = must_ok(usize::try_from(wide.lanes()));
        for i in 0..wide.lanes() {
            mask[must_ok(usize::try_from(i))] = start + i * stride;
        }
        let half = b.shuffle(narrow, input, input, &mask[..lanes]);
        b.convert(ext, Flags::NONE, wide, half)
    }

    fn check_neon_long(op: LongOp, size: u32, signed: bool, accumulate: bool) {
        let alloc = test_alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let vector = |sz: u32| {
            let elem = [Scalar::I8, Scalar::I16, Scalar::I32, Scalar::I64][must_ok(usize::try_from(sz))];
            must_some(Ty::vector(elem, 16 >> sz))
        };
        let ext = if signed { Op::Sext } else { Op::Zext };
        let wide = vector(size + 1);
        let narrow_load = matches!(op, LongOp::MulNarrow);
        let input_ty = if narrow_load {
            must_some(Ty::vector(vector(size).elem(), wide.lanes()))
        } else {
            vector(size)
        };
        // Gaps keep each input in a distinct LDR even with load pairing enabled.
        let a = b.load(input_ty, Flags::NONE, src, 0, MemAttrs::aligned(4));
        let pair = |b: &mut Builder<Alloc<'static>, Full>, v, ty| {
            let even = widening_shuffle(b, v, ty, ext, 0, 2);
            let odd = widening_shuffle(b, v, ty, ext, 1, 2);
            b.binary(Op::Add, Flags::NONE, even, odd)
        };
        let high = matches!(op, LongOp::Mul { high: true });
        let result = match op {
            LongOp::MulNarrow => {
                let rhs = b.load(input_ty, Flags::NONE, src, 32, MemAttrs::aligned(4));
                let x = b.convert(ext, Flags::NONE, wide, a);
                let y = b.convert(ext, Flags::NONE, wide, rhs);
                b.binary(Op::Mul, Flags::NONE, x, y)
            }
            LongOp::Mul { high } => {
                let rhs = b.load(vector(size), Flags::NONE, src, 32, MemAttrs::aligned(4));
                let start = if high { wide.lanes() } else { 0 };
                let x = widening_shuffle(&mut b, a, wide, ext, start, 1);
                let y = widening_shuffle(&mut b, rhs, wide, ext, start, 1);
                b.binary(Op::Mul, Flags::NONE, x, y)
            }
            LongOp::Pair => pair(&mut b, a, wide),
            LongOp::Dot => {
                let halves = pair(&mut b, a, wide);
                pair(&mut b, halves, vector(2))
            }
        };
        let out_ty = b.ty(result);
        let sum = if accumulate {
            let acc = b.load(out_ty, Flags::NONE, src, 64, MemAttrs::aligned(4));
            b.binary(Op::Add, Flags::NONE, acc, result)
        } else {
            result
        };
        b.store(Flags::NONE, sum, dst, 0, MemAttrs::aligned(4));
        b.ret(&[]);
        let func = must_ok_msg(b.finish_checked(), "build widening LIR");
        let verified = must_ok_msg(verify(func.view()), "verify widening LIR");
        let mut opts = default_opts();
        if matches!(op, LongOp::Dot) {
            let (plain, _, _) = must_ok_msg(super::emit_mfunc_ssa_a64_with_verify(verified, &NoNames, opts, true, alloc), "pairwise reduction on baseline NEON");
            for ch in plain.code.chunks_exact(4) {
                let word = u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]);
                assert_ne!(word & 0xdfe0_fc00, 0x4e80_9400, "dot without DOTPROD");
            }
            opts.machine.features |= Machine::DOTPROD;
        }
        let (em, _, _) = must_ok_msg(super::emit_mfunc_ssa_a64_with_verify(verified, &NoNames, opts, true, alloc), "select, allocate and encode widening LIR");
        // Recover the allocated registers independently from the input loads and output
        // store. Compare the complete instruction including all operand fields.
        let words = || em.code.chunks_exact(4).map(|ch| u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]));
        let reg = |mask: u32, base: u32| {
            words().find(|w| w & mask == base).unwrap_or_else(|| panic!("missing {base:08x} for {op:?}")) & 31
        };
        let rn = reg(0xffff_fc00, if narrow_load { 0xfd40_0000 } else { 0x3dc0_0000 });
        let rd = reg(0xffff_fc00, 0x3d80_0000);
        let base = match op {
            LongOp::MulNarrow | LongOp::Mul { .. } => {
                let rm = reg(0xffff_fc00, if narrow_load { 0xfd40_1000 } else { 0x3dc0_0800 });
                let mul = if accumulate { 0x0e20_8000 } else { 0x0e20_c000 };
                mul | (u32::from(high) << 30) | (rm << 16)
            }
            LongOp::Pair => if accumulate { 0x4e20_6800 } else { 0x4e20_2800 },
            LongOp::Dot => {
                let ones = reg(0xffff_ffe0, 0x4f00_e420);
                0x4e80_9400 | (ones << 16)
            }
        };
        let expected = base | (u32::from(!signed) << 29) | (size << 22) | (rn << 5) | rd;
        assert_eq!(words().filter(|&w| w == expected).count(), 1, "{op:?} expected {expected:08x}");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let input = [0xf381_027a_a941_f604_89ab_cdef_0123_4567u128, 0,
                         0x1234_5678_fedc_ba98_9753_12fd_6498_00fa, 0, u128::MAX - 3];
            let mut output = 0u128;
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&em.code, 0), "NEON exec map");
            // SAFETY: The verified C leaf reads Q registers at offsets 0, 32, 64
            // within input and stores one Q register into the aligned output.
            let run: extern "C" fn(*const u128, *mut u128) = unsafe { exec.as_fn() };
            run(input.as_ptr(), &mut output);
            let bits = 8u32 << size;
            let out_bits = out_ty.lane().bits(64);
            let out_mask = (1u128 << out_bits) - 1;
            let lane = |x: u128, i: u32| {
                let raw = (x >> (i * bits)) & ((1u128 << bits) - 1);
                let sign = if signed { 1u128 << (bits - 1) } else { 0 };
                (raw ^ sign).wrapping_sub(sign)
            };
            for i in 0..out_ty.lanes() {
                let x = |j| lane(input[0], j);
                let value = match op {
                    LongOp::MulNarrow | LongOp::Mul { .. } => {
                        let j = if high { i + out_ty.lanes() } else { i };
                        x(j).wrapping_mul(lane(input[2], j))
                    }
                    LongOp::Pair => x(2 * i).wrapping_add(x(2 * i + 1)),
                    LongOp::Dot => (0..4).fold(0u128, |s, j| s.wrapping_add(x(4 * i + j))),
                };
                let bias = if accumulate { input[4] >> (i * out_bits) } else { 0 };
                assert_eq!((output >> (i * out_bits)) & out_mask, value.wrapping_add(bias) & out_mask);
            }
        }
    }

    #[test]
    fn misel_neon_long_multiply_and_pairwise_accumulate() {
        for size in 0..=2 {
            for signed in [false, true] {
                for accumulate in [false, true] {
                    for op in [LongOp::MulNarrow, LongOp::Mul { high: false }, LongOp::Mul { high: true }, LongOp::Pair] {
                        check_neon_long(op, size, signed, accumulate);
                    }
                }
            }
        }
    }

    #[test]
    fn misel_neon_dot_reduction_requires_dotprod() {
        for signed in [false, true] {
            check_neon_long(LongOp::Dot, 0, signed, true);
        }
    }
}
