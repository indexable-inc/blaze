//! Functional Deforestation / Stream-Fused Zero-MIR AArch64 Backend (`tpde_a64`).
//!
//! Instead of duplicating LIR -> AArch64 instruction selection (Rule 30: one concept, one home),
//! this module defines the streaming MIR deforestation seam ([`MInstSink`], Rule 78:
//! `strategy-is-a-type-parameter`) so a single canonical selector (`misel`) can target either:
//!
//! - **Opt tier ([`MFuncSink`])**: materializes the flat SoA [`MFunc`] for `mopt` / `msched` /
//!   `mra` / `mencode`.
//! - **Fast / Tier-0 ([`DirectEncodeSink`])**: deforests MIR completely by fusing O(1) local
//!   greedy register allocation + direct AArch64 `u32` word encoding straight into [`Emitted`]
//!   with **zero `MFunc` heap/SoA allocation**, guided by Pass 1's linear [`TpdeLivenessPlan`].
//!
//! ## Two-Pass Architecture
//!
//! 1. **Pass 1 ([`TpdeLivenessPlan`])**:
//!    - Builds [`CfgAnalysis`] + natural loop analysis and produces a loop-contiguous Reverse
//!      Post-Order (`rpo_order`) keeping natural loop bodies contiguous.
//!    - Computes Kohn-style linear-time coarse liveness (`[first_rpo, last_rpo]` + back-edge
//!      loop interval extension + exact reachable use counts).
//!    - Identifies innermost-loop block parameters (φs) and cross-block loop-invariant values and
//!      pins up to 4 of them to callee-saved GPRs (`X19..=X22`) for the entire function, saving
//!      and restoring only the used pairs in the standard ARM64 frame record (`Frame`).
//! 2. **Pass 2 ([`DirectEncodeSink`])**:
//!    - Consumes streamed [`MOp`] instructions block by block in RPO order through [`MInstSink`].
//!    - Keeps pinned loop φs in `X19..=X22` across branches, back-edges, and calls with zero
//!      spills; allocates non-pinned `VReg`s greedily over 15 caller-saved GPRs (`X9..=X14`,
//!      `X8`, `X0..=X7`) while reserving `X15` (cycle-break), `X16` (far SP / scratch), and
//!      `X17` (mem-to-mem temp) and never touching `X18`.
//!    - Spills dirty non-pinned live-out values to canonical 8-byte stack slots at branches,
//!      block boundaries, and calls so zero cross-block register-state tracking is needed.
//!    - Resolves `emit_parallel_copy` cycle-safely via `X15`, records `MNoteKind::Reloc` at exact
//!      emitted byte offsets, patches forward/backward `B` / `B.cond` / `CBZ` / `CBNZ` / `TBZ` /
//!      `TBNZ` displacements in one linear fixup pass, and seals into canonical `bzcode10` via
//!      [`blaze_tier::record::seal`].

use core::convert::Infallible;

use blaze_code::record::Target;
use blaze_code::unwind::Frame;
use blaze_lir::cfg::CfgAnalysis;
use blaze_lir::func::{Conv, NONE, ParamKind, RefKind, SigId, SigRec};
use blaze_lir::{Block, BlockKind, Flags, Op, Ty, View};
use blaze_own::Alloc;

use crate::{ScratchVecGuard, guard_scratch, scratch_vec};
use crate::scalar::{align_u32, ceil_usize, to_idx, trunc_u32, u32_of};
use blaze_own::cap;
use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, Sealed, declare, seal};
use blaze_tier::{Arch, Machine, Os, TierError, TierName};

use crate::enc::{self, FP, Field, LR, Reg, SP, Size, X15, X16, ZR};
use crate::opt::mfunc::{
    AddrMode, LogicalKind, MBlock, MCond, MExt, MFunc, MFuncOpts, MInst, MInstFlags, MNoteKind,
    MOp, MReg, MShift, MemSize, PReg, ShiftKind, VReg, VRegClass,
};

/// Dedicated secondary value scratch register (`X17`, `IP1`).
const VAL_TMP: Reg = 17;
/// Dedicated cycle-break scratch register for parallel copies (`X15`, outside [`ALLOC_POOL`]).
const CYCLE_TMP: Reg = X15;
/// Dedicated far-SP addressing scratch register (`X16`, `IP0`).
const FAR_TMP: Reg = X16;

const INVALID_SLOT: TierError = TierError::Refused {
    tier: TierName::Fast, inst: None, what: "TPDE register or parallel-copy slot outside its table",
};
/// Sentinel for "no register assigned".
const NONE_REG: u8 = u8::MAX;

/// Exclusive bound for a frame address built from shifted and unshifted imm12 fields.
const FRAME_LIMIT: u32 = 1 << 24;

/// Bound scratch space. LIR length cannot prove branch reach (one switch can have
/// many edges). The final fixup pass checks each actual displacement before publication.
const TPDE_MAX_INSTS: usize = 16_384;

/// Returns `true` iff `ty` is a scalar integer or pointer (`<= 64` bits) handled natively by
/// [`DirectEncodeSink`] without FP/SIMD registers or `I128` pairs.
#[inline]
const fn is_tpde_scalar_ty(ty: Ty) -> bool {
    matches!(ty, Ty::I1 | Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR)
}

/// Validates a function or call signature for the zero-`MFunc` TPDE streaming subset:
/// X0..X7 carry values. A leading indirect result pointer occupies X8 independently.
fn sig_supports_tpde(view: View<'_>, sig_id: SigId) -> bool {
    let Some(sig) = view.try_sig(sig_id) else {
        return false;
    };
    let carry = sig.is_blaze_result();
    if (Conv::from_byte(sig.conv) != Some(Conv::C) && !carry) || (sig.bits & SigRec::VARIADIC) != 0 {
        return false;
    }
    let sret = sig.params.first().is_some_and(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Sret));
    if sig.params.len() > 8 + usize::from(sret)
        || sig.rets.len() > 1 + usize::from(carry)
        || (sret && !sig.rets.is_empty())
    {
        return false;
    }
    for (i, p) in sig.params.iter().enumerate() {
        if i == 0 && sret {
            if Ty(p.ty) != Ty::PTR {
                return false;
            }
        } else if ParamKind::from_byte(p.kind) != Some(ParamKind::Value) || !is_tpde_scalar_ty(Ty(p.ty)) {
            return false;
        }
    }
    for r in sig.rets {
        if ParamKind::from_byte(r.kind) != Some(ParamKind::Value) || !is_tpde_scalar_ty(Ty(r.ty)) {
            return false;
        }
    }
    true
}

/// Explicit up-front eligibility predicate for the zero-`MFunc` TPDE stream-fused AArch64 path
/// (`misel::emit_tpde_stream_a64` -> [`DirectEncodeSink`]).
///
/// Verified scalar LIR only. Machine options, symbol resolution and final encoded
/// displacements are checked separately by the caller and the sink.
pub fn supports_tpde_stream(view: View<'_>) -> bool {
    if view.head.ptr_bits != 64 || view.blocks() == 0 || view.len() > TPDE_MAX_INSTS
        || view.head.attrs & blaze_lir::func::FnAttrs::NAKED != 0
    {
        return false;
    }
    let fn_sig_id = SigId(view.head.sig);
    if !sig_supports_tpde(view, fn_sig_id) {
        return false;
    }
    let fn_sig = view.sig(fn_sig_id);

    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            return false;
        };
        if !matches!(view.block_kind(Block(b_u32)), BlockKind::Normal | BlockKind::Cold) {
            return false;
        }
    }

    let mut stack_cursor: u32 = 0;
    for slot in view.slots {
        if slot.align > 4 {
            return false;
        }
        let align = 1u32 << u32::from(slot.align);
        let mask = align - 1;
        let Some(aligned) = stack_cursor.checked_add(mask).map(|v| v & !mask) else {
            return false;
        };
        let Some(end) = aligned.checked_add(slot.size) else {
            return false;
        };
        if end >= FRAME_LIMIT {
            return false;
        }
        stack_cursor = end;
    }

    let mut uses_local_data = false;
    for inst in 0..view.len() {
        let op = view.op(inst);
        let Some(&ty) = view.tys.get(inst) else { return false };
        let res_ty = Ty(ty);
        // Calls are checked against their signatures below. Only BlazeResult
        // can produce a pair in this subset.
        let pair = matches!(op, Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
            | Op::Call | Op::CallIndirect);
        if !pair && !res_ty.is_none() && !is_tpde_scalar_ty(res_ty) {
            return false;
        }
        let flags = view.flags(inst);
        let honoured = if matches!(op, Op::Load | Op::Store) { Flags::VOLATILE.0 } else { 0 };
        if op.info().flags.meanings_only(flags).0 & !honoured != 0 {
            return false;
        }
        let mut o = view.operands(inst);
        match op {
            Op::Param
            | Op::Null
            | Op::Uninit
            | Op::Freeze
            | Op::Assume
            | Op::SlotLive
            | Op::SlotDead
            | Op::SlotAddr
            | Op::PtrAdd
            | Op::PtrAddr
            | Op::Expose
            | Op::FromExposed
            | Op::PtrWithAddr
            | Op::Jump
            | Op::Br
            | Op::Switch
            | Op::Unreachable => {}

            Op::Trap => {
                if o.imm() >= crate::pass::BRK_DIV_ZERO {
                    return false;
                }
            }
            Op::FuncAddr | Op::DataAddr => {
                let Some(reference) = view.refs.get(o.reference().index()) else {
                    return false;
                };
                let kind = RefKind::from_word(reference.kind);
                if op == Op::FuncAddr {
                    if kind != Some(RefKind::Func) {
                        return false;
                    }
                } else if kind == Some(RefKind::Data) {
                    if to_idx(reference.place) >= view.datas.len() {
                        return false;
                    }
                    uses_local_data = true;
                } else if !matches!(kind, Some(RefKind::Static | RefKind::Vtable)) {
                    return false;
                }
            }
            Op::Memcpy | Op::Memmove | Op::Memset => {
                o.value();
                o.value();
                if crate::opt::misel::tpde_bulk_len(&view, o.value()).is_none() {
                    return false;
                }
            }

            Op::Iconst => {
                if !is_tpde_scalar_ty(res_ty) || res_ty == Ty::PTR {
                    return false;
                }
            }
            Op::IconstWide => {
                if res_ty != Ty::I64 {
                    return false;
                }
            }
            Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow => {
                if !matches!(view.ty(o.value()), Ty::I32 | Ty::I64) {
                    return false;
                }
            }
            Op::Project => {
                let source = view.op(o.value().index());
                if !matches!(source, Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
                    | Op::Call | Op::CallIndirect) {
                    return false;
                }
            }

            Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Umulhi
            | Op::Smulhi
            | Op::Udiv
            | Op::Sdiv
            | Op::Urem
            | Op::Srem
            | Op::Neg
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Not
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Rotl
            | Op::Rotr
            | Op::Clz
            | Op::Ctz
            | Op::Popcnt
            | Op::Bswap
            | Op::Bitrev
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
            | Op::UaddSat
            | Op::UsubSat
            | Op::SaddSat
            | Op::SsubSat => {
                if !is_tpde_scalar_ty(res_ty) || res_ty == Ty::PTR {
                    return false;
                }
            }

            Op::Icmp => {
                let _cond = o.int_cond();
                let a = o.value();
                if res_ty != Ty::I1 || !is_tpde_scalar_ty(view.ty(a)) {
                    return false;
                }
            }
            Op::Select => {
                let cond = o.value();
                if view.ty(cond) != Ty::I1 || !is_tpde_scalar_ty(res_ty) {
                    return false;
                }
            }
            // Verification establishes the width relation. The streaming selector
            // keeps narrow GPR values zero-extended, so Zext and Bitcast are moves.
            // An FP value would need an allocated register across uses, unlike
            // Popcnt's instruction-local V30. Leave those functions to full isel.
            Op::Zext | Op::Sext | Op::Trunc | Op::Bitcast => {
                let src = view.ty(o.value());
                if !is_tpde_scalar_ty(src) || !src.is_int() || !res_ty.is_int() {
                    return false;
                }
            }
            Op::Load => {
                if !is_tpde_scalar_ty(res_ty) {
                    return false;
                }
            }
            Op::Store => {
                let val = o.value();
                if !is_tpde_scalar_ty(view.ty(val)) {
                    return false;
                }
            }
            Op::Return => {
                if o.values().len() != fn_sig.rets.len() {
                    return false;
                }
            }
            Op::Call => {
                let callee_ref = o.reference();
                let sig_id = o.sig();
                let args = o.values();
                let Some(ref_rec) = view.refs.get(callee_ref.index()).copied() else {
                    return false;
                };
                if RefKind::from_word(ref_rec.kind) != Some(RefKind::Func)
                    || !sig_supports_tpde(view, sig_id)
                    || args.len() != view.sig(sig_id).params.len()
                {
                    return false;
                }
            }
            Op::CallIndirect => {
                let callee = o.value();
                let sig_id = o.sig();
                let args = o.values();
                if view.ty(callee) != Ty::PTR
                    || !sig_supports_tpde(view, sig_id)
                    || args.len() != view.sig(sig_id).params.len()
                {
                    return false;
                }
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
            | Op::MaskedLoad | Op::MaskedStore | Op::Memcmp | Op::Nearest
            | Op::RayQuery | Op::ReduceAdd | Op::ReduceAnd | Op::ReduceFadd | Op::ReduceFmax
            | Op::ReduceFmin | Op::ReduceFmul | Op::ReduceMul | Op::ReduceOr
            | Op::ReduceSmax | Op::ReduceSmin | Op::ReduceUmax | Op::ReduceUmin
            | Op::ReduceXor | Op::Resume | Op::ReturnAddress
            | Op::Scatter | Op::Shuffle | Op::SitoFp | Op::SmulOverflow | Op::Splat
            | Op::Sqrt | Op::StackPointer | Op::StackRestore
            | Op::StackSave | Op::SubgroupOp | Op::Suspend | Op::Swizzle
            | Op::TailCall | Op::TailCallIndirect | Op::TargetIntrinsic | Op::TexSample
            | Op::TlsAddr | Op::UitoFp | Op::UmulOverflow | Op::Vconst => return false,
        }
    }
    // A data address can reach other rows through relocations, including cycles.
    // Check the function's metadata once, without walking a graph per address.
    // Verification already guarantees reference indexes and pointer byte ranges.
    !uses_local_data || (
        view.datas.iter().all(|row| row.align <= u32::from(blaze_code::record::MOST_PART_ALIGN))
        && view.data_relocs.iter().all(|reloc| {
            reloc.offset % 8 == 0
                && view.refs.get(to_idx(reloc.target)).is_some_and(|r| RefKind::from_word(r.kind) != Some(RefKind::Tls))
        })
    )
}

/// Local greedy allocator's 15 caller-saved GPRs (scratch first, then arg registers).
/// `X15`, `X16`, `X17` are reserved scratch; `X18` is platform-reserved; `X19..=X22` are pinned.
const ALLOC_POOL: [u8; 15] = [9, 10, 11, 12, 13, 14, 8, 0, 1, 2, 3, 4, 5, 6, 7];

/// Up to 4 callee-saved GPRs reserved for pinning innermost-loop φs and loop invariants.
/// Keep X23..=X27 available to the SFI hostcall, bounds, base and fuel ABI.
const PIN_POOL: [u8; 4] = [19, 20, 21, 22];

#[inline]
fn shift_bits(shift: Option<MShift>) -> u32 {
    match shift {
        Some(sh) => (sh.kind_bits() << 22) | (u32::from(sh.amount()) << 10),
        None => 0,
    }
}

#[inline]
const fn pool_gpr(p: PReg) -> Option<u8> {
    if let PReg::Gpr(r @ 0..=14) = p {
        Some(r)
    } else {
        None
    }
}

fn pair_offset(off: i16, size: MemSize, post_idx: bool, pre_idx: bool) -> Result<i32, TierError> {
    let bytes = 1i32 << size.scale_shift();
    let off = i32::from(off);
    if (pre_idx && post_idx) || off % bytes != 0 || !(-64..=63).contains(&(off / bytes)) {
        return Err(TierError::Refused {
            tier: TierName::Fast, inst: None, what: "invalid TPDE pair offset or writeback mode",
        });
    }
    Ok(off)
}

/// Sets ARM64 `LDP`/`STP` addressing mode bits `24:23` (`01` post-index, `10` offset, `11` pre-index).
#[inline]
const fn set_pair_mode(word: u32, post_idx: bool, pre_idx: bool) -> u32 {
    if post_idx {
        (word & !(0b11u32 << 23)) | (0b01u32 << 23)
    } else if pre_idx {
        (word & !(0b11u32 << 23)) | (0b11u32 << 23)
    } else {
        word
    }
}

// -----------------------------------------------------------------------------
// 1. Streaming MIR Deforestation Trait (`MInstSink`) + Opt-Tier `MFuncSink`
// -----------------------------------------------------------------------------

/// Streaming AArch64 machine-instruction sink (Rule 78 `strategy-is-a-type-parameter`).
///
/// Decouples instruction selection from MIR materialization:
/// - [`MFuncSink`] materializes SoA [`MFunc`] for the optimizing pipeline (`mopt`/`msched`/`mra`).
/// - [`DirectEncodeSink`] deforests MIR into O(1) greedy local RA + direct AArch64 `u32` words
///   straight inside [`Emitted`] with zero `MFunc` allocation.
pub trait MInstSink<'a> {
    type Output;
    type Error;

    /// Allocates a fresh SSA virtual register of `class`.
    fn alloc_vreg(&mut self, class: VRegClass) -> VReg;

    /// Allocates a fresh short-lived temporary SSA `VReg` with a known exact use count `uses`.
    /// Streaming sinks (such as [`DirectEncodeSink`]) use `uses` to reclaim the temporary's
    /// physical register immediately on its last read without spilling at block boundaries.
    #[inline]
    fn alloc_temp_vreg(&mut self, class: VRegClass, _uses: u32) -> VReg {
        self.alloc_vreg(class)
    }

    /// Declares `extra` additional machine-instruction reads of `reg` within a multi-`MOp`
    /// lowering of one LIR instruction so streaming sinks do not prematurely drop `reg` after
    /// the first read.
    #[inline]
    fn note_extra_uses(&mut self, _reg: MReg, _extra: u32) {}

    /// Marks the most recently emitted instruction as defining SSA virtual flag `vflag`.
    /// Streaming sinks without flag-reordering passes inherit this no-op.
    #[inline]
    fn set_vflag_def(&mut self, _vflag: u32) {}

    /// Marks the most recently emitted instruction as consuming SSA virtual flag `vflag`.
    /// Streaming sinks without flag-reordering passes inherit this no-op.
    #[inline]
    fn set_vflag_use(&mut self, _vflag: u32) {}

    /// Declares a basic block handle before or during RPO streaming.
    fn new_block(&mut self, align16: bool) -> MBlock;

    /// Begins streaming instructions into `block` in RPO emission order.
    fn begin_block(&mut self, block: MBlock, align16: bool) -> Result<(), Self::Error>;

    /// Ends the currently open basic block.
    fn end_block(&mut self) -> Result<(), Self::Error>;

    /// Streams one typed AArch64 [`MOp`] with attribute flags and optional side-band notes.
    fn emit_inst(
        &mut self,
        op: MOp,
        flags: MInstFlags,
        notes: &[MNoteKind],
    ) -> Result<(), Self::Error>;

    /// Streams a simultaneous SSA parallel copy (`dst <- src` for each pair).
    fn emit_parallel_copy(
        &mut self,
        pairs: &[(MReg, MReg)],
        flags: MInstFlags,
    ) -> Result<(), Self::Error>;

    /// Finalizes the instruction stream and returns the sink's output.
    fn finish(self) -> Result<Self::Output, Self::Error>;
}

/// Optimizing-tier [`MInstSink`] implementation materializing streamed instructions into a flat
/// SoA [`MFunc`] for `mopt` / `msched` / `mra` / `mencode`.
pub struct MFuncSink<'a> {
    func: MFunc<'a>,
    cur_block: Option<MBlock>,
    last_inst: Option<MInst>,
}

impl<'a> MFuncSink<'a> {
    /// Creates a new [`MFuncSink`] backed by `opts.alloc`.
    #[inline]
    pub fn new(opts: MFuncOpts<'a>) -> Self {
        Self { func: MFunc::new(opts), cur_block: None, last_inst: None }
    }

    /// Creates a pre-sized [`MFuncSink`] backed by `opts.alloc` to avoid interleaved bump
    /// doubling on `MFunc`'s 5 lockstep instruction columns.
    #[inline]
    pub fn with_capacity(
        opts: MFuncOpts<'a>,
        inst_cap: usize,
        block_cap: usize,
        note_cap: usize,
    ) -> Self {
        Self {
            func: MFunc::with_capacity(opts, inst_cap, block_cap, note_cap),
            cur_block: None,
            last_inst: None,
        }
    }

    /// Borrows the underlying [`MFunc`] being materialized.
    #[inline]
    pub fn func(&self) -> &MFunc<'a> {
        &self.func
    }

    /// Mutably borrows the underlying [`MFunc`] being materialized.
    #[inline]
    pub fn func_mut(&mut self) -> &mut MFunc<'a> {
        &mut self.func
    }

    #[inline]
    fn with_sink<T>(&mut self, mut emit: impl FnMut(&mut MFuncRefSink<'_, 'a>) -> T) -> T {
        let mut sink = MFuncRefSink {
            func: &mut self.func,
            cur_block: self.cur_block,
            last_inst: self.last_inst,
        };
        let result = emit(&mut sink);
        self.cur_block = sink.cur_block;
        self.last_inst = sink.last_inst;
        result
    }
}

impl<'a> MInstSink<'a> for MFuncSink<'a> {
    type Output = MFunc<'a>;
    type Error = Infallible;

    #[inline]
    fn alloc_vreg(&mut self, class: VRegClass) -> VReg {
        self.with_sink(|sink| sink.alloc_vreg(class))
    }

    #[inline]
    fn new_block(&mut self, align16: bool) -> MBlock {
        self.with_sink(|sink| sink.new_block(align16))
    }

    #[inline]
    fn begin_block(&mut self, block: MBlock, align16: bool) -> Result<(), Self::Error> {
        self.with_sink(|sink| sink.begin_block(block, align16))
    }

    #[inline]
    fn end_block(&mut self) -> Result<(), Self::Error> {
        self.with_sink(|sink| sink.end_block())
    }

    #[inline]
    fn set_vflag_def(&mut self, vflag: u32) {
        self.with_sink(|sink| sink.set_vflag_def(vflag));
    }

    #[inline]
    fn set_vflag_use(&mut self, vflag: u32) {
        self.with_sink(|sink| sink.set_vflag_use(vflag));
    }

    #[inline]
    fn emit_inst(
        &mut self,
        op: MOp,
        flags: MInstFlags,
        notes: &[MNoteKind],
    ) -> Result<(), Self::Error> {
        self.with_sink(|sink| sink.emit_inst(op, flags, notes))
    }

    #[inline]
    fn emit_parallel_copy(
        &mut self,
        pairs: &[(MReg, MReg)],
        flags: MInstFlags,
    ) -> Result<(), Self::Error> {
        self.with_sink(|sink| sink.emit_parallel_copy(pairs, flags))
    }

    #[inline]
    fn finish(mut self) -> Result<Self::Output, Self::Error> {
        self.end_block()?;
        Ok(self.func)
    }
}

/// Shared materializer. A selector may borrow an already open block and keep it
/// open after lowering, so only the owning sink closes it during finalization.
pub(crate) struct MFuncRefSink<'f, 'a> {
    func: &'f mut MFunc<'a>,
    pub(crate) cur_block: Option<MBlock>,
    pub(crate) last_inst: Option<MInst>,
}

impl<'f, 'a> MFuncRefSink<'f, 'a> {
    #[inline]
    pub(crate) fn new(func: &'f mut MFunc<'a>) -> Self {
        Self { func, cur_block: None, last_inst: None }
    }

    #[inline]
    pub(crate) fn new_in_block(func: &'f mut MFunc<'a>, cur_block: MBlock) -> Self {
        Self { func, cur_block: Some(cur_block), last_inst: None }
    }
}

impl<'a> MInstSink<'a> for MFuncRefSink<'_, 'a> {
    type Output = ();
    type Error = Infallible;

    #[inline]
    fn alloc_vreg(&mut self, class: VRegClass) -> VReg {
        self.func.alloc_vreg(class)
    }

    #[inline]
    fn new_block(&mut self, align16: bool) -> MBlock {
        self.func.new_block(align16)
    }

    #[inline]
    fn begin_block(&mut self, block: MBlock, align16: bool) -> Result<(), Self::Error> {
        self.end_block()?;
        with alloc = self.func.allocator() {
            if let Some(slot) = self.func.block_align16.as_mut_slice().get_mut(to_idx(block.0)) {
                *slot = align16;
            }
        };
        self.func.begin_block(block);
        self.cur_block = Some(block);
        Ok(())
    }

    #[inline]
    fn end_block(&mut self) -> Result<(), Self::Error> {
        if let Some(blk) = self.cur_block.take() {
            self.func.end_block(blk);
        }
        Ok(())
    }

    #[inline]
    fn set_vflag_def(&mut self, vflag: u32) {
        if let Some(mi) = self.last_inst {
            self.func.set_vflag_def(mi, vflag);
        }
    }

    #[inline]
    fn set_vflag_use(&mut self, vflag: u32) {
        if let Some(mi) = self.last_inst {
            self.func.set_vflag_use(mi, vflag);
        }
    }

    #[inline]
    fn emit_inst(
        &mut self,
        op: MOp,
        flags: MInstFlags,
        notes: &[MNoteKind],
    ) -> Result<(), Self::Error> {
        let inst = self.func.push_inst(op, flags);
        for &note in notes {
            self.func.attach_note(inst, note);
        }
        self.last_inst = Some(inst);
        Ok(())
    }

    #[inline]
    fn emit_parallel_copy(
        &mut self,
        pairs: &[(MReg, MReg)],
        flags: MInstFlags,
    ) -> Result<(), Self::Error> {
        let _ = self.func.push_parallel_copy(pairs, flags);
        Ok(())
    }

    #[inline]
    fn finish(self) -> Result<Self::Output, Self::Error> {
        Ok(())
    }
}

// -----------------------------------------------------------------------------
// 2. Pass 1: Linear Coarse Liveness + Innermost-Loop φ Pinner (`TpdeLivenessPlan`)
// -----------------------------------------------------------------------------

/// Per-`VReg` coarse liveness descriptor for callers constructing a [`TpdeLivenessPlan`] directly
/// over a streamed `MOp` / `VReg` program.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct VRegLivenessSpec {
    /// First RPO block index where this `VReg` is live.
    pub first_rpo: u32,
    /// Last RPO block index where this `VReg` is live (inclusive of enclosing loop latches).
    pub last_rpo: u32,
    /// Total number of uses across reachable blocks (`u32::MAX` for conservative/untracked).
    pub use_count: u32,
    /// Innermost natural loop nesting depth where this `VReg` is used (`0` outside loops).
    pub loop_depth: u32,
    /// `true` iff this `VReg` represents a loop-header block parameter (φ).
    pub is_loop_phi: bool,
}

/// Summary statistics from Pass 1 + Pass 2 stream-fused compilation.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct TpdeStats {
    /// Number of loop-header block parameters (φs) pinned to callee-saved `X19..=X22`.
    pub pinned_loop_phis: u32,
    /// Total stack slots in the frame (spilled value slots + pre-allocated local stack bytes / 8).
    pub stack_slots: u32,
    /// Number of 32-bit AArch64 instruction words emitted directly into [`Emitted::code`].
    pub code_words: u32,
}

/// Candidate entry for deterministic `X19..=X22` loop pinning.
#[derive(Clone, Copy)]
struct PinCandidate {
    val: u32,
    is_loop_phi: bool,
    priority: u64,
}

/// Pass-1 linear coarse liveness & innermost-loop φ pinning plan consumed by
/// [`DirectEncodeSink`].
pub struct TpdeLivenessPlan<'a> {
    alloc: Alloc<'a>,
    /// Reachable blocks in loop-contiguous Reverse Post-Order (entry block `0` first).
    pub rpo_order: cap::Vec<u32>,
    /// Per-block reachable predecessor count (`> 1` indicates a CFG merge or loop header).
    pub block_preds: cap::Vec<u32>,
    /// Per-block natural loop nesting depth (`0` outside loops).
    pub block_loop_depth: cap::Vec<u32>,
    /// Per-value / per-`VReg` first RPO block index (`NONE` if unreachable/unused).
    pub first_rpo: cap::Vec<u32>,
    /// Per-value / per-`VReg` last RPO block index (extended across enclosing loop latches).
    pub last_rpo: cap::Vec<u32>,
    /// Per-value / per-`VReg` reachable use count.
    pub use_count: cap::Vec<u32>,
    /// Per-value / per-`VReg` pinned callee-saved GPR (`19..=22`), or `u8::MAX` if unpinned.
    pinned_reg: cap::Vec<u8>,
    /// Number of saved callee-saved pairs (`0..=2`) covering the pinned subset of `X19..=X22`.
    saved_pairs: u8,
    /// Number of loop-header block parameters (φs) pinned to `X19..=X22`.
    pub pinned_loop_phis: u32,
}

impl<'a> TpdeLivenessPlan<'a> {
    /// Creates an empty zero-pin plan for simple/straight-line `MInst` streams.
    pub fn empty(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            rpo_order: cap::Vec::new(),
            block_preds: cap::Vec::new(),
            block_loop_depth: cap::Vec::new(),
            first_rpo: cap::Vec::new(),
            last_rpo: cap::Vec::new(),
            use_count: cap::Vec::new(),
            pinned_reg: cap::Vec::new(),
            saved_pairs: 0,
            pinned_loop_phis: 0,
        }
    }

    /// Pass 1 over verified LIR: builds [`CfgAnalysis`] + loop-contiguous RPO + Kohn-style
    /// coarse `[first_rpo, last_rpo]` liveness + deterministic pinning of up to 4 hot loop φs and
    /// cross-block loop invariants into `X19..=X22`.
    pub fn analyze_lir(view: View<'_>, alloc: Alloc<'a>) -> Self {
        let blocks = view.blocks();
        let num_vals = view.len();

        let cfg = CfgAnalysis::build(&view, alloc);
        let loops = cfg.loops(alloc);

        // Build loop-contiguous RPO by visiting lower loop-depth successors before higher-depth
        // successors in post-order DFS; reversing places natural loop bodies immediately after
        // their headers and sinks loop exits after the loop body.
        let mut rpo_order = with alloc = alloc {
            let mut rpo_order = scratch_vec(cap::Vec::with_capacity(cfg.rpo.len()));
            let mut visited = scratch_vec(cap::Vec::from_elem(0u8, blocks));
            let mut stack = scratch_vec(cap::Vec::with_capacity(blocks));
            if let Some(root) = visited.as_mut_slice().first_mut() {
                *root = 1;
                stack.0.push((0, 0));
                while let Some((b, step)) = stack.0.pop() {
                    let succs = cfg.succs(b);
                    // A switch may have thousands of successors. Walk its operand order
                    // once, retaining the loop-depth preference only for binary branches.
                    let next_succ = if let &[s0, s1] = succs {
                        let swap = usize::from(loops.depth(s0) > loops.depth(s1));
                        succs.get(step ^ swap).copied()
                    } else {
                        succs.get(step).copied()
                    };
                    if let Some(s) = next_succ {
                        stack.0.push((b, step + 1));
                        let si = to_idx(s);
                        if visited.as_mut_slice().get_mut(si).is_some_and(|slot| core::mem::replace(slot, 1) == 0) {
                            stack.0.push((s, 0));
                        }
                    } else {
                        rpo_order.0.push(b);
                    }
                }
            }
            rpo_order
        };
        rpo_order.as_mut_slice().reverse();

        let mut rpo_rank = with alloc = alloc { scratch_vec(cap::Vec::from_elem(NONE, blocks)) };
        let mut block_preds = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, blocks)) };
        let mut block_loop_depth = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, blocks)) };
        for (rank, &b) in rpo_order.as_slice().iter().enumerate() {
            let bi = to_idx(b);
            crate::scalar::set_at(rpo_rank.as_mut_slice(), bi, crate::scalar::u32_or_max(rank));
            crate::scalar::set_at(block_preds.as_mut_slice(), bi, crate::scalar::u32_or_max(cfg.preds(b).len()));
            crate::scalar::set_at(block_loop_depth.as_mut_slice(), bi, loops.depth(b));
        }

        // Kohn-style coarse `[first_rpo, last_rpo]` liveness + reachable use counts.
        let mut first_rpo = with alloc = alloc { scratch_vec(cap::Vec::from_elem(NONE, num_vals)) };
        let mut last_rpo = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, num_vals)) };
        let mut use_count = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, num_vals)) };
        let mut max_loop_depth = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u32, num_vals)) };
        let mut is_loop_phi = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0u8, num_vals)) };
        let mut max_latch_rpo = with alloc = alloc { scratch_vec(cap::Vec::from_elem(NONE, rpo_order.len())) };

        for (rank_usize, &b) in rpo_order.as_slice().iter().enumerate() {
            let r = crate::scalar::u32_or_max(rank_usize);
            let b_depth = loops.depth(b);
            let b_is_hdr = loops.is_header(b);
            let blk = Block(b);
            let param_end = view.params(blk).end;
            for inst in view.block(blk) {
                if let Some(first) = first_rpo.as_mut_slice().get_mut(inst) {
                    *first = (*first).min(r);
                }
                if let Some(last) = last_rpo.as_mut_slice().get_mut(inst) {
                    *last = (*last).max(r);
                }
                if b_is_hdr && inst < param_end {
                    crate::scalar::set_at(is_loop_phi.as_mut_slice(), inst, 1);
                    if let Some(depth) = max_loop_depth.as_mut_slice().get_mut(inst) {
                        *depth = (*depth).max(b_depth.max(1));
                    }
                }
                view.each_value(inst, |u| {
                    let ui = to_idx(u);
                    if let Some(count) = use_count.as_mut_slice().get_mut(ui) {
                        *count = count.saturating_add(1);
                    }
                    if let Some(last) = last_rpo.as_mut_slice().get_mut(ui) {
                        *last = (*last).max(r);
                    }
                    if let Some(depth) = max_loop_depth.as_mut_slice().get_mut(ui) {
                        *depth = (*depth).max(b_depth);
                    }
                });
            }
            // Block parameters of each successor are defined by the edge parallel-copy emitted at
            // the end of predecessor `b` (at RPO rank `r` and loop depth `b_depth`).
            for &succ in cfg.succs(b) {
                // Ranks increase, so the last back-edge to each header is its furthest latch.
                let sr = crate::scalar::at(rpo_rank.as_slice(), to_idx(succ), NONE);
                if sr != NONE && sr <= r {
                    crate::scalar::set_at(max_latch_rpo.as_mut_slice(), to_idx(sr), r);
                }
                for p in view.params(Block(succ)) {
                    if let Some(first) = first_rpo.as_mut_slice().get_mut(p) {
                        *first = (*first).min(r);
                    }
                    if let Some(last) = last_rpo.as_mut_slice().get_mut(p) {
                        *last = (*last).max(r);
                    }
                    if let Some(depth) = max_loop_depth.as_mut_slice().get_mut(p) {
                        *depth = (*depth).max(b_depth);
                    }
                }
            }
        }

        // Prefix maximum at rank r is the furthest latch of a loop entered by r.
        // Conservatively extend cross-block values to that latch. This affects only
        // pin priority: the sink uses exact source counts, never interval endpoints.
        let mut furthest = 0;
        for latch in max_latch_rpo.as_mut_slice() {
            if *latch != NONE {
                furthest = furthest.max(*latch);
            }
            *latch = furthest;
        }
        for ((&first, last), &phi) in first_rpo.as_slice().iter().zip(last_rpo.as_mut_slice()).zip(is_loop_phi.as_slice()) {
            if first < *last || phi != 0 {
                if let Some(&latch) = max_latch_rpo.as_slice().get(to_idx(*last)) {
                    *last = (*last).max(latch);
                }
            }
        }

        drop(max_latch_rpo);
        drop(rpo_rank);

        let eligible = |v: usize| -> bool {
            let Some(ty) = view.tys.get(v).copied().map(Ty) else { return false };
            !ty.is_none()
                && ty.is_scalar()
                && !ty.is_float()
                && ty.bits(64) <= 64
                && !matches!(view.op(v), Op::Uninit | Op::Iconst | Op::IconstWide | Op::Null)
        };

        let (pinned_reg, saved_pairs, pinned_loop_phis) = select_pinned_regs(
            num_vals,
            first_rpo.as_slice(),
            last_rpo.as_slice(),
            use_count.as_slice(),
            max_loop_depth.as_slice(),
            is_loop_phi.as_slice(),
            eligible,
            alloc,
        );

        Self {
            alloc,
            rpo_order: rpo_order.into_vec(),
            block_preds: block_preds.into_vec(),
            block_loop_depth: block_loop_depth.into_vec(),
            first_rpo: first_rpo.into_vec(),
            last_rpo: last_rpo.into_vec(),
            use_count: use_count.into_vec(),
            pinned_reg: pinned_reg.into_vec(),
            saved_pairs,
            pinned_loop_phis,
        }
    }

    /// Builds a [`TpdeLivenessPlan`] directly from per-`VReg` coarse liveness specs using the
    /// exact same deterministic `X19..=X22` loop-φ pinner as [`Self::analyze_lir`].
    pub fn from_vreg_specs(specs: &[VRegLivenessSpec], alloc: Alloc<'a>) -> Self {
        let n = specs.len();
        let mut first_rpo = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n)) };
        let mut last_rpo = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n)) };
        let mut use_count = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n)) };
        let mut loop_depth = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n)) };
        let mut is_loop_phi = with alloc = alloc { scratch_vec(cap::Vec::with_capacity(n)) };
        for s in specs {
            with alloc = alloc {
                first_rpo.0.push(s.first_rpo);
                last_rpo.0.push(s.last_rpo);
                use_count.0.push(s.use_count);
                loop_depth.0.push(s.loop_depth);
                is_loop_phi.0.push(u8::from(s.is_loop_phi));
            };
        }

        let (pinned_reg, saved_pairs, pinned_loop_phis) = select_pinned_regs(
            n,
            first_rpo.as_slice(),
            last_rpo.as_slice(),
            use_count.as_slice(),
            loop_depth.as_slice(),
            is_loop_phi.as_slice(),
            |_| true,
            alloc,
        );

        Self {
            alloc,
            rpo_order: cap::Vec::new(),
            block_preds: cap::Vec::new(),
            block_loop_depth: cap::Vec::new(),
            first_rpo: first_rpo.into_vec(),
            last_rpo: last_rpo.into_vec(),
            use_count: use_count.into_vec(),
            pinned_reg: pinned_reg.into_vec(),
            saved_pairs,
            pinned_loop_phis,
        }
    }

    /// Returns the callee-saved GPR (`X19..=X22`) pinned to `v`, if any.
    #[inline]
    pub fn pinned_gpr(&self, v: VReg) -> Option<PReg> {
        let r = self.pinned_reg.get(to_idx(v.0)).copied().unwrap_or(NONE_REG);
        if r == NONE_REG { None } else { Some(PReg::Gpr(r)) }
    }

    /// Returns `true` iff `v` is live across more than one RPO block.
    #[inline]
    pub fn crosses_blocks(&self, v: VReg) -> bool {
        let idx = to_idx(v.0);
        let (Some(&first), Some(&last)) = (self.first_rpo.get(idx), self.last_rpo.get(idx)) else {
            return false;
        };
        first != NONE && last > first
    }
}

impl TpdeLivenessPlan<'_> {
    /// Releases the liveness buffers using the allocator that created the plan.
    pub fn free(self) {
        drop(self);
    }
}

impl Drop for TpdeLivenessPlan<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.rpo_order.clear_and_free();
            self.block_preds.clear_and_free();
            self.block_loop_depth.clear_and_free();
            self.first_rpo.clear_and_free();
            self.last_rpo.clear_and_free();
            self.use_count.clear_and_free();
            self.pinned_reg.clear_and_free();
        }
    }
}

/// Shared deterministic `X19..=X22` loop-φ & loop-invariant pinning core (Rule 30).
fn select_pinned_regs<'a>(
    num_vals: usize,
    first_rpo: &[u32],
    last_rpo: &[u32],
    use_count: &[u32],
    loop_depth: &[u32],
    is_loop_phi: &[u8],
    eligible: impl Fn(usize) -> bool,
    alloc: Alloc<'a>,
) -> (ScratchVecGuard<'a, u8>, u8, u32) {
    let mut candidates: [Option<PinCandidate>; PIN_POOL.len()] = [None; PIN_POOL.len()];
    let ranges = first_rpo.iter().zip(last_rpo);
    let hotness = use_count.iter().zip(loop_depth).zip(is_loop_phi);
    for (v, ((&first, &last), ((&count, &depth), &is_phi))) in ranges.zip(hotness).take(num_vals).enumerate() {
        if count == 0 || first == NONE {
            continue;
        }
        let phi = is_phi != 0;
        let crosses = last > first;
        if (!phi && !(crosses && depth > 0)) || !eligible(v) {
            continue;
        }
        // Prioritize innermost loop-header φs first, then inner-loop invariants / cross-block defs.
        let tier_bonus: u64 = if phi { 1u64 << 48 } else { 0 };
        let depth_score: u64 = u64::from(depth.min(64)) << 32;
        let span = u64::from(last.saturating_sub(first));
        let uses = u64::from(count.min(1 << 20));
        let priority = tier_bonus | depth_score | (uses.saturating_mul(16).saturating_add(span));
        if let Ok(val) = u32::try_from(v) {
            // Insert after ties, then shift the entire suffix to preserve earlier ties too.
            let mut carry = Some(PinCandidate { val, is_loop_phi: phi, priority });
            for slot in candidates.iter_mut().skip_while(|slot| slot.is_some_and(|c| c.priority >= priority)) {
                core::mem::swap(slot, &mut carry);
                if carry.is_none() {
                    break;
                }
            }
        }
    }

    let mut pinned_reg = with alloc = alloc { scratch_vec(cap::Vec::from_elem(NONE_REG, num_vals)) };
    let mut pinned_count: usize = 0;
    let mut pinned_loop_phis: u32 = 0;
    for (cand, reg) in candidates.iter().flatten().zip(PIN_POOL) {
        crate::scalar::set_at(pinned_reg.as_mut_slice(), to_idx(cand.val), reg);
        pinned_count += 1;
        if cand.is_loop_phi {
            pinned_loop_phis = pinned_loop_phis.saturating_add(1);
        }
    }
    let saved_pairs = u8::try_from(ceil_usize(pinned_count, 2)).unwrap_or(2);
    (pinned_reg, saved_pairs, pinned_loop_phis)
}

// -----------------------------------------------------------------------------
// 3. Pass 2: Zero-MIR Stream-Fused `DirectEncodeSink` (Local Greedy RA + Enc)
// -----------------------------------------------------------------------------

/// Options configuring [`DirectEncodeSink`] (Rule 83).
pub struct DirectEncodeOpts<'a> {
    pub machine: Machine,
    /// Pass-1 coarse liveness & `X19..=X22` loop-φ pinning plan.
    pub plan: TpdeLivenessPlan<'a>,
    /// Pre-allocated local stack-slot bytes at `SP + 0..stack_bytes` (below spill slots).
    pub stack_bytes: u32,
    /// When `true`, automatically emits the standard ARM64 prologue (`Frame::FORM_FRAME` +
    /// saved `X19..=X22` pairs + patchable `sub sp`) and epilogue on [`MOp::Ret`].
    /// Frameless streams cannot use pins, local storage, spills or link-register calls.
    pub emit_frame: bool,
    pub alloc: Alloc<'a>,
}

/// Output of [`DirectEncodeSink`] when finalized via [`MInstSink::finish`].
pub struct DirectEncodeOut<'a> {
    pub sealed: Sealed<'a>,
    pub stats: TpdeStats,
}

/// The operand's encoding determines the meaning of register 31.
enum Reg31 {
    Zr,
    Sp,
}

impl Reg31 {
    fn add_sub_dst(sets_flags: bool) -> Self {
        if sets_flags { Self::Zr } else { Self::Sp }
    }
}

enum GprRole {
    Use,
    Def,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MoveLoc {
    Reg(Reg),
    Spill(u32),
}

impl MoveLoc {
    fn index(self, spill_base: u32) -> usize {
        match self {
            Self::Reg(reg) => to_idx(reg),
            Self::Spill(off) => 32 + to_idx((off - spill_base) / 8),
        }
    }
}

/// Each parallel destination has exactly one source, but may have many readers.
#[derive(Clone, Copy, Default)]
struct CopyLocation {
    source: Option<MoveLoc>,
    // At most one reader per destination, bounded by 32 GPRs and FRAME_LIMIT / 8 spills.
    readers: u32,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<CopyLocation>() == 12);

#[derive(Clone, Copy, Debug)]
enum ResolvedAddr {
    BaseOff { rn: Reg, off: i32 },
    ScaledIdx { rn: Reg, rm: Reg, shift: u8 },
    UxtwIdx { rn: Reg, rm: Reg, shift: u8 },
    PostIdx { rn: Reg, off: i16 },
    PreIdx { rn: Reg, off: i16 },
}

#[derive(Clone, Copy, Debug)]
struct BranchFixup {
    at: u32,
    field: Field,
    target_block: u32,
}

#[derive(Clone, Copy)]
struct RegSlot {
    /// Currently resident `VReg` index, or [`NONE`] when free.
    val: u32,
    /// Monotonic touch counter for LRU eviction when all 15 caller-saved regs are occupied.
    last_touch: u32,
    /// `true` iff this register holds the sole up-to-date value (must flush before eviction/call).
    dirty: bool,
}

const _: () = assert!(core::mem::size_of::<RegSlot>() == 12);

impl RegSlot {
    const EMPTY: Self = Self { val: NONE, dirty: false, last_touch: 0 };
}

/// Zero-MIR stream-fused [`MInstSink`] compiling streamed [`MOp`]s straight into AArch64 `u32`
/// words inside [`Emitted`] with O(1) local greedy register allocation, pinned `X19..=X22` loop
/// φs, cycle-safe parallel copies, single-pass branch fixups, and `bzcode10` sealing.
pub struct DirectEncodeSink<'a> {
    machine: Machine,
    out: Emitted<'a>,
    /// Per-`VReg` remaining use count (`u32::MAX` = untracked / conservative live-to-block-end).
    rem_uses: ScratchVecGuard<'a, u32>,
    /// Per-`VReg` pinned callee-saved GPR (`19..=22`), or [`NONE_REG`]. Its length
    /// is the declared register count, seeded by the plan and grown by `push_vreg_slot`.
    pinned_reg: ScratchVecGuard<'a, u8>,
    /// Per-`VReg` current caller-saved GPR (`0..=14`), or [`NONE_REG`].
    val_reg: ScratchVecGuard<'a, u8>,
    /// Per-`VReg` canonical 8-byte stack spill offset from `SP`, or [`NONE`].
    spill_off: ScratchVecGuard<'a, u32>,
    /// Per-`MBlock` byte offset in `out.code` (`NONE` until `begin_block`).
    block_at: ScratchVecGuard<'a, u32>,
    /// Linear list of branch fixups patched once on `finish`.
    fixups: ScratchVecGuard<'a, BranchFixup>,
    /// Only touched destinations are visited. The dense register/spill table
    /// grows monotonically and is empty again after every parallel copy.
    moves: ScratchVecGuard<'a, MoveLoc>,
    copy_locations: ScratchVecGuard<'a, CopyLocation>,
    /// Currently open block, if any.
    cur_block: Option<MBlock>,
    /// Byte offset from `SP` where spill slots start (8-byte aligned above `stack_bytes`).
    spill_base: u32,
    /// Number of 8-byte spill slots allocated so far.
    spill_count: u32,
    /// Local caller-saved register file (`0..16`, using indices in [`ALLOC_POOL`]).
    regs: [RegSlot; 16],
    /// Monotonic LRU tick.
    tick: u32,
    /// Byte offset of the 2-word prologue `sub sp` placeholder (when `emit_frame == true`).
    frame_patch_at: u32,
    /// Count of pinned loop-header φs reported in [`TpdeStats`].
    pinned_loop_phis: u32,
    /// Number of callee-saved register pairs saved in the prologue (`0..=2`).
    saved_pairs: u8,
    emit_frame: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<DirectEncodeSink<'static>>() <= 992);

impl<'a> DirectEncodeSink<'a> {
    /// Creates a new zero-MIR [`DirectEncodeSink`], emitting the standard ARM64 prologue up
    /// front when `opts.emit_frame` is `true`.
    pub fn new(#[blaze::consumes] opts: DirectEncodeOpts<'a>) -> Result<Self, TierError> {
        let alloc = opts.alloc;
        if opts.machine.arch != Arch::Arm64 || opts.machine.os == Os::Device {
            return Err(TierError::Machine { tier: TierName::Fast, machine: opts.machine });
        }
        if opts.stack_bytes >= FRAME_LIMIT {
            return Err(TierError::TooLarge { tier: TierName::Fast, what: "the frame (16 MiB)" });
        }
        // The frame limit leaves room for all seven padding bytes.
        let spill_base = (opts.stack_bytes + 7) & !7;
        let mut plan = opts.plan;
        let plan_alloc = plan.alloc;
        let saved_pairs = plan.saved_pairs;
        if !opts.emit_frame && (saved_pairs != 0 || opts.stack_bytes != 0) {
            return Err(TierError::Refused {
                tier: TierName::Fast, inst: None, what: "TPDE pins and local stack storage require a frame",
            });
        }
        let pinned_loop_phis = plan.pinned_loop_phis;
        let rem_uses = guard_scratch(blaze_own::replace_linear(&mut plan.use_count, cap::Vec::new()), plan_alloc);
        let pinned_reg = guard_scratch(blaze_own::replace_linear(&mut plan.pinned_reg, cap::Vec::new()), plan_alloc);
        drop(plan);
        let vreg_count = pinned_reg.len();
        let mut sink = with alloc = alloc { Self {
            machine: opts.machine,
            emit_frame: opts.emit_frame,
            out: Emitted::new_in(alloc),
            frame_patch_at: 0,
            saved_pairs,
            pinned_loop_phis,
            rem_uses,
            pinned_reg,
            val_reg: guard_scratch(cap::Vec::from_elem(NONE_REG, vreg_count), alloc),
            spill_off: guard_scratch(cap::Vec::from_elem(NONE, vreg_count), alloc),
            spill_base,
            spill_count: 0,
            regs: [RegSlot::EMPTY; 16],
            tick: 0,
            block_at: guard_scratch(cap::Vec::new(), alloc),
            cur_block: None,
            fixups: guard_scratch(cap::Vec::new(), alloc),
            moves: guard_scratch(cap::Vec::new(), alloc),
            copy_locations: guard_scratch(cap::Vec::new(), alloc),
        } };
        if sink.emit_frame {
            sink.emit_prologue();
        }
        Ok(sink)
    }

    /// Shared relro placement and trap recording use the same output as the encoder.
    pub(crate) fn emitted_mut(&mut self) -> &mut Emitted<'a> {
        &mut self.out
    }

    /// Registers an in-program [`Target`] in `out.targets` and returns its target index for
    /// [`MNoteKind::Reloc`].
    #[inline]
    pub fn add_target(&mut self, target: Target) -> u32 {
        self.out.target(target)
    }

    /// Registers a strong C symbol (`Space::Outside`) in `out.targets` and returns its index.
    #[inline]
    pub fn add_outside(&mut self, name: &str) -> u32 {
        self.out.outside(name)
    }

    /// Registers a weak C symbol (`Space::WeakOutside`) in `out.targets` and returns its index.
    #[inline]
    pub fn add_weak_outside(&mut self, name: &str) -> u32 {
        self.out.weak_outside(name)
    }

    /// Binds a value in `X0..=X7` or the indirect result pointer in `X8` to virtual
    /// register `v` right after the prologue: moves directly into `v`'s pinned `X19..=X22` if
    /// pinned, spills if `force_spill` (e.g. looping entry block), else binds `v` in `in_reg`.
    pub fn bind_entry_vreg(
        &mut self,
        v: VReg,
        in_reg: PReg,
        force_spill: bool,
    ) -> Result<(), TierError> {
        self.ensure_vreg_slot(v);
        let vi = to_idx(v.0);
        let src_enc = self.check_phys_gpr(in_reg, Reg31::Zr)?;
        let pinned = *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
        if pinned != NONE_REG {
            let dst = u32::from(pinned);
            if dst != src_enc {
                self.put(enc::mov(dst, src_enc));
            }
        } else if !force_spill && pool_gpr(in_reg).is_some() {
            self.bind_local(src_enc, v.0, true)?;
        } else {
            let off = self.ensure_spill_slot(vi)?;
            self.st_sp(src_enc, off, FAR_TMP)?;
        }
        Ok(())
    }

    /// Flushes any dirty live entry-parameter locals and clears caller-saved bindings before
    /// entering a looping entry block (`block_preds[0] > 0`).
    #[inline]
    pub fn flush_entry_locals(&mut self) -> Result<(), TierError> {
        self.flush_dirty_live_locals(0)?;
        self.clear_local_regs()?;
        Ok(())
    }

    /// Finalizes the stream into an unsealed [`Emitted`] record (leaving `declared` empty for
    /// callers such as `blaze-build` that attach real `DeclaredRow`s before sealing) + [`TpdeStats`].
    pub fn finish_emitted(mut self) -> Result<(Emitted<'a>, TpdeStats), TierError> {
        if self.cur_block.is_some() {
            self.end_block()?;
        }
        let out = &mut self.out;

        let patch_error = TierError::Refused {
            tier: TierName::Fast, inst: None, what: "TPDE word patch outside the code buffer",
        };
        let write_word = |code: &mut [u8], at: u32, word: u32| -> Result<(), TierError> {
            let dst = code.get_mut(to_idx(at)..).and_then(|tail| tail.first_chunk_mut::<4>()).ok_or(patch_error)?;
            *dst = word.to_le_bytes();
            Ok(())
        };

        let frame_size = self.spill_base
            .checked_add(self.spill_count.saturating_mul(8))
            .and_then(|end| align_u32(end, 16))
            .filter(|&size| size < FRAME_LIMIT)
            .ok_or(TierError::TooLarge { tier: TierName::Fast, what: "the frame (16 MiB)" })?;

        if self.emit_frame {
            let hi = frame_size >> 12;
            let lo = frame_size & 0xfff;
            let total_drop = frame_size + 16 * (1 + u32::from(self.saved_pairs));
            if hi != 0 {
                // The spill count becomes known only now. Append a page probe loop
                // out of line so no block offset, relocation or trap anchor moves.
                // The frame record is already established. X17 is caller-saved.
                let error = TierError::TooLarge { tier: TierName::Fast, what: "stack probe branch" };
                let delta = i64::from(u32_of(out.code.len()).ok_or(TierError::TooLarge { tier: TierName::Fast, what: "TPDE code bytes" })?) - i64::from(self.frame_patch_at);
                let jump = Field::Imm26.patch(enc::b(0), delta).ok_or(error)?;
                write_word(out.code.as_mut_slice(), self.frame_patch_at, jump)?;
                for word in [
                    enc::movz(VAL_TMP, hi, 0),
                    enc::sub_imm(SP, SP, 1, true),
                    enc::str(Size::X, ZR, SP, 0),
                    enc::sub_imm(VAL_TMP, VAL_TMP, 1, false),
                    enc::cbnz(VAL_TMP, -3),
                ] {
                    with alloc = out.allocator() { out.code.extend_from_slice(&word.to_le_bytes()); }
                }
                if lo != 0 {
                    with alloc = out.allocator() { out.code.extend_from_slice(&enc::sub_imm(SP, SP, lo, false).to_le_bytes()); }
                    write_word(out.code.as_mut_slice(), self.frame_patch_at + 4, enc::str(Size::X, ZR, SP, 0))?;
                }
                let resume = i64::from(self.frame_patch_at) + 4 - i64::from(u32_of(out.code.len()).ok_or(TierError::TooLarge { tier: TierName::Fast, what: "TPDE code bytes" })?);
                let back = Field::Imm26.patch(enc::b(0), resume).ok_or(error)?;
                with alloc = out.allocator() { out.code.extend_from_slice(&back.to_le_bytes()); }
            } else if lo != 0 {
                write_word(
                    out.code.as_mut_slice(),
                    self.frame_patch_at,
                    enc::sub_imm(SP, SP, lo, false),
                )?;
                if total_drop > crate::pass::probe::PROBE_STEP {
                    write_word(out.code.as_mut_slice(), self.frame_patch_at + 4, enc::str(Size::X, ZR, SP, 0))?;
                }
            }
            let x_pairs = if self.saved_pairs == 0 { 0u8 } else { (1u8 << self.saved_pairs) - 1 };
            out.frame = frame_size.saturating_add(16 * u32::from(self.saved_pairs));
            out.unwind_frame = Some(Frame { x_pairs, d_pairs: 0 });
        }

        // No saturated byte offset from `here` can be trusted past this point.
        if u32_of(out.code.len()).is_none() {
            return Err(TierError::TooLarge { tier: TierName::Fast, what: "TPDE code bytes" });
        }
        // One linear branch-fixup pass over every recorded block branch.
        for &fix in self.fixups.as_slice() {
            let target_at = self.block_at.as_slice()
                .get(to_idx(fix.target_block))
                .copied()
                .filter(|&at| at != NONE)
                .ok_or(TierError::Refused {
                    tier: TierName::Fast,
                    inst: None,
                    what: "DirectEncodeSink branch to unemitted block",
                })?;
            let delta = i64::from(target_at) - i64::from(fix.at);
            let bytes = out.code.as_slice().get(to_idx(fix.at)..).and_then(|tail| tail.first_chunk::<4>()).ok_or(patch_error)?;
            let word = u32::from_le_bytes(*bytes);
            let patched = fix.field.patch(word, delta).ok_or(TierError::TooLarge {
                tier: TierName::Fast,
                what: "DirectEncodeSink branch displacement",
            })?;
            write_word(out.code.as_mut_slice(), fix.at, patched)?;
        }

        let code_words = u32_of(out.code.len() / 4).ok_or(TierError::TooLarge {
            tier: TierName::Fast,
            what: "TPDE index",
        })?;
        let stack_slots = self.spill_count.saturating_add(self.spill_base / 8);
        let stats = TpdeStats { pinned_loop_phis: self.pinned_loop_phis, stack_slots, code_words };
        let alloc = out.allocator();
        let out = core::mem::replace(out, Emitted::new_in(alloc));
        Ok((out, stats))
    }

    // -------------------------------------------------------------------------
    // Internal code buffer & register allocator helpers
    // -------------------------------------------------------------------------

    #[inline]
    fn here(&self) -> u32 {
        u32::try_from(self.out.code.len()).unwrap_or(u32::MAX)
    }

    #[inline]
    fn put(&mut self, word: u32) {
        with alloc = self.out.allocator() { self.out.code.extend_from_slice(&word.to_le_bytes()); }
    }

    fn emit_prologue(&mut self) {
        self.put(enc::stp_pre(FP, LR, SP, -16));
        // Match misel's Windows .xdata frame: ascending pairs, then FP = SP + saves.
        let windows = self.machine.os == Os::Windows;
        if !windows {
            self.put(enc::add_imm(FP, SP, 0, false));
        }
        for k in 0..u32::from(self.saved_pairs) {
            let lo_reg = 19 + 2 * k;
            let hi_reg = lo_reg + 1;
            let (first, second) = if windows { (lo_reg, hi_reg) } else { (hi_reg, lo_reg) };
            self.put(enc::stp_pre(first, second, SP, -16));
        }
        if windows {
            self.put(enc::add_imm(FP, SP, 16 * u32::from(self.saved_pairs), false));
        }
        self.frame_patch_at = self.here();
        self.put(enc::nop());
        self.put(enc::nop());
    }

    fn emit_epilogue(&mut self) {
        if self.saved_pairs == 0 {
            self.put(enc::add_imm(SP, FP, 0, false));
        } else {
            self.put(enc::sub_imm(SP, FP, 16 * u32::from(self.saved_pairs), false));
            for k in (0..u32::from(self.saved_pairs)).rev() {
                let lo_reg = 19 + 2 * k;
                let hi_reg = lo_reg + 1;
                let (first, second) = if self.machine.os == Os::Windows { (lo_reg, hi_reg) } else { (hi_reg, lo_reg) };
                self.put(enc::ldp_post(first, second, SP, 16));
            }
        }
        self.put(enc::ldp_post(FP, LR, SP, 16));
        self.put(enc::ret());
    }

    fn ensure_vreg_slot(&mut self, v: VReg) {
        let need = to_idx(v.0).saturating_add(1);
        while self.pinned_reg.len() < need {
            self.push_vreg_slot(u32::MAX);
        }
    }

    fn push_vreg_slot(&mut self, uses: u32) {
        with alloc = self.rem_uses.allocator() {
            self.rem_uses.0.push(uses);
        };
        with alloc = self.pinned_reg.allocator() {
            self.pinned_reg.0.push(NONE_REG);
        };
        with alloc = self.out.allocator() {
            self.val_reg.0.push(NONE_REG);
            self.spill_off.0.push(NONE);
        };
    }

    fn emit_mov_imm(&mut self, rd: Reg, imm: u64, wide: bool) {
        let value = if wide { imm } else { imm & 0xffff_ffff };
        let lanes: u32 = if wide { 4 } else { 2 };
        let chunk = |hw: u32| u32::try_from((value >> (16 * hw)) & 0xffff).unwrap_or(0);
        let ones = (0..lanes).filter(|&hw| chunk(hw) == 0xffff).count();
        let zeros = (0..lanes).filter(|&hw| chunk(hw) == 0).count();
        let (skip, inverted) = if ones > zeros { (0xffff, true) } else { (0, false) };
        let mut first = true;
        for hw in 0..lanes {
            let c = chunk(hw);
            if c == skip {
                continue;
            }
            let word = match (first, inverted) {
                (true, true) => enc::sf(wide, enc::movn(rd, !c & 0xffff, hw)),
                (true, false) => enc::sf(wide, enc::movz(rd, c, hw)),
                (false, _) => enc::sf(wide, enc::movk(rd, c, hw)),
            };
            self.put(word);
            first = false;
        }
        if first {
            let w = if inverted { enc::movn(rd, 0, 0) } else { enc::movz(rd, 0, 0) };
            self.put(enc::sf(wide, w));
        }
    }

    fn sp_addr(&mut self, rd: Reg, off: u32) {
        let hi = off >> 12;
        let lo = off & 0xfff;
        if hi == 0 {
            self.put(enc::add_imm(rd, SP, lo, false));
        } else {
            self.put(enc::add_imm(rd, SP, hi, true));
            if lo != 0 {
                self.put(enc::add_imm(rd, rd, lo, false));
            }
        }
    }

    fn ld_sp(&mut self, rt: Reg, off: u32) {
        // Discarded reloads must never use register 31 as ADD's destination (SP).
        if rt == ZR {
            return;
        }
        if off / 8 < 4096 {
            self.put(enc::ldr(Size::X, rt, SP, off / 8));
        } else {
            // The reload destination is free. X16 may be another operand.
            self.sp_addr(rt, off);
            self.put(enc::ldr(Size::X, rt, rt, 0));
        }
    }

    // Parallel copies reserve X16 throughout. Ordinary instructions may
    // explicitly read it, including an indirect branch after a spill flush.
    fn spill_scratch(off: u32, lock: u32) -> Result<Reg, TierError> {
        if off / 8 < 4096 || lock & (1u32 << FAR_TMP) == 0 {
            return Ok(FAR_TMP);
        }
        for r in [VAL_TMP, CYCLE_TMP] {
            if lock & (1u32 << r) == 0 {
                return Ok(r);
            }
        }
        Err(TierError::Refused {
            tier: TierName::Fast, inst: None, what: "all TPDE far spill registers locked",
        })
    }

    fn st_sp(&mut self, rt: Reg, off: u32, scratch: Reg) -> Result<(), TierError> {
        if rt == scratch {
            return Err(TierError::Refused {
                tier: TierName::Fast, inst: None, what: "TPDE spill scratch aliases its source",
            });
        }
        if off / 8 < 4096 {
            self.put(enc::str(Size::X, rt, SP, off / 8));
        } else {
            self.sp_addr(scratch, off);
            self.put(enc::str(Size::X, rt, scratch, 0));
        }
        Ok(())
    }

    fn ensure_spill_slot(&mut self, vi: usize) -> Result<u32, TierError> {
        if !self.emit_frame {
            return Err(TierError::Refused {
                tier: TierName::Fast, inst: None, what: "TPDE spill requires a frame",
            });
        }
        let slot = self.spill_off.as_mut_slice().get_mut(vi).ok_or(INVALID_SLOT)?;
        let existing = *slot;
        if existing != NONE {
            return Ok(existing);
        }
        let off = self
            .spill_base
            .checked_add(self.spill_count.saturating_mul(8))
            .ok_or(TierError::TooLarge { tier: TierName::Fast, what: "the frame (16 MiB)" })?;
        if off.saturating_add(8) >= FRAME_LIMIT {
            return Err(TierError::TooLarge { tier: TierName::Fast, what: "the frame (16 MiB)" });
        }
        self.spill_count = self.spill_count.saturating_add(1);
        *slot = off;
        Ok(off)
    }

    fn clear_local_regs(&mut self) -> Result<(), TierError> {
        for &r in &ALLOC_POOL {
            let ri = usize::from(r);
            let v = self.regs.get(ri).ok_or(INVALID_SLOT)?.val;
            if v != NONE {
                *self.val_reg.as_mut_slice().get_mut(to_idx(v)).ok_or(INVALID_SLOT)? = NONE_REG;
                *self.regs.get_mut(ri).ok_or(INVALID_SLOT)? = RegSlot::EMPTY;
            }
        }
        Ok(())
    }

    fn flush_dirty_live_locals(&mut self, lock: u32) -> Result<(), TierError> {
        for &r in &ALLOC_POOL {
            let ri = usize::from(r);
            let slot = *self.regs.get(ri).ok_or(INVALID_SLOT)?;
            if slot.val != NONE && slot.dirty {
                let vi = to_idx(slot.val);
                if *self.rem_uses.as_slice().get(vi).ok_or(INVALID_SLOT)? > 0 {
                    let off = self.ensure_spill_slot(vi)?;
                    self.st_sp(u32::from(r), off, Self::spill_scratch(off, lock)?)?;
                }
                self.regs.get_mut(ri).ok_or(INVALID_SLOT)?.dirty = false;
            }
        }
        Ok(())
    }

    /// Spills any dirty live `VReg` residing in caller-saved physical register `r` before `r` is
    /// overwritten by an explicit physical-register destination (preserving `r`'s current value).
    fn preserve_clobbered_phys(&mut self, p: PReg, lock: u32) -> Result<(), TierError> {
        if let Some(r) = pool_gpr(p) {
            let slot = *self.regs.get(usize::from(r)).ok_or(INVALID_SLOT)?;
            if slot.val != NONE && slot.dirty {
                let vi = to_idx(slot.val);
                if *self.rem_uses.as_slice().get(vi).ok_or(INVALID_SLOT)? > 0 {
                    let off = self.ensure_spill_slot(vi)?;
                    self.st_sp(u32::from(r), off, Self::spill_scratch(off, lock)?)?;
                }
                self.regs.get_mut(usize::from(r)).ok_or(INVALID_SLOT)?.dirty = false;
            }
        }
        Ok(())
    }

    fn clear_phys_binding(&mut self, p: PReg) -> Result<(), TierError> {
        if let Some(r) = pool_gpr(p) {
            let ri = usize::from(r);
            let v = self.regs.get(ri).ok_or(INVALID_SLOT)?.val;
            if v != NONE {
                *self.val_reg.as_mut_slice().get_mut(to_idx(v)).ok_or(INVALID_SLOT)? = NONE_REG;
                *self.regs.get_mut(ri).ok_or(INVALID_SLOT)? = RegSlot::EMPTY;
            }
        }
        Ok(())
    }

    /// Reserve the whole instruction before any reload or eviction. Resolving
    /// operands left to right can otherwise overwrite a later input or output.
    #[inline]
    fn operand_locks(&self, operands: &[MReg]) -> Result<u32, TierError> {
        let mut mask = 0u32;
        for &operand in operands {
            let r = match operand {
                MReg::P(PReg::Gpr(r)) => r,
                MReg::P(PReg::Sp | PReg::Xzr | PReg::V(_) | PReg::Nzcv) => NONE_REG,
                MReg::V(v) => {
                    let vi = to_idx(v.0);
                    if vi >= self.pinned_reg.len() {
                        NONE_REG
                    } else {
                        let pinned = *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                        if pinned != NONE_REG { pinned } else { *self.val_reg.as_slice().get(vi).ok_or(INVALID_SLOT)? }
                    }
                }
            };
            if r < 31 {
                mask |= 1u32 << r;
            }
        }
        Ok(mask)
    }

    fn memory_locks(&self, data: MReg, addr: AddrMode) -> Result<u32, TierError> {
        match addr {
            AddrMode::BaseOff { base, .. }
            | AddrMode::PreIdx { base, .. }
            | AddrMode::PostIdx { base, .. } => self.operand_locks(&[data, base]),
            AddrMode::ScaledIdx { base, idx, .. }
            | AddrMode::UxtwIdx { base, idx, .. } => self.operand_locks(&[data, base, idx]),
        }
    }

    fn alloc_local_reg(&mut self, lock_mask: u32) -> Result<Reg, TierError> {
        for &r in &ALLOC_POOL {
            if (lock_mask & (1u32 << r)) != 0 {
                continue;
            }
            if self.regs.get(usize::from(r)).ok_or(INVALID_SLOT)?.val == NONE {
                return Ok(u32::from(r));
            }
        }
        let mut best_r = NONE_REG;
        let mut best_tick = u32::MAX;
        for &r in &ALLOC_POOL {
            if (lock_mask & (1u32 << r)) != 0 {
                continue;
            }
            let slot = *self.regs.get(usize::from(r)).ok_or(INVALID_SLOT)?;
            if best_r == NONE_REG || slot.last_touch < best_tick {
                best_r = r;
                best_tick = slot.last_touch;
            }
        }
        if best_r == NONE_REG {
            return Err(TierError::Refused {
                tier: TierName::Fast, inst: None, what: "all TPDE local registers locked",
            });
        }
        let victim_ri = usize::from(best_r);
        let victim = *self.regs.get(victim_ri).ok_or(INVALID_SLOT)?;
        if victim.val != NONE {
            let vi = to_idx(victim.val);
            if victim.dirty && *self.rem_uses.as_slice().get(vi).ok_or(INVALID_SLOT)? > 0 {
                let off = self.ensure_spill_slot(vi)?;
                self.st_sp(u32::from(best_r), off, Self::spill_scratch(off, lock_mask)?)?;
            }
            *self.val_reg.as_mut_slice().get_mut(vi).ok_or(INVALID_SLOT)? = NONE_REG;
            *self.regs.get_mut(victim_ri).ok_or(INVALID_SLOT)? = RegSlot::EMPTY;
        }
        Ok(u32::from(best_r))
    }

    #[inline]
    fn bind_local(&mut self, reg: Reg, v: u32, dirty: bool) -> Result<(), TierError> {
        if let Some(r_u8) = u8::try_from(reg).ok().and_then(|r| pool_gpr(PReg::Gpr(r))) {
            let ri = usize::from(r_u8);
            let old = self.regs.get(ri).ok_or(INVALID_SLOT)?.val;
            if old != NONE && old != v {
                *self.val_reg.as_mut_slice().get_mut(to_idx(old)).ok_or(INVALID_SLOT)? = NONE_REG;
            }
            self.tick = self.tick.wrapping_add(1);
            *self.regs.get_mut(ri).ok_or(INVALID_SLOT)? = RegSlot { val: v, dirty, last_touch: self.tick };
            *self.val_reg.as_mut_slice().get_mut(to_idx(v)).ok_or(INVALID_SLOT)? = r_u8;
        }
        Ok(())
    }

    fn check_phys_gpr(&self, p: PReg, mode: Reg31) -> Result<Reg, TierError> {
        // Explicit operands bypass the greedy allocator. Only the pinning
        // plan and the frame builder own the nonvolatile registers.
        if p.is_os_reserved(self.machine.os) || matches!(p, PReg::Gpr(18..=30)) {
            return Err(TierError::Refused {
                tier: TierName::Fast,
                inst: None,
                what: "reserved or frame-owned TPDE physical register",
            });
        }
        p.gpr_or_zr_enc().ok_or(TierError::Refused {
            tier: TierName::Fast,
            inst: None,
            what: "illegal physical register for GPR/XZR operand",
        })
    }

    fn check_phys_gpr_or_sp(&self, p: PReg) -> Result<Reg, TierError> {
        if p.is_os_reserved(self.machine.os) {
            return Err(TierError::Refused {
                tier: TierName::Fast,
                inst: None,
                what: "OS-reserved physical register (X18 on macOS and Windows)",
            });
        }
        p.gpr_or_sp_enc().ok_or(TierError::Refused {
            tier: TierName::Fast,
            inst: None,
            what: "illegal physical register for GPR/SP operand",
        })
    }

    fn use_vreg(&mut self, v: VReg, lock_mask: u32) -> Result<Reg, TierError> {
        self.ensure_vreg_slot(v);
        let vi = to_idx(v.0);
        if *self.rem_uses.as_slice().get(vi).ok_or(INVALID_SLOT)? == 0 {
            return Err(TierError::Refused {
                tier: TierName::Fast, inst: None, what: "TPDE use after last use",
            });
        }
        let pinned = *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
        if pinned != NONE_REG {
            return Ok(u32::from(pinned));
        }
        let cur = *self.val_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
        if cur != NONE_REG {
            self.tick = self.tick.wrapping_add(1);
            self.regs.get_mut(usize::from(cur)).ok_or(INVALID_SLOT)?.last_touch = self.tick;
            return Ok(u32::from(cur));
        }
        let reg = self.alloc_local_reg(lock_mask)?;
        let off = self.ensure_spill_slot(vi)?;
        self.ld_sp(reg, off);
        self.bind_local(reg, v.0, false)?;
        Ok(reg)
    }

    fn gpr(
        &mut self,
        m: MReg,
        role: GprRole,
        mode: Reg31,
        lock: &mut u32,
    ) -> Result<Reg, TierError> {
        let r = match m {
            MReg::P(p) => {
                if let GprRole::Def = role {
                    self.preserve_clobbered_phys(p, *lock)?;
                }
                self.check_phys_gpr(p, mode)?
            }
            MReg::V(v) => match role {
                GprRole::Use => self.use_vreg(v, *lock)?,
                GprRole::Def => {
                    self.ensure_vreg_slot(v);
                    let pinned = *self.pinned_reg.as_slice().get(to_idx(v.0)).ok_or(INVALID_SLOT)?;
                    if pinned != NONE_REG {
                        u32::from(pinned)
                    } else {
                        self.alloc_local_reg(*lock)?
                    }
                }
            },
        };
        if r < 31 {
            *lock |= 1u32 << r;
        }
        Ok(r)
    }

    fn finish_use(&mut self, m: MReg) -> Result<(), TierError> {
        if let MReg::V(v) = m {
            let vi = to_idx(v.0);
            let uses = self.rem_uses.as_mut_slice().get_mut(vi).ok_or(INVALID_SLOT)?;
            if *uses != u32::MAX {
                *uses = uses.checked_sub(1).ok_or(TierError::Refused {
                    tier: TierName::Fast, inst: None, what: "TPDE operand read after last use",
                })?;
                if *uses == 0 && *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)? == NONE_REG {
                    let r = *self.val_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                    if r != NONE_REG {
                        *self.regs.get_mut(usize::from(r)).ok_or(INVALID_SLOT)? = RegSlot::EMPTY;
                        *self.val_reg.as_mut_slice().get_mut(vi).ok_or(INVALID_SLOT)? = NONE_REG;
                    }
                }
            }
        }
        Ok(())
    }

    fn finish_def(&mut self, m: MReg, reg: Reg) -> Result<(), TierError> {
        match m {
            MReg::P(p) => self.clear_phys_binding(p)?,
            MReg::V(v) => {
                let vi = to_idx(v.0);
                if *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)? == NONE_REG && *self.rem_uses.as_slice().get(vi).ok_or(INVALID_SLOT)? > 0 {
                    // Release any stale local slot previously holding `v`.
                    let prev = *self.val_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                    if prev != NONE_REG && u32::from(prev) != reg {
                        *self.regs.get_mut(usize::from(prev)).ok_or(INVALID_SLOT)? = RegSlot::EMPTY;
                    }
                    self.bind_local(reg, v.0, true)?;
                }
            }
        }
        Ok(())
    }

    fn current_loc(&mut self, m: MReg) -> Result<MoveLoc, TierError> {
        match m {
            MReg::P(p) => Ok(MoveLoc::Reg(self.check_phys_gpr(p, Reg31::Zr)?)),
            MReg::V(v) => {
                self.ensure_vreg_slot(v);
                let vi = to_idx(v.0);
                let pinned = *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                if pinned != NONE_REG {
                    return Ok(MoveLoc::Reg(u32::from(pinned)));
                }
                let cur = *self.val_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                if cur != NONE_REG {
                    return Ok(MoveLoc::Reg(u32::from(cur)));
                }
                Ok(MoveLoc::Spill(self.ensure_spill_slot(vi)?))
            }
        }
    }

    fn emit_single_move(&mut self, dst: MoveLoc, src: MoveLoc) -> Result<(), TierError> {
        if dst == src {
            return Ok(());
        }
        match (dst, src) {
            (MoveLoc::Reg(d), MoveLoc::Reg(s)) => self.put(enc::mov(d, s)),
            (MoveLoc::Reg(d), MoveLoc::Spill(off)) => self.ld_sp(d, off),
            (MoveLoc::Spill(off), MoveLoc::Reg(s)) => self.st_sp(s, off, FAR_TMP)?,
            (MoveLoc::Spill(d_off), MoveLoc::Spill(s_off)) => {
                self.ld_sp(VAL_TMP, s_off);
                self.st_sp(VAL_TMP, d_off, FAR_TMP)?;
            }
        }
        Ok(())
    }

    fn emit_parallel_moves(&mut self) -> Result<(), TierError> {
        // Drain chains starting at unread destinations, following each source
        // just as its last reader disappears. What remains is disjoint cycles.
        let base = self.spill_base;
        for cycles in [false, true] {
            for i in 0..self.moves.len() {
                let start = *self.moves.as_slice().get(i).ok_or(INVALID_SLOT)?;
                let state = *self.copy_locations.as_slice().get(start.index(base)).ok_or(INVALID_SLOT)?;
                if state.source.is_none() || (!cycles && state.readers != 0) {
                    continue;
                }
                if cycles {
                    self.emit_single_move(MoveLoc::Reg(CYCLE_TMP), start)?;
                }
                let mut dst = start;
                while let Some(src) = self.copy_locations.as_mut_slice().get_mut(dst.index(base)).ok_or(INVALID_SLOT)?.source.take() {
                    let si = src.index(base);
                    let source = self.copy_locations.as_mut_slice().get_mut(si).ok_or(INVALID_SLOT)?;
                    source.readers = source.readers.checked_sub(1).ok_or(INVALID_SLOT)?;
                    let readers = source.readers;
                    if cycles && src == start {
                        self.emit_single_move(dst, MoveLoc::Reg(CYCLE_TMP))?;
                        break;
                    }
                    self.emit_single_move(dst, src)?;
                    if !cycles && readers != 0 {
                        break;
                    }
                    dst = src;
                }
            }
        }
        Ok(())
    }

    fn record_notes(&mut self, at: u32, notes: &[MNoteKind]) {
        for &note in notes {
            if let MNoteKind::Reloc { kind, target, addend } = note {
                with alloc = self.out.allocator() { self.out.relocs.push(Reloc { at, in_relro: false, kind, target, addend }); }
            }
        }
    }

    fn emit_branch_to(&mut self, word: u32, field: Field, target: MBlock) {
        let at = self.here();
        with alloc = self.out.allocator() {
            if self.fixups.is_empty() {
                self.fixups.0.reserve(32);
            }
            self.fixups.0.push(BranchFixup { at, field, target_block: target.0 });
        };
        self.put(word);
    }

    /// A writeback base is also a definition. Spill a live local sharing a
    /// physical base before the instruction changes the register's contents.
    fn prepare_writeback(&mut self, base: MReg, lock: u32) -> Result<(), TierError> {
        match base {
            MReg::P(p) => {
                self.preserve_clobbered_phys(p, lock)?;
                self.clear_phys_binding(p)?;
            }
            MReg::V(v) => {
                let r = *self.val_reg.as_slice().get(to_idx(v.0)).ok_or(INVALID_SLOT)?;
                if r != NONE_REG {
                    self.regs.get_mut(usize::from(r)).ok_or(INVALID_SLOT)?.dirty = true;
                }
            }
        }
        Ok(())
    }

    fn resolve_addr(
        &mut self,
        addr: AddrMode,
        lock: &mut u32,
    ) -> Result<(ResolvedAddr, [Option<MReg>; 2], Option<MReg>), TierError> {
        match addr {
            AddrMode::BaseOff { base, off } => {
                let rn = self.gpr(base, GprRole::Use, Reg31::Sp, lock)?;
                Ok((ResolvedAddr::BaseOff { rn, off }, [Some(base), None], None))
            }
            AddrMode::ScaledIdx { base, idx, shift } => {
                let rn = self.gpr(base, GprRole::Use, Reg31::Sp, lock)?;
                let rm = self.gpr(idx, GprRole::Use, Reg31::Zr, lock)?;
                Ok((ResolvedAddr::ScaledIdx { rn, rm, shift }, [Some(base), Some(idx)], None))
            }
            AddrMode::UxtwIdx { base, idx, shift } => {
                let rn = self.gpr(base, GprRole::Use, Reg31::Sp, lock)?;
                let rm = self.gpr(idx, GprRole::Use, Reg31::Zr, lock)?;
                Ok((ResolvedAddr::UxtwIdx { rn, rm, shift }, [Some(base), Some(idx)], None))
            }
            AddrMode::PostIdx { base, off } => {
                let rn = self.gpr(base, GprRole::Use, Reg31::Sp, lock)?;
                Ok((ResolvedAddr::PostIdx { rn, off }, [Some(base), None], Some(base)))
            }
            AddrMode::PreIdx { base, off } => {
                let rn = self.gpr(base, GprRole::Use, Reg31::Sp, lock)?;
                Ok((ResolvedAddr::PreIdx { rn, off }, [Some(base), None], Some(base)))
            }
        }
    }

    fn encode_mem_word(
        &mut self,
        rt: Reg,
        addr: ResolvedAddr,
        size: MemSize,
        is_load: bool,
        signed: bool,
    ) -> Result<u32, TierError> {
        let Some(enc_sz) = size.to_enc_size() else {
            return Err(TierError::Refused {
                tier: TierName::Fast,
                inst: None,
                what: "DirectEncodeSink does not support 128-bit memory ops",
            });
        };
        if size.is_fp_or_vec() {
            return Err(TierError::Refused {
                tier: TierName::Fast,
                inst: None,
                what: "DirectEncodeSink does not support FP/SIMD memory ops",
            });
        }
        // Only sub-64-bit loads have a signed 64-bit form (`ldrsb`/`ldrsh`/`ldrsw`);
        // setting `opc = 10` on `size = 11` (`X64`) would turn `ldr` into `prfm`.
        let apply_signed = |w: u32| -> u32 {
            if signed && is_load && size != MemSize::X64 {
                (w & !(0b11u32 << 22)) | (0b10u32 << 22)
            } else {
                w
            }
        };
        match addr {
            ResolvedAddr::BaseOff { rn, off } => {
                let bytes = i32::try_from(size.byte_size()).unwrap_or(8);
                let word = if off >= 0 && (off % bytes) == 0 && (off / bytes) <= 4095 {
                    let imm12 = u32::try_from(off / bytes).unwrap_or(0);
                    if is_load { enc::ldr(enc_sz, rt, rn, imm12) } else { enc::str(enc_sz, rt, rn, imm12) }
                } else if (-256..=255).contains(&off) {
                    if is_load { enc::ldur(enc_sz, rt, rn, off) } else { enc::stur(enc_sz, rt, rn, off) }
                } else {
                    if rn == FAR_TMP || (!is_load && rt == FAR_TMP) {
                        return Err(TierError::Refused {
                            tier: TierName::Fast, inst: None, what: "far address aliases X16",
                        });
                    }
                    self.emit_mov_imm(FAR_TMP, i64::from(off).cast_unsigned(), true);
                    // Extended ADD with UXTX reads SP for Rn=31; shifted ADD reads XZR.
                    self.put(enc::add_uxtb(FAR_TMP, rn, FAR_TMP) | (0b011 << 13));
                    if is_load { enc::ldr(enc_sz, rt, FAR_TMP, 0) } else { enc::str(enc_sz, rt, FAR_TMP, 0) }
                };
                Ok(apply_signed(word))
            }
            ResolvedAddr::ScaledIdx { rn, rm, shift } => {
                let scaled = shift != 0;
                let word = match (is_load, scaled) {
                    (true, true) => enc::ldr_reg_scaled(enc_sz, rt, rn, rm),
                    (true, false) => enc::ldr_reg(enc_sz, rt, rn, rm),
                    (false, true) => enc::str_reg_scaled(enc_sz, rt, rn, rm),
                    (false, false) => enc::str_reg(enc_sz, rt, rn, rm),
                };
                Ok(apply_signed(word))
            }
            ResolvedAddr::UxtwIdx { rn, rm, shift } => {
                let scaled = shift != 0;
                let word = match (is_load, scaled) {
                    (true, true) => enc::ldr_reg_uxtw_scaled(enc_sz, rt, rn, rm),
                    (true, false) => enc::ldr_reg_uxtw(enc_sz, rt, rn, rm),
                    (false, true) => enc::str_reg_uxtw_scaled(enc_sz, rt, rn, rm),
                    (false, false) => enc::str_reg_uxtw(enc_sz, rt, rn, rm),
                };
                Ok(apply_signed(word))
            }
            ResolvedAddr::PostIdx { rn, off } | ResolvedAddr::PreIdx { rn, off } => {
                if rn != SP && rn == rt {
                    return Err(TierError::Refused {
                        tier: TierName::Fast, inst: None, what: "overlapping TPDE memory writeback",
                    });
                }
                let simm9 = i32::from(off);
                if !(-256..=255).contains(&simm9) {
                    return Err(TierError::Refused {
                        tier: TierName::Fast,
                        inst: None,
                        what: "writeback memory offset out of simm9 range",
                    });
                }
                let is_post = matches!(addr, ResolvedAddr::PostIdx { .. });
                let wb_bits: u32 = if is_post { 0x0400 } else { 0x0c00 };
                let word = if size == MemSize::X64 && is_post {
                    if is_load { enc::ldr_post(rt, rn, simm9) } else { enc::str_post(rt, rn, simm9) }
                } else if is_load {
                    enc::ldur(enc_sz, rt, rn, simm9) | wb_bits
                } else {
                    enc::stur(enc_sz, rt, rn, simm9) | wb_bits
                };
                Ok(apply_signed(word))
            }
        }
    }
}

impl<'a> MInstSink<'a> for DirectEncodeSink<'a> {
    type Output = DirectEncodeOut<'a>;
    type Error = TierError;

    #[inline]
    fn alloc_vreg(&mut self, class: VRegClass) -> VReg {
        self.alloc_temp_vreg(class, u32::MAX)
    }

    #[inline]
    fn alloc_temp_vreg(&mut self, _class: VRegClass, uses: u32) -> VReg {
        let id = u32::try_from(self.pinned_reg.len()).unwrap_or(u32::MAX);
        self.push_vreg_slot(uses);
        VReg(id)
    }

    #[inline]
    fn note_extra_uses(&mut self, reg: MReg, extra: u32) {
        if extra == 0 {
            return;
        }
        if let MReg::V(v) = reg {
            self.ensure_vreg_slot(v);
            let vi = to_idx(v.0);
            if let Some(uses) = self.rem_uses.as_mut_slice().get_mut(vi) {
                *uses = uses.saturating_add(extra);
            }
        }
    }

    #[inline]
    fn new_block(&mut self, _align16: bool) -> MBlock {
        let id = u32::try_from(self.block_at.len()).unwrap_or(u32::MAX);
        with alloc = self.out.allocator() {
            self.block_at.0.push(NONE);
        };
        MBlock(id)
    }

    fn begin_block(&mut self, block: MBlock, align16: bool) -> Result<(), Self::Error> {
        if self.cur_block.is_some() {
            self.end_block()?;
        }
        let bi = to_idx(block.0);
        with alloc = self.out.allocator() {
            while self.block_at.len() <= bi {
                self.block_at.0.push(NONE);
            }
        };
        if align16 {
            while (self.out.code.len() & 15) != 0 {
                self.put(enc::nop());
            }
        }
        let here = self.here();
        *self.block_at.as_mut_slice().get_mut(bi).ok_or(INVALID_SLOT)? = here;
        self.cur_block = Some(block);
        Ok(())
    }

    fn end_block(&mut self) -> Result<(), Self::Error> {
        if self.cur_block.take().is_some() {
            self.flush_dirty_live_locals(0)?;
            self.clear_local_regs()?;
        }
        Ok(())
    }

    fn emit_parallel_copy(
        &mut self,
        pairs: &[(MReg, MReg)],
        _flags: MInstFlags,
    ) -> Result<(), Self::Error> {
        if pairs.is_empty() {
            return Ok(());
        }
        // Decrement source VReg uses before flushing so values dying at this copy are not spilled.
        for &(_, src) in pairs {
            if let MReg::V(v) = src {
                let vi = to_idx(v.0);
                if vi < self.pinned_reg.len() {
                    let uses = self.rem_uses.as_mut_slice().get_mut(vi).ok_or(INVALID_SLOT)?;
                    if *uses == u32::MAX {
                        continue;
                    }
                    *uses = uses.checked_sub(1).ok_or(TierError::Refused {
                        tier: TierName::Fast, inst: None, what: "TPDE parallel copy after last use",
                    })?;
                }
            }
        }
        self.flush_dirty_live_locals(0)?;

        self.moves.0.clear();
        for &(dst, src) in pairs {
            let src_loc = self.current_loc(src)?;
            let dst_loc = match dst {
                MReg::P(p) => MoveLoc::Reg(self.check_phys_gpr(p, Reg31::Zr)?),
                MReg::V(v) => {
                    self.ensure_vreg_slot(v);
                    let vi = to_idx(v.0);
                    let pinned = *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                    if pinned != NONE_REG {
                        MoveLoc::Reg(u32::from(pinned))
                    } else {
                        MoveLoc::Spill(self.ensure_spill_slot(vi)?)
                    }
                }
            };
            if dst_loc == src_loc {
                continue;
            }
            let di = dst_loc.index(self.spill_base);
            let si = src_loc.index(self.spill_base);
            if matches!(di, 15..=17 | 31) || matches!(si, 15..=17) {
                return Err(TierError::Refused {
                    tier: TierName::Fast, inst: None, what: "parallel copy uses reserved register",
                });
            }
            with alloc = self.out.allocator() {
                while self.copy_locations.len() <= di.max(si) {
                    self.copy_locations.0.push(CopyLocation::default());
                }
                if self.moves.is_empty() {
                    self.moves.0.reserve(pairs.len());
                }
                self.moves.0.push(dst_loc);
            };
            if self.copy_locations.as_slice().get(di).ok_or(INVALID_SLOT)?.source.is_some() {
                return Err(TierError::Refused {
                    tier: TierName::Fast, inst: None, what: "parallel copy repeats destination",
                });
            }
            self.copy_locations.as_mut_slice().get_mut(di).ok_or(INVALID_SLOT)?.source = Some(src_loc);
            let source = self.copy_locations.as_mut_slice().get_mut(si).ok_or(INVALID_SLOT)?;
            source.readers = source.readers.checked_add(1).ok_or(INVALID_SLOT)?;
        }
        self.emit_parallel_moves()?;

        // Invalidate stale caller-saved bindings overwritten by physical or spilled destinations,
        // and immediately reclaim caller-saved regs held by dying source VRegs.
        for &(dst, src) in pairs {
            if let MReg::V(v) = src {
                let vi = to_idx(v.0);
                if vi < self.pinned_reg.len() && *self.rem_uses.as_slice().get(vi).ok_or(INVALID_SLOT)? == 0 && *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)? == NONE_REG {
                    let r = *self.val_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                    if r != NONE_REG {
                        *self.regs.get_mut(usize::from(r)).ok_or(INVALID_SLOT)? = RegSlot::EMPTY;
                        *self.val_reg.as_mut_slice().get_mut(vi).ok_or(INVALID_SLOT)? = NONE_REG;
                    }
                }
            }
            match dst {
                MReg::P(p) => self.clear_phys_binding(p)?,
                MReg::V(v) => {
                    let vi = to_idx(v.0);
                    if *self.pinned_reg.as_slice().get(vi).ok_or(INVALID_SLOT)? == NONE_REG {
                        let r = *self.val_reg.as_slice().get(vi).ok_or(INVALID_SLOT)?;
                        if r != NONE_REG {
                            *self.regs.get_mut(usize::from(r)).ok_or(INVALID_SLOT)? = RegSlot::EMPTY;
                            *self.val_reg.as_mut_slice().get_mut(vi).ok_or(INVALID_SLOT)? = NONE_REG;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn emit_inst(
        &mut self,
        op: MOp,
        flags: MInstFlags,
        notes: &[MNoteKind],
    ) -> Result<(), Self::Error> {
        for note in notes {
            match note {
                MNoteKind::Reloc { .. } | MNoteKind::Volatile | MNoteKind::CallClobbers { .. } => {}
                MNoteKind::Trap { .. } | MNoteKind::Unwind { .. }
                | MNoteKind::JumpTableAnchor { .. } | MNoteKind::LocalStub { .. } => {
                    return Err(TierError::Refused {
                        tier: TierName::Fast, inst: None, what: "unsupported TPDE instruction metadata",
                    });
                }
            }
        }
        // Streamed instructions bypass mverify. Reject invalid fields before
        // changing liveness or emitting a spill for any operand.
        let bits = |wide: bool| if wide { 64u8 } else { 32u8 };
        let invalid = TierError::Refused {
            tier: TierName::Fast, inst: None, what: "out-of-range TPDE instruction field",
        };
        match op {
            MOp::AddImm { imm12, .. } | MOp::SubImm { imm12, .. } | MOp::CmpImm { imm12, .. }
                if imm12 > 4095 => return Err(invalid),
            MOp::AddReg { shift, wide, .. } | MOp::SubReg { shift, wide, .. }
            | MOp::LogicalReg { shift, wide, .. } | MOp::Mvn { shift, wide, .. }
            | MOp::CmpReg { shift, wide, .. }
                if shift.is_some_and(|sh| sh.amount() >= bits(wide)) => return Err(invalid),
            MOp::Ubfm { immr, imms, wide, .. } | MOp::Sbfm { immr, imms, wide, .. }
                if immr >= bits(wide) || imms >= bits(wide) => return Err(invalid),
            MOp::Bfxil { lsb, width, wide, .. }
                if width == 0 || lsb.saturating_add(width) > bits(wide) => return Err(invalid),
            MOp::Extr { lsb, wide, .. } if lsb >= bits(wide) => return Err(invalid),
            MOp::CcmpImm { imm5, nzcv, .. } if imm5 > 31 || nzcv > 15 => return Err(invalid),
            MOp::CcmpReg { nzcv, .. } if nzcv > 15 => return Err(invalid),
            MOp::Tbz { bit, .. } | MOp::Tbnz { bit, .. } if bit >= 64 => return Err(invalid),
            MOp::Ldr { addr: AddrMode::ScaledIdx { shift, .. } | AddrMode::UxtwIdx { shift, .. }, size, .. }
            | MOp::Str { addr: AddrMode::ScaledIdx { shift, .. } | AddrMode::UxtwIdx { shift, .. }, size, .. }
                if shift != 0 && shift != size.scale_shift() => return Err(invalid),
            MOp::Bl | MOp::Blr { .. } if !self.emit_frame => {
                return Err(TierError::Refused {
                    tier: TierName::Fast, inst: None, what: "TPDE call requires a saved link register",
                });
            }
            MOp::BExt | MOp::Br { .. }
                if self.emit_frame && (matches!(op, MOp::BExt) || flags.contains(MInstFlags::CALL)) => {
                return Err(TierError::Refused {
                    tier: TierName::Fast, inst: None, what: "TPDE tail branch bypasses frame teardown",
                });
            }
            MOp::Mov { dst, src, wide } => {
                let mut lock = self.operand_locks(&[src, dst])?;
                let rm = self.gpr(src, GprRole::Use, Reg31::Zr, &mut lock)?;
                // If `src` is a dying local VReg already sitting in physical `dst`, skip spilling
                // `dst` before overwriting it (common for return values already in `X0`).
                let dying_in_place = matches!((dst, src),
                    (MReg::P(p), MReg::V(v))
                        if pool_gpr(p).and_then(|r| self.regs.get(usize::from(r))).is_some_and(|slot| slot.val == v.0)
                            && *self.rem_uses.as_slice().get(to_idx(v.0)).ok_or(INVALID_SLOT)? == 1
                );
                let rd = if dying_in_place {
                    rm
                } else {
                    self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?
                };
                let at = self.here();
                if rd != rm || !wide {
                    self.put(enc::sf(wide, enc::mov(rd, rm)));
                }
                self.record_notes(at, notes);
                self.finish_use(src)?;
                self.finish_def(dst, rd)?;
            }
            MOp::MovImm { dst, imm, wide } => {
                let mut lock = self.operand_locks(&[dst])?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.emit_mov_imm(rd, imm, wide);
                self.record_notes(at, notes);
                self.finish_def(dst, rd)?;
            }
            MOp::MovSp { dst, src } => {
                let mut lock = self.operand_locks(&[src, dst])?;
                let rn = self.gpr(src, GprRole::Use, Reg31::Sp, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Sp, &mut lock)?;
                let at = self.here();
                self.put(enc::add_imm(rd, rn, 0, false));
                self.record_notes(at, notes);
                self.finish_use(src)?;
                self.finish_def(dst, rd)?;
            }
            MOp::AddImm { dst, rn, imm12, shift12, wide, sets_flags } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Sp, &mut lock)?;
                let mode = Reg31::add_sub_dst(sets_flags);
                let rd = self.gpr(dst, GprRole::Def, mode, &mut lock)?;
                let at = self.here();
                let base = enc::add_imm(rd, n, u32::from(imm12), shift12);
                let word = if sets_flags { base | (1u32 << 29) } else { base };
                self.put(enc::sf(wide, word));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::SubImm { dst, rn, imm12, shift12, wide, sets_flags } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Sp, &mut lock)?;
                let mode = Reg31::add_sub_dst(sets_flags);
                let rd = self.gpr(dst, GprRole::Def, mode, &mut lock)?;
                let at = self.here();
                let word = if sets_flags {
                    enc::subs_imm(rd, n, u32::from(imm12), shift12)
                } else {
                    enc::sub_imm(rd, n, u32::from(imm12), shift12)
                };
                self.put(enc::sf(wide, word));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::AddReg { dst, rn, rm, shift, wide, sets_flags } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let base = if sets_flags { enc::adds(rd, n, m) } else { enc::add(rd, n, m) };
                self.put(enc::sf(wide, base | shift_bits(shift)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::SubReg { dst, rn, rm, shift, wide, sets_flags } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let base = if sets_flags { enc::subs(rd, n, m) } else { enc::sub(rd, n, m) };
                self.put(enc::sf(wide, base | shift_bits(shift)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::AddExt { dst, rn, rm, ext, wide, sets_flags } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Sp, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let mode = Reg31::add_sub_dst(sets_flags);
                let rd = self.gpr(dst, GprRole::Def, mode, &mut lock)?;
                let at = self.here();
                let base = match ext {
                    MExt::Uxtb => enc::add_uxtb(rd, n, m),
                    MExt::Uxth => enc::add_uxth(rd, n, m),
                    MExt::Uxtw => enc::add_uxtw(rd, n, m),
                    MExt::Sxtw => enc::add_uxtb(rd, n, m) | (0b110u32 << 13),
                };
                let word = if sets_flags { base | (1u32 << 29) } else { base };
                self.put(enc::sf(wide, word));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::SubExt { dst, rn, rm, ext, wide, sets_flags } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Sp, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let mode = Reg31::add_sub_dst(sets_flags);
                let rd = self.gpr(dst, GprRole::Def, mode, &mut lock)?;
                let at = self.here();
                let base = match ext {
                    MExt::Uxtb => enc::sub_uxtb(rd, n, m),
                    MExt::Uxth => enc::sub_uxth(rd, n, m),
                    MExt::Uxtw => enc::sub_uxtw(rd, n, m),
                    MExt::Sxtw => enc::sub_uxtb(rd, n, m) | (0b110u32 << 13),
                };
                let word = if sets_flags { base | (1u32 << 29) } else { base };
                self.put(enc::sf(wide, word));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::LogicalImm { dst, rn, imm, kind, wide } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let mode = match kind {
                    LogicalKind::Ands => Reg31::Zr,
                    LogicalKind::And | LogicalKind::Orr | LogicalKind::Eor => Reg31::Sp,
                };
                let rd = self.gpr(dst, GprRole::Def, mode, &mut lock)?;
                let width = if wide { 64 } else { 32 };
                let Some(raw_nrs) = enc::logical_imm(imm, width) else {
                    return Err(TierError::Refused {
                        tier: TierName::Fast,
                        inst: None,
                        what: "invalid AArch64 logical immediate",
                    });
                };
                let nrs = trunc_u32(raw_nrs);
                let at = self.here();
                let word = match kind {
                    LogicalKind::And => enc::and_imm_nrs(rd, n, nrs),
                    LogicalKind::Orr => enc::orr_imm_nrs(rd, n, nrs),
                    LogicalKind::Eor => enc::eor_imm_nrs(rd, n, nrs),
                    LogicalKind::Ands => enc::ands_imm(rd, n, nrs),
                };
                self.put(enc::sf(wide, word));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::LogicalReg { dst, rn, rm, shift, invert_rm, kind, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let base = match (kind, invert_rm) {
                    (LogicalKind::And, false) => enc::and(rd, n, m),
                    (LogicalKind::And, true) => enc::bic(rd, n, m),
                    (LogicalKind::Orr, false) => enc::orr(rd, n, m),
                    (LogicalKind::Orr, true) => enc::orn(rd, n, m),
                    (LogicalKind::Eor, false) => enc::eor(rd, n, m),
                    (LogicalKind::Eor, true) => enc::eon(rd, n, m),
                    (LogicalKind::Ands, false) => enc::ands(rd, n, m),
                    (LogicalKind::Ands, true) => enc::ands(rd, n, m) | (1u32 << 21),
                };
                self.put(enc::sf(wide, base | shift_bits(shift)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Mvn { dst, rm, shift, wide } => {
                let mut lock = self.operand_locks(&[rm, dst])?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let (sk, amt) = match shift {
                    Some(sh) => (sh.kind_bits(), u32::from(sh.amount())),
                    None => (0, 0),
                };
                let at = self.here();
                self.put(enc::mvn_shifted(wide, rd, m, sk, amt));
                self.record_notes(at, notes);
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::ShiftVar { dst, rn, rm, kind, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let base = match kind {
                    ShiftKind::Lsl => enc::lslv(rd, n, m),
                    ShiftKind::Lsr => enc::lsrv(rd, n, m),
                    ShiftKind::Asr => enc::asrv(rd, n, m),
                    ShiftKind::Ror => enc::rorv(rd, n, m),
                };
                self.put(enc::sf(wide, base));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Ubfm { dst, rn, immr, imms, wide } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let word = if wide {
                    enc::ubfm(rd, n, u32::from(immr), u32::from(imms))
                } else {
                    enc::ubfm_w(rd, n, u32::from(immr), u32::from(imms))
                };
                self.put(word);
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Sbfm { dst, rn, immr, imms, wide } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let word = if wide {
                    enc::sbfm(rd, n, u32::from(immr), u32::from(imms))
                } else {
                    enc::sbfm_w(rd, n, u32::from(immr), u32::from(imms))
                };
                self.put(word);
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Bfxil { dst, rn, lsb, width, wide } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                // `bfxil` is read-modify-write on `dst`: preserve `dst`'s existing bits first.
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                if let MReg::P(p) = dst {
                    self.preserve_clobbered_phys(p, lock)?;
                }
                let rd = self.gpr(dst, GprRole::Use, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::bfxil(wide, rd, n, u32::from(lsb), u32::from(width)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Extr { dst, rn, rm, lsb, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let word = if wide {
                    enc::extr(rd, n, m, u32::from(lsb))
                } else {
                    enc::extr_w(rd, n, m, u32::from(lsb))
                };
                self.put(word);
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Rbit { dst, rn, wide } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::rbit(rd, n)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Clz { dst, rn, wide } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::clz(rd, n)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Rev { dst, rn, wide } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(if wide { enc::rev(rd, n) } else { enc::rev_w(rd, n) });
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Mul { dst, rn, rm, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::mul(rd, n, m)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Madd { dst, rn, rm, ra, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, ra, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let a = self.gpr(ra, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::madd(rd, n, m, a)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_use(ra)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Msub { dst, rn, rm, ra, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, ra, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let a = self.gpr(ra, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::msub(rd, n, m, a)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_use(ra)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Umulh { dst, rn, rm } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::umulh(rd, n, m));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Smulh { dst, rn, rm } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::smulh(rd, n, m));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::CarryAddSub { dst, rn, rm, is_sub, sets_flags } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                let word = match (is_sub, sets_flags) {
                    (false, false) => enc::adc(rd, n, m),
                    (false, true) => enc::adcs(rd, n, m),
                    (true, false) => enc::sbc(rd, n, m),
                    (true, true) => enc::sbcs(rd, n, m),
                };
                self.put(word);
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Udiv { dst, rn, rm, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::udiv(rd, n, m)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Sdiv { dst, rn, rm, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::sdiv(rd, n, m)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Umin { dst, rn, rm, wide }
            | MOp::Umax { dst, rn, rm, wide }
            | MOp::Smin { dst, rn, rm, wide }
            | MOp::Smax { dst, rn, rm, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let unsigned = matches!(op, MOp::Umin { .. } | MOp::Umax { .. });
                let is_min = matches!(op, MOp::Umin { .. } | MOp::Smin { .. });
                let at = self.here();
                self.put(enc::sf(wide, enc::cssc_minmax(unsigned, is_min, rd, n, m)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::CmpImm { rn, imm12, shift12, wide } => {
                let mut lock = self.operand_locks(&[rn])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Sp, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::subs_imm(ZR, n, u32::from(imm12), shift12)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
            }
            MOp::CmpReg { rn, rm, shift, wide } => {
                let mut lock = self.operand_locks(&[rn, rm])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::cmp(n, m) | shift_bits(shift)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
            }
            MOp::TstImm { rn, imm, wide } => {
                let mut lock = self.operand_locks(&[rn])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let width = if wide { 64 } else { 32 };
                let Some(raw_nrs) = enc::logical_imm(imm, width) else {
                    return Err(TierError::Refused {
                        tier: TierName::Fast,
                        inst: None,
                        what: "invalid AArch64 tst immediate",
                    });
                };
                let at = self.here();
                self.put(enc::sf(wide, enc::ands_imm(ZR, n, trunc_u32(raw_nrs))));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
            }
            MOp::TstReg { rn, rm, wide } => {
                let mut lock = self.operand_locks(&[rn, rm])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::ands(ZR, n, m)));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
            }
            MOp::CcmpImm { rn, imm5, nzcv, cond, wide } => {
                let mut lock = self.operand_locks(&[rn])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(
                    wide,
                    enc::ccmp_imm(n, u32::from(imm5), u32::from(nzcv), cond.to_enc()),
                ));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
            }
            MOp::CcmpReg { rn, rm, nzcv, cond, wide } => {
                let mut lock = self.operand_locks(&[rn, rm])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::sf(wide, enc::ccmp_reg(n, m, u32::from(nzcv), cond.to_enc())));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
            }
            MOp::Csel { dst, rn, rm, cond, wide }
            | MOp::Csinc { dst, rn, rm, cond, wide }
            | MOp::Csinv { dst, rn, rm, cond, wide }
            | MOp::Csneg { dst, rn, rm, cond, wide } => {
                let mut lock = self.operand_locks(&[rn, rm, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                let m = self.gpr(rm, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let c = cond.to_enc();
                let at = self.here();
                let word = if matches!(op, MOp::Csel { .. }) {
                    enc::csel(rd, n, m, c)
                } else if matches!(op, MOp::Csinc { .. }) {
                    enc::csinc(rd, n, m, c)
                } else if matches!(op, MOp::Csinv { .. }) {
                    enc::csinv(rd, n, m, c)
                } else {
                    enc::csneg(rd, n, m, c)
                };
                self.put(enc::sf(wide, word));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_use(rm)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Ldr { dst, addr, size, signed } => {
                let mut lock = self.memory_locks(dst, addr)?;
                // Resolve address uses BEFORE allocating `dst` so `dst` never evicts or aliases `addr`.
                let (resolved, used, wb_base) = self.resolve_addr(addr, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let word = self.encode_mem_word(rd, resolved, size, true, signed)?;
                if let Some(base) = wb_base {
                    if base == dst {
                        return Err(TierError::Refused {
                            tier: TierName::Fast, inst: None, what: "overlapping TPDE Ldr outputs",
                        });
                    }
                    self.prepare_writeback(base, lock)?;
                }
                let at = self.here();
                self.put(word);
                self.record_notes(at, notes);
                for u in used.into_iter().flatten() {
                    self.finish_use(u)?;
                }
                self.finish_def(dst, rd)?;
            }
            MOp::Str { src, addr, size } => {
                let mut lock = self.memory_locks(src, addr)?;
                let rt = self.gpr(src, GprRole::Use, Reg31::Zr, &mut lock)?;
                let (resolved, used, wb_base) = self.resolve_addr(addr, &mut lock)?;
                let word = self.encode_mem_word(rt, resolved, size, false, false)?;
                if let Some(base) = wb_base {
                    self.prepare_writeback(base, lock)?;
                }
                let at = self.here();
                self.put(word);
                self.record_notes(at, notes);
                self.finish_use(src)?;
                for u in used.into_iter().flatten() {
                    self.finish_use(u)?;
                }
            }
            MOp::Ldp { dst0, dst1, base, off, size, post_idx, pre_idx } => {
                if dst0 == dst1 {
                    return Err(TierError::Refused {
                        tier: TierName::Fast, inst: None, what: "Ldp destination registers alias",
                    });
                }
                let mut lock = self.operand_locks(&[base, dst0, dst1])?;
                let rn = self.gpr(base, GprRole::Use, Reg31::Sp, &mut lock)?;
                let r0 = self.gpr(dst0, GprRole::Def, Reg31::Zr, &mut lock)?;
                let r1 = self.gpr(dst1, GprRole::Def, Reg31::Zr, &mut lock)?;
                if r0 == r1 {
                    return Err(TierError::Refused {
                        tier: TierName::Fast, inst: None, what: "Ldp destination registers alias",
                    });
                }
                if (pre_idx || post_idx) && rn != SP
                    && (base == dst0 || base == dst1 || rn == r0 || rn == r1)
                {
                    return Err(TierError::Refused {
                        tier: TierName::Fast, inst: None, what: "overlapping TPDE Ldp writeback",
                    });
                }
                let off32 = pair_offset(off, size, post_idx, pre_idx)?;
                let word = match size {
                    MemSize::X64 => set_pair_mode(enc::ldp_off(r0, r1, rn, off32), post_idx, pre_idx),
                    MemSize::W32 => set_pair_mode(enc::ldp_w_off(r0, r1, rn, off32), post_idx, pre_idx),
                    MemSize::B8 | MemSize::H16 | MemSize::S32 | MemSize::D64 | MemSize::Q128 => {
                        return Err(TierError::Refused {
                            tier: TierName::Fast,
                            inst: None,
                            what: "DirectEncodeSink Ldp supports only X64/W32",
                        });
                    }
                };
                if post_idx || pre_idx {
                    self.prepare_writeback(base, lock)?;
                }
                let at = self.here();
                self.put(word);
                self.record_notes(at, notes);
                self.finish_use(base)?;
                self.finish_def(dst0, r0)?;
                self.finish_def(dst1, r1)?;
            }
            MOp::Stp { src0, src1, base, off, size, post_idx, pre_idx } => {
                let mut lock = self.operand_locks(&[src0, src1, base])?;
                let r0 = self.gpr(src0, GprRole::Use, Reg31::Zr, &mut lock)?;
                let r1 = self.gpr(src1, GprRole::Use, Reg31::Zr, &mut lock)?;
                let rn = self.gpr(base, GprRole::Use, Reg31::Sp, &mut lock)?;
                if (pre_idx || post_idx) && rn != SP && (rn == r0 || rn == r1) {
                    return Err(TierError::Refused {
                        tier: TierName::Fast, inst: None, what: "overlapping TPDE Stp writeback",
                    });
                }
                let off32 = pair_offset(off, size, post_idx, pre_idx)?;
                let word = match size {
                    MemSize::X64 => set_pair_mode(enc::stp_off(r0, r1, rn, off32), post_idx, pre_idx),
                    MemSize::W32 => set_pair_mode(enc::stp_w_off(r0, r1, rn, off32), post_idx, pre_idx),
                    MemSize::B8 | MemSize::H16 | MemSize::S32 | MemSize::D64 | MemSize::Q128 => {
                        return Err(TierError::Refused {
                            tier: TierName::Fast,
                            inst: None,
                            what: "DirectEncodeSink Stp supports only X64/W32",
                        });
                    }
                };
                if post_idx || pre_idx {
                    self.prepare_writeback(base, lock)?;
                }
                let at = self.here();
                self.put(word);
                self.record_notes(at, notes);
                self.finish_use(src0)?;
                self.finish_use(src1)?;
                self.finish_use(base)?;
            }
            MOp::Adrp { dst } => {
                let mut lock = self.operand_locks(&[dst])?;
                // No spill may split a pinned ADRP pair or the GOT call recognizer's
                // contiguous ADRP, LDR and BLR. A clean victim needs no store.
                if notes.iter().any(|n| matches!(n, MNoteKind::Reloc {
                    kind: RelocKind::GotPage21 | RelocKind::Page21, ..
                })) {
                    self.flush_dirty_live_locals(0)?;
                }
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                let at = self.here();
                self.put(enc::adrp(rd, 0));
                self.record_notes(at, notes);
                self.finish_def(dst, rd)?;
            }
            MOp::AddLo12 { dst, rn } => {
                let mut lock = self.operand_locks(&[rn, dst])?;
                let n = self.gpr(rn, GprRole::Use, Reg31::Sp, &mut lock)?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Sp, &mut lock)?;
                let at = self.here();
                self.put(enc::add_imm(rd, n, 0, false));
                self.record_notes(at, notes);
                self.finish_use(rn)?;
                self.finish_def(dst, rd)?;
            }
            MOp::Bl => {
                self.flush_dirty_live_locals(0)?;
                let at = self.here();
                self.put(enc::bl(0));
                self.record_notes(at, notes);
                self.clear_local_regs()?;
            }
            MOp::BExt => {
                self.flush_dirty_live_locals(0)?;
                let at = self.here();
                self.put(enc::b(0));
                self.record_notes(at, notes);
                self.clear_local_regs()?;
            }
            MOp::Blr { target } => {
                let mut lock = self.operand_locks(&[target])?;
                let rt = self.gpr(target, GprRole::Use, Reg31::Zr, &mut lock)?;
                self.finish_use(target)?;
                self.flush_dirty_live_locals(lock)?;
                let at = self.here();
                self.put(enc::blr(rt));
                self.record_notes(at, notes);
                self.clear_local_regs()?;
            }
            MOp::Br { target } => {
                let mut lock = self.operand_locks(&[target])?;
                let rt = self.gpr(target, GprRole::Use, Reg31::Zr, &mut lock)?;
                self.finish_use(target)?;
                self.flush_dirty_live_locals(lock)?;
                let at = self.here();
                self.put(enc::br(rt));
                self.record_notes(at, notes);
                self.clear_local_regs()?;
            }
            MOp::B { target } => {
                self.flush_dirty_live_locals(0)?;
                self.emit_branch_to(enc::b(0), Field::Imm26, target);
                self.clear_local_regs()?;
            }
            MOp::BCond { cond, target } => {
                // `str` / `add_imm` (non-S) never modify NZCV flags!
                self.flush_dirty_live_locals(0)?;
                if matches!(cond, MCond::Al | MCond::Nv) {
                    self.emit_branch_to(enc::b(0), Field::Imm26, target);
                    self.clear_local_regs()?;
                } else {
                    self.emit_branch_to(enc::b_cond(cond.to_enc(), 0), Field::Imm19, target);
                }
            }
            MOp::Cbz { rt, target, wide } => {
                let mut lock = self.operand_locks(&[rt])?;
                let r = self.gpr(rt, GprRole::Use, Reg31::Zr, &mut lock)?;
                self.finish_use(rt)?;
                self.flush_dirty_live_locals(lock)?;
                self.emit_branch_to(enc::sf(wide, enc::cbz(r, 0)), Field::Imm19, target);
            }
            MOp::Cbnz { rt, target, wide } => {
                let mut lock = self.operand_locks(&[rt])?;
                let r = self.gpr(rt, GprRole::Use, Reg31::Zr, &mut lock)?;
                self.finish_use(rt)?;
                self.flush_dirty_live_locals(lock)?;
                self.emit_branch_to(enc::sf(wide, enc::cbnz(r, 0)), Field::Imm19, target);
            }
            MOp::Tbz { rt, bit, target } => {
                let mut lock = self.operand_locks(&[rt])?;
                let r = self.gpr(rt, GprRole::Use, Reg31::Zr, &mut lock)?;
                self.finish_use(rt)?;
                self.flush_dirty_live_locals(lock)?;
                self.emit_branch_to(enc::tbz(r, u32::from(bit), 0), Field::Imm14, target);
            }
            MOp::Tbnz { rt, bit, target } => {
                let mut lock = self.operand_locks(&[rt])?;
                let r = self.gpr(rt, GprRole::Use, Reg31::Zr, &mut lock)?;
                self.finish_use(rt)?;
                self.flush_dirty_live_locals(lock)?;
                self.emit_branch_to(enc::tbnz(r, u32::from(bit), 0), Field::Imm14, target);
            }
            MOp::Ret => {
                self.clear_local_regs()?;
                if self.emit_frame {
                    self.emit_epilogue();
                } else {
                    self.put(enc::ret());
                }
            }
            MOp::Brk { imm } => {
                self.clear_local_regs()?;
                let at = self.here();
                self.put(enc::brk(u32::from(imm)));
                self.record_notes(at, notes);
            }
            MOp::Udf => {
                self.clear_local_regs()?;
                let at = self.here();
                self.put(0);
                self.record_notes(at, notes);
            }
            MOp::Nop => {
                let at = self.here();
                self.put(enc::nop());
                self.record_notes(at, notes);
            }
            // Popcnt's sole SIMD temporary is fixed, caller-saved V30. It never
            // reaches an allocator, spill, block boundary or call.
            MOp::FpAlu {
                op: crate::opt::mfunc::FpAluOp::MovFromGpr, dst, rn, rm: None, ra: None, double,
            } if dst == MReg::vec(30) => {
                let mut lock = self.operand_locks(&[rn])?;
                let src = self.gpr(rn, GprRole::Use, Reg31::Zr, &mut lock)?;
                // The S write clears the upper four bytes before CNT reads all eight.
                self.put(if double { enc::fmov_to_d(30, src) } else { enc::fmov_to_s(30, src) });
                self.finish_use(rn)?;
            }
            MOp::FpAlu {
                op: crate::opt::mfunc::FpAluOp::MovToGpr, dst, rn, rm: None, ra: None, double: true,
            } if rn == MReg::vec(30) => {
                let mut lock = self.operand_locks(&[dst])?;
                let rd = self.gpr(dst, GprRole::Def, Reg31::Zr, &mut lock)?;
                self.put(enc::fmov_from_d(rd, 30));
                self.finish_def(dst, rd)?;
            }
            MOp::RawWord { word, .. } if word == enc::cnt_8b(30, 30) || word == enc::addv_8b(30, 30) => {
                let at = self.here();
                self.put(word);
                self.record_notes(at, notes);
            }
            // Explicit refusal for unsupported MOp families (Rule 3: zero silent fallbacks).
            MOp::RawWord { .. }
            | MOp::FpAlu { .. }
            | MOp::FpCmp { .. }
            | MOp::Fcsel { .. }
            | MOp::VecAlu { .. }
            | MOp::AdrTable { .. }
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
            | MOp::ParallelCopy { .. } => {
                return Err(TierError::Refused {
                    tier: TierName::Fast,
                    inst: None,
                    what: "MOp outside DirectEncodeSink scalar AArch64 subset",
                });
            }
        }
        Ok(())
    }

    fn finish(self) -> Result<Self::Output, Self::Error> {
        let (mut emitted, stats) = self.finish_emitted()?;
        if emitted.targets.iter().any(|t| !t.space.is_outside()) {
            declare(&mut emitted, &BasicDeclares)
                .map_err(|error| TierError::Record { tier: TierName::Fast, error })?;
        }
        let sealed =
            seal(emitted).map_err(|error| TierError::Record { tier: TierName::Fast, error })?;
        Ok(DirectEncodeOut { sealed, stats })
    }
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok, must_ok_msg, must_some};
    use blaze_own::{Alloc, Vec};
    use blaze_tier::record::{RelocKind, encode, read};
    use blaze_tier::{Arch, Machine, Os};

    use super::{
        DirectEncodeOpts, DirectEncodeSink, MFuncSink, MInstSink, TpdeLivenessPlan,
        VRegLivenessSpec, supports_tpde_stream,
    };
    use crate::opt::mfunc::{
        AddrMode, DEFAULT_RET_LIVE_GPRS, MCond, MFuncOpts, MInstFlags, MNoteKind, MOp, MReg,
        MemSize, PReg, VReg, VRegClass, mverify,
    };

    fn arm64_machine() -> Machine {
        Machine {
            arch: Arch::Arm64,
            os: if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux },
            features: Machine::LSE,
        }
    }

    struct NoNames;
    impl blaze_tier::Names for NoNames {
        fn name(&self, _: blaze_tier::Outside) -> Option<blaze_tier::Named<'_>> {
            None
        }

        fn routines(&self) -> blaze_tier::RoutinePlaces {
            blaze_tier::RoutinePlaces::NONE
        }
    }

    /// Streams `sum(n) = 1 + 2 + .. + n` with loop-header φs `(v_i, v_acc)` and loop-invariant
    /// `v_n` through ANY `<S: MInstSink>` (zero duplication between Opt `MFuncSink` and Fast
    /// `DirectEncodeSink`!).
    fn stream_sum_loop<'a, S: MInstSink<'a>>(
        sink: &mut S,
        v_n: VReg,
        v_i: VReg,
        v_acc: VReg,
        v_one: VReg,
        v_zero: VReg,
        v_acc2: VReg,
        v_i2: VReg,
    ) -> Result<(), S::Error> {
        let b_entry = sink.new_block(false);
        let b_head = sink.new_block(true);
        let b_body = sink.new_block(false);
        let b_exit = sink.new_block(false);

        // entry: i = 1, acc = 0 -> jump head
        sink.begin_block(b_entry, false)?;
        sink.emit_inst(MOp::MovImm { dst: MReg::V(v_one), imm: 1, wide: true }, MInstFlags::NONE, &[])?;
        sink.emit_inst(MOp::MovImm { dst: MReg::V(v_zero), imm: 0, wide: true }, MInstFlags::NONE, &[])?;
        sink.emit_parallel_copy(
            &[(MReg::V(v_i), MReg::V(v_one)), (MReg::V(v_acc), MReg::V(v_zero))],
            MInstFlags::NONE,
        )?;
        sink.emit_inst(MOp::B { target: b_head }, MInstFlags::TERMINATOR, &[])?;
        sink.end_block()?;

        // head: if i > n (unsigned) -> exit; else fall through to body
        sink.begin_block(b_head, true)?;
        sink.emit_inst(
            MOp::CmpReg { rn: MReg::V(v_i), rm: MReg::V(v_n), shift: None, wide: true },
            MInstFlags::NONE,
            &[],
        )?;
        sink.emit_inst(MOp::BCond { cond: MCond::Hi, target: b_exit }, MInstFlags::TERMINATOR, &[])?;
        sink.end_block()?;

        // body: acc2 = acc + i; i2 = i + 1; (i, acc) <- (i2, acc2); b head
        sink.begin_block(b_body, false)?;
        sink.emit_inst(
            MOp::AddReg {
                dst: MReg::V(v_acc2),
                rn: MReg::V(v_acc),
                rm: MReg::V(v_i),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
            &[],
        )?;
        sink.emit_inst(
            MOp::AddImm {
                dst: MReg::V(v_i2),
                rn: MReg::V(v_i),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
            &[],
        )?;
        sink.emit_parallel_copy(
            &[(MReg::V(v_i), MReg::V(v_i2)), (MReg::V(v_acc), MReg::V(v_acc2))],
            MInstFlags::NONE,
        )?;
        sink.emit_inst(MOp::B { target: b_head }, MInstFlags::TERMINATOR, &[])?;
        sink.end_block()?;

        // exit: return acc in X0
        sink.begin_block(b_exit, false)?;
        sink.emit_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v_acc), wide: true },
            MInstFlags::NONE,
            &[],
        )?;
        sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[])?;
        sink.end_block()?;
        Ok(())
    }

    fn sum_loop_specs() -> [VRegLivenessSpec; 7] {
        [
            // v0 = n (entry param, live across loop [0..=2])
            VRegLivenessSpec { first_rpo: 0, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
            // v1 = i (loop-header phi, depth 1)
            VRegLivenessSpec { first_rpo: 1, last_rpo: 2, use_count: 3, loop_depth: 1, is_loop_phi: true },
            // v2 = acc (loop-header phi, depth 1)
            VRegLivenessSpec { first_rpo: 1, last_rpo: 3, use_count: 2, loop_depth: 1, is_loop_phi: true },
            // v3 = one (entry temp)
            VRegLivenessSpec { first_rpo: 0, last_rpo: 0, use_count: 1, loop_depth: 0, is_loop_phi: false },
            // v4 = zero (entry temp)
            VRegLivenessSpec { first_rpo: 0, last_rpo: 0, use_count: 1, loop_depth: 0, is_loop_phi: false },
            // v5 = acc2 (body temp)
            VRegLivenessSpec { first_rpo: 2, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
            // v6 = i2 (body temp)
            VRegLivenessSpec { first_rpo: 2, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
        ]
    }

    #[test]
    fn pins_and_explicit_operands_respect_frame_and_sfi_registers() {
        let alloc = Alloc::global();
        let specs = [VRegLivenessSpec {
            first_rpo: 0, last_rpo: 1, use_count: 1, loop_depth: 1, is_loop_phi: true,
        }; 9];
        let options = |emit_frame| DirectEncodeOpts {
            machine: arm64_machine(), plan: TpdeLivenessPlan::from_vreg_specs(&specs, alloc),
            stack_bytes: 0, emit_frame, alloc,
        };
        assert!(DirectEncodeSink::new(options(false)).is_err());
        let opts = options(true);
        assert_eq!(opts.plan.pinned_loop_phis, 4);
        assert_eq!(opts.plan.saved_pairs, 2);
        assert_eq!(opts.plan.pinned_gpr(VReg(3)), Some(PReg::X22));
        assert_eq!(opts.plan.pinned_gpr(VReg(4)), None);
        let mut sink = must_ok(DirectEncodeSink::new(opts));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        // An invalid load must not spill the live value in its destination.
        must_ok(sink.bind_entry_vreg(VReg(4), PReg::X0, false));
        let bad_load = MOp::Ldr {
            dst: MReg::gpr(0),
            addr: AddrMode::ScaledIdx { base: MReg::gpr(1), idx: MReg::gpr(2), shift: 2 },
            size: MemSize::X64, signed: false,
        };
        assert!(sink.emit_inst(bad_load, MInstFlags::MEM_READ, &[]).is_err());
        assert_eq!(sink.spill_count, 0);
        for r in 18..=30 {
            let op = MOp::MovImm { dst: MReg::gpr(r), imm: 1, wide: true };
            assert!(sink.emit_inst(op, MInstFlags::NONE, &[]).is_err());
        }
        for op in [MOp::BExt, MOp::Br { target: MReg::gpr(9) }] {
            assert!(sink.emit_inst(op, MInstFlags::CALL, &[]).is_err());
        }
        must_ok(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]));
        let (out, _) = must_ok(sink.finish_emitted());
        assert_eq!(out.frame, 32);
        assert_eq!(must_some(out.unwind_frame).x_pairs, 3);
        assert_eq!(&out.code[12..16], &crate::enc::stp_pre(22, 21, 31, -16).to_le_bytes());
        assert_eq!(&out.code[28..32], &crate::enc::ldp_post(22, 21, 31, 16).to_le_bytes());
    }

    #[test]
    fn frameless_stream_cannot_overwrite_caller_stack_or_link_register() {
        let alloc = Alloc::global();
        let options = |stack_bytes| DirectEncodeOpts {
            machine: arm64_machine(), plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes, emit_frame: false, alloc,
        };
        assert!(DirectEncodeSink::new(options(8)).is_err());
        let mut sink = must_ok(DirectEncodeSink::new(options(0)));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        for op in [MOp::Bl, MOp::Blr { target: MReg::gpr(9) }] {
            assert!(sink.emit_inst(op, MInstFlags::CALL, &[]).is_err());
        }
        let v = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
        assert!(sink.bind_entry_vreg(v, PReg::X0, true).is_err());
        assert!(sink.out.code.is_empty());
    }

    #[test]
    fn streamed_fields_reject_overflow_instead_of_changing_the_instruction() {
        let alloc = Alloc::global();
        let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
            machine: arm64_machine(), plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes: 0, emit_frame: false, alloc,
        }));
        let target = sink.new_block(false);
        must_ok(sink.begin_block(target, false));
        let rn = MReg::gpr(0);
        let dst = MReg::gpr(1);
        for op in [
            MOp::CmpImm { rn, imm12: 4096, shift12: false, wide: true },
            MOp::CmpReg { rn, rm: dst, shift: Some(super::MShift::Lsl(32)), wide: false },
            MOp::Mvn { dst, rm: rn, shift: Some(super::MShift::Lsr(64)), wide: true },
            MOp::Ubfm { dst, rn, immr: 32, imms: 31, wide: false },
            MOp::Sbfm { dst, rn, immr: 0, imms: 64, wide: true },
            MOp::Bfxil { dst, rn, lsb: 31, width: 2, wide: false },
            MOp::Bfxil { dst, rn, lsb: 0, width: 0, wide: true },
            MOp::Extr { dst, rn, rm: dst, lsb: 64, wide: true },
            MOp::CcmpImm { rn, imm5: 32, nzcv: 0, cond: MCond::Eq, wide: true },
            MOp::CcmpReg { rn, rm: dst, nzcv: 16, cond: MCond::Eq, wide: true },
            MOp::Tbz { rt: rn, bit: 64, target },
            MOp::Tbnz { rt: rn, bit: 64, target },
            MOp::Ldr {
                dst, addr: AddrMode::ScaledIdx { base: rn, idx: dst, shift: 1 },
                size: MemSize::X64, signed: false,
            },
            MOp::Str {
                src: dst, addr: AddrMode::UxtwIdx { base: rn, idx: dst, shift: 3 },
                size: MemSize::W32,
            },
        ] {
            assert!(sink.emit_inst(op, MInstFlags::NONE, &[]).is_err());
        }
        assert!(sink.out.code.is_empty());
        let op = MOp::CmpImm { rn, imm12: 4095, shift12: true, wide: true };
        must_ok(sink.emit_inst(op, MInstFlags::NONE, &[]));
        assert_eq!(sink.out.code.as_slice(), &crate::enc::subs_imm(31, 0, 4095, true).to_le_bytes());
    }

    #[test]
    fn pass1_analyze_lir_pins_loop_header_phis_on_sum_func() {
        let sum = crate::tests::sum_func();
        let plan = TpdeLivenessPlan::analyze_lir(sum.view(), Alloc::global());

        assert_eq!(plan.rpo_order.as_slice(), &[0, 1, 2, 3], "loop body must stay contiguous in RPO");
        assert!(
            plan.pinned_loop_phis >= 2,
            "expected both sum_func loop-header phis (i, acc) pinned to X19..X22, got {}",
            plan.pinned_loop_phis
        );
        assert!(plan.saved_pairs >= 1 && plan.saved_pairs <= 2);
        plan.free();
    }

    #[test]
    fn one_generic_stream_drives_both_mfunc_sink_and_direct_encode_sink() {
        let alloc = Alloc::global();

        // 1. Stream into Opt-tier `MFuncSink` -> verifies cleanly with `mverify`.
        let mut mfunc_sink = MFuncSink::new(MFuncOpts {
            os: arm64_machine().os,
            is_ssa: true,
            ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
            alloc,
        });
        let [v0, v1, v2, v3, v4, v5, v6] = core::array::from_fn(|_| mfunc_sink.alloc_vreg(VRegClass::Gpr64));
        must_ok_msg(stream_sum_loop(&mut mfunc_sink, v0, v1, v2, v3, v4, v5, v6), "MFuncSink is infallible");
        let mut mfunc = must_ok_msg(mfunc_sink.finish(), "MFuncSink finishes");
        mfunc.rebuild_cfg(alloc);
        assert_eq!(mverify(&mfunc), Ok(()));

        // 2. Stream the EXACT SAME generator into zero-MIR `DirectEncodeSink` -> seals into bzcode10!
        let plan = TpdeLivenessPlan::from_vreg_specs(&sum_loop_specs(), alloc);
        assert_eq!(plan.pinned_loop_phis, 2);
        assert_eq!(plan.pinned_gpr(VReg(1)), Some(PReg::X19));
        assert_eq!(plan.pinned_gpr(VReg(2)), Some(PReg::X20));
        assert_eq!(plan.pinned_gpr(VReg(0)), Some(PReg::X21));

        let mut direct = must_ok_msg(
            DirectEncodeSink::new(DirectEncodeOpts {
                machine: arm64_machine(),
                plan,
                stack_bytes: 0,
                emit_frame: true,
                alloc,
            }),
            "DirectEncodeSink initializes",
        );
        must_ok_msg(direct.bind_entry_vreg(VReg(0), PReg::X0, false), "binds n from X0");
        must_ok_msg(
            stream_sum_loop(
                &mut direct,
                VReg(0),
                VReg(1),
                VReg(2),
                VReg(3),
                VReg(4),
                VReg(5),
                VReg(6),
            ),
            "DirectEncodeSink streams sum loop",
        );
        let out = must_ok_msg(direct.finish(), "DirectEncodeSink seals bzcode10");

        assert_eq!(out.stats.pinned_loop_phis, 2);
        assert_eq!(out.stats.stack_slots, 0, "all loop-live values pinned: zero spill slots");
        assert!(out.stats.code_words > 0);

        let mut bytes = Vec::new_in(alloc);
        encode(&out.sealed, &mut bytes);
        let rec_view = must_ok_msg(read(bytes.as_slice()), "sealed bzcode10 record reads back");
        assert!(!rec_view.is_x86_64());
        assert_eq!(rec_view.code().len(), usize::try_from(out.stats.code_words).unwrap_or(0) * 4);
    }

    #[test]
    fn direct_encode_reload_preserves_later_fixed_input() {
        let alloc = Alloc::global();
        let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
            machine: arm64_machine(),
            plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes: 0,
            emit_frame: true,
            alloc,
        }));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        let v = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
        let dst = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr64, 1));
        must_ok(sink.bind_entry_vreg(v, PReg::X0, true));
        let at = sink.out.code.len();
        must_ok(sink.emit_inst(
            MOp::AddReg {
                dst, rn: MReg::V(v), rm: MReg::p(PReg::X9),
                shift: None, wide: true, sets_flags: false,
            },
            MInstFlags::NONE,
            &[],
        ));
        let code = &sink.out.code[at..];
        let reload = u32::from_le_bytes(must_ok(code[..4].try_into()));
        let add = u32::from_le_bytes(must_ok(code[4..].try_into()));
        assert_eq!(reload & 0xffc0_03e0, 0xf940_03e0);
        assert_ne!(reload & 31, 9);
        assert_eq!((add >> 5) & 31, reload & 31);
        assert_eq!((add >> 16) & 31, 9);
    }

    #[test]
    fn direct_encode_reload_protects_oldest_resident_input_under_pressure() {
        let alloc = Alloc::global();
        let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
            machine: arm64_machine(),
            plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes: 0,
            emit_frame: true,
            alloc,
        }));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        let spilled = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
        must_ok(sink.bind_entry_vreg(spilled, PReg::X0, true));
        // Every register holds a dirty live value. X9 is the oldest binding.
        let resident = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
        must_ok_msg(sink.bind_local(9, resident.0, true), "bind local register");
        for &r in &super::ALLOC_POOL {
            if r != 9 {
                let other = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
                must_ok_msg(sink.bind_local(u32::from(r), other.0, true), "bind local register");
            }
        }
        let at = sink.out.code.len();
        must_ok(sink.emit_inst(
            MOp::CmpReg {
                rn: MReg::V(spilled), rm: MReg::V(resident), shift: None, wide: true,
            },
            MInstFlags::NONE,
            &[],
        ));
        let code = &sink.out.code[at..];
        assert_eq!(code.len(), 12);
        let spill = u32::from_le_bytes(must_ok(code[..4].try_into()));
        let reload = u32::from_le_bytes(must_ok(code[4..8].try_into()));
        let cmp = u32::from_le_bytes(must_ok(code[8..].try_into()));
        assert_eq!(spill & 0xffc0_03e0, 0xf900_03e0);
        assert_eq!(reload & 0xffc0_03e0, 0xf940_03e0);
        assert_ne!(reload & 31, 9);
        assert_eq!(spill & 31, reload & 31);
        assert_eq!(cmp, crate::enc::cmp(reload & 31, 9));
    }

    #[test]
    fn direct_encode_far_spill_and_reload_preserve_x16() {
        let alloc = Alloc::global();
        let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
            machine: arm64_machine(),
            plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes: 32768,
            emit_frame: true,
            alloc,
        }));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        let v = sink.alloc_temp_vreg(VRegClass::Gpr64, 1);
        must_ok(sink.bind_entry_vreg(v, PReg::X0, false));
        let x16 = MReg::p(PReg::X16);
        let at = sink.out.code.len();
        must_ok(sink.emit_inst(MOp::Blr { target: x16 }, MInstFlags::CALL, &[]));
        must_ok(sink.emit_inst(
            MOp::CmpReg { rn: MReg::V(v), rm: x16, shift: None, wide: true },
            MInstFlags::NONE,
            &[],
        ));
        let code = &sink.out.code[at..];
        assert_eq!(code.len(), 24);
        let word = |i: usize| u32::from_le_bytes(must_ok(code[i..i + 4].try_into()));
        assert_eq!(word(0), crate::enc::add_imm(17, 31, 8, true));
        assert_eq!(word(4), crate::enc::str(crate::enc::Size::X, 0, 17, 0));
        assert_eq!(word(8), crate::enc::blr(16));
        assert_eq!(word(12), crate::enc::add_imm(9, 31, 8, true));
        assert_eq!(word(16), crate::enc::ldr(crate::enc::Size::X, 9, 9, 0));
        assert_eq!(word(20), crate::enc::cmp(9, 16));
    }

    #[test]
    fn direct_encode_memory_register_constraints() {
        let alloc = Alloc::global();
        let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
            machine: arm64_machine(),
            plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes: 0,
            emit_frame: false,
            alloc,
        }));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        let v = MReg::V(sink.alloc_temp_vreg(VRegClass::Gpr64, 1));
        let x9 = MReg::p(PReg::X9);
        let load = |dst0: MReg, dst1: MReg, base: MReg, post_idx: bool| MOp::Ldp {
            dst0, dst1, base, off: 0, size: MemSize::X64, post_idx, pre_idx: false,
        };
        must_ok(sink.emit_inst(load(v, x9, MReg::SP, false), MInstFlags::MEM_READ, &[]));
        let pair = u32::from_le_bytes(must_ok(sink.out.code[..].try_into()));
        assert_ne!(pair & 31, 9);
        assert_eq!((pair >> 10) & 31, 9);
        must_ok(sink.emit_inst(load(x9, MReg::XZR, MReg::SP, true), MInstFlags::MEM_READ, &[]));
        must_ok(sink.emit_inst(load(x9, MReg::XZR, x9, false), MInstFlags::MEM_READ, &[]));
        assert_eq!(must_ok(super::pair_offset(-512, MemSize::X64, false, true)), -512);
        assert_eq!(must_ok(super::pair_offset(252, MemSize::W32, true, false)), 252);
        assert!(super::pair_offset(512, MemSize::X64, true, false).is_err());
        assert!(super::pair_offset(2, MemSize::W32, false, false).is_err());
        assert!(super::pair_offset(0, MemSize::X64, true, true).is_err());

        for op in [
            load(x9, x9, MReg::SP, false),
            load(v, v, MReg::SP, false),
            load(MReg::XZR, MReg::XZR, MReg::SP, false),
            load(v, x9, x9, true),
            load(v, x9, v, true),
            MOp::Ldr {
                dst: x9, addr: AddrMode::PostIdx { base: x9, off: 8 },
                size: MemSize::X64, signed: false,
            },
            MOp::Str {
                src: x9, addr: AddrMode::PreIdx { base: x9, off: -8 }, size: MemSize::X64,
            },
            MOp::Stp {
                src0: x9, src1: MReg::XZR, base: x9, off: 0, size: MemSize::X64,
                post_idx: false, pre_idx: true,
            },
        ] {
            assert!(matches!(
                sink.emit_inst(op, MInstFlags::NONE, &[]),
                Err(blaze_tier::TierError::Refused { .. })
            ));
        }
        assert!(matches!(
            sink.alloc_local_reg(u32::MAX),
            Err(blaze_tier::TierError::Refused { .. })
        ));
    }

    #[test]
    fn direct_encode_probe_tail_preserves_frame_and_body_offsets() {
        let alloc = Alloc::global();
        let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
            machine: arm64_machine(),
            plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes: 32 * 4096 + 16,
            emit_frame: true,
            alloc,
        }));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        must_ok(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]));
        let out = must_ok(sink.finish());
        let record = out.sealed.record();
        assert_eq!(record.frame, 8192 + 16);
        assert_eq!(record.unwind_frame, Some(blaze_code::unwind::Frame::PLAIN));
        let word = |i: usize| u32::from_le_bytes(must_ok(record.code[i * 4..i * 4 + 4].try_into()));
        // Two frame words, branch to tail, residual touch, three epilogue words.
        assert_eq!(word(2), crate::enc::b(5));
        assert_eq!(word(3), 0xf900_03ff);
        assert_eq!(word(6), crate::enc::ret());
        assert_eq!(word(7), crate::enc::movz(17, 2, 0));
        assert_eq!(word(8), crate::enc::sub_imm(31, 31, 1, true));
        assert_eq!(word(9), 0xf900_03ff);
        assert_eq!(word(10), crate::enc::sub_imm(17, 17, 1, false));
        assert_eq!(word(11), crate::enc::cbnz(17, -3));
        assert_eq!(word(12), crate::enc::sub_imm(31, 31, 16, false));
        assert_eq!(word(13), crate::enc::b(-10));
    }

    #[test]
    fn conditional_fixups_refuse_the_first_out_of_range_word() {
        let alloc = Alloc::global();
        for reach in [1usize << 15, 1usize << 20] {
            for distance in [reach - 4, reach] {
                let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
                    machine: arm64_machine(),
                    plan: TpdeLivenessPlan::empty(alloc),
                    stack_bytes: 0,
                    emit_frame: false,
                    alloc,
                }));
                let entry = sink.new_block(false);
                let target = sink.new_block(false);
                must_ok(sink.begin_block(entry, false));
                let branch = if reach == 1 << 15 {
                    MOp::Tbz { rt: MReg::gpr(0), bit: 0, target }
                } else {
                    MOp::BCond { cond: MCond::Eq, target }
                };
                must_ok(sink.emit_inst(branch, MInstFlags::TERMINATOR, &[]));
                with alloc = alloc { sink.emitted_mut().code.resize(distance, 0); }
                must_ok(sink.begin_block(target, false));
                must_ok(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]));
                let result = sink.finish_emitted();
                if distance == reach {
                    assert!(matches!(result, Err(blaze_tier::TierError::TooLarge {
                        what: "DirectEncodeSink branch displacement", ..
                    })));
                } else {
                    assert!(result.is_ok());
                }
            }
        }
    }

    #[test]
    fn parallel_copy_drains_fanout_before_rotating_cycle() {
        let alloc = Alloc::global();
        let mut sink = must_ok(DirectEncodeSink::new(DirectEncodeOpts {
            machine: arm64_machine(),
            plan: TpdeLivenessPlan::empty(alloc),
            stack_bytes: 0,
            emit_frame: false,
            alloc,
        }));
        let block = sink.new_block(false);
        must_ok(sink.begin_block(block, false));
        let pairs = [
            (MReg::gpr(0), MReg::gpr(1)),
            (MReg::gpr(1), MReg::gpr(0)),
            (MReg::gpr(2), MReg::gpr(0)),
        ];
        for _ in 0..2 {
            must_ok(sink.emit_parallel_copy(&pairs, MInstFlags::NONE));
        }
        must_ok(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]));
        let out = must_ok(sink.finish());
        let code = &out.sealed.record().code;
        assert_eq!(code.len(), 36);
        for chunk in code[..32].chunks_exact(16) {
            for (i, (dst, src)) in [(2, 0), (15, 0), (0, 1), (1, 15)].into_iter().enumerate() {
                assert_eq!(&chunk[4 * i..4 * i + 4], &crate::enc::mov(dst, src).to_le_bytes());
            }
        }
    }

    #[test]
    fn direct_encode_sink_records_branch26_and_gotslot_relocs() {
        let alloc = Alloc::global();
        let mut sink = must_ok_msg(
            DirectEncodeSink::new(DirectEncodeOpts {
                machine: arm64_machine(),
                plan: TpdeLivenessPlan::empty(alloc),
                stack_bytes: 0,
                emit_frame: true,
                alloc,
            }),
            "DirectEncodeSink initializes",
        );
        let target = sink.add_outside("tpde_stream_callee");
        let b0 = sink.new_block(false);
        must_ok_msg(sink.begin_block(b0, false), "begin");
        // Direct Branch26 `bl`
        must_ok_msg(
            sink.emit_inst(
                MOp::Bl,
                MInstFlags::CALL,
                &[MNoteKind::Reloc { kind: RelocKind::Branch26, target, addend: 0 }],
            ),
            "emit bl",
        );
        // GotSlot `adrp x16; ldr x16; blr x16`
        must_ok_msg(
            sink.emit_inst(
                MOp::Adrp { dst: MReg::p(PReg::X16) },
                MInstFlags::PINNED,
                &[MNoteKind::Reloc { kind: RelocKind::GotPage21, target, addend: 0 }],
            ),
            "emit adrp",
        );
        must_ok_msg(
            sink.emit_inst(
                MOp::Ldr {
                    dst: MReg::p(PReg::X16),
                    addr: AddrMode::BaseOff { base: MReg::p(PReg::X16), off: 0 },
                    size: MemSize::X64,
                    signed: false,
                },
                MInstFlags::MEM_READ,
                &[MNoteKind::Reloc { kind: RelocKind::GotPageOff12, target, addend: 0 }],
            ),
            "emit ldr",
        );
        must_ok_msg(sink.emit_inst(MOp::Blr { target: MReg::p(PReg::X16) }, MInstFlags::CALL, &[]), "emit blr");
        must_ok_msg(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]), "emit ret");
        must_ok_msg(sink.end_block(), "end");

        let out = must_ok_msg(sink.finish(), "seals with call relocs");
        let relocs = &out.sealed.record().relocs;
        assert_eq!(relocs.len(), 3);
        assert_eq!(relocs[0].kind, RelocKind::Branch26);
        assert_eq!(relocs[1].kind, RelocKind::GotPage21);
        assert_eq!(relocs[2].kind, RelocKind::GotPageOff12);
    }

    #[test]
    fn tpde_a64_data_addr_checks_transitive_relocations_before_encoding() {
        use blaze_lir::builder::{Builder, DataReloc, Full, Param, Variadic};
        use blaze_lir::func::{BlockKind, Conv, RefKind};
        use blaze_lir::Ty;

        let alloc = Alloc::global();
        for (align, offset, tls, admitted) in [
            (3, 0, false, true),
            (13, 0, false, false),
            (3, 1, false, false),
            (3, 0, true, false),
        ] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
            b.set_signature(sig);
            let target = if tls { b.reference(RefKind::Tls, 0) } else { b.data(&[7], 0, &[]) };
            let child = b.data(&[0; 16], align, &[DataReloc { offset, target, addend: 0 }]);
            let root = b.data(&[0; 8], 3, &[DataReloc { offset: 0, target: child, addend: 0 }]);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let addr = b.data_addr(root);
            b.ret(&[addr]);
            let f = must_ok_msg(b.finish_checked(), "data address verifies");
            assert_eq!(supports_tpde_stream(f.view()), admitted);
            if admitted {
                let verified = must_ok_msg(blaze_lir::verify(f.view()), "data address verifies");
                let (out, _) = must_ok_msg(
                    crate::opt::misel::emit_tpde_stream_a64(
                        verified, &NoNames, arm64_machine(), crate::CallMode::GotSlot, alloc,
                    ),
                    "admitted data address streams",
                );
                assert_eq!(out.words.len(), 2);
            }
        }
    }

    #[test]
    fn tpde_blaze_result_captures_and_returns_dynamic_carry() {
        use crate::enc::{Cond, cmp_imm, cset, sf};
        use blaze_lir::builder::{Builder, Full, Param, Variadic};
        use blaze_lir::func::{BlockKind, Conv};
        use blaze_lir::{Flags, Ty, verify};

        let alloc = Alloc::global();
        for with_ok in [false, true] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let flag = Param::of(Ty::I1);
            let pair = [Param::of(Ty::I8), flag];
            let rets = if with_ok { pair.as_slice() } else { core::slice::from_ref(&flag) };
            let ptr = Param::of(Ty::PTR);
            let sig = b.sig(Conv::BlazeResult, Variadic::No, &[ptr, ptr], rets);
            let target_sig = b.sig(Conv::BlazeResult, Variadic::No, &[ptr], rets);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let cold = b.param(Ty::PTR);
            let target = b.param(Ty::PTR);
            let result = b.call_indirect(Flags::NONE, target, target_sig, &[cold]);
            if with_ok {
                let ok = b.project(result, 0);
                let tag = b.project(result, 1);
                b.ret(&[ok, tag]);
            } else {
                b.ret(&[result]);
            }
            let f = must_ok(b.finish_checked());
            assert!(supports_tpde_stream(f.view()));
            let verified = must_ok(verify(f.view()));
            let (stream, _) = must_ok(crate::opt::misel::emit_tpde_stream_a64(
                verified, &NoNames, arm64_machine(), crate::CallMode::GotSlot, alloc,
            ));
            let mut words = stream.code.chunks_exact(4).map(|bytes| u32::from_le_bytes(must_ok(bytes.try_into())));
            assert!(words.any(|word| word & !31 == sf(false, cset(0, Cond::Hs))));
            assert!(words.any(|word| word & !(31 << 5) == sf(false, cmp_imm(0, 1))));
        }
    }

    #[test]
    fn tpde_a64_numeric_conversions_admit_and_encode_every_gpr_pair() {
        use blaze_lir::builder::{Builder, Full, Param, Variadic};
        use blaze_lir::func::{BlockKind, Conv};
        use blaze_lir::{Flags, Op, Ty, verify};
        use blaze_tier::record::seal;

        let alloc = Alloc::global();
        let check = |op: Op, from: Ty, to: Ty| {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(from)], &[Param::of(to)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(from);
            let y = if op == Op::PtrWithAddr {
                let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, x);
                b.ptr_with_addr(x, addr)
            } else {
                b.convert(op, Flags::NONE, to, x)
            };
            b.ret(&[y]);
            let f = must_ok_msg(b.finish_checked(), "conversion builds");
            let verified = must_ok_msg(verify(f.view()), "conversion verifies");
            let gpr = !from.is_float() && !to.is_float() && from != Ty::I128 && to != Ty::I128;
            assert_eq!(supports_tpde_stream(f.view()), gpr, "{op:?} {from:?} -> {to:?}");
            if !gpr {
                return;
            }
            let (out, _) = crate::opt::misel::emit_tpde_stream_a64(
                verified, &NoNames, arm64_machine(), crate::CallMode::GotSlot, alloc,
            ).unwrap_or_else(|err| panic!("{op:?} {from:?} -> {to:?}: {err:?}"));
            let sealed = must_ok_msg(seal(out), "conversion seals");
            let mut bytes = Vec::new_in(alloc);
            encode(&sealed, &mut bytes);
            let record = must_ok_msg(read(bytes.as_slice()), "conversion record reads");
            assert!(!record.code().is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let exec = live_exec::place_sealed(&sealed);
                let src_mask = u64::MAX >> (64 - from.bits(64));
                let dst_mask = u64::MAX >> (64 - to.bits(64));
                let sign = 1u64 << (from.bits(64) - 1);
                for raw in [0, 1, sign - 1, sign, !src_mask, u64::MAX, 0xdead_beef_4321_8081] {
                    let mut want = raw & src_mask;
                    if op == Op::Sext && want & sign != 0 {
                        want |= !src_mask;
                    }
                    let got = crate::tests::run::call(&exec, [raw, 0, 0, 0]);
                    assert_eq!(got, want & dst_mask, "{op:?} {from:?} -> {to:?} on {raw:#x}");
                }
            }
        };
        let ints = [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128];
        for src in ints {
            for dst in ints {
                if src.bits(64) < dst.bits(64) {
                    check(Op::Sext, src, dst);
                    check(Op::Zext, src, dst);
                    check(Op::Trunc, dst, src);
                } else if src == dst {
                    check(Op::Bitcast, src, dst);
                }
            }
            for fp in [Ty::F32, Ty::F64] {
                check(Op::SitoFp, src, fp);
                check(Op::UitoFp, src, fp);
                check(Op::FptoSi, fp, src);
                check(Op::FptoUi, fp, src);
                if src.bits(64) == fp.bits(64) {
                    check(Op::Bitcast, src, fp);
                    check(Op::Bitcast, fp, src);
                }
            }
        }
        check(Op::Fpext, Ty::F32, Ty::F64);
        check(Op::Fptrunc, Ty::F64, Ty::F32);
        // LIR uses explicit pointer conversions and forbids a pointer Bitcast.
        check(Op::PtrAddr, Ty::PTR, Ty::I64);
        check(Op::Expose, Ty::PTR, Ty::I64);
        check(Op::FromExposed, Ty::I64, Ty::PTR);
        check(Op::PtrWithAddr, Ty::PTR, Ty::PTR);
    }

    #[test]
    fn supports_tpde_stream_admits_scalar_popcnt_and_refuses_floats_and_wide_sigs() {
        use blaze_lir::builder::{Builder, Full, Param, Variadic};
        use blaze_lir::func::{BlockKind, Conv};
        use blaze_lir::{Flags, Op, Ty};

        let alloc = Alloc::global();
        assert!(
            supports_tpde_stream(crate::tests::sum_func().view()),
            "sum_func must satisfy supports_tpde_stream"
        );

        // Float op -> refused cleanly (routes to Optimizer::fast()).
        let mut bf = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig_f = bf.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::F64), Param::of(Ty::F64)],
            &[Param::of(Ty::F64)],
        );
        bf.set_signature(sig_f);
        let b0 = bf.create_block(BlockKind::Normal);
        bf.begin(b0);
        let x = bf.param(Ty::F64);
        let y = bf.param(Ty::F64);
        let z = bf.binary(Op::Fadd, Flags::NONE, x, y);
        bf.ret(&[z]);
        let f_func = must_ok_msg(bf.finish_checked(), "float func builds");
        assert!(!supports_tpde_stream(f_func.view()), "floats must not take DirectEncodeSink");

        // Popcnt uses only the fixed caller-saved SIMD scratch register.
        let mut bp = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig_p = bp.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        bp.set_signature(sig_p);
        let pb0 = bp.create_block(BlockKind::Normal);
        bp.begin(pb0);
        let px = bp.param(Ty::I64);
        let pc = bp.unary(Op::Popcnt, Flags::NONE, px);
        bp.ret(&[pc]);
        let p_func = must_ok_msg(bp.finish_checked(), "popcnt func builds");
        assert!(supports_tpde_stream(p_func.view()));

        // >8 integer params -> refused cleanly.
        let mut bw = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let params9 = [Param::of(Ty::I64); 9];
        let sig_w = bw.sig(Conv::C, Variadic::No, &params9, &[Param::of(Ty::I64)]);
        bw.set_signature(sig_w);
        let wb0 = bw.create_block(BlockKind::Normal);
        bw.begin(wb0);
        let first = bw.param(Ty::I64);
        for _ in 1..9 {
            let _ = bw.param(Ty::I64);
        }
        bw.ret(&[first]);
        let w_func = must_ok_msg(bw.finish_checked(), "9-param func builds");
        assert!(!supports_tpde_stream(w_func.view()), ">8 params must be excluded");
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    mod live_exec {
        use blaze_code::image::ImageError;
        use blaze_own::Int;
        use blaze_code::place::{At, Words};
        use blaze_code::record::{Space, Symbol, Target};
        use blaze_launch_rt::exec::Executable;
        use blaze_tier::record::{Sealed, encode, place, read};

        use super::{
            AddrMode, Alloc, DirectEncodeOpts, DirectEncodeSink, MCond, MInstFlags, MInstSink,
            MNoteKind, MOp, MReg, MemSize, NoNames, PReg, RelocKind, TpdeLivenessPlan, VReg,
            VRegLivenessSpec, Vec, arm64_machine, stream_sum_loop, sum_loop_specs, supports_tpde_stream,
        };
        use crate::test_support::must_ok_msg;
        use crate::tests::run;

        struct NoWords;

        impl Words for NoWords {
            fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
                Err(ImageError::Unbound { target })
            }

            fn value(&mut self, target: Target) -> Result<u64, ImageError> {
                Err(ImageError::Unbound { target })
            }
        }

        struct SlotWord {
            symbol: Symbol,
            slot_addr: u64,
        }

        impl Words for SlotWord {
            fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
                if call && target.space == Space::Outside && target.symbol == self.symbol {
                    Ok(self.slot_addr)
                } else {
                    Err(ImageError::Unbound { target })
                }
            }

            fn value(&mut self, target: Target) -> Result<u64, ImageError> {
                Err(ImageError::Unbound { target })
            }
        }

        pub(super) fn place_sealed(sealed: &Sealed<'_>) -> Executable {
            let mut bytes = Vec::new_in(Alloc::global());
            encode(sealed, &mut bytes);
            let view = must_ok_msg(read(bytes.as_slice()), "sealed record reads back");
            let sym = Symbol::of_name("tpde_direct_encode_exec");
            let mut done = Ok(());
            let exec = must_ok_msg(
                Executable::written(view.code().len(), 16, |code, relro_buf| {
                    let relro = &mut relro_buf[..view.relro().len()];
                    let at = At { code: code.as_ptr().addr().widen_to::<u64>(), relro: relro.as_ptr().addr().widen_to::<u64>() };
                    let mut words = NoWords;
                    done = place(&view, sym, at, &mut words, code, relro);
                }),
                "executable maps",
            );
            must_ok_msg(done, "record places cleanly");
            exec
        }

        #[test]
        fn direct_encode_sink_sum_loop_executes_bit_exact_on_apple_silicon() {
            let alloc = Alloc::global();
            let plan = TpdeLivenessPlan::from_vreg_specs(&sum_loop_specs(), alloc);
            let mut sink = must_ok_msg(
                DirectEncodeSink::new(DirectEncodeOpts {
                    machine: arm64_machine(),
                    plan,
                    stack_bytes: 0,
                    emit_frame: true,
                    alloc,
                }),
                "sink initializes",
            );
            must_ok_msg(sink.bind_entry_vreg(VReg(0), PReg::X0, false), "bind n");
            must_ok_msg(
                stream_sum_loop(
                    &mut sink,
                    VReg(0),
                    VReg(1),
                    VReg(2),
                    VReg(3),
                    VReg(4),
                    VReg(5),
                    VReg(6),
                ),
                "stream sum loop",
            );
            let out = must_ok_msg(sink.finish(), "seals");
            assert_eq!(out.stats.pinned_loop_phis, 2);
            assert_eq!(out.stats.stack_slots, 0);

            let exec = place_sealed(&out.sealed);
            for n in [0u64, 1, 2, 10, 100, 1000, 65_537] {
                let want = n * (n + 1) / 2;
                let got = run::call(&exec, [n, 0, 0, 0]);
                assert_eq!(got, want, "DirectEncodeSink sum({n}) mismatch");
            }
        }

        #[test]
        fn direct_encode_sink_parallel_swap_fibonacci_and_branches_execute_bit_exact() {
            // Computes fib(n) via parallel-copy swap `(a, b) <- (b, a + b)` + branch diamond.
            let alloc = Alloc::global();
            let specs = [
                // v0 = n (loop invariant)
                VRegLivenessSpec { first_rpo: 0, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
                // v1 = i (loop phi)
                VRegLivenessSpec { first_rpo: 1, last_rpo: 2, use_count: 2, loop_depth: 1, is_loop_phi: true },
                // v2 = a (loop phi)
                VRegLivenessSpec { first_rpo: 1, last_rpo: 3, use_count: 2, loop_depth: 1, is_loop_phi: true },
                // v3 = b (loop phi)
                VRegLivenessSpec { first_rpo: 1, last_rpo: 2, use_count: 2, loop_depth: 1, is_loop_phi: true },
                // v4 = zero, v5 = one, v6 = next_b, v7 = next_i
                VRegLivenessSpec { first_rpo: 0, last_rpo: 0, use_count: 2, loop_depth: 0, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 0, last_rpo: 0, use_count: 1, loop_depth: 0, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 2, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 2, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
            ];
            let plan = TpdeLivenessPlan::from_vreg_specs(&specs, alloc);
            assert_eq!(plan.pinned_loop_phis, 3);

            let mut sink = must_ok_msg(
                DirectEncodeSink::new(DirectEncodeOpts {
                    machine: arm64_machine(),
                    plan,
                    stack_bytes: 0,
                    emit_frame: true,
                    alloc,
                }),
                "sink initializes",
            );
            must_ok_msg(sink.bind_entry_vreg(VReg(0), PReg::X0, false), "bind n");

            let b_entry = sink.new_block(false);
            let b_head = sink.new_block(true);
            let b_body = sink.new_block(false);
            let b_exit = sink.new_block(false);

            must_ok_msg(sink.begin_block(b_entry, false), "entry");
            must_ok_msg(
                sink.emit_inst(MOp::MovImm { dst: MReg::V(VReg(4)), imm: 0, wide: true }, MInstFlags::NONE, &[]),
                "0",
            );
            must_ok_msg(
                sink.emit_inst(MOp::MovImm { dst: MReg::V(VReg(5)), imm: 1, wide: true }, MInstFlags::NONE, &[]),
                "1",
            );
            must_ok_msg(
                sink.emit_parallel_copy(
                    &[
                        (MReg::V(VReg(1)), MReg::V(VReg(4))),
                        (MReg::V(VReg(2)), MReg::V(VReg(4))),
                        (MReg::V(VReg(3)), MReg::V(VReg(5))),
                    ],
                    MInstFlags::NONE,
                ),
                "init phis",
            );
            must_ok_msg(sink.emit_inst(MOp::B { target: b_head }, MInstFlags::TERMINATOR, &[]), "b head");
            must_ok_msg(sink.end_block(), "end entry");

            must_ok_msg(sink.begin_block(b_head, true), "head");
            must_ok_msg(
                sink.emit_inst(
                    MOp::CmpReg { rn: MReg::V(VReg(1)), rm: MReg::V(VReg(0)), shift: None, wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "cmp",
            );
            must_ok_msg(
                sink.emit_inst(MOp::BCond { cond: MCond::Hs, target: b_exit }, MInstFlags::TERMINATOR, &[]),
                "b.hs",
            );
            must_ok_msg(sink.end_block(), "end head");

            must_ok_msg(sink.begin_block(b_body, false), "body");
            must_ok_msg(
                sink.emit_inst(
                    MOp::AddReg {
                        dst: MReg::V(VReg(6)),
                        rn: MReg::V(VReg(2)),
                        rm: MReg::V(VReg(3)),
                        shift: None,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                    &[],
                ),
                "add",
            );
            must_ok_msg(
                sink.emit_inst(
                    MOp::AddImm {
                        dst: MReg::V(VReg(7)),
                        rn: MReg::V(VReg(1)),
                        imm12: 1,
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                    &[],
                ),
                "inc",
            );
            // Simultaneous back-edge update `(a, b, i) <- (b, a + b, i + 1)`.
            must_ok_msg(
                sink.emit_parallel_copy(
                    &[
                        (MReg::V(VReg(2)), MReg::V(VReg(3))),
                        (MReg::V(VReg(3)), MReg::V(VReg(6))),
                        (MReg::V(VReg(1)), MReg::V(VReg(7))),
                    ],
                    MInstFlags::NONE,
                ),
                "swap phis",
            );
            must_ok_msg(sink.emit_inst(MOp::B { target: b_head }, MInstFlags::TERMINATOR, &[]), "b head");
            must_ok_msg(sink.end_block(), "end body");

            must_ok_msg(sink.begin_block(b_exit, false), "exit");
            must_ok_msg(
                sink.emit_inst(
                    MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(VReg(2)), wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "ret val",
            );
            must_ok_msg(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]), "ret");
            must_ok_msg(sink.end_block(), "end exit");

            let out = must_ok_msg(sink.finish(), "seals");
            let exec = place_sealed(&out.sealed);
            let cases = [(0u64, 0u64), (1, 1), (2, 1), (5, 5), (10, 55), (20, 6765), (40, 102_334_155)];
            for (n, want) in cases {
                assert_eq!(run::call(&exec, [n, 0, 0, 0]), want, "DirectEncodeSink fib({n})");
            }
        }

        #[test]
        fn direct_encode_sink_spills_non_pinned_across_diamond_and_uses_stack_slots() {
            // Non-pinned cross-block values across a branch diamond (depth 0 -> no pinning,
            // exercises canonical spill/reload across branches + explicit stack slot Ldr/Str).
            let alloc = Alloc::global();
            let specs = [
                // v0 = x (entry Str + CmpReg + then SubReg + else Mul)
                VRegLivenessSpec { first_rpo: 0, last_rpo: 3, use_count: 4, loop_depth: 0, is_loop_phi: false },
                // v1 = y (entry CmpReg + then SubReg + else Mul)
                VRegLivenessSpec { first_rpo: 0, last_rpo: 2, use_count: 3, loop_depth: 0, is_loop_phi: false },
                // v2 = merge phi (written by then/else parallel copies, read in merge)
                VRegLivenessSpec { first_rpo: 3, last_rpo: 3, use_count: 1, loop_depth: 0, is_loop_phi: false },
                // v3 = arm temp, v4 = loaded stack val, v5 = final sum
                VRegLivenessSpec { first_rpo: 1, last_rpo: 2, use_count: 2, loop_depth: 0, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 3, last_rpo: 3, use_count: 1, loop_depth: 0, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 3, last_rpo: 3, use_count: 1, loop_depth: 0, is_loop_phi: false },
            ];
            let plan = TpdeLivenessPlan::from_vreg_specs(&specs, alloc);
            assert_eq!(plan.pinned_loop_phis, 0);

            let mut sink = must_ok_msg(
                DirectEncodeSink::new(DirectEncodeOpts {
                    machine: arm64_machine(),
                    plan,
                    stack_bytes: 16,
                    emit_frame: true,
                    alloc,
                }),
                "sink initializes",
            );
            must_ok_msg(sink.bind_entry_vreg(VReg(0), PReg::X0, false), "bind x");
            must_ok_msg(sink.bind_entry_vreg(VReg(1), PReg::X1, false), "bind y");

            let b_entry = sink.new_block(false);
            let b_then = sink.new_block(false);
            let b_else = sink.new_block(false);
            let b_merge = sink.new_block(false);

            // entry: store x at [sp, #0]; if x > y -> b_then else b_else
            must_ok_msg(sink.begin_block(b_entry, false), "entry");
            must_ok_msg(
                sink.emit_inst(
                    MOp::Str {
                        src: MReg::V(VReg(0)),
                        addr: AddrMode::BaseOff { base: MReg::SP, off: 0 },
                        size: MemSize::X64,
                    },
                    MInstFlags::MEM_WRITE,
                    &[],
                ),
                "str",
            );
            must_ok_msg(
                sink.emit_inst(
                    MOp::CmpReg { rn: MReg::V(VReg(0)), rm: MReg::V(VReg(1)), shift: None, wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "cmp",
            );
            must_ok_msg(
                sink.emit_inst(MOp::BCond { cond: MCond::Le, target: b_else }, MInstFlags::TERMINATOR, &[]),
                "b.le",
            );
            must_ok_msg(sink.end_block(), "end entry");

            // then: v3 = x - y; v2 <- v3; b merge
            must_ok_msg(sink.begin_block(b_then, false), "then");
            must_ok_msg(
                sink.emit_inst(
                    MOp::SubReg {
                        dst: MReg::V(VReg(3)),
                        rn: MReg::V(VReg(0)),
                        rm: MReg::V(VReg(1)),
                        shift: None,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                    &[],
                ),
                "sub",
            );
            must_ok_msg(
                sink.emit_parallel_copy(&[(MReg::V(VReg(2)), MReg::V(VReg(3)))], MInstFlags::NONE),
                "phi then",
            );
            must_ok_msg(sink.emit_inst(MOp::B { target: b_merge }, MInstFlags::TERMINATOR, &[]), "b merge");
            must_ok_msg(sink.end_block(), "end then");

            // else: v3 = y * x; v2 <- v3; fall through to merge
            must_ok_msg(sink.begin_block(b_else, false), "else");
            must_ok_msg(
                sink.emit_inst(
                    MOp::Mul { dst: MReg::V(VReg(3)), rn: MReg::V(VReg(1)), rm: MReg::V(VReg(0)), wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "mul",
            );
            must_ok_msg(
                sink.emit_parallel_copy(&[(MReg::V(VReg(2)), MReg::V(VReg(3)))], MInstFlags::NONE),
                "phi else",
            );
            must_ok_msg(sink.end_block(), "end else");

            // merge: v4 = ldr [sp, #0]; v5 = v2 + v4; return v5
            must_ok_msg(sink.begin_block(b_merge, false), "merge");
            must_ok_msg(
                sink.emit_inst(
                    MOp::Ldr {
                        dst: MReg::V(VReg(4)),
                        addr: AddrMode::BaseOff { base: MReg::SP, off: 0 },
                        size: MemSize::X64,
                        signed: false,
                    },
                    MInstFlags::MEM_READ,
                    &[],
                ),
                "ldr",
            );
            must_ok_msg(
                sink.emit_inst(
                    MOp::AddReg {
                        dst: MReg::V(VReg(5)),
                        rn: MReg::V(VReg(2)),
                        rm: MReg::V(VReg(4)),
                        shift: None,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                    &[],
                ),
                "add",
            );
            must_ok_msg(
                sink.emit_inst(
                    MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(VReg(5)), wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "ret mov",
            );
            must_ok_msg(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]), "ret");
            must_ok_msg(sink.end_block(), "end merge");

            let out = must_ok_msg(sink.finish(), "seals");
            assert!(out.stats.stack_slots >= 4, "must allocate canonical spill slots + local stack");
            let exec = place_sealed(&out.sealed);
            for (x, y) in [(10u64, 3u64), (3, 10), (7, 7), (100, 25)] {
                let arm = if x.cast_signed() > y.cast_signed() {
                    x.wrapping_sub(y)
                } else {
                    y.wrapping_mul(x)
                };
                let want = arm.wrapping_add(x);
                assert_eq!(run::call(&exec, [x, y, 0, 0]), want, "diamond({x}, {y}) mismatch");
            }
        }

        extern "C" fn tpde_stream_combine(acc: u64, i: u64) -> u64 {
            acc.wrapping_add(i.wrapping_mul(5))
        }

        #[test]
        fn direct_encode_sink_gotslot_call_preserves_pinned_loop_phis_on_apple_silicon() {
            let alloc = Alloc::global();
            let specs = [
                VRegLivenessSpec { first_rpo: 0, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 1, last_rpo: 2, use_count: 3, loop_depth: 1, is_loop_phi: true },
                VRegLivenessSpec { first_rpo: 1, last_rpo: 3, use_count: 2, loop_depth: 1, is_loop_phi: true },
                VRegLivenessSpec { first_rpo: 0, last_rpo: 0, use_count: 1, loop_depth: 0, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 0, last_rpo: 0, use_count: 1, loop_depth: 0, is_loop_phi: false },
                VRegLivenessSpec { first_rpo: 2, last_rpo: 2, use_count: 1, loop_depth: 1, is_loop_phi: false },
            ];
            let plan = TpdeLivenessPlan::from_vreg_specs(&specs, alloc);
            assert_eq!(plan.pinned_loop_phis, 2);

            let mut sink = must_ok_msg(
                DirectEncodeSink::new(DirectEncodeOpts {
                    machine: arm64_machine(),
                    plan,
                    stack_bytes: 0,
                    emit_frame: true,
                    alloc,
                }),
                "sink initializes",
            );
            let callee_target = sink.add_outside("tpde_stream_combine");
            must_ok_msg(sink.bind_entry_vreg(VReg(0), PReg::X0, false), "bind n");

            let b_entry = sink.new_block(false);
            let b_head = sink.new_block(true);
            let b_body = sink.new_block(false);
            let b_exit = sink.new_block(false);

            must_ok_msg(sink.begin_block(b_entry, false), "entry");
            must_ok_msg(
                sink.emit_inst(MOp::MovImm { dst: MReg::V(VReg(3)), imm: 1, wide: true }, MInstFlags::NONE, &[]),
                "1",
            );
            must_ok_msg(
                sink.emit_inst(MOp::MovImm { dst: MReg::V(VReg(4)), imm: 0, wide: true }, MInstFlags::NONE, &[]),
                "0",
            );
            must_ok_msg(
                sink.emit_parallel_copy(
                    &[(MReg::V(VReg(1)), MReg::V(VReg(3))), (MReg::V(VReg(2)), MReg::V(VReg(4)))],
                    MInstFlags::NONE,
                ),
                "init",
            );
            must_ok_msg(sink.emit_inst(MOp::B { target: b_head }, MInstFlags::TERMINATOR, &[]), "b head");
            must_ok_msg(sink.end_block(), "end entry");

            must_ok_msg(sink.begin_block(b_head, true), "head");
            must_ok_msg(
                sink.emit_inst(
                    MOp::CmpReg { rn: MReg::V(VReg(1)), rm: MReg::V(VReg(0)), shift: None, wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "cmp",
            );
            must_ok_msg(
                sink.emit_inst(MOp::BCond { cond: MCond::Hi, target: b_exit }, MInstFlags::TERMINATOR, &[]),
                "b.hi",
            );
            must_ok_msg(sink.end_block(), "end head");

            must_ok_msg(sink.begin_block(b_body, false), "body");
            // Call `tpde_stream_combine(acc, i)` via GotSlot while `n`, `i`, `acc` stay pinned!
            must_ok_msg(
                sink.emit_parallel_copy(
                    &[(MReg::p(PReg::X0), MReg::V(VReg(2))), (MReg::p(PReg::X1), MReg::V(VReg(1)))],
                    MInstFlags::NONE,
                ),
                "call args",
            );
            must_ok_msg(
                sink.emit_inst(
                    MOp::Adrp { dst: MReg::p(PReg::X16) },
                    MInstFlags::PINNED,
                    &[MNoteKind::Reloc { kind: RelocKind::GotPage21, target: callee_target, addend: 0 }],
                ),
                "adrp",
            );
            must_ok_msg(
                sink.emit_inst(
                    MOp::Ldr {
                        dst: MReg::p(PReg::X16),
                        addr: AddrMode::BaseOff { base: MReg::p(PReg::X16), off: 0 },
                        size: MemSize::X64,
                        signed: false,
                    },
                    MInstFlags::MEM_READ,
                    &[MNoteKind::Reloc { kind: RelocKind::GotPageOff12, target: callee_target, addend: 0 }],
                ),
                "ldr",
            );
            must_ok_msg(sink.emit_inst(MOp::Blr { target: MReg::p(PReg::X16) }, MInstFlags::CALL, &[]), "blr");
            // Move return value X0 into pinned `acc` (`VReg(2)`) and increment `i` (`VReg(1)`).
            must_ok_msg(
                sink.emit_inst(
                    MOp::Mov { dst: MReg::V(VReg(2)), src: MReg::p(PReg::X0), wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "save ret",
            );
            must_ok_msg(
                sink.emit_inst(
                    MOp::AddImm {
                        dst: MReg::V(VReg(5)),
                        rn: MReg::V(VReg(1)),
                        imm12: 1,
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                    &[],
                ),
                "inc i",
            );
            must_ok_msg(
                sink.emit_parallel_copy(&[(MReg::V(VReg(1)), MReg::V(VReg(5)))], MInstFlags::NONE),
                "next i",
            );
            must_ok_msg(sink.emit_inst(MOp::B { target: b_head }, MInstFlags::TERMINATOR, &[]), "b head");
            must_ok_msg(sink.end_block(), "end body");

            must_ok_msg(sink.begin_block(b_exit, false), "exit");
            must_ok_msg(
                sink.emit_inst(
                    MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(VReg(2)), wide: true },
                    MInstFlags::NONE,
                    &[],
                ),
                "ret",
            );
            must_ok_msg(sink.emit_inst(MOp::Ret, MInstFlags::TERMINATOR, &[]), "ret");
            must_ok_msg(sink.end_block(), "end exit");

            let out = must_ok_msg(sink.finish(), "seals");
            let mut bytes = Vec::new_in(alloc);
            encode(&out.sealed, &mut bytes);
            let rec_view = must_ok_msg(read(bytes.as_slice()), "record reads");
            let sym = Symbol::of_name("tpde_stream_combine");
            let fn_sym = Symbol::of_name("tpde_stream_call_loop");
            let mut done = Ok(());
            let exec = must_ok_msg(
                Executable::written(rec_view.code().len(), 64, |code, data| {
                    let skip = (8 - (data.as_ptr().addr() % 8)) % 8;
                    let slot_bytes = &mut data[skip..skip + 8];
                    let callee_addr = (tpde_stream_combine as *const ()).addr().widen_to::<u64>();
                    slot_bytes.copy_from_slice(&callee_addr.to_le_bytes());
                    let slot_addr = slot_bytes.as_ptr().addr().widen_to::<u64>();
                    let relro = &mut data[skip + 8..skip + 8 + rec_view.relro().len()];
                    let at = At { code: code.as_ptr().addr().widen_to::<u64>(), relro: relro.as_ptr().addr().widen_to::<u64>() };
                    let mut words = SlotWord { symbol: sym, slot_addr };
                    done = place(&rec_view, fn_sym, at, &mut words, code, relro);
                }),
                "maps",
            );
            must_ok_msg(done, "places");

            for n in [0u64, 1, 5, 20, 100] {
                let want = 5 * (n * (n + 1) / 2);
                assert_eq!(run::call(&exec, [n, 0, 0, 0]), want, "call loop({n}) mismatch");
            }
        }

        #[test]
        fn tpde_stream_a64_sum_func_and_scalar_ops_execute_bit_exact_against_eval() {
            use blaze_lir::builder::{Builder, Full, MemAttrs, Param, Variadic};
            use blaze_lir::eval::{self, Outcome, Val};
            use blaze_lir::func::{BlockKind, Conv, SlotKind};
            use blaze_lir::{Flags, IntCond, Op, Ty, verify};
            use blaze_tier::record::seal;

            let eval_u64 = |view: blaze_lir::View<'_>, args: &[u64]| -> u64 {
                let mut vals = Vec::with_capacity_in(args.len(), Alloc::global());
                for &a in args {
                    vals.push(Val::Int(u128::from(a)));
                }
                match must_ok_msg(eval::run_in(view, &vals, 100_000, Alloc::global()), "eval succeeds") {
                    Outcome::Returned(out) => match out[0] {
                        Val::Int(v) => {
                            let lo = v.to_le_bytes();
                            u64::from_le_bytes([lo[0], lo[1], lo[2], lo[3], lo[4], lo[5], lo[6], lo[7]])
                        }
                        other @ (Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. }) => {
                            panic!("expected Val::Int, got {other:?}")
                        }
                    },
                    other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                        panic!("unexpected eval outcome: {other:?}")
                    }
                }
            };

            let alloc = Alloc::global();

            // 1. Live LIR -> `emit_tpde_stream_a64` on `sum_func()`: pins >=2 loop phis, 0 spills!
            let sum = crate::tests::sum_func();
            assert!(supports_tpde_stream(sum.view()));
            let sum_v = must_ok_msg(verify(sum.view()), "sum_func verifies");
            let (sum_em, sum_stats) = must_ok_msg(
                crate::opt::misel::emit_tpde_stream_a64(
                    sum_v,
                    &NoNames,
                    arm64_machine(),
                    crate::CallMode::GotSlot,
                    alloc,
                ),
                "emit_tpde_stream_a64 succeeds on sum_func",
            );
            assert!(sum_stats.pinned_loop_phis >= 2);
            assert_eq!(sum_stats.stack_slots, 0);
            let sum_sealed = must_ok_msg(seal(sum_em), "sum_func bzcode10 seals");
            let sum_exec = place_sealed(&sum_sealed);
            for n in [0u64, 1, 2, 10, 100, 1000] {
                let got = run::call(&sum_exec, [n, 0, 0, 0]);
                let want = eval_u64(sum.view(), &[n]);
                assert_eq!(got, want, "emit_tpde_stream_a64 sum({n}) mismatch");
            }

            // 2. Rich scalar LIR: narrow `I8` param (with garbage upper bits), stack slot,
            //    `Sdiv`/`Urem`, `Umin`/`Smax`, `Rotl`/`Rotr`, `SaddSat`/`UsubSat`, `Select`,
            //    and conditional branch edge phis!
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I8)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let slot = b.slot(16, 3, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            let then_b = b.create_block(BlockKind::Normal);
            let else_b = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let a = b.param(Ty::I64);
            let d = b.param(Ty::I64);
            let narrow = b.param(Ty::I8);
            let nz = b.convert(Op::Zext, Flags::NONE, Ty::I64, narrow);
            let k1 = b.iconst(Ty::I64, 1);
            let k5 = b.iconst(Ty::I64, 5);
            let safe_d = b.binary(Op::Or, Flags::NONE, d, k1);
            let q = b.binary(Op::Sdiv, Flags::NONE, a, safe_d);
            let r = b.binary(Op::Urem, Flags::NONE, a, safe_d);
            let mn = b.binary(Op::Umin, Flags::NONE, q, r);
            let mx = b.binary(Op::Smax, Flags::NONE, a, nz);
            let rot = b.binary(Op::Rotl, Flags::NONE, mn, k5);
            let sat1 = b.binary(Op::SaddSat, Flags::NONE, rot, mx);
            let sat2 = b.binary(Op::UsubSat, Flags::NONE, sat1, nz);
            let sp = b.slot_addr(slot);
            b.store(Flags::NONE, sat2, sp, 0, MemAttrs::aligned(3));
            let cmp = b.icmp(IntCond::Ugt, a, safe_d);
            let sel = b.select(Flags::NONE, cmp, sat1, sat2);
            b.br(Flags::NONE, cmp, (then_b, &[sel]), (else_b, &[sat2]));

            b.begin(then_b);
            let tv = b.param(Ty::I64);
            let t_out = b.binary(Op::Add, Flags::NONE, tv, nz);
            b.jump((merge, &[t_out]));

            b.begin(else_b);
            let ev = b.param(Ty::I64);
            let e_out = b.binary(Op::Xor, Flags::NONE, ev, k5);
            b.jump((merge, &[e_out]));

            b.begin(merge);
            let mv = b.param(Ty::I64);
            let loaded = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
            let res = b.binary(Op::Add, Flags::NONE, mv, loaded);
            b.ret(&[res]);

            let rich = must_ok_msg(b.finish_checked(), "rich scalar func builds");
            assert!(supports_tpde_stream(rich.view()));
            let rich_v = must_ok_msg(verify(rich.view()), "rich scalar func verifies");
            let (rich_em, _) = must_ok_msg(
                crate::opt::misel::emit_tpde_stream_a64(
                    rich_v,
                    &NoNames,
                    arm64_machine(),
                    crate::CallMode::GotSlot,
                    alloc,
                ),
                "emit_tpde_stream_a64 succeeds on rich scalar func",
            );
            let rich_sealed = must_ok_msg(seal(rich_em), "rich scalar bzcode10 seals");
            let rich_exec = place_sealed(&rich_sealed);

            for &(av, dv, nv_raw) in &[
                (0u64, 0u64, 0xdead_beef_0000_0007u64),
                (100, 3, 0xffff_ffff_ffff_ff81),
                (u64::MAX, 17, 0x1234_5678_9abc_deff),
                (42, 999, 0x5500_0000_0000_0000),
            ] {
                let got = run::call(&rich_exec, [av, dv, nv_raw, 0]);
                let want = eval_u64(rich.view(), &[av, dv, nv_raw & 0xff]);
                assert_eq!(got, want, "rich scalar diverged on ({av:#x}, {dv:#x}, {nv_raw:#x})");
            }
        }
    }
}
