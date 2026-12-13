#![cfg_attr(not(test), forbid(unsafe_code))]
//! AArch64 binary encoding of the machine SSA shared with [`blaze_ra::mfunc`].
//!
//! - Attached instruction metadata ([`MNote`]) flows directly into [`mencode`], emitting exact
//!   relocation, trap, unwind, and jump-table offsets in one pass with zero manual remapping and
//!   automatic `Imm14` (`±32 KiB`) / `Imm19` (`±1 MiB`) branch range relaxation.
//! - All binary encodings delegate directly to [`crate::enc`] (Rule 30: one encoding home).

use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard, cap};
pub use blaze_ra::mfunc::{
    AddrMode, DEFAULT_RET_LIVE_GPRS, EncodingSize, FpAluOp, FrameOffForm, LocalStubKind,
    LogicalKind, MBlock, MCond, MExt, MFunc, MFuncOpts, MInst, MInstFlags, MLseOp, MNote,
    MNoteKind, MOp, MReg, MShift, MVerifyError, MemSize, MovImmPlan, NO_NOTE, NO_VFLAG,
    OperandRole, PReg, ShiftKind, VReg, VRegClass, VecAluOp, a64_abi, chunk16, frame_off_ops,
    mov_imm_inst_cost, mov_imm_plan, mverify,
};
use blaze_tier::RelocKind;

use crate::enc::{self, Ftype};
use crate::scalar::{to_idx, trunc_u32, u32_of};

/// Maximum branch relaxation rounds (bounded progress, Rule 18).
const MAX_RELAX_ROUNDS: usize = 16;

/// `Imm14` (`tbz`/`tbnz`) signed word displacement range (`[-8192, +8191]`, ±32 KiB).
const IMM14_MIN_WORDS: i64 = -(1 << 13);
const IMM14_MAX_WORDS: i64 = (1 << 13) - 1;

/// `Imm19` (`b.cc`/`cbz`/`cbnz`) signed word displacement range (`[-262_144, +262_143]`, ±1 MiB).
const IMM19_MIN_WORDS: i64 = -(1 << 18);
const IMM19_MAX_WORDS: i64 = (1 << 18) - 1;

/// `Imm26` (`b`/`bl`) signed word displacement range (`[-33_554_432, +33_554_431]`, ±128 MiB).
const IMM26_MIN_WORDS: i64 = -(1 << 25);
const IMM26_MAX_WORDS: i64 = (1 << 25) - 1;

// -----------------------------------------------------------------------------
// 1-Pass Binary Encoder (`mencode`) with Branch14 / Branch19 Range Relaxation
// -----------------------------------------------------------------------------

/// Emitted relocation with its exact byte offset in `EncodedMFunc::words`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelocAt {
    pub byte_off: u32,
    pub kind: RelocKind,
    pub target: u32,
    pub addend: i64,
}

/// Emitted trap row with its exact byte offset in `EncodedMFunc::words`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TrapAt {
    pub byte_off: u32,
    pub trap_idx: u32,
}

/// Emitted unwind row with its exact byte offset in `EncodedMFunc::words`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnwindAt {
    pub byte_off: u32,
    pub unwind_idx: u32,
}

/// Emitted jump-table `adr` anchor word index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TableAdrAt {
    pub table_id: u32,
    pub word_idx: u32,
}

/// Binary output of [`mencode`].
pub struct EncodedMFunc<'a> {
    alloc: Alloc<'a>,
    pub words: cap::Vec<u32>,
    pub block_word_off: cap::Vec<u32>,
    pub reloc_byte_offs: cap::Vec<RelocAt>,
    pub trap_byte_offs: cap::Vec<TrapAt>,
    pub unwind_byte_offs: cap::Vec<UnwindAt>,
    pub table_adr_word_idxs: cap::Vec<TableAdrAt>,
    pub relaxed_branches: u32,
}

#[cfg(feature = "sfi")]
impl<'a> EncodedMFunc<'a> {
    pub(super) fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }
}

impl Drop for EncodedMFunc<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.words.clear_and_free();
            self.block_word_off.clear_and_free();
            self.reloc_byte_offs.clear_and_free();
            self.trap_byte_offs.clear_and_free();
            self.unwind_byte_offs.clear_and_free();
            self.table_adr_word_idxs.clear_and_free();
        }
    }
}

/// Typed encoding error returned by [`mencode`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MEncodeError {
    /// Cannot encode an SSA function (`func.is_ssa == true`); run register allocation first.
    StillInSsa,
    /// Structural verification failed prior to encoding.
    VerifyFailed(MVerifyError),
    /// A virtual register remained after register allocation.
    UnloweredVReg { inst: MInst, vreg: VReg },
    /// A `ParallelCopy` remained after register allocation.
    UnloweredParallelCopy { inst: MInst },
    /// Physical register is illegal for this operand role.
    IllegalPReg { inst: MInst, preg: PReg },
    /// Immediate or addressing mode is out of architectural range.
    InvalidOperand { inst: MInst },
    /// Branch target exceeds `±128 MiB` (`Imm26`) even after relaxation.
    BranchOutOfRange { inst: MInst, target: MBlock, word_delta: i64 },
    /// Branch relaxation failed to converge within [`MAX_RELAX_ROUNDS`].
    RelaxationDidNotConverge,
    /// Emitted code exceeds `u32` byte-offset addressing limit.
    CodeTooLarge,
    /// An encoded function cannot preserve the deterministic SFI meter invariants.
    SfiMetering { word: u32, what: &'static str },
}

impl fmt::Display for MEncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// True iff `blk` contains at least one non-`Nop` instruction and its last non-`Nop`
/// instruction is an unconditional terminator (so execution cannot fall through into the next
/// layout block).
#[inline]
pub(super) fn block_ends_with_uncond_term(func: &MFunc<'_>, blk: MBlock) -> bool {
    let b = to_idx(blk.0);
    let Some(&(start_u, end_u)) = func.block_insts.get(b) else {
        return false;
    };
    let start = to_idx(start_u);
    let end = to_idx(end_u).min(func.ops.len());
    let Some(ops) = func.ops.get(start..end) else {
        return false;
    };
    for &op in ops.iter().rev() {
        if matches!(op, MOp::Nop) {
            continue;
        }
        return op.is_unconditional_terminator();
    }
    false
}

/// Replace each backedge bit with its final alignment decision in layout order.
/// - Never pad the entry block (`ord_pos == 0`).
/// - Always align a true loop header (`func.block_align16[blk]` AND `is_backedge_target[blk]`),
///   even across a pre-header fallthrough, so hot loop headers land cleanly on Apple Silicon /
///   Graviton 16-byte fetch packets.
/// - Never align when neither `func.block_align16[blk]` nor `is_backedge_target[blk]` holds.
/// - Otherwise (`block_align16` without a backward branch, or a backward branch targeting a
///   non-loop block such as a diamond merge jumped to from a cold tail), pad ONLY if the
///   immediately preceding non-empty block ends with an unconditional terminator (zero executed
///   fallthrough `NOP`s ever).
fn plan_block_alignment(func: &MFunc<'_>, align: &mut [bool]) {
    let mut prev_terminates = false;
    for (ord_pos, &blk) in func.block_order.iter().enumerate() {
        let b = to_idx(blk.0);
        let is_hdr = func.block_align16.get(b).copied().unwrap_or(false);
        if let Some(slot) = align.get_mut(b) {
            let is_back = *slot;
            *slot = ord_pos != 0 && ((is_hdr && is_back) || (prev_terminates && (is_hdr || is_back)));
        }
        if !func.block_inst_range(blk).is_empty() {
            prev_terminates = block_ends_with_uncond_term(func, blk);
        }
    }
}

/// Encodes a post-RA [`MFunc`] into AArch64 instruction words via [`crate::enc`], automatically
/// relaxing out-of-range `Imm14` (`±32 KiB`) and `Imm19` (`±1 MiB`) conditional branches and
/// recording exact relocation, trap, unwind, and jump-table offsets directly from [`MNote`]s.
pub fn mencode<'a>(func: &MFunc<'a>, alloc: Alloc<'a>) -> Result<EncodedMFunc<'a>, MEncodeError> {
    if func.is_ssa {
        return Err(MEncodeError::StillInSsa);
    }
    mverify(func).map_err(MEncodeError::VerifyFailed)?;
    mencode_preverified(func, alloc)
}

/// Same as [`mencode`] for callers (`misel::emit_mfunc_ssa_a64`) that just ran `mverify(func)` on
/// the exact same post-RA [`MFunc`] with zero intervening mutations, avoiding a duplicate full
/// verification walk right before binary encoding.
pub(crate) fn mencode_preverified<'a>(
    func: &MFunc<'a>,
    alloc: Alloc<'a>,
) -> Result<EncodedMFunc<'a>, MEncodeError> {
    mencode_preverified_with_metering(
        func,
        #[cfg(feature = "sfi")]
        None,
        alloc,
    )
}

pub(super) fn mencode_preverified_with_metering<'a>(
    func: &MFunc<'a>,
    #[cfg(feature = "sfi")] metering: Option<super::sfi_meter::Metering>,
    alloc: Alloc<'a>,
) -> Result<EncodedMFunc<'a>, MEncodeError> {
    if func.is_ssa {
        return Err(MEncodeError::StillInSsa);
    }

    let n_ops = func.ops.len();
    let n_blocks = func.block_insts.len();

    let mut inst_enc = LinearGuard::new(
        with alloc = alloc { cap::Soa::<(bool, u32)>::from_elem((false, 0), n_ops) },
        move |v| v.drop_with(alloc),
    );
    let (relaxed, inst_word_off) = inst_enc.columns_mut();
    let mut encoded = EncodedMFunc {
        alloc,
        words: cap::Vec::new(),
        block_word_off: with alloc = alloc { cap::Vec::from_elem(0, n_blocks) },
        reloc_byte_offs: cap::Vec::new(),
        trap_byte_offs: cap::Vec::new(),
        unwind_byte_offs: cap::Vec::new(),
        table_adr_word_idxs: cap::Vec::new(),
        relaxed_branches: 0,
    };
    let block_word_off = encoded.block_word_off.as_mut_slice();
    let mut blk_enc = LinearGuard::new(
        with alloc = alloc { cap::Soa::<(u32, bool)>::from_elem((u32::MAX, false), n_blocks) },
        move |v| v.drop_with(alloc),
    );
    let (block_ord_pos, is_backedge_target) = blk_enc.columns_mut();
    for (ord_pos, &blk) in func.block_order.iter().enumerate() {
        let b = to_idx(blk.0);
        if let Some(slot) = block_ord_pos.get_mut(b) {
            *slot = u32_of(ord_pos).unwrap_or(u32::MAX);
        }
    }
    for (ord_pos, &blk) in func.block_order.iter().enumerate() {
        let b = to_idx(blk.0);
        let Some(&(start, end)) = func.block_insts.get(b) else {
            continue;
        };
        for &op in func.ops.get(to_idx(start)..to_idx(end)).unwrap_or(&[]) {
            if let Some(t) = op.branch_target() {
                let tb = to_idx(t.0);
                if block_ord_pos
                    .get(tb)
                    .is_some_and(|&pos| usize::try_from(pos).unwrap_or(usize::MAX) <= ord_pos)
                {
                    if let Some(flag) = is_backedge_target.get_mut(tb) {
                        *flag = true;
                    }
                }
            }
        }
    }

    let align_blocks = is_backedge_target;
    plan_block_alignment(func, align_blocks);

    // Bounded monotone fixed-point layout + `Imm14`/`Imm19` range relaxation.
    let mut total_words: u32 = 0;
    let mut converged = false;
    for _ in 0..MAX_RELAX_ROUNDS {
        let mut cursor: u32 = 0;
        for &blk in func.block_order.iter() {
            let b = to_idx(blk.0);
            if align_blocks.get(b).copied().unwrap_or(false) {
                let pad = (4 - (cursor & 3)) & 3;
                cursor = cursor.checked_add(pad).ok_or(MEncodeError::CodeTooLarge)?;
            }
            if let Some(slot) = block_word_off.get_mut(b) {
                *slot = cursor;
            }
            let Some(&(start, end)) = func.block_insts.get(b) else {
                continue;
            };
            for i in to_idx(start)..to_idx(end) {
                if let Some(slot) = inst_word_off.get_mut(i) {
                    *slot = cursor;
                }
                let Some(op) = func.ops.get(i) else {
                    continue;
                };
                let is_relaxed = relaxed.get(i).copied().unwrap_or(false);
                let count = inst_word_count(op, is_relaxed, MInst(u32_of(i).unwrap_or(u32::MAX)))?;
                cursor = cursor.checked_add(count).ok_or(MEncodeError::CodeTooLarge)?;
            }
        }
        total_words = cursor;

        let mut changed = false;
        for &blk in func.block_order.iter() {
            let Some(&(start, end)) = func.block_insts.get(to_idx(blk.0)) else {
                continue;
            };
            for i in to_idx(start)..to_idx(end) {
                if relaxed.get(i).copied().unwrap_or(false) {
                    continue;
                }
                let Some(&op) = func.ops.get(i) else {
                    continue;
                };
                let inst_off = inst_word_off.get(i).copied().unwrap_or(0);
                let needs_relax = if op.is_conditional_branch() {
                    match op {
                        MOp::Tbz { target, .. } | MOp::Tbnz { target, .. } => {
                            let target_off = block_word_off.get(to_idx(target.0)).copied().unwrap_or(0);
                            let delta = i64::from(target_off) - i64::from(inst_off);
                            !(IMM14_MIN_WORDS..=IMM14_MAX_WORDS).contains(&delta)
                        }
                        MOp::BCond { target, .. } | MOp::Cbz { target, .. } | MOp::Cbnz { target, .. } => {
                            let target_off = block_word_off.get(to_idx(target.0)).copied().unwrap_or(0);
                            let delta = i64::from(target_off) - i64::from(inst_off);
                            !(IMM19_MIN_WORDS..=IMM19_MAX_WORDS).contains(&delta)
                        }
                        MOp::Mov { .. }
                        | MOp::MovImm { .. }
                        | MOp::MovSp { .. }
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
                        | MOp::VecAlu { .. }
                        | MOp::Adrp { .. }
                        | MOp::AddLo12 { .. }
                        | MOp::AdrTable { .. }
                        | MOp::Bl
                        | MOp::BExt
                        | MOp::Blr { .. }
                        | MOp::Br { .. }
                        | MOp::B { .. }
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
                        | MOp::RawWord { .. }
                        | MOp::ParallelCopy { .. } => false,
                    }
                } else {
                    false
                };
                if needs_relax {
                    if let Some(slot) = relaxed.get_mut(i) {
                        *slot = true;
                        changed = true;
                    }
                }
            }
        }

        if !changed {
            converged = true;
            break;
        }
    }

    if !converged {
        return Err(MEncodeError::RelaxationDidNotConverge);
    }

    let _total_bytes = total_words.checked_mul(4).ok_or(MEncodeError::CodeTooLarge)?;

    let mut n_relocs = 0usize;
    let mut n_traps = 0usize;
    let mut n_unwinds = 0usize;
    let mut n_tables = 0usize;
    let mut n_stubs = 0usize;
    for note in func.notes().iter() {
        match note.kind {
            MNoteKind::Reloc { .. } => n_relocs += 1,
            MNoteKind::Trap { .. } => n_traps += 1,
            MNoteKind::Unwind { .. } => n_unwinds += 1,
            MNoteKind::JumpTableAnchor { .. } => n_tables += 1,
            MNoteKind::LocalStub { .. } => n_stubs += 1,
            MNoteKind::Volatile | MNoteKind::CallClobbers { .. } => {}
        }
    }
    for op in func.ops.iter() {
        if matches!(op, MOp::AdrTable { .. }) {
            n_tables += 1;
        }
    }

    let words = &mut encoded.words;
    with alloc = alloc {
        words.reserve_exact(to_idx(total_words));
        encoded.reloc_byte_offs.reserve_exact(n_relocs);
        encoded.trap_byte_offs.reserve_exact(n_traps);
        encoded.unwind_byte_offs.reserve_exact(n_unwinds);
        encoded.table_adr_word_idxs.reserve_exact(n_tables);
    }
    let mut local_stub_sites = with alloc = alloc {
        crate::scratch_vec(cap::Vec::with_capacity(n_stubs))
    };

    // Final 1-pass emission: every block offset & displacement is exact!
    for &blk in func.block_order.iter() {
        let b = to_idx(blk.0);
        if align_blocks.get(b).copied().unwrap_or(false) {
            let cur = u32_of(words.len()).ok_or(MEncodeError::CodeTooLarge)?;
            let pad = (4 - (cur & 3)) & 3;
            for _ in 0..pad {
                with alloc = alloc { words.push(enc::nop()); }
            }
        }

        let Some(&(start, end)) = func.block_insts.get(b) else {
            continue;
        };
        for i in to_idx(start)..to_idx(end) {
            let inst = MInst(u32_of(i).unwrap_or(u32::MAX));
            let word_idx = u32_of(words.len()).ok_or(MEncodeError::CodeTooLarge)?;
            let byte_off = word_idx.checked_mul(4).ok_or(MEncodeError::CodeTooLarge)?;
            let Some(op) = func.ops.get(i) else {
                continue;
            };

            // Record exact metadata from attached notes (preserving attachment order isn't required;
            // each instruction's byte offset is exact!).
            let is_adr_table = matches!(op, MOp::AdrTable { .. });
            if let MOp::AdrTable { table_id, .. } = *op {
                with alloc = alloc { encoded.table_adr_word_idxs.push(TableAdrAt { table_id, word_idx }); }
            }
            let mut cur_note = func.note_idx.get(i).copied().unwrap_or(NO_NOTE);
            while cur_note != NO_NOTE {
                let Some(&note) = func.notes().get(to_idx(cur_note)) else {
                    break;
                };
                with alloc = alloc {
                    match note.kind {
                        MNoteKind::Reloc { kind, target, addend } => {
                            encoded.reloc_byte_offs.push(RelocAt { byte_off, kind, target, addend });
                        }
                        MNoteKind::Trap { trap_idx } => {
                            encoded.trap_byte_offs.push(TrapAt { byte_off, trap_idx });
                        }
                        MNoteKind::Unwind { unwind_idx } => {
                            encoded.unwind_byte_offs.push(UnwindAt { byte_off, unwind_idx });
                        }
                        MNoteKind::JumpTableAnchor { table_id } => {
                            if !is_adr_table {
                                encoded.table_adr_word_idxs.push(TableAdrAt { table_id, word_idx });
                            }
                        }
                        MNoteKind::LocalStub { kind } => {
                            local_stub_sites.0.push((kind, word_idx));
                        }
                        MNoteKind::Volatile | MNoteKind::CallClobbers { .. } => {}
                    }
                }
                cur_note = note.next;
            }

            let is_relaxed = relaxed.get(i).copied().unwrap_or(false);
            if is_relaxed {
                encoded.relaxed_branches = encoded.relaxed_branches.saturating_add(1);
            }
            with alloc = alloc { encode_inst(op, inst, word_idx, is_relaxed, block_word_off, words)?; }
        }
    }

    // Append any referenced local PC-relative SME2 micro-kernel stubs once per kind and patch their `bl` call sites.
    if !local_stub_sites.is_empty() {
        for kind in [
            LocalStubKind::Sme2GemmF32,
            LocalStubKind::Sme2GemmF64,
            LocalStubKind::Sme2GemmI8I32,
            LocalStubKind::Sme2GemmU8U32,
            LocalStubKind::Sme2GemmBf16F32,
            LocalStubKind::Sme2GemmF16F32,
            LocalStubKind::Sme2EpilogueF32,
            LocalStubKind::Sme2EpilogueF32Relu,
        ] {
            if !local_stub_sites.as_slice().iter().any(|&(k, _)| k == kind) {
                continue;
            }
            while words.len() % 4 != 0 {
                with alloc = alloc { words.push(enc::nop()); }
            }
            let stub_w = u32_of(words.len()).ok_or(MEncodeError::CodeTooLarge)?;
            with alloc = alloc {
                let stub_words = match kind {
                    LocalStubKind::Sme2GemmF32 => super::sme2::emit_sme2_gemm_f32_words(),
                    LocalStubKind::Sme2GemmF64 => super::sme2::emit_sme2_gemm_f64_words(),
                    LocalStubKind::Sme2GemmI8I32 => super::sme2::emit_sme2_gemm_i8_i32_words(),
                    LocalStubKind::Sme2GemmU8U32 => super::sme2::emit_sme2_gemm_u8_u32_words(),
                    LocalStubKind::Sme2GemmBf16F32 => super::sme2::emit_sme2_gemm_bf16_f32_words(),
                    LocalStubKind::Sme2GemmF16F32 => super::sme2::emit_sme2_gemm_f16_f32_words(),
                    LocalStubKind::Sme2EpilogueF32 => {
                        super::sme2::emit_sme2_epilogue_f32_kernel_words(false)
                    }
                    LocalStubKind::Sme2EpilogueF32Relu => {
                        super::sme2::emit_sme2_epilogue_f32_kernel_words(true)
                    }
                };
                let stub_words = LinearGuard::new(stub_words, |v| v.drop_with(alloc));
                if stub_words.is_empty() {
                    return Err(MEncodeError::CodeTooLarge);
                }
                words.extend_from_slice(stub_words.as_slice());
            }
            for &(site_kind, bl_w) in local_stub_sites.as_slice() {
                if site_kind == kind {
                    let delta64 = i64::from(stub_w) - i64::from(bl_w);
                    if !(IMM26_MIN_WORDS..=IMM26_MAX_WORDS).contains(&delta64) {
                        return Err(MEncodeError::CodeTooLarge);
                    }
                    let delta = stub_w.wrapping_sub(bl_w).cast_signed();
                    *words.get_mut(to_idx(bl_w)).ok_or(MEncodeError::CodeTooLarge)? = enc::bl(delta);
                }
            }
        }
    }

    #[cfg(feature = "sfi")]
    if let Some(metering) = metering {
        super::sfi_meter::insert(&mut encoded, &func.ops, inst_word_off, metering)?;
    }
    Ok(encoded)
}

fn req_gpr_or_zr(inst: MInst, reg: MReg) -> Result<u32, MEncodeError> {
    match reg {
        MReg::V(vreg) => Err(MEncodeError::UnloweredVReg { inst, vreg }),
        MReg::P(preg) => preg.gpr_or_zr_enc().ok_or(MEncodeError::IllegalPReg { inst, preg }),
    }
}

fn req_gpr_or_sp(inst: MInst, reg: MReg) -> Result<u32, MEncodeError> {
    match reg {
        MReg::V(vreg) => Err(MEncodeError::UnloweredVReg { inst, vreg }),
        MReg::P(preg) => preg.gpr_or_sp_enc().ok_or(MEncodeError::IllegalPReg { inst, preg }),
    }
}

fn req_vec(inst: MInst, reg: MReg) -> Result<u32, MEncodeError> {
    match reg {
        MReg::V(vreg) => Err(MEncodeError::UnloweredVReg { inst, vreg }),
        MReg::P(preg) => preg.vec_enc().ok_or(MEncodeError::IllegalPReg { inst, preg }),
    }
}

fn encode_mov_imm_words(rd: u32, imm: u64, wide: bool) -> ([u32; 4], u32) {
    let mut out = [0u32; 4];
    match mov_imm_plan(imm, wide, rd != enc::ZR) {
        MovImmPlan::Logical(nrs) => {
            let word = enc::sf(wide, enc::orr_imm_nrs(rd, enc::ZR, nrs));
            ([word, 0, 0, 0], 1)
        }
        MovImmPlan::MoveWide { invert, mut mask } => {
            let count = mask.count_ones();
            for (i, slot) in out.iter_mut().enumerate() {
                if mask == 0 {
                    break;
                }
                let hw = mask.trailing_zeros();
                mask &= mask - 1;
                let half = chunk16(imm, hw);
                let word = if i != 0 {
                    enc::movk(rd, half, hw)
                } else if invert {
                    enc::movn(rd, (!half) & 0xffff, hw)
                } else {
                    enc::movz(rd, half, hw)
                };
                *slot = enc::sf(wide, word);
            }
            (out, count)
        }
    }
}

fn inst_word_count(op: &MOp, is_relaxed: bool, inst: MInst) -> Result<u32, MEncodeError> {
    match op.encoding_size() {
        EncodingSize::One => Ok(1),
        EncodingSize::Relaxable => Ok(if is_relaxed { 2 } else { 1 }),
        EncodingSize::MovImm { dst, imm, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            Ok(mov_imm_plan(imm, wide, rd != enc::ZR).word_count())
        }
        EncodingSize::ParallelCopy => Err(MEncodeError::UnloweredParallelCopy { inst }),
    }
}

fn branch_delta_i32(
    inst: MInst,
    target: MBlock,
    from_word: u32,
    block_word_off: &[u32],
    min_words: i64,
    max_words: i64,
) -> Result<i32, MEncodeError> {
    let target_word = block_word_off
        .get(to_idx(target.0))
        .copied()
        .ok_or(MEncodeError::InvalidOperand { inst })?;
    let delta = i64::from(target_word) - i64::from(from_word);
    match i32::try_from(delta) {
        Ok(words) if (min_words..=max_words).contains(&delta) => Ok(words),
        Ok(_) | Err(_) => Err(MEncodeError::BranchOutOfRange { inst, target, word_delta: delta }),
    }
}

fn shift_bits(shift: Option<MShift>) -> u32 {
    match shift {
        Some(sh) => (sh.kind_bits() << 22) | (u32::from(sh.amount()) << 10),
        None => 0,
    }
}

fn encode_mem_single(
    inst: MInst,
    rt: u32,
    addr: AddrMode,
    size: MemSize,
    is_load: bool,
    signed: bool,
) -> Result<u32, MEncodeError> {
    // Helper turning unsigned `opc = 01` into signed 64-bit destination `opc = 10` (`ldrsb`/`ldrsh`/`ldrsw`).
    let apply_signed = |w: u32| -> u32 {
        if signed {
            (w & !(0b11u32 << 22)) | (0b10u32 << 22)
        } else {
            w
        }
    };

    match addr {
        AddrMode::BaseOff { base, off } => {
            let rn = req_gpr_or_sp(inst, base)?;
            let bytes = size.byte_size().cast_signed();
            if size == MemSize::Q128 {
                if off >= 0 && (off % 16) == 0 && (off / 16) <= 4095 {
                    let imm12 = (off / 16).cast_unsigned();
                    return Ok(if is_load {
                        enc::ldr_q(rt, rn, imm12)
                    } else {
                        enc::str_q(rt, rn, imm12)
                    });
                }
                if (-256..=255).contains(&off) {
                    return Ok(if is_load {
                        enc::ldur_q(rt, rn, off)
                    } else {
                        enc::stur_q(rt, rn, off)
                    });
                }
                return Err(MEncodeError::InvalidOperand { inst });
            }

            let enc_sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let mut word = if off >= 0 && (off % bytes) == 0 && (off / bytes) <= 4095 {
                let imm12 = (off / bytes).cast_unsigned();
                if is_load {
                    enc::ldr(enc_sz, rt, rn, imm12)
                } else {
                    enc::str(enc_sz, rt, rn, imm12)
                }
            } else if (-256..=255).contains(&off) {
                if is_load {
                    enc::ldur(enc_sz, rt, rn, off)
                } else {
                    enc::stur(enc_sz, rt, rn, off)
                }
            } else {
                return Err(MEncodeError::InvalidOperand { inst });
            };
            if size.is_fp_or_vec() {
                word = enc::fp_access(word);
            } else if is_load {
                word = apply_signed(word);
            }
            Ok(word)
        }
        AddrMode::ScaledIdx { base, idx, shift } => {
            let rn = req_gpr_or_sp(inst, base)?;
            let rm = req_gpr_or_zr(inst, idx)?;
            let scaled = shift != 0 && shift == size.scale_shift();
            if size == MemSize::Q128 {
                return Ok(if is_load {
                    enc::ldr_q_reg(rt, rn, rm, scaled)
                } else {
                    enc::str_q_reg(rt, rn, rm, scaled)
                });
            }
            let enc_sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let mut word = if is_load {
                if scaled {
                    enc::ldr_reg_scaled(enc_sz, rt, rn, rm)
                } else {
                    enc::ldr_reg(enc_sz, rt, rn, rm)
                }
            } else if scaled {
                enc::str_reg_scaled(enc_sz, rt, rn, rm)
            } else {
                enc::str_reg(enc_sz, rt, rn, rm)
            };
            if size.is_fp_or_vec() {
                word = enc::fp_access(word);
            } else if is_load {
                word = apply_signed(word);
            }
            Ok(word)
        }
        AddrMode::UxtwIdx { base, idx, shift } => {
            let rn = req_gpr_or_sp(inst, base)?;
            let rm = req_gpr_or_zr(inst, idx)?;
            let scaled = shift != 0 && shift == size.scale_shift();
            if size == MemSize::Q128 {
                let w = if is_load {
                    enc::ldr_q_reg(rt, rn, rm, scaled)
                } else {
                    enc::str_q_reg(rt, rn, rm, scaled)
                };
                // Change `option = 011` (LSL) to `option = 010` (UXTW) by clearing bit 13.
                return Ok(w & !(1u32 << 13));
            }
            let enc_sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let mut word = if is_load {
                if scaled {
                    enc::ldr_reg_uxtw_scaled(enc_sz, rt, rn, rm)
                } else {
                    enc::ldr_reg_uxtw(enc_sz, rt, rn, rm)
                }
            } else if scaled {
                enc::str_reg_uxtw_scaled(enc_sz, rt, rn, rm)
            } else {
                enc::str_reg_uxtw(enc_sz, rt, rn, rm)
            };
            if size.is_fp_or_vec() {
                word = enc::fp_access(word);
            } else if is_load {
                word = apply_signed(word);
            }
            Ok(word)
        }
        AddrMode::PostIdx { base, off } | AddrMode::PreIdx { base, off } => {
            let rn = req_gpr_or_sp(inst, base)?;
            let simm9 = i32::from(off);
            if !(-256..=255).contains(&simm9) {
                return Err(MEncodeError::InvalidOperand { inst });
            }
            let is_post = matches!(addr, AddrMode::PostIdx { .. });
            // ARM64 immediate writeback bits (11:10): post-index = 01 (`0x0400`), pre-index = 11 (`0x0c00`).
            let wb_bits: u32 = if is_post { 0x0400 } else { 0x0c00 };
            if size == MemSize::Q128 {
                return Ok(match (is_load, is_post) {
                    (true, true) => enc::ldr_q_post(rt, rn, simm9),
                    (false, true) => enc::str_q_post(rt, rn, simm9),
                    (true, false) => enc::ldur_q(rt, rn, simm9) | wb_bits,
                    (false, false) => enc::stur_q(rt, rn, simm9) | wb_bits,
                });
            }
            if size == MemSize::X64 && is_post {
                return Ok(if is_load {
                    enc::ldr_post(rt, rn, simm9)
                } else {
                    enc::str_post(rt, rn, simm9)
                });
            }
            let enc_sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let mut word = if is_load {
                enc::ldur(enc_sz, rt, rn, simm9) | wb_bits
            } else {
                enc::stur(enc_sz, rt, rn, simm9) | wb_bits
            };
            if size.is_fp_or_vec() {
                word = enc::fp_access(word);
            } else if is_load {
                word = apply_signed(word);
            }
            Ok(word)
        }
    }
}

fn encode_pair_mem(
    inst: MInst,
    rt0: u32,
    rt1: u32,
    base: MReg,
    off: i16,
    size: MemSize,
    post_idx: bool,
    pre_idx: bool,
    is_load: bool,
) -> Result<u32, MEncodeError> {
    let rn = req_gpr_or_sp(inst, base)?;
    let off32 = i32::from(off);
    // Bits 24:23 in `LDP`/`STP`: post-index = `01`, signed-offset = `10`, pre-index = `11`.
    let set_pair_mode = |off_word: u32| -> u32 {
        if post_idx {
            (off_word & !(0b11u32 << 23)) | (0b01u32 << 23)
        } else if pre_idx {
            (off_word & !(0b11u32 << 23)) | (0b11u32 << 23)
        } else {
            off_word
        }
    };

    match (size, is_load, post_idx, pre_idx) {
        (MemSize::B8 | MemSize::H16, _, _, _) | (_, _, true, true) => {
            Err(MEncodeError::InvalidOperand { inst })
        }
        (MemSize::X64, true, false, false) => Ok(enc::ldp_off(rt0, rt1, rn, off32)),
        (MemSize::X64, true, true, false) => Ok(enc::ldp_post(rt0, rt1, rn, off32)),
        (MemSize::X64, true, false, true) => Ok(set_pair_mode(enc::ldp_off(rt0, rt1, rn, off32))),
        (MemSize::X64, false, false, false) => Ok(enc::stp_off(rt0, rt1, rn, off32)),
        (MemSize::X64, false, true, false) => Ok(enc::stp_post(rt0, rt1, rn, off32)),
        (MemSize::X64, false, false, true) => Ok(enc::stp_pre(rt0, rt1, rn, off32)),

        (MemSize::W32, true, _, _) => Ok(set_pair_mode(enc::ldp_w_off(rt0, rt1, rn, off32))),
        (MemSize::W32, false, _, _) => Ok(set_pair_mode(enc::stp_w_off(rt0, rt1, rn, off32))),

        (MemSize::S32, true, _, _) => Ok(set_pair_mode(enc::ldp_s_off(rt0, rt1, rn, off32))),
        (MemSize::S32, false, _, _) => Ok(set_pair_mode(enc::stp_s_off(rt0, rt1, rn, off32))),

        (MemSize::D64, true, false, false) => Ok(enc::ldp_d_off(rt0, rt1, rn, off32)),
        (MemSize::D64, true, true, false) => Ok(enc::ldp_post_d(rt0, rt1, rn, off32)),
        (MemSize::D64, true, false, true) => Ok(set_pair_mode(enc::ldp_d_off(rt0, rt1, rn, off32))),
        (MemSize::D64, false, false, false) => Ok(enc::stp_d_off(rt0, rt1, rn, off32)),
        (MemSize::D64, false, true, false) => Ok(enc::stp_post_d(rt0, rt1, rn, off32)),
        (MemSize::D64, false, false, true) => Ok(enc::stp_pre_d(rt0, rt1, rn, off32)),

        (MemSize::Q128, true, false, false) => Ok(enc::ldp_q_off(rt0, rt1, rn, off32 / 16)),
        (MemSize::Q128, true, true, false) => Ok(enc::ldp_q_post(rt0, rt1, rn, off32 / 16)),
        (MemSize::Q128, true, false, true) => Ok(set_pair_mode(enc::ldp_q_off(rt0, rt1, rn, off32 / 16))),
        (MemSize::Q128, false, false, false) => Ok(enc::stp_q_off(rt0, rt1, rn, off32 / 16)),
        (MemSize::Q128, false, true, false) => Ok(enc::stp_q_post(rt0, rt1, rn, off32 / 16)),
        (MemSize::Q128, false, false, true) => Ok(set_pair_mode(enc::stp_q_off(rt0, rt1, rn, off32 / 16))),

    }
}

fn encode_fp_alu(
    inst: MInst,
    fp_op: FpAluOp,
    dst: MReg,
    rn: MReg,
    rm: Option<MReg>,
    ra: Option<MReg>,
    double: bool,
) -> Result<u32, MEncodeError> {
    let ft = if double { Ftype::D } else { Ftype::S };
    match fp_op {
        FpAluOp::Add => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0010, double, rd, n, m))
        }
        FpAluOp::Sub => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0011, double, rd, n, m))
        }
        FpAluOp::Mul => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0000, double, rd, n, m))
        }
        FpAluOp::Div => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0001, double, rd, n, m))
        }
        FpAluOp::Fmax => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0100, double, rd, n, m))
        }
        FpAluOp::Fmin => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0101, double, rd, n, m))
        }
        FpAluOp::FmaxNm => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0110, double, rd, n, m))
        }
        FpAluOp::FminNm => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fbin(0b0111, double, rd, n, m))
        }
        FpAluOp::Madd => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            let a = req_vec(inst, ra.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fmadd(ft, rd, n, m, a))
        }
        FpAluOp::Msub => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            let a = req_vec(inst, ra.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fmsub(ft, rd, n, m, a))
        }
        FpAluOp::Mov => Ok(enc::fmov_reg(double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::Neg => Ok(enc::fneg(double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::Abs => Ok(enc::fp1_op(0b00_0001, double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::Sqrt => Ok(enc::fp1_op(0b00_0011, double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::RintN => Ok(enc::fp1_op(0b00_1000, double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::RintP => Ok(enc::fp1_op(0b00_1001, double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::RintM => Ok(enc::fp1_op(0b00_1010, double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::RintZ => Ok(enc::fp1_op(0b00_1011, double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::RintA => Ok(enc::fp1_op(0b00_1100, double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::CvtS2D => Ok(enc::fcvt(true, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::CvtD2S => Ok(enc::fcvt(false, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        FpAluOp::MovFromGpr => {
            let rd = req_vec(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            Ok(if double { enc::fmov_to_d(rd, n) } else { enc::fmov_to_s(rd, n) })
        }
        FpAluOp::MovToGpr => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_vec(inst, rn)?;
            Ok(if double { enc::fmov_from_d(rd, n) } else { enc::fmov_from_s(rd, n) })
        }
        FpAluOp::Scvtf { int_wide } => {
            Ok(enc::cvtf(true, int_wide, double, req_vec(inst, dst)?, req_gpr_or_zr(inst, rn)?))
        }
        FpAluOp::Ucvtf { int_wide } => {
            Ok(enc::cvtf(false, int_wide, double, req_vec(inst, dst)?, req_gpr_or_zr(inst, rn)?))
        }
        FpAluOp::Fcvtzs { int_wide } => {
            Ok(enc::fcvtz(true, int_wide, double, req_gpr_or_zr(inst, dst)?, req_vec(inst, rn)?))
        }
        FpAluOp::Fcvtzu { int_wide } => {
            Ok(enc::fcvtz(false, int_wide, double, req_gpr_or_zr(inst, dst)?, req_vec(inst, rn)?))
        }
    }
}

fn encode_vec_alu(
    inst: MInst,
    vec_op: VecAluOp,
    dst: MReg,
    rn: MReg,
    rm: Option<MReg>,
    elem_size: u8,
) -> Result<u32, MEncodeError> {
    let sz = u32::from(elem_size);
    let double = elem_size == 3;
    match vec_op {
        VecAluOp::Zero => Ok(enc::movi_zero_v(req_vec(inst, dst)?)),
        VecAluOp::Mov => {
            let n = req_vec(inst, rn)?;
            Ok(enc::orr_v(req_vec(inst, dst)?, n, n))
        }
        VecAluOp::Not => Ok(enc::not_v(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::And => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::and_v(true, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Orr => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::orr_v(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Eor => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::eor_v(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Bsl => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::bsl_v(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Bit => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::bit_v(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Bif => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::bif_v(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Add => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::add_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Sub => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::sub_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Mul => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::mul_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Mla => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::mla_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Mls => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::mls_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Smin => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::minmax_v(false, true, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Smax => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::minmax_v(false, false, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Umin => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::minmax_v(true, true, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Umax => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::minmax_v(true, false, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Sqadd => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::sat_addsub_v(false, false, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Uqadd => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::sat_addsub_v(true, false, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Sqsub => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::sat_addsub_v(false, true, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Uqsub => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::sat_addsub_v(true, true, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Fadd => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fadd_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Fsub => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fsub_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Fmul => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fmul_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Fdiv => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fdiv_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Fneg => Ok(enc::fneg_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Fabs => Ok(enc::fabs_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Fsqrt => Ok(enc::fsqrt_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Fmin | VecAluOp::Fmax | VecAluOp::FminNm | VecAluOp::FmaxNm => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fminmax_v(
                double,
                matches!(vec_op, VecAluOp::Fmin | VecAluOp::FminNm),
                matches!(vec_op, VecAluOp::FminNm | VecAluOp::FmaxNm),
                req_vec(inst, dst)?,
                req_vec(inst, rn)?,
                m,
            ))
        }
        VecAluOp::Fmla => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fmla_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Fmls => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::fmls_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Cmeq => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::cmeq_v(true, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Cmgt => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::cmgt_v(false, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Cmge => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::cmge_v(false, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Cmhi => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::cmgt_v(true, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Cmhs => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::cmge_v(true, sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::DupGen => Ok(enc::dup_gen_v(sz, req_vec(inst, dst)?, req_gpr_or_zr(inst, rn)?)),
        VecAluOp::DupElem0 => Ok(enc::dup_elem0_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Addv => Ok(enc::addv_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::AddpD => Ok(enc::addp_d(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Addp => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::addp_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::FaddpScalar => Ok(enc::faddp_scalar(double, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::FaddpV => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::faddp_v(double, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::UminvB => Ok(enc::uminv_b(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::UmovLane { lane } => {
            Ok(enc::umov_lane(sz, u32::from(lane), req_gpr_or_zr(inst, dst)?, req_vec(inst, rn)?))
        }
        VecAluOp::Ext { imm4 } => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::ext_v(req_vec(inst, dst)?, req_vec(inst, rn)?, m, u32::from(imm4)))
        }
        VecAluOp::Tbl1 => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::tbl1_v(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Neg => Ok(enc::neg_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Ushl => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::ushl_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Sshl => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::sshl_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::ShlImm { shift } => {
            Ok(enc::shl_imm_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, u32::from(shift)))
        }
        VecAluOp::UshrImm { shift } => {
            Ok(enc::ushr_imm_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, u32::from(shift)))
        }
        VecAluOp::SshrImm { shift } => {
            Ok(enc::sshr_imm_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?, u32::from(shift)))
        }
        VecAluOp::Rev32 => Ok(enc::rev32_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Rev16 => Ok(enc::rev16_v(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Rev64 => Ok(enc::rev64_v(sz, req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::InsGpr { lane } => {
            let rd = req_vec(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let imm5 = (u32::from(lane) << (sz + 1)) | (1u32 << sz);
            Ok(0x4e00_1c00 | ((imm5 & 0x1f) << 16) | (n << 5) | rd)
        }
        VecAluOp::InsElem0 { lane } => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let imm5 = (u32::from(lane) << (sz + 1)) | (1u32 << sz);
            Ok(0x6e00_0400 | ((imm5 & 0x1f) << 16) | (n << 5) | rd)
        }
        VecAluOp::Sdot => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(super::sme2::sdot_4s(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Udot => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(super::sme2::udot_4s(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Fcvtl4h => Ok(super::sme2::fcvtl_4s_4h(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Fcvtl2_8h => Ok(super::sme2::fcvtl2_4s_8h(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Fcvtn4s => Ok(super::sme2::fcvtn_4h_4s(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Bfcvtn4s => Ok(super::sme2::bfcvtn_4h_4s(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Shll4h16 => Ok(super::sme2::shll_4s_4h_16(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Shll2_8h16 => Ok(super::sme2::shll2_4s_8h_16(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::MoviImm { imm8 } => Ok(super::sme2::movi_16b_imm(req_vec(inst, dst)?, imm8)),
        VecAluOp::Cnt16b => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            Ok(0x4e20_5800 | (n << 5) | rd)
        }
        VecAluOp::Addlp { signed, accumulate } => {
            Ok(enc::addlp_v(sz, signed, accumulate, req_vec(inst, dst)?, req_vec(inst, rn)?))
        }
        VecAluOp::Xtn2s => Ok(enc::xtn_2s(req_vec(inst, dst)?, req_vec(inst, rn)?)),
        VecAluOp::Mull { signed, high, accumulate } => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::mull_v(sz, signed, high, accumulate, req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
        VecAluOp::Uzp2_4s => {
            let m = req_vec(inst, rm.ok_or(MEncodeError::InvalidOperand { inst })?)?;
            Ok(enc::uzp2_4s(req_vec(inst, dst)?, req_vec(inst, rn)?, m))
        }
    }
}

fn encode_inst(
    op: &MOp,
    inst: MInst,
    word_idx: u32,
    is_relaxed: bool,
    block_word_off: &[u32],
    out: &mut cap::Vec<u32>,
) -> Result<(), MEncodeError> using alloc: Alloc<'_> {
    match *op {
        MOp::Mov { dst, src, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let rm = req_gpr_or_zr(inst, src)?;
            out.push(enc::sf(wide, enc::mov(rd, rm)));
        }
        MOp::MovImm { dst, imm, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let (buf, count) = encode_mov_imm_words(rd, imm, wide);
            for &w in buf.get(..to_idx(count)).unwrap_or(&[]) {
                out.push(w);
            }
        }
        MOp::MovSp { dst, src } => {
            let rd = req_gpr_or_sp(inst, dst)?;
            let rn = req_gpr_or_sp(inst, src)?;
            out.push(enc::add_imm(rd, rn, 0, false));
        }
        MOp::AddImm { dst, rn, imm12, shift12, wide, sets_flags } => {
            let rd = if sets_flags { req_gpr_or_zr(inst, dst)? } else { req_gpr_or_sp(inst, dst)? };
            let n = req_gpr_or_sp(inst, rn)?;
            let base = enc::add_imm(rd, n, u32::from(imm12), shift12);
            let word = if sets_flags { base | (1u32 << 29) } else { base };
            out.push(enc::sf(wide, word));
        }
        MOp::SubImm { dst, rn, imm12, shift12, wide, sets_flags } => {
            let rd = if sets_flags { req_gpr_or_zr(inst, dst)? } else { req_gpr_or_sp(inst, dst)? };
            let n = req_gpr_or_sp(inst, rn)?;
            let word = if sets_flags {
                enc::subs_imm(rd, n, u32::from(imm12), shift12)
            } else {
                enc::sub_imm(rd, n, u32::from(imm12), shift12)
            };
            out.push(enc::sf(wide, word));
        }
        MOp::AddReg { dst, rn, rm, shift, wide, sets_flags } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            let base = if sets_flags { enc::adds(rd, n, m) } else { enc::add(rd, n, m) };
            out.push(enc::sf(wide, base | shift_bits(shift)));
        }
        MOp::SubReg { dst, rn, rm, shift, wide, sets_flags } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            let base = if sets_flags { enc::subs(rd, n, m) } else { enc::sub(rd, n, m) };
            out.push(enc::sf(wide, base | shift_bits(shift)));
        }
        MOp::AddExt { dst, rn, rm, ext, wide, sets_flags } => {
            let rd = if sets_flags { req_gpr_or_zr(inst, dst)? } else { req_gpr_or_sp(inst, dst)? };
            let n = req_gpr_or_sp(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            let base = match ext {
                MExt::Uxtb => enc::add_uxtb(rd, n, m),
                MExt::Uxth => enc::add_uxth(rd, n, m),
                MExt::Uxtw => enc::add_uxtw(rd, n, m),
                MExt::Sxtw => enc::add_uxtb(rd, n, m) | (0b110u32 << 13),
            };
            let word = if sets_flags { base | (1u32 << 29) } else { base };
            out.push(enc::sf(wide, word));
        }
        MOp::SubExt { dst, rn, rm, ext, wide, sets_flags } => {
            let rd = if sets_flags { req_gpr_or_zr(inst, dst)? } else { req_gpr_or_sp(inst, dst)? };
            let n = req_gpr_or_sp(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            let base = match ext {
                MExt::Uxtb => enc::sub_uxtb(rd, n, m),
                MExt::Uxth => enc::sub_uxth(rd, n, m),
                MExt::Uxtw => enc::sub_uxtw(rd, n, m),
                MExt::Sxtw => enc::sub_uxtb(rd, n, m) | (0b110u32 << 13),
            };
            let word = if sets_flags { base | (1u32 << 29) } else { base };
            out.push(enc::sf(wide, word));
        }
        MOp::LogicalImm { dst, rn, imm, kind, wide } => {
            let rd = match kind {
                LogicalKind::Ands => req_gpr_or_zr(inst, dst)?,
                LogicalKind::And | LogicalKind::Orr | LogicalKind::Eor => req_gpr_or_sp(inst, dst)?,
            };
            let n = req_gpr_or_zr(inst, rn)?;
            let width = if wide { 64 } else { 32 };
            let nrs = trunc_u32(enc::logical_imm(imm, width).ok_or(MEncodeError::InvalidOperand { inst })?);
            let word = match kind {
                LogicalKind::And => enc::and_imm_nrs(rd, n, nrs),
                LogicalKind::Orr => enc::orr_imm_nrs(rd, n, nrs),
                LogicalKind::Eor => enc::eor_imm_nrs(rd, n, nrs),
                LogicalKind::Ands => enc::ands_imm(rd, n, nrs),
            };
            out.push(enc::sf(wide, word));
        }
        MOp::LogicalReg { dst, rn, rm, shift, invert_rm, kind, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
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
            out.push(enc::sf(wide, base | shift_bits(shift)));
        }
        MOp::Mvn { dst, rm, shift, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let m = req_gpr_or_zr(inst, rm)?;
            let (sk, amt) = match shift {
                Some(sh) => (sh.kind_bits(), u32::from(sh.amount())),
                None => (0, 0),
            };
            out.push(enc::mvn_shifted(wide, rd, m, sk, amt));
        }
        MOp::ShiftVar { dst, rn, rm, kind, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            let base = match kind {
                ShiftKind::Lsl => enc::lslv(rd, n, m),
                ShiftKind::Lsr => enc::lsrv(rd, n, m),
                ShiftKind::Asr => enc::asrv(rd, n, m),
                ShiftKind::Ror => enc::rorv(rd, n, m),
            };
            out.push(enc::sf(wide, base));
        }
        MOp::Ubfm { dst, rn, immr, imms, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let word = if wide {
                enc::ubfm(rd, n, u32::from(immr), u32::from(imms))
            } else {
                enc::ubfm_w(rd, n, u32::from(immr), u32::from(imms))
            };
            out.push(word);
        }
        MOp::Sbfm { dst, rn, immr, imms, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let word = if wide {
                enc::sbfm(rd, n, u32::from(immr), u32::from(imms))
            } else {
                enc::sbfm_w(rd, n, u32::from(immr), u32::from(imms))
            };
            out.push(word);
        }
        MOp::Bfxil { dst, rn, lsb, width, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            out.push(enc::bfxil(wide, rd, n, u32::from(lsb), u32::from(width)));
        }
        MOp::Extr { dst, rn, rm, lsb, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            let word = if wide {
                enc::extr(rd, n, m, u32::from(lsb))
            } else {
                enc::extr_w(rd, n, m, u32::from(lsb))
            };
            out.push(word);
        }
        MOp::Rbit { dst, rn, wide } => {
            out.push(enc::sf(wide, enc::rbit(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?)));
        }
        MOp::Clz { dst, rn, wide } => {
            out.push(enc::sf(wide, enc::clz(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?)));
        }
        MOp::Rev { dst, rn, wide } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            out.push(if wide { enc::rev(rd, n) } else { enc::rev_w(rd, n) });
        }
        MOp::Mul { dst, rn, rm, wide } => {
            out.push(enc::sf(
                wide,
                enc::mul(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?),
            ));
        }
        MOp::Madd { dst, rn, rm, ra, wide } => {
            out.push(enc::sf(
                wide,
                enc::madd(
                    req_gpr_or_zr(inst, dst)?,
                    req_gpr_or_zr(inst, rn)?,
                    req_gpr_or_zr(inst, rm)?,
                    req_gpr_or_zr(inst, ra)?,
                ),
            ));
        }
        MOp::Msub { dst, rn, rm, ra, wide } => {
            out.push(enc::sf(
                wide,
                enc::msub(
                    req_gpr_or_zr(inst, dst)?,
                    req_gpr_or_zr(inst, rn)?,
                    req_gpr_or_zr(inst, rm)?,
                    req_gpr_or_zr(inst, ra)?,
                ),
            ));
        }
        MOp::Umulh { dst, rn, rm } => {
            out.push(enc::umulh(
                req_gpr_or_zr(inst, dst)?,
                req_gpr_or_zr(inst, rn)?,
                req_gpr_or_zr(inst, rm)?,
            ));
        }
        MOp::Smulh { dst, rn, rm } => {
            out.push(enc::smulh(
                req_gpr_or_zr(inst, dst)?,
                req_gpr_or_zr(inst, rn)?,
                req_gpr_or_zr(inst, rm)?,
            ));
        }
        MOp::CarryAddSub { dst, rn, rm, is_sub, sets_flags } => {
            let rd = req_gpr_or_zr(inst, dst)?;
            let r1 = req_gpr_or_zr(inst, rn)?;
            let r2 = req_gpr_or_zr(inst, rm)?;
            let word = match (is_sub, sets_flags) {
                (false, false) => enc::adc(rd, r1, r2),
                (false, true) => enc::adcs(rd, r1, r2),
                (true, false) => enc::sbc(rd, r1, r2),
                (true, true) => enc::sbcs(rd, r1, r2),
            };
            out.push(word);
        }
        MOp::Udiv { dst, rn, rm, wide } => {
            out.push(enc::sf(
                wide,
                enc::udiv(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?),
            ));
        }
        MOp::Sdiv { dst, rn, rm, wide } => {
            out.push(enc::sf(
                wide,
                enc::sdiv(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?),
            ));
        }
        MOp::Umin { dst, rn, rm, wide } => {
            out.push(enc::sf(
                wide,
                enc::cssc_minmax(true, true, req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?),
            ));
        }
        MOp::Umax { dst, rn, rm, wide } => {
            out.push(enc::sf(
                wide,
                enc::cssc_minmax(true, false, req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?),
            ));
        }
        MOp::Smin { dst, rn, rm, wide } => {
            out.push(enc::sf(
                wide,
                enc::cssc_minmax(false, true, req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?),
            ));
        }
        MOp::Smax { dst, rn, rm, wide } => {
            out.push(enc::sf(
                wide,
                enc::cssc_minmax(false, false, req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?),
            ));
        }
        MOp::CmpImm { rn, imm12, shift12, wide } => {
            let n = req_gpr_or_sp(inst, rn)?;
            out.push(enc::sf(wide, enc::subs_imm(enc::ZR, n, u32::from(imm12), shift12)));
        }
        MOp::CmpReg { rn, rm, shift, wide } => {
            let n = req_gpr_or_zr(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            out.push(enc::sf(wide, enc::cmp(n, m) | shift_bits(shift)));
        }
        MOp::TstImm { rn, imm, wide } => {
            let n = req_gpr_or_zr(inst, rn)?;
            let width = if wide { 64 } else { 32 };
            let nrs = trunc_u32(enc::logical_imm(imm, width).ok_or(MEncodeError::InvalidOperand { inst })?);
            out.push(enc::sf(wide, enc::ands_imm(enc::ZR, n, nrs)));
        }
        MOp::TstReg { rn, rm, wide } => {
            out.push(enc::sf(wide, enc::ands(enc::ZR, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?)));
        }
        MOp::CcmpImm { rn, imm5, nzcv, cond, wide } => {
            out.push(enc::sf(
                wide,
                enc::ccmp_imm(req_gpr_or_zr(inst, rn)?, u32::from(imm5), u32::from(nzcv), cond.to_enc()),
            ));
        }
        MOp::CcmpReg { rn, rm, nzcv, cond, wide } => {
            out.push(enc::sf(
                wide,
                enc::ccmp_reg(
                    req_gpr_or_zr(inst, rn)?,
                    req_gpr_or_zr(inst, rm)?,
                    u32::from(nzcv),
                    cond.to_enc(),
                ),
            ));
        }
        MOp::Csel { dst, rn, rm, cond, wide } => {
            out.push(enc::sf(
                wide,
                enc::csel(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?, cond.to_enc()),
            ));
        }
        MOp::Csinc { dst, rn, rm, cond, wide } => {
            out.push(enc::sf(
                wide,
                enc::csinc(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?, cond.to_enc()),
            ));
        }
        MOp::Csinv { dst, rn, rm, cond, wide } => {
            out.push(enc::sf(
                wide,
                enc::csinv(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?, cond.to_enc()),
            ));
        }
        MOp::Csneg { dst, rn, rm, cond, wide } => {
            out.push(enc::sf(
                wide,
                enc::csneg(req_gpr_or_zr(inst, dst)?, req_gpr_or_zr(inst, rn)?, req_gpr_or_zr(inst, rm)?, cond.to_enc()),
            ));
        }
        MOp::Ldr { dst, addr, size, signed } => {
            let rt = if size.is_fp_or_vec() { req_vec(inst, dst)? } else { req_gpr_or_zr(inst, dst)? };
            out.push(encode_mem_single(inst, rt, addr, size, true, signed)?);
        }
        MOp::Str { src, addr, size } => {
            let rt = if size.is_fp_or_vec() { req_vec(inst, src)? } else { req_gpr_or_zr(inst, src)? };
            out.push(encode_mem_single(inst, rt, addr, size, false, false)?);
        }
        MOp::Ldp { dst0, dst1, base, off, size, post_idx, pre_idx } => {
            let (rt0, rt1) = if size.is_fp_or_vec() {
                (req_vec(inst, dst0)?, req_vec(inst, dst1)?)
            } else {
                (req_gpr_or_zr(inst, dst0)?, req_gpr_or_zr(inst, dst1)?)
            };
            out.push(encode_pair_mem(inst, rt0, rt1, base, off, size, post_idx, pre_idx, true)?);
        }
        MOp::Stp { src0, src1, base, off, size, post_idx, pre_idx } => {
            let (rt0, rt1) = if size.is_fp_or_vec() {
                (req_vec(inst, src0)?, req_vec(inst, src1)?)
            } else {
                (req_gpr_or_zr(inst, src0)?, req_gpr_or_zr(inst, src1)?)
            };
            out.push(encode_pair_mem(inst, rt0, rt1, base, off, size, post_idx, pre_idx, false)?);
        }
        MOp::FpAlu { op: fp_op, dst, rn, rm, ra, double } => {
            out.push(encode_fp_alu(inst, fp_op, dst, rn, rm, ra, double)?);
        }
        MOp::FpCmp { rn, rm, double } => {
            out.push(enc::fcmp(double, req_vec(inst, rn)?, req_vec(inst, rm)?));
        }
        MOp::Fcsel { dst, rn, rm, cond, double } => {
            out.push(enc::fcsel(
                double,
                req_vec(inst, dst)?,
                req_vec(inst, rn)?,
                req_vec(inst, rm)?,
                cond.to_enc(),
            ));
        }
        MOp::VecAlu { op: vec_op, dst, rn, rm, elem_size } => {
            out.push(encode_vec_alu(inst, vec_op, dst, rn, rm, elem_size)?);
        }
        MOp::Adrp { dst } => {
            out.push(enc::adrp(req_gpr_or_zr(inst, dst)?, 0));
        }
        MOp::AddLo12 { dst, rn } => {
            out.push(enc::add_imm(req_gpr_or_sp(inst, dst)?, req_gpr_or_sp(inst, rn)?, 0, false));
        }
        MOp::AdrTable { dst, .. } => {
            out.push(enc::adr(req_gpr_or_zr(inst, dst)?, 0));
        }
        MOp::Bl => {
            out.push(enc::bl(0));
        }
        MOp::BExt => {
            out.push(enc::b(0));
        }
        MOp::Blr { target } => {
            out.push(enc::blr(req_gpr_or_zr(inst, target)?));
        }
        MOp::Br { target } => {
            out.push(enc::br(req_gpr_or_zr(inst, target)?));
        }
        MOp::B { target } => {
            let delta = branch_delta_i32(inst, target, word_idx, block_word_off, IMM26_MIN_WORDS, IMM26_MAX_WORDS)?;
            out.push(enc::b(delta));
        }
        MOp::BCond { cond, target } => {
            if matches!(cond, MCond::Al | MCond::Nv) {
                let delta = branch_delta_i32(inst, target, word_idx, block_word_off, IMM26_MIN_WORDS, IMM26_MAX_WORDS)?;
                out.push(enc::b(delta));
                if is_relaxed {
                    out.push(enc::nop());
                }
            } else if is_relaxed {
                let b_word = word_idx.checked_add(1).ok_or(MEncodeError::CodeTooLarge)?;
                let delta = branch_delta_i32(inst, target, b_word, block_word_off, IMM26_MIN_WORDS, IMM26_MAX_WORDS)?;
                out.push(enc::b_cond(cond.invert().to_enc(), 2));
                out.push(enc::b(delta));
            } else {
                let delta = branch_delta_i32(inst, target, word_idx, block_word_off, IMM19_MIN_WORDS, IMM19_MAX_WORDS)?;
                out.push(enc::b_cond(cond.to_enc(), delta));
            }
        }
        MOp::Cbz { rt, target, wide } => {
            let r = req_gpr_or_zr(inst, rt)?;
            if is_relaxed {
                let b_word = word_idx.checked_add(1).ok_or(MEncodeError::CodeTooLarge)?;
                let delta = branch_delta_i32(inst, target, b_word, block_word_off, IMM26_MIN_WORDS, IMM26_MAX_WORDS)?;
                out.push(enc::sf(wide, enc::cbnz(r, 2)));
                out.push(enc::b(delta));
            } else {
                let delta = branch_delta_i32(inst, target, word_idx, block_word_off, IMM19_MIN_WORDS, IMM19_MAX_WORDS)?;
                out.push(enc::sf(wide, enc::cbz(r, delta)));
            }
        }
        MOp::Cbnz { rt, target, wide } => {
            let r = req_gpr_or_zr(inst, rt)?;
            if is_relaxed {
                let b_word = word_idx.checked_add(1).ok_or(MEncodeError::CodeTooLarge)?;
                let delta = branch_delta_i32(inst, target, b_word, block_word_off, IMM26_MIN_WORDS, IMM26_MAX_WORDS)?;
                out.push(enc::sf(wide, enc::cbz(r, 2)));
                out.push(enc::b(delta));
            } else {
                let delta = branch_delta_i32(inst, target, word_idx, block_word_off, IMM19_MIN_WORDS, IMM19_MAX_WORDS)?;
                out.push(enc::sf(wide, enc::cbnz(r, delta)));
            }
        }
        MOp::Tbz { rt, bit, target } => {
            let r = req_gpr_or_zr(inst, rt)?;
            let b = u32::from(bit);
            if is_relaxed {
                let b_word = word_idx.checked_add(1).ok_or(MEncodeError::CodeTooLarge)?;
                let delta = branch_delta_i32(inst, target, b_word, block_word_off, IMM26_MIN_WORDS, IMM26_MAX_WORDS)?;
                out.push(enc::tbnz(r, b, 2));
                out.push(enc::b(delta));
            } else {
                let delta = branch_delta_i32(inst, target, word_idx, block_word_off, IMM14_MIN_WORDS, IMM14_MAX_WORDS)?;
                out.push(enc::tbz(r, b, delta));
            }
        }
        MOp::Tbnz { rt, bit, target } => {
            let r = req_gpr_or_zr(inst, rt)?;
            let b = u32::from(bit);
            if is_relaxed {
                let b_word = word_idx.checked_add(1).ok_or(MEncodeError::CodeTooLarge)?;
                let delta = branch_delta_i32(inst, target, b_word, block_word_off, IMM26_MIN_WORDS, IMM26_MAX_WORDS)?;
                out.push(enc::tbz(r, b, 2));
                out.push(enc::b(delta));
            } else {
                let delta = branch_delta_i32(inst, target, word_idx, block_word_off, IMM14_MIN_WORDS, IMM14_MAX_WORDS)?;
                out.push(enc::tbnz(r, b, delta));
            }
        }
        MOp::Ret => out.push(enc::ret()),
        MOp::Brk { imm } => out.push(enc::brk(u32::from(imm))),
        MOp::Prfm { base, imm12 } => {
            let b = req_gpr_or_sp(inst, base)?;
            out.push(enc::prfm_pldl1keep(b, u32::from(imm12)));
        }
        MOp::Crc32 { dst, rn, rm, castagnoli, size } => {
            if size > 3 {
                return Err(MEncodeError::InvalidOperand { inst });
            }
            let rd = req_gpr_or_zr(inst, dst)?;
            let n = req_gpr_or_zr(inst, rn)?;
            let m = req_gpr_or_zr(inst, rm)?;
            out.push(enc::crc32(castagnoli, u32::from(size), rd, n, m));
        }
        MOp::Sha256H { dst, rn, rm } => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm)?;
            out.push(enc::sha256h_v(rd, n, m));
        }
        MOp::Sha256H2 { dst, rn, rm } => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm)?;
            out.push(enc::sha256h2_v(rd, n, m));
        }
        MOp::Sha256Su0 { dst, rn } => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            out.push(enc::sha256su0_v(rd, n));
        }
        MOp::Sha256Su1 { dst, rn, rm } => {
            let rd = req_vec(inst, dst)?;
            let n = req_vec(inst, rn)?;
            let m = req_vec(inst, rm)?;
            out.push(enc::sha256su1_v(rd, n, m));
        }
        MOp::Ldar { dst, base, size } => {
            let sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let rd = req_gpr_or_zr(inst, dst)?;
            let b = req_gpr_or_sp(inst, base)?;
            out.push(enc::ldar(sz, rd, b));
        }
        MOp::Stlr { src, base, size } => {
            let sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let rt = req_gpr_or_zr(inst, src)?;
            let b = req_gpr_or_sp(inst, base)?;
            out.push(enc::stlr(sz, rt, b));
        }
        MOp::LseRmw { op, dst, val, base, size, acq, rel } => {
            let sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let rd = req_gpr_or_zr(inst, dst)?;
            let rs = req_gpr_or_zr(inst, val)?;
            let b = req_gpr_or_sp(inst, base)?;
            out.push(enc::lse(op.to_enc(), sz, acq, rel, rs, rd, b));
        }
        MOp::LseCas { dst_expected, new_val, base, size, acq, rel } => {
            let sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let rs = req_gpr_or_zr(inst, dst_expected)?;
            let rt = req_gpr_or_zr(inst, new_val)?;
            let b = req_gpr_or_sp(inst, base)?;
            out.push(enc::cas(sz, acq, rel, rs, rt, b));
        }
        MOp::Ldxr { dst, base, size, acq } => {
            let sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let rd = req_gpr_or_zr(inst, dst)?;
            let b = req_gpr_or_sp(inst, base)?;
            out.push(enc::ldxr(sz, acq, rd, b));
        }
        MOp::Stxr { status, src, base, size, rel } => {
            let sz = size.to_enc_size().ok_or(MEncodeError::InvalidOperand { inst })?;
            let rs = req_gpr_or_zr(inst, status)?;
            let rt = req_gpr_or_zr(inst, src)?;
            let b = req_gpr_or_sp(inst, base)?;
            out.push(enc::stxr(sz, rel, rs, rt, b));
        }
        MOp::Udf => out.push(0),
        MOp::Nop => out.push(enc::nop()),
        MOp::ParallelCopy { .. } => return Err(MEncodeError::UnloweredParallelCopy { inst }),
        MOp::RawWord { word, .. } => out.push(word),
    }
    Ok(())
}

// -----------------------------------------------------------------------------
// Unit & Apple Silicon Hardware Execution Tests (NO `Global` / NO `std::`)
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use crate::test_support::must_ok_msg;
    use blaze_own::Alloc;
    use blaze_tier::{Os, RelocKind};

    use super::{
        AddrMode, DEFAULT_RET_LIVE_GPRS, FpAluOp, MBlock, MCond, MEncodeError, MFunc, MFuncOpts,
        MInst, MInstFlags, MNoteKind, MOp, MReg, MVerifyError, MemSize, OperandRole, PReg,
        RelocAt, TableAdrAt, TrapAt, UnwindAt, VReg, VRegClass, VecAluOp, mencode, mverify,
    };
    use crate::enc::{self, X0, X9};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn new_post_ra(os: Os) -> MFunc<'static> {
        MFunc::new(MFuncOpts {
            os,
            is_ssa: false,
            ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
            alloc: test_alloc(),
        })
    }

    fn new_ssa(os: Os) -> MFunc<'static> {
        MFunc::new(MFuncOpts {
            os,
            is_ssa: true,
            ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
            alloc: test_alloc(),
        })
    }

    #[test]
    fn mverify_accepts_valid_ssa_and_post_ra_functions() {
        // 1. Valid SSA function with VRegs, ParallelCopy, and chained `ccmp` VFlags.
        let mut ssa = new_ssa(Os::MacOs);
        let v0 = ssa.alloc_vreg(VRegClass::Gpr64);
        let v1 = ssa.alloc_vreg(VRegClass::Gpr64);
        let vf0 = ssa.alloc_vreg(VRegClass::Fp64);
        let b0 = ssa.new_block(false);
        let b1 = ssa.new_block(true);

        ssa.begin_block(b0);
        ssa.push_inst(
            MOp::MovImm { dst: MReg::V(v0), imm: 10, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        ssa.push_inst(
            MOp::FpAlu {
                op: FpAluOp::MovFromGpr,
                dst: MReg::V(vf0),
                rn: MReg::V(v0),
                rm: None,
                ra: None,
                double: true,
            },
            MInstFlags::NONE,
        );
        let c0 = ssa.push_inst(
            MOp::CmpImm { rn: MReg::V(v0), imm12: 5, shift12: false, wide: true },
            MInstFlags::NONE,
        );
        ssa.set_vflag_def(c0, 0);
        let c1 = ssa.push_inst(
            MOp::CcmpImm { rn: MReg::V(v0), imm5: 10, nzcv: 0, cond: MCond::Ne, wide: true },
            MInstFlags::NONE,
        );
        ssa.set_vflag_use(c1, 0);
        ssa.set_vflag_def(c1, 1);
        let sel = ssa.push_inst(
            MOp::Csel { dst: MReg::V(v1), rn: MReg::V(v0), rm: MReg::XZR, cond: MCond::Eq, wide: true },
            MInstFlags::NONE,
        );
        ssa.set_vflag_use(sel, 1);
        ssa.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::V(v1))], MInstFlags::NONE);
        ssa.push_inst(MOp::B { target: b1 }, MInstFlags::TERMINATOR);
        ssa.end_block(b0);

        ssa.begin_block(b1);
        ssa.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        ssa.end_block(b1);

        ssa.rebuild_cfg(test_alloc());
        assert_eq!(mverify(&ssa), Ok(()));
        assert_eq!(ssa.block_succs(b0), &[b1]);
        assert_eq!(ssa.block_preds(b1), &[b0]);

        // 2. Valid post-RA function using `SP` legally and `XZR` legally.
        let mut post = new_post_ra(Os::MacOs);
        let pb0 = post.new_block(false);
        post.begin_block(pb0);
        post.push_inst(
            MOp::SubImm { dst: MReg::SP, rn: MReg::SP, imm12: 16, shift12: false, wide: true, sets_flags: false },
            MInstFlags::NONE,
        );
        post.push_inst(
            MOp::MovSp { dst: MReg::p(PReg::X1), src: MReg::SP },
            MInstFlags::NONE,
        );
        post.push_inst(
            MOp::Stp {
                src0: MReg::p(PReg::X0),
                src1: MReg::XZR,
                base: MReg::SP,
                off: 0,
                size: MemSize::X64,
                post_idx: false,
                pre_idx: false,
            },
            MInstFlags::MEM_WRITE,
        );
        post.push_inst(
            MOp::AddImm { dst: MReg::SP, rn: MReg::SP, imm12: 16, shift12: false, wide: true, sets_flags: false },
            MInstFlags::NONE,
        );
        post.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        post.end_block(pb0);
        assert_eq!(mverify(&post), Ok(()));
    }

    #[test]
    fn mverify_only_allows_the_windows_tls_array_load_from_x18() {
        let addr = AddrMode::BaseOff { base: MReg::p(PReg::X18), off: 0x58 };
        let dst = MReg::p(PReg::X0);
        for (os, op, allowed) in [
            (Os::Windows, MOp::Ldr { dst, addr, size: MemSize::X64, signed: false }, true),
            (Os::MacOs, MOp::Ldr { dst, addr, size: MemSize::X64, signed: false }, false),
            (Os::Windows, MOp::Ldr { dst, addr, size: MemSize::W32, signed: false }, false),
            (Os::Windows, MOp::Str { src: dst, addr, size: MemSize::X64 }, false),
        ] {
            let mut func = new_post_ra(os);
            let block = func.new_block(false);
            func.begin_block(block);
            let inst = func.push_inst(op, MInstFlags::NONE);
            func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            func.end_block(block);
            let expected = if allowed { Ok(()) } else {
                Err(MVerifyError::ReservedPlatformReg { inst, preg: PReg::X18 })
            };
            assert_eq!(mverify(&func), expected);
        }
    }

    #[test]
    fn mverify_rejects_x18_on_macos_and_windows_but_allows_on_linux() {
        let mut func = new_post_ra(Os::MacOs);
        let b0 = func.new_block(false);
        func.begin_block(b0);
        let bad = func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X18), src: MReg::p(PReg::X0), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);
        for os in [Os::MacOs, Os::Windows] {
            func.os = os;
            assert_eq!(
                mverify(&func),
                Err(MVerifyError::ReservedPlatformReg { inst: bad, preg: PReg::X18 })
            );
        }
        func.os = Os::Linux;
        assert_eq!(mverify(&func), Ok(()));
    }

    #[test]
    fn mverify_rejects_sp_and_xzr_misuse() {
        // 1. `SP` in `Mov` (must use `MovSp`!).
        let mut f1 = new_post_ra(Os::MacOs);
        let b0 = f1.new_block(false);
        f1.begin_block(b0);
        let bad1 = f1.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::SP, wide: true },
            MInstFlags::NONE,
        );
        f1.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f1.end_block(b0);
        assert_eq!(
            mverify(&f1),
            Err(MVerifyError::IllegalPRegForOperand {
                inst: bad1,
                preg: PReg::Sp,
                expected: OperandRole::GprOrZr,
            })
        );

        // 2. `SP` as destination of flag-setting `AddImm` (`ADDS` reg 31 is `XZR`, never `SP`!).
        let mut f2 = new_post_ra(Os::MacOs);
        let b0 = f2.new_block(false);
        f2.begin_block(b0);
        let bad2 = f2.push_inst(
            MOp::AddImm { dst: MReg::SP, rn: MReg::SP, imm12: 8, shift12: false, wide: true, sets_flags: true },
            MInstFlags::NONE,
        );
        f2.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f2.end_block(b0);
        assert_eq!(
            mverify(&f2),
            Err(MVerifyError::IllegalPRegForOperand {
                inst: bad2,
                preg: PReg::Sp,
                expected: OperandRole::GprOrZr,
            })
        );

        // 3. `XZR` as memory base in `Ldr` (hardware reg 31 in memory base is `SP`, never `XZR`!).
        let mut f3 = new_post_ra(Os::MacOs);
        let b0 = f3.new_block(false);
        f3.begin_block(b0);
        let bad3 = f3.push_inst(
            MOp::Ldr {
                dst: MReg::p(PReg::X0),
                addr: AddrMode::BaseOff { base: MReg::XZR, off: 0 },
                size: MemSize::X64,
                signed: false,
            },
            MInstFlags::MEM_READ,
        );
        f3.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f3.end_block(b0);
        assert_eq!(
            mverify(&f3),
            Err(MVerifyError::IllegalPRegForOperand {
                inst: bad3,
                preg: PReg::Xzr,
                expected: OperandRole::GprOrSp,
            })
        );
    }

    #[test]
    fn mverify_rejects_overlapping_live_vflags_and_unlowered_ssa_post_ra() {
        // 1. Overlapping two live VFlags: `cmp` defines 0, second `cmp` defines 1, `csel` uses 0!
        let mut f = new_post_ra(Os::MacOs);
        let b0 = f.new_block(false);
        f.begin_block(b0);
        let c0 = f.push_inst(
            MOp::CmpImm { rn: MReg::p(PReg::X0), imm12: 0, shift12: false, wide: true },
            MInstFlags::NONE,
        );
        f.set_vflag_def(c0, 0);
        let c1 = f.push_inst(
            MOp::CmpImm { rn: MReg::p(PReg::X1), imm12: 1, shift12: false, wide: true },
            MInstFlags::NONE,
        );
        f.set_vflag_def(c1, 1);
        let sel = f.push_inst(
            MOp::Csel {
                dst: MReg::p(PReg::X0),
                rn: MReg::p(PReg::X0),
                rm: MReg::p(PReg::X1),
                cond: MCond::Eq,
                wide: true,
            },
            MInstFlags::NONE,
        );
        f.set_vflag_use(sel, 0);
        f.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f.end_block(b0);
        assert_eq!(
            mverify(&f),
            Err(MVerifyError::OverlappingLiveVFlags {
                block: b0,
                inst: sel,
                expected: 0,
                active: Some(1),
            })
        );

        // 2. Unlowered `VReg` when `is_ssa == false`.
        let mut f_vreg = new_post_ra(Os::MacOs);
        let v0 = f_vreg.alloc_vreg(VRegClass::Gpr64);
        let b0 = f_vreg.new_block(false);
        f_vreg.begin_block(b0);
        let bad_v = f_vreg.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::V(v0), wide: true },
            MInstFlags::NONE,
        );
        f_vreg.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f_vreg.end_block(b0);
        assert_eq!(
            mverify(&f_vreg),
            Err(MVerifyError::UnloweredVReg { inst: bad_v, vreg: VReg(0) })
        );

        // 3. Unlowered `ParallelCopy` when `is_ssa == false`.
        let mut f_pc = new_post_ra(Os::MacOs);
        let b0 = f_pc.new_block(false);
        f_pc.begin_block(b0);
        let bad_pc = f_pc.push_parallel_copy(&[(MReg::p(PReg::X0), MReg::p(PReg::X1))], MInstFlags::NONE);
        f_pc.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        f_pc.end_block(b0);
        assert_eq!(
            mverify(&f_pc),
            Err(MVerifyError::UnloweredParallelCopy { inst: bad_pc })
        );
    }

    #[test]
    fn mencode_records_exact_note_offsets_across_multiword_movimm_and_align16() {
        let alloc = test_alloc();
        let mut func = new_post_ra(Os::MacOs);
        let b0 = func.new_block(false);
        let b1 = func.new_block(true); // forces 16-byte alignment padding!

        func.begin_block(b0);
        // 4 words (byte offsets 0..16): 0x1234_5678_9abc_def0
        func.push_inst(
            MOp::MovImm { dst: MReg::p(PReg::X0), imm: 0x1234_5678_9abc_def0, wide: true },
            MInstFlags::REMATERIALIZABLE,
        );
        // Word 4 (byte 16): adrp x9 + Reloc(Page21)
        let i_adrp = func.push_inst(MOp::Adrp { dst: MReg::p(PReg::X9) }, MInstFlags::PINNED);
        func.attach_note(
            i_adrp,
            MNoteKind::Reloc { kind: RelocKind::Page21, target: 7, addend: 0 },
        );
        // Word 5 (byte 20): add x9, x9, #0 + Reloc(PageOff12)
        let i_lo12 = func.push_inst(
            MOp::AddLo12 { dst: MReg::p(PReg::X9), rn: MReg::p(PReg::X9) },
            MInstFlags::PINNED,
        );
        func.attach_note(
            i_lo12,
            MNoteKind::Reloc { kind: RelocKind::PageOff12 { scale: 0 }, target: 7, addend: 0 },
        );
        // Word 6 (byte 24): bl + chained Reloc(Branch26) AND Unwind(3)
        let i_bl = func.push_inst(MOp::Bl, MInstFlags::CALL);
        func.attach_note(
            i_bl,
            MNoteKind::Reloc { kind: RelocKind::Branch26, target: 11, addend: 0 },
        );
        func.attach_note(i_bl, MNoteKind::Unwind { unwind_idx: 3 });
        // Word 7 (byte 28): adr_table x9, table_id=2
        func.push_inst(MOp::AdrTable { dst: MReg::p(PReg::X9), table_id: 2 }, MInstFlags::PINNED);
        // Word 8 (byte 32): b b1 (ends at word 9, so b1 pads 3 NOPs to align to word 12 = byte 48)
        func.push_inst(MOp::B { target: b1 }, MInstFlags::TERMINATOR);
        func.end_block(b0);

        func.begin_block(b1);
        // Word 12 (byte 48): brk #0xff00 + Trap(5)
        let i_brk = func.push_inst(MOp::Brk { imm: 0xff00 }, MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP));
        func.attach_note(i_brk, MNoteKind::Trap { trap_idx: 5 });
        func.end_block(b1);

        let enc_out = must_ok_msg(mencode(&func, alloc), "mencode must succeed");
        assert_eq!(enc_out.relaxed_branches, 0);
        assert_eq!(enc_out.block_word_off.as_slice(), &[0, 12]);
        assert_eq!(enc_out.words.len(), 13);

        // Verify alignment NOPs at words 9, 10, 11.
        assert_eq!(enc_out.words[9], enc::nop());
        assert_eq!(enc_out.words[10], enc::nop());
        assert_eq!(enc_out.words[11], enc::nop());

        // Verify exact instruction words via `crate::enc::*`.
        assert_eq!(enc_out.words[0], enc::movz(X0, 0xdef0, 0));
        assert_eq!(enc_out.words[1], enc::movk(X0, 0x9abc, 1));
        assert_eq!(enc_out.words[2], enc::movk(X0, 0x5678, 2));
        assert_eq!(enc_out.words[3], enc::movk(X0, 0x1234, 3));
        assert_eq!(enc_out.words[4], enc::adrp(X9, 0));
        assert_eq!(enc_out.words[5], enc::add_imm(X9, X9, 0, false));
        assert_eq!(enc_out.words[6], enc::bl(0));
        assert_eq!(enc_out.words[7], enc::adr(X9, 0));
        assert_eq!(enc_out.words[8], enc::b(4)); // word 8 -> word 12 (+4 words)
        assert_eq!(enc_out.words[12], enc::brk(0xff00));

        // Verify exact metadata offsets with ZERO manual remapping!
        assert_eq!(
            enc_out.reloc_byte_offs.as_slice(),
            &[
                RelocAt { byte_off: 16, kind: RelocKind::Page21, target: 7, addend: 0 },
                RelocAt { byte_off: 20, kind: RelocKind::PageOff12 { scale: 0 }, target: 7, addend: 0 },
                RelocAt { byte_off: 24, kind: RelocKind::Branch26, target: 11, addend: 0 },
            ]
        );
        assert_eq!(enc_out.unwind_byte_offs.as_slice(), &[UnwindAt { byte_off: 24, unwind_idx: 3 }]);
        assert_eq!(enc_out.trap_byte_offs.as_slice(), &[TrapAt { byte_off: 48, trap_idx: 5 }]);
        assert_eq!(enc_out.table_adr_word_idxs.as_slice(), &[TableAdrAt { table_id: 2, word_idx: 7 }]);

        // Verify SSA function is rejected by `mencode`.
        let ssa = new_ssa(Os::MacOs);
        assert_eq!(mencode(&ssa, alloc).err(), Some(MEncodeError::StillInSsa));
    }

    #[test]
    fn mencode_relaxes_tbz_beyond_32kb_range() {
        let alloc = test_alloc();
        let mut func = new_post_ra(Os::MacOs);
        let b0 = func.new_block(false);
        let b_sled = func.new_block(false);
        let b_far = func.new_block(false);

        // Block 0: `tbz x0, #0, b_far` -> target is > 9000 words (> 36 KiB > ±32 KiB Imm14 limit!).
        func.begin_block(b0);
        func.push_inst(MOp::Tbz { rt: MReg::p(PReg::X0), bit: 0, target: b_far }, MInstFlags::TERMINATOR);
        func.end_block(b0);

        // Block 1: 9000 NOPs + `mov x0, #42; ret`
        func.begin_block(b_sled);
        for _ in 0..9000 {
            func.push_inst(MOp::Nop, MInstFlags::NONE);
        }
        func.push_inst(MOp::MovImm { dst: MReg::p(PReg::X0), imm: 42, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_sled);

        // Block 2 (far target): `mov x0, #99; ret`
        func.begin_block(b_far);
        func.push_inst(MOp::MovImm { dst: MReg::p(PReg::X0), imm: 99, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_far);

        let enc_out = must_ok_msg(mencode(&func, alloc), "mencode must relax out-of-range tbz");
        assert_eq!(enc_out.relaxed_branches, 1);
        // Word 0: inverted `tbnz x0, #0, +2` (skips the `b` at word 1 to land on `b_sled` at word 2).
        assert_eq!(enc_out.words[0], enc::tbnz(X0, 0, 2));
        // `b_sled` starts at word 2 (9002 words long -> `b_far` starts at word 9004).
        assert_eq!(enc_out.block_word_off[1], 2);
        assert_eq!(enc_out.block_word_off[2], 9004);
        // Word 1: unconditional `b +(9004 - 1)` = `b +9003`!
        assert_eq!(enc_out.words[1], enc::b(9003));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let mut bytes: blaze_own::Vec<u8, Alloc<'static>> =
                blaze_own::Vec::with_capacity_in(enc_out.words.len() * 4, alloc);
            for &w in enc_out.words.iter() {
                for b in w.to_le_bytes() {
                    bytes.push(b);
                }
            }
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "W^X exec mapping must succeed");
            // SAFETY: Valid AAPCS64 leaf function touching only caller-saved `X0`.
            let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };
            assert_eq!(f(0), 99, "even input (bit 0 == 0) must take relaxed >32KB branch to b_far");
            assert_eq!(f(2), 99, "even input (bit 0 == 0) must take relaxed >32KB branch to b_far");
            assert_eq!(f(1), 42, "odd input (bit 0 == 1) must skip relaxed branch into b_sled");
            assert_eq!(f(7), 42, "odd input (bit 0 == 1) must skip relaxed branch into b_sled");
        }
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    #[test]
    fn mfunc_loop_verifies_encodes_and_executes_on_apple_silicon() {
        use blaze_own::Vec;

        use super::{LogicalKind, MShift};
        use crate::enc::X1;

        // Compute `f(n) = sum_{i=1..=n} (i * 3 + (i & 1) + (i << 1))` on real Apple Silicon hardware.
        let alloc = test_alloc();
        let mut func = new_post_ra(Os::MacOs);
        let b_entry = func.new_block(false);
        let b_loop = func.new_block(true);
        let b_exit = func.new_block(false);

        // Entry: x1 = acc (0), x2 = i (1), x3 = 3; if x0 == 0 -> b_exit
        func.begin_block(b_entry);
        func.push_inst(MOp::MovImm { dst: MReg::p(PReg::X1), imm: 0, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::MovImm { dst: MReg::p(PReg::X2), imm: 1, wide: true }, MInstFlags::NONE);
        func.push_inst(MOp::MovImm { dst: MReg::p(PReg::X3), imm: 3, wide: true }, MInstFlags::NONE);
        func.push_inst(
            MOp::Cbz { rt: MReg::p(PReg::X0), target: b_exit, wide: true },
            MInstFlags::TERMINATOR,
        );
        func.end_block(b_entry);

        // Loop (16B-aligned):
        //   and x4, x2, #1
        //   add x1, x1, x4
        //   add x1, x1, x2, lsl #1
        //   madd x1, x2, x3, x1
        //   add x2, x2, #1
        //   cmp x2, x0        (vflag_def = 0)
        //   b.ls b_loop       (vflag_use = 0)
        func.begin_block(b_loop);
        func.push_inst(
            MOp::LogicalImm {
                dst: MReg::p(PReg::X4),
                rn: MReg::p(PReg::X2),
                imm: 1,
                kind: LogicalKind::And,
                wide: true,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::p(PReg::X1),
                rn: MReg::p(PReg::X1),
                rm: MReg::p(PReg::X4),
                shift: None,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddReg {
                dst: MReg::p(PReg::X1),
                rn: MReg::p(PReg::X1),
                rm: MReg::p(PReg::X2),
                shift: Some(MShift::Lsl(1)),
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Madd {
                dst: MReg::p(PReg::X1),
                rn: MReg::p(PReg::X2),
                rm: MReg::p(PReg::X3),
                ra: MReg::p(PReg::X1),
                wide: true,
            },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::AddImm {
                dst: MReg::p(PReg::X2),
                rn: MReg::p(PReg::X2),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        let cmp_inst = func.push_inst(
            MOp::CmpReg { rn: MReg::p(PReg::X2), rm: MReg::p(PReg::X0), shift: None, wide: true },
            MInstFlags::NONE,
        );
        func.set_vflag_def(cmp_inst, 0);
        let br_inst = func.push_inst(
            MOp::BCond { cond: MCond::Ls, target: b_loop },
            MInstFlags::TERMINATOR,
        );
        func.set_vflag_use(br_inst, 0);
        func.end_block(b_loop);

        // Exit: `mov x0, x1; ret`
        func.begin_block(b_exit);
        func.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X0), src: MReg::p(PReg::X1), wide: true },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b_exit);

        func.rebuild_cfg(alloc);
        assert_eq!(mverify(&func), Ok(()));
        assert_eq!(func.block_succs(b_entry), &[b_exit, b_loop]);
        assert_eq!(func.block_succs(b_loop), &[b_loop, b_exit]);

        let enc_out = must_ok_msg(mencode(&func, alloc), "mencode must succeed");
        assert_eq!(enc_out.block_word_off[1] % 4, 0, "loop block must be 16-byte aligned");
        assert_eq!(enc_out.words[0], enc::movz(X1, 0, 0));

        let mut bytes: Vec<u8, Alloc<'static>> = Vec::with_capacity_in(enc_out.words.len() * 4, alloc);
        for &w in enc_out.words.iter() {
            for b in w.to_le_bytes() {
                bytes.push(b);
            }
        }
        let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&bytes, 0), "W^X exec mapping must succeed");
        // SAFETY: Valid AAPCS64 frameless leaf touching only caller-saved `X0..=X4`.
        let f: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };

        for &n in &[0u64, 1, 2, 5, 10, 100, 1000] {
            let mut expected: u64 = 0;
            for i in 1..=n {
                expected = expected.wrapping_add(i.wrapping_mul(3) + (i & 1) + (i << 1));
            }
            assert_eq!(f(n), expected, "hardware execution mismatch for n={n}");
        }
    }

    #[test]
    fn mencode_align16_pads_after_uncond_term_but_skips_fallthrough() {
        let alloc = test_alloc();

        // Case 4a (`block_align16 = true`, no backward branch, after unconditional terminator):
        // Unconditional-`B` predecessor (even across an intervening empty block) pads `align16`
        // target cleanly to a 16-byte boundary (zero executed `NOP`s).
        let mut uncond = new_post_ra(Os::MacOs);
        let u_b0 = uncond.new_block(false);
        let u_empty = uncond.new_block(false);
        let u_b2 = uncond.new_block(true);

        uncond.begin_block(u_b0);
        uncond.push_inst(MOp::MovImm { dst: MReg::p(PReg::X0), imm: 1, wide: true }, MInstFlags::NONE);
        uncond.push_inst(MOp::B { target: u_b2 }, MInstFlags::TERMINATOR);
        uncond.end_block(u_b0);

        uncond.begin_block(u_empty);
        uncond.end_block(u_empty);

        uncond.begin_block(u_b2);
        uncond.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        uncond.end_block(u_b2);

        let u_enc = must_ok_msg(mencode(&uncond, alloc), "mencode uncond align16 must succeed");
        assert_eq!(u_enc.block_word_off.as_slice(), &[0, 2, 4]);
        assert_eq!(u_enc.words.len(), 5);
        assert_eq!(u_enc.words[1], enc::b(3));
        assert_eq!(u_enc.words[2], enc::nop());
        assert_eq!(u_enc.words[3], enc::nop());
        assert_eq!(u_enc.words[4], enc::ret());

        // Case 1 (`block_align16 = true` + backward branch): true RPO loop header reached by
        // fallthrough from pre-header `f_prep` (even across an intervening empty block) IS ALWAYS
        // padded to 16-byte alignment (`mod 4 == 0`).
        let mut fall = new_post_ra(Os::MacOs);
        let f_entry = fall.new_block(false);
        let f_prep = fall.new_block(false);
        let f_empty = fall.new_block(false);
        let f_loop = fall.new_block(true);
        let f_exit = fall.new_block(false);

        fall.begin_block(f_entry);
        let f_sub = fall.push_inst(
            MOp::SubImm {
                dst: MReg::p(PReg::X15),
                rn: MReg::p(PReg::X15),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: true,
            },
            MInstFlags::NONE,
        );
        fall.set_vflag_def(f_sub, 0);
        let f_beq = fall.push_inst(
            MOp::BCond { cond: MCond::Eq, target: f_exit },
            MInstFlags::TERMINATOR,
        );
        fall.set_vflag_use(f_beq, 0);
        fall.end_block(f_entry);

        fall.begin_block(f_prep);
        fall.push_inst(
            MOp::Mov { dst: MReg::p(PReg::X25), src: MReg::p(PReg::X26), wide: true },
            MInstFlags::NONE,
        );
        fall.end_block(f_prep);

        fall.begin_block(f_empty);
        fall.end_block(f_empty);

        fall.begin_block(f_loop);
        let f_cmp = fall.push_inst(
            MOp::CmpReg {
                rn: MReg::p(PReg::X8),
                rm: MReg::p(PReg::X9),
                shift: None,
                wide: true,
            },
            MInstFlags::NONE,
        );
        fall.set_vflag_def(f_cmp, 0);
        let f_blo = fall.push_inst(
            MOp::BCond { cond: MCond::Lo, target: f_loop },
            MInstFlags::TERMINATOR,
        );
        fall.set_vflag_use(f_blo, 0);
        fall.end_block(f_loop);

        fall.begin_block(f_exit);
        fall.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        fall.end_block(f_exit);

        let f_enc = must_ok_msg(mencode(&fall, alloc), "mencode backedge align16 must succeed");
        assert_eq!(f_enc.block_word_off.as_slice(), &[0, 2, 3, 4, 6]);
        assert_eq!(f_enc.words.len(), 7);
        assert_eq!(f_enc.words[3], enc::nop());
        assert_eq!(f_enc.words[1], enc::b_cond(enc::Cond::Eq, 5));
        assert_eq!(f_enc.words[5], enc::b_cond(enc::Cond::Lo, -1));
        assert_eq!(f_enc.words[6], enc::ret());

        // Case 4b (`block_align16 = true`, no backward branch, on a fallthrough path): branch
        // targets `f_entry` instead of `f_loop` -> emits ZERO fallthrough `NOP`s!
        fall.ops[super::to_idx(f_blo.0)] = MOp::BCond { cond: MCond::Lo, target: f_entry };
        let f_no_back = must_ok_msg(mencode(&fall, alloc), "mencode non-backedge fallthrough must succeed");
        assert_eq!(f_no_back.block_word_off.as_slice(), &[0, 2, 3, 3, 5]);
        assert_eq!(f_no_back.words.len(), 6);
        assert!(
            !f_no_back.words.iter().any(|&w| w == enc::nop()),
            "fallthrough-only non-backedge align16 block must emit ZERO alignment NOPs"
        );

        // Case 2 (`block_align16 = false` + backward branch from a cold tail on a fallthrough
        // path): non-loop diamond merge `d_merge` falls through from `d_hot` and is also targeted
        // backward by cold tail `d_cold` -> ZERO fallthrough `NOP`s!
        let mut diamond = new_post_ra(Os::MacOs);
        let d_entry = diamond.new_block(false);
        let d_hot = diamond.new_block(false);
        let d_merge = diamond.new_block(false);
        let d_cold = diamond.new_block(false);

        diamond.begin_block(d_entry);
        diamond.push_inst(
            MOp::Cbz { rt: MReg::p(PReg::X0), target: d_cold, wide: true },
            MInstFlags::TERMINATOR,
        );
        diamond.end_block(d_entry);

        diamond.begin_block(d_hot);
        diamond.push_inst(MOp::MovImm { dst: MReg::p(PReg::X0), imm: 1, wide: true }, MInstFlags::NONE);
        diamond.end_block(d_hot);

        diamond.begin_block(d_merge);
        diamond.push_inst(
            MOp::AddImm {
                dst: MReg::p(PReg::X0),
                rn: MReg::p(PReg::X0),
                imm12: 2,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        diamond.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        diamond.end_block(d_merge);

        diamond.begin_block(d_cold);
        diamond.push_inst(MOp::MovImm { dst: MReg::p(PReg::X0), imm: 7, wide: true }, MInstFlags::NONE);
        diamond.push_inst(MOp::B { target: d_merge }, MInstFlags::TERMINATOR);
        diamond.end_block(d_cold);

        let d_enc = must_ok_msg(mencode(&diamond, alloc), "mencode diamond merge must succeed");
        assert_eq!(d_enc.block_word_off.as_slice(), &[0, 1, 2, 4]);
        assert_eq!(d_enc.words.len(), 6);
        assert_eq!(d_enc.words[0], enc::sf(true, enc::cbz(X0, 4)));
        assert_eq!(d_enc.words[1], enc::movz(X0, 1, 0));
        assert_eq!(d_enc.words[2], enc::sf(true, enc::add_imm(X0, X0, 2, false)));
        assert_eq!(d_enc.words[3], enc::ret());
        assert_eq!(d_enc.words[4], enc::movz(X0, 7, 0));
        assert_eq!(d_enc.words[5], enc::b(-3));
        assert!(
            !d_enc.words.iter().any(|&w| w == enc::nop()),
            "non-loop diamond merge on fallthrough must emit ZERO alignment NOPs"
        );

        // Case 3 (`block_align16 = false` + backward branch after an unconditional terminator):
        // preceded by unconditional `B` (even across an intervening empty block) -> aligned
        // cleanly to a 16-byte boundary with zero executed `NOP`s!
        let mut back_uncond = new_post_ra(Os::MacOs);
        let bu_entry = back_uncond.new_block(false);
        let bu_empty = back_uncond.new_block(false);
        let bu_merge = back_uncond.new_block(false);
        let bu_cold = back_uncond.new_block(false);

        back_uncond.begin_block(bu_entry);
        back_uncond.push_inst(
            MOp::Cbz { rt: MReg::p(PReg::X0), target: bu_cold, wide: true },
            MInstFlags::TERMINATOR,
        );
        back_uncond.push_inst(MOp::B { target: bu_merge }, MInstFlags::TERMINATOR);
        back_uncond.end_block(bu_entry);

        back_uncond.begin_block(bu_empty);
        back_uncond.end_block(bu_empty);

        back_uncond.begin_block(bu_merge);
        back_uncond.push_inst(
            MOp::AddImm {
                dst: MReg::p(PReg::X0),
                rn: MReg::p(PReg::X0),
                imm12: 2,
                shift12: false,
                wide: true,
                sets_flags: false,
            },
            MInstFlags::NONE,
        );
        back_uncond.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        back_uncond.end_block(bu_merge);

        back_uncond.begin_block(bu_cold);
        back_uncond.push_inst(MOp::MovImm { dst: MReg::p(PReg::X0), imm: 7, wide: true }, MInstFlags::NONE);
        back_uncond.push_inst(MOp::B { target: bu_merge }, MInstFlags::TERMINATOR);
        back_uncond.end_block(bu_cold);

        let bu_enc = must_ok_msg(mencode(&back_uncond, alloc), "mencode uncond backedge target must succeed");
        assert_eq!(bu_enc.block_word_off.as_slice(), &[0, 2, 4, 6]);
        assert_eq!(bu_enc.words.len(), 8);
        assert_eq!(bu_enc.words[0], enc::sf(true, enc::cbz(X0, 6)));
        assert_eq!(bu_enc.words[1], enc::b(3));
        assert_eq!(bu_enc.words[2], enc::nop());
        assert_eq!(bu_enc.words[3], enc::nop());
        assert_eq!(bu_enc.words[4], enc::sf(true, enc::add_imm(X0, X0, 2, false)));
        assert_eq!(bu_enc.words[5], enc::ret());
        assert_eq!(bu_enc.words[6], enc::movz(X0, 7, 0));
        assert_eq!(bu_enc.words[7], enc::b(-3));
    }

    #[test]
    fn mverify_allows_fp_narrow_vec_extract_widen_and_narrow_ops() {
        let mut ssa = new_ssa(Os::MacOs);
        let v_src128 = ssa.alloc_vreg(VRegClass::Vec128);
        let v_idx = ssa.alloc_vreg(VRegClass::Vec128);
        let v_fp32 = ssa.alloc_vreg(VRegClass::Fp32);
        let v_fp64 = ssa.alloc_vreg(VRegClass::Fp64);
        let v_wide = ssa.alloc_vreg(VRegClass::Vec128);
        let v_narrow = ssa.alloc_vreg(VRegClass::Fp32);

        let b0 = ssa.new_block(false);
        ssa.begin_block(b0);
        ssa.push_inst(
            MOp::VecAlu { op: VecAluOp::Zero, dst: MReg::V(v_src128), rn: MReg::vec(0), rm: None, elem_size: 0 },
            MInstFlags::NONE,
        );
        ssa.push_inst(
            MOp::VecAlu { op: VecAluOp::Zero, dst: MReg::V(v_idx), rn: MReg::vec(0), rm: None, elem_size: 0 },
            MInstFlags::NONE,
        );
        // Lane-0 and lane-1 FP extract from Vec128 into Fp32/Fp64.
        ssa.push_inst(
            MOp::VecAlu { op: VecAluOp::Mov, dst: MReg::V(v_fp32), rn: MReg::V(v_src128), rm: None, elem_size: 0 },
            MInstFlags::NONE,
        );
        ssa.push_inst(
            MOp::VecAlu {
                op: VecAluOp::Ext { imm4: 8 },
                dst: MReg::V(v_fp64),
                rn: MReg::V(v_src128),
                rm: Some(MReg::V(v_src128)),
                elem_size: 0,
            },
            MInstFlags::NONE,
        );
        // Narrow Fp32 -> Vec128 widen via Tbl1 + SshrImm and Vec128 -> Fp32 narrow via Tbl1.
        ssa.push_inst(
            MOp::VecAlu {
                op: VecAluOp::Tbl1,
                dst: MReg::V(v_wide),
                rn: MReg::V(v_fp32),
                rm: Some(MReg::V(v_idx)),
                elem_size: 0,
            },
            MInstFlags::NONE,
        );
        ssa.push_inst(
            MOp::VecAlu {
                op: VecAluOp::SshrImm { shift: 24 },
                dst: MReg::V(v_fp64),
                rn: MReg::V(v_wide),
                rm: None,
                elem_size: 2,
            },
            MInstFlags::NONE,
        );
        ssa.push_inst(
            MOp::VecAlu {
                op: VecAluOp::Tbl1,
                dst: MReg::V(v_narrow),
                rn: MReg::V(v_wide),
                rm: Some(MReg::V(v_idx)),
                elem_size: 0,
            },
            MInstFlags::NONE,
        );
        ssa.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        ssa.end_block(b0);

        assert_eq!(mverify(&ssa), Ok(()));
    }

    #[test]
    fn mblock_and_minst_helpers_have_expected_identities() {
        assert_eq!(MBlock(3).0, 3);
        assert_eq!(MInst(7).0, 7);
        assert_eq!(MCond::from_enc(MCond::Hs.to_enc()), MCond::Hs);
        assert_eq!(MCond::Lt.invert(), MCond::Ge);
    }

    #[test]
    fn mencode_arm64_hw_crc32_and_sha256_exact_words_and_format() {
        let alloc = test_alloc();
        let mut func = new_post_ra(Os::MacOs);
        let b0 = func.new_block(false);
        func.begin_block(b0);
        // All 4 Castagnoli CRC32C widths (b/h/w/x) + IEEE CRC32x.
        func.push_inst(
            MOp::Crc32 { dst: MReg::gpr(0), rn: MReg::gpr(1), rm: MReg::gpr(2), castagnoli: true, size: 0 },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Crc32 { dst: MReg::gpr(0), rn: MReg::gpr(1), rm: MReg::gpr(2), castagnoli: true, size: 1 },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Crc32 { dst: MReg::gpr(0), rn: MReg::gpr(1), rm: MReg::gpr(2), castagnoli: true, size: 2 },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Crc32 { dst: MReg::gpr(0), rn: MReg::gpr(1), rm: MReg::gpr(2), castagnoli: true, size: 3 },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Crc32 { dst: MReg::gpr(0), rn: MReg::gpr(1), rm: MReg::gpr(2), castagnoli: false, size: 3 },
            MInstFlags::NONE,
        );
        // All 4 ARMv8-A SHA-256 instructions (`sha256h`, `sha256h2`, `sha256su0`, `sha256su1`).
        func.push_inst(
            MOp::Sha256H { dst: MReg::vec(0), rn: MReg::vec(1), rm: MReg::vec(2) },
            MInstFlags::NONE,
        );
        func.push_inst(
            MOp::Sha256H2 { dst: MReg::vec(3), rn: MReg::vec(4), rm: MReg::vec(5) },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Sha256Su0 { dst: MReg::vec(6), rn: MReg::vec(7) }, MInstFlags::NONE);
        func.push_inst(
            MOp::Sha256Su1 { dst: MReg::vec(8), rn: MReg::vec(9), rm: MReg::vec(10) },
            MInstFlags::NONE,
        );
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(b0);

        assert_eq!(mverify(&func), Ok(()));
        let encoded = must_ok_msg(mencode(&func, alloc), "ARM64 HW crypto mencode must succeed");
        assert_eq!(encoded.words.len(), 10);
        // Exact ARM Architecture Reference Manual 32-bit encodings:
        assert_eq!(encoded.words[0], 0x1ac2_5020, "crc32cb w0, w1, w2");
        assert_eq!(encoded.words[1], 0x1ac2_5420, "crc32ch w0, w1, w2");
        assert_eq!(encoded.words[2], 0x1ac2_5820, "crc32cw w0, w1, w2");
        assert_eq!(encoded.words[3], 0x9ac2_5c20, "crc32cx w0, w1, x2");
        assert_eq!(encoded.words[4], 0x9ac2_4c20, "crc32x w0, w1, x2");
        assert_eq!(encoded.words[5], 0x5e02_4020, "sha256h q0, q1, v2.4s");
        assert_eq!(encoded.words[6], 0x5e05_5083, "sha256h2 q3, q4, v5.4s");
        assert_eq!(encoded.words[7], 0x5e28_28e6, "sha256su0 v6.4s, v7.4s");
        assert_eq!(encoded.words[8], 0x5e0a_6128, "sha256su1 v8.4s, v9.4s, v10.4s");
        assert_eq!(encoded.words[9], enc::ret());

        let asm = super::super::mfmt::format_mfunc_string(&func, alloc);
        assert!(asm.contains("crc32cb w0, w1, w2"), "mfmt crc32cb:\n{asm}");
        assert!(asm.contains("crc32ch w0, w1, w2"), "mfmt crc32ch:\n{asm}");
        assert!(asm.contains("crc32cw w0, w1, w2"), "mfmt crc32cw:\n{asm}");
        assert!(asm.contains("crc32cx w0, w1, x2"), "mfmt crc32cx:\n{asm}");
        assert!(asm.contains("sha256h q0, q1, v2.4s"), "mfmt sha256h:\n{asm}");
        assert!(asm.contains("sha256h2 q3, q4, v5.4s"), "mfmt sha256h2:\n{asm}");
        assert!(asm.contains("sha256su0 v6.4s, v7.4s"), "mfmt sha256su0:\n{asm}");
        assert!(asm.contains("sha256su1 v8.4s, v9.4s, v10.4s"), "mfmt sha256su1:\n{asm}");
    }

    #[test]
    fn with_rebuild_capacity_performs_zero_bump_reallocations_vs_capacity_zero_new() {
        use blaze_own::testing::{TestArena, TestArenaOpts};

        // Build a 2,112-instruction, 33-block source MFunc (past the 2,048 power-of-two boundary)
        // on the test heap so capacity-0 doubling hits 4,096 capacity across all 5 SoA columns.
        let src_alloc = test_alloc();
        let mut src = MFunc::with_capacity(
            MFuncOpts { os: Os::MacOs, is_ssa: false, ret_live_gprs: DEFAULT_RET_LIVE_GPRS, alloc: src_alloc },
            2112,
            33,
            33,
        );
        assert_eq!((src.ret_live_fps, src.entry_live_phys), (0, 0));
        src.ret_live_fps = 3;
        src.entry_live_phys = 1 | (1u64 << 33);
        for b in 0..33u32 {
            let blk = src.new_block(b == 0);
            src.begin_block(blk);
            for i in 0..63u32 {
                let mi = src.push_inst(
                    MOp::AddImm {
                        dst: MReg::gpr(0),
                        rn: MReg::gpr(0),
                        imm12: u16::try_from((i + 1) & 0xfff).unwrap_or(1),
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
                if i == 0 {
                    src.attach_note(mi, MNoteKind::Trap { trap_idx: b });
                }
            }
            if b + 1 < 33 {
                src.push_inst(MOp::B { target: MBlock(b + 1) }, MInstFlags::TERMINATOR);
            } else {
                src.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            }
            src.end_block(blk);
        }

        // Control: rebuilding via capacity-0 `MFunc::new` into a bump `TestArena` leaks abandoned
        // doubling buffers across the 5 interleaved instruction columns.
        let leak_arena = TestArena::new(TestArenaOpts { chunk: 1 << 20 });
        let leak_alloc = leak_arena.arena().alloc();
        let mut leaked = MFunc::new(MFuncOpts {
            os: src.os,
            is_ssa: false,
            ret_live_gprs: src.ret_live_gprs,
            alloc: leak_alloc,
        });
        leaked.ret_live_fps = src.ret_live_fps;
        leaked.entry_live_phys = src.entry_live_phys;
        for &note in src.notes().iter() {
            leaked.push_note(note);
        }
        for &align in src.block_align16.iter() {
            leaked.new_block(align);
        }
        for &blk in src.block_order.iter() {
            leaked.begin_block(blk);
            for i in src.block_inst_range(blk) {
                assert!(leaked.copy_inst_from(&src, i).is_some());
            }
            leaked.end_block(blk);
        }
        let leaked_bytes = leak_arena.used();

        // Pre-sized rebuild via `MFunc::with_rebuild_capacity`: exact 0 reallocations & 0 bump waste.
        let clean_arena = TestArena::new(TestArenaOpts { chunk: 1 << 20 });
        let clean_alloc = clean_arena.arena().alloc();
        let mut rebuilt = MFunc::with_rebuild_capacity(&src, false, 0, 0, clean_alloc);
        assert_eq!(rebuilt.ret_live_fps, src.ret_live_fps);
        assert_eq!(rebuilt.entry_live_phys, src.entry_live_phys);
        let init_caps = (
            rebuilt.ops.capacity(),
            rebuilt.flags.capacity(),
            rebuilt.vflag_def.capacity(),
            rebuilt.vflag_use.capacity(),
            rebuilt.note_idx.capacity(),
            rebuilt.notes().capacity(),
            rebuilt.block_insts.capacity(),
            rebuilt.block_order.capacity(),
            rebuilt.block_align16.capacity(),
        );
        let bytes_after_reserve = clean_arena.used();
        for &note in src.notes().iter() {
            rebuilt.push_note(note);
        }
        for &align in src.block_align16.iter() {
            rebuilt.new_block(align);
        }
        for &blk in src.block_order.iter() {
            rebuilt.begin_block(blk);
            for i in src.block_inst_range(blk) {
                assert!(rebuilt.copy_inst_from(&src, i).is_some());
            }
            rebuilt.end_block(blk);
        }
        let bytes_after_copy = clean_arena.used();
        assert_eq!(bytes_after_copy, bytes_after_reserve, "pre-sized rebuild must allocate 0 extra bump bytes");
        assert_eq!(
            (
                rebuilt.ops.capacity(),
                rebuilt.flags.capacity(),
                rebuilt.vflag_def.capacity(),
                rebuilt.vflag_use.capacity(),
                rebuilt.note_idx.capacity(),
                rebuilt.notes().capacity(),
                rebuilt.block_insts.capacity(),
                rebuilt.block_order.capacity(),
                rebuilt.block_align16.capacity(),
            ),
            init_caps,
            "zero SoA columns may reallocate during pre-sized rebuild"
        );
        assert!(
            bytes_after_copy * 2 < leaked_bytes,
            "causal control: capacity-0 MFunc::new ({leaked_bytes} B) must leak >2x bump bytes vs pre-sized ({bytes_after_copy} B)"
        );
        assert_eq!(rebuilt.ops.len(), src.ops.len());
        assert_eq!(mverify(&rebuilt), Ok(()));
    }

    #[test]
    fn exhaustive_branch_retarget_and_a64_abi_table_invariants() {
        let b1 = MBlock(1);
        let b2 = MBlock(2);
        let mut branches = [
            MOp::B { target: b1 },
            MOp::BCond { cond: MCond::Eq, target: b1 },
            MOp::Cbz { rt: MReg::gpr(0), target: b1, wide: true },
            MOp::Cbnz { rt: MReg::gpr(0), target: b1, wide: false },
            MOp::Tbz { rt: MReg::gpr(0), bit: 3, target: b1 },
            MOp::Tbnz { rt: MReg::gpr(0), bit: 3, target: b1 },
        ];
        for op in branches.iter_mut() {
            assert_eq!(op.branch_target(), Some(b1));
            assert!(op.retarget_branch(b2));
            assert_eq!(op.branch_target(), Some(b2));
        }
        let mut nop = MOp::Nop;
        assert!(!nop.retarget_branch(b2));
        assert_eq!(nop.branch_target(), None);

        assert!(super::a64_abi::is_callee_saved_gpr(19, false));
        assert!(!super::a64_abi::is_callee_saved_gpr(30, false));
        assert!(super::a64_abi::is_callee_saved_gpr(30, true));
        assert!(super::a64_abi::is_callee_saved_fp(8));
        assert!(!super::a64_abi::is_callee_saved_fp(7));
        assert!(super::a64_abi::is_canonical_unwind_x_pair(20, 19));
        assert!(!super::a64_abi::is_canonical_unwind_x_pair(21, 20));
        assert!(super::a64_abi::is_canonical_unwind_d_pair(9, 8));
        assert!(!super::a64_abi::is_canonical_unwind_d_pair(10, 9));
    }
}
