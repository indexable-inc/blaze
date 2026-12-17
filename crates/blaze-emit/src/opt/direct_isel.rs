#![cfg_attr(not(test), forbid(unsafe_code))]
//! **Unlock #3 Phase 1: Deforested Direct-to-`MFunc` Fast Instruction Selector (`DirectFastIselSink`).**
//!
//! Implements [`blaze_lir::LirSink`] directly so cold / loop-free functions lower from
//! [`blaze_lir::Builder`] straight into ONE frame-arena [`MFunc`] on every `push_op` with:
//! - **Zero** LIR op-column `Vec` allocations (`ops`, `flags`, `tys`, `data`, `extra`, `attrs`,
//!   `locs`, `block_starts`, `block_kinds`, `fixups`: `lir_op_allocs == 0`).
//! - **Zero** `InstSelSoa` / `InstLowerSoa` / `BlockLayout` / `BlockSelSoa` pre-analysis passes.
//! - **Zero** `BLZLIR02` persistence/deserialization overhead.
//! - **Zero** duplicated AArch64 ISA lowering rules (Rule 30): every scalar ALU, comparison,
//!   bitop, minmax, cast, float-to-int, load/store, address materialization, call-site,
//!   prologue/epilogue, and code-record assembly step delegates directly to the shared helpers
//!   in [`super::misel`].
//! - **Zero** silent fallbacks (Rule 3): unsupported operations record a typed sticky
//!   [`DirectIselError::UnsupportedOp`] and stop emitting immediately.

use core::alloc::Allocator;
use core::fmt;

use blaze_code::record::{Held, Space, TrapKind};
use blaze_lir::flags::{BulkAccess, NonvolatileBulk};
use blaze_lir::{
    AtomicRmw, Block, BlockKind, BuildError, Flags, FloatCond, IntCond, LirSink, LirTables,
    LirTablesView, Op, Sink, Ty, Value,
    func::{Conv, FnAttrs, ParamKind, ParamRec, RefId, RefKind, Sig, SigId, SigRec, SlotId, SlotKind, SlotRec},
    op::{Layout, WalkError, Word, walk},
};
use blaze_own::{Alloc, BrandedAlloc, DropWith, Int, LinearGuard, cap::{self, BrandedVec}};
use blaze_tier::{CallClobbers, Emitted, Machine, Names, Os, Outside, TierError, TierName};

use crate::pass::{BRK_DIV_OVERFLOW, BRK_DIV_ZERO, BRK_UNREACHABLE};
use crate::scalar::{to_idx, trunc_u32, u8_of, u16_of, u32_of};

use super::CallMode;
use super::mfunc::{
    AddrMode, DEFAULT_RET_LIVE_GPRS, FpAluOp, LogicalKind, MBlock, MCond, MExt, MFunc, MFuncOpts,
    MInst, MInstFlags, MNoteKind, MOp, MReg, MShift, MemSize, PReg, VReg, VRegClass, VecAluOp, mencode_preverified,
    mverify,
};
use super::plans::{AbiLoc, AbiWalk, ArgumentPlan};
use super::misel::{
    BitcastMove, ConversionAction, ConversionPlan, ConversionShape, mask_size as direct_mask_size,
    INLINE_BULK_MAX, INLINE_MEMMOVE_MAX, IncomingStackParam, RelroData,
    TargetTable, VerifyStage, align_up_u32, bind_call_clobbers, bit_mask, build_emitted,
    emit_abi_value_raw, emit_addr_base_off_raw, emit_addr_sp_off_raw, emit_atomic_load_raw, emit_atomic_rmw_raw,
    emit_atomic_store_raw, emit_cmpxchg_raw, emit_const_memcpy_inline_raw,
    emit_const_memmove_inline_raw, emit_const_memset_inline_raw, emit_cset_raw,
    emit_direct_call_site_raw, emit_fence_raw, emit_got_load_addr_raw, emit_materialize_fp_const,
    emit_materialize_int_const, emit_i128_alu_raw, emit_i128_icmp_flags_raw,
    emit_narrow_mask_raw, emit_ptr_add_const_raw, emit_relro_addr_raw,
    emit_scalar_add_sub_raw, emit_scalar_bitop_raw, emit_conversion_lane, extension_high_word,
    emit_scalar_icmp_flags_raw, emit_scalar_load_raw, emit_scalar_logical_raw,
    emit_scalar_minmax_raw, emit_scalar_mul_raw, emit_scalar_neg_raw, emit_scalar_not_raw,
    emit_scalar_overflow_raw, emit_scalar_rotate_const_raw, emit_scalar_rotate_var_raw,
    emit_scalar_sat_arith_raw, emit_scalar_shift_const_raw, emit_scalar_shift_var_raw,
    emit_scalar_store_raw, emit_scalar_umulhi_smulhi_raw, emit_sign_extend_raw, emit_sp_plus_off_raw,
    emit_tail_call_site_raw, emit_tls_addr_raw,
    fits_base_off_checked, float_cond_to_mcond, insert_prologue_epilogue, int_bits, is_scalar_fp, is_scalar_int_or_ptr,
    is_supported_scalar, lookup_lir_call_clobbers, map_encode_err, map_mra_err, mem_size_for_ty,
    mverify_refusal, quiet_numeric_operand, sign_extend_u64, vreg_class_for_ty,
};
use super::mra::{MRaOpts, MRaStats};
use super::misel::{
    SplatKind, emit_q128_select_raw, emit_vec_alu_raw, emit_vec_bitmask_raw,
    emit_vec_extract_raw, emit_vec_icmp_raw, emit_vec_insert_raw, emit_vec_minmax64_raw,
    emit_vec_mul64_raw, emit_vec_shuffle_raw,
    emit_vec_splat_raw, is_vec128,
    materialize_vec16_bytes_raw, vec128_alu_op, vec_alu_is_unary,
};
use super::mra::mra_fast::{allocate_mfunc_fast_with_traffic, allocate_mfunc_tpde_forward};

const NONE_U32: u32 = u32::MAX;
const MOST_SLOT_ALIGN: u8 = 12;

/// Whether a scalar element can be selected without soft-float legalization.
pub fn direct_type_admitted(ty: Ty) -> bool {
    !matches!(ty.elem(), blaze_lir::ty::Scalar::F16 | blaze_lir::ty::Scalar::F128)
}

/// Operation-only filter for callers that have not decoded operands or resolved names.
pub fn cold_direct_op(op: Op) -> bool {
    !matches!(direct_op_rule(op), DirectOpRule::Unsupported)
}

enum DirectOpRule {
    Supported,
    Unsupported,
    Constant,
    Atomic,
    Param,
    IntAlu,
    NarrowIntAlu,
    FloatSpecial,
    FloatAlu(FpAluOp),
    Load,
    Store,
    Select,
    Conversion,
    IntCompare,
    FloatCompare,
    Overflow,
    AtomicStore,
    CompareExchange,
    Freeze,
    Return,
    ScalarIdentity,
    PtrAdd,
    BulkMemory,
    Switch,
    Trap,
    Tls,
    VectorResult,
    VectorLanes,
    VectorSwizzle,
    IntReduce(Op),
    FloatReduce(FpAluOp),
    VectorShuffle,
    VectorExtract,
    VectorMask,
}

fn direct_op_rule(op: Op) -> DirectOpRule {
    match op {
        Op::Load => DirectOpRule::Load,
        Op::Store => DirectOpRule::Store,
        Op::Select => DirectOpRule::Select,
        Op::Zext | Op::Sext | Op::Trunc | Op::UitoFp | Op::SitoFp | Op::FptoUi | Op::FptoSi
        | Op::Fpext | Op::Fptrunc | Op::Bitcast => DirectOpRule::Conversion,
        Op::Icmp => DirectOpRule::IntCompare,
        Op::Fcmp => DirectOpRule::FloatCompare,
        Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
            | Op::UmulOverflow | Op::SmulOverflow => DirectOpRule::Overflow,
        Op::AtomicLoad | Op::AtomicRmw => DirectOpRule::Atomic,
        Op::AtomicStore => DirectOpRule::AtomicStore,
        Op::Cmpxchg => DirectOpRule::CompareExchange,
        Op::Freeze => DirectOpRule::Freeze,
        Op::PtrAddr | Op::Expose | Op::FromExposed => DirectOpRule::ScalarIdentity,
        Op::PtrAdd => DirectOpRule::PtrAdd,
        Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp => DirectOpRule::BulkMemory,
        Op::Switch => DirectOpRule::Switch,
        Op::Trap => DirectOpRule::Trap,
        Op::TlsAddr => DirectOpRule::Tls,
        Op::Vconst => DirectOpRule::VectorResult,
        Op::Splat | Op::Insert => DirectOpRule::VectorLanes,
        Op::Shuffle => DirectOpRule::VectorShuffle,
        Op::Swizzle => DirectOpRule::VectorSwizzle,
        Op::ReduceAdd => DirectOpRule::IntReduce(Op::Add),
        Op::ReduceMul => DirectOpRule::IntReduce(Op::Mul),
        Op::ReduceAnd => DirectOpRule::IntReduce(Op::And),
        Op::ReduceOr => DirectOpRule::IntReduce(Op::Or),
        Op::ReduceXor => DirectOpRule::IntReduce(Op::Xor),
        Op::ReduceUmin => DirectOpRule::IntReduce(Op::Umin),
        Op::ReduceUmax => DirectOpRule::IntReduce(Op::Umax),
        Op::ReduceSmin => DirectOpRule::IntReduce(Op::Smin),
        Op::ReduceSmax => DirectOpRule::IntReduce(Op::Smax),
        Op::ReduceFadd => DirectOpRule::FloatReduce(FpAluOp::Add),
        Op::ReduceFmul => DirectOpRule::FloatReduce(FpAluOp::Mul),
        Op::ReduceFmin => DirectOpRule::FloatReduce(FpAluOp::FminNm),
        Op::ReduceFmax => DirectOpRule::FloatReduce(FpAluOp::FmaxNm),
        Op::Extract => DirectOpRule::VectorExtract,
        Op::Bitmask => DirectOpRule::VectorMask,
        Op::Param => DirectOpRule::Param,
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide => DirectOpRule::Constant,
        Op::Add | Op::Sub | Op::Mul | Op::Neg
            | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr
            | Op::Rotl | Op::Rotr | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap
            | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem
            | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat
            | Op::Bitrev | Op::Umin | Op::Umax | Op::Smin | Op::Smax => DirectOpRule::IntAlu,
        Op::Umulhi | Op::Smulhi => DirectOpRule::NarrowIntAlu,
        Op::Frem | Op::Fcopysign => DirectOpRule::FloatSpecial,
        Op::Fadd => DirectOpRule::FloatAlu(FpAluOp::Add),
        Op::Fsub => DirectOpRule::FloatAlu(FpAluOp::Sub),
        Op::Fmul => DirectOpRule::FloatAlu(FpAluOp::Mul),
        Op::Fdiv => DirectOpRule::FloatAlu(FpAluOp::Div),
        Op::FminNum => DirectOpRule::FloatAlu(FpAluOp::FminNm),
        Op::FmaxNum => DirectOpRule::FloatAlu(FpAluOp::FmaxNm),
        Op::Fminimum => DirectOpRule::FloatAlu(FpAluOp::Fmin),
        Op::Fmaximum => DirectOpRule::FloatAlu(FpAluOp::Fmax),
        Op::Fneg => DirectOpRule::FloatAlu(FpAluOp::Neg),
        Op::Fabs => DirectOpRule::FloatAlu(FpAluOp::Abs),
        Op::Sqrt => DirectOpRule::FloatAlu(FpAluOp::Sqrt),
        Op::Floor => DirectOpRule::FloatAlu(FpAluOp::RintM),
        Op::Ceil => DirectOpRule::FloatAlu(FpAluOp::RintP),
        Op::Ftrunc => DirectOpRule::FloatAlu(FpAluOp::RintZ),
        Op::Nearest => DirectOpRule::FloatAlu(FpAluOp::RintN),
        Op::Fround => DirectOpRule::FloatAlu(FpAluOp::RintA),
        Op::Fma | Op::Fmuladd => DirectOpRule::FloatAlu(FpAluOp::Madd),
        Op::TargetIntrinsic | Op::FrameAddress | Op::ReturnAddress
            | Op::StackPointer | Op::DynAlloca | Op::Asm | Op::AsmBr | Op::Invoke
            | Op::InvokeIndirect | Op::Resume | Op::Suspend | Op::Cancelled
            | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
            | Op::AddrSpaceCast | Op::GpuBarrier
            | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
            | Op::TexSample | Op::RayQuery => DirectOpRule::Unsupported,
        Op::Null | Op::Uninit | Op::Assume
            | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::SlotAddr
            | Op::SlotLive | Op::SlotDead | Op::Fence | Op::Call | Op::CallIndirect
            | Op::Project | Op::Jump | Op::Br
            | Op::Unreachable | Op::TailCall | Op::TailCallIndirect
            | Op::StackSave | Op::StackRestore => DirectOpRule::Supported,
        Op::Return => DirectOpRule::Return,
    }
}

// Partial vectors still need Q registers for lane inserts and table lookups.
fn direct_vector_kind(ty: Ty) -> Option<SplatKind> {
    if ty.form() != blaze_lir::ty::Form::Vector || ty.bits(64) > 128 || ty.lanes() > 16 {
        return None;
    }
    let lane = ty.lane();
    if lane == Ty::I1 {
        let elem_size = direct_mask_size(ty)?;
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

fn direct_value_class(ty: Ty) -> Option<VRegClass> {
    if ty.is_vector() {
        direct_vector_kind(ty).map(|_| VRegClass::Vec128)
    } else {
        vreg_class_for_ty(ty)
    }
}

fn canonical_mask_lane(mfunc: &mut MFunc<'_>, src: MReg, elem_size: u8) -> MReg {
    emit_sign_extend_raw(mfunc, src, 1, elem_size == 3)
}

// Every byte of a predicate lane is identical. Replicate its first byte
// when changing between packed arithmetic and full-width predicate lanes.
fn resize_mask(mfunc: &mut MFunc<'_>, src: MReg, lanes: u32, from_size: u8, to_size: u8) -> Option<MReg> {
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

/// Shared operation admission for direct selection.
pub fn direct_op_admission(
    op: Op, ty: Ty, data: u32, extra: &[u32], value_ty: impl Fn(Value) -> Ty, has_tls: bool,
) -> Result<(), &'static str> {
    if !direct_type_admitted(ty) {
        return Err("unsupported float type");
    }
    let operand_ty = |index: usize| extra.get(index).map_or(Ty::NONE, |&word| value_ty(Value(word)));
    let data_ty = || value_ty(Value(data));
    let check = |admitted: bool, what| admitted.then_some(()).ok_or(what);
    let vector_alu = || direct_vec_alu(op, ty).is_some() || is_direct_vec64_alu(op, ty);
    match direct_op_rule(op) {
        DirectOpRule::Supported => Ok(()),
        DirectOpRule::Constant => check(
            (op == Op::Iconst && ty.is_scalar() && ty.is_int())
                || (op == Op::IconstWide && matches!(ty, Ty::I64 | Ty::I128))
                || (op == Op::Fconst && ty == Ty::F32)
                || (op == Op::FconstWide && ty == Ty::F64),
            "constant type does not match encoding",
        ),
        DirectOpRule::Atomic => {
            check(is_scalar_int_or_ptr(ty), "unsupported atomic type")?;
            check(op != Op::AtomicRmw || extra.first().is_some_and(|&kind| AtomicRmw::from_word(kind).is_some()),
                "invalid atomic_rmw kind")
        }
        DirectOpRule::Trap => check(data < BRK_DIV_ZERO, "trap code in reserved range"),
        DirectOpRule::Unsupported => Err("outside DirectFastIselSink cold scalar subset"),
        DirectOpRule::Param => check(direct_value_class(ty).is_some(), "unsupported block parameter type"),
        DirectOpRule::Return => {
            let Some((&count, words)) = extra.split_first() else { return Err("missing return count") };
            check(to_idx(count) == words.len(), "mismatched return count")?;
            direct_return_masks(words.iter().map(|&w| value_ty(Value(w)))).map(|_| ())
        }
        DirectOpRule::IntAlu => check(is_scalar_int_or_ptr(ty) || ty == Ty::I128 || vector_alu(), "unsupported integer operation type"),
        DirectOpRule::NarrowIntAlu => check((is_scalar_int_or_ptr(ty) && ty != Ty::PTR) || vector_alu(), "unsupported narrow integer operation type"),
        DirectOpRule::FloatSpecial => check(is_scalar_fp(ty)
            || (op == Op::Fcopysign && matches!(direct_vector_kind(ty), Some(SplatKind::Float { .. }))),
            "unsupported float operation type"),
        DirectOpRule::FloatAlu(_) => check(is_scalar_fp(ty)
            || matches!(direct_vector_kind(ty), Some(SplatKind::Float { .. })), "unsupported float operation type"),
        DirectOpRule::Load => check(direct_mem_ty(ty).is_some(), "unsupported load type"),
        DirectOpRule::Store => check(direct_mem_ty(operand_ty(0)).is_some(), "unsupported store type"),
        DirectOpRule::Select => {
            let cond = operand_ty(0);
            check(operand_ty(1) == ty && operand_ty(2) == ty, "select operand types differ")?;
            check(direct_value_class(ty).is_some(), "unsupported select result type")?;
            check(cond == Ty::I1 || (direct_mask_size(cond).is_some()
                && cond.lanes() == ty.lanes() && direct_vector_kind(ty).is_some()),
                "select requires i1 or a matching lane mask")
        }
        DirectOpRule::Conversion => check(ConversionPlan::plan_op(op, data_ty(), ty).is_ok(), "unsupported conversion types"),
        DirectOpRule::IntCompare => {
            let src = operand_ty(1);
            check(extra.first().is_some_and(|&w| IntCond::from_word(w).is_some()), "invalid icmp condition")?;
            check(src == operand_ty(2) && ty == src.with_elem(blaze_lir::ty::Scalar::I1)
                && (is_scalar_int_or_ptr(src) || src == Ty::I128
                    || (matches!(direct_vector_kind(src), Some(SplatKind::Int { .. }))
                        && direct_mask_size(ty).is_some())), "unsupported icmp operand type")
        }
        DirectOpRule::FloatCompare => {
            let src = operand_ty(1);
            check(extra.first().is_some_and(|&w| FloatCond::from_word(w).is_some()), "invalid fcmp condition")?;
            check(src == operand_ty(2) && ty == src.with_elem(blaze_lir::ty::Scalar::I1)
                && (is_scalar_fp(src) || (matches!(direct_vector_kind(src), Some(SplatKind::Float { .. }))
                    && direct_mask_size(ty).is_some())), "unsupported fcmp operand type")
        }
        DirectOpRule::Overflow => {
            let src = operand_ty(0);
            check(is_scalar_int_or_ptr(src) || src == Ty::I128, "non-scalar overflow arithmetic")
        }
        DirectOpRule::AtomicStore => check(is_scalar_int_or_ptr(operand_ty(0)), "non-scalar-64 atomic_store"),
        DirectOpRule::CompareExchange => check(is_scalar_int_or_ptr(operand_ty(1)), "non-scalar-64 cmpxchg"),
        DirectOpRule::Freeze => check(direct_value_class(ty).is_some(), "unsupported freeze type"),
        DirectOpRule::ScalarIdentity => check(is_supported_scalar(ty), "unsupported pointer cast type"),
        DirectOpRule::PtrAdd => check(ty == Ty::PTR && is_scalar_int_or_ptr(operand_ty(1)), "unsupported ptr_add operands"),
        DirectOpRule::BulkMemory => {
            check(op != Op::Memcmp || ty == Ty::I32, "unsupported memcmp return type")?;
            check(is_scalar_int_or_ptr(operand_ty(2)), "unsupported bulk memory length")
        }
        DirectOpRule::Switch => {
            let src = operand_ty(0);
            check(is_scalar_int_or_ptr(src) || src == Ty::I128, "non-integer switch")
        }
        DirectOpRule::Tls => {
            check(ty == Ty::PTR, "non-ptr tls_addr")?;
            check(has_tls, "TLS symbol resolution is unavailable")
        }
        DirectOpRule::VectorResult => check(direct_vector_kind(ty).is_some()
            && extra.len() == to_idx(ty.const_words()), "unsupported vector constant"),
        DirectOpRule::VectorLanes => {
            check(direct_vector_kind(ty).is_some(), "unsupported vector lanes")?;
            if op == Op::Insert {
                check(operand_ty(0) == ty && operand_ty(1) == ty.lane()
                    && extra.get(2).is_some_and(|&lane| lane < ty.lanes()), "invalid vector insert")
            } else {
                check(data_ty() == ty.lane(), "invalid vector splat")
            }
        }
        DirectOpRule::VectorSwizzle => check(is_vec128(ty) && ty.lane() == Ty::I8
            && operand_ty(0) == ty && operand_ty(1) == ty, "swizzle requires 16 byte lanes"),
        DirectOpRule::IntReduce(binary) => {
            let src = data_ty();
            check(src.lane() == ty && ty.is_int() && ty != Ty::I1
                && (direct_vec_alu(binary, src).is_some() || is_direct_vec64_alu(binary, src)),
                "unsupported integer reduction")
        }
        DirectOpRule::FloatReduce(_) => {
            let ordered = matches!(op, Op::ReduceFadd | Op::ReduceFmul);
            let src = if ordered { operand_ty(1) } else { data_ty() };
            check(matches!(direct_vector_kind(src), Some(SplatKind::Float { .. }))
                && src.lane() == ty && (!ordered || operand_ty(0) == ty), "unsupported float reduction")
        }
        DirectOpRule::VectorShuffle => {
            let src = operand_ty(0);
            check(direct_vector_kind(src).is_some() && direct_vector_kind(ty).is_some()
                && operand_ty(1) == src && src.lane() == ty.lane()
                && (src.lane() != Ty::I1 || src == ty)
                && extra.get(2) == Some(&ty.lanes())
                && extra.get(3..).is_some_and(|mask| {
                    mask.len() == to_idx(ty.lanes()) && mask.iter().all(|&lane| lane < 2 * src.lanes())
                }), "shuffle on unsupported vector type or mask")
        }
        DirectOpRule::VectorExtract => {
            let src = operand_ty(0);
            check(direct_vector_kind(src).is_some() && src.lane() == ty
                && extra.get(1).is_some_and(|&lane| lane < src.lanes()), "unsupported vector extract lanes")
        }
        DirectOpRule::VectorMask => check(direct_mask_size(data_ty()).is_some()
            && ty.is_scalar() && ty.is_int() && ty.bits(64) >= data_ty().lanes(), "unsupported vector mask lanes"),
    }
}

// Lane-local instructions can operate on a full Q register even when only its
// low lanes are live. Masks already occupy the whole register.
fn direct_vec_alu(op: Op, ty: Ty) -> Option<(VecAluOp, u8)> {
    if !ty.is_vector() {
        return None;
    }
    let kind = direct_vector_kind(ty)?;
    if let SplatKind::Float { elem_size } = kind {
        if matches!(op, Op::Fma | Op::Fmuladd) {
            return Some((VecAluOp::Fmla, elem_size));
        }
    }
    if ty.lane() == Ty::I1 || is_vec128(ty) {
        return vec128_alu_op(op, ty);
    }
    let full = Ty::vector(ty.elem(), 128 / ty.lane().bits(64))?;
    vec128_alu_op(op, full)
}

fn is_direct_vec64_alu(op: Op, ty: Ty) -> bool {
    matches!(direct_vector_kind(ty), Some(SplatKind::Int { elem_size: 3 }))
        && ty.lane() != Ty::I1
        && matches!(op, Op::Mul | Op::Smin | Op::Smax | Op::Umin | Op::Umax)
}

// Sub-Q vector values use the low bits of a Q register. Access exactly their
// storage width even when the following byte is on an unmapped page.
fn direct_mem_ty(ty: Ty) -> Option<Ty> {
    direct_value_class(ty)?;
    if !ty.is_vector() || is_vec128(ty) {
        Some(ty)
    } else if ty.lane() == Ty::I1 {
        None
    } else {
        Ty::int(ty.bits(64))
    }
}

/// Entry ABI checks and the return register masks used by the selector.
pub fn direct_entry_admission(
    sig: Sig<'_>, tables: &LirTablesView<'_>, internal_fast: bool,
) -> Result<(u32, u32), (Op, &'static str)> {
    if tables.head.attrs & FnAttrs::NAKED != 0 {
        return Err((Op::Param, "naked function"));
    }
    if Conv::from_byte(sig.conv) != Some(Conv::C) || sig.bits & SigRec::VARIADIC != 0 {
        return Err((Op::Param, "non-C or variadic function signature"));
    }
    // Admission without a target uses the stricter AAPCS64 register layout.
    let mut walk = AbiWalk::new(Os::Linux, internal_fast);
    for param in sig.params {
        walk.next_param(param, tables.param_facts).map_err(|err| (Op::Param, err.why()))?;
        let ty = Ty(param.ty);
        if direct_value_class(ty).is_none() {
            return Err((Op::Param, "unsupported block/function parameter type"));
        }
    }

    walk.check_areas().map_err(|err| (Op::Param, err.why()))?;
    ArgumentPlan::check_returns(sig.rets).map_err(|err| (Op::Return, err.why()))?;
    direct_return_masks(sig.rets.iter().map(|r| Ty(r.ty))).map_err(|why| (Op::Return, why))
}

fn direct_return_masks(rets: impl Iterator<Item = Ty>) -> Result<(u32, u32), &'static str> {
    let mut gr = 0;
    let mut fr = 0;
    for ty in rets {
        if ty == Ty::I128 {
            gr += 2;
        } else if direct_value_class(ty).is_some_and(VRegClass::is_fp_or_vec) {
            fr += 1;
        } else if is_supported_scalar(ty) {
            gr += 1;
        } else {
            return Err("unsupported return type");
        }
        if gr > 8 {
            return Err("too many GPR return lanes");
        }
        if fr > 8 {
            return Err("too many FP returns");
        }
    }
    Ok(((1u32 << gr) - 1, (1u32 << fr) - 1))
}

/// Whether the direct selector can place this slot in its local stack frame.
pub fn direct_slot_admitted(rec: SlotRec) -> bool {
    match SlotKind::from_byte(rec.kind) {
        Some(SlotKind::Temp | SlotKind::Named | SlotKind::ArgSpill) => rec.align <= MOST_SLOT_ALIGN,
        Some(SlotKind::WorkgroupShared) | None => false,
    }
}

/// Check the ABI of an outgoing C call before placing arguments. Planning without a target
/// OS requires tail-call arguments to fit the stricter AAPCS64 register layout.
pub fn direct_call_admission(
    sig: Sig<'_>, tail: bool, tables: &LirTablesView<'_>, os: Option<Os>,
) -> Result<(), &'static str> {
    plan_direct_call(sig, tail, tables, os).map(|_| ())
}

fn plan_direct_call(
    sig: Sig<'_>, tail: bool, tables: &LirTablesView<'_>, os: Option<Os>,
) -> Result<AbiWalk, &'static str> {
    if Conv::from_byte(sig.conv) != Some(Conv::C) || sig.bits & SigRec::VARIADIC != 0 {
        return Err("non-C or variadic call signature");
    }
    let mut walk = AbiWalk::new(os.unwrap_or(Os::Linux), false);
    for param in sig.params {
        let ty = Ty(param.ty);
        if direct_value_class(ty).is_none() {
            return Err("unsupported call parameter type");
        }
        let plan = walk.next_param(param, tables.param_facts).map_err(|err| err.why())?;
        if tail {
            plan.tail_loc().map_err(|err| err.why())?;
        }
    }
    if sig.rets.len() > 1 && sig.rets.iter().any(|ret| Ty(ret.ty) == Ty::I128) {
        return Err("i128 in a multi-return call");
    }
    ArgumentPlan::check_returns(sig.rets).map_err(|err| err.why())?;
    direct_return_masks(sig.rets.iter().map(|r| Ty(r.ty)))?;
    walk.check_areas().map_err(|err| err.why())?;
    if tail {
        tables.sigs.get(to_idx(tables.head.sig)).ok_or("missing tail caller signature")?;
        let caller = tables.sig(SigId(tables.head.sig));
        if caller.rets.len() != sig.rets.len() || caller.rets.iter().zip(sig.rets)
            .any(|(a, b)| a.ty != b.ty || a.kind != b.kind || a.ext != b.ext)
        {
            return Err("tail call return ABI mismatch");
        }
    }
    Ok(walk)
}

// -----------------------------------------------------------------------------
// Public Options, Output, Statistics & Typed Error (Rules 3, 83, 85)
// -----------------------------------------------------------------------------

/// Explicit options configuring [`DirectFastIselSink`] (Rule 83).
#[derive(Clone, Copy, Debug)]
pub struct DirectIselOpts<'a> {
    pub machine: Machine,
    pub call_mode: CallMode,
    pub scratch_gpr_order: Option<[u8; 16]>,
    pub preserve_all_cold: bool,
    pub call_clobbers: &'a [(u32, CallClobbers)],
    pub internal_fast: bool,
    pub verify_intermediate: bool,
    pub ra_mode: DirectRaMode,
}

/// Register allocation strategy for the direct sink.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DirectRaMode {
    #[default]
    TpdeRefcount,
    /// Keep local assignments until eviction and retain local spill homes for comparison.
    TpdeNoLastUseFree,
    LegacyFast,
}

impl<'a> DirectIselOpts<'a> {
    pub const fn new(machine: Machine, call_mode: CallMode) -> Self {
        Self {
            machine,
            call_mode,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            verify_intermediate: cfg!(debug_assertions),
            ra_mode: DirectRaMode::TpdeRefcount,
        }
    }
}

/// Telemetry returned by [`DirectFastIselSink`] upon finishing emission (Rule 85).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct DirectIselStats {
    pub mra: MRaStats,
    pub mverify_runs: u32,
    pub lir_ops_streamed: u32,
    /// Always `0`: `DirectFastIselSink` allocates zero LIR op/flag/ty/data/extra/attr/loc `Vec`s.
    pub lir_op_allocs: u32,
    /// Producer-side counts when the sink is driven by Stage A AIR.
    pub verified_func_materializations: u32,
    pub func_sink_op_block_allocs: u32,
    pub slot_fixups_patched: u32,
    pub spills: u32,
    pub reloads: u32,
    pub spill_slots: u32,
    pub spill_bytes: u32,
    pub frame_bytes: u32,
    pub freed_on_last_use: u32,
    pub recycled_spill_slots: u32,
    pub folded_addrs: u32,
    pub folded_imms: u32,
}

/// Final native AArch64 code record and metadata produced by [`DirectFastIselSink`].
pub struct DirectIselOut<'a> {
    pub emitted: Emitted<'a>,
    pub clobbers: CallClobbers,
    pub stats: DirectIselStats,
}

/// Honest, fallback-free typed error returned by [`DirectFastIselSink`] (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DirectIselError {
    /// An operation, type, or ABI feature outside `DirectFastIselSink`'s cold scalar subset.
    UnsupportedOp { op: Op, inst: u32, what: &'static str },
    /// A backend allocation, verification, or encoding failure from `mra`/`mverify`/`mencode`.
    Tier(TierError),
}

impl fmt::Display for DirectIselError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnsupportedOp { op, inst, what } => {
                write!(f, "direct fast isel does not support `{}` at v{inst}: {what}", op.name())
            }
            Self::Tier(err) => write!(f, "direct fast isel backend error: {err}"),
        }
    }
}

impl core::error::Error for DirectIselError {}

// -----------------------------------------------------------------------------
// Per-Value Compact State & Deferred Fixups
// -----------------------------------------------------------------------------

/// A value has one origin. A deferred definition can also have a materialized
/// register, and a wide overflow result carries its flag in that register.
#[derive(Clone, Copy)]
enum ValPayload {
    Empty,
    Int { lo: u64, hi: u64 },
    Fp(u64),
    Pair(VReg, VReg),
    CallReturns(u32),
    Deferred(u32),
}

/// One compact per-`Value` record replacing LIR's 9 op columns + `InstSelSoa` +
/// `InstLowerSoa` completely.
#[derive(Clone, Copy)]
struct ValEntry {
    payload: ValPayload,
    vreg: u32,
    ty: Ty,
    index_uxtw: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ValEntry>() == 32);

impl ValEntry {
    #[inline]
    const fn empty(ty: Ty) -> Self {
        Self {
            payload: ValPayload::Empty,
            vreg: NONE_U32,
            ty,
            index_uxtw: false,
        }
    }
}

/// A normalized, side-effect-free expression with operands available at its definition.
#[derive(Clone, Copy)]
enum AddressRecipe {
    Slot { slot: SlotId, disp: i64 },
    BaseDisp { base: MReg, disp: i64 },
    BaseIdx { base: MReg, idx: ScaledIndex },
}

#[derive(Clone, Copy)]
struct ScaledIndex {
    reg: MReg,
    shift: u8,
    uxtw: bool,
}

#[derive(Clone, Copy)]
enum DeferredRecipe {
    Address(AddressRecipe),
    Shift(ScaledIndex),
}

#[derive(Clone, Copy)]
struct DeferredDef {
    class: VRegClass,
    anchor: MInst,
    block: MBlock,
    recipe: DeferredRecipe,
    dst: Option<VReg>,
}

/// Stack memory instruction patched once final outgoing-argument size is known.
#[derive(Clone, Copy)]
struct SlotMemFixup {
    inst: MInst,
    slot: SlotId,
    disp: i64,
    size: MemSize,
}

/// Deferred critical-edge trampoline (`ParallelCopy` + `B target`) appended after regular blocks.
#[derive(Clone, Copy)]
struct DeferredSplit {
    split_blk: MBlock,
    target: MBlock,
    // Splits are emitted in queue order. The previous end is this split's start.
    pairs_end: usize,
}

// -----------------------------------------------------------------------------
// `DirectFastIselSink<'a>`
// -----------------------------------------------------------------------------

/// The sink can be abandoned before finish or move out its target and data tables.
/// Keep the allocation capability with the columns that survive either path.
struct DirectColumns<'a> {
    alloc: Alloc<'a>,
    data_relro_off: cap::Vec<Option<u32>>,
    trap_kinds: cap::Vec<(TrapKind, u32, Held)>,
    vals: cap::Vec<ValEntry>,
    call_ret_vregs: cap::Vec<VReg>,
    // Per creation-order LIR block, indexed by Block.0.
    block_mblocks: cap::Vec<MBlock>,
    block_kinds: cap::Vec<BlockKind>,
    // (start, len) into param_vregs for each block.
    block_param_ranges: cap::Vec<(u32, u32)>,
    param_vregs: cap::Vec<(VReg, Option<VReg>)>,
    entry_reg_copies: cap::Vec<(MReg, MReg)>,
    entry_post_narrow: cap::Vec<(VReg, VReg, u32)>,
    entry_stack_loads: cap::Vec<(VReg, u32, MemSize, u32)>,
    incoming_stack_params: cap::Vec<IncomingStackParam>,
    slot_rel_offs: cap::Vec<u32>,
    slot_recs: cap::Vec<SlotRec>,
    block_first_param: cap::Vec<u32>,
    slot_never_kill: cap::Vec<bool>,
    slot_mem_fixups: cap::Vec<SlotMemFixup>,
    deferred_defs: cap::Vec<DeferredDef>,
    deferred_splits: cap::Vec<DeferredSplit>,
    deferred_split_pairs: cap::Vec<(MReg, MReg)>,
}

impl Drop for DirectColumns<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.data_relro_off.clear_and_free();
            self.trap_kinds.clear_and_free();
            self.vals.clear_and_free();
            self.call_ret_vregs.clear_and_free();
            self.block_mblocks.clear_and_free();
            self.block_kinds.clear_and_free();
            self.block_param_ranges.clear_and_free();
            self.param_vregs.clear_and_free();
            self.entry_reg_copies.clear_and_free();
            self.entry_post_narrow.clear_and_free();
            self.entry_stack_loads.clear_and_free();
            self.incoming_stack_params.clear_and_free();
            self.slot_rel_offs.clear_and_free();
            self.slot_recs.clear_and_free();
            self.block_first_param.clear_and_free();
            self.slot_never_kill.clear_and_free();
            self.slot_mem_fixups.clear_and_free();
            self.deferred_defs.clear_and_free();
            self.deferred_splits.clear_and_free();
            self.deferred_split_pairs.clear_and_free();
        }
    }
}

/// Deforested streaming AArch64 instruction selector implementing [`blaze_lir::LirSink`].
///
/// Lowers each [`LirSink::push_op_with_tables`] directly into a single frame-arena [`MFunc`],
/// then runs `allocate_mfunc_tpde_forward -> insert_prologue_epilogue -> mverify(PostRa) ->
/// mencode_preverified` in [`LirSink::finish`].
pub struct DirectFastIselSink<'a> {
    names: &'a dyn Names,
    opts: DirectIselOpts<'a>,
    columns: DirectColumns<'a>,
    mfunc: MFunc<'a>,
    targets: TargetTable<'a>,
    relro: RelroData<'a>,

    // Active block cursor.
    cur_block_open: bool,
    cur_lir_blk: u32,
    cur_mblk: MBlock,
    cur_param_idx: u32,
    seen_any_block: bool,
    is_entry_block: bool,

    // Entry-block ABI parameter staging (flushed once before the first non-Param op).
    entry_params_pending: bool,
    entry_sig_id: SigId,
    entry_abi: Option<AbiWalk>,
    ret_gpr_mask: u32,
    ret_fp_mask: u32,

    // Stack slots & running outgoing call argument high-water mark.
    slot_flow: crate::pass::frame::SlotFlow<'a>,
    slots_cursor: u32,
    most_slot_align: u32,
    max_outgoing_args: u32,

    // Edge splits & shared trap blocks.
    div_zero_trap: Option<MBlock>,
    div_ovf_trap: Option<MBlock>,

    // Bookkeeping & sticky error.
    next_vflag: u32,
    has_calls: bool,
    uses_fp: bool,
    lir_ops_streamed: u32,
    folded_addrs: u32,
    folded_imms: u32,
    error: Option<DirectIselError>,
}

impl<'a> DirectFastIselSink<'a> {
    /// Creates a new deforested AArch64 fast-isel sink backed by `alloc`.
    pub fn new(names: &'a dyn Names, opts: DirectIselOpts<'a>, alloc: Alloc<'a>) -> Self {
        let mfunc = MFunc::with_full_capacity(
            MFuncOpts {
                os: opts.machine.os,
                is_ssa: true,
                ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
                alloc,
            },
            32,
            4,
            4,
            32,
            8,
        );
        Self {
            names,
            opts,
            columns: DirectColumns {
                alloc,
                data_relro_off: cap::Vec::new(),
                trap_kinds: cap::Vec::new(),
                vals: cap::Vec::new(),
                call_ret_vregs: cap::Vec::new(),
                block_mblocks: cap::Vec::new(),
                block_kinds: cap::Vec::new(),
                block_param_ranges: cap::Vec::new(),
                param_vregs: cap::Vec::new(),
                entry_reg_copies: cap::Vec::new(),
                entry_post_narrow: cap::Vec::new(),
                entry_stack_loads: cap::Vec::new(),
                incoming_stack_params: cap::Vec::new(),
                slot_rel_offs: cap::Vec::new(),
                slot_recs: cap::Vec::new(),
                block_first_param: cap::Vec::new(),
                slot_never_kill: cap::Vec::new(),
                slot_mem_fixups: cap::Vec::new(),
                deferred_defs: cap::Vec::new(),
                deferred_splits: cap::Vec::new(),
                deferred_split_pairs: cap::Vec::new(),
            },
            mfunc,
            targets: TargetTable::new(alloc),
            relro: RelroData::new(alloc),
            cur_block_open: false,
            cur_lir_blk: NONE_U32,
            cur_mblk: MBlock(0),
            cur_param_idx: 0,
            seen_any_block: false,
            is_entry_block: false,
            entry_params_pending: false,
            entry_sig_id: SigId(0),
            entry_abi: None,
            ret_gpr_mask: 0,
            ret_fp_mask: 0,
            slot_flow: crate::pass::frame::SlotFlow::new(alloc),
            slots_cursor: 0,
            most_slot_align: 16,
            max_outgoing_args: 0,
            div_zero_trap: None,
            div_ovf_trap: None,
            next_vflag: 0,
            has_calls: false,
            uses_fp: false,
            lir_ops_streamed: 0,
            folded_addrs: 0,
            folded_imms: 0,
            error: None,
        }
    }

    #[inline]
    fn vals_len_u32(&self) -> u32 {
        u32_of(self.columns.vals.len()).unwrap_or(u32::MAX)
    }

    #[inline]
    fn missing_value(val: Value) -> DirectIselError {
        DirectIselError::Tier(TierError::Refused {
            tier: TierName::Optimizer, inst: Some(val.0), what: "missing direct selection value",
        })
    }

    fn fail(&mut self, err: DirectIselError) {
        if self.error.is_none() {
            self.error = Some(err);
        }
    }

    #[inline]
    fn fail_unsupported(&mut self, op: Op, inst: Value, what: &'static str) {
        self.fail(DirectIselError::UnsupportedOp { op, inst: inst.0, what });
    }

    #[inline]
    fn alloc_vflag(&mut self) -> u32 {
        let id = self.next_vflag;
        self.next_vflag = self.next_vflag.saturating_add(1);
        id
    }

    fn emit_fcmp_bool(&mut self, dst: VReg, fc: FloatCond, rn: MReg, rm: MReg, double: bool) {
        if matches!(fc, FloatCond::False | FloatCond::True) {
            self.mfunc.push_inst(
                MOp::MovImm { dst: MReg::V(dst), imm: u64::from(fc == FloatCond::True), wide: false },
                MInstFlags::REMATERIALIZABLE,
            );
            return;
        }
        let (_, vf) = self.push_flag_writer(MOp::FpCmp { rn, rm, double }, MInstFlags::NONE);
        if let Some(mc) = float_cond_to_mcond(fc) {
            emit_cset_raw(&mut self.mfunc, dst, vf, mc);
            return;
        }
        // Ordered unequal = less or greater. Unordered equal = equal or NaN.
        let (c1, c2) = if fc == FloatCond::One { (MCond::Mi, MCond::Gt) } else { (MCond::Eq, MCond::Vs) };
        let t1 = self.mfunc.alloc_vreg(VRegClass::Gpr32);
        emit_cset_raw(&mut self.mfunc, t1, vf, c1);
        let t2 = self.mfunc.alloc_vreg(VRegClass::Gpr32);
        emit_cset_raw(&mut self.mfunc, t2, vf, c2);
        self.mfunc.push_inst(
            MOp::LogicalReg {
                dst: MReg::V(dst), rn: MReg::V(t1), rm: MReg::V(t2), shift: None,
                invert_rm: false, kind: LogicalKind::Orr, wide: false,
            },
            MInstFlags::NONE,
        );
    }

    #[inline]
    fn push_flag_writer(&mut self, op: MOp, flags: MInstFlags) -> (MInst, u32) {
        let vf = self.alloc_vflag();
        let mi = self.mfunc.push_inst(op, flags);
        self.mfunc.set_vflag_def(mi, vf);
        (mi, vf)
    }

    fn alloc_res_vreg(&mut self, val: Value, ty: Ty) -> Option<VReg> {
        Some(self.alloc_result_class(val, direct_value_class(ty)?))
    }

    fn alloc_result_class(&mut self, val: Value, cls: VRegClass) -> VReg {
        if cls.is_fp_or_vec() {
            self.uses_fp = true;
        }
        let v = self.mfunc.alloc_vreg(cls);
        if let Some(slot) = self.columns.vals.get_mut(val.index()) {
            slot.vreg = v.0;
        }
        v
    }

    fn bind_alias(&mut self, op: Op, val: Value, reg: MReg, ty: Ty) {
        let Some(cls) = direct_value_class(ty) else {
            self.fail_unsupported(op, val, "invalid alias result type");
            return;
        };
        let mut vector_move = cls == VRegClass::Vec128;
        if let MReg::V(v) = reg {
            let Some(&src_cls) = self.mfunc.vreg_class().get(to_idx(v.0)) else {
                self.fail_unsupported(op, val, "invalid alias source register");
                return;
            };
            if (src_cls.is_gpr() && cls.is_gpr()) || src_cls == cls {
                if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
                    dst_entry.vreg = v.0;
                } else {
                    self.fail(Self::missing_value(val));
                }
                return;
            }
            vector_move |= src_cls == VRegClass::Vec128;
        }
        let dst = self.alloc_result_class(val, cls);
        if vector_move {
            self.mfunc.push_inst(
                MOp::VecAlu { op: VecAluOp::Mov, dst: MReg::V(dst), rn: reg, rm: None, elem_size: 0 },
                MInstFlags::NONE,
            );
        } else if cls.is_gpr() {
            self.mfunc.push_inst(
                MOp::Mov { dst: MReg::V(dst), src: reg, wide: cls == VRegClass::Gpr64 },
                MInstFlags::NONE,
            );
        } else {
            self.mfunc.push_inst(
                MOp::FpAlu {
                    op: FpAluOp::Mov,
                    dst: MReg::V(dst),
                    rn: reg,
                    rm: None,
                    ra: None,
                    double: cls == VRegClass::Fp64,
                },
                MInstFlags::NONE,
            );
        }
    }

    fn get_const_u64(&self, val: Value) -> Option<u64> {
        let entry = self.columns.vals.get(val.index())?;
        let ValPayload::Int { lo, .. } = entry.payload else { return None };
        (entry.ty != Ty::I128).then_some(lo)
    }

    /// Allocates the canonical low/high GPR representation used by parameters and calls.
    fn alloc_i128_pair(&mut self, val: Value) -> (VReg, VReg) {
        if let Some(ValPayload::Pair(lo, hi)) = self.columns.vals.get(val.index()).map(|e| e.payload) {
            return (lo, hi);
        }
        let lo = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        let hi = self.mfunc.alloc_vreg(VRegClass::Gpr64);
        if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
            dst_entry.payload = ValPayload::Pair(lo, hi);
        } else {
            self.fail(Self::missing_value(val));
        }
        (lo, hi)
    }

    fn bind_i128_pair(&mut self, val: Value, lo: MReg, hi: MReg) {
        if let (MReg::V(lo), MReg::V(hi)) = (lo, hi) {
            if self.mfunc.vreg_class().get(to_idx(lo.0)) == Some(&VRegClass::Gpr64)
                && self.mfunc.vreg_class().get(to_idx(hi.0)) == Some(&VRegClass::Gpr64)
            {
                if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
                    dst_entry.payload = ValPayload::Pair(lo, hi);
                } else {
                    self.fail(Self::missing_value(val));
                }
                return;
            }
        }
        let dst = self.alloc_i128_pair(val);
        self.mfunc.push_inst(MOp::Mov { dst: MReg::V(dst.0), src: lo, wide: true }, MInstFlags::NONE);
        self.mfunc.push_inst(MOp::Mov { dst: MReg::V(dst.1), src: hi, wide: true }, MInstFlags::NONE);
    }

    /// Gets a pair lazily, preserving Q loads until a scalar consumer needs the lanes.
    fn get_i128_pair(&mut self, val: Value, allow_xzr: bool) -> (MReg, MReg) {
        let Some(&entry) = self.columns.vals.get(val.index()) else {
            self.fail(Self::missing_value(val));
            return (MReg::XZR, MReg::XZR);
        };
        if let ValPayload::Pair(lo, hi) = entry.payload {
            return (MReg::V(lo), MReg::V(hi));
        }
        if entry.vreg != NONE_U32 {
            // This conversion is at the use site and may not dominate another consumer.
            let dst = (
                self.mfunc.alloc_vreg(VRegClass::Gpr64),
                self.mfunc.alloc_vreg(VRegClass::Gpr64),
            );
            super::misel::emit_i128_unpack_raw(&mut self.mfunc, dst, MReg::V(VReg(entry.vreg)));
            return (MReg::V(dst.0), MReg::V(dst.1));
        }
        // Uninit has an arbitrary but stable zero representation, just as scalar Uninit.
        let (lo, hi) = if let ValPayload::Int { lo, hi } = entry.payload { (lo, hi) } else { (0, 0) };
        let mut materialize = |bits| {
            if allow_xzr && bits == 0 { MReg::XZR }
            else { MReg::V(emit_materialize_int_const(&mut self.mfunc, bits, true)) }
        };
        (materialize(lo), materialize(hi))
    }

    fn lower_bitcast(&mut self, val: Value, op: Op, a: Value, dst: Ty, transfer: BitcastMove) {
        if self.columns.vals.get(a.index()).map_or(Ty::NONE, |entry| entry.ty) == Ty::I128 && dst == Ty::I128 {
            if let Some(source) = self.columns.vals.get(a.index()).copied() {
                if let Some(dst) = self.columns.vals.get_mut(val.index()) {
                    *dst = source;
                    return;
                }
            }
            self.fail(Self::missing_value(val));
            return;
        }
        let rn = self.get_val(a, false);
        self.uses_fp |= dst.is_vector() || is_scalar_fp(dst) || transfer != BitcastMove::Alias;
        match transfer {
            BitcastMove::Alias => {
                self.bind_alias(op, val, rn, dst);
            }
            BitcastMove::Scalar(fp) => {
                let Some(result) = self.alloc_res_vreg(val, dst) else {
                    self.fail_unsupported(op, val, "invalid bitcast storage");
                    return;
                };
                self.mfunc.push_inst(
                    MOp::FpAlu { op: fp, dst: MReg::V(result), rn, rm: None, ra: None, double: dst.bits(64) == 64 },
                    MInstFlags::NONE,
                );
            }
            BitcastMove::Vector { from_gpr, elem_size } => {
                let Some(result) = self.alloc_res_vreg(val, dst) else {
                    self.fail_unsupported(op, val, "invalid bitcast storage");
                    return;
                };
                let kind = SplatKind::Int { elem_size };
                if from_gpr {
                    emit_vec_splat_raw(&mut self.mfunc, result, rn, kind);
                } else {
                    emit_vec_extract_raw(&mut self.mfunc, result, rn, kind, 0);
                }
            }
        }
    }

    fn lower_conversion(&mut self, val: Value, op: Op, flags: Flags, a: Value, ty: Ty) {
        let src_ty = self.columns.vals.get(a.index()).map_or(Ty::NONE, |entry| entry.ty);
        let Ok(plan) = ConversionPlan::plan_op(op, src_ty, ty) else {
            self.fail_unsupported(op, val, "unsupported conversion types");
            return;
        };
        if let ConversionAction::Bitcast(transfer) = plan.action {
            self.lower_bitcast(val, op, a, ty, transfer);
            return;
        }
        let (src, dst) = (src_ty.lane(), ty.lane());
        self.uses_fp |= ty.is_vector() || is_scalar_fp(src) || is_scalar_fp(dst);
        if let ConversionAction::I128ToFloat { signed } = plan.action {
            let double = dst == Ty::F64;
            let target = match self.targets.intern_c_name(super::misel::i128_to_fp_name(signed, double)) {
                Ok(target) => target,
                Err(error) => {
                    self.fail(DirectIselError::Tier(error));
                    return;
                }
            };
            let pair = self.get_i128_pair(a, true);
            self.has_calls = true;
            let call_mode = self.opts.call_mode;
            let Some(class) = vreg_class_for_ty(dst) else {
                self.fail_unsupported(op, val, "invalid float lane");
                return;
            };
            let result = self.mfunc.alloc_vreg(class);
            super::misel::emit_i128_to_fp_raw(
                &mut self.mfunc,
                |mf| { emit_direct_call_site_raw(mf, call_mode, target, CallClobbers::C_ABI_ARM64); },
                result, pair, double,
            );
            if ty.is_vector() {
                let Some(vec_dst) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid vector result");
                    return;
                };
                self.mfunc.push_inst(
                    MOp::VecAlu { op: VecAluOp::Mov, dst: MReg::V(vec_dst), rn: MReg::V(result), rm: None, elem_size: 0 },
                    MInstFlags::NONE,
                );
            } else {
                self.bind_alias(op, val, MReg::V(result), ty);
            }
            return;
        }
        if matches!(plan.action, ConversionAction::Extend { to: 128, .. } | ConversionAction::FloatToI128 { .. }) {
            let mut ar = self.get_val(a, false);
            if let Some(kind) = direct_vector_kind(src_ty) {
                let Some(class) = vreg_class_for_ty(src) else {
                    self.fail_unsupported(op, val, "invalid input lane");
                    return;
                };
                let lane = self.mfunc.alloc_vreg(class);
                emit_vec_extract_raw(&mut self.mfunc, lane, ar, kind, 0);
                ar = MReg::V(lane);
            }
            if let ConversionAction::FloatToI128 { signed } = plan.action {
                let double = src == Ty::F64;
                let target = match self.targets.intern_c_name(super::misel::fp_to_i128_name(signed, double)) {
                    Ok(target) => target,
                    Err(error) => {
                        self.fail(DirectIselError::Tier(error));
                        return;
                    }
                };
                let dst = self.alloc_i128_pair(val);
                self.has_calls = true;
                let call_mode = self.opts.call_mode;
                super::misel::emit_fp_to_i128_raw(
                    &mut self.mfunc,
                    &mut self.cur_mblk,
                    &mut self.next_vflag,
                    |mf, _| mf.new_block(false),
                    1,
                    |mf| { emit_direct_call_site_raw(mf, call_mode, target, CallClobbers::C_ABI_ARM64); },
                    dst,
                    signed,
                    flags,
                    ar,
                    double,
                );
            } else {
                let Some(lo) = emit_conversion_lane(&mut self.mfunc, &mut self.next_vflag, plan, src, dst, ar) else {
                    self.fail_unsupported(op, val, "invalid lane conversion");
                    return;
                };
                let signed = matches!(plan.action, ConversionAction::Extend { signed: true, .. });
                let hi = extension_high_word(&mut self.mfunc, lo, signed);
                self.bind_i128_pair(val, lo, hi);
            }
            if ty.is_vector() {
                let pair = self.get_i128_pair(val, true);
                let Some(result) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid wide vector");
                    return;
                };
                super::misel::emit_i128_pack_raw(&mut self.mfunc, result, pair);
            }
            return;
        }
        if plan.shape == ConversionShape::Scalar {
            let zero_extend = matches!(plan.action, ConversionAction::Extend { signed: false, .. });
            if zero_extend {
                if let Some(bits) = self.get_const_u64(a) {
                    self.bind_folded_const(val, bits & bit_mask(int_bits(src)));
                    return;
                }
            }
            let input = if src == Ty::I128 { self.get_i128_pair(a, false).0 } else { self.get_val(a, false) };
            let Some(result) = emit_conversion_lane(&mut self.mfunc, &mut self.next_vflag, plan, src, dst, input) else {
                self.fail_unsupported(op, val, "invalid lane conversion");
                return;
            };
            self.bind_alias(op, val, result, ty);
            if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
                dst_entry.index_uxtw = zero_extend && src == Ty::I32 && dst == Ty::I64;
            } else {
                self.fail(Self::missing_value(val));
            }
            return;
        }
        let source = self.get_val(a, false);
        let Some(from) = direct_vector_kind(src_ty) else {
            self.fail_unsupported(op, val, "invalid conversion source vector");
            return;
        };
        let Some(to) = direct_vector_kind(ty) else {
            self.fail_unsupported(op, val, "invalid conversion result vector");
            return;
        };
        if let (ConversionShape::Mask { from: x, to: y }, ConversionAction::Extend { signed: true, .. }) =
            (plan.shape, plan.action)
        {
            let Some(mask) = resize_mask(&mut self.mfunc, source, ty.lanes(), x, y) else {
                self.fail_unsupported(op, val, "invalid mask dimensions");
                return;
            };
            self.bind_alias(op, val, mask, ty);
            return;
        }
        let Some(result) = self.alloc_res_vreg(val, ty) else {
            self.fail_unsupported(op, val, "invalid vector result");
            return;
        };
        let Some(lane_count) = u8_of(ty.lanes()) else {
            self.fail_unsupported(op, val, "invalid fixed NEON lanes");
            return;
        };
        for lane in 0..lane_count {
            let input = if src == Ty::I128 {
                self.get_i128_pair(a, false).0
            } else {
                let Some(class) = vreg_class_for_ty(src) else {
                    self.fail_unsupported(op, val, "invalid scalar lane");
                    return;
                };
                let tmp = self.mfunc.alloc_vreg(class);
                emit_vec_extract_raw(&mut self.mfunc, tmp, source, from, lane);
                MReg::V(tmp)
            };
            let Some(mut value) = emit_conversion_lane(&mut self.mfunc, &mut self.next_vflag, plan, src, dst, input) else {
                self.fail_unsupported(op, val, "invalid lane conversion");
                return;
            };
            let (insert, elem_size) = match to {
                SplatKind::Int { elem_size } => {
                    if dst == Ty::I1 {
                        value = canonical_mask_lane(&mut self.mfunc, value, elem_size);
                    }
                    (VecAluOp::InsGpr { lane }, elem_size)
                }
                SplatKind::Float { elem_size } => (VecAluOp::InsElem0 { lane }, elem_size),
                SplatKind::Identity128 => {
                    self.fail_unsupported(op, val, "unexpected wide conversion result");
                    return;
                }
            };
            if lane == 0 {
                emit_vec_splat_raw(&mut self.mfunc, result, value, to);
            } else {
                self.mfunc.push_inst(
                    MOp::VecAlu { op: insert, dst: MReg::V(result), rn: value, rm: None, elem_size },
                    MInstFlags::NONE,
                );
            }
        }
    }

    fn lower_i128_alu(&mut self, val: Value, op: Op, a: Value, b: Value) {
        let ar = self.get_i128_pair(a, true);
        let Some(&be) = self.columns.vals.get(b.index()) else {
            self.fail(Self::missing_value(b));
            return;
        };
        let const_k = if let ValPayload::Int { lo, .. } = be.payload { Some(lo & 127) } else { None };
        let br = if matches!(op, Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev)
            || (matches!(op, Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr) && const_k.is_some())
        {
            (MReg::XZR, MReg::XZR)
        } else if be.ty == Ty::I128 {
            self.get_i128_pair(b, true)
        } else {
            (self.get_val(b, true), MReg::XZR)
        };
        let dst = self.alloc_i128_pair(val);
        self.uses_fp |= op == Op::Popcnt;
        if let Err(what) = emit_i128_alu_raw(&mut self.mfunc, &mut self.next_vflag, dst, op, ar, br, const_k) {
            self.fail_unsupported(op, val, what);
        }
    }

    fn bind_folded_const(&mut self, val: Value, bits: u64) {
        let Some(entry) = self.columns.vals.get_mut(val.index()) else {
            self.fail(Self::missing_value(val));
            return;
        };
        entry.payload = ValPayload::Int { lo: bits & bit_mask(int_bits(entry.ty)), hi: 0 };
        self.folded_imms += 1;
    }

    fn fold_binary_consts(&mut self, val: Value, op: Op, a: Value, b: Value) -> bool {
        let (Some(a), Some(b)) = (self.get_const_u64(a), self.get_const_u64(b)) else {
            return false;
        };
        let result = if op == Op::Add { a.wrapping_add(b) }
            else if op == Op::Sub { a.wrapping_sub(b) }
            else if op == Op::Mul { a.wrapping_mul(b) }
            else if op == Op::And { a & b }
            else if op == Op::Or { a | b }
            else if op == Op::Xor { a ^ b }
            else { return false };
        self.bind_folded_const(val, result);
        true
    }

    fn defer_def(&mut self, val: Value, op: Op, recipe: DeferredRecipe) {
        let Some(class) = direct_value_class(self.columns.vals.get(val.index()).map_or(Ty::NONE, |entry| entry.ty)) else {
            self.fail_unsupported(op, val, "invalid deferred register type");
            return;
        };
        let Some(index) = u32_of(self.columns.deferred_defs.len()).filter(|&i| i != NONE_U32) else {
            self.fail(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer, what: "deferred definition index",
            }));
            return;
        };
        let Some(anchor) = u32_of(self.mfunc.ops.len()).filter(|&i| i != NONE_U32).map(MInst) else {
            self.fail(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer, what: "deferred instruction anchor",
            }));
            return;
        };
        with alloc = self.columns.alloc { self.columns.deferred_defs.push(DeferredDef { class, anchor, block: self.cur_mblk, recipe, dst: None }); }
        if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
            dst_entry.payload = ValPayload::Deferred(index);
        } else {
            self.fail(Self::missing_value(val));
        }
    }

    fn deferred_here(&self, val: Value) -> Option<DeferredRecipe> {
        let entry = self.columns.vals.get(val.index())?;
        let ValPayload::Deferred(index) = entry.payload else { return None };
        let def = self.columns.deferred_defs.get(to_idx(index))?;
        (def.block == self.cur_mblk).then_some(def.recipe)
    }

    fn scaled_index(&mut self, val: Value) -> ScaledIndex {
        if let Some(DeferredRecipe::Shift(idx)) = self.deferred_here(val) {
            return idx;
        }
        let uxtw = self.columns.vals.get(val.index()).is_some_and(|entry| entry.index_uxtw);
        ScaledIndex { reg: self.get_val(val, false), shift: 0, uxtw }
    }

    fn memory_addr(
        &mut self,
        ptr: Value,
        off: i64,
        size: MemSize,
    ) -> (AddrMode, Option<(SlotId, i64)>) {
        let folded = match self.deferred_here(ptr) {
            Some(DeferredRecipe::Address(AddressRecipe::Slot { slot, disp })) => {
                disp.checked_add(off).map(|total| (AddrMode::BaseOff { base: MReg::SP, off: 0 }, Some((slot, total))))
            }
            Some(DeferredRecipe::Address(AddressRecipe::BaseDisp { base, disp })) => {
                disp.checked_add(off).and_then(|total| fits_base_off_checked(total, size))
                    .map(|off| (AddrMode::BaseOff { base, off }, None))
            }
            Some(DeferredRecipe::Address(AddressRecipe::BaseIdx { base, idx }))
                if off == 0 && (idx.shift == 0 || idx.shift == size.scale_shift()) =>
            {
                let addr = if idx.uxtw {
                    AddrMode::UxtwIdx { base, idx: idx.reg, shift: idx.shift }
                } else {
                    AddrMode::ScaledIdx { base, idx: idx.reg, shift: idx.shift }
                };
                Some((addr, None))
            }
            Some(DeferredRecipe::Address(AddressRecipe::BaseIdx { .. }) | DeferredRecipe::Shift(_)) | None => None,
        };
        if let Some(addr) = folded {
            self.folded_addrs += 1;
            return addr;
        }
        let base = self.get_val(ptr, false);
        (emit_addr_base_off_raw(&mut self.mfunc, base, off, size), None)
    }

    fn get_val(&mut self, val: Value, allow_xzr: bool) -> MReg {
        let entry = self.columns.vals.get(val.index()).copied().unwrap_or(ValEntry::empty(Ty::NONE));
        if entry.vreg != NONE_U32 {
            return MReg::V(VReg(entry.vreg));
        }
        if entry.ty == Ty::I128 {
            let pair = self.get_i128_pair(val, true);
            let dst = self.mfunc.alloc_vreg(VRegClass::Vec128);
            self.uses_fp = true;
            super::misel::emit_i128_pack_raw(&mut self.mfunc, dst, pair);
            return MReg::V(dst);
        }
        if let ValPayload::Deferred(index) = entry.payload {
            let Some(def) = self.columns.deferred_defs.get_mut(to_idx(index)) else {
                self.fail(DirectIselError::Tier(TierError::Refused {
                    tier: TierName::Optimizer, inst: Some(val.0), what: "missing deferred definition",
                }));
                return MReg::XZR;
            };
            let dst = self.mfunc.alloc_vreg(def.class);
            self.uses_fp |= def.class.is_fp_or_vec();
            def.dst = Some(dst);
            if let Some(slot) = self.columns.vals.get_mut(val.index()) {
                slot.vreg = dst.0;
            } else {
                self.fail(Self::missing_value(val));
            }
            return MReg::V(dst);
        }
        if let ValPayload::Int { lo, .. } = entry.payload {
            if allow_xzr && lo == 0 {
                return MReg::XZR;
            }
            let wide = int_bits(entry.ty) == 64;
            return MReg::V(emit_materialize_int_const(&mut self.mfunc, lo, wide));
        }
        if let ValPayload::Fp(bits) = entry.payload {
            self.uses_fp = true;
            return MReg::V(emit_materialize_fp_const(
                &mut self.mfunc,
                bits,
                entry.ty == Ty::F64,
            ));
        }
        // Uninit has an arbitrary but stable zero representation.
        if direct_value_class(entry.ty) == Some(VRegClass::Vec128) {
            self.uses_fp = true;
            MReg::V(materialize_vec16_bytes_raw(&mut self.mfunc, [0; 16]))
        } else if is_scalar_fp(entry.ty) {
            self.uses_fp = true;
            MReg::V(emit_materialize_fp_const(&mut self.mfunc, 0, entry.ty == Ty::F64))
        } else {
            let wide = int_bits(entry.ty) == 64;
            MReg::V(emit_materialize_int_const(&mut self.mfunc, 0, wide))
        }
    }

    const COPY_LIMIT: DirectIselError = DirectIselError::Tier(TierError::TooLarge {
        tier: TierName::Optimizer, what: "parallel copy table or group too large",
    });

    fn flush_entry_params(&mut self) {
        if !self.entry_params_pending {
            return;
        }
        self.entry_params_pending = false;
        if !self.columns.entry_reg_copies.is_empty()
            && self.mfunc.try_push_parallel_copy(&self.columns.entry_reg_copies, MInstFlags::NONE).is_none()
        {
            self.fail(Self::COPY_LIMIT);
            return;
        }
        for &(dst_v, raw_v, bits) in self.columns.entry_post_narrow.iter() {
            if bits == 32 {
                self.mfunc.push_inst(
                    MOp::Mov { dst: MReg::V(dst_v), src: MReg::V(raw_v), wide: false },
                    MInstFlags::NONE,
                );
            } else {
                emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst_v), MReg::V(raw_v), bits);
            }
        }
        for &(dst_v, caller_off, size, bits) in self.columns.entry_stack_loads.iter() {
            with alloc = self.columns.alloc { self.columns.incoming_stack_params.push(IncomingStackParam { caller_off, size }); }
            let needs_mask = !size.is_fp_or_vec() && bits < 64 && (bits < 32 || size == MemSize::X64);
            let short_vector = size == MemSize::D64 && self.mfunc.vreg_class().get(to_idx(dst_v.0)) == Some(&VRegClass::Vec128);
            let load_dst = if needs_mask {
                self.mfunc.alloc_vreg(VRegClass::Gpr32)
            } else if short_vector {
                self.mfunc.alloc_vreg(VRegClass::Fp64)
            } else {
                dst_v
            };
            self.mfunc.push_inst(
                MOp::Ldr {
                    dst: MReg::V(load_dst),
                    addr: AddrMode::BaseOff { base: MReg::SP, off: 0 },
                    size,
                    signed: false,
                },
                MInstFlags::MEM_READ.union(MInstFlags::PINNED),
            );
            if short_vector {
                emit_vec_extract_raw(&mut self.mfunc, dst_v, MReg::V(load_dst), SplatKind::Float { elem_size: 3 }, 0);
            } else if needs_mask {
                if bits == 32 {
                    self.mfunc.push_inst(
                        MOp::Mov { dst: MReg::V(dst_v), src: MReg::V(load_dst), wide: false },
                        MInstFlags::NONE,
                    );
                } else {
                    emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst_v), MReg::V(load_dst), bits);
                }
            }
        }
        self.columns.entry_reg_copies.clear();
        self.columns.entry_post_narrow.clear();
        self.columns.entry_stack_loads.clear();
    }

    fn split_fallthrough(&mut self) {
        self.mfunc.end_block(self.cur_mblk);
        let cont = self.mfunc.new_block(false);
        self.mfunc.begin_block(cont);
        self.cur_mblk = cont;
    }

    fn get_div_zero_trap(&mut self) -> MBlock {
        if let Some(blk) = self.div_zero_trap {
            return blk;
        }
        let blk = self.mfunc.new_block(false);
        self.div_zero_trap = Some(blk);
        blk
    }

    fn get_div_ovf_trap(&mut self) -> MBlock {
        if let Some(blk) = self.div_ovf_trap {
            return blk;
        }
        let blk = self.mfunc.new_block(false);
        self.div_ovf_trap = Some(blk);
        blk
    }

    /// Ensures block `target` has pre-allocated parameter `VReg`s matching `arg_vals`, and collects
    /// `(param_vreg, arg_mreg)` pairs into `out_pairs`.
    fn collect_edge_copies(
        &mut self,
        target: Block,
        arg_words: &[u32],
        op: Op,
        inst: Value,
        out_pairs: &mut cap::Vec<(MReg, MReg)>,
    ) -> bool {
        out_pairs.clear();
        if arg_words.is_empty() {
            return true;
        }
        let b_idx = target.index();
        for (ordinal, &source) in arg_words.iter().enumerate() {
            if source >= inst.0 {
                self.fail_unsupported(op, inst, "forward block argument in direct selection");
                return false;
            }
            if self.columns.vals.get(to_idx(source)).is_some_and(|e| e.ty.is_ptr()) {
                self.slot_flow.edge(
                    self.cur_mblk.0, source, target.0, u32_of(ordinal).unwrap_or(NONE_U32),
                );
            }
        }
        let Some(&(mut start, mut len)) = self.columns.block_param_ranges.get(b_idx) else {
            self.fail_unsupported(op, inst, "edge target block out of bounds");
            return false;
        };
        if len == 0 {
            start = u32_of(self.columns.param_vregs.len()).unwrap_or(u32::MAX);
            for &w in arg_words {
                let ty = self.columns.vals.get(Value(w).index()).map_or(Ty::NONE, |e| e.ty);
                if ty == Ty::I128 {
                    let lo = self.mfunc.alloc_vreg(VRegClass::Gpr64);
                    let hi = self.mfunc.alloc_vreg(VRegClass::Gpr64);
                    with alloc = self.columns.alloc { self.columns.param_vregs.push((lo, Some(hi))); }
                    continue;
                }
                let Some(cls) = direct_value_class(ty) else {
                    self.fail_unsupported(op, inst, "unsupported block-argument type");
                    return false;
                };
                if cls.is_fp_or_vec() {
                    self.uses_fp = true;
                }
                let v = self.mfunc.alloc_vreg(cls);
                with alloc = self.columns.alloc { self.columns.param_vregs.push((v, None)); }
            }
            len = u32_of(arg_words.len()).unwrap_or(0);
            if let Some(slot) = self.columns.block_param_ranges.get_mut(b_idx) {
                *slot = (start, len);
            }
        } else if to_idx(len) != arg_words.len() {
            self.fail_unsupported(op, inst, "mismatched block-argument count");
            return false;
        }
        for (k, &w) in arg_words.iter().enumerate() {
            let Some(&(lo, hi)) = self.columns.param_vregs.get(to_idx(start) + k) else {
                self.fail_unsupported(op, inst, "missing parameter registers");
                return false;
            };
            if let Some(hi) = hi {
                if self.columns.vals.get(Value(w).index()).map_or(Ty::NONE, |entry| entry.ty) != Ty::I128 {
                    self.fail_unsupported(op, inst, "mismatched wide block-argument type");
                    return false;
                }
                let src = self.get_i128_pair(Value(w), true);
                with alloc = self.columns.alloc {
                    out_pairs.push((MReg::V(lo), src.0));
                    out_pairs.push((MReg::V(hi), src.1));
                }
            } else {
                if self.columns.vals.get(Value(w).index()).map_or(Ty::NONE, |entry| entry.ty) == Ty::I128 {
                    self.fail_unsupported(op, inst, "mismatched scalar block-argument type");
                    return false;
                }
                let src = self.get_val(Value(w), false);
                with alloc = self.columns.alloc { out_pairs.push((MReg::V(lo), src)); }
            }
        }
        // An i128 edge argument takes two pairs in a single parallel copy.
        if u16::try_from(out_pairs.len()).is_err() {
            self.fail(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer,
                what: "direct isel edge copy exceeds u16 pairs",
            }));
            return false;
        }
        true
    }

    fn queue_edge_split(&mut self, target: MBlock, pairs: &[(MReg, MReg)]) -> MBlock {
        let split_blk = self.mfunc.new_block(false);
        with alloc = self.columns.alloc { self.columns.deferred_split_pairs.extend_from_slice(pairs); }
        let pairs_end = self.columns.deferred_split_pairs.len();
        with alloc = self.columns.alloc { self.columns.deferred_splits.push(DeferredSplit { split_blk, target, pairs_end }); }
        split_blk
    }

    fn place_data_row(
        &mut self,
        root_row: u32,
        inst: Value,
        tables: &LirTablesView<'_>,
    ) -> Result<u32, DirectIselError> {
        if self.columns.data_relro_off.len() < tables.datas.len() {
            with alloc = self.columns.alloc { self.columns.data_relro_off.resize(tables.datas.len(), None); }
        }
        super::lir_helpers::place_data_rows(
            root_row,
            tables,
            self.names,
            &mut self.columns.data_relro_off,
            super::lir_helpers::DataOutput::Direct(&mut self.relro, &mut self.targets),
            inst.index(),
            self.columns.alloc,
        ).map_err(|err| match err {
            super::lir_helpers::DataError::Unsupported(what) => {
                DirectIselError::UnsupportedOp { op: Op::DataAddr, inst: inst.0, what }
            }
            super::lir_helpers::DataError::Tier(err) => DirectIselError::Tier(err),
        })
    }

    fn lower_div_rem_direct(&mut self, val: Value, op: Op, flags: Flags, a: Value, b: Value, res_ty: Ty) {
        let bits = int_bits(res_ty);
        let wide = bits == 64;
        let cls = if wide { VRegClass::Gpr64 } else { VRegClass::Gpr32 };
        let signed = matches!(op, Op::Sdiv | Op::Srem);
        let is_rem = matches!(op, Op::Urem | Op::Srem);
        let a_raw = self.get_val(a, false);
        let b_raw = self.get_val(b, false);
        let (ar, br) = if signed && bits < 32 {
            (
                emit_sign_extend_raw(&mut self.mfunc, a_raw, bits, false),
                emit_sign_extend_raw(&mut self.mfunc, b_raw, bits, false),
            )
        } else {
            (a_raw, b_raw)
        };
        if !flags.contains(Flags::NONZERO) {
            let trap_blk = self.get_div_zero_trap();
            self.mfunc.push_inst(MOp::Cbz { rt: br, target: trap_blk, wide }, MInstFlags::TERMINATOR);
            self.split_fallthrough();
        }
        if op == Op::Sdiv && !flags.contains(Flags::NSW) {
            let trap_blk = self.get_div_ovf_trap();
            let b_plus_1 = self.mfunc.alloc_vreg(cls);
            self.mfunc.push_inst(
                MOp::AddImm {
                    dst: MReg::V(b_plus_1),
                    rn: br,
                    imm12: 1,
                    shift12: false,
                    wide,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            let min_val: u64 = if bits == 64 {
                1u64 << 63
            } else {
                let min_narrow = 1u64 << (bits - 1);
                sign_extend_u64(min_narrow, bits).cast_unsigned() & 0xffff_ffff
            };
            let min_v = emit_materialize_int_const(&mut self.mfunc, min_val, wide);
            let (_, vf1) = self.push_flag_writer(
                MOp::CmpImm { rn: MReg::V(b_plus_1), imm12: 0, shift12: false, wide },
                MInstFlags::NONE,
            );
            let (ccmp, vf2) = self.push_flag_writer(
                MOp::CcmpReg { rn: ar, rm: MReg::V(min_v), nzcv: 0, cond: MCond::Eq, wide },
                MInstFlags::NONE,
            );
            self.mfunc.set_vflag_use(ccmp, vf1);
            let br_ovf = self.mfunc.push_inst(
                MOp::BCond { cond: MCond::Eq, target: trap_blk },
                MInstFlags::TERMINATOR,
            );
            self.mfunc.set_vflag_use(br_ovf, vf2);
            self.split_fallthrough();
        }
        let needs_mask = bits < 32 && signed;
        let Some(dst) = self.alloc_res_vreg(val, res_ty) else {
            self.fail_unsupported(op, val, "invalid scalar result");
            return;
        };
        let quot = if !is_rem && !needs_mask { dst } else { self.mfunc.alloc_vreg(cls) };
        let div_op = if signed {
            MOp::Sdiv { dst: MReg::V(quot), rn: ar, rm: br, wide }
        } else {
            MOp::Udiv { dst: MReg::V(quot), rn: ar, rm: br, wide }
        };
        self.mfunc.push_inst(div_op, MInstFlags::NONE);
        let raw = if is_rem {
            let rem = if !needs_mask { dst } else { self.mfunc.alloc_vreg(cls) };
            self.mfunc.push_inst(
                MOp::Msub { dst: MReg::V(rem), rn: MReg::V(quot), rm: br, ra: ar, wide },
                MInstFlags::NONE,
            );
            rem
        } else {
            quot
        };
        if needs_mask {
            emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst), MReg::V(raw), bits);
        }
    }

    /// Only the resolver can distinguish a compiler runtime call from an opaque
    /// LIR reference. The caller has already checked the non-variadic C ABI.
    fn lower_small_powi(
        &mut self,
        val: Value,
        place: u32,
        sig: Sig<'_>,
        args: &[u32],
        ty: Ty,
    ) -> Option<()> {
        use blaze_lir::simplify::rules::{expand_small_powi, small_powi_exponent};

        let ([base, power], [ret], &[x, k]) = (sig.params, sig.rets, args) else {
            return None;
        };
        if !is_scalar_fp(ty) || Ty(base.ty) != ty || Ty(power.ty) != Ty::I32 || Ty(ret.ty) != ty
            || [base, power, ret].iter().any(|p| ParamKind::from_byte(p.kind) != Some(ParamKind::Value))
        {
            return None;
        }
        let bits = trunc_u32(self.get_const_u64(Value(k))?);
        let blaze_tier::Named::C(name) = self.names.name(Outside::Func(place))? else {
            return None;
        };
        if !matches!(name, "__powisf2" | "__powidf2") {
            return None;
        }
        let exponent = small_powi_exponent(name.as_bytes(), ty, bits)?;
        let class = vreg_class_for_ty(ty)?;
        let double = ty == Ty::F64;
        self.uses_fp = true;
        let one_bits = if double { 1.0f64.to_bits() } else { u64::from(1.0f32.to_bits()) };
        if exponent == 0 {
            let result = self.columns.vals.get_mut(val.index())?;
            result.payload = ValPayload::Fp(one_bits);
            return Some(());
        }
        let x = self.get_val(Value(x), false);
        let one = if exponent < 0 {
            MReg::V(emit_materialize_fp_const(&mut self.mfunc, one_bits, double))
        } else {
            x
        };
        let result = expand_small_powi::<Result<MReg, &'static str>>(exponent, Ok(x), Ok(one), |op, rn, rm| {
            let (rn, rm) = (rn?, rm?);
            let op = if op == Op::Fmul {
                FpAluOp::Mul
            } else if op == Op::Fdiv {
                FpAluOp::Div
            } else {
                return Err("unexpected operation in integer power expansion");
            };
            let dst = MReg::V(self.mfunc.alloc_vreg(class));
            self.mfunc.push_inst(
                MOp::FpAlu { op, dst, rn, rm: Some(rm), ra: None, double },
                MInstFlags::NONE,
            );
            Ok(dst)
        });
        match result {
            Ok(reg) => self.bind_alias(Op::Call, val, reg, ty),
            Err(what) => self.fail_unsupported(Op::Call, val, what),
        }
        Some(())
    }

    // LIR keeps narrow integers zero-extended internally, even for signed ABI lanes.
    fn outgoing_value(&mut self, val: Value, param: &ParamRec) -> MReg {
        let ty = Ty(param.ty);
        let src = self.get_val(val, is_scalar_int_or_ptr(ty));
        emit_abi_value_raw(&mut self.mfunc, src, param)
    }

    fn lower_call_direct(
        &mut self,
        val: Value,
        op: Op,
        is_indirect: bool,
        callee_word: u32,
        sig_id: SigId,
        arg_words: &[u32],
        res_ty: Ty,
        tables: &LirTablesView<'_>,
    ) {
        if tables.sigs.get(sig_id.index()).is_none() {
            self.fail_unsupported(op, val, "call signature out of bounds");
            return;
        }
        let sig = tables.sig(sig_id);
        let tail = matches!(op, Op::TailCall | Op::TailCallIndirect);
        if tail && self.opts.preserve_all_cold {
            self.fail_unsupported(op, val, "C tail call from a preserve-all function");
            return;
        }
        let layout = match plan_direct_call(sig, tail, tables, Some(self.opts.machine.os)) {
            Ok(layout) => layout,
            Err(what) => {
                self.fail_unsupported(op, val, what);
                return;
            }
        };
        if arg_words.len() != sig.params.len() || arg_words.iter().zip(sig.params)
            .any(|(&arg, param)| self.columns.vals.get(to_idx(arg)).map_or(true, |entry| entry.ty != Ty(param.ty)))
        {
            self.fail_unsupported(op, val, "variadic or mismatched call arguments");
            return;
        }

        let direct_target = if !is_indirect {
            let Some(ref_rec) = tables.refs.get(RefId(callee_word).index()) else {
                self.fail_unsupported(op, val, "call target ref out of bounds");
                return;
            };
            if RefKind::from_word(ref_rec.kind) != Some(RefKind::Func) {
                self.fail_unsupported(op, val, "call target is not RefKind::Func");
                return;
            }
            if !tail && self.lower_small_powi(val, ref_rec.place, sig, arg_words, res_ty).is_some() {
                return;
            }
            match self.targets.intern_outside_func(ref_rec.place, self.names) {
                Ok(t) => Some(t),
                Err(e) => {
                    self.fail(DirectIselError::Tier(e));
                    return;
                }
            }
        } else {
            None
        };
        let indirect_reg = if is_indirect {
            if self.columns.vals.get(to_idx(callee_word)).map_or(true, |entry| entry.ty != Ty::PTR) {
                self.fail_unsupported(op, val, "missing or non-pointer indirect call target");
                return;
            }
            Some(self.get_val(Value(callee_word), false))
        } else {
            None
        };

        let Some(base) = layout.stack.aligned16() else {
            self.fail_unsupported(op, val, "call argument placement overflow");
            return;
        };
        let Some(end) = base.checked_add(layout.byval_bytes.unwrap_or(0)).and_then(|end| align_up_u32(end, 16)) else {
            self.fail_unsupported(op, val, "outgoing byval area overflow");
            return;
        };
        self.max_outgoing_args = self.max_outgoing_args.max(end);
        let alloc = self.columns.alloc;
        let mut byval_ptrs = LinearGuard::new(cap::Vec::<MReg>::new(), |v| v.drop_with(alloc));
        if layout.byval_bytes.is_some() {
            // Copies can call memcpy. Complete them before writing stack arguments or arg registers.
            let mut walk = AbiWalk::new(self.opts.machine.os, false);
            for (&arg, param) in arg_words.iter().zip(sig.params) {
                let plan = match walk.next_param(param, tables.param_facts) {
                    Ok(plan) => plan,
                    Err(err) => {
                        self.fail_unsupported(op, val, err.why());
                        return;
                    }
                };
                let ArgumentPlan::Byval { spec, offset, .. } = plan else {
                    continue;
                };
                // The complete area was checked above, including alignment padding.
                let off = base + offset;
                let dst = MReg::V(self.mfunc.alloc_vreg(VRegClass::Gpr64));
                emit_sp_plus_off_raw(&mut self.mfunc, dst, off);
                let src = self.get_val(Value(arg), false);
                let len = u64::from(spec.size);
                if len <= INLINE_BULK_MAX {
                    self.uses_fp |= len >= 16;
                    emit_const_memcpy_inline_raw(&mut self.mfunc, dst, src, len);
                } else {
                    let len = MReg::V(emit_materialize_int_const(&mut self.mfunc, len, true));
                    let proof = match Flags::NONE.bulk_access() {
                        BulkAccess::Plain(proof) => proof,
                        BulkAccess::Volatile => {
                            self.fail_unsupported(op, val, "volatile bulk memory operation");
                            return;
                        }
                    };
                    if !self.emit_c_bulk_call_regs(proof, "memcpy", dst, src, len) {
                        return;
                    }
                }
                with alloc = alloc { byval_ptrs.push(dst); }
            }
        }
        let mut walk = AbiWalk::new(self.opts.machine.os, false);
        let mut copies = byval_ptrs.iter().copied();
        let mut arg_pairs = LinearGuard::new(cap::Vec::<(MReg, MReg)>::new(), |v| v.drop_with(alloc));
        for (&arg_w, param) in arg_words.iter().zip(sig.params.iter()) {
            let plan = match walk.next_param(param, tables.param_facts) {
                Ok(plan) => plan,
                Err(err) => {
                    self.fail_unsupported(op, val, err.why());
                    return;
                }
            };
            let arg_val = Value(arg_w);
            let byval = if matches!(plan, ArgumentPlan::Byval { .. }) {
                let Some(ptr) = copies.next() else {
                    self.fail_unsupported(op, val, "missing byval copy");
                    return;
                };
                Some(ptr)
            } else {
                None
            };
            let loc = plan.loc();
            match loc {
                AbiLoc::Gpr(r) => {
                    let sr = byval.unwrap_or_else(|| self.outgoing_value(arg_val, param));
                    with alloc = alloc { arg_pairs.push((MReg::gpr(r), sr)); }
                }
                AbiLoc::Fp(v) => {
                    self.uses_fp = true;
                    let sr = self.get_val(arg_val, false);
                    with alloc = alloc { arg_pairs.push((MReg::vec(v), sr)); }
                }
                AbiLoc::Stack { off, access } => {
                    let Some(size) = mem_size_for_ty(access) else {
                        self.fail_unsupported(op, val, "invalid ABI stack access width");
                        return;
                    };
                    if size.is_fp_or_vec() {
                        self.uses_fp = true;
                    }
                    let sr = byval.unwrap_or_else(|| self.outgoing_value(arg_val, param));
                    let sr = if size == MemSize::D64 && Ty(param.ty).is_vector() {
                        let tmp = self.mfunc.alloc_vreg(VRegClass::Fp64);
                        emit_vec_extract_raw(&mut self.mfunc, tmp, sr, SplatKind::Float { elem_size: 3 }, 0);
                        MReg::V(tmp)
                    } else {
                        sr
                    };
                    let addr = emit_addr_sp_off_raw(&mut self.mfunc, off, size);
                    self.mfunc.push_inst(MOp::Str { src: sr, addr, size }, MInstFlags::MEM_WRITE);
                }
                AbiLoc::GprPair(r0, r1) => {
                    let (lo, hi) = self.get_i128_pair(arg_val, true);
                    with alloc = alloc {
                        arg_pairs.push((MReg::gpr(r0), lo));
                        arg_pairs.push((MReg::gpr(r1), hi));
                    }
                }
                AbiLoc::Stack128 { off } => {
                    let (lo, hi) = self.get_i128_pair(arg_val, true);
                    for (src, offset) in [(lo, off), (hi, off + 8)] {
                        let size = MemSize::X64;
                        let addr = emit_addr_sp_off_raw(&mut self.mfunc, offset, size);
                        self.mfunc.push_inst(MOp::Str { src, addr, size }, MInstFlags::MEM_WRITE);
                    }
                }
            }
        }
        if tail {
            if let Some(target) = indirect_reg {
                with alloc = alloc { arg_pairs.push((MReg::p(PReg::X9), target)); }
            }
            if !arg_pairs.is_empty()
                && self.mfunc.try_push_parallel_copy(&arg_pairs, MInstFlags::NONE).is_none()
            {
                self.fail(Self::COPY_LIMIT);
                return;
            }
            let clob = if direct_target.is_some() {
                lookup_lir_call_clobbers(self.opts.call_clobbers, val.0)
            } else {
                CallClobbers::C_ABI_ARM64
            };
            emit_tail_call_site_raw(&mut self.mfunc, self.opts.call_mode, direct_target, clob);
            return;
        }
        if !arg_pairs.is_empty()
            && self.mfunc.try_push_parallel_copy(&arg_pairs, MInstFlags::NONE).is_none()
        {
            self.fail(Self::COPY_LIMIT);
            return;
        }

        self.has_calls = true;
        if let Some(target_id) = direct_target {
            let clob = lookup_lir_call_clobbers(self.opts.call_clobbers, val.0);
            emit_direct_call_site_raw(&mut self.mfunc, self.opts.call_mode, target_id, clob);
        } else if let Some(callee_reg) = indirect_reg {
            let blr = self.mfunc.push_inst(
                MOp::Blr { target: callee_reg },
                MInstFlags::CALL.union(MInstFlags::PINNED),
            );
            self.mfunc.attach_note(
                blr,
                MNoteKind::CallClobbers { mask: CallClobbers::C_ABI_ARM64.clobbered.0 },
            );
        }

        // Capture return value(s) from `X0..X7` / `V0..V7`.
        if sig.rets.is_empty() || res_ty == Ty::NONE {
            return;
        }
        if let [ret] = sig.rets {
            let rty = Ty(ret.ty);
            if rty == Ty::I128 {
                let (lo, hi) = self.alloc_i128_pair(val);
                if self.mfunc.try_push_parallel_copy(
                    &[(MReg::V(lo), MReg::gpr(0)), (MReg::V(hi), MReg::gpr(1))],
                    MInstFlags::NONE,
                ).is_none() {
                    self.fail(Self::COPY_LIMIT);
                }
                return;
            }
            let Some(dst) = self.alloc_res_vreg(val, rty) else {
                self.fail_unsupported(op, val, "unsupported call return type");
                return;
            };
            if rty.is_vector() {
                if self.mfunc.try_push_parallel_copy(&[(MReg::V(dst), MReg::vec(0))], MInstFlags::NONE).is_none() {
                    self.fail(Self::COPY_LIMIT);
                }
            } else if is_scalar_fp(rty) {
                self.uses_fp = true;
                self.mfunc.push_inst(
                    MOp::FpAlu {
                        op: FpAluOp::Mov,
                        dst: MReg::V(dst),
                        rn: MReg::vec(0),
                        rm: None,
                        ra: None,
                        double: rty == Ty::F64,
                    },
                    MInstFlags::NONE,
                );
            } else {
                let bits = int_bits(rty);
                if bits == 64 {
                    self.mfunc.push_inst(MOp::Mov { dst: MReg::V(dst), src: MReg::gpr(0), wide: true }, MInstFlags::NONE);
                } else if bits == 32 {
                    self.mfunc.push_inst(MOp::Mov { dst: MReg::V(dst), src: MReg::gpr(0), wide: false }, MInstFlags::NONE);
                } else {
                    emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst), MReg::gpr(0), bits);
                }
            }
        } else {
            // Compound multi-return (`Op::Project` reads individual members).
            self.bind_call_returns(val);
            let mut gr: u8 = 0;
            let mut fr: u8 = 0;
            let mut ret_copies = LinearGuard::new(cap::Vec::<(MReg, MReg)>::new(), |v| v.drop_with(alloc));
            let mut narrow_rets = LinearGuard::new(cap::Vec::<(VReg, VReg, u32)>::new(), |v| v.drop_with(alloc));
            for r in sig.rets {
                let rty = Ty(r.ty);
                let Some(cls) = direct_value_class(rty) else {
                    self.fail_unsupported(op, val, "unsupported multi-return member type");
                    return;
                };
                let dst = self.mfunc.alloc_vreg(cls);
                with alloc = self.columns.alloc { self.columns.call_ret_vregs.push(dst); }
                if cls.is_fp_or_vec() {
                    self.uses_fp = true;
                    if fr >= 8 {
                        self.fail_unsupported(op, val, "too many FP return registers");
                        return;
                    }
                    with alloc = alloc { ret_copies.push((MReg::V(dst), MReg::vec(fr))); }
                    fr += 1;
                } else {
                    if gr >= 8 {
                        self.fail_unsupported(op, val, "too many GPR return registers");
                        return;
                    }
                    let bits = int_bits(rty);
                    if bits == 64 {
                        with alloc = alloc { ret_copies.push((MReg::V(dst), MReg::gpr(gr))); }
                    } else {
                        let raw = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                        with alloc = alloc {
                            ret_copies.push((MReg::V(raw), MReg::gpr(gr)));
                            narrow_rets.push((dst, raw, bits));
                        }
                    }
                    gr += 1;
                }
            }
            if !ret_copies.is_empty()
                && self.mfunc.try_push_parallel_copy(&ret_copies, MInstFlags::NONE).is_none()
            {
                self.fail(Self::COPY_LIMIT);
                return;
            }
            for &(dst, raw, bits) in narrow_rets.iter() {
                if bits == 32 {
                    self.mfunc.push_inst(MOp::Mov { dst: MReg::V(dst), src: MReg::V(raw), wide: false }, MInstFlags::NONE);
                } else {
                    emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst), MReg::V(raw), bits);
                }
            }
        }
    }

    fn emit_c_bulk_call_direct(
        &mut self, proof: NonvolatileBulk, name: &str, a0: Value, a1: Value, a2: Value,
    ) -> bool {
        let r0 = self.get_val(a0, true);
        let r1 = self.get_val(a1, true);
        let r2 = self.get_val(a2, true);
        self.emit_c_bulk_call_regs(proof, name, r0, r1, r2)
    }

    fn emit_c_bulk_call_regs(
        &mut self, _proof: NonvolatileBulk, name: &str, r0: MReg, r1: MReg, r2: MReg,
    ) -> bool {
        let target_id = match self.targets.intern_c_name(name) {
            Ok(t) => t,
            Err(e) => {
                self.fail(DirectIselError::Tier(e));
                return false;
            }
        };
        let pairs = [
            (MReg::p(PReg::X0), r0),
            (MReg::p(PReg::X1), r1),
            (MReg::p(PReg::X2), r2),
        ];
        if self.mfunc.try_push_parallel_copy(&pairs, MInstFlags::NONE).is_none() {
            self.fail(Self::COPY_LIMIT);
            return false;
        }
        self.has_calls = true;
        emit_direct_call_site_raw(&mut self.mfunc, self.opts.call_mode, target_id, CallClobbers::C_ABI_ARM64);
        true
    }

    fn bind_call_returns(&mut self, val: Value) {
        let Some(base) = u32_of(self.columns.call_ret_vregs.len()).filter(|&n| n != NONE_U32) else {
            self.fail(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer, what: "call return offset",
            }));
            return;
        };
        if let Some(slot) = self.columns.vals.get_mut(val.index()) {
            slot.payload = ValPayload::CallReturns(base);
        } else {
            self.fail(Self::missing_value(val));
        }
    }

    fn alloc_pair_results(&mut self, val: Value, v0_cls: VRegClass, v1_cls: VRegClass) -> (VReg, VReg) {
        self.bind_call_returns(val);
        let v0 = self.mfunc.alloc_vreg(v0_cls);
        let v1 = self.mfunc.alloc_vreg(v1_cls);
        with alloc = self.columns.alloc {
            self.columns.call_ret_vregs.push(v0);
            self.columns.call_ret_vregs.push(v1);
        }
        (v0, v1)
    }

    /// Resolve recipes in machine order so every escaped value is defined at its original anchor.
    fn resolve_deferred_defs(&mut self) -> Result<u32, DirectIselError> {
        if self.columns.deferred_defs.iter().all(|fix| fix.dst.is_none())
            && self.columns.slot_mem_fixups.iter().all(|fix| {
                self.stack_recipe_off(fix.slot, fix.disp).is_ok_and(|off| fits_base_off_checked(off, fix.size).is_some())
            })
        {
            for fix in self.columns.slot_mem_fixups.iter() {
                let off = self.stack_recipe_off(fix.slot, fix.disp)?;
                let off = fits_base_off_checked(off, fix.size).ok_or(DirectIselError::Tier(TierError::TooLarge {
                    tier: TierName::Optimizer, what: "stack memory displacement",
                }))?;
                let addr = AddrMode::BaseOff { base: MReg::SP, off };
                Self::patch_mem_addr(self.mfunc.ops.get_mut(to_idx(fix.inst.0)), addr, fix.inst)?;
            }
            return u32_of(self.columns.slot_mem_fixups.len()).ok_or(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer, what: "stack memory fixup count",
            }));
        }
        let extra_insts = self.columns
            .deferred_defs
            .len()
            .saturating_mul(4)
            .saturating_add(self.columns.slot_mem_fixups.len().saturating_mul(4));
        let mut rebuilt = MFunc::with_rebuild_capacity(&self.mfunc, true, extra_insts, 0, self.columns.alloc);
        rebuilt.copy_metadata_from(&self.mfunc);
        for &align in self.mfunc.block_align16.iter() {
            rebuilt.new_block(align);
        }
        let mut defs = self.columns.deferred_defs.iter().peekable();
        let mut accesses = self.columns.slot_mem_fixups.iter().peekable();
        let mut patched = 0;
        for &blk in self.mfunc.block_order.iter() {
            rebuilt.begin_block(blk);
            for i in self.mfunc.block_inst_range(blk) {
                let mi = u32_of(i).filter(|&id| id != NONE_U32).ok_or(DirectIselError::Tier(TierError::TooLarge {
                    tier: TierName::Optimizer, what: "deferred instruction index",
                }))?;
                // Unreachable blocks leave gaps in the original instruction numbering.
                while defs.peek().is_some_and(|fix| fix.anchor.0 < mi) {
                    defs.next();
                }
                while accesses.peek().is_some_and(|fix| fix.inst.0 < mi) {
                    accesses.next();
                }
                while let Some(fix) = defs.next_if(|fix| fix.anchor.0 == mi) {
                    if let Some(dst) = fix.dst.filter(|_| fix.block == blk) {
                        let dst_reg = MReg::V(dst);
                        match fix.recipe {
                            DeferredRecipe::Address(AddressRecipe::Slot { slot, disp }) => {
                                let off = self.stack_recipe_off(slot, disp)?;
                                emit_ptr_add_const_raw(&mut rebuilt, dst_reg, MReg::SP, off);
                                patched += 1;
                            }
                            DeferredRecipe::Address(AddressRecipe::BaseDisp { base, disp }) => {
                                emit_ptr_add_const_raw(&mut rebuilt, dst_reg, base, disp);
                            }
                            DeferredRecipe::Address(AddressRecipe::BaseIdx { base, idx }) => {
                                rebuilt.push_inst(
                                    MOp::AddReg {
                                        dst: dst_reg,
                                        rn: base,
                                        rm: idx.reg,
                                        shift: (idx.shift != 0).then_some(MShift::Lsl(idx.shift)),
                                        wide: true,
                                        sets_flags: false,
                                    },
                                    MInstFlags::NONE,
                                );
                            }
                            DeferredRecipe::Shift(idx) => {
                                emit_scalar_shift_const_raw(&mut rebuilt, dst, Op::Shl, idx.reg, u32::from(idx.shift), 64);
                            }
                        }
                    }
                }
                let missing = DirectIselError::Tier(TierError::Refused {
                    tier: TierName::Optimizer, inst: Some(mi), what: "missing machine instruction column",
                });
                let mut op = *self.mfunc.ops.get(i).ok_or(missing)?;
                if let Some(fix) = accesses.next_if(|fix| fix.inst.0 == mi) {
                    let off = self.stack_recipe_off(fix.slot, fix.disp)?;
                    let addr = emit_addr_base_off_raw(&mut rebuilt, MReg::SP, off, fix.size);
                    Self::patch_mem_addr(Some(&mut op), addr, fix.inst)?;
                    patched += 1;
                }
                let new_mi = rebuilt.push_inst(op, *self.mfunc.flags.get(i).ok_or(missing)?);
                let def = *self.mfunc.vflag_def.get(i).ok_or(missing)?;
                let used = *self.mfunc.vflag_use.get(i).ok_or(missing)?;
                if def != super::mfunc::NO_VFLAG {
                    rebuilt.set_vflag_def(new_mi, def);
                }
                if used != super::mfunc::NO_VFLAG {
                    rebuilt.set_vflag_use(new_mi, used);
                }
                *rebuilt.note_idx.get_mut(to_idx(new_mi.0)).ok_or(missing)? =
                    *self.mfunc.note_idx.get(i).ok_or(missing)?;
            }
            rebuilt.end_block(blk);
        }
        self.mfunc = rebuilt;
        Ok(patched)
    }

    fn patch_mem_addr(op: Option<&mut MOp>, addr: AddrMode, inst: MInst) -> Result<(), DirectIselError> {
        let Some(MOp::Ldr { addr: operand, .. } | MOp::Str { addr: operand, .. }) = op else {
            return Err(DirectIselError::UnsupportedOp {
                op: Op::SlotAddr, inst: inst.0, what: "invalid stack memory fixup target",
            });
        };
        *operand = addr;
        Ok(())
    }

    fn check_operands_and_record_slots(
        &mut self, val: Value, op: Op, ty: Ty, data: u32, extra: &[u32],
        tables: &LirTablesView<'_>,
    ) -> Result<(), &'static str> {
        // The entry block cannot have a back edge. Later blocks can receive
        // slot pointers before the builder has created their underlying slots.
        let track = !self.is_entry_block || !self.columns.slot_recs.is_empty();
        let layout = op.info().layout;
        let words: &[u32] = match layout {
            Layout::None => &[],
            Layout::Data(_) => core::slice::from_ref(&data),
            Layout::Extra(_) => extra,
        };
        let block = self.cur_mblk.0;
        let record_uses = track && !self.slot_flow.define(block, val.0, op, ty, words)?;
        // collect_edge_copies records every argument, including switch cases.
        // Only a switch can also consume a pointer as its condition.
        if matches!(op, Op::Jump | Op::Br | Op::Switch) {
            if op != Op::Jump {
                let &v = words.first().ok_or("missing branch condition")?;
                if v >= val.0 {
                    return Err("forward branch condition in direct selection");
                }
                if record_uses && op == Op::Switch && self.columns.vals.get(to_idx(v)).is_some_and(|entry| entry.ty.is_ptr()) {
                    self.slot_flow.operand(block, v, op, 0, words, tables);
                }
            }
            return Ok(());
        }
        // Dominance does not imply layout order. Never materialize a later
        // definition as the zero representation reserved for Uninit.
        let mut ordinal = 0;
        let walked = walk::<()>(words, layout.fields(), ty, &[], &mut |word| {
            if let Word::Value(v) = word {
                if v >= val.0 {
                    return Err(());
                }
                if record_uses && self.columns.vals.get(to_idx(v)).is_some_and(|entry| entry.ty.is_ptr()) {
                    self.slot_flow.operand(block, v, op, ordinal, words, tables);
                }
                ordinal += 1;
            }
            Ok(())
        });
        walked.map(|_| ()).map_err(|error| match error {
            WalkError::Short => "truncated operands in direct selection",
            WalkError::NoScrutinee => "missing switch scrutinee in direct selection",
            WalkError::Visit(()) => "forward operand in direct selection",
        })
    }

    /// Runs lifetime-colored stack-slot packing (`crate::pass::frame::pack_slots_from_events`)
    /// over `self.mfunc` for multi-slot frames > 1 KiB before [`Self::resolve_deferred_defs`]
    /// patches `SlotAddr` and `slot_mem_fixups`, reclaiming disjoint/dead local stack bytes.
    fn pack_slots_colored(&mut self) -> Result<(), DirectIselError> {
        if self.columns.slot_recs.len() <= 1
            || self.slots_cursor <= 1024
            || self.mfunc.block_order.is_empty()
        {
            return Ok(());
        }
        BrandedAlloc::scope(self.columns.alloc, |cx| {
            let too_large = |what| DirectIselError::Tier(TierError::TooLarge { tier: TierName::Optimizer, what });
            let invalid = DirectIselError::Tier(TierError::Refused {
                tier: TierName::Optimizer, inst: None, what: "inconsistent stack lifetime block or event index",
            });
            let mut slot_events = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
            let starts = &self.columns.block_first_param;
            let flow = core::mem::replace(&mut self.slot_flow, crate::pass::frame::SlotFlow::new(self.columns.alloc));
            flow.resolve(
                |target| starts.get(to_idx(target)).copied(),
                &mut self.columns.slot_never_kill,
                |block, event| slot_events.push(cx, (block, event)),
            ).map_err(too_large)?;
            let Some(&(_, first)) = slot_events.first() else { return Ok(()) };
            if slot_events.iter().all(|&(_, event)| event >> 1 == first >> 1) {
                return Ok(());
            }
            self.mfunc.rebuild_cfg(self.columns.alloc);
            let blocks = self.mfunc.block_order.len();
            let total_mblocks = self.mfunc.block_insts.len();
            let mut mblk_to_dense = LinearGuard::new(BrandedVec::from_elem_in(cx, NONE_U32, total_mblocks), |v| v.free(cx));
            for (dense, &mb) in self.mfunc.block_order.iter().enumerate() {
                if let Some(slot) = mblk_to_dense.get_mut(to_idx(mb.0)) {
                    *slot = u32_of(dense).filter(|&d| d != NONE_U32).ok_or(invalid)?;
                }
            }

            // Compute dense RPO over reachable `block_order` starting at block 0.
            let mut visited = LinearGuard::new(BrandedVec::from_elem_in(cx, false, blocks), |v| v.free(cx));
            let mut postorder = LinearGuard::new(BrandedVec::with_capacity_in(cx, blocks), |v| v.free(cx));
            let mut stack = LinearGuard::new(BrandedVec::with_capacity_in(cx, blocks), |v| v.free(cx));
            *visited.first_mut().ok_or(invalid)? = true;
            stack.push(cx, (0usize, 0usize));
            while let Some((b, next_s)) = stack.pop() {
                let mb = *self.mfunc.block_order.get(b).ok_or(invalid)?;
                let succs = self.mfunc.block_succs(mb);
                if let Some(&succ_mb) = succs.get(next_s) {
                    stack.push(cx, (b, next_s + 1));
                    if let Some(succ_dense) = mblk_to_dense.get(to_idx(succ_mb.0)).copied().filter(|&d| d != NONE_U32) {
                        let sd = to_idx(succ_dense);
                        let seen = visited.get_mut(sd).ok_or(invalid)?;
                        if !*seen {
                            *seen = true;
                            stack.push(cx, (sd, 0));
                        }
                    }
                } else {
                    postorder.push(cx, u32_of(b).ok_or(invalid)?);
                }
            }
            postorder.reverse();

            // Counting-sort recorded `(mblk, event)` pairs by dense block index preserving intra-block order.
            let mut counts = LinearGuard::new(BrandedVec::from_elem_in(cx, 0u32, blocks), |v| v.free(cx));
            let mut total_events = 0usize;
            for &(mb_raw, _) in slot_events.iter() {
                if let Some(dense) = mblk_to_dense.get(to_idx(mb_raw)).copied().filter(|&d| d != NONE_U32) {
                    let count = counts.get_mut(to_idx(dense)).ok_or(invalid)?;
                    *count = count.checked_add(1).ok_or_else(|| too_large("slot events per block"))?;
                    total_events = total_events.saturating_add(1);
                }
            }
            let mut event_start = LinearGuard::new(BrandedVec::with_capacity_in(cx, blocks + 1), |v| v.free(cx));
            let mut cursor: u32 = 0;
            for &c in counts.iter() {
                event_start.push(cx, cursor);
                cursor = cursor.checked_add(c).ok_or_else(|| too_large("slot event count"))?;
            }
            event_start.push(cx, cursor);

            let mut write_at = LinearGuard::new(BrandedVec::with_capacity_in(cx, blocks), |v| v.free(cx));
            write_at.extend_from_slice(cx, event_start.get(..blocks).ok_or(invalid)?);
            let mut events = LinearGuard::new(BrandedVec::from_elem_in(cx, 0u32, total_events), |v| v.free(cx));
            for &(mb_raw, ev) in slot_events.iter() {
                if let Some(dense) = mblk_to_dense.get(to_idx(mb_raw)).copied().filter(|&d| d != NONE_U32) {
                    let d = to_idx(dense);
                    let next = write_at.get_mut(d).ok_or(invalid)?;
                    let pos = to_idx(*next);
                    *next = next.checked_add(1).ok_or(invalid)?;
                    *events.get_mut(pos).ok_or(invalid)? = ev;
                }
            }

            let mfunc = &self.mfunc;
            let packed = crate::pass::frame::pack_slots_from_events(
                &self.columns.slot_recs,
                blocks,
                &postorder,
                |b, visit| {
                    let mb = *mfunc.block_order.get(b).ok_or("invalid slot successor block")?;
                    for &succ_mb in mfunc.block_succs(mb) {
                        if let Some(sd) = mblk_to_dense.get(to_idx(succ_mb.0)).copied().filter(|&d| d != NONE_U32) {
                            visit(to_idx(sd));
                        }
                    }
                    Ok(())
                },
                &event_start,
                &events,
                &self.columns.slot_never_kill,
                0,
                crate::pass::FRAME_LIMIT,
                self.columns.alloc,
            )
            .map_err(too_large)?;
            let Ok(packed_end) = u32::try_from(packed.end) else {
                return Err(too_large("packed local slot end exceeds u32"));
            };
            self.columns.slot_rel_offs.clear();
            with alloc = self.columns.alloc { self.columns.slot_rel_offs.extend_from_slice(packed.slot_at.as_slice()); }
            self.slots_cursor = packed_end;
            Ok(())
        })
    }

    fn stack_recipe_off(&self, slot: SlotId, disp: i64) -> Result<i64, DirectIselError> {
        let offset = self.columns.slot_rel_offs.get(slot.index()).ok_or(DirectIselError::Tier(TierError::Refused {
            tier: TierName::Optimizer, inst: None, what: "unknown deferred stack slot",
        }))?;
        // Recipe displacement is a wrapping machine pointer offset.
        Ok((i64::from(self.max_outgoing_args) + i64::from(*offset)).wrapping_add(disp))
    }

    fn emit_deferred_blocks(&mut self) -> Result<(), DirectIselError> {
        self.mfunc.copy_pairs.len().checked_add(self.columns.deferred_split_pairs.len())
            .and_then(u32_of)
            .ok_or(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer,
                what: "direct isel parallel copy table exceeds u32",
            }))?;
        let mut start = 0;
        for split in self.columns.deferred_splits.iter().copied() {
            self.mfunc.begin_block(split.split_blk);
            let pairs = self.columns.deferred_split_pairs.get(start..split.pairs_end).ok_or(Self::COPY_LIMIT)?;
            self.mfunc.try_push_parallel_copy(pairs, MInstFlags::NONE).ok_or(Self::COPY_LIMIT)?;
            start = split.pairs_end;
            self.mfunc.push_inst(MOp::B { target: split.target }, MInstFlags::TERMINATOR);
            self.mfunc.end_block(split.split_blk);
        }
        if let Some(blk) = self.div_zero_trap {
            self.mfunc.begin_block(blk);
            let imm = u16_of(BRK_DIV_ZERO).unwrap_or(0xff00);
            self.mfunc.push_inst(
                MOp::Brk { imm },
                MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP).union(MInstFlags::COLD),
            );
            self.mfunc.end_block(blk);
        }
        if let Some(blk) = self.div_ovf_trap {
            self.mfunc.begin_block(blk);
            let imm = u16_of(BRK_DIV_OVERFLOW).unwrap_or(0xff01);
            self.mfunc.push_inst(
                MOp::Brk { imm },
                MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP).union(MInstFlags::COLD),
            );
            self.mfunc.end_block(blk);
        }
        Ok(())
    }

    /// Prunes unreachable blocks from `mfunc.block_order` (e.g. orphaned dead blocks) before RA.
    ///
    /// Follows both explicit branch targets (`MOp::branch_target`) and implicit fallthrough edges
    /// (`block_order[pos + 1]` when a block has no unconditional terminator, matching `rebuild_cfg`).
    fn prune_unreachable_mblocks(&mut self) {
        let n_blocks = self.mfunc.block_insts.len();
        if self.mfunc.block_order.len() <= 1 || n_blocks == 0 {
            return;
        }
        BrandedAlloc::scope(self.columns.alloc, |cx| {
            let mut fallthrough = LinearGuard::new(BrandedVec::from_elem_in(cx, u32::MAX, n_blocks), |v| v.free(cx));
            for (from, to) in self.mfunc.block_order.iter().zip(self.mfunc.block_order.iter().skip(1)) {
                if let Some(slot) = fallthrough.get_mut(to_idx(from.0)) {
                    *slot = to.0;
                }
            }
            let mut reachable = LinearGuard::new(BrandedVec::from_elem_in(cx, false, n_blocks), |v| v.free(cx));
            let mut work = LinearGuard::new(BrandedVec::with_capacity_in(cx, self.mfunc.block_order.len()), |v| v.free(cx));
            let Some(&entry) = self.mfunc.block_order.first() else { return };
            if let Some(slot) = reachable.get_mut(to_idx(entry.0)) {
                *slot = true;
            }
            work.push(cx, entry);
            while let Some(blk) = work.pop() {
                let range = self.mfunc.block_inst_range(blk);
                let mut has_uncond = false;
                for i in range {
                    if let Some(op) = self.mfunc.ops.get(i) {
                        if let Some(target) = op.branch_target() {
                            if let Some(slot) = reachable.get_mut(to_idx(target.0)).filter(|s| !**s) {
                                *slot = true;
                                work.push(cx, target);
                            }
                        }
                        if op.is_unconditional_terminator() {
                            has_uncond = true;
                        }
                    }
                }
                if !has_uncond {
                    let ft = fallthrough.get(to_idx(blk.0)).copied().unwrap_or(u32::MAX);
                    if let Some(slot) = reachable.get_mut(to_idx(ft)).filter(|s| !**s) {
                        *slot = true;
                        work.push(cx, MBlock(ft));
                    }
                }
            }
            with alloc = self.mfunc.allocator() {
                self.mfunc.block_order.retain_mut(|blk| {
                    reachable.get(to_idx(blk.0)).copied().unwrap_or(false)
                });
            }
        });
    }
    fn begin_block_inner(&mut self, block: Block) {
        if self.cur_block_open {
            self.mfunc.end_block(self.cur_mblk);
        }
        let mblk = self.columns.block_mblocks.get(block.index()).copied().unwrap_or(MBlock(0));
        self.cur_mblk = mblk;
        self.cur_lir_blk = block.0;
        let first = self.vals_len_u32();
        let Some(param) = self.columns.block_first_param.get_mut(block.index()) else {
            self.fail(DirectIselError::Tier(TierError::Refused {
                tier: TierName::Optimizer, inst: None, what: "missing block parameter range",
            }));
            return;
        };
        *param = first;
        self.cur_param_idx = 0;
        self.is_entry_block = !self.seen_any_block;
        self.seen_any_block = true;
        self.cur_block_open = true;
        self.mfunc.begin_block(mblk);
    }
}

impl<A: Allocator + Clone> Sink<A> for DirectFastIselSink<'_> {
    type State = Self;
}

impl<'a, A: Allocator + Clone> LirSink<A> for DirectFastIselSink<'a> {
    type Out = Result<DirectIselOut<'a>, DirectIselError>;

    fn create_block(&mut self, kind: BlockKind) -> Block {
        let id = u32_of(self.columns.block_mblocks.len()).unwrap_or(u32::MAX);
        let mblk = self.mfunc.new_block(false);
        with alloc = self.columns.alloc {
            self.columns.block_mblocks.push(mblk);
            self.columns.block_kinds.push(kind);
            self.columns.block_param_ranges.push((0, 0));
            self.columns.block_first_param.push(NONE_U32);
        }
        Block(id)
    }

    fn begin_block(&mut self, block: Block) {
        self.begin_block_inner(block);
    }

    fn begin_block_with_tables(&mut self, block: Block, tables: &LirTablesView<'_>) {
        self.begin_block_inner(block);
        if self.error.is_some() {
            return;
        }
        let kind = self.columns.block_kinds.get(block.index()).copied().unwrap_or(BlockKind::Normal);
        if kind.is_landing() {
            self.fail(DirectIselError::UnsupportedOp {
                op: Op::Param,
                inst: self.vals_len_u32(),
                what: "unwind landing block",
            });
            return;
        }
        if self.is_entry_block {
            if self.opts.machine.arch != blaze_tier::Arch::Arm64 || tables.head.ptr_bits != 64 {
                self.fail_unsupported(Op::Param, Value(0), "direct selection requires AArch64 with 64-bit pointers");
                return;
            }
            self.entry_sig_id = SigId(tables.head.sig);
            let (ret_gpr_mask, ret_fp_mask) = match direct_entry_admission(
                tables.sig(self.entry_sig_id), tables, self.opts.internal_fast,
            ) {
                Ok(masks) => masks,
                Err((op, what)) => {
                    self.fail_unsupported(op, Value(0), what);
                    return;
                }
            };
            self.ret_gpr_mask = ret_gpr_mask;
            self.ret_fp_mask = ret_fp_mask;
            self.mfunc.ret_live_gprs = (DEFAULT_RET_LIVE_GPRS & !0xff) | ret_gpr_mask;
            self.mfunc.ret_live_fps = ret_fp_mask;
            self.entry_abi = Some(AbiWalk::new(self.opts.machine.os, self.opts.internal_fast));
            self.entry_params_pending = true;
        }
    }

    fn push_slot(&mut self, rec: SlotRec) -> SlotId {
        let id = u32_of(self.columns.slot_rel_offs.len()).unwrap_or(u32::MAX);
        with alloc = self.columns.alloc {
            self.columns.slot_recs.push(rec);
            self.columns.slot_never_kill.push(false);
        }
        if !direct_slot_admitted(rec) {
            self.fail(DirectIselError::UnsupportedOp {
                op: Op::SlotAddr,
                inst: self.vals_len_u32(),
                what: "workgroup shared or over-aligned stack slot",
            });
            with alloc = self.columns.alloc { self.columns.slot_rel_offs.push(0); }
            return SlotId(id);
        }
        let align = 1u32 << u32::from(rec.align);
        if align > self.most_slot_align {
            self.most_slot_align = align;
        }
        let Some(at) = align_up_u32(self.slots_cursor, align) else {
            self.fail(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer,
                what: "local stack slots",
            }));
            with alloc = self.columns.alloc { self.columns.slot_rel_offs.push(0); }
            return SlotId(id);
        };
        let Some(next_cursor) = at.checked_add(rec.size) else {
            self.fail(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer,
                what: "local stack slots",
            }));
            with alloc = self.columns.alloc { self.columns.slot_rel_offs.push(0); }
            return SlotId(id);
        };
        with alloc = self.columns.alloc { self.columns.slot_rel_offs.push(at); }
        self.slots_cursor = next_cursor;
        SlotId(id)
    }

    fn push_op(
        &mut self,
        val: Value,
        op: Op,
        _flags: Flags,
        ty: Ty,
        _data: u32,
        _extra: &[u32],
        _attrs: u32,
        _loc: u32,
    ) {
        with alloc = self.columns.alloc { self.columns.vals.push(ValEntry::empty(ty)); }
        self.fail_unsupported(op, val, "DirectFastIselSink requires push_op_with_tables");
    }

    fn push_op_with_tables(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        _block_fixups: &[u32],
        _attrs: u32,
        _loc: u32,
        tables: &LirTablesView<'_>,
    ) {
        if val.index() != self.columns.vals.len() {
            self.fail_unsupported(op, val, "non-sequential direct value index");
            return;
        }
        with alloc = self.columns.alloc { self.columns.vals.push(ValEntry::empty(ty)); }
        self.lir_ops_streamed = self.lir_ops_streamed.saturating_add(1);

        if self.error.is_some() {
            return;
        }
        let value_ty = |v: Value| self.columns.vals.get(v.index()).map_or(Ty::NONE, |entry| entry.ty);
        if let Err(what) = direct_op_admission(op, ty, data, extra, value_ty, true) {
            self.fail_unsupported(op, val, what);
            return;
        }
        if let Err(what) = self.check_operands_and_record_slots(val, op, ty, data, extra, tables) {
            self.fail_unsupported(op, val, what);
            return;
        }

        if op != Op::Param {
            self.flush_entry_params();
            if self.error.is_some() {
                return;
            }
        }

        if ty == Ty::I128 && matches!(
            op,
            Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Neg | Op::Not | Op::Shl | Op::Lshr
                | Op::Ashr | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Rotl | Op::Rotr
        ) {
            let unary = matches!(op, Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev);
            let a = if unary { Value(data) } else { Value(extra.first().copied().unwrap_or(0)) };
            let b = if unary { a } else { Value(extra.get(1).copied().unwrap_or(0)) };
            self.lower_i128_alu(val, op, a, b);
            return;
        }

        if let Some((vec_op, elem_size)) = direct_vec_alu(op, ty) {
            let unary = vec_alu_is_unary(op);
            let (first_word, second_word) = if unary {
                (data, data)
            } else if let &[first_word, second_word, ..] = extra {
                (first_word, second_word)
            } else {
                self.fail_unsupported(op, val, "truncated 2-word operand list");
                return;
            };
            let a = Value(first_word);
            let mut rn = self.get_val(a, false);
            let mut rm = (!unary).then(|| self.get_val(Value(second_word), false));
            if matches!(op, Op::FminNum | Op::FmaxNum) {
                rn = quiet_numeric_operand(&mut self.mfunc, rn, ty);
                rm = rm.map(|src| quiet_numeric_operand(&mut self.mfunc, src, ty));
            }
            let Some(dst) = self.alloc_res_vreg(val, ty) else {
                self.fail_unsupported(op, val, "invalid vector ALU result");
                return;
            };
            if vec_op == VecAluOp::Fmla {
                let &[_, _, third_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 3-word operand list");
                    return;
                };
                let acc = self.get_val(Value(third_word), false);
                if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, VecAluOp::Mov, 0, acc, None, None) {
                    self.fail_unsupported(op, val, what);
                    return;
                }
            }
            if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, vec_op, elem_size, rn, rm, None) {
                self.fail_unsupported(op, val, what);
            }
            return;
        }

        if is_direct_vec64_alu(op, ty) {
            let &[first_word, second_word, ..] = extra else {
                self.fail_unsupported(op, val, "truncated 2-word operand list");
                return;
            };
            let a = self.get_val(Value(first_word), false);
            let b = self.get_val(Value(second_word), false);
            let Some(dst) = self.alloc_res_vreg(val, ty) else {
                self.fail_unsupported(op, val, "invalid 64-bit lane ALU result");
                return;
            };
            if op == Op::Mul {
                emit_vec_mul64_raw(&mut self.mfunc, dst, a, b, false);
            } else {
                emit_vec_minmax64_raw(&mut self.mfunc, dst, op, a, b);
            }
            return;
        }

        match op {
            Op::Param => {
                let p_idx = to_idx(self.cur_param_idx);
                self.cur_param_idx = self.cur_param_idx.saturating_add(1);
                if self.is_entry_block {
                    let fn_sig = tables.sig(self.entry_sig_id);
                    let Some(p_rec) = fn_sig.params.get(p_idx) else {
                        self.fail_unsupported(op, val, "entry param past signature params");
                        return;
                    };
                    let Some(walk) = self.entry_abi.as_mut() else {
                        self.fail_unsupported(op, val, "missing entry ABI cursor");
                        return;
                    };
                    let loc = match walk.next_param(p_rec, tables.param_facts) {
                        Ok(plan) => plan.loc(),
                        Err(err) => {
                            self.fail_unsupported(op, val, err.why());
                            return;
                        }
                    };
                    if ty == Ty::I128 {
                        let (lo, hi) = self.alloc_i128_pair(val);
                        match loc {
                            AbiLoc::GprPair(r0, r1) => {
                                with alloc = self.columns.alloc {
                                    self.columns.entry_reg_copies.push((MReg::V(lo), MReg::gpr(r0)));
                                    self.columns.entry_reg_copies.push((MReg::V(hi), MReg::gpr(r1)));
                                }
                            }
                            AbiLoc::Stack128 { off } => {
                                with alloc = self.columns.alloc {
                                    self.columns.entry_stack_loads.push((lo, off, MemSize::X64, 64));
                                    self.columns.entry_stack_loads.push((hi, off + 8, MemSize::X64, 64));
                                }
                            }
                            AbiLoc::Gpr(_) | AbiLoc::Fp(_) | AbiLoc::Stack { .. } => {
                                self.fail_unsupported(op, val, "invalid I128 entry parameter placement");
                            }
                        }
                        return;
                    }
                    let Some(dst_v) = self.alloc_res_vreg(val, ty) else {
                        self.fail_unsupported(op, val, "unsupported entry param class");
                        return;
                    };
                    match loc {
                        AbiLoc::Gpr(r) => {
                            let bits = int_bits(ty);
                            if bits == 64 {
                                with alloc = self.columns.alloc { self.columns.entry_reg_copies.push((MReg::V(dst_v), MReg::gpr(r))); }
                            } else {
                                let raw_v = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                                with alloc = self.columns.alloc {
                                    self.columns.entry_reg_copies.push((MReg::V(raw_v), MReg::gpr(r)));
                                    self.columns.entry_post_narrow.push((dst_v, raw_v, bits));
                                }
                            }
                        }
                        AbiLoc::Fp(v) => {
                            self.uses_fp = true;
                            with alloc = self.columns.alloc { self.columns.entry_reg_copies.push((MReg::V(dst_v), MReg::vec(v))); }
                        }
                        AbiLoc::Stack { off, access } => {
                            let Some(size) = mem_size_for_ty(access) else {
                                self.fail_unsupported(op, val, "invalid ABI stack access width");
                                return;
                            };
                            let bits = if size.is_fp_or_vec() { 64 } else { int_bits(ty) };
                            with alloc = self.columns.alloc { self.columns.entry_stack_loads.push((dst_v, off, size, bits)); }
                        }
                        AbiLoc::GprPair(_, _) | AbiLoc::Stack128 { .. } => {
                            self.fail_unsupported(op, val, "i128 entry parameter");
                        }
                    }
                } else {
                    let b_idx = to_idx(self.cur_lir_blk);
                    let (start, len) = self.columns.block_param_ranges.get(b_idx).copied().unwrap_or((0, 0));
                    if p_idx < to_idx(len) {
                        let Some(&(existing, hi)) = self.columns.param_vregs.get(to_idx(start) + p_idx) else {
                            self.fail_unsupported(op, val, "missing block parameter registers");
                            return;
                        };
                        if ty == Ty::I128 {
                            if let Some(hi) = hi {
                                if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
                                    dst_entry.payload = ValPayload::Pair(existing, hi);
                                } else {
                                    self.fail(Self::missing_value(val));
                                }
                            } else {
                                self.fail_unsupported(op, val, "wide block parameter requires two lanes");
                            }
                            return;
                        }
                        if hi.is_some() {
                            self.fail_unsupported(op, val, "scalar block parameter has two lanes");
                            return;
                        }
                        if let Some(slot) = self.columns.vals.get_mut(val.index()) {
                            slot.vreg = existing.0;
                        }
                    } else {
                        let regs = if ty == Ty::I128 {
                            let (lo, hi) = self.alloc_i128_pair(val);
                            (lo, Some(hi))
                        } else {
                            let Some(v) = self.alloc_res_vreg(val, ty) else {
                                self.fail_unsupported(op, val, "unsupported block param class");
                                return;
                            };
                            (v, None)
                        };
                        let new_start = if len == 0 {
                            u32_of(self.columns.param_vregs.len()).unwrap_or(0)
                        } else {
                            start
                        };
                        with alloc = self.columns.alloc { self.columns.param_vregs.push(regs); }
                        if let Some(slot) = self.columns.block_param_ranges.get_mut(b_idx) {
                            *slot = (new_start, len + 1);
                        }
                    }
                }
            }

            Op::Iconst => {
                let bits = int_bits(ty);
                let c = if bits == 64 || ty == Ty::I128 {
                    i64::from(data.cast_signed()).cast_unsigned()
                } else {
                    u64::from(data) & bit_mask(bits)
                };
                if let Some(slot) = self.columns.vals.get_mut(val.index()) {
                    let hi = if ty == Ty::I128 && data.cast_signed() < 0 { u64::MAX } else { 0 };
                    slot.payload = ValPayload::Int { lo: c, hi };
                }
            }

            Op::IconstWide => {
                let w0 = extra.first().copied().unwrap_or(0);
                let w1 = extra.get(1).copied().unwrap_or(0);
                let c = u64::from(w0) | (u64::from(w1) << 32);
                if let Some(slot) = self.columns.vals.get_mut(val.index()) {
                    let hi = if ty == Ty::I128 {
                        u64::from(extra.get(2).copied().unwrap_or(0))
                            | (u64::from(extra.get(3).copied().unwrap_or(0)) << 32)
                    } else { 0 };
                    slot.payload = ValPayload::Int { lo: c, hi };
                }
            }

            Op::Vconst => {
                let mut bytes = [0; 16];
                if ty.lane() == Ty::I1 {
                    let lanes = to_idx(ty.lanes());
                    let width = (16 / lanes).min(8);
                    let &[first_word, ..] = extra else {
                        self.fail_unsupported(op, val, "truncated 1-word operand list");
                        return;
                    };
                    for (i, lane) in bytes.chunks_exact_mut(width).take(lanes).enumerate() {
                        if first_word & (1 << i) != 0 {
                            lane.fill(0xff);
                        }
                    }
                } else {
                    for (chunk, word) in bytes.chunks_exact_mut(4).zip(extra) {
                        chunk.copy_from_slice(&word.to_le_bytes());
                    }
                }
                let reg = materialize_vec16_bytes_raw(&mut self.mfunc, bytes);
                self.uses_fp = true;
                if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
                    dst_entry.vreg = reg.0;
                } else {
                    self.fail(Self::missing_value(val));
                }
            }

            Op::Splat | Op::Insert => {
                let Some(kind) = direct_vector_kind(ty) else {
                    self.fail_unsupported(op, val, "invalid vector lanes");
                    return;
                };
                let (first_word, second_word, third_word) = if op == Op::Splat {
                    (data, data, data)
                } else if let &[first_word, second_word, third_word, ..] = extra {
                    (first_word, second_word, third_word)
                } else {
                    self.fail_unsupported(op, val, "truncated 3-word operand list");
                    return;
                };
                let value = Value(second_word);
                let mut source = self.get_val(value, matches!(kind, SplatKind::Int { .. }));
                if ty.lane() == Ty::I1 {
                    let SplatKind::Int { elem_size } = kind else {
                        self.fail_unsupported(op, val, "invalid integer mask");
                        return;
                    };
                    source = canonical_mask_lane(&mut self.mfunc, source, elem_size);
                }
                if matches!(kind, SplatKind::Identity128) {
                    self.bind_alias(op, val, source, ty);
                } else if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    if op == Op::Splat {
                        emit_vec_splat_raw(&mut self.mfunc, dst, source, kind);
                    } else {
                        let vector = self.get_val(Value(first_word), false);
                        let Some(lane) = u8_of(third_word) else {
                            self.fail_unsupported(op, val, "invalid lane");
                            return;
                        };
                        emit_vec_insert_raw(&mut self.mfunc, dst, vector, source, kind, lane);
                    }
                }
            }

            Op::Extract => {
                let &[first_word, second_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let source = Value(first_word);
                let Some(kind) = direct_vector_kind(self.columns.vals.get(source.index()).map_or(Ty::NONE, |entry| entry.ty)) else {
                    self.fail_unsupported(op, val, "invalid extract lanes");
                    return;
                };
                let source = self.get_val(source, false);
                if matches!(kind, SplatKind::Identity128) {
                    self.bind_alias(op, val, source, ty);
                } else if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    let Some(lane) = u8_of(second_word) else {
                        self.fail_unsupported(op, val, "invalid lane");
                        return;
                    };
                    if ty == Ty::I1 {
                        let SplatKind::Int { elem_size } = kind else {
                            self.fail_unsupported(op, val, "invalid integer mask");
                            return;
                        };
                        let cls = if elem_size == 3 { VRegClass::Gpr64 } else { VRegClass::Gpr32 };
                        let raw = self.mfunc.alloc_vreg(cls);
                        emit_vec_extract_raw(&mut self.mfunc, raw, source, kind, lane);
                        emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst), MReg::V(raw), 1);
                    } else {
                        emit_vec_extract_raw(&mut self.mfunc, dst, source, kind, lane);
                    }
                }
            }

            Op::Swizzle => {
                let &[first_word, second_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let rn = self.get_val(Value(first_word), false);
                let rm = self.get_val(Value(second_word), false);
                let Some(dst) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid byte swizzle");
                    return;
                };
                if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, VecAluOp::Tbl1, 0, rn, Some(rm), None) {
                    self.fail_unsupported(op, val, what);
                }
            }

            Op::Shuffle => {
                let [first_word, second_word, _, mask @ ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 3-word operand list");
                    return;
                };
                let a = Value(*first_word);
                let b = Value(*second_word);
                let src = self.columns.vals.get(a.index()).map_or(Ty::NONE, |entry| entry.ty);
                let capacity = if let Some(size) = direct_mask_size(src) { 16 >> size }
                    else { 128 / src.lane().bits(64) };
                // The two source registers each occupy a full Q, including the
                // unused high bytes of partial vectors. Skip that gap in B indices.
                let mut indices = [0u32; 16];
                for (dst, &lane) in indices.iter_mut().zip(mask) {
                    *dst = if lane < src.lanes() { lane } else { lane - src.lanes() + capacity };
                }
                let ar = self.get_val(a, false);
                let br = self.get_val(b, false);
                let Some(mask) = indices.get(..to_idx(ty.lanes())) else {
                    self.fail_unsupported(op, val, "invalid shuffle lane count");
                    return;
                };
                let result = emit_vec_shuffle_raw(
                    &mut self.mfunc, ar, br, to_idx(capacity), mask, materialize_vec16_bytes_raw,
                );
                self.bind_alias(op, val, result, ty);
            }

            Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
            | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax => {
                let DirectOpRule::IntReduce(binary) = direct_op_rule(op) else {
                    self.fail_unsupported(op, val, "invalid integer reduction");
                    return;
                };
                let src = Value(data);
                let vec_ty = self.columns.vals.get(src.index()).map_or(Ty::NONE, |entry| entry.ty);
                let Some(kind @ SplatKind::Int { elem_size }) = direct_vector_kind(vec_ty) else {
                    self.fail_unsupported(op, val, "invalid integer reduction lanes");
                    return;
                };
                let mut acc = self.get_val(src, false);
                // Each step folds the upper half of the live lanes onto the lower half.
                let mut lanes = vec_ty.lanes();
                let alu = direct_vec_alu(binary, vec_ty);
                while lanes > 1 {
                    lanes /= 2;
                    let Some(imm4) = u8_of(lanes << elem_size) else {
                        self.fail_unsupported(op, val, "reduction offset exceeds EXT immediate");
                        return;
                    };
                    let shifted = self.mfunc.alloc_vreg(VRegClass::Vec128);
                    if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, shifted, op, VecAluOp::Ext { imm4 }, 0, acc, Some(acc), None) {
                        self.fail_unsupported(op, val, what);
                        return;
                    }
                    let next = self.mfunc.alloc_vreg(VRegClass::Vec128);
                    let rhs = MReg::V(shifted);
                    if let Some((vec_op, size)) = alu {
                        if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, next, binary, vec_op, size, acc, Some(rhs), None) {
                            self.fail_unsupported(op, val, what);
                            return;
                        }
                    } else if binary == Op::Mul {
                        emit_vec_mul64_raw(&mut self.mfunc, next, acc, rhs, false);
                    } else {
                        emit_vec_minmax64_raw(&mut self.mfunc, next, binary, acc, rhs);
                    }
                    acc = MReg::V(next);
                }
                let Some(dst) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid integer reduction result");
                    return;
                };
                emit_vec_extract_raw(&mut self.mfunc, dst, acc, kind, 0);
            }

            Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax => {
                let DirectOpRule::FloatReduce(fp) = direct_op_rule(op) else {
                    self.fail_unsupported(op, val, "invalid float reduction");
                    return;
                };
                let ordered = matches!(op, Op::ReduceFadd | Op::ReduceFmul);
                let (first_word, second_word) = if !ordered {
                    (data, data)
                } else if let &[first_word, second_word, ..] = extra {
                    (first_word, second_word)
                } else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let src = Value(second_word);
                let vec_ty = self.columns.vals.get(src.index()).map_or(Ty::NONE, |entry| entry.ty);
                let Some(kind) = direct_vector_kind(vec_ty) else {
                    self.fail_unsupported(op, val, "invalid float lanes");
                    return;
                };
                let Some(cls) = direct_value_class(ty) else {
                    self.fail_unsupported(op, val, "invalid scalar float result");
                    return;
                };
                let vector = self.get_val(src, false);
                let vector = if !ordered && vec_ty.lanes() > 1 {
                    quiet_numeric_operand(&mut self.mfunc, vector, vec_ty)
                } else {
                    vector
                };
                let mut acc = ordered.then(|| self.get_val(Value(first_word), false));
                // Preserve source order even when reassociation would be permitted.
                for lane in 0..vec_ty.lanes() {
                    let value = self.mfunc.alloc_vreg(cls);
                    let Some(lane) = u8_of(lane) else {
                        self.fail_unsupported(op, val, "invalid float lane");
                        return;
                    };
                    emit_vec_extract_raw(&mut self.mfunc, value, vector, kind, lane);
                    acc = Some(if let Some(rn) = acc {
                        let dst = MReg::V(self.mfunc.alloc_vreg(cls));
                        self.mfunc.push_inst(MOp::FpAlu {
                            op: fp, dst, rn, rm: Some(MReg::V(value)), ra: None, double: ty == Ty::F64,
                        }, MInstFlags::NONE);
                        dst
                    } else {
                        MReg::V(value)
                    });
                }
                let Some(reduced) = acc else {
                    self.fail_unsupported(op, val, "empty floating-point reduction");
                    return;
                };
                self.bind_alias(op, val, reduced, ty);
            }

            Op::Bitmask => {
                let source = Value(data);
                let src = self.columns.vals.get(source.index()).map_or(Ty::NONE, |entry| entry.ty);
                let Some(elem_size) = direct_mask_size(src) else {
                    self.fail_unsupported(op, val, "invalid mask lanes");
                    return;
                };
                let mask = self.get_val(source, false);
                let dst = if ty == Ty::I128 { self.mfunc.alloc_vreg(VRegClass::Gpr64) }
                    else {
                        let Some(result) = self.alloc_res_vreg(val, ty) else {
                            self.fail_unsupported(op, val, "invalid integer bitmask result");
                            return;
                        };
                        result
                    };
                if src.lanes() == 1 {
                    let raw = self.mfunc.alloc_vreg(VRegClass::Gpr64);
                    emit_vec_extract_raw(&mut self.mfunc, raw, mask, SplatKind::Int { elem_size }, 0);
                    emit_narrow_mask_raw(&mut self.mfunc, MReg::V(dst), MReg::V(raw), 1);
                } else if let Err(what) = emit_vec_bitmask_raw(&mut self.mfunc, dst, mask, elem_size) {
                    self.fail_unsupported(op, val, what);
                    return;
                }
                if ty == Ty::I128 {
                    self.bind_i128_pair(val, MReg::V(dst), MReg::XZR);
                }
            }

            Op::Null => {
                if let Some(slot) = self.columns.vals.get_mut(val.index()) {
                    slot.payload = ValPayload::Int { lo: 0, hi: 0 };
                }
            }

            Op::Fconst => {
                if let Some(slot) = self.columns.vals.get_mut(val.index()) {
                    slot.payload = ValPayload::Fp(u64::from(data));
                }
            }

            Op::FconstWide => {
                let w0 = extra.first().copied().unwrap_or(0);
                let w1 = extra.get(1).copied().unwrap_or(0);
                if let Some(slot) = self.columns.vals.get_mut(val.index()) {
                    slot.payload = ValPayload::Fp(u64::from(w0) | (u64::from(w1) << 32));
                }
            }

            Op::Uninit | Op::Assume | Op::SlotLive | Op::SlotDead => {}

            Op::Freeze | Op::PtrAddr | Op::Expose | Op::FromExposed => {
                if op == Op::Freeze && ty == Ty::I128 {
                    let Some(&src) = self.columns.vals.get(Value(data).index()) else {
                        self.fail(Self::missing_value(Value(data)));
                        return;
                    };
                    let Some(dst) = self.columns.vals.get_mut(val.index()) else {
                        self.fail(Self::missing_value(val));
                        return;
                    };
                    dst.vreg = src.vreg;
                    dst.payload = src.payload;
                    return;
                }
                let ar = self.get_val(Value(data), false);
                self.bind_alias(op, val, ar, ty);
            }

            Op::PtrWithAddr => {
                let addr = Value(extra.get(1).copied().unwrap_or(0));
                let ar = self.get_val(addr, false);
                self.bind_alias(op, val, ar, ty);
            }

            Op::SlotAddr => {
                self.defer_def(val, op, DeferredRecipe::Address(AddressRecipe::Slot {
                    slot: SlotId(data),
                    disp: 0,
                }));
            }

            Op::PtrAdd => {
                let p = Value(extra.first().copied().unwrap_or(0));
                let by = Value(extra.get(1).copied().unwrap_or(0));
                let by_bits = int_bits(self.columns.vals.get(by.index()).map_or(Ty::I64, |entry| entry.ty));
                if let Some(c) = self.get_const_u64(by) {
                    let off = sign_extend_u64(c, by_bits);
                    let recipe = match self.deferred_here(p) {
                        Some(DeferredRecipe::Address(AddressRecipe::Slot { slot, disp })) => {
                            disp.checked_add(off).map(|disp| AddressRecipe::Slot { slot, disp })
                        }
                        Some(DeferredRecipe::Address(AddressRecipe::BaseDisp { base, disp })) => {
                            disp.checked_add(off).map(|disp| AddressRecipe::BaseDisp { base, disp })
                        }
                        Some(DeferredRecipe::Address(AddressRecipe::BaseIdx { .. }) | DeferredRecipe::Shift(_)) | None => {
                            Some(AddressRecipe::BaseDisp { base: self.get_val(p, false), disp: off })
                        }
                    };
                    if let Some(recipe) = recipe {
                        self.defer_def(val, op, DeferredRecipe::Address(recipe));
                    } else {
                        let base = self.get_val(p, false);
                        if let Some(dst) = self.alloc_res_vreg(val, Ty::PTR) {
                            emit_ptr_add_const_raw(&mut self.mfunc, MReg::V(dst), base, off);
                        }
                    }
                } else if by_bits == 64 {
                    let base = self.get_val(p, false);
                    let idx = self.scaled_index(by);
                    self.defer_def(val, op, DeferredRecipe::Address(AddressRecipe::BaseIdx { base, idx }));
                } else {
                    let base = self.get_val(p, false);
                    let offset = self.get_val(by, by_bits == 32);
                    if let Some(dst) = self.alloc_res_vreg(val, Ty::PTR) {
                        let dst = MReg::V(dst);
                        let add = if by_bits == 32 {
                            MOp::AddExt { dst, rn: base, rm: offset, ext: MExt::Sxtw, wide: true, sets_flags: false }
                        } else {
                            let rm = emit_sign_extend_raw(&mut self.mfunc, offset, by_bits, true);
                            MOp::AddReg { dst, rn: base, rm, shift: None, wide: true, sets_flags: false }
                        };
                        self.mfunc.push_inst(add, MInstFlags::NONE);
                    }
                }
            }

            Op::Add | Op::Sub => {
                let mut a = Value(extra.first().copied().unwrap_or(0));
                let mut b = Value(extra.get(1).copied().unwrap_or(0));
                let bits = int_bits(ty);
                if self.fold_binary_consts(val, op, a, b) {
                    return;
                }
                if op == Op::Sub && self.get_const_u64(a).is_some_and(|c| (c & bit_mask(bits)) == 0) {
                    let br = self.get_val(b, true);
                    if let Some(dst) = self.alloc_res_vreg(val, ty) {
                        emit_scalar_neg_raw(&mut self.mfunc, dst, br, bits);
                    }
                    self.folded_imms += 1;
                    return;
                }
                if op == Op::Add && self.get_const_u64(a).is_some() && self.get_const_u64(b).is_none() {
                    core::mem::swap(&mut a, &mut b);
                }
                let b_const = self.get_const_u64(b);
                if b_const.is_some_and(|c| (c & bit_mask(bits)) == 0) {
                    let ar = self.get_val(a, false);
                    self.bind_alias(op, val, ar, ty);
                    self.folded_imms += 1;
                    return;
                }
                let ar = self.get_val(a, b_const.is_none());
                let br = if b_const.is_some() { MReg::XZR } else { self.get_val(b, true) };
                let Some(dst) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid scalar result");
                    return;
                };
                // If RHS constant does not encode as `imm12` / negated `imm12`, materialize it once.
                let need_rhs_reg = b_const.is_some_and(|c| {
                    let m = c & bit_mask(bits);
                    let neg = (0u64.wrapping_sub(m)) & bit_mask(bits);
                    super::misel::encode_add_sub_imm12(m).is_none()
                        && super::misel::encode_add_sub_imm12(neg).is_none()
                });
                let eff_br = if need_rhs_reg { self.get_val(b, true) } else { br };
                self.folded_imms += u32::from(b_const.is_some() && !need_rhs_reg);
                emit_scalar_add_sub_raw(&mut self.mfunc, dst, ar, eff_br, b_const, bits, op == Op::Sub);
            }

            Op::Umulhi | Op::Smulhi => {
                let &[first_word, second_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let lhs = self.get_val(Value(first_word), true);
                let rhs = self.get_val(Value(second_word), true);
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_umulhi_smulhi_raw(&mut self.mfunc, dst, op == Op::Smulhi, lhs, rhs, int_bits(ty));
                }
            }

            Op::Mul => {
                let mut a = Value(extra.first().copied().unwrap_or(0));
                let mut b = Value(extra.get(1).copied().unwrap_or(0));
                if self.fold_binary_consts(val, op, a, b) {
                    return;
                }
                if self.get_const_u64(a).is_some() {
                    core::mem::swap(&mut a, &mut b);
                }
                let bits = int_bits(ty);
                if let Some(c) = self.get_const_u64(b).map(|c| c & bit_mask(bits)) {
                    if c == 0 {
                        self.bind_folded_const(val, 0);
                        return;
                    }
                    if c.is_power_of_two() {
                        let ar = self.get_val(a, true);
                        if c == 1 {
                            self.bind_alias(op, val, ar, ty);
                        } else if let Some(dst) = self.alloc_res_vreg(val, ty) {
                            emit_scalar_shift_const_raw(&mut self.mfunc, dst, Op::Shl, ar, c.trailing_zeros(), bits);
                        }
                        self.folded_imms += 1;
                        return;
                    }
                }
                let ar = self.get_val(a, true);
                let br = self.get_val(b, true);
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_mul_raw(&mut self.mfunc, dst, ar, br, int_bits(ty));
                }
            }

            Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem if ty == Ty::I128 => {
                let Some(name) = super::misel::i128_div_rem_name(op) else {
                    self.fail_unsupported(op, val, "invalid i128 division operation");
                    return;
                };
                let target = match self.targets.intern_c_name(name) {
                    Ok(target) => target,
                    Err(error) => {
                        self.fail(DirectIselError::Tier(error));
                        return;
                    }
                };
                let &[first_word, second_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let a = self.get_i128_pair(Value(first_word), true);
                let b = self.get_i128_pair(Value(second_word), true);
                let dst = self.alloc_i128_pair(val);
                let zero_trap = self.get_div_zero_trap();
                let ovf_trap = (op == Op::Sdiv).then(|| self.get_div_ovf_trap());
                self.has_calls = true;
                let call_mode = self.opts.call_mode;
                super::misel::emit_i128_div_rem_raw(
                    &mut self.mfunc, &mut self.cur_mblk, &mut self.next_vflag,
                    |mf, _| mf.new_block(false), 1, (zero_trap, ovf_trap),
                    |mf| { emit_direct_call_site_raw(mf, call_mode, target, CallClobbers::C_ABI_ARM64); },
                    dst, a, b,
                );
            }

            Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => {
                let a = Value(extra.first().copied().unwrap_or(0));
                let b = Value(extra.get(1).copied().unwrap_or(0));
                self.lower_div_rem_direct(val, op, flags, a, b, ty);
            }

            Op::Neg => {
                let ar = self.get_val(Value(data), true);
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_neg_raw(&mut self.mfunc, dst, ar, int_bits(ty));
                }
            }

            Op::Not => {
                let ar = self.get_val(Value(data), true);
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_not_raw(&mut self.mfunc, dst, ar, int_bits(ty));
                }
            }

            Op::And | Op::Or | Op::Xor => {
                let mut a = Value(extra.first().copied().unwrap_or(0));
                let mut b = Value(extra.get(1).copied().unwrap_or(0));
                let bits = int_bits(ty);
                if self.fold_binary_consts(val, op, a, b) {
                    return;
                }
                if self.get_const_u64(a).is_some() && self.get_const_u64(b).is_none() {
                    core::mem::swap(&mut a, &mut b);
                }
                let b_const = self.get_const_u64(b);
                if let Some(c) = b_const {
                    let m = c & bit_mask(bits);
                    if (op == Op::And && m == 0) || (op == Op::Or && m == bit_mask(bits)) {
                        self.bind_folded_const(val, m);
                        return;
                    }
                    if (op == Op::And && m == bit_mask(bits)) || (op != Op::And && m == 0) {
                        let ar = self.get_val(a, false);
                        self.bind_alias(op, val, ar, ty);
                        self.folded_imms += 1;
                        return;
                    }
                }
                let kind = if op == Op::And { LogicalKind::And }
                    else if op == Op::Or { LogicalKind::Orr }
                    else { LogicalKind::Eor };
                let wide = bits == 64;
                let enc_w = if wide { 64 } else { 32 };
                let ar = self.get_val(a, true);
                let handled_by_imm = b_const.is_some_and(|c| {
                    let m = c & bit_mask(bits);
                    (op == Op::And && (m == 0 || m == 0xff || m == 0xffff || (wide && m == 0xffff_ffff)))
                        || crate::enc::logical_imm(m, enc_w).is_some()
                });
                let br = if handled_by_imm { MReg::XZR } else { self.get_val(b, true) };
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_logical_raw(&mut self.mfunc, dst, kind, ar, br, b_const, bits);
                }
                self.folded_imms += u32::from(handled_by_imm);
            }

            Op::Shl | Op::Lshr | Op::Ashr => {
                let a = Value(extra.first().copied().unwrap_or(0));
                let b = Value(extra.get(1).copied().unwrap_or(0));
                let bits = int_bits(ty);
                if bits == 1 {
                    let ar = self.get_val(a, false);
                    self.bind_alias(op, val, ar, ty);
                    return;
                }
                if let Some(c) = self.get_const_u64(b) {
                    let amt = trunc_u32(c) & (bits - 1);
                    self.folded_imms += 1;
                    if amt == 0 {
                        let ar = self.get_val(a, false);
                        self.bind_alias(op, val, ar, ty);
                        return;
                    }
                    if op == Op::Shl && ty == Ty::I64 && amt <= 4 {
                        let uxtw = self.columns.vals.get(a.index()).is_some_and(|entry| entry.index_uxtw);
                        let reg = self.get_val(a, false);
                        let idx = ScaledIndex { reg, shift: u8_of(amt).unwrap_or(0), uxtw };
                        self.defer_def(val, op, DeferredRecipe::Shift(idx));
                        return;
                    }
                    let ar = self.get_val(a, true);
                    if let Some(dst) = self.alloc_res_vreg(val, ty) {
                        emit_scalar_shift_const_raw(&mut self.mfunc, dst, op, ar, amt, bits);
                    }
                } else {
                    let ar = self.get_val(a, true);
                    let br = self.get_val(b, true);
                    if let Some(dst) = self.alloc_res_vreg(val, ty) {
                        emit_scalar_shift_var_raw(&mut self.mfunc, dst, op, ar, br, bits);
                    }
                }
            }

            Op::Rotl | Op::Rotr => {
                let a = Value(extra.first().copied().unwrap_or(0));
                let b = Value(extra.get(1).copied().unwrap_or(0));
                let bits = int_bits(ty);
                if bits == 1 {
                    let ar = self.get_val(a, false);
                    self.bind_alias(op, val, ar, ty);
                    return;
                }
                if let Some(c) = self.get_const_u64(b) {
                    let raw_k = trunc_u32(c) & (bits - 1);
                    self.folded_imms += 1;
                    let rotr_k = if op == Op::Rotr { raw_k } else { (bits - raw_k) & (bits - 1) };
                    if rotr_k == 0 {
                        let ar = self.get_val(a, false);
                        self.bind_alias(op, val, ar, ty);
                        return;
                    }
                    let ar = self.get_val(a, true);
                    if let Some(dst) = self.alloc_res_vreg(val, ty) {
                        emit_scalar_rotate_const_raw(&mut self.mfunc, dst, ar, rotr_k, bits);
                    }
                } else {
                    let ar = self.get_val(a, true);
                    let br = self.get_val(b, true);
                    if let Some(dst) = self.alloc_res_vreg(val, ty) {
                        emit_scalar_rotate_var_raw(&mut self.mfunc, dst, op, ar, br, bits);
                    }
                }
            }

            Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
                let bits = int_bits(ty);
                if (op == Op::Bswap && bits <= 8) || (op == Op::Bitrev && bits == 1) {
                    let ar = self.get_val(Value(data), false);
                    self.bind_alias(op, val, ar, ty);
                    return;
                }
                if op == Op::Popcnt {
                    self.uses_fp = true;
                }
                let ar = self.get_val(Value(data), true);
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_bitop_raw(&mut self.mfunc, dst, op, ar, bits);
                }
            }

            Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                if ty == Ty::I128 {
                    let &[first_word, second_word, ..] = extra else {
                        self.fail_unsupported(op, val, "truncated 2-word operand list");
                        return;
                    };
                    let a = self.get_i128_pair(Value(first_word), true);
                    let b = self.get_i128_pair(Value(second_word), true);
                    let dst = self.alloc_i128_pair(val);
                    let less = if matches!(op, Op::Smin | Op::Smax) { IntCond::Slt } else { IntCond::Ult };
                    let (vf, lt) = emit_i128_icmp_flags_raw(&mut self.mfunc, &mut self.next_vflag, less, a, b);
                    let cond = if matches!(op, Op::Smin | Op::Umin) { lt } else { lt.invert() };
                    for (dst, rn, rm) in [(dst.0, a.0, b.0), (dst.1, a.1, b.1)] {
                        let mi = self.mfunc.push_inst(
                            MOp::Csel { dst: MReg::V(dst), rn, rm, cond, wide: true }, MInstFlags::NONE,
                        );
                        self.mfunc.set_vflag_use(mi, vf);
                    }
                    return;
                }
                let a = Value(extra.first().copied().unwrap_or(0));
                let b = Value(extra.get(1).copied().unwrap_or(0));
                let ar = self.get_val(a, true);
                let br = self.get_val(b, true);
                let has_cssc = (self.opts.machine.features & Machine::CSSC) != 0;
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_minmax_raw(
                        &mut self.mfunc,
                        &mut self.next_vflag,
                        dst,
                        op,
                        ar,
                        br,
                        int_bits(ty),
                        has_cssc,
                    );
                }
            }

            Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat if ty == Ty::I128 => {
                let &[first_word, second_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let a = self.get_i128_pair(Value(first_word), true);
                let b = self.get_i128_pair(Value(second_word), true);
                let dst = self.alloc_i128_pair(val);
                if let Err(what) = super::misel::emit_i128_sat_raw(&mut self.mfunc, &mut self.next_vflag, dst, op, a, b) {
                    self.fail_unsupported(op, val, what);
                }
            }

            Op::UaddSat | Op::UsubSat | Op::SaddSat | Op::SsubSat => {
                let a = Value(extra.first().copied().unwrap_or(0));
                let b = Value(extra.get(1).copied().unwrap_or(0));
                let bits = int_bits(ty);
                let imm_ok = matches!(op, Op::UsubSat) || (op == Op::UaddSat && (bits == 32 || bits == 64));
                let b_const = if imm_ok {
                    self.get_const_u64(b)
                        .filter(|&c| super::misel::encode_add_sub_imm12(c & bit_mask(bits)).is_some())
                } else {
                    None
                };
                let allow_zr = bits >= 32 || matches!(op, Op::UaddSat | Op::UsubSat);
                let ar = self.get_val(a, b_const.is_none() && allow_zr);
                let br = if b_const.is_some() { MReg::XZR } else { self.get_val(b, allow_zr) };
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_scalar_sat_arith_raw(
                        &mut self.mfunc,
                        &mut self.next_vflag,
                        dst,
                        op,
                        ar,
                        br,
                        b_const,
                        bits,
                    );
                }
            }

            Op::UaddOverflow
            | Op::UsubOverflow
            | Op::SaddOverflow
            | Op::SsubOverflow
            | Op::UmulOverflow
            | Op::SmulOverflow => {
                let a = Value(extra.first().copied().unwrap_or(0));
                let b = Value(extra.get(1).copied().unwrap_or(0));
                let op_ty = self.columns.vals.get(a.index()).map_or(Ty::NONE, |e| e.ty);
                if op_ty == Ty::I128 {
                    let a = self.get_i128_pair(a, true);
                    let b = self.get_i128_pair(b, true);
                    let (lo, hi) = self.alloc_i128_pair(val);
                    let flag = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                    if let Some(dst_entry) = self.columns.vals.get_mut(val.index()) {
                        dst_entry.vreg = flag.0;
                    } else {
                        self.fail(Self::missing_value(val));
                    }
                    if let Err(what) = super::misel::emit_i128_overflow_raw(
                        &mut self.mfunc, &mut self.next_vflag, (lo, hi, flag), op, a, b,
                    ) {
                        self.fail_unsupported(op, val, what);
                    }
                    return;
                }
                let w = int_bits(op_ty);
                let val_cls = if w == 64 { VRegClass::Gpr64 } else { VRegClass::Gpr32 };
                let (val_v, flag_v) = self.alloc_pair_results(val, val_cls, VRegClass::Gpr32);
                let imm_ok = matches!(op, Op::UsubOverflow) || (op == Op::UaddOverflow && (w == 32 || w == 64));
                let b_imm12 = if imm_ok {
                    self.get_const_u64(b)
                        .and_then(|c| super::misel::encode_add_sub_imm12(c & bit_mask(w)))
                } else {
                    None
                };
                let needs_sext = matches!(op, Op::SaddOverflow | Op::SsubOverflow if w < 32)
                    || matches!(op, Op::SmulOverflow if w <= 32);
                let ar = self.get_val(a, b_imm12.is_none() && !needs_sext);
                let br = if b_imm12.is_some() { MReg::XZR } else { self.get_val(b, !needs_sext) };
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

            Op::Frem | Op::Fcopysign => {
                self.uses_fp = true;
                let double = ty.lane() == Ty::F64;
                let &[first_word, second_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let lhs = self.get_val(Value(first_word), false);
                let rhs = self.get_val(Value(second_word), false);
                let Some(dst) = self.alloc_res_vreg(val, ty) else { return };
                if let Some(SplatKind::Float { elem_size }) = direct_vector_kind(ty) {
                    if op != Op::Fcopysign {
                        self.fail_unsupported(op, val, "unsupported vector floating-point operation");
                        return;
                    }
                    let sign = if double { 1u64 << 63 } else { 1u64 << 31 };
                    let bits = emit_materialize_int_const(&mut self.mfunc, sign, double);
                    emit_vec_splat_raw(&mut self.mfunc, dst, MReg::V(bits), SplatKind::Int { elem_size });
                    if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, VecAluOp::Bsl, 0, rhs, Some(lhs), None) {
                        self.fail_unsupported(op, val, what);
                    }
                    return;
                }
                let (fp_op, src) = if op == Op::Frem {
                    let target = match self.targets.intern_c_name(if double { "fmod" } else { "fmodf" }) {
                        Ok(target) => target,
                        Err(err) => {
                            self.fail(DirectIselError::Tier(err));
                            return;
                        }
                    };
                    if self.mfunc.try_push_parallel_copy(
                        &[(MReg::vec(0), lhs), (MReg::vec(1), rhs)],
                        MInstFlags::NONE,
                    ).is_none() {
                        self.fail(Self::COPY_LIMIT);
                        return;
                    }
                    self.has_calls = true;
                    emit_direct_call_site_raw(&mut self.mfunc, self.opts.call_mode, target, CallClobbers::C_ABI_ARM64);
                    (FpAluOp::Mov, MReg::vec(0))
                } else {
                    let cls = if double { VRegClass::Gpr64 } else { VRegClass::Gpr32 };
                    let magnitude = MReg::V(self.mfunc.alloc_vreg(cls));
                    let sign = MReg::V(self.mfunc.alloc_vreg(cls));
                    for (dst, rn) in [(magnitude, lhs), (sign, rhs)] {
                        self.mfunc.push_inst(
                            MOp::FpAlu { op: FpAluOp::MovToGpr, dst, rn, rm: None, ra: None, double },
                            MInstFlags::NONE,
                        );
                    }
                    let sign_bit = if double { 1u64 << 63 } else { 1u64 << 31 };
                    let magnitude_mask = sign_bit - 1;
                    let mag_bits = MReg::V(self.mfunc.alloc_vreg(cls));
                    let sign_bits = MReg::V(self.mfunc.alloc_vreg(cls));
                    for (dst, rn, imm) in [(mag_bits, magnitude, magnitude_mask), (sign_bits, sign, sign_bit)] {
                        self.mfunc.push_inst(
                            MOp::LogicalImm { dst, rn, imm, kind: LogicalKind::And, wide: double },
                            MInstFlags::NONE,
                        );
                    }
                    let merged = MReg::V(self.mfunc.alloc_vreg(cls));
                    self.mfunc.push_inst(
                        MOp::LogicalReg {
                            dst: merged, rn: mag_bits, rm: sign_bits, shift: None,
                            invert_rm: false, kind: LogicalKind::Orr, wide: double,
                        },
                        MInstFlags::NONE,
                    );
                    (FpAluOp::MovFromGpr, merged)
                };
                self.mfunc.push_inst(
                    MOp::FpAlu { op: fp_op, dst: MReg::V(dst), rn: src, rm: None, ra: None, double },
                    MInstFlags::NONE,
                );
            }

            Op::Fadd
            | Op::Fsub
            | Op::Fmul
            | Op::Fdiv
            | Op::FminNum
            | Op::FmaxNum
            | Op::Fminimum
            | Op::Fmaximum
            | Op::Fneg
            | Op::Fabs
            | Op::Sqrt
            | Op::Floor
            | Op::Ceil
            | Op::Ftrunc
            | Op::Nearest
            | Op::Fround
            | Op::Fma
            | Op::Fmuladd => {
                let DirectOpRule::FloatAlu(fp_op) = direct_op_rule(op) else {
                    self.fail_unsupported(op, val, "missing floating-point operation mapping");
                    return;
                };
                let double = ty.lane() == Ty::F64;
                let Some(dst) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid float result");
                    return;
                };
                let unary = matches!(op, Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
                    | Op::Ftrunc | Op::Nearest | Op::Fround);
                let (first_word, second_word) = if unary {
                    (data, data)
                } else if let &[first_word, second_word, ..] = extra {
                    (first_word, second_word)
                } else {
                    self.fail_unsupported(op, val, "truncated 2-word operand list");
                    return;
                };
                let rn = self.get_val(Value(first_word), false);
                if let Some(kind) = direct_vector_kind(ty) {
                    // Only rounding operations lack a native VecAluOp.
                    if !unary {
                        self.fail_unsupported(op, val, "unsupported vector rounding operation");
                        return;
                    }
                    let class = if double { VRegClass::Fp64 } else { VRegClass::Fp32 };
                    let Some(lane_count) = u8_of(ty.lanes()) else {
                        self.fail_unsupported(op, val, "invalid fixed SIMD width");
                        return;
                    };
                    for lane in 0..lane_count {
                        let input = self.mfunc.alloc_vreg(class);
                        emit_vec_extract_raw(&mut self.mfunc, input, rn, kind, lane);
                        let result = MReg::V(self.mfunc.alloc_vreg(class));
                        self.mfunc.push_inst(
                            MOp::FpAlu { op: fp_op, dst: result, rn: MReg::V(input), rm: None, ra: None, double },
                            MInstFlags::NONE,
                        );
                        let element = if lane == 0 { VecAluOp::DupElem0 } else { VecAluOp::InsElem0 { lane } };
                        if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, element, if double { 3 } else { 2 }, result, None, None) {
                            self.fail_unsupported(op, val, what);
                            return;
                        }
                    }
                    return;
                }
                let mut rm = (!unary).then(|| self.get_val(Value(second_word), false));
                let rn = if matches!(op, Op::FminNum | Op::FmaxNum) {
                    rm = rm.map(|src| quiet_numeric_operand(&mut self.mfunc, src, ty));
                    quiet_numeric_operand(&mut self.mfunc, rn, ty)
                } else {
                    rn
                };
                let ra = if fp_op == FpAluOp::Madd {
                    let Some(&third_word) = extra.get(2) else {
                        self.fail_unsupported(op, val, "missing multiply-add operand");
                        return;
                    };
                    Some(self.get_val(Value(third_word), false))
                } else {
                    None
                };
                self.mfunc.push_inst(
                    MOp::FpAlu { op: fp_op, dst: MReg::V(dst), rn, rm, ra, double },
                    MInstFlags::NONE,
                );
            }

            Op::Icmp => {
                let &[first_word, second_word, third_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 3-word operand list");
                    return;
                };
                let Some(mut cond) = IntCond::from_word(first_word) else {
                    self.fail_unsupported(op, val, "invalid icmp condition");
                    return;
                };
                let mut a = Value(second_word);
                let mut b = Value(third_word);
                let op_ty = self.columns.vals.get(a.index()).map_or(Ty::NONE, |entry| entry.ty);
                if let Some(SplatKind::Int { elem_size }) = direct_vector_kind(op_ty) {
                    let ar = self.get_val(a, false);
                    let br = self.get_val(b, false);
                    let dst = self.mfunc.alloc_vreg(VRegClass::Vec128);
                    emit_vec_icmp_raw(&mut self.mfunc, dst, cond, ar, br, elem_size);
                    let Some(mask_size) = direct_mask_size(ty) else {
                        self.fail_unsupported(op, val, "invalid icmp mask");
                        return;
                    };
                    let Some(mask) = resize_mask(&mut self.mfunc, MReg::V(dst), ty.lanes(), elem_size, mask_size) else {
                        self.fail_unsupported(op, val, "invalid mask dimensions");
                        return;
                    };
                    self.bind_alias(op, val, mask, ty);
                    return;
                }
                if op_ty == Ty::I128 {
                    let ar = self.get_i128_pair(a, true);
                    let br = self.get_i128_pair(b, true);
                    let (vf, mc) = emit_i128_icmp_flags_raw(&mut self.mfunc, &mut self.next_vflag, cond, ar, br);
                    if let Some(dst) = self.alloc_res_vreg(val, Ty::I1) {
                        emit_cset_raw(&mut self.mfunc, dst, vf, mc);
                    }
                    return;
                }
                if !is_scalar_int_or_ptr(op_ty) {
                    self.fail_unsupported(op, val, "invalid integer comparison operand");
                    return;
                }
                let bits = int_bits(op_ty);
                if self.get_const_u64(a).is_some() && self.get_const_u64(b).is_none() {
                    core::mem::swap(&mut a, &mut b);
                    cond = cond.swap();
                }
                let b_const = self.get_const_u64(b);
                let signed = crate::pass::is_signed(cond);
                let ar = self.get_val(a, false);
                let uses_imm = !(signed && bits < 32)
                    && b_const.is_some_and(|c| super::misel::encode_add_sub_imm12(c & bit_mask(bits)).is_some());
                self.folded_imms += u32::from(uses_imm);
                let br = if uses_imm { MReg::XZR } else { self.get_val(b, !(signed && bits < 32)) };
                let (vf, mc) = emit_scalar_icmp_flags_raw(
                    &mut self.mfunc,
                    &mut self.next_vflag,
                    cond,
                    ar,
                    br,
                    b_const,
                    bits,
                );
                if let Some(dst) = self.alloc_res_vreg(val, Ty::I1) {
                    emit_cset_raw(&mut self.mfunc, dst, vf, mc);
                }
            }

            Op::Fcmp => {
                self.uses_fp = true;
                let &[first_word, second_word, third_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 3-word operand list");
                    return;
                };
                let Some(fc) = FloatCond::from_word(first_word) else {
                    self.fail_unsupported(op, val, "invalid fcmp condition");
                    return;
                };
                let a = Value(second_word);
                let op_ty = self.columns.vals.get(a.index()).map_or(Ty::NONE, |entry| entry.ty);
                let double = op_ty.lane() == Ty::F64;
                let ar = self.get_val(a, false);
                let br = self.get_val(Value(third_word), false);
                let Some(dst) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid fcmp result");
                    return;
                };
                if let Some(kind) = direct_vector_kind(op_ty) {
                    let Some(elem_size) = direct_mask_size(ty) else {
                        self.fail_unsupported(op, val, "invalid fcmp mask");
                        return;
                    };
                    let class = if double { VRegClass::Fp64 } else { VRegClass::Fp32 };
                    let Some(lane_count) = u8_of(ty.lanes()) else {
                        self.fail_unsupported(op, val, "invalid fixed SIMD width");
                        return;
                    };
                    for lane in 0..lane_count {
                        let lhs = self.mfunc.alloc_vreg(class);
                        let rhs = self.mfunc.alloc_vreg(class);
                        emit_vec_extract_raw(&mut self.mfunc, lhs, ar, kind, lane);
                        emit_vec_extract_raw(&mut self.mfunc, rhs, br, kind, lane);
                        let bit = self.mfunc.alloc_vreg(VRegClass::Gpr32);
                        self.emit_fcmp_bool(bit, fc, MReg::V(lhs), MReg::V(rhs), double);
                        let mask = canonical_mask_lane(&mut self.mfunc, MReg::V(bit), elem_size);
                        let vec_op = if lane == 0 { VecAluOp::DupGen } else { VecAluOp::InsGpr { lane } };
                        if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, vec_op, elem_size, mask, None, None) {
                            self.fail_unsupported(op, val, what);
                            return;
                        }
                    }
                } else {
                    self.emit_fcmp_bool(dst, fc, ar, br, double);
                }
            }

            Op::Select => {
                let &[first_word, second_word, third_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 3-word operand list");
                    return;
                };
                let c = Value(first_word);
                let t = Value(second_word);
                let f = Value(third_word);
                if let Some(mask_size) = direct_mask_size(self.columns.vals.get(c.index()).map_or(Ty::NONE, |entry| entry.ty)) {
                    let Some(kind) = direct_vector_kind(ty) else {
                        self.fail_unsupported(op, val, "invalid vector select");
                        return;
                    };
                    let elem_size = match kind {
                        SplatKind::Int { elem_size } | SplatKind::Float { elem_size } => elem_size,
                        SplatKind::Identity128 => 4,
                    };
                    let cr = self.get_val(c, false);
                    let tr = self.get_val(t, false);
                    let fr = self.get_val(f, false);
                    let Some(mask) = resize_mask(&mut self.mfunc, cr, ty.lanes(), mask_size, elem_size) else {
                        self.fail_unsupported(op, val, "invalid mask dimensions");
                        return;
                    };
                    let Some(dst) = self.alloc_res_vreg(val, ty) else {
                        self.fail_unsupported(op, val, "invalid vector select result");
                        return;
                    };
                    if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, VecAluOp::Mov, 0, mask, None, None) {
                        self.fail_unsupported(op, val, what);
                        return;
                    }
                    if let Err(what) = emit_vec_alu_raw(&mut self.mfunc, dst, op, VecAluOp::Bsl, 0, tr, Some(fr), None) {
                        self.fail_unsupported(op, val, what);
                    }
                    return;
                }
                if ty.is_vector() || (ty == Ty::I128
                    && self.columns.vals.get(t.index()).is_some_and(|entry| entry.vreg != NONE_U32)
                    && self.columns.vals.get(f.index()).is_some_and(|entry| entry.vreg != NONE_U32))
                {
                    let cr = self.get_val(c, false);
                    let tr = self.get_val(t, false);
                    let fr = self.get_val(f, false);
                    let (_, vf) = self.push_flag_writer(
                        MOp::CmpImm { rn: cr, imm12: 0, shift12: false, wide: false }, MInstFlags::NONE,
                    );
                    let Some(dst) = self.alloc_res_vreg(val, ty) else {
                        self.fail_unsupported(op, val, "invalid Q128 select result");
                        return;
                    };
                    emit_q128_select_raw(&mut self.mfunc, dst, tr, fr, vf, MCond::Ne);
                    return;
                }
                if ty == Ty::I128 {
                    let cr = self.get_val(c, false);
                    let tr = self.get_i128_pair(t, true);
                    let fr = self.get_i128_pair(f, true);
                    let dst = self.alloc_i128_pair(val);
                    let (_, vf) = self.push_flag_writer(
                        MOp::CmpImm { rn: cr, imm12: 0, shift12: false, wide: false }, MInstFlags::NONE,
                    );
                    for (dst, rn, rm) in [(dst.0, tr.0, fr.0), (dst.1, tr.1, fr.1)] {
                        let mi = self.mfunc.push_inst(
                            MOp::Csel { dst: MReg::V(dst), rn, rm, cond: MCond::Ne, wide: true }, MInstFlags::NONE,
                        );
                        self.mfunc.set_vflag_use(mi, vf);
                    }
                    return;
                }
                if !is_supported_scalar(ty) {
                    self.fail_unsupported(op, val, "invalid scalar select type");
                    return;
                }
                let cr = self.get_val(c, false);
                let tr = self.get_val(t, !is_scalar_fp(ty));
                let fr = self.get_val(f, !is_scalar_fp(ty));
                let (_, vf) = self.push_flag_writer(
                    MOp::CmpImm { rn: cr, imm12: 0, shift12: false, wide: false },
                    MInstFlags::NONE,
                );
                let Some(dst) = self.alloc_res_vreg(val, ty) else {
                    return;
                };
                let mi = if is_scalar_fp(ty) {
                    self.uses_fp = true;
                    self.mfunc.push_inst(
                        MOp::Fcsel { dst: MReg::V(dst), rn: tr, rm: fr, cond: MCond::Ne, double: ty == Ty::F64 },
                        MInstFlags::NONE,
                    )
                } else {
                    self.mfunc.push_inst(
                        MOp::Csel { dst: MReg::V(dst), rn: tr, rm: fr, cond: MCond::Ne, wide: int_bits(ty) == 64 },
                        MInstFlags::NONE,
                    )
                };
                self.mfunc.set_vflag_use(mi, vf);
            }

            Op::Sext | Op::Zext | Op::Trunc | Op::Bitcast | Op::SitoFp | Op::UitoFp
            | Op::FptoSi | Op::FptoUi | Op::Fpext | Op::Fptrunc => {
                self.lower_conversion(val, op, flags, Value(data), ty);
            }

            Op::Load => {
                let ptr = Value(extra.first().copied().unwrap_or(0));
                let off = extra.get(1).copied().unwrap_or(0).cast_signed();
                let Some(mem_ty) = direct_mem_ty(ty) else {
                    self.fail_unsupported(op, val, "invalid load");
                    return;
                };
                let Some(size) = mem_size_for_ty(mem_ty) else {
                    self.fail_unsupported(op, val, "invalid load width");
                    return;
                };
                let (addr, slot) = self.memory_addr(ptr, i64::from(off), size);
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    if let Some((slot, disp)) = slot {
                        let inst = MInst(u32_of(self.mfunc.ops.len()).unwrap_or(NONE_U32));
                        with alloc = self.columns.alloc { self.columns.slot_mem_fixups.push(SlotMemFixup { inst, slot, disp, size }); }
                    }
                    let raw = if mem_ty == ty { dst } else { self.mfunc.alloc_vreg(VRegClass::Gpr64) };
                    emit_scalar_load_raw(&mut self.mfunc, raw, addr, mem_ty, flags.contains(Flags::VOLATILE));
                    if mem_ty != ty {
                        emit_vec_splat_raw(&mut self.mfunc, dst, MReg::V(raw), SplatKind::Int { elem_size: 3 });
                    }
                }
            }

            Op::Store => {
                let v = Value(extra.first().copied().unwrap_or(0));
                let ptr = Value(extra.get(1).copied().unwrap_or(0));
                let off = extra.get(2).copied().unwrap_or(0).cast_signed();
                let val_ty = self.columns.vals.get(v.index()).map_or(Ty::NONE, |e| e.ty);
                // Volatile stores must retain the single Q-width access.
                if val_ty == Ty::I128 && !flags.contains(Flags::VOLATILE) && self.columns.vals.get(v.index()).is_some_and(|entry| entry.vreg == NONE_U32) {
                    let pair = self.get_i128_pair(v, true);
                    for (src, disp) in [(pair.0, i64::from(off)), (pair.1, i64::from(off) + 8)] {
                        let (addr, slot) = self.memory_addr(ptr, disp, MemSize::X64);
                        if let Some((slot, disp)) = slot {
                            let inst = MInst(u32_of(self.mfunc.ops.len()).unwrap_or(NONE_U32));
                            with alloc = self.columns.alloc { self.columns.slot_mem_fixups.push(SlotMemFixup { inst, slot, disp, size: MemSize::X64 }); }
                        }
                        emit_scalar_store_raw(&mut self.mfunc, src, addr, Ty::I64, flags.contains(Flags::VOLATILE));
                    }
                    return;
                }
                let Some(mem_ty) = direct_mem_ty(val_ty) else {
                    self.fail_unsupported(op, val, "invalid store");
                    return;
                };
                let Some(size) = mem_size_for_ty(mem_ty) else {
                    self.fail_unsupported(op, val, "invalid store width");
                    return;
                };
                let vr = self.get_val(v, is_scalar_int_or_ptr(val_ty));
                let vr = if mem_ty == val_ty {
                    vr
                } else {
                    let raw = self.mfunc.alloc_vreg(VRegClass::Gpr64);
                    emit_vec_extract_raw(&mut self.mfunc, raw, vr, SplatKind::Int { elem_size: 3 }, 0);
                    MReg::V(raw)
                };
                let (addr, slot) = self.memory_addr(ptr, i64::from(off), size);
                if size.is_fp_or_vec() {
                    self.uses_fp = true;
                }
                if let Some((slot, disp)) = slot {
                    let inst = MInst(u32_of(self.mfunc.ops.len()).unwrap_or(NONE_U32));
                    with alloc = self.columns.alloc { self.columns.slot_mem_fixups.push(SlotMemFixup { inst, slot, disp, size }); }
                }
                emit_scalar_store_raw(&mut self.mfunc, vr, addr, mem_ty, flags.contains(Flags::VOLATILE));
            }

            Op::Memcpy | Op::Memmove | Op::Memset => {
                let proof = match flags.bulk_access() {
                    BulkAccess::Plain(proof) => proof,
                    BulkAccess::Volatile => {
                        self.fail_unsupported(op, val, "volatile bulk memory operation");
                        return;
                    }
                };
                let dst_v = Value(extra.first().copied().unwrap_or(0));
                let src_v = Value(extra.get(1).copied().unwrap_or(0));
                let len_v = Value(extra.get(2).copied().unwrap_or(0));
                let const_len = self.get_const_u64(len_v);
                if const_len == Some(0) {
                    return;
                }
                let limit = if op == Op::Memmove { INLINE_MEMMOVE_MAX } else { INLINE_BULK_MAX };
                let inline_len = const_len.filter(|&n| n <= limit);
                if let Some(n) = inline_len {
                    let dst_r = self.get_val(dst_v, false);
                    self.uses_fp |= n >= 16;
                    if op == Op::Memset {
                        let byte_const = self.get_const_u64(src_v);
                        let byte_reg = if byte_const.is_some() { MReg::XZR } else { self.get_val(src_v, true) };
                        emit_const_memset_inline_raw(&mut self.mfunc, dst_r, byte_reg, byte_const, n);
                    } else {
                        let src_r = self.get_val(src_v, false);
                        if op == Op::Memcpy {
                            emit_const_memcpy_inline_raw(&mut self.mfunc, dst_r, src_r, n);
                        } else if let Err(what) = emit_const_memmove_inline_raw(&mut self.mfunc, dst_r, src_r, n) {
                            self.fail_unsupported(op, val, what);
                        }
                    }
                } else {
                    let name = if op == Op::Memcpy { "memcpy" } else if op == Op::Memmove { "memmove" } else { "memset" };
                    self.emit_c_bulk_call_direct(proof, name, dst_v, src_v, len_v);
                }
            }

            Op::Memcmp => {
                let proof = match flags.bulk_access() {
                    BulkAccess::Plain(proof) => proof,
                    BulkAccess::Volatile => {
                        self.fail_unsupported(op, val, "volatile bulk memory operation");
                        return;
                    }
                };
                let a_v = Value(extra.first().copied().unwrap_or(0));
                let b_v = Value(extra.get(1).copied().unwrap_or(0));
                let len_v = Value(extra.get(2).copied().unwrap_or(0));
                let Some(dst) = self.alloc_res_vreg(val, ty) else {
                    self.fail_unsupported(op, val, "invalid scalar result");
                    return;
                };
                if self.get_const_u64(len_v) == Some(0) {
                    self.mfunc.push_inst(
                        MOp::MovImm { dst: MReg::V(dst), imm: 0, wide: false },
                        MInstFlags::NONE,
                    );
                } else if self.emit_c_bulk_call_direct(proof, "memcmp", a_v, b_v, len_v) {
                    self.mfunc.push_inst(
                        MOp::Mov { dst: MReg::V(dst), src: MReg::p(PReg::X0), wide: false },
                        MInstFlags::NONE,
                    );
                }
            }

            Op::AtomicLoad => {
                let Some(size) = mem_size_for_ty(ty) else {
                    self.fail_unsupported(op, val, "invalid atomic width");
                    return;
                };
                let ptr_r = self.get_val(Value(data), false);
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_atomic_load_raw(&mut self.mfunc, dst, ptr_r, size, int_bits(ty), flags);
                }
            }

            Op::AtomicStore => {
                let v = Value(extra.first().copied().unwrap_or(0));
                let ptr = Value(extra.get(1).copied().unwrap_or(0));
                let val_ty = self.columns.vals.get(v.index()).map_or(Ty::NONE, |e| e.ty);
                let Some(size) = mem_size_for_ty(val_ty) else {
                    self.fail_unsupported(op, val, "invalid atomic width");
                    return;
                };
                let val_r = self.get_val(v, true);
                let ptr_r = self.get_val(ptr, false);
                emit_atomic_store_raw(&mut self.mfunc, val_r, ptr_r, size, int_bits(val_ty), flags);
            }

            Op::AtomicRmw => {
                let Some(size) = mem_size_for_ty(ty) else {
                    self.fail_unsupported(op, val, "invalid atomic width");
                    return;
                };
                let &[first_word, ..] = extra else {
                    self.fail_unsupported(op, val, "truncated 1-word operand list");
                    return;
                };
                let Some(kind) = AtomicRmw::from_word(first_word) else {
                    self.fail_unsupported(op, val, "invalid atomic operation");
                    return;
                };
                let ptr = Value(extra.get(1).copied().unwrap_or(0));
                let v = Value(extra.get(2).copied().unwrap_or(0));
                let ptr_r = self.get_val(ptr, false);
                let val_r = self.get_val(v, true);
                let has_lse = (self.opts.machine.features & Machine::LSE) != 0;
                if let Some(dst) = self.alloc_res_vreg(val, ty) {
                    emit_atomic_rmw_raw(
                        &mut self.mfunc,
                        &mut self.cur_mblk,
                        &mut self.next_vflag,
                        |mf| mf.new_block(false),
                        dst,
                        kind,
                        ptr_r,
                        val_r,
                        size,
                        int_bits(ty),
                        flags,
                        has_lse,
                    );
                }
            }

            Op::Cmpxchg => {
                let ptr = Value(extra.first().copied().unwrap_or(0));
                let exp = Value(extra.get(1).copied().unwrap_or(0));
                let new_v = Value(extra.get(2).copied().unwrap_or(0));
                let val_ty = self.columns.vals.get(exp.index()).map_or(Ty::NONE, |e| e.ty);
                let Some(size) = mem_size_for_ty(val_ty) else {
                    self.fail_unsupported(op, val, "invalid atomic width");
                    return;
                };
                let vbits = int_bits(val_ty);
                let old_cls = if vbits == 64 { VRegClass::Gpr64 } else { VRegClass::Gpr32 };
                let (old_v, ok_v) = self.alloc_pair_results(val, old_cls, VRegClass::Gpr32);
                let ptr_r = self.get_val(ptr, false);
                let exp_raw = self.get_val(exp, true);
                let new_r = self.get_val(new_v, true);
                let has_lse = (self.opts.machine.features & Machine::LSE) != 0;
                emit_cmpxchg_raw(
                    &mut self.mfunc,
                    &mut self.cur_mblk,
                    &mut self.next_vflag,
                    |mf| mf.new_block(false),
                    old_v,
                    ok_v,
                    ptr_r,
                    exp_raw,
                    new_r,
                    size,
                    vbits,
                    flags,
                    has_lse,
                );
            }

            Op::StackSave => {
                if let Some(dst) = self.alloc_res_vreg(val, Ty::PTR) {
                    self.mfunc.push_inst(MOp::MovSp { dst: MReg::V(dst), src: MReg::SP }, MInstFlags::PINNED);
                }
            }

            Op::StackRestore => {
                let saved = self.get_val(Value(data), false);
                self.mfunc.push_inst(
                    MOp::MovSp { dst: MReg::SP, src: saved },
                    MInstFlags::PINNED.union(MInstFlags::MEM_WRITE),
                );
            }

            Op::Fence => {
                emit_fence_raw(&mut self.mfunc, flags);
            }

            Op::TlsAddr => {
                let Some(ref_rec) = tables.refs.get(RefId(data).index()) else {
                    self.fail_unsupported(op, val, "tls_addr ref out of bounds");
                    return;
                };
                if RefKind::from_word(ref_rec.kind) != Some(RefKind::Tls) {
                    self.fail_unsupported(op, val, "non-tls tls_addr");
                    return;
                }
                let Some(res_v) = self.alloc_res_vreg(val, Ty::PTR) else {
                    return;
                };
                match emit_tls_addr_raw(
                    &mut self.mfunc,
                    &mut self.cur_mblk,
                    &mut self.next_vflag,
                    |mf, _| mf.new_block(false),
                    &mut self.targets,
                    self.names,
                    self.opts.machine.os,
                    val.index(),
                    ref_rec.place,
                    res_v,
                ) {
                    Ok(calls) => self.has_calls |= calls,
                    Err(e) => self.fail(DirectIselError::Tier(e)),
                }
            }

            Op::DataAddr => {
                let ref_rec = tables.reference(RefId(data));
                let Some(dst) = self.alloc_res_vreg(val, Ty::PTR) else {
                    return;
                };
                match RefKind::from_word(ref_rec.kind) {
                    Some(RefKind::Static) => {
                        match self.targets.intern_outside(
                            Outside::Static(ref_rec.place),
                            Space::Static,
                            true,
                            self.names,
                            val.index(),
                        ) {
                            Ok(t) => emit_got_load_addr_raw(&mut self.mfunc, dst, t),
                            Err(e) => self.fail(DirectIselError::Tier(e)),
                        }
                    }
                    Some(RefKind::Vtable) => {
                        match self.targets.intern_outside(
                            Outside::Vtable(ref_rec.place),
                            Space::Vtable,
                            false,
                            self.names,
                            val.index(),
                        ) {
                            Ok(t) => emit_got_load_addr_raw(&mut self.mfunc, dst, t),
                            Err(e) => self.fail(DirectIselError::Tier(e)),
                        }
                    }
                    Some(RefKind::Data) => match self.place_data_row(ref_rec.place, val, tables) {
                        Ok(off) => emit_relro_addr_raw(&mut self.mfunc, dst, off),
                        Err(e) => self.fail(e),
                    },
                    Some(RefKind::Func | RefKind::Tls) | None => self.fail_unsupported(op, val, "unsupported data_addr kind"),
                }
            }

            Op::FuncAddr => {
                let ref_rec = tables.reference(RefId(data));
                match self.targets.intern_outside_func(ref_rec.place, self.names) {
                    Ok(target) => {
                        if let Some(dst) = self.alloc_res_vreg(val, Ty::PTR) {
                            emit_got_load_addr_raw(&mut self.mfunc, dst, target);
                        }
                    }
                    Err(e) => self.fail(DirectIselError::Tier(e)),
                }
            }

            Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect => {
                let callee_word = extra.first().copied().unwrap_or(0);
                let sig_id = SigId(extra.get(1).copied().unwrap_or(0));
                let n_args = to_idx(extra.get(2).copied().unwrap_or(0));
                let arg_words = extra.get(3..3 + n_args).unwrap_or(&[]);
                let indirect = matches!(op, Op::CallIndirect | Op::TailCallIndirect);
                self.lower_call_direct(val, op, indirect, callee_word, sig_id, arg_words, ty, tables);
            }

            Op::Project => {
                let src = Value(extra.first().copied().unwrap_or(0));
                let field = to_idx(extra.get(1).copied().unwrap_or(0));
                let Some(&entry) = self.columns.vals.get(src.index()) else {
                    self.fail(Self::missing_value(src));
                    return;
                };
                if matches!(entry.payload, ValPayload::Pair(..)) && entry.ty.compound_row().is_some() {
                    match field {
                        0 => {
                            if let Some(dst) = self.columns.vals.get_mut(val.index()) {
                                dst.payload = entry.payload;
                            } else {
                                self.fail(Self::missing_value(val));
                            }
                        }
                        1 => {
                            self.bind_alias(op, val, MReg::V(VReg(entry.vreg)), ty);
                        }
                        _ => self.fail_unsupported(op, val, "project field out of bounds"),
                    }
                    return;
                }
                let ValPayload::CallReturns(base) = entry.payload else {
                    self.fail_unsupported(op, val, "project of non-multi-return source");
                    return;
                };
                let Some(&v) = self.columns.call_ret_vregs.get(to_idx(base) + field) else {
                    self.fail_unsupported(op, val, "project field out of bounds");
                    return;
                };
                self.bind_alias(op, val, MReg::V(v), ty);
            }

            Op::Jump => {
                let target_blk = Block(extra.first().copied().unwrap_or(0));
                let argc = to_idx(extra.get(1).copied().unwrap_or(0));
                let arg_words = extra.get(2..2 + argc).unwrap_or(&[]);
                let alloc = self.columns.alloc;
                let mut pairs = LinearGuard::new(cap::Vec::<(MReg, MReg)>::new(), |v| v.drop_with(alloc));
                if !self.collect_edge_copies(target_blk, arg_words, op, val, &mut pairs) {
                    return;
                }
                if !pairs.is_empty()
                    && self.mfunc.try_push_parallel_copy(&pairs, MInstFlags::NONE).is_none()
                {
                    self.fail(Self::COPY_LIMIT);
                    return;
                }
                let target_mblk = self.columns.block_mblocks.get(target_blk.index()).copied().unwrap_or(MBlock(0));
                self.mfunc.push_inst(MOp::B { target: target_mblk }, MInstFlags::TERMINATOR);
            }

            Op::Br => {
                let cond_val = Value(extra.first().copied().unwrap_or(0));
                let then_blk = Block(extra.get(1).copied().unwrap_or(0));
                let then_argc = to_idx(extra.get(2).copied().unwrap_or(0));
                let then_args = extra.get(3..3 + then_argc).unwrap_or(&[]);
                let else_base = 3 + then_argc;
                let else_blk = Block(extra.get(else_base).copied().unwrap_or(0));
                let else_argc = to_idx(extra.get(else_base + 1).copied().unwrap_or(0));
                let else_args = extra.get(else_base + 2..else_base + 2 + else_argc).unwrap_or(&[]);

                let alloc = self.columns.alloc;
                let mut then_pairs = LinearGuard::new(cap::Vec::<(MReg, MReg)>::new(), |v| v.drop_with(alloc));
                let mut else_pairs = LinearGuard::new(cap::Vec::<(MReg, MReg)>::new(), |v| v.drop_with(alloc));
                if !self.collect_edge_copies(then_blk, then_args, op, val, &mut then_pairs)
                    || !self.collect_edge_copies(else_blk, else_args, op, val, &mut else_pairs)
                {
                    return;
                }
                let then_mblk_raw = self.columns.block_mblocks.get(then_blk.index()).copied().unwrap_or(MBlock(0));
                let else_mblk_raw = self.columns.block_mblocks.get(else_blk.index()).copied().unwrap_or(MBlock(0));

                let then_mblk = if then_pairs.is_empty() {
                    then_mblk_raw
                } else {
                    self.queue_edge_split(then_mblk_raw, &then_pairs)
                };
                let else_mblk = if else_pairs.is_empty() {
                    else_mblk_raw
                } else {
                    self.queue_edge_split(else_mblk_raw, &else_pairs)
                };

                let cr = self.get_val(cond_val, false);
                self.mfunc.push_inst(
                    MOp::Cbnz { rt: cr, target: then_mblk, wide: false },
                    MInstFlags::TERMINATOR,
                );
                self.mfunc.push_inst(MOp::B { target: else_mblk }, MInstFlags::TERMINATOR);
            }

            Op::Switch => {
                let scrut = Value(extra.first().copied().unwrap_or(0));
                let scrut_ty = self.columns.vals.get(scrut.index()).map_or(Ty::NONE, |e| e.ty);
                let scrut_words = to_idx(scrut_ty.const_words());
                let def_blk = Block(extra.get(1).copied().unwrap_or(0));
                let def_argc = to_idx(extra.get(2).copied().unwrap_or(0));
                let def_args = extra.get(3..3 + def_argc).unwrap_or(&[]);
                let mut pos = 3 + def_argc;
                let n_cases = to_idx(extra.get(pos).copied().unwrap_or(0));
                pos += 1;

                let bits = int_bits(scrut_ty);
                let wide = bits == 64;
                let (sr, sr_hi) = if scrut_ty == Ty::I128 {
                    let (lo, hi) = self.get_i128_pair(scrut, true);
                    (lo, Some(hi))
                } else {
                    (self.get_val(scrut, false), None)
                };
                let alloc = self.columns.alloc;
                let mut pairs = LinearGuard::new(cap::Vec::<(MReg, MReg)>::new(), |v| v.drop_with(alloc));

                for _ in 0..n_cases {
                    let mut case_val = 0u128;
                    for w_idx in (0..scrut_words).rev() {
                        let w = extra.get(pos + w_idx).copied().unwrap_or(0);
                        case_val = (case_val << 32) | u128::from(w);
                    }
                    pos += scrut_words;
                    let c_blk = Block(extra.get(pos).copied().unwrap_or(0));
                    pos += 1;
                    let c_argc = to_idx(extra.get(pos).copied().unwrap_or(0));
                    pos += 1;
                    let c_args = extra.get(pos..pos + c_argc).unwrap_or(&[]);
                    pos += c_argc;

                    if !self.collect_edge_copies(c_blk, c_args, op, val, &mut pairs) {
                        return;
                    }
                    let c_mblk_raw = self.columns.block_mblocks.get(c_blk.index()).copied().unwrap_or(MBlock(0));
                    let c_mblk = if pairs.is_empty() {
                        c_mblk_raw
                    } else {
                        self.queue_edge_split(c_mblk_raw, &pairs)
                    };
                    let case_lo = case_val.truncate_to::<u64>();
                    let masked = case_lo & bit_mask(bits);
                    let vf = if let Some(sr_hi) = sr_hi {
                        let const_reg = |mf: &mut MFunc<'a>, word| {
                            if word == 0 { MReg::XZR }
                            else { MReg::V(emit_materialize_int_const(mf, word, true)) }
                        };
                        let lo = const_reg(&mut self.mfunc, case_lo);
                        let hi = const_reg(&mut self.mfunc, (case_val >> 64).truncate_to::<u64>());
                        emit_i128_icmp_flags_raw(
                            &mut self.mfunc, &mut self.next_vflag, IntCond::Eq, (sr, sr_hi), (lo, hi),
                        ).0
                    } else if let Some((imm12, shift12)) = super::misel::encode_add_sub_imm12(masked) {
                        self.folded_imms += 1;
                        self.push_flag_writer(MOp::CmpImm { rn: sr, imm12, shift12, wide }, MInstFlags::NONE).1
                    } else {
                        let cv = emit_materialize_int_const(&mut self.mfunc, masked, wide);
                        self.push_flag_writer(
                            MOp::CmpReg { rn: sr, rm: MReg::V(cv), shift: None, wide },
                            MInstFlags::NONE,
                        ).1
                    };
                    let br = self.mfunc.push_inst(
                        MOp::BCond { cond: MCond::Eq, target: c_mblk },
                        MInstFlags::TERMINATOR,
                    );
                    self.mfunc.set_vflag_use(br, vf);
                    self.split_fallthrough();
                }

                if !self.collect_edge_copies(def_blk, def_args, op, val, &mut pairs) {
                    return;
                }
                if !pairs.is_empty()
                    && self.mfunc.try_push_parallel_copy(&pairs, MInstFlags::NONE).is_none()
                {
                    self.fail(Self::COPY_LIMIT);
                    return;
                }
                let def_mblk = self.columns.block_mblocks.get(def_blk.index()).copied().unwrap_or(MBlock(0));
                self.mfunc.push_inst(MOp::B { target: def_mblk }, MInstFlags::TERMINATOR);
            }

            Op::Return => {
                let n_rets = to_idx(extra.first().copied().unwrap_or(0));
                let ret_words = extra.get(1..1 + n_rets).unwrap_or(&[]);
                let alloc = self.columns.alloc;
                let mut pairs = LinearGuard::new(cap::Vec::<(MReg, MReg)>::new(), |v| v.drop_with(alloc));
                let mut gr: u8 = 0;
                let mut fr: u8 = 0;
                let rets = tables.sig(self.entry_sig_id).rets;
                if rets.len() != ret_words.len() || rets.iter().zip(ret_words)
                    .any(|(ret, &w)| self.columns.vals.get(to_idx(w)).is_none_or(|entry| Ty(ret.ty) != entry.ty))
                {
                    self.fail_unsupported(op, val, "return values differ from entry signature");
                    return;
                }
                for (&w, ret) in ret_words.iter().zip(rets) {
                    let rv = Value(w);
                    let rty = self.columns.vals.get(rv.index()).map_or(Ty::NONE, |e| e.ty);
                    if rty == Ty::I128 {
                        let (lo, hi) = self.get_i128_pair(rv, true);
                        with alloc = alloc {
                            pairs.push((MReg::gpr(gr), lo));
                            pairs.push((MReg::gpr(gr + 1), hi));
                        }
                        gr += 2;
                        continue;
                    }
                    if is_scalar_fp(rty) || rty.is_vector() {
                        self.uses_fp = true;
                        let sr = self.get_val(rv, false);
                        with alloc = alloc { pairs.push((MReg::vec(fr), sr)); }
                        fr += 1;
                    } else {
                        let sr = self.outgoing_value(rv, ret);
                        with alloc = alloc { pairs.push((MReg::gpr(gr), sr)); }
                        gr += 1;
                    }
                }
                if !pairs.is_empty()
                    && self.mfunc.try_push_parallel_copy(&pairs, MInstFlags::NONE).is_none()
                {
                    self.fail(Self::COPY_LIMIT);
                    return;
                }
                self.mfunc.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
            }

            Op::Unreachable => {
                // This sink sees every unreachable in LIR order before pruning dead blocks.
                let Some(trap_idx) = u32_of(self.columns.trap_kinds.len()) else {
                    self.fail_unsupported(op, val, "too many trap rows");
                    return;
                };
                with alloc = self.columns.alloc { self.columns.trap_kinds.push((TrapKind::Intrinsic, trap_idx, Held::Unknown)); }
                let Some(imm) = u16_of(BRK_UNREACHABLE) else {
                    self.fail_unsupported(op, val, "unreachable code exceeds BRK imm16");
                    return;
                };
                let brk = self.mfunc.push_inst(
                    MOp::Brk { imm },
                    MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP).union(MInstFlags::COLD),
                );
                self.mfunc.attach_note(brk, MNoteKind::Trap { trap_idx });
            }

            Op::Trap => {
                let Some(imm) = u16_of(data) else {
                    self.fail_unsupported(op, val, "trap code exceeds BRK imm16");
                    return;
                };
                self.mfunc.push_inst(
                    MOp::Brk { imm },
                    MInstFlags::TERMINATOR.union(MInstFlags::MAY_TRAP).union(MInstFlags::COLD),
                );
            }

            Op::TargetIntrinsic
            | Op::FrameAddress
            | Op::ReturnAddress
            | Op::StackPointer
            | Op::DynAlloca
            | Op::Asm
            | Op::AsmBr
            | Op::Invoke
            | Op::InvokeIndirect
            | Op::Resume
            | Op::Suspend
            | Op::Cancelled
            | Op::MaskedLoad
            | Op::MaskedStore
            | Op::Gather
            | Op::Scatter
            | Op::AddrSpaceCast
            | Op::GpuBarrier
            | Op::SubgroupOp
            | Op::GpuBuiltin
            | Op::GpuDiscard
            | Op::GpuDeriv
            | Op::TexSample
            | Op::RayQuery => {
                self.fail_unsupported(op, val, "outside DirectFastIselSink cold scalar subset");
            }
        }
    }

    fn value_ty(&self, val: Value) -> Ty {
        self.columns.vals.get(val.index()).map_or(Ty::NONE, |e| e.ty)
    }

    fn value_count(&self) -> u32 {
        u32_of(self.columns.vals.len()).unwrap_or(u32::MAX)
    }

    fn finish(self, _tables: LirTables<A>, _places: &[u32]) -> Result<Self::Out, BuildError> {
        Ok(self.finish_selection())
    }
}

impl<'a> DirectFastIselSink<'a> {
    /// Finish after consuming the instruction stream and its borrowed tables.
    pub fn finish_selection(mut self) -> Result<DirectIselOut<'a>, DirectIselError> {
        if let Some(err) = self.error {
            return Err(err);
        }
        if self.cur_block_open {
            self.mfunc.end_block(self.cur_mblk);
            self.cur_block_open = false;
        }
        if self.mfunc.block_order.is_empty() {
            return Err(DirectIselError::UnsupportedOp {
                op: Op::Return,
                inst: 0,
                what: "empty function with no begun blocks",
            });
        }

        // 1. Finalize blocks, color disjoint/dead local stack slots, and resolve deferred address
        //    recipes with both the colored slot layout and the outgoing argument area known.
        self.emit_deferred_blocks()?;
        self.prune_unreachable_mblocks();
        self.pack_slots_colored()?;
        // Slot offsets are relative to the end of the outgoing area. Preserve
        // their alignment after the prologue dynamically aligns SP.
        self.max_outgoing_args = align_up_u32(self.max_outgoing_args, self.most_slot_align)
            .ok_or(DirectIselError::Tier(TierError::TooLarge {
                tier: TierName::Optimizer,
                what: "aligned outgoing argument area",
            }))?;
        let slot_fixups_patched = self.resolve_deferred_defs()?;
        self.mfunc.rebuild_cfg(self.columns.alloc);

        let spill_base_off = match self
            .max_outgoing_args
            .checked_add(self.slots_cursor)
            .and_then(|v| align_up_u32(v, 16))
        {
            Some(v) => v,
            None => {
                return Err(DirectIselError::Tier(TierError::TooLarge {
                    tier: TierName::Optimizer,
                    what: "stack frame",
                }));
            }
        };

        // 2. Bind per-call IPRA CallClobbers & run single-pass bitmask fast register allocator.
        let mfunc_call_clobbers = match bind_call_clobbers(&self.mfunc, self.columns.alloc) {
            Ok(c) => c,
            Err(e) => return Err(DirectIselError::Tier(e)),
        };
        let mut mverify_runs: u32 = 0;
        let mra_opts = MRaOpts {
            // Dynamically aligned frames restore SP from X29 even in leaf functions.
            allow_x29_leaf: self.opts.machine.os != Os::Windows && !self.has_calls && !self.uses_fp && self.most_slot_align <= 16,
            scratch_gpr_order: self.opts.scratch_gpr_order,
            block_weights: &[],
            call_clobbers: mfunc_call_clobbers.as_slice(),
            spill_base_off,
            spill_base_reg: PReg::Sp,
            fast_mode: true,
            reserved_gprs: 0,
            verify_ir: self.opts.verify_intermediate,
        };
        if self.opts.verify_intermediate {
            mverify_runs += 2;
        }
        let allocation = match self.opts.ra_mode {
            DirectRaMode::LegacyFast => {
                allocate_mfunc_fast_with_traffic(&mut self.mfunc, mra_opts, self.columns.alloc)
            }
            DirectRaMode::TpdeRefcount | DirectRaMode::TpdeNoLastUseFree => allocate_mfunc_tpde_forward(
                &mut self.mfunc,
                mra_opts,
                self.opts.ra_mode == DirectRaMode::TpdeRefcount,
                self.columns.alloc,
            ),
        };
        let (mra_out, traffic) = match allocation {
            Ok(o) => o,
            Err(e) => return Err(DirectIselError::Tier(map_mra_err(e, true, None))),
        };

        // 3. Insert exact AAPCS64 prologue/epilogue & patch incoming stack-arg offsets.
        let frame_info = match insert_prologue_epilogue(
            &mut self.mfunc,
            &mra_out,
            spill_base_off,
            self.most_slot_align,
            self.has_calls,
            false,
            false,
            self.opts.preserve_all_cold,
            self.ret_gpr_mask,
            self.ret_fp_mask,
            &self.columns.incoming_stack_params,
            self.columns.alloc,
        ) {
            Ok(f) => f,
            Err(e) => return Err(DirectIselError::Tier(e)),
        };

        // 4. Mandatory PostRa structural verification + 1-pass preverified binary encoding.
        mverify_runs += 1;
        if let Err(e) = mverify(&self.mfunc) {
            return Err(DirectIselError::Tier(mverify_refusal(VerifyStage::PostRa, e, None)));
        }
        let encoded = match mencode_preverified(&self.mfunc, self.columns.alloc) {
            Ok(e) => e,
            Err(e) => return Err(DirectIselError::Tier(map_encode_err(e))),
        };

        // 5. Assemble final `Emitted<'a>` code record.
        let emitted = match build_emitted(
            &self.mfunc,
            &encoded,
            frame_info.layout,
            self.targets,
            self.relro,
            &self.columns.trap_kinds,
            &[],
            &[],
            &[],
            &[],
            &[],
            None,
            0,
            self.columns.alloc,
        ) {
            Ok(em) => em,
            Err(e) => return Err(DirectIselError::Tier(e)),
        };

        Ok(DirectIselOut {
            emitted,
            clobbers: frame_info.final_clobbers,
            stats: DirectIselStats {
                mra: mra_out.stats,
                mverify_runs,
                lir_ops_streamed: self.lir_ops_streamed,
                lir_op_allocs: 0,
                verified_func_materializations: 0,
                func_sink_op_block_allocs: 0,
                slot_fixups_patched,
                spills: traffic.spills,
                reloads: traffic.reloads,
                spill_slots: mra_out.stats.spill_slots_used,
                spill_bytes: mra_out.spill_bytes,
                frame_bytes: frame_info.layout.stack_drop().bytes(),
                freed_on_last_use: traffic.freed_on_last_use,
                recycled_spill_slots: traffic.recycled_spill_slots,
                folded_addrs: self.folded_addrs,
                folded_imms: self.folded_imms,
            },
        })
    }
}

// -----------------------------------------------------------------------------
// Rule 23 Causal Proof + Native ARM64 Execution Equivalence + Allocation/Timing Bench
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok, must_ok_msg, must_some, must_some_msg};
    use core::alloc::{AllocError, Allocator, Layout};
    use core::cell::Cell;
    use core::ptr::NonNull;

    use blaze_lir::{
        BlockKind, Builder, Flags, Full, IntCond, LirSink, Op, Sink, Ty, Value, VerifiedFunc,
        builder::{MemAttrs, Param, Variadic},
        func::{Conv, Head, LirTables, ParamFactsRec, ParamKind, ParamRec, RefKind, Sig, SlotId, SlotKind, SlotRec},
    };
    use blaze_own::{Alloc, DropWith, Int, LinearGuard, cap, testing::heap};
    use blaze_tier::{Arch, Machine, Named, Names, Os, Outside, RoutinePlaces};

    use super::{
        DirectFastIselSink, DirectIselError, DirectIselOpts, DirectIselOut, direct_call_admission,
        direct_entry_admission, direct_op_admission, direct_slot_admitted,
    };
    use crate::opt::CallMode;
    use crate::opt::misel::{MIseOpts, emit_mfunc_ssa_a64_with_verify};

    #[test]
    fn direct_numeric_conversion_matrix() {
        let alloc = heap().alloc();
        let check = |op: Op, src: Ty, dst: Ty, flags: Flags| {
            assert_eq!(
                direct_op_admission(op, dst, 0, &[], |_| src, false),
                Ok(()), "{op:?} {src} -> {dst}",
            );
            let out = compile_via_direct_sink_with_machine(MAC_A64, CallMode::GotSlot, |b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(src)], &[Param::of(dst)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let input = b.param(src);
                let result = b.convert(op, flags, dst, input);
                b.ret(&[result]);
            }, alloc);
            assert!(out.stats.mverify_runs > 0 && !out.emitted.code.is_empty(), "{op:?} {src} -> {dst}");
        };

        // Derive pairs from LIR widths independently of the selector's admission predicates.
        let mut types = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        for scalar in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128, Ty::F32, Ty::F64, Ty::PTR] {
            with alloc = alloc { types.push(scalar); }
            for lanes in [1, 2, 4, 8, 16] {
                if scalar.bits(64) * lanes <= 128 {
                    with alloc = alloc { types.push(must_some(Ty::vector(scalar.elem(), lanes))); }
                }
            }
        }
        for &src in types.iter() {
            for &dst in types.iter() {
                let (from, to) = (src.bits(64), dst.bits(64));
                if from == to && (matches!(from, 64 | 128) || (src.is_scalar() && dst.is_scalar())) {
                    check(Op::Bitcast, src, dst, Flags::NONE);
                }
                if src.form() != dst.form() || src.lanes() != dst.lanes() {
                    continue;
                }
                if src.is_int() && dst.is_float() {
                    for op in [Op::SitoFp, Op::UitoFp] {
                        check(op, src, dst, Flags::NONE);
                    }
                    for op in [Op::FptoSi, Op::FptoUi] {
                        for flags in [Flags::NONE, Flags::IN_RANGE] {
                            check(op, dst, src, flags);
                        }
                    }
                } else if (src.is_int() || src.is_ptr()) && (dst.is_int() || dst.is_ptr()) && from < to {
                    check(Op::Sext, src, dst, Flags::NONE);
                    check(Op::Zext, src, dst, Flags::NONE);
                    check(Op::Trunc, dst, src, Flags::NONE);
                } else if src.is_float() && dst.is_float() && from < to {
                    check(Op::Fpext, src, dst, Flags::NONE);
                    check(Op::Fptrunc, dst, src, Flags::NONE);
                }
            }
        }
        let i32x4 = must_some(Ty::vector(Ty::I32.elem(), 4));
        let f32x2 = must_some(Ty::vector(Ty::F32.elem(), 2));
        for (op, src, dst) in [
            (Op::SitoFp, i32x4, f32x2),
            (Op::FptoUi, f32x2, Ty::I64),
            (Op::Bitcast, i32x4, f32x2),
            (Op::Sext, Ty::I64, Ty::I32),
            (Op::Zext, Ty::I32, Ty::I32),
            (Op::Trunc, Ty::I8, Ty::I16),
        ] {
            assert!(direct_op_admission(op, dst, 0, &[], |_| src, false).is_err(), "{op:?} {src} -> {dst}");
        }
    }

    #[test]
    fn direct_entry_reserves_only_declared_gpr_returns() {
        let alloc = heap().alloc();
        let returns = [Param::of(Ty::I64)];
        for (rets, mask) in [(&returns[..0], 0u32), (&returns[..], 1u32)] {
            compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[], rets);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                if rets.is_empty() {
                    b.ret(&[]);
                } else {
                    let result = b.iconst(Ty::I64, 42);
                    b.ret(&[result]);
                }
                let live = b.sink().mfunc.ret_live_gprs;
                assert_eq!(live & 0xff, mask);
                assert_eq!(live & !0xff, super::DEFAULT_RET_LIVE_GPRS & !0xff);
            }, alloc);
        }
    }

    #[test]
    fn direct_admission_checks_abi_slots_and_tls() {
        let returns = [
            ParamRec { ty: Ty::I64.0, ..ParamRec::default() },
            ParamRec { ty: Ty::I128.0, ..ParamRec::default() },
        ];
        let byval_kind = 2;
        let c_conv = 0;
        assert_eq!(ParamKind::from_byte(byval_kind), Some(ParamKind::Byval));
        assert_eq!(Conv::from_byte(c_conv), Some(Conv::C));
        let byval = [ParamRec {
            ty: Ty::PTR.0, kind: byval_kind, facts: 1, ..ParamRec::default()
        }];
        let entry = Sig { conv: c_conv, bits: 0, params: &[], rets: &returns };
        let mut tables = LirTables::new_in(Head::default(), heap().alloc());
        assert_eq!(direct_entry_admission(entry, &tables.view(), false), Ok((0b111, 0)));
        let excess_returns = [returns[1]; 5];
        assert_eq!(
            direct_entry_admission(Sig { rets: &excess_returns, ..entry }, &tables.view(), false),
            Err((Op::Return, "too many GPR return lanes")),
        );
        let call = Sig { params: &byval, rets: &[], ..entry };
        assert!(direct_entry_admission(call, &tables.view(), false).is_err());
        tables.param_facts.push(ParamFactsRec { align: 4, size: 40, ..ParamFactsRec::default() });
        assert_eq!(direct_entry_admission(call, &tables.view(), false), Ok((0, 0)));
        assert!(direct_entry_admission(call, &tables.view(), true).is_err());
        let invalid = [ParamRec { ty: Ty::I64.0, ..byval[0] }];
        assert!(direct_entry_admission(Sig { params: &invalid, ..call }, &tables.view(), false).is_err());
        assert_eq!(direct_call_admission(call, false, &tables.view(), None), Ok(()));
        assert_eq!(direct_call_admission(call, true, &tables.view(), None), Err("byval tail call argument"));
        tables.param_facts[0].align = 5;
        assert!(direct_entry_admission(call, &tables.view(), false).is_err());
        assert!(direct_call_admission(call, false, &tables.view(), None).is_err());
        assert_eq!(
            direct_call_admission(entry, false, &tables.view(), None),
            Err("i128 in a multi-return call"),
        );
        let stacked = [returns[0]; 9];
        let call = Sig { params: &stacked, rets: &[], ..entry };
        assert_eq!(
            direct_call_admission(call, true, &tables.view(), None),
            Err("stacked tail call argument"),
        );
        let excess_returns = [returns[0]; 9];
        assert_eq!(
            direct_call_admission(Sig { rets: &excess_returns, ..entry }, false, &tables.view(), None),
            Err("too many GPR return lanes"),
        );

        let temp = 0;
        let shared = 3;
        assert_eq!(SlotKind::from_byte(temp), Some(SlotKind::Temp));
        assert_eq!(SlotKind::from_byte(shared), Some(SlotKind::WorkgroupShared));
        let slot = SlotRec { size: 16, align: 12, kind: temp, pad: [0; 2] };
        assert!(direct_slot_admitted(slot));
        assert!(!direct_slot_admitted(SlotRec { align: 13, ..slot }));
        assert!(!direct_slot_admitted(SlotRec { kind: shared, ..slot }));
        assert!(direct_op_admission(Op::TlsAddr, Ty::I64, 0, &[], |_| Ty::NONE, true).is_err());
        for has_tls in [false, true] {
            assert_eq!(
                direct_op_admission(Op::TlsAddr, Ty::PTR, 0, &[], |_| Ty::NONE, has_tls).is_ok(),
                has_tls,
            );
        }
    }

    #[test]
    fn direct_traps_respect_the_emitters_reserved_immediates() {
        let admit = |code| direct_op_admission(Op::Trap, Ty::NONE, code, &[], |_| Ty::NONE, false);
        assert!(admit(super::BRK_DIV_ZERO - 1).is_ok());
        assert!(admit(super::BRK_DIV_ZERO).is_err());
        assert!(admit(0x1_0000).is_err());
    }

    #[test]
    fn direct_admission_checks_operand_and_vector_shapes() {
        use blaze_lir::ty::Scalar;

        assert!(direct_op_admission(Op::Zext, Ty::I128, 0, &[], |_| Ty::I8, false).is_ok());
        assert!(direct_op_admission(Op::Zext, Ty::I128, 0, &[], |_| Ty::F32, false).is_err());
        for op in [
            Op::Udiv, Op::Sdiv, Op::Urem, Op::Srem,
            Op::UaddSat, Op::SaddSat, Op::UsubSat, Op::SsubSat,
        ] {
            assert!(direct_op_admission(op, Ty::I128, 0, &[0, 1], |_| Ty::I128, false).is_ok());
        }
        let narrow = must_some(Ty::vector(Scalar::I32, 2));
        let wide = must_some(Ty::vector(Scalar::I32, 4));
        assert!(direct_op_admission(Op::Add, narrow, 0, &[0, 1], |_| narrow, false).is_ok());
        assert!(direct_op_admission(Op::Add, wide, 0, &[0, 1], |_| wide, false).is_ok());
        for condition in [Ty::I1, narrow.with_elem(Scalar::I1)] {
            let operand = |v: Value| if v.0 == 0 { condition } else { narrow };
            assert!(direct_op_admission(Op::Select, narrow, 0, &[0, 1, 2], operand, false).is_ok());
        }
        assert!(direct_op_admission(Op::Select, narrow, 0, &[0, 1, 2], |_| Ty::I1, false).is_err());
        let admit_shuffle = |mask: &[u32]| direct_op_admission(Op::Shuffle, wide, 0, mask, |_| wide, false);
        assert!(admit_shuffle(&[0, 1, 4, 0, 1, 2, 7]).is_ok());
        assert!(admit_shuffle(&[0, 1, 4, 0, 1, 2, 8]).is_err());
        assert!(direct_op_admission(Op::FconstWide, Ty::F32, 0, &[0, 0], |_| Ty::NONE, false).is_err());
        assert!(direct_op_admission(Op::Umulhi, Ty::PTR, 0, &[0, 1], |_| Ty::PTR, false).is_err());
        assert!(direct_op_admission(Op::AtomicRmw, Ty::I32, 0, &[u32::MAX, 0, 1], |_| Ty::I32, false).is_err());
        assert!(direct_op_admission(Op::Extract, Ty::I32, 0, &[0, 2], |_| narrow, false).is_err());
    }

    #[test]
    fn direct_selection_rejects_data_alignment_above_record_limit() {
        let alloc = heap().alloc();
        let sink = DirectFastIselSink::new(
            &TestNames, DirectIselOpts::new(MAC_A64, CallMode::DirectBl), alloc,
        );
        let mut b = Builder::<_, DirectFastIselSink<'_>>::with_sink(64, alloc, sink);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let data = b.data(&[0], u32::from(blaze_code::record::MOST_PART_ALIGN) + 1, &[]);
        let addr = b.data_addr(data);
        b.ret(&[addr]);
        let selected = must_ok_msg(b.finish_sink(), "LIR permits this data alignment");
        assert!(matches!(
            selected,
            Err(DirectIselError::UnsupportedOp { op: Op::DataAddr, what: "data align > 4 KiB", .. })
        ));
    }

    struct TestNames;
    impl Names for TestNames {
        fn name(&self, of: Outside) -> Option<Named<'_>> {
            match of {
                Outside::Func(0) => Some(Named::C("helper_add")),
                Outside::Func(1) => Some(Named::C("__powisf2")),
                Outside::Func(2) => Some(Named::C("__powidf2")),
                Outside::Func(3) => Some(Named::WeakC("__powidf2")),
                Outside::TlsDesc => Some(Named::Symbol(blaze_code::record::Symbol([0x10; 32]))),
                Outside::Tls(0) => Some(Named::Symbol(blaze_code::record::Symbol([0x11; 32]))),
                Outside::TlsGetter => Some(Named::Symbol(blaze_code::record::Symbol([0x12; 32]))),
                Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_) => None,
            }
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    #[test]
    fn direct_powi_requires_a_strong_matching_runtime_symbol_and_small_exponent() {
        let alloc = heap().alloc();
        for (ty, place, power, expanded) in [
            (Ty::F32, 1, 0i32, true),
            (Ty::F32, 1, 3, true),
            (Ty::F64, 2, -4, true),
            (Ty::F64, 2, 16, true),
            (Ty::F64, 2, 15, false),
            (Ty::F64, 1, 3, false),
            (Ty::F64, 3, 3, false),
        ] {
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty)], &[Param::of(ty)]);
                let callee = b.sig(
                    Conv::C, Variadic::No, &[Param::of(ty), Param::of(Ty::I32)], &[Param::of(ty)],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(ty);
                let k = b.iconst(Ty::I32, u128::from(power.cast_unsigned()));
                let target = b.reference(RefKind::Func, place);
                let result = b.call(Flags::NONE, target, callee, &[x, k]);
                b.ret(&[result]);
            }, alloc);
            assert_eq!(out.emitted.targets.len(), usize::from(!expanded));
        }
    }

    const MAC_A64: Machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: 0 };
    const MAC_A64_LSE: Machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: Machine::LSE };

    /// Exact allocation-counting wrapper over `Alloc<'a>` for Rule 23 causal allocation proofs.
    #[derive(Clone, Copy)]
    struct CountingAlloc<'a> {
        inner: Alloc<'a>,
        allocs: &'a Cell<usize>,
        bytes: &'a Cell<usize>,
    }

    // SAFETY: copies share the same allocator and counters. Counting requests never changes
    // the returned block or its layout. Default allocate_zeroed and shrink count through
    // allocate and preserve the trait's zeroing and failure semantics.
    #[expect(unsafe_code, reason = "test-only Allocator wrapper counting allocations for Rule 23 proof")]
    unsafe impl Allocator for CountingAlloc<'_> {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.allocs.set(self.allocs.get() + 1);
            self.bytes.set(self.bytes.get() + layout.size());
            self.inner.allocate(layout)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: the caller returns a live inner block with a fitting layout exactly once.
            unsafe { self.inner.deallocate(ptr, layout) }
        }

        unsafe fn grow(
            &self,
            ptr: NonNull<u8>,
            old_layout: Layout,
            new_layout: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            self.allocs.set(self.allocs.get() + 1);
            self.bytes.set(self.bytes.get() + new_layout.size());
            // SAFETY: forward the caller's live block and valid growth layouts unchanged.
            // On failure the inner allocator leaves the caller's block intact.
            unsafe { self.inner.grow(ptr, old_layout, new_layout) }
        }

        unsafe fn grow_zeroed(
            &self,
            ptr: NonNull<u8>,
            old_layout: Layout,
            new_layout: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            self.allocs.set(self.allocs.get() + 1);
            self.bytes.set(self.bytes.get() + new_layout.size());
            // SAFETY: same growth preconditions, with zeroing delegated to grow_zeroed.
            unsafe { self.inner.grow_zeroed(ptr, old_layout, new_layout) }
        }
    }

    // ---- Shared representative function builders (generic over `S: Sink`!) ----

    /// 1. Arithmetic & bitwise mix: `((a * 7 + b) ^ (a >> 3)) - (b / (c | 1))`
    fn emit_arith_fn<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let c = b.param(Ty::I64);
        let k7 = b.iconst(Ty::I64, 7);
        let k3 = b.iconst(Ty::I64, 3);
        let k1 = b.iconst(Ty::I64, 1);
        let prod = b.binary(Op::Mul, Flags::NONE, a, k7);
        let sum = b.binary(Op::Add, Flags::NONE, prod, x);
        let shifted = b.binary(Op::Lshr, Flags::NONE, a, k3);
        let xored = b.binary(Op::Xor, Flags::NONE, sum, shifted);
        let denom = b.binary(Op::Or, Flags::NONE, c, k1);
        let quot = b.binary(Op::Udiv, Flags::NONZERO, x, denom);
        let res = b.binary(Op::Sub, Flags::NONE, xored, quot);
        b.ret(&[res]);
    }

    /// 2. Branches & loop with block parameters: sum `1..=n` skipping multiples of 4.
    fn emit_loop_branch_fn<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let hdr = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let add_blk = b.create_block(BlockKind::Normal);
        let step_blk = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((hdr, &[one, zero]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cmp = b.icmp(IntCond::Sle, i, n);
        b.br(Flags::NONE, cmp, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let mask = b.iconst(Ty::I64, 3);
        let rem = b.binary(Op::And, Flags::NONE, i, mask);
        let z = b.iconst(Ty::I64, 0);
        let is_nz = b.icmp(IntCond::Ne, rem, z);
        b.br(Flags::NONE, is_nz, (add_blk, &[]), (step_blk, &[acc]));

        b.begin(add_blk);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, i);
        b.jump((step_blk, &[acc2]));

        b.begin(step_blk);
        let next_acc = b.param(Ty::I64);
        let one2 = b.iconst(Ty::I64, 1);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one2);
        b.jump((hdr, &[next_i, next_acc]));

        b.begin(exit);
        let out = b.param(Ty::I64);
        b.ret(&[out]);
    }

    /// 3. Stack slots + struct field loads/stores + `Memcpy`:
    ///    allocates two 24-byte struct slots `{ i64, i32, i32, i64 }`, stores fields, copies slot A -> slot B,
    ///    loads and folds fields.
    fn emit_slots_structs_fn<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I32), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let slot_a = b.slot(24, 3, SlotKind::Named);
        let slot_b = b.slot(24, 3, SlotKind::Temp);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p0 = b.param(Ty::I64);
        let p1 = b.param(Ty::I32);
        let p2 = b.param(Ty::I64);

        let pa = b.slot_addr(slot_a);
        let pb = b.slot_addr(slot_b);
        b.store(Flags::NONE, p0, pa, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, p1, pa, 8, MemAttrs::aligned(2));
        let p1_plus = {
            let k5 = b.iconst(Ty::I32, 5);
            b.binary(Op::Add, Flags::NONE, p1, k5)
        };
        b.store(Flags::NONE, p1_plus, pa, 12, MemAttrs::aligned(2));
        b.store(Flags::NONE, p2, pa, 16, MemAttrs::aligned(3));

        let len = b.iconst(Ty::I64, 24);
        b.bulk(Op::Memcpy, Flags::NONE, pb, pa, len, MemAttrs::aligned(3));

        let f0 = b.load(Ty::I64, Flags::NONE, pb, 0, MemAttrs::aligned(3));
        let f1 = b.load(Ty::I32, Flags::NONE, pb, 8, MemAttrs::aligned(2));
        let f2 = b.load(Ty::I32, Flags::NONE, pb, 12, MemAttrs::aligned(2));
        let f3 = b.load(Ty::I64, Flags::NONE, pb, 16, MemAttrs::aligned(3));
        let f1_64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, f1);
        let f2_64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, f2);
        let s0 = b.binary(Op::Add, Flags::NONE, f0, f1_64);
        let s1 = b.binary(Op::Add, Flags::NONE, s0, f2_64);
        let s2 = b.binary(Op::Add, Flags::NONE, s1, f3);
        b.ret(&[s2]);
    }

    /// 4. Indirect call + stack slot live across call + outgoing stacked call args (10 i64 args!):
    ///    Exercises `max_outgoing_args` + symbolic `SlotAddr` fixup patching + callee-saved spill!
    fn emit_call_and_slot_fn<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
        let callee_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
            ],
            &[Param::of(Ty::I64)],
        );
        let own_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(own_sig);
        let slot = b.slot(16, 3, SlotKind::Named);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let fn_ptr = b.param(Ty::PTR);
        let x = b.param(Ty::I64);

        // Emit `SlotAddr` BEFORE the 10-arg call (which increases `max_outgoing_args` to 16)!
        let sp = b.slot_addr(slot);
        let k100 = b.iconst(Ty::I64, 100);
        let stored = b.binary(Op::Add, Flags::NONE, x, k100);
        b.store(Flags::NONE, stored, sp, 0, MemAttrs::aligned(3));

        let mut args = [Value(0); 10];
        for (idx, dst) in args.iter_mut().enumerate() {
            let k = b.iconst(Ty::I64, idx.widen_to::<u128>() + 1);
            *dst = b.binary(Op::Add, Flags::NONE, x, k);
        }
        let call_res = b.call_indirect(Flags::NONE, fn_ptr, callee_sig, &args);
        let reloaded = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
        let total = b.binary(Op::Add, Flags::NONE, call_res, reloaded);
        b.ret(&[total]);
    }

    fn compile_via_func_sink<'a>(
        build_fn: impl FnOnce(&mut Builder<Alloc<'a>, Full>),
        alloc: Alloc<'a>,
    ) -> (blaze_tier::Emitted<'a>, usize) {
        let mut b: Builder<Alloc<'a>, Full> = Builder::new_in(64, alloc);
        build_fn(&mut b);
        let func = must_ok_msg(b.finish_checked(), "valid LIR");
        let lir_ops = func.ops.len();
        let vf = must_ok_msg(VerifiedFunc::new(func), "verified LIR");
        let mut opts = MIseOpts {
            machine: MAC_A64,
            call_mode: CallMode::DirectBl,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: true,
            sfi: None,
        };
        opts.fast_mode = true;
        let (emitted, _clob, stats) =
            must_ok_msg(emit_mfunc_ssa_a64_with_verify(vf.verified(), &TestNames, opts, false, alloc), "misel fast emit");
        assert!(stats.fast_path_hit);
        assert!(stats.mverify_runs >= 1);
        (emitted, lir_ops)
    }

    fn compile_via_direct_sink_with_machine<'a>(
        machine: Machine,
        call_mode: CallMode,
        build_fn: impl FnOnce(&mut Builder<Alloc<'a>, DirectFastIselSink<'a>>),
        alloc: Alloc<'a>,
    ) -> DirectIselOut<'a> {
        let mut opts = DirectIselOpts::new(machine, call_mode);
        opts.verify_intermediate = true;
        let sink = DirectFastIselSink::new(&TestNames, opts, alloc);
        let mut b = Builder::<Alloc<'a>, DirectFastIselSink<'a>>::with_sink(64, alloc, sink);
        build_fn(&mut b);
        let res: Result<DirectIselOut<'a>, DirectIselError> = must_ok_msg(b.finish_sink(), "builder valid");
        must_ok_msg(res, "direct isel succeeded")
    }

    fn compile_via_direct_sink<'a>(
        build_fn: impl FnOnce(&mut Builder<Alloc<'a>, DirectFastIselSink<'a>>),
        alloc: Alloc<'a>,
    ) -> DirectIselOut<'a> {
        compile_via_direct_sink_with_machine(MAC_A64, CallMode::DirectBl, build_fn, alloc)
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn link_one_a64_target(
        caller: &blaze_tier::Emitted<'_>,
        callee: &[u8],
    ) -> blaze_launch_rt::exec::Executable {
        use blaze_code::a64::{adrp, b, bl, ldr_lo12, read32, write32};
        use blaze_code::record::Symbol;
        use blaze_tier::RelocKind;
        use blaze_launch_rt::exec::Executable;

        assert_eq!(caller.targets.len(), 1);
        let callee_off = must_some_msg(caller.code.len().checked_add(15), "callee alignment overflow") & !15;
        let code_len = must_some_msg(callee_off.checked_add(callee.len()), "combined code length overflow");
        must_ok_msg(
            Executable::written(code_len, 8, |code, data| {
                let base = crate::tests::addr_u64(code.as_ptr());
                let callee_addr = base + callee_off.widen_to::<u64>();
                let slot = crate::tests::addr_u64(data.as_ptr());
                code[..caller.code.len()].copy_from_slice(&caller.code);
                code[callee_off..].copy_from_slice(callee);
                data.copy_from_slice(&callee_addr.to_le_bytes());
                for reloc in caller.relocs.iter() {
                    assert_eq!((reloc.target, reloc.addend, reloc.in_relro), (0, 0, false));
                    let off = u64::from(reloc.at);
                    let pc = base + off;
                    let inst = read32(code, off);
                    let word = match reloc.kind {
                        RelocKind::Branch26 if inst >> 31 == 0 => must_ok_msg(b(pc, callee_addr), "local b"),
                        RelocKind::Branch26 => must_ok_msg(bl(pc, callee_addr, Symbol([0; 32])), "local bl"),
                        RelocKind::GotPage21 => must_ok_msg(adrp(inst, pc, slot, Symbol([0; 32])), "local GOT"),
                        RelocKind::GotPageOff12 => ldr_lo12(inst, slot),
                        kind @ (RelocKind::Page21
                            | RelocKind::PageOff12 { .. }
                            | RelocKind::Abs64
                            | RelocKind::Pc32
                            | RelocKind::GotPc32) => panic!("unexpected relocation {kind:?}"),
                    };
                    write32(code, off, word);
                }
            }),
            "map caller and callee",
        )
    }

    #[test]
    fn direct_vector_conversion_across_register_and_stack_args() {
        let alloc = heap().alloc();
        let short = must_some(Ty::vector(Ty::I32.elem(), 2));
        let wide = must_some(Ty::vector(Ty::I64.elem(), 2));
        let mut params = [Param::of(short); 10];
        params[9] = Param::of(wide);
        let rets = [Param::of(wide)];
        let callee = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &params, &rets);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let first = b.param(short);
            for _ in 1..8 {
                b.param(short);
            }
            let ninth = b.param(short);
            let tenth = b.param(wide);
            let sum = b.binary(Op::Add, Flags::NONE, first, ninth);
            let extended = b.convert(Op::Sext, Flags::NONE, wide, sum);
            let result = b.binary(Op::Add, Flags::NONE, extended, tenth);
            b.ret(&[result]);
        }, alloc);
        let caller = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let target_sig = b.sig(Conv::C, Variadic::No, &params, &rets);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let mut args = [b.load(short, Flags::NONE, ptr, 0, MemAttrs::aligned(3)); 10];
            args[8] = b.load(short, Flags::NONE, ptr, 8, MemAttrs::aligned(3));
            args[9] = b.load(wide, Flags::NONE, ptr, 16, MemAttrs::aligned(3));
            let target = b.reference(RefKind::Func, 0);
            let result = b.call(Flags::NONE, target, target_sig, &args);
            b.store(Flags::NONE, result, ptr, 0, MemAttrs::aligned(3));
            b.ret(&[]);
        }, alloc);
        assert!(caller.stats.mverify_runs > 0 && callee.stats.mverify_runs > 0);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified caller with aligned storage for all four words")]
        unsafe {
            let exec = link_one_a64_target(&caller.emitted, &callee.emitted.code);
            let run: extern "C" fn(*mut u64) = exec.as_fn();
            let mut words = [0x0000_0002_ffff_fffdu64, 0x0000_0004_0000_0001, 9, 12];
            run(words.as_mut_ptr());
            assert_eq!(words, [7, 18, 9, 12]);
        }
    }

    #[test]
    fn direct_wave2a_wide_calls_use_register_pairs_and_stack_pairs() {
        let alloc = heap().alloc();
        let wide_params = [Param::of(Ty::I128); 5];
        let wide_ret = [Param::of(Ty::I128)];
        let callee = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &wide_params, &wide_ret);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let first = b.param(Ty::I128);
            for _ in 0..3 {
                b.param(Ty::I128);
            }
            let fifth = b.param(Ty::I128);
            let result = b.binary(Op::Add, Flags::NONE, first, fifth);
            b.ret(&[result]);
        }, alloc);

        for indirect in [false, true] {
            let caller = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[]);
                let callee_sig = b.sig(Conv::C, Variadic::No, &wide_params, &wide_ret);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let dest = b.param(Ty::PTR);
                let ptr = b.param(Ty::PTR);
                let first = b.iconst(Ty::I128, (9u128 << 64) | u128::from(u64::MAX));
                let fifth = b.iconst(Ty::I128, (7u128 << 64) | 2);
                let args = [first, first, first, first, fifth];
                let result = if indirect {
                    b.call_indirect(Flags::NONE, ptr, callee_sig, &args)
                } else {
                    let target = b.reference(RefKind::Func, 0);
                    b.call(Flags::NONE, target, callee_sig, &args)
                };
                b.store(Flags::NONE, result, dest, 0, MemAttrs::aligned(3));
                b.ret(&[]);
            }, alloc);
            assert!(caller.stats.mverify_runs >= 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified AArch64 code with its matching C ABI")]
            unsafe {
                use blaze_launch_rt::exec::Executable;
                let callee_exec = must_ok_msg(Executable::new(&callee.emitted.code, 0), "map callee");
                let caller_exec = if indirect {
                    must_ok_msg(Executable::new(&caller.emitted.code, 0), "map caller")
                } else {
                    link_one_a64_target(&caller.emitted, &callee.emitted.code)
                };
                // SAFETY: both mappings outlive the call. The callee takes five
                // register/stack pairs and the caller stores one pair in result.
                type Wide = extern "C" fn(u128, u128, u128, u128, u128) -> u128;
                let run: extern "C" fn(*mut u64, Wide) = caller_exec.as_fn();
                let mut result = [0u64; 2];
                run(result.as_mut_ptr(), callee_exec.as_fn::<Wide>());
                assert_eq!(result, [1, 17]);
            }
        }
        assert!(callee.stats.mverify_runs >= 1);
    }

    #[test]
    fn direct_wave2a_tail_calls_restore_frame_and_pass_gpr_and_fp_args() {
        let alloc = heap().alloc();
        let params = [Param::of(Ty::I64), Param::of(Ty::F64)];
        let rets = [Param::of(Ty::I64)];
        let callee = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &params, &rets);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::F64);
            let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I64, y);
            let result = b.binary(Op::Xor, Flags::NONE, x, bits);
            b.ret(&[result]);
        }, alloc);

        for (indirect, mode) in [(true, CallMode::DirectBl), (false, CallMode::DirectBl), (false, CallMode::GotSlot)] {
            let caller = compile_via_direct_sink_with_machine(MAC_A64, mode, |b| {
                let outer = [Param::of(Ty::PTR), params[0], params[1]];
                let sig = b.sig(Conv::C, Variadic::No, &outer, &rets);
                let callee_sig = b.sig(Conv::C, Variadic::No, &params, &rets);
                b.set_signature(sig);
                let slot = b.slot(8192, 4, SlotKind::Named);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ptr = b.param(Ty::PTR);
                let x = b.param(Ty::I64);
                let y = b.param(Ty::F64);
                let addr = b.slot_addr(slot);
                b.store(Flags::NONE, x, addr, 0, MemAttrs::aligned(3));
                if indirect {
                    b.tail_call_indirect(Flags::NONE, ptr, callee_sig, &[x, y]);
                } else {
                    let target = b.reference(RefKind::Func, 0);
                    b.tail_call(Flags::NONE, target, callee_sig, &[x, y]);
                }
            }, alloc);
            assert!(caller.stats.frame_bytes >= 8192);
            assert!(caller.stats.mverify_runs >= 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified AArch64 code with its matching C ABI")]
            unsafe {
                use blaze_launch_rt::exec::Executable;
                let callee_exec = must_ok_msg(Executable::new(&callee.emitted.code, 0), "map callee");
                let caller_exec = if indirect {
                    must_ok_msg(Executable::new(&caller.emitted.code, 0), "map tail caller")
                } else {
                    link_one_a64_target(&caller.emitted, &callee.emitted.code)
                };
                // SAFETY: caller forwards the integer and double to the live C-ABI callee.
                type Tail = extern "C" fn(u64, f64) -> u64;
                let run: extern "C" fn(Tail, u64, f64) -> u64 = caller_exec.as_fn();
                assert_eq!(run(callee_exec.as_fn::<Tail>(), 41, -2.0), 41 ^ (-2.0f64).to_bits());
            }
        }
        assert!(callee.stats.mverify_runs >= 1);
    }

    #[test]
    fn direct_wave2a_byval_calls_copy_before_placing_arguments() {
        let alloc = heap().alloc();
        let mut byval = Param::of(Ty::PTR);
        byval.kind = blaze_lir::func::ParamKind::Byval;
        byval.facts = blaze_lir::builder::Facts { size: 40, align: 4, ..Default::default() };
        let rets = [Param::of(Ty::I64)];
        // Fill all argument registers so the pointer to the copy is passed on the stack.
        let mut params = [Param::of(Ty::I64); 9];
        params[8] = byval;
        let callee = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &params, &rets);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            for _ in 0..8 {
                b.param(Ty::I64);
            }
            let ptr = b.param(Ty::PTR);
            let last = b.load(Ty::I64, Flags::NONE, ptr, 32, MemAttrs::aligned(3));
            let zero = b.iconst(Ty::I64, 0);
            b.store(Flags::NONE, zero, ptr, 0, MemAttrs::aligned(3));
            b.ret(&[last]);
        }, alloc);

        for indirect in [false, true] {
            let caller = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &rets);
                let callee_sig = b.sig(Conv::C, Variadic::No, &params, &rets);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let src = b.param(Ty::PTR);
                let ptr = b.param(Ty::PTR);
                let zero = b.iconst(Ty::I64, 0);
                let args = [zero, zero, zero, zero, zero, zero, zero, zero, src];
                let result = if indirect {
                    b.call_indirect(Flags::NONE, ptr, callee_sig, &args)
                } else {
                    let target = b.reference(RefKind::Func, 0);
                    b.call(Flags::NONE, target, callee_sig, &args)
                };
                b.ret(&[result]);
            }, alloc);
            assert!(caller.stats.mverify_runs >= 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified AArch64 code with its matching C ABI")]
            unsafe {
                use blaze_launch_rt::exec::Executable;
                let callee_exec = must_ok_msg(Executable::new(&callee.emitted.code, 0), "map callee");
                let caller_exec = if indirect {
                    must_ok_msg(Executable::new(&caller.emitted.code, 0), "map caller")
                } else {
                    link_one_a64_target(&caller.emitted, &callee.emitted.code)
                };
                // SAFETY: the caller copies 40 bytes from a 16-byte aligned source,
                // then passes a pointer to that copy after eight AAPCS64 integer arguments.
                type Byval = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64, *mut u64) -> u64;
                let run: extern "C" fn(*mut u64, Byval) -> u64 = caller_exec.as_fn();
                let mut src = crate::opt::tests::Aligned16([1u64, 2, 3, 4, 5]);
                assert_eq!(run(src.0.as_mut_ptr(), callee_exec.as_fn::<Byval>()), 5);
                assert_eq!(src.0, [1, 2, 3, 4, 5]);
            }
        }
        assert!(callee.stats.mverify_runs >= 1);
    }

    #[test]
    fn direct_wave2a_high_multiply_all_widths() {
        let alloc = heap().alloc();
        for (ty, bits) in [(Ty::I1, 1u32), (Ty::I8, 8), (Ty::I16, 16), (Ty::I32, 32), (Ty::I64, 64)] {
            for op in [Op::Umulhi, Op::Smulhi] {
                let out = compile_via_direct_sink(|b| {
                    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64); 2], &[Param::of(Ty::I64)]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let mut lhs = b.param(Ty::I64);
                    let mut rhs = b.param(Ty::I64);
                    if ty != Ty::I64 {
                        lhs = b.convert(Op::Trunc, Flags::NONE, ty, lhs);
                        rhs = b.convert(Op::Trunc, Flags::NONE, ty, rhs);
                    }
                    let hi = b.binary(op, Flags::NONE, lhs, rhs);
                    let result = if ty == Ty::I64 { hi } else { b.convert(Op::Zext, Flags::NONE, Ty::I64, hi) };
                    b.ret(&[result]);
                }, alloc);
                assert!(out.stats.mverify_runs >= 1);
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                #[expect(unsafe_code, reason = "execute verified AArch64 code with its matching C ABI")]
                unsafe {
                    let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map high multiply");
                    let run: extern "C" fn(u64, u64) -> u64 = exec.as_fn();
                    let mask = (1u128 << bits) - 1;
                    let sign_extend = |x: u128| (x << (128 - bits)).cast_signed() >> (128 - bits);
                    for (x, y) in [(0, 0), (1, 1), (u64::MAX, u64::MAX - 1), (1 << (bits - 1), u64::MAX >> 1)] {
                        let lhs = u128::from(x) & mask;
                        let rhs = u128::from(y) & mask;
                        let upper = if op == Op::Smulhi {
                            ((sign_extend(lhs) * sign_extend(rhs)) >> bits).cast_unsigned()
                        } else {
                            (lhs * rhs) >> bits
                        };
                        assert_eq!(u128::from(run(x, y)), upper & mask, "{op:?} with {bits} bits");
                    }
                }
                let _ = bits;
            }
        }
    }

    #[test]
    fn direct_wave2a_float_round_remainder_and_copy_sign() {
        let alloc = heap().alloc();
        for ty in [Ty::F32, Ty::F64] {
            for (op, expected) in [
                (Op::Floor, -3.0f64),
                (Op::Ceil, -2.0),
                (Op::Ftrunc, -2.0),
                (Op::Nearest, -2.0),
                (Op::Fround, -3.0),
                (Op::Frem, -2.5),
                (Op::Fcopysign, 2.5),
            ] {
                let out = compile_via_direct_sink_with_machine(MAC_A64, CallMode::GotSlot, |b| {
                    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(ty); 2], &[Param::of(ty)]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let x = b.param(ty);
                    let y = b.param(ty);
                    let result = if matches!(op, Op::Frem | Op::Fcopysign) {
                        b.binary(op, Flags::NONE, x, y)
                    } else {
                        b.unary(op, Flags::NONE, x)
                    };
                    b.ret(&[result]);
                }, alloc);
                assert!(out.stats.mverify_runs >= 1);
                assert_eq!(out.emitted.targets.len(), usize::from(op == Op::Frem));
                if op == Op::Frem {
                    assert!(out.stats.frame_bytes >= 16);
                }
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                #[expect(unsafe_code, reason = "execute verified AArch64 code with its matching C ABI")]
                unsafe {
                    use crate::opt::tests::std_readiness_tests::load_exec_with_syms;
                    let exec = if op == Op::Frem {
                        load_exec_with_syms(out.emitted, &[]).0
                    } else {
                        must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map FP op")
                    };
                    if ty == Ty::F64 {
                        let run: extern "C" fn(f64, f64) -> f64 = exec.as_fn();
                        assert_eq!(run(-2.5, 3.0), expected, "{op:?}");
                        if op == Op::Fcopysign {
                            let payload = 0x7ff8_1234_5678_9abc;
                            assert_eq!(run(f64::from_bits(payload), -0.0).to_bits(), payload | (1 << 63));
                            assert_eq!(run(-0.0, 0.0).to_bits(), 0.0f64.to_bits());
                        }
                    } else {
                        let run: extern "C" fn(f32, f32) -> f32 = exec.as_fn();
                        assert_eq!(f64::from(run(-2.5, 3.0)), expected, "{op:?}");
                        if op == Op::Fcopysign {
                            let payload = 0x7fc1_2345;
                            assert_eq!(run(f32::from_bits(payload), -0.0).to_bits(), payload | (1 << 31));
                            assert_eq!(run(-0.0, 0.0).to_bits(), 0.0f32.to_bits());
                        }
                    }
                }
                let _ = expected;
            }
        }
    }

    #[test]
    fn direct_wave2a_stack_save_restore_preserves_frame_slots() {
        let alloc = heap().alloc();
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(8, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let saved = b.stack_save();
            let ptr = b.slot_addr(slot);
            b.store(Flags::NONE, x, ptr, 0, MemAttrs::aligned(3));
            b.stack_restore(saved);
            let y = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
            b.ret(&[y]);
        }, alloc);
        assert!(out.stats.mverify_runs >= 1);
        let words = out.emitted.code.chunks_exact(4).map(|w| u32::from_le_bytes(must_ok(w.try_into())));
        assert!(words.clone().any(|w| w & 0xffff_ffe0 == 0x9100_03e0), "move from SP");
        assert!(words.clone().any(|w| w & 0xffff_fc1f == 0x9100_001f), "move to SP");
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified AArch64 code with its matching C ABI")]
        unsafe {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map stack save/restore");
            let run: extern "C" fn(u64) -> u64 = exec.as_fn();
            assert_eq!(run(0xfedc_ba98_7654_3210), 0xfedc_ba98_7654_3210);
        }
    }

    #[test]
    fn direct_isel_causal_zero_lir_op_allocs_and_native_arm64_equivalence() {
        let alloc = heap().alloc();

        // 1. Causal proof: measure Builder-side allocations under `FuncSink` vs `DirectFastIselSink`
        //    using an exact `CountingAlloc` for the Builder's allocator `A` while `DirectFastIselSink`
        //    uses the frame arena `alloc`.
        let func_builder_allocs = Cell::new(0usize);
        let func_builder_bytes = Cell::new(0usize);
        {
            let ca = CountingAlloc { inner: alloc, allocs: &func_builder_allocs, bytes: &func_builder_bytes };
            let mut b: Builder<_, Full> = Builder::new_in(64, ca);
            emit_loop_branch_fn(&mut b);
            let func = must_ok_msg(b.finish(), "func build");
            assert!(func.ops.len() > 10);
        }

        let direct_builder_allocs = Cell::new(0usize);
        let direct_builder_bytes = Cell::new(0usize);
        let direct_loop_out = {
            let ca = CountingAlloc { inner: alloc, allocs: &direct_builder_allocs, bytes: &direct_builder_bytes };
            let sink = DirectFastIselSink::new(&TestNames, DirectIselOpts::new(MAC_A64, CallMode::DirectBl), alloc);
            let mut b = Builder::<_, DirectFastIselSink<'_>>::with_sink(64, ca, sink);
            emit_loop_branch_fn(&mut b);
            must_ok_msg(must_ok_msg(b.finish_sink(), "builder ok"), "direct isel ok")
        };

        assert_eq!(direct_loop_out.stats.lir_op_allocs, 0, "DirectFastIselSink must have 0 LIR op-column allocs");
        assert!(direct_loop_out.stats.mverify_runs >= 1, "must run PostRa mverify");
        assert!(
            direct_builder_allocs.get() < func_builder_allocs.get(),
            "deforested Builder<DirectFastIselSink> ({} allocs, {} B) must allocate strictly fewer times than FuncSink ({} allocs, {} B)",
            direct_builder_allocs.get(),
            direct_builder_bytes.get(),
            func_builder_allocs.get(),
            func_builder_bytes.get(),
        );

        // 2. Compile all 4 representative functions through BOTH paths.
        let (ref_arith, _) = compile_via_func_sink(emit_arith_fn, alloc);
        let dir_arith = compile_via_direct_sink(emit_arith_fn, alloc);
        assert_eq!(dir_arith.stats.lir_op_allocs, 0);

        let (ref_loop, _) = compile_via_func_sink(emit_loop_branch_fn, alloc);
        let dir_loop = compile_via_direct_sink(emit_loop_branch_fn, alloc);
        assert_eq!(dir_loop.stats.lir_op_allocs, 0);

        let (ref_slots, _) = compile_via_func_sink(emit_slots_structs_fn, alloc);
        let dir_slots = compile_via_direct_sink(emit_slots_structs_fn, alloc);
        assert_eq!(dir_slots.stats.lir_op_allocs, 0);
        assert!(dir_slots.stats.slot_fixups_patched >= 2);

        let (ref_call, _) = compile_via_func_sink(emit_call_and_slot_fn, alloc);
        let dir_call = compile_via_direct_sink(emit_call_and_slot_fn, alloc);
        assert_eq!(dir_call.stats.lir_op_allocs, 0);
        assert!(dir_call.stats.slot_fixups_patched >= 1);

        // 3. Native Apple Silicon ARM64 execution equivalence across ALL 4 workloads!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            extern "C" fn sum10(
                a0: i64, a1: i64, a2: i64, a3: i64, a4: i64,
                a5: i64, a6: i64, a7: i64, a8: i64, a9: i64,
            ) -> i64 {
                a0 + a1 * 2 + a2 * 3 + a3 * 4 + a4 * 5 + a5 * 6 + a6 * 7 + a7 * 8 + a8 * 9 + a9 * 10
            }

            #[expect(unsafe_code, reason = "native ARM64 JIT verification of emitted machine code")]
            unsafe {
                // Workload 1: Arithmetic
                let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_arith.code, 0), "map ref arith");
                let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_arith.emitted.code, 0), "map dir arith");
                let f_ref: extern "C" fn(u64, u64, u64) -> u64 = e_ref.as_fn();
                let f_dir: extern "C" fn(u64, u64, u64) -> u64 = e_dir.as_fn();
                for &(a, b, c) in &[(0, 0, 0), (13, 99, 5), (0xdead_beef, 42, 7), (u64::MAX, 1234567, 17)] {
                    assert_eq!(f_dir(a, b, c), f_ref(a, b, c), "arith mismatch for ({a}, {b}, {c})");
                }

                // Workload 2: Loop + branches + block params
                let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_loop.code, 0), "map ref loop");
                let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_loop.emitted.code, 0), "map dir loop");
                let f_ref: extern "C" fn(i64) -> i64 = e_ref.as_fn();
                let f_dir: extern "C" fn(i64) -> i64 = e_dir.as_fn();
                for &n in &[0, 1, 4, 15, 100, 1000] {
                    assert_eq!(f_dir(n), f_ref(n), "loop mismatch for n={n}");
                }

                // Workload 3: Stack slots + structs + inline memcpy
                let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_slots.code, 0), "map ref slots");
                let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_slots.emitted.code, 0), "map dir slots");
                let f_ref: extern "C" fn(u64, u32, u64) -> u64 = e_ref.as_fn();
                let f_dir: extern "C" fn(u64, u32, u64) -> u64 = e_dir.as_fn();
                for &(a, b, c) in &[(10, 20, 30), (1000, 0xffff, 99999), (0, 0, 0)] {
                    assert_eq!(f_dir(a, b, c), f_ref(a, b, c), "slots mismatch for ({a}, {b}, {c})");
                }

                // Workload 4: 10-arg stacked call + slot live across call (verifies `SlotAddr` fixup!)
                let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_call.code, 0), "map ref call");
                let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_call.emitted.code, 0), "map dir call");
                let f_ref: extern "C" fn(*const u8, i64) -> i64 = e_ref.as_fn();
                let f_dir: extern "C" fn(*const u8, i64) -> i64 = e_dir.as_fn();
                let callee_ptr = sum10 as *const u8;
                for &x in &[-10, 0, 7, 42, 1000] {
                    assert_eq!(f_dir(callee_ptr, x), f_ref(callee_ptr, x), "call+slot mismatch for x={x}");
                }
            }
        }
    }

    #[test]
    fn direct_tpde_uses_native_load_addressing_modes() {
        let alloc = heap().alloc();
        let source = [11u64, 22, 33, 44];
        for (case, expected, mask, encoding) in [
            (0, 33, 0xffff_fc00, 0xf940_0800),
            (1, 33, 0xffe0_fc00, 0xf860_6800),
            (2, 33, 0xffe0_fc00, 0xf860_7800),
            (3, 33, 0xffe0_fc00, 0xf860_5800),
        ] {
            let out = compile_via_direct_sink(|b| {
                let idx_ty = if case == 3 { Ty::I32 } else { Ty::I64 };
                let signature = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(Ty::PTR), Param::of(idx_ty)],
                    &[Param::of(Ty::I64)],
                );
                b.set_signature(signature);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let base = b.param(Ty::PTR);
                let index = b.param(idx_ty);
                let (address, mem_offset) = match case {
                    0 => {
                        let disp = b.iconst(Ty::I64, 24);
                        let first = b.ptr_add(Flags::NONE, base, disp);
                        let disp = b.iconst(Ty::I64, u128::from((-16i64).cast_unsigned()));
                        (b.ptr_add(Flags::NONE, first, disp), 8)
                    }
                    1 => (b.ptr_add(Flags::NONE, base, index), 0),
                    _ => {
                        let index = if case == 3 {
                            b.convert(Op::Zext, Flags::NONE, Ty::I64, index)
                        } else {
                            index
                        };
                        let shift = b.iconst(Ty::I64, 3);
                        let bytes = b.binary(Op::Shl, Flags::NONE, index, shift);
                        (b.ptr_add(Flags::NONE, base, bytes), 0)
                    }
                };
                let result = b.load(Ty::I64, Flags::NONE, address, mem_offset, MemAttrs::aligned(3));
                b.ret(&[result]);
            }, alloc);
            assert!(out.stats.mverify_runs >= 1);
            assert!(out.stats.folded_addrs > 0, "case {case}");
            let words = out.emitted.code.chunks_exact(4).map(|w| {
                u32::from_le_bytes([w[0], w[1], w[2], w[3]])
            });
            assert!(words.clone().any(|w| w & mask == encoding), "case {case}: missing folded LDR");
            for word in words {
                assert_ne!(word & 0x7f00_0000, 0x1100_0000, "case {case}: ADD immediate");
                assert_ne!(word & 0x7f00_0000, 0x0b00_0000, "case {case}: ADD register");
                assert_ne!(word & 0x7f80_0000, 0x5300_0000, "case {case}: standalone UBFM/LSL");
            }

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute a verified C-ABI load with a live input array")]
            unsafe {
                let executable = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map code");
                let got = if case == 3 {
                    let run: extern "C" fn(*const u64, u32) -> u64 = executable.as_fn();
                    run(source.as_ptr(), 2)
                } else {
                    let run: extern "C" fn(*const u64, u64) -> u64 = executable.as_fn();
                    run(source.as_ptr(), if case == 1 { 16 } else { 2 })
                };
                assert_eq!(got, expected, "case {case}");
            }
            #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
            let _ = (source, expected);
        }
    }

    #[test]
    fn direct_tpde_folds_slot_access_and_integer_identities() {
        let alloc = heap().alloc();
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(24, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let input = b.param(Ty::I64);
            let base = b.slot_addr(slot);
            let eight = b.iconst(Ty::I64, 8);
            let address = b.ptr_add(Flags::NONE, base, eight);
            let prod = b.binary(Op::Mul, Flags::NONE, eight, input);
            let zero = b.iconst(Ty::I64, 0);
            let neg = b.binary(Op::Sub, Flags::NONE, zero, prod);
            let all = b.iconst(Ty::I64, u128::from(u64::MAX));
            let identity = b.binary(Op::And, Flags::NONE, neg, all);
            b.store(Flags::NONE, identity, address, 8, MemAttrs::aligned(3));
            let result = b.load(Ty::I64, Flags::NONE, address, 8, MemAttrs::aligned(3));
            b.ret(&[result]);
        }, alloc);
        assert!(out.stats.mverify_runs >= 1);
        assert!(out.stats.folded_addrs >= 2);
        assert!(out.stats.folded_imms >= 3);
        let words = out.emitted.code.chunks_exact(4).map(|w| {
            u32::from_le_bytes([w[0], w[1], w[2], w[3]])
        });
        for encoding in [0xf900_0be0, 0xf940_0be0] {
            assert!(words.clone().any(|w| w & 0xffff_ffe0 == encoding));
        }
        for word in words {
            if word & 0x7f00_0000 == 0x1100_0000 {
                assert_eq!(word & 0x3ff, 0x3ff, "only SP restoration should use ADD");
            }
        }

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute a verified C-ABI function with a local stack slot")]
        unsafe {
            let executable = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map code");
            let run: extern "C" fn(u64) -> u64 = executable.as_fn();
            for input in [0u64, 13, u64::MAX] {
                assert_eq!(run(input), input.wrapping_mul(8).wrapping_neg());
            }
        }
    }

    #[test]
    fn direct_tpde_recycles_spills_between_pressure_peaks() {
        use super::DirectRaMode;

        let alloc = heap().alloc();
        let compile = |mode, keep_first_peak_live| {
            let mut opts = DirectIselOpts::new(MAC_A64, CallMode::DirectBl);
            opts.ra_mode = mode;
            let sink = DirectFastIselSink::new(&TestNames, opts, alloc);
            let mut b = Builder::with_sink(64, alloc, sink);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let input = b.param(Ty::I64);
            let mut acc = input;
            let mut retained = None;
            for peak in 0..3 {
                let fp_values: [Value; 40] = core::array::from_fn(|i| {
                    let k = b.iconst(Ty::I64, (peak * 40 + i + 1).widen_to::<u128>());
                    let bits = b.binary(Op::Add, Flags::NONE, input, k);
                    b.convert(Op::Bitcast, Flags::NONE, Ty::F64, bits)
                });
                let values: [Value; 40] = core::array::from_fn(|i| {
                    let k = b.iconst(Ty::I64, (peak * 40 + i + 1).widen_to::<u128>());
                    b.binary(Op::Add, Flags::NONE, input, k)
                });
                if peak == 0 && keep_first_peak_live {
                    retained = Some(values);
                }
                for (value, fp_value) in values.into_iter().zip(fp_values) {
                    let twice = b.binary(Op::Add, Flags::NONE, value, value);
                    acc = b.binary(Op::Add, Flags::NONE, acc, twice);
                    let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I64, fp_value);
                    acc = b.binary(Op::Add, Flags::NONE, acc, bits);
                }
            }
            if let Some(values) = retained {
                for value in values {
                    acc = b.binary(Op::Add, Flags::NONE, acc, value);
                }
            }
            b.ret(&[acc]);
            let out = must_ok_msg(must_ok_msg(b.finish_sink(), "valid builder"), "direct codegen");
            assert!(out.stats.mverify_runs >= 1);
            out
        };
        let tpde = compile(DirectRaMode::TpdeRefcount, false);
        let control = compile(DirectRaMode::TpdeNoLastUseFree, false);
        let legacy = compile(DirectRaMode::LegacyFast, false);
        let retained = compile(DirectRaMode::TpdeRefcount, true);
        assert!(tpde.stats.freed_on_last_use > 0);
        assert!(tpde.stats.recycled_spill_slots > 0);
        assert_eq!(control.stats.freed_on_last_use, 0);
        assert!(tpde.stats.spills < control.stats.spills, "{:?} vs {:?}", tpde.stats, control.stats);
        assert!(tpde.stats.spill_slots < control.stats.spill_slots, "{:?} vs {:?}", tpde.stats, control.stats);
        assert!(tpde.stats.frame_bytes < control.stats.frame_bytes, "{:?} vs {:?}", tpde.stats, control.stats);
        assert!(retained.stats.spill_slots > tpde.stats.spill_slots);
        assert!(retained.stats.recycled_spill_slots > 0);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        for (out, coefficient, constant) in [
            (&tpde, 361, 21_780),
            (&control, 361, 21_780),
            (&legacy, 361, 21_780),
            (&retained, 401, 22_600),
        ] {
            #[expect(unsafe_code, reason = "execute verified C-ABI AArch64 code in the native test process")]
            unsafe {
                let executable = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map code");
                let run: extern "C" fn(u64) -> u64 = executable.as_fn();
                for input in [0u64, 13, u64::MAX] {
                    assert_eq!(run(input), input.wrapping_mul(coefficient).wrapping_add(constant));
                }
            }
        }
        #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
        let _ = legacy;
    }

    #[test]
    fn direct_tpde_pointer_offsets_preserve_signed_and_wrapping_semantics() {
        let alloc = heap().alloc();
        let compile = |extend_after_shift| {
            compile_via_direct_sink(|b| {
                let sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(Ty::PTR), Param::of(Ty::I32)],
                    &[Param::of(Ty::I64)],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let base = b.param(Ty::PTR);
                let idx = b.param(Ty::I32);
                let offset = if extend_after_shift {
                    let shift = b.iconst(Ty::I32, 3);
                    let shifted = b.binary(Op::Shl, Flags::NONE, idx, shift);
                    b.convert(Op::Zext, Flags::NONE, Ty::I64, shifted)
                } else {
                    idx
                };
                let ptr = b.ptr_add(Flags::NONE, base, offset);
                let value = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
                b.ret(&[value]);
            }, alloc)
        };
        let signed = compile(false);
        let wrapped = compile(true);
        assert!(signed.stats.mverify_runs >= 1);
        assert!(wrapped.stats.mverify_runs >= 1);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified C-ABI AArch64 code against a local array")]
        unsafe {
            let values = [73u64, 82, 91];
            let signed_code =
                must_ok_msg(blaze_launch_rt::exec::Executable::new(&signed.emitted.code, 0), "map code");
            let wrapped_code =
                must_ok_msg(blaze_launch_rt::exec::Executable::new(&wrapped.emitted.code, 0), "map code");
            let signed_run: extern "C" fn(*const u64, i32) -> u64 = signed_code.as_fn();
            let wrapped_run: extern "C" fn(*const u64, i32) -> u64 = wrapped_code.as_fn();
            assert_eq!(signed_run(values.as_ptr().wrapping_add(1), -8), 73);
            assert_eq!(wrapped_run(values.as_ptr(), 0x2000_0001), 82);
        }
    }

    #[test]
    fn direct_tpde_large_pointer_displacement_dominates_both_branches() {
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let left = b.create_block(BlockKind::Normal);
            let right = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let base = b.param(Ty::PTR);
            let choice = b.param(Ty::I64);
            let offset = b.iconst(Ty::I64, 32_768);
            let ptr = b.ptr_add(Flags::NONE, base, offset);
            let zero = b.iconst(Ty::I64, 0);
            let is_zero = b.icmp(IntCond::Eq, choice, zero);
            b.br(Flags::NONE, is_zero, (left, &[]), (right, &[]));
            b.begin(left);
            let a = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
            b.ret(&[a]);
            b.begin(right);
            let c = b.load(Ty::I64, Flags::NONE, ptr, 8, MemAttrs::aligned(3));
            b.ret(&[c]);
        }, heap().alloc());
        assert!(out.stats.mverify_runs >= 1);
        assert_eq!(out.stats.folded_addrs, 0);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified C-ABI AArch64 code against a local array")]
        unsafe {
            let mut values = [0u64; 4098];
            values[4096] = 123;
            values[4097] = 456;
            let executable =
                must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map code");
            let run: extern "C" fn(*const u64, u64) -> u64 = executable.as_fn();
            assert_eq!(run(values.as_ptr(), 0), 123);
            assert_eq!(run(values.as_ptr(), 1), 456);
        }
    }

    #[test]
    fn direct_tpde_materializes_unencodable_pointer_displacements() {
        for (disp, mem_offset) in [(-257i64, 0), (256, 1), (32_768, 0)] {
            let offset = disp + i64::from(mem_offset);
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let base = b.param(Ty::PTR);
                let disp = b.iconst(Ty::I64, u128::from(disp.cast_unsigned()));
                let ptr = b.ptr_add(Flags::NONE, base, disp);
                let value = b.load(Ty::I64, Flags::NONE, ptr, mem_offset, MemAttrs::aligned(0));
                b.ret(&[value]);
            }, heap().alloc());
            assert!(out.stats.mverify_runs >= 1);
            assert_eq!(out.stats.folded_addrs, 0, "offset {offset}");

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified C-ABI AArch64 code against a local buffer")]
            unsafe {
                let mut bytes = [0u8; 33_040];
                let at = must_ok(usize::try_from(257 + offset));
                let expected = 0x1234_5678_9abc_def0u64;
                bytes[at..at + 8].copy_from_slice(&expected.to_le_bytes());
                let executable =
                    must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map code");
                let run: extern "C" fn(*const u8) -> u64 = executable.as_fn();
                assert_eq!(run(bytes.as_ptr().wrapping_add(257)), expected);
            }
        }
    }

    #[test]
    fn direct_tpde_resolves_cyclic_loop_edge_copies() {
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(16, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            let header = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let count = b.param(Ty::I64);
            let a = b.iconst(Ty::I64, 21);
            let c = b.iconst(Ty::I64, 34);
            let base = b.slot_addr(slot);
            let eight = b.iconst(Ty::I64, 8);
            let ptr = b.ptr_add(Flags::NONE, base, eight);
            b.store(Flags::NONE, c, ptr, 0, MemAttrs::aligned(3));
            b.jump((header, &[count, a, c]));

            b.begin(header);
            let count = b.param(Ty::I64);
            let a = b.param(Ty::I64);
            let c = b.param(Ty::I64);
            let one = b.iconst(Ty::I64, 1);
            let zero = b.iconst(Ty::I64, 0);
            let more = b.icmp(IntCond::Ne, count, zero);
            let next = b.binary(Op::Sub, Flags::NONE, count, one);
            let stored = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
            let result = b.binary(Op::Add, Flags::NONE, a, stored);
            b.br(Flags::NONE, more, (header, &[next, c, a]), (exit, &[result]));

            b.begin(exit);
            let result = b.param(Ty::I64);
            b.ret(&[result]);
        }, heap().alloc());
        assert!(out.stats.mverify_runs >= 1);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute a verified C-ABI loop with parallel copies on its back edge")]
        unsafe {
            let executable = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map code");
            let run: extern "C" fn(u64) -> u64 = executable.as_fn();
            for count in [0u64, 1, 2, 99, 100] {
                assert_eq!(run(count), if count & 1 == 0 { 55 } else { 68 });
            }
        }
    }

    #[test]
    fn direct_wave2a_i128_cyclic_edges_and_integer_conversions() {
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::PTR)], &[Param::of(Ty::I8)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let header = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let count = b.param(Ty::I64);
            let dst = b.param(Ty::PTR);
            let negative = b.iconst(Ty::I8, 0x81);
            let zero_extended = b.convert(Op::Zext, Flags::NONE, Ty::I128, negative);
            let sign_extended = b.convert(Op::Sext, Flags::NONE, Ty::I128, negative);
            b.jump((header, &[count, zero_extended, sign_extended]));

            b.begin(header);
            let count = b.param(Ty::I64);
            let first = b.param(Ty::I128);
            let second = b.param(Ty::I128);
            let zero = b.iconst(Ty::I64, 0);
            let one = b.iconst(Ty::I64, 1);
            let more = b.icmp(IntCond::Ne, count, zero);
            let next = b.binary(Op::Sub, Flags::NONE, count, one);
            b.br(Flags::NONE, more, (header, &[next, second, first]), (exit, &[first, second]));

            b.begin(exit);
            let first = b.param(Ty::I128);
            let second = b.param(Ty::I128);
            b.store(Flags::NONE, first, dst, 0, MemAttrs::aligned(4));
            b.store(Flags::NONE, second, dst, 16, MemAttrs::aligned(4));
            let narrowed = b.convert(Op::Trunc, Flags::NONE, Ty::I8, second);
            b.ret(&[narrowed]);
        }, heap().alloc());
        assert!(out.stats.mverify_runs >= 1);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute a verified C-ABI loop with paired back-edge copies")]
        unsafe {
            let executable = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map code");
            let run: extern "C" fn(u64, *mut u128) -> u8 = executable.as_fn();
            let extended = [0x81, (-127i128).cast_unsigned()];
            for count in [0u64, 1, 2, 99, 100] {
                let mut actual = [0u128; 2];
                assert_eq!(run(count, actual.as_mut_ptr()), 0x81);
                assert_eq!(actual, if count & 1 == 0 { extended } else { [extended[1], extended[0]] });
            }
        }
    }

    #[test]
    fn direct_wave2b_i128_div_rem_matches_native_oracle() {
        for op in [Op::Udiv, Op::Urem, Op::Sdiv, Op::Srem] {
            let out = compile_via_direct_sink_with_machine(MAC_A64, CallMode::GotSlot, |b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ap = b.param(Ty::PTR);
                let bp = b.param(Ty::PTR);
                let dst = b.param(Ty::PTR);
                let a = b.load(Ty::I128, Flags::NONE, ap, 0, MemAttrs::aligned(4));
                let rhs = b.load(Ty::I128, Flags::NONE, bp, 0, MemAttrs::aligned(4));
                let result = b.binary(op, Flags::NONE, a, rhs);
                b.store(Flags::NONE, result, dst, 0, MemAttrs::aligned(4));
                // Both inputs remain live across the compiler-runtime call.
                let sum = b.binary(Op::Add, Flags::NONE, a, rhs);
                b.store(Flags::NONE, sum, dst, 16, MemAttrs::aligned(4));
                b.ret(&[]);
            }, heap().alloc());
            assert_eq!(out.stats.lir_op_allocs, 0);
            assert!(out.stats.mverify_runs >= 1);
            assert_eq!(out.emitted.targets.len(), 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified I128 div/rem with bound compiler-runtime calls")]
            unsafe {
                use crate::opt::tests::std_readiness_tests::load_exec_with_syms;
                let exec = load_exec_with_syms(out.emitted, &[]).0;
                let run: extern "C" fn(*const u128, *const u128, *mut u128) = exec.as_fn();
                for a in [
                    0u128, 1, 17, u128::from(u64::MAX), 1 << 64,
                    (1 << 100) | 0x1234, (1 << 127) - 1, 1 << 127,
                    (-17i128).cast_unsigned(), u128::MAX,
                ] {
                    for rhs in [1u128, 2, 3, 17, u128::from(u64::MAX), 1 << 64, (1 << 100) | 3, 1 << 127, u128::MAX] {
                        if op == Op::Sdiv && a == 1 << 127 && rhs == u128::MAX {
                            continue; // Signed division overflow traps instead of returning a value.
                        }
                        let expected = if op == Op::Udiv { a / rhs }
                            else if op == Op::Urem { a % rhs }
                            else if op == Op::Sdiv { (a.cast_signed() / rhs.cast_signed()).cast_unsigned() }
                            else { a.cast_signed().wrapping_rem(rhs.cast_signed()).cast_unsigned() };
                        let mut actual = [0u128; 2];
                        run(&a, &rhs, actual.as_mut_ptr());
                        assert_eq!(actual, [expected, a.wrapping_add(rhs)], "{op:?} a={a:#x} rhs={rhs:#x}");
                    }
                }
            }
        }
    }

    #[test]
    fn direct_wave2b_i128_overflow_projects_value_and_flag() {
        for op in [
            Op::UaddOverflow, Op::UsubOverflow, Op::SaddOverflow,
            Op::SsubOverflow, Op::UmulOverflow, Op::SmulOverflow,
        ] {
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[Param::of(Ty::I1)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ap = b.param(Ty::PTR);
                let bp = b.param(Ty::PTR);
                let dst = b.param(Ty::PTR);
                let a = b.load(Ty::I128, Flags::NONE, ap, 0, MemAttrs::aligned(4));
                let rhs = b.load(Ty::I128, Flags::NONE, bp, 0, MemAttrs::aligned(4));
                let pair = b.overflow(op, a, rhs);
                let result = b.project(pair, 0);
                let overflow = b.project(pair, 1);
                b.store(Flags::NONE, result, dst, 0, MemAttrs::aligned(4));
                b.ret(&[overflow]);
            }, heap().alloc());
            assert_eq!(out.stats.lir_op_allocs, 0);
            assert!(out.stats.mverify_runs >= 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified I128 overflow arithmetic against Rust value and flag oracles")]
            unsafe {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map I128 overflow");
                let run: extern "C" fn(*const u128, *const u128, *mut u128) -> u32 = exec.as_fn();
                let inputs = [
                    0u128, 1, 2, u128::from(u64::MAX), 1 << 64, (1 << 64) + 1,
                    (1 << 127) - 1, 1 << 127, (1 << 127) + 1, u128::MAX - 1, u128::MAX,
                ];
                for a in inputs {
                    for rhs in inputs {
                        let (expected, overflow) = if op == Op::UaddOverflow { a.overflowing_add(rhs) }
                        else if op == Op::UsubOverflow { a.overflowing_sub(rhs) }
                        else if op == Op::UmulOverflow { a.overflowing_mul(rhs) }
                        else {
                            let (a, rhs) = (a.cast_signed(), rhs.cast_signed());
                            let (value, flag) = if op == Op::SaddOverflow { a.overflowing_add(rhs) }
                                else if op == Op::SsubOverflow { a.overflowing_sub(rhs) }
                                else { a.overflowing_mul(rhs) };
                            (value.cast_unsigned(), flag)
                        };
                        let mut actual = 0u128;
                        assert_eq!(run(&a, &rhs, &mut actual), u32::from(overflow), "{op:?} flag a={a:#x} rhs={rhs:#x}");
                        assert_eq!(actual, expected, "{op:?} value a={a:#x} rhs={rhs:#x}");
                    }
                }
            }
        }
    }

    #[test]
    fn direct_wave2b_i128_switch_compares_both_words() {
        const FIRST: u128 = (0x1234_5678_9abc_def0u128 << 64) | 7;
        const SECOND: u128 = (0xfedc_ba98_7654_3210u128 << 64) | 7;
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let first = b.create_block(BlockKind::Normal);
            let second = b.create_block(BlockKind::Normal);
            let default = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let scrut = b.load(Ty::I128, Flags::NONE, ptr, 0, MemAttrs::aligned(4));
            b.switch(scrut, (default, &[]), &[(FIRST, (first, &[])), (SECOND, (second, &[]))]);
            for (block, answer) in [(first, 1), (second, 2), (default, 3)] {
                b.begin(block);
                let result = b.iconst(Ty::I64, answer);
                b.ret(&[result]);
            }
        }, heap().alloc());
        assert_eq!(out.stats.lir_op_allocs, 0);
        assert!(out.stats.mverify_runs >= 1);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute a verified AArch64 u128 switch with a pointer ABI")]
        unsafe {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map switch");
            let run: extern "C" fn(*const u128) -> u64 = exec.as_fn();
            for (input, expected) in [(FIRST, 1), (SECOND, 2), (FIRST ^ 1, 3), (7, 3)] {
                assert_eq!(run(&input), expected);
            }
        }
    }

    #[test]
    fn direct_wave2b_simd_memory_lanes_and_selection() {
        use blaze_lir::ty::Scalar;
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(
                Conv::C, Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I1)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let input = b.param(Ty::PTR);
            let output = b.param(Ty::PTR);
            let condition = b.param(Ty::I1);
            let offset = b.iconst(Ty::I64, 16);
            let input = b.ptr_add(Flags::NONE, input, offset);
            let output = b.ptr_add(Flags::NONE, output, offset);
            let lanes = must_some(Ty::vector(Scalar::I32, 4));
            let bytes = must_some(Ty::vector(Scalar::I8, 16));
            let loaded = b.load(lanes, Flags::VOLATILE, input, 0, MemAttrs::aligned(0));
            let constant = b.vconst(lanes, &[10, 20, 30, 40]);
            let splat_value = b.extract(loaded, 3);
            let splat = b.convert(Op::Splat, Flags::NONE, lanes, splat_value);
            let mixed = b.shuffle(lanes, loaded, constant, &[1, 4, 3, 6]);
            let alternate = b.insert(splat, splat_value, 2);
            let constant_lane = b.extract(constant, 1);
            let alternate = b.insert(alternate, constant_lane, 1);
            let picked = b.select(Flags::NONE, condition, mixed, alternate);
            let bytes_value = b.convert(Op::Bitcast, Flags::NONE, bytes, picked);
            let wide = b.convert(Op::Bitcast, Flags::NONE, Ty::I128, bytes_value);
            let alternate_wide = b.convert(Op::Bitcast, Flags::NONE, Ty::I128, alternate);
            let picked_wide = b.select(Flags::NONE, condition, wide, alternate_wide);
            let frozen = b.unary(Op::Freeze, Flags::NONE, picked_wide);
            let vector = b.convert(Op::Bitcast, Flags::NONE, lanes, frozen);
            let vector = b.unary(Op::Freeze, Flags::NONE, vector);
            b.store(Flags::VOLATILE, vector, output, 0, MemAttrs::aligned(0));
            let result = b.extract(vector, 1);
            b.ret(&[result]);
        }, heap().alloc());
        assert_eq!(out.stats.lir_op_allocs, 0);
        assert!(out.stats.mverify_runs >= 1);
        assert_eq!(out.stats.folded_addrs, 2);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified SIMD memory accesses within the supplied arrays")]
        unsafe {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map SIMD lanes");
            let run: extern "C" fn(*const u32, *mut u32, bool) -> u32 = exec.as_fn();
            let input = [0, 0, 0, 0, 1, 2, 3, 4];
            for (condition, expected) in [(true, [2, 10, 4, 30]), (false, [4, 20, 4, 4])] {
                let mut output = [u32::MAX; 12];
                assert_eq!(run(input.as_ptr(), output.as_mut_ptr(), condition), expected[1]);
                assert_eq!(output[4..8], expected);
                assert_eq!(output[..4], [u32::MAX; 4]);
                assert_eq!(output[8..], [u32::MAX; 4]);
            }
        }
    }

    #[test]
    fn direct_simd_partial_vectors_swizzle_masks_and_reductions() {
        use blaze_lir::ty::Scalar;
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let mem = MemAttrs::aligned(2);
            let bytes = must_some(Ty::vector(Scalar::I8, 16));
            let values = b.vconst(bytes, &[0x0403_0201, 0, 0, 0]);
            let indices = b.vconst(bytes, &[0xff01_0203, u32::MAX, u32::MAX, u32::MAX]);
            let swapped = b.binary(Op::Swizzle, Flags::NONE, values, indices);
            let sum = b.convert(Op::ReduceAdd, Flags::NONE, Ty::I8, swapped);
            let sum = b.convert(Op::Zext, Flags::NONE, Ty::I32, sum);
            b.store(Flags::NONE, sum, dst, 0, mem);

            let floats = must_some(Ty::vector(Scalar::F32, 2));
            let pair = b.vconst(floats, &[3f32.to_bits(), 5f32.to_bits()]);
            let init = b.fconst(Ty::F32, u128::from(2f32.to_bits()));
            let product = b.reduce_ordered(Op::ReduceFmul, Flags::NONE, init, pair);
            b.store(Flags::NONE, product, dst, 4, mem);

            let mask = must_some(Ty::vector(Scalar::I1, 4));
            let bits = b.vconst(mask, &[0b0100]);
            let set = b.extract(bits, 2);
            let all = b.convert(Op::Splat, Flags::NONE, mask, set);
            let unset = b.extract(bits, 1);
            let changed = b.insert(all, unset, 3);
            let packed = b.convert(Op::Bitmask, Flags::NONE, Ty::I32, changed);
            b.store(Flags::NONE, packed, dst, 8, mem);
            b.ret(&[]);
        }, heap().alloc());
        assert!(out.stats.mverify_runs >= 1);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified SIMD reductions into three aligned output words")]
        unsafe {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map reductions");
            let run: extern "C" fn(*mut u32) = exec.as_fn();
            let mut result = [0u32; 3];
            run(result.as_mut_ptr());
            assert_eq!(result, [9, 30f32.to_bits(), 7]);
        }
    }

    #[test]
    fn direct_wave2b_simd_bitmask_keeps_lane_order() {
        use blaze_lir::ty::Scalar;
        for (lane, count) in [(Scalar::I8, 16), (Scalar::I16, 8), (Scalar::I32, 4), (Scalar::I64, 2)] {
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[Param::of(Ty::I64)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ap = b.param(Ty::PTR);
                let bp = b.param(Ty::PTR);
                let ty = must_some(Ty::vector(lane, count));
                let a = b.load(ty, Flags::NONE, ap, 0, MemAttrs::aligned(0));
                let rhs = b.load(ty, Flags::NONE, bp, 0, MemAttrs::aligned(0));
                let equal = b.icmp(IntCond::Eq, a, rhs);
                let mask = b.convert(Op::Bitmask, Flags::NONE, Ty::I64, equal);
                b.ret(&[mask]);
            }, heap().alloc());
            assert_eq!(out.stats.lir_op_allocs, 0);
            assert!(out.stats.mverify_runs >= 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute a verified NEON compare and mask pack on 16-byte buffers")]
            unsafe {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map SIMD bitmask");
                let run: extern "C" fn(*const u8, *const u8) -> u64 = exec.as_fn();
                let a = [0u8; 16];
                for i in 0..count {
                    let mut rhs = [1u8; 16];
                    let stride = 16 / count.widen_to::<usize>();
                    let start = i.widen_to::<usize>() * stride;
                    rhs[start..start + stride].fill(0);
                    assert_eq!(run(a.as_ptr(), rhs.as_ptr()), 1 << i, "{count} lanes, lane {i}");
                }
            }
        }
    }

    #[test]
    fn direct_wave2b_simd_integer_lane_alu() {
        use blaze_lir::ty::Scalar;
        const OPS: [Op; 15] = [
            Op::Add, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor, Op::Not, Op::Neg,
            Op::Smin, Op::Smax, Op::Umin, Op::Umax, Op::Shl, Op::Lshr, Op::Ashr,
        ];
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ap = b.param(Ty::PTR);
            let bp = b.param(Ty::PTR);
            let output = b.param(Ty::PTR);
            let ty = must_some(Ty::vector(Scalar::I32, 4));
            let a = b.load(ty, Flags::NONE, ap, 0, MemAttrs::aligned(0));
            let rhs = b.load(ty, Flags::NONE, bp, 0, MemAttrs::aligned(0));
            for (i, op) in OPS.into_iter().enumerate() {
                let result = if matches!(op, Op::Not | Op::Neg) {
                    b.unary(op, Flags::NONE, a)
                } else {
                    b.binary(op, Flags::NONE, a, rhs)
                };
                b.store(Flags::NONE, result, output, must_ok(i32::try_from(i)) * 16, MemAttrs::aligned(0));
            }
            b.ret(&[]);
        }, heap().alloc());
        assert_eq!(out.stats.lir_op_allocs, 0);
        assert!(out.stats.mverify_runs >= 1);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified SIMD operations through a pointer ABI")]
        unsafe {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map SIMD integer ALU");
            let run: extern "C" fn(*const u32, *const u32, *mut [u32; 4]) = exec.as_fn();
            let a = [0xffff_ffe3u32, 11, 0x8000_0000, 0x7fff_ffff];
            let rhs = [1u32, 2, 31, 0];
            let mut actual = [[0; 4]; 15];
            run(a.as_ptr(), rhs.as_ptr(), actual.as_mut_ptr());
            for (lane, (x, y)) in a.into_iter().zip(rhs).enumerate() {
                let expected = [
                    x.wrapping_add(y), x.wrapping_sub(y), x.wrapping_mul(y), x & y, x | y, x ^ y, !x,
                    x.wrapping_neg(), x.cast_signed().min(y.cast_signed()).cast_unsigned(),
                    x.cast_signed().max(y.cast_signed()).cast_unsigned(),
                    x.min(y), x.max(y), x << y, x >> y, (x.cast_signed() >> y).cast_unsigned(),
                ];
                for ((op, got), want) in OPS.into_iter().zip(actual).zip(expected) {
                    assert_eq!(got[lane], want, "{op:?} lane {lane}");
                }
            }
        }
    }

    #[test]
    fn direct_simd_compare_select_and_fma() {
        use blaze_lir::ty::Scalar;
        for lanes in [2, 4] {
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ap = b.param(Ty::PTR);
                let bp = b.param(Ty::PTR);
                let output = b.param(Ty::PTR);
                let ty = must_some(Ty::vector(Scalar::F32, lanes));
                let mem = MemAttrs::aligned(0);
                let a = b.load(ty, Flags::NONE, ap, 0, mem);
                let rhs = b.load(ty, Flags::NONE, bp, 0, mem);
                let op = if lanes == 2 { Op::Fma } else { Op::Fmuladd };
                let sum = b.ternary(op, Flags::NONE, a, rhs, rhs);
                let rounded = b.unary(Op::Floor, Flags::NONE, sum);
                let ordered = b.fcmp(blaze_lir::FloatCond::One, a, rhs);
                let selected = b.select(Flags::NONE, ordered, rounded, rhs);
                b.store(Flags::NONE, selected, output, 0, mem);
                let ints = ty.with_elem(Scalar::I32);
                let ai = b.convert(Op::Bitcast, Flags::NONE, ints, a);
                let bi = b.convert(Op::Bitcast, Flags::NONE, ints, rhs);
                let eq = b.icmp(IntCond::Eq, ai, bi);
                let selected = b.select(Flags::NONE, eq, rounded, rhs);
                b.store(Flags::NONE, selected, output, 16, mem);
                let signed = b.binary(Op::Fcopysign, Flags::NONE, rhs, a);
                b.store(Flags::NONE, signed, output, 32, mem);
                b.ret(&[]);
            }, heap().alloc());
            assert!(out.stats.mverify_runs >= 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified SIMD comparisons through the generated pointer ABI")]
            unsafe {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map vector compare");
                let run: extern "C" fn(*const f32, *const f32, *mut f32) = exec.as_fn();
                let a = [f32::NAN, -1.25, 2.0, 1.5];
                let rhs = [1.0, 2.0, 2.0, 3.0];
                let mut result = [0.0; 12];
                run(a.as_ptr(), rhs.as_ptr(), result.as_mut_ptr());
                let n = super::to_idx(lanes);
                assert_eq!(&result[..n], &[1.0, -1.0, 2.0, 7.0][..n]);
                assert_eq!(&result[4..4 + n], &[1.0, 2.0, 6.0, 3.0][..n]);
                for lane in 0..n {
                    assert_eq!(result[8 + lane], rhs[lane].copysign(a[lane]));
                }
            }
        }
    }

    #[test]
    fn direct_wave2b_simd_float_lane_alu() {
        use blaze_lir::ty::Scalar;
        const OPS: [Op; 11] = [
            Op::Fadd, Op::Fsub, Op::Fmul, Op::Fdiv, Op::Fneg, Op::Fabs, Op::Sqrt,
            Op::Fminimum, Op::Fmaximum, Op::FminNum, Op::FmaxNum,
        ];
        let out = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ap = b.param(Ty::PTR);
            let bp = b.param(Ty::PTR);
            let output = b.param(Ty::PTR);
            let ty = must_some(Ty::vector(Scalar::F32, 4));
            let a = b.load(ty, Flags::NONE, ap, 0, MemAttrs::aligned(0));
            let rhs = b.load(ty, Flags::NONE, bp, 0, MemAttrs::aligned(0));
            for (i, op) in OPS.into_iter().enumerate() {
                let result = if matches!(op, Op::Fneg | Op::Fabs | Op::Sqrt) {
                    b.unary(op, Flags::NONE, a)
                } else {
                    b.binary(op, Flags::NONE, a, rhs)
                };
                b.store(Flags::NONE, result, output, must_ok(i32::try_from(i)) * 16, MemAttrs::aligned(0));
            }
            b.ret(&[]);
        }, heap().alloc());
        assert_eq!(out.stats.lir_op_allocs, 0);
        assert!(out.stats.mverify_runs >= 1);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified floating-point SIMD through a pointer ABI")]
        unsafe {
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map SIMD float ALU");
            let run: extern "C" fn(*const f32, *const f32, *mut [f32; 4]) = exec.as_fn();
            let a = [4.0, 1.0, 9.0, -0.0];
            let rhs = [2.0, 4.0, -3.0, 2.0];
            let mut actual = [[0.0f32; 4]; 11];
            run(a.as_ptr(), rhs.as_ptr(), actual.as_mut_ptr());
            let expected: [[f32; 4]; 11] = [
                [6.0, 5.0, 6.0, 2.0], [2.0, -3.0, 12.0, -2.0], [8.0, 4.0, -27.0, -0.0],
                [2.0, 0.25, -3.0, -0.0], [-4.0, -1.0, -9.0, 0.0], [4.0, 1.0, 9.0, 0.0],
                [2.0, 1.0, 3.0, -0.0], [2.0, 1.0, -3.0, -0.0], [4.0, 4.0, 9.0, 2.0],
                [2.0, 1.0, -3.0, -0.0], [4.0, 4.0, 9.0, 2.0],
            ];
            for ((op, got), expected) in OPS.into_iter().zip(actual).zip(expected) {
                assert_eq!(got.map(f32::to_bits), expected.map(f32::to_bits), "{op:?}");
            }
            let a = [f32::NAN; 4];
            run(a.as_ptr(), rhs.as_ptr(), actual.as_mut_ptr());
            assert!(actual[7].iter().chain(actual[8].iter()).all(|value| value.is_nan()));
            assert_eq!(actual[9], rhs);
            assert_eq!(actual[10], rhs);
        }
    }

    #[test]
    fn direct_wave2a_i128_positive_four_byte_offsets_and_q_pair_bitcasts() {
        for off in [4i32, 16, 260, 32_772, 65_540] {
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[Param::of(Ty::I64)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let src = b.param(Ty::PTR);
                let dst = b.param(Ty::PTR);
                let attrs = MemAttrs::aligned(if off == 16 { 4 } else { 2 });
                let q = b.load(Ty::I128, Flags::VOLATILE, src, off, attrs);
                let frozen = b.unary(Op::Freeze, Flags::NONE, q);
                b.store(Flags::VOLATILE, frozen, dst, off, attrs);
                let k = b.iconst(Ty::I128, (0xfedc_ba98_7654_3210u128 << 64) | 9);
                let sum = b.binary(Op::Add, Flags::NONE, frozen, k);
                b.store(Flags::NONE, sum, dst, off + 16, attrs);
                let vec_ty = must_some_msg(Ty::vector(blaze_lir::ty::Scalar::I8, 16), "16 byte vector");
                let vector = b.convert(Op::Bitcast, Flags::NONE, vec_ty, sum);
                let roundtrip = b.convert(Op::Bitcast, Flags::NONE, Ty::I128, vector);
                let frozen = b.unary(Op::Freeze, Flags::NONE, roundtrip);
                b.store(Flags::NONE, frozen, dst, off + 32, attrs);
                let lo = b.convert(Op::Trunc, Flags::NONE, Ty::I64, frozen);
                b.ret(&[lo]);
            }, heap().alloc());
            assert_eq!(out.stats.lir_op_allocs, 0);
            assert!(out.stats.mverify_runs >= 1);

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified AArch64 code on aligned guarded buffers")]
            unsafe {
                use crate::opt::tests::Aligned16;
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map I128 memory");
                let run: extern "C" fn(*const u8, *mut u8) -> u64 = exec.as_fn();
                let mut src = Aligned16([0; 65_600]);
                let mut dst = Aligned16([0xa5; 65_600]);
                let at = must_ok_msg(usize::try_from(off), "positive offset");
                let value = (0x1234_5678_9abc_def0u128 << 64) | u128::from(u64::MAX);
                let sum = value.wrapping_add((0xfedc_ba98_7654_3210u128 << 64) | 9);
                src.0[at..at + 16].copy_from_slice(&value.to_le_bytes());
                assert_eq!(run(src.0.as_ptr(), dst.0.as_mut_ptr()), sum.truncate_to::<u64>());
                assert_eq!(&dst.0[at..at + 16], &value.to_le_bytes());
                assert_eq!(&dst.0[at + 16..at + 32], &sum.to_le_bytes());
                assert_eq!(&dst.0[at + 32..at + 48], &sum.to_le_bytes());
                assert!(dst.0[..at].iter().chain(dst.0[at + 48..].iter()).all(|&b| b == 0xa5));
            }
        }
    }

    #[test]
    fn direct_i128_alu_shifts_and_comparisons_match_native_oracle() {
        let alloc = heap().alloc();
        for op in [
            Op::Add, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor, Op::Neg, Op::Not, Op::Shl,
            Op::Lshr, Op::Ashr, Op::Clz, Op::Ctz, Op::Popcnt, Op::Bswap, Op::Bitrev, Op::Rotl,
            Op::Rotr, Op::SaddSat, Op::UaddSat, Op::SsubSat, Op::UsubSat,
            Op::Umin, Op::Umax, Op::Smin, Op::Smax,
        ] {
            let shifts: &[Option<u128>] = if matches!(op, Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr) {
                &[None, Some(0), Some(1), Some(63), Some(64), Some(65), Some(127), Some(128), Some(255)]
            } else { &[None] };
            for &shift in shifts {
                let out = compile_via_direct_sink(|b| {
                    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let ap = b.param(Ty::PTR);
                    let bp = b.param(Ty::PTR);
                    let dst = b.param(Ty::PTR);
                    let a = b.load(Ty::I128, Flags::NONE, ap, 0, MemAttrs::aligned(4));
                    let rhs = if let Some(k) = shift { b.iconst(Ty::I128, k) }
                        else { b.load(Ty::I128, Flags::NONE, bp, 0, MemAttrs::aligned(4)) };
                    let result = if matches!(op, Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev) { b.unary(op, Flags::NONE, a) }
                        else { b.binary(op, Flags::NONE, a, rhs) };
                    b.store(Flags::NONE, result, dst, 0, MemAttrs::aligned(4));
                    b.ret(&[]);
                }, alloc);
                assert_eq!(out.stats.lir_op_allocs, 0);
                assert!(out.stats.mverify_runs >= 1);
                #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
                #[expect(unsafe_code, reason = "execute verified I128 operations against Rust wrapping arithmetic")]
                unsafe {
                    let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map I128 ALU");
                    let run: extern "C" fn(*const u128, *const u128, *mut u128) = exec.as_fn();
                    for a in [0u128, 1, u128::from(u64::MAX), 1 << 64, (1 << 127) - 1, 1 << 127, u128::MAX] {
                        for rhs in [0u128, 1, 63, 64, 65, 127, 128, 255, 1 << 127, u128::MAX] {
                            let k = shift.unwrap_or(rhs).truncate_to::<u32>();
                            let expected = if op == Op::Add { a.wrapping_add(rhs) }
                            else if op == Op::Sub { a.wrapping_sub(rhs) }
                            else if op == Op::Mul { a.wrapping_mul(rhs) }
                            else if op == Op::And { a & rhs }
                            else if op == Op::Or { a | rhs }
                            else if op == Op::Xor { a ^ rhs }
                            else if op == Op::Neg { a.wrapping_neg() }
                            else if op == Op::Not { !a }
                            else if op == Op::Shl { a.wrapping_shl(k) }
                            else if op == Op::Lshr { a.wrapping_shr(k) }
                            else if op == Op::Ashr { a.cast_signed().wrapping_shr(k).cast_unsigned() }
                            else if op == Op::Clz { u128::from(a.leading_zeros()) }
                            else if op == Op::Ctz { u128::from(a.trailing_zeros()) }
                            else if op == Op::Popcnt { u128::from(a.count_ones()) }
                            else if op == Op::Bswap { a.swap_bytes() }
                            else if op == Op::Bitrev { a.reverse_bits() }
                            else if op == Op::SaddSat { a.cast_signed().saturating_add(rhs.cast_signed()).cast_unsigned() }
                            else if op == Op::UaddSat { a.saturating_add(rhs) }
                            else if op == Op::SsubSat { a.cast_signed().saturating_sub(rhs.cast_signed()).cast_unsigned() }
                            else if op == Op::UsubSat { a.saturating_sub(rhs) }
                            else if op == Op::Smin { a.cast_signed().min(rhs.cast_signed()).cast_unsigned() }
                            else if op == Op::Smax { a.cast_signed().max(rhs.cast_signed()).cast_unsigned() }
                            else if op == Op::Umin { a.min(rhs) }
                            else if op == Op::Umax { a.max(rhs) }
                            else {
                                // Model rotation as a permutation of bit positions.
                                assert!(matches!(op, Op::Rotl | Op::Rotr));
                                let offset = if op == Op::Rotl { k } else { k.wrapping_neg() };
                                let mut rotated = 0u128;
                                for bit in 0u32..128 {
                                    rotated |= ((a >> bit) & 1) << (bit.wrapping_add(offset) & 127);
                                }
                                rotated
                            };
                            let mut actual = 0u128;
                            run(&a, &rhs, &mut actual);
                            assert_eq!(actual, expected, "{op:?} a={a:#x} rhs={rhs:#x} shift={shift:?}");
                        }
                    }
                }
            }
        }
        for cond in [IntCond::Eq, IntCond::Ne, IntCond::Ult, IntCond::Ule, IntCond::Ugt, IntCond::Uge, IntCond::Slt, IntCond::Sle, IntCond::Sgt, IntCond::Sge] {
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[Param::of(Ty::I1)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ap = b.param(Ty::PTR);
                let bp = b.param(Ty::PTR);
                let dst = b.param(Ty::PTR);
                let a = b.load(Ty::I128, Flags::NONE, ap, 0, MemAttrs::aligned(4));
                let rhs = b.load(Ty::I128, Flags::NONE, bp, 0, MemAttrs::aligned(4));
                let cmp = b.icmp(cond, a, rhs);
                let chosen = b.select(Flags::NONE, cmp, a, rhs);
                b.store(Flags::NONE, chosen, dst, 0, MemAttrs::aligned(4));
                b.ret(&[cmp]);
            }, alloc);
            assert!(out.stats.mverify_runs >= 1);
            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute verified I128 comparison and selection against Rust")]
            unsafe {
                let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map I128 compare");
                let run: extern "C" fn(*const u128, *const u128, *mut u128) -> u32 = exec.as_fn();
                for a in [0u128, 1, u128::from(u64::MAX), 1 << 64, 1 << 127, u128::MAX] {
                    for rhs in [0u128, 1, u128::from(u64::MAX), 1 << 64, 1 << 127, u128::MAX] {
                        let (sa, sb) = (a.cast_signed(), rhs.cast_signed());
                        let expected = match cond {
                            IntCond::Eq => a == rhs, IntCond::Ne => a != rhs,
                            IntCond::Ult => a < rhs, IntCond::Ule => a <= rhs,
                            IntCond::Ugt => a > rhs, IntCond::Uge => a >= rhs,
                            IntCond::Slt => sa < sb, IntCond::Sle => sa <= sb,
                            IntCond::Sgt => sa > sb, IntCond::Sge => sa >= sb,
                        };
                        let mut chosen = 0u128;
                        assert_eq!(run(&a, &rhs, &mut chosen), u32::from(expected));
                        assert_eq!(chosen, if expected { a } else { rhs });
                    }
                }
            }
        }
    }

    #[test]
    fn direct_isel_honestly_refuses_unsupported_ops_with_typed_error() {
        let alloc = heap().alloc();
        let sink = DirectFastIselSink::new(&TestNames, DirectIselOpts::new(MAC_A64, CallMode::DirectBl), alloc);
        let mut b = Builder::<Alloc<'_>, DirectFastIselSink<'_>>::with_sink(64, alloc, sink);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let frame = b.machine(Op::FrameAddress);
        b.ret(&[frame]);
        let res = must_ok_msg(b.finish_sink(), "builder structure ok");
        assert!(
            matches!(res, Err(DirectIselError::UnsupportedOp { op: Op::FrameAddress, .. })),
            "expected typed UnsupportedOp for valid pointer-typed FrameAddress"
        );
    }

    #[test]
    fn direct_isel_rejects_volatile_bulk_before_length_handling() {
        let alloc = heap().alloc();
        for op in [Op::Memcpy, Op::Memmove, Op::Memset, Op::Memcmp] {
            for size in [Some(0), Some(8), Some(65536), None] {
                let sink = DirectFastIselSink::new(
                    &TestNames, DirectIselOpts::new(MAC_A64, CallMode::DirectBl), alloc,
                );
                let mut b = Builder::<_, DirectFastIselSink<'_>>::with_sink(64, alloc, sink);
                let src_ty = if op == Op::Memset { Ty::I8 } else { Ty::PTR };
                let params = [Param::of(Ty::PTR), Param::of(src_ty), Param::of(Ty::I64)];
                let sig = b.sig(Conv::C, Variadic::No, &params, &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let dst = b.param(Ty::PTR);
                let src = b.param(src_ty);
                let dynamic = b.param(Ty::I64);
                let len = match size {
                    Some(n) => b.iconst(Ty::I64, n),
                    None => dynamic,
                };
                if op == Op::Memcmp {
                    // Builder::memcmp always supplies Flags::NONE. Exercise the sink directly.
                    let tables = LirTables::new_in(Head::default(), alloc);
                    let val = Value(LirSink::<Alloc<'_>>::value_count(b.sink()));
                    LirSink::<Alloc<'_>>::push_op_with_tables(
                        b.sink_mut(), val, op, Flags::VOLATILE, Ty::I32, 0,
                        &[dst.0, src.0, len.0], &[], 0, 0, &tables.view(),
                    );
                } else {
                    b.bulk(op, Flags::VOLATILE, dst, src, len, MemAttrs::aligned(0));
                }
                assert!(!b.sink().has_calls, "{op:?} {size:?} emitted a call");
                b.ret(&[]);
                let result = must_ok_msg(b.finish_sink(), "builder structure ok");
                assert!(matches!(
                    result,
                    Err(DirectIselError::UnsupportedOp {
                        op: rejected, what: "volatile bulk memory operation", ..
                    }) if rejected == op
                ), "{op:?} {size:?}");
            }
        }
    }

    #[test]
    fn direct_isel_bulk_memmove_memset_memcpy_memcmp_native_arm64_equivalence() {
        let alloc = heap().alloc();

        // 1. Overlap-safe inline `Memmove` (len = 37: 2x Q128 + W32 + B8).
        fn emit_inline_memmove<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let src = b.param(Ty::PTR);
            let len = b.iconst(Ty::I64, 37);
            b.bulk(Op::Memmove, Flags::NONE, dst, src, len, MemAttrs::aligned(0));
            b.ret(&[]);
        }

        // 2. Inline `Memset` covering zero, const non-zero, and dynamic byte across Q128+GPR tails.
        fn emit_inline_memset<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I8)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let buf = b.param(Ty::PTR);
            let dyn_byte = b.param(Ty::I8);
            let k0 = b.iconst(Ty::I8, 0);
            let k5a = b.iconst(Ty::I8, 0x5a);
            let len21 = b.iconst(Ty::I64, 21);
            let len19 = b.iconst(Ty::I64, 19);
            let len17 = b.iconst(Ty::I64, 17);
            let off21 = b.iconst(Ty::I64, 21);
            let off40 = b.iconst(Ty::I64, 40);
            let p1 = b.ptr_add(Flags::NONE, buf, off21);
            let p2 = b.ptr_add(Flags::NONE, buf, off40);
            b.bulk(Op::Memset, Flags::NONE, buf, k0, len21, MemAttrs::aligned(0));
            b.bulk(Op::Memset, Flags::NONE, p1, k5a, len19, MemAttrs::aligned(0));
            b.bulk(Op::Memset, Flags::NONE, p2, dyn_byte, len17, MemAttrs::aligned(0));
            b.ret(&[]);
        }

        // 3. Dynamic/large `Memcpy` + `Memmove` + `Memset` + `Memcmp` lowering to C runtime calls.
        fn emit_dynamic_bulk_calls<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I8)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let src = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let byte = b.param(Ty::I8);
            b.bulk(Op::Memcpy, Flags::NONE, dst, src, len, MemAttrs::aligned(0));
            b.bulk(Op::Memmove, Flags::NONE, dst, src, len, MemAttrs::aligned(0));
            b.bulk(Op::Memset, Flags::NONE, dst, byte, len, MemAttrs::aligned(0));
            let cmp = b.memcmp(dst, src, len, MemAttrs::aligned(0));
            b.ret(&[cmp]);
        }

        let (ref_mm, _) = compile_via_func_sink(emit_inline_memmove, alloc);
        let dir_mm = compile_via_direct_sink(emit_inline_memmove, alloc);
        assert_eq!(dir_mm.stats.lir_op_allocs, 0);
        assert!(dir_mm.emitted.targets.is_empty(), "37B memmove must be inline with zero C calls");

        let (ref_ms, _) = compile_via_func_sink(emit_inline_memset, alloc);
        let dir_ms = compile_via_direct_sink(emit_inline_memset, alloc);
        assert_eq!(dir_ms.stats.lir_op_allocs, 0);
        assert!(dir_ms.emitted.targets.is_empty(), "small memsets must be inline with zero C calls");

        let dir_dyn = compile_via_direct_sink_with_machine(
            MAC_A64,
            CallMode::GotSlot,
            emit_dynamic_bulk_calls,
            alloc,
        );
        assert_eq!(dir_dyn.stats.lir_op_allocs, 0);
        assert_eq!(dir_dyn.emitted.targets.len(), 4, "must reference memcpy, memmove, memset, memcmp");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "native ARM64 JIT verification of inline memmove & memset")]
        unsafe {
            let e_ref_mm = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_mm.code, 0), "map ref mm");
            let e_dir_mm = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_mm.emitted.code, 0), "map dir mm");
            let f_ref: extern "C" fn(*mut u8, *const u8) = e_ref_mm.as_fn();
            let f_dir: extern "C" fn(*mut u8, *const u8) = e_dir_mm.as_fn();

            // Forward overlap (`dst = buf + 5`, `src = buf`) AND backward overlap (`dst = buf`, `src = buf + 5`).
            for &(dst_off, src_off) in &[(5usize, 0usize), (0, 5), (16, 1), (1, 16)] {
                let mut ref_buf = [0u8; 64];
                let mut dir_buf = [0u8; 64];
                for i in 0..64 {
                    ref_buf[i] = must_ok(u8::try_from(i)).wrapping_mul(7).wrapping_add(3);
                    dir_buf[i] = ref_buf[i];
                }
                // SAFETY: each pair shares one mutable base, with both 37-byte ranges
                // inside the 64-byte array (offsets <= 16). Memmove permits overlap.
                let ref_base = ref_buf.as_mut_ptr();
                let dir_base = dir_buf.as_mut_ptr();
                f_ref(ref_base.add(dst_off), ref_base.add(src_off));
                f_dir(dir_base.add(dst_off), dir_base.add(src_off));
                assert_eq!(dir_buf, ref_buf, "inline memmove overlap ({dst_off}, {src_off}) mismatch");
            }

            let e_ref_ms = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_ms.code, 0), "map ref ms");
            let e_dir_ms = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_ms.emitted.code, 0), "map dir ms");
            let g_ref: extern "C" fn(*mut u8, u8) = e_ref_ms.as_fn();
            let g_dir: extern "C" fn(*mut u8, u8) = e_dir_ms.as_fn();
            for &bval in &[0u8, 1, 0xab, 0xff] {
                let mut ref_buf = [0xeeu8; 64];
                let mut dir_buf = [0xeeu8; 64];
                g_ref(ref_buf.as_mut_ptr(), bval);
                g_dir(dir_buf.as_mut_ptr(), bval);
                assert_eq!(dir_buf, ref_buf, "inline memset mismatch for byte={bval:#x}");
            }
        }
    }

    #[test]
    fn direct_isel_overflow_sat_rotate_and_float_minmax_native_arm64_equivalence() {
        let alloc = heap().alloc();

        // 1. Overflow ops (`Uadd`, `Usub`, `Sadd`, `Ssub`, `Umul`, `Smul`) across I8/I32/I64 + Project(0/1).
        fn emit_overflow_mix<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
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
            let mut acc = b.iconst(Ty::I64, 0);
            for op in [
                Op::UaddOverflow,
                Op::UsubOverflow,
                Op::SaddOverflow,
                Op::SsubOverflow,
                Op::UmulOverflow,
                Op::SmulOverflow,
            ] {
                let p64 = b.overflow(op, x, y);
                let v64 = b.project(p64, 0);
                let f64_flag = b.project(p64, 1);
                let f64_ext = b.convert(Op::Zext, Flags::NONE, Ty::I64, f64_flag);
                let k7 = b.iconst(Ty::I64, 7);
                let shifted64 = b.binary(Op::Shl, Flags::NONE, f64_ext, k7);
                let mix64 = b.binary(Op::Xor, Flags::NONE, v64, shifted64);
                acc = b.binary(Op::Add, Flags::NONE, acc, mix64);

                let x32 = b.convert(Op::Trunc, Flags::NONE, Ty::I32, x);
                let y32 = b.convert(Op::Trunc, Flags::NONE, Ty::I32, y);
                let p32 = b.overflow(op, x32, y32);
                let p32_v = b.project(p32, 0);
                let p32_f = b.project(p32, 1);
                let v32 = b.convert(Op::Zext, Flags::NONE, Ty::I64, p32_v);
                let f32_ext = b.convert(Op::Zext, Flags::NONE, Ty::I64, p32_f);
                let mix32 = b.binary(Op::Add, Flags::NONE, v32, f32_ext);
                acc = b.binary(Op::Xor, Flags::NONE, acc, mix32);

                let x8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, x);
                let y8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, y);
                let p8 = b.overflow(op, x8, y8);
                let p8_v = b.project(p8, 0);
                let p8_f = b.project(p8, 1);
                let v8 = b.convert(Op::Zext, Flags::NONE, Ty::I64, p8_v);
                let f8_ext = b.convert(Op::Zext, Flags::NONE, Ty::I64, p8_f);
                let mix8 = b.binary(Op::Add, Flags::NONE, v8, f8_ext);
                acc = b.binary(Op::Add, Flags::NONE, acc, mix8);
            }
            b.ret(&[acc]);
        }

        // 2. Saturating arith (`UaddSat`, `UsubSat`, `SaddSat`, `SsubSat`) + `Rotl`/`Rotr` (const & var).
        fn emit_sat_rot_mix<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let r = b.param(Ty::I64);
            let k13 = b.iconst(Ty::I64, 13);
            let k5 = b.iconst(Ty::I8, 5);
            let mut acc = b.binary(Op::Rotl, Flags::NONE, x, k13);
            let rr = b.binary(Op::Rotr, Flags::NONE, y, r);
            acc = b.binary(Op::Xor, Flags::NONE, acc, rr);
            let x8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, x);
            let y8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, y);
            let r8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, r);
            let rot8c_raw = b.binary(Op::Rotr, Flags::NONE, x8, k5);
            let rot8c = b.convert(Op::Zext, Flags::NONE, Ty::I64, rot8c_raw);
            let rot8v_raw = b.binary(Op::Rotl, Flags::NONE, y8, r8);
            let rot8v = b.convert(Op::Zext, Flags::NONE, Ty::I64, rot8v_raw);
            let rot8_xor = b.binary(Op::Xor, Flags::NONE, rot8c, rot8v);
            acc = b.binary(Op::Add, Flags::NONE, acc, rot8_xor);
            for op in [Op::UaddSat, Op::UsubSat, Op::SaddSat, Op::SsubSat] {
                let s64 = b.binary(op, Flags::NONE, x, y);
                let s8_raw = b.binary(op, Flags::NONE, x8, y8);
                let s8 = b.convert(Op::Zext, Flags::NONE, Ty::I64, s8_raw);
                let s_xor = b.binary(Op::Xor, Flags::NONE, s64, s8);
                acc = b.binary(Op::Add, Flags::NONE, acc, s_xor);
            }
            b.ret(&[acc]);
        }

        // 3. `FminNum`/`FmaxNum`/`Fminimum`/`Fmaximum` on `F64`.
        fn emit_fp_minmax<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64), Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::F64);
            let y = b.param(Ty::F64);
            let a = b.binary(Op::FminNum, Flags::NONE, x, y);
            let c = b.binary(Op::FmaxNum, Flags::NONE, x, y);
            let d = b.binary(Op::Fminimum, Flags::NONE, a, y);
            let e = b.binary(Op::Fmaximum, Flags::NONE, c, x);
            let res = b.binary(Op::Fadd, Flags::NONE, d, e);
            b.ret(&[res]);
        }

        let (ref_ovf, _) = compile_via_func_sink(emit_overflow_mix, alloc);
        let dir_ovf = compile_via_direct_sink(emit_overflow_mix, alloc);
        let (ref_sr, _) = compile_via_func_sink(emit_sat_rot_mix, alloc);
        let dir_sr = compile_via_direct_sink(emit_sat_rot_mix, alloc);
        let (ref_fm, _) = compile_via_func_sink(emit_fp_minmax, alloc);
        let dir_fm = compile_via_direct_sink(emit_fp_minmax, alloc);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "native ARM64 JIT verification of overflow, sat, rotate, float minmax")]
        unsafe {
            let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_ovf.code, 0), "map ref ovf");
            let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_ovf.emitted.code, 0), "map dir ovf");
            let f_ref: extern "C" fn(u64, u64) -> u64 = e_ref.as_fn();
            let f_dir: extern "C" fn(u64, u64) -> u64 = e_dir.as_fn();
            let vals = [
                0u64, 1, 127, 128, 255, u64::from(i32::MAX.cast_unsigned()), u64::from(u32::MAX),
                i64::MAX.cast_unsigned(), i64::MIN.cast_unsigned(), u64::MAX,
            ];
            for &x in &vals {
                for &y in &vals {
                    assert_eq!(f_dir(x, y), f_ref(x, y), "overflow mismatch for ({x:#x}, {y:#x})");
                }
            }

            let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_sr.code, 0), "map ref sr");
            let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_sr.emitted.code, 0), "map dir sr");
            let g_ref: extern "C" fn(u64, u64, u64) -> u64 = e_ref.as_fn();
            let g_dir: extern "C" fn(u64, u64, u64) -> u64 = e_dir.as_fn();
            for &(x, y, r) in &[
                (0u64, 0u64, 0u64),
                (u64::MAX, 1, 7),
                (i64::MIN.cast_unsigned(), 1, 19),
                (0x1234_5678_9abc_def0, 0xfedc_ba98_7654_3210, 63),
                (200, 100, 3),
            ] {
                assert_eq!(g_dir(x, y, r), g_ref(x, y, r), "sat/rot mismatch for ({x:#x}, {y:#x}, {r})");
            }

            let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_fm.code, 0), "map ref fm");
            let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_fm.emitted.code, 0), "map dir fm");
            let h_ref: extern "C" fn(f64, f64) -> f64 = e_ref.as_fn();
            let h_dir: extern "C" fn(f64, f64) -> f64 = e_dir.as_fn();
            for &(x, y) in &[(1.5, -2.5), (0.0, -0.0), (f64::NAN, 3.0), (f64::INFINITY, -1.0)] {
                assert_eq!(h_dir(x, y).to_bits(), h_ref(x, y).to_bits(), "fp minmax mismatch for ({x}, {y})");
            }
        }
    }

    #[test]
    fn direct_isel_atomics_fence_and_tls_native_arm64_equivalence() {
        let alloc = heap().alloc();

        fn emit_atomic_suite<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            let init = b.param(Ty::I64);
            let acq = Flags::NONE.with_ordering(blaze_lir::Ordering::Acquire);
            let rel = Flags::NONE.with_ordering(blaze_lir::Ordering::Release);
            let seq = Flags::NONE.with_ordering(blaze_lir::Ordering::SeqCst);
            let cas_f = seq.with_failure(blaze_lir::Ordering::Acquire);

            b.atomic_store(rel, init, ptr, MemAttrs::aligned(3));
            b.fence(seq);
            b.fence(Flags::SINGLE_THREAD.with_ordering(blaze_lir::Ordering::Acquire));
            let v0 = b.atomic_load(Ty::I64, acq, ptr, MemAttrs::aligned(3));
            let k10 = b.iconst(Ty::I64, 10);
            let old_add = b.atomic_rmw(blaze_lir::AtomicRmw::Add, seq, ptr, k10, MemAttrs::aligned(3));
            let k3 = b.iconst(Ty::I64, 3);
            let old_xor = b.atomic_rmw(blaze_lir::AtomicRmw::Xor, seq, ptr, k3, MemAttrs::aligned(3));
            let k_nand = b.iconst(Ty::I64, 0xff);
            let old_nand = b.atomic_rmw(blaze_lir::AtomicRmw::Nand, seq, ptr, k_nand, MemAttrs::aligned(3));
            let cur = b.atomic_load(Ty::I64, acq, ptr, MemAttrs::aligned(3));
            let k99 = b.iconst(Ty::I64, 99);
            let cas_ok = b.cmpxchg(cas_f, ptr, cur, k99, MemAttrs::aligned(3));
            let cas_old = b.project(cas_ok, 0);
            let cas_ok_flag = b.project(cas_ok, 1);
            let cas_succ = b.convert(Op::Zext, Flags::NONE, Ty::I64, cas_ok_flag);
            let wrong = b.iconst(Ty::I64, 12345);
            let cas_fail = b.cmpxchg(cas_f, ptr, wrong, init, MemAttrs::aligned(3));
            let cas_fail_flag = b.project(cas_fail, 1);
            let fail_flag = b.convert(Op::Zext, Flags::NONE, Ty::I64, cas_fail_flag);
            let final_v = b.atomic_load(Ty::I64, Flags::NONE.with_ordering(blaze_lir::Ordering::Relaxed), ptr, MemAttrs::aligned(3));

            let s0 = b.binary(Op::Add, Flags::NONE, v0, old_add);
            let s1 = b.binary(Op::Xor, Flags::NONE, s0, old_xor);
            let s2 = b.binary(Op::Add, Flags::NONE, s1, old_nand);
            let s3 = b.binary(Op::Add, Flags::NONE, s2, cas_old);
            let s4 = b.binary(Op::Add, Flags::NONE, s3, cas_succ);
            let s5 = b.binary(Op::Sub, Flags::NONE, s4, fail_flag);
            let out = b.binary(Op::Add, Flags::NONE, s5, final_v);
            b.ret(&[out]);
        }

        // Verify both LL/SC (`MAC_A64`) AND FEAT_LSE (`MAC_A64_LSE`) paths!
        let (ref_llsc, _) = compile_via_func_sink(emit_atomic_suite, alloc);
        let dir_llsc = compile_via_direct_sink_with_machine(MAC_A64, CallMode::DirectBl, emit_atomic_suite, alloc);
        let dir_lse = compile_via_direct_sink_with_machine(MAC_A64_LSE, CallMode::DirectBl, emit_atomic_suite, alloc);
        assert_eq!(dir_llsc.stats.lir_op_allocs, 0);
        assert_eq!(dir_lse.stats.lir_op_allocs, 0);

        // Verify `Op::TlsAddr` compiles cleanly with PostRa verification and emits expected targets.
        fn emit_tls<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
            b.set_signature(sig);
            let tls_ref = b.reference(RefKind::Tls, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.tls_addr(tls_ref);
            b.ret(&[p]);
        }
        let dir_tls = compile_via_direct_sink_with_machine(MAC_A64, CallMode::GotSlot, emit_tls, alloc);
        assert_eq!(dir_tls.stats.lir_op_allocs, 0);
        assert_eq!(dir_tls.emitted.targets.len(), 3, "TlsAddr must intern TlsDesc, Tls(0), and TlsGetter");
        let windows = Machine { os: Os::Windows, ..MAC_A64 };
        let pe = compile_via_direct_sink_with_machine(windows, CallMode::GotSlot, emit_tls, alloc);
        assert_eq!(pe.emitted.targets.len(), 2, "PE TLS uses the loader instead of TlsGetter");
        assert!(pe.emitted.code.chunks_exact(4).any(|w| {
            u32::from_le_bytes([w[0], w[1], w[2], w[3]]) & !31 == 0xf940_2e40
        }));

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "native ARM64 JIT verification of LL/SC and FEAT_LSE atomics")]
        unsafe {
            let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_llsc.code, 0), "map ref atomic");
            let e_llsc = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_llsc.emitted.code, 0), "map dir llsc");
            let e_lse = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_lse.emitted.code, 0), "map dir lse");
            let f_ref: extern "C" fn(*mut u64, u64) -> u64 = e_ref.as_fn();
            let f_llsc: extern "C" fn(*mut u64, u64) -> u64 = e_llsc.as_fn();
            let f_lse: extern "C" fn(*mut u64, u64) -> u64 = e_lse.as_fn();
            for &init in &[0u64, 42, 0x1234_5678_9abc_def0, u64::MAX - 5] {
                let mut cell_ref = 0u64;
                let mut cell_llsc = 0u64;
                let mut cell_lse = 0u64;
                let r_ref = f_ref(&mut cell_ref, init);
                let r_llsc = f_llsc(&mut cell_llsc, init);
                let r_lse = f_lse(&mut cell_lse, init);
                assert_eq!(r_llsc, r_ref, "LL/SC atomic mismatch for init={init:#x}");
                assert_eq!(cell_llsc, cell_ref, "LL/SC final cell mismatch for init={init:#x}");
                assert_eq!(r_lse, r_ref, "LSE atomic mismatch for init={init:#x}");
                assert_eq!(cell_lse, cell_ref, "LSE final cell mismatch for init={init:#x}");
                assert_eq!(cell_lse, 99);
            }
        }
    }

    #[test]
    fn direct_isel_float_switch_and_large_frame_native_arm64_equivalence() {
        let alloc = heap().alloc();

        // 1. Float + Fcmp + Select + Fma
        fn emit_fp_fn<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::F64)],
                &[Param::of(Ty::F64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::F64);
            let y = b.param(Ty::F64);
            let z = b.param(Ty::F64);
            let fma = b.ternary(Op::Fma, Flags::NONE, x, y, z);
            let gt = b.fcmp(blaze_lir::FloatCond::Ogt, fma, z);
            let diff = b.binary(Op::Fsub, Flags::NONE, fma, y);
            let chosen = b.select(Flags::NONE, gt, fma, diff);
            b.ret(&[chosen]);
        }

        // The far slot is beyond the scaled u12 range of a 64-bit store.
        fn emit_switch_large_frame_fn<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let _pad = b.slot(33_000, 4, SlotKind::Temp);
            let far_slot = b.slot(16, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            let c0 = b.create_block(BlockKind::Normal);
            let c1 = b.create_block(BlockKind::Normal);
            let def = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let tag = b.param(Ty::I32);
            let val = b.param(Ty::I64);
            let far_p = b.slot_addr(far_slot);
            b.store(Flags::NONE, val, far_p, 0, MemAttrs::aligned(3));
            b.switch(tag, (def, &[]), &[(0, (c0, &[])), (1, (c1, &[]))]);

            b.begin(c0);
            let k10 = b.iconst(Ty::I64, 10);
            let v0 = b.load(Ty::I64, Flags::NONE, far_p, 0, MemAttrs::aligned(3));
            let r0 = b.binary(Op::Add, Flags::NONE, v0, k10);
            b.jump((merge, &[r0]));

            b.begin(c1);
            let k3 = b.iconst(Ty::I64, 3);
            let v1 = b.load(Ty::I64, Flags::NONE, far_p, 0, MemAttrs::aligned(3));
            let r1 = b.binary(Op::Mul, Flags::NONE, v1, k3);
            b.jump((merge, &[r1]));

            b.begin(def);
            let v2 = b.load(Ty::I64, Flags::NONE, far_p, 0, MemAttrs::aligned(3));
            let r2 = b.unary(Op::Neg, Flags::NONE, v2);
            b.jump((merge, &[r2]));

            b.begin(merge);
            let out = b.param(Ty::I64);
            b.ret(&[out]);
        }

        let (ref_fp, _) = compile_via_func_sink(emit_fp_fn, alloc);
        let dir_fp = compile_via_direct_sink(emit_fp_fn, alloc);
        assert_eq!(dir_fp.stats.lir_op_allocs, 0);

        let (ref_sw, _) = compile_via_func_sink(emit_switch_large_frame_fn, alloc);
        let dir_sw = compile_via_direct_sink(emit_switch_large_frame_fn, alloc);
        assert_eq!(dir_sw.stats.lir_op_allocs, 0);
        assert!(dir_sw.stats.slot_fixups_patched >= 1);
        assert!(dir_sw.stats.frame_bytes > 32_760);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "native ARM64 JIT verification of emitted machine code")]
        unsafe {
            let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_fp.code, 0), "map ref fp");
            let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_fp.emitted.code, 0), "map dir fp");
            let f_ref: extern "C" fn(f64, f64, f64) -> f64 = e_ref.as_fn();
            let f_dir: extern "C" fn(f64, f64, f64) -> f64 = e_dir.as_fn();
            for &(x, y, z) in &[(2.5, 4.0, 1.0), (-3.0, 2.0, 10.0), (0.0, 5.5, -1.25)] {
                assert_eq!(f_dir(x, y, z).to_bits(), f_ref(x, y, z).to_bits());
            }

            let e_ref = must_ok_msg(blaze_launch_rt::exec::Executable::new(&ref_sw.code, 0), "map ref sw");
            let e_dir = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_sw.emitted.code, 0), "map dir sw");
            let f_ref: extern "C" fn(i32, i64) -> i64 = e_ref.as_fn();
            let f_dir: extern "C" fn(i32, i64) -> i64 = e_dir.as_fn();
            for &(tag, val) in &[(0, 42), (1, 17), (2, 99), (-1, -5)] {
                assert_eq!(f_dir(tag, val), f_ref(tag, val), "switch+large-frame mismatch for ({tag}, {val})");
            }
        }
    }

    #[test]
    fn direct_isel_benchmark_allocations_and_compile_time() {
        #[cfg(unix)]
        use blaze_launch_rt::telemetry::now_ns;
        let base_alloc = heap().alloc();
        const ITERS: usize = 200;

        // Measure END-TO-END allocations (Builder + LIR + verify + layout + sel + mra_fast +
        // prologue + mencode + build_emitted) AND compile time across `ITERS * 4` = 800 compiles!
        let func_allocs = Cell::new(0usize);
        let func_bytes = Cell::new(0usize);
        let func_erased = blaze_own::Erased::new(CountingAlloc {
            inner: base_alloc,
            allocs: &func_allocs,
            bytes: &func_bytes,
        });
        let fa = func_erased.handle();
        let mise_opts = MIseOpts {
            machine: MAC_A64,
            call_mode: CallMode::DirectBl,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: true,
            sfi: None,
        };
        #[cfg(unix)]
        let t0 = now_ns();
        for _ in 0..ITERS {
            let mut b: Builder<_, Full> = Builder::new_in(64, fa);
            emit_arith_fn(&mut b);
            let vf = must_ok_msg(VerifiedFunc::new(must_ok_msg(b.finish(), "ok")), "vf");
            let _ = must_ok_msg(emit_mfunc_ssa_a64_with_verify(vf.verified(), &TestNames, mise_opts, false, fa), "emit");

            let mut b: Builder<_, Full> = Builder::new_in(64, fa);
            emit_loop_branch_fn(&mut b);
            let vf = must_ok_msg(VerifiedFunc::new(must_ok_msg(b.finish(), "ok")), "vf");
            let _ = must_ok_msg(emit_mfunc_ssa_a64_with_verify(vf.verified(), &TestNames, mise_opts, false, fa), "emit");

            let mut b: Builder<_, Full> = Builder::new_in(64, fa);
            emit_slots_structs_fn(&mut b);
            let vf = must_ok_msg(VerifiedFunc::new(must_ok_msg(b.finish(), "ok")), "vf");
            let _ = must_ok_msg(emit_mfunc_ssa_a64_with_verify(vf.verified(), &TestNames, mise_opts, false, fa), "emit");

            let mut b: Builder<_, Full> = Builder::new_in(64, fa);
            emit_call_and_slot_fn(&mut b);
            let vf = must_ok_msg(VerifiedFunc::new(must_ok_msg(b.finish(), "ok")), "vf");
            let _ = must_ok_msg(emit_mfunc_ssa_a64_with_verify(vf.verified(), &TestNames, mise_opts, false, fa), "emit");
        }
        #[cfg(unix)]
        let func_us = now_ns().checked_sub(t0).map(|ns| ns / 1_000);

        let dir_allocs = Cell::new(0usize);
        let dir_bytes = Cell::new(0usize);
        let dir_erased = blaze_own::Erased::new(CountingAlloc {
            inner: base_alloc,
            allocs: &dir_allocs,
            bytes: &dir_bytes,
        });
        let da = dir_erased.handle();
        let mut dir_opts = DirectIselOpts::new(MAC_A64, CallMode::DirectBl);
        dir_opts.verify_intermediate = false;
        #[cfg(unix)]
        let t1 = now_ns();
        for _ in 0..ITERS {
            let mut b = Builder::with_sink(64, da, DirectFastIselSink::new(&TestNames, dir_opts, da));
            emit_arith_fn(&mut b);
            let out = must_ok_msg(must_ok_msg(b.finish_sink(), "ok"), "emit");
            assert_eq!(out.stats.lir_op_allocs, 0);

            let mut b = Builder::with_sink(64, da, DirectFastIselSink::new(&TestNames, dir_opts, da));
            emit_loop_branch_fn(&mut b);
            let out = must_ok_msg(must_ok_msg(b.finish_sink(), "ok"), "emit");
            assert_eq!(out.stats.lir_op_allocs, 0);

            let mut b = Builder::with_sink(64, da, DirectFastIselSink::new(&TestNames, dir_opts, da));
            emit_slots_structs_fn(&mut b);
            let out = must_ok_msg(must_ok_msg(b.finish_sink(), "ok"), "emit");
            assert_eq!(out.stats.lir_op_allocs, 0);

            let mut b = Builder::with_sink(64, da, DirectFastIselSink::new(&TestNames, dir_opts, da));
            emit_call_and_slot_fn(&mut b);
            let out = must_ok_msg(must_ok_msg(b.finish_sink(), "ok"), "emit");
            assert_eq!(out.stats.lir_op_allocs, 0);
        }
        #[cfg(unix)]
        let timings_us = func_us.zip(now_ns().checked_sub(t1).map(|ns| ns / 1_000));
        #[cfg(not(unix))]
        let timings_us: Option<(u64, u64)> = None;

        assert!(
            dir_allocs.get() < func_allocs.get() && dir_bytes.get() < func_bytes.get(),
            "{ITERS}x4 functions, FuncSink ({} allocs / {} B) vs DirectFastIselSink ({} allocs / {} B), times in us {timings_us:?}",
            func_allocs.get(),
            func_bytes.get(),
            dir_allocs.get(),
            dir_bytes.get(),
        );
    }

    /// Causal proof (Bug 2 / Rule 23): `DirectFastIselSink` MUST color disjoint large stack slots
    /// so sequential 1 MiB temporaries (12 MiB total uncolored — exceeding macOS's 8 MiB main
    /// stack!) fold into a single ~1 MiB stack frame, while simultaneously-live overlapping slots
    /// remain disjoint and execute bit-identically to the reference tier.
    #[test]
    fn direct_isel_colors_disjoint_large_stack_slots_and_preserves_overlapping_live_slots() {
        let alloc = heap().alloc();

        // 12 sequential disjoint 1 MiB slots = 12 MiB uncolored -> MUST color to < 2 MiB!
        fn emit_disjoint_12mib_slots<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let mut slots = [SlotId(0); 12];
            for s in &mut slots {
                *s = b.slot(1 << 20, 4, SlotKind::Temp);
            }
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut acc = b.param(Ty::I64);
            for (i, &slot) in slots.iter().enumerate() {
                b.slot_live(slot);
                let p = b.slot_addr(slot);
                let k = b.iconst(Ty::I64, u128::try_from(i).unwrap_or(0) + 1);
                let val = b.binary(Op::Add, Flags::NONE, acc, k);
                b.store(Flags::NONE, val, p, 0, MemAttrs::aligned(3));
                let loaded = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
                b.slot_dead(slot);
                acc = loaded;
            }
            b.ret(&[acc]);
        }

        // 2 overlapping 2 KiB slots live at the same time -> MUST stay disjoint (>= 4 KiB frame)!
        fn emit_overlapping_live_slots<A: Allocator + Clone, S: Sink<A>>(b: &mut Builder<A, S>) {
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let s0 = b.slot(2048, 4, SlotKind::Named);
            let s1 = b.slot(2048, 4, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I64);
            let b_val = b.param(Ty::I64);
            b.slot_live(s0);
            b.slot_live(s1);
            let p0 = b.slot_addr(s0);
            let p1 = b.slot_addr(s1);
            b.store(Flags::NONE, a, p0, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, b_val, p1, 0, MemAttrs::aligned(3));
            let r0 = b.load(Ty::I64, Flags::NONE, p0, 0, MemAttrs::aligned(3));
            let r1 = b.load(Ty::I64, Flags::NONE, p1, 0, MemAttrs::aligned(3));
            b.slot_dead(s0);
            b.slot_dead(s1);
            let sum = b.binary(Op::Add, Flags::NONE, r0, r1);
            b.ret(&[sum]);
        }

        let dir_disjoint = compile_via_direct_sink(emit_disjoint_12mib_slots, alloc);
        assert!(
            dir_disjoint.emitted.frame < (2 << 20),
            "12 sequential disjoint 1 MiB slots must color to < 2 MiB (got {} bytes)",
            dir_disjoint.emitted.frame
        );
        assert!(
            dir_disjoint.emitted.frame >= (1 << 20),
            "colored frame must still hold one 1 MiB slot (got {} bytes)",
            dir_disjoint.emitted.frame
        );

        let dir_overlap = compile_via_direct_sink(emit_overlapping_live_slots, alloc);
        assert!(
            dir_overlap.emitted.frame >= 4096,
            "simultaneously-live 2 KiB slots must remain disjoint (got {} bytes)",
            dir_overlap.emitted.frame
        );

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "native ARM64 JIT verification of colored stack slots")]
        unsafe {
            let e_dis = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_disjoint.emitted.code, 0), "map disjoint");
            let f_dis: extern "C" fn(i64) -> i64 = e_dis.as_fn();
            assert_eq!(f_dis(100), 100 + 78, "12 disjoint 1 MiB slots must execute without overflowing 8 MiB stack");

            let e_ov = must_ok_msg(blaze_launch_rt::exec::Executable::new(&dir_overlap.emitted.code, 0), "map overlap");
            let f_ov: extern "C" fn(i64, i64) -> i64 = e_ov.as_fn();
            assert_eq!(f_ov(0x1111_2222, 0x3333_4444), 0x4444_6666);
        }
    }

    #[test]
    fn direct_isel_handles_all_int_float_and_i128_conversions() {
        // The matrix covers all valid shapes. Reject invalid scalar pairs too.
        for op in [Op::SitoFp, Op::UitoFp] {
            assert!(direct_op_admission(op, Ty::F64, 0, &[], |_| Ty::PTR, false).is_err());
        }
        for op in [Op::FptoSi, Op::FptoUi] {
            for src in [Ty::F32, Ty::F64] {
                assert!(direct_op_admission(op, Ty::PTR, 0, &[], |_| src, false).is_err());
            }
        }
        assert!(direct_op_admission(Op::Fpext, Ty::F64, 0, &[], |_| Ty::F64, false).is_err());
        assert!(direct_op_admission(Op::Fptrunc, Ty::F32, 0, &[], |_| Ty::F32, false).is_err());

        let alloc = heap().alloc();

        // Exact `core::convert::num::<const impl From<u32> for f64>::from` pattern:
        // checks the signed lower and unsigned upper bounds before converting `u32 -> f64`.
        let from_u32_out = compile_via_direct_sink_with_machine(MAC_A64, CallMode::GotSlot, |b| {
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::F64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let ok1 = b.create_block(BlockKind::Normal);
            let ok2 = b.create_block(BlockKind::Normal);
            let trap = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let small = b.param(Ty::I32);
            let fmin = b.fconst(Ty::F64, u128::from(f64::MIN.to_bits()));
            let fmin_i128 = b.convert(Op::FptoSi, Flags::NONE, Ty::I128, fmin);
            let u32_min_i128 = b.iconst(Ty::I128, 0);
            let c1 = b.icmp(IntCond::Sle, fmin_i128, u32_min_i128);
            b.br(Flags::NONE, c1, (ok1, &[]), (trap, &[]));
            b.begin(ok1);
            let fmax = b.fconst(Ty::F64, u128::from(f64::MAX.to_bits()));
            let fmax_u128 = b.convert(Op::FptoUi, Flags::NONE, Ty::I128, fmax);
            let u32_max_u128 = b.iconst(Ty::I128, u128::from(u32::MAX));
            let c2 = b.icmp(IntCond::Ule, u32_max_u128, fmax_u128);
            b.br(Flags::NONE, c2, (ok2, &[]), (trap, &[]));
            b.begin(ok2);
            let out = b.convert(Op::UitoFp, Flags::NONE, Ty::F64, small);
            b.ret(&[out]);
            b.begin(trap);
            b.trap(1);
        }, alloc);
        assert!(from_u32_out.stats.mverify_runs >= 1);

        let compile_conv = |op: Op, flags: Flags, from: Ty, to: Ty| {
            compile_via_direct_sink_with_machine(MAC_A64, CallMode::GotSlot, |b| {
                if from == Ty::I128 {
                    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(to)]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let ptr = b.param(Ty::PTR);
                    let x = b.load(Ty::I128, Flags::NONE, ptr, 0, MemAttrs::aligned(4));
                    let y = b.convert(op, flags, to, x);
                    b.ret(&[y]);
                } else if to == Ty::I128 {
                    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(from), Param::of(Ty::PTR)], &[]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let x = b.param(from);
                    let out_ptr = b.param(Ty::PTR);
                    let y = b.convert(op, flags, Ty::I128, x);
                    b.store(Flags::NONE, y, out_ptr, 0, MemAttrs::aligned(4));
                    b.ret(&[]);
                } else {
                    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(from)], &[Param::of(to)]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let x = b.param(from);
                    let y = b.convert(op, flags, to, x);
                    b.ret(&[y]);
                }
            }, alloc)
        };

        let i64_to_f64 = compile_conv(Op::SitoFp, Flags::NONE, Ty::I64, Ty::F64);
        let i128_to_f64 = compile_conv(Op::SitoFp, Flags::NONE, Ty::I128, Ty::F64);
        let u128_to_f64 = compile_conv(Op::UitoFp, Flags::NONE, Ty::I128, Ty::F64);
        let f64_to_i64 = compile_conv(Op::FptoSi, Flags::NONE, Ty::F64, Ty::I64);
        let f64_to_u64 = compile_conv(Op::FptoUi, Flags::NONE, Ty::F64, Ty::I64);
        let f64_to_i128 = compile_conv(Op::FptoSi, Flags::NONE, Ty::F64, Ty::I128);
        let f64_to_u128 = compile_conv(Op::FptoUi, Flags::NONE, Ty::F64, Ty::I128);
        let f32_to_i128 = compile_conv(Op::FptoSi, Flags::NONE, Ty::F32, Ty::I128);
        let f32_to_u128 = compile_conv(Op::FptoUi, Flags::NONE, Ty::F32, Ty::I128);
        let f32_to_f64 = compile_conv(Op::Fpext, Flags::NONE, Ty::F32, Ty::F64);
        let f64_to_f32 = compile_conv(Op::Fptrunc, Flags::NONE, Ty::F64, Ty::F32);

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified AArch64 direct-isel code with matching C ABI")]
        unsafe {
            use crate::opt::tests::std_readiness_tests::load_exec_with_syms;

            let (exec_from_u32, _) = load_exec_with_syms(from_u32_out.emitted, &[]);
            let f_from_u32: extern "C" fn(u32) -> f64 = exec_from_u32.as_fn();
            for v in [0u32, 1, 42, u32::MAX] {
                assert_eq!(f_from_u32(v).to_bits(), f64::from(v).to_bits());
            }

            let (ex, _) = load_exec_with_syms(i64_to_f64.emitted, &[]);
            let f: extern "C" fn(i64) -> f64 = ex.as_fn();
            for (v, expected) in [
                (i64::MIN, -2.0f64.powi(63)), (-42, -42.0), (0, 0.0), (42, 42.0), (i64::MAX, 2.0f64.powi(63)),
            ] {
                assert_eq!(f(v).to_bits(), expected.to_bits());
            }

            let (ex, _) = load_exec_with_syms(i128_to_f64.emitted, &[]);
            let f: extern "C" fn(*const i128) -> f64 = ex.as_fn();
            for (v, expected) in [
                (i128::MIN, -2.0f64.powi(127)), (-42, -42.0), (0, 0.0), (42, 42.0), (i128::MAX, 2.0f64.powi(127)),
            ] {
                assert_eq!(f(&v).to_bits(), expected.to_bits());
            }

            let (ex, _) = load_exec_with_syms(u128_to_f64.emitted, &[]);
            let f: extern "C" fn(*const u128) -> f64 = ex.as_fn();
            for (v, expected) in [
                (0u128, 0.0), (42, 42.0), (1u128 << 100, 2.0f64.powi(100)), (u128::MAX, 2.0f64.powi(128)),
            ] {
                assert_eq!(f(&v).to_bits(), expected.to_bits());
            }

            let (ex, _) = load_exec_with_syms(f64_to_i64.emitted, &[]);
            let f: extern "C" fn(f64) -> i64 = ex.as_fn();
            for (v, expected) in [
                (f64::NAN, 0), (f64::NEG_INFINITY, i64::MIN), (f64::MIN, i64::MIN),
                (-42.9, -42), (0.0, 0), (42.9, 42), (f64::MAX, i64::MAX), (f64::INFINITY, i64::MAX),
            ] {
                assert_eq!(f(v), expected);
            }

            let (ex, _) = load_exec_with_syms(f64_to_u64.emitted, &[]);
            let f: extern "C" fn(f64) -> u64 = ex.as_fn();
            for (v, expected) in [
                (f64::NAN, 0), (f64::NEG_INFINITY, 0), (-1.0, 0), (-0.5, 0),
                (0.0, 0), (42.9, 42), (f64::MAX, u64::MAX), (f64::INFINITY, u64::MAX),
            ] {
                assert_eq!(f(v), expected);
            }

            let (ex, _) = load_exec_with_syms(f64_to_i128.emitted, &[]);
            let f: extern "C" fn(f64, *mut i128) = ex.as_fn();
            for (v, expected) in [
                (f64::NAN, 0), (f64::NEG_INFINITY, i128::MIN), (f64::MIN, i128::MIN),
                (-2.0f64.powi(127), i128::MIN), (-42.9, -42), (-0.0, 0), (0.0, 0), (42.9, 42),
                (2.0f64.powi(127), i128::MAX), (f64::MAX, i128::MAX), (f64::INFINITY, i128::MAX),
            ] {
                let mut got = 0i128;
                f(v, &mut got);
                assert_eq!(got, expected, "direct_isel f64->i128 mismatch on {v:?}");
            }

            let (ex, _) = load_exec_with_syms(f64_to_u128.emitted, &[]);
            let f: extern "C" fn(f64, *mut u128) = ex.as_fn();
            for (v, expected) in [
                (f64::NAN, 0), (f64::NEG_INFINITY, 0), (-1.0, 0), (-0.5, 0), (-0.0, 0),
                (0.0, 0), (0.9999, 0), (1.0, 1), (42.9, 42), (2.0f64.powi(128), u128::MAX),
                (f64::MAX, u128::MAX), (f64::INFINITY, u128::MAX),
            ] {
                let mut got = 0u128;
                f(v, &mut got);
                assert_eq!(got, expected, "direct_isel f64->u128 mismatch on {v:?}");
            }

            let (ex, _) = load_exec_with_syms(f32_to_i128.emitted, &[]);
            let f: extern "C" fn(f32, *mut i128) = ex.as_fn();
            for (v, expected) in [
                (f32::NAN, 0), (f32::NEG_INFINITY, i128::MIN), (f32::MIN, i128::MIN),
                (-42.9, -42), (0.0, 0), (42.9, 42), (f32::MAX, i128::MAX), (f32::INFINITY, i128::MAX),
            ] {
                let mut got = 0i128;
                f(v, &mut got);
                assert_eq!(got, expected, "direct_isel f32->i128 mismatch on {v:?}");
            }

            let (ex, _) = load_exec_with_syms(f32_to_u128.emitted, &[]);
            let f: extern "C" fn(f32, *mut u128) = ex.as_fn();
            for (v, expected) in [
                (f32::NAN, 0), (f32::NEG_INFINITY, 0), (-1.0, 0), (-0.5, 0), (0.0, 0), (0.5, 0),
                (1.0, 1), (42.9, 42), (f32::MAX, u128::MAX << 104), (f32::INFINITY, u128::MAX),
            ] {
                let mut got = 0u128;
                f(v, &mut got);
                assert_eq!(got, expected, "direct_isel f32->u128 mismatch on {v:?}");
            }

            let (ex, _) = load_exec_with_syms(f32_to_f64.emitted, &[]);
            let f: extern "C" fn(f32) -> f64 = ex.as_fn();
            for v in [-1.5f32, -0.0, 0.0, 1.5, f32::INFINITY] {
                assert_eq!(f(v).to_bits(), f64::from(v).to_bits());
            }

            let (ex, _) = load_exec_with_syms(f64_to_f32.emitted, &[]);
            let f: extern "C" fn(f64) -> f32 = ex.as_fn();
            for expected in [-1.5f32, -0.0, 0.0, 1.5, f32::INFINITY] {
                assert_eq!(f(f64::from(expected)).to_bits(), expected.to_bits());
            }
        }
        #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
        let _ = (
            &i64_to_f64, &i128_to_f64, &u128_to_f64, &f64_to_i64, &f64_to_u64,
            &f64_to_i128, &f64_to_u128, &f32_to_i128, &f32_to_u128, &f32_to_f64, &f64_to_f32,
        );
    }

    #[test]
    fn direct_isel_colors_bounded_pointer_joins_until_they_escape() {
        let alloc = heap().alloc();
        for escape in [false, true] {
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                let left = b.create_block(BlockKind::Normal);
                let right = b.create_block(BlockKind::Normal);
                let join = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let cond = b.param(Ty::I1);
                let a = b.slot(1024, 3, SlotKind::Named);
                let c = b.slot(1024, 3, SlotKind::Named);
                let later = b.slot(1024, 3, SlotKind::Named);
                b.slot_live(a);
                b.slot_live(c);
                let pa = b.slot_addr(a);
                let pc = b.slot_addr(c);
                b.br(Flags::NONE, cond, (left, &[]), (right, &[]));
                b.begin(left);
                b.jump((join, &[pa]));
                b.begin(right);
                b.jump((join, &[pc]));
                b.begin(join);
                let merged = b.param(Ty::PTR);
                let selected = b.select(Flags::NONE, cond, merged, pa);
                if escape {
                    b.store(Flags::NONE, selected, pa, 0, MemAttrs::aligned(3));
                } else {
                    let value = b.iconst(Ty::I64, 7);
                    b.store(Flags::NONE, value, selected, 0, MemAttrs::aligned(3));
                }
                b.slot_dead(a);
                b.slot_dead(c);
                b.slot_live(later);
                b.slot_dead(later);
                b.ret(&[]);
            }, alloc);
            assert!(out.stats.frame_bytes >= 2048);
            assert_eq!(out.stats.frame_bytes >= 3072, escape);
        }
    }

    /// Regression test (Wave 26B): `DirectFastIselSink::pack_slots_colored` (active on multi-slot
    /// frames > 1 KiB) must pin slots whose address escapes as a `Store` value operand or `Call`
    /// argument so `SlotDead` cannot recycle their stack bytes onto a later slot and corrupt live
    /// data read through the escaped pointer, while non-escaping dead slots still pack cleanly.
    #[test]
    fn direct_isel_slot_coloring_pins_store_and_call_escaped_slots() {
        let alloc = heap().alloc();

        // 1. Escaped via `Store` value operand: `s0` (1024 B) address stored in `holder`, then
        //    `SlotDead(s0)`, then `s1` (1024 B) written, then `s0` read back through `holder`.
        //    Before the fix, `s0` and `s1` overlapped at the same offset (frame < 2048 B) and
        //    writing `s1` clobbered `s0`'s bytes (`0x1111_2222` -> `0x9999_8888`)!
        let escaped_store = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let holder = b.slot(16, 3, SlotKind::Named);
            let s0 = b.slot(1024, 3, SlotKind::Named);
            let s1 = b.slot(1024, 3, SlotKind::Named);
            b.slot_live(holder);
            b.slot_live(s0);
            let ph = b.slot_addr(holder);
            let p0 = b.slot_addr(s0);
            let c1 = b.iconst(Ty::I64, 0x1111_2222);
            b.store(Flags::NONE, c1, p0, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, p0, ph, 0, MemAttrs::aligned(3));
            b.slot_dead(s0);
            b.slot_live(s1);
            let p1 = b.slot_addr(s1);
            let c2 = b.iconst(Ty::I64, 0x9999_8888);
            b.store(Flags::NONE, c2, p1, 0, MemAttrs::aligned(3));
            let p0_loaded = b.load(Ty::PTR, Flags::NONE, ph, 0, MemAttrs::aligned(3));
            let out = b.load(Ty::I64, Flags::NONE, p0_loaded, 0, MemAttrs::aligned(3));
            b.slot_dead(s1);
            b.slot_dead(holder);
            b.ret(&[out]);
        }, alloc);
        assert!(
            escaped_store.stats.frame_bytes >= 2048,
            "store-escaped s0 (1024 B) and s1 (1024 B) must stay disjoint, got frame_bytes={}",
            escaped_store.stats.frame_bytes,
        );
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified AArch64 direct-isel code with matching C ABI")]
        unsafe {
            use crate::opt::tests::std_readiness_tests::load_exec_with_syms;
            let (exec, _) = load_exec_with_syms(escaped_store.emitted, &[]);
            let f: extern "C" fn() -> i64 = exec.as_fn();
            assert_eq!(f(), 0x1111_2222, "escaped s0 must not be clobbered by s1");
        }

        // 2. Causal control: non-escaping `Store` destination address + `SlotDead(s0)` STILL
        //    packs `s0` (1024 B) and `s1` (1024 B) onto the same 1024 B slice (frame < 2048 B).
        let non_escaped = compile_via_direct_sink(|b| {
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let s0 = b.slot(1024, 3, SlotKind::Named);
            let s1 = b.slot(1024, 3, SlotKind::Named);
            b.slot_live(s0);
            let p0 = b.slot_addr(s0);
            let c1 = b.iconst(Ty::I64, 10);
            b.store(Flags::NONE, c1, p0, 0, MemAttrs::aligned(3));
            let v0 = b.load(Ty::I64, Flags::NONE, p0, 0, MemAttrs::aligned(3));
            b.slot_dead(s0);
            b.slot_live(s1);
            let p1 = b.slot_addr(s1);
            let c2 = b.iconst(Ty::I64, 32);
            b.store(Flags::NONE, c2, p1, 0, MemAttrs::aligned(3));
            let v1 = b.load(Ty::I64, Flags::NONE, p1, 0, MemAttrs::aligned(3));
            b.slot_dead(s1);
            let sum = b.binary(Op::Add, Flags::NONE, v0, v1);
            b.ret(&[sum]);
        }, alloc);
        assert!(
            non_escaped.stats.frame_bytes < 2048,
            "non-escaping dead s0 (1024 B) and s1 (1024 B) must pack, got frame_bytes={}",
            non_escaped.stats.frame_bytes,
        );
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "execute verified AArch64 direct-isel code with matching C ABI")]
        unsafe {
            use crate::opt::tests::std_readiness_tests::load_exec_with_syms;
            let (exec, _) = load_exec_with_syms(non_escaped.emitted, &[]);
            let f: extern "C" fn() -> i64 = exec.as_fn();
            assert_eq!(f(), 42);
        }
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    mod native_conversions {
        use blaze_lir::ty::Scalar;

        use super::{
            BlockKind, Conv, Flags, MemAttrs, Op, Param, Ty, Variadic, compile_via_direct_sink, heap,
        };
        use crate::test_support::{must_ok, must_ok_msg, must_some};

        // A uniform pointer ABI keeps the register assignment of short vectors out of the oracle.
        fn conversion(op: Op, src: Ty, dst: Ty) -> impl Fn(u128) -> u128 {
            let storage = |ty: Ty| if ty.is_vector() && ty.bits(64) == 64 { Ty::I64 } else { ty };
            let out = compile_via_direct_sink(|b| {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let input = b.param(Ty::PTR);
                let output = b.param(Ty::PTR);
                let mut x = b.load(storage(src), Flags::NONE, input, 0, MemAttrs::aligned(0));
                if storage(src) != src {
                    x = b.convert(Op::Bitcast, Flags::NONE, src, x);
                }
                let mut y = b.convert(op, Flags::NONE, dst, x);
                if storage(dst) != dst {
                    y = b.convert(Op::Bitcast, Flags::NONE, storage(dst), y);
                }
                b.store(Flags::NONE, y, output, 0, MemAttrs::aligned(0));
                b.ret(&[]);
            }, heap().alloc());
            assert!(out.stats.mverify_runs >= 1);
            let exec = must_ok_msg(blaze_launch_rt::exec::Executable::new(&out.emitted.code, 0), "map conversion");
            move |input| {
                let mut output = u128::MAX;
                // SAFETY: The emitted C function reads and writes at most 16 bytes through its
                // two pointer parameters. Both buffers and the executable outlive this call.
                #[expect(unsafe_code, reason = "execute verified AArch64 code through its C pointer ABI")]
                let run: extern "C" fn(*const u128, *mut u128) = unsafe { exec.as_fn() };
                run(&input, &mut output);
                let mask = u128::MAX >> (128 - dst.bits(64).max(8));
                assert_eq!(output | mask, u128::MAX, "oversized {dst:?} store");
                output & mask
            }
        }

        #[test]
        fn direct_scalar_int_to_float_conversions() {
            for src in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
                for dst in [Ty::F32, Ty::F64] {
                    let signed = conversion(Op::SitoFp, src, dst);
                    let unsigned = conversion(Op::UitoFp, src, dst);
                    let sign = 1u128 << (src.bits(64) - 1);
                    let exponent = must_ok(i32::try_from(src.bits(64) - 1));
                    let half = 2.0f32.powi(exponent);
                    let wide = 2.0f64.powi(exponent);
                    let fp = |small: f32, large: f64| {
                        if dst == Ty::F32 { u128::from(small.to_bits()) } else { u128::from(large.to_bits()) }
                    };
                    for (bits, s, u) in [
                        (0, 0, 0),
                        (sign - 1, fp(half - 1.0, wide - 1.0), fp(half - 1.0, wide - 1.0)),
                        (sign, fp(-half, -wide), fp(half, wide)),
                        (sign * 2 - 1, fp(-1.0, -1.0), fp(half * 2.0 - 1.0, wide * 2.0 - 1.0)),
                    ] {
                        assert_eq!(signed(bits), s);
                        assert_eq!(unsigned(bits), u);
                    }
                }
            }
        }

        #[test]
        fn direct_scalar_saturating_conversions() {
            for src in [Ty::F32, Ty::F64] {
                for dst in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
                    let signed = conversion(Op::FptoSi, src, dst);
                    let unsigned = conversion(Op::FptoUi, src, dst);
                    let mask = (1u128 << dst.bits(64)) - 1;
                    let max = (mask >> 1u32).cast_signed();
                    // Both input precisions truncate to the same integer, bounded here
                    // by the widest signed minimum and unsigned maximum under test.
                    let low = i128::from(i64::MIN);
                    let high = i128::from(u64::MAX);
                    for (value, rounded, truncated) in [
                        (f64::NAN, f32::NAN, 0),
                        (f64::NEG_INFINITY, f32::NEG_INFINITY, low),
                        (f64::MIN, f32::NEG_INFINITY, low),
                        (-65537.5, -65537.5, -65537), (-129.0, -129.0, -129),
                        (-1.5, -1.5, -1), (-0.9, -0.9, 0), (-0.0, -0.0, 0), (0.9, 0.9, 0),
                        (1.5, 1.5, 1), (127.9, 127.9, 127), (255.9, 255.9, 255),
                        (65536.0, 65536.0, 65536), (2.0f64.powi(32), 2.0f32.powi(32), 1i128 << 32),
                        (2.0f64.powi(63), 2.0f32.powi(63), 1i128 << 63),
                        (2.0f64.powi(64), 2.0f32.powi(64), high),
                        (f64::MAX, f32::INFINITY, high), (f64::INFINITY, f32::INFINITY, high),
                    ] {
                        let bits = if src == Ty::F32 {
                            u128::from(rounded.to_bits())
                        } else {
                            u128::from(value.to_bits())
                        };
                        let s = truncated.clamp(-max - 1, max).cast_unsigned() & mask;
                        let u = truncated.max(0).cast_unsigned().min(mask);
                        assert_eq!(signed(bits), s, "signed {src:?} {value} -> {dst:?}");
                        assert_eq!(unsigned(bits), u, "unsigned {src:?} {value} -> {dst:?}");
                    }
                }
            }
        }

        fn pack(lanes: &[u64], width: u32) -> u128 {
            lanes.iter().rev().fold(0, |bits, &lane| {
                (bits << width) | (u128::from(lane) & ((1u128 << width) - 1))
            })
        }

        #[test]
        fn direct_vector_numeric_conversions() {
            let i32x2 = must_some(Ty::vector(Scalar::I32, 2));
            let i64x2 = must_some(Ty::vector(Scalar::I64, 2));
            let f32x2 = must_some(Ty::vector(Scalar::F32, 2));
            let f64x2 = must_some(Ty::vector(Scalar::F64, 2));
            for (lanes, width, src, dst) in [
                (2, 32, i32x2, f32x2),
                (4, 32, must_some(Ty::vector(Scalar::I32, 4)), must_some(Ty::vector(Scalar::F32, 4))),
                (2, 64, i64x2, f64x2),
            ] {
                let raw = [u64::MAX, 42, 0x8000_0000, 0x0100_0003];
                let input = pack(&raw[..lanes], width);
                let fp = |x: f32| u64::from(x.to_bits());
                // The last 32-bit lane, 16_777_219, rounds to even at the midpoint.
                let (signed, unsigned) = if width == 32 {
                    (
                        pack(&[-1.0, 42.0, -2.0f32.powi(31), 16_777_220.0].map(fp)[..lanes], width),
                        pack(&[2.0f32.powi(32), 42.0, 2.0f32.powi(31), 16_777_220.0].map(fp)[..lanes], width),
                    )
                } else {
                    (
                        pack(&[-1.0, 42.0].map(f64::to_bits), width),
                        pack(&[2.0f64.powi(64), 42.0].map(f64::to_bits), width),
                    )
                };
                assert_eq!(conversion(Op::SitoFp, src, dst)(input), signed);
                assert_eq!(conversion(Op::UitoFp, src, dst)(input), unsigned);
                let to_signed = conversion(Op::FptoSi, dst, src);
                let to_unsigned = conversion(Op::FptoUi, dst, src);
                let max = (1u64 << (width - 1)) - 1;
                let mask = u64::MAX >> (64 - width);
                for (small, large, signed, unsigned) in [
                    (
                        [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, -42.9],
                        [f64::NAN, f64::INFINITY],
                        [0, max, max + 1, (-42i64).cast_unsigned()],
                        [0, mask, 0, 0],
                    ),
                    (
                        [-123.5, 123.5, 0.0, 4294967296.0],
                        [-123.5, 123.5],
                        [(-123i64).cast_unsigned(), 123, 0, max],
                        [0, 123, 0, mask],
                    ),
                ] {
                    let input = if width == 32 {
                        pack(&small.map(fp)[..lanes], width)
                    } else {
                        pack(&large.map(f64::to_bits), width)
                    };
                    assert_eq!(to_signed(input), pack(&signed[..lanes], width));
                    assert_eq!(to_unsigned(input), pack(&unsigned[..lanes], width));
                }
            }
            for (elem, width) in [(Scalar::I8, 8), (Scalar::I16, 16)] {
                let narrow = must_some(Ty::vector(elem, 4));
                let float = must_some(Ty::vector(Scalar::F32, 4));
                let limit = 1u64 << (width - 1);
                let raw = [0, limit - 1, limit, 2 * limit - 1];
                let boundary = f32::from(must_ok(u16::try_from(limit)));
                let signed = [0.0, boundary - 1.0, -boundary, -1.0];
                let fp = |x: f32| u64::from(x.to_bits());
                let input = pack(&raw, width);
                assert_eq!(conversion(Op::SitoFp, narrow, float)(input), pack(&signed.map(fp), 32));
                assert_eq!(conversion(Op::UitoFp, narrow, float)(input), pack(&raw.map(|x| fp(f32::from(must_ok(u16::try_from(x))))), 32));
                let extremes = pack(&[f32::NEG_INFINITY, f32::NAN, f32::INFINITY, 4.9].map(fp), 32);
                assert_eq!(conversion(Op::FptoSi, float, narrow)(extremes), pack(&[limit, 0, limit - 1, 4], width));
                assert_eq!(conversion(Op::FptoUi, float, narrow)(extremes), pack(&[0, 0, 2 * limit - 1, 4], width));
            }
            let narrow = pack(&[u64::from((-0.0f32).to_bits()), u64::from(3.25f32.to_bits())], 32);
            let wide = pack(&[(-0.0f64).to_bits(), 3.25f64.to_bits()], 64);
            assert_eq!(conversion(Op::Fpext, f32x2, f64x2)(narrow), wide);
            assert_eq!(conversion(Op::Fptrunc, f64x2, f32x2)(wide), narrow);
            let words = pack(&[0x8000_0001, 0x1234_5678], 32);
            let signed = pack(&[0xffff_ffff_8000_0001, 0x1234_5678], 64);
            let unsigned = pack(&[0x8000_0001, 0x1234_5678], 64);
            assert_eq!(conversion(Op::Sext, i32x2, i64x2)(words), signed);
            assert_eq!(conversion(Op::Zext, i32x2, i64x2)(words), unsigned);
            assert_eq!(conversion(Op::Trunc, i64x2, i32x2)(signed), words);
            for (scalar, vector, bits) in [
                (Ty::F64, i32x2, words),
                (Ty::I128, f64x2, signed),
            ] {
                assert_eq!(conversion(Op::Bitcast, scalar, vector)(bits), bits);
                assert_eq!(conversion(Op::Bitcast, vector, scalar)(bits), bits);
            }
        }
    }
}
