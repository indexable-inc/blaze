//! Conversion and vector lowering shared by streaming and SSA selection.
use blaze_abi::plans::is_scalar_int_or_ptr;
use blaze_lir::{ConversionOp, Flags, Op, Ty, ty::{Form, Scalar}};
use blaze_own::{Alloc, cap};
use blaze_tier::TierError;

use crate::opt::enc_x64::{self as x64, Cc, R10, RAX, RDX};
use crate::opt::mfunc::{FpAluOp, MFunc, MInstFlags, MOp, MReg, VReg, VRegClass, VecAluOp};
use crate::opt::misel::{
    SplatKind, conversion_vector_kind, emit_materialize_int_const, emit_narrow_mask_raw,
    emit_scalar_rotate_var_raw, emit_vec_extract_raw, push_vec_alu, quiet_numeric_operand,
};
use crate::opt::x86_64::patch_here;
use crate::scalar::u8_of;

#[derive(Clone, Copy)]
pub(crate) enum VectorAlu {
    Native(VecAluOp, u8),
    Round(FpAluOp, u8),
    Popcnt(u8),
    Umulhi32,
    Rotl64,
    Mul64,
    MinMax64,
}

/// Lane-local operations use the same Q instruction for full and partial
/// vectors. Only the low logical lanes of a partial result are observable.
pub(crate) fn vector_alu(op: Op, res_ty: Ty) -> Option<VectorAlu> {
    // Logical operations also accept masks and always encode byte lanes.
    let (int, float, logic) = if mask_size(res_ty).is_some() {
        (None, None, Some(0))
    } else {
        match conversion_vector_kind(res_ty)? {
            SplatKind::Int { elem_size } => (Some(elem_size), None, Some(0)),
            SplatKind::Float { elem_size } => (None, Some(elem_size), None),
            SplatKind::Identity128 => return None,
        }
    };
    let small = int.filter(|&size| size <= 2);
    let (instruction, size) = match op {
        Op::Popcnt => return Some(VectorAlu::Popcnt(int?)),
        Op::Umulhi => return (int? == 2).then_some(VectorAlu::Umulhi32),
        Op::Rotl => return (int? == 3).then_some(VectorAlu::Rotl64),
        Op::Mul if int == Some(3) => return Some(VectorAlu::Mul64),
        Op::Smin | Op::Smax | Op::Umin | Op::Umax if int == Some(3) => return Some(VectorAlu::MinMax64),
        Op::Floor => return Some(VectorAlu::Round(FpAluOp::RintM, float?)),
        Op::Ceil => return Some(VectorAlu::Round(FpAluOp::RintP, float?)),
        Op::Ftrunc => return Some(VectorAlu::Round(FpAluOp::RintZ, float?)),
        Op::Nearest => return Some(VectorAlu::Round(FpAluOp::RintN, float?)),
        Op::Fround => return Some(VectorAlu::Round(FpAluOp::RintA, float?)),
        Op::Fma | Op::Fmuladd => (VecAluOp::Fmla, float?),
        Op::And => (VecAluOp::And, logic?),
        Op::Or => (VecAluOp::Orr, logic?),
        Op::Xor => (VecAluOp::Eor, logic?),
        Op::Not => (VecAluOp::Not, logic?),
        Op::Add => (VecAluOp::Add, int?),
        Op::Sub => (VecAluOp::Sub, int?),
        Op::UaddSat => (VecAluOp::Uqadd, int?),
        Op::UsubSat => (VecAluOp::Uqsub, int?),
        Op::SaddSat => (VecAluOp::Sqadd, int?),
        Op::SsubSat => (VecAluOp::Sqsub, int?),
        Op::Mul => (VecAluOp::Mul, small?),
        Op::Smin => (VecAluOp::Smin, small?),
        Op::Smax => (VecAluOp::Smax, small?),
        Op::Umin => (VecAluOp::Umin, small?),
        Op::Umax => (VecAluOp::Umax, small?),
        Op::Neg => (VecAluOp::Neg, int?),
        Op::Shl | Op::Lshr => (VecAluOp::Ushl, int?),
        Op::Ashr => (VecAluOp::Sshl, int?),
        Op::Fadd => (VecAluOp::Fadd, float?),
        Op::Fsub => (VecAluOp::Fsub, float?),
        Op::Fmul => (VecAluOp::Fmul, float?),
        Op::Fdiv => (VecAluOp::Fdiv, float?),
        Op::Fneg => (VecAluOp::Fneg, float?),
        Op::Fabs => (VecAluOp::Fabs, float?),
        Op::Sqrt => (VecAluOp::Fsqrt, float?),
        Op::FminNum => (VecAluOp::FminNm, float?),
        Op::FmaxNum => (VecAluOp::FmaxNm, float?),
        Op::Fminimum => (VecAluOp::Fmin, float?),
        Op::Fmaximum => (VecAluOp::Fmax, float?),
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Null | Op::Uninit
        | Op::Freeze | Op::Assume | Op::SlotLive | Op::SlotDead | Op::Jump | Op::Unreachable | Op::Trap
        | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::Smulhi | Op::Rotr
        | Op::Clz | Op::Ctz | Op::Bswap | Op::Bitrev | Op::UaddOverflow | Op::UsubOverflow
        | Op::SaddOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Project
        | Op::DataAddr | Op::FuncAddr | Op::TlsAddr | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
        | Op::Cmpxchg | Op::Fence | Op::TargetIntrinsic | Op::Switch | Op::Icmp | Op::Fcmp | Op::Select
        | Op::Splat | Op::Bitmask | Op::ReduceAdd | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
        | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::Extract
        | Op::Insert | Op::Shuffle | Op::Swizzle | Op::Zext | Op::Sext | Op::Trunc | Op::Bitcast
        | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::PtrAdd | Op::SlotAddr
        | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::Frem | Op::Fpext
        | Op::Fptrunc | Op::UitoFp | Op::SitoFp | Op::FptoUi | Op::FptoSi | Op::Br | Op::Return | Op::Call
        | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect
        | Op::Resume | Op::DynAlloca | Op::StackSave | Op::StackRestore | Op::Asm | Op::AsmBr
        | Op::Fcopysign | Op::Vconst | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
        | Op::Suspend | Op::Cancelled | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
        | Op::ReduceMul | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::AddrSpaceCast
        | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample
        | Op::RayQuery => return None,
    };
    Some(VectorAlu::Native(instruction, size))
}

fn emit_vec_popcnt_raw(mfunc: &mut MFunc<'_>, dst: VReg, rn: MReg, elem_size: u8) {
    let mut cur = if elem_size == 0 { dst } else { mfunc.alloc_vreg(VRegClass::Vec128) };
    push_vec_alu(mfunc, cur, VecAluOp::Cnt16b, rn, None, 0);
    for step in 0..elem_size {
        let next = if step + 1 == elem_size { dst } else { mfunc.alloc_vreg(VRegClass::Vec128) };
        let pair = VecAluOp::Addlp { signed: false, accumulate: false };
        push_vec_alu(mfunc, next, pair, MReg::V(cur), None, step);
        cur = next;
    }
}

fn emit_vec_umulhi32_raw(mfunc: &mut MFunc<'_>, dst: VReg, va: MReg, vb: MReg) {
    let lo = mfunc.alloc_vreg(VRegClass::Vec128);
    let hi = mfunc.alloc_vreg(VRegClass::Vec128);
    let product = |high| VecAluOp::Mull { signed: false, high, accumulate: false };
    push_vec_alu(mfunc, lo, product(false), va, Some(vb), 2);
    push_vec_alu(mfunc, hi, product(true), va, Some(vb), 2);
    push_vec_alu(mfunc, dst, VecAluOp::Uzp2_4s, MReg::V(lo), Some(MReg::V(hi)), 2);
}

fn emit_vec_rotl64_raw(mfunc: &mut MFunc<'_>, dst: VReg, va: MReg, vb: MReg) {
    push_vec_alu(mfunc, dst, VecAluOp::Zero, MReg::vec(0), None, 0);
    for lane in 0..2u8 {
        let gx = mfunc.alloc_vreg(VRegClass::Gpr64);
        let gk = mfunc.alloc_vreg(VRegClass::Gpr64);
        let grot = mfunc.alloc_vreg(VRegClass::Gpr64);
        push_vec_alu(mfunc, gx, VecAluOp::UmovLane { lane }, va, None, 3);
        push_vec_alu(mfunc, gk, VecAluOp::UmovLane { lane }, vb, None, 3);
        emit_scalar_rotate_var_raw(mfunc, grot, Op::Rotl, MReg::V(gx), MReg::V(gk), 64);
        push_vec_alu(mfunc, dst, VecAluOp::InsGpr { lane }, MReg::V(grot), None, 3);
    }
}

fn emit_vec_mul64_raw(mfunc: &mut MFunc<'_>, dst: VReg, va: MReg, vb: MReg, both_fit_u32: bool) {
    if both_fit_u32 {
        let na = mfunc.alloc_vreg(VRegClass::Vec128);
        let nb = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_alu(mfunc, na, VecAluOp::Xtn2s, va, None, 2);
        push_vec_alu(mfunc, nb, VecAluOp::Xtn2s, vb, None, 2);
        let product = VecAluOp::Mull { signed: false, high: false, accumulate: false };
        push_vec_alu(mfunc, dst, product, MReg::V(na), Some(MReg::V(nb)), 2);
    } else {
        push_vec_alu(mfunc, dst, VecAluOp::Zero, MReg::vec(0), None, 0);
        for lane in 0..2u8 {
            let ga = mfunc.alloc_vreg(VRegClass::Gpr64);
            let gb = mfunc.alloc_vreg(VRegClass::Gpr64);
            let gp = mfunc.alloc_vreg(VRegClass::Gpr64);
            push_vec_alu(mfunc, ga, VecAluOp::UmovLane { lane }, va, None, 3);
            push_vec_alu(mfunc, gb, VecAluOp::UmovLane { lane }, vb, None, 3);
            mfunc.push_inst(
                MOp::Mul { dst: MReg::V(gp), rn: MReg::V(ga), rm: MReg::V(gb), wide: true },
                MInstFlags::NONE,
            );
            push_vec_alu(mfunc, dst, VecAluOp::InsGpr { lane }, MReg::V(gp), None, 3);
        }
    }
}

fn emit_vec_minmax64_raw(mfunc: &mut MFunc<'_>, dst: VReg, op: Op, va: MReg, vb: MReg) {
    let cmp_op = if matches!(op, Op::Umin | Op::Umax) {
        VecAluOp::Cmhi
    } else {
        VecAluOp::Cmgt
    };
    let (lhs_cmp, rhs_cmp) = if matches!(op, Op::Umin | Op::Smin) {
        (vb, va)
    } else {
        (va, vb)
    };
    push_vec_alu(mfunc, dst, cmp_op, lhs_cmp, Some(rhs_cmp), 3);
    push_vec_alu(mfunc, dst, VecAluOp::Bsl, va, Some(vb), 0);
}

fn emit_vec_alu_raw(
    mfunc: &mut MFunc<'_>,
    dst: VReg,
    op: Op,
    vec_op: VecAluOp,
    elem_size: u8,
    rn: MReg,
    mut rm: Option<MReg>,
    const_shift: Option<u64>,
) -> Result<(), &'static str> {
    let selected = if let Some(k) = const_shift {
        rm = None;
        let Ok(shift) = u8::try_from(k) else {
            return Err("constant vector shift exceeds u8");
        };
        if shift == 0 {
            VecAluOp::Mov
        } else if op == Op::Shl {
            VecAluOp::ShlImm { shift }
        } else if op == Op::Lshr {
            VecAluOp::UshrImm { shift }
        } else {
            VecAluOp::SshrImm { shift }
        }
    } else {
        if matches!(op, Op::Shl | Op::Lshr | Op::Ashr) {
            let count = rm.ok_or("missing vector shift count")?;
            if elem_size > 3 {
                return Err("invalid vector shift lane size");
            }
            // NEON reads a signed byte. LIR reduces counts modulo the lane width first.
            let mask = mfunc.alloc_vreg(VRegClass::Vec128);
            let lane_mask = (8u8 << elem_size) - 1;
            if elem_size == 0 {
                let mov = VecAluOp::MoviImm { imm8: lane_mask };
                push_vec_alu(mfunc, mask, mov, MReg::vec(0), None, 0);
            } else {
                let scalar = emit_materialize_int_const(mfunc, u64::from(lane_mask), elem_size == 3);
                push_vec_alu(mfunc, mask, VecAluOp::DupGen, MReg::V(scalar), None, elem_size);
            }
            let counts = mfunc.alloc_vreg(VRegClass::Vec128);
            push_vec_alu(mfunc, counts, VecAluOp::And, count, Some(MReg::V(mask)), 0);
            rm = Some(if matches!(op, Op::Lshr | Op::Ashr) {
                let neg = mfunc.alloc_vreg(VRegClass::Vec128);
                push_vec_alu(mfunc, neg, VecAluOp::Neg, MReg::V(counts), None, elem_size);
                MReg::V(neg)
            } else {
                MReg::V(counts)
            });
        }
        vec_op
    };
    push_vec_alu(mfunc, dst, selected, rn, rm, elem_size);
    Ok(())
}

impl VectorAlu {
    pub(crate) fn emit(
        self, mfunc: &mut MFunc<'_>, dst: VReg, op: Op, ty: Ty,
        rn: MReg, rm: Option<MReg>, ra: Option<MReg>, const_shift: Option<u64>, both_fit_u32: bool,
    ) -> Result<(), &'static str> {
        let rhs = || rm.ok_or("missing vector ALU operand");
        match self {
            Self::Native(instruction, size) => {
                let (rn, rm) = if matches!(op, Op::FminNum | Op::FmaxNum) {
                    let lhs = quiet_numeric_operand(mfunc, rn, ty);
                    (lhs, Some(quiet_numeric_operand(mfunc, rhs()?, ty)))
                } else {
                    (rn, rm)
                };
                if instruction == VecAluOp::Fmla {
                    let acc = ra.ok_or("missing vector multiply-add accumulator")?;
                    push_vec_alu(mfunc, dst, VecAluOp::Mov, acc, None, 0);
                }
                emit_vec_alu_raw(mfunc, dst, op, instruction, size, rn, rm, const_shift)?;
            }
            Self::Round(fp, elem_size) => {
                let double = elem_size == 3;
                let class = if double { VRegClass::Fp64 } else { VRegClass::Fp32 };
                let kind = SplatKind::Float { elem_size };
                for lane in 0..u8_of(ty.lanes()).ok_or("invalid fixed SIMD width")? {
                    let input = mfunc.alloc_vreg(class);
                    emit_vec_extract_raw(mfunc, input, rn, kind, lane);
                    let result = MReg::V(mfunc.alloc_vreg(class));
                    mfunc.push_inst(
                        MOp::FpAlu { op: fp, dst: result, rn: MReg::V(input), rm: None, ra: None, double },
                        MInstFlags::NONE,
                    );
                    let insert = if lane == 0 { VecAluOp::DupElem0 } else { VecAluOp::InsElem0 { lane } };
                    push_vec_alu(mfunc, dst, insert, result, None, elem_size);
                }
            }
            Self::Popcnt(size) => emit_vec_popcnt_raw(mfunc, dst, rn, size),
            Self::Umulhi32 => emit_vec_umulhi32_raw(mfunc, dst, rn, rhs()?),
            Self::Rotl64 => emit_vec_rotl64_raw(mfunc, dst, rn, rhs()?),
            Self::Mul64 => emit_vec_mul64_raw(mfunc, dst, rn, rhs()?, both_fit_u32),
            Self::MinMax64 => emit_vec_minmax64_raw(mfunc, dst, op, rn, rhs()?),
        }
        Ok(())
    }
}

/// Predicate lanes fill Q, except for a singleton in the low D lane.
#[inline]
pub(crate) const fn mask_size(ty: Ty) -> Option<u8> {
    if !matches!(ty.form(), Form::Vector) || !matches!(ty.elem(), Scalar::I1) {
        return None;
    }
    let lanes = ty.lanes();
    if lanes == 16 {
        Some(0)
    } else if lanes == 8 {
        Some(1)
    } else if lanes == 4 {
        Some(2)
    } else if lanes == 2 || lanes == 1 {
        Some(3)
    } else {
        None
    }
}

/// Element size (`0:B8, 1:H16, 2:S32, 3:D64`) for a fixed integer vector whose total bit width
/// is `16`, `32`, `64`, or `128` bits (`lanes` in `{2, 4, 8, 16}`, lane in `{I8, I16, I32, I64}`).
#[inline]
pub(crate) const fn int_vec_elem_size(ty: Ty) -> Option<u8> {
    if !matches!(ty.form(), Form::Vector) {
        return None;
    }
    let elem = ty.elem();
    let elem_size = if matches!(elem, Scalar::I8) {
        0
    } else if matches!(elem, Scalar::I16) {
        1
    } else if matches!(elem, Scalar::I32) {
        2
    } else if matches!(elem, Scalar::I64) {
        3
    } else {
        return None;
    };
    let bits = ty.bits(64);
    if matches!(bits, 16 | 32 | 64 | 128) && matches!(ty.lanes(), 2 | 4 | 8 | 16) {
        Some(elem_size)
    } else {
        None
    }
}

pub(crate) fn supports_bitmask(src: Ty, dst: Ty) -> bool {
    mask_size(src).is_some() && dst.is_scalar() && dst.is_int() && dst.bits(64) >= src.lanes()
}

/// Ignore padding above a singleton and define both words of an i128 result.
pub(crate) fn emit_vec_bitmask_raw(
    mfunc: &mut MFunc<'_>, (dst, high): (VReg, Option<VReg>), mask_r: MReg, src: Ty,
) -> Result<(), &'static str> {
    let elem_size = mask_size(src).ok_or("invalid vector mask lanes")?;
    if let Some(hi) = high {
        mfunc.push_inst(MOp::Mov { dst: MReg::V(hi), src: MReg::XZR, wide: true }, MInstFlags::NONE);
    }
    if src.lanes() == 1 {
        let raw = mfunc.alloc_vreg(VRegClass::Gpr64);
        push_vec_alu(mfunc, raw, VecAluOp::UmovLane { lane: 0 }, mask_r, None, elem_size);
        emit_narrow_mask_raw(mfunc, MReg::V(dst), MReg::V(raw), 1);
        return Ok(());
    }
    // Each lane contributes its own bit. Byte lanes repeat the low weights in both
    // halves, so three pairwise additions pack the two groups into adjacent bytes.
    const WEIGHTS: [(u64, u64); 4] = [
        (0x8040_2010_0804_0201, 0x8040_2010_0804_0201),
        (0x0008_0004_0002_0001, 0x0080_0040_0020_0010),
        (0x0000_0002_0000_0001, 0x0000_0008_0000_0004),
        (1, 2),
    ];
    let Some(&(lo, hi)) = WEIGHTS.get(usize::from(elem_size)) else {
        return Err("invalid vector mask lane size");
    };
    let lo_gpr = emit_materialize_int_const(mfunc, lo, true);
    let weights = if elem_size == 0 {
        let v = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_alu(mfunc, v, VecAluOp::DupGen, MReg::V(lo_gpr), None, 3);
        v
    } else {
        let hi_gpr = emit_materialize_int_const(mfunc, hi, true);
        let v_lo = mfunc.alloc_vreg(VRegClass::Vec128);
        let v_hi = mfunc.alloc_vreg(VRegClass::Vec128);
        let v = mfunc.alloc_vreg(VRegClass::Vec128);
        push_vec_alu(mfunc, v_lo, VecAluOp::DupGen, MReg::V(lo_gpr), None, 3);
        push_vec_alu(mfunc, v_hi, VecAluOp::DupGen, MReg::V(hi_gpr), None, 3);
        push_vec_alu(mfunc, v, VecAluOp::Ext { imm4: 8 }, MReg::V(v_lo), Some(MReg::V(v_hi)), 0);
        v
    };
    let masked = mfunc.alloc_vreg(VRegClass::Vec128);
    push_vec_alu(mfunc, masked, VecAluOp::And, mask_r, Some(MReg::V(weights)), 0);
    let (reduced, umov_size) = if elem_size == 0 {
        let mut src = MReg::V(masked);
        for _ in 0..3 {
            let sum = mfunc.alloc_vreg(VRegClass::Vec128);
            push_vec_alu(mfunc, sum, VecAluOp::Addp, src, Some(src), 0);
            src = MReg::V(sum);
        }
        (src, 1)
    } else {
        let sum = mfunc.alloc_vreg(VRegClass::Vec128);
        let (op, size) = if elem_size == 3 {
            (VecAluOp::AddpD, 2)
        } else {
            (VecAluOp::Addv, elem_size)
        };
        push_vec_alu(mfunc, sum, op, MReg::V(masked), None, elem_size);
        (MReg::V(sum), size)
    };
    push_vec_alu(mfunc, dst, VecAluOp::UmovLane { lane: 0 }, reduced, None, umov_size);
    Ok(())
}

/// Predicate lanes use whole bytes even when their logical width is one bit.
/// Lanes without a whole-vector implementation are scalarized by both selectors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConversionShape {
    Scalar,
    VectorBits,
    Mask { from: u8, to: u8 },
    Shuffle { from: u8, to: u8 },
    Lanes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputClean {
    None,
    Sign { bits: u32, wide: bool },
    Zero { bits: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitcastMove {
    Alias,
    Scalar(FpAluOp),
    Vector { from_gpr: bool, elem_size: u8 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConversionAction {
    Bitcast(BitcastMove),
    Extend { signed: bool, to: u32 },
    Truncate { to: u32 },
    Float(FpAluOp),
    FloatToInt { op: FpAluOp, bits: u32 },
    I128ToFloat { signed: bool },
    FloatToI128 { signed: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConversionPlan {
    pub shape: ConversionShape,
    pub clean: InputClean,
    pub action: ConversionAction,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConversionReject {
    NotConversion,
    UnsupportedType,
    Shape,
    Width,
    Operand,
}

impl ConversionReject {
    pub const fn why(self) -> &'static str {
        match self {
            Self::NotConversion => "opcode is not a conversion",
            Self::UnsupportedType => "unsupported conversion type",
            Self::Shape => "unsupported scalar or vector conversion shape",
            Self::Width => "invalid conversion width",
            Self::Operand => "invalid conversion operand",
        }
    }
}

impl ConversionPlan {
    fn supported(ty: Ty) -> bool {
        if !ty.is_valid() {
            return false;
        }
        match ty.form() {
            Form::Scalar => {}
            Form::Vector if ty.bits(64) <= 128 && ty.lanes() <= 16 => {}
            Form::Vector | Form::Compound | Form::Scalable => return false,
        }
        match ty.elem() {
            Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64 | Scalar::I128
            | Scalar::F32 | Scalar::F64 => true,
            // Both selectors require PtrAddr, Expose or FromExposed for pointers,
            // even when the underlying register is identical to an integer's.
            Scalar::Ptr | Scalar::None | Scalar::F16 | Scalar::F128 | Scalar::Tex2d | Scalar::Sampler
            | Scalar::Tlas => false,
        }
    }

    pub fn plan_op(op: Op, src: Ty, dst: Ty) -> Result<Self, ConversionReject> {
        Self::plan(ConversionOp::from_op(op).ok_or(ConversionReject::NotConversion)?, src, dst)
    }

    pub fn plan(op: ConversionOp, src: Ty, dst: Ty) -> Result<Self, ConversionReject> {
        use ConversionAction as Action;
        use ConversionReject as Reject;
        if !Self::supported(src) || !Self::supported(dst) {
            return Err(Reject::UnsupportedType);
        }
        let (a, b) = (src.lane(), dst.lane());
        let (from, to) = (a.bits(64), b.bits(64));
        let mut shape = if src.is_vector() || dst.is_vector() {
            ConversionShape::Lanes
        } else {
            ConversionShape::Scalar
        };
        if op != ConversionOp::Bitcast && (src.form() != dst.form() || src.lanes() != dst.lanes()) {
            return Err(Reject::Shape);
        }
        let mut clean = InputClean::None;
        let action = match op {
            ConversionOp::Bitcast => {
                if src.bits(64) != dst.bits(64) {
                    return Err(Reject::Width);
                }
                if src != dst && ((src.is_vector() && a == Ty::I1) || (dst.is_vector() && b == Ty::I1)) {
                    return Err(Reject::Shape);
                }
                if shape == ConversionShape::Lanes && src.bits(64) == 128 {
                    shape = ConversionShape::VectorBits;
                }
                let from_gpr = is_scalar_int_or_ptr(src);
                let transfer = if from_gpr == is_scalar_int_or_ptr(dst) {
                    BitcastMove::Alias
                } else if shape == ConversionShape::Scalar {
                    BitcastMove::Scalar(if from_gpr { FpAluOp::MovFromGpr } else { FpAluOp::MovToGpr })
                } else {
                    let elem_size = u8_of(dst.bits(64).trailing_zeros().checked_sub(3).ok_or(Reject::Width)?)
                        .ok_or(Reject::Width)?;
                    BitcastMove::Vector { from_gpr, elem_size }
                };
                Action::Bitcast(transfer)
            }
            ConversionOp::Sext | ConversionOp::Zext | ConversionOp::Trunc => {
                if !a.is_int() || !b.is_int() {
                    return Err(Reject::Operand);
                }
                if let (Some(x), Some(y)) = (int_vec_elem_size(src), int_vec_elem_size(dst)) {
                    shape = ConversionShape::Shuffle { from: x, to: y };
                } else if src.is_vector() && a == Ty::I1 && (8..=64).contains(&to) {
                    let x = mask_size(src).ok_or(Reject::Shape)?;
                    let y = u8_of(to.trailing_zeros().checked_sub(3).ok_or(Reject::Width)?)
                        .ok_or(Reject::Width)?;
                    shape = ConversionShape::Mask { from: x, to: y };
                }
                if op == ConversionOp::Trunc {
                    if from <= to {
                        return Err(Reject::Width);
                    }
                    Action::Truncate { to }
                } else {
                    if from >= to {
                        return Err(Reject::Width);
                    }
                    let signed = op == ConversionOp::Sext;
                    clean = if signed && from < 64 {
                        InputClean::Sign { bits: from, wide: to >= 64 }
                    } else if !signed && from <= 32 {
                        InputClean::Zero { bits: from }
                    } else {
                        InputClean::None
                    };
                    Action::Extend { signed, to }
                }
            }
            ConversionOp::SitoFp | ConversionOp::UitoFp => {
                if !a.is_int() || !b.is_float() {
                    return Err(Reject::Operand);
                }
                let signed = op == ConversionOp::SitoFp;
                if from == 128 {
                    Action::I128ToFloat { signed }
                } else {
                    if from < 32 {
                        clean = if signed {
                            InputClean::Sign { bits: from, wide: false }
                        } else {
                            InputClean::Zero { bits: from }
                        };
                    }
                    let int_wide = from == 64;
                    Action::Float(if signed { FpAluOp::Scvtf { int_wide } } else { FpAluOp::Ucvtf { int_wide } })
                }
            }
            ConversionOp::FptoSi | ConversionOp::FptoUi => {
                if !a.is_float() || !b.is_int() {
                    return Err(Reject::Operand);
                }
                let signed = op == ConversionOp::FptoSi;
                if to == 128 {
                    Action::FloatToI128 { signed }
                } else {
                    let int_wide = to == 64;
                    let op = if signed { FpAluOp::Fcvtzs { int_wide } } else { FpAluOp::Fcvtzu { int_wide } };
                    Action::FloatToInt { op, bits: to }
                }
            }
            ConversionOp::Fpext => {
                if (a, b) != (Ty::F32, Ty::F64) {
                    return Err(Reject::Operand);
                }
                Action::Float(FpAluOp::CvtS2D)
            }
            ConversionOp::Fptrunc => {
                if (a, b) != (Ty::F64, Ty::F32) {
                    return Err(Reject::Operand);
                }
                Action::Float(FpAluOp::CvtD2S)
            }
        };
        Ok(Self { shape, clean, action })
    }
}

pub(crate) fn i128_to_fp_name(signed: bool, double: bool) -> &'static str {
    match (signed, double) {
        (true, true) => "__floattidf",
        (false, true) => "__floatuntidf",
        (true, false) => "__floattisf",
        (false, false) => "__floatuntisf",
    }
}

pub(crate) fn fp_to_i128_name(signed: bool, double: bool) -> &'static str {
    match (signed, double) {
        (true, true) => "__fixdfti",
        (false, true) => "__fixunsdfti",
        (true, false) => "__fixsfti",
        (false, false) => "__fixunssfti",
    }
}

/// SysV compiler-rt uses XMM0 for the input and RDX:RAX for the result.
/// Guard exceptional inputs before calling helpers with undefined overflow behavior.
pub(crate) fn emit_x64_fp_to_i128(
    code: &mut cap::Vec<u8>, signed: bool, double: bool,
    call: impl FnOnce(&mut cap::Vec<u8>, &'static str),
) -> Result<(), TierError> using alloc: Alloc<'_> {
    const XMM14: u8 = 14;
    const F64_2_128: u64 = (1023 + 128) << 52;
    const F64_2_127: u64 = (1023 + 127) << 52;
    const F64_NEG_2_127: u64 = (1 << 63) | F64_2_127;
    const F64_NEG_1: u64 = (1 << 63) | (1023 << 52);
    const F32_INF: u64 = 0xff << 23;
    const F32_2_127: u64 = (127 + 127) << 23;
    const F32_NEG_2_127: u64 = (1 << 31) | F32_2_127;
    const F32_NEG_1: u64 = (1 << 31) | (127 << 23);

    let rname = fp_to_i128_name(signed, double);
    let branch_at = |buf: &mut cap::Vec<u8>, bound: u64, cc: Cc| {
        x64::mov_imm64(buf, R10, bound);
        x64::mov_gpr_to_xmm(buf, double, XMM14, R10);
        x64::ucomis(buf, double, 0, XMM14);
        x64::jcc_rel32(&mut (&mut *buf, alloc), cc)
    };
    let (to_zero, to_max, to_min) = if signed {
        // NaN, x >= 2^127, x < -2^127.
        x64::ucomis(code, double, 0, 0);
        let zero = x64::jcc_rel32(&mut (&mut *code, alloc), Cc::P);
        let max = branch_at(code, if double { F64_2_127 } else { F32_2_127 }, Cc::Ae);
        let min = branch_at(code, if double { F64_NEG_2_127 } else { F32_NEG_2_127 }, Cc::B);
        (zero, max, Some(min))
    } else {
        // BE includes unordered (NaN) and x <= -1.0. For f32 the upper bound is +inf.
        let zero = branch_at(code, if double { F64_NEG_1 } else { F32_NEG_1 }, Cc::Be);
        let max = branch_at(code, if double { F64_2_128 } else { F32_INF }, Cc::Ae);
        (zero, max, None)
    };
    call(code, rname);
    let after_call = x64::jmp_rel32(&mut (&mut *code, alloc));
    patch_here(code.as_mut_slice(), to_zero)?;
    x64::mov_imm64(code, RAX, 0);
    x64::mov_imm64(code, RDX, 0);
    let after_zero = x64::jmp_rel32(&mut (&mut *code, alloc));
    patch_here(code.as_mut_slice(), to_max)?;
    x64::mov_imm64(code, RAX, u64::MAX);
    x64::mov_imm64(code, RDX, if signed { u64::MAX >> 1 } else { u64::MAX });
    if let Some(min) = to_min {
        let after_max = x64::jmp_rel32(&mut (&mut *code, alloc));
        patch_here(code.as_mut_slice(), min)?;
        x64::mov_imm64(code, RAX, 0);
        x64::mov_imm64(code, RDX, 1u64 << 63);
        patch_here(code.as_mut_slice(), after_max)?;
    }
    patch_here(code.as_mut_slice(), after_call)?;
    patch_here(code.as_mut_slice(), after_zero)?;
    Ok(())
}

/// Exact SSE2 packed instructions. Operand widths follow the LIR types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum X64VecConvKind {
    DqToPs,
    PsToDq,
    PsToPd,
    PdToPs,
    DqToPd,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum X64VecConvPlan {
    Packed(X64VecConvKind),
    Lanes,
}

impl X64VecConvPlan {
    /// Apply the scalar matrix to each byte-addressable lane. A YMM value
    /// needs AVX2 on either side, including asymmetric widening and narrowing.
    pub fn plan_op(op: Op, src: Ty, dst: Ty, flags: Flags, has_avx2: bool) -> Option<Self> {
        use X64VecConvKind as Kind;
        let limit = if has_avx2 { 256 } else { 128 };
        if src.lanes() != dst.lanes() || ![src, dst].into_iter().all(|ty| {
            ty.is_valid() && ty.form() == Form::Vector && ty.bits(64) <= limit
                && matches!(ty.lane().bits(64), 8 | 16 | 32 | 64)
        }) {
            return None;
        }
        let (a, b) = (src.lane(), dst.lane());
        let conversion = ConversionOp::from_op(op)?;
        if ConversionPlan::plan(conversion, a, b).is_err() {
            return None;
        }
        let lanes = src.lanes();
        let kind = match conversion {
            ConversionOp::SitoFp if lanes == 4 && a == Ty::I32 && b == Ty::F32 => Kind::DqToPs,
            ConversionOp::SitoFp if lanes == 2 && a == Ty::I32 && b == Ty::F64 => Kind::DqToPd,
            ConversionOp::FptoSi if lanes == 4 && a == Ty::F32 && b == Ty::I32
                && flags.contains(Flags::IN_RANGE) => Kind::PsToDq,
            ConversionOp::Fpext if lanes == 2 => Kind::PsToPd,
            ConversionOp::Fptrunc if lanes == 2 => Kind::PdToPs,
            ConversionOp::SitoFp | ConversionOp::UitoFp | ConversionOp::FptoSi
            | ConversionOp::FptoUi | ConversionOp::Fpext | ConversionOp::Fptrunc => return Some(Self::Lanes),
            ConversionOp::Bitcast | ConversionOp::Sext | ConversionOp::Zext | ConversionOp::Trunc => return None,
        };
        Some(Self::Packed(kind))
    }
}

#[cfg(test)]
mod tests {
    use super::{ConversionPlan, X64VecConvKind as Kind, X64VecConvPlan as Plan};
    use blaze_lir::{ALL_OPS, Flags, LegalOp, Op, Ty};
    use crate::opt::direct_isel::{cold_direct_op, direct_op_admission};
    use crate::test_support::must_some;

    #[test]
    fn opcode_round_trip_and_direct_exclusions() {
        for &op in ALL_OPS {
            assert_eq!(op.legal_op().op(), op);
            let admission = direct_op_admission(op, Ty::I32, 0, &[], |_| Ty::I32, false);
            assert_eq!(cold_direct_op(op), admission != Err("outside DirectFastIselSink cold scalar subset"), "{op:?}");
            if let LegalOp::NonCpu(_) = op.legal_op() {
                assert!(!cold_direct_op(op), "{op:?}");
            }
        }
    }

    #[test]
    fn packed_conversions_require_exact_width_and_range() {
        for (op, a, b, lanes, flags, kind) in [
            (Op::SitoFp, Ty::I32, Ty::F32, 4, Flags::NONE, Kind::DqToPs),
            (Op::SitoFp, Ty::I32, Ty::F64, 2, Flags::NONE, Kind::DqToPd),
            (Op::FptoSi, Ty::F32, Ty::I32, 4, Flags::IN_RANGE, Kind::PsToDq),
            (Op::Fpext, Ty::F32, Ty::F64, 2, Flags::NONE, Kind::PsToPd),
            (Op::Fptrunc, Ty::F64, Ty::F32, 2, Flags::NONE, Kind::PdToPs),
        ] {
            let src = must_some(Ty::vector(a.elem(), lanes));
            let dst = must_some(Ty::vector(b.elem(), lanes));
            assert_eq!(Plan::plan_op(op, src, dst, flags, false), Some(Plan::Packed(kind)));
            if op == Op::FptoSi {
                assert_eq!(Plan::plan_op(op, src, dst, Flags::NONE, true), Some(Plan::Lanes));
            }
        }
    }

    #[test]
    fn scalar_and_fixed_lane_domains_agree() {
        for int in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128] {
            for fp in [Ty::F32, Ty::F64] {
                for (op, a, b) in [
                    (Op::SitoFp, int, fp), (Op::UitoFp, int, fp),
                    (Op::FptoSi, fp, int), (Op::FptoUi, fp, int),
                ] {
                    assert!(ConversionPlan::plan_op(op, a, b).is_ok());
                    for lanes in [1, 2, 4, 8] {
                        let width = int.bits(64).max(fp.bits(64)) * lanes;
                        if width <= 256 {
                            let src = must_some(Ty::vector(a.elem(), lanes));
                            let dst = must_some(Ty::vector(b.elem(), lanes));
                            let direct = direct_op_admission(op, dst, 0, &[], |_| src, false);
                            assert_eq!(direct.is_ok(), width <= 128 && int != Ty::I128);
                            assert_eq!(ConversionPlan::plan_op(op, src, dst).is_ok(), width <= 128);
                            for flags in [Flags::NONE, Flags::IN_RANGE] {
                                for avx2 in [false, true] {
                                    let plan = Plan::plan_op(op, src, dst, flags, avx2);
                                    assert_eq!(plan.is_some(), !matches!(int, Ty::I1 | Ty::I128)
                                        && (width <= 128 || avx2));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// A shuffle names logical lanes of A followed by B. NEON indexes bytes of
/// two complete Q registers, even for short vectors and expanded predicates.
pub(crate) struct A64Shuffle<'a> {
    src_lanes: u32,
    src_stride: u8,
    dst_stride: u8,
    predicate: bool,
    mask: &'a [u32],
}

impl<'a> A64Shuffle<'a> {
    pub(crate) fn plan(a: Ty, b: Ty, dst: Ty, mask: &'a [u32]) -> Option<Self> {
        if a != b || a.lane() != dst.lane() {
            return None;
        }
        let stride = |ty: Ty| {
            let size = match conversion_vector_kind(ty)? {
                SplatKind::Int { elem_size } | SplatKind::Float { elem_size } => elem_size,
                SplatKind::Identity128 => 4,
            };
            (ty.lanes() <= 16u32 >> size).then_some(1u8 << size)
        };
        let src_stride = stride(a)?;
        let dst_stride = stride(dst)?;
        let src_lanes = a.lanes();
        if !usize::try_from(dst.lanes()).is_ok_and(|n| n == mask.len())
            || mask.iter().any(|&lane| lane >= 2 * src_lanes)
        {
            return None;
        }
        Some(Self { src_lanes, src_stride, dst_stride, predicate: a.lane() == Ty::I1, mask })
    }

    pub(crate) fn byte_indices(self) -> Option<[u8; 16]> {
        let mut bytes = [0u8; 16];
        let stride = usize::from(self.dst_stride);
        for (chunk, &lane) in bytes.chunks_exact_mut(stride).zip(self.mask) {
            // Skip the padding at the end of A when selecting from B.
            let start = if lane < self.src_lanes {
                u8_of(lane)? * self.src_stride
            } else {
                16 + u8_of(lane - self.src_lanes)? * self.src_stride
            };
            if self.predicate {
                // Predicate lanes are all zeros or all ones at either width.
                chunk.fill(start);
            } else {
                for (slot, index) in chunk.iter_mut().zip(start..) {
                    *slot = index;
                }
            }
        }
        // Preserve the mirrored D representation for half-register results.
        if self.mask.len() * stride == 8 {
            bytes.copy_within(..8, 8);
        }
        Some(bytes)
    }
}
