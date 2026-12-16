//! Shared AArch64 instruction selection plans.

use blaze_lir::{Op, Ty, func::{ParamFactsRec, ParamKind, ParamRec}, ty::{Form, Scalar}};
use blaze_tier::Os;

use super::abi::{INTERNAL_FAST_FP_ARGS, INTERNAL_FAST_GPR_ARGS};
use super::mfunc::{FpAluOp, MemSize};
use super::misel::{
    StackArgCursor, align_up_u32, int_vec_elem_size, is_scalar_fp, is_scalar_int_or_ptr,
    is_supported_value_ty, is_vec128, vec_mask_elem_size,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum AbiLoc {
    Gpr(u8),
    GprPair(u8, u8),
    Fp(u8),
    Stack { off: u32, size: MemSize },
    Stack128 { off: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ByvalSpec {
    pub(super) size: u32,
    /// Alignment in bytes, decoded once from the LIR exponent.
    pub(super) align: u32,
}

/// Copy offsets are relative to the 16-byte aligned area after stacked arguments.
/// Only the caller makes the copy. Both sides pass its address like any pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ArgumentPlan {
    Value(AbiLoc),
    Sret,
    Byval { loc: AbiLoc, spec: ByvalSpec, offset: u32 },
}

impl ArgumentPlan {
    /// Hidden result pointers belong in the parameter list, never in return slots.
    pub(super) fn check_returns(rets: &[ParamRec]) -> Result<(), ArgumentReject> {
        for ret in rets {
            match ParamKind::from_byte(ret.kind) {
                Some(ParamKind::Value) => {}
                Some(ParamKind::Byval | ParamKind::Sret) | None => return Err(ArgumentReject::InvalidReturn),
            }
        }
        Ok(())
    }

    pub(super) fn loc(self) -> AbiLoc {
        match self {
            Self::Value(loc) | Self::Byval { loc, .. } => loc,
            Self::Sret => AbiLoc::Gpr(8),
        }
    }

    pub(super) fn tail_loc(self) -> Result<AbiLoc, ArgumentReject> {
        if matches!(self, Self::Byval { .. }) {
            return Err(ArgumentReject::TailByval);
        }
        match self.loc() {
            loc @ (AbiLoc::Gpr(_) | AbiLoc::GprPair(..) | AbiLoc::Fp(_)) => Ok(loc),
            AbiLoc::Stack { .. } | AbiLoc::Stack128 { .. } => Err(ArgumentReject::TailStack),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ArgumentReject {
    InvalidKind,
    InvalidReturn,
    InvalidSret,
    FastByval,
    NonPointerByval,
    MissingFacts,
    Overaligned,
    CopyOverflow,
    AreaTooLarge,
    Placement,
    TailByval,
    TailStack,
}

impl ArgumentReject {
    pub(super) fn why(self) -> &'static str {
        match self {
            Self::InvalidReturn => "non-value return kind",
            Self::InvalidKind => "unsupported parameter kind",
            Self::InvalidSret => "invalid sret parameter",
            Self::FastByval => "InternalFast with byval parameter",
            Self::NonPointerByval => "non-ptr byval parameter",
            Self::MissingFacts => "byval without size/align",
            Self::Overaligned => "byval align > 16",
            Self::AreaTooLarge => "stacked call argument area",
            Self::CopyOverflow => "outgoing byval area overflow",
            Self::Placement => "unsupported parameter type or stack argument overflow",
            Self::TailByval => "byval tail call argument",
            Self::TailStack => "stacked tail call argument",
        }
    }
}

/// Signature order determines register assignment, stack slots and caller copies.
#[derive(Clone, Copy)]
pub(super) struct AbiWalk {
    os: Os,
    internal_fast: bool,
    next_gpr: u8,
    next_fp: u8,
    has_sret: bool,
    pub(super) stack: StackArgCursor,
    // Some(0) still needs a pointer for a zero-length byval copy.
    pub(super) byval_bytes: Option<u32>,
}

impl AbiWalk {
    pub(super) const fn new(os: Os, internal_fast: bool) -> Self {
        Self {
            os,
            internal_fast,
            next_gpr: 0,
            next_fp: 0,
            has_sret: false,
            stack: StackArgCursor::new(os),
            byval_bytes: None,
        }
    }

    /// Both selectors reserve independent, 16-byte aligned argument and copy areas.
    pub(super) fn check_areas(&self) -> Result<(), ArgumentReject> {
        let limit = super::misel::FRAME_LIMIT / 2;
        if self.stack.aligned16().is_none_or(|size| size >= limit)
            || align_up_u32(self.byval_bytes.unwrap_or(0), 16).is_none_or(|size| size >= limit)
        {
            return Err(ArgumentReject::AreaTooLarge);
        }
        Ok(())
    }

    pub(super) fn next_param(
        &mut self, p: &ParamRec, facts: &[ParamFactsRec],
    ) -> Result<ArgumentPlan, ArgumentReject> {
        let ty = Ty(p.ty);
        match ParamKind::from_byte(p.kind).ok_or(ArgumentReject::InvalidKind)? {
            ParamKind::Sret => {
                if self.has_sret || ty != Ty::PTR {
                    return Err(ArgumentReject::InvalidSret);
                }
                self.has_sret = true;
                Ok(ArgumentPlan::Sret)
            }
            ParamKind::Byval => {
                if self.internal_fast {
                    return Err(ArgumentReject::FastByval);
                }
                if ty != Ty::PTR {
                    return Err(ArgumentReject::NonPointerByval);
                }
                let row = p.facts.checked_sub(1).and_then(|i| facts.get(crate::scalar::to_idx(i)))
                    .ok_or(ArgumentReject::MissingFacts)?;
                if row.align > 4 {
                    return Err(ArgumentReject::Overaligned);
                }
                let spec = ByvalSpec { size: row.size, align: 1u32 << row.align };
                let offset = align_up_u32(self.byval_bytes.unwrap_or(0), spec.align).ok_or(ArgumentReject::CopyOverflow)?;
                let end = offset.checked_add(spec.size).ok_or(ArgumentReject::CopyOverflow)?;
                let loc = self.next_arg(ty).ok_or(ArgumentReject::Placement)?;
                self.byval_bytes = Some(end);
                Ok(ArgumentPlan::Byval { loc, spec, offset })
            }
            ParamKind::Value => {
                let loc = self.next_arg(ty).ok_or(ArgumentReject::Placement)?;
                Ok(ArgumentPlan::Value(loc))
            }
        }
    }

    fn next_arg(&mut self, ty: Ty) -> Option<AbiLoc> {
        if ty == Ty::I128 || is_scalar_int_or_ptr(ty) {
            let cap = if self.internal_fast { INTERNAL_FAST_GPR_ARGS.len() } else { 8 };
            let mut idx = usize::from(self.next_gpr);
            if ty == Ty::I128 {
                // AAPCS64 C.8 aligns pairs to even registers. Darwin allows odd starts.
                if !self.internal_fast && self.os != Os::MacOs && idx & 1 != 0 {
                    idx += 1;
                }
                if idx + 1 < cap {
                    self.next_gpr = u8::try_from(idx + 2).ok()?;
                    return Some(AbiLoc::GprPair(
                        *INTERNAL_FAST_GPR_ARGS.get(idx)?, *INTERNAL_FAST_GPR_ARGS.get(idx + 1)?,
                    ));
                }
                // C.11 exhausts the bank even if a single register was left.
                self.next_gpr = u8::try_from(cap).ok()?;
                let (off, _) = self.stack.place(ty)?;
                return Some(AbiLoc::Stack128 { off });
            }
            if idx < cap {
                self.next_gpr += 1;
                return Some(AbiLoc::Gpr(*INTERNAL_FAST_GPR_ARGS.get(idx)?));
            }
            let (off, size) = self.stack.place(ty)?;
            Some(AbiLoc::Stack { off, size })
        } else if is_scalar_fp(ty) || ty.is_vector() {
            // Direct selection also admits short vectors. They share the FP bank.
            let cap = if self.internal_fast { INTERNAL_FAST_FP_ARGS.len() } else { 8 };
            let idx = usize::from(self.next_fp);
            if idx < cap {
                self.next_fp += 1;
                return Some(AbiLoc::Fp(*INTERNAL_FAST_FP_ARGS.get(idx)?));
            }
            if is_vec128(ty) || (ty.is_vector() && ty.lane() == Ty::I1) {
                let (off, _) = self.stack.place(Ty::I128)?;
                return Some(AbiLoc::Stack { off, size: MemSize::Q128 });
            }
            let (off, size) = self.stack.place(if ty.is_vector() { Ty::F64 } else { ty })?;
            Some(AbiLoc::Stack { off, size })
        } else {
            None
        }
    }
}

/// A single predicate lane uses a D register. Larger masks fill Q.
pub(super) fn mask_size(ty: Ty) -> Option<u8> {
    if ty.form() == Form::Vector && ty.lane() == Ty::I1 && ty.lanes() == 1 {
        Some(3)
    } else {
        vec_mask_elem_size(ty)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConversionOp {
    Bitcast, Sext, Zext, Trunc, SitoFp, UitoFp, FptoSi, FptoUi, Fpext, Fptrunc,
}

impl ConversionOp {
    pub(super) fn from_op(op: Op) -> Option<Self> {
        match op {
            Op::Bitcast => Some(Self::Bitcast),
            Op::Sext => Some(Self::Sext),
            Op::Zext => Some(Self::Zext),
            Op::Trunc => Some(Self::Trunc),
            Op::SitoFp => Some(Self::SitoFp),
            Op::UitoFp => Some(Self::UitoFp),
            Op::FptoSi => Some(Self::FptoSi),
            Op::FptoUi => Some(Self::FptoUi),
            Op::Fpext => Some(Self::Fpext),
            Op::Fptrunc => Some(Self::Fptrunc),
            Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst
            | Op::Null | Op::Uninit | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
            | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
            | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
            | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
            | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
            | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap
            | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select | Op::Fadd | Op::Fsub | Op::Fmul
            | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
            | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
            | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume
            | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr
            | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive
            | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset
            | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg
            | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
            | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
            | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
            | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad
            | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect
            | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress
            | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable
            | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
            | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
            | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
            | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => None,
        }
    }
}

/// A mask occupies the whole Q register even when its logical width is tiny.
/// Lanes without a whole-vector implementation are scalarized by direct isel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConversionShape {
    Scalar,
    VectorBits,
    Mask { from: u8, to: u8 },
    Shuffle { from: u8, to: u8 },
    Lanes,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InputClean {
    None,
    Sign { bits: u32, wide: bool },
    Zero { bits: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BitcastMove {
    Alias,
    Scalar(FpAluOp),
    Vector { from_gpr: bool, elem_size: u8 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConversionAction {
    Bitcast(BitcastMove),
    Extend { signed: bool, to: u32 },
    Truncate { to: u32 },
    Float(FpAluOp),
    FloatToInt { op: FpAluOp, bits: u32 },
    I128ToFloat { signed: bool },
    FloatToI128 { signed: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ConversionPlan {
    pub(super) shape: ConversionShape,
    pub(super) clean: InputClean,
    pub(super) action: ConversionAction,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConversionReject {
    NotConversion,
    UnsupportedType,
    Shape,
    Width,
    Operand,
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
            Scalar::Ptr => ty.lane() == Ty::PTR,
            Scalar::None | Scalar::F16 | Scalar::F128 | Scalar::Tex2d | Scalar::Sampler
            | Scalar::Tlas => false,
        }
    }

    pub(super) fn plan_op(op: Op, src: Ty, dst: Ty) -> Result<Self, ConversionReject> {
        Self::plan(ConversionOp::from_op(op).ok_or(ConversionReject::NotConversion)?, src, dst)
    }

    pub(super) fn plan(op: ConversionOp, src: Ty, dst: Ty) -> Result<Self, ConversionReject> {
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
                if shape == ConversionShape::Lanes && is_supported_value_ty(src) && is_supported_value_ty(dst) {
                    shape = ConversionShape::VectorBits;
                }
                let from_gpr = is_scalar_int_or_ptr(src);
                let transfer = if from_gpr == is_scalar_int_or_ptr(dst) {
                    BitcastMove::Alias
                } else if shape == ConversionShape::Scalar {
                    BitcastMove::Scalar(if from_gpr { FpAluOp::MovFromGpr } else { FpAluOp::MovToGpr })
                } else {
                    let elem_size = u8::try_from(dst.bits(64).trailing_zeros() - 3).expect("byte lane");
                    BitcastMove::Vector { from_gpr, elem_size }
                };
                Action::Bitcast(transfer)
            }
            ConversionOp::Sext | ConversionOp::Zext | ConversionOp::Trunc => {
                if !(a.is_int() || a == Ty::PTR) || !(b.is_int() || b == Ty::PTR) {
                    return Err(Reject::Operand);
                }
                if let (Some(x), Some(y)) = (int_vec_elem_size(src), int_vec_elem_size(dst)) {
                    shape = ConversionShape::Shuffle { from: x, to: y };
                } else if src.is_vector() && a == Ty::I1 && (8..=64).contains(&to) {
                    let x = mask_size(src).ok_or(Reject::Shape)?;
                    let y = u8::try_from(to.trailing_zeros() - 3).expect("NEON lane size");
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

    pub(super) fn for_misel(op: Op, src: Ty, dst: Ty) -> Result<Self, ConversionReject> {
        let plan = Self::plan_op(op, src, dst)?;
        match plan.shape {
            ConversionShape::Scalar | ConversionShape::VectorBits | ConversionShape::Shuffle { .. } => Ok(plan),
            ConversionShape::Mask { from, to } if from == to && src.lanes() > 1 => Ok(plan),
            ConversionShape::Mask { .. } | ConversionShape::Lanes => Err(ConversionReject::Shape),
        }
    }
}

