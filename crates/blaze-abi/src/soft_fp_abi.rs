//! Scalar half and quad ABI locations and legalization decisions.

use blaze_lir::{Op, Scalar, Ty, Value, View, flags::{FloatCond, IntCond}, func::{Conv, ParamKind, SigId, SigRec}, legalize::SoftFloat};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FpAbiTarget {
    Aapcs64 { apple: bool },
    SysVAmd64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegWidth {
    Bits16,
    Bits32,
    Bits64,
    Bits128,
}

pub const fn scalar_soft_width(ty: Ty) -> Option<RegWidth> {
    match fp_width(ty) {
        Some(width @ (RegWidth::Bits16 | RegWidth::Bits128)) => Some(width),
        Some(RegWidth::Bits32 | RegWidth::Bits64) | None => None,
    }
}

pub fn has_scalar_soft_fp(view: &View<'_>) -> bool {
    view.tys.iter().chain(view.compound_tys).chain(view.sig_params.iter().map(|p| &p.ty))
        .any(|&bits| scalar_soft_width(Ty(bits)).is_some())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiLocation {
    /// NZCV.C on AArch64 or CF on x86-64.
    Carry,
    /// Architectural register number, including SysV's nonconsecutive GPRs.
    Gpr(u8),
    GprPair(u8, u8),
    Fp { index: u8, width: RegWidth },
    /// Scalar slots occupy 1, 2, 4, 8 or 16 bytes and align to their size.
    Stack { offset: u32, bytes: u8 },
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<AbiLocation>() == 8);

#[blaze::linear]
pub struct FpSignature {
    pub params: Vec<AbiLocation>,
    pub returns: Vec<AbiLocation>,
    /// Argument bytes before the caller's final stack-pointer alignment.
    pub stack_bytes: u32,
}

impl<'a> DropWith<Alloc<'a>> for FpSignature {
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.returns.drop_with(cx);
        self.params.drop_with(cx);
    }
}

const AAPCS_GPRS: &[u8] = &[0, 1, 2, 3, 4, 5, 6, 7];
const SYSV_GPRS: &[u8] = &[7, 6, 2, 1, 8, 9];

impl FpAbiTarget {
    fn arg_gprs(self) -> &'static [u8] {
        match self {
            Self::Aapcs64 { .. } => AAPCS_GPRS,
            Self::SysVAmd64 => SYSV_GPRS,
        }
    }

    fn ret_gprs(self) -> &'static [u8] {
        match self {
            Self::Aapcs64 { .. } => &[0, 1],
            Self::SysVAmd64 => &[0, 2],
        }
    }

    pub const fn stack_slot(self, natural: u32) -> u32 {
        match self {
            Self::Aapcs64 { apple: true } => natural,
            Self::Aapcs64 { apple: false } | Self::SysVAmd64 => {
                if natural < 8 { 8 } else { natural }
            }
        }
    }
}

/// A value's natural size in bytes, which is also its alignment: every scalar LIR type a
/// signature takes; `None` for any other.
pub const fn natural(ty: Ty) -> Option<u32> {
    if !ty.is_scalar() {
        return None;
    }
    match ty.elem() {
        Scalar::I1 | Scalar::I8 => Some(1),
        Scalar::I16 | Scalar::F16 => Some(2),
        Scalar::I32 | Scalar::F32 => Some(4),
        Scalar::I64 | Scalar::Ptr | Scalar::F64 => Some(8),
        Scalar::I128 | Scalar::F128 => Some(16),
        Scalar::None | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => None,
    }
}

pub const fn fp_width(ty: Ty) -> Option<RegWidth> {
    if !ty.is_scalar() {
        return None;
    }
    match ty.elem() {
        Scalar::F16 => Some(RegWidth::Bits16),
        Scalar::F32 => Some(RegWidth::Bits32),
        Scalar::F64 => Some(RegWidth::Bits64),
        Scalar::F128 => Some(RegWidth::Bits128),
        Scalar::None | Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64
        | Scalar::I128 | Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => None,
    }
}

fn next_reg(ty: Ty, target: FpAbiTarget, gprs: &[u8], fp_limit: u8, gpr: &mut usize, fp: &mut u8) -> Option<AbiLocation> {
    if let Some(width) = fp_width(ty) {
        if *fp == fp_limit {
            return None;
        }
        let index = *fp;
        *fp += 1;
        Some(AbiLocation::Fp { index, width })
    } else if ty.bits(64) > 64 {
        let first = if matches!(target, FpAbiTarget::Aapcs64 { apple: false }) {
            *gpr + (*gpr & 1)
        } else {
            *gpr
        };
        if let Some(&[lo, hi]) = gprs.get(first..first + 2) {
            *gpr = first + 2;
            Some(AbiLocation::GprPair(lo, hi))
        } else {
            if matches!(target, FpAbiTarget::Aapcs64 { .. }) {
                *gpr = gprs.len();
            }
            None
        }
    } else {
        let reg = *gprs.get(*gpr)?;
        *gpr += 1;
        Some(AbiLocation::Gpr(reg))
    }
}

/// Classify a fixed signature of scalar values. Aggregate and indirect
/// parameters require the enclosing ABI classifier.
pub fn classify_fp_sig(target: FpAbiTarget, params: &[Ty], returns: &[Ty]) -> Option<FpSignature> using alloc: Alloc<'_> {
    if returns.len() > 1 {
        return None;
    }
    let mut args = LinearGuard::new(Vec::with_capacity(params.len()), |v| v.drop_with(alloc));
    let mut rets = LinearGuard::new(Vec::with_capacity(returns.len()), |v| v.drop_with(alloc));
    let mut stack_bytes = 0u32;
    let (mut gpr, mut fp) = (0, 0);
    for &ty in params {
        let size = natural(ty)?;
        let loc = if let Some(reg) = next_reg(ty, target, target.arg_gprs(), 8, &mut gpr, &mut fp) {
            reg
        } else {
            let bytes = target.stack_slot(size);
            let offset = stack_bytes.checked_add(bytes - 1)? & !(bytes - 1);
            stack_bytes = offset.checked_add(bytes)?;
            let Ok(bytes) = u8::try_from(bytes) else { return None };
            AbiLocation::Stack { offset, bytes }
        };
        args.push(loc);
    }
    let (mut gpr, mut fp) = (0, 0);
    for &ty in returns {
        natural(ty)?;
        // AAPCS64 HFAs are aggregates and go through the enclosing ABI.
        rets.push(next_reg(ty, target, target.ret_gprs(), 1, &mut gpr, &mut fp)?);
    }
    Some(FpSignature {
        params: LinearGuard::dismiss(args),
        returns: LinearGuard::dismiss(rets),
        stack_bytes,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeFp16Op {
    FaddH, FsubH, FmulH, FdivH, FnegH, FabsH, FsqrtH, FcmpH,
    FcvtHToS, FcvtSToH, FcvtHToD, FcvtDToH,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SoftFpHelper {
    Quad(SoftFloat),
    ExtendHfSf2,
    TruncSfHf2,
}

impl SoftFpHelper {
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Quad(r) => r.symbol(),
            Self::ExtendHfSf2 => "__extendhfsf2",
            Self::TruncSfHf2 => "__truncsfhf2",
        }
    }

    /// Signature of the runtime routine bound by the LIR legalizer or half conversion provider.
    pub fn signature(self, _target: FpAbiTarget) -> (&'static [Ty], Ty) {
        match self {
            Self::Quad(r) => r.signature(),
            Self::ExtendHfSf2 => (&[Ty::F16], Ty::F32),
            Self::TruncSfHf2 => (&[Ty::F32], Ty::F16),
        }
    }

    pub fn classify(self, target: FpAbiTarget) -> Option<FpSignature> using alloc: Alloc<'_> {
        let (params, ret) = self.signature(target);
        classify_fp_sig(target, params, &[ret])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fp16Lowering {
    Native(NativeFp16Op),
    WidenViaHelpers { input: Option<SoftFpHelper>, output: Option<SoftFpHelper> },
    /// Round the product to half before widening again for the addition.
    UnfusedMulAddViaHelpers,
    BitwiseSign,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuadSign {
    Negate,
    Absolute,
    Copy,
}

impl QuadSign {
    pub const fn apply(self, value: u128, sign_source: u128) -> u128 {
        let sign = 1u128 << 127;
        match self {
            Self::Negate => value ^ sign,
            Self::Absolute => value & !sign,
            Self::Copy => (value & !sign) | (sign_source & sign),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompareHelper {
    pub helper: SoftFpHelper,
    pub predicate: IntCond,
}

impl CompareHelper {
    pub const fn accepts(self, result: i64) -> bool {
        // Helpers return an i32. The upper half of the physical register
        // need not contain a sign extension (e.g. a write to w0).
        let [a, b, c, d, ..] = result.to_le_bytes();
        let result = i32::from_le_bytes([a, b, c, d]);
        match self.predicate {
            IntCond::Eq => result == 0,
            IntCond::Ne => result != 0,
            IntCond::Slt => result < 0,
            IntCond::Sle => result <= 0,
            IntCond::Sgt => result > 0,
            IntCond::Sge => result >= 0,
            IntCond::Ult => false,
            IntCond::Ule => result == 0,
            IntCond::Ugt => result != 0,
            IntCond::Uge => true,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarFpLowering {
    Native,
    Half(Fp16Lowering),
    HelperCall(SoftFpHelper),
    HelperSequence(SoftFpHelper, SoftFpHelper),
    Compare { first: CompareHelper, and_or_second: Option<(bool, CompareHelper)> },
    ConstantComparison(bool),
    /// LIR casts saturate, so add range and unordered checks around the builtin.
    SaturatingCast(SoftFpHelper),
    Bitwise128(QuadSign),
    Unsupported,
}

fn quad_compare(cond: FloatCond) -> ScalarFpLowering {
    use FloatCond::{False, Oeq, Oge, Ogt, Ole, Olt, One, Ord, True, Ueq, Uge, Ugt, Ule, Ult, Une, Uno};
    use IntCond::{Eq, Ne, Sge, Sgt, Sle, Slt};
    use SoftFloat::{EqTf2, GeTf2, GtTf2, LeTf2, LtTf2, UnordTf2};
    let compare = |routine, predicate| CompareHelper { helper: SoftFpHelper::Quad(routine), predicate };
    let (first, and_or_second) = match cond {
        False => return ScalarFpLowering::ConstantComparison(false),
        True => return ScalarFpLowering::ConstantComparison(true),
        Oeq => (compare(EqTf2, Eq), None),
        Une => (compare(EqTf2, Ne), None),
        Olt => (compare(LtTf2, Slt), None),
        Ole => (compare(LeTf2, Sle), None),
        Ogt => (compare(GtTf2, Sgt), None),
        Oge => (compare(GeTf2, Sge), None),
        Ult => (compare(GeTf2, Slt), None),
        Ule => (compare(GtTf2, Sle), None),
        Ugt => (compare(LeTf2, Sgt), None),
        Uge => (compare(LtTf2, Sge), None),
        Ord => (compare(UnordTf2, Eq), None),
        Uno => (compare(UnordTf2, Ne), None),
        One => (compare(UnordTf2, Eq), Some((true, compare(EqTf2, Ne)))),
        Ueq => (compare(UnordTf2, Ne), Some((false, compare(EqTf2, Eq)))),
    };
    ScalarFpLowering::Compare { first, and_or_second }
}

pub fn legalize_scalar_fp_op(op: Op, src: Ty, dst: Ty, cond: Option<FloatCond>, has_native_fp16: bool) -> ScalarFpLowering {
    use ScalarFpLowering::{Bitwise128, Half, HelperCall, HelperSequence, Native, SaturatingCast, Unsupported};
    use SoftFloat::{
        AddTf3, DivTf3, ExtendDfTf2, ExtendHfTf2, ExtendSfTf2, FixTfDi, FixTfTi, FixUnsTfDi,
        FixUnsTfTi, FloatDiTf, FloatTiTf, FloatUnDiTf, FloatUnTiTf, FmodF128, MulTf3, SubTf3,
        TruncTfDf2, TruncTfHf2, TruncTfSf2,
    };
    let quad = |routine| HelperCall(SoftFpHelper::Quad(routine));
    let is_quad = src == Ty::F128 || dst == Ty::F128;
    if !is_quad && src != Ty::F16 && dst != Ty::F16 {
        return Native;
    }
    use NativeFp16Op::{
        FabsH, FaddH, FcmpH, FcvtDToH, FcvtHToD, FcvtHToS, FcvtSToH, FdivH, FmulH, FnegH,
        FsqrtH, FsubH,
    };
    use SoftFpHelper::{ExtendHfSf2, TruncSfHf2};
    let (native, input, output) = match (op, src, dst) {
        (Op::Fadd, _, _) if is_quad => return quad(AddTf3),
        (Op::Fsub, _, _) if is_quad => return quad(SubTf3),
        (Op::Fmul, _, _) if is_quad => return quad(MulTf3),
        (Op::Fdiv, _, _) if is_quad => return quad(DivTf3),
        (Op::Frem, _, _) if is_quad => return quad(FmodF128),
        (Op::Fmuladd, _, _) if is_quad => return HelperSequence(SoftFpHelper::Quad(MulTf3), SoftFpHelper::Quad(AddTf3)),
        (Op::Fcmp, _, _) if is_quad => return cond.map_or(Unsupported, quad_compare),
        (Op::Fneg, _, _) if is_quad => return Bitwise128(QuadSign::Negate),
        (Op::Fabs, _, _) if is_quad => return Bitwise128(QuadSign::Absolute),
        (Op::Fcopysign, _, _) if is_quad => return Bitwise128(QuadSign::Copy),
        (Op::Fpext, Ty::F16, _) if is_quad => return quad(ExtendHfTf2),
        (Op::Fpext, Ty::F32, _) if is_quad => return quad(ExtendSfTf2),
        (Op::Fpext, Ty::F64, _) if is_quad => return quad(ExtendDfTf2),
        (Op::Fptrunc, _, Ty::F16) if is_quad => return quad(TruncTfHf2),
        (Op::Fptrunc, _, Ty::F32) if is_quad => return quad(TruncTfSf2),
        (Op::Fptrunc, _, Ty::F64) if is_quad => return quad(TruncTfDf2),
        (Op::FptoSi, _, Ty::I128) if is_quad => return SaturatingCast(SoftFpHelper::Quad(FixTfTi)),
        (Op::FptoUi, _, Ty::I128) if is_quad => return SaturatingCast(SoftFpHelper::Quad(FixUnsTfTi)),
        (Op::FptoSi, _, Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64) if is_quad => return SaturatingCast(SoftFpHelper::Quad(FixTfDi)),
        (Op::FptoUi, _, Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64) if is_quad => return SaturatingCast(SoftFpHelper::Quad(FixUnsTfDi)),
        (Op::FptoSi | Op::FptoUi, _, _) if is_quad => return Unsupported,
        (Op::SitoFp, Ty::I128, _) if is_quad => return quad(FloatTiTf),
        (Op::UitoFp, Ty::I128, _) if is_quad => return quad(FloatUnTiTf),
        (Op::SitoFp, _, _) if is_quad => return quad(FloatDiTf),
        (Op::UitoFp, _, _) if is_quad => return quad(FloatUnDiTf),
        (Op::Fma | Op::Sqrt | Op::Floor | Op::Ceil | Op::Nearest | Op::Ftrunc | Op::Fround
            | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum, _, _) if is_quad => return Unsupported,
        (Op::Fpext | Op::Fptrunc, _, _) if is_quad => return Unsupported,
        (Op::Fadd, _, _) => (Some(FaddH), Some(ExtendHfSf2), Some(TruncSfHf2)),
        (Op::Fsub, _, _) => (Some(FsubH), Some(ExtendHfSf2), Some(TruncSfHf2)),
        (Op::Fmul, _, _) => (Some(FmulH), Some(ExtendHfSf2), Some(TruncSfHf2)),
        (Op::Fdiv, _, _) => (Some(FdivH), Some(ExtendHfSf2), Some(TruncSfHf2)),
        (Op::Fneg, _, _) if has_native_fp16 => return Half(Fp16Lowering::Native(FnegH)),
        (Op::Fabs, _, _) if has_native_fp16 => return Half(Fp16Lowering::Native(FabsH)),
        (Op::Fneg | Op::Fabs | Op::Fcopysign, _, _) => return Half(Fp16Lowering::BitwiseSign),
        (Op::Fmuladd, _, _) => return Half(Fp16Lowering::UnfusedMulAddViaHelpers),
        (Op::Sqrt, _, _) => (Some(FsqrtH), Some(ExtendHfSf2), Some(TruncSfHf2)),
        (Op::Fcmp, _, _) => (Some(FcmpH), Some(ExtendHfSf2), None),
        (Op::Fpext, _, Ty::F32) => (Some(FcvtHToS), Some(ExtendHfSf2), None),
        (Op::Fpext, _, Ty::F64) => (Some(FcvtHToD), Some(ExtendHfSf2), None),
        (Op::Fptrunc, Ty::F32, _) => (Some(FcvtSToH), None, Some(TruncSfHf2)),
        (Op::Fptrunc, Ty::F64, _) if has_native_fp16 => return Half(Fp16Lowering::Native(FcvtDToH)),
        (Op::Fptrunc, Ty::F64, _) => {
            // Widening to quad preserves the double exactly before the one rounding to half.
            return HelperSequence(SoftFpHelper::Quad(ExtendDfTf2), SoftFpHelper::Quad(TruncTfHf2));
        }
        (Op::FptoSi | Op::FptoUi, _, _) => (None, Some(ExtendHfSf2), None),
        (Op::SitoFp | Op::UitoFp, _, _) => (None, None, Some(TruncSfHf2)),
        (Op::Frem | Op::Floor | Op::Ceil | Op::Nearest | Op::Ftrunc | Op::Fround
            | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum, _, _) =>
            (None, Some(ExtendHfSf2), Some(TruncSfHf2)),
        (Op::Fma, _, _) => return Unsupported,
        (Op::Fpext | Op::Fptrunc, _, _) => return Unsupported,
        (Op::Bitcast | Op::Sext | Op::Zext | Op::Trunc | Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst
        | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit | Op::Add | Op::Sub | Op::Mul | Op::Neg
        | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl
        | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
        | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
        | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Select | Op::Freeze
        | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
        | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store
        | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
        | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
        | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
        | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
        | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress
        | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable
        | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect
        | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca
        | Op::StackSave | Op::StackRestore, _, _) => return Native,
    };
    if has_native_fp16 {
        if let Some(native) = native {
            return Half(Fp16Lowering::Native(native));
        }
    }
    Half(Fp16Lowering::WidenViaHelpers { input, output })
}

#[blaze::linear]
pub struct SoftFpPlan {
    pub signature: Option<FpSignature>,
    pub instructions: Vec<(usize, ScalarFpLowering)>,
    pub required_symbols: Vec<&'static str>,
}

impl<'a> DropWith<Alloc<'a>> for SoftFpPlan {
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.required_symbols.drop_with(cx);
        self.instructions.drop_with(cx);
        if let Some(signature) = self.signature {
            signature.drop_with(cx);
        }
    }
}

/// Describes the helpers required by this lowering strategy. The existing LIR
/// legalizer owns rewriting SSA and recording the routines it actually emits.
pub fn plan_soft_fp_function(view: &View<'_>, target: FpAbiTarget, has_native_fp16: bool) -> SoftFpPlan using alloc: Alloc<'_> {
    let sig = view.sig(SigId(view.head.sig));
    let carry = sig.is_blaze_result();
    let compatible = match Conv::from_byte(sig.conv) {
        Some(Conv::C) => true,
        Some(Conv::Aapcs) => matches!(target, FpAbiTarget::Aapcs64 { .. }),
        Some(Conv::SysV64) => target == FpAbiTarget::SysVAmd64,
        Some(Conv::BlazeResult) => carry,
        Some(Conv::Win64 | Conv::PreserveMost | Conv::GpuVertex
            | Conv::GpuFragment | Conv::GpuKernel | Conv::GpuDevice) | None => false,
    };
    let signature = if compatible && sig.bits & SigRec::VARIADIC == 0
        && (carry || sig.params.iter().chain(sig.rets).all(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Value)))
    {
        let mut params = LinearGuard::new(Vec::<Ty>::with_capacity(sig.params.len()), |v| v.drop_with(alloc));
        let mut rets = LinearGuard::new(Vec::<Ty>::with_capacity(sig.rets.len()), |v| v.drop_with(alloc));
        params.extend_from_iter(sig.params.iter().map(|p| Ty(p.ty)));
        rets.extend_from_iter(sig.register_returns(carry).iter().map(|p| Ty(p.ty)));
        let mut classified = classify_fp_sig(target, params.as_slice(), rets.as_slice());
        if carry {
            if let Some(plan) = &mut classified {
                plan.returns.push(AbiLocation::Carry);
            }
        }
        classified
    } else {
        None
    };
    let mut plan = LinearGuard::new(SoftFpPlan {
        signature,
        instructions: Vec::new(),
        required_symbols: Vec::new(),
    }, |plan| plan.drop_with(alloc));
    for inst in 0..view.len() {
        let op = view.op(inst);
        let dst = view.tys.get(inst).copied().map_or(Ty::NONE, Ty);
        let mut src = None;
        let mut touches_soft_fp = scalar_soft_width(dst).is_some();
        view.each_value(inst, |value| {
            let ty = view.ty(Value(value));
            src.get_or_insert(ty);
            touches_soft_fp |= scalar_soft_width(ty).is_some();
        });
        if !touches_soft_fp {
            continue;
        }
        let src = src.unwrap_or(Ty::NONE);
        let cond = (op == Op::Fcmp).then(|| view.operands(inst).float_cond());
        let lowering = legalize_scalar_fp_op(op, src, dst, cond, has_native_fp16 && matches!(target, FpAbiTarget::Aapcs64 { .. }));
        let mut require = |helper: SoftFpHelper| {
            let symbol = helper.symbol();
            if !plan.required_symbols.contains(&symbol) {
                plan.required_symbols.push(symbol);
            }
        };
        match lowering {
            ScalarFpLowering::Half(Fp16Lowering::WidenViaHelpers { input, output }) => {
                for helper in input.into_iter().chain(output) { require(helper); }
            }
            ScalarFpLowering::Half(Fp16Lowering::UnfusedMulAddViaHelpers) => {
                require(SoftFpHelper::ExtendHfSf2);
                require(SoftFpHelper::TruncSfHf2);
            }
            ScalarFpLowering::HelperCall(helper) => require(helper),
            ScalarFpLowering::HelperSequence(a, b) => { require(a); require(b); }
            ScalarFpLowering::Compare { first, and_or_second } => {
                require(first.helper);
                if let Some((_, second)) = and_or_second { require(second.helper); }
            }
            ScalarFpLowering::SaturatingCast(helper) => {
                require(helper);
                for check in [SoftFloat::LtTf2, SoftFloat::GeTf2, SoftFloat::UnordTf2] {
                    require(SoftFpHelper::Quad(check));
                }
            }
            ScalarFpLowering::Half(Fp16Lowering::Native(_) | Fp16Lowering::BitwiseSign)
            | ScalarFpLowering::Native | ScalarFpLowering::ConstantComparison(_)
            | ScalarFpLowering::Bitwise128(_) | ScalarFpLowering::Unsupported => {}
        }
        plan.instructions.push((inst, lowering));
    }
    LinearGuard::dismiss(plan)
}

#[cfg(test)]
mod tests {
    use super::{
        AbiLocation, Fp16Lowering, FpAbiTarget, NativeFp16Op, QuadSign, RegWidth,
        ScalarFpLowering, SoftFpHelper, classify_fp_sig, legalize_scalar_fp_op, plan_soft_fp_function,
    };
    use blaze_own::{Alloc, DropWith, LinearGuard};
    use blaze_lir::{
        Flags, Op, Ty,
        builder::{Builder, Full, Param, Variadic},
        eval::{Outcome, Val, run_in},
        flags::FloatCond,
        func::{BlockKind, Conv},
        legalize::SoftFloat,
    };

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn disjoint(locations: &[AbiLocation]) -> bool {
        for (i, &loc) in locations.iter().enumerate() {
            if let AbiLocation::Stack { offset, bytes } = loc {
                if !bytes.is_power_of_two()
                    || bytes > 16
                    || offset % u32::from(bytes) != 0
                    || offset.checked_add(u32::from(bytes)).is_none()
                {
                    return false;
                }
            }
            if locations[..i].iter().any(|&previous| match (loc, previous) {
                (AbiLocation::Carry, other) | (other, AbiLocation::Carry) => other == AbiLocation::Carry,
                (AbiLocation::Fp { index: a, .. }, AbiLocation::Fp { index: b, .. }) => a == b,
                (AbiLocation::Gpr(a), AbiLocation::Gpr(b)) => a == b,
                (AbiLocation::Gpr(a), AbiLocation::GprPair(b, c))
                | (AbiLocation::GprPair(b, c), AbiLocation::Gpr(a)) => a == b || a == c,
                (AbiLocation::GprPair(a, b), AbiLocation::GprPair(c, d)) =>
                    a == c || a == d || b == c || b == d,
                (AbiLocation::Stack { offset: a, bytes: n }, AbiLocation::Stack { offset: b, bytes: m }) =>
                    u64::from(a) < u64::from(b) + u64::from(m)
                        && u64::from(b) < u64::from(a) + u64::from(n),
                (AbiLocation::Gpr(_) | AbiLocation::GprPair(..), AbiLocation::Fp { .. } | AbiLocation::Stack { .. })
                | (AbiLocation::Fp { .. }, AbiLocation::Gpr(_) | AbiLocation::GprPair(..) | AbiLocation::Stack { .. })
                | (AbiLocation::Stack { .. }, AbiLocation::Gpr(_) | AbiLocation::GprPair(..) | AbiLocation::Fp { .. }) => false,
            }) {
                return false;
            }
        }
        true
    }

    #[test]
    fn result_uses_carry_independently_of_cold_size() {
        let heap = alloc();
        for void in [true, false] {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, heap);
            let mut cold = Param::of(Ty::PTR);
            cold.facts.deref = 65536;
            let returns = [Param::of(Ty::I32), Param::of(Ty::I1)];
            let sig = b.sig(Conv::BlazeResult, Variadic::No, &[cold], &returns[usize::from(void)..]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let _cold = b.param(Ty::PTR);
            let ok = b.iconst(Ty::I32, 7);
            let flag = b.iconst(Ty::I1, 0);
            b.ret(&[ok, flag][usize::from(void)..]);
            let f = crate::must_ok(b.finish_checked());
            for (target, arg) in [
                (FpAbiTarget::Aapcs64 { apple: false }, 0),
                (FpAbiTarget::Aapcs64 { apple: true }, 0),
                (FpAbiTarget::SysVAmd64, 7),
            ] {
                let plan = with alloc = heap { plan_soft_fp_function(&f.view(), target, false) };
                let plan = LinearGuard::new(plan, |p| p.drop_with(heap));
                let Some(layout) = plan.signature.as_ref() else { panic!("missing carry layout") };
                assert_eq!(layout.params.as_slice(), &[AbiLocation::Gpr(arg)]);
                assert_eq!(layout.stack_bytes, 0);
                let expected = [AbiLocation::Gpr(0), AbiLocation::Carry];
                assert_eq!(layout.returns.as_slice(), &expected[usize::from(void)..]);
            }
        }
    }

    #[test]
    fn mixed_scalar_registers_and_stack_slots() {
        let types = [
            Ty::I64, Ty::F16, Ty::F32, Ty::I64, Ty::F64, Ty::F128,
            Ty::F128, Ty::F128, Ty::F128, Ty::F128, Ty::F16, Ty::F16, Ty::F128,
        ];
        let widths = [
            RegWidth::Bits16, RegWidth::Bits32, RegWidth::Bits64, RegWidth::Bits128,
            RegWidth::Bits128, RegWidth::Bits128, RegWidth::Bits128, RegWidth::Bits128,
        ];
        for (target, gprs, half_slot) in [
            (FpAbiTarget::Aapcs64 { apple: false }, [0, 1], 8),
            (FpAbiTarget::Aapcs64 { apple: true }, [0, 1], 2),
            (FpAbiTarget::SysVAmd64, [7, 6], 8),
        ] {
            let heap = alloc();
            let Some(sig) = (with alloc = heap { classify_fp_sig(target, &types, &[Ty::F128]) })
                else { panic!("expected a mixed scalar signature") };
            let mut sig = LinearGuard::new(sig, |sig| sig.drop_with(heap));
            assert_eq!(sig.params[0], AbiLocation::Gpr(gprs[0]));
            assert_eq!(sig.params[3], AbiLocation::Gpr(gprs[1]));
            for (index, (&arg, width)) in (0u8..).zip([1, 2, 4, 5, 6, 7, 8, 9].iter().zip(widths)) {
                assert_eq!(sig.params[arg], AbiLocation::Fp { index, width });
            }
            assert_eq!(sig.params[10], AbiLocation::Stack { offset: 0, bytes: half_slot });
            assert_eq!(sig.params[11], AbiLocation::Stack { offset: u32::from(half_slot), bytes: half_slot });
            assert_eq!(sig.params[12], AbiLocation::Stack { offset: 16, bytes: 16 });
            assert_eq!(sig.returns.as_slice(), &[AbiLocation::Fp { index: 0, width: RegWidth::Bits128 }]);
            assert_eq!(sig.stack_bytes, 32);
            assert!(disjoint(&sig.params));
            let original = sig.params[2];
            sig.params[2] = sig.params[1];
            assert!(!disjoint(&sig.params));
            sig.params[2] = original;
            sig.params[12] = AbiLocation::Stack { offset: 20, bytes: 16 };
            assert!(!disjoint(&sig.params));
        }
    }

    #[test]
    fn half_selection_and_software_round_trip() {
        assert_eq!(
            legalize_scalar_fp_op(Op::Fadd, Ty::F16, Ty::F16, None, true),
            ScalarFpLowering::Half(Fp16Lowering::Native(NativeFp16Op::FaddH)),
        );
        let ScalarFpLowering::Half(Fp16Lowering::WidenViaHelpers { input: Some(input), output: Some(output) }) =
            legalize_scalar_fp_op(Op::Fadd, Ty::F16, Ty::F16, None, false)
        else { panic!("half add needs two conversion helpers"); };
        assert_eq!(input.symbol(), "__extendhfsf2");
        assert_eq!(output.symbol(), "__truncsfhf2");
        assert_eq!(
            legalize_scalar_fp_op(Op::Fptrunc, Ty::F64, Ty::F16, None, false),
            ScalarFpLowering::HelperSequence(
                SoftFpHelper::Quad(SoftFloat::ExtendDfTf2),
                SoftFpHelper::Quad(SoftFloat::TruncTfHf2),
            ),
        );

        let alloc = alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F16)], &[Param::of(Ty::F16)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let half = b.param(Ty::F16);
        let single = b.convert(Op::Fpext, Flags::NONE, Ty::F32, half);
        let round_trip = b.convert(Op::Fptrunc, Flags::NONE, Ty::F16, single);
        b.ret(&[round_trip]);
        let func = crate::must_ok(b.finish_checked());
        let plan = with alloc = alloc { plan_soft_fp_function(&func.view(), FpAbiTarget::SysVAmd64, false) };
        let plan = LinearGuard::new(plan, |plan| plan.drop_with(alloc));
        assert_eq!(plan.required_symbols.as_slice(), &["__extendhfsf2", "__truncsfhf2"]);
        for bits in [0x3c00, 0x0001, 0x03ff, 0, 0x8000, 0x7c00, 0xfc00, 0x7e01] {
            let Outcome::Returned(values) = crate::must_ok(run_in(func.view(), &[Val::Int(bits)], 32, alloc))
                else { panic!("half conversion failed"); };
            let [Val::Int(got)] = values.as_slice() else { panic!("expected half bits"); };
            if bits == 0x7e01 {
                assert_eq!(got & 0x7c00, 0x7c00);
                assert_ne!(got & 0x03ff, 0);
            } else {
                assert_eq!(*got, bits);
            }
        }
    }

    #[test]
    fn single_to_half_rounds_ties_and_overflow() {
        let alloc = alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F32)], &[Param::of(Ty::F16)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let single = b.param(Ty::F32);
        let half = b.convert(Op::Fptrunc, Flags::NONE, Ty::F16, single);
        b.ret(&[half]);
        let func = crate::must_ok(b.finish_checked());
        for (single, half) in [
            (0x3300_0000, 0x0000), // Halfway to the smallest subnormal.
            (0x3300_0001, 0x0001),
            (0x387f_e000, 0x0400), // Halfway between the largest subnormal and smallest normal.
            (0x3f80_1000, 0x3c00), // The even result is below the midpoint.
            (0x3f80_3000, 0x3c02), // The even result is above the midpoint.
            (0x477f_efff, 0x7bff),
            (0x477f_f000, 0x7c00), // Overflow threshold.
            (0xc77f_f000, 0xfc00),
        ] {
            let Outcome::Returned(values) = crate::must_ok(run_in(func.view(), &[Val::Int(single)], 32, alloc))
                else { panic!("expected half conversion result"); };
            assert_eq!(values.as_slice(), &[Val::Int(half)], "single bits {single:#x}");
        }
    }

    #[test]
    fn quad_helpers_predicates_and_sign_bits() {
        for (op, symbol) in [
            (Op::Fadd, "__addtf3"), (Op::Fsub, "__subtf3"),
            (Op::Fmul, "__multf3"), (Op::Fdiv, "__divtf3"),
        ] {
            let ScalarFpLowering::HelperCall(helper) = legalize_scalar_fp_op(op, Ty::F128, Ty::F128, None, false)
                else { panic!("quad arithmetic needs a helper"); };
            assert_eq!(helper.symbol(), symbol);
            let heap = alloc();
            let Some(sig) = (with alloc = heap { helper.classify(FpAbiTarget::SysVAmd64) })
                else { panic!("expected a quad helper signature") };
            let sig = LinearGuard::new(sig, |sig| sig.drop_with(heap));
            assert_eq!(sig.params.as_slice(), &[
                AbiLocation::Fp { index: 0, width: RegWidth::Bits128 },
                AbiLocation::Fp { index: 1, width: RegWidth::Bits128 },
            ]);
        }
        for (cond, symbol, mask) in [
            (FloatCond::Oeq, "__eqtf2", [false, true, false]),
            (FloatCond::Une, "__eqtf2", [true, false, true]),
            (FloatCond::Olt, "__lttf2", [true, false, false]),
            (FloatCond::Ole, "__letf2", [true, true, false]),
            (FloatCond::Ogt, "__gttf2", [false, false, true]),
            (FloatCond::Oge, "__getf2", [false, true, true]),
            (FloatCond::Uno, "__unordtf2", [true, false, true]),
        ] {
            let ScalarFpLowering::Compare { first, and_or_second: None } =
                legalize_scalar_fp_op(Op::Fcmp, Ty::F128, Ty::I1, Some(cond), false)
            else { panic!("expected single comparison helper"); };
            assert_eq!(first.helper.symbol(), symbol);
            assert_eq!(first.helper.signature(FpAbiTarget::Aapcs64 { apple: false }).1, Ty::I32);
            assert_eq!(first.helper.signature(FpAbiTarget::SysVAmd64).1, Ty::I32);
            assert_eq!([-1, 0, 1].map(|result| first.accepts(result)), mask);
            assert_eq!(first.accepts(i64::from(u32::MAX)), mask[0]);
        }
        let payload = 0x7fff_8000_0000_0000_1234_5678_9abc_def0;
        let negative = payload | (1 << 127);
        assert_eq!(QuadSign::Negate.apply(payload, 0), negative);
        assert_eq!(QuadSign::Absolute.apply(negative, 0), payload);
        assert_eq!(QuadSign::Copy.apply(payload, negative), negative);
    }
}
