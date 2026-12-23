//! LIR's integer arithmetic: what every integer operation without flags gives, by the crate's
//! "Semantics" (a shift masks its amount, division by zero and `sdiv` of `MIN` by -1 trap, a
//! conversion truncates or extends). The one home of it: the reference evaluator
//! ([`crate::eval`], in tests) runs these, and the simplify stage's folding
//! ([`crate::simplify`], in a build) calls the same functions, so a folded constant is by
//! construction what the evaluator gives for every operation and width.
//!
//! Moved out of `eval.rs` unchanged (rule 30: one concept, one home): the evaluator is built
//! only in tests and under its feature, and folding runs in every build.
//!
//! Values are `u128`s holding a `width`-bit integer, the bits above the width zero.

use crate::{FloatCond, IntCond, Op, Ty};

#[path = "eval/float.rs"]
pub(crate) mod float;

// Add the rounding bit after division so even the maximum numerator fits.
pub(crate) const fn ceil_div_u32(n: u32, d: u32) -> u32 {
    n / d + if n % d != 0 { 1 } else { 0 }
}

pub(crate) const fn ceil_div_usize(n: usize, d: usize) -> usize {
    n / d + if n % d != 0 { 1 } else { 0 }
}

enum IntBinary {
    Add,
    Sub,
    Mul,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
    Rotl,
    Rotr,
    Umulhi,
    Smulhi,
    UaddSat,
    SaddSat,
    UsubSat,
    SsubSat,
    Umin,
    Umax,
    Smin,
    Smax,
}

enum IntUnary {
    Neg,
    Not,
    Clz,
    Ctz,
    Popcnt,
    Bswap,
    Bitrev,
}

enum IntOverflow {
    UaddOverflow,
    SaddOverflow,
    UsubOverflow,
    SsubOverflow,
    UmulOverflow,
    SmulOverflow,
}

enum IntConvert {
    Sext,
    Zext,
    Trunc,
}

enum Arithmetic {
    Binary(IntBinary),
    Unary(IntUnary),
    Overflow(IntOverflow),
    Convert(IntConvert),
    Float(FloatOp),
    Other,
}

// Keep one exhaustive dispatch for all arithmetic evaluators.
const fn classify(op: Op) -> Arithmetic {
    match op {
        Op::Add => Arithmetic::Binary(IntBinary::Add),
        Op::Sub => Arithmetic::Binary(IntBinary::Sub),
        Op::Mul => Arithmetic::Binary(IntBinary::Mul),
        Op::Udiv => Arithmetic::Binary(IntBinary::Udiv),
        Op::Sdiv => Arithmetic::Binary(IntBinary::Sdiv),
        Op::Urem => Arithmetic::Binary(IntBinary::Urem),
        Op::Srem => Arithmetic::Binary(IntBinary::Srem),
        Op::And => Arithmetic::Binary(IntBinary::And),
        Op::Or => Arithmetic::Binary(IntBinary::Or),
        Op::Xor => Arithmetic::Binary(IntBinary::Xor),
        Op::Shl => Arithmetic::Binary(IntBinary::Shl),
        Op::Lshr => Arithmetic::Binary(IntBinary::Lshr),
        Op::Ashr => Arithmetic::Binary(IntBinary::Ashr),
        Op::Rotl => Arithmetic::Binary(IntBinary::Rotl),
        Op::Rotr => Arithmetic::Binary(IntBinary::Rotr),
        Op::Umulhi => Arithmetic::Binary(IntBinary::Umulhi),
        Op::Smulhi => Arithmetic::Binary(IntBinary::Smulhi),
        Op::UaddSat => Arithmetic::Binary(IntBinary::UaddSat),
        Op::SaddSat => Arithmetic::Binary(IntBinary::SaddSat),
        Op::UsubSat => Arithmetic::Binary(IntBinary::UsubSat),
        Op::SsubSat => Arithmetic::Binary(IntBinary::SsubSat),
        Op::Umin => Arithmetic::Binary(IntBinary::Umin),
        Op::Umax => Arithmetic::Binary(IntBinary::Umax),
        Op::Smin => Arithmetic::Binary(IntBinary::Smin),
        Op::Smax => Arithmetic::Binary(IntBinary::Smax),
        Op::Neg => Arithmetic::Unary(IntUnary::Neg),
        Op::Not => Arithmetic::Unary(IntUnary::Not),
        Op::Clz => Arithmetic::Unary(IntUnary::Clz),
        Op::Ctz => Arithmetic::Unary(IntUnary::Ctz),
        Op::Popcnt => Arithmetic::Unary(IntUnary::Popcnt),
        Op::Bswap => Arithmetic::Unary(IntUnary::Bswap),
        Op::Bitrev => Arithmetic::Unary(IntUnary::Bitrev),
        Op::UaddOverflow => Arithmetic::Overflow(IntOverflow::UaddOverflow),
        Op::SaddOverflow => Arithmetic::Overflow(IntOverflow::SaddOverflow),
        Op::UsubOverflow => Arithmetic::Overflow(IntOverflow::UsubOverflow),
        Op::SsubOverflow => Arithmetic::Overflow(IntOverflow::SsubOverflow),
        Op::UmulOverflow => Arithmetic::Overflow(IntOverflow::UmulOverflow),
        Op::SmulOverflow => Arithmetic::Overflow(IntOverflow::SmulOverflow),
        Op::Sext => Arithmetic::Convert(IntConvert::Sext),
        Op::Zext => Arithmetic::Convert(IntConvert::Zext),
        Op::Trunc => Arithmetic::Convert(IntConvert::Trunc),
        Op::Fconst => Arithmetic::Float(FloatOp::Fconst),
        Op::FconstWide => Arithmetic::Float(FloatOp::FconstWide),
        Op::Fadd => Arithmetic::Float(FloatOp::Binary(FloatBinary::Fadd)),
        Op::Fsub => Arithmetic::Float(FloatOp::Binary(FloatBinary::Fsub)),
        Op::Fmul => Arithmetic::Float(FloatOp::Binary(FloatBinary::Fmul)),
        Op::Fdiv => Arithmetic::Float(FloatOp::Binary(FloatBinary::Fdiv)),
        Op::Frem => Arithmetic::Float(FloatOp::Binary(FloatBinary::Frem)),
        Op::FminNum => Arithmetic::Float(FloatOp::Binary(FloatBinary::FminNum)),
        Op::FmaxNum => Arithmetic::Float(FloatOp::Binary(FloatBinary::FmaxNum)),
        Op::Fminimum => Arithmetic::Float(FloatOp::Binary(FloatBinary::Fminimum)),
        Op::Fmaximum => Arithmetic::Float(FloatOp::Binary(FloatBinary::Fmaximum)),
        Op::Fcopysign => Arithmetic::Float(FloatOp::Binary(FloatBinary::Fcopysign)),
        Op::Fneg => Arithmetic::Float(FloatOp::Unary(FloatUnary::Fneg)),
        Op::Fabs => Arithmetic::Float(FloatOp::Unary(FloatUnary::Fabs)),
        Op::Sqrt => Arithmetic::Float(FloatOp::Unary(FloatUnary::Sqrt)),
        Op::Floor => Arithmetic::Float(FloatOp::Unary(FloatUnary::Floor)),
        Op::Ceil => Arithmetic::Float(FloatOp::Unary(FloatUnary::Ceil)),
        Op::Ftrunc => Arithmetic::Float(FloatOp::Unary(FloatUnary::Ftrunc)),
        Op::Nearest => Arithmetic::Float(FloatOp::Unary(FloatUnary::Nearest)),
        Op::Fround => Arithmetic::Float(FloatOp::Unary(FloatUnary::Fround)),
        Op::Fma => Arithmetic::Float(FloatOp::Fma),
        Op::Fmuladd => Arithmetic::Float(FloatOp::Fmuladd),
        Op::Fcmp => Arithmetic::Float(FloatOp::Fcmp),
        Op::Fpext => Arithmetic::Float(FloatOp::Fpext),
        Op::Fptrunc => Arithmetic::Float(FloatOp::Fptrunc),
        Op::FptoUi => Arithmetic::Float(FloatOp::FptoUi),
        Op::FptoSi => Arithmetic::Float(FloatOp::FptoSi),
        Op::UitoFp => Arithmetic::Float(FloatOp::UitoFp),
        Op::SitoFp => Arithmetic::Float(FloatOp::SitoFp),
        Op::Bitcast => Arithmetic::Float(FloatOp::Bitcast),
        Op::Param | Op::Iconst | Op::IconstWide | Op::Vconst
        | Op::Null | Op::Uninit | Op::Icmp | Op::Select
        | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed
        | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr
        | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove
        | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
        | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle
        | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr
        | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax
        | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask
        | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call
        | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress
        | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return
        | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect
        | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled
        | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard
        | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave
        | Op::StackRestore => Arithmetic::Other,
    }
}

/// Why a run stopped by a trap.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Trap {
    /// `trap` with its code.
    Code(u32),
    /// A division or remainder by zero.
    DivByZero,
    /// `sdiv` of the type's minimum by -1.
    DivOverflow,
}

pub(crate) const fn mask(width: u32) -> u128 {
    match width {
        128.. => u128::MAX,
        width => (1u128 << width) - 1,
    }
}

pub(crate) const fn sext(value: u128, width: u32) -> i128 {
    if width == 0 {
        return 0;
    }
    if width >= 128 {
        return i128::from_ne_bytes(value.to_ne_bytes());
    }
    let shift = 128 - width;
    i128::from_ne_bytes((value << shift).to_ne_bytes()) >> shift
}

/// Preserve the two's-complement bit pattern before masking to the result width.
const fn signed_bits(value: i128) -> u128 {
    u128::from_ne_bytes(value.to_ne_bytes())
}

const fn smin(width: u32) -> i128 {
    match width {
        128.. => i128::MIN,
        width => -(1i128 << (width - 1)),
    }
}

const fn smax(width: u32) -> i128 {
    match width {
        128.. => i128::MAX,
        width => (1i128 << (width - 1)) - 1,
    }
}

/// The 256-bit product of `a` and `b`: its high and low halves.
pub(crate) const fn wide_mul(a: u128, b: u128) -> (u128, u128) {
    let (a1, a0) = (a >> 64, a & mask(64));
    let (b1, b0) = (b >> 64, b & mask(64));
    let (p00, p01, p10, p11) = (a0 * b0, a0 * b1, a1 * b0, a1 * b1);
    let mid = (p00 >> 64) + (p01 & mask(64)) + (p10 & mask(64));
    let low = (p00 & mask(64)) | (mid << 64);
    let high = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    (high, low)
}

/// The high half of the `2 * width`-bit product.
fn mulhi(a: u128, b: u128, width: u32, signed: bool) -> u128 {
    if width <= 64 {
        let product = match signed {
            true => signed_bits((sext(a, width) * sext(b, width)) >> width),
            false => (a * b) >> width,
        };
        return product & mask(width);
    }
    // Bits [width, 2 * width) straddle the halves of the full product for widths 65..128.
    let (hi, lo) = wide_mul(a, b);
    let mut high = if width == 128 { hi } else { (hi << (128 - width)) | (lo >> width) };
    if signed {
        // Each negative operand represents its unsigned value minus 2^width.
        // The cross term at 2^(2 * width) disappears under the final mask.
        let sign = 1u128 << (width - 1);
        if a & sign != 0 {
            high = high.wrapping_sub(b);
        }
        if b & sign != 0 {
            high = high.wrapping_sub(a);
        }
    }
    high & mask(width)
}

/// A trap carries its reason. `Err(None)` rejects a malformed opcode or width.
pub(crate) fn binary(op: Op, a: u128, b: u128, width: u32) -> Result<u128, Option<Trap>> {
    if !(1..=128).contains(&width) {
        return Err(None);
    }
    let Arithmetic::Binary(op) = classify(op) else { return Err(None) };
    let m = mask(width);
    let (a, b) = (a & m, b & m);
    let (sa, sb) = (sext(a, width), sext(b, width));
    let clamp = |value: i128| signed_bits(value.clamp(smin(width), smax(width))) & m;
    let amount = low_u32(b % u128::from(width));
    Ok(match op {
        IntBinary::Add => a.wrapping_add(b) & m,
        IntBinary::Sub => a.wrapping_sub(b) & m,
        IntBinary::Mul => a.wrapping_mul(b) & m,
        IntBinary::Udiv | IntBinary::Urem | IntBinary::Sdiv | IntBinary::Srem if b == 0 => return Err(Some(Trap::DivByZero)),
        IntBinary::Udiv => a / b,
        IntBinary::Urem => a % b,
        IntBinary::Sdiv if sa == smin(width) && sb == -1 => return Err(Some(Trap::DivOverflow)),
        IntBinary::Sdiv => signed_bits(sa.wrapping_div(sb)) & m,
        // `MIN % -1` is 0, as Cranelift's `srem` gives.
        IntBinary::Srem => signed_bits(sa.wrapping_rem(sb)) & m,
        IntBinary::And => a & b,
        IntBinary::Or => a | b,
        IntBinary::Xor => a ^ b,
        IntBinary::Shl => (a << amount) & m,
        IntBinary::Lshr => a >> amount,
        IntBinary::Ashr => signed_bits(sa >> amount) & m,
        IntBinary::Rotl | IntBinary::Rotr if amount == 0 => a,
        IntBinary::Rotl => ((a << amount) | (a >> (width - amount))) & m,
        IntBinary::Rotr => ((a >> amount) | (a << (width - amount))) & m,
        IntBinary::Umulhi => mulhi(a, b, width, false),
        IntBinary::Smulhi => mulhi(a, b, width, true),
        IntBinary::Umin => a.min(b),
        IntBinary::Umax => a.max(b),
        IntBinary::Smin => signed_bits(sa.min(sb)) & m,
        IntBinary::Smax => signed_bits(sa.max(sb)) & m,
        IntBinary::UaddSat => a.saturating_add(b).min(m),
        IntBinary::UsubSat => a.saturating_sub(b),
        IntBinary::SaddSat if width == 128 => signed_bits(sa.saturating_add(sb)),
        IntBinary::SsubSat if width == 128 => signed_bits(sa.saturating_sub(sb)),
        IntBinary::SaddSat => clamp(sa + sb),
        IntBinary::SsubSat => clamp(sa - sb),
    })
}

/// An overflow operation's value and whether it overflowed.
pub(crate) fn overflow(op: Op, a: u128, b: u128, width: u32) -> Option<(u128, bool)> {
    if !(1..=128).contains(&width) {
        return None;
    }
    let Arithmetic::Overflow(op) = classify(op) else { return None };
    let m = mask(width);
    let (a, b) = (a & m, b & m);
    let (sa, sb) = (sext(a, width), sext(b, width));
    let signed = |exact: Option<i128>| match exact {
        Some(it) => it < smin(width) || it > smax(width),
        None => true,
    };
    Some(match op {
        IntOverflow::UaddOverflow => {
            let (sum, carry) = a.overflowing_add(b);
            (sum & m, carry || sum > m)
        }
        IntOverflow::UsubOverflow => (a.wrapping_sub(b) & m, a < b),
        IntOverflow::UmulOverflow => match a.checked_mul(b) {
            Some(product) => (product & m, product > m),
            None => (a.wrapping_mul(b) & m, true),
        },
        IntOverflow::SaddOverflow => (a.wrapping_add(b) & m, signed(sa.checked_add(sb))),
        IntOverflow::SsubOverflow => (a.wrapping_sub(b) & m, signed(sa.checked_sub(sb))),
        IntOverflow::SmulOverflow => (a.wrapping_mul(b) & m, signed(sa.checked_mul(sb))),
    })
}

pub(crate) fn unary(op: Op, a: u128, width: u32) -> Option<u128> {
    if !(1..=128).contains(&width) {
        return None;
    }
    let Arithmetic::Unary(op) = classify(op) else { return None };
    let m = mask(width);
    let a = a & m;
    let spare = 128 - width;
    Some(match op {
        IntUnary::Neg => a.wrapping_neg() & m,
        IntUnary::Not => !a & m,
        IntUnary::Clz => u128::from(a.leading_zeros() - spare),
        IntUnary::Ctz if a == 0 => u128::from(width),
        IntUnary::Ctz => u128::from(a.trailing_zeros()),
        IntUnary::Popcnt => u128::from(a.count_ones()),
        IntUnary::Bswap if width < 16 => a,
        IntUnary::Bswap => a.swap_bytes() >> spare,
        IntUnary::Bitrev => a.reverse_bits() >> spare,
    })
}

pub(crate) fn compare(cond: IntCond, a: u128, b: u128, width: u32) -> bool {
    let (sa, sb) = (sext(a, width), sext(b, width));
    match cond {
        IntCond::Eq => a == b,
        IntCond::Ne => a != b,
        IntCond::Ult => a < b,
        IntCond::Ule => a <= b,
        IntCond::Ugt => a > b,
        IntCond::Uge => a >= b,
        IntCond::Slt => sa < sb,
        IntCond::Sle => sa <= sb,
        IntCond::Sgt => sa > sb,
        IntCond::Sge => sa >= sb,
    }
}

/// `zext`, `sext` or `trunc` of `a`, `from` bits wide, to `to` bits.
pub(crate) fn convert(op: Op, a: u128, from: u32, to: u32) -> Option<u128> {
    if !(1..=128).contains(&from) || !(1..=128).contains(&to) {
        return None;
    }
    let Arithmetic::Convert(op) = classify(op) else { return None };
    Some(match op {
        IntConvert::Sext => signed_bits(sext(a, from)) & mask(to),
        IntConvert::Zext | IntConvert::Trunc => a & mask(to),
    })
}

/// The value of `iconst` with the word `word`, of a `width`-bit type: of at most 32 bits, its
/// bits; wider, the word sign-extended (`Op::Iconst`'s rule).
pub(crate) fn iconst_value(word: u32, width: u32) -> u128 {
    let value = match width {
        ..=32 => u128::from(word),
        33.. => signed_bits(i128::from(i32::from_ne_bytes(word.to_ne_bytes()))),
    };
    value & mask(width)
}

/// The value of `iconst_wide` with the little-endian words `words`, of a `width`-bit type.
pub(crate) fn wide_value(words: &[u32], width: u32) -> u128 {
    let mut value = 0u128;
    for &word in words.iter().rev() {
        value = (value << 32) | u128::from(word);
    }
    value & mask(width)
}

#[inline]
pub(crate) fn low_u32(v: u128) -> u32 {
    let [a, b, c, d, ..] = v.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

#[inline]
pub(crate) fn fold_float_unary(op: Op, ty: Ty, bits: u128) -> Option<u128> {
    // The e-graph can only materialize binary32 and binary64 constants.
    if !matches!(ty, Ty::F32 | Ty::F64) || !matches!(op, Op::Fneg | Op::Fabs) {
        return None;
    }
    let Ok(value) = float::float_unary(op, ty, bits) else { return None };
    Some(value)
}

/// Use the evaluator's arithmetic, leaving target-dependent NaN payloads and
/// zero ties to the backend. Copying a sign is exact even on signaling NaNs.
#[inline]
pub(crate) fn fold_float_binary(op: Op, ty: Ty, a: u128, b: u128) -> Option<u128> {
    if !matches!(ty, Ty::F32 | Ty::F64) || op == Op::Frem {
        return None;
    }
    let format = float::Format::of(ty)?;
    if op != Op::Fcopysign && (format.is_nan(a) || format.is_nan(b)) {
        return None;
    }
    if matches!(op, Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum)
        && (a | b) & mask(ty.bits(64) - 1) == 0
    {
        return None;
    }
    let Ok(value) = float::float_bin(op, ty, a, b) else { return None };
    (op == Op::Fcopysign || !format.is_nan(value)).then_some(value)
}

/// All predicates use the same unordered and signed-zero rules as execution.
#[inline]
pub(crate) fn fold_float_cmp(cond: FloatCond, ty: Ty, a: u128, b: u128) -> Option<bool> {
    let Ok(value) = float::float_cmp(cond, ty, a, b) else { return None };
    Some(value)
}

/// Fold flag-free scalar conversions. Float casts producing a NaN are left
/// to the backend because its choice of payload may be observable.
#[inline]
pub(crate) fn fold_float_convert(
    op: Op,
    from_ty: Ty,
    to_ty: Ty,
    ptr_bits: u32,
    bits: u128,
) -> Option<u128> {
    if !from_ty.is_scalar() || !to_ty.is_scalar() {
        return None;
    }
    let from = from_ty.bits(ptr_bits);
    let to = to_ty.bits(ptr_bits);
    let bits = bits & mask(from);
    match float_op(op)? {
        FloatOp::UitoFp | FloatOp::SitoFp => {
            if !from_ty.is_int() {
                return None;
            }
            let Ok(value) = float::int_to_float(op, bits, from, to_ty) else { return None };
            Some(value)
        }
        FloatOp::Fpext | FloatOp::Fptrunc => {
            if (op == Op::Fpext && from >= to) || (op == Op::Fptrunc && from <= to)
                || float::Format::of(from_ty)?.is_nan(bits)
            {
                return None;
            }
            let Ok(value) = float::float_convert(op, from_ty, to_ty, bits) else { return None };
            Some(value)
        }
        FloatOp::FptoUi | FloatOp::FptoSi => {
            if !to_ty.is_int() {
                return None;
            }
            let Ok((value, _)) = float::float_to_int(op, from_ty, bits, to) else { return None };
            Some(value)
        }
        FloatOp::Bitcast => {
            let numeric = |ty: Ty| ty.is_int() || ty.is_float();
            (numeric(from_ty) && numeric(to_ty) && from == to).then_some(bits)
        }
        FloatOp::Unary(_) | FloatOp::Binary(_) | FloatOp::Fma | FloatOp::Fmuladd
        | FloatOp::Fcmp | FloatOp::Fconst | FloatOp::FconstWide => None,
    }
}

#[cfg(test)]
mod float_fold_tests {
    use super::{FloatCond, Op, Ty, fold_float_binary, fold_float_cmp, fold_float_convert, mask};

    #[test]
    fn preserve_nan_payloads_and_leave_zero_ties_to_the_target() {
        let snan = 0x7f80_0001;
        let sign = 1 << 31;
        assert_eq!(fold_float_binary(Op::Fcopysign, Ty::F32, snan, sign), Some(snan | sign));
        assert_eq!(fold_float_binary(Op::Fminimum, Ty::F32, snan, 0), None);
        assert_eq!(fold_float_binary(Op::Fdiv, Ty::F32, 0, 0), None);
        assert_eq!(fold_float_binary(Op::FmaxNum, Ty::F32, sign, 0), None);
        assert_eq!(fold_float_convert(Op::Fpext, Ty::F32, Ty::F64, 64, snan), None);
        assert_eq!(fold_float_cmp(FloatCond::Uno, Ty::F16, 0x7c01, 0), Some(true));
    }

    #[test]
    fn casts_round_once_and_saturate_at_the_destination_width() {
        // 1 + 2^-11 + 2^-112 is just above a binary16 midpoint.
        let above = (0x3fffu128 << 112) | (1 << 101) | 1;
        assert_eq!(fold_float_convert(Op::Fptrunc, Ty::F128, Ty::F16, 64, above), Some(0x3c01));
        let two63 = 0x43e0_0000_0000_0000;
        assert_eq!(fold_float_convert(Op::FptoSi, Ty::F64, Ty::I64, 64, two63), Some(mask(63)));
        assert_eq!(fold_float_convert(Op::FptoUi, Ty::F16, Ty::I8, 64, 0x7c00), Some(255));
        assert_eq!(fold_float_convert(Op::SitoFp, Ty::I1, Ty::F16, 64, 1), Some(0xbc00));
    }
}

/// The scalar operations shared by float folding, legalization and evaluation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FloatOp {
    Fconst,
    FconstWide,
    Binary(FloatBinary),
    Unary(FloatUnary),
    Fma,
    Fmuladd,
    Fcmp,
    Fpext,
    Fptrunc,
    FptoUi,
    FptoSi,
    UitoFp,
    SitoFp,
    Bitcast,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FloatBinary {
    Fadd,
    Fsub,
    Fmul,
    Fdiv,
    Frem,
    FminNum,
    FmaxNum,
    Fminimum,
    Fmaximum,
    Fcopysign,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FloatUnary {
    Fneg,
    Fabs,
    Sqrt,
    Floor,
    Ceil,
    Ftrunc,
    Nearest,
    Fround,
}

pub(crate) const fn float_op(op: Op) -> Option<FloatOp> {
    match classify(op) {
        Arithmetic::Float(float) => Some(float),
        Arithmetic::Binary(_) | Arithmetic::Unary(_) | Arithmetic::Overflow(_)
        | Arithmetic::Convert(_) | Arithmetic::Other => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{Op, Trap, binary, mask};

    #[test]
    fn high_products_at_every_width() {
        for width in 1..=128 {
            let max = mask(width);
            let min = 1u128 << (width - 1);
            // (2^width - 1)^2 has high half 2^width - 2. Signed, this is (-1)^2.
            assert_eq!(binary(Op::Umulhi, max, max, width), Ok(max - 1));
            assert_eq!(binary(Op::Smulhi, max, max, width), Ok(0));
            assert_eq!(binary(Op::Smulhi, min, min, width), Ok(min >> 1));
            if width > 1 {
                let positive = min - 1;
                let negative_quarter = min | (min >> 1);
                assert_eq!(binary(Op::Smulhi, positive, positive, width), Ok(positive >> 1));
                assert_eq!(binary(Op::Smulhi, min, positive, width), Ok(negative_quarter));
                assert_eq!(binary(Op::Smulhi, positive, min, width), Ok(negative_quarter));
            }
        }
    }

    #[test]
    fn division_traps_and_full_width_shifts() {
        for width in 1..=128 {
            let min = 1u128 << (width - 1);
            let minus_one = mask(width);
            assert_eq!(binary(Op::Sdiv, min, minus_one, width), Err(Some(Trap::DivOverflow)));
            assert_eq!(binary(Op::Srem, min, minus_one, width), Ok(0));
            for op in [Op::Udiv, Op::Urem, Op::Sdiv, Op::Srem] {
                assert_eq!(binary(op, min, 0, width), Err(Some(Trap::DivByZero)));
            }
            for op in [Op::Shl, Op::Lshr, Op::Ashr, Op::Rotl, Op::Rotr] {
                assert_eq!(binary(op, min, u128::from(width), width), Ok(min));
            }
        }
    }
}
