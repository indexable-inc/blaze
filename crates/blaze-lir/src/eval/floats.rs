//! Floats in the reference evaluator: `f32` and `f64` values, their arithmetic, comparisons and
//! conversions, by IEEE 754 through the host's own `f32` and `f64` operations, each of which
//! Rust defines exactly (correctly rounded, or exact) on every host. A float is held as its bits
//! in `Val::Int`, so it is stored, loaded, passed and returned as any scalar is. `f16` and `f128`
//! constants, loads, stores and bitcasts are modeled here; their two-operand arithmetic, `fcmp`
//! and conversions between float types by soft IEEE (eval/float.rs); their other operations are
//! refused by name.
//!
//! The one place the evaluator and machine code may differ is a NaN's payload and sign: IEEE
//! 754 and Rust leave which NaN an operation gives open (only that it is a NaN), and the host's
//! instruction picks one. So a harness compares results by [`agree`], which takes any two NaNs
//! of a float type as equal; a program that looks at a NaN's bits (a `bitcast`, or a store then
//! an integer load) is where the two may still differ, and a harness must not judge by those
//! bits. Two operations whose result LIR leaves open besides are refused by name rather than
//! answered: `fmin_num`/`fmax_num` of +0 and -0, and an `fmuladd` whose fused and unfused results
//! differ.

use core::{
    alloc::Allocator,
    ops::{Add, Div, Mul, Rem, Sub},
};

use super::{
    EvalError, Run, Val,
    float::{float_bin, float_cmp, float_convert, placed},
};
use crate::{
    FloatCond, Op, Ty, Value,
    arith::{FloatBinary, FloatOp, FloatUnary, HostFloat, float_op, host_format, mask, sext},
};

/// What the evaluator asks of a host float type.
trait Float:
    Copy + PartialOrd + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Div<Output = Self> + Rem<Output = Self>
{
    const BITS: u32;
    fn of(bits: u128) -> Self;
    fn bits(self) -> u128;
    fn nan(self) -> bool;
    fn root(self) -> Self;
    fn down(self) -> Self;
    fn up(self) -> Self;
    fn toward_zero(self) -> Self;
    fn ties_even(self) -> Self;
    fn ties_away(self) -> Self;
    fn fused(self, b: Self, c: Self) -> Self;
    fn of_u128(value: u128) -> Self;
    fn of_i128(value: i128) -> Self;
    /// Rust's `as`: saturating, NaN to 0.
    fn to_u128(self) -> u128;
    fn to_i128(self) -> i128;
}

macro_rules! float {
    ($t:ty, $bits:ty, $of_u128:path, $of_i128:path) => {
        impl Float for $t {
            const BITS: u32 = <$bits>::BITS;
            fn of(bits: u128) -> $t {
                <$t>::from_bits(bits as $bits)
            }
            fn bits(self) -> u128 {
                u128::from(<$t>::to_bits(self))
            }
            fn nan(self) -> bool {
                <$t>::is_nan(self)
            }
            fn root(self) -> $t {
                <$t>::sqrt(self)
            }
            fn down(self) -> $t {
                <$t>::floor(self)
            }
            fn up(self) -> $t {
                <$t>::ceil(self)
            }
            fn toward_zero(self) -> $t {
                <$t>::trunc(self)
            }
            fn ties_even(self) -> $t {
                <$t>::round_ties_even(self)
            }
            fn ties_away(self) -> $t {
                <$t>::round(self)
            }
            fn fused(self, b: $t, c: $t) -> $t {
                <$t>::mul_add(self, b, c)
            }
            fn of_u128(value: u128) -> $t {
                $of_u128(value)
            }
            fn of_i128(value: i128) -> $t {
                $of_i128(value)
            }
            fn to_u128(self) -> u128 {
                crate::arith::f64_to_u128_sat(self as f64)
            }
            fn to_i128(self) -> i128 {
                crate::arith::f64_to_i128_sat(self as f64)
            }
        }
    };
}

float!(f32, u32, crate::arith::u128_to_f32, crate::arith::i128_to_f32);
float!(f64, u64, crate::arith::u128_to_f64, crate::arith::i128_to_f64);

const NARROW: &str = "an f16 or f128 operation other than two-operand arithmetic, `fcmp` or a float conversion";

/// A two-operand float operation.
fn binary<F: Float>(op: FloatBinary, a: F, b: F) -> Result<F, &'static str> {
    let sign = 1u128 << (F::BITS - 1);
    Ok(match op {
        FloatBinary::Fadd => a + b,
        FloatBinary::Fsub => a - b,
        FloatBinary::Fmul => a * b,
        FloatBinary::Fdiv => a / b,
        // Rust's `%` on floats is C's `fmod`, as LLVM's `frem` is.
        FloatBinary::Frem => a % b,
        // "IEEE 754-2008 `minNum`: a NaN operand gives the other (`f32::min`)."
        FloatBinary::FminNum | FloatBinary::FmaxNum => {
            if a.nan() {
                return Ok(b);
            }
            if b.nan() {
                return Ok(a);
            }
            if a == b && a.bits() != b.bits() {
                return Err("an `fmin_num` or `fmax_num` of +0 and -0, whose result LIR leaves open");
            }
            if (a < b) == (op == FloatBinary::FminNum) { a } else { b }
        }
        // "IEEE 754-2019 `minimum`: a NaN operand gives NaN"; -0 is below +0.
        FloatBinary::Fminimum | FloatBinary::Fmaximum => {
            if a.nan() {
                return Ok(a);
            }
            if b.nan() {
                return Ok(b);
            }
            let min = op == FloatBinary::Fminimum;
            if a == b {
                let negative = a.bits() & sign != 0;
                return Ok(if negative == min { a } else { b });
            }
            if (a < b) == min { a } else { b }
        }
        FloatBinary::Fcopysign => F::of((a.bits() & !sign) | (b.bits() & sign)),
    })
}

/// A one-operand float operation: the sign operations on the bits, keeping a NaN's payload.
fn unary<F: Float>(op: FloatUnary, a: F) -> F {
    let sign = 1u128 << (F::BITS - 1);
    match op {
        FloatUnary::Fneg => F::of(a.bits() ^ sign),
        FloatUnary::Fabs => F::of(a.bits() & !sign),
        FloatUnary::Sqrt => a.root(),
        FloatUnary::Floor => a.down(),
        FloatUnary::Ceil => a.up(),
        FloatUnary::Ftrunc => a.toward_zero(),
        FloatUnary::Nearest => a.ties_even(),
        FloatUnary::Fround => a.ties_away(),
    }
}

/// `fma`, rounded once; `fmuladd`, fused or not, answered only where both agree.
fn ternary<F: Float>(must_fuse: bool, a: F, b: F, c: F) -> Result<F, &'static str> {
    let fused = a.fused(b, c);
    if must_fuse {
        return Ok(fused);
    }
    let apart = a * b + c;
    match fused.bits() == apart.bits() || (fused.nan() && apart.nan()) {
        true => Ok(fused),
        false => Err("an `fmuladd` whose fused and unfused results differ: LIR leaves which open"),
    }
}

/// `fcmp`: an ordered condition is false and an unordered one true when either is NaN.
fn fcmp<F: Float>(cond: FloatCond, a: F, b: F) -> bool {
    let uno = a.nan() || b.nan();
    match cond {
        FloatCond::False => false,
        FloatCond::Oeq => !uno && a == b,
        FloatCond::Ogt => !uno && a > b,
        FloatCond::Oge => !uno && a >= b,
        FloatCond::Olt => !uno && a < b,
        FloatCond::Ole => !uno && a <= b,
        FloatCond::One => !uno && a != b,
        FloatCond::Ord => !uno,
        FloatCond::Uno => uno,
        FloatCond::Ueq => uno || a == b,
        FloatCond::Ugt => uno || a > b,
        FloatCond::Uge => uno || a >= b,
        FloatCond::Ult => uno || a < b,
        FloatCond::Ule => uno || a <= b,
        FloatCond::Une => uno || a != b,
        FloatCond::True => true,
    }
}

/// `fptoui`/`fptosi` to `width` bits: "Saturates (Rust's `as`) ... NaN is 0."
fn to_int<F: Float>(unsigned: bool, a: F, width: u32) -> u128 {
    if unsigned {
        return a.to_u128().min(mask(width));
    }
    let max = (mask(width) >> 1) as i128;
    a.to_i128().clamp(-max - 1, max) as u128 & mask(width)
}

/// `uitofp`/`sitofp` of `a`, `from` bits wide: rounded to nearest, ties to even (Rust's `as`).
fn of_int<F: Float>(unsigned: bool, a: u128, from: u32) -> u128 {
    if unsigned { F::of_u128(a).bits() } else { F::of_i128(sext(a, from)).bits() }
}

/// Whether `other`'s value of type `ty` agrees with the evaluator's `reference`: equal, or
/// both NaNs of a scalar float type whatever their payloads and signs, or anything where the
/// evaluator holds `uninit` (whose bits LIR leaves open).
pub fn agree(ty: Ty, _ptr_bits: u32, reference: Val, other: Val) -> bool {
    if reference == other || reference == Val::Uninit {
        return true;
    }
    let (Val::Int(a), Val::Int(b)) = (reference, other) else { return false };
    if !ty.is_scalar() {
        return false;
    }
    let Some(format) = ty.elem().float_format() else { return false };
    let (exponent, fraction) = (format.exp_bits, format.frac_bits);
    let nan = |x: u128| (x >> fraction) & mask(exponent) == mask(exponent) && x & mask(fraction) != 0;
    nan(a) && nan(b)
}

impl<A: Allocator + Clone> Run<'_, A> {
    /// A scalar float operand: its bits and its type.
    fn floats(&self, inst: usize, op: Op, value: Value) -> Result<(u128, Ty), EvalError> {
        let ty = self.view.ty(value);
        if !ty.is_scalar() || ty.elem().float_format().is_none() {
            return Err(EvalError::Unsupported { inst, op, what: "an operand that is not a scalar float" });
        }
        match self.get(inst, value)? {
            Val::Int(bits) => Ok((bits, ty)),
            Val::Ptr { .. } | Val::Pair(..) | Val::Tuple { .. } | Val::Uninit => {
                Err(EvalError::Unsupported { inst, op, what: "a float operand that holds no float" })
            }
        }
    }

    /// Float instruction `inst`: its value.
    pub(super) fn float(&self, inst: usize, op: Op) -> Result<Val, EvalError> {
        let refuse = |what| EvalError::Unsupported { inst, op, what };
        let mut o = self.view.operands(inst);
        let ty = self.view.ty(Value(inst as u32));
        let ptr_bits = self.view.head.ptr_bits;
        if !ty.is_scalar() {
            return Err(refuse("a vector float operation"));
        }
        let kind = float_op(op).ok_or_else(|| refuse("this operation"))?;
        let bits = match kind {
            FloatOp::Fconst => u128::from(o.imm()) & mask(ty.bits(ptr_bits)),
            FloatOp::FconstWide => {
                let words = o.constant();
                words.iter().rev().fold(0u128, |it, &word| (it << 32) | u128::from(word)) & mask(ty.bits(ptr_bits))
            }
            FloatOp::Binary(bin) => {
                let ((a, from), (b, _)) = (self.floats(inst, op, o.value())?, self.floats(inst, op, o.value())?);
                match host_format(from) {
                    Some(HostFloat::F32) => binary(bin, f32::of(a), f32::of(b)).map(Float::bits).map_err(refuse),
                    Some(HostFloat::F64) => binary(bin, f64::of(a), f64::of(b)).map(Float::bits).map_err(refuse),
                    None => float_bin(op, ty, a, b).map_err(|error| placed(error, inst)),
                }?
            }
            FloatOp::Unary(un) => {
                let (a, from) = self.floats(inst, op, o.value())?;
                match host_format(from) {
                    Some(HostFloat::F32) => unary(un, f32::of(a)).bits(),
                    Some(HostFloat::F64) => unary(un, f64::of(a)).bits(),
                    None => return Err(refuse(NARROW)),
                }
            }
            FloatOp::Fma | FloatOp::Fmuladd => {
                let (a, from) = self.floats(inst, op, o.value())?;
                let ((b, _), (c, _)) = (self.floats(inst, op, o.value())?, self.floats(inst, op, o.value())?);
                let must_fuse = kind == FloatOp::Fma;
                match host_format(from) {
                    Some(HostFloat::F32) => ternary(must_fuse, f32::of(a), f32::of(b), f32::of(c)).map(Float::bits),
                    Some(HostFloat::F64) => ternary(must_fuse, f64::of(a), f64::of(b), f64::of(c)).map(Float::bits),
                    None => Err(NARROW),
                }
                .map_err(refuse)?
            }
            FloatOp::Fcmp => {
                let cond = o.float_cond();
                let ((a, from), (b, _)) = (self.floats(inst, op, o.value())?, self.floats(inst, op, o.value())?);
                let holds = match host_format(from) {
                    Some(HostFloat::F32) => fcmp(cond, f32::of(a), f32::of(b)),
                    Some(HostFloat::F64) => fcmp(cond, f64::of(a), f64::of(b)),
                    None => float_cmp(cond, from, a, b).map_err(|error| placed(error, inst))?,
                };
                u128::from(holds)
            }
            FloatOp::Fpext | FloatOp::Fptrunc => {
                let (a, from) = self.floats(inst, op, o.value())?;
                if kind == FloatOp::Fpext && from == Ty::F32 && ty == Ty::F64 {
                    (f32::of(a) as f64).bits()
                } else if kind == FloatOp::Fptrunc && from == Ty::F64 && ty == Ty::F32 {
                    (f64::of(a) as f32).bits()
                } else {
                    float_convert(op, from, ty, a).map_err(|error| placed(error, inst))?
                }
            }
            FloatOp::FptoUi | FloatOp::FptoSi => {
                let width = self.width(inst)?;
                let (a, from) = self.floats(inst, op, o.value())?;
                let unsigned = kind == FloatOp::FptoUi;
                match host_format(from) {
                    Some(HostFloat::F32) => to_int(unsigned, f32::of(a), width),
                    Some(HostFloat::F64) => to_int(unsigned, f64::of(a), width),
                    None => return Err(refuse(NARROW)),
                }
            }
            FloatOp::UitoFp | FloatOp::SitoFp => {
                let (a, from) = self.int(inst, o.value())?;
                let unsigned = kind == FloatOp::UitoFp;
                match host_format(ty) {
                    Some(HostFloat::F32) => of_int::<f32>(unsigned, a, from),
                    Some(HostFloat::F64) => of_int::<f64>(unsigned, a, from),
                    None => return Err(refuse(NARROW)),
                }
            }
            // "The same bits as another type of the same width: integers, floats and vectors,
            // never a pointer."
            FloatOp::Bitcast => {
                let from = o.value();
                if !self.view.ty(from).is_scalar() || self.view.ty(from).is_ptr() || ty.is_ptr() {
                    return Err(refuse("a bitcast of a vector or a pointer"));
                }
                match self.get(inst, from)? {
                    Val::Int(bits) => bits,
                    Val::Ptr { .. } | Val::Pair(..) | Val::Tuple { .. } | Val::Uninit => {
                        return Err(refuse("a bitcast of a value that holds no bits"));
                    }
                }
            }
        };
        Ok(Val::Int(bits))
    }
}
