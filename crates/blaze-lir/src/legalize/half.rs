//! `f16` widened (INTRINSICS.md 3.5): an operation is done in `f32` and its result truncated
//! back, where that is exact, and on the bits where it changes only the sign.
//!
//! Why widening is exact: `f16` has p = 11 significand bits and `f32` has q = 24 >= 2p + 2,
//! so for `+ - * /` and `sqrt` rounding the exact result to `f32` and then to `f16` equals
//! rounding it to `f16` once (Figueroa, "When is double rounding innocuous?", SIGNUM 1995).
//! `%`, min/max, and rounding to an integer give a result exactly representable in `f16`, so
//! the `f32` result is it. Every `f16` is exact in `f32` (`fpext`), and comparisons and
//! conversions to integers read the exact value. An integer converted to `f32` is exact below
//! 2^24, and from 2^24 up both routes give infinity in `f16` (whose largest finite value is
//! 65504 and whose overflow threshold is 65520), so the second rounding never differs.
//!
//! An `f16` fused multiply-add is refused: neither `f32` nor `f64` makes it exact, and the
//! routine set ([`super::SoftFloat`]) has none.

use super::{LegalizeError, Out, SoftFloat};
use crate::{
    Op, Ty,
    arith::{FloatBinary, FloatOp, FloatUnary, float_op},
    ty::FloatFormat,
};

pub(super) enum SignOp {
    Neg,
    Abs,
    CopySign(u32),
}

pub(super) enum SignWidth {
    Half,
    Quad,
}

impl Out<'_, '_, '_> {
    /// `op` touching `f16` (and not `f128`) done in `f32` or on its bits; `None` for an
    /// operation the tiers take on `f16` as it is (a move, `fpext` to `f32`, `fptrunc` from
    /// `f32`).
    pub(super) fn half(
        &mut self,
        inst: usize,
        op: Op,
        flags: u8,
        cond: u32,
        ty: Ty,
        src: Ty,
        args: &[u32],
    ) -> Result<Option<u32>, LegalizeError> {
        let Some(kind) = float_op(op) else { return Ok(None) };
        let missing = || LegalizeError::Refused { inst, op, what: "missing floating-point operand" };
        let first = || args.first().copied().ok_or_else(missing);
        let second = || args.get(1).copied().ok_or_else(missing);
        let value = match kind {
            FloatOp::Binary(
                FloatBinary::Fadd | FloatBinary::Fsub | FloatBinary::Fmul | FloatBinary::Fdiv
                | FloatBinary::Frem | FloatBinary::FminNum | FloatBinary::FmaxNum
                | FloatBinary::Fminimum | FloatBinary::Fmaximum,
            )
            | FloatOp::Unary(
                FloatUnary::Sqrt | FloatUnary::Floor | FloatUnary::Ceil | FloatUnary::Ftrunc
                | FloatUnary::Nearest | FloatUnary::Fround,
            ) => self.in_f32(op, flags, args),
            // "fused or not as the consumer finds faster" (op.rs, `Fmuladd`): not fused, each
            // step rounded to `f16` as the unfused form is.
            FloatOp::Fmuladd => {
                let product = self.in_f32(Op::Fmul, flags, args.get(..2).ok_or_else(missing)?);
                self.in_f32(Op::Fadd, flags, &[product, *args.get(2).ok_or_else(missing)?])
            }
            FloatOp::Fma => {
                return Err(self.refuse(inst, "an `f16` fused multiply-add (no exact widening and no routine)"));
            }
            FloatOp::Unary(FloatUnary::Fneg) => self.float_sign(SignWidth::Half, SignOp::Neg, first()?),
            FloatOp::Unary(FloatUnary::Fabs) => self.float_sign(SignWidth::Half, SignOp::Abs, first()?),
            FloatOp::Binary(FloatBinary::Fcopysign) => {
                self.float_sign(SignWidth::Half, SignOp::CopySign(second()?), first()?)
            }
            FloatOp::Fcmp => {
                let a = self.widen(first()?);
                let b = self.widen(second()?);
                self.emit(Op::Fcmp, flags, ty, cond, &[a, b])
            }
            FloatOp::FptoSi | FloatOp::FptoUi => {
                let a = self.widen(first()?);
                self.emit(op, flags, ty, 0, &[a])
            }
            FloatOp::SitoFp | FloatOp::UitoFp => {
                let wide = self.emit(op, flags, Ty::F32, 0, args);
                self.narrow(wide)
            }
            FloatOp::Fpext => match ty.elem().float_format() {
                Some(FloatFormat { bits: 32, .. }) => return Ok(None),
                Some(FloatFormat { bits: 64, .. }) => {
                    let wide = self.widen(first()?);
                    self.emit(Op::Fpext, flags, Ty::F64, 0, &[wide])
                }
                Some(_) | None => return Err(self.refuse(inst, "an `fpext` of `f16` to a type that is not a wider float")),
            },
            FloatOp::Fptrunc => match src.elem().float_format() {
                Some(FloatFormat { bits: 32, .. }) => return Ok(None),
                // Through `f128`, exact for every `f64`: one rounding, to `f16`. (Through `f32`
                // it would round twice, and `f32` is not wide enough for that to be
                // innocuous: 24 < 2 * 53 + 2.)
                Some(FloatFormat { bits: 64, .. }) => {
                    let quad = self.routine(inst, SoftFloat::ExtendDfTf2, args)?;
                    self.routine(inst, SoftFloat::TruncTfHf2, &[quad])?
                }
                Some(_) | None => return Err(self.refuse(inst, "an `fptrunc` to `f16` from a type that is not a wider float")),
            },
            FloatOp::Fconst | FloatOp::FconstWide | FloatOp::Bitcast => return Ok(None),
        };
        self.stats.widened = self.stats.widened.checked_add(1)
            .ok_or(LegalizeError::Full { table: "widened operations" })?;
        Ok(Some(value))
    }

    /// `fpext` of an `f16` to `f32`.
    fn widen(&mut self, a: u32) -> u32 {
        self.emit(Op::Fpext, 0, Ty::F32, 0, &[a])
    }

    /// `fptrunc` of an `f32` to `f16`.
    fn narrow(&mut self, a: u32) -> u32 {
        self.emit(Op::Fptrunc, 0, Ty::F16, 0, &[a])
    }

    /// `op` over `f16` operands, done in `f32`, truncated back.
    fn in_f32(&mut self, op: Op, flags: u8, args: &[u32]) -> u32 {
        let mut wide = [0u32; 3];
        let Some(wide) = wide.get_mut(..args.len()) else {
            self.bad_layout = Some("too many half-precision operands");
            return crate::func::NONE;
        };
        for (slot, &arg) in wide.iter_mut().zip(args) {
            *slot = self.widen(arg);
        }
        let result = self.emit(op, flags, Ty::F32, 0, wide);
        self.narrow(result)
    }

    /// IEEE 754-2019 5.5.1 changes only the sign bit. Work on integer bits for both
    /// widths so signalling NaNs retain their payloads.
    pub(super) fn float_sign(&mut self, width: SignWidth, op: SignOp, arg: u32) -> u32 {
        let (float, int, mask) = match width {
            SignWidth::Half => (Ty::F16, Ty::I16, 1u128 << 15),
            SignWidth::Quad => (Ty::F128, Ty::I128, 1u128 << 127),
        };
        let a = self.emit(Op::Bitcast, 0, int, 0, &[arg]);
        let bits = match op {
            SignOp::Neg => {
                let sign = self.iconst(int, mask);
                self.emit(Op::Xor, 0, int, 0, &[a, sign])
            }
            SignOp::Abs => {
                let magnitude = self.iconst(int, !mask);
                self.emit(Op::And, 0, int, 0, &[a, magnitude])
            }
            SignOp::CopySign(source) => {
                let b = self.emit(Op::Bitcast, 0, int, 0, &[source]);
                let magnitude = self.iconst(int, !mask);
                let sign = self.iconst(int, mask);
                let kept = self.emit(Op::And, 0, int, 0, &[a, magnitude]);
                let taken = self.emit(Op::And, 0, int, 0, &[b, sign]);
                self.emit(Op::Or, 0, int, 0, &[kept, taken])
            }
        };
        self.emit(Op::Bitcast, 0, float, 0, &[bits])
    }
}
