//! Scalar float dispatch. The integer-only arithmetic in `arith::float` also
//! serves vectors, the isolated interpreter and constant folding. Results use
//! the preferred quiet NaN except for bit operations. Compare NaNs by class
//! with [`agree`] since target instructions may choose different payloads.

use core::alloc::Allocator;

use super::{
    EvalError, Run, Val,
    vector::{MOST_BITS, lane},
};
use crate::{
    Flags, Op, Ty, Value,
    arith::{
        FloatOp, float_op, mask, wide_value,
        float::{Format, float_bin, float_cmp, float_convert, float_ternary, float_to_int, float_unary, int_to_float},
    },
};

/// Whether `other`'s value of type `ty` agrees with the evaluator's `reference`: equal, or
/// both NaNs in each differing float lane whatever their payloads and signs, or anything where the
/// evaluator holds `uninit` (whose bits LIR leaves open).
pub fn agree(ty: Ty, ptr_bits: u32, reference: Val, other: Val) -> bool {
    if reference == other || reference == Val::Uninit {
        return true;
    }
    let (Val::Int(a), Val::Int(b)) = (reference, other) else { return false };
    let Some(format) = Format::of(ty.lane()) else { return false };
    let bits = ty.bits(ptr_bits);
    if ty.form() == crate::ty::Form::Scalable || bits > MOST_BITS || (a ^ b) & !mask(bits) != 0 {
        return false;
    }
    let width = ty.lane().bits(ptr_bits);
    (0..ty.lanes()).all(|i| {
        let (x, y) = (lane(a, i, width), lane(b, i, width));
        x == y || (format.is_nan(x) && format.is_nan(y))
    })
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

    /// Float instruction `inst`: its value, or `None` on a broken `in_range` promise.
    pub(super) fn float(&self, inst: usize, op: Op) -> Result<Option<Val>, EvalError> {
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
            FloatOp::FconstWide => wide_value(o.constant(), ty.bits(ptr_bits)),
            FloatOp::Binary(_) => {
                let ((a, from), (b, _)) = (self.floats(inst, op, o.value())?, self.floats(inst, op, o.value())?);
                float_bin(op, from, a, b).map_err(refuse)?
            }
            FloatOp::Unary(_) => {
                let (a, from) = self.floats(inst, op, o.value())?;
                float_unary(op, from, a).map_err(refuse)?
            }
            FloatOp::Fma | FloatOp::Fmuladd => {
                let (a, from) = self.floats(inst, op, o.value())?;
                let ((b, _), (c, _)) = (self.floats(inst, op, o.value())?, self.floats(inst, op, o.value())?);
                float_ternary(op, from, a, b, c).map_err(refuse)?
            }
            FloatOp::Fcmp => {
                let cond = o.float_cond();
                let ((a, from), (b, _)) = (self.floats(inst, op, o.value())?, self.floats(inst, op, o.value())?);
                u128::from(float_cmp(cond, from, a, b).map_err(refuse)?)
            }
            FloatOp::Fpext | FloatOp::Fptrunc => {
                let (a, from) = self.floats(inst, op, o.value())?;
                float_convert(op, from, ty, a).map_err(refuse)?
            }
            FloatOp::FptoUi | FloatOp::FptoSi => {
                let (a, from) = self.floats(inst, op, o.value())?;
                let (bits, valid) = float_to_int(op, from, a, self.width(inst)?).map_err(refuse)?;
                if !valid && self.view.flags(inst).contains(Flags::IN_RANGE) {
                    return Ok(None);
                }
                bits
            }
            FloatOp::UitoFp | FloatOp::SitoFp => {
                let (a, width) = self.int(inst, o.value())?;
                int_to_float(op, a, width, ty).map_err(refuse)?
            }
            // "The same bits as another type of the same width: integers, floats and vectors,
            // never a pointer."
            FloatOp::Bitcast => {
                let from = o.value();
                if !self.view.ty(from).is_scalar() || self.view.ty(from).is_ptr() || ty.is_ptr() {
                    return Err(refuse("a bitcast of a vector or a pointer"));
                }
                match self.get(inst, from)? {
                    Val::Int(bits) => bits & mask(ty.bits(ptr_bits)),
                    Val::Ptr { .. } | Val::Pair(..) | Val::Tuple { .. } | Val::Uninit => {
                        return Err(refuse("a bitcast of a value that holds no bits"));
                    }
                }
            }
        };
        Ok(Some(Val::Int(bits)))
    }
}
