//! Fixed vectors in the reference evaluator, up to 128 bits (every AArch64 Advanced SIMD
//! register's width, and SSE's): a vector is held as its bits in one `Val::Int`, lane `i` at
//! bits `i * w .. (i + 1) * w` for lanes of `w` bits, lane 0 lowest (as `bitmask` and a
//! little-endian store order them). An operation is applied lane by lane with the scalar
//! rules. Integer traps and broken float conversion promises stop the entire instruction.
//! Scalable vectors, pointer vectors and vectors wider than 128 bits are unsupported.

use core::alloc::Allocator;

use super::{EvalError, Outcome, Resume, Run, Val, promises};
use crate::{
    Flags, FloatCond, IntCond, Op, Scalar, Ty, Value,
    arith::{
        binary, compare, convert, mask, overflow, wide_value,
        float::{float_bin, float_cmp, float_convert, float_ternary, float_to_int, float_unary, int_to_float},
    },
    ty::Form,
};

/// The most bits a vector the evaluator holds has: one `u128`.
pub(super) const MOST_BITS: u32 = 128;

/// Lane `i` of `v`, lanes `w` bits wide.
pub(super) const fn lane(v: u128, i: u32, w: u32) -> u128 {
    (v >> (i * w)) & mask(w)
}

/// `v` with lane `i` (`w` bits wide) set to `x`.
const fn with_lane(v: u128, i: u32, w: u32, x: u128) -> u128 {
    (v & !(mask(w) << (i * w))) | ((x & mask(w)) << (i * w))
}

#[derive(Clone, Copy)]
enum Arithmetic {
    Int,
    Float,
}

#[derive(Clone, Copy)]
enum Cast {
    Int,
    Float,
    ToInt,
    ToFloat,
}

/// How instruction `op` treats vectors, if it is one this module claims.
#[derive(Clone, Copy)]
enum Kind {
    Lane(Arithmetic),
    Constant,
    Unary(Arithmetic),
    Ternary,
    Overflow,
    Compare(Arithmetic),
    Select,
    Cast(Cast),
    Splat,
    Insert,
    Shuffle,
    Swizzle,
    Bitcast,
    Extract,
    Reduce(Arithmetic),
    Bitmask,
}

const fn kind(op: Op) -> Option<Kind> {
    Some(match op {
        Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr
        | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::Umin | Op::Umax | Op::Smin | Op::Smax
        | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => Kind::Lane(Arithmetic::Int),
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => Kind::Lane(Arithmetic::Int),
        Op::Vconst => Kind::Constant,
        Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => Kind::Unary(Arithmetic::Int),
        Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest
        | Op::Fround => Kind::Unary(Arithmetic::Float),
        Op::Fma | Op::Fmuladd => Kind::Ternary,
        Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
        | Op::UmulOverflow | Op::SmulOverflow => Kind::Overflow,
        Op::Icmp => Kind::Compare(Arithmetic::Int),
        Op::Fcmp => Kind::Compare(Arithmetic::Float),
        Op::Select => Kind::Select,
        Op::Zext | Op::Sext | Op::Trunc => Kind::Cast(Cast::Int),
        Op::Fpext | Op::Fptrunc => Kind::Cast(Cast::Float),
        Op::FptoSi | Op::FptoUi => Kind::Cast(Cast::ToInt),
        Op::SitoFp | Op::UitoFp => Kind::Cast(Cast::ToFloat),
        Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum
        | Op::Fminimum | Op::Fmaximum | Op::Fcopysign => Kind::Lane(Arithmetic::Float),
        Op::Splat => Kind::Splat,
        Op::Insert => Kind::Insert,
        Op::Shuffle => Kind::Shuffle,
        Op::Swizzle => Kind::Swizzle,
        Op::Bitcast => Kind::Bitcast,
        Op::Extract => Kind::Extract,
        Op::Bitmask => Kind::Bitmask,
        Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
        | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax => Kind::Reduce(Arithmetic::Int),
        Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax => Kind::Reduce(Arithmetic::Float),
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Null
        | Op::Uninit | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose
        | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr
        | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset
        | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
        | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect
        | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress
        | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap
        | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
        | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca
        | Op::StackSave | Op::StackRestore => return None,
    })
}

impl<A: Allocator + Clone> Run<'_, '_, A> {
    /// Whether vector type `ty` is one the evaluator holds, or what refuses it.
    fn held(&self, inst: usize, op: Op, ty: Ty) -> Result<(), EvalError> {
        let refuse = |what| Err(EvalError::Unsupported { inst, op, what });
        match ty.form() {
            Form::Vector => {}
            Form::Scalable => return refuse("a scalable vector, whose length is the machine's"),
            Form::Scalar | Form::Compound => return refuse("a vector operation on an operand that is not a vector"),
        }
        if ty.elem() == Scalar::Ptr {
            return refuse("a vector of pointers");
        }
        match ty.bits(self.view.head.ptr_bits) <= MOST_BITS {
            true => Ok(()),
            false => refuse("a vector wider than 128 bits: the evaluator holds a vector in one u128"),
        }
    }

    /// Vector operand `value` of instruction `inst`: its bits and its type.
    pub(super) fn vec(&self, inst: usize, op: Op, value: Value) -> Result<(u128, Ty), EvalError> {
        let ty = self.view.ty(value);
        self.held(inst, op, ty)?;
        match self.get(inst, value)? {
            Val::Int(bits) => Ok((bits & mask(ty.bits(self.view.head.ptr_bits)), ty)),
            Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => {
                Err(EvalError::Unsupported { inst, op, what: "a vector operand that holds no bits" })
            }
        }
    }

    /// Scalar operand `value` of instruction `inst`, an integer or float lane: its bits.
    fn lane_operand(&self, inst: usize, op: Op, value: Value) -> Result<u128, EvalError> {
        let ty = self.view.ty(value);
        match self.get(inst, value)? {
            Val::Int(bits) if ty.is_scalar() && !ty.is_ptr() => Ok(bits & mask(ty.bits(self.view.head.ptr_bits))),
            Val::Int(_) | Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => {
                Err(EvalError::Unsupported { inst, op, what: "a lane operand that is not a scalar's bits" })
            }
        }
    }

    /// Run vector instruction `inst`, returning `None` when it is not one this module claims
    /// (an operation not on its list, or a lane-wise one whose result is not a vector), which
    /// the scalar paths then take.
    pub(super) fn vector(&mut self, inst: usize, op: Op) -> Result<Option<Resume<A>>, EvalError> {
        let Some(kind) = kind(op) else { return Ok(None) };
        let ty = self.result_ty(inst)?;
        let ptr_bits = self.view.head.ptr_bits;
        let refuse = |what| EvalError::Unsupported { inst, op, what };
        let mut o = self.view.operands(inst);
        match kind {
            Kind::Overflow | Kind::Extract | Kind::Reduce(_) | Kind::Bitmask | Kind::Select => {}
            Kind::Bitcast if !ty.is_vector() => {
                let a = o.value();
                if !self.view.ty(a).is_vector() {
                    return Ok(None);
                }
                let (bits, _) = self.vec(inst, op, a)?;
                self.set(inst, Val::Int(bits))?;
                return Ok(Some(Resume::At(inst + 1)));
            }
            Kind::Lane(_) | Kind::Unary(_) | Kind::Ternary | Kind::Compare(_)
            | Kind::Cast(_) | Kind::Constant
            | Kind::Splat | Kind::Insert | Kind::Shuffle | Kind::Swizzle | Kind::Bitcast => {
                if !ty.is_vector() {
                    return Ok(None);
                }
                self.held(inst, op, ty)?;
            }
        }
        let w = ty.elem().bits(ptr_bits);
        let bits = match kind {
            Kind::Overflow => {
                let a = o.value();
                if !self.view.ty(a).is_vector() {
                    return Ok(None);
                }
                let ((a, from), (b, _)) = (self.vec(inst, op, a)?, self.vec(inst, op, o.value())?);
                let w = from.elem().bits(ptr_bits);
                let (mut values, mut flags) = (0, 0);
                for i in 0..from.lanes() {
                    let (value, flag) = overflow(op, lane(a, i, w), lane(b, i, w), w)
                        .ok_or_else(|| refuse("an invalid overflow operation"))?;
                    values = with_lane(values, i, w, value);
                    flags = with_lane(flags, i, 1, u128::from(flag));
                }
                let pair = self.tuple(inst, &[Val::Int(values), Val::Int(flags)])?;
                self.set(inst, pair)?;
                return Ok(Some(Resume::At(inst + 1)));
            }
            Kind::Constant => wide_value(o.constant(), ty.bits(ptr_bits)),
            Kind::Lane(arithmetic) => {
                let ((a, _), (b, _)) = (self.vec(inst, op, o.value())?, self.vec(inst, op, o.value())?);
                let mut out = 0u128;
                for i in 0..ty.lanes() {
                    let (x, y) = (lane(a, i, w), lane(b, i, w));
                    let r = match arithmetic {
                        Arithmetic::Int => match promises::integer(inst, op, self.view.flags(inst), x, Some(y), w)? {
                            Ok(value) => value,
                            Err(outcome) => return Ok(Some(Resume::Done(outcome))),
                        },
                        Arithmetic::Float => float_bin(op, ty.lane(), x, y).map_err(refuse)?,
                    };
                    out = with_lane(out, i, w, r);
                }
                out
            }
            Kind::Unary(arithmetic) => {
                let (a, _) = self.vec(inst, op, o.value())?;
                let mut out = 0;
                for i in 0..ty.lanes() {
                    let x = lane(a, i, w);
                    let r = match arithmetic {
                        Arithmetic::Int => match promises::integer(inst, op, self.view.flags(inst), x, None, w)? {
                            Ok(value) => value,
                            Err(outcome) => return Ok(Some(Resume::Done(outcome))),
                        },
                        Arithmetic::Float => float_unary(op, ty.lane(), x).map_err(refuse)?,
                    };
                    out = with_lane(out, i, w, r);
                }
                out
            }
            Kind::Ternary => {
                let (a, _) = self.vec(inst, op, o.value())?;
                let (b, _) = self.vec(inst, op, o.value())?;
                let (c, _) = self.vec(inst, op, o.value())?;
                let mut out = 0;
                for i in 0..ty.lanes() {
                    let r = float_ternary(op, ty.lane(), lane(a, i, w), lane(b, i, w), lane(c, i, w))
                        .map_err(refuse)?;
                    out = with_lane(out, i, w, r);
                }
                out
            }
            Kind::Cast(cast) => {
                let (a, from) = self.vec(inst, op, o.value())?;
                let fw = from.elem().bits(ptr_bits);
                let mut out = 0;
                for i in 0..ty.lanes() {
                    let x = lane(a, i, fw);
                    let r = match cast {
                        Cast::Int => convert(op, x, fw, w).ok_or_else(|| refuse("an invalid integer conversion"))?,
                        Cast::Float => float_convert(op, from.lane(), ty.lane(), x).map_err(refuse)?,
                        Cast::ToFloat => int_to_float(op, x, fw, ty.lane()).map_err(refuse)?,
                        Cast::ToInt => {
                            let (value, valid) = float_to_int(op, from.lane(), x, w).map_err(refuse)?;
                            if !valid && self.view.flags(inst).contains(Flags::IN_RANGE) {
                                return Ok(Some(Resume::Done(Outcome::Undefined { inst, why: promises::FLOAT_RANGE })));
                            }
                            value
                        }
                    };
                    out = with_lane(out, i, w, r);
                }
                out
            }
            Kind::Compare(arithmetic) => {
                enum Condition {
                    Int(IntCond),
                    Float(FloatCond),
                }
                let cond = match arithmetic {
                    Arithmetic::Int => Condition::Int(o.int_cond()),
                    Arithmetic::Float => Condition::Float(o.float_cond()),
                };
                let (a, from) = self.vec(inst, op, o.value())?;
                let (b, _) = self.vec(inst, op, o.value())?;
                let fw = from.elem().bits(ptr_bits);
                let mut out = 0;
                for i in 0..ty.lanes() {
                    let (x, y) = (lane(a, i, fw), lane(b, i, fw));
                    let yes = match cond {
                        Condition::Int(c) => compare(c, x, y, fw),
                        Condition::Float(c) => float_cmp(c, from.lane(), x, y).map_err(refuse)?,
                    };
                    out = with_lane(out, i, 1, u128::from(yes));
                }
                out
            }
            Kind::Select => {
                let c = o.value();
                if !self.view.ty(c).is_vector() {
                    return Ok(None);
                }
                let (cond, _) = self.vec(inst, op, c)?;
                let (a, _) = self.vec(inst, op, o.value())?;
                let (b, _) = self.vec(inst, op, o.value())?;
                (0..ty.lanes()).fold(0, |out, i| {
                    let src = if lane(cond, i, 1) != 0 { a } else { b };
                    with_lane(out, i, w, lane(src, i, w))
                })
            }
            Kind::Splat => {
                let x = self.lane_operand(inst, op, o.value())?;
                (0..ty.lanes()).fold(0u128, |v, i| with_lane(v, i, w, x))
            }
            Kind::Insert => {
                let (v, _) = self.vec(inst, op, o.value())?;
                let x = self.lane_operand(inst, op, o.value())?;
                with_lane(v, o.imm(), w, x)
            }
            // "Two vectors and the lanes of their concatenation to take."
            Kind::Shuffle => {
                let ((a, from), (b, _)) = (self.vec(inst, op, o.value())?, self.vec(inst, op, o.value())?);
                let n = from.lanes();
                let mut out = 0u128;
                for (i, &k) in (0u32..).zip(o.mask()) {
                    let x = match k < n {
                        true => lane(a, k, w),
                        false => lane(b, k - n, w),
                    };
                    out = with_lane(out, i, w, x);
                }
                out
            }
            // "The lanes of the first vector the second's lanes index (a table lookup); 0
            // for one out of range."
            Kind::Swizzle => {
                let ((a, _), (index, by)) = (self.vec(inst, op, o.value())?, self.vec(inst, op, o.value())?);
                let (n, iw) = (ty.lanes(), by.elem().bits(ptr_bits));
                let mut out = 0u128;
                for i in 0..n {
                    let k = lane(index, i, iw);
                    let x = match k < u128::from(n) {
                        true => lane(a, crate::arith::low_u32(k), w),
                        false => 0,
                    };
                    out = with_lane(out, i, w, x);
                }
                out
            }
            Kind::Bitcast => {
                let a = o.value();
                if self.view.ty(a).is_scalar() {
                    self.lane_operand(inst, op, a)?
                } else {
                    self.vec(inst, op, a)?.0
                }
            }
            // "The vector, then the lane."
            Kind::Extract => {
                let (v, from) = self.vec(inst, op, o.value())?;
                lane(v, o.imm(), from.elem().bits(ptr_bits))
            }
            Kind::Reduce(arithmetic) => {
                let fold = op.reduction_scalar_op().ok_or_else(|| refuse("a reduction without a scalar operation"))?;
                let start = if matches!(op, Op::ReduceFadd | Op::ReduceFmul) {
                    Some(self.lane_operand(inst, op, o.value())?)
                } else {
                    None
                };
                let (v, from) = self.vec(inst, op, o.value())?;
                let w = from.elem().bits(ptr_bits);
                let mut acc = start.unwrap_or_else(|| lane(v, 0, w));
                for i in u32::from(start.is_none())..from.lanes() {
                    let x = lane(v, i, w);
                    acc = match arithmetic {
                        Arithmetic::Int => match binary(fold, acc, x, w) {
                            Ok(value) => value,
                            Err(Some(trap)) => return Ok(Some(Resume::Done(Outcome::Trapped(trap)))),
                            Err(None) => return Err(refuse("an invalid integer reduction operation or lane width")),
                        },
                        Arithmetic::Float => float_bin(fold, from.lane(), acc, x).map_err(refuse)?,
                    };
                }
                acc
            }
            // "An integer of each `<n x i1>` lane's bit, lane 0 lowest."
            Kind::Bitmask => {
                let (v, from) = self.vec(inst, op, o.value())?;
                v & mask(from.lanes())
            }
        };
        self.set(inst, Val::Int(bits))?;
        Ok(Some(Resume::At(inst + 1)))
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{Flags, FloatCond, IntCond, Op, Outcome, Scalar, Ty, Val, Value};
    use crate::tests::{must_ok_msg, must_some};
    use crate::{
        builder::{Builder, Full, Param, Variadic},
        eval::{Trap, run_in},
        func::{BlockKind, Conv},
    };

    fn run(ret: Ty, body: impl FnOnce(&mut Builder<TestHeap, Full>) -> Value) -> Outcome<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(ret)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let value = body(&mut b);
        b.ret(&[value]);
        let f = must_ok_msg(b.finish_checked(), "verified vector function");
        must_ok_msg(run_in(f.view(), &[], 100, TestHeap), "supported vector operation")
    }

    #[test]
    fn division_traps_in_later_lanes_and_signed_remainder_wraps() {
        let ty = must_some(Ty::vector(Scalar::I8, 2));
        let divide = |op, divisor| run(ty, |b| {
            let a = b.vconst(ty, &[0x8007]);
            let d = b.vconst(ty, &[divisor]);
            b.binary(op, Flags::NONE, a, d)
        });
        for op in [Op::Sdiv, Op::Udiv, Op::Srem, Op::Urem] {
            assert_eq!(divide(op, 2), Outcome::<TestHeap>::Trapped(Trap::DivByZero));
        }
        assert_eq!(divide(Op::Sdiv, 0xff02), Outcome::<TestHeap>::Trapped(Trap::DivOverflow));
        assert_eq!(divide(Op::Srem, 0xff02), Outcome::Returned([Val::Int(1)].to_vec_in(TestHeap)));
    }

    #[test]
    fn integer_promises_apply_to_every_lane() {
        let ty = must_some(Ty::vector(Scalar::I8, 2));
        let shift = |flags| run(ty, |b| {
            let x = b.vconst(ty, &[0x0401]);
            let count = b.vconst(ty, &[0x0801]);
            b.binary(Op::Shl, flags, x, count)
        });
        assert_eq!(shift(Flags::NONE), Outcome::Returned([Val::Int(0x0402)].to_vec_in(TestHeap)));
        assert!(matches!(shift(Flags::IN_RANGE), Outcome::Undefined { .. }));
        let count = run(ty, |b| {
            let x = b.vconst(ty, &[1]);
            b.unary(Op::Ctz, Flags::NONZERO, x)
        });
        assert!(matches!(count, Outcome::Undefined { .. }));
    }

    #[test]
    fn packed_masks_and_overflow_projections_keep_lane_order() {
        let ty = must_some(Ty::vector(Scalar::I8, 2));
        let result = run(Ty::I32, |b| {
            let bits = b.iconst(Ty::I16, 0x7f01);
            let x = b.convert(Op::Bitcast, Flags::NONE, ty, bits);
            let y = b.vconst(ty, &[0x0102]);
            let pair = b.overflow(Op::SaddOverflow, x, y);
            let sum = b.project(pair, 0);
            let flags = b.project(pair, 1);
            let smaller = b.icmp(IntCond::Slt, x, y);
            let counts = b.unary(Op::Popcnt, Flags::NONE, sum);
            let choice = b.select(Flags::NONE, smaller, counts, x);
            let chosen = b.select(Flags::NONE, flags, sum, choice);
            let wide = b.convert(Op::Sext, Flags::NONE, must_some(Ty::vector(Scalar::I16, 2)), chosen);
            b.convert(Op::Bitcast, Flags::NONE, Ty::I32, wide)
        });
        assert_eq!(result, Outcome::Returned([Val::Int(0xff80_0002)].to_vec_in(TestHeap)));
    }

    #[test]
    fn float_casts_observe_each_lane_and_its_range_promise() {
        let ty = must_some(Ty::vector(Scalar::I8, 2));
        let convert = |flags| run(ty, |b| {
            let x = b.vconst(must_some(Ty::vector(Scalar::F16, 2)), &[0x5800_be00]); // -1.5, 128
            let wide = b.convert(Op::Fpext, Flags::NONE, must_some(Ty::vector(Scalar::F32, 2)), x);
            b.convert(Op::FptoSi, flags, ty, wide)
        });
        assert_eq!(convert(Flags::NONE), Outcome::Returned([Val::Int(0x7fff)].to_vec_in(TestHeap)));
        assert!(matches!(convert(Flags::IN_RANGE), Outcome::Undefined { .. }));
    }

    #[test]
    fn float_comparison_fma_and_extremum_fold_use_scalar_semantics() {
        let result = run(Ty::F32, |b| {
            let x = b.vconst(must_some(Ty::vector(Scalar::I8, 2)), &[0xfd02]);
            let y = b.convert(Op::SitoFp, Flags::NONE, must_some(Ty::vector(Scalar::F32, 2)), x);
            let neg = b.unary(Op::Fneg, Flags::NONE, y);
            let pos = b.fcmp(FloatCond::Ogt, y, neg);
            let addend = b.select(Flags::NONE, pos, neg, y);
            let v = b.ternary(Op::Fma, Flags::NONE, y, y, addend);
            b.convert(Op::ReduceFmin, Flags::NONE, Ty::F32, v)
        });
        assert_eq!(result, Outcome::Returned([Val::Int(0x4000_0000)].to_vec_in(TestHeap)));
    }
}
