//! Fixed vectors in the reference evaluator, up to 128 bits (every AArch64 Advanced SIMD
//! register's width, and SSE's): a vector is held as its bits in one `Val::Int`, lane `i` at
//! bits `i * w .. (i + 1) * w` for lanes of `w` bits, lane 0 lowest (as `bitmask` and a
//! little-endian store order them). An operation is applied lane by lane with the scalar
//! rules: integers by `arith::binary`, floats by soft IEEE ([`super::float::float_bin`]).
//!
//! Modeled: the lane-wise integer operations that cannot trap (`add` .. `smax`, the
//! saturating ones, shifts and rotates masking their amount per lane), the lane-wise
//! two-operand float operations, `splat`, `extract`, `insert`, `shuffle`, `swizzle`, the
//! integer reductions, `reduce_fadd`/`reduce_fmul` in lane order, and `bitmask`. Refused by
//! name: a vector wider than 128 bits, a scalable vector, a vector of pointers, a lane-wise
//! division or remainder (whose zero lane LIR does not define for a vector), and
//! `reduce_fmin`/`reduce_fmax` (whose NaN and signed-zero result op.rs does not state).
//! Every other vector instruction goes on to the scalar paths, which refuse a vector.

use core::alloc::Allocator;

use super::{
    EvalError, Run, Val,
    float::{float_bin, placed},
};
use crate::{
    Op, Scalar, Ty, Value,
    arith::{binary, mask},
    ty::Form,
};

/// The most bits a vector the evaluator holds has: one `u128`.
const MOST_BITS: u32 = 128;

/// Lane `i` of `v`, lanes `w` bits wide.
const fn lane(v: u128, i: u32, w: u32) -> u128 {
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

/// How instruction `op` treats vectors, if it is one this module claims.
#[derive(Clone, Copy)]
enum Kind {
    Lane(Arithmetic),
    LaneDivision,
    Splat,
    Insert,
    Shuffle,
    Swizzle,
    Bitcast,
    Extract,
    Reduce(Arithmetic),
    FloatExtremum,
    Bitmask,
}

const fn kind(op: Op) -> Option<Kind> {
    Some(match op {
        Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr
        | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::Umin | Op::Umax | Op::Smin | Op::Smax
        | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => Kind::Lane(Arithmetic::Int),
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => Kind::LaneDivision,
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
        Op::ReduceFadd | Op::ReduceFmul => Kind::Reduce(Arithmetic::Float),
        Op::ReduceFmin | Op::ReduceFmax => Kind::FloatExtremum,
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
        | Op::Uninit | Op::Neg | Op::Not | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
        | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt
        | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc
        | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Fneg
        | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma
        | Op::Fmuladd | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose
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

impl<A: Allocator + Clone> Run<'_, A> {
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

    /// Vector instruction `inst`: its value, or `None` when it is not one this module claims
    /// (an operation not on its list, or a lane-wise one whose result is not a vector), which
    /// the scalar paths then take.
    pub(super) fn vector(&self, inst: usize, op: Op) -> Result<Option<Val>, EvalError> {
        let Some(kind) = kind(op) else { return Ok(None) };
        let ty = self.view.ty(Value(inst as u32));
        let ptr_bits = self.view.head.ptr_bits;
        let refuse = |what| EvalError::Unsupported { inst, op, what };
        match kind {
            Kind::Lane(_) | Kind::LaneDivision | Kind::Bitcast if !ty.is_vector() => return Ok(None),
            Kind::Lane(_) | Kind::LaneDivision | Kind::Bitcast | Kind::Splat | Kind::Insert
            | Kind::Shuffle | Kind::Swizzle => self.held(inst, op, ty)?,
            Kind::Extract | Kind::Reduce(_) | Kind::FloatExtremum | Kind::Bitmask => {}
        }
        let w = ty.elem().bits(ptr_bits);
        let mut o = self.view.operands(inst);
        let bits = match kind {
            Kind::LaneDivision => {
                return Err(refuse("a lane-wise division or remainder, whose zero lane LIR does not define for a vector"));
            }
            Kind::Lane(arithmetic) => {
                let ((a, _), (b, _)) = (self.vec(inst, op, o.value())?, self.vec(inst, op, o.value())?);
                let mut out = 0u128;
                for i in 0..ty.lanes() {
                    let (x, y) = (lane(a, i, w), lane(b, i, w));
                    let r = match arithmetic {
                        // Not a division: `binary` traps for nothing else.
                        Arithmetic::Int => binary(op, x, y, w).map_err(|_| refuse("a lane-wise integer operation that traps"))?,
                        Arithmetic::Float => float_bin(op, ty.lane(), x, y).map_err(|error| placed(error, inst))?,
                    };
                    out = with_lane(out, i, w, r);
                }
                out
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
                        true => lane(a, k as u32, w),
                        false => 0,
                    };
                    out = with_lane(out, i, w, x);
                }
                out
            }
            Kind::Bitcast => {
                let (v, _) = self.vec(inst, op, o.value())?;
                v
            }
            // "The vector, then the lane."
            Kind::Extract => {
                let (v, from) = self.vec(inst, op, o.value())?;
                lane(v, o.imm(), from.elem().bits(ptr_bits))
            }
            Kind::Reduce(arithmetic) => {
                let fold = op.reduction_scalar_op().ok_or_else(|| refuse("a reduction without a scalar operation"))?;
                // Float folds take an explicit start before the vector. Integer folds start at lane 0.
                let start = match arithmetic {
                    Arithmetic::Int => None,
                    Arithmetic::Float => Some(self.lane_operand(inst, op, o.value())?),
                };
                let (v, from) = self.vec(inst, op, o.value())?;
                let w = from.elem().bits(ptr_bits);
                match start {
                    None => {
                        let mut acc = lane(v, 0, w);
                        for i in 1..from.lanes() {
                            acc = binary(fold, acc, lane(v, i, w), w)
                                .map_err(|_| refuse("an integer reduction that traps"))?;
                        }
                        acc
                    }
                    Some(mut acc) => {
                        for i in 0..from.lanes() {
                            acc = float_bin(fold, from.lane(), acc, lane(v, i, w)).map_err(|error| placed(error, inst))?;
                        }
                        acc
                    }
                }
            }
            // "An integer of each `<n x i1>` lane's bit, lane 0 lowest."
            Kind::Bitmask => {
                let (v, from) = self.vec(inst, op, o.value())?;
                v & mask(from.lanes())
            }
            Kind::FloatExtremum => {
                return Err(refuse("a `reduce_fmin` or `reduce_fmax`, whose NaN and signed-zero result op.rs does not state"));
            }
        };
        Ok(Some(Val::Int(bits)))
    }
}
