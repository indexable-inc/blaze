//! A reference evaluator of LIR's integer core, for tests: what every backend's code for a
//! function must do, by LIR's stated semantics (the crate's "Semantics": every operation
//! without flags is defined as Cranelift's are, a shift masks its amount, division by zero and
//! `sdiv` of `MIN` by -1 trap). Backends are compared against it on random programs
//! (docs/plan/design/backend-next.md, (e)); it is never const eval and never runs in a
//! build.
//!
//! It models scalar integers `i1` to `i128`, their arithmetic, bitwise, shift, rotate,
//! min/max, saturating and overflow operations, `project` of an overflow pair or of a call's
//! values, `icmp` (of pointers where their slots decide it), `select`, the conversions and
//! `freeze`; `f32` and `f64` (eval/floats.rs), `f16` and `f128` arithmetic, comparisons and
//! float conversions by soft IEEE (eval/float.rs); fixed vectors of at most 128 bits, lane-wise
//! and their lane operations (eval/vector.rs); `null`, `uninit`, `assume` and the pointer
//! operations; memory as one run-wide store of bytes with provenance holding every frame's
//! stack slots (eval/memory.rs): `slot_addr`, `ptr_add`, `load` and `store` of any scalar,
//! `memcpy`, `memmove`, `memset`, `memcmp`, `slot_live` and `slot_dead`; direct calls
//! (eval/calls.rs), pointers passed and returned; and `jump`, `br`, `switch`, `return`,
//! `trap` and `unreachable`; integer promises, float conversion ranges and `ptr_add inbounds`
//! (eval/promises.rs); the program's data and functions (eval/data.rs): `data_addr`,
//! `tls_addr` and `func_addr`, placed once per run, and `call_indirect`. Anything else (a
//! vector wider than 128 bits, an atomic, an outside function, an instruction with other flags)
//! is refused with
//! [`EvalError::Unsupported`], never guessed. Undefined behaviour is
//! an outcome ([`Outcome::Undefined`]): a comparison of two backends says nothing of a case
//! with one. Fuel bounds every run.

use alloc::vec::Vec;
use core::alloc::Allocator;

pub use crate::arith::Trap;
use crate::{
    Block, Flags, Op, Value, View,
    arith::{compare, convert, iconst_value, overflow, sext, wide_value},
    op::Target,
};

mod calls;
use calls::Resume;
pub use calls::{Bodies, BodyId, run_calls_in};
#[cfg(test)]
mod calls_tests;
mod promises;
#[cfg(test)]
mod promises_tests;
mod floats;
pub use floats::agree;
#[cfg(test)]
mod floats_tests;
#[cfg(test)]
mod float_tests;
mod vector;
mod memory;
use memory::Memory;
mod target;
#[cfg(test)]
mod memory_tests;
mod data;
pub use crate::body::{Datum, DatumId, DatumReloc};
#[cfg(test)]
mod data_tests;

/// A value as the evaluator holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Val {
    /// An integer of its type's width, its bits above the width zero; or a float's bits.
    Int(u128),
    /// A pointer `offset` bytes from the start of stack slot `slot`: a run-wide id, the slot's
    /// index in its frame plus the frame's base (eval/memory.rs), so a pointer means the same
    /// in every frame (the root base skips ids reserved by inputs). A stack save has its own id and zero
    /// offset. [`Val::NO_SLOT`] for a pointer of no provenance, whose `offset` is its address.
    Ptr { slot: u32, offset: i128 },
    /// An overflow operation's `{T, i1}`.
    Pair(u128, bool),
    /// `uninit`: bits LIR leaves open. Stored, it leaves the bytes uninitialized; any use but
    /// passing it on is refused.
    Uninit,
    /// A call's several values: `len` of the run's `tuples` from `at`, which `project` reads.
    Tuple { at: u32, len: u32 },
}

/// How a run ended.
#[derive(Debug)]
pub enum Outcome<A: Allocator> {
    Returned(Vec<Val, A>),
    Trapped(Trap),
    /// Undefined behaviour at instruction `inst`: what any backend may do anything for.
    Undefined { inst: usize, why: &'static str },
    /// The run took more than its fuel of instructions.
    OutOfFuel,
}

impl<A: Allocator, B: Allocator> PartialEq<Outcome<B>> for Outcome<A> {
    fn eq(&self, other: &Outcome<B>) -> bool {
        match (self, other) {
            (Outcome::Returned(a), Outcome::Returned(b)) => a.as_slice() == b.as_slice(),
            (Outcome::Trapped(a), Outcome::Trapped(b)) => a == b,
            (Outcome::Undefined { inst: a, why: x }, Outcome::Undefined { inst: b, why: y }) => {
                a == b && x == y
            }
            (Outcome::OutOfFuel, Outcome::OutOfFuel) => true,
            (Outcome::Returned(_), Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel)
            | (Outcome::Trapped(_), Outcome::Returned(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel)
            | (Outcome::Undefined { .. }, Outcome::Returned(_) | Outcome::Trapped(_) | Outcome::OutOfFuel)
            | (Outcome::OutOfFuel, Outcome::Returned(_) | Outcome::Trapped(_) | Outcome::Undefined { .. }) => false,
        }
    }
}

/// What the evaluator does not model, or a function it cannot run as given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EvalError {
    /// The root or a resolved callee failed verification in its own body.
    InvalidBody { body: BodyId, error: crate::VerifyError },
    /// Reserving storage for a block transfer or return failed.
    Allocation { inst: usize, op: Op, cause: blaze_own::AllocFailure },
    /// Instruction `inst`'s operation, or this use of it, is outside the modeled core.
    Unsupported { inst: usize, op: Op, what: &'static str },
    /// The entry block takes `want` parameters and the run was given `given`.
    Args { want: usize, given: usize },
    /// A value read before anything set it: a function the verifier would refuse.
    Unset { inst: usize, value: Value },
    /// Call instruction `inst` would open more frames than a run holds (`calls::MAX_DEPTH`).
    Depth { inst: usize },
}

impl core::fmt::Display for EvalError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            EvalError::InvalidBody { body, error } => write!(f, "body {body:?}: {error}"),
            EvalError::Allocation { inst, op, cause } => write!(f, "instruction {inst} (`{}`): {cause}", op.name()),
            EvalError::Unsupported { inst, op, what } => {
                write!(f, "instruction {inst} (`{}`): the evaluator does not model {what}", op.name())
            }
            EvalError::Args { want, given } => {
                write!(f, "the entry block takes {want} parameters and the run gave {given}")
            }
            EvalError::Unset { inst, value } => {
                write!(f, "instruction {inst} reads {value}, which nothing set: an unverified function")
            }
            EvalError::Depth { inst } => {
                write!(f, "instruction {inst} calls past the evaluator's bound of {} frames", calls::MAX_DEPTH)
            }
        }
    }
}

impl core::error::Error for EvalError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::InvalidBody { error, .. } => Some(error),
            Self::Allocation { cause, .. } => Some(cause),
            Self::Unsupported { .. } | Self::Args { .. } | Self::Unset { .. } | Self::Depth { .. } => None,
        }
    }
}

/// One run of a function and the functions it calls: the running body's view and values,
/// every frame's slots, and the callers waiting on a call.
struct Run<'a, 's, A: Allocator + Clone> {
    view: View<'a>,
    values: crate::GuardedVec<'s, Option<Val>>,
    /// Every open frame's stack slots (eval/memory.rs).
    memory: Memory<'s, A>,
    /// The id of the running frame's slot 0 in `memory`.
    base: u32,
    /// The values of the calls that returned several, which a `Val::Tuple` names; kept for
    /// the run, bounded by its fuel.
    tuples: crate::GuardedVec<'s, Val>,
    alloc: A,
    /// The running body, as `bodies` names it.
    body: BodyId,
    /// Cache the proof with the exact immutable view it covers.
    verified: crate::GuardedVec<'s, (BodyId, crate::Verified<'a>)>,
    /// The callers waiting on a call, the innermost last: fewer than `calls::MAX_DEPTH`.
    frames: crate::GuardedVec<'s, calls::Frame<'a, 's>>,
    /// What a direct `call` runs.
    bodies: &'a dyn Bodies,
}

/// Runs `view` from its entry block with `args` for its parameters, at most `fuel`
/// instructions, every buffer in `alloc`. The evaluator verifies `view` before execution. It
/// follows no call: [`run_calls_in`] with bodies that give none.
pub fn run_in<A: Allocator + Clone>(
    view: View<'_>,
    args: &[Val],
    fuel: u64,
    alloc: A,
) -> Result<Outcome<A>, EvalError> {
    run_calls_in(view, BodyId([0; 32]), args, fuel, &calls::NoBodies, alloc)
}

impl<A: Allocator + Clone> Run<'_, '_, A> {
    fn result_ty(&self, inst: usize) -> Result<crate::Ty, EvalError> {
        self.view.tys.get(inst).copied().map(crate::Ty)
            .ok_or_else(|| self.refuse(inst, "a missing result type"))
    }

    fn set(&mut self, inst: usize, value: Val) -> Result<(), EvalError> {
        let Some(dest) = self.values.get_mut(inst) else {
            return Err(self.refuse(inst, "a result outside its frame"));
        };
        *dest = Some(value);
        Ok(())
    }

    fn get(&self, inst: usize, value: Value) -> Result<Val, EvalError> {
        self.values.get(value.index()).copied().flatten().ok_or(EvalError::Unset { inst, value })
    }

    fn int(&self, inst: usize, value: Value) -> Result<(u128, u32), EvalError> {
        let op = self.view.op(inst);
        let ty = self.view.ty(value);
        if !ty.is_scalar() || !ty.is_int() {
            return Err(EvalError::Unsupported { inst, op, what: "an operand that is not a scalar integer" });
        }
        match self.get(inst, value)? {
            Val::Int(it) => Ok((it, ty.bits(self.view.head.ptr_bits))),
            Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => {
                Err(EvalError::Unsupported { inst, op, what: "an integer operand that holds no integer" })
            }
        }
    }

    /// The width of instruction `inst`'s result, a scalar integer.
    fn width(&self, inst: usize) -> Result<u32, EvalError> {
        let ty = self.result_ty(inst)?;
        match ty.is_scalar() && ty.is_int() {
            true => Ok(ty.bits(self.view.head.ptr_bits)),
            false => Err(EvalError::Unsupported {
                inst,
                op: self.view.op(inst),
                what: "a result that is not a scalar integer",
            }),
        }
    }

    /// Runs from `block` of the running body until the root returns or the run ends. One
    /// cursor, `inst`, moves through the running body: a direct `call` moves it into the
    /// callee (its caller waits in `frames`), a callee's `return` back after the call.
    fn go(&mut self, block: Block, mut fuel: u64) -> Result<Outcome<A>, EvalError> {
        let params = self.view.params(block);
        let mut inst = params.end;
        loop {
            let Some(left) = fuel.checked_sub(1) else { return Ok(Outcome::OutOfFuel) };
            fuel = left;
            let op = self.view.op(inst);
            // A promise it can check is modelled (eval/promises.rs); any other flag is refused.
            if let Some(what) = promises::unmodelled(op, self.view.flags(inst)) {
                return Err(EvalError::Unsupported { inst, op, what });
            }
            match self.step(inst, op)? {
                Resume::At(next) => inst = next,
                Resume::Done(outcome) => return Ok(outcome),
            }
        }
    }

    /// Run one instruction, recording its value if any, and choose the next instruction.
    fn step(&mut self, inst: usize, op: Op) -> Result<Resume<A>, EvalError> {
        let mut o = self.view.operands(inst);
        let undefined = |why| Ok(Resume::Done(Outcome::Undefined { inst, why }));
        // A vector of at most 128 bits, or a lane-wise operation on one (eval/vector.rs); every
        // other instruction goes on below.
        if let Some(resume) = self.vector(inst, op)? {
            return Ok(resume);
        }
        let value = match op {
            Op::Iconst => {
                let width = self.width(inst)?;
                Val::Int(iconst_value(o.imm(), width))
            }
            Op::IconstWide => {
                let width = self.width(inst)?;
                Val::Int(wide_value(o.constant(), width))
            }
            Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And
            | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
            | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat
            | Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                let width = self.width(inst)?;
                let ((a, _), (b, _)) = (self.int(inst, o.value())?, self.int(inst, o.value())?);
                match promises::integer(inst, op, self.view.flags(inst), a, Some(b), width)? {
                    Ok(it) => Val::Int(it),
                    Err(outcome) => return Ok(Resume::Done(outcome)),
                }
            }
            Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
                let width = self.width(inst)?;
                let a = self.int(inst, o.value())?.0;
                match promises::integer(inst, op, self.view.flags(inst), a, None, width)? {
                    Ok(it) => Val::Int(it),
                    Err(outcome) => return Ok(Resume::Done(outcome)),
                }
            }
            Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
            | Op::UmulOverflow | Op::SmulOverflow => {
                let ((a, width), (b, _)) = (self.int(inst, o.value())?, self.int(inst, o.value())?);
                let (value, flag) = overflow(op, a, b, width)
                    .ok_or_else(|| self.refuse(inst, "an invalid overflow operation"))?;
                Val::Pair(value, flag)
            }
            Op::Project => match (self.get(inst, o.value())?, o.imm()) {
                (Val::Pair(value, _), 0) => Val::Int(value),
                (Val::Pair(_, flag), 1) => Val::Int(u128::from(flag)),
                (Val::Tuple { at, len }, k) if k < len => at.checked_add(k)
                    .and_then(|index| self.tuples.get(crate::index(index))).copied()
                    .ok_or_else(|| self.refuse(inst, "a tuple outside this run"))?,
                (Val::Pair(..), 2..) | (Val::Tuple { .. }, _)
                | (Val::Int(_) | Val::Ptr { .. } | Val::Uninit, _) => {
                    return Err(EvalError::Unsupported {
                        inst,
                        op,
                        what: "a project of other than an overflow pair or a call's values",
                    });
                }
            },
            Op::Icmp => {
                let cond = o.int_cond();
                let (a, b) = (o.value(), o.value());
                match self.view.ty(a).is_ptr() {
                    true => self.ptr_compare(inst, cond, a, b)?,
                    false => {
                        let ((a, width), (b, _)) = (self.int(inst, a)?, self.int(inst, b)?);
                        Val::Int(u128::from(compare(cond, a, b, width)))
                    }
                }
            }
            Op::Select => {
                let (cond, _) = self.int(inst, o.value())?;
                let (a, b) = (self.get(inst, o.value())?, self.get(inst, o.value())?);
                if cond != 0 { a } else { b }
            }
            Op::Zext | Op::Sext | Op::Trunc => {
                let width = self.width(inst)?;
                let (a, from) = self.int(inst, o.value())?;
                Val::Int(convert(op, a, from, width)
                    .ok_or_else(|| self.refuse(inst, "an invalid integer conversion"))?)
            }
            Op::Freeze => {
                let value = self.get(inst, o.value())?;
                if value == Val::Uninit {
                    return Err(EvalError::Unsupported { inst, op, what: "a `freeze` of `uninit`, whose bits LIR leaves open" });
                }
                value
            }
            Op::SlotAddr => Val::Ptr { slot: self.base + o.slot().0, offset: 0 },
            Op::SlotLive | Op::SlotDead => {
                self.restart(inst, o.slot(), op == Op::SlotLive)?;
                return Ok(Resume::At(inst + 1));
            }
            Op::DynAlloca => {
                let (size, _) = self.int(inst, o.value())?;
                let (align, _) = self.int(inst, o.value())?;
                if !align.is_power_of_two() {
                    return undefined("`dyn_alloca` alignment is not a valid power of two");
                }
                let Ok(size_u32) = u32::try_from(size) else {
                    return Err(EvalError::Unsupported {
                        inst,
                        op,
                        what: "a `dyn_alloca` larger than u32::MAX bytes",
                    });
                };
                if self.view.head.ptr_bits == 32 && size_u32 > i32::MAX.unsigned_abs() {
                    return Err(self.refuse(inst, "a dynamic allocation larger than target isize::MAX"));
                }
                let Ok(align_log2) = u8::try_from(align.trailing_zeros()) else {
                    return Err(self.refuse(inst, "a dynamic alignment beyond u8"));
                };
                let Some(slot) = self.memory.dyn_alloc(size_u32, align_log2) else {
                    return Err(EvalError::Unsupported {
                        inst,
                        op,
                        what: "a `dyn_alloca` past the evaluator's slot or storage capacity",
                    });
                };
                Val::Ptr { slot, offset: 0 }
            }
            Op::StackSave => {
                let Some(token) = self.memory.stack_save(self.base) else {
                    return Err(self.refuse(inst, "a `stack_save` past the evaluator's slot id limit"));
                };
                token
            }
            Op::StackRestore => {
                let token = self.get(inst, o.value())?;
                if token == Val::Uninit {
                    return Err(self.refuse(inst, "a stack restore with uninitialized bits"));
                }
                if let Err(why) = self.memory.stack_restore(self.base, token) {
                    return undefined(why);
                }
                return Ok(Resume::At(inst + 1));
            }
            Op::PtrAdd => {
                let Val::Ptr { slot, offset } = self.get(inst, o.value())? else {
                    return Err(EvalError::Unsupported { inst, op, what: "a pointer not into a slot" });
                };
                let (by, width) = self.int(inst, o.value())?;
                let by = sext(by, width);
                if !self.view.flags(inst).contains(Flags::INBOUNDS) {
                    // Plain ptr_add wraps at the target address width. Provenance-free
                    // pointers store unsigned addresses, slot offsets are signed.
                    let bits = self.view.head.ptr_bits;
                    let sum = u128::from_ne_bytes(offset.wrapping_add(by).to_ne_bytes());
                    let offset = if slot == Val::NO_SLOT {
                        i128::from_ne_bytes((sum & crate::arith::mask(bits)).to_ne_bytes())
                    } else {
                        sext(sum, bits)
                    };
                    Val::Ptr { slot, offset }
                } else {
                    if sext(u128::from_ne_bytes(by.to_ne_bytes()), self.view.head.ptr_bits) != by {
                        return undefined("an `inbounds` step outside target isize");
                    }
                    match self.inbounds(inst, slot, offset, by)? {
                        Ok(offset) => Val::Ptr { slot, offset },
                        Err(why) => return undefined(why),
                    }
                }
            }
            Op::Load => match self.load(inst)? {
                Ok(it) => it,
                Err(why) => return undefined(why),
            },
            Op::Store => {
                if let Err(why) = self.store(inst)? {
                    return undefined(why);
                }
                return Ok(Resume::At(inst + 1));
            }
            Op::Memcpy | Op::Memmove | Op::Memset => {
                return match self.bulk(inst, op)? {
                    Ok(()) => Ok(Resume::At(inst + 1)),
                    Err(why) => undefined(why),
                };
            }
            Op::Memcmp => match self.memcmp(inst)? {
                Ok(it) => it,
                Err(why) => return undefined(why),
            },
            Op::Assume => {
                let (holds, _) = self.int(inst, o.value())?;
                if holds == 0 {
                    return undefined("an `assume` of false");
                }
                return Ok(Resume::At(inst + 1));
            }
            Op::Null | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr => self.pointer(inst, op)?,
            Op::DataAddr | Op::TlsAddr | Op::FuncAddr => self.address_of(inst)?,
            Op::Uninit => match self.result_ty(inst)?.is_scalar() {
                true => Val::Uninit,
                false => return Err(self.refuse(inst, "an `uninit` of a vector or compound")),
            },
            Op::Fconst | Op::FconstWide | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem
            | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg
            | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround
            | Op::Fma | Op::Fmuladd | Op::Fcmp | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
            | Op::UitoFp | Op::SitoFp | Op::Bitcast => match self.float(inst, op)? {
                Some(value) => value,
                None => return undefined(promises::FLOAT_RANGE),
            },
            Op::TargetIntrinsic => match self.target_intrinsic(inst)? {
                Ok(Some(it)) => it,
                Ok(None) => return Ok(Resume::At(inst + 1)),
                Err(outcome) => return Ok(Resume::Done(outcome)),
            },
            Op::Call => return Ok(Resume::At(self.call(inst)?)),
            Op::CallIndirect => {
                return match self.call_indirect(inst)? {
                    Ok(next) => Ok(Resume::At(next)),
                    Err(outcome) => Ok(Resume::Done(outcome)),
                };
            }
            Op::Jump => return self.enter(inst, o.target()),
            Op::Br => {
                let (cond, _) = self.int(inst, o.value())?;
                let (then, otherwise) = (o.target(), o.target());
                return self.enter(inst, if cond != 0 { then } else { otherwise });
            }
            Op::Switch => {
                let scrutinee = o.value();
                let (value, _) = self.int(inst, scrutinee)?;
                let default = o.target();
                let next = o.cases(scrutinee)
                    .find(|(words, _)| wide_value(words, 128) == value)
                    .map_or(default, |(_, to)| to);
                return self.enter(inst, next);
            }
            Op::Return => {
                let values = o.values();
                let mut out = Vec::new_in(self.alloc.clone());
                if out.try_reserve_exact(values.len()).is_err() {
                    // This is an exact reservation in an empty Vec. A valid layout
                    // means refusal, the only other cause is capacity overflow.
                    let what = "evaluator return values";
                    let cause = match core::alloc::Layout::array::<Val>(values.len()) {
                        Ok(layout) => blaze_own::AllocFailure::Refused { what, layout },
                        Err(_) => blaze_own::AllocFailure::CapacityOverflow { what, len: 0, additional: values.len() },
                    };
                    return Err(EvalError::Allocation { inst, op, cause });
                }
                for value in values.iter() {
                    let result = self.get(inst, value)?;
                    if self.frames.is_empty() && matches!(result, Val::Tuple { .. }) {
                        return Err(self.refuse(inst, "a tuple handle cannot outlive its run"));
                    }
                    out.push(result);
                }
                return self.resume(out);
            }
            Op::Trap => return Ok(Resume::Done(Outcome::Trapped(Trap::Code(o.imm())))),
            Op::Unreachable => return undefined("`unreachable` reached"),
            Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect
            | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::GpuDiscard => {
                return Err(self.refuse(inst, "this terminator"));
            }
            Op::Param | Op::AddrSpaceCast | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
            | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::AtomicLoad
            | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Asm | Op::GpuBarrier
            | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDeriv | Op::TexSample | Op::RayQuery
            | Op::Vconst | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
            | Op::Bitmask | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr
            | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax
            | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax => {
                return Err(self.refuse(inst, "this operation"));
            }
        };
        self.set(inst, value)?;
        Ok(Resume::At(inst + 1))
    }

    /// The target's parameters take its arguments, all read before any is written.
    fn enter(&mut self, inst: usize, to: Target<'_>) -> Result<Resume<A>, EvalError> {
        let params = self.view.params(to.block);
        if params.len() != to.args.len() {
            return Err(EvalError::Unsupported {
                inst,
                op: self.view.op(inst),
                what: "a target given another number of arguments than its parameters",
            });
        }
        let mut args = crate::guard_vec(blaze_own::cap::Vec::new(), self.memory.grant);
        args.try_reserve_exact(to.args.len())
            .map_err(|cause| EvalError::Allocation { inst, op: self.view.op(inst), cause })?;
        for value in to.args.iter() {
            args.push(self.get(inst, value)?);
        }
        let next = params.end;
        for (param, arg) in params.zip(args.iter().copied()) {
            self.set(param, arg)?;
        }
        Ok(Resume::At(next))
    }
}

#[test]
fn from_exposed_cannot_restore_an_empty_stack() {
    use blaze_own::testing::TestHeap;
    use crate::{BlockKind, Ty, builder::{Builder, Full, Variadic}, func::Conv};

    for with_save in [false, true] {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        if with_save {
            let _saved = b.stack_save();
        }
        let one = b.iconst(Ty::I64, 1);
        let forged = b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, one);
        b.stack_restore(forged);
        b.ret(&[]);
        let f = crate::tests::must_ok_msg(b.finish_checked(), "stack restore builds");
        let outcome = crate::tests::must_ok_msg(run_in(f.view(), &[], 16, TestHeap), "stack restore runs");
        assert!(matches!(outcome, Outcome::Undefined { .. }));
    }
}

#[test]
fn stack_restore_keeps_only_active_saves_of_the_current_frame() {
    use blaze_own::testing::TestHeap;

    let scratch = blaze_own::Erased::new(TestHeap);
    let mut memory = Memory::new_in(TestHeap, scratch.handle());
    let root = memory.next;
    let guessed = Val::Ptr { slot: root, offset: 0 };
    assert_eq!(memory.reserve_inputs(&[guessed]), Some(()));
    let first = crate::tests::must_some_msg(memory.stack_save(root), "root save");
    assert!(memory.stack_restore(root, guessed).is_err());
    let child = memory.next;
    assert!(memory.stack_restore(child, first).is_err());
    let nested = crate::tests::must_some_msg(memory.stack_save(child), "child save");
    memory.close(child);
    assert!(memory.stack_restore(child, nested).is_err());
    let later = crate::tests::must_some_msg(memory.stack_save(root), "second root save");
    crate::tests::must_ok_msg(memory.stack_restore(root, first), "restore root");
    assert!(memory.stack_restore(root, later).is_err());
    crate::tests::must_ok_msg(memory.stack_restore(root, first), "reuse restored save");
}
