//! The flags the evaluator models, and how it checks each one's promise.
//!
//! A promise flag (crate::flags: "opt-in UB the builder proved from Rust's semantics") does
//! not change the value an instruction computes when the program has no undefined
//! behaviour; it only adds a case that is undefined. So the evaluator computes the value as
//! without the flag and, where it can check the promise from what it holds, ends the run as
//! [`super::Outcome::Undefined`] naming the broken promise. A flag whose promise it cannot
//! check is refused by name, never dropped.
//!
//! Modelled: `ptr_add inbounds`. The evaluator's pointer is `Val::Ptr { slot, offset }`, an
//! offset into one stack slot (one allocation: "in Rust, every (stack-allocated) variable is
//! considered a separate allocation", library/core/src/ptr/mod.rs:25 in the pinned core), so
//! the promise is checkable. Its text, library/core/src/ptr/docs/offset.md (the pinned core's
//! `offset`, which the builder lowers to `ptr_add inbounds`):
//!
//! > If the computed offset is non-zero, then `self` must be derived from a pointer to some
//! > allocation, and the entire memory range between `self` and `result` (i.e.,
//! > `min(self.addr(), result)..max(self.addr(), result)`) must be in bounds of that
//! > allocation.
//!
//! So a zero step is always defined; a non-zero one needs a live slot and both ends in
//! `0..=size` (one past the end is in bounds: `vec.as_ptr().offset(vec.len() as isize)` "is
//! always safe", the same file).
//!
//! Loads and stores check `inbounds` on their implicit pointer step. Integer
//! operations share the interpreter's promise checks on each lane.
//! Float-to-integer conversions check `in_range` after truncating toward zero.
//! The evaluator also accepts `pure` on calls, tail calls and direct invokes, and ignores
//! optimization hints. It refuses all other flags, including `ptr_add nuw` (its promise
//! is about the absolute address, which the evaluator does not hold).

use core::alloc::Allocator;

use super::{EvalError, Outcome};
use crate::{
    Flags, Op,
    flags::{FlagClass, FlagKind},
    interp::{IntError, UbKind, int_bin, int_unary},
    op::CallKind,
};

pub(super) const FLOAT_RANGE: &str = "a float-to-integer conversion outside its promised range";

/// A scalar operation or one vector lane. Strict overflow traps are a simulator
/// option, never part of the reference semantics.
pub(super) fn integer<A: Allocator>(
    inst: usize, op: Op, flags: Flags, a: u128, b: Option<u128>, width: u32,
) -> Result<Result<u128, Outcome<A>>, EvalError> {
    let value = match b {
        Some(b) => int_bin(op, flags, a, b, width, false),
        None => int_unary(op, flags, a, width, false),
    };
    let error = match value {
        Ok(value) => return Ok(Ok(value)),
        Err(error) => error,
    };
    let unsupported = |what| EvalError::Unsupported { inst, op, what };
    Ok(Err(match error {
        IntError::Trap(trap) => Outcome::Trapped(trap),
        IntError::InvalidOperation => return Err(unsupported("an invalid integer operation or width")),
        IntError::StrictOverflow => return Err(unsupported("strict overflow traps")),
        IntError::Promise(kind) => {
            let why = match kind {
                UbKind::SignedOverflow => "signed overflow with `nsw`",
                UbKind::UnsignedOverflow => "unsigned overflow with `nuw`",
                UbKind::InexactOp => "discarded nonzero bits or remainder with `exact`",
                UbKind::ZeroViolation => "zero operand with `nonzero`",
                UbKind::ShiftOutOfRange => "shift outside its promised range",
                UbKind::DisjointViolation => "overlapping bits with `disjoint`",
                UbKind::DanglingPointer | UbKind::Uninitialized | UbKind::PoisonedByte
                | UbKind::OutOfBoundsPtrAdd | UbKind::FloatToIntOutOfRange | UbKind::OverlappingMemcpy
                | UbKind::OverlappingSliceAlias | UbKind::AssumedFalse | UbKind::MisalignedAccess
                | UbKind::ReadonlyWrite | UbKind::Unreachable => return Err(unsupported("a noninteger promise")),
            };
            Outcome::Undefined { inst, why }
        }
    }))
}

/// Why instruction flags `flags` on `op` are outside the modelled core, or `None` when the
/// evaluator models every one of them.
pub(super) fn unmodelled(op: Op, flags: Flags) -> Option<&'static str> {
    // Pure optimization hints (`expect_true`, `expect_false`, `unpredictable`, `cold`,
    // `nontemporal`) carry no UB promise and never alter execution semantics.
    let flags = flags.without(op.info().flags.of_kind(FlagKind::Hint));
    if flags == Flags::NONE {
        return None;
    }
    if op == Op::PtrAdd && flags.contains(Flags::NUW) {
        return Some("`nuw` on a `ptr_add` (its promise is about the absolute address, which a run does not hold)");
    }
    let modelled = match op.call_kind() {
        // Div and Rem share their tables across signed and unsigned ops.
        // The MIN / -1 overflow promise is vacuous for unsigned operations.
        CallKind::None if matches!(
            op.info().flags,
            FlagClass::Wrap | FlagClass::Neg | FlagClass::Div | FlagClass::Rem | FlagClass::Or
            | FlagClass::Shl | FlagClass::Shr | FlagClass::Count | FlagClass::Cvt
        ) => op.info().flags.of_kind(FlagKind::Promise),
        CallKind::None if matches!(op, Op::PtrAdd | Op::Load | Op::Store) => Flags::INBOUNDS,
        CallKind::DirectCall | CallKind::IndirectCall | CallKind::DirectInvoke
        | CallKind::DirectTailCall | CallKind::IndirectTailCall => Flags::PURE,
        CallKind::None | CallKind::IndirectInvoke => Flags::NONE,
    };
    (flags.without(modelled) != Flags::NONE).then_some("an instruction with flags")
}

/// The offset `ptr_add inbounds` of a pointer `offset` bytes into a slot of `size` bytes, live
/// or not, steps to by `by` bytes; or the promise it breaks, as undefined behaviour.
pub(super) fn inbounds_step(offset: i128, by: i128, size: i128, live: bool) -> Result<i128, &'static str> {
    if by == 0 {
        return Ok(offset);
    }
    if !live {
        return Err("an `inbounds` step of a pointer into a dead slot");
    }
    if offset < 0 || offset > size {
        return Err("an `inbounds` step from a pointer outside its slot");
    }
    match offset.checked_add(by) {
        Some(result) if (0..=size).contains(&result) => Ok(result),
        Some(_) | None => Err("an `inbounds` step past its slot's bounds"),
    }
}
