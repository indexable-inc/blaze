//! The effect summary and the checks on it (docs/plan/design/effect-check.md).
//!
//! Each verified Stage A AIR body instance has an [`EffectSet`] summarizing its sites and
//! callees. Each word has a witness so a refusal can show the chain down to the primitive.
//!
//! - [`facts`]: the seam, what the walk asks of the type table and the resolver (a pointer
//!   type's kind, a static's mutability, what a call calls, a parameter's declared row).
//! - [`scan`]: one body to a [`scan::Scan`]: what the body does itself, and for each call what
//!   memory each argument reaches, from which parameter of the body, by which hops.
//! - [`solve`]: scans to [`solve::Summary`]s, bottom-up over the call graph's strongly
//!   connected components, a cycle settled as one fixpoint (unproved recursion is `diverge`).
//! - [`check`]: a summary judged at its root (its parameters' types decide whether memory
//!   reached through them is held exclusively), against a declared row or a bound, and a
//!   closure argument against the row its parameter demands; each refusal with its chain.
//! - [`marks`]: signature rows and effect attributes form an [`marks::ItemRow`] encoded in five bytes.
//!   The edition determines what an unmarked item promises. Malformed marks remain errors.
//!
//! `state` is decided by one primitive, not by type names: a pointer made mutable from a shared
//! one (`*const T as *mut T`, a transmute to `&mut`), which is the only way any `Cell`,
//! `RefCell`, atomic or lock reaches its interior (`UnsafeCell::get`), plus a `static mut` or
//! interior-mutable `static`, a thread-local and a pointer made from an integer. Memory the body
//! owns, or reached only through `&mut` and `Box` from a parameter, is not `state`: the
//! signature already says so. An `Allocator` method's own bookkeeping (a frame's bump pointer in
//! a `Cell`) is the allocator's, not its caller's `state`.
//!
//! Every function is sans-IO and takes the allocator it allocates in.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

use blaze_own::{Alloc, DropWith, LinearGuard};

/// Release temporary columns on every exit, including a suspended scan or solve.
fn guard<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> LinearGuard<T, impl FnOnce(T)> {
    LinearGuard::new(value, move |value| value.drop_with(alloc))
}

pub mod check;
pub mod facts;
pub mod marks;
pub mod scan;
pub mod solve;

#[cfg(test)]
mod tests;

#[cfg(feature = "cap")]
pub use blaze_cap::CapSet;
pub use blaze_ty::effect_ty::{EFFECT_BITS, EffectError, EffectSet};
pub use check::{
    ArgViolation, BoundArgError, Declared, EditionCheckError, Judged, RowFixAction, Step, StructuredStep, Violation,
    WitnessAllocError, WitnessDiagnostic, WitnessStepKind, build_witness_diagnostic, chain,
    check_bound_args, check_declared, check_item_for_edition, diagnose_edition_error,
    diagnose_violation, diagnose_violation_for_declared, judge, try_chain, try_check_bound_args,
};
#[cfg(feature = "cap")]
pub use check::{CtfeEligibilityError, check_ctfe_eligibility};
pub use facts::{
    Answer, DropStyle, EffectFacts, Mode, RowFrom, Shape, StaticKind, Target, Unseen,
    core_arch_intrinsic_effect_row, foreign_effect_row, intrinsic_effect_row,
};
pub use marks::{Args, EffectEdition, ItemRow, MarkError, MarksReader};
#[cfg(feature = "cap")]
pub use marks::{EffectCapBridge, EffectCapSummary};
pub use scan::{
    BoundArg, Call, Cause, Op, RecursionMeasure, Region, Root, Scan, ScanError, Sub, Via, Witness, scan,
};
pub use solve::{Known, SolveError, Solver, Source, Summary};

// Budget the packed rows separately from optional witnesses. The enum tag may
// reuse a niche, while the vector headers always occupy three words each.
const _: () = assert!(core::mem::size_of::<Op>() <= 32);
const _: () = assert!(core::mem::size_of::<Cause<u128>>() <= 48);
const _: () = assert!(core::mem::size_of::<RecursionMeasure>() <= 4);
const _: () = assert!(core::mem::size_of::<Call<u128>>() <= 48);
const _: () = assert!(core::mem::size_of::<Scan<u128>>()
    <= core::mem::size_of::<[Option<Witness<u128>>; EFFECT_BITS]>() + 128);
const _: () = assert!(core::mem::size_of::<Summary<u128>>()
    <= core::mem::size_of::<[Option<Witness<u128>>; EFFECT_BITS]>() + 64);
