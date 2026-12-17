//! The flow, one mid-level form per body, and the move and borrow checks over it
//! (docs/plan/design/flow.md, decision D61).
//!
//! - [`flow`]: typed ids, the body as flat tables (places interned by parent, statements in one
//!   array, blocks as ranges of it), a builder for hand-made flows and a printer with a stable text.
//! - [`moves`]: the move check: maybe-initialized and maybe-uninitialized as forward bitset
//!   dataflows, the three findings, and the drop kind the builder's drop elaboration reads.
//! - [`loans`]: the borrow check: accesses and their conflicts, liveness, two-phase activation,
//!   tier one (location-insensitive) and tier two (the Polonius rules, as stated).
//! - [`semiring`]: packed relation closure and gen/kill propagation for cyclic dataflow.
//! - [`record`]: one body's record: findings, and the [`record::Checked`] proof the builder takes.
//! - [`view_borrows`]: field-level split-borrow view loan checker for partial-borrow views
//!   (`&mut S.{a, b}` + `&S.{c}`) and `Soa<T>` split-column borrows.
//!
//! Every analysis is a sans-IO function of a flow and an allocator the caller names; every loop
//! over a graph is bounded. Tier two counts deterministic work and refuses the body
//! with [`flow::Bound::TierTwo`] if its budget is exhausted.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// Shipped code names no `std::`/`alloc::` path; tests take Rust's std below.
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate std;

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

/// The tests' allocator: the test heap's handle (`blaze_own::testing`), never `Global`.
#[cfg(test)]
pub(crate) fn test_alloc() -> blaze_own::Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

use blaze_own::blaze_int::Cast;
#[cfg(not(target_pointer_width = "16"))]
use blaze_own::blaze_int::idx as wide;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap};
use core::alloc::Allocator;
use core::mem::ManuallyDrop;

/// Preserve the low native word of a packed index on targets without blaze_int::idx.
#[cfg(target_pointer_width = "16")]
#[doc(hidden)]
#[inline]
pub const fn wide(index: u32) -> usize {
    let [lo, hi, ..] = index.to_le_bytes();
    usize::from_le_bytes([lo, hi])
}

#[inline]
fn low32(index: usize) -> u32 {
    Cast::<usize, u32>::truncate(index)
}

#[inline]
fn count64(count: usize) -> u64 {
    Cast::<usize, u64>::widen(count)
}

// Register cleanup immediately so errors release every completed column.
fn guarded<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
) -> LinearGuard<T, impl FnOnce(T) + 'a>
using alloc: Alloc<'a> {
    LinearGuard::new(value, move |value| value.drop_with(alloc))
}

/// Keep the original allocator for growth and teardown. Expose only the slice
/// so a caller cannot exchange buffers across allocators.
#[doc(hidden)]
#[blaze::covariant(T, A)]
pub struct ScratchVec<T, A: Allocator> {
    // Shield the linear owner without a callback type that would make T and A invariant.
    values: ManuallyDrop<cap::Vec<T>>,
    alloc: A,
}

impl<T, A: Allocator> Drop for ScratchVec<T, A> {
    fn drop(&mut self) {
        // Detach and free the buffer before Rust drops the allocator field.
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.values.clear_and_free(); }
    }
}

impl<T, A: Allocator> ScratchVec<T, A> {
    // Only the allocation-free initial state is constructed under ManuallyDrop.
    // No live linear buffer passes through ManuallyDrop::new at runtime.
    const EMPTY: ManuallyDrop<cap::Vec<T>> = ManuallyDrop::new(cap::Vec::new());

    pub fn new_in(alloc: A) -> Self {
        Self { values: Self::EMPTY, alloc }
    }

    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        let mut out = Self::new_in(alloc);
        let erased = Erased::new(&out.alloc);
        with alloc = erased.handle() { out.values.reserve_exact(capacity); }
        out
    }

    pub fn from_elem_in(value: T, len: usize, alloc: A) -> Self where T: Clone {
        let mut out = Self::with_capacity_in(len, alloc);
        out.resize(len, value);
        out
    }

    pub fn from_slice_in(slice: &[T], alloc: A) -> Self where T: Clone {
        let mut out = Self::with_capacity_in(slice.len(), alloc);
        out.extend_from_slice(slice);
        out
    }

    pub fn from_iter_in(iter: impl IntoIterator<Item = T>, alloc: A) -> Self {
        let mut out = Self::new_in(alloc);
        out.extend(iter);
        out
    }

    pub fn allocator(&self) -> &A { &self.alloc }
    pub fn as_slice(&self) -> &[T] { self.values.as_slice() }
    pub fn as_mut_slice(&mut self) -> &mut [T] { self.values.as_mut_slice() }
    pub fn clear(&mut self) { self.values.clear(); }
    pub fn truncate(&mut self, len: usize) { self.values.truncate(len); }
    pub fn pop(&mut self) -> Option<T> { self.values.pop() }
    pub fn remove_shift(&mut self, index: usize) -> T { self.values.remove_shift(index) }
    pub fn dedup(&mut self) where T: Copy + PartialEq { self.values.dedup(); }
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.values.retain_mut(|value| keep(value));
    }

    pub fn push(&mut self, value: T) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.values.push(value); }
    }

    pub fn insert_shift(&mut self, index: usize, value: T) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.values.insert_shift(index, value); }
    }

    pub fn reserve(&mut self, additional: usize) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.values.reserve(additional); }
    }

    pub fn resize(&mut self, len: usize, value: T) where T: Clone {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.values.resize(len, value); }
    }

    pub fn extend_from_slice(&mut self, slice: &[T]) where T: Clone {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.values.extend_from_slice(slice); }
    }
}

impl<T, A: Allocator> Extend<T> for ScratchVec<T, A> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.values.extend_from_iter(iter); }
    }
}

impl<T, A: Allocator> core::ops::Deref for ScratchVec<T, A> {
    type Target = [T];
    fn deref(&self) -> &[T] { self.as_slice() }
}

impl<T, A: Allocator> core::ops::DerefMut for ScratchVec<T, A> {
    fn deref_mut(&mut self) -> &mut [T] { self.as_mut_slice() }
}

impl<'a, T, A: Allocator> IntoIterator for &'a ScratchVec<T, A> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter() }
}

impl<'a, T, A: Allocator> IntoIterator for &'a mut ScratchVec<T, A> {
    type Item = &'a mut T;
    type IntoIter = core::slice::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter_mut() }
}

pub mod bits;
pub mod cert;
pub mod flow;
pub mod loans;
pub mod moves;
pub mod record;
pub mod semiring;
pub mod soundness_oracle;
pub mod suspend;
pub mod view_borrows;

#[cfg(test)]
mod dst_tests;
#[cfg(test)]
mod operand_order_tests;
#[cfg(test)]
mod place_mark_tests;
#[cfg(test)]
mod suspend_tests;
#[cfg(test)]
mod tests;

pub use flow::{
    Block, BorrowKind, Bound, Flow, FlowBuilder, FlowError, Loan, Local, Operand, Origin, Place,
    PlaceMark, Point, Proj, Span, Stmt, StmtKind, Value,
};
pub use loans::{BorrowFinding, Kept, LoanParts, LocalBorrowQueries, LocalBorrowState, TierOne};
pub use moves::{DropKind, MoveFinding, MoveFindingKind, MoveOut};
pub use record::{Checked, Record, check, check_named};
pub use suspend::{Saved, SavedPlan, saved, saved_plan};
pub use view_borrows::{
    FieldMask, ViewLoan, ViewLoanConflict, ViewLoanCounter, ViewLoanKind, ViewLoanSet,
};
