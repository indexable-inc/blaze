//! blaze's concurrent queues (AGENTS.md rule standard-structures), the one home of each:
//!
//! - [`ArrayQueue`]: bounded, many producers and many consumers, a ring of slots each with a
//!   stamp (Vyukov's bounded queue, as `crossbeam-queue`'s). A push or a pop is one
//!   compare-and-swap of the tail or the head and one release store of the slot's stamp; a
//!   full ring refuses a push and hands the value back.
//! - [`SegQueue`]: unbounded, many producers and many consumers, a linked list of blocks of
//!   `CAP` slots (31 by default, as `crossbeam-queue`'s). A push or a pop is one
//!   compare-and-swap of the tail or the head; a block is freed by the last of its readers,
//!   which the slots' `READ` and `DESTROY` bits decide with no epoch or hazard pointer.
//!
//! Orderings, in one line: the head and tail move by `SeqCst` compare-and-swaps (so the
//! emptiness and fullness checks, a `SeqCst` fence and a relaxed load of the other end, see a
//! single order), a slot's value is published by a `Release` store or `fetch_or` of its stamp
//! or state and taken by an `Acquire` load of it, and a block is linked and published with
//! `Release` and found with `Acquire`.
//!
//! Both use bounded waits for publication and for outstanding cursor snapshots at
//! counter rollover or before retiring a segment. A waiting receiver is a channel's
//! (`blaze_core::chan` in blaze-core, which wraps these). A crate of its own, below blaze-core, so that every crate that hands a
//! value between threads (the allocator's, the launcher's runtime) has the same two.
//!
//! Memory: each queue is generic over its allocator `A` with no default (D170 C1), named at
//! construction (`ArrayQueue::new_in(cap, alloc)`, `SegQueue::new_in(alloc)`); a queue shared
//! between threads takes an allocator that is `Send + Sync` (a `SharedAlloc`). The forms that
//! took the global heap (`ArrayQueue::new`, `SegQueue::new`, `SegQueue::default`) stay for the
//! callers of this wave only, on the `Global` instantiation, and are deprecated: their
//! replacement is the `new_in` form. Their callers (2026-11-20): blaze-core chan.rs, cgroup.rs
//! and host.rs; blaze-graph par.rs, arena.rs and pump/table.rs; blaze-launch-rt table.rs.
//!
//! Under `--cfg blaze_check` the atomics are the model checker's and every slot's value is a
//! tracked place, so a race on it, or a read of it after its block is freed, is a finding;
//! `tests.rs` checks each queue and plants a bug in each the model must catch, through the
//! [`QueuePlant`] seam (`blaze_own::planted`, D165): shipped code passes `NoPlant`.

#![no_std]
#![feature(allocator_api)]
// `#![blaze::trust]` below names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// No IO, no clock, no environment: atomics and the allocator it is handed (the spins are
// blaze-spin's one bounded spin).
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
// Not yet `blaze::std_use`: `extern crate alloc` stays for the deprecated `Global` constructors
// (`ArrayQueue::new`, `SegQueue::new`, `SegQueue::default`) while their callers across the
// workspace (listed above) port to `new_in`.
#![blaze::trust(
    unsafe,
    reason = "a slot's value is written by the one push its stamp or state gives the slot to and read by the one pop it then gives it to, and a block is freed by the one reader the slots' bits name last"
)]
#![expect(
    unsafe_code,
    reason = "a slot's value is reached through its stamp or state: each `unsafe` says what orders it"
)]

// The deprecated `Global` forms alone (the module doc); nothing else names `alloc`.
extern crate alloc;
#[cfg(test)]
extern crate std;

mod array;
mod seg;
mod sync;

#[cfg(test)]
mod tests;

pub use self::{array::ArrayQueue, seg::SegQueue};

use sync::atomic::{AtomicUsize, Ordering};
use blaze_spin::SpinWait;

/// A delayed CAS must never see its index recycled with a different slot stamp
/// or block pointer. Count snapshots on each end separately. Before recycling
/// an index (or retiring a block inspected before CAS), close admission and
/// drain older snapshots. No allocation or user code runs under a snapshot.
struct Snapshots(AtomicUsize);

const CLOSED: usize = 1 << (usize::BITS - 1);

struct Snapshot<'a> {
    state: &'a AtomicUsize,
    release: usize,
}

impl Snapshots {
    const fn new() -> Self {
        Self(AtomicUsize::new(0))
    }

    fn pin(&self) -> Snapshot<'_> {
        loop {
            let count = self.0.load(Ordering::Relaxed);
            if count >= CLOSED - 1 {
                SpinWait::until("queue snapshots to reopen", || {
                    self.0.load(Ordering::Relaxed) < CLOSED - 1
                });
            } else if self.0.compare_exchange_weak(
                count, count + 1, Ordering::Acquire, Ordering::Relaxed,
            ).is_ok() {
                return Snapshot { state: &self.0, release: 1 };
            }
        }
    }
}

impl Snapshot<'_> {
    /// A competing closer must release its own pin and retry from a fresh index.
    fn try_close(&mut self) -> bool {
        if self.state.fetch_or(CLOSED, Ordering::AcqRel) & CLOSED != 0 {
            return false;
        }
        self.release = CLOSED + 1;
        SpinWait::until("older queue snapshots", || {
            self.state.load(Ordering::Acquire) == CLOSED + 1
        });
        true
    }
}

impl Drop for Snapshot<'_> {
    fn drop(&mut self) {
        // Also reopens admission if the bounded wait unwinds.
        #[cfg(not(blaze_check))]
        self.state.fetch_sub(self.release, Ordering::Release);
        #[cfg(blaze_check)]
        {
            let mut count = self.state.load(Ordering::Relaxed);
            loop {
                match self.state.compare_exchange_weak(
                    count,
                    count - self.release,
                    Ordering::Release,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => break,
                    Err(now) => count = now,
                }
            }
        }
    }
}

/// Both queues advance their cleanup cursor before calling user code. If a destructor
/// panics, resume once at the next value while the queue and its allocator are still live.
fn drain_on_unwind(mut drain: impl FnMut()) {
    struct Resume<'a, F: FnMut()>(&'a mut F);
    impl<F: FnMut()> Drop for Resume<'_, F> {
        fn drop(&mut self) {
            (self.0)();
        }
    }

    let guard = Resume(&mut drain);
    (guard.0)();
    core::mem::forget(guard);
}

/// The owning iterators, as crossbeam's queues have them.
pub mod iter {
    pub use crate::{array::IntoIter as ArrayIntoIter, seg::IntoIter as SegIntoIter};
}

/// A value padded to 128 bytes, the pair of lines arm64 and x86 prefetch together: the head
/// and the tail are written by different threads and must not share a line.
#[repr(align(128))]
struct Padded<T>(T);

impl<T> core::ops::Deref for Padded<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

/// The safeguards a model test removes, to see the model catch the removal: the plants of the
/// [`Planted`](blaze_own::planted::Planted) seam the queues' inner forms take. Shipped code
/// passes `NoPlant`, whose `has` is `false`, so every plant branch folds away.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum QueuePlant {
    /// The queues as they are.
    #[cfg_attr(not(test), expect(dead_code, reason = "named by the model tests alone"))]
    None,
    /// [`ArrayQueue`]'s push publishes its slot with a relaxed store: a pop reads the value
    /// with nothing ordering the write before it (a race).
    RelaxedPublish,
    /// [`SegQueue`]'s pop of a block's last slot frees the block without asking its other
    /// readers: one still reading its value reads freed memory.
    FreeUnasked,
}

impl blaze_own::planted::Plants for QueuePlant {}
