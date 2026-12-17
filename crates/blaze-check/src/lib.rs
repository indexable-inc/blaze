//! blaze's model checker for lock-free code (docs/plan/design/model-checker.md).
//!
//! [`model`] explores thread interleavings using bounded DPOR. Loads choose among
//! coherent stores already executed in modification order. This excludes executions
//! such as load buffering with both reads observing later stores. Yielding advances
//! past previously read stale values. Spurious failure is bounded to once per thread
//! and source store for weak CAS, once per thread for park and once per thread and
//! condition variable for wait.
//!
//! Threads are coroutines on the calling OS thread, switched at atomic operations, locks,
//! join, park and yield. The shims ([`sync`], [`thread`], [`cell`], [`hint`],
//! [`thread_local!`]) have `std`'s API, so a crate switches to them with one `cfg(blaze_check)`
//! module; outside a model they do what `std`'s do. A finding (a panic in any thread, a data race
//! on an [`cell::UnsafeCell`], a deadlock, an execution that never ends) stops the model with
//! the seed and the schedule, which `CHECK_REPLAY` runs again.
//!
//! Why this crate is on `std` (D170 exempts the model checker from C1). Three uses of `std`
//! stay, and every other path names `core`: (1) the modelled subject: the shims' public types
//! mirror `std::sync`, `std::thread` and `std::thread_local!` and hold, or re-export, `std`'s own
//! (`Arc`, `Weak`, the lock results, `io::Result`, `thread::Result`, `Instant` in `lot`'s API),
//! which outside a model do what `std`'s do; (2) the carrier: real OS threads, `std`'s locks and
//! once cells under the shims, `catch_unwind` on a coroutine's stack, the thread-locals that hold
//! the runtime, and the `CHECK_*` environment the [`Builder`] reads; (3) the bookkeeping's
//! collections (`Vec`, `Box`, `String`, `Rc`, `VecDeque`, `BTreeMap`), because blaze-own,
//! blaze-hash, blaze-spin and bstd all depend on this crate (under `cfg(blaze_check)`) so their
//! own code can be model-checked, and depending back on any of them is a cycle. The root is not
//! `#![no_std]`: with `extern crate std;` it would only trade the prelude for named `std` imports.

#![deny(unsafe_code)]
#![feature(allocator_ext)]
#![feature(register_tool)]
#![register_tool(blaze)]

pub mod cell;
mod clock;
#[expect(unsafe_code, reason = "stack switching and OS fiber ownership are confined to coro")]
mod coro;
mod explore;
mod held;
pub mod hint;
pub mod linear;
mod path;
mod rng;
mod rt;
pub mod sync;
pub mod thread;

#[cfg(test)]
mod tests;

/// Stored object and schedule indices fit on every model checker host.
#[inline]
fn index(value: u32) -> usize {
    usize::try_from(value).unwrap_or_else(|_| fail("blaze-check: index exceeds address space"))
}

/// Deliver a finding at a boundary whose contract requires unwinding, such as
/// `model` or an infallible std shim. Keep the string payload for catch_unwind.
#[cold]
#[track_caller]
pub(crate) fn fail(message: impl Into<String>) -> ! {
    let message: String = message.into();
    std::panic::panic_any(message)
}

pub use clock::MAX_THREADS;
pub use explore::{Builder, model};
pub use explore::search::{
    Found, PriorityBudget, Refused, Runs, SCHEDULE_LINE, SCHEDULE_VERSION, Searched, Strategy,
    priority_runs,
};
pub use thread::thread_local_slot;
