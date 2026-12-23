//! The atomics the stacks, pools and counters use: `core`'s, or under
//! `cfg(blaze_check)` the model checker's (docs/plan/design/model-checker.md "The switch");
//! and the cells made once below every parking lock ([`Once`], blaze-own's spinning
//! `OnceCell` over this crate's [`OsYield`]).

#[cfg(not(blaze_check))]
pub(crate) use core::sync::atomic;

#[cfg(blaze_check)]
pub(crate) use blaze_check::sync::atomic;

use blaze_own::spin::{OnceCell, OnceCellError, OnceCellOpts, SPIN_ROUNDS, Stuck, Yield};

/// Roll back a pending allocator operation on error or unwind. Stage 0 lacks
/// core's DropGuard. Our tokens are Copy, so disarming never needs unsafe moves.
#[must_use]
pub(crate) struct DropGuard<T: Copy, F: FnOnce(T)> {
    token: T,
    rollback: Option<F>,
}

impl<T: Copy, F: FnOnce(T)> DropGuard<T, F> {
    pub(crate) fn new(token: T, rollback: F) -> Self {
        Self { token, rollback: Some(rollback) }
    }

    pub(crate) fn dismiss(mut self) -> T {
        self.rollback = None;
        self.token
    }
}

impl<T: Copy, F: FnOnce(T)> core::ops::Deref for DropGuard<T, F> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.token
    }
}

impl<T: Copy, F: FnOnce(T)> core::ops::DerefMut for DropGuard<T, F> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.token
    }
}

impl<T: Copy, F: FnOnce(T)> Drop for DropGuard<T, F> {
    fn drop(&mut self) {
        if let Some(rollback) = self.rollback.take() {
            rollback(self.token);
        }
    }
}

/// How a spinning wait of this crate gives its thread up: blaze-sys's `sched_yield` on Unix
/// (rule 75: the system call is blaze-sys's, named here once), the model checker's schedule
/// point under `cfg(blaze_check)`, and nothing where there is no scheduler to ask (Windows until
/// blaze-sys has `SwitchToThread`, wasm's one thread).
#[derive(Clone, Copy)]
pub(crate) struct OsYield;

impl Yield for OsYield {
    #[inline]
    fn yield_now(&self) {
        #[cfg(blaze_check)]
        blaze_check::thread::yield_now();
        // A refused yield (a seccomp filter) leaves the thread running: the wait spins on, and
        // its bound still ends it.
        #[cfg(all(not(blaze_check), any(target_os = "linux", target_os = "macos")))]
        if blaze_sys::posix::proc::sched_yield().is_err() {
            core::hint::spin_loop();
        }
        // Elsewhere nothing to ask: the wait's own spins are the whole back-off.
    }
}

/// A value made once, by its first asker, std's `OnceLock` below every parking lock: blaze-own's
/// [`OnceCell`] waiting by [`OsYield`].
pub(crate) type Once<T> = OnceCell<T, OsYield>;

/// An empty [`Once`] named `name` (what its [`Stuck`] says). Const: a `static` table of them is
/// a constant.
pub(crate) const fn once<T>(name: &'static str) -> Once<T> {
    OnceCell::new(OnceCellOpts { name, yielder: OsYield, rounds: SPIN_ROUNDS })
}

/// Install the first value and return the winner. Only a stuck waiter can fail.
pub(crate) fn set_once<T>(cell: &Once<T>, value: T) -> &T {
    match once_value(cell.get_or_try_init(|| Ok::<T, core::convert::Infallible>(value))) {
        Ok(stored) => stored,
        Err(never) => match never {},
    }
}

/// The value or the maker's own error, from what [`OnceCell::get_or_try_init`] gave (named
/// apart from the allocators' own `made` lookups). A wait
/// that reached its bound is a maker that never ended (a reservation that waits on its own cell):
/// a bug, which stops the job naming the cell (rule 20), as a root's stuck class lock does.
#[inline]
pub(crate) fn once_value<T, E>(got: Result<T, OnceCellError<E>>) -> Result<T, E> {
    match got {
        Ok(value) => Ok(value),
        Err(OnceCellError::Failed(error)) => Err(error),
        Err(OnceCellError::Stuck(stuck)) => stuck_once(stuck),
    }
}

/// Ends the process now, no destructor run: for the few states no job's failure can contain (a
/// count past its bound, which is wrong for every owner; a free list that would hand one range to
/// two owners). Use blaze-sys on Linux, macOS and Windows, a trap on wasm and the
/// standard library's abort on other targets.
#[cold]
#[inline(never)]
pub(crate) fn abort() -> ! {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        blaze_sys::posix::signal::abort()
    }
    #[cfg(windows)]
    {
        // Even a failed TerminateProcess must not unwind past a refcount overflow.
        blaze_sys::windows::threading::abort()
    }
    #[cfg(all(not(any(target_os = "linux", target_os = "macos", windows)), target_arch = "wasm64"))]
    {
        core::arch::wasm64::unreachable()
    }
    #[cfg(all(not(any(target_os = "linux", target_os = "macos", windows)), target_arch = "wasm32"))]
    {
        core::arch::wasm32::unreachable()
    }
    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        windows,
        target_arch = "wasm32",
        target_arch = "wasm64",
    )))]
    {
        std::process::abort()
    }
}

#[cold]
#[inline(never)]
fn stuck_once(stuck: Stuck) -> ! {
    panic!(
        "blaze-mem: waited {} yields for `{}` while another thread made it: its maker never ended",
        stuck.rounds, stuck.name
    )
}
