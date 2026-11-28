//! The atomics the lock-free stacks, pools and counters use: `core`'s, or under
//! `cfg(blaze_check)` the model checker's (docs/v2/plan/design/model-checker.md "The switch");
//! and the cells made once below every parking lock ([`Once`], blaze-own's spinning
//! `OnceCell` over this crate's [`OsYield`]).

#[cfg(not(blaze_check))]
pub(crate) use core::sync::atomic;

#[cfg(blaze_check)]
pub(crate) use blaze_check::sync::atomic;

use blaze_own::spin::{OnceCell, OnceCellError, OnceCellOpts, SPIN_ROUNDS, Stuck, Yield};

/// How a spinning wait of this crate gives its thread up: blaze-sys's `sched_yield` on Unix
/// (rule 75: the system call is blaze-sys's, named here once), the model checker's schedule
/// point under `cfg(blaze_check)`, and a spin hint where there is no scheduler to ask (Windows
/// until blaze-sys has `SwitchToThread`, wasm's one thread).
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
        let _ = blaze_sys::posix::proc::sched_yield();
        #[cfg(all(not(blaze_check), not(any(target_os = "linux", target_os = "macos"))))]
        core::hint::spin_loop();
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

#[cold]
#[inline(never)]
fn stuck_once(stuck: Stuck) -> ! {
    panic!(
        "blaze-mem: waited {} yields for `{}` while another thread made it: its maker never ended",
        stuck.rounds, stuck.name
    )
}
