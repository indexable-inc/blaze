//! Windows' waits: `GetQueuedCompletionStatusEx` for the IOCP driver, `WaitForSingleObject`
//! for one handle, and a sleep.

use core::sync::atomic::{AtomicU32, AtomicU64};
use std::{convert::Infallible, io, time::Duration};

use blaze_sys::windows::{
    Bool, Handle,
    foundation::{GetLastError, WAIT_ABANDONED, WAIT_FAILED, WAIT_OBJECT_0, WAIT_TIMEOUT},
    io::{GetQueuedCompletionStatusEx, OVERLAPPED_ENTRY},
    threading::{INFINITE, Sleep, WaitForSingleObject},
};

use super::{Clock, Deadline, Once, WaitError, Waited, until};

/// A wait's time left in milliseconds, rounded up so a wait shorter than a millisecond is not
/// a spin, below `INFINITE`; `INFINITE` for no limit.
fn ms(left: Option<Duration>) -> u32 {
    match left {
        None => INFINITE,
        Some(left) => {
            let ms = u32::try_from(left.as_millis() + u128::from(left.subsec_nanos() % 1_000_000 != 0));
            ms.map_or(INFINITE - 1, |ms| ms.min(INFINITE - 1))
        }
    }
}

/// Up to `entries.len()` packets of the completion port `port`, waiting for the first until
/// `deadline` on `clock` (forever for `None`): `Ready` with how many came.
pub(crate) fn completions(
    what: &'static str,
    port: Handle,
    entries: &mut [OVERLAPPED_ENTRY],
    deadline: Option<Deadline>,
    clock: &impl Clock,
) -> Result<Waited<usize>, WaitError> {
    let room = u32::try_from(entries.len()).unwrap_or(u32::MAX);
    until(what, clock, deadline, |left| {
        let mut got = 0;
        let ok = take(port, entries, room, &mut got, ms(left));
        if ok.is_true() {
            return Ok(match got {
                0 => Once::Spurious,
                got if got <= room => Once::Ready(usize::try_from(got).map_err(|_| {
                    io::Error::other("GetQueuedCompletionStatusEx: count exceeds usize")
                })?),
                _ => return Err(io::Error::other("GetQueuedCompletionStatusEx: count exceeds buffer")),
            });
        }
        // SAFETY: reads this thread's last error, which the call just set.
        match unsafe { GetLastError() } {
            WAIT_TIMEOUT => Ok(Once::TimedOut),
            _ => Err(io::Error::last_os_error()),
        }
    })
}

/// One `GetQueuedCompletionStatusEx`, not alertable (so no APC ends it).
#[expect(
    clippy::disallowed_methods,
    reason = "the one take of `wait::completions`, its timeout recomputed from the deadline"
)]
fn take(port: Handle, entries: &mut [OVERLAPPED_ENTRY], room: u32, got: &mut u32, ms: u32) -> Bool {
    // SAFETY: room for `room` entries (at most `entries.len()`) and a count to write; a port
    // that is not open is an error the call returns.
    unsafe { GetQueuedCompletionStatusEx(port, entries.as_mut_ptr(), room, got, ms, Bool::FALSE) }
}

/// Waits for `handle` (a process, an event) to be signaled, until `deadline` on `clock`
/// (forever for `None`). An abandoned mutex counts as signaled.
pub fn signaled(
    what: &'static str,
    handle: Handle,
    deadline: Option<Deadline>,
    clock: &impl Clock,
) -> Result<Waited<()>, WaitError> {
    until(what, clock, deadline, |left| match wait_one(handle, ms(left)) {
        WAIT_OBJECT_0 | WAIT_ABANDONED => Ok(Once::Ready(())),
        WAIT_TIMEOUT => Ok(Once::TimedOut),
        WAIT_FAILED => Err(io::Error::last_os_error()),
        // alloc: an error.
        other => Err(io::Error::other(format!("WaitForSingleObject returned {other:#x}"))),
    })
}

/// One `WaitForSingleObject`.
#[expect(
    clippy::disallowed_methods,
    reason = "the one wait of `wait::signaled`, its timeout recomputed from the deadline"
)]
fn wait_one(handle: Handle, ms: u32) -> u32 {
    // SAFETY: a handle of the caller's; one that is not open is an error the call returns.
    unsafe { WaitForSingleObject(handle, ms) }
}

/// Sleeps until `deadline` on `clock`, each call a `Sleep` of what is left, rounded up to a
/// millisecond; one that ends before the deadline on `clock` sleeps again for what is left.
pub fn sleep_until(
    what: &'static str,
    deadline: Deadline,
    clock: &impl Clock,
) -> Result<(), WaitError> {
    let waited = until(what, clock, Some(deadline), |left| -> io::Result<Once<Infallible>> {
        sleep(ms(Some(left.unwrap_or_default())));
        Ok(Once::TimedOut)
    })?;
    match waited {
        Waited::Ready(never) => match never {},
        Waited::Deadline => Ok(()),
    }
}

/// One `Sleep`.
#[expect(
    clippy::disallowed_methods,
    reason = "the one sleep of `wait::sleep_until`, its length recomputed from the deadline"
)]
fn sleep(ms: u32) {
    // SAFETY: blocks this thread; no memory is passed.
    unsafe { Sleep(ms) }
}

/// Sleeps while the low 32 bits of `word` hold `expected`, until [`wake_shared`] or `deadline`
/// on `clock`, using `WaitOnAddress` (`blaze_sys::windows::park`) with recomputed timeouts.
pub(crate) fn wait_shared(
    what: &'static str,
    word: &core::sync::atomic::AtomicU64,
    expected: u32,
    deadline: Deadline,
    clock: &impl Clock,
) -> Result<Waited<()>, WaitError> {
    const {
        assert!(
            cfg!(target_endian = "little"),
            "low 32 bits of AtomicU64 must sit at offset 0 for WaitOnAddress"
        );
    }
    // SAFETY: `word` is an aligned 8-byte `AtomicU64` on little-endian Windows, so its low
    // 4 bytes form a valid aligned `AtomicU32` for `WaitOnAddress`.
    let low = unsafe { &*(word as *const AtomicU64).cast::<AtomicU32>() };
    until(what, clock, Some(deadline), |left| {
        match blaze_sys::windows::park(low, expected, ms(left)) {
            Ok(blaze_sys::windows::ParkOutcome::Woken) => Ok(Once::Ready(())),
            Ok(blaze_sys::windows::ParkOutcome::TimedOut) => Ok(Once::TimedOut),
            Err(win) => Err(io::Error::from_raw_os_error(i32::from_ne_bytes(win.code().to_ne_bytes()))),
        }
    })
}

/// Wakes every thread sleeping in [`wait_shared`] on `word` via `WakeByAddressAll`.
pub(crate) fn wake_shared(word: &core::sync::atomic::AtomicU64) {
    const {
        assert!(
            cfg!(target_endian = "little"),
            "low 32 bits of AtomicU64 must sit at offset 0 for WakeByAddressAll"
        );
    }
    // SAFETY: `word` is an aligned 8-byte `AtomicU64` on little-endian Windows; its low 4
    // bytes are the exact address passed to `WaitOnAddress` in `wait_shared`.
    let low = unsafe { &*(word as *const AtomicU64).cast::<AtomicU32>() };
    blaze_sys::windows::unpark_all(low);
}
