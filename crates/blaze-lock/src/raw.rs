//! The bottom of blaze's locks: a mutex, a reader-writer lock and a condition, each on one or
//! two 32-bit words that threads wait on in the kernel (a futex on Linux,
//! `os_sync_wait_on_address` on macOS, and `WaitOnAddress` on Windows). [`super::Lock`], [`super::ReadLock`] and
//! [`super::Signal`] are these with a name and the profile's records; nothing else in the tree
//! takes them (rule standard-structures).
//!
//! - [`Mutex`]: one word, 0 free, 1 held, 2 held with waiters (Drepper's "Futexes are tricky",
//!   mutex 3, as std's futex mutex). An uncontended acquire is one compare-and-swap (acquire),
//!   a release one swap (release) and, only when the word said 2, one wake of one waiter. A
//!   contended acquire spins a few rounds ([`blaze_spin::SpinWait::pause`]) while the holder
//!   may be about to let go, then marks the word 2 and sleeps on it.
//! - [`RwLock`]: readers count in the low 30 bits of the state word, with all set for a
//!   writer. Two bits flag waiters. Writers sleep on a sequence word and a separate count
//!   keeps new readers out until the last queued writer acquires or withdraws.
//! - [`Cond`]: a sequence word. A wait reads it under the lock, lets the lock go and sleeps
//!   while it still holds that value; a notify adds one to it and wakes one waiter or all.
//!
//! Orderings, in one line: every acquire that takes a lock is an `Acquire` read-modify-write
//! and every release a `Release` one, so a holder's writes happen before the next holder's
//! reads; the waiting bits and the condition's sequence are `Relaxed`, ordered by the lock's
//! own word and by the kernel's compare-and-block, which reads the word in the same step as it
//! sleeps.
//!
//! Under `--cfg blaze_check` the atomics are the model checker's and a word's wait is a model
//! mutex and condition variable beside it (the kernel's compare-and-block, as the model sees
//! it), so every interleaving of these protocols is explored; `raw/tests.rs` checks each with a
//! planted bug ([`Plant`]) the model must catch.

#![expect(
    unsafe_code,
    reason = "a lock's data is reached through its word: each `unsafe` says what the word orders"
)]

use core::{
    cell::UnsafeCell,
    fmt,
    ops::{Deref, DerefMut},
    time::Duration,
};

#[cfg(not(blaze_check))]
use blaze_spin::SpinWait;

// Under `--cfg blaze_check`, the model checker's atomics; otherwise core's.
#[cfg(not(blaze_check))]
use core::sync::atomic::{AtomicU32, Ordering};

#[cfg(blaze_check)]
use blaze_check::sync::atomic::{AtomicU32, Ordering};

#[cfg(test)]
mod tests;

/// A safeguard of the protocols here that a model test removes, to see that the model catches
/// the removal. Production code passes [`Plant::None`], a constant the branch folds away.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// A [`Mutex`] release that finds the word contended (2) wakes no one: the waiter asleep
    /// on it sleeps on.
    #[cfg(test)]
    ReleaseUnwoken,
    /// A [`RwLock`]'s write release wakes no one when only readers wait: they sleep on.
    #[cfg(test)]
    ReadersUnwoken,
    /// A [`Cond`] notify wakes without moving the sequence: a waiter that read it and let the
    /// lock go, but is not yet asleep, sleeps through the notify.
    #[cfg(test)]
    SequenceUnmoved,
}

// --- Monotonic clock (no_std, via blaze-sys) --------------------------------------------------

#[cfg(target_os = "macos")]
mod macos_clock {
    #![forbid(unsafe_code)]

    use core::sync::atomic::{AtomicU64, Ordering};

    /// Mach's timebase, cached once: `(numer << 32) | denom`, 0 until read.
    static TIMEBASE: AtomicU64 = AtomicU64::new(0);

    pub(super) fn timebase() -> (u32, u32) {
        let known = TIMEBASE.load(Ordering::Relaxed);
        if known != 0 {
            let [a, b, c, d, e, f, g, h] = known.to_be_bytes();
            return (u32::from_be_bytes([a, b, c, d]), u32::from_be_bytes([e, f, g, h]));
        }
        let tb = match blaze_sys::macos_proc::mach_timebase() {
            Ok(tb) => tb,
            Err(err) => super::word_failure("mach_timebase_info", err),
        };
        // mach_timebase rejects either zero term before returning Ok.
        TIMEBASE.store((u64::from(tb.numer) << 32) | u64::from(tb.denom), Ordering::Relaxed);
        (tb.numer, tb.denom)
    }

    pub(super) fn now_ticks() -> u64 {
        blaze_sys::macos_kernel::MachTime::now().0
    }

    pub(super) fn now_ns() -> u64 {
        let (numer, denom) = timebase();
        let ticks = now_ticks();
        let ns = u128::from(ticks) * u128::from(numer) / u128::from(denom);
        u64::try_from(ns).unwrap_or(u64::MAX)
    }

    #[cfg(not(blaze_check))]
    pub(super) fn deadline_ticks(within: core::time::Duration) -> u64 {
        let (numer, denom) = timebase();
        let scaled = within.as_nanos().saturating_mul(u128::from(denom));
        let divisor = u128::from(numer);
        let ticks = scaled / divisor + u128::from(scaled % divisor != 0);
        now_ticks().saturating_add(u64::try_from(ticks).unwrap_or(u64::MAX))
    }
}

#[cfg(target_os = "windows")]
mod windows_clock {
    #![forbid(unsafe_code)]

    use core::sync::atomic::{AtomicU64, Ordering};

    /// Cached `QueryPerformanceFrequency` ticks per second (constant after boot), 0 until read.
    static FREQ: AtomicU64 = AtomicU64::new(0);

    pub(super) fn frequency() -> u64 {
        let known = FREQ.load(Ordering::Relaxed);
        if known != 0 {
            return known;
        }
        let raw = match blaze_sys::windows::system::query_performance_frequency() {
            Ok(raw) if raw > 0 => raw,
            Ok(raw) => crate::fatal(format_args!(
                "blaze-lock: QueryPerformanceFrequency returned non-positive frequency {raw}"
            )),
            Err(err) => crate::fatal(format_args!(
                "blaze-lock: QueryPerformanceFrequency failed with Windows error {}", err.code()
            )),
        };
        let freq = raw.unsigned_abs();
        FREQ.store(freq, Ordering::Relaxed);
        freq
    }

    pub(super) fn now_ns() -> u64 {
        let freq = frequency();
        let ticks = match blaze_sys::windows::system::query_performance_counter() {
            Ok(raw) if raw >= 0 => raw.unsigned_abs(),
            Ok(raw) => crate::fatal(format_args!("blaze-lock: negative QueryPerformanceCounter {raw}")),
            Err(err) => crate::fatal(format_args!(
                "blaze-lock: QueryPerformanceCounter failed with Windows error {}", err.code()
            )),
        };
        let ns = u128::from(ticks) * 1_000_000_000u128 / u128::from(freq);
        u64::try_from(ns).unwrap_or(u64::MAX)
    }
}

#[cfg(target_os = "linux")]
fn monotonic_time() -> Duration {
    let stamp = match blaze_sys::linux::clock_gettime(blaze_sys::linux::ClockId::Monotonic) {
        Ok(stamp) => stamp,
        Err(err) => word_failure("clock_gettime(CLOCK_MONOTONIC)", err),
    };
    match stamp.to_duration() {
        Some(time) => time,
        None => crate::fatal(format_args!("blaze-lock: invalid CLOCK_MONOTONIC timespec {stamp:?}")),
    }
}

/// Monotonic nanoseconds from an unspecified origin: read only on contended slow paths and
/// timed waits, never on an uncontended lock acquire/release.
pub(crate) fn monotonic_ns() -> u64 {
    #[cfg(target_os = "linux")]
    {
        u64::try_from(monotonic_time().as_nanos()).unwrap_or(u64::MAX)
    }
    #[cfg(target_os = "macos")]
    {
        macos_clock::now_ns()
    }
    #[cfg(target_os = "windows")]
    {
        windows_clock::now_ns()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", target_os = "windows")))]
    {
        0
    }
}

// --- Word -------------------------------------------------------------------------------------

/// A word threads sleep on while it holds a value, and the wake of one of them or of all.
pub struct Word {
    pub value: AtomicU32,
    /// The model's compare-and-block: a model lock the compare is made under and a model
    /// condition the sleep is.
    #[cfg(blaze_check)]
    model: (blaze_check::sync::Mutex<()>, blaze_check::sync::Condvar),
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[cold]
fn word_failure(operation: &str, err: blaze_sys::Errno) -> ! {
    crate::fatal(format_args!("blaze-lock: {operation} failed with errno {}", err.raw()))
}

impl Word {
    pub const fn new(value: u32) -> Word {
        Word {
            value: AtomicU32::new(value),
            #[cfg(blaze_check)]
            model: (blaze_check::sync::Mutex::new(()), blaze_check::sync::Condvar::new()),
        }
    }

    /// Sleeps while the word holds `expected`, for at most `within` (no limit for `None`):
    /// whether `within` passed. It may return early with nothing (the caller looks again).
    /// Unrecoverable kernel failures are fatal and name the operation and errno.
    #[cfg(all(not(blaze_check), target_os = "linux"))]
    pub fn wait(&self, expected: u32, within: Option<Duration>) -> bool {
        use blaze_sys::{
            Errno, Timespec,
            linux::{FUTEX_ANY, futex_wait_bitset},
        };
        let deadline = within.map(|left| Timespec::from_duration(monotonic_time().saturating_add(left)));
        loop {
            match futex_wait_bitset(&self.value, expected, deadline, FUTEX_ANY) {
                Ok(()) | Err(Errno::Again) => return false,
                Err(Errno::TimedOut) => return true,
                Err(Errno::Intr) => continue,
                Err(err) => word_failure("futex_wait_bitset", err),
            }
        }
    }

    #[cfg(all(not(blaze_check), target_os = "linux"))]
    pub fn wake(&self, all: bool) {
        let count = if all { u32::MAX >> 1 } else { 1 };
        if let Err(err) = blaze_sys::linux::futex_wake(&self.value, count) {
            word_failure("futex_wake", err);
        }
    }

    #[cfg(all(not(blaze_check), target_os = "macos"))]
    pub fn wait(&self, expected: u32, within: Option<Duration>) -> bool {
        use core::ffi::c_void;

        use blaze_sys::{
            Errno,
            macos::cold::os_sync_wait_on_address,
            macos_kernel::{Calls, MachTime, Public},
        };

        const PRIVATE: u32 = 0;
        const WORD: usize = core::mem::size_of::<u32>();

        let addr = self.value.as_ptr().cast::<c_void>();
        let value = u64::from(expected);
        let deadline = within.map(macos_clock::deadline_ticks);
        loop {
            let err = match deadline {
                Some(at) => match Public.wait(&self.value, expected, MachTime(at)) {
                    Ok(()) => return false,
                    Err(err) => err,
                },
                None => {
                    // SAFETY: as_ptr preserves the aligned AtomicU32 address.
                    // &self keeps all four bytes live until the synchronous
                    // compare-and-wait returns. The OS retains no pointer.
                    if unsafe { os_sync_wait_on_address(addr, value, WORD, PRIVATE) } >= 0 {
                        return false;
                    }
                    blaze_sys::posix::signal::errno()
                }
            };
            if err == Errno::TimedOut {
                return true;
            }
            if !matches!(err, Errno::Intr | Errno::NoMem | Errno::Fault) {
                word_failure("os_sync_wait_on_address", err);
            }
        }
    }

    #[cfg(all(not(blaze_check), target_os = "macos"))]
    pub fn wake(&self, all: bool) {
        use core::ffi::c_void;

        use blaze_sys::macos::cold::os_sync_wake_by_address_all;
        use blaze_sys::macos_kernel::{Calls, Public};

        const PRIVATE: u32 = 0;
        const WORD: usize = core::mem::size_of::<u32>();

        if !all {
            if let Err(err) = Public.wake(&self.value) {
                word_failure("os_sync_wake_by_address_any", err);
            }
            return;
        }
        let addr = self.value.as_ptr().cast::<c_void>();
        // SAFETY: &self keeps the same aligned four-byte atomic used by wait
        // alive throughout this private wake. The OS uses only its address.
        let got = unsafe { os_sync_wake_by_address_all(addr, WORD, PRIVATE) };
        if got < 0 {
            let err = blaze_sys::posix::signal::errno();
            if err != blaze_sys::Errno::NoEnt {
                word_failure("os_sync_wake_by_address", err);
            }
        }
    }

    #[cfg(all(not(blaze_check), target_os = "windows"))]
    pub fn wait(&self, expected: u32, within: Option<Duration>) -> bool {
        use blaze_sys::windows::{ParkOutcome, park, threading::INFINITE};

        // Chunk finite waits below INFINITE and round sub-millisecond waits up.
        // A zero timeout still compares the word once.
        const MAX_FINITE_MS: u32 = INFINITE - 1;
        let mut remaining = within.map(|limit| {
            let ns = limit.as_nanos();
            ns / 1_000_000 + u128::from(ns % 1_000_000 != 0)
        });
        loop {
            let step = remaining.map_or(INFINITE, |ms| {
                u32::try_from(ms).unwrap_or(MAX_FINITE_MS).min(MAX_FINITE_MS)
            });
            match park(&self.value, expected, step) {
                Ok(ParkOutcome::Woken) => return false,
                Ok(ParkOutcome::TimedOut) => match remaining {
                    None => return false,
                    Some(ms) if ms <= u128::from(step) => return true,
                    Some(ms) => remaining = Some(ms - u128::from(step)),
                },
                Err(err) => crate::fatal(format_args!(
                    "blaze-lock: WaitOnAddress failed with Windows error {}", err.code()
                )),
            }
        }
    }

    #[cfg(all(not(blaze_check), target_os = "windows"))]
    pub fn wake(&self, all: bool) {
        if all {
            blaze_sys::windows::unpark_all(&self.value);
        } else {
            blaze_sys::windows::unpark(&self.value);
        }
    }

    /// Targets without a futex/address wait: spin-pause and let the caller's loop re-check.
    #[cfg(all(not(blaze_check), not(any(target_os = "linux", target_os = "macos", target_os = "windows"))))]
    pub fn wait(&self, expected: u32, within: Option<Duration>) -> bool {
        if self.value.load(Ordering::Relaxed) != expected {
            return false;
        }
        if within.is_some() {
            return true;
        }
        core::hint::spin_loop();
        false
    }

    #[cfg(all(not(blaze_check), not(any(target_os = "linux", target_os = "macos", target_os = "windows"))))]
    pub fn wake(&self, all: bool) {
        _ = all;
    }

    #[cfg(blaze_check)]
    pub fn wait(&self, expected: u32, within: Option<Duration>) -> bool {
        let (lock, cond) = &self.model;
        let held = lock.lock().unwrap_or_else(|e| e.into_inner());
        // The kernel's compare, in the step that blocks: a wake after it finds the sleeper.
        if self.value.load(Ordering::Relaxed) != expected {
            return false;
        }
        match within {
            None => {
                drop(cond.wait(held).unwrap_or_else(|e| e.into_inner()));
                false
            }
            Some(within) => {
                let (held, timed) =
                    cond.wait_timeout(held, within).unwrap_or_else(|e| e.into_inner());
                drop(held);
                timed.timed_out()
            }
        }
    }

    #[cfg(blaze_check)]
    pub fn wake(&self, all: bool) {
        let (lock, cond) = &self.model;
        let _held = lock.lock().unwrap_or_else(|e| e.into_inner());
        match all {
            true => cond.notify_all(),
            false => cond.notify_one(),
        }
    }
}

/// Spins while `busy` says the word is held by a thread likely to let go soon, a few doubling
/// rounds and never a yield: the word as last read.
#[cfg(not(blaze_check))]
#[inline]
fn spin_while(word: &AtomicU32, busy: impl Fn(u32) -> bool) -> u32 {
    let mut spin = SpinWait::new();
    loop {
        let state = word.load(Ordering::Relaxed);
        if !busy(state) || !spin.pause() {
            return state;
        }
    }
}

/// In a model the spin is one look: it only reads, so it changes no outcome, and each of its
/// rounds would be a schedule point the model explores for nothing.
#[cfg(blaze_check)]
fn spin_while(word: &AtomicU32, busy: impl Fn(u32) -> bool) -> u32 {
    _ = busy;
    word.load(Ordering::Relaxed)
}

/// The time left of `within` once `spent` has passed: `None` for no limit.
fn left(within: Option<Duration>, spent: Duration) -> Option<Duration> {
    within.map(|it| it.saturating_sub(spent))
}

/// The clock of a wait with a limit, read only on a slow path that has one.
pub(super) struct Clock(u64);

impl Clock {
    pub(super) fn start(_limit: Duration) -> Clock {
        Clock(monotonic_ns())
    }

    pub(super) fn spent(&self) -> Duration {
        // Without a clock, every finite budget expires at the first check.
        if cfg!(not(any(blaze_check, target_os = "linux", target_os = "macos", target_os = "windows"))) {
            return Duration::MAX;
        }
        Duration::from_nanos(monotonic_ns().saturating_sub(self.0))
    }
}

// --- Mutex ------------------------------------------------------------------------------------

const FREE: u32 = 0;
const HELD: u32 = 1;
/// Held, and a thread sleeps (or is about to) on the word: the release must wake one.
const CONTENDED: u32 = 2;

/// The mutex protocol on one word, without data.
pub(crate) struct RawMutex {
    word: Word,
}

impl RawMutex {
    pub(crate) const fn new() -> RawMutex {
        RawMutex { word: Word::new(FREE) }
    }

    #[inline]
    pub(crate) fn try_lock(&self) -> bool {
        self.word.value.compare_exchange(FREE, HELD, Ordering::Acquire, Ordering::Relaxed).is_ok()
    }

    #[inline]
    pub(crate) fn lock(&self) {
        if !self.try_lock() {
            self.lock_contended(None);
        }
    }

    /// The lock within `within`: whether it was taken.
    pub(crate) fn lock_within(&self, within: Duration) -> bool {
        self.try_lock() || self.lock_contended(Some(within))
    }

    pub(crate) fn is_locked(&self) -> bool {
        self.word.value.load(Ordering::Relaxed) != FREE
    }

    /// The slow path: spin while the holder may be about to let go, then mark the word
    /// contended and sleep until it is free. Whether it was taken before `within` passed.
    #[cold]
    #[inline(never)]
    pub(crate) fn lock_contended(&self, within: Option<Duration>) -> bool {
        let started = within.map(Clock::start);
        let mut state = spin_while(&self.word.value, |it| it == HELD);
        if state == FREE {
            match self.word.value.compare_exchange(
                FREE,
                HELD,
                Ordering::Acquire,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(now) => state = now,
            }
        }
        // Taken from here on as contended: some other thread may still sleep on the word, and
        // only a 2 makes this thread's release wake it.
        loop {
            if state != CONTENDED && self.word.value.swap(CONTENDED, Ordering::Acquire) == FREE {
                return true;
            }
            let spent = started.as_ref().map_or(Duration::ZERO, Clock::spent);
            let rest = left(within, spent);
            if rest == Some(Duration::ZERO) {
                return false;
            }
            // wakes: `unlock`, which wakes one sleeper whenever the word said 2
            self.word.wait(CONTENDED, rest);
            state = spin_while(&self.word.value, |it| it == HELD);
        }
    }

    /// Lets the lock go.
    ///
    /// # Safety
    ///
    /// The calling thread holds it (a `lock`, `try_lock` or `lock_within` that took it, not
    /// yet let go).
    #[inline]
    // SAFETY: the caller relinquishes its sole hold after ending all data borrows.
    pub(crate) unsafe fn unlock(&self) {
        // SAFETY: forward that hold exactly once with normal wake behavior.
        unsafe { self.unlock_with(Plant::None) };
    }

    /// [`RawMutex::unlock`], with a safeguard removed for a model test.
    ///
    /// # Safety
    ///
    /// As [`RawMutex::unlock`].
    #[inline]
    // SAFETY: only the current holder can publish FREE. Release orders its
    // data accesses before the next successful Acquire, even if wake fails.
    pub(crate) unsafe fn unlock_with(&self, plant: Plant) {
        #[cfg(test)]
        let wakes = plant != Plant::ReleaseUnwoken;
        #[cfg(not(test))]
        let wakes = {
            _ = plant;
            true
        };
        if self.word.value.swap(FREE, Ordering::Release) == CONTENDED && wakes {
            self.word.wake(false);
        }
    }
}

/// A value under a [`RawMutex`].
pub struct Mutex<T: ?Sized> {
    raw: RawMutex,
    data: UnsafeCell<T>,
}

// SAFETY: the only safe path from &Mutex to T acquires FREE exclusively.
// Release unlock orders access between successive holders, so T need only be Send.
unsafe impl<T: ?Sized + Send> Sync for Mutex<T> {}

/// The hold of a [`Mutex`], let go when it drops.
#[must_use = "a lock is let go when its guard drops"]
pub struct MutexGuard<'a, T: ?Sized> {
    lock: &'a Mutex<T>,
    /// Not `Send`: the thread that took the lock lets it go.
    _thread: core::marker::PhantomData<*const ()>,
}

// SAFETY: sharing a guard gives only &T (T: Sync). Unlocking for a
// condition wait and obtaining &mut T both require exclusive guard access.
unsafe impl<T: ?Sized + Sync> Sync for MutexGuard<'_, T> {}

impl<T> Mutex<T> {
    pub const fn new(value: T) -> Mutex<T> {
        Mutex { raw: RawMutex::new(), data: UnsafeCell::new(value) }
    }

    pub fn into_inner(self) -> T {
        self.data.into_inner()
    }
}

impl<T: ?Sized> Mutex<T> {
    fn guard(&self) -> MutexGuard<'_, T> {
        MutexGuard { lock: self, _thread: core::marker::PhantomData }
    }

    #[inline]
    pub fn lock(&self) -> MutexGuard<'_, T> {
        self.raw.lock();
        self.guard()
    }

    #[inline]
    pub fn try_lock(&self) -> Option<MutexGuard<'_, T>> {
        self.raw.try_lock().then(|| self.guard())
    }

    pub fn try_lock_for(&self, within: Duration) -> Option<MutexGuard<'_, T>> {
        self.raw.lock_within(within).then(|| self.guard())
    }

    pub fn is_locked(&self) -> bool {
        self.raw.is_locked()
    }

    pub fn get_mut(&mut self) -> &mut T {
        self.data.get_mut()
    }

    pub fn data_ptr(&self) -> *mut T {
        self.data.get()
    }
}

impl<T: ?Sized> Drop for MutexGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: the non-Send guard owns one acquisition. Drop has exclusive
        // access, so all guard-derived references have expired.
        unsafe { self.lock.raw.unlock() };
    }
}

impl<T: ?Sized> MutexGuard<'_, T> {
    /// A caller can catch a panic and use this same guard again. Restore its
    /// ownership even if the kernel wait or the ordinary reacquire panics.
    fn unlocked<R>(&mut self, wait: impl FnOnce() -> R) -> R {
        struct Restore<'a>(&'a RawMutex);

        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                // Unwinding only. Avoid another fallible park and preserve any
                // sleepers' wake obligation when acquiring the free word.
                while self.0.word.value.swap(CONTENDED, Ordering::Acquire) != FREE {
                    core::hint::spin_loop();
                }
            }
        }

        let raw = &self.lock.raw;
        let restore = Restore(raw);
        // SAFETY: this exclusive borrow keeps the guard inaccessible until
        // either lock() or Restore has retaken the released word.
        unsafe { raw.unlock() };
        let result = wait();
        raw.lock();
        core::mem::forget(restore);
        result
    }
}

impl<T: ?Sized> Deref for MutexGuard<'_, T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: the guard owns the Acquire hold. Borrowing it prevents
        // mutable access and temporary unlock for this shared borrow's lifetime.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T: ?Sized> DerefMut for MutexGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: the exclusive guard borrow excludes other guard reborrows,
        // and the held word excludes other guards on this UnsafeCell.
        unsafe { &mut *self.lock.data.get() }
    }
}

impl<T: ?Sized + fmt::Debug> fmt::Debug for MutexGuard<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

// --- RwLock -----------------------------------------------------------------------------------

/// One reader.
const READ_LOCKED: u32 = 1;
/// The readers' count; all of it set is a writer.
const MASK: u32 = (1 << 30) - 1;
const WRITE_LOCKED: u32 = MASK;
const MAX_READERS: u32 = MASK - 1;
const READERS_WAITING: u32 = 1 << 30;
const WRITERS_WAITING: u32 = 1 << 31;

#[inline]
fn is_unlocked(state: u32) -> bool {
    state & MASK == 0
}

#[inline]
fn is_write_locked(state: u32) -> bool {
    state & MASK == WRITE_LOCKED
}

#[inline]
fn has_readers_waiting(state: u32) -> bool {
    state & READERS_WAITING != 0
}

#[inline]
fn has_writers_waiting(state: u32) -> bool {
    state & WRITERS_WAITING != 0
}

/// A reader may take it: not write-locked, room for one more, and nobody waiting (a waiting
/// writer stops new readers, so writers are not starved by a stream of them).
#[inline]
fn is_read_lockable(state: u32) -> bool {
    state & MASK < MAX_READERS && !has_readers_waiting(state) && !has_writers_waiting(state)
}

/// The reader-writer protocol without data.
pub(crate) struct RawRwLock {
    /// Readers, or `WRITE_LOCKED`, and the two waiting bits. Readers sleep on it.
    state: Word,
    /// Bumped each time a writer is woken. Writers sleep on it.
    writer_notify: Word,
    /// Writers registered on the slow path. Only the last can clear WRITERS_WAITING.
    queued: AtomicU32,
}

/// The last writer reserves the count while clearing the bit. Otherwise it could
/// clear a new writer's registration between that writer's state check and sleep.
const RETIRING: u32 = u32::MAX;

struct QueuedWriter<'a> {
    lock: &'a RawRwLock,
    acquired: bool,
}

impl Drop for QueuedWriter<'_> {
    fn drop(&mut self) {
        let lock = self.lock;
        let mut count = lock.queued.load(Ordering::Relaxed);
        loop {
            let next = if count == 1 { RETIRING } else { count - 1 };
            match lock.queued.compare_exchange_weak(count, next, Ordering::AcqRel, Ordering::Relaxed) {
                Ok(_) => break,
                Err(now) => count = now,
            }
        }
        if count == 1 {
            // A new owner will wake readers at unlock. On withdrawal, readers
            // may already be able to join an existing read hold.
            let keep = if self.acquired { !WRITERS_WAITING } else { MASK };
            let old = lock.state.value.fetch_and(keep, Ordering::Relaxed);
            lock.queued.store(0, Ordering::Release);
            if !self.acquired && has_readers_waiting(old) {
                lock.state.wake(true);
            }
        } else if !self.acquired {
            // This waiter may have consumed the only wake.
            lock.wake_writer();
        }
    }
}

impl RawRwLock {
    pub(crate) const fn new() -> RawRwLock {
        RawRwLock { state: Word::new(0), writer_notify: Word::new(0), queued: AtomicU32::new(0) }
    }

    fn register_writer(&self) -> Option<QueuedWriter<'_>> {
        let count = self.queued.load(Ordering::Relaxed);
        if count >= RETIRING - 1 {
            #[cfg(blaze_check)]
            blaze_check::hint::spin_loop();
            #[cfg(not(blaze_check))]
            core::hint::spin_loop();
            return None;
        }
        if self
            .queued
            .compare_exchange(count, count + 1, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            return None;
        }
        let registration = QueuedWriter { lock: self, acquired: false };
        self.state.value.fetch_or(WRITERS_WAITING, Ordering::Relaxed);
        Some(registration)
    }

    pub(crate) fn is_locked(&self) -> bool {
        self.state.value.load(Ordering::Relaxed) & MASK != 0
    }

    #[inline]
    pub(crate) fn try_read(&self) -> bool {
        let mut state = self.state.value.load(Ordering::Relaxed);
        while is_read_lockable(state) {
            match self.state.value.compare_exchange_weak(
                state,
                state + READ_LOCKED,
                Ordering::Acquire,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(now) => state = now,
            }
        }
        false
    }

    #[inline]
    pub(crate) fn read(&self) {
        let state = self.state.value.load(Ordering::Relaxed);
        if !is_read_lockable(state)
            || self
                .state
                .value
                .compare_exchange_weak(state, state + READ_LOCKED, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
        {
            let _ = self.read_contended(None);
        }
    }

    #[inline]
    pub(crate) fn read_within(&self, within: Duration) -> bool {
        let state = self.state.value.load(Ordering::Relaxed);
        if is_read_lockable(state)
            && self
                .state
                .value
                .compare_exchange(state, state + READ_LOCKED, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
        {
            return true;
        }
        !within.is_zero() && self.read_contended(Some(within))
    }

    #[cold]
    #[inline(never)]
    fn read_contended(&self, within: Option<Duration>) -> bool {
        let started = within.map(Clock::start);
        let mut state = self.spin_read();
        loop {
            // A changing reader count can keep losing the CAS without ever parking.
            let spent = started.as_ref().map_or(Duration::ZERO, Clock::spent);
            let remaining = left(within, spent);
            if remaining == Some(Duration::ZERO) {
                return false;
            }
            if is_read_lockable(state) {
                match self.state.value.compare_exchange_weak(
                    state,
                    state + READ_LOCKED,
                    Ordering::Acquire,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => return true,
                    Err(now) => {
                        state = now;
                        continue;
                    }
                }
            }
            if state == MAX_READERS {
                // The next count is the writer sentinel. Wait on the exact
                // full count without gating later reads behind a missing writer.
                // wakes: the first unlock_read from capacity, even if a writer joined.
                self.state.wait(MAX_READERS, remaining);
                state = self.spin_read();
                continue;
            }
            // Say a reader waits before sleeping, so a writer's release wakes it.
            if !has_readers_waiting(state) {
                if let Err(now) = self.state.value.compare_exchange(
                    state,
                    state | READERS_WAITING,
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    state = now;
                    continue;
                }
            }
            // wakes: `wake_writer_or_readers`, which wakes every reader once no writer waits
            self.state.wait(state | READERS_WAITING, remaining);
            state = self.spin_read();
        }
    }

    /// Lets a read go.
    ///
    /// # Safety
    ///
    /// The calling thread holds a read of it.
    #[inline]
    // SAFETY: the caller owns one counted read and has ended its borrows.
    // The Release decrement joins the RMW sequence acquired by the next writer.
    pub(crate) unsafe fn unlock_read(&self) {
        let previous = self.state.value.fetch_sub(READ_LOCKED, Ordering::Release);
        if previous & MASK == MAX_READERS {
            self.state.wake(true);
        }
        let state = previous - READ_LOCKED;
        // The last reader out wakes a queued writer.
        if is_unlocked(state) && has_writers_waiting(state) {
            self.wake_writer_or_readers(state, Plant::None);
        }
    }

    #[inline]
    pub(crate) fn try_write(&self) -> bool {
        let mut state = self.state.value.load(Ordering::Relaxed);
        while is_unlocked(state) {
            match self.state.value.compare_exchange_weak(
                state,
                state + WRITE_LOCKED,
                Ordering::Acquire,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(now) => state = now,
            }
        }
        false
    }

    #[inline]
    pub(crate) fn write(&self) {
        if self
            .state
            .value
            .compare_exchange_weak(0, WRITE_LOCKED, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            let _ = self.write_contended(None);
        }
    }

    #[inline]
    pub(crate) fn write_within(&self, within: Duration) -> bool {
        if self
            .state
            .value
            .compare_exchange(0, WRITE_LOCKED, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
        {
            return true;
        }
        !within.is_zero() && self.write_contended(Some(within))
    }

    #[cold]
    #[inline(never)]
    fn write_contended(&self, within: Option<Duration>) -> bool {
        let started = within.map(Clock::start);
        let mut state = self.spin_write();
        let mut registration: Option<QueuedWriter<'_>> = None;
        loop {
            // Expiry also cancels a queued writer through QueuedWriter::drop.
            let spent = started.as_ref().map_or(Duration::ZERO, Clock::spent);
            let remaining = left(within, spent);
            if remaining == Some(Duration::ZERO) {
                return false;
            }
            if is_unlocked(state) {
                match self.state.value.compare_exchange_weak(
                    state,
                    state | WRITE_LOCKED,
                    Ordering::Acquire,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        if let Some(writer) = registration.as_mut() {
                            writer.acquired = true;
                        }
                        return true;
                    }
                    Err(now) => {
                        state = now;
                        continue;
                    }
                }
            }
            if registration.is_none() {
                registration = self.register_writer();
                if registration.is_none() {
                    state = self.state.value.load(Ordering::Relaxed);
                    continue;
                }
            }
            // Read the notify word before looking at the state again: a wake after this look
            // changes the word, so the sleep below returns at once.
            let seq = self.writer_notify.value.load(Ordering::Acquire);
            state = self.state.value.load(Ordering::Relaxed);
            if is_unlocked(state) {
                continue;
            }
            // wakes: `wake_writer`, from the release that saw the writers' bit
            self.writer_notify.wait(seq, remaining);
            state = self.spin_write();
        }
    }

    /// Lets a write go.
    ///
    /// # Safety
    ///
    /// The calling thread holds the write of it.
    #[inline]
    // SAFETY: the caller ends all borrows under its exclusive WRITE_LOCKED hold.
    pub(crate) unsafe fn unlock_write(&self) {
        // SAFETY: forward the sole write hold once, retaining all wakes.
        unsafe { self.unlock_write_with(Plant::None) };
    }

    /// [`RawRwLock::unlock_write`], with a safeguard removed for a model test.
    ///
    /// # Safety
    ///
    /// As [`RawRwLock::unlock_write`].
    #[inline]
    // SAFETY: only the exclusive writer subtracts WRITE_LOCKED. Release
    // publishes its writes to the next Acquire through any intervening flag RMWs.
    pub(crate) unsafe fn unlock_write_with(&self, plant: Plant) {
        let previous = self.state.value.fetch_sub(WRITE_LOCKED, Ordering::Release);
        if previous & MASK != WRITE_LOCKED {
            crate::fatal(format_args!("blaze-lock: write release without a writer, state {previous:#x}"));
        }
        let state = previous - WRITE_LOCKED;
        if has_writers_waiting(state) || has_readers_waiting(state) {
            self.wake_writer_or_readers(state, plant);
        }
    }

    /// Wakes a writer, else every reader, of a lock just let go (`state`, unlocked).
    #[cold]
    fn wake_writer_or_readers(&self, state: u32, plant: Plant) {
        // Leave the reader gate closed through handoff, including a cancelled wake.
        if has_writers_waiting(state) {
            self.wake_writer();
            return;
        }
        #[cfg(test)]
        if plant == Plant::ReadersUnwoken {
            return;
        }
        _ = plant;
        // Only readers wait: wake all of them.
        if state == READERS_WAITING
            && self
                .state
                .value
                .compare_exchange(state, 0, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
        {
            self.state.wake(true);
        }
    }

    fn wake_writer(&self) {
        self.writer_notify.value.fetch_add(1, Ordering::Release);
        self.writer_notify.wake(false);
    }

    /// Spins while a writer holds it and nobody waits.
    fn spin_read(&self) -> u32 {
        spin_while(&self.state.value, |it| {
            is_write_locked(it) && !has_readers_waiting(it) && !has_writers_waiting(it)
        })
    }

    /// Spins while it is held and no writer waits.
    fn spin_write(&self) -> u32 {
        spin_while(&self.state.value, |it| !is_unlocked(it) && !has_writers_waiting(it))
    }
}

/// A value under a [`RawRwLock`].
pub(crate) struct RwLock<T: ?Sized> {
    raw: RawRwLock,
    data: UnsafeCell<T>,
}

// SAFETY: counted readers may share &T (Sync). WRITE_LOCKED excludes all
// other guards and Acquire/Release transfers exclusive access across threads (Send).
unsafe impl<T: ?Sized + Send + Sync> Sync for RwLock<T> {}

/// A shared read of a [`RwLock`].
#[must_use = "a lock is let go when its guard drops"]
pub(crate) struct RwLockReadGuard<'a, T: ?Sized> {
    lock: &'a RwLock<T>,
    _thread: core::marker::PhantomData<*const ()>,
}

/// The write of a [`RwLock`].
#[must_use = "a lock is let go when its guard drops"]
pub(crate) struct RwLockWriteGuard<'a, T: ?Sized> {
    lock: &'a RwLock<T>,
    _thread: core::marker::PhantomData<*const ()>,
}

// SAFETY: shared read guards expose only &T, which T: Sync permits.
unsafe impl<T: ?Sized + Sync> Sync for RwLockReadGuard<'_, T> {}
// SAFETY: &WriteGuard exposes only &T (T: Sync). Mutation requires &mut guard.
unsafe impl<T: ?Sized + Sync> Sync for RwLockWriteGuard<'_, T> {}

impl<T> RwLock<T> {
    pub(crate) const fn new(value: T) -> RwLock<T> {
        RwLock { raw: RawRwLock::new(), data: UnsafeCell::new(value) }
    }

    pub(crate) fn into_inner(self) -> T {
        self.data.into_inner()
    }
}

impl<T: ?Sized> RwLock<T> {
    fn reading(&self) -> RwLockReadGuard<'_, T> {
        RwLockReadGuard { lock: self, _thread: core::marker::PhantomData }
    }

    fn writing(&self) -> RwLockWriteGuard<'_, T> {
        RwLockWriteGuard { lock: self, _thread: core::marker::PhantomData }
    }

    #[inline]
    pub(crate) fn read(&self) -> RwLockReadGuard<'_, T> {
        self.raw.read();
        self.reading()
    }

    #[inline]
    pub(crate) fn try_read(&self) -> Option<RwLockReadGuard<'_, T>> {
        self.raw.try_read().then(|| self.reading())
    }

    #[inline]
    pub(crate) fn write(&self) -> RwLockWriteGuard<'_, T> {
        self.raw.write();
        self.writing()
    }

    #[inline]
    pub(crate) fn try_write(&self) -> Option<RwLockWriteGuard<'_, T>> {
        self.raw.try_write().then(|| self.writing())
    }

    #[inline]
    pub(crate) fn try_read_for(&self, within: Duration) -> Option<RwLockReadGuard<'_, T>> {
        self.raw.read_within(within).then(|| self.reading())
    }

    #[inline]
    pub(crate) fn try_write_for(&self, within: Duration) -> Option<RwLockWriteGuard<'_, T>> {
        self.raw.write_within(within).then(|| self.writing())
    }

    pub(crate) fn is_locked(&self) -> bool {
        self.raw.is_locked()
    }

    pub(crate) fn get_mut(&mut self) -> &mut T {
        self.data.get_mut()
    }
}

impl<T: ?Sized> Drop for RwLockReadGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: this non-Send guard owns exactly one reader count and
        // exclusive drop ends all shared borrows derived from it.
        unsafe { self.lock.raw.unlock_read() };
    }
}

impl<T: ?Sized> Drop for RwLockWriteGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: this non-Send guard owns WRITE_LOCKED. Exclusive drop
        // ends all reborrows before publishing the unlocked state.
        unsafe { self.lock.raw.unlock_write() };
    }
}

impl<T: ?Sized> Deref for RwLockReadGuard<'_, T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: this guard's counted Acquire read excludes writers until
        // drop, which the returned borrow prevents.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T: ?Sized> Deref for RwLockWriteGuard<'_, T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: WRITE_LOCKED excludes all other guards. This shared
        // borrow of the guard prevents a mutable reborrow or release.
        unsafe { &*self.lock.data.get() }
    }
}

impl<T: ?Sized> DerefMut for RwLockWriteGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: WRITE_LOCKED excludes other guards, and &mut self excludes
        // even shared reborrows of this guard's UnsafeCell contents.
        unsafe { &mut *self.lock.data.get() }
    }
}

// --- Cond -------------------------------------------------------------------------------------

/// A condition on a [`Mutex`]: a sequence word that each notify moves.
pub struct Cond {
    seq: Word,
}

impl Cond {
    pub const fn new() -> Cond {
        Cond { seq: Word::new(0) }
    }

    /// Lets `guard`'s lock go, sleeps until a notify (or `within` passes, or for nothing), and
    /// takes the lock again: whether `within` passed.
    pub fn wait<T: ?Sized>(
        &self,
        guard: &mut MutexGuard<'_, T>,
        within: Option<Duration>,
    ) -> bool {
        // Read under the lock: a notify after a change the waiter has not seen moves it later.
        let seq = self.seq.value.load(Ordering::Relaxed);
        // wakes: `notify`, after the change the waiter waits for
        guard.unlocked(|| self.seq.wait(seq, within))
    }

    pub fn notify(&self, all: bool) {
        self.notify_with(all, Plant::None);
    }

    /// [`Cond::notify`], with a safeguard removed for a model test.
    pub(crate) fn notify_with(&self, all: bool, plant: Plant) {
        #[cfg(test)]
        let moves = plant != Plant::SequenceUnmoved;
        #[cfg(not(test))]
        let moves = {
            _ = plant;
            true
        };
        if moves {
            self.seq.value.fetch_add(1, Ordering::Relaxed);
        }
        self.seq.wake(all);
    }
}
