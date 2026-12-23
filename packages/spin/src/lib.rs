//! The one spin of blaze's waits (docs/plan/design/end-state.md, D179): a wait for a step another
//! running thread is in the middle of (a slot it is writing, a list it is walking) spins a few
//! rounds, doubling, then yields its thread each round. A wait for anything longer is the
//! scheduler's (`blaze_graph::sched::wait` on a key, a counter or a job) or a lock's, which park.
//! A crate of its own, with no dependency, so that every crate below the scheduler spins the
//! same way.
//!
//! Under `--cfg blaze_check` each round is a schedule point of the model checker, so a wait that
//! never ends is a finding there, not a hang.
//!
//! The waits bounded by time read the caller's clock, handed in as `now` (rule 75): a
//! monotonic reading as a length since any fixed start, the shape of blaze-core's
//! `wait::Clock::now`. [`SpinWait::within`] and [`busy`] read the system's monotonic clock
//! themselves through blaze-sys and are deprecated for [`SpinWait::within_on`] and [`busy_on`].
//!
//! A yield uses blaze-sys's `sched_yield` on Unix, `SwitchToThread` on Windows, or blaze-check's
//! schedule point. On native macOS, [`SpinWait::until`] backs off with a short sleep after spinning.
//! Other non-wasm targets are refused at compile time, naming what is missing.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator, blaze::process_static)]

use core::time::Duration;

#[cfg(blaze_check)]
use blaze_check::{hint, thread};
#[cfg(not(blaze_check))]
use core::hint;

/// WebAssembly without threads (`wasm32-unknown-unknown`): one thread, nothing to give the CPU
/// to, so a yield is nothing (std's `yield_now` there is the same no-op).
#[cfg(all(not(blaze_check), target_family = "wasm", not(unix), not(windows)))]
fn yield_thread() {}

#[cfg(all(not(blaze_check), not(unix), not(windows), not(target_family = "wasm")))]
compile_error!(
    "blaze-spin: no thread yield on this target: blaze-sys has `sched_yield` (unix) and `SwitchToThread` (windows) only"
);

/// Gives the CPU to another runnable thread, if one waits: blaze-check's schedule point under
/// the model checker.
#[cfg(blaze_check)]
fn yield_thread() {
    thread::yield_now();
}

/// Yield when permitted. A sandbox may refuse the syscall, leaving a CPU pause.
#[cfg(all(not(blaze_check), unix))]
fn yield_thread() {
    if blaze_sys::posix::proc::sched_yield().is_err() {
        hint::spin_loop();
    }
}

/// Gives the CPU to another runnable thread on the current processor, if one waits
/// (`SwitchToThread`).
#[cfg(all(not(blaze_check), windows))]
fn yield_thread() {
    blaze_sys::windows::threading::switch_to_thread();
}

/// The system's monotonic clock as a length since its fixed start: the deprecated wrappers'
/// own reading (rule 75 is why they are deprecated). An unreadable clock is a panic naming it.
#[cfg(unix)]
fn monotonic() -> Duration {
    use blaze_sys::posix::io::{ClockId, clock_gettime};
    let now = match clock_gettime(ClockId::Monotonic) {
        Ok(now) => now,
        Err(errno) => panic!("blaze-spin: CLOCK_MONOTONIC could not be read ({errno:?})"),
    };
    let (Ok(sec), Ok(nsec)) = (u64::try_from(now.sec), u32::try_from(now.nsec)) else {
        panic!("blaze-spin: CLOCK_MONOTONIC read a negative time ({}s {}ns)", now.sec, now.nsec);
    };
    assert!(nsec < 1_000_000_000, "invalid monotonic subsecond reading {nsec}");
    Duration::new(sec, nsec)
}

#[cfg(windows)]
fn monotonic() -> Duration {
    match blaze_sys::windows::system::monotonic_nanos() {
        Ok(nanos) => Duration::from_nanos(nanos),
        Err(err) => panic!("blaze-spin: QueryPerformanceCounter could not be read ({err})"),
    }
}

/// Rounds that spin, the `n`th `2^n` times, before rounds yield.
const SPINS: u32 = 6;

/// Rounds that yield before [`SpinWait::spin`] says to park.
const YIELDS: u32 = 10;

/// Rounds of [`SpinWait::until`] before it gives up: seconds of yields, far past any step it
/// is for.
#[cfg(any(blaze_check, mblaze, not(target_os = "macos")))]
const LIMIT: u32 = 1 << 24;

/// Over two seconds of requested sleeps alone, before scheduling delays.
#[cfg(all(not(blaze_check), not(mblaze), target_os = "macos"))]
const LIMIT: u32 = 1 << 21;

/// A bounded back-off for one wait.
#[derive(Default)]
pub struct SpinWait {
    round: u32,
}

impl SpinWait {
    pub const fn new() -> SpinWait {
        SpinWait { round: 0 }
    }

    /// One more round: `false` once the wait has spun and yielded its bound, when the caller
    /// should park on something that wakes it.
    pub fn spin(&mut self) -> bool {
        if self.round >= SPINS + YIELDS {
            return false;
        }
        if self.round < SPINS {
            for _ in 0..1u32 << self.round {
                hint::spin_loop();
            }
        } else {
            yield_thread();
        }
        self.round += 1;
        true
    }

    /// One more round of spinning, never yielding: `false` once the spins are done, for a wait
    /// that has something to park on and spins only in case what it waits for is about to end.
    pub fn pause(&mut self) -> bool {
        self.round < SPINS && self.spin()
    }

    /// One more round of spinning, never yielding, the rounds doubling to the longest: for a
    /// spin its caller caps by the clock (a window after a wake, in which what it waits for is
    /// likely), which then parks on something that wakes it.
    pub fn relax(&mut self) {
        let round = self.round.min(SPINS - 1);
        for _ in 0..1u32 << round {
            hint::spin_loop();
        }
        self.round = self.round.saturating_add(1);
    }

    /// Waits for a running thread to finish a step with no parking mechanism.
    /// Panics after the round limit if the predicate still reports the data is unavailable.
    pub fn until(what: &str, mut done: impl FnMut() -> bool) {
        let mut spin = SpinWait::new();
        let mut rounds = 0u32;
        while !done() {
            rounds += 1;
            assert!(
                rounds < LIMIT,
                "a wait for {what} spun and yielded {LIMIT} rounds: the step it waits for is stuck"
            );
            if !spin.pause() {
                // blaze-sys's Darwin cold table validates the sched_yield name on every call.
                // Use the direct sleep binding here only. The C99 bridge has sched_yield
                // alone, and blaze-check needs its schedule point on every round.
                #[cfg(all(not(blaze_check), not(mblaze), target_os = "macos"))]
                match blaze_sys::posix::io::nanosleep(blaze_sys::Timespec { sec: 0, nsec: 1_000 }) {
                    // A signal ends this round early. Recheck the predicate.
                    Ok(()) | Err(blaze_sys::Errno::Intr) => {}
                    Err(_) => yield_thread(),
                }
                #[cfg(any(blaze_check, mblaze, not(target_os = "macos")))]
                yield_thread();
            }
        }
    }

    /// Polls `done` before reading the caller's clock. If the deadline expires while
    /// still waiting, returns the clock reading that reached or passed it.
    pub fn within_on(
        until: Duration,
        mut now: impl FnMut() -> Duration,
        mut done: impl FnMut() -> bool,
    ) -> Result<(), Duration> {
        let mut spin = SpinWait::new();
        while !done() {
            let observed = now();
            if observed >= until {
                return Err(observed);
            }
            if !spin.spin() {
                yield_thread();
            }
        }
        Ok(())
    }

    /// Waits until `done` for at most `long` of the system's monotonic clock.
    /// Panics on timeout or clock failure.
    ///
    /// Deprecated: reads the clock itself (rule 75); use [`SpinWait::within_on`] with the
    /// caller's clock. The remaining callers are blaze-core's uring and kqueue tests.
    #[cfg(any(unix, windows))]
    pub fn within(what: &str, long: Duration, done: impl FnMut() -> bool) {
        let start = monotonic();
        if let Err(elapsed) = SpinWait::within_on(long, || monotonic().saturating_sub(start), done) {
            panic!("timed out after {elapsed:?} (limit {long:?}) waiting for {what}");
        }
    }
}

/// Keeps this thread busy until `until` on the caller's clock `now`, as a job computing that
/// long would: for a test or a bench that needs a run under way on its thread for a while,
/// which a sleep would fake by holding the thread idle.
pub fn busy_on(until: Duration, mut now: impl FnMut() -> Duration) {
    while now() < until {
        core::hint::black_box(());
    }
}

/// Keeps this thread busy for `long` of the system's monotonic clock.
///
/// Deprecated: reads the clock itself (rule 75); use [`busy_on`] with the caller's clock. Goes
/// with its last caller (blaze-core's iocp.rs and process spawn tests, syntax-tree's flat.rs).
#[cfg(any(unix, windows))]
pub fn busy(long: Duration) {
    let start = monotonic();
    busy_on(long, || monotonic().saturating_sub(start));
}

#[cfg(all(test, not(blaze_check)))]
#[test]
fn relax_saturates_without_restarting_the_spin_budget() {
    let mut wait = SpinWait { round: u32::MAX - 1 };
    wait.relax();
    wait.relax();
    assert_eq!(wait.round, u32::MAX);
    assert!(!wait.pause());
    assert!(!wait.spin());
}

#[cfg(all(test, not(blaze_check)))]
#[test]
fn spin_yields_only_until_the_park_boundary() {
    let mut wait = SpinWait::new();
    for _ in 0..SPINS {
        assert!(wait.pause());
    }
    assert!(!wait.pause());
    for _ in 0..YIELDS {
        assert!(wait.spin());
    }
    assert!(!wait.spin());
    assert!(!wait.spin());
}

#[cfg(test)]
#[test]
fn ready_waits_stop_at_the_first_success() {
    let mut probes = 0;
    SpinWait::until("ready", || {
        probes += 1;
        true
    });
    assert_eq!(probes, 1);
    let ready = SpinWait::within_on(Duration::ZERO, || panic!("ready wait read the clock"), || true);
    assert_eq!(ready, Ok(()));
}

#[cfg(test)]
#[test]
fn deadline_returns_the_expired_clock_reading() {
    let deadline = Duration::from_nanos(1);
    for observed in [deadline, Duration::from_nanos(2)] {
        assert_eq!(SpinWait::within_on(deadline, || observed, || false), Err(observed));
    }
}
