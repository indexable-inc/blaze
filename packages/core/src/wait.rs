//! The one way a thread blocks in the kernel (rule `deadline-waits`,
//! docs/plan/design/deadline-waits.md).
//!
//! A wait takes an absolute [`Deadline`] on an injected [`Clock`] (a driver's `now()`, or a
//! [`Monotonic`] where there is no driver), recomputes the time left from that clock before
//! every system call, retries a call that was interrupted (EINTR) or woke with nothing, and
//! ends in a typed outcome: [`Waited::Ready`] or [`Waited::Deadline`]. A clock that does not
//! move across many calls ends the wait with a [`WaitError`] naming it (`bounded-progress`).
//! A relative timeout is never passed on to a retry: on 0.20261105.0 `Ring::enter` entered
//! io_uring again with the same 50 ms after each EINTR while the profile's sampler signalled
//! the thread every 20 ms, so the daemon's first turn never ended.
//!
//! The retry loop and the deadline's arithmetic are a sans-IO core (`wait/retry.rs`); the
//! system calls are the drivers beside it, one per kernel: `readable` (`poll`), `sleep_until`,
//! and the IO backends' one-shot waits, `uring_enter` (Linux), `kevent` (macOS), and
//! `completions` and `signaled` (Windows). The raw calls of these waits appear nowhere else
//! in blaze; `.clippy.toml` bans them outside this module.
//!
//! On Linux every other blocking wait is one request on the thread's own wait ring
//! (`wait/ring.rs`, an io_uring per waiting thread, its deadline in a registered wait region):
//! a [`Parker`]'s futex wait, a child's exit ([`exited`], and the wait of a reap), a poll of one
//! descriptor ([`pollable`]) and a sleep ([`sleep_until`]). The park's protocol and the reap's
//! are sans-IO cores (`wait/parking.rs`, `wait/reaping.rs`), proven by the DST in `wait/tests.rs`.
//!
//! On macOS a [`Parker`] waits on its word's address too, through the same core
//! (`wait/macos.rs`: `os_sync_wait_on_address_with_deadline` to an absolute Mach time and
//! `os_sync_wake_by_address_any`; docs/macos.md).
//!
//! A wait on a word other processes map too ([`wait_shared`], [`wake_shared`]: the shared
//! ledger's file, [`crate::shared`]) is the same futex or address wait without its private
//! flag, so the kernel keys it by the mapping rather than the address.
//!
//! A process inside blaze's sandbox, whose seccomp filter refuses io_uring, makes the same
//! waits with direct system calls instead (`wait/direct.rs`: `futex`, `ppoll`, `pidfd_open`,
//! `waitid`, `clock_nanosleep`), over the same cores. Which of the two a process uses is chosen
//! once, in its `main`, from the mark the sandbox launcher leaves in its environment
//! ([`choose_from_env`], `wait/choice.rs`); the ring is never tried to find out.

use std::time::{Duration, Instant};

mod choice;
mod parking;
mod reaping;
mod retry;

pub use self::{
    choice::{MarkRefused, SANDBOXED, Waits, choose, choose_from, choose_from_env, waits_of},
    retry::{Clock, Deadline, Once, WaitError, Waited},
};

/// How one system call of a wait failed, as the sans-IO cores carry it across their
/// capabilities ([`retry::Kernel::once`], [`reaping::Children::reap_now`]) without naming the
/// OS's error type: the drivers here wrap the OS's own error, and a world's kernel (a
/// theorem's) says its refusal by name.
#[derive(Debug)]
pub(crate) enum CallError {
    /// The system call's own error, its kind and OS code kept.
    Os(std::io::Error),
    /// A call about `pid`, which is no child of this process or one reaped already (a world's
    /// `ECHILD`, `crate::world::children`).
    NoChild { pid: i32 },
}

impl core::fmt::Display for CallError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            CallError::Os(error) => write!(f, "{error}"),
            CallError::NoChild { pid } => write!(f, "process {pid} is no child of this process, or was reaped already"),
        }
    }
}

impl WaitError {
    /// The wait's system call failed with `error`.
    pub fn io(what: &'static str, error: std::io::Error) -> WaitError {
        WaitError::call(what, CallError::Os(error))
    }

    /// The system call's error, where the OS's error is what ended the wait.
    pub fn io_error(&self) -> Option<&std::io::Error> {
        match &self.why {
            retry::Why::Io(CallError::Os(error)) => Some(error),
            retry::Why::Io(CallError::NoChild { .. }) | retry::Why::Stuck { .. } | retry::Why::Ran { .. } => None,
        }
    }
}

impl core::error::Error for WaitError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match &self.why {
            retry::Why::Io(CallError::Os(error)) => Some(error),
            retry::Why::Io(CallError::NoChild { .. }) | retry::Why::Stuck { .. } | retry::Why::Ran { .. } => None,
        }
    }
}

/// The system call's own error where it failed, so its kind and OS code stay what they were;
/// a stuck clock, a child the kernel said exited and then had running, or a world's refusal, as
/// an error of its own kind with the wait's message.
impl From<WaitError> for std::io::Error {
    fn from(error: WaitError) -> std::io::Error {
        match error.why {
            retry::Why::Io(CallError::Os(error)) => error,
            retry::Why::Io(CallError::NoChild { .. }) | retry::Why::Stuck { .. } | retry::Why::Ran { .. } => std::io::Error::other(error),
        }
    }
}

/// A clock and a closure that makes one system call are one [`retry::Kernel`] ([`until`]): the
/// closure's OS error is the call's ([`CallError::Os`]).
impl<T, C: Clock, F: FnMut(Option<Duration>) -> std::io::Result<Once<T>>> retry::Kernel<T> for (&C, F) {
    fn once(&mut self, left: Option<Duration>) -> Result<Once<T>, CallError> {
        (self.1)(left).map_err(CallError::Os)
    }

    fn now(&self) -> Duration {
        self.0.now()
    }
}

#[cfg(target_os = "linux")]
#[expect(
    unsafe_code,
    reason = "the waits of a process where io_uring is refused: futex, ppoll, pidfd_open, waitid and clock_nanosleep, one call each"
)]
mod direct;
#[cfg(target_os = "linux")]
pub mod filtered;
#[cfg(target_os = "linux")]
#[expect(unsafe_code, reason = "Linux's waits: io_uring_enter, one call")]
mod linux;
#[cfg(target_os = "macos")]
#[expect(
    unsafe_code,
    reason = "macOS's waits: kevent, mach_wait_until and the wait on an address and its wake, one call each"
)]
mod macos;
#[cfg(not(any(unix, windows)))]
mod other;
#[cfg(target_os = "linux")]
#[expect(
    unsafe_code,
    reason = "a thread's wait ring: io_uring_setup, io_uring_enter, io_uring_register and its mappings"
)]
mod ring;
#[cfg(unix)]
mod unix;
#[cfg(windows)]
#[expect(
    unsafe_code,
    reason = "Windows' waits: GetQueuedCompletionStatusEx and WaitForSingleObject, one call each"
)]
mod windows;

#[cfg(target_os = "linux")]
pub use self::linux::sleep_until;
#[cfg(target_os = "linux")]
pub(crate) use self::linux::uring_enter;
#[cfg(target_os = "macos")]
pub(crate) use self::macos::kevent;
#[cfg(target_os = "macos")]
pub use self::macos::sleep_until;
#[cfg(not(any(unix, windows)))]
pub use self::other::sleep_until;
#[cfg(unix)]
pub use self::unix::readable;
#[cfg(windows)]
pub(crate) use self::windows::completions;
#[cfg(windows)]
pub use self::windows::{signaled, sleep_until};

#[cfg(test)]
mod tests;

/// How long ago this process began, on the clock a driver's `now()` reads, so that a stamp on
/// it can say time since the process started: macOS asks `proc_pid_rusage` (`wait/macos.rs`,
/// exact), Linux `/proc/self/stat` (`wait/linux.rs`, in 10 ms steps). Another system says
/// it cannot.
pub fn process_age() -> std::io::Result<Duration> {
    #[cfg(target_os = "macos")]
    return macos::process_age();
    #[cfg(target_os = "linux")]
    return linux::process_age();
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "blaze_core::wait::process_age: this system's process start is not asked yet",
    ))
}

/// The system's monotonic clock, counted from an origin: for code that has no driver to ask
/// for `now()`. A driver's own clock is one of these on the instant it began
/// ([`Monotonic::since`]), so its waits and its `now()` agree.
#[derive(Clone, Copy, Debug)]
pub struct Monotonic {
    origin: Instant,
}

impl Monotonic {
    /// A clock at zero now.
    #[expect(
        clippy::disallowed_methods,
        reason = "the one real clock of code with no driver: waits read time only through it"
    )]
    pub fn new() -> Monotonic {
        Monotonic { origin: Instant::now() }
    }

    /// A clock at zero at `origin`.
    pub fn since(origin: Instant) -> Monotonic {
        Monotonic { origin }
    }
}

impl Default for Monotonic {
    fn default() -> Monotonic {
        Monotonic::new()
    }
}

impl Clock for Monotonic {
    #[expect(
        clippy::disallowed_methods,
        reason = "the one real clock of code with no driver: waits read time only through it"
    )]
    fn now(&self) -> Duration {
        self.origin.elapsed()
    }
}

/// Waits for `once` to be ready by `deadline` on `clock` (forever for `None`), retrying it
/// with the time left recomputed from `clock` before every call. `once` makes one system call
/// with the time it is given (`None`: no limit) and says how it went: [`Once::Ready`] ends the
/// wait; [`Once::Interrupted`], [`Once::Spurious`] and [`Once::TimedOut`] are retried until the
/// deadline has passed on `clock`, so a call that returned early waits again for what is left.
/// An error of `once` ends the wait, named by `what`; so does a clock that does not move.
pub fn until<T>(
    what: &'static str,
    clock: &impl Clock,
    deadline: Option<Deadline>,
    once: impl FnMut(Option<Duration>) -> std::io::Result<Once<T>>,
) -> Result<Waited<T>, WaitError> {
    // The wait-for graph's row for this wait (docs/plan/design/named-locks.md): what this
    // thread is blocked on, so a convoy whose head sits in a kernel wait names it.
    let probe = crate::lock::installed();
    let registered = probe.map(|probe| {
        let now_ns = probe.now_ns();
        // The deadline on `clock` said on the probe's clock, by the time left to it; none for
        // `Deadline::NEVER`, whose wait ends only when what it waits for is ready.
        let deadline_ns = deadline.filter(|it| *it != Deadline::NEVER).map(|it| {
            let left = if it == Deadline::PASSED { Duration::ZERO } else { it.left(clock.now()) };
            now_ns.saturating_add(u64::try_from(left.as_nanos()).unwrap_or(u64::MAX))
        });
        crate::lock::graph::register(
            crate::lock::stall::Blocked::Wait(what),
            probe.span(),
            now_ns,
            deadline_ns,
            None,
            None,
        )
    });
    let waited = unlisted(what, clock, deadline, once);
    drop(registered);
    waited
}

/// [`until`] without the wait-for graph's row: for a wait whose caller is the row already (a
/// lock's acquire, a [`crate::lock::Signal`]'s wait), so a thread waits on one thing in the
/// graph, and so a lock's wait asks nothing of the probe (whose own calls may take locks).
pub(crate) fn unlisted<T>(
    what: &'static str,
    clock: &impl Clock,
    deadline: Option<Deadline>,
    once: impl FnMut(Option<Duration>) -> std::io::Result<Once<T>>,
) -> Result<Waited<T>, WaitError> {
    // A poll still has to observe readiness or an error. Once the deadline has passed,
    // the same reading proves expiry after that call too. Keep the proven retry loop
    // intact and give it that reading only for polls, never for an early timeout.
    let now = if deadline == Some(Deadline::PASSED) { Duration::ZERO } else { clock.now() };
    let retry = retry::Retry::new(what, deadline, now);
    if deadline.is_some_and(|it| it.passed(now)) {
        return retry::drive(retry, &mut (&parking::Still(now), once));
    }
    retry::drive(retry, &mut (clock, once))
}

/// Sleeps while `word` holds `expected`, until a [`word_wake`] of it or `deadline` on `clock`
/// (forever for `None`): the futex of a lock's word ([`crate::lock::raw`]), which any number of
/// threads of this process wait on at once. `Ready` when woken, when the word no longer held
/// `expected` or on a return with nothing (the caller looks at the word again), `Deadline`
/// once it passed. The kernel compares the word and blocks in one step, so a wake between the
/// caller's look and its wait is not lost. No row in the wait-for graph: the lock's is the row.
///
/// - Linux: `futex(FUTEX_WAIT_BITSET | FUTEX_PRIVATE_FLAG)` directly, on either driver
///   ([`choose`]): a lock is waited for by threads that have no ring, and by a thread whose
///   ring is in use, so it needs none.
/// - macOS: `os_sync_wait_on_address_with_deadline` (`wait/macos.rs`), as a park.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn word_wait(
    what: &'static str,
    word: &crate::atomic::AtomicU32,
    expected: u32,
    deadline: Option<Deadline>,
    clock: &impl Clock,
) -> Result<Waited<()>, WaitError> {
    #[cfg(target_os = "linux")]
    return direct::word_wait(what, word, expected, deadline, clock);
    #[cfg(target_os = "macos")]
    return macos::word_wait(what, word, expected, deadline, clock);
}

/// Wakes one thread sleeping in [`word_wait`] on `word`, or every one (`all`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn word_wake(word: &crate::atomic::AtomicU32, all: bool) {
    #[cfg(target_os = "linux")]
    direct::word_wake(word, all);
    #[cfg(target_os = "macos")]
    macos::word_wake(word, all);
}

/// Sleeps while the low 32 bits of `word` hold `expected`, until a [`wake_shared`] of it from
/// any process that maps the same memory (a file mapped shared, [`crate::shared`]) or
/// `deadline` on `clock`. `Ready` when woken or when the word no longer held `expected`
/// (the caller looks at it again either way), `Deadline` once it passed. The kernel compares
/// the word in the same step as it blocks, so a wake between the caller's look and its wait is
/// not lost. The word is little-endian, its low half at its address.
///
/// - Linux: on the thread's wait ring, `IORING_OP_FUTEX_WAIT` of `FUTEX2_SIZE_U32` without
///   `FUTEX2_PRIVATE`; on the direct driver ([`choose`]) `futex(FUTEX_WAIT_BITSET)` to an
///   absolute time without `FUTEX_PRIVATE_FLAG`. Either keys the wait by the mapped page.
/// - macOS: `os_sync_wait_on_address_with_deadline` with `OS_SYNC_WAIT_ON_ADDRESS_SHARED`, to an
///   absolute Mach time (`wait/macos.rs`): keyed by the shared mapping's object.
/// - Windows: `WaitOnAddress` (`wait/windows.rs`) on the low 32 bits with recomputed deadlines.
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
pub fn wait_shared(
    what: &'static str,
    word: &core::sync::atomic::AtomicU64,
    expected: u32,
    deadline: Deadline,
    clock: &impl Clock,
) -> Result<Waited<()>, WaitError> {
    #[cfg(target_os = "linux")]
    return match choice::chosen() {
        Waits::Ring => ring::wait_shared(what, word, expected, deadline, clock),
        Waits::Direct => direct::wait_shared(what, word, expected, deadline, clock),
    };
    #[cfg(target_os = "macos")]
    return macos::wait_shared(what, word, expected, deadline, clock);
    #[cfg(windows)]
    return windows::wait_shared(what, word, expected, deadline, clock);
}

/// Wakes every thread of every process sleeping in [`wait_shared`] on `word`. One
/// `futex(FUTEX_WAKE)` without `FUTEX_PRIVATE_FLAG` on Linux (from either driver: a wake does
/// not block), `os_sync_wake_by_address_all` with `OS_SYNC_WAKE_BY_ADDRESS_SHARED` on macOS,
/// `WakeByAddressAll` on Windows.
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
pub fn wake_shared(word: &core::sync::atomic::AtomicU64) {
    #[cfg(target_os = "linux")]
    direct::wake_shared(word);
    #[cfg(target_os = "macos")]
    macos::wake_shared(word);
    #[cfg(windows)]
    windows::wake_shared(word);
}

/// One thread's park, woken from any thread: a token, as std's `thread::park` is (an unpark
/// before the park makes it return at once), with an absolute deadline on an injected clock.
/// On Linux the park is `IORING_OP_FUTEX_WAIT` on the thread's wait ring and the unpark
/// `IORING_OP_FUTEX_WAKE` on the waker's (a plain `FUTEX_WAKE` from a thread with no ring), or,
/// in a process that chose the direct driver ([`choose`]), `FUTEX_WAIT_BITSET` to an absolute
/// time and `FUTEX_WAKE`. On macOS the park is `os_sync_wait_on_address_with_deadline` on the
/// word to an absolute Mach time and the unpark `os_sync_wake_by_address_any` (`wait/macos.rs`).
/// Elsewhere std's park, until that system's address wait lands. Only one thread parks on a
/// `Parker`; nothing signals it.
pub struct Parker {
    word: crate::atomic::AtomicU32,
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    thread: crate::lock::Lock<Option<std::thread::Thread>>,
}

impl Parker {
    pub fn new() -> Parker {
        Parker {
            word: crate::atomic::AtomicU32::new(parking::EMPTY),
            #[cfg(not(any(target_os = "linux", target_os = "macos")))]
            thread: crate::lock::Lock::unrecorded("wait.parker.thread", None),
        }
    }

    /// Parks the calling thread for `what` until an unpark (`Ready`) or `deadline` on `clock`
    /// (`Deadline`; forever for `None`).
    pub fn park(
        &self,
        what: &'static str,
        deadline: Option<Deadline>,
        clock: &impl Clock,
    ) -> Result<Waited<()>, WaitError> {
        self.park_on(what, deadline, clock, clock.now())
    }

    /// Parks for at most `within`, measured from the same instant as the park meter.
    pub fn park_for(
        &self,
        what: &'static str,
        within: Duration,
        clock: &impl Clock,
    ) -> Result<Waited<()>, WaitError> {
        let began = clock.now();
        self.park_on(what, Some(Deadline::after(began, within)), clock, began)
    }

    /// The metered park on the kernel this process chose.
    fn park_on(
        &self,
        what: &'static str,
        deadline: Option<Deadline>,
        clock: &impl Clock,
        began: Duration,
    ) -> Result<Waited<()>, WaitError> {
        // The thread's meter (D169): one park and its time on `clock`, the one this wait runs on.
        let parked = self.park_kernel(what, deadline, clock);
        let ns = u64::try_from(clock.now().saturating_sub(began).as_nanos()).unwrap_or(u64::MAX);
        blaze_meter::add(blaze_meter::Count::Parks, 1);
        blaze_meter::add(blaze_meter::Count::ParkNs, ns);
        parked
    }

    /// [`Parker::park`]'s wait, on the kernel this process chose.
    fn park_kernel(
        &self,
        what: &'static str,
        deadline: Option<Deadline>,
        clock: &impl Clock,
    ) -> Result<Waited<()>, WaitError> {
        let plant = parking::ParkPlant::None;
        #[cfg(target_os = "linux")]
        if choice::chosen() == Waits::Direct {
            let kernel = direct::Direct(&direct::Kernel);
            return parking::park(&self.word, &kernel, what, deadline, clock, plant);
        }
        parking::park(&self.word, &self.kernel(), what, deadline, clock, plant)
    }

    /// Wakes its thread, or makes its next park return at once.
    pub fn unpark(&self) {
        #[cfg(target_os = "linux")]
        if choice::chosen() == Waits::Direct {
            return parking::unpark(&self.word, &direct::Direct(&direct::Kernel));
        }
        parking::unpark(&self.word, &self.kernel());
    }

    /// The ring's futex: the kernel of a process that did not choose the direct driver.
    #[cfg(target_os = "linux")]
    fn kernel(&self) -> ring::Futexes {
        ring::Futexes
    }

    /// macOS's wait on an address: its futex.
    #[cfg(target_os = "macos")]
    fn kernel(&self) -> macos::Addresses {
        macos::Addresses
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    fn kernel(&self) -> ThreadPark<'_> {
        ThreadPark(&self.thread)
    }
}

impl Default for Parker {
    fn default() -> Parker {
        Parker::new()
    }
}

/// A future's waker that unparks the one thread parked on this [`Parker`]: what
/// [`block_on`] polls with, and any other thread that polls futures parked on its own.
// `std::task`, not `core::task`: `Wake` is alloc's (it takes `self: Arc<Self>`), re-exported by
// std only; core has `Waker` and `RawWaker` but no `Wake`.
impl std::task::Wake for Parker {
    fn wake(self: std::sync::Arc<Self>) {
        self.unpark();
    }

    fn wake_by_ref(self: &std::sync::Arc<Self>) {
        self.unpark();
    }
}

/// How [`block_on`] ended without the future's output.
#[derive(Debug)]
pub enum Unfinished {
    /// `within` passed first: the future is dropped, which cancels what it asked.
    TimedOut { what: &'static str, within: Duration },
    /// The wait itself failed.
    Wait(WaitError),
}

impl core::fmt::Display for Unfinished {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unfinished::TimedOut { what, within } => {
                write!(f, "waiting for {what}: not done in {within:?} (rule bounded-progress)")
            }
            Unfinished::Wait(error) => write!(f, "{error}"),
        }
    }
}

impl core::error::Error for Unfinished {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Unfinished::TimedOut { .. } => None,
            Unfinished::Wait(error) => Some(error),
        }
    }
}

/// `future` polled on this thread to its end, parked between polls on a [`Parker`] (this
/// module's deadline wait) for `what` (rule every-wait-says-what): at most `within` when given,
/// on a [`Monotonic`] clock begun at the call. `None` is for a future whose every wait is
/// bounded by deadlines of its own (an HTTP request's, which its client ends by its timeout),
/// and says so in `what`. The tree's one "poll a future on this thread": no runtime under it.
pub fn block_on<F: core::future::Future>(
    what: &'static str,
    within: Option<Duration>,
    future: F,
) -> Result<F::Output, Unfinished> {
    use std::{
        alloc::Global,
        sync::Arc,
        task::{Context, Poll},
    };
    let clock = Monotonic::new();
    let deadline = within.map(|it| Deadline::after(Clock::now(&clock), it));
    let parker = Arc::new_in(Parker::new(), Global);
    let waker = core::task::Waker::from(Arc::clone(&parker));
    let mut cx = Context::from_waker(&waker);
    let mut future = core::pin::pin!(future);
    // Bounded by `deadline` (or by the future's own, for `None`): each turn either ends the
    // future, or parks until a wake or the deadline, and the deadline ends the loop.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return Ok(output);
        }
        // A future can wake itself on every poll. Its token would let park
        // return Ready indefinitely without consulting the deadline.
        if deadline.is_some_and(|at| at.passed(Clock::now(&clock))) {
            return Err(Unfinished::TimedOut { what, within: within.unwrap_or(Duration::MAX) });
        }
        match parker.park(what, deadline, &clock) {
            Ok(Waited::Ready(())) => {}
            Ok(Waited::Deadline) => {
                return Err(Unfinished::TimedOut { what, within: within.unwrap_or(Duration::MAX) });
            }
            Err(error) => return Err(Unfinished::Wait(error)),
        }
    }
}

/// The park of a system with no wait of this module on an address yet: std's thread park,
/// the thread recorded before it says it is parked.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
struct ThreadPark<'a>(&'a crate::lock::Lock<Option<std::thread::Thread>>);

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
impl parking::Futex for ThreadPark<'_> {
    fn prepare(&self, _: &crate::atomic::AtomicU32) {
        *self.0.lock() = Some(std::thread::current());
    }

    fn wait<C: Clock>(
        &self,
        what: &'static str,
        word: &crate::atomic::AtomicU32,
        expected: u32,
        deadline: Option<Deadline>,
        clock: &C,
    ) -> Result<Waited<()>, WaitError> {
        until(what, clock, deadline, |left| {
            if word.load(core::sync::atomic::Ordering::Acquire) != expected {
                return Ok(Once::Ready(()));
            }
            use std::thread;
            match left {
                Some(left) => thread::park_timeout(left),
                None => thread::park(),
            }
            Ok(Once::Ready(()))
        })
    }

    fn wake(&self, _: &crate::atomic::AtomicU32) {
        if let Some(thread) = self.0.lock().as_ref() {
            thread.unpark();
        }
    }
}

/// Waits until the child `pid` has exited, by `deadline` on `clock` (forever for `None`),
/// leaving it unreaped: `IORING_OP_WAITID` with `WEXITED | WNOWAIT` on this thread's wait ring,
/// or, on the direct driver, a `ppoll` of its pidfd between two `waitid(WNOHANG | WNOWAIT)`.
/// A pid that is no child of this process (or one reaped already) fails with `ECHILD`.
#[cfg(target_os = "linux")]
pub fn exited(
    what: &'static str,
    pid: blaze_sys::posix::types::pid_t,
    deadline: Option<Deadline>,
    clock: &impl Clock,
) -> Result<Waited<()>, WaitError> {
    use reaping::Children as _;
    match choice::chosen() {
        Waits::Ring => ring::Kids.exited(what, pid, true, deadline, clock),
        Waits::Direct => direct::Direct(&direct::Kernel).exited(what, pid, true, deadline, clock),
    }
}

/// Reaps the child `pid` once it has exited, by `deadline` on `clock`: its status and what it
/// used. The wait is [`exited`]'s, then one `wait4(WNOHANG)`.
#[cfg(target_os = "linux")]
pub(crate) fn reap(
    what: &'static str,
    pid: blaze_sys::posix::types::pid_t,
    deadline: Option<Deadline>,
    clock: &impl Clock,
) -> Result<Waited<(core::ffi::c_int, blaze_sys::linux::Rusage)>, WaitError> {
    let plant = reaping::ReapPlant::None;
    match choice::chosen() {
        Waits::Ring => reaping::reap(what, &mut ring::Kids, pid, deadline, clock, plant),
        Waits::Direct => {
            reaping::reap(what, &mut direct::Direct(&direct::Kernel), pid, deadline, clock, plant)
        }
    }
}

/// Waits until `fd` is ready for `events` (`POLLIN`, `POLLPRI`, ...), by `deadline` on `clock`
/// (forever for `None`): its `revents`. One `IORING_OP_POLL_ADD` on this thread's wait ring, or
/// `ppoll` on the direct driver.
#[cfg(target_os = "linux")]
pub fn pollable(
    what: &'static str,
    fd: std::os::fd::RawFd,
    events: core::ffi::c_short,
    deadline: Option<Deadline>,
    clock: &impl Clock,
) -> Result<Waited<core::ffi::c_short>, WaitError> {
    match choice::chosen() {
        Waits::Ring => ring::poll(what, fd, events, deadline, clock),
        Waits::Direct => direct::poll(what, fd, events, deadline, clock),
    }
}
