//! The clock (packages/runtime/std.md, `Clock`): monotonic time on the driver's clock (the
//! simulation's is virtual), deadlines on it, and sleeps that end by the task's deadline; the
//! wall clock on the file system's time base ([`Clock::wall`]), and time since the process
//! began ([`Clock::since_process_start`]).

use alloc::{format, string::String, sync::Arc};
use core::time::Duration;

use blaze_core::{Done, Effect, wait::Deadline};

use crate::{Stopped, cx::Cx, io::Io};

/// A moment on the driver's monotonic clock, from when the driver began.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Instant(Duration);

impl Instant {
    /// Time since the driver began.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn since_start(self) -> Duration {
        self.0
    }

    /// Time from `earlier` to this; `None` when `earlier` is the later of the two (it was
    /// once zero then, unsaid).
    ///
    /// The contract: it answers exactly when `earlier` is not the later one.
    #[core::contracts::ensures(move |r: &Option<Duration>| r.is_some() == (earlier.0 <= self.0))]
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn since(self, earlier: Instant) -> Option<Duration> {
        self.0.checked_sub(earlier.0)
    }

    /// The deadline at this moment.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn deadline(self) -> Deadline {
        Deadline::at(self.0)
    }

    /// The moment `by` after this one (std's `Instant + Duration`); `None` past the clock's
    /// range, never wrapped.
    #[blaze::pure]
    #[blaze::nopanic(trusted = "core::time::Duration::checked_add returns None on overflow and never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn checked_add(self, by: Duration) -> Option<Instant> {
        self.0.checked_add(by).map(Instant)
    }

    /// The moment `by` before this one (std's `Instant - Duration`); `None` before the
    /// driver began.
    #[blaze::pure]
    #[blaze::nopanic(trusted = "core::time::Duration::checked_sub returns None on underflow and never panics")]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn checked_sub(self, by: Duration) -> Option<Instant> {
        self.0.checked_sub(by).map(Instant)
    }
}

/// A reading of the wall clock ([`Clock::wall`]), in ns since the Unix epoch.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Wall {
    ns: u64,
}

impl Wall {
    /// Nanoseconds since the Unix epoch: what [`crate::fs::Stamp`]'s times count.
    pub fn as_ns(self) -> u64 {
        self.ns
    }

    pub fn secs(self) -> u64 {
        self.ns / 1_000_000_000
    }

    pub fn subsec_nanos(self) -> u32 {
        self.since_epoch().subsec_nanos()
    }

    /// Time since the Unix epoch: std's `SystemTime::now().duration_since(UNIX_EPOCH)`, which
    /// here cannot fail (a reading is never before the epoch).
    pub fn since_epoch(self) -> Duration {
        Duration::from_nanos(self.ns)
    }

    /// Time from `earlier` to this; `None` when `earlier` is the later of the two (the wall
    /// clock was set back between the readings), as std's `SystemTime::duration_since` errs.
    pub fn since(self, earlier: Wall) -> Option<Duration> {
        self.ns.checked_sub(earlier.ns).map(Duration::from_nanos)
    }
}

/// When the process began against the driver's clock, read once as the world is made
/// ([`crate::host::HostFacts::born`]).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: a test's description of a world
pub enum Born {
    /// The driver's clock began this long after the process did: 0 in the simulation, whose
    /// process begins with its clock.
    Before(Duration),
    /// The system would not say when the process began: what it said.
    Unknown(Arc<str>),
}

/// [`Clock::since_process_start`] on a system that would not say when the process began.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct ProcessStartUnknown {
    pub said: Arc<str>,
}

impl core::fmt::Display for ProcessStartUnknown {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "runtime::clock: when the process began is not known: {}", self.said)
    }
}

impl core::error::Error for ProcessStartUnknown {}

/// Reads the driver's clock: from [`Io::clock`].
#[blaze::capability]
#[derive(Clone)]
pub struct Clock {
    io: Io,
}

/// What a sleep's timer said other than that it fired.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum SleepError {
    Stopped(Stopped),
    /// The driver answered the timer with something else, or failed it.
    Driver { span: &'static str, said: String },
}

impl core::fmt::Display for SleepError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SleepError::Stopped(stopped) => write!(f, "blaze_runtime::clock sleep: {stopped}"),
            SleepError::Driver { span, said } => {
                write!(f, "blaze_runtime::clock sleep of {span}: the driver said {said}")
            }
        }
    }
}

impl core::error::Error for SleepError {}

impl From<Stopped> for SleepError {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn from(stopped: Stopped) -> SleepError {
        SleepError::Stopped(stopped)
    }
}

impl Clock {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn new(io: Io) -> Clock {
        Clock { io }
    }

    pub fn now(&self) -> Instant {
        Instant(self.io.now())
    }

    /// Time from `at` to now (std's `Instant::elapsed`, which reads the process's clock; here
    /// the clock is the one handed). `None` when `at` is later than now: it was read from
    /// another world's clock, which is the caller's bug, said rather than made zero.
    pub fn elapsed(&self, at: Instant) -> Option<Duration> {
        self.now().since(at)
    }

    /// The wall clock now, on the time base a [`crate::fs::Stamp`]'s times are on (the file
    /// system's: ns since the Unix epoch), so a stamp can be set against it: a change within
    /// the file system's clock step of a sweep's start is racy. A native driver reads the
    /// system's; the simulation's is its seed's start plus the virtual clock, the clock its
    /// disk stamps writes by, so a file written this instant has a stamp at this wall time.
    /// It may step back (a wall clock is set): nothing is ordered by it but stamps.
    pub fn wall(&self) -> Wall {
        Wall { ns: self.io.wall_ns() }
    }

    /// Time from the process's start (its exec) to `at`: what a program's first stamp says of
    /// the time before `main`, the loader's included. On macOS exact, on Linux in the kernel's
    /// 10 ms ticks; in the simulation it is [`Instant::since_start`].
    pub fn since_process_start(&self, at: Instant) -> Result<Duration, ProcessStartUnknown> {
        // clone: the error's reason, a refcount.
        match self.io.host_facts(|it| it.born.clone()) {
            Born::Before(before) => Ok(before.saturating_add(at.0)),
            Born::Unknown(said) => Err(ProcessStartUnknown { said }),
        }
    }

    /// The deadline `wait` from now.
    pub fn after(&self, wait: Duration) -> Deadline {
        Deadline::after(self.io.now(), wait)
    }

    /// Waits until `at`, or until the task's deadline or cancellation, whichever comes first.
    pub fn sleep_until(&self, cx: &Cx, at: Deadline) -> Result<(), SleepError> {
        let after = at.left(self.io.now());
        match self.io.call(cx, |tag| Effect::Timer { after, tag })? {
            Done::Fired => Ok(()),
            done => Err(SleepError::Driver {
                span: cx.name(),
                // alloc: an error's message.
                said: format!("{done:?}"),
            }),
        }
    }

    /// Waits `wait`, or until the task's deadline or cancellation.
    pub fn sleep(&self, cx: &Cx, wait: Duration) -> Result<(), SleepError> {
        self.sleep_until(cx, self.after(wait))
    }
}

#[cfg(test)]
mod tests {
    use core::time::Duration;

    use super::{Instant, Wall};

    /// The arithmetic std callers move onto: adding then measuring gives back what was added,
    /// and each edge (past the range, before the start, a wall set back) is `None`, not a
    /// wrapped or zeroed value.
    #[test]
    fn instant_and_wall_arithmetic_round_trips_and_refuses_its_edges() {
        let at = Instant(Duration::from_millis(5));
        for by in [Duration::ZERO, Duration::from_nanos(1), Duration::from_secs(3)] {
            let later = at.checked_add(by).expect("in range");
            assert_eq!(later.since(at), Some(by));
            assert_eq!(later.checked_sub(by), Some(at));
        }
        assert_eq!(Instant(Duration::MAX).checked_add(Duration::from_nanos(1)), None);
        assert_eq!(at.checked_sub(Duration::from_millis(6)), None);
        assert_eq!(at.since(Instant(Duration::from_millis(6))), None);

        let (early, late) = (Wall { ns: 1_000 }, Wall { ns: 3_500_000_000 });
        assert_eq!(late.since(early), Some(Duration::from_nanos(3_499_999_000)));
        assert_eq!(early.since(late), None);
        assert_eq!(late.since_epoch(), Duration::new(3, 500_000_000));
    }
}
