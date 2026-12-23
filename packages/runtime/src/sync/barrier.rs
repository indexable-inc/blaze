//! [`Barrier`]: `parties` tasks each wait until all have arrived, then all go on together; std's
//! `sync::Barrier`, with the wait a wait like any other (rule 18): under the task's `Cx`, in a
//! span named for the barrier, ending in a typed [`BarrierError`] at the deadline or on
//! cancellation.
//!
//! ```text
//! let phase = Barrier::new(BarrierOpts { name: "build.phase", parties: NonZero::new(4).expect("4") });
//! // in each of the four tasks:
//! phase.wait(cx)?;
//! ```
//!
//! - **A waiter that stops takes its arrival back.** A task whose deadline passes (or whose
//!   scope is cancelled) before the last party arrives withdraws, so the barrier never releases
//!   with a party missing; the others go on waiting for a full count. If the release came between
//!   its stop and its withdrawal, it was released, and says so.
//! - **Reusable.** Each release begins a new generation: the count starts again, and a waiter
//!   of the old generation is released by the generation's change, never by a count it did not
//!   join.
//! - The count and the generation are a sans-IO core, [`BarrierCore`], under the barrier's
//!   `Lock`, its release told through a `Signal`; the core's tests plant
//!   [`BarrierPlant::WithdrawKeepsArrival`].

use core::{fmt, num::NonZero};

use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

use crate::{
    Stopped,
    cx::Cx,
    sync::{Lock, Signal, wait_ready},
};

/// What [`Barrier::new`] takes.
#[blaze::args]
pub struct BarrierOpts {
    /// The span its waits open and the name its errors give.
    pub name: &'static str,
    /// How many tasks must arrive before any goes on.
    pub parties: NonZero<u32>,
}

/// How a [`Barrier::wait`] ended, when it did not stop.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arrived {
    /// This task arrived last and released the others (std's `is_leader`): one a generation.
    Last,
    /// Another task's arrival released this one.
    Released,
}

/// Why [`Barrier::wait`] gave no [`Arrived`]: the wait stopped before the last party came, and
/// this task's arrival was taken back.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BarrierError {
    /// The barrier's name.
    pub barrier: &'static str,
    /// The parties it waits for, and how many had arrived (this task not counted) when it
    /// withdrew.
    pub parties: u32,
    pub arrived: u32,
    /// The deadline or cancellation that stopped it.
    pub stopped: Stopped,
}

/// `barrier B: A of P parties had arrived when <stopped>`.
impl Show for BarrierError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("barrier ")
            .str(self.barrier)
            .str(": ")
            .int(self.arrived)
            .str(" of ")
            .int(self.parties)
            .str(" parties had arrived when the wait stopped: ")
            .put_display(&self.stopped);
    }
}

impl fmt::Display for BarrierError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl core::error::Error for BarrierError {}

/// A planted bug for the core's control (rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum BarrierPlant {
    None,
    /// A withdrawing waiter leaves its arrival counted: the barrier then releases a later
    /// generation one party short.
    WithdrawKeepsArrival,
}

/// The count and the generation, under the barrier's lock: no IO, no waiting.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct BarrierCore {
    parties: u32,
    arrived: u32,
    generation: u64,
    plant: BarrierPlant,
}

/// What an arrival found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Arrival {
    /// The count is full: this generation is released, the next begun.
    Releases,
    /// Wait for `generation` to end.
    Waits { generation: u64 },
}

/// What a withdrawal found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Withdrawal {
    /// The arrival was taken back; `arrived` others are still counted.
    TakenBack { arrived: u32 },
    /// The generation had ended first: the waiter was released.
    WasReleased,
}

impl BarrierCore {
    pub(crate) const fn new(parties: NonZero<u32>, plant: BarrierPlant) -> BarrierCore {
        BarrierCore { parties: parties.get(), arrived: 0, generation: 0, plant }
    }

    pub(crate) fn arrive(&mut self) -> Arrival {
        self.arrived += 1;
        if self.arrived < self.parties {
            return Arrival::Waits { generation: self.generation };
        }
        self.arrived = 0;
        // Adjacent generations must remain distinct, including at the counter boundary.
        self.generation = self.generation.wrapping_add(1);
        Arrival::Releases
    }

    /// Whether the generation a waiter joined has ended.
    pub(crate) fn released(&self, generation: u64) -> bool {
        self.generation != generation
    }

    pub(crate) fn withdraw(&mut self, generation: u64) -> Withdrawal {
        if self.released(generation) {
            return Withdrawal::WasReleased;
        }
        if self.plant != BarrierPlant::WithdrawKeepsArrival {
            // An arrival of this generation is counted (this one): never below zero.
            self.arrived -= 1;
        }
        Withdrawal::TakenBack { arrived: self.arrived }
    }

    #[cfg(test)]
    pub(crate) fn arrived(&self) -> u32 {
        self.arrived
    }
}

/// `parties` tasks wait for each other; see the module.
pub struct Barrier {
    /// The core's, kept beside it to name in an error without the lock.
    parties: u32,
    core: Lock<BarrierCore>,
    released: Signal,
}

impl Barrier {
    /// No one arrived yet. Allocates nothing.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn new(opts: BarrierOpts) -> Barrier {
        Barrier::planted(opts, BarrierPlant::None)
    }

    pub(crate) const fn planted(opts: BarrierOpts, plant: BarrierPlant) -> Barrier {
        let BarrierOpts { name, parties } = opts;
        Barrier {
            parties: parties.get(),
            core: Lock::new(name, BarrierCore::new(parties, plant)),
            released: Signal::new(name),
        }
    }

    /// Its name.
    pub fn name(&self) -> &'static str {
        self.core.name()
    }

    /// Arrives, and waits under `cx` (its deadline and cancellation, in a span named for the
    /// barrier) until all `parties` have: [`Arrived::Last`] for the one whose arrival completed
    /// the count, [`Arrived::Released`] for the others. A stop before then takes the arrival
    /// back and is a [`BarrierError`]. Cost: the lock twice and one wait; the last arrival
    /// wakes every waiter (one notify).
    pub fn wait(&self, cx: &Cx) -> Result<Arrived, BarrierError> {
        let stopped = |stopped, arrived| BarrierError {
            barrier: self.name(),
            parties: self.parties,
            arrived,
            stopped,
        };
        let arrival = {
            let mut core = self.core.lock(cx).map_err(|why| stopped(why, 0))?;
            core.arrive()
        };
        let generation = match arrival {
            Arrival::Releases => {
                self.released.notify_all();
                return Ok(Arrived::Last);
            }
            Arrival::Waits { generation } => generation,
        };
        let cx = cx.span(self.name());
        match wait_ready(&cx, &self.core, &self.released, |core| core.released(generation).then_some(())) {
            Ok(()) => Ok(Arrived::Released),
            Err(why) => {
                // The lock is held only for a few moves of the count, so a wait that has already
                // stopped may take it.
                let withdrawal = self.core.lock_briefly().withdraw(generation);
                match withdrawal {
                    Withdrawal::WasReleased => Ok(Arrived::Released),
                    Withdrawal::TakenBack { arrived } => Err(stopped(why, arrived)),
                }
            }
        }
    }

    /// An arrival made as another task's would be, for the tests.
    #[cfg(test)]
    pub(crate) fn arrive_for_test(&self) -> Arrival {
        self.core.lock_briefly().arrive()
    }

    #[cfg(test)]
    pub(crate) fn arrived_for_test(&self) -> u32 {
        self.core.lock_briefly().arrived()
    }
}

#[cfg(test)]
mod tests {
    use core::{num::NonZero, time::Duration};

    use super::{Arrival, Arrived, Barrier, BarrierCore, BarrierOpts, BarrierPlant, Withdrawal};
    use crate::{Stopped, cx::Cx, io::Io, mem::TASK_FRAME};

    /// Longer than any wait here: only the deadlines the tests set end them.
    const BUDGET: Duration = Duration::from_secs(3600);

    fn root(io: &Io) -> Cx {
        io.cx(BUDGET, TASK_FRAME).expect("a test's root frame is made")
    }

    fn three() -> NonZero<u32> {
        NonZero::new(3).expect("3")
    }

    /// The core over a run of arrivals and withdrawals, against the count it must keep: every
    /// generation releases on exactly its `parties`-th counted arrival; a withdrawal takes one
    /// back unless its generation already ended. The plant's control: a withdrawal that keeps
    /// its arrival releases the next generation one short.
    fn releases_on_a_full_count(plant: BarrierPlant) -> Result<(), &'static str> {
        let mut core = BarrierCore::new(three(), plant);
        let Arrival::Waits { generation: first } = core.arrive() else { return Err("released at one of three") };
        // The first waiter stops and withdraws. Judged by what the count does next (the three
        // arrivals below), not by the count the core reports: that report is the planted
        // code's own word, and the control must be caught by its effect.
        if !matches!(core.withdraw(first), Withdrawal::TakenBack { .. }) {
            return Err("a withdrawal of a waiting generation was not taken back");
        }
        // Three fresh arrivals: only the third releases.
        for at in 1..=3 {
            match (at, core.arrive()) {
                (3, Arrival::Releases) => {}
                (3, Arrival::Waits { .. }) => return Err("three arrivals did not release"),
                (_, Arrival::Releases) => return Err("released before the count was full"),
                (_, Arrival::Waits { generation }) if generation != first => return Err("a generation ended early"),
                (_, Arrival::Waits { .. }) => {}
            }
        }
        // A waiter of the ended generation that withdraws late was released.
        if core.withdraw(first) != Withdrawal::WasReleased || !core.released(first) {
            return Err("a waiter of an ended generation was not released");
        }
        Ok(())
    }

    #[test]
    fn the_core_releases_on_a_full_count() {
        assert_eq!(releases_on_a_full_count(BarrierPlant::None), Ok(()));
    }

    /// The control.
    #[test]
    fn the_core_catches_a_withdrawal_that_keeps_its_arrival() {
        assert_eq!(releases_on_a_full_count(BarrierPlant::WithdrawKeepsArrival), Err("released before the count was full"));
    }

    /// One party: every wait is the last, at once.
    #[test]
    fn a_barrier_of_one_never_waits() {
        let io = Io::sim(1);
        let cx = root(&io);
        let alone = Barrier::new(BarrierOpts { name: "test.barrier.one", parties: NonZero::<u32>::MIN });
        assert_eq!(alone.wait(&cx), Ok(Arrived::Last));
        assert_eq!(alone.wait(&cx), Ok(Arrived::Last));
    }

    /// The arrival that completes the count is the last and waits for nothing.
    #[test]
    fn the_last_arrival_releases() {
        let io = Io::sim(2);
        let cx = root(&io);
        let phase = Barrier::new(BarrierOpts { name: "test.barrier.last", parties: three() });
        assert!(matches!(phase.arrive_for_test(), Arrival::Waits { .. }));
        assert!(matches!(phase.arrive_for_test(), Arrival::Waits { .. }));
        assert_eq!(phase.wait(&cx), Ok(Arrived::Last));
        assert_eq!(phase.arrived_for_test(), 0, "a release did not begin the next count");
    }

    /// A waiter whose deadline passes stops with the barrier's name and takes its arrival back.
    #[test]
    fn a_stopped_waiter_takes_its_arrival_back() {
        let io = Io::sim(3);
        let cx = root(&io);
        let clock = io.need_clock().expect("the simulation has a clock");
        let phase = Barrier::new(BarrierOpts { name: "test.barrier.stop", parties: three() });
        assert!(matches!(phase.arrive_for_test(), Arrival::Waits { .. }));
        let short = cx.until(clock.after(Duration::from_millis(5)));
        let stopped = phase.wait(&short).expect_err("two of three arrived");
        assert_eq!((stopped.barrier, stopped.parties, stopped.arrived), ("test.barrier.stop", 3, 1));
        assert!(matches!(stopped.stopped, Stopped::Deadline { .. }), "{stopped:?}");
        assert_eq!(phase.arrived_for_test(), 1, "the stopped waiter's arrival is still counted");
    }
}
