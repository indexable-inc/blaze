//! [`Flight`]: the first asker of a key computes it; everyone who asks while it runs waits for
//! that result under their own deadline; the result is then kept for later askers (std.md,
//! "Concurrency: what to reach for").
//!
//! ```text
//! let parsed = Flight::with_capacity_in("runtime.parsed", NonZeroUsize::new(256).unwrap(), alloc);
//! let module = parsed.ask(cx, path, |cx| parse(cx, &path))?;   // computed once, by one asker
//! ```
//!
//! - **Once per key, while it is kept.** At most one computation of a key runs at a time. An
//!   asker that finds it running waits for it ([`Flight::ask`] takes `cx`; a wait that stops
//!   is [`FlightError::Stopped`], and the computation goes on for the others).
//! - **A failure is shared, then forgotten.** A computation that returns an error, or panics,
//!   fails every asker waiting on it with that error ([`FlightError::Failed`],
//!   [`FlightError::Panicked`]) and leaves no entry: the next asker computes again.
//! - **Bounded.** The table holds at most `capacity` keys, its room allocated when it is made.
//!   A new key in a full table takes the place of the oldest finished one; when every key is
//!   still running, the asker gets [`FlightError::Full`] and nothing is computed.
//! - The table is a sans-IO core (`Table`) under one named lock, held only for a scan and a
//!   move, never across a computation. Each computation's outcome is its own cell
//!   (`blaze_own::Arc`), which its waiters hold, so evicting or failing an entry never strands
//!   one.
//! - **Cost.** A lookup is a scan of at most `capacity` keys under the lock (a table meant for
//!   thousands of keys wants a hashed core: same interface). A computation allocates its
//!   outcome cell; a kept value is cloned for each asker.
//! - Asking for a key from inside its own computation waits on itself: it ends at the deadline.

use core::alloc::AllocatorClone;
use core::{fmt, mem::DropGuard, num::NonZeroUsize};

use blaze_own::{Arc, Vec};

use crate::{
    Plant, Stopped,
    cx::Cx,
    sync::{Lock, Signal, wait_ready},
};

/// A table of keys computed once each, by their first asker. See the module's doc.
pub struct Flight<K, V, E, A: AllocatorClone> {
    table: Lock<Table<K, Arc<Attempt<V, E>, A>, A>>,
    alloc: A,
}

/// Why an ask gave no value.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error, given to every waiter
pub enum FlightError<E> {
    /// The computation of the key failed with this error.
    Failed { flight: &'static str, error: E },
    /// The computation of the key panicked (rule panics-fail-one-job: its own task failed too).
    Panicked { flight: &'static str },
    /// All table entries are busy or the flight exhausted its unique attempt numbers.
    Full { flight: &'static str, capacity: usize },
    /// The wait for the table or for another asker's computation stopped so.
    Stopped(Stopped),
}

/// One computation's outcome, which its waiters hold.
struct Attempt<V, E> {
    outcome: Lock<Option<Result<V, FlightError<E>>>>,
    done: Signal,
}

/// The table: a sans-IO core, its every step a function of it and its arguments. `H` is what
/// an asker holds of a computation (the driver's outcome cell; a test's id).
pub(crate) struct Table<K, H, A: core::alloc::Allocator> {
    entries: Vec<Entry<K, H>, A>,
    capacity: NonZeroUsize,
    /// Numbers each computation, so a finish names the one it ends.
    next: u64,
    plant: Plant,
}

pub(crate) struct Entry<K, H> {
    key: K,
    attempt: u64,
    running: bool,
    held: H,
}

/// What [`Table::ask`] says to do.
pub(crate) enum Ask<K, H> {
    /// Compute the key, as computation `attempt`, and finish it with [`Table::finish`].
    Compute { attempt: u64, held: H, evicted: Option<Entry<K, H>> },
    /// Wait for this computation's outcome (one that ended has it already).
    Wait { attempt: u64, held: H },
    /// No free entry or unique attempt number remains.
    Full,
}

impl<K: Eq + Clone, H: Clone, A: core::alloc::Allocator> Table<K, H, A> {
    pub(crate) fn with_capacity_in(capacity: NonZeroUsize, alloc: A, plant: Plant) -> Table<K, H, A> {
        Table { entries: Vec::with_capacity_in(capacity.get(), alloc), capacity, next: 0, plant }
    }

    /// `key` is asked for; `make` makes what its askers hold of a new computation.
    pub(crate) fn ask(&mut self, key: &K, make: impl FnOnce() -> H) -> Ask<K, H> {
        let replace = if let Some(at) = self.entries.iter().position(|entry| entry.key == *key) {
            let entry = &self.entries[at];
            let again = entry.running && self.plant == Plant::FlightComputesTwice;
            if !again {
                return Ask::Wait { attempt: entry.attempt, held: entry.held.clone() };
            }
            Some(at)
        } else if self.entries.len() == self.capacity.get() {
            // The oldest finished key gives its place; entries are in the order they came.
            match self.entries.iter().position(|entry| !entry.running) {
                Some(at) => Some(at),
                None => return Ask::Full,
            }
        } else {
            None
        };
        let attempt = self.next;
        let Some(next) = attempt.checked_add(1) else {
            return Ask::Full;
        };
        self.next = next;
        let held = make();
        // Prepare the replacement before unlinking anything. A failed allocation or
        // clone leaves the old entry in place. Its destructor must run after unlock.
        let entry = Entry { held: held.clone(), key: key.clone(), attempt, running: true };
        let evicted = replace.map(|at| self.entries.remove_shift(at));
        self.entries.push(entry);
        Ask::Compute { attempt, held, evicted }
    }

    /// The unique attempt number identifies the entry even on the unwind path, without
    /// invoking a key's equality code there. Return a failed entry for disposal outside the lock.
    pub(crate) fn finish(&mut self, attempt: u64, succeeded: bool) -> Option<Entry<K, H>> {
        let at = self.entries.iter().position(|entry| entry.attempt == attempt)?;
        if succeeded {
            self.entries[at].running = false;
            None
        } else {
            Some(self.entries.remove_shift(at))
        }
    }

    /// How many keys it holds.
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    /// The computations running now, by key.
    #[cfg(test)]
    pub(crate) fn running(&self) -> impl Iterator<Item = (&K, u64)> {
        self.entries.iter().filter(|entry| entry.running).map(|entry| (&entry.key, entry.attempt))
    }
}

impl<K: Eq + Clone, V: Clone, E: Clone, A: AllocatorClone> Flight<K, V, E, A> {
    /// A table named `name` of at most `capacity` keys, its room and its computations'
    /// outcome cells allocated in `alloc`.
    pub fn with_capacity_in(name: &'static str, capacity: NonZeroUsize, alloc: A) -> Flight<K, V, E, A> {
        Flight::planted(name, capacity, alloc, Plant::None)
    }

    pub(crate) fn planted(name: &'static str, capacity: NonZeroUsize, alloc: A, plant: Plant) -> Flight<K, V, E, A> {
        // clone: allocators that are clones of one another free each other's blocks.
        let table = Table::with_capacity_in(capacity, alloc.clone(), plant);
        Flight { table: Lock::new(name, table), alloc }
    }

    /// The table's name.
    pub fn name(&self) -> &'static str {
        self.table.name()
    }

    /// The value of `key`: kept, computed now by `compute` (this asker is the first), or waited
    /// for (another asker is computing it), each under `cx`'s deadline.
    pub fn ask(&self, cx: &Cx, key: K, compute: impl FnOnce(&Cx) -> Result<V, E>) -> Result<V, FlightError<E>> {
        let flight = self.name();
        let mut table = self.table.lock(cx).map_err(FlightError::Stopped)?;
        let asked = table.ask(&key, || {
            // clone: allocators that are clones of one another free each other's blocks.
            let attempt = Attempt { outcome: Lock::new(flight, None), done: Signal::new(flight) };
            Arc::new_in(attempt, self.alloc.clone())
        });
        drop(table);
        match asked {
            Ask::Full => Err(FlightError::Full { flight, capacity: self.capacity() }),
            Ask::Wait { held, .. } => {
                // clone: the outcome, one copy for each asker.
                match wait_ready(cx, &held.outcome, &held.done, |outcome| outcome.clone()) {
                    Ok(outcome) => outcome,
                    Err(stopped) => Err(FlightError::Stopped(stopped)),
                }
            }
            Ask::Compute { attempt, held, evicted } => {
                // Arm cleanup before the evicted key or value runs any destructor.
                let unwinding = DropGuard::new((), |()| {
                    self.end(attempt, &held, Err(FlightError::Panicked { flight }));
                });
                drop(evicted);
                let made = compute(cx).map_err(|error| FlightError::Failed { flight, error });
                // V::clone and E::clone are user code too. Keep the claim guarded until
                // the waiters' copy exists, so a panic cannot strand a running entry.
                let outcome = made.clone();
                DropGuard::dismiss(unwinding);
                self.end(attempt, &held, outcome);
                made
            }
        }
    }

    /// Computation `attempt` ended with `outcome`: its waiters are told, and the table
    /// keeps or forgets the key. Both locks are held only for a move.
    fn end(&self, attempt: u64, held: &Attempt<V, E>, outcome: Result<V, FlightError<E>>) {
        let succeeded = outcome.is_ok();
        // A waiter may retry immediately on observing failure, even before notification.
        let removed = self.table.lock_briefly().finish(attempt, succeeded);
        *held.outcome.lock_briefly() = Some(outcome);
        held.done.notify_all();
        drop(removed);
    }

    /// The most keys it holds.
    pub fn capacity(&self) -> usize {
        self.table.lock_briefly().capacity.get()
    }

    /// How many keys it holds now.
    pub fn len(&self) -> usize {
        self.table.lock_briefly().len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<E: fmt::Display> fmt::Display for FlightError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FlightError::Failed { flight, error } => write!(f, "blaze_runtime::sync::flight {flight}: the computation failed: {error}"),
            FlightError::Panicked { flight } => write!(f, "blaze_runtime::sync::flight {flight}: the computation panicked (rule panics-fail-one-job)"),
            FlightError::Full { flight, capacity } => {
                write!(f, "blaze_runtime::sync::flight {flight}: no free entry or attempt number (capacity {capacity})")
            }
            FlightError::Stopped(stopped) => write!(f, "blaze_runtime::sync::flight: a wait stopped: {stopped}"),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for FlightError<E> {}

impl<K, V, E, A: AllocatorClone> fmt::Debug for Flight<K, V, E, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Flight").field("name", &self.table.name()).finish()
    }
}

#[cfg(all(test, panic = "unwind"))]
#[test]
fn panicking_outcome_clone_frees_the_claim() {
    use crate::{io::Io, mem::TASK_FRAME};

    struct FailsToClone;
    impl Clone for FailsToClone {
        fn clone(&self) -> Self {
            panic!("failed to copy the result for waiters");
        }
    }

    let io = Io::sim(7);
    let cx = io.cx(core::time::Duration::from_secs(1), TASK_FRAME).expect("a test frame");
    let flight: Flight<u8, u32, FailsToClone, _> =
        Flight::with_capacity_in("test.flight.clone", NonZeroUsize::MIN, blaze_own::testing::heap().alloc());
    let failed = crate::rt::catch_unwind(core::panic::AssertUnwindSafe(|| flight.ask(&cx, 1, |_| Err(FailsToClone))));
    assert!(failed.is_err());
    assert!(flight.is_empty());
    assert!(matches!(flight.ask(&cx, 1, |_| Ok(42)), Ok(42)));
}

#[cfg(all(test, panic = "unwind"))]
#[test]
fn panicking_eviction_frees_the_replacement_claim() {
    use crate::{io::Io, mem::TASK_FRAME};

    #[derive(Clone)]
    struct Value<'a>(&'a core::cell::Cell<bool>);
    impl Drop for Value<'_> {
        fn drop(&mut self) {
            if self.0.replace(false) {
                panic!("evicted value failed to drop");
            }
        }
    }

    let io = Io::sim(8);
    let cx = io.cx(core::time::Duration::from_secs(1), TASK_FRAME).expect("a test frame");
    let fail = core::cell::Cell::new(false);
    let flight: Flight<u8, Value<'_>, (), _> =
        Flight::with_capacity_in("test.flight.evict", NonZeroUsize::MIN, blaze_own::testing::heap().alloc());
    assert!(flight.ask(&cx, 1, |_| Ok(Value(&fail))).is_ok());
    fail.set(true);
    let failed = crate::rt::catch_unwind(core::panic::AssertUnwindSafe(|| flight.ask(&cx, 2, |_| Ok(Value(&fail)))));
    assert!(failed.is_err());
    assert!(flight.is_empty());
    assert!(flight.ask(&cx, 2, |_| Ok(Value(&fail))).is_ok());
}
