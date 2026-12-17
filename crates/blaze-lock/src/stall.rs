//! The wait-for graph's analysis, a sans-IO core: given what every waiting thread is blocked
//! on and who holds it (the rows [`super::graph::snapshot_into`] takes), it says which waits
//! that are older than a threshold are a deadlock (a cycle of threads each waiting on a lock
//! the next holds) and which a convoy (a chain ending at a thread with no unique outgoing
//! edge, for example a thread waiting on IO). It reads no clock; `now_ns` is given.
//! It allocates only from the allocator it is handed, including each reported cycle.
//!
//! Each thread waits on at most one thing, so the graph is functional (one edge out of each
//! waiting thread, to the holder of what it waits on), and a walk from any waiter either
//! returns to a thread it passed (the cycle) or ends at a head.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![forbid(unsafe_code)]

use core::{alloc::Allocator, cell::Cell, fmt};

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{AllocFailure, Erased, Vec, cap};

use super::Mode;

/// What a waiting thread is blocked on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Blocked {
    /// A named lock, with the address that tells two locks of one name apart.
    Lock { name: &'static str, mode: Mode, at: usize },
    /// A [`super::Signal`]'s notify.
    Signal(&'static str),
    /// A kernel wait through [`crate::wait`] (an io_uring request, a child, a descriptor), by
    /// the `what` it was given.
    Wait(&'static str),
}

impl Blocked {
    /// As a report says it: `lock store.packs`, `signal pool.idle`, `wait uring_enter`.
    pub fn said(&self) -> (&'static str, &'static str) {
        match *self {
            Blocked::Lock { name, .. } => ("lock", name),
            Blocked::Signal(name) => ("signal", name),
            Blocked::Wait(what) => ("wait", what),
        }
    }
}

/// One thread's wait, as the snapshot took it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WaitRow {
    /// The thread, by [`super::thread_mark`]: what a lock's holder is stamped with.
    pub thread: u64,
    /// Its span when the wait began (the probe's), 0 for none.
    pub span: u64,
    /// When the wait began, on the probe's clock.
    pub since_ns: u64,
    /// When the wait ends by itself if nothing wakes it, on the probe's clock: `None` for a
    /// wait with no deadline (a lock, a plain signal wait, [`crate::wait::Deadline::NEVER`]).
    /// The task watchdog judges a wait with one by it.
    pub deadline_ns: Option<u64>,
    pub on: Blocked,
    /// Who holds what it waits on, by thread mark, when that is a lock someone holds.
    pub holder: Option<u64>,
    /// Where it asked (a lock's call site), when known.
    pub site: Option<&'static core::panic::Location<'static>>,
}

/// What a stall is. Its rows are in the allocator [`analyze_in`] was handed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stall<A: Allocator> {
    /// A cycle: each wait's holder is the next wait's thread, the last's the first's. Each
    /// row names a thread, what it waits on and (as the previous row's `on`) what it holds.
    /// The first row is the cycle's least thread.
    Deadlock { cycle: Vec<WaitRow, A> },
    /// A chain ending at `head`, which holds what the first link waits on. `head_wait`
    /// is its own wait if exactly one row names it as a waiter, otherwise `None`.
    /// `waiters` counts every wait whose chain ends at it.
    Convoy {
        head: u64,
        head_wait: Option<WaitRow>,
        /// What the head holds that the waiters directly behind it wait on: when they wait on
        /// different things it holds, what the oldest of them (in `oldest`'s order) waits on.
        holds: Blocked,
        waiters: usize,
        /// The oldest wait behind it: the least `since_ns`, and among waits queued at the same
        /// instant the least `thread`, then the least `span`.
        oldest: WaitRow,
    },
}

impl<A: Allocator> Stall<A> {
    /// One line, for `blaze status` and the build view, as of `now_ns` on the probe's clock:
    /// written where it is printed (`Display`), never made as text here.
    pub fn said(&self, now_ns: u64) -> Said<'_, A> {
        Said { stall: self, now_ns }
    }
}

/// A [`Stall`] as one line ([`Stall::said`]).
pub struct Said<'a, A: Allocator> {
    stall: &'a Stall<A>,
    now_ns: u64,
}

impl<A: Allocator> fmt::Display for Said<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ms = |row: &WaitRow| self.now_ns.saturating_sub(row.since_ns) / 1_000_000;
        match self.stall {
            Stall::Deadlock { cycle } => {
                f.write_str("deadlock:")?;
                for row in cycle.iter() {
                    let (kind, name) = row.on.said();
                    write!(f, " thread {} waits {kind} {name} ({} ms);", row.thread, ms(row))?;
                }
                Ok(())
            }
            Stall::Convoy { head, head_wait, holds, waiters, oldest } => {
                let (kind, name) = holds.said();
                write!(
                    f,
                    "convoy: {waiters} behind thread {head} on {kind} {name} (oldest {} ms); the head ",
                    ms(oldest)
                )?;
                match head_wait {
                    None => f.write_str("has no unique recorded wait"),
                    Some(it) => {
                        let (kind, name) = it.on.said();
                        write!(f, "is in {kind} {name} for {} ms", ms(it))
                    }
                }
            }
        }
    }
}

/// Why [`analyze_in`] gave no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StallError {
    /// The allocator it was handed refused the room for the analysis of `rows` waits: its
    /// tables, its walk and its answer.
    Memory { rows: usize, cause: AllocFailure },
}

impl fmt::Display for StallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StallError::Memory { rows, cause } => write!(
                f,
                "lock::stall::analyze_in: cannot analyze {rows} waits in progress: {cause}"
            ),
        }
    }
}

impl core::error::Error for StallError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        let StallError::Memory { cause, .. } = self;
        Some(cause)
    }
}

/// The order in which one wait is older than another: the least `since_ns` first, and among
/// waits queued at the same instant the least `thread`, then the least `span`. A total order on
/// the rows' contents, so which of two tied waits is the oldest never depends on which the
/// snapshot listed first.
fn age(row: &WaitRow) -> (u64, u64, u64) {
    (row.since_ns, row.thread, row.span)
}

/// The stalls among `waits` older than `threshold_ns` at `now_ns`: each deadlock once (by its
/// cycle's threads), each convoy once (by its head), deadlocks first by their least thread,
/// then convoys by how many wait behind them, most first, then by head. Everything it keeps
/// is in `alloc`; a refusal of it is [`StallError::Memory`], and nothing is half answered.
///
/// The invariant: the answer is a function of the rows' contents; it does not depend on the
/// order of the rows. Multiple active rows for one mark (nested probes or
/// simulated queues) give no unique outgoing edge for that mark.
pub fn analyze_in<A: Allocator + Clone>(
    waits: &[WaitRow],
    now_ns: u64,
    threshold_ns: u64,
    alloc: A,
) -> Result<Vec<Stall<A>, A>, StallError> {
    let n = waits.len();
    let refused = |cause| StallError::Memory { rows: n, cause };
    // Reserve the walk tables: a row is in at most one stall, one walk visits
    // each row at most once, and there is at most one convoy per head.
    struct Convoy<'a> {
        direct: &'a WaitRow,
        oldest: &'a WaitRow,
        waiters: usize,
    }
    let mut convoys: Map<u64, Convoy<'_>, FixedState, A> =
        Map::try_new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: Some(n) })
            .map_err(refused)?;
    let mut stalls: Vec<Stall<A>, A> =
        Vec::try_with_capacity_in(n, alloc.clone()).map_err(refused)?;
    // Each outgoing edge is walked once. A completed path either feeds a cycle or
    // shares its direct waiter with every later path joining it.
    #[derive(Clone, Copy)]
    enum Visit<'a> {
        Fresh(u64),
        Walking(usize),
        Finished(Option<(&'a WaitRow, u64)>),
    }
    // Once populated the map stays fixed, so each path can borrow its visit
    // cells directly. Ambiguous marks have no outgoing edge or visit state.
    let mut by_thread: Map<u64, Option<(Cell<Visit<'_>>, &WaitRow)>, FixedState, A> =
        Map::try_new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: Some(n) })
            .map_err(refused)?;
    for row in waits {
        match by_thread.get_mut(&row.thread) {
            Some(slot) => *slot = None,
            None => {
                let visit = row.holder.map_or(Visit::Finished(None), Visit::Fresh);
                by_thread.insert(row.thread, Some((Cell::new(visit), row)));
            }
        }
    }
    let old = |row: &WaitRow| now_ns.saturating_sub(row.since_ns) >= threshold_ns;
    let output = alloc;
    let scratch = Erased::new(&output);
    with alloc = scratch.handle() {
        let mut path = cap::Vec::<&(Cell<Visit<'_>>, &WaitRow)>::try_with_capacity(n)
            .map_err(refused)?;
        for row in waits {
            let Some(Some(seed)) = by_thread.get(&row.thread) else {
                continue;
            };
            path.clear();
            let mut current = seed;
            let direct = loop {
                match current.0.get() {
                    Visit::Finished(direct) => break direct,
                    Visit::Walking(start) => {
                        // Only this walk has Walking entries. Each recorded the length
                        // immediately before pushing its row, and the path only grows.
                        let members = path.as_slice().iter().skip(start).map(|entry| entry.1);
                        if members.clone().all(|member| member.deadline_ns.is_none())
                            && members.clone().any(old)
                        {
                            let mut cycle: Vec<WaitRow, A> =
                                Vec::try_with_capacity_in(members.len(), output.clone())
                                    .map_err(refused)?;
                            let mut least = 0;
                            let mut least_thread = u64::MAX;
                            for (index, member) in members.enumerate() {
                                cycle.push(*member);
                                if member.thread < least_thread {
                                    least_thread = member.thread;
                                    least = index;
                                }
                            }
                            cycle.rotate_left(least);
                            stalls.push(Stall::Deadlock { cycle });
                        }
                        break None;
                    }
                    Visit::Fresh(holder) => {
                        current.0.set(Visit::Walking(path.len()));
                        path.try_push(current).map_err(|err| refused(err.why))?;
                        match by_thread.get(&holder) {
                            Some(Some(next)) if next.1.holder.is_some() => current = next,
                            Some(_) | None => break Some((current.1, holder)),
                        }
                    }
                }
            };
            for entry in path.as_slice() {
                entry.0.set(Visit::Finished(direct));
            }
        }
    }
    // Count the entire convoy. Its oldest wait determines whether to report it.
    for row in waits {
        let Some(Some((visit, _))) = by_thread.get(&row.thread) else {
            continue;
        };
        let Visit::Finished(Some((direct, head))) = visit.get() else {
            continue;
        };
        match convoys.get_mut(&head) {
            Some(group) => {
                group.waiters += 1;
                if age(row) < age(group.oldest) {
                    group.oldest = row;
                }
                if age(direct) < age(group.direct) {
                    group.direct = direct;
                }
            }
            None => {
                convoys.insert(head, Convoy { direct, oldest: row, waiters: 1 });
            }
        }
    }
    for (&head, group) in convoys.iter() {
        if old(group.oldest) {
            stalls.push(Stall::Convoy {
                head,
                head_wait: by_thread.get(&head).and_then(Option::as_ref).map(|(_, row)| **row),
                holds: group.direct.on,
                waiters: group.waiters,
                oldest: *group.oldest,
            });
        }
    }
    // A key of each stall's own: a deadlock by its least thread (its first row; cycles share
    // no thread), a convoy by its count, then its head (one convoy per head). No two stalls
    // share a key, so the order is the rows' contents', not their positions'.
    stalls.sort_unstable_by_key(|it| match it {
        Stall::Deadlock { cycle } => (0u8, 0usize, cycle.first().map_or(0, |row| row.thread)),
        Stall::Convoy { head, waiters, .. } => (1u8, usize::MAX - waiters, *head),
    });
    Ok(stalls)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::{FailAt, TestHeap};

    use super::{AllocFailure, Blocked, Stall, StallError, WaitRow, analyze_in, cap};

    fn row(thread: u64, since_ns: u64, holder: Option<u64>) -> WaitRow {
        WaitRow {
            thread,
            span: thread,
            since_ns,
            deadline_ns: None,
            on: Blocked::Wait("test"),
            holder,
            site: None,
        }
    }

    #[test]
    fn convoy_counts_young_waiters_on_shared_paths_at_threshold() -> Result<(), StallError> {
        let mut rows = [
            row(1, 0, Some(3)),
            row(2, 9, Some(3)),
            row(3, 8, Some(4)),
            row(4, 7, None),
        ];
        assert!(analyze_in(&rows, 9, 10, TestHeap)?.is_empty());
        let stalls = analyze_in(&rows, 10, 10, TestHeap)?;
        let [Stall::Convoy { head: 4, head_wait, oldest, waiters: 3, .. }] = stalls.as_slice() else {
            panic!("expected all three waits behind the blocked head");
        };
        assert_eq!(*head_wait, Some(rows[3]));
        assert_eq!(*oldest, rows[0]);
        rows.reverse();
        assert_eq!(stalls, analyze_in(&rows, 10, 10, TestHeap)?);
        Ok(())
    }

    #[test]
    fn ambiguous_thread_marks_do_not_invent_cycles_by_row_order() -> Result<(), StallError> {
        let mut rows = [row(1, 0, Some(2)), row(2, 0, None), row(2, 1, Some(1))];
        let stalls = analyze_in(&rows, 10, 1, TestHeap)?;
        assert!(matches!(stalls.as_slice(), [Stall::Convoy { head: 2, waiters: 1, .. }]));
        rows.reverse();
        assert_eq!(stalls, analyze_in(&rows, 10, 1, TestHeap)?);
        Ok(())
    }

    #[test]
    fn self_cycle_ages_from_its_own_wait_even_after_clock_regression() -> Result<(), StallError> {
        let rows = [row(1, 0, Some(2)), row(2, 10, Some(2))];
        assert!(analyze_in(&rows, 9, 5, TestHeap)?.is_empty());
        assert!(analyze_in(&rows, 14, 5, TestHeap)?.is_empty());
        let stalls = analyze_in(&rows, 15, 5, TestHeap)?;
        let [Stall::Deadlock { cycle }] = stalls.as_slice() else {
            panic!("expected one self-cycle");
        };
        assert_eq!(cycle.as_slice(), &rows[1..]);
        Ok(())
    }

    #[test]
    fn a_cycle_with_a_deadline_can_break_itself() -> Result<(), StallError> {
        let mut rows = [row(1, 0, Some(2)), row(2, 0, Some(1))];
        rows[1].deadline_ns = Some(100);
        assert!(analyze_in(&rows, 10, 1, TestHeap)?.is_empty());
        rows[1].deadline_ns = None;
        assert_eq!(analyze_in(&rows, 10, 1, TestHeap)?.len(), 1);
        Ok(())
    }

    #[test]
    fn allocation_refusal_names_the_failed_layout_and_wait_count() {
        let rows = [row(1, 0, Some(1))];
        let alloc = FailAt::at(TestHeap, 0);
        assert!(matches!(
            analyze_in(&rows, 1, 1, &alloc),
            Err(StallError::Memory { rows: 1, cause: AllocFailure::Refused { .. } })
        ));
    }

    #[test]
    fn long_tail_never_enters_or_duplicates_the_cycle() -> Result<(), StallError> {
        with alloc = blaze_own::testing::heap().alloc() {
            let mut rows = cap::Vec::<WaitRow>::new();
            for thread in 1..4096 {
                rows.push(row(thread, 0, Some(thread + 1)));
            }
            rows.push(row(4096, 0, Some(4095)));
            let stalls = analyze_in(rows.as_slice(), 1, 1, TestHeap)?;
            let [Stall::Deadlock { cycle }] = stalls.as_slice() else {
                panic!("expected one cycle");
            };
            assert_eq!(cycle.as_slice(), &rows.as_slice()[4094..]);
            rows.as_mut_slice().reverse();
            assert_eq!(stalls, analyze_in(rows.as_slice(), 1, 1, TestHeap)?);
        }
        Ok(())
    }
}
