//! The wait-for graph's analysis, a sans-IO core: given what every waiting thread is blocked
//! on and who holds it (the rows [`super::graph::snapshot_into`] takes), it says which waits
//! that are older than a threshold are a deadlock (a cycle of threads each waiting on a lock
//! the next holds) and which a convoy (a chain that ends at one head: a thread running, or
//! waiting on something no thread holds, such as IO). It reads no clock; `now_ns` is given.
//! It allocates only from the allocator it is handed, all of it before the walk starts.
//!
//! Each thread waits on at most one thing, so the graph is functional (one edge out of each
//! waiting thread, to the holder of what it waits on), and a walk from any waiter either
//! returns to a thread it passed (the cycle) or ends at a head.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{alloc::Allocator, fmt};

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::Vec;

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
    /// A chain ending at `head`, which holds what the first link waits on and is not itself
    /// waiting on a lock another holds: `head_wait` is its own wait when it has one (IO, a
    /// signal), `None` when it is running. `waiters` counts every wait whose chain ends at it.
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
                    "convoy: {waiters} behind thread {head} on {kind} {name} (oldest {} ms); the head is ",
                    ms(oldest)
                )?;
                match head_wait {
                    None => f.write_str("running"),
                    Some(it) => {
                        let (kind, name) = it.on.said();
                        write!(f, "in {kind} {name} for {} ms", ms(it))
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
    /// tables, its walk and its answer, all taken before the walk starts.
    Memory { rows: usize },
}

impl fmt::Display for StallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StallError::Memory { rows } => write!(
                f,
                "lock::stall::analyze_in: the allocator refused the room to analyze {rows} waits in progress"
            ),
        }
    }
}

impl core::error::Error for StallError {}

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
/// order of the rows (each thread has at most one row, as the registry keeps it).
pub fn analyze_in<A: Allocator + Clone>(
    waits: &[WaitRow],
    now_ns: u64,
    threshold_ns: u64,
    alloc: A,
) -> Result<Vec<Stall<A>, A>, StallError> {
    let n = waits.len();
    let refused = StallError::Memory { rows: n };
    // Every table at its most before the walk: a row is in at most one stall, one walk visits
    // each row at most once, and there is at most one convoy per head.
    let mut by_thread: Map<u64, usize, FixedState, A> =
        Map::try_new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: Some(n) })
            .map_err(|_| refused)?;
    // head -> (index of the stall in `stalls`, the direct waiter its `holds` is taken from)
    let mut convoys: Map<u64, (usize, WaitRow), FixedState, A> =
        Map::try_new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: Some(n) })
            .map_err(|_| refused)?;
    let mut stalls: Vec<Stall<A>, A> =
        Vec::try_with_capacity_in(n, alloc.clone()).map_err(|_| refused)?;
    let mut seen_cycles: Vec<Vec<u64, A>, A> =
        Vec::try_with_capacity_in(n, alloc.clone()).map_err(|_| refused)?;
    // The walk from one wait, reused for every wait.
    let mut path: Vec<usize, A> =
        Vec::try_with_capacity_in(n + 1, alloc.clone()).map_err(|_| refused)?;
    for (i, row) in waits.iter().enumerate() {
        by_thread.insert(row.thread, i);
    }
    let old = |row: &WaitRow| now_ns.saturating_sub(row.since_ns) >= threshold_ns;
    for row in waits {
        // The walk from this wait, bounded by the number of waits (`bounded-progress`).
        path.clear();
        let mut at = by_thread[&row.thread];
        let mut end = None;
        for _ in 0..=n {
            if let Some(start) = path.iter().position(|&it| it == at) {
                end = Some(Err(start));
                break;
            }
            path.push(at);
            let here = &waits[at];
            match here.holder.and_then(|holder| by_thread.get(&holder).map(|&i| (holder, i))) {
                Some((_, next)) => at = next,
                None => {
                    end = Some(Ok(here.holder));
                    break;
                }
            }
        }
        match end {
            Some(Err(start)) => {
                let len = path.len() - start;
                let mut cycle: Vec<WaitRow, A> =
                    Vec::try_with_capacity_in(len, alloc.clone()).map_err(|_| refused)?;
                for &i in &path[start..] {
                    cycle.push(waits[i]);
                }
                if !cycle.iter().any(old) {
                    continue;
                }
                // Start at the least thread, not where the walk from this row entered it.
                let least =
                    cycle.iter().enumerate().min_by_key(|(_, it)| it.thread).map_or(0, |(i, _)| i);
                cycle.rotate_left(least);
                let mut key: Vec<u64, A> =
                    Vec::try_with_capacity_in(len, alloc.clone()).map_err(|_| refused)?;
                for it in cycle.iter() {
                    key.push(it.thread);
                }
                key.sort_unstable();
                if !seen_cycles.iter().any(|seen| *seen == key) {
                    seen_cycles.push(key);
                    stalls.push(Stall::Deadlock { cycle });
                }
            }
            Some(Ok(holder)) => {
                // The head: a holder that is not waiting, or the last thread on the path when
                // it waits on something no thread holds (IO, a signal). A wait with no holder
                // of its own is no convoy.
                // `direct` is the wait on this path directly behind the head.
                let last = waits[path[path.len() - 1]];
                let (head, direct) = match holder {
                    Some(head) => (head, last),
                    None if path.len() >= 2 => (last.thread, waits[path[path.len() - 2]]),
                    None => continue,
                };
                if !old(row) {
                    continue;
                }
                match convoys.get_mut(&head) {
                    Some((i, holds_from)) => {
                        if let Stall::Convoy { waiters, holds, oldest, .. } = &mut stalls[*i] {
                            *waiters += 1;
                            if age(row) < age(oldest) {
                                *oldest = *row;
                            }
                            if age(&direct) < age(holds_from) {
                                *holds_from = direct;
                                *holds = direct.on;
                            }
                        }
                    }
                    None => {
                        convoys.insert(head, (stalls.len(), direct));
                        stalls.push(Stall::Convoy {
                            head,
                            head_wait: None,
                            holds: direct.on,
                            waiters: 1,
                            oldest: *row,
                        });
                    }
                }
            }
            // The walk ran out of fuel: it cannot, each step visits a new wait.
            None => {}
        }
    }
    // A head that waits itself (on IO, a signal) says so.
    for stall in stalls.iter_mut() {
        if let Stall::Convoy { head, head_wait, .. } = stall
            && let Some(&i) = by_thread.get(head)
        {
            *head_wait = Some(waits[i]);
        }
    }
    // A key of each stall's own: a deadlock by its least thread (its first row; cycles share
    // no thread), a convoy by its count, then its head (one convoy per head). No two stalls
    // share a key, so the order is the rows' contents', not their positions'.
    stalls.sort_by_key(|it| match it {
        Stall::Deadlock { cycle } => (0u8, 0usize, cycle.first().map_or(0, |row| row.thread)),
        Stall::Convoy { head, waiters, .. } => (1u8, usize::MAX - waiters, *head),
    });
    Ok(stalls)
}
