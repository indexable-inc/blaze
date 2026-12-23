//! Linearizability against a sequential model: a [`History`] records each operation's call and
//! return, and [`History::check`] looks for one order of the operations that puts each after
//! every operation that returned before it was called and gives each operation the result it
//! had when applied to the [`Spec`] in that order (Wing and Gong's search, with Lowe's memo of
//! (operations done, model state) pairs as porcupine and lincheck keep, so a state reached twice
//! is searched once).
//!
//! In a model "returned before it was called" is happens-before, not execution order: under C11
//! an acquire load run after another thread's store may still read an older value, so a lookup
//! run after an insert returned, on a thread that never synchronized with it, may miss it (the
//! happens-before linearizability of Batty, Dodds and Gotsman's "Library abstraction for C/C++
//! concurrency"). Outside a model it is the order the calls ran in. The history's own
//! bookkeeping is `std`'s, invisible to the model: it adds no schedule point.

use core::{
    fmt::{self, Debug},
    hash::{Hash, Hasher},
    panic::Location,
};
use std::collections::{BTreeMap, btree_map::Entry};

use crate::{clock::Clock, rt};

/// A sequential model of a structure: its state, and what each operation does to it.
pub trait Spec: Clone + Eq + Hash {
    type Op: Debug;
    type Ret: PartialEq + Debug;

    fn apply(&mut self, op: &Self::Op) -> Self::Ret;
}

/// The most operations a history checks: done sets are a `u64`.
pub const MAX_OPS: usize = 64;

struct Event<S: Spec> {
    thread: usize,
    op: S::Op,
    ret: S::Ret,
    /// Its call and return in the order the run made them, for the listing and outside a model.
    call: u32,
    done: u32,
    /// In a model: what the thread had seen of each thread at the call, and its own clock at
    /// the return.
    clocks: Option<(Clock, u32)>,
}

impl<S: Spec> Event<S> {
    /// `self` returned before `later` was called.
    fn precedes(&self, later: &Event<S>) -> bool {
        match (self.clocks, later.clocks) {
            (Some((_, returned)), Some((seen, _))) => seen.get(self.thread) >= returned,
            (None, None) => self.done < later.call,
            (Some(_), None) | (None, Some(_)) => crate::fail("blaze-check: mixed history clocks"),
        }
    }
}

/// The operations of one execution, each with its thread, result, call and return.
pub struct History<S: Spec> {
    log: crate::held::Mutex<Log<S>>,
}

/// An operation has started and its result has yet to be published.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PendingOperations;

impl fmt::Display for PendingOperations {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("blaze-check: history has unfinished operations")
    }
}

impl core::error::Error for PendingOperations {}

struct Log<S: Spec> {
    events: Vec<Event<S>>,
    epoch: Option<u64>,
    clock: u32,
}

impl<S: Spec> Log<S> {
    fn tick(&mut self) -> u32 {
        let at = self.clock;
        self.clock = at.checked_add(1).unwrap_or_else(|| crate::fail("blaze-check: history clock exhausted"));
        at
    }

    fn complete(&self) -> Result<(), PendingOperations> {
        // Each published operation contributes two ticks. A pending call contributes
        // one, or two if its result is still being cloned for publication.
        if self.events.len().checked_mul(2) != Some(crate::index(self.clock)) {
            return Err(PendingOperations);
        }
        Ok(())
    }
}

impl<S: Spec> Default for History<S> {
    fn default() -> History<S> {
        History::new()
    }
}

impl<S: Spec> History<S> {
    pub fn new() -> History<S> {
        History {
            log: crate::held::Mutex::new(Log {
                events: Vec::with_capacity(MAX_OPS),
                epoch: None,
                clock: 0,
            }),
        }
    }

    /// Runs `run` as the operation `op` of the calling thread, and records it with its result.
    pub fn record(&self, op: S::Op, run: impl FnOnce(&S::Op) -> S::Ret) -> S::Ret
    where
        S::Ret: Clone,
    {
        let seen = rt::with(|rt| {
            let thread = rt.current();
            rt.thread(thread).map(|it| (thread, it.clock))
        }).transpose().unwrap_or_else(|why| crate::fail(why));
        let epoch = rt::current().map(|(_, epoch)| epoch);
        let call = {
            let mut log = self.log.lock();
            if log.clock == 0 {
                log.epoch = epoch;
            }
            if log.epoch != epoch {
                drop(log);
                crate::fail("blaze-check: clear history between executions");
            }
            log.tick()
        };
        let ret = run(&op);
        let done = self.log.lock().tick();
        // A tick, so what the thread releases from here on carries the return and nothing it
        // released before does.
        let returned = rt::with(|rt| {
            let thread = rt.tick();
            rt.thread(thread).map(|it| it.clock.get(thread))
        }).transpose().unwrap_or_else(|why| crate::fail(why));
        let (thread, clocks) = match (seen, returned) {
            (Some((thread, seen)), Some(returned)) => (thread, Some((seen, returned))),
            (None, None) => (0, None),
            (Some(_), None) | (None, Some(_)) => crate::fail("blaze-check: operation changed execution"),
        };
        // clone: an operation's return value, once per recorded operation
        let event = Event { thread, op, ret: ret.clone(), call, done, clocks };
        self.log.lock().events.push(event);
        ret
    }

    /// Panics, listing the history, if no linearization of it gives its results on `init`.
    /// Requires all recorded operations to have finished.
    /// Called inside a model, the panic is a finding with the schedule that made the history.
    #[track_caller]
    pub fn check(&self, init: S) {
        if let Err(why) = self.try_check(init) {
            crate::fail(why);
        }
    }

    #[track_caller]
    fn try_check(&self, init: S) -> Result<(), String> {
        let mut log = self.log.lock();
        log.complete().map_err(|error| error.to_string())?;
        let events = &mut log.events;
        if events.len() > MAX_OPS {
            return Err(format!(
                "blaze-check: a history of {} operations; `linear` checks up to {MAX_OPS}",
                events.len()
            ));
        }
        events.sort_unstable_by_key(|it| it.call);
        let before: Vec<u64> = events
            .iter()
            .map(|later| {
                events
                    .iter()
                    .enumerate()
                    .filter(|(_, it)| it.precedes(later))
                    .fold(0u64, |set, (at, _)| set | 1 << at)
            })
            // alloc: each operation's happens-before set, once per check
            .collect();
        // alloc: the memo, once per check
        let mut memo = Memo { seen: Vec::new(), first: BTreeMap::new() };
        let root = memo.insert(0, init)?.ok_or("blaze-check: duplicate initial memo state")?;
        if !linearizable(events, &before, 0, root, &mut memo)? {
            return Err(format!(
                "blaze-check: not linearizable: no order of these operations, each placed after \
                 every one whose return happens before its call, gives these results on the \
                 sequential model (at {}):\n{}",
                Location::caller(),
                Listing(events)
            ));
        }
        Ok(())
    }

    /// Forgets the recorded operations, for a history reused across calls.
    /// Returns [`PendingOperations`] without modifying the log if a call is in progress.
    pub fn clear(&self) -> Result<(), PendingOperations> {
        let mut log = self.log.lock();
        log.complete()?;
        log.events.clear();
        log.clock = 0;
        Ok(())
    }
}

const NONE: usize = usize::MAX;

/// The (operations done, state) pairs the search has reached (Lowe's memo). Each state is
/// stored once, moved in: `first` maps a pair's hash to the newest pair with that hash in
/// `seen`, and pairs with one hash chain through their third field. The search reads a state by
/// its index, so a step clones its parent's state once (to apply the operation to), where a set
/// of pairs needs a second clone to keep one while the search goes on with the other.
struct Memo<S> {
    seen: Vec<(u64, S, usize)>,
    /// Keyed by the pair's hash, so an ordered map needs no hasher of its own. The model
    /// checker sits below blaze-hash (whose table is checked by it), so it cannot use its maps.
    first: BTreeMap<u64, usize>,
}

/// The memo's hash of a pair: a multiply and fold per word. Pairs with one hash are told apart
/// by comparing them (the chain in `seen`), so its quality costs time, never a wrong answer.
struct Mix(u64);

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 29)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(23) ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn write_usize(&mut self, word: usize) {
        self.write_u64(u64::try_from(word).unwrap_or_else(|_| crate::fail("history hash word exceeds u64")));
    }
}

impl<S: Spec> Memo<S> {
    /// Adds the pair; its index, or `None` if it is there already.
    fn insert(&mut self, done: u64, state: S) -> Result<Option<usize>, &'static str> {
        let mut mix = Mix(0);
        (done, &state).hash(&mut mix);
        let hash = mix.finish();
        let at = self.seen.len();
        match self.first.entry(hash) {
            Entry::Occupied(mut head) => {
                let mut cursor = *head.get();
                while cursor != NONE {
                    let (seen_done, seen_state, next) = self.seen.get(cursor)
                        .ok_or("blaze-check: invalid memo chain")?;
                    if *seen_done == done && *seen_state == state {
                        return Ok(None);
                    }
                    cursor = *next;
                }
                self.seen.push((done, state, *head.get()));
                head.insert(at);
            }
            Entry::Vacant(slot) => {
                self.seen.push((done, state, NONE));
                slot.insert(at);
            }
        }
        Ok(Some(at))
    }
}

/// Whether the operations not in `done` can follow in some order allowed by the run, from the
/// state at `state` in `memo`: `before` holds, per operation, the set of operations that must
/// come before it.
fn linearizable<S: Spec>(
    events: &[Event<S>],
    before: &[u64],
    done: u64,
    state: usize,
    memo: &mut Memo<S>,
) -> Result<bool, &'static str> {
    let all = if events.len() == MAX_OPS { u64::MAX } else { (1u64 << events.len()) - 1 };
    if done == all {
        return Ok(true);
    }
    for (at, (event, &required)) in events.iter().zip(before).enumerate() {
        if done & (1 << at) != 0 || required & !done != 0 {
            continue;
        }
        // clone: a search node's state, one per child (the memo keeps the parent's)
        let mut next = memo.seen.get(state)
            .ok_or("blaze-check: missing linearization state")?
            .1.clone();
        if next.apply(&event.op) != event.ret {
            continue;
        }
        let done = done | (1 << at);
        if let Some(next) = memo.insert(done, next)? {
            if linearizable(events, before, done, next, memo)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

struct Listing<'a, S: Spec>(&'a [Event<S>]);

impl<S: Spec> fmt::Display for Listing<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for event in self.0 {
            writeln!(
                f,
                "  thread {}: {:?} -> {:?} (called at {}, returned at {})",
                event.thread, event.op, event.ret, event.call, event.done
            )?;
        }
        Ok(())
    }
}
