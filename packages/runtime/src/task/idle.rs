//! The pool's idle protocol (std.md, "`Threads`", point 4): which workers are searching for
//! work, which are parked, and whom a spawn wakes. The protocol is these counters and each
//! worker's [`Mark`]; the park and the unpark themselves are the caller's (the pool parks on
//! `blaze_core::wait::Parker`, the model on blaze-check's `thread::park`).
//!
//! A worker's mark moves so (`W` the worker itself, `O` another thread):
//!
//! ```text
//! Busy -W-> Searching -W-> Busy          a searcher found work
//! Busy | Searching -W-> Parked           nothing found: going to sleep
//! Parked -W-> Busy                       woke (deadline, or work seen at the re-check)
//! Parked -O-> Searching                  a spawn's wake: the waker counts it as a searcher
//! Parked -O-> Busy -W-> Searching        a pinned wake: the worker counts itself on return
//! Parked -O-> Reserved                   `must_overlap` handed it a task (its mailbox)
//! Searching -O-> ReservedSearching       same, with a search count still to give back
//! Reserved | ReservedSearching -W-> Busy it took its mailbox
//! ```
//!
//! **A worker whose thread has not started is parked** ([`Idle::unstarted`]): the pool starts
//! a worker's thread when a wake first reaches it, not at its own making, and every worker's
//! mark begins at `Parked`, counted. A spawn's wake moves one to `Searching`, a `must_overlap`
//! to `Reserved`, with an unpark token kept for it, and then the waker starts its thread if it
//! has none (`Pool::rouse`, once a worker by a compare-and-swap); the thread's first act is
//! [`Idle::back`], the step after a park. A wake's order puts the started workers first
//! (`Pool::wake_order`), so a new thread starts only when no started worker is parked. So a task published before the worker's thread exists is found
//! as one published while it slept.
//!
//! Every move out of `Searching` or `Parked` is a compare-and-swap, since another thread may
//! move it to `Reserved` at the same moment; a move out of `Busy` or `Reserved` is the worker's
//! alone, a store.
//!
//! **No lost wake.** A worker going to sleep moves its mark to `Parked`, counts itself parked
//! and leaves the search (all `SeqCst`), then a `SeqCst` fence, then looks at every queue once
//! more ([`Idle::to_park`] is the first half; the look is the caller's). A spawner publishes
//! its task (the deque's `Release` store or the injection queue's lock), then a `SeqCst`
//! fence ([`Idle::wake_one`]), then reads the searching count, the parked count and the marks.
//! In the single order of `SeqCst` fences one of the two is first: if the sleeper's, the
//! spawner sees it parked (and wakes it, or sees a searcher that will find the task); if the
//! spawner's, the sleeper's look sees the task. The unpark is a token, so a wake between the
//! look and the park is kept.
//!
//! **No thundering herd.** A spawn wakes at most one worker, and none while a worker is
//! searching (that searcher will find the task); a searcher that finds work and was the last
//! one wakes one more ([`Idle::leave_search`] says so), so a burst of spawns fans out one
//! worker at a time. At most half the workers search at once ([`Idle::begin_search`]).

#[cfg(blaze_check)]
use blaze_check::sync::atomic::{AtomicU32, AtomicU64, Ordering, fence};
#[cfg(not(blaze_check))]
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering, fence};

use super::threads::Padded;

/// Words in [`Idle::parked_mask`]: 8 x 64 = 512 workers supported in O(1) via `trailing_zeros`.
pub(crate) const BITMAP_WORDS: usize = 8;

/// Workers directly covered by [`Idle::parked_mask`].
pub(crate) const BITMAP_WORKERS: usize = BITMAP_WORDS * 64;

/// Which pass of [`Idle::wake_one_bitmap`] is running: started workers before unstarted ones.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WakePass {
    Started,
    Unstarted,
}

const BUSY: u32 = 0;
const SEARCHING: u32 = 1;
const PARKED: u32 = 2;
const RESERVED: u32 = 3;
const RESERVED_SEARCHING: u32 = 4;

/// A planted bug for the model's control (rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum IdlePlant {
    None,
    /// [`Idle::wake_one`] reads the counts without its fence: a sleeper's re-check and the
    /// spawner's look can each miss the other.
    WakeSkipsFence,
    /// [`Idle::abort_park_at`] transitions `Parked -> Busy` (`Woke::Itself`) even when the worker
    /// was searching before `to_park_at`: reproduces the lost-searcher starvation bug where an
    /// aborted sleeper pops from its own queue as non-searching and leaves parked peers asleep
    /// while stealable work remains.
    AbortDropsSearcher,
}

/// One worker's place in the protocol.
pub(crate) struct Mark {
    state: AtomicU32,
}

/// How a parked worker came back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Woke {
    /// By itself: it is busy and not searching.
    Itself,
    /// By a spawn's wake: it is a searcher, already counted.
    Searching,
    /// By `must_overlap`: its mailbox holds a task.
    Reserved,
}

impl Mark {
    pub(crate) const fn new() -> Mark {
        Mark { state: AtomicU32::new(BUSY) }
    }

    /// The mark of a worker whose thread has not started: parked (the module's doc).
    pub(crate) const fn unstarted() -> Mark {
        Mark { state: AtomicU32::new(PARKED) }
    }

    /// Whether `must_overlap` handed it a task. `Acquire`: the mailbox was written before the
    /// reservation's compare-and-swap.
    pub(crate) fn reserved(&self) -> bool {
        matches!(self.state.load(Ordering::Acquire), RESERVED | RESERVED_SEARCHING)
    }

    /// The worker took its mailbox: busy again. Its own move, out of `Reserved`.
    pub(crate) fn took_mailbox(&self) {
        self.state.store(BUSY, Ordering::Relaxed);
    }
}

/// The pool's counts and O(1) parked-worker bitmap (up to 512 workers).
pub(crate) struct Idle {
    searching: Padded<AtomicU32>,
    parked: Padded<AtomicU32>,
    most_searching: u32,
    plant: IdlePlant,
    /// Bit `at` is set while worker `at` (`at < 512`) is parked (or unstarted). Owned solely by
    /// worker `at` (set before `to_park_at`'s `SeqCst` fence, cleared only by worker `at` in
    /// `back_at`), so no concurrent waker can ever clear a freshly parked worker's bit.
    parked_mask: [Padded<AtomicU64>; BITMAP_WORDS],
}

impl Idle {
    #[cfg(all(test, blaze_check))]
    pub(crate) fn new(workers: u32, plant: IdlePlant) -> Idle {
        Idle::with_groups(workers, 1, plant)
    }

    /// Pool idle protocol sized for `workers` across `groups` LLC/virtual groups: caps
    /// simultaneous searchers to at most `groups * 2` clamped to `8..=16` (and never more than
    /// `workers.div_ceil(2)`) so 128-core hosts do not suffer 64-way steal storms.
    pub(crate) fn with_groups(workers: u32, groups: u32, plant: IdlePlant) -> Idle {
        let cap = groups.max(1).saturating_mul(2).clamp(8, 16);
        Idle {
            searching: Padded(AtomicU32::new(0)),
            parked: Padded(AtomicU32::new(0)),
            most_searching: (workers / 2 + workers % 2).clamp(1, cap),
            plant,
            parked_mask: [const { Padded(AtomicU64::new(0)) }; BITMAP_WORDS],
        }
    }

    /// The protocol of `workers` whose threads have not started: each counted parked, its
    /// mark [`Mark::unstarted`] (the module's doc).
    #[cfg(all(test, blaze_check))]
    pub(crate) fn unstarted(workers: u32, plant: IdlePlant) -> Idle {
        Idle::unstarted_for(workers, 1, plant)
    }

    /// [`Idle::unstarted`] sized for `groups` worker groups, initializing [`Idle::parked_mask`]
    /// with bits `0..workers.min(512)` set.
    pub(crate) fn unstarted_for(workers: u32, groups: u32, plant: IdlePlant) -> Idle {
        let idle = Idle::with_groups(workers, groups, plant);
        idle.parked.0.store(workers, Ordering::Relaxed);
        let capped = usize::try_from(workers).unwrap_or(BITMAP_WORKERS).min(BITMAP_WORKERS);
        for word_idx in 0..BITMAP_WORDS {
            let base = word_idx * 64;
            let rem = capped.saturating_sub(base);
            let bits = if rem >= 64 {
                u64::MAX
            } else if rem > 0 {
                (1u64 << rem) - 1
            } else {
                0
            };
            if let Some(slot) = idle.parked_mask.get(word_idx) {
                slot.0.store(bits, Ordering::Relaxed);
            }
        }
        idle
    }

    /// The worker of `mark`, busy, asks to search: granted while fewer than [`Idle::most_searching`]
    /// workers search. Its mark moves `Busy -> Searching`, a store: nobody else moves a busy mark.
    pub(crate) fn begin_search(&self, mark: &Mark) -> bool {
        if self.searching.0.load(Ordering::SeqCst) >= self.most_searching {
            return false;
        }
        self.searching.0.fetch_add(1, Ordering::SeqCst);
        mark.state.store(SEARCHING, Ordering::SeqCst);
        true
    }

    /// The searcher of `mark` found a task: `false` when it was reserved meanwhile (it runs its
    /// mailbox first). Either way it is no longer searching; the second value says it was the
    /// last searcher, so it must wake one more ([`Idle::wake_one`]).
    pub(crate) fn found(&self, mark: &Mark) -> (bool, bool) {
        let busy = mark.state.compare_exchange(SEARCHING, BUSY, Ordering::SeqCst, Ordering::Acquire).is_ok();
        (busy, self.leave_search())
    }

    /// A searcher stops searching (it found work, or was reserved): whether it was the last.
    pub(crate) fn leave_search(&self) -> bool {
        self.searching.0.fetch_sub(1, Ordering::SeqCst) == 1
    }

    /// The first half of going to sleep (worker 0 shorthand for the model tests).
    #[cfg(all(test, blaze_check))]
    pub(crate) fn to_park(&self, mark: &Mark, searching: bool) -> bool {
        self.to_park_at(0, mark, searching)
    }

    /// The first half of going to sleep for worker `at`: the mark moves to `Parked` (from `Busy`,
    /// or `Searching` when `searching`), bit `at` is set in [`Idle::parked_mask`], the worker is
    /// counted parked and leaves the search, and a `SeqCst` fence follows. `false` when the mark
    /// was reserved meanwhile: the worker does not sleep (and has left the search).
    pub(crate) fn to_park_at(&self, at: usize, mark: &Mark, searching: bool) -> bool {
        let from = if searching { SEARCHING } else { BUSY };
        let parked = mark.state.compare_exchange(from, PARKED, Ordering::SeqCst, Ordering::Acquire).is_ok();
        if searching {
            self.searching.0.fetch_sub(1, Ordering::SeqCst);
        }
        if !parked {
            return false;
        }
        if let Some(word) = self.parked_mask.get(at / 64) {
            word.0.fetch_or(1u64 << (at % 64), Ordering::SeqCst);
        }
        self.parked.0.fetch_add(1, Ordering::SeqCst);
        fence(Ordering::SeqCst);
        true
    }

    /// Whether no worker is currently counted as searching.
    pub(crate) fn has_no_searchers(&self) -> bool {
        self.searching.0.load(Ordering::SeqCst) == 0
    }

    /// The worker of `mark`, parked (or about to), comes back (worker 0 shorthand for model tests).
    #[cfg(all(test, blaze_check))]
    pub(crate) fn back(&self, mark: &Mark) -> Woke {
        self.back_at(0, mark)
    }

    /// Worker `at` of `mark`, parked (or about to), comes back: transitions out of `Parked` (or
    /// observes `Searching`/`Reserved`) and clears its own bit in [`Idle::parked_mask`].
    pub(crate) fn back_at(&self, at: usize, mark: &Mark) -> Woke {
        self.leave_park_at(at, mark, false)
    }

    /// Worker `at` aborts its pending park because its post-fence `visible()` re-check saw work:
    /// restores `Searching` (`Parked -> Searching`) when `was_searching` is true or no other
    /// searcher exists (`searching == 0`), unless planted with [`IdlePlant::AbortDropsSearcher`].
    /// Keeps the searcher chain intact with zero spurious wakeups and zero lost wakeups.
    pub(crate) fn abort_park_at(&self, at: usize, mark: &Mark, was_searching: bool) -> Woke {
        let restore_search =
            self.plant != IdlePlant::AbortDropsSearcher && (was_searching || self.searching.0.load(Ordering::SeqCst) == 0);
        self.leave_park_at(at, mark, restore_search)
    }

    /// Shared transition out of `Parked` for worker `at`, clearing its `parked_mask` bit.
    fn leave_park_at(&self, at: usize, mark: &Mark, restore_search: bool) -> Woke {
        let target = if restore_search { SEARCHING } else { BUSY };
        let woke = match mark.state.compare_exchange(PARKED, target, Ordering::SeqCst, Ordering::Acquire) {
            Ok(_) => {
                if restore_search {
                    self.searching.0.fetch_add(1, Ordering::SeqCst);
                }
                self.parked.0.fetch_sub(1, Ordering::SeqCst);
                if restore_search { Woke::Searching } else { Woke::Itself }
            }
            // A reservation can race a wake before the worker returns from park.
            // Keep its search count until the worker sees the mailbox and leaves search.
            Err(SEARCHING | RESERVED_SEARCHING) => Woke::Searching,
            Err(BUSY) => {
                // A pinned wake. Count before publishing SEARCHING, as in begin_search.
                self.searching.0.fetch_add(1, Ordering::SeqCst);
                mark.state.store(SEARCHING, Ordering::SeqCst);
                Woke::Searching
            }
            Err(RESERVED) => Woke::Reserved,
            Err(other) => unreachable!("blaze_runtime::task::idle: a parked worker's mark was moved to {other}"),
        };
        if let Some(word) = self.parked_mask.get(at / 64) {
            word.0.fetch_and(!(1u64 << (at % 64)), Ordering::Release);
        }
        woke
    }

    /// O(1) bitmap wake: finds a parked worker via `trailing_zeros` on [`Idle::parked_mask`],
    /// trying started workers first (the near group `[near_first, near_first + near_len)` first,
    /// then the remaining words), then unstarted workers in the same order.
    pub(crate) fn wake_one_bitmap<'m>(
        &self,
        workers: usize,
        near_first: usize,
        near_len: usize,
        started_word: impl Fn(usize) -> u64,
        mark_of: impl Fn(usize) -> Option<&'m Mark>,
    ) -> Option<usize> {
        if self.plant != IdlePlant::WakeSkipsFence {
            fence(Ordering::SeqCst);
        }
        let words = blaze_core::chunks_for(workers, 64).min(BITMAP_WORDS);
        if words == 0 {
            return None;
        }
        for _attempt in 0..4usize {
            if self.parked.0.load(Ordering::SeqCst) == 0 {
                return None;
            }
            // Claim the single searcher slot BEFORE transitioning any worker's mark to SEARCHING:
            // prevents 128-core thundering herds (at most one waker moves searching 0->1) and
            // ensures `searching >= 1` before the woken worker can call `found()`/`leave_search()`.
            if self.searching.0.compare_exchange(0, 1, Ordering::SeqCst, Ordering::SeqCst).is_err() {
                return None;
            }
            if let Some(at) = self.scan_and_wake_bitmap(workers, words, near_first, near_len, &started_word, &mark_of) {
                return Some(at);
            }
            self.searching.0.fetch_sub(1, Ordering::SeqCst);
        }
        None
    }

    fn scan_and_wake_bitmap<'m>(
        &self,
        workers: usize,
        words: usize,
        near_first: usize,
        near_len: usize,
        started_word: &impl Fn(usize) -> u64,
        mark_of: &impl Fn(usize) -> Option<&'m Mark>,
    ) -> Option<usize> {
        let mut parked = [0u64; BITMAP_WORDS];
        let mut started = [0u64; BITMAP_WORDS];
        for w in 0..words {
            if let (Some(p_dst), Some(p_src)) = (parked.get_mut(w), self.parked_mask.get(w)) {
                *p_dst = p_src.0.load(Ordering::Acquire);
            }
            if let Some(s_dst) = started.get_mut(w) {
                *s_dst = started_word(w);
            }
        }
        let near_end = near_first.saturating_add(near_len);
        let near_w = (near_first / 64).min(words - 1);

        for pass in [WakePass::Started, WakePass::Unstarted] {
            if let Some(at) = self.wake_in_range(words, near_first, near_end, &parked, &started, pass, mark_of) {
                return Some(at);
            }
            for step in 0..words {
                let w = (near_w + step) % words;
                let p = parked.get(w).copied().unwrap_or(0);
                let s = started.get(w).copied().unwrap_or(0);
                let bits = match pass {
                    WakePass::Started => p & s,
                    WakePass::Unstarted => p & !s,
                };
                if let Some(at) = self.try_wake_bits(w, bits, mark_of) {
                    return Some(at);
                }
            }
        }

        // Tail scan only for machines with more than 512 workers.
        for at in BITMAP_WORKERS..workers {
            if let Some(mark) = mark_of(at) {
                if mark.state.compare_exchange(PARKED, SEARCHING, Ordering::SeqCst, Ordering::Relaxed).is_ok() {
                    self.parked.0.fetch_sub(1, Ordering::SeqCst);
                    return Some(at);
                }
            }
        }
        None
    }

    fn wake_in_range<'m>(
        &self,
        words: usize,
        range_start: usize,
        range_end: usize,
        parked: &[u64; BITMAP_WORDS],
        started: &[u64; BITMAP_WORDS],
        pass: WakePass,
        mark_of: &impl Fn(usize) -> Option<&'m Mark>,
    ) -> Option<usize> {
        if range_start >= range_end {
            return None;
        }
        let first_w = (range_start / 64).min(words);
        let last_w = ((range_end - 1) / 64 + 1).min(words);
        for w in first_w..last_w {
            let w_start = w * 64;
            let lo = range_start.max(w_start);
            let hi = range_end.min(w_start + 64);
            if lo >= hi {
                continue;
            }
            let count = hi - lo;
            let width_mask = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
            let group_mask = width_mask << (lo - w_start);
            let p = parked.get(w).copied().unwrap_or(0);
            let s = started.get(w).copied().unwrap_or(0);
            let sel = match pass {
                WakePass::Started => p & s,
                WakePass::Unstarted => p & !s,
            };
            if let Some(at) = self.try_wake_bits(w, sel & group_mask, mark_of) {
                return Some(at);
            }
        }
        None
    }

    fn try_wake_bits<'m>(
        &self,
        word_idx: usize,
        mut bits: u64,
        mark_of: &impl Fn(usize) -> Option<&'m Mark>,
    ) -> Option<usize> {
        while bits != 0 {
            let bit = usize::try_from(bits.trailing_zeros()).unwrap_or(0);
            let at = word_idx * 64 + bit;
            if let Some(mark) = mark_of(at) {
                if mark.state.compare_exchange(PARKED, SEARCHING, Ordering::SeqCst, Ordering::Relaxed).is_ok() {
                    self.parked.0.fetch_sub(1, Ordering::SeqCst);
                    return Some(at);
                }
            }
            bits &= bits - 1;
        }
        None
    }

    /// The second half of a spawn, after its task is published: the fence, then the index of
    /// the one worker to unpark (its mark moved `Parked -> Searching` and counted a searcher),
    /// or none while a worker searches or none is parked. `marks` is every worker, in the order
    /// the spawner prefers (its own group first).
    #[cfg(all(test, blaze_check))]
    pub(crate) fn wake_one<'m>(&self, marks: impl Iterator<Item = (usize, &'m Mark)>) -> Option<usize> {
        if self.plant != IdlePlant::WakeSkipsFence {
            fence(Ordering::SeqCst);
        }
        if self.parked.0.load(Ordering::SeqCst) == 0 {
            return None;
        }
        if self.searching.0.compare_exchange(0, 1, Ordering::SeqCst, Ordering::SeqCst).is_err() {
            return None;
        }
        for (at, mark) in marks {
            if mark.state.compare_exchange(PARKED, SEARCHING, Ordering::SeqCst, Ordering::Relaxed).is_ok() {
                self.parked.0.fetch_sub(1, Ordering::SeqCst);
                return Some(at);
            }
        }
        self.searching.0.fetch_sub(1, Ordering::SeqCst);
        None
    }

    /// The second half of a spawn onto one worker's own queue (its pinned queue): the fence,
    /// then whether to unpark it. Claim it as busy until it counts itself in leave_park_at.
    /// A worker can return before this waker finishes, even without an unpark.
    /// A worker that is busy or searching looks at its pinned queue before anything else.
    pub(crate) fn wake_this(&self, mark: &Mark) -> bool {
        fence(Ordering::SeqCst);
        if mark.state.compare_exchange(PARKED, BUSY, Ordering::SeqCst, Ordering::Relaxed).is_err() {
            return false;
        }
        self.parked.0.fetch_sub(1, Ordering::SeqCst);
        true
    }

    /// `must_overlap`'s reservation: a worker that is searching or parked, its mark moved to
    /// `Reserved` (after the caller wrote its mailbox, which this compare-and-swap publishes),
    /// or none. A parked one is uncounted here; a searching one leaves the search itself when
    /// it sees the mark.
    pub(crate) fn reserve(&self, mark: &Mark) -> bool {
        if mark.state.compare_exchange(PARKED, RESERVED, Ordering::SeqCst, Ordering::Relaxed).is_ok() {
            self.parked.0.fetch_sub(1, Ordering::SeqCst);
            return true;
        }
        mark.state.compare_exchange(SEARCHING, RESERVED_SEARCHING, Ordering::SeqCst, Ordering::Relaxed).is_ok()
    }

    /// Whether the mark is free to reserve now: searching or parked (one look).
    pub(crate) fn idle(&self, mark: &Mark) -> bool {
        matches!(mark.state.load(Ordering::Relaxed), SEARCHING | PARKED)
    }

    /// The counts, for a test: (searching, parked).
    #[cfg(test)]
    pub(crate) fn counts(&self) -> (u32, u32) {
        (self.searching.0.load(Ordering::SeqCst), self.parked.0.load(Ordering::SeqCst))
    }
}

/// Under the model checker (`RUSTFLAGS="--cfg blaze_check" cargo test -p blaze-runtime --release
/// model_idle`): a worker that finds nothing goes to sleep while a spawner publishes a task and
/// wakes; the worker never sleeps through the task (the model reports a deadlock if it does).
/// The control drops the spawner's fence. And the lazy start (`model_lazy_start`): two wakers
/// at once on a worker whose thread does not exist yet start it once and lose neither task;
/// the control starts it without the compare-and-swap.
#[cfg(all(test, blaze_check))]
mod model {
    use std::{
        panic::{AssertUnwindSafe, catch_unwind},
        sync::Arc,
    };

    use blaze_check::{
        sync::{
            Mutex,
            atomic::{AtomicBool, AtomicU32, Ordering},
        },
        thread,
    };

    use super::{Idle, IdlePlant, Mark, Woke};

    struct World {
        idle: Idle,
        mark: Mark,
        task: AtomicBool,
    }

    fn sleep_and_spawn(plant: IdlePlant) {
        let world = Arc::new(World { idle: Idle::new(1, plant), mark: Mark::new(), task: AtomicBool::new(false) });
        let worker = {
            let world = Arc::clone(&world);
            thread::spawn(move || {
                if !world.idle.to_park(&world.mark, false) {
                    return;
                }
                // The re-check after the fence: the task was published before it, or the
                // spawner will see this worker parked.
                while !world.task.load(Ordering::Relaxed) {
                    thread::park();
                    match world.idle.back(&world.mark) {
                        // Woken by the spawner: look again (it published first).
                        Woke::Searching => {}
                        Woke::Itself => {
                            if !world.idle.to_park(&world.mark, false) {
                                return;
                            }
                        }
                        Woke::Reserved => return,
                    }
                }
            })
        };
        world.task.store(true, Ordering::Relaxed);
        if world.idle.wake_one([(0, &world.mark)].into_iter()).is_some() {
            worker.thread().unpark();
        }
        worker.join().expect("the worker ends");
    }

    /// The control of the lazy start: how a waker starts the worker's thread.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Begin {
        /// A compare-and-swap of the worker's `thread`, as `Pool::rouse` (task/threads.rs).
        Once,
        /// A load, then a store: two wakers can both start the thread.
        Racy,
    }

    /// One worker of a pool whose thread does not exist yet, and two spawners.
    struct Lazy {
        idle: Idle,
        mark: Mark,
        begin: Begin,
        tasks: AtomicU32,
        begun: AtomicBool,
        starts: AtomicU32,
        /// The worker's parker: a token kept for a wake before its park, or before its thread.
        token: AtomicBool,
        thread: Mutex<Option<thread::Thread>>,
        handle: Mutex<Option<thread::JoinHandle<()>>>,
    }

    fn unpark(world: &Lazy) {
        world.token.store(true, Ordering::SeqCst);
        if let Some(thread) = &*world.thread.lock().expect("the thread's slot") {
            thread.unpark();
        }
    }

    fn park(world: &Lazy) {
        while !world.token.swap(false, Ordering::SeqCst) {
            thread::park();
        }
    }

    /// The worker's thread, as `Pool::work`: first `back`, as from a park, then the loop until
    /// it has run both tasks.
    fn work(world: &Lazy) {
        *world.thread.lock().expect("the thread's slot") = Some(thread::current());
        let mut taken = 0;
        let mut searching = match world.idle.back(&world.mark) {
            Woke::Searching => true,
            Woke::Itself => false,
            Woke::Reserved => unreachable!("nothing reserves in this model"),
        };
        loop {
            let published = world.tasks.load(Ordering::SeqCst);
            if published > taken {
                taken = published;
                if searching {
                    let _ = world.idle.found(&world.mark);
                    searching = false;
                }
                if taken == 2 {
                    return;
                }
                continue;
            }
            assert!(world.idle.to_park(&world.mark, searching), "nothing reserves in this model");
            // The re-check after the fence: published before it, or a spawner sees this parked.
            if world.tasks.load(Ordering::SeqCst) > taken {
                searching = world.idle.back(&world.mark) == Woke::Searching;
                continue;
            }
            park(world);
            searching = world.idle.back(&world.mark) == Woke::Searching;
        }
    }

    /// The worker's thread started, once: a second start is refused here, where it happens,
    /// before a second thread exists, so the finding is always this message (never a second
    /// worker's own failure on the shared mark, or a thread left unjoined), and the one
    /// worker that exists is the one `first_spawns` joins.
    fn start(world: &Arc<Lazy>) {
        let before = world.starts.fetch_add(1, Ordering::SeqCst);
        assert_eq!(before, 0, "the pool's thread was started other than once");
        let mine = Arc::clone(world);
        let handle = thread::spawn(move || work(&mine));
        *world.handle.lock().expect("the handle's slot") = Some(handle);
    }

    /// A spawn, as `Pool::spawn` then `Pool::rouse`: publish, wake (the unpark's token), then
    /// start the thread if it has none. Both spawners rouse: one stands for a spawn whose wake
    /// reached the worker, the other for a second wake of it before its thread runs (a
    /// `must_overlap`'s reservation moves a searching mark too), so the start races itself.
    fn spawn(world: &Arc<Lazy>) {
        world.tasks.fetch_add(1, Ordering::SeqCst);
        if world.idle.wake_one([(0, &world.mark)].into_iter()).is_some() {
            unpark(world);
        }
        match world.begin {
            Begin::Once => {
                if !world.begun.load(Ordering::Acquire)
                    && world.begun.compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire).is_ok()
                {
                    start(world);
                }
            }
            Begin::Racy => {
                if !world.begun.load(Ordering::Acquire) {
                    world.begun.store(true, Ordering::Release);
                    start(world);
                }
            }
        }
    }

    /// Two first spawns at once on a pool whose one worker has no thread: the thread is started
    /// once, and it runs both tasks (a lost spawn leaves it parked, a deadlock to the model).
    fn first_spawns(begin: Begin) {
        let world = Arc::new(Lazy {
            idle: Idle::unstarted(1, IdlePlant::None),
            mark: Mark::unstarted(),
            begin,
            tasks: AtomicU32::new(0),
            begun: AtomicBool::new(false),
            starts: AtomicU32::new(0),
            token: AtomicBool::new(false),
            thread: Mutex::new(None),
            handle: Mutex::new(None),
        });
        let spawners: [_; 2] = core::array::from_fn(|_| {
            let world = Arc::clone(&world);
            thread::spawn(move || spawn(&world))
        });
        for spawner in spawners {
            spawner.join().expect("a spawner ends");
        }
        assert_eq!(world.starts.load(Ordering::SeqCst), 1, "the pool's thread was started other than once");
        let handle = world.handle.lock().expect("the handle's slot").take().expect("a started thread");
        handle.join().expect("the worker ends");
    }

    #[test]
    fn model_lazy_start_begins_once_and_loses_no_spawn() {
        blaze_check::model(|| first_spawns(Begin::Once));
    }

    /// The interleaving that starts it twice: both spawners load `begun` as false before
    /// either stores true, so both call `start`, and the second's count is 1.
    #[test]
    fn model_lazy_start_catches_a_begin_without_its_compare_and_swap() {
        let found = catch_unwind(AssertUnwindSafe(|| blaze_check::model(|| first_spawns(Begin::Racy))));
        let report = found.err().expect("the model must find the thread started twice");
        let text = report
            .downcast_ref::<std::string::String>()
            .map(std::string::String::as_str)
            .or_else(|| report.downcast_ref::<&'static str>().copied())
            .expect("the model's report is text");
        assert!(text.contains("started other than once"), "the model found something else: {text}");
    }

    /// What the pool model plants (rule 53), each the removal of one safeguard of the lazy
    /// worker start (task/threads.rs, `Pool::rouse`, `Pool::wake_order`, `Pool::wait_left`).
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum PoolPlant {
        None,
        /// The wake's order leaves out the workers with no thread (`wake_order` without its
        /// second half): a task queued while no started worker is parked wakes nobody, and
        /// its join waits forever (a deadlock to the model).
        WakeSkipsUnstarted,
        /// `rouse` counts a start after it makes the thread: the started thread can leave
        /// before it is counted, so the last leave's wake of the stop is missed (the stop
        /// waits forever), or the stop sees every counted worker left while a thread runs.
        CountsAfterStart,
    }

    /// Two workers, neither with a thread, as the pool lays them out; the pool's own steps
    /// (`rouse`, `wake_order`, the worker's loop, the stop's wait) written over the protocol
    /// as task/threads.rs writes them, with a count of published tasks for its queues.
    struct Pool2 {
        idle: Idle,
        marks: [Mark; 2],
        /// Each worker's `thread` flag (`Pool::rouse`'s compare-and-swap).
        thread: [AtomicBool; 2],
        /// Each worker's parker: a token kept for a wake before its park, or before its thread.
        tokens: [AtomicBool; 2],
        threads: [Mutex<Option<thread::Thread>>; 2],
        handles: Mutex<Vec<thread::JoinHandle<()>>>,
        started: AtomicU32,
        left: AtomicU32,
        /// Threads that exist and have not left their loops: the oracle's.
        alive: AtomicU32,
        published: AtomicU32,
        taken: AtomicU32,
        stop: AtomicBool,
        /// The main thread's parker: a task's end and the last leave each unpark it.
        stopper: AtomicBool,
        stopper_thread: Mutex<Option<thread::Thread>>,
        plant: PoolPlant,
    }

    fn unpark_main(pool: &Pool2) {
        pool.stopper.store(true, Ordering::SeqCst);
        if let Some(thread) = &*pool.stopper_thread.lock().expect("the stopper's slot") {
            thread.unpark();
        }
    }

    fn park_main(pool: &Pool2) {
        while !pool.stopper.swap(false, Ordering::SeqCst) {
            thread::park();
        }
    }

    fn unpark_worker(pool: &Pool2, at: usize) {
        pool.tokens[at].store(true, Ordering::SeqCst);
        if let Some(thread) = &*pool.threads[at].lock().expect("the thread's slot") {
            thread.unpark();
        }
    }

    fn park_worker(pool: &Pool2, at: usize) {
        while !pool.tokens[at].swap(false, Ordering::SeqCst) {
            thread::park();
        }
    }

    /// `Pool::wake_order`: the started workers, then the others (unless planted out).
    fn wake_order(pool: &Pool2) -> Vec<usize> {
        let started = |at: &usize| pool.thread[*at].load(Ordering::Acquire);
        let mut order: Vec<usize> = (0..2).filter(started).collect();
        if pool.plant != PoolPlant::WakeSkipsUnstarted {
            order.extend((0..2).filter(|at| !started(at)));
        }
        order
    }

    /// `Pool::notify`.
    fn notify(pool: &Arc<Pool2>) {
        let order = wake_order(pool);
        if let Some(at) = pool.idle.wake_one(order.iter().map(|&at| (at, &pool.marks[at]))) {
            rouse(pool, at);
        }
    }

    /// `Pool::rouse`: the unpark's token, then the thread once.
    fn rouse(pool: &Arc<Pool2>, at: usize) {
        unpark_worker(pool, at);
        if pool.thread[at].load(Ordering::Acquire) {
            return;
        }
        if pool.thread[at].compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire).is_ok() {
            if pool.plant == PoolPlant::CountsAfterStart {
                start_thread(pool, at);
                pool.started.fetch_add(1, Ordering::AcqRel);
            } else {
                pool.started.fetch_add(1, Ordering::AcqRel);
                start_thread(pool, at);
            }
        }
    }

    fn start_thread(pool: &Arc<Pool2>, at: usize) {
        pool.alive.fetch_add(1, Ordering::SeqCst);
        let mine = Arc::clone(pool);
        let handle = thread::spawn(move || pool_work(&mine, at));
        pool.handles.lock().expect("the handles").push(handle);
    }

    /// One task off the published count, if any is left.
    fn take(pool: &Pool2) -> bool {
        loop {
            let taken = pool.taken.load(Ordering::SeqCst);
            if taken >= pool.published.load(Ordering::SeqCst) {
                return false;
            }
            if pool.taken.compare_exchange(taken, taken + 1, Ordering::SeqCst, Ordering::SeqCst).is_ok() {
                return true;
            }
        }
    }

    /// `Pool::work`: back as from a park, then find, run, park, until the stop.
    fn pool_work(pool: &Arc<Pool2>, at: usize) {
        *pool.threads[at].lock().expect("the thread's slot") = Some(thread::current());
        let mark = &pool.marks[at];
        let mut searching = pool.idle.back(mark) == Woke::Searching;
        loop {
            if take(pool) {
                // The task ran: its joiner is woken (a join, as the scope's `Tally::ended`).
                unpark_main(pool);
                if searching {
                    searching = false;
                    let (_busy, last) = pool.idle.found(mark);
                    if last {
                        notify(pool);
                    }
                }
                continue;
            }
            if pool.stop.load(Ordering::Acquire) {
                if searching {
                    pool.idle.leave_search();
                }
                break;
            }
            let was_searching = searching;
            assert!(pool.idle.to_park_at(at, mark, searching), "nothing reserves in this model");
            let visible = pool.taken.load(Ordering::SeqCst) < pool.published.load(Ordering::SeqCst);
            let woke = if visible {
                pool.idle.abort_park_at(at, mark, was_searching)
            } else if pool.stop.load(Ordering::Acquire) {
                pool.idle.back_at(at, mark)
            } else {
                park_worker(pool, at);
                pool.idle.back_at(at, mark)
            };
            searching = woke == Woke::Searching;
        }
        pool.alive.fetch_sub(1, Ordering::SeqCst);
        if pool.left.fetch_add(1, Ordering::AcqRel) + 1 == pool.started.load(Ordering::Acquire) {
            unpark_main(pool);
        }
    }

    /// Two spawns from outside the pool on two workers with no thread, a join of both (the
    /// main thread parks until each has run: a task no worker runs is a deadlock to the
    /// model), then the stop (as `Running::stop`, which is called with nothing queued: the
    /// flag, every worker's parker, the wait for every started worker to leave). The second
    /// spawn can meet the first worker parking, searching or not yet running, so its wake may
    /// choose the worker with no thread; the worker that finds the last task wakes the other,
    /// which can start it while the stop runs, so the stop can meet a start in flight. The
    /// oracle: no lost task (no deadlock), and once the stop's wait ends no worker's thread is
    /// running.
    fn lazy_pool(plant: PoolPlant) {
        let pool = Arc::new(Pool2 {
            idle: Idle::unstarted(2, IdlePlant::None),
            marks: [Mark::unstarted(), Mark::unstarted()],
            thread: [AtomicBool::new(false), AtomicBool::new(false)],
            tokens: [AtomicBool::new(false), AtomicBool::new(false)],
            threads: [Mutex::new(None), Mutex::new(None)],
            handles: Mutex::new(Vec::new()),
            started: AtomicU32::new(0),
            left: AtomicU32::new(0),
            alive: AtomicU32::new(0),
            published: AtomicU32::new(0),
            taken: AtomicU32::new(0),
            stop: AtomicBool::new(false),
            stopper: AtomicBool::new(false),
            stopper_thread: Mutex::new(None),
            plant,
        });
        *pool.stopper_thread.lock().expect("the stopper's slot") = Some(thread::current());
        for _ in 0..2 {
            pool.published.fetch_add(1, Ordering::SeqCst);
            notify(&pool);
        }
        while pool.taken.load(Ordering::SeqCst) < 2 {
            park_main(&pool);
        }
        pool.stop.store(true, Ordering::SeqCst);
        for at in 0..2 {
            unpark_worker(&pool, at);
        }
        while pool.left.load(Ordering::Acquire) != pool.started.load(Ordering::Acquire) {
            park_main(&pool);
        }
        assert_eq!(pool.alive.load(Ordering::SeqCst), 0, "a worker's thread outlived the stop");
        let handles: Vec<_> = pool.handles.lock().expect("the handles").drain(..).collect();
        for handle in handles {
            handle.join().expect("a worker ends");
        }
    }

    fn finding(plant: PoolPlant) -> std::string::String {
        let found = catch_unwind(AssertUnwindSafe(|| blaze_check::model(move || lazy_pool(plant))));
        let report = found.err().expect("the model must find the planted bug");
        report
            .downcast_ref::<std::string::String>()
            .cloned()
            .or_else(|| report.downcast_ref::<&'static str>().map(|it| (*it).to_string()))
            .expect("the model's report is text")
    }

    /// The invariant: the lazy pool idle protocol starts each worker thread at most once, counts starts before threads exit, loses no wake-up including for unstarted workers, and runs every spawned task.
    #[test]
    fn model_lazy_pool_runs_every_task_and_stops_after_every_start() {
        blaze_check::model(|| lazy_pool(PoolPlant::None));
    }

    #[test]
    fn the_oracle_catches_a_wake_that_skips_an_unstarted_worker() {
        let text = finding(PoolPlant::WakeSkipsUnstarted);
        assert!(text.contains("deadlock"), "the model found something else: {text}");
    }

    #[test]
    fn the_oracle_catches_a_start_counted_after_its_thread() {
        let text = finding(PoolPlant::CountsAfterStart);
        assert!(
            text.contains("outlived the stop") || text.contains("deadlock"),
            "the model found something else: {text}"
        );
    }

    #[test]
    fn model_idle_no_wake_is_lost() {
        blaze_check::model(|| sleep_and_spawn(IdlePlant::None));
    }

    #[test]
    fn model_idle_catches_a_wake_without_its_fence() {
        let found = catch_unwind(AssertUnwindSafe(|| blaze_check::model(|| sleep_and_spawn(IdlePlant::WakeSkipsFence))));
        assert!(found.is_err(), "the model must find the worker asleep with a task published");
    }

    /// Two workers (worker 0 searching, worker 1 parked) and a spawner publishing two
    /// rendezvous tasks: models the exact `to_park_at(searching = true) -> visible() ->
    /// abort_park_at -> pop` interleaving over the real `Idle::wake_one_bitmap`.
    struct AbortWorld {
        idle: Idle,
        marks: [Mark; 2],
        tokens: [AtomicBool; 2],
        rendezvous: [AtomicBool; 2],
        threads: [Mutex<Option<thread::Thread>>; 2],
        queued: AtomicU32,
        claimed: AtomicU32,
    }

    fn unpark_abort_worker(world: &AbortWorld, at: usize) {
        world.tokens[at].store(true, Ordering::SeqCst);
        if let Some(t) = &*world.threads[at].lock().expect("abort worker thread") {
            t.unpark();
        }
    }

    fn park_abort_worker(world: &AbortWorld, at: usize) {
        while !world.tokens[at].swap(false, Ordering::SeqCst) {
            thread::park();
        }
    }

    fn wake_abort_bitmap(world: &AbortWorld) {
        if let Some(at) = world.idle.wake_one_bitmap(
            2,
            0,
            2,
            |w| if w == 0 { 0b11 } else { 0 },
            |at| world.marks.get(at),
        ) {
            unpark_abort_worker(world, at);
        }
    }

    fn pop_abort_task(world: &AbortWorld) -> bool {
        loop {
            let n = world.queued.load(Ordering::SeqCst);
            if n == 0 {
                return false;
            }
            if world.queued.compare_exchange(n, n - 1, Ordering::SeqCst, Ordering::SeqCst).is_ok() {
                return true;
            }
        }
    }

    fn finish_rendezvous(world: &AbortWorld, at: usize) {
        let other = 1 - at;
        if world.claimed.fetch_add(1, Ordering::SeqCst) == 0 {
            while !world.rendezvous[at].swap(false, Ordering::SeqCst) {
                if world.claimed.load(Ordering::SeqCst) >= 2 {
                    break;
                }
                thread::park();
            }
        } else {
            world.rendezvous[other].store(true, Ordering::SeqCst);
            if let Some(t) = &*world.threads[other].lock().expect("other worker thread") {
                t.unpark();
            }
        }
    }

    fn run_abort_worker(world: &AbortWorld, at: usize, mut searching: bool) {
        loop {
            if pop_abort_task(world) {
                if searching {
                    searching = false;
                    let (_busy, last) = world.idle.found(&world.marks[at]);
                    if last {
                        wake_abort_bitmap(world);
                    }
                }
                finish_rendezvous(world, at);
                return;
            }
            if !searching && world.idle.begin_search(&world.marks[at]) {
                searching = true;
                continue;
            }
            let was_searching = searching;
            assert!(world.idle.to_park_at(at, &world.marks[at], searching), "nothing reserves in this model");
            searching = false;
            let woke = if world.queued.load(Ordering::SeqCst) > 0 {
                world.idle.abort_park_at(at, &world.marks[at], was_searching)
            } else {
                park_abort_worker(world, at);
                world.idle.back_at(at, &world.marks[at])
            };
            searching = woke == Woke::Searching;
        }
    }

    fn abort_park_starvation(plant: IdlePlant) {
        use blaze_own::Arc as OwnArc;
        use crate::task::Global;

        let world = OwnArc::new_in(
            AbortWorld {
                idle: Idle::with_groups(2, 1, plant),
                marks: [Mark::new(), Mark::new()],
                tokens: [AtomicBool::new(false), AtomicBool::new(false)],
                rendezvous: [AtomicBool::new(false), AtomicBool::new(false)],
                threads: [Mutex::new(None), Mutex::new(None)],
                queued: AtomicU32::new(0),
                claimed: AtomicU32::new(0),
            },
            Global,
        );
        assert!(world.idle.to_park_at(1, &world.marks[1], false), "worker 1 starts parked");
        assert!(world.idle.begin_search(&world.marks[0]), "worker 0 starts as the sole searcher");

        let w1 = {
            let world = OwnArc::clone(&world);
            thread::spawn(move || {
                *world.threads[1].lock().expect("worker 1 thread") = Some(thread::current());
                park_abort_worker(&world, 1);
                let searching = world.idle.back_at(1, &world.marks[1]) == Woke::Searching;
                run_abort_worker(&world, 1, searching);
            })
        };
        let w0 = {
            let world = OwnArc::clone(&world);
            thread::spawn(move || {
                *world.threads[0].lock().expect("worker 0 thread") = Some(thread::current());
                assert!(world.idle.to_park_at(0, &world.marks[0], true), "worker 0 begins parking");
                let woke = if world.queued.load(Ordering::SeqCst) > 0 {
                    world.idle.abort_park_at(0, &world.marks[0], true)
                } else {
                    park_abort_worker(&world, 0);
                    world.idle.back_at(0, &world.marks[0])
                };
                run_abort_worker(&world, 0, woke == Woke::Searching);
            })
        };

        for _ in 0..2 {
            world.queued.fetch_add(1, Ordering::SeqCst);
            wake_abort_bitmap(&world);
        }
        w0.join().expect("worker 0 ends");
        w1.join().expect("worker 1 ends");
        assert_eq!(world.claimed.load(Ordering::SeqCst), 2, "both rendezvous tasks must run");
    }

    #[test]
    fn model_idle_abort_park_preserves_searcher_chain() {
        blaze_check::model(|| abort_park_starvation(IdlePlant::None));
    }

    #[test]
    fn model_idle_catches_abort_park_that_drops_searcher() {
        let found =
            catch_unwind(AssertUnwindSafe(|| blaze_check::model(|| abort_park_starvation(IdlePlant::AbortDropsSearcher))));
        assert!(found.is_err(), "the model must catch lost-searcher starvation when abort_park drops Searching");
    }
}

#[cfg(all(test, not(blaze_check)))]
mod bitmap_tests {
    use super::{BITMAP_WORDS, Idle, IdlePlant, Mark, Woke};

    #[test]
    fn abort_park_restores_searcher_and_plant_drops_it() {
        let clean = Idle::with_groups(4, 1, IdlePlant::None);
        let mark = Mark::new();
        assert!(clean.begin_search(&mark));
        assert_eq!(clean.counts(), (1, 0));
        assert!(clean.to_park_at(0, &mark, true));
        assert_eq!(clean.counts(), (0, 1));
        assert_eq!(clean.abort_park_at(0, &mark, true), Woke::Searching);
        assert_eq!(clean.counts(), (1, 0));
        assert_eq!(clean.found(&mark), (true, true));
        assert_eq!(clean.counts(), (0, 0));

        let planted = Idle::with_groups(4, 1, IdlePlant::AbortDropsSearcher);
        let mark_p = Mark::new();
        assert!(planted.begin_search(&mark_p));
        assert!(planted.to_park_at(0, &mark_p, true));
        assert_eq!(planted.abort_park_at(0, &mark_p, true), Woke::Itself);
        assert_eq!(planted.counts(), (0, 0));
    }

    #[test]
    fn reservation_between_wake_and_return_preserves_search_count() {
        let idle = Idle::unstarted_for(1, 1, IdlePlant::None);
        let mark = Mark::unstarted();
        assert_eq!(idle.wake_one_bitmap(1, 0, 1, |_| 0, |_| Some(&mark)), Some(0));
        assert!(idle.reserve(&mark));
        assert_eq!(idle.back_at(0, &mark), Woke::Searching);
        assert!(mark.reserved());
        assert!(idle.leave_search());
        mark.took_mailbox();
        assert_eq!(idle.counts(), (0, 0));
        assert!(idle.to_park_at(0, &mark, false));
        assert!(idle.wake_this(&mark));
        assert_eq!(idle.counts(), (0, 0));
        assert_eq!(idle.back_at(0, &mark), Woke::Searching);
        assert_eq!(idle.found(&mark), (true, true));
        assert_eq!(idle.counts(), (0, 0));
    }

    #[test]
    fn most_searching_caps_searchers_on_128_cores() {
        assert_eq!(Idle::with_groups(1, 1, IdlePlant::None).most_searching, 1);
        assert_eq!(Idle::with_groups(8, 1, IdlePlant::None).most_searching, 4);
        assert_eq!(Idle::with_groups(16, 1, IdlePlant::None).most_searching, 8);
        assert_eq!(Idle::with_groups(128, 1, IdlePlant::None).most_searching, 8);
        assert_eq!(Idle::with_groups(128, 8, IdlePlant::None).most_searching, 16);
        assert_eq!(Idle::with_groups(256, 16, IdlePlant::None).most_searching, 16);
    }

    #[test]
    fn parked_bitmap_wakes_started_near_group_first_across_128_workers() {
        const WORKERS: usize = 128;
        let idle = Idle::unstarted_for(128, 8, IdlePlant::None);
        let marks: [Mark; WORKERS] = [const { Mark::unstarted() }; WORKERS];
        let mut started = [0u64; BITMAP_WORDS];

        // Start and park worker 5 (group 0) and worker 100 (group 6, range 96..112).
        for &w in &[5usize, 100usize] {
            started[w / 64] |= 1u64 << (w % 64);
            assert_eq!(idle.back_at(w, &marks[w]), Woke::Itself);
            assert!(idle.to_park_at(w, &marks[w], false));
        }

        // Wake with near group 6 (96..112) must pick started worker 100 first.
        let picked = idle.wake_one_bitmap(WORKERS, 96, 16, |w| started[w], |at| marks.get(at));
        assert_eq!(picked, Some(100), "must wake started worker in near group first");
        // While worker 100 is searching, another wake must return None.
        assert_eq!(idle.wake_one_bitmap(WORKERS, 96, 16, |w| started[w], |at| marks.get(at)), None);
        // Worker 100 wakes and finds work (leaves search).
        assert_eq!(idle.back_at(100, &marks[100]), Woke::Searching);
        assert_eq!(idle.found(&marks[100]), (true, true));

        // Now near group 6 has no started parked worker, so wake must pick started worker 5
        // (group 0) before any unstarted worker in group 6.
        let picked = idle.wake_one_bitmap(WORKERS, 96, 16, |w| started[w], |at| marks.get(at));
        assert_eq!(picked, Some(5), "must wake started worker in another group before unstarted");
        assert_eq!(idle.back_at(5, &marks[5]), Woke::Searching);
        assert_eq!(idle.found(&marks[5]), (true, true));

        // Now no started worker is parked; wake for group 6 (96..112) must wake unstarted worker 96.
        let picked = idle.wake_one_bitmap(WORKERS, 96, 16, |w| started[w], |at| marks.get(at));
        assert_eq!(picked, Some(96), "must wake first unstarted worker in near group");
    }
}
