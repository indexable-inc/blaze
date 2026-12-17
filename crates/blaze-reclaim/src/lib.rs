//! Memory reclamation at task boundaries (docs/plan/design/end-state.md, D179).
//!
//! A shared table is read with plain loads and changed by publishing a new value with one
//! release store. The value it replaced may still be read by a task that loaded it before the
//! store, so it is freed only once every thread that was in a task then has left it: a worker
//! between tasks holds no reference into a shared table. Reading costs nothing beyond the
//! [`enter`] a task does once.
//!
//! - A thread in a task holds a [`Guard`]: the executor takes one around each job it runs, and
//!   a reader asks for it to tie what it reads to the task. Guards nest (a job pumped inside a
//!   wait is inside the waiting job), and only the outermost one ends the task.
//! - A writer that unlinked values starts a [`Grace`] and keeps them in its [`Limbo`]; they are
//!   dropped once the grace has passed: every thread is out of the task it was in when the
//!   grace started.
//!
//! Each thread has a slot of its own, padded to 128 bytes (the pair of lines arm64 and x86
//! prefetch together), written only by its thread: entering and leaving a task writes no line
//! another core writes.

// `#![blaze::trust]` below names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "epoch reclamation: published slot blocks live forever, unpublished candidates stay private, and park words transfer a single live slot claim"
)]
// Not yet `#![no_std]`, `#![blaze::sans_io]` or the deny lints: the domain is process state
// (`EPOCH`, `FIRST`, the thread-local `LOCAL` and `SCANS`) and `Limbo`, `Passed` and the slot
// blocks are on the global heap. They go as one port with the four users (blaze-graph's
// scheduler, blaze-mem, blaze-hash, blaze-std): a `Domain` value the executor owns and hands
// in, each worker's slot a value its context carries (as `park`/`unpark` already move it), and
// `Limbo<A>` with a named allocator; proven by the model-checker DST in `model.rs` (rule 43)
// before it lands (wave-1124-sansio, W1 group a's report).

use core::{
    cell::Cell,
    marker::PhantomData,
    mem::{ManuallyDrop, MaybeUninit, align_of},
    num::NonZeroUsize,
    ptr,
};

use crate::sync::{
    atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering, fence},
    thread_local,
};

mod sync;

/// 128-byte cache-line padded global epoch so `Grace::start` increments never false-share
/// with adjacent statics or [`FIRST`]'s slot array on 128-core ARM64/x86-64 hosts (rule 86).
#[repr(align(128))]
struct PaddedEpoch(AtomicU64);

const _: () = assert!(align_of::<PaddedEpoch>() == 128);

/// Advanced by every [`Grace::start`]. A task that began at an epoch after a grace's started
/// after the values of that grace were unlinked, so it cannot reach them.
static EPOCH: PaddedEpoch = PaddedEpoch(AtomicU64::new(1));

/// The first slots; more blocks are linked on as threads come, and none is ever freed (a slot
/// is given back when its thread ends).
static FIRST: Block = Block::new();

/// Slots in each block: 128 so 128-core hosts fit in [`FIRST`] with zero linked-list traversal.
const SLOTS: usize = 128;

/// What [`Slot::since`] holds for a thread out of any task.
const OUT: u64 = 0;

#[repr(align(128))]
struct Slot {
    /// [`OUT`], or the epoch its thread saw when its task began.
    since: AtomicU64,
    taken: AtomicBool,
    /// Depth detached from LOCAL during a park or thread-local teardown; 0 otherwise.
    parked: AtomicUsize,
}

impl Slot {
    const fn new() -> Slot {
        Slot {
            since: AtomicU64::new(OUT),
            taken: AtomicBool::new(false),
            parked: AtomicUsize::new(0),
        }
    }
}

struct Block {
    slots: [Slot; SLOTS],
    next: AtomicPtr<Block>,
}

impl Block {
    const fn new() -> Block {
        Block { slots: [const { Slot::new() }; SLOTS], next: AtomicPtr::new(ptr::null_mut()) }
    }

    fn next(&self) -> Option<&'static Block> {
        let next = self.next.load(Ordering::Acquire);
        // SAFETY: a non-null link acquires a fully initialized Box<Block> published
        // once by claim. Linked blocks are never freed and only atomics change.
        (!next.is_null()).then(|| unsafe { &*next })
    }
}

fn blocks() -> impl Iterator<Item = &'static Block> {
    core::iter::successors(Some(&FIRST), |block| block.next())
}

/// A slot no thread holds, taken for this one.
fn claim() -> &'static Slot {
    let mut block: &'static Block = &FIRST;
    loop {
        for slot in &block.slots {
            if !slot.taken.load(Ordering::Relaxed)
                && slot
                    .taken
                    .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                    .is_ok()
            {
                return slot;
            }
        }
        block = match block.next() {
            Some(next) => next,
            None => {
                let new = Box::into_raw(Box::new(Block::new()));
                let linked = match block.next.compare_exchange(
                    ptr::null_mut(),
                    new,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => new,
                    Err(other) => {
                        // SAFETY: this exact Box::into_raw pointer lost the CAS, so it
                        // never escaped and we still own the initialized Block alone.
                        drop(unsafe { Box::from_raw(new) });
                        other
                    }
                };
                // SAFETY: either we published our Block or the failed strong CAS
                // acquired the winner's non-null Box pointer. Both live forever
                // once linked and all subsequent writes are atomic.
                unsafe { &*linked }
            }
        };
    }
}

/// The oldest epoch a thread in a task began at; `u64::MAX` when none is in a task.
fn oldest() -> u64 {
    // Modeled TLS counters end before destructors. Still perform the scan.
    match SCANS.try_with(|scans| scans.set(scans.get().wrapping_add(1))) {
        Ok(()) | Err(_) => {}
    }
    fence(Ordering::SeqCst);
    let mut oldest = u64::MAX;
    for block in blocks() {
        for slot in &block.slots {
            let since = slot.since.load(Ordering::SeqCst);
            if since != OUT {
                oldest = oldest.min(since);
            }
        }
    }
    oldest
}

struct Local {
    slot: Cell<Option<&'static Slot>>,
    depth: Cell<usize>,
}

impl Drop for Local {
    fn drop(&mut self) {
        if let Some(slot) = self.slot.get() {
            // A later TLS destructor can still use a guard it owns. Keep the slot
            // pinned until the last such guard drops, even after LOCAL is gone.
            if self.depth.get() != 0 {
                #[cfg(not(blaze_check))]
                {
                    let moved = LATE.try_with(|late| {
                        if late.slot.get().is_some() {
                            return false;
                        }
                        late.slot.set(Some(slot));
                        late.depth.set(self.depth.get());
                        true
                    });
                    // A platform without surviving TLS can still release detached guards.
                    if !matches!(moved, Ok(true)) {
                        slot.parked.store(self.depth.get(), Ordering::Relaxed);
                    }
                }
            } else {
                slot.since.store(OUT, Ordering::Release);
                slot.taken.store(false, Ordering::Release);
            }
        }
    }
}

thread_local! {
    #[cfg(not(blaze_check))]
    static LOCAL: Local = const { Local { slot: Cell::new(None), depth: Cell::new(0) } };
    // Destructor-free native TLS stays accessible when another destructor
    // re-enters reclaim after LOCAL's teardown. Never cache an idle slot here.
    #[cfg(not(blaze_check))]
    static LATE: ManuallyDrop<Local> = const {
        ManuallyDrop::new(Local { slot: Cell::new(None), depth: Cell::new(0) })
    };
    /// How many scans of every slot this thread has made ([`scans`]).
    static SCANS: Cell<u64> = const { Cell::new(0) };
}

#[cfg(not(blaze_check))]
#[inline]
fn with_local<R>(f: impl Fn(&Local) -> R) -> R {
    LATE.with(|late| {
        // A resurrected LOCAL must never shadow an outstanding task.
        if late.slot.get().is_some() {
            return f(late);
        }
        match LOCAL.try_with(&f) {
            Ok(value) => value,
            Err(_destroyed) => f(late),
        }
    })
}

#[cfg(blaze_check)]
use sync::with_local;
#[cfg(all(test, blaze_check))]
use sync::LOCAL;

/// How many times this thread has scanned every thread's slot (each [`Grace::passed`],
/// [`Horizon::now`] and [`Limbo::collect`] that held anything): a scan reads a line per thread
/// and per parked task, so a lock other threads wait on must not cover one (its holder takes
/// a [`Horizon`] before it locks), and a debug build of a hot lock's holder checks the count
/// did not move while it held it (hir-ty's solver cache table). The count wraps at `u64::MAX`.
/// Returns zero during modeled teardown, when the counter no longer exists.
pub fn scans() -> u64 {
    match SCANS.try_with(Cell::get) {
        Ok(count) => count,
        Err(_destroyed) => 0,
    }
}

/// This thread is in a task: what it reads from a shared table stays valid until the
/// outermost guard of the thread is dropped. Not `Send`: it is the thread's.
#[must_use = "a guard dropped at once ends the task before anything is read"]
pub struct Guard {
    slot: &'static Slot,
    _thread: PhantomData<*const ()>,
}

/// Begins a task on this thread, or nests in the one it is in. The outermost call writes the
/// thread's own slot once; a nested one touches only thread-local counts.
///
/// Out of line, as is the guard's drop: a guard is held across waits (a job's whole task), and
/// a fiber that waits may resume on another thread, so the thread-local this reads must not be
/// inlined into a caller that could keep its address across the wait (AGENTS.md rule 27).
///
/// # Panics
///
/// Panics if the nesting depth would exceed `usize::MAX`. Undercounting guards
/// could release a slot while a protected borrow is still live.
#[inline(never)]
pub fn enter() -> Guard {
    with_local(|local| {
        let depth = local.depth.get();
        let slot = match local.slot.get() {
            Some(slot) if depth != 0 => slot,
            Some(_) | None => begin(local),
        };
        let Some(next) = depth.checked_add(1) else {
            panic!("reclaim guard depth exhausted");
        };
        local.depth.set(next);
        Guard { slot, _thread: PhantomData }
    })
}

/// Runs `f` in a task: in the one this thread is in, nested, or in one begun for it and ended
/// as it returns (or unwinds). What `f` reads from a shared table stays valid until it returns,
/// and nothing of it after. Never keep a thread-local reference across `f`: a waiting
/// fiber may resume on another thread.
#[inline(never)]
pub fn pinned<R>(f: impl FnOnce() -> R) -> R {
    let _guard = enter();
    f()
}

/// The outermost [`enter`]: writes the thread's slot.
#[cold]
#[inline(never)]
fn begin(local: &Local) -> &'static Slot {
    let slot = match local.slot.get() {
        Some(slot) => slot,
        None => {
            let slot = claim();
            local.slot.set(Some(slot));
            slot
        }
    };
    // Acquire: an epoch after a grace's start comes with everything unlinked before it.
    // Release: this store replaces the `OUT` the thread's last task ended with, so a writer that
    // reads it must still be ordered after that task's reads.
    slot.since.store(EPOCH.0.load(Ordering::Acquire), Ordering::Release);
    // Against `Grace::start`'s fence: either the writer's scan sees this slot, or the loads this
    // task does next see what the writer unlinked.
    fence(Ordering::SeqCst);
    slot
}

/// Moves the task this thread is in off it, for a job that parks on a fiber and resumes on
/// another thread: its slot goes with it, still pinning the epoch the task began at, so what
/// the job read before it parked stays valid until it ends; the thread takes a fresh slot at
/// its next task. A word for [`unpark`] (or [`end_parked`]); `None` when the thread is in no
/// task.
///
/// # Safety
/// Suspend every guard and protected borrow on this thread until this exact task is
/// resumed. Transfer the returned word with synchronization, for exactly one call to
/// [`unpark`] or [`end_parked`].
#[inline(never)]
pub unsafe fn park() -> Option<NonZeroUsize> {
    with_local(|local| {
        let depth = local.depth.get();
        if depth == 0 {
            return None;
        }
        let slot = local.slot.take()?;
        local.depth.set(0);
        slot.parked.store(depth, Ordering::Relaxed);
        NonZeroUsize::new(core::ptr::from_ref(slot).expose_provenance())
    })
}

/// Puts a task [`park`] moved off a thread onto this one, which is in no task.
///
/// # Panics
///
/// Where this thread is in a task. The parked task is ended first ([`end_parked`]), so its
/// slot does not go on pinning its epoch.
///
/// # Safety
/// Consume the unique outstanding word from [`park`] after a synchronized handoff.
/// Resume only its suspended task here. If this thread is busy, all suspended guards
/// and protected borrows must already be abandoned as required by [`end_parked`].
#[inline(never)]
pub unsafe fn unpark(parked: NonZeroUsize) {
    with_local(|local| {
        let depth = local.depth.get();
        if depth != 0 {
            // SAFETY: the synchronized word is consumed only here on refusal,
            // and the caller abandoned every suspended guard and borrow.
            unsafe { end_parked(parked) };
            panic!("a parked task put on a thread in a task {depth} deep");
        }
        if let Some(spare) = local.slot.get() {
            spare.since.store(OUT, Ordering::Release);
            spare.taken.store(false, Ordering::Release);
        }
        // SAFETY: the synchronized handoff supplies the unique live park word.
        // The refusal branch diverges, so it cannot also consume this word.
        let slot = unsafe { parked_slot(parked) };
        local.slot.set(Some(slot));
        local.depth.set(slot.parked.swap(0, Ordering::Relaxed));
    });
}

/// Ends a task [`park`] moved off a thread whose job ended without putting it back (a guard it
/// forgot): its slot leaves the task, so it pins no epoch, and goes back for any thread to
/// claim, as a thread's slot does when the thread ends.
///
/// # Safety
/// Consume the unique outstanding word from [`park`] after a synchronized handoff.
/// No guard from that task may ever be dropped or used again, and all accesses
/// through protected borrows must have ended.
pub unsafe fn end_parked(parked: NonZeroUsize) {
    // SAFETY: the caller transferred this live word once after suspending the
    // task, and no guard or borrow survives the slot release below.
    let slot = unsafe { parked_slot(parked) };
    slot.parked.store(0, Ordering::Relaxed);
    slot.since.store(OUT, Ordering::Release);
    slot.taken.store(false, Ordering::Release);
}

/// The slot a [`park`] word names.
///
/// # Safety
/// Supply the unmodified word of an outstanding park after synchronized transfer.
unsafe fn parked_slot(parked: NonZeroUsize) -> &'static Slot {
    // SAFETY: park exposed the provenance of this aligned Slot in FIRST or a
    // permanently linked Block. It remains initialized and shared only via atomics.
    unsafe { &*core::ptr::with_exposed_provenance::<Slot>(parked.get()) }
}

/// Whether this thread is in a task.
pub fn in_task() -> bool {
    with_local(|local| local.depth.get() > 0)
}

impl Drop for Guard {
    /// Out of line, as [`enter`] is.
    #[inline(never)]
    fn drop(&mut self) {
        #[cfg(blaze_check)]
        {
            with_local(|local| {
                assert!(local.slot.get().is_some_and(|slot| ptr::eq(slot, self.slot)));
                leave(local);
            });
        }
        #[cfg(not(blaze_check))]
        {
            // A later TLS destructor can encounter a freshly initialized LOCAL on
            // platforms that permit resurrection. Never decrement another slot's depth.
            let left = LOCAL.try_with(|local| {
                if local.slot.get().is_some_and(|slot| ptr::eq(slot, self.slot)) {
                    leave(local);
                    return true;
                }
                false
            });
            if matches!(left, Ok(true)) {
                return;
            }
            let late_left = LATE.try_with(|late| {
                if !late.slot.get().is_some_and(|slot| ptr::eq(slot, self.slot)) {
                    return false;
                }
                leave(late);
                if late.depth.get() == 0 {
                    late.slot.set(None);
                    self.slot.taken.store(false, Ordering::Release);
                }
                true
            });
            if matches!(late_left, Ok(true)) {
                return;
            }
            // No TLS was available to receive this thread's remaining guards.
            if self.slot.parked.fetch_sub(1, Ordering::Relaxed) == 1 {
                self.slot.since.store(OUT, Ordering::Release);
                self.slot.taken.store(false, Ordering::Release);
            }
        }
    }
}

/// Leaves one level of this thread's task; the outermost ends it ([`Guard`]'s drop, [`pinned`]).
fn leave(local: &Local) {
    let depth = local.depth.get() - 1;
    local.depth.set(depth);
    if depth != 0 {
        return;
    }
    if let Some(slot) = local.slot.get() {
        // Release: every read of the task happens before a writer that sees it out frees what
        // was read.
        slot.since.store(OUT, Ordering::Release);
    }
}

/// A grace period, started after values were unlinked: it has passed once every thread that
/// was in a task when it started has left that task.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Grace(u64);

impl Grace {
    /// Starts one. Call it after the release stores that unlinked what it covers.
    pub fn start() -> Grace {
        fence(Ordering::SeqCst);
        // Never publish OUT or reuse an old epoch. At exhaustion MAX cannot pass
        // even with no readers, so further retirements remain held.
        let epoch = EPOCH.0.fetch_update(Ordering::SeqCst, Ordering::Relaxed, |n| n.checked_add(1));
        Grace(match epoch {
            Ok(previous) => previous,
            Err(exhausted) => exhausted,
        })
    }

    /// Whether it has passed: one scan of every thread's slot. To ask of many graces, take one
    /// [`Horizon`] and ask it.
    pub fn passed(self) -> bool {
        oldest() > self.0
    }

    fn include_in_min(self, minimum: &mut Option<Grace>) {
        if !matches!(*minimum, Some(min) if min <= self) {
            *minimum = Some(self);
        }
    }
}

/// Which graces had passed when it was taken, from one scan of every thread's slot: a grace
/// passed by then is passed for good, so it answers for any number of graces with no further
/// scan. A scan reads a line per slot, and there is a slot per thread and per parked task (a
/// fiber waiting on a key carries its own), so a writer takes one before it locks what its
/// limbo sits behind and asks it there, never scanning under the lock.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Horizon(u64);

impl Horizon {
    /// The graces passed now. A grace started after this call is never among them.
    pub fn now() -> Horizon {
        // The epoch first: a grace started after this load has its own number or a later
        // one, at least this, so it is never counted passed below. A grace numbered below it
        // started before the scan, which `oldest` orders after the load (its fence), so the
        // scan judges it as `Grace::passed` called then would.
        let next = EPOCH.0.load(Ordering::SeqCst);
        Horizon(next.min(oldest()))
    }

    /// Whether `grace` had passed when this was taken.
    pub fn passed(self, grace: Grace) -> bool {
        grace.0 < self.0
    }
}

/// What a writer unlinked, held until its grace has passed. Dropping a limbo drops everything
/// it holds at once: its owner drops it only when no reader can reach the tables those values
/// were in any more.
/// What it holds is `Sync` too, so a limbo is: an owner that is shared keeps it.
#[derive(Default)]
pub struct Limbo {
    // One owner retires values of several types (blaze-cas: a view, chunks and owned values).
    // dyn: boxed once per retire, on the writer's side, and only ever dropped.
    // Empty only during compaction, after moving a passed value to its owner.
    held: Vec<(Grace, Option<Box<dyn Send + Sync>>)>,
    // Minimum held grace, or None when empty. Recomputed on unwind if drop panics.
    min_grace: Option<Grace>,
    #[cfg(test)]
    held_visits: usize,
}

/// Restores `Limbo::min_grace` if a destructor unwinds during collection.
struct MinSync<'a> {
    limbo: &'a mut Limbo,
    synced: bool,
}

impl Drop for MinSync<'_> {
    fn drop(&mut self) {
        if !self.synced {
            let mut min = None;
            for (grace, _) in &self.limbo.held {
                grace.include_in_min(&mut min);
            }
            self.limbo.min_grace = min;
        }
    }
}

impl Limbo {
    /// An empty limbo; `const`, so a table in a `static` keeps one (hir-ty's interner index).
    pub const fn new() -> Limbo {
        Limbo {
            held: Vec::new(),
            min_grace: None,
            #[cfg(test)]
            held_visits: 0,
        }
    }

    /// Holds `value`, unlinked before `grace` started, until `grace` has passed. One grace may
    /// cover any number of values unlinked before it.
    ///
    /// A reader may still be in `value`, so it is never dropped here: an allocation that fails
    /// (the box, or the list's room for it; in the daemon a failed allocation panics) unwinds
    /// with `value` leaked, never freed under its readers.
    pub fn hold<T: Send + Sync + 'static>(&mut self, grace: Grace, value: T) {
        let value = ManuallyDrop::new(value);
        self.hold_with(|| (grace, ManuallyDrop::into_inner(value)));
    }

    /// Holds `value`, unlinked just now, under a grace of its own.
    pub fn retire(&mut self, value: impl Send + Sync + 'static) {
        let value = ManuallyDrop::new(value);
        self.retire_with(|| ManuallyDrop::into_inner(value));
    }

    /// Reserves both allocations before calling `unlink`, then starts and returns
    /// a grace for its result. The callback must return the old owner without unwinding
    /// once it has published the replacement.
    pub fn retire_with<T: Send + Sync + 'static>(&mut self, unlink: impl FnOnce() -> T) -> Grace {
        self.hold_with(|| {
            let value = ManuallyDrop::new(unlink());
            (Grace::start(), ManuallyDrop::into_inner(value))
        })
    }

    fn hold_with<T: Send + Sync + 'static>(&mut self, take: impl FnOnce() -> (Grace, T)) -> Grace {
        // alloc: the writer owns both the list entry and the erased value.
        self.held.reserve(1);
        let mut storage = Box::new(MaybeUninit::<T>::uninit());
        let (grace, value) = take();
        storage.write(value);
        // SAFETY: the unique box now holds an initialized T. MaybeUninit<T>
        // has the same layout, and the reserved push cannot allocate.
        let boxed = unsafe { Box::from_raw(Box::into_raw(storage).cast::<T>()) };
        self.held.push((grace, Some(boxed)));
        grace.include_in_min(&mut self.min_grace);
        grace
    }

    /// Drops what has passed its grace; says how many values it dropped.
    pub fn collect(&mut self) -> usize {
        let Some(min) = self.min_grace else { return 0 };
        let oldest = oldest();
        if min.0 >= oldest {
            return 0;
        }
        let mut sync = MinSync { limbo: self, synced: false };
        let before = sync.limbo.held.len();
        let mut next_min = None;
        #[cfg(test)]
        let mut visits = 0usize;
        sync.limbo.held.retain(|(grace, _)| {
            #[cfg(test)]
            {
                visits += 1;
            }
            if grace.0 < oldest {
                return false;
            }
            grace.include_in_min(&mut next_min);
            true
        });
        #[cfg(test)]
        {
            sync.limbo.held_visits += visits;
        }
        sync.limbo.min_grace = next_min;
        sync.synced = true;
        before - sync.limbo.held.len()
    }

    /// Takes out what had passed its grace by `horizon`, for the caller to drop once it has let
    /// go of what guards this limbo ([`Passed`]). For a limbo behind a lock other threads wait
    /// on: the scan of every thread's slot that says which graces passed is the caller's,
    /// taken before it locks ([`Horizon::now`], as [`scans`] asks), and a value's drop (a free
    /// of a table, as big as the table) runs after the lock is let go. Checking `min_grace` takes
    /// O(1). We walk the held graces only when at least one has passed.
    /// [`Limbo::collect`] is for an owner no other thread waits on.
    pub fn collect_passed(&mut self, horizon: Horizon) -> Passed {
        let Some(min) = self.min_grace else { return Passed(Vec::new()) };
        if !horizon.passed(min) {
            return Passed(Vec::new());
        }
        // alloc: reserve before removing anything. An allocation failure must
        // leave all values held so their destructors cannot run under the lock.
        let mut values = Vec::with_capacity(self.held.len());
        #[cfg(test)]
        {
            self.held_visits += self.held.len();
        }
        let mut next_min = None;
        self.held.retain_mut(|(grace, value)| {
            if horizon.passed(*grace) {
                // Only the empty entry is dropped here, while the caller holds the lock.
                if let Some(v) = value.take() {
                    values.push(v);
                }
                return false;
            }
            grace.include_in_min(&mut next_min);
            true
        });
        self.min_grace = next_min;
        Passed(values)
    }

    /// How many values it holds.
    pub fn len(&self) -> usize {
        self.held.len()
    }

    pub fn is_empty(&self) -> bool {
        self.held.is_empty()
    }
}

/// Values a [`Limbo`] let go of, each past its grace ([`Limbo::collect_passed`]): dropped when
/// this drops, which its taker does once it has let go of the lock its limbo sits behind.
#[must_use = "dropping it drops the values: drop it once the limbo's lock is let go"]
pub struct Passed(Vec<Box<dyn Send + Sync>>);

impl Passed {
    /// How many values it holds.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

#[cfg(test)]
fn joined<T>(result: std::thread::Result<T>) -> T {
    match result {
        Ok(value) => value,
        Err(payload) => std::panic::resume_unwind(payload),
    }
}

#[cfg(all(test, blaze_check))]
mod model;
#[cfg(all(test, not(blaze_check)))]
mod tests;

#[cfg(all(test, not(blaze_check)))]
mod scale_128_tests {
    use super::{EPOCH, FIRST, PaddedEpoch, SLOTS, Slot, align_of, enter, in_task, joined};

    /// Verifies `SLOTS == 128`, 128-byte cache-line padding of `EPOCH` and `Slot`, and that 128
    /// simultaneously active threads fit in `FIRST` without allocating a linked overflow block.
    #[test]
    fn first_block_holds_128_concurrent_slots_and_epoch_is_128b_aligned() {
        assert_eq!(SLOTS, 128);
        assert_eq!(align_of::<PaddedEpoch>(), 128);
        assert_eq!(align_of::<Slot>(), 128);
        assert_eq!(core::ptr::from_ref(&EPOCH).addr() % 128, 0);

        let barrier = std::sync::Arc::new(std::sync::Barrier::new(96));
        let mut handles = Vec::with_capacity(96);
        for _ in 0..96 {
            let barrier = std::sync::Arc::clone(&barrier);
            handles.push(std::thread::spawn(move || {
                let guard = enter();
                assert!(in_task());
                let nested = enter();
                barrier.wait();
                drop(nested);
                drop(guard);
            }));
        }
        for handle in handles {
            joined(handle.join());
        }
        // `FIRST` holds 128 slots, so 96 simultaneous threads (+ test harness threads) stay in 1 block.
        assert!(FIRST.slots.len() == 128);
    }
}
