//! The wait-for graph's registry, the driver of [`super::stall`]: every wait in progress on a
//! named lock, a [`super::Signal`] or a kernel wait is a row here from
//! its slow path's start to its end, and [`snapshot_into`] reads them with each lock's holder
//! (the thread mark its acquire stamped) into the caller's memory, for
//! [`super::stall::analyze_in`] when a wait passes its threshold.
//!
//! An uncontended lock never registers or locks the registry.
//!
//! A driver, not a core: the registry is process state (`WAITS`, a static page-backed vector,
//! and the thread's mark in a thread-local), because a wait registers from inside a lock's
//! slow path, where no caller's value can be reached.

#![forbid(unsafe_code)]

use core::{
    alloc::Allocator,
    cell::Cell,
    panic::Location,
    sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};

use blaze_own::AllocFailure;

use super::{
    Mode,
    pool::PageVec,
    stall::{Blocked, WaitRow},
};

struct Entry {
    token: usize,
    row: WaitRow,
    owner: Option<usize>,
}

// WAITS links a slot into the free list only after removing its last row.
// Clear the mark on retirement so a link can never be sampled as a stamp.
struct OwnerSlot {
    mark: Cell<u64>,
    next_free: Cell<usize>,
}

// Dense rows for snapshots, stable tokens for O(1) removal. Free cells link
// to the next free index. All indices and cells are protected by WAITS.
const END: usize = usize::MAX;
struct Registry {
    rows: PageVec<Entry>,
    positions: PageVec<Cell<usize>>,
    free: usize,
    owners: PageVec<OwnerSlot>,
    free_owner: usize,
}

impl Registry {
    fn insert(&mut self, row: WaitRow, owner: Option<usize>) -> Registered {
        if self.free == END {
            let index = self.positions.len();
            if !self.positions.push(Cell::new(END)) {
                crate::fatal(format_args!("blaze-lock: over-aligned wait position"));
            }
            self.free = index;
        }
        // Keep the token on the free list until row growth succeeds.
        let token = self.free;
        let at = self.rows.len();
        if !self.rows.push(Entry { token, row, owner }) {
            crate::fatal(format_args!("blaze-lock: over-aligned wait entry"));
        }
        self.free = self.positions.at(token).replace(at);
        Registered(token)
    }

    fn remove(&mut self, at: usize) {
        let removed = self.rows.swap_remove(at);
        if let Some(moved) = self.rows.as_slice().get(at) {
            self.positions.at(moved.token).set(at);
        }
        self.positions.at(removed.token).set(self.free);
        self.free = removed.token;
    }
}

#[expect(blaze::process_static, reason = "active waits and their locks' holder stamps")]
static WAITS: super::raw::Mutex<Registry> = super::raw::Mutex::new(Registry {
    rows: PageVec::new(),
    positions: PageVec::new(),
    free: END,
    owners: PageVec::new(),
    free_owner: END,
});

/// A live holder stamp belongs to the registry, never to a borrowed address.
/// Only a lock that has had a profiled waiter gets a slot.
pub(super) struct Owner(AtomicUsize);

impl Owner {
    pub(super) const fn new() -> Self {
        Self(AtomicUsize::new(END))
    }

    pub(super) fn publish(&self, meta: &super::Meta, value: u64) {
        // Paired with register_lock: either it sees this stamp, or we see
        // its index and update the shared cell before releasing the lock.
        meta.owner.store(value, Ordering::SeqCst);
        if meta.waiting.load(Ordering::SeqCst) == 0 {
            return;
        }
        let index = self.0.load(Ordering::SeqCst);
        if index != END {
            WAITS.lock().owners.at(index).mark.set(value);
        }
    }

    pub(super) fn retire(&mut self, forgotten: bool) {
        let index = *self.0.get_mut();
        if index == END {
            return;
        }
        let mut waits = WAITS.lock();
        // Exclusive access proves any remaining Queued was forgotten.
        if forgotten {
            for at in (0..waits.rows.len()).rev() {
                if waits.rows.at(at).owner == Some(index) {
                    waits.remove(at);
                }
            }
        }
        let slot = waits.owners.at(index);
        slot.mark.set(0);
        slot.next_free.set(waits.free_owner);
        waits.free_owner = index;
    }
}

#[cfg(target_thread_local)]
#[thread_local]
static MARK: Cell<u64> = Cell::new(0);

#[cfg(target_thread_local)]
static NEXT_MARK: AtomicU64 = AtomicU64::new(1 << 32);

/// The calling thread's mark: the id the profiler gave it ([`set_thread_mark`]), else one
/// numbered on first use. Never 0. Reads a thread-local and ends before any wait.
#[inline]
pub fn thread_mark() -> u64 {
    #[cfg(target_thread_local)]
    {
        match MARK.get() {
            0 => {
                let made = NEXT_MARK.fetch_add(1, Ordering::Relaxed);
                MARK.set(made);
                made
            }
            mark => mark,
        }
    }
    #[cfg(not(target_thread_local))]
    {
        1
    }
}

/// Names the calling thread `mark` in the graph (the profiler's thread id, so a report's
/// threads are the profile's); a simulation sets it per actor before each step. Not 0.
pub fn set_thread_mark(mark: u64) {
    #[cfg(target_thread_local)]
    {
        MARK.set(mark.max(1));
    }
    #[cfg(not(target_thread_local))]
    {
        _ = mark;
    }
}

/// A registered wait, removed when it drops.
pub struct Registered(usize);

impl Drop for Registered {
    fn drop(&mut self) {
        let mut waits = WAITS.lock();
        let at = waits.positions.at(self.0).get();
        waits.remove(at);
    }
}

/// Registers the calling thread's wait on `on` from `since_ns`, ending by itself at
/// `deadline_ns` if it has one (both on the probe's clock). A supplied owner is sampled
/// here, since its borrow ends when this function returns.
pub fn register(
    on: Blocked,
    span: u64,
    since_ns: u64,
    deadline_ns: Option<u64>,
    site: Option<&'static Location<'static>>,
    owner: Option<&AtomicU64>,
) -> Registered {
    let holder = owner.map(|it| it.load(Ordering::Relaxed));
    let row = WaitRow { thread: thread_mark(), span, since_ns, deadline_ns, on, holder, site };
    WAITS.lock().insert(row, None)
}

pub(super) fn register_lock(meta: &super::Meta, row: WaitRow) -> Registered {
    let mut waits = WAITS.lock();
    let mut index = meta.graph.0.load(Ordering::Relaxed);
    if index == END {
        index = waits.free_owner;
        if index == END {
            index = waits.owners.len();
            let slot = OwnerSlot { mark: Cell::new(0), next_free: Cell::new(END) };
            if !waits.owners.push(slot) {
                crate::fatal(format_args!("blaze-lock: over-aligned wait owner"));
            }
        } else {
            waits.free_owner = waits.owners.at(index).next_free.replace(END);
        }
        meta.graph.0.store(index, Ordering::SeqCst);
    }
    waits.owners.at(index).mark.set(meta.owner.load(Ordering::SeqCst));
    waits.insert(row, Some(index))
}

/// Every wait in progress now, each lock wait with its lock's holder, into `into` (cleared
/// first), reusing its capacity: the task watchdog's look, which allocates nothing once `into`
/// has grown to the most waits at once. [`super::stall::analyze_in`] takes the rows. A refusal of
/// `into`'s allocator leaves `into` empty.
pub fn snapshot_into<A: Allocator>(into: &mut blaze_own::Vec<WaitRow, A>) -> Result<(), AllocFailure> {
    into.clear();
    snapshot(
        into.capacity(),
        into,
        |rows, count| {
            rows.try_reserve(count)?;
            Ok(rows.capacity())
        },
        |rows, row| rows.push(row),
    )
}

// Start with an empty buffer. Only push while the entire snapshot fits so
// the caller's allocator can never run under the registry lock.
fn snapshot<B>(
    mut capacity: usize,
    into: &mut B,
    reserve: impl Fn(&mut B, usize) -> Result<usize, AllocFailure>,
    push: impl Fn(&mut B, WaitRow),
) -> Result<(), AllocFailure> {
    loop {
        let waits = WAITS.lock();
        let count = waits.rows.len();
        if count > capacity {
            // The caller's allocator may itself take a named lock.
            drop(waits);
            capacity = reserve(into, count)?;
            continue;
        }
        for it in waits.rows.iter() {
            let mut row = it.row;
            if let Some(index) = it.owner {
                row.holder = Some(waits.owners.at(index).mark.get());
            }
            // A blocking acquire by the exclusive holder is a one-node
            // deadlock. Without TLS the shared mark cannot prove this.
            row.holder = row.holder.filter(|&holder| {
                holder != 0 && (cfg!(target_thread_local) || holder != row.thread)
            });
            push(into, row);
        }
        return Ok(());
    }
}

/// The oldest wait in progress's start, for a watchdog's threshold check without a snapshot.
pub fn oldest_since_ns() -> Option<u64> {
    WAITS.lock().rows.iter().map(|it| it.row.since_ns).min()
}

/// A lock's mode as a blocked-on row says it.
pub(crate) fn lock(name: &'static str, mode: Mode, at: usize) -> Blocked {
    Blocked::Lock { name, mode, at }
}

#[cfg(all(test, not(blaze_check), any(target_os = "linux", target_os = "macos", windows)))]
mod tests {
    use core::sync::atomic::{AtomicU64, Ordering};

    use blaze_own::{Alloc, AllocFailure, cap::Vec, testing::heap};

    use super::{Blocked, Mode, WaitRow, lock, register, register_lock, snapshot, thread_mark};

    fn sample(rows: &mut Vec<WaitRow>) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        rows.clear();
        snapshot(
            rows.capacity(),
            rows,
            |out, count| with alloc = alloc {
                out.try_reserve(count)?;
                Ok(out.capacity())
            },
            |out, row| with alloc = alloc { out.push(row) },
        )
    }

    #[test]
    fn registration_owns_the_sample_and_survives_swap_removal() -> Result<(), AllocFailure> {
        let on = Blocked::Wait("graph.sample");
        let first = register(on, 1, 0, None, None, None);
        let mark = if thread_mark() == 7 { 8 } else { 7 };
        let second = {
            let stamp = AtomicU64::new(mark);
            let registration = register(on, 2, 0, None, None, Some(&stamp));
            stamp.store(0, Ordering::Relaxed);
            registration
        };
        drop(first);
        let third = register(on, 3, 0, None, None, None);
        with alloc = heap().alloc() {
            let mut rows = Vec::new();
            sample(&mut rows)?;
            assert!(rows.iter().any(|r| r.on == on && r.span == 2 && r.holder == Some(mark)));
            drop(second);
            sample(&mut rows)?;
            assert!(!rows.iter().any(|r| r.on == on && r.span == 2));
            assert!(rows.iter().any(|r| r.on == on && r.span == 3));
        }
        drop(third);
        Ok(())
    }

    #[test]
    fn live_stamps_follow_handoffs_and_forgotten_waits_retire_with_lock() -> Result<(), AllocFailure> {
        let on = lock("graph.live", Mode::Lock, 1);
        with alloc = heap().alloc() {
            let mut rows = Vec::new();
            {
                let meta = crate::Meta::new("graph.live", false);
                meta.waiting.store(1, Ordering::SeqCst);
                let row = WaitRow {
                    thread: 1, span: 0, since_ns: 0, deadline_ns: None, on, holder: None, site: None,
                };
                // Model an abandoned token. Only Meta::drop may retire this row.
                let _abandoned = core::mem::ManuallyDrop::new(register_lock(&meta, row));
                for mark in [2, 0, 3, 1] {
                    meta.graph.publish(&meta, mark);
                    sample(&mut rows)?;
                    let Some(found) = rows.iter().find(|r| r.on == on) else {
                        panic!("live wait missing from snapshot");
                    };
                    let expected = mark != 0 && (mark != 1 || cfg!(target_thread_local));
                    assert_eq!(found.holder, expected.then_some(mark));
                }
            }
            sample(&mut rows)?;
            assert!(!rows.iter().any(|r| r.on == on));
        }
        Ok(())
    }
}
