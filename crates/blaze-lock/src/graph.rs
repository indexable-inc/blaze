//! The wait-for graph's registry, the driver of [`super::stall`]: every wait in progress on a
//! named lock, a [`super::Signal`] or a kernel wait is a row here from
//! its slow path's start to its end, and [`snapshot_into`] reads them with each lock's holder
//! (the thread mark its acquire stamped) into the caller's memory, for
//! [`super::stall::analyze_in`] when a wait passes its threshold.
//!
//! Only slow paths touch it: an uncontended lock never registers.
//!
//! A driver, not a core: the registry is process state (`WAITS`, a static page-backed vector,
//! and the thread's mark in a thread-local), because a wait registers from inside a lock's
//! slow path, where no caller's value can be reached.

use core::{
    alloc::Allocator,
    cell::Cell,
    panic::Location,
    ptr,
    sync::atomic::{AtomicU64, Ordering},
};

use blaze_own::AllocFailure;

use super::{
    Mode,
    pool::PageVec,
    stall::{Blocked, WaitRow},
};

/// One registered wait: its row, and for a lock the holder stamp to read at a snapshot.
struct Entry {
    token: u64,
    row: WaitRow,
    /// The lock's holder stamp (`Meta::owner`), for a wait on a lock.
    owner: Option<Owner>,
}

/// A pointer to a lock's holder stamp. The lock outlives the entry: a waiter borrows the lock
/// for as long as it waits, and drops its [`Registered`] (which takes the entry out under
/// [`WAITS`]) before that borrow ends; [`snapshot_into`] reads the stamp only under [`WAITS`].
struct Owner(*const AtomicU64);

// SAFETY: the pointee is an atomic, read only while the entry is in `WAITS` (see `Owner`).
#[expect(unsafe_code, reason = "a holder stamp read across threads under the registry's lock")]
unsafe impl Send for Owner {}

impl Owner {
    #[expect(unsafe_code, reason = "see `Owner`")]
    fn load(&self) -> u64 {
        // SAFETY: see `Owner`: the entry holding this is in `WAITS`, whose lock the caller
        // holds, so the lock (and its stamp) is still borrowed by its waiter.
        unsafe { &*self.0 }.load(Ordering::Relaxed)
    }
}

/// Every wait in progress. A raw lock of the lock module's own, touched only on slow paths and
/// by the watchdog, which records nothing of itself (it is the registry); its own wait has no
/// row, so registering never registers.
#[expect(
    blaze::process_static,
    reason = "the waits in progress, each removed as it ends: bounded by the threads waiting at once"
)]
static WAITS: super::raw::Mutex<PageVec<Entry>> = super::raw::Mutex::new(PageVec::new());

static NEXT: AtomicU64 = AtomicU64::new(1);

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
pub struct Registered(u64);

impl Drop for Registered {
    fn drop(&mut self) {
        let mut waits = WAITS.lock();
        if let Some(i) = waits.iter().position(|it| it.token == self.0) {
            let _ = waits.swap_remove(i);
        }
    }
}

/// Registers the calling thread's wait on `on` from `since_ns`, ending by itself at
/// `deadline_ns` if it has one (both on the probe's clock).
pub fn register(
    on: Blocked,
    span: u64,
    since_ns: u64,
    deadline_ns: Option<u64>,
    site: Option<&'static Location<'static>>,
    owner: Option<&AtomicU64>,
) -> Registered {
    let token = NEXT.fetch_add(1, Ordering::Relaxed);
    let row =
        WaitRow { thread: thread_mark(), span, since_ns, deadline_ns, on, holder: None, site };
    WAITS.lock().push(Entry { token, row, owner: owner.map(|it| Owner(ptr::from_ref(it))) });
    Registered(token)
}

/// Every wait in progress now, each lock wait with its lock's holder, into `into` (cleared
/// first), reusing its capacity: the task watchdog's look, which allocates nothing once `into`
/// has grown to the most waits at once. [`super::stall::analyze_in`] takes the rows. A refusal of
/// `into`'s allocator leaves `into` empty.
pub fn snapshot_into<A: Allocator>(into: &mut blaze_own::Vec<WaitRow, A>) -> Result<(), AllocFailure> {
    into.clear();
    let waits = WAITS.lock();
    into.try_reserve(waits.len())?;
    for it in waits.iter() {
        let mut row = it.row;
        row.holder =
            it.owner.as_ref().map(Owner::load).filter(|&holder| holder != 0 && holder != row.thread);
        into.push(row);
    }
    Ok(())
}

/// The oldest wait in progress's start, for a watchdog's threshold check without a snapshot.
pub fn oldest_since_ns() -> Option<u64> {
    WAITS.lock().iter().map(|it| it.row.since_ns).min()
}

/// A lock's mode as a blocked-on row says it.
pub(crate) fn lock(name: &'static str, mode: Mode, at: usize) -> Blocked {
    Blocked::Lock { name, mode, at }
}
