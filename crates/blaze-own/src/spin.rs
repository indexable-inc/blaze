//! Locks below every lock: [`SpinMutex`] and [`OnceCell`], for code that sits beneath blaze-core's
//! parking locks and bstd's `Lock`/`Once` (blaze-mem's allocator, its size classes and chunk
//! spaces), so cannot park: there is nothing beneath it to park on. Both are const-constructible
//! (a `static` table of them is a constant) and `#![no_std]`.
//!
//! - **Bounded, never forever (rule 18).** A wait spins [`SPINS`] rounds of `spin_loop`, then
//!   yields, at most `rounds` times (its options; [`SPIN_ROUNDS`] by default), and then stops with
//!   [`Stuck`] naming the lock and the rounds it waited. A section these guard is a few memory
//!   operations, so reaching the bound is a bug (a holder that never let go, a `make` that waits
//!   on its own cell), turned into a typed failure instead of a hang.
//! - **Nothing ambient (rule 75).** Yielding the thread is a system call, which this crate does
//!   not make: the caller hands the [`Yield`] it has (blaze-sys's `sched_yield`, a model checker's
//!   schedule point), as a type parameter, so a `static` of these costs no pointer.
//! - **No poisoning.** A panic while holding a [`SpinGuard`] releases the lock as it unwinds; a
//!   panicking `make` leaves an [`OnceCell`] empty for the next asker.
//! - **Proof.** Under `--cfg blaze_check` the atomics and the cell are the model checker's, and
//!   the `model` tests run two threads under every interleaving to the preemption bound against
//!   a planted bug each ([`SpinPlant`]): a test-then-set lock that lets two holders in, and a
//!   claim that is not one atomic step, which makes twice.

use core::{
    marker::PhantomData,
    mem::{DropGuard, MaybeUninit},
    ops::{Deref, DerefMut},
};

#[cfg(blaze_check)]
use blaze_check::{
    cell::UnsafeCell,
    hint,
    sync::atomic::{AtomicBool, AtomicU8, Ordering},
};
#[cfg(not(blaze_check))]
use core::{
    cell::UnsafeCell,
    hint,
    sync::atomic::{AtomicBool, AtomicU8, Ordering},
};

use crate::planted::{NoPlant, Planted, Plants};

/// Rounds of `spin_loop` before each yield: a holder in the middle of a few memory operations
/// lets go within them.
pub const SPINS: u32 = 64;

/// Yields a wait makes before it is [`Stuck`], unless its options say otherwise: on the order of
/// a hundred milliseconds of yields on a loaded machine, far past any section these guard.
pub const SPIN_ROUNDS: u32 = 1 << 16;

/// How a spinning wait gives its thread up for a moment: a system call, handed in by the caller
/// (rule 75). Implemented by the caller's zero-sized type over blaze-sys's `sched_yield`, or by a
/// test's over its model checker's schedule point.
pub trait Yield {
    /// Gives the core to another ready thread, if any, and returns.
    fn yield_now(&self);
}

/// A wait that reached its bound: the lock (or cell) it waited on, and the yields it made.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Stuck {
    /// The name the lock or cell was made with.
    pub name: &'static str,
    /// Yields made before giving up: the bound it was made with.
    pub rounds: u32,
}

/// The bugs a control plants in these locks (D165).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SpinPlant {
    /// The code as it is.
    None,
    /// [`SpinMutex`] takes the lock by a load and then a store, not one compare-and-swap: two
    /// threads that both saw it free both hold it.
    TestThenSet,
    /// [`OnceCell`] claims the making by a load and then a store: two askers both make.
    ClaimByLoad,
}

impl Plants for SpinPlant {}

/// One spinning wait's back-off: [`SPINS`] spins, then a yield, at most `most` yields.
struct Backoff<'y, Y: Yield> {
    yielder: &'y Y,
    yields: u32,
    most: u32,
}

impl<Y: Yield> Backoff<'_, Y> {
    /// Spins while `busy` holds, yielding between rounds: `false` once `most` yields are spent with
    /// it still busy.
    fn wait_while(&mut self, mut busy: impl FnMut() -> bool) -> bool {
        let mut spins = 0u32;
        while busy() {
            if spins < SPINS {
                spins += 1;
                hint::spin_loop();
                continue;
            }
            if self.yields >= self.most {
                return false;
            }
            self.yields += 1;
            spins = 0;
            self.yielder.yield_now();
        }
        true
    }
}

/// Record exclusive access as a write under the model checker.
#[inline]
fn cell_ptr<T>(cell: &UnsafeCell<T>) -> *mut T {
    #[cfg(blaze_check)]
    {
        cell.with_mut(|ptr| ptr)
    }
    #[cfg(not(blaze_check))]
    {
        cell.get()
    }
}

/// Shared access to a published value may overlap with other readers.
#[inline]
fn cell_ptr_const<T>(cell: &UnsafeCell<T>) -> *const T {
    #[cfg(blaze_check)]
    {
        cell.with(|ptr| ptr)
    }
    #[cfg(not(blaze_check))]
    {
        cell.get().cast_const()
    }
}

// -------------------------------------------------------------------------------------------
// SpinMutex

/// What [`SpinMutex::new`] takes.
#[blaze::args]
pub struct SpinMutexOpts<T, Y: Yield> {
    /// What it guards: the span its [`Stuck`] names.
    pub name: &'static str,
    /// The value it holds.
    pub value: T,
    /// How a wait gives its thread up (rule 75: a system call, the caller's).
    pub yielder: Y,
    /// Yields a [`SpinMutex::lock`] makes before it is [`Stuck`].
    pub rounds: u32 = SPIN_ROUNDS,
}

/// A lock that spins, for a few memory operations below every parking lock; see the module.
/// One byte of state, the value, the bound and the yielder (zero-sized as a rule).
pub struct SpinMutex<T, Y: Yield> {
    held: AtomicBool,
    name: &'static str,
    rounds: u32,
    yielder: Y,
    value: UnsafeCell<T>,
}

// SAFETY: the value is reached only through a `SpinGuard`, and one guard exists at a time (the
// `held` flag, taken by an acquire compare-and-swap and let go by a release store), so sharing
// the lock hands `&mut T` to one thread at a time: `T: Send` is what that needs, as for std's
// `Mutex`. The yielder is called from every waiting thread: `Y: Sync`.
unsafe impl<T: Send, Y: Yield + Sync> Sync for SpinMutex<T, Y> {}

impl<T, Y: Yield> SpinMutex<T, Y> {
    /// Unlocked, over `value`. Const: a `static` of these is made as the program loads.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn new(opts: SpinMutexOpts<T, Y>) -> SpinMutex<T, Y> {
        // A const fn may not run a generic destructor, and the const checker counts a
        // destructured parameter as one that may still drop (E0493). Suppress drop *before*
        // moving fields out: moving the options to forget afterwards could retag a moved &mut.
        let (name, rounds) = (opts.name, opts.rounds);
        let opts = MaybeUninit::new(opts);
        // SAFETY: the initialized field moves out once. MaybeUninit never drops the contents.
        let value = unsafe { (&raw const (*opts.as_ptr()).value).read() };
        // SAFETY: moving value left the disjoint yielder intact. It too moves out once.
        let yielder = unsafe { (&raw const (*opts.as_ptr()).yielder).read() };
        SpinMutex { held: AtomicBool::new(false), name, rounds, yielder, value: UnsafeCell::new(value) }
    }

    /// Its name.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// The lock now, or `None` when another holds it. One compare-and-swap; never waits.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn try_lock(&self) -> Option<SpinGuard<'_, T, Y>> {
        self.try_take(NoPlant).then(|| SpinGuard { lock: self, _value: PhantomData })
    }

    /// The lock, waited for by spinning and then yielding, at most the `rounds` yields it was
    /// made with; then [`Stuck`] naming it. Uncontended: one compare-and-swap.
    pub fn lock(&self) -> Result<SpinGuard<'_, T, Y>, Stuck> {
        self.lock_planted(NoPlant)
    }

    /// [`SpinMutex::lock`] with a plant, for the model's control.
    pub(crate) fn lock_planted(&self, plant: impl Planted<SpinPlant>) -> Result<SpinGuard<'_, T, Y>, Stuck> {
        let mut backoff = Backoff { yielder: &self.yielder, yields: 0, most: self.rounds };
        loop {
            if self.try_take(plant) {
                return Ok(SpinGuard { lock: self, _value: PhantomData });
            }
            // Relaxed: only a hint of when to try again; the acquire is the take's.
            if !backoff.wait_while(|| self.held.load(Ordering::Relaxed)) {
                return Err(Stuck { name: self.name, rounds: backoff.yields });
            }
        }
    }

    fn try_take(&self, plant: impl Planted<SpinPlant>) -> bool {
        if plant.has(SpinPlant::TestThenSet) {
            if self.held.load(Ordering::Acquire) {
                return false;
            }
            self.held.store(true, Ordering::Relaxed);
            return true;
        }
        // Acquire: what the last holder wrote through its guard is seen by this one.
        self.held.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok()
    }

    /// The value, through the only reference: no lock taken.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get_mut(&mut self) -> &mut T {
        // SAFETY: `&mut self` is the only reference to the lock, so no guard is live.
        unsafe { &mut *cell_ptr(&self.value) }
    }

    /// The value out.
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

/// The held [`SpinMutex`]: the value, until the guard drops and lets the lock go. `Send` and
/// `Sync` as `&mut T` is (the marker), not as the lock is.
pub struct SpinGuard<'a, T, Y: Yield> {
    lock: &'a SpinMutex<T, Y>,
    _value: PhantomData<&'a mut T>,
}

impl<T, Y: Yield> Deref for SpinGuard<'_, T, Y> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: the one guard is shared for this borrow, so no writer can access the value.
        unsafe { &*cell_ptr_const(&self.lock.value) }
    }
}

impl<T, Y: Yield> DerefMut for SpinGuard<'_, T, Y> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: as `deref`, and `&mut self` makes this the only reference through the guard.
        unsafe { &mut *cell_ptr(&self.lock.value) }
    }
}

impl<T, Y: Yield> Drop for SpinGuard<'_, T, Y> {
    fn drop(&mut self) {
        // Release: what this holder wrote is seen by the next one's acquire.
        self.lock.held.store(false, Ordering::Release);
    }
}

// -------------------------------------------------------------------------------------------
// OnceCell

/// No value, and no one making it.
const EMPTY: u8 = 0;
/// One asker is running its `make`.
const MAKING: u8 = 1;
/// The value is there, for good.
const DONE: u8 = 2;

/// What [`OnceCell::new`] takes.
#[blaze::args]
pub struct OnceCellOpts<Y: Yield> {
    /// What it holds: the name its [`Stuck`] gives.
    pub name: &'static str,
    /// How a waiting asker gives its thread up (rule 75).
    pub yielder: Y,
    /// Yields an asker makes, while another makes the value, before it is [`Stuck`].
    pub rounds: u32 = SPIN_ROUNDS,
}

/// What [`OnceCell::get_or_try_init`] gave instead of the value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OnceCellError<E> {
    /// This asker's `make` failed: nothing was published, and the next asker makes again.
    Failed(E),
    /// Another asker was making it past the bound (a `make` that waits on its own cell ends
    /// here).
    Stuck(Stuck),
}

/// A value made once, by its first asker, below every parking lock: std's `OnceLock` with
/// bounded spinning in place of parking (see the module). Safe to share across threads (the
/// plain name, std.md's naming rule); bstd's `Once` is the one that waits under a `Cx`.
/// One byte of state beside the value.
pub struct OnceCell<T, Y: Yield> {
    state: AtomicU8,
    name: &'static str,
    rounds: u32,
    yielder: Y,
    value: UnsafeCell<MaybeUninit<T>>,
}

// SAFETY: the value is written once, by the one asker that moved the state from EMPTY to MAKING
// (a compare-and-swap), and published by a release store of DONE; it is read only after an
// acquire load saw DONE, and never written again. Sharing hands `&T` to every thread (`T: Sync`)
// and the value may be made on one thread and dropped on another (`T: Send`), as std's
// `OnceLock`. The yielder is called from every waiting thread: `Y: Sync`.
unsafe impl<T: Send + Sync, Y: Yield + Sync> Sync for OnceCell<T, Y> {}

impl<T, Y: Yield> OnceCell<T, Y> {
    /// Empty. Const: a `static` table of these is a constant.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn new(opts: OnceCellOpts<Y>) -> OnceCell<T, Y> {
        // As in `SpinMutex::new`: no destructor of a generic type runs in a const fn (E0493).
        let (name, rounds) = (opts.name, opts.rounds);
        let opts = MaybeUninit::new(opts);
        // SAFETY: the initialized yielder moves out once. MaybeUninit never drops the contents.
        let yielder = unsafe { (&raw const (*opts.as_ptr()).yielder).read() };
        OnceCell {
            state: AtomicU8::new(EMPTY),
            name,
            rounds,
            yielder,
            value: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    /// Its name.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &'static str {
        self.name
    }

    /// The value, once made; never waits. One acquire load.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get(&self) -> Option<&T> {
        // Acquire: the value's bytes, written before the release store of DONE, are seen.
        (self.state.load(Ordering::Acquire) == DONE).then(|| {
            // SAFETY: DONE means the value was written and is never written again.
            unsafe { (*cell_ptr_const(&self.value)).assume_init_ref() }
        })
    }

    /// The value: the one made, or made now by `make` when this asker is the first, or waited
    /// for (spinning, then yielding, at most `rounds` yields) while another makes it. A failed
    /// or panicking `make` publishes nothing and leaves the cell to the next asker. Made: one
    /// acquire load.
    pub fn get_or_try_init<E>(&self, make: impl FnOnce() -> Result<T, E>) -> Result<&T, OnceCellError<E>> {
        self.get_or_try_init_planted(make, NoPlant)
    }

    /// [`OnceCell::get_or_try_init`] with a plant, for the model's control.
    pub(crate) fn get_or_try_init_planted<E>(
        &self,
        make: impl FnOnce() -> Result<T, E>,
        plant: impl Planted<SpinPlant>,
    ) -> Result<&T, OnceCellError<E>> {
        let mut backoff = Backoff { yielder: &self.yielder, yields: 0, most: self.rounds };
        loop {
            match self.claim(plant) {
                Ok(()) => return self.make_claimed(make),
                Err(DONE) => {
                    // SAFETY: DONE, seen by the claim's acquire: written, never written again.
                    return Ok(unsafe { (*cell_ptr_const(&self.value)).assume_init_ref() });
                }
                Err(_) => {
                    // Relaxed: only a hint of when to look again; the claim's load acquires.
                    if !backoff.wait_while(|| self.state.load(Ordering::Relaxed) == MAKING) {
                        return Err(OnceCellError::Stuck(Stuck { name: self.name, rounds: backoff.yields }));
                    }
                }
            }
        }
    }

    /// EMPTY to MAKING: `Ok` when this asker now makes; else the state it found.
    fn claim(&self, plant: impl Planted<SpinPlant>) -> Result<(), u8> {
        if plant.has(SpinPlant::ClaimByLoad) {
            let found = self.state.load(Ordering::Acquire);
            if found != EMPTY {
                return Err(found);
            }
            self.state.store(MAKING, Ordering::Relaxed);
            return Ok(());
        }
        // Acquire on failure: a DONE found makes the value's bytes visible.
        self.state.compare_exchange(EMPTY, MAKING, Ordering::Acquire, Ordering::Acquire).map(|_| ())
    }

    /// Runs `make` as the one maker and publishes its value, or lets the claim go.
    fn make_claimed<E>(&self, make: impl FnOnce() -> Result<T, E>) -> Result<&T, OnceCellError<E>> {
        // A panicking `make` lets the claim go as it unwinds: the next asker makes.
        let claim = DropGuard::new(&self.state, |state| state.store(EMPTY, Ordering::Release));
        let made = make();
        DropGuard::dismiss(claim);
        match made {
            Ok(value) => {
                // SAFETY: MAKING is held by this asker alone, so no one reads or writes the slot.
                unsafe { cell_ptr(&self.value).cast::<T>().write(value) };
                // Release: the value's bytes are seen by every acquire of DONE.
                self.state.store(DONE, Ordering::Release);
                // SAFETY: the initialized slot is now shared forever. Borrow it as readers do.
                Ok(unsafe { (*cell_ptr_const(&self.value)).assume_init_ref() })
            }
            Err(error) => {
                self.state.store(EMPTY, Ordering::Release);
                Err(OnceCellError::Failed(error))
            }
        }
    }

    /// The value out, if made.
    pub fn into_inner(mut self) -> Option<T> {
        let made = *self.state.get_mut() == DONE;
        // So that `drop` does not drop it again.
        *self.state.get_mut() = EMPTY;
        // SAFETY: DONE meant the value was written; it is read out once, the state now EMPTY.
        made.then(|| unsafe { (*cell_ptr_const(&self.value)).assume_init_read() })
    }
}

impl<T, Y: Yield> Drop for OnceCell<T, Y> {
    fn drop(&mut self) {
        if *self.state.get_mut() == DONE {
            // SAFETY: DONE: the value was written, and `&mut self` is the only reference left.
            unsafe { (*cell_ptr(&self.value)).assume_init_drop() };
        }
    }
}

#[cfg(all(test, not(blaze_check)))]
mod tests {
    extern crate std;

    use core::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use std::{sync::Arc, thread};

    use super::{OnceCell, OnceCellError, OnceCellOpts, SpinMutex, SpinMutexOpts, Stuck, Yield};

    /// The OS's yield, for tests on real threads.
    #[derive(Clone, Copy)]
    struct OsYield;

    impl Yield for OsYield {
        fn yield_now(&self) {
            thread::yield_now();
        }
    }

    #[test]
    fn constructors_preserve_exclusive_references() {
        struct Borrowed<'a>(&'a mut u32);
        impl Yield for Borrowed<'_> {
            fn yield_now(&self) {}
        }

        let (mut value, mut first, mut second) = (0, 0, 0);
        let mut lock = SpinMutex::new(SpinMutexOpts {
            name: "test.spin.borrow",
            value: &mut value,
            yielder: Borrowed(&mut first),
            ..
        });
        **lock.get_mut() = 1;
        *lock.yielder.0 = 2;
        let cell = OnceCell::<(), _>::new(OnceCellOpts {
            name: "test.once.borrow",
            yielder: Borrowed(&mut second),
            ..
        });
        *cell.yielder.0 = 3;
        drop(cell);
        assert_eq!((value, first, second), (1, 2, 3));
    }

    /// A `static` of each, made as a constant.
    static COUNT: SpinMutex<u64, OsYield> =
        SpinMutex::new(SpinMutexOpts { name: "test.spin.count", value: 0, yielder: OsYield, .. });
    static TABLE: [OnceCell<u32, OsYield>; 2] =
        [const { OnceCell::new(OnceCellOpts { name: "test.once.table", yielder: OsYield, .. }) }; 2];

    /// The table's shape, asked by no other test: what the constant made is read back on one
    /// thread (dedup-1127: under eight threads every asker of `TABLE[0]` was `Stuck` after
    /// its 65536 yields, as if the state were MAKING from the start). Fails here, on one
    /// thread, when the static's bytes from constant evaluation are not the cell `new` makes
    /// (a state other than EMPTY, the name or the bound misplaced); passes when the fault is
    /// the threads'.
    static FRESH: [OnceCell<u32, OsYield>; 2] =
        [const { OnceCell::new(OnceCellOpts { name: "test.once.fresh", yielder: OsYield, .. }) }; 2];

    #[test]
    fn a_constant_made_cell_starts_empty_and_makes_on_one_thread() {
        for cell in &FRESH {
            assert_eq!(cell.name(), "test.once.fresh");
            assert!(cell.get().is_none(), "a constant-made cell holds a value");
        }
        assert!(FRESH[0].get_or_try_init(|| Ok::<u32, ()>(7)).ok().copied() == Some(7), "one asker, no other: made, not stuck");
        assert_eq!(FRESH[0].get().copied(), Some(7));
        assert_eq!(FRESH[1].get(), None, "the other element was written too");
    }

    /// Eight threads add under the lock; none is lost.
    #[test]
    fn spin_mutex_loses_no_update_under_threads() {
        let threads: std::vec::Vec<_> = (0..8)
            .map(|_| {
                thread::spawn(|| {
                    for _ in 0..1000 {
                        *COUNT.lock().ok().expect("an uncontended section is never stuck") += 1;
                    }
                })
            })
            .collect();
        for each in threads {
            each.join().expect("the adder ends");
        }
        assert_eq!(*COUNT.lock().ok().expect("free"), 8000);
    }

    /// A lock held past the bound is a `Stuck` naming it and the yields made; `try_lock` refuses.
    #[test]
    fn a_held_lock_is_stuck_at_its_bound() {
        let lock = SpinMutex::new(SpinMutexOpts { name: "test.spin.held", value: (), yielder: OsYield, rounds: 3 });
        let held = lock.lock().ok().expect("free");
        assert!(lock.try_lock().is_none());
        let stuck = lock.lock().err().expect("held past the bound");
        assert!(stuck == Stuck { name: "test.spin.held", rounds: 3 });
        drop(held);
        assert!(lock.try_lock().is_some());
    }

    /// Made once under threads; a failure publishes nothing and the next asker makes; a panic in
    /// `make` leaves it empty; a `make` that asks its own cell is stuck, not hung.
    #[test]
    fn once_cell_makes_once_and_a_failure_publishes_nothing() {
        let makes = Arc::new(AtomicUsize::new(0));
        let threads: std::vec::Vec<_> = (0..8)
            .map(|_| {
                let makes = Arc::clone(&makes);
                thread::spawn(move || {
                    *TABLE[0]
                        .get_or_try_init(|| {
                            makes.fetch_add(1, SeqCst);
                            Ok::<u32, ()>(7)
                        })
                        .ok()
                        .expect("made or waited for")
                })
            })
            .collect();
        for each in threads {
            assert_eq!(each.join().expect("the asker ends"), 7);
        }
        assert_eq!(makes.load(SeqCst), 1, "made other than once");

        let cell = OnceCell::<u32, OsYield>::new(OnceCellOpts { name: "test.once.fails", yielder: OsYield, rounds: 3 });
        assert!(cell.get_or_try_init(|| Err::<u32, u8>(9)) == Err(OnceCellError::Failed(9)));
        assert!(cell.get().is_none(), "a failed make published something");
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = cell.get_or_try_init(|| -> Result<u32, u8> { panic!("make panics") });
        }));
        assert!(panicked.is_err());
        assert!(cell.get().is_none(), "a panicking make published something");
        let inner = cell.get_or_try_init(|| {
            cell.get_or_try_init(|| Ok::<u32, u8>(1)).map(|_| 2).map_err(|error| match error {
                OnceCellError::Stuck(stuck) => (stuck.rounds, stuck.name),
                OnceCellError::Failed(_) => (0, "failed"),
            })
        });
        assert!(inner == Err(OnceCellError::Failed((3, "test.once.fails"))), "a make that asks its own cell is stuck");
        assert!(cell.get_or_try_init(|| Ok::<u32, (u32, &str)>(5)).ok().copied() == Some(5));
        assert_eq!(cell.into_inner(), Some(5));
        assert_eq!(TABLE[1].get(), None);
    }

    #[test]
    fn initializing_reference_survives_shared_reads() {
        let cell = OnceCell::new(OnceCellOpts { name: "test.once.readers", yielder: OsYield, .. });
        let Ok(first) = cell.get_or_try_init(|| Ok::<u32, ()>(42)) else {
            panic!("initialization failed");
        };
        let second = cell.get().expect("published");
        thread::scope(|scope| {
            scope.spawn(|| {
                let Ok(third) = cell.get_or_try_init(|| Ok::<u32, ()>(99)) else {
                    panic!("published value unavailable");
                };
                assert!(core::ptr::eq(first, third));
                assert_eq!(*third, 42);
            });
        });
        assert!(core::ptr::eq(first, second));
        assert_eq!((*first, *second), (42, 42));
    }

    /// A made value is dropped once, by the cell's drop or by `into_inner`'s owner.
    #[test]
    fn once_cell_drops_its_value_once() {
        let drops = Arc::new(AtomicUsize::new(0));
        struct Counted(Arc<AtomicUsize>);
        impl Drop for Counted {
            fn drop(&mut self) {
                self.0.fetch_add(1, SeqCst);
            }
        }
        let cell = OnceCell::<Counted, OsYield>::new(OnceCellOpts { name: "test.once.drop", yielder: OsYield, .. });
        assert!(cell.get_or_try_init(|| Ok::<Counted, ()>(Counted(Arc::clone(&drops)))).is_ok());
        drop(cell);
        assert_eq!(drops.load(SeqCst), 1);
        let cell = OnceCell::<Counted, OsYield>::new(OnceCellOpts { name: "test.once.drop", yielder: OsYield, .. });
        assert!(cell.get_or_try_init(|| Ok::<Counted, ()>(Counted(Arc::clone(&drops)))).is_ok());
        let out = cell.into_inner();
        assert_eq!(drops.load(SeqCst), 1, "into_inner dropped the value");
        drop(out);
        assert_eq!(drops.load(SeqCst), 2);
    }
}

#[cfg(all(test, blaze_check))]
mod model {
    //! `RUSTFLAGS="--cfg blaze_check" cargo test -p blaze-own --release model_spin`.

    extern crate std;

    use blaze_check::{
        Builder, Strategy,
        sync::{
            Arc,
            atomic::{AtomicU32, Ordering},
        },
        thread,
    };

    use super::{OnceCell, OnceCellOpts, SpinMutex, SpinMutexOpts, SpinPlant, Yield};

    /// The model's yield: a schedule point.
    struct ModelYield;

    impl Yield for ModelYield {
        fn yield_now(&self) {
            thread::yield_now();
        }
    }

    /// Two threads add one each under the lock, a read and a write of the cell apart: the sum is
    /// two and the cell is never raced.
    fn two_adders(plant: SpinPlant) {
        let lock = Arc::new(SpinMutex::new(SpinMutexOpts {
            name: "model.spin",
            value: 0u32,
            yielder: ModelYield,
            rounds: 64,
        }));
        let add = |lock: &SpinMutex<u32, ModelYield>| {
            let mut held = lock.lock_planted(plant).ok().expect("the model's section ends");
            let seen = *held;
            thread::yield_now();
            *held = seen + 1;
        };
        let other = {
            let lock = Arc::clone(&lock);
            thread::spawn(move || add(&lock))
        };
        add(&lock);
        other.join().expect("the other adder ends");
        assert_eq!(*lock.lock().ok().expect("free"), 2, "an update was lost");
    }

    /// Two askers race one cell: `make` runs once and both see its value.
    fn two_askers(plant: SpinPlant) {
        let cell = Arc::new(OnceCell::<u32, ModelYield>::new(OnceCellOpts {
            name: "model.once",
            yielder: ModelYield,
            rounds: 64,
        }));
        let makes = Arc::new(AtomicU32::new(0));
        let ask = |cell: &OnceCell<u32, ModelYield>, makes: &AtomicU32| -> u32 {
            *cell
                .get_or_try_init_planted(
                    || {
                        let made = makes.fetch_add(1, Ordering::SeqCst) + 1;
                        Ok::<u32, ()>(made * 10)
                    },
                    plant,
                )
                .ok()
                .expect("made or waited for")
        };
        let other = {
            let (cell, makes) = (Arc::clone(&cell), Arc::clone(&makes));
            thread::spawn(move || ask(&cell, &makes))
        };
        let mine = ask(&cell, &makes);
        let theirs = other.join().expect("the other asker ends");
        assert_eq!(makes.load(Ordering::SeqCst), 1, "make ran other than once");
        assert_eq!(mine, theirs, "the two askers got different values");
    }

    #[test]
    fn model_spin_mutex_loses_no_update() {
        let searched = Builder::new().search(Strategy::Dpor, || two_adders(SpinPlant::None)).expect("the search runs");
        assert!(searched.found.is_none(), "the model found: {:?}", searched.found.map(|it| it.report));
        assert!(searched.executions > 1, "explored {} execution(s): nothing interleaved", searched.executions);
    }

    /// The control: a test-then-set lock lets both in.
    #[test]
    fn model_spin_mutex_catches_test_then_set() {
        let searched =
            Builder::new().search(Strategy::Dpor, || two_adders(SpinPlant::TestThenSet)).expect("the search runs");
        assert!(searched.found.is_some(), "the model did not find two holders in {} executions", searched.executions);
    }

    #[test]
    fn model_spin_once_cell_makes_once() {
        let searched = Builder::new().search(Strategy::Dpor, || two_askers(SpinPlant::None)).expect("the search runs");
        assert!(searched.found.is_none(), "the model found: {:?}", searched.found.map(|it| it.report));
        assert!(searched.executions > 1, "explored {} execution(s): nothing interleaved", searched.executions);
    }

    /// The control: a claim by load and store makes twice.
    #[test]
    fn model_spin_once_cell_catches_a_claim_by_load() {
        let searched =
            Builder::new().search(Strategy::Dpor, || two_askers(SpinPlant::ClaimByLoad)).expect("the search runs");
        assert!(searched.found.is_some(), "the model did not find a second make in {} executions", searched.executions);
    }
}
