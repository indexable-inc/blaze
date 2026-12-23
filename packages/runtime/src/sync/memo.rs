//! [`Memo`]: a value per key, computed by a function that is checked pure, shared by every
//! thread that holds the memo. Keep captured inputs fixed for the life of the memo or include
//! them in the key. Immutable captures alone cannot ensure that two callers supply the same inputs.
//!
//! ```text
//! let found = Memo::new(MemoOpts { name: "names.beginnings", alloc, most: 1 << 20, agree: Agree::By(PartialEq::eq) });
//! let key = found.get_or_compute(first, move |first: &[u8; 16]| search(rows, *first))?;   // rows: &[Row], immutable
//! ```
//!
//! - **One value a key, read in place.** A key's value is published once and never changed or
//!   removed: there is no removal API and no `&mut` to a published value, so every reader of a
//!   key gets the same `&V`, at one address, for as long as the memo lives. A read is lock-free:
//!   one acquire load of the shard's table, then one acquire load a probed slot.
//! - **Computed outside every lock; the first publish wins.** An asker that misses computes the
//!   value with no lock held, then takes its shard's writer lock for a probe and a store: if the
//!   key was published meanwhile, its own value is dropped and it gets the first. So two askers
//!   that race on one key may both compute it, never more than once each, and none waits for
//!   another's computation. Why not claim-and-wait (D179's parking CLAIMED): a code worker is a
//!   thread, not a task that can park, so a wait would block it behind a computation that may be
//!   long, under a deadline every pure lookup would have to carry as an error, and a compute that
//!   asks its own key would wait on itself; racing costs at most one computation a racing asker,
//!   which purity makes equal. The writer lock is held only for a probe, a store and (when the
//!   table passes three quarters full) a copy of its pointers: never across code it does not own.
//! - **Pure, as a type.** The compute function must be [`Immutable`]: a closure whose captures
//!   reach no interior mutability (no `Cell`, `RefCell`, `OnceCell`, atomic or lock, no `&mut`,
//!   no `dyn` that does not say `Immutable`), so it cannot write through what it was handed or
//!   observe state another computation changes. Values and keys must be `Immutable` too: a
//!   published value has no interior mutation. What the type does not see is named in the spec
//!   (`static`s with interior state, `unsafe`, ambient IO under a non-edition crate), each closed
//!   by an edition rule, not here. A compute that is pure in fact but captures a handle whose
//!   type is not (the names records' reader today) says so with [`AssumedPure`], which takes a
//!   reason and is counted.
//! - **Agreement is checked.** Where two computations of one key race, the loser's value is
//!   compared with the winner's by [`MemoOpts::agree`]; a disagreement is an impure compute
//!   (class 6) and panics naming the memo, failing the one job (rule 20).
//! - **A failure is never kept.** [`Memo::get_or_try_compute`]'s `Err` goes to its asker alone
//!   and publishes nothing: the next asker computes again and meets the failure itself (and files
//!   it where it files errors). A failure that is a fact of the key and costly to meet again is a
//!   value (`V = Result<T, F>`) every reader gets and must handle. Never is a failure kept as an
//!   absent or default answer: one worker's failure must not become every worker's silent "no".
//! - **Bounded** (rule 18). At most [`MemoOpts::most`] keys; a new key past it is
//!   [`MemoError::Full`]. A refused allocation is [`MemoError::Refused`], naming the memo.
//! - **Memory.** Each entry is one block of `alloc`, made by the computing asker before it takes
//!   the lock (a racing loser's is freed at once). A shard's tables double; the old ones are kept
//!   until the memo drops (a reader may still be probing one), so the pointer tables are at most
//!   twice the last one. Nothing is freed before the drop, so nothing needs reclamation and the
//!   allocator need not be `'static` (as blaze-hash's `SharedMap`'s must).
//!
//! The table is a sans-IO core ([`Core`]) over a writer lock handed in as a type
//! ([`ShardLock`], blaze-hash's seam, D64): [`Memo`] instantiates it with blaze-core's named
//! [`MapLock`]; the model tests (`memo/tests.rs`, `--cfg blaze_check`) with blaze-check's mutex,
//! and plant the three bugs the oracle must catch ([`MemoPlant`]).
//!
//! The bound refuses an impure compute at compile time (not run: runtime has `doctest = false`;
//! `memo/tests.rs` proves the same refusal with a probe of the trait):
//!
//! ```compile_fail
//! use core::{alloc::AllocatorClone, cell::Cell};
//! fn ask<A: AllocatorClone>(memo: &blaze_runtime::sync::Memo<u32, u32, A>, seen: &Cell<u32>) {
//!     // `seen` is a `Cell`: the closure is not `Immutable`.
//!     let _ = memo.get_or_compute(1, |key: &u32| { seen.set(seen.get() + 1); *key });
//! }
//! ```

#[cfg(blaze_check)]
use blaze_check::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
#[cfg(not(blaze_check))]
use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
use core::{
    alloc::AllocatorClone,
    convert::Infallible,
    fmt,
    hash::{BuildHasher, Hash},
    marker::PhantomData,
    ptr,
};

use blaze_core::lock::MapLock;
use blaze_hash::{FixedState, shared::ShardLock};
use blaze_int::Int;
use blaze_own::{
    AllocFailure, Box, Vec,
    planted::{NoPlant, Planted, Plants},
};

/// How many shards a [`Memo`] has: writers of different shards never meet; each shard is its
/// own 128-byte line. A constant, not an option, as blaze-hash's `SHARDS` is: one value is
/// right on every machine, and the read path picks a shard by a shift of it.
pub const MEMO_SHARDS: usize = 64;

/// The smallest table a shard makes, at its first key.
const SMALLEST: usize = 8;

// -------------------------------------------------------------------------------------------
// Purity

/// A value that reaches no interior mutability: no `UnsafeCell` anywhere inside it, behind
/// references and pointers too (an auto trait, so it holds of a type exactly when it holds of
/// every field, and of a closure exactly when it holds of every capture), and no `&mut`.
/// `Cell`, `RefCell`, `OnceCell`, every atomic and every lock are not `Immutable`, so neither is
/// a closure that captures one by reference. A `dyn Trait` is not unless it says
/// `+ Immutable`.
///
/// # Safety
///
/// A manual `unsafe impl` promises that every value of the type, read through `&`, answers the
/// same forever (its interior state is set at most once a part and never observed changing):
/// [`Memo`] and [`PublishOnce`](super::PublishOnce) are, and say so below. Nothing memory-unsafe
/// follows from a wrong impl; a memo over it gives readers values that disagree.
pub unsafe auto trait Immutable {}

impl<T: ?Sized> !Immutable for core::cell::UnsafeCell<T> {}
impl<T: ?Sized> !Immutable for &mut T {}

// SAFETY: a `PublishOnce` is set at most once and then only read (its doc).
unsafe impl<T: Immutable> Immutable for super::PublishOnce<T> {}

/// A compute that is pure in fact although its captures' types are not [`Immutable`]: the
/// named, counted escape (`rg 'AssumedPure::new'`; the lint `thread_bound_cache`'s ratchet
/// counts them). `reason` says why every computation of a key answers the same, and what
/// would have to change for the bound to hold by type.
pub struct AssumedPure<F> {
    compute: F,
    reason: &'static str,
}

impl<F> AssumedPure<F> {
    /// `compute`, taken as pure for `reason`.
    pub fn new(reason: &'static str, compute: F) -> AssumedPure<F> {
        AssumedPure { compute, reason }
    }

    /// Why it was taken as pure.
    pub fn reason(&self) -> &'static str {
        self.reason
    }
}

// -------------------------------------------------------------------------------------------
// The options and the errors

/// How a racing loser's value is compared with the winner's ([`MemoOpts::agree`]).
pub enum Agree<V> {
    /// By this equality: `Agree::By(PartialEq::eq)`. A disagreement panics naming the memo.
    By(fn(&V, &V) -> bool),
    /// Not compared, for a value with no equality: say why the compute is pure anyway.
    Unchecked { reason: &'static str },
}

/// What [`Memo::new`] takes (rule 83).
#[blaze::args]
pub struct MemoOpts<V, A> {
    /// What it holds: the name its errors, its panic and its writer locks' waits give.
    pub name: &'static str,
    /// Where its entries and tables live: a `SharedAlloc` for a memo shared between threads
    /// (the memo is `Sync` only when the allocator is).
    pub alloc: A,
    /// The most keys it keeps (rule 18): a new key past it is [`MemoError::Full`].
    pub most: usize,
    /// How a racing loser's value is checked against the winner's.
    pub agree: Agree<V>,
}

/// Why a [`Memo`] gave no value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemoError {
    /// It holds `most` keys; this one is new.
    Full { memo: &'static str, most: usize },
    /// Its allocator refused an entry or a table.
    Refused { memo: &'static str, why: AllocFailure },
}

/// Why [`Memo::get_or_try_compute`] gave no value: the compute's own error (not kept), or the
/// memo's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemoTryError<E> {
    Failed(E),
    Memo(MemoError),
}

impl fmt::Display for MemoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MemoError::Full { memo, most } => write!(f, "blaze_runtime::sync::Memo {memo}: it keeps at most {most} keys, and this one is new"),
            MemoError::Refused { memo, why } => write!(f, "blaze_runtime::sync::Memo {memo}: its allocator refused: {why}"),
        }
    }
}

impl core::error::Error for MemoError {}

impl<E: fmt::Display> fmt::Display for MemoTryError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MemoTryError::Failed(error) => write!(f, "the computation failed (not kept): {error}"),
            MemoTryError::Memo(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for MemoTryError<E> {}

/// A bug a model test plants, to show its oracle catches it (D165).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MemoPlant {
    /// The code as it is.
    #[cfg_attr(not(test), expect(dead_code, reason = "the tests' control: the shipped code passes `NoPlant`"))]
    None,
    /// A racing loser's publish replaces the winner's entry: two readers of one key get two
    /// values.
    OverwriteOnPublish,
    /// The compute runs under the shard's writer lock: a compute that asks another key of its
    /// shard waits on itself.
    LockAcrossCompute,
    /// An entry's slot stored Relaxed: a reader that loads it is not ordered after the entry's
    /// bytes (a value read before it is published).
    RelaxedPublish,
}

impl Plants for MemoPlant {}

// -------------------------------------------------------------------------------------------
// The core

/// One key's published entry: its hash (so a table copy never hashes again), key and value.
struct Entry<K, V> {
    hash: u64,
    key: K,
    value: V,
}

/// One table of a shard: a power-of-two array of entry pointers, and the table it replaced.
struct Table<K, V, A: AllocatorClone> {
    slots: Box<[AtomicPtr<Entry<K, V>>], A>,
    /// The shard's previous table: kept, never freed before the memo drops, because a reader
    /// that loaded it may still be probing it.
    older: *mut Table<K, V, A>,
}

/// What a probe of a table found.
enum Probe<'t, K, V> {
    Found(&'t Entry<K, V>),
    /// The key is absent; this is the empty slot it would go in.
    Empty(usize),
}

impl<K: Eq, V, A: AllocatorClone> Table<K, V, A> {
    fn new(slots: usize, alloc: A) -> Result<Table<K, V, A>, AllocFailure> {
        let mut made = Vec::try_with_capacity_in(slots, alloc)?;
        // Bounded: `slots` pushes into room made above.
        for _ in 0..slots {
            made.push(AtomicPtr::new(ptr::null_mut()));
        }
        Ok(Table { slots: made.into_boxed_slice(), older: ptr::null_mut() })
    }

    /// Where `key` is, or the empty slot it would take. Bounded: one turn a slot, and a table
    /// is kept under three quarters full, so an empty slot ends every probe.
    fn probe(&self, hash: u64, key: &K) -> Probe<'_, K, V> {
        let mask = self.slots.len() - 1;
        let mut at = blaze_int::idx(hash.truncate_to::<u32>()) & mask;
        for _ in 0..self.slots.len() {
            let entry = self.slots[at].load(Ordering::Acquire);
            if entry.is_null() {
                return Probe::Empty(at);
            }
            // SAFETY: a slot holds null or an entry that was written before the Release store
            // that published it (the Acquire load above pairs with it), and an entry is freed
            // only by the memo's drop, which takes it by `&mut`: this one is live and whole.
            let entry = unsafe { &*entry };
            marks::read(entry);
            if entry.hash == hash && entry.key == *key {
                return Probe::Found(entry);
            }
            at = (at + 1) & mask;
        }
        unreachable!("blaze_runtime::sync::Memo: a probe found no empty slot in a table kept under three quarters full")
    }
}

/// A shard: its current table (null until its first key) and its writers' lock.
#[repr(align(128))]
struct Shard<K, V, A: AllocatorClone, L: ShardLock> {
    table: AtomicPtr<Table<K, V, A>>,
    writer: L::Lock<Writer>,
}

/// What a shard's writer lock guards: how many entries its current table holds.
struct Writer {
    used: usize,
}

/// What a publish did.
enum Publish<'m, K, V, A: AllocatorClone> {
    /// This entry is the key's value now.
    Won(&'m V),
    /// The key was published first: its value, and this asker's entry back (to compare, then
    /// free).
    Lost { kept: &'m V, ours: Box<Entry<K, V>, A> },
}

/// The sans-IO table under [`Memo`], its writer lock a type (`L`) and its shard count a
/// constant (`S`, a power of two), so the model tests drive it with blaze-check's mutex and one
/// shard. It takes no purity bound: [`Memo`]'s methods add it.
pub(crate) struct Core<K, V, A: AllocatorClone, L: ShardLock, const S: usize> {
    name: &'static str,
    shards: [Shard<K, V, A, L>; S],
    most: usize,
    /// Keys held, across shards: added before an insert and taken back if it fails, so it never
    /// passes `most`.
    len: AtomicUsize,
    agree: Agree<V>,
    alloc: A,
    /// Owns its entries (for `Send`, `Sync` and drop check): not `Send` or `Sync` by itself;
    /// the impls below say when it is.
    _owns: PhantomData<(Box<Entry<K, V>, A>, *const ())>,
}

// SAFETY: the memo owns its keys and values (boxed entries) and hands them to whichever thread
// drops it, so they must be `Send`; the allocator moves with it.
unsafe impl<K: Send, V: Send, A: AllocatorClone + Send, L: ShardLock, const S: usize> Send for Core<K, V, A, L, S> {}

// SAFETY: any thread may read `&K` and `&V` through `&self` (so `Sync`), publish a value it
// made that another thread later drops (so `Send`), and allocate through `&A` (so `A: Sync`).
// The rest is atomics and the writer locks, which `ShardLock`'s contract makes mutual exclusion.
unsafe impl<K: Send + Sync, V: Send + Sync, A: AllocatorClone + Send + Sync, L: ShardLock, const S: usize> Sync for Core<K, V, A, L, S> {}

impl<K: Hash + Eq, V, A: AllocatorClone, L: ShardLock, const S: usize> Core<K, V, A, L, S> {
    const SHARDS_ARE_A_POWER_OF_TWO: () = assert!(S.is_power_of_two(), "a memo's shard count is a power of two");

    pub(crate) fn new(opts: MemoOpts<V, A>) -> Core<K, V, A, L, S> {
        let () = Self::SHARDS_ARE_A_POWER_OF_TWO;
        let name = opts.name;
        Core {
            name,
            shards: core::array::from_fn(|_| Shard { table: AtomicPtr::new(ptr::null_mut()), writer: L::new(name, Writer { used: 0 }) }),
            most: opts.most,
            len: AtomicUsize::new(0),
            agree: opts.agree,
            alloc: opts.alloc,
            _owns: PhantomData,
        }
    }

    fn hash(key: &K) -> u64 {
        FixedState.hash_one(key)
    }

    fn shard(&self, hash: u64) -> &Shard<K, V, A, L> {
        // The top bits pick the shard (the low bits pick the slot): `S` is `1 << bits`.
        let bits = S.trailing_zeros();
        let top = hash.checked_shr(64 - bits).unwrap_or(0);
        &self.shards[blaze_int::idx(top.truncate_to::<u32>())]
    }

    /// The value of `key`, if it is published; never waits, never writes.
    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        self.find(Self::hash(key), key).map(|entry| &entry.value)
    }

    fn find(&self, hash: u64, key: &K) -> Option<&Entry<K, V>> {
        let table = self.shard(hash).table.load(Ordering::Acquire);
        if table.is_null() {
            return None;
        }
        // SAFETY: a table is published (Release, paired with the Acquire above) after its slots
        // are written, and freed only by the memo's drop, which takes it by `&mut`.
        let table = unsafe { &*table };
        match table.probe(hash, key) {
            Probe::Found(entry) => Some(entry),
            Probe::Empty(_) => None,
        }
    }

    /// The value of `key`: published, or computed now by `compute` outside every lock and
    /// published unless another asker's was first. `compute`'s `Err` is returned and nothing is
    /// kept.
    pub(crate) fn get_or_try_compute_planted<E>(
        &self,
        key: K,
        compute: impl FnOnce(&K) -> Result<V, E>,
        plant: impl Planted<MemoPlant>,
    ) -> Result<&V, MemoTryError<E>> {
        let hash = Self::hash(&key);
        if let Some(entry) = self.find(hash, &key) {
            return Ok(&entry.value);
        }
        if plant.has(MemoPlant::LockAcrossCompute) {
            let mut writer = L::lock(&self.shard(hash).writer);
            let value = compute(&key).map_err(MemoTryError::Failed)?;
            let ours = self.entry(hash, key, value).map_err(MemoTryError::Memo)?;
            let published = self.publish_held(&mut writer, hash, ours, plant).map_err(MemoTryError::Memo)?;
            drop(writer);
            return Ok(self.settle(published));
        }
        let value = compute(&key).map_err(MemoTryError::Failed)?;
        let ours = self.entry(hash, key, value).map_err(MemoTryError::Memo)?;
        let published = {
            let mut writer = L::lock(&self.shard(hash).writer);
            self.publish_held(&mut writer, hash, ours, plant).map_err(MemoTryError::Memo)?
        };
        Ok(self.settle(published))
    }

    /// An entry of `key` and its `value`, in the memo's allocator, made before the lock.
    fn entry(&self, hash: u64, key: K, value: V) -> Result<Box<Entry<K, V>, A>, MemoError> {
        // clone: allocators that are clones of one another free each other's blocks.
        match Box::try_new_in(Entry { hash, key, value }, self.alloc.clone()) {
            Ok(entry) => {
                marks::wrote(&*entry);
                Ok(entry)
            }
            Err(refused) => Err(MemoError::Refused { memo: self.name, why: refused.why }),
        }
    }

    /// A lost race ends here, outside the lock: the two values compared, the loser's freed.
    fn settle<'m>(&'m self, published: Publish<'m, K, V, A>) -> &'m V {
        match published {
            Publish::Won(value) => value,
            Publish::Lost { kept, ours } => {
                if let Agree::By(eq) = &self.agree {
                    if !eq(kept, &ours.value) {
                        panic!(
                            "blaze_runtime::sync::Memo {}: two computations of one key gave different values: its compute is not pure",
                            self.name
                        );
                    }
                }
                drop(ours);
                kept
            }
        }
    }

    /// `ours` published in its shard, whose writer lock `writer` is: or the key's first value,
    /// and `ours` back. Under the lock: a probe, a store, and a table copy when it is three
    /// quarters full.
    fn publish_held<'m>(
        &'m self,
        writer: &mut Writer,
        hash: u64,
        ours: Box<Entry<K, V>, A>,
        plant: impl Planted<MemoPlant>,
    ) -> Result<Publish<'m, K, V, A>, MemoError> {
        let shard = self.shard(hash);
        let mut table = shard.table.load(Ordering::Acquire);
        if !table.is_null() {
            // SAFETY: as in `find`; the writer lock is held, so no other writer replaces it.
            let current = unsafe { &*table };
            match current.probe(hash, &ours.key) {
                Probe::Found(kept) if plant.has(MemoPlant::OverwriteOnPublish) => {
                    // The planted bug: the kept entry is unlinked (and leaked: a reader may hold
                    // it) and ours stored over it.
                    let at = self.slot_of(current, kept);
                    let (raw, _) = Box::into_raw_with_allocator(ours);
                    current.slots[at].store(raw, Ordering::Release);
                    // SAFETY: just published, freed only by the memo's drop.
                    return Ok(Publish::Won(unsafe { &(*raw).value }));
                }
                Probe::Found(kept) => return Ok(Publish::Lost { kept: &kept.value, ours }),
                Probe::Empty(_) => {}
            }
        }
        if self.len.fetch_add(1, Ordering::Relaxed) >= self.most {
            self.len.fetch_sub(1, Ordering::Relaxed);
            return Err(MemoError::Full { memo: self.name, most: self.most });
        }
        let room = match table.is_null() {
            true => 0,
            // SAFETY: as above.
            false => unsafe { &*table }.slots.len(),
        };
        // Tables have power-of-two sizes. Grow before passing three quarters full.
        if writer.used >= room - blaze_core::chunks_for(room, 4) {
            match self.grow(shard, table, room) {
                Ok(grown) => table = grown,
                Err(error) => {
                    self.len.fetch_sub(1, Ordering::Relaxed);
                    return Err(error);
                }
            }
        }
        // SAFETY: `table` is the shard's current one (made just now, or loaded above), live
        // until the memo's drop.
        let current = unsafe { &*table };
        let at = match current.probe(hash, &ours.key) {
            Probe::Empty(at) => at,
            Probe::Found(kept) => {
                // A key with interior mutability can change equality between probes.
                self.len.fetch_sub(1, Ordering::Relaxed);
                return Ok(Publish::Lost { kept: &kept.value, ours });
            }
        };
        let (raw, _) = Box::into_raw_with_allocator(ours);
        let order = match plant.has(MemoPlant::RelaxedPublish) {
            true => Ordering::Relaxed,
            // Release: the entry's bytes, written before, are seen by every reader that loads it.
            false => Ordering::Release,
        };
        current.slots[at].store(raw, order);
        writer.used += 1;
        // SAFETY: just published; freed only by the memo's drop.
        Ok(Publish::Won(unsafe { &(*raw).value }))
    }

    /// The slot index of `entry` in `table` (it is there: a probe just found it).
    fn slot_of(&self, table: &Table<K, V, A>, entry: &Entry<K, V>) -> usize {
        let wanted: *const Entry<K, V> = entry;
        match table.slots.iter().position(|slot| ptr::eq(slot.load(Ordering::Relaxed), wanted)) {
            Some(at) => at,
            None => unreachable!("blaze_runtime::sync::Memo {}: an entry a probe found is in no slot", self.name),
        }
    }

    /// A table of twice `room` slots (or [`SMALLEST`]) holding every entry of `old`, published
    /// as the shard's; `old` is kept behind it. Under the shard's writer lock.
    fn grow(&self, shard: &Shard<K, V, A, L>, old: *mut Table<K, V, A>, room: usize) -> Result<*mut Table<K, V, A>, MemoError> {
        let refused = |why| MemoError::Refused { memo: self.name, why };
        let slots = (room * 2).max(SMALLEST);
        // clone: allocators that are clones of one another free each other's blocks.
        let mut grown = Table::new(slots, self.alloc.clone()).map_err(refused)?;
        if !old.is_null() {
            // SAFETY: the shard's current table, live until the memo's drop.
            let old_table = unsafe { &*old };
            for slot in &*old_table.slots {
                let entry = slot.load(Ordering::Acquire);
                if entry.is_null() {
                    continue;
                }
                // SAFETY: a published entry, live until the memo's drop.
                let hash = unsafe { (*entry).hash };
                let mask = slots - 1;
                let mut at = blaze_int::idx(hash.truncate_to::<u32>()) & mask;
                // Bounded: the new table has twice the room, so an empty slot comes first.
                while !grown.slots[at].load(Ordering::Relaxed).is_null() {
                    at = (at + 1) & mask;
                }
                // Relaxed: the table is published by the Release store below.
                grown.slots[at].store(entry, Ordering::Relaxed);
            }
        }
        grown.older = old;
        // clone: allocators that are clones of one another free each other's blocks.
        let boxed = Box::try_new_in(grown, self.alloc.clone()).map_err(|refused_table| refused(refused_table.why))?;
        let (raw, _) = Box::into_raw_with_allocator(boxed);
        // Release: its slots, stored above, are seen by every reader that loads it.
        shard.table.store(raw, Ordering::Release);
        Ok(raw)
    }

    pub(crate) fn len(&self) -> usize {
        self.len.load(Ordering::Relaxed)
    }
}

impl<K, V, A: AllocatorClone, L: ShardLock, const S: usize> Drop for Core<K, V, A, L, S> {
    fn drop(&mut self) {
        for shard in &self.shards {
            let mut table = shard.table.load(Ordering::Relaxed);
            // The current table holds every entry (each copy took them all): free them from it.
            if !table.is_null() {
                // SAFETY: `&mut self`: no reader is left; the current table is live.
                let current = unsafe { &*table };
                for slot in &*current.slots {
                    let entry = slot.load(Ordering::Relaxed);
                    if !entry.is_null() {
                        marks::freed(entry);
                        // SAFETY: made by `Box::try_new_in` in a clone of `self.alloc`, published
                        // once, in this table once, freed here once.
                        drop(unsafe { Box::from_raw_in(entry, self.alloc.clone()) });
                    }
                }
            }
            // Bounded: each turn frees one table of the shard's chain.
            while !table.is_null() {
                // SAFETY: made by `Box::try_new_in` in a clone of `self.alloc`, published once,
                // freed here once; its entries were freed above.
                let boxed = unsafe { Box::from_raw_in(table, self.alloc.clone()) };
                table = boxed.older;
                drop(boxed);
            }
        }
    }
}

// -------------------------------------------------------------------------------------------
// The memo

/// A value per key, computed once a racing asker by a pure function, shared by every thread
/// that holds it. See the module's doc.
pub struct Memo<K, V, A: AllocatorClone>(Core<K, V, A, MapLock, MEMO_SHARDS>);

impl<K: Hash + Eq + Immutable, V: Immutable, A: AllocatorClone> Memo<K, V, A> {
    /// An empty memo; nothing is allocated until its first key.
    pub fn new(opts: MemoOpts<V, A>) -> Memo<K, V, A> {
        Memo(Core::new(opts))
    }

    /// Its name.
    pub fn name(&self) -> &'static str {
        self.0.name
    }

    /// The value of `key`, if it is published: one load of a table and one a probed slot.
    pub fn get(&self, key: &K) -> Option<&V> {
        self.0.get(key)
    }

    /// The value of `key`: published, or `compute(&key)` now (with no lock held) and published
    /// unless a racing asker's was first, whose value this asker then gets.
    pub fn get_or_compute<F>(&self, key: K, compute: F) -> Result<&V, MemoError>
    where
        F: FnOnce(&K) -> V + Immutable,
    {
        match self.0.get_or_try_compute_planted(key, |key| Ok::<V, Infallible>(compute(key)), NoPlant) {
            Ok(value) => Ok(value),
            Err(MemoTryError::Memo(error)) => Err(error),
            Err(MemoTryError::Failed(never)) => match never {},
        }
    }

    /// As [`Memo::get_or_compute`], for a compute that can fail: its `Err` is this asker's
    /// alone and nothing is kept, so the next asker computes again and meets it itself.
    pub fn get_or_try_compute<E, F>(&self, key: K, compute: F) -> Result<&V, MemoTryError<E>>
    where
        F: FnOnce(&K) -> Result<V, E> + Immutable,
    {
        self.0.get_or_try_compute_planted(key, compute, NoPlant)
    }

    /// As [`Memo::get_or_try_compute`], for a compute taken as pure by [`AssumedPure`].
    pub fn get_or_try_compute_assumed<E, F>(&self, key: K, compute: AssumedPure<F>) -> Result<&V, MemoTryError<E>>
    where
        F: FnOnce(&K) -> Result<V, E>,
    {
        self.0.get_or_try_compute_planted(key, compute.compute, NoPlant)
    }

    /// How many keys it holds now.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The most keys it keeps.
    pub fn most(&self) -> usize {
        self.0.most
    }
}

// SAFETY: a memo's interior state is its published entries, each set once and never changed or
// removed (the module's doc): a read through `&` of a key answers the same forever once it
// answers, and its keys and values are `Immutable` themselves.
unsafe impl<K: Immutable, V: Immutable, A: AllocatorClone> Immutable for Memo<K, V, A> {}

impl<K, V, A: AllocatorClone> fmt::Debug for Memo<K, V, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Memo").field("name", &self.0.name).field("len", &self.0.len.load(Ordering::Relaxed)).finish()
    }
}

/// The model checker's marks on an entry's bytes: under `cfg(blaze_check)` a read not ordered
/// after the entry's write (or after its free) is a finding; otherwise nothing.
mod marks {
    #[inline(always)]
    pub(super) fn wrote<T>(at: *const T) {
        #[cfg(blaze_check)]
        blaze_check::cell::write(at.cast(), size_of::<T>());
        _ = at;
    }

    #[inline(always)]
    pub(super) fn read<T>(at: *const T) {
        #[cfg(blaze_check)]
        blaze_check::cell::read(at.cast(), size_of::<T>());
        _ = at;
    }

    #[inline(always)]
    pub(super) fn freed<T>(at: *const T) {
        #[cfg(blaze_check)]
        blaze_check::cell::free(at.cast(), size_of::<T>());
        _ = at;
    }
}

#[cfg(test)]
mod tests;
