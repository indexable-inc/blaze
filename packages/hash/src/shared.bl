//! The tables shared between threads ([`crate::SharedMap`], [`crate::SharedSet`],
//! [`crate::SharedByHash`]): a fixed number of shards, each an open-addressed table of pointers
//! to boxed entries, read with no lock and no store to shared memory, written under the
//! shard's lock, with what a write unlinks freed by `blaze_reclaim` once no reader can hold it.
//!
//! **Reads.** [`Map::pin`] enters a `blaze_reclaim` task; a lookup loads the shard's table
//! (Acquire), probes it linearly from the hash (each slot Acquire) and compares hash, then key.
//! A value is lent for as long as the pin lives: an entry is boxed once and never moved, and
//! one that is replaced or removed is retired, not freed, so it stays readable until every task
//! that could have seen it has ended. A reader never waits and writes nothing shared beyond its
//! own thread's epoch slot.
//!
//! **Writes.** Insert, replace and remove take the shard's lock (one per [`SHARDS`]th of the
//! keys, by the hash's top bits), change one slot with a Release store, and retire what they
//! unlinked into the shard's limbo. A table that would pass three quarters full (tombstones
//! counted) is copied into one of twice the live entries, published with a Release store, and
//! the old one retired; entries are pointers, so a copy moves no value. A slot goes from empty
//! to an entry, from an entry to another or to a tombstone, and from a tombstone to an entry; a
//! table always keeps an empty slot, so every probe ends.
//!
//! **Orderings, in one line:** entry published Release / loaded Acquire, table published
//! Release / loaded Acquire, lengths Relaxed (a count, never a guard), retirement by
//! `blaze_reclaim`'s epoch (its SeqCst fences).
//!
//! Under `cfg(blaze_check)` the atomics and the lock are the model checker's and each entry's
//! bytes are tracked, so a model reports a read that a publish does not order, and a read of an
//! entry freed under a reader.

use core::{alloc::Allocator, fmt, marker::PhantomData, mem::MaybeUninit, ptr};

use blaze_own::{
    Box, DropWith, Erased, cap::Vec,
    planted::{NoPlant, Planted, Plants},
};
use blaze_reclaim::{Grace, Guard, Horizon, Limbo};

use crate::{Equivalent, KeyHash};

/// Keys a batch of [`Pinned::get_many_into`] prefetches before it probes: two dependent
/// misses a key (its slot, its boxed entry), so deeper than the owning map's pipeline.
/// Chosen by blaze-hashcons' `examples/batch_cost.rs`, deleted in 3f8c137bff with the
/// `HashCons` half it also measured (its `SharedMap` half went through blaze-core, which this
/// crate is below); the tree before that commit holds it, to rerun for a change of this value.
pub const SHARED_BATCH: usize = 32;

#[cfg(test)]
mod tests;

#[cfg(all(test, not(blaze_check)))]
pub(crate) use tests::TestLock;

/// How many shards a table has: a power of two, fixed so that a table is laid out the same on
/// every machine; 256 (top 8 bits of the 64-bit hash) keeps writer contention rare on 128-core
/// machines, with each shard on its own 128-byte cache line.
pub const SHARDS: usize = 256;

const _: () = assert!(SHARDS.is_power_of_two() && SHARDS >= 2);

/// Retired values a shard holds before writes start scanning for expired graces.
const COLLECT_AT: usize = 32;

/// The smallest table a shard allocates.
const SMALLEST: usize = 8;

#[cold]
fn capacity_overflow(len: usize, additional: usize) -> ! {
    crate::raw::fail(blaze_own::AllocFailure::CapacityOverflow {
        what: "shared hash table", len, additional,
    })
}

mod sync {
    #[cfg(not(blaze_check))]
    pub(super) use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

    #[cfg(blaze_check)]
    pub(super) use blaze_check::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

    /// The bytes at `at` are written: a model checks every earlier access happens before.
    #[inline(always)]
    pub(super) fn wrote<T>(at: *const T) {
        #[cfg(blaze_check)]
        blaze_check::cell::write(at.cast(), core::mem::size_of::<T>());
        _ = at;
    }

    /// The bytes at `at` are read: a model checks their last write happens before.
    #[inline(always)]
    pub(super) fn read<T>(at: *const T) {
        #[cfg(blaze_check)]
        blaze_check::cell::read(at.cast(), core::mem::size_of::<T>());
        _ = at;
    }

    /// The bytes at `at` are freed: a model reports a later read of them.
    #[inline(always)]
    pub(super) fn freed<T>(at: *const T) {
        #[cfg(blaze_check)]
        blaze_check::cell::free(at.cast(), core::mem::size_of::<T>());
        _ = at;
    }
}

use sync::{AtomicPtr, AtomicUsize, Ordering};

/// The blocking lock a shard's writers take, given by the crate that instantiates the map
/// (decision D64): blaze-core's named lock (`blaze_core::SharedMap`), whose wait is a deadline
/// wait with a span, which this crate below blaze-core cannot name; blaze-check's lock under the
/// model. A family rather than one lock type, so the map's private writer state is never named
/// in a public bound. No reader takes it: only writers of one shard.
///
/// # Safety
///
/// The map's soundness rests on it: while a [`ShardLock::Guard`] lives, no other guard of the
/// same lock does (mutual exclusion), and the value it lends is the one [`ShardLock::new`] was
/// given, with every write under an earlier guard happening before the next guard is handed out.
/// For `T: Send`, the lock must also be safe to move, share and drop across threads, as the
/// map's `Send` and `Sync` implementations rely on this for the lock's own state.
pub unsafe trait ShardLock {
    /// A lock holding a `T`.
    type Lock<T>;
    /// Its hold: lends the value and lets the lock go when it drops.
    type Guard<'a, T: 'a>: core::ops::DerefMut<Target = T>;
    /// A lock named `name` (what a wait on it is called in the profile) holding `value`.
    fn new<T>(name: &'static str, value: T) -> Self::Lock<T>;
    /// The lock, waiting for it while another writer holds it.
    fn lock<T>(lock: &Self::Lock<T>) -> Self::Guard<'_, T>;
}

/// A bug a model test plants, to show its model catches it: through the seam
/// (`blaze_own::planted`), so a write takes `impl Planted<Plant>` and shipped code passes
/// [`NoPlant`], which folds every check to `false`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    /// No bug: the control run.
    #[cfg(all(test, blaze_check))]
    None,
    /// An entry's slot stored Relaxed: a reader that loads it is not ordered after the
    /// entry's bytes.
    RelaxedPublish,
    /// A replaced entry freed at once, not retired: a reader in it reads freed bytes.
    FreeAtOnce,
}

impl Plants for Plant {}

/// The published pointer keeps the allocation's provenance and addresses its first field.
/// A clone may own a different pool. Keep the exact allocator in the unpublished tail
/// until ownership returns to the box. A zero-sized allocator needs no extra bytes.
#[repr(C)]
struct Allocation<T, A> {
    value: T,
    owner: MaybeUninit<A>,
}

impl<T, A: Allocator> Allocation<T, A> {
    fn boxed(value: T, alloc: A) -> Box<Self, A> {
        Box::new_in(Self { value, owner: MaybeUninit::uninit() }, alloc)
    }

    fn into_raw(boxed: Box<Self, A>) -> *mut T {
        let (raw, owner) = Box::into_raw_with_allocator(boxed);
        // SAFETY: the fresh box is exclusive and aligned for Self, including its owner field.
        unsafe { ptr::addr_of_mut!((*raw).owner).write(MaybeUninit::new(owner)) };
        raw.cast()
    }

    /// SAFETY: take ownership exactly once from `into_raw` with the original T and A.
    /// Readers may still borrow T, so defer dropping the box until their grace passes.
    unsafe fn reclaim(value: *mut T) -> Box<Self, A> {
        let raw = value.cast::<Self>();
        // SAFETY: repr(C) places value at offset zero. Read only the initialized tail,
        // never forming a mutable reference over a reader's T. MaybeUninit skips its drop.
        let owner = unsafe { ptr::addr_of!((*raw).owner).read().assume_init() };
        // SAFETY: the original pointer, layout and allocator, now reunited.
        unsafe { Box::from_raw_in(raw, owner) }
    }
}

/// One key and its value, boxed once and never moved, with the key's hash.
struct Entry<K, V> {
    hash: u64,
    key: K,
    value: V,
}

impl<K, V> Drop for Entry<K, V> {
    fn drop(&mut self) {
        sync::freed(self);
    }
}

/// A shard's slots: a power of two of them, each empty (null), an entry, or a tombstone. In the
/// map's allocator, as its entries are.
struct Table<K, V, A: Allocator> {
    mask: usize,
    slots: Box<[AtomicPtr<Entry<K, V>>], A>,
}

/// What a removed entry's slot holds: never dereferenced, never an allocation's address.
fn tombstone<K, V>() -> *mut Entry<K, V> {
    ptr::null_mut::<u8>().wrapping_add(1).cast()
}

/// A slot that holds an entry.
fn live<K, V>(at: *mut Entry<K, V>) -> bool {
    !at.is_null() && at != tombstone()
}

/// Build the two fixed-size arrays directly in their final allocations.
/// A shard lock constructor can unwind after earlier shards were initialized.
fn boxed_array<T, A: Allocator>(len: usize, allocator: A, mut make: impl FnMut() -> T) -> Box<[T], A> {
    let erased = Erased::new(&allocator);
    let handle = erased.handle();
    let (ptr, count, _) = with alloc = handle {
        let mut values = crate::DropGuard::new(Vec::<T>::with_capacity(len), |values| values.drop_with(handle));
        for _ in 0..len {
            values.push(make());
        }
        crate::DropGuard::dismiss(values).into_raw_parts()
    };
    // SAFETY: with_capacity reserves exactly len slots, all initialized above.
    // The box takes that allocation and the very allocator Erased borrowed.
    unsafe { Box::from_raw_in(ptr::slice_from_raw_parts_mut(ptr.as_ptr(), count), allocator) }
}

impl<K, V, A: Allocator> Table<K, V, A> {
    fn new(capacity: usize, alloc: A) -> Table<K, V, A> {
        debug_assert!(capacity.is_power_of_two());
        let slots = boxed_array(capacity, alloc, || AtomicPtr::new(ptr::null_mut()));
        Table { mask: capacity - 1, slots }
    }

    /// The mask is one less than the allocated length. Wrap once at the end.
    #[inline]
    fn probe(&self, hash: u64) -> impl Iterator<Item = &AtomicPtr<Entry<K, V>>> {
        let start = usize::try_from(hash & crate::word64(self.mask))
            .unwrap_or_else(|_| capacity_overflow(self.slots.len(), 1));
        let (head, tail) = self.slots.split_at(start);
        tail.iter().chain(head)
    }

    /// The entry of `key`, read with no lock.
    fn find<Q: ?Sized + Equivalent<K>>(&self, hash: u64, key: &Q) -> Option<&Entry<K, V>> {
        for cell in self.probe(hash) {
            // Acquire: the entry's bytes, written before its Release publish.
            let slot = cell.load(Ordering::Acquire);
            if slot.is_null() {
                return None;
            }
            if slot != tombstone() {
                sync::read(slot.cast_const());
                // SAFETY: a live slot points at a boxed entry, freed only once retired and its
                // grace passed, which the caller's pin (a `blaze_reclaim` task) holds back.
                let entry = unsafe { &*slot };
                if entry.hash == hash && key.equivalent(&entry.key) {
                    return Some(entry);
                }
            }
        }
        None
    }

    /// Starts loading the slot a [`Table::find`] of `hash` reads first.
    #[inline]
    fn prefetch_slot(&self, hash: u64) {
        if let Some(cell) = self.probe(hash).next() {
            blaze_swiss::prefetch(cell);
        }
    }

    /// Starts loading the entry the first slot of `hash` points at: a batch's second step,
    /// once [`Table::prefetch_slot`] brought the slot in. A hint: the pointer is not read
    /// through.
    #[inline]
    fn prefetch_entry(&self, hash: u64) {
        // Relaxed: the pointer only names a line to load; `find` loads it again, Acquire.
        let Some(cell) = self.probe(hash).next() else { return };
        let slot = cell.load(Ordering::Relaxed);
        if live(slot) {
            blaze_swiss::prefetch(slot.cast_const());
        }
    }

    /// Under the shard's lock: the slot of `key`, or else the slot an insert of it takes (the
    /// first tombstone of its run, or the empty slot that ends it), and any matching entry.
    fn place<'g, Q: ?Sized + Equivalent<K>>(
        &'g self, hash: u64, key: &Q, _task: &'g Guard,
    ) -> (&'g AtomicPtr<Entry<K, V>>, Option<&'g Entry<K, V>>) {
        let mut free = None;
        // The load limit guarantees an empty slot on every probe.
        for cell in self.probe(hash) {
            // Relaxed: under the lock, every store to this table is this thread's or ordered
            // before it by the lock.
            let slot = cell.load(Ordering::Relaxed);
            if slot.is_null() {
                return (free.unwrap_or(cell), None);
            }
            if slot == tombstone() {
                free.get_or_insert(cell);
            } else {
                // SAFETY: the writer lock orders this live slot after initialization.
                // The borrowed task prevents reclamation even after the lock is released.
                let entry = unsafe { &*slot };
                if entry.hash == hash && key.equivalent(&entry.key) {
                    return (cell, Some(entry));
                }
            }
        }
        capacity_overflow(self.slots.len(), 1)
    }
}

/// Batch stride for folding per-shard insert/remove deltas into [`Map::approx_len`]: amortizes
/// the global approximate counter 16x while bounding drift to `< SHARDS * APPROX_FLUSH`.
const APPROX_FLUSH: isize = 16;
const APPROX_FLUSH_USIZE: usize = 16;

/// 128-byte cache-line padded wrapper (rule 86) isolating hot readers, counters, and shard locks.
#[repr(align(128))]
struct Padded<T>(T);

const _: () = assert!(core::mem::align_of::<Padded<AtomicUsize>>() == 128);

/// A shard's writer state, behind its lock.
struct Writer {
    /// Slots that are not empty: entries and tombstones.
    used: usize,
    /// Unflushed insert (`+1`) / remove (`-1`) delta not yet folded into [`Map::approx_len`].
    pending_delta: isize,
    /// What writes unlinked: entries and tables, freed once no reader can hold them.
    limbo: Limbo,
    /// Latest multi-entry detachment and the extra entries beyond one per limbo item.
    /// Only the threshold matters, so cap the sum and keep it through partial collections.
    detached: Option<(Grace, usize)>,
}

/// Writer-only fields of a shard, isolated onto their own 128-byte cache line away from `table`
/// (read-mostly) and `len` (scanned by `Map::len`).
struct WriterLine<L: ShardLock> {
    /// Limbo length plus detached entry weight, read before locking to skip small scans.
    held: AtomicUsize,
    writer: L::Lock<Writer>,
}

/// One part of a table, by the top bits of the hash, with read-mostly `table`, `len`, and
/// `writer_line` separated onto distinct 128-byte cache lines so lock-free readers and `Map::len`
/// never false-share with concurrent shard writers on 128-core hosts.
#[repr(C, align(128))]
struct Shard<K, V, A: Allocator, L: ShardLock> {
    table: AtomicPtr<Table<K, V, A>>,
    len: Padded<AtomicUsize>,
    writer_line: Padded<WriterLine<L>>,
}

impl<K, V, A: Allocator, L: ShardLock> Shard<K, V, A, L> {
    fn new(name: &'static str) -> Shard<K, V, A, L> {
        Shard {
            table: AtomicPtr::new(ptr::null_mut()),
            len: Padded(AtomicUsize::new(0)),
            writer_line: Padded(WriterLine {
                held: AtomicUsize::new(0),
                writer: L::new(name, Writer { used: 0, pending_delta: 0, limbo: Limbo::new(), detached: None }),
            }),
        }
    }

    /// The current table, for a reader inside a pin: `None` before the first insert.
    fn current(&self) -> Option<&Table<K, V, A>> {
        // Acquire: the table's slots, written before its Release publish.
        let table = self.table.load(Ordering::Acquire);
        // SAFETY: a published table is freed only once retired and its grace passed, which
        // the caller's pin holds back.
        (!table.is_null()).then(|| unsafe { &*table })
    }
}

/// Folds one shard insert into `approx_len` every [`APPROX_FLUSH`] inserts.
#[inline]
fn note_insert(approx_len: &AtomicUsize, writer: &mut Writer) {
    writer.pending_delta += 1;
    if writer.pending_delta >= APPROX_FLUSH {
        approx_len.fetch_add(APPROX_FLUSH_USIZE, Ordering::Relaxed);
        writer.pending_delta -= APPROX_FLUSH;
    }
}

/// Folds one shard removal into `approx_len` every [`APPROX_FLUSH`] removals.
#[inline]
fn note_remove(approx_len: &AtomicUsize, writer: &mut Writer) {
    writer.pending_delta -= 1;
    if writer.pending_delta <= -APPROX_FLUSH {
        approx_len.fetch_sub(APPROX_FLUSH_USIZE, Ordering::Relaxed);
        writer.pending_delta += APPROX_FLUSH;
    }
}

/// Removes a cleared shard's exact previously-contributed share from `approx_len`.
#[inline]
fn note_clear(approx_len: &AtomicUsize, writer: &mut Writer, old_len: usize) {
    let delta = writer.pending_delta.unsigned_abs();
    let contributed = if writer.pending_delta >= 0 {
        old_len.saturating_sub(delta)
    } else {
        old_len.saturating_add(delta)
    };
    if contributed > 0 {
        approx_len.fetch_sub(contributed, Ordering::Relaxed);
    }
    writer.pending_delta = 0;
}

/// A table shared between threads; see the module docs. Made by [`Map::new`] from a
/// [`MapOpts`] (D126; the hasher is named as a value, D125), in the allocator the caller passes:
/// the shards, every table and
/// every entry are in it. A write retires what it unlinks into a limbo that may outlive the
/// call, so the allocator is a cloneable handle that lives as long as the program
/// (`Send + Sync + 'static` for a write): the global heap, or a region kept for the run.
pub struct Map<K, V, S, A: Allocator + Clone, L: ShardLock> {
    shards: Box<[Shard<K, V, A, L>], A>,
    small_cap: L::Lock<()>,
    approx_len: Padded<AtomicUsize>,
    hasher: S,
    alloc: A,
    _owns: PhantomData<Box<Entry<K, V>, A>>,
}

// SAFETY: keys, values, allocator and hasher can move to the dropping thread.
// ShardLock guarantees the same for both locks, which hold Send writer state or ().
unsafe impl<K: Send + Sync, V: Send + Sync, S: Send, A: Allocator + Clone + Send + Sync, L: ShardLock> Send for Map<K, V, S, A, L> {}

// SAFETY: readers borrow Sync keys, values, hasher and allocator. ShardLock serializes
// writers, atomics publish initialized entries, and pins delay their destruction.
// Retired keys, values and allocator handles are Send for cross-thread destruction.
unsafe impl<K: Send + Sync, V: Send + Sync, S: Sync, A: Allocator + Clone + Send + Sync, L: ShardLock> Sync for Map<K, V, S, A, L> {}

/// What a shared [`Map`] is made from ([`Map::new`], rule 83 options-struct): every field is
/// written at every use, the hasher too (D125):
/// `Map::new(MapOpts { name: "cas.packs", hasher: FixedState, alloc: Global, capacity: None })`.
///
/// There is no shard count: it is [`SHARDS`], a constant so that a table is laid out the same on
/// every machine, and the read path finds a key's shard by a shift of that constant; one value
/// is right everywhere, so it is not a field.
///
/// A call's named arguments: write it as a literal in the call that takes it (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct MapOpts<S, A> {
    /// What a wait on one of the shards' writer locks is called in the profile: say what the
    /// table holds (`"cas.packs"`).
    pub name: &'static str,
    /// The hasher, as a value: `FixedState` for ordinary keys, `BuildKeyHasher::default()` for
    /// keys that are hashes already, a `SipKey` for keys an outsider picks.
    pub hasher: S,
    /// The allocator the shards, every table and every entry are in: a cloneable handle that
    /// lives as long as the table (see [`Map`]).
    pub alloc: A,
    /// Entries room is made for at once: `None` makes each shard's table at its first insert;
    /// `Some(n)` makes every shard's table now with room for its even part of `n` (`n / SHARDS`
    /// rounded up, within three quarters full), so no shard grows while the keys spread evenly.
    /// A shard that gets more than its part grows as it would have.
    pub capacity: Option<usize>,
}

impl<K, V, S, A: Allocator + Clone, L: ShardLock> Map<K, V, S, A, L> {
    /// The empty table `opts` describe: the shards, and their tables if `opts.capacity` asks for
    /// room. A table of an iterator's pairs is `new`, then an insert of each through one
    /// [`Map::pin`].
    pub fn new(opts: MapOpts<S, A>) -> Map<K, V, S, A, L> {
        let map = Map {
            shards: boxed_array(SHARDS, opts.alloc.clone(), || Shard::new(opts.name)),
            small_cap: L::new(opts.name, ()),
            approx_len: Padded(AtomicUsize::new(0)),
            hasher: opts.hasher,
            alloc: opts.alloc,
            _owns: PhantomData,
        };
        let capacity = opts.capacity.unwrap_or(0);
        if capacity == 0 {
            return map;
        }
        // `room` grows a table once `(used + 1) * 4 > slots * 3`: this many slots hold the
        // shard's part with no growth.
        let part = crate::raw::groups_needed(capacity, SHARDS);
        let slots = part.checked_mul(4)
            .and_then(|n| crate::raw::groups_needed(n, 3).checked_next_power_of_two())
            .unwrap_or_else(|| capacity_overflow(0, capacity))
            .max(SMALLEST);
        for shard in &*map.shards {
            let table = Table::new(slots, map.alloc.clone());
            let table = Allocation::into_raw(Allocation::boxed(table, map.alloc.clone()));
            // Relaxed: the map is this thread's alone until it is returned; whatever shares it
            // after (a spawn, a channel, a `static`'s init) orders this store before any read.
            shard.table.store(table, Ordering::Relaxed);
        }
        map
    }
}

impl<K, V, S: Default, A: Allocator + Clone, L: ShardLock> Map<K, V, S, A, L> {
    /// An empty table on `S::default()` in `alloc`, its writer locks named `name`.
    ///
    /// D126: goes at the sweep; write `Map::new(MapOpts { name, hasher, alloc, capacity: None })`.
    pub fn new_in(name: &'static str, alloc: A) -> Map<K, V, S, A, L> {
        Map::new(MapOpts { name, hasher: S::default(), alloc, capacity: None })
    }
}

impl<K, V, S, A: Allocator + Clone, L: ShardLock> Map<K, V, S, A, L> {
    /// An empty table on `hasher` in `alloc`, its writer locks named `name`.
    ///
    /// D126: goes at the sweep; write `Map::new(MapOpts { name, hasher, alloc, capacity: None })`.
    pub fn with_hasher_in(name: &'static str, hasher: S, alloc: A) -> Map<K, V, S, A, L> {
        Map::new(MapOpts { name, hasher, alloc, capacity: None })
    }
}

impl<K, V, S, A: Allocator + Clone, L: ShardLock> Map<K, V, S, A, L> {
    /// Lends the table to this thread's task: what it reads stays valid until the pin drops.
    /// The pin may be held across a wait (`blaze_reclaim::enter`).
    pub fn pin(&self) -> Pinned<'_, K, V, S, A, L> {
        Pinned { map: self, _task: blaze_reclaim::enter() }
    }

    /// How many entries it holds: a sum of the shards' counts, each read from its own
    /// 128-byte line isolated from its writer mutex.
    pub fn len(&self) -> usize {
        self.shards.iter().map(|shard| shard.len.0.load(Ordering::Relaxed)).sum()
    }

    /// O(1) approximate entry count (1 relaxed load, updated in batches of 16 per shard so
    /// writers touch no shared counter on 15/16 ops; bounded within `SHARDS * 15` of [`Map::len`]).
    #[inline]
    pub fn approx_len(&self) -> usize {
        self.approx_len.0.load(Ordering::Relaxed)
    }

    // Map::new creates exactly SHARDS slots. Taking log2(SHARDS) high bits always fits.
    fn shard_of(&self, hash: u64) -> &Shard<K, V, A, L> {
        let at = usize::try_from(hash >> (u64::BITS - SHARDS.trailing_zeros()))
            .unwrap_or_else(|_| capacity_overflow(self.shards.len(), 1));
        self.shards.get(at).unwrap_or_else(|| capacity_overflow(self.shards.len(), 1))
    }

    /// `key`'s hash, by the one seam every table hashes at ([`KeyHash`]): a `PlainKey` on
    /// `FixedState` by its bytes, a `DigestKey` on `DigestState` its word.
    #[inline(always)]
    fn hash_of<Q: ?Sized>(&self, key: &Q) -> u64
    where
        S: KeyHash<Q>,
    {
        self.hasher.hash_for::<K>(key)
    }

    /// O(1) per-shard cap check: returns `true` when `key`'s shard already holds at least its
    /// fair share of `total_cap` rounded up, enforcing caps like `MOST_CELLS`
    /// or `MOST_LISTINGS` in 1 cache line instead of scanning all 256 shards.
    #[inline]
    pub fn shard_len_exceeds<Q: ?Sized>(&self, key: &Q, total_cap: usize) -> bool
    where
        S: KeyHash<Q>,
    {
        if total_cap == 0 {
            return true;
        }
        let shard = self.shard_of(self.hash_of(key));
        shard.len.0.load(Ordering::Relaxed) >= crate::raw::groups_needed(total_cap, SHARDS)
    }

    #[inline]
    fn shard_at_cap(&self, shard: &Shard<K, V, A, L>, total_cap: usize) -> bool {
        if total_cap == 0 {
            return true;
        }
        let shard_cap = total_cap / SHARDS;
        if shard_cap > 0 {
            shard.len.0.load(Ordering::Relaxed) >= shard_cap
        } else {
            self.len() >= total_cap
        }
    }

    /// Returns `true` when inserting `key` would exceed `total_cap`: checks `key`'s shard against
    /// `total_cap / SHARDS` in O(1) when `total_cap >= SHARDS`, checks [`Map::len`] against
    /// `total_cap` when `0 < total_cap < SHARDS`, and always returns `true` when `total_cap == 0`.
    #[inline]
    pub fn is_at_cap<Q: ?Sized>(&self, key: &Q, total_cap: usize) -> bool
    where
        S: KeyHash<Q>,
    {
        if total_cap == 0 {
            return true;
        }
        let shard = self.shard_of(self.hash_of(key));
        self.shard_at_cap(shard, total_cap)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn hasher(&self) -> &S {
        &self.hasher
    }
}

/// Advance the cursor before running user destructors. On unwind, resume at the
/// next slot or shard while the backing slice is still alive.
struct DropGuard<I: Iterator>(I);

impl<I: Iterator> DropGuard<I> {
    fn drain(&mut self) {
        for owned in &mut self.0 {
            drop(owned);
        }
    }
}

impl<I: Iterator> Drop for DropGuard<I> {
    fn drop(&mut self) {
        self.drain();
    }
}

/// A table detached without migration owns every live entry until its grace passes.
/// A migrated table never gets this wrapper because its successor owns the entries.
struct Detached<K, V, A: Allocator>(Box<Allocation<Table<K, V, A>, A>, A>);

impl<K, V, A: Allocator> Drop for Detached<K, V, A> {
    fn drop(&mut self) {
        let entries = self.0.value.slots.iter().filter_map(|slot| {
            let entry = slot.load(Ordering::Relaxed);
            if live(entry) {
                // SAFETY: no readers remain and each live entry belongs to exactly one slot.
                Some(unsafe { Allocation::<_, A>::reclaim(entry) })
            } else {
                None
            }
        });
        DropGuard(entries).drain();
    }
}

impl<K, V, S, A: Allocator + Clone, L: ShardLock> Drop for Map<K, V, S, A, L> {
    fn drop(&mut self) {
        let tables = self.shards.iter().filter_map(|shard| {
            let table = shard.table.load(Ordering::Relaxed);
            if !table.is_null() {
                // SAFETY: exclusive map access rules out pins. The current table owns its
                // live entries, and each shard's limbo separately owns past retirements.
                Some(Detached(unsafe { Allocation::reclaim(table) }))
            } else {
                None
            }
        });
        DropGuard(tables).drain();
    }
}

impl<K: fmt::Debug, V: fmt::Debug, S, A: Allocator + Clone, L: ShardLock> fmt::Debug for Map<K, V, S, A, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let pinned = self.pin();
        f.debug_map().entries(pinned.iter()).finish()
    }
}

/// A [`Map`] lent to this thread's task ([`Map::pin`]); what it lends lives as long as it does.
pub struct Pinned<'m, K, V, S, A: Allocator + Clone, L: ShardLock> {
    map: &'m Map<K, V, S, A, L>,
    _task: Guard,
}

/// A [`Pinned::try_insert`] of a key the table holds: what it holds, and the value not put.
#[derive(Debug)]
pub struct OccupiedError<'g, V> {
    pub current: &'g V,
    pub not_inserted: V,
}

/// Why [`Pinned::insert_if_under_cap`] did not insert a new entry.
#[derive(Debug)]
pub enum InsertCapped<'g, V> {
    /// The key was already held: its current value and the value not put.
    Occupied(OccupiedError<'g, V>),
    /// The table reached `total_cap` before inserting: the value not put.
    Full(V),
}

// Pinned maps and both set views report counts through their backing map.
impl<K, V, S, A: Allocator + Clone, L: ShardLock> Pinned<'_, K, V, S, A, L> {
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// O(1) approximate entry count ([`Map::approx_len`]).
    #[inline]
    pub fn approx_len(&self) -> usize {
        self.map.approx_len()
    }

    /// O(1) per-shard cap check ([`Map::shard_len_exceeds`]).
    #[inline]
    pub fn shard_len_exceeds<Q: ?Sized>(&self, key: &Q, total_cap: usize) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.shard_len_exceeds(key, total_cap)
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    /// Cap check matching [`Pinned::insert_if_under_cap`] ([`Map::is_at_cap`]).
    #[inline]
    pub fn is_at_cap<Q: ?Sized>(&self, key: &Q, total_cap: usize) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.is_at_cap(key, total_cap)
    }

    /// Every entry, shard by shard: each one present for the whole walk is met once; one
    /// inserted or removed during it may be met or not.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> + '_ {
        self.map.shards.iter().filter_map(Shard::current).flat_map(|table| {
            table.slots.iter().filter_map(|slot| {
                let entry = slot.load(Ordering::Acquire);
                if !live(entry) {
                    return None;
                }
                sync::read(entry.cast_const());
                // SAFETY: Acquire observes a published, initialized entry after the sentinel
                // checks. The iterator borrows the pin that prevents reclamation.
                let entry = unsafe { &*entry };
                Some((&entry.key, &entry.value))
            })
        })
    }

    /// The keys, as [`Pinned::iter`].
    pub fn keys(&self) -> impl Iterator<Item = &K> + '_ {
        self.iter().map(|(key, _)| key)
    }

    fn entry<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&Entry<K, V>>
    where
        S: KeyHash<Q>,
    {
        let hash = self.map.hash_of(key);
        self.map.shard_of(hash).current()?.find(hash, key)
    }

    /// The value of `key`, read with no lock.
    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        self.entry(key).map(|entry| &entry.value)
    }

    /// Starts loading the slot a [`Pinned::get`] of `key` reads first, for a caller that
    /// interleaves its own lookups. A hint: it reads no entry.
    pub fn prefetch<Q: ?Sized>(&self, key: &Q)
    where
        S: KeyHash<Q>,
    {
        let hash = self.map.hash_of(key);
        if let Some(table) = self.map.shard_of(hash).current() {
            table.prefetch_slot(hash);
        }
    }

    /// Prefetch slots, then entries, then probe in input order. Each pass
    /// replays a slice iterator over the same keys.
    fn each_entry<'s, 'k, Q: ?Sized + Equivalent<K> + 'k, const CHUNK: usize, T: 's>(
        &'s self,
        mut keys: impl ExactSizeIterator<Item = &'k Q> + Clone,
        out: &mut [Option<&'s T>],
        project: impl Fn(&'s Entry<K, V>) -> &'s T,
    ) where
        S: KeyHash<Q>,
    {
        let mut answers = out.iter_mut();
        while keys.len() != 0 {
            let mut probes = [(0u64, None); CHUNK];
            for (probe, key) in probes.iter_mut().zip(keys.clone()) {
                let hash = self.map.hash_of(key);
                let table = self.map.shard_of(hash).current();
                *probe = (hash, table);
                if let Some(table) = table {
                    table.prefetch_slot(hash);
                }
            }
            for &(hash, table) in probes.iter().take(keys.len()) {
                if let Some(table) = table {
                    table.prefetch_entry(hash);
                }
            }
            for (((hash, table), key), slot) in probes.into_iter().zip(keys.by_ref()).zip(answers.by_ref()) {
                *slot = table.and_then(|table| table.find(hash, key)).map(&project);
            }
        }
    }

    /// [`Pinned::get`] of each of `keys`, as one batch ([`Pinned::each_entry`]'s prefetching);
    /// duplicates and absent keys are answered as `get` answers them.
    pub fn get_many<Q: ?Sized + Equivalent<K>, const N: usize>(
        &self,
        keys: [&Q; N],
    ) -> [Option<&V>; N]
    where
        S: KeyHash<Q>,
    {
        let mut out = [None; N];
        self.each_entry::<Q, N, _>(keys.iter().copied(), &mut out, |entry| &entry.value);
        out
    }

    /// [`Pinned::get_many`] of a slice, [`SHARED_BATCH`] keys a batch: `out[at]` is the
    /// value of `keys[at]`. Panics unless `out` is as long as `keys`.
    pub fn get_many_into<'a, Q: Equivalent<K>>(
        &'a self,
        keys: &[Q],
        out: &mut [Option<&'a V>],
    ) where
        S: KeyHash<Q>,
    {
        assert_eq!(keys.len(), out.len(), "Pinned::get_many_into: one answer per key");
        self.each_entry::<Q, SHARED_BATCH, _>(keys.iter(), out, |entry| &entry.value);
    }

    /// The key and value of `key`, read with no lock.
    pub fn get_key_value<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<(&K, &V)>
    where
        S: KeyHash<Q>,
    {
        self.entry(key).map(|entry| (&entry.key, &entry.value))
    }

    pub fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.entry(key).is_some()
    }
}

/// What a write does to the slot of a key the table holds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Held {
    /// Leaves it: the write's value is handed back.
    Keep,
    /// Replaces it, retiring the old entry.
    Replace,
}

/// What [`Pinned::write`] did.
enum Wrote<'g, K, V, F = core::convert::Infallible> {
    /// The new entry and any replaced entry, still readable in this pin.
    Published(&'g Entry<K, V>, Option<&'g Entry<K, V>>),
    /// The key was held and kept: its entry, and the value not put.
    Kept(&'g Entry<K, V>, V),
    /// Only capped writes can supply the witness F.
    Full(F, V),
}

impl<K: Eq + Send + Sync + 'static, V: Send + Sync + 'static, S: KeyHash<K>, A: Allocator + Clone + Send + Sync + 'static, L: ShardLock>
    Pinned<'_, K, V, S, A, L>
{
    /// Puts `value` for `key`; the value it replaced, readable while this pin lives.
    pub fn insert(&self, key: K, value: V) -> Option<&V> {
        match self.write(key, value, Held::Replace, NoPlant) {
            Wrote::Published(_, old) => old.map(|entry| &entry.value),
            Wrote::Kept(..) => None,
            Wrote::Full(never, _) => match never {},
        }
    }

    /// Puts `value` for `key` unless it is held; else what is held, and `value` back.
    pub fn try_insert(&self, key: K, value: V) -> Result<&V, OccupiedError<'_, V>> {
        match self.write(key, value, Held::Keep, NoPlant) {
            Wrote::Published(entry, _) => Ok(&entry.value),
            Wrote::Kept(entry, not_inserted) => Err(OccupiedError { current: &entry.value, not_inserted }),
            Wrote::Full(never, _) => match never {},
        }
    }

    /// Puts `value` for `key` unless `key` is already held or the table is at `total_cap`.
    ///
    /// When `total_cap >= SHARDS`, each shard enforces `total_cap / SHARDS` atomically under
    /// its own writer lock in O(1) (zero cross-shard contention), bounding total entries to
    /// `<= total_cap`. When `0 < total_cap < SHARDS`, serializes the length check and insert
    /// across shards for writers using the small cap.
    /// Existing keys always return [`InsertCapped::Occupied`], even at cap.
    pub fn insert_if_under_cap(&self, key: K, value: V, total_cap: usize) -> Result<&V, InsertCapped<'_, V>> {
        let hash = self.map.hash_of::<K>(&key);
        let shard = self.map.shard_of(hash);
        if let Some(entry) = shard.current().and_then(|table| table.find(hash, &key)) {
            return Err(InsertCapped::Occupied(OccupiedError {
                current: &entry.value,
                not_inserted: value,
            }));
        }
        // A competing insert of this key may fill the last place after the
        // miss. Only report Full after checking for that key under the lock.
        match self.write_hashed(hash, key, value, Held::Keep, Some((total_cap, ())), NoPlant) {
            Wrote::Published(entry, _) => Ok(&entry.value),
            Wrote::Kept(entry, not_inserted) => {
                Err(InsertCapped::Occupied(OccupiedError { current: &entry.value, not_inserted }))
            }
            Wrote::Full((), not_inserted) => Err(InsertCapped::Full(not_inserted)),
        }
    }

    /// The value of `key`, or else `value`, put now. Of two threads that put one key at once,
    /// both get the first's.
    pub fn get_or_insert(&self, key: K, value: V) -> &V {
        if let Some(held) = self.get(&key) {
            return held;
        }
        match self.try_insert(key, value) {
            Ok(put) => put,
            Err(occupied) => occupied.current,
        }
    }

    /// The value of `key`, or else the value of the entry `make(key)` builds, put now: the
    /// owned key and the value are made only on a miss, and `key` is hashed once. `make` runs
    /// outside the shard's lock; what it built is dropped if another thread put the key
    /// first, and both get the first's. `make` must return a key equal to `key` (checked in
    /// debug builds). A miss probes twice, without and then under the lock: another writer
    /// may have put the key between. Never allocates on a hit.
    pub fn get_or_insert_with<Q: ?Sized + Equivalent<K>>(
        &self,
        key: &Q,
        make: impl FnOnce(&Q) -> (K, V),
    ) -> &V
    where
        S: KeyHash<Q>,
    {
        let hash = self.map.hash_of(key);
        if let Some(entry) = self.map.shard_of(hash).current().and_then(|table| table.find(hash, key)) {
            return &entry.value;
        }
        let (owned, value) = make(key);
        debug_assert!(
            key.equivalent(&owned) && self.map.hash_of::<K>(&owned) == hash,
            "get_or_insert_with: `make` built a key that is not equal to the one asked"
        );
        match self.write_hashed(hash, owned, value, Held::Keep, None::<(usize, core::convert::Infallible)>, NoPlant) {
            Wrote::Published(entry, _) | Wrote::Kept(entry, _) => &entry.value,
            Wrote::Full(never, _) => match never {},
        }
    }

    /// Takes `key` out; its value, readable while this pin lives.
    pub fn remove<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        match self.remove_where(key, |_, _| Ok::<_, core::convert::Infallible>(())) {
            Ok(taken) => taken.map(|(_, value)| value),
            Err(never) => match never {},
        }
    }

    /// Takes `key` out if `should(key, value)`: `Ok` with what was taken (or `None` when the
    /// key is not held), `Err` with what stays.
    pub fn remove_if<Q: ?Sized + Equivalent<K>>(
        &self,
        key: &Q,
        should: impl FnOnce(&K, &V) -> bool,
    ) -> Result<Option<(&K, &V)>, (&K, &V)>
    where
        S: KeyHash<Q>,
    {
        self.remove_where(key, |k, v| should(k, v).then_some(()).ok_or((k, v)))
    }

    /// Keeps only the entries `keep` says to, shard by shard under each one's lock.
    pub fn retain(&self, mut keep: impl FnMut(&K, &V) -> bool) {
        for shard in &*self.map.shards {
            let horizon = self.horizon(shard);
            let passed = {
                let mut writer = lock(shard);
                if let Some(table) = shard.current() {
                    for slot in &*table.slots {
                        let entry = slot.load(Ordering::Relaxed);
                        if !live(entry) {
                            continue;
                        }
                        // SAFETY: a live slot of the current table, under the lock.
                        let held = unsafe { &*entry };
                        if !keep(&held.key, &held.value) {
                            retire_entry(shard, &mut writer, || {
                                slot.store(tombstone(), Ordering::Release);
                                entry
                            }, NoPlant);
                            shard.len.0.fetch_sub(1, Ordering::Relaxed);
                            note_remove(&self.map.approx_len.0, &mut writer);
                        }
                    }
                }
                horizon.map(|horizon| collect(shard, &mut writer, horizon))
            };
            drop(passed);
        }
    }

    /// Detaches each shard as a unit. Existing pins keep the detached entries alive.
    /// Earlier retirements that passed their grace are dropped outside the writer lock.
    pub fn clear(&self) {
        let horizon = Horizon::now();
        for shard in &*self.map.shards {
            let passed = {
                let mut writer = lock(shard);
                if !shard.table.load(Ordering::Relaxed).is_null() {
                    let grace = writer.limbo.retire_with(|| {
                        let table = shard.table.swap(ptr::null_mut(), Ordering::AcqRel);
                        // SAFETY: the lock keeps the table live and non-null until
                        // this swap. Retire its slots and entries together.
                        Detached(unsafe { Allocation::<_, A>::reclaim(table) })
                    });
                    let old_len = shard.len.0.swap(0, Ordering::Relaxed);
                    note_clear(&self.map.approx_len.0, &mut writer, old_len);
                    writer.used = 0;
                    if old_len > 1 {
                        let extra = writer.detached.map_or(0, |(last, weight)| {
                            if horizon.passed(last) { 0 } else { weight }
                        });
                        writer.detached = Some((grace, extra.saturating_add(old_len - 1).min(COLLECT_AT)));
                    }
                }
                collect(shard, &mut writer, horizon)
            };
            drop(passed);
        }
    }

    /// The scan of every thread's epoch slot, taken before the lock (`blaze_reclaim::scans`),
    /// when the shard holds enough retired values to free.
    fn horizon(&self, shard: &Shard<K, V, A, L>) -> Option<Horizon> {
        (shard.writer_line.0.held.load(Ordering::Relaxed) >= COLLECT_AT).then(Horizon::now)
    }

    fn remove_where<'g, Q: ?Sized + Equivalent<K>, E>(
        &'g self,
        key: &Q,
        should: impl FnOnce(&'g K, &'g V) -> Result<(), E>,
    ) -> Result<Option<(&'g K, &'g V)>, E>
    where
        S: KeyHash<Q>,
    {
        let hash = self.map.hash_of(key);
        let shard = self.map.shard_of(hash);
        if shard.current().and_then(|table| table.find(hash, key)).is_none() {
            return Ok(None);
        }
        let horizon = self.horizon(shard);
        let (taken, passed) = {
            let mut writer = lock(shard);
            let taken = shard.current().and_then(|table| {
                let (cell, held) = table.place(hash, key, &self._task);
                held.map(|entry| (cell, entry))
            });
            let taken = match taken {
                None => Ok(None),
                Some((cell, held)) => {
                    should(&held.key, &held.value).map(|()| {
                        // Keep the allocation pointer for retirement, including its owner tail.
                        retire_entry(shard, &mut writer, || {
                            let entry = cell.load(Ordering::Relaxed);
                            cell.store(tombstone(), Ordering::Release);
                            entry
                        }, NoPlant);
                        shard.len.0.fetch_sub(1, Ordering::Relaxed);
                        note_remove(&self.map.approx_len.0, &mut writer);
                        Some((&held.key, &held.value))
                    })
                }
            };
            (taken, horizon.map(|horizon| collect(shard, &mut writer, horizon)))
        };
        drop(passed);
        taken
    }

    /// Puts `key` and `value` under the shard's lock, doing `held` to a slot that holds the key.
    fn write(&self, key: K, value: V, held: Held, plant: impl Planted<Plant>) -> Wrote<'_, K, V> {
        let hash = self.map.hash_of::<K>(&key);
        self.write_hashed(hash, key, value, held, None, plant)
    }

    /// [`Pinned::write`] of a key whose hash the caller has: `hash` is `key`'s.
    fn write_hashed<F: Copy>(
        &self,
        hash: u64,
        key: K,
        value: V,
        held: Held,
        cap: Option<(usize, F)>,
        plant: impl Planted<Plant>,
    ) -> Wrote<'_, K, V, F> {
        let shard = self.map.shard_of(hash);
        let horizon = self.horizon(shard);
        let (wrote, passed) = {
            let mut writer = lock(shard);
            let full = cap.filter(|&(limit, _)| {
                if limit == 0 || limit >= SHARDS {
                    return self.map.shard_at_cap(shard, limit);
                }
                // Without this lock the scan can count both a removed entry and
                // its later replacement on another shard, falsely reporting Full.
                // Release before calling key equality, then recheck at publication.
                let _guard = L::lock(&self.map.small_cap);
                self.map.len() >= limit
            });
            let wrote = if let Some((_, witness)) = full {
                let existing = if held == Held::Keep {
                    shard.current().and_then(|table| table.place(hash, &key, &self._task).1)
                } else {
                    None
                };
                if let Some(entry) = existing {
                    Wrote::Kept(entry, value)
                } else {
                    Wrote::Full(witness, value)
                }
            } else {
                let (cell, existing) = match shard.current() {
                    Some(table) => {
                        let (cell, existing) = table.place(hash, &key, &self._task);
                        let capacity = table.slots.len();
                        let fits = existing.is_some() || writer.used < capacity - capacity / 4;
                        (fits.then_some(cell), existing)
                    }
                    None => (None, None),
                };
                if let (Some(entry), Held::Keep) = (existing, held) {
                    Wrote::Kept(entry, value)
                } else {
                    // Different shards could both observe the last free place. Take
                    // this lock after probing, and hold it through the length increment.
                    let _small_cap = if let Some((limit, witness)) = cap.filter(|&(limit, _)| limit < SHARDS) {
                        let guard = L::lock(&self.map.small_cap);
                        if self.map.len() >= limit {
                            return Wrote::Full(witness, value);
                        }
                        Some(guard)
                    } else {
                        None
                    };
                    // An entry refusal leaves the old table in place. A table refusal
                    // drops the unpublished entry with its own allocator.
                    let fresh = Allocation::boxed(Entry { hash, key, value }, self.map.alloc.clone());
                    sync::wrote(&fresh.value);
                    let publish = if plant.has(Plant::RelaxedPublish) { Ordering::Relaxed } else { Ordering::Release };
                    let cell = cell.unwrap_or_else(|| room(shard, &mut writer, &self.map.alloc, hash));
                    let swap = || cell.swap(Allocation::into_raw(fresh), publish);
                    // The same writer lock covers the probe and the swap.
                    if existing.is_some() {
                        retire_entry(shard, &mut writer, swap, plant);
                    } else {
                        let old = swap();
                        if old.is_null() {
                            writer.used += 1;
                        }
                        shard.len.0.fetch_add(1, Ordering::Relaxed);
                        note_insert(&self.map.approx_len.0, &mut writer);
                    }
                    let fresh = cell.load(Ordering::Relaxed);
                    // SAFETY: this writer still holds the lock, so the slot is the
                    // entry just published. The pin protects it after unlock.
                    Wrote::Published(unsafe { &*fresh }, existing)
                }
            };
            (wrote, horizon.map(|horizon| collect(shard, &mut writer, horizon)))
        };
        drop(passed);
        wrote
    }

    /// [`Pinned::insert`] with a planted bug, for the model tests.
    #[cfg(test)]
    pub(crate) fn insert_planted(&self, key: K, value: V, plant: impl Planted<Plant>) -> Option<&V> {
        match self.write(key, value, Held::Replace, plant) {
            Wrote::Published(_, old) => old.map(|entry| &entry.value),
            Wrote::Kept(..) => None,
            Wrote::Full(never, _) => match never {},
        }
    }
}

/// Takes `shard`'s writers' lock. A lock a panicking writer left is whole as it was left (a
/// writer changes a slot with one store, after anything that can panic), so a family that
/// poisons takes a poisoned lock as it is.
fn lock<K, V, A: Allocator, L: ShardLock>(shard: &Shard<K, V, A, L>) -> L::Guard<'_, Writer> {
    L::lock(&shard.writer_line.0.writer)
}

/// Under the lock: rebuild for an absent key and return its empty slot.
fn room<'s, K: Send + Sync + 'static, V: Send + Sync + 'static, A: Allocator + Clone + Send + Sync + 'static, L: ShardLock>(
    shard: &'s Shard<K, V, A, L>,
    writer: &mut Writer,
    alloc: &A,
    incoming: u64,
) -> &'s AtomicPtr<Entry<K, V>> {
    let current = shard.table.load(Ordering::Relaxed);
    // SAFETY: the current table, under the lock: only this writer can retire it.
    let table = (!current.is_null()).then(|| unsafe { &*current });
    let len = shard.len.0.load(Ordering::Relaxed);
    let slots = len.checked_add(1)
        .and_then(|n| n.checked_mul(2))
        .and_then(usize::checked_next_power_of_two)
        .unwrap_or_else(|| capacity_overflow(len, 1))
        .max(SMALLEST);
    let grown = Table::new(slots, alloc.clone());
    if let Some(table) = table {
        for slot in &*table.slots {
            let entry = slot.load(Ordering::Relaxed);
            if live(entry) {
                // SAFETY: a live slot of the current table, under the lock.
                let hash = unsafe { &*entry }.hash;
                let Some(cell) = grown.probe(hash).find(|cell| cell.load(Ordering::Relaxed).is_null()) else {
                    capacity_overflow(len, 1)
                };
                // Relaxed: the table is unpublished; its Release publish below orders these.
                cell.store(entry, Ordering::Relaxed);
            }
        }
    }
    let grown = Allocation::boxed(grown, alloc.clone());
    let used = &mut writer.used;
    let publish = || {
        // Release orders slot initialization before readers. Keep counting the
        // old tombstones until even the retirement storage has been allocated.
        shard.table.store(Allocation::into_raw(grown), Ordering::Release);
        *used = len;
    };
    if current.is_null() {
        publish();
    } else {
        writer.limbo.retire_with(|| {
            publish();
            // SAFETY: this writer just unlinked the table. Only the slots retire,
            // since the new table owns their entries.
            unsafe { Allocation::<_, A>::reclaim(current) }
        });
        shard.writer_line.0.held.fetch_add(1, Ordering::Relaxed);
    }
    let table = shard.current().unwrap_or_else(|| capacity_overflow(len, 1));
    table.probe(incoming)
        .find(|cell| cell.load(Ordering::Relaxed).is_null())
        .unwrap_or_else(|| capacity_overflow(len, 1))
}

/// Under the lock, reserve retirement storage before unlinking a live entry.
fn retire_entry<K: Send + Sync + 'static, V: Send + Sync + 'static, A: Allocator + Clone + Send + Sync + 'static, L: ShardLock>(
    shard: &Shard<K, V, A, L>,
    writer: &mut Writer,
    unlink: impl FnOnce() -> *mut Entry<K, V>,
    plant: impl Planted<Plant>,
) {
    let take = || {
        let entry = unlink();
        // SAFETY: this writer alone removed the live allocation from its slot.
        unsafe { Allocation::<_, A>::reclaim(entry) }
    };
    // The planted bug frees the entry at once as far as the model can tell (its bytes marked
    // freed), and leaks the box, so the test reads no memory that is really freed.
    if plant.has(Plant::FreeAtOnce) {
        let entry = take();
        sync::freed(&entry.value);
        core::mem::forget(entry);
        return;
    }
    writer.limbo.retire_with(take);
    shard.writer_line.0.held.fetch_add(1, Ordering::Relaxed);
}

/// Under the lock: what passed its grace by `horizon`, taken out to be dropped once the lock is
/// let go.
fn collect<K, V, A: Allocator, L: ShardLock>(shard: &Shard<K, V, A, L>, writer: &mut Writer, horizon: Horizon) -> blaze_reclaim::Passed {
    let passed = writer.limbo.collect_passed(horizon);
    // A pinned clear cannot collect its own table. Keep charging its entries so
    // the next writer retries even when the table is the only limbo item.
    writer.detached = writer.detached.filter(|(grace, _)| !horizon.passed(*grace));
    let extra = writer.detached.map_or(0, |(_, weight)| weight);
    shard.writer_line.0.held.store(writer.limbo.len() + extra, Ordering::Relaxed);
    passed
}

/// A set shared between threads: a [`Map`] to `()`.
pub struct Set<K, S, A: Allocator + Clone, L: ShardLock>(Map<K, (), S, A, L>);

/// What a shared [`Set`] is made from ([`Set::new`]), as [`MapOpts`] for a map:
/// `Set::new(SetOpts { name: "names.seen", hasher: FixedState, alloc: Global, capacity: None })`.
///
/// A call's named arguments: write it as a literal in the call that takes it (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct SetOpts<S, A> {
    /// What a wait on one of the shards' writer locks is called: say what the set holds.
    pub name: &'static str,
    /// The hasher, as a value (D125).
    pub hasher: S,
    /// The allocator, as [`MapOpts::alloc`].
    pub alloc: A,
    /// Keys room is made for at once, as [`MapOpts::capacity`].
    pub capacity: Option<usize>,
}

impl<K, S, A: Allocator + Clone, L: ShardLock> Set<K, S, A, L> {
    /// The empty set `opts` describe, as [`Map::new`].
    pub fn new(opts: SetOpts<S, A>) -> Set<K, S, A, L> {
        Set(Map::new(MapOpts {
            name: opts.name,
            hasher: opts.hasher,
            alloc: opts.alloc,
            capacity: opts.capacity,
        }))
    }
}

impl<K, S: Default, A: Allocator + Clone, L: ShardLock> Set<K, S, A, L> {
    /// An empty set on `S::default()` in `alloc`, its writer locks named `name`.
    ///
    /// D126: goes at the sweep; write `Set::new(SetOpts { name, hasher, alloc, capacity: None })`.
    pub fn new_in(name: &'static str, alloc: A) -> Set<K, S, A, L> {
        Set::new(SetOpts { name, hasher: S::default(), alloc, capacity: None })
    }
}

impl<K, S, A: Allocator + Clone, L: ShardLock> Set<K, S, A, L> {
    /// An empty set on `hasher` in `alloc`, its writer locks named `name`.
    ///
    /// D126: goes at the sweep; write `Set::new(SetOpts { name, hasher, alloc, capacity: None })`.
    pub fn with_hasher_in(name: &'static str, hasher: S, alloc: A) -> Set<K, S, A, L> {
        Set::new(SetOpts { name, hasher, alloc, capacity: None })
    }

    pub fn pin(&self) -> PinnedSet<'_, K, S, A, L> {
        PinnedSet(self.0.pin())
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// O(1) approximate entry count ([`Map::approx_len`]).
    #[inline]
    pub fn approx_len(&self) -> usize {
        self.0.approx_len()
    }

    /// O(1) per-shard cap check ([`Map::shard_len_exceeds`]).
    #[inline]
    pub fn shard_len_exceeds<Q: ?Sized>(&self, key: &Q, total_cap: usize) -> bool
    where
        S: KeyHash<Q>,
    {
        self.0.shard_len_exceeds(key, total_cap)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl<K: fmt::Debug, S, A: Allocator + Clone, L: ShardLock> fmt::Debug for Set<K, S, A, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let pinned = self.pin();
        f.debug_set().entries(pinned.iter()).finish()
    }
}

/// A [`Set`] lent to this thread's task.
pub struct PinnedSet<'m, K, S, A: Allocator + Clone, L: ShardLock>(Pinned<'m, K, (), S, A, L>);

impl<K, S, A: Allocator + Clone, L: ShardLock> PinnedSet<'_, K, S, A, L> {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// O(1) approximate entry count ([`Map::approx_len`]).
    #[inline]
    pub fn approx_len(&self) -> usize {
        self.0.approx_len()
    }

    /// O(1) per-shard cap check ([`Map::shard_len_exceeds`]).
    #[inline]
    pub fn shard_len_exceeds<Q: ?Sized>(&self, key: &Q, total_cap: usize) -> bool
    where
        S: KeyHash<Q>,
    {
        self.0.shard_len_exceeds(key, total_cap)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = &K> + '_ {
        self.0.keys()
    }

    pub fn contains<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.0.contains_key(key)
    }

    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&K>
    where
        S: KeyHash<Q>,
    {
        self.0.get_key_value(key).map(|(key, ())| key)
    }

    /// Starts loading the slot a [`PinnedSet::get`] of `key` reads first, as
    /// [`Pinned::prefetch`].
    pub fn prefetch<Q: ?Sized>(&self, key: &Q)
    where
        S: KeyHash<Q>,
    {
        self.0.prefetch(key);
    }

    /// [`PinnedSet::get`] of each of `keys`, as [`Pinned::get_many`] batches them.
    pub fn get_many<Q: ?Sized + Equivalent<K>, const N: usize>(
        &self,
        keys: [&Q; N],
    ) -> [Option<&K>; N]
    where
        S: KeyHash<Q>,
    {
        let mut out = [None; N];
        self.0.each_entry::<Q, N, _>(keys.iter().copied(), &mut out, |entry| &entry.key);
        out
    }
}

impl<K: Eq + Send + Sync + 'static, S: KeyHash<K>, A: Allocator + Clone + Send + Sync + 'static, L: ShardLock>
    PinnedSet<'_, K, S, A, L>
{
    /// Puts `key`; whether it was not held.
    pub fn insert(&self, key: K) -> bool {
        self.0.try_insert(key, ()).is_ok()
    }

    /// Takes `key` out; whether it was held.
    pub fn remove<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.0.remove(key).is_some()
    }

    pub fn retain(&self, mut keep: impl FnMut(&K) -> bool) {
        self.0.retain(|key, ()| keep(key));
    }

    pub fn clear(&self) {
        self.0.clear();
    }
}

#[cfg(all(test, blaze_check))]
#[test]
fn model_insert_collects_a_large_detached_table_after_its_pin_ends() {
    // The model isolates the epoch domain from concurrent tests.
    blaze_check::model(|| {
        let map: crate::SharedByHash<u64, u64, std::alloc::Global, tests::TestLock> = Map::new(MapOpts {
            name: "test.clear_then_insert",
            hasher: crate::BuildKeyHasher::default(),
            alloc: std::alloc::Global,
            capacity: None,
        });
        let shard = map.shard_of(0);
        {
            let pin = map.pin();
            // The high bits of these prehashed keys all select shard zero.
            for key in 0..crate::word64(COLLECT_AT) {
                pin.insert(key, key);
            }
            pin.clear();
            pin.insert(0, 0);
            assert!(lock(shard).limbo.len() < COLLECT_AT);
            assert!(pin.horizon(shard).is_some());
        }
        map.pin().insert(1, 1);
        assert!(lock(shard).limbo.is_empty());
    });
}

#[cfg(all(test, not(blaze_check)))]
mod cap_tests {
    use core::ptr::addr_of;

    use blaze_own::SharedAlloc;

    use super::{APPROX_FLUSH_USIZE, InsertCapped, Map, MapOpts, SHARDS, Set, SetOpts, Shard, tests::TestLock};
    use crate::FixedState;

    #[test]
    fn shard_isolates_table_len_and_writer_on_distinct_128b_lines() {
        type S = Shard<u64, u64, SharedAlloc<'static>, TestLock>;
        assert_eq!(align_of::<S>(), 128);
        let shard = S::new("test.shard_layout");
        let base = addr_of!(shard).addr();
        let len = addr_of!(shard.len).addr() - base;
        let writer = addr_of!(shard.writer_line).addr() - base;
        assert!(len >= 128, "len must be padded away from table");
        assert!(writer >= len + 128, "writer must be padded away from len");
        assert_eq!(len % 128, 0);
        assert_eq!(writer % 128, 0);
    }

    #[test]
    fn fast_cap_check_and_approx_len_track_inserts_removes_retain_and_clear() {
        let alloc = blaze_own::testing::heap().shared();
        let map: Map<u64, u64, FixedState, SharedAlloc<'static>, TestLock> = Map::new(MapOpts {
            name: "test.fast_cap",
            hasher: FixedState,
            alloc,
            capacity: None,
        });
        let set: Set<u64, FixedState, SharedAlloc<'static>, TestLock> = Set::new(SetOpts {
            name: "test.fast_cap_set",
            hasher: FixedState,
            alloc,
            capacity: None,
        });
        let pin = map.pin();
        let set_pin = set.pin();

        assert!(pin.shard_len_exceeds(&0u64, 0));
        assert!(!pin.shard_len_exceeds(&0u64, 1024));
        assert_eq!(pin.approx_len(), 0);

        const TOTAL: u64 = 16_384;
        for k in 0..TOTAL {
            pin.insert(k, k * 3);
            set_pin.insert(k);
        }
        assert_eq!(pin.len(), usize::try_from(TOTAL).unwrap_or(0));
        assert_eq!(set_pin.len(), usize::try_from(TOTAL).unwrap_or(0));

        let max_drift = SHARDS * APPROX_FLUSH_USIZE;
        let approx = pin.approx_len();
        assert!(
            approx.abs_diff(pin.len()) <= max_drift,
            "approx_len {approx} drifted from exact {} past {max_drift}",
            pin.len()
        );
        assert!(
            set_pin.approx_len().abs_diff(set_pin.len()) <= max_drift,
            "set approx_len drifted past {max_drift}"
        );

        // Average per shard is 16384 / 256 = 64 entries: cap 8192 (32/shard) should exceed,
        // cap 1_048_576 (4096/shard) must not exceed.
        let mut exceeded_low = 0usize;
        for k in 0..256u64 {
            if pin.shard_len_exceeds(&k, 8_192) {
                exceeded_low += 1;
            }
            assert!(!pin.shard_len_exceeds(&k, 1 << 20), "cap 1M should not exceed on 16k keys");
            assert!(!set_pin.shard_len_exceeds(&k, 1 << 20));
        }
        assert!(exceeded_low > 200, "most keys should exceed low cap 8192 (got {exceeded_low}/256)");

        // Remove half via remove(), half of rest via retain(), then clear(): approx_len never underflows.
        for k in (0..TOTAL).step_by(2) {
            pin.remove(&k);
        }
        assert!(pin.approx_len().abs_diff(pin.len()) <= max_drift);

        pin.retain(|k, _| k % 4 == 1);
        assert!(pin.approx_len().abs_diff(pin.len()) <= max_drift);

        pin.clear();
        assert_eq!(pin.len(), 0);
        assert_eq!(pin.approx_len(), 0, "clear must reset approx_len to exact 0");
    }

    #[test]
    fn insert_if_under_cap_enforces_zero_small_and_sharded_caps() {
        let alloc = blaze_own::testing::heap().shared();

        // Zero cap refuses every insert.
        let zero: Map<u64, u64, FixedState, SharedAlloc<'static>, TestLock> = Map::new(MapOpts {
            name: "test.cap_zero",
            hasher: FixedState,
            alloc,
            capacity: None,
        });
        let zero_pin = zero.pin();
        assert!(zero_pin.is_at_cap(&0u64, 0));
        assert!(matches!(zero_pin.insert_if_under_cap(1, 10, 0), Err(InsertCapped::Full(10))));
        assert!(zero_pin.is_empty());

        // Small cap (< SHARDS): exact total cap + Occupied on duplicate even when full.
        let small: Map<u64, u64, FixedState, SharedAlloc<'static>, TestLock> = Map::new(MapOpts {
            name: "test.cap_small",
            hasher: FixedState,
            alloc,
            capacity: None,
        });
        let small_pin = small.pin();
        for k in 0u64..64 {
            assert!(!small_pin.is_at_cap(&k, 64));
            let Ok(value) = small_pin.insert_if_under_cap(k, k * 2, 64) else {
                panic!("room below the cap");
            };
            assert_eq!(*value, k * 2);
        }
        assert_eq!(small_pin.len(), 64);
        assert!(small_pin.is_at_cap(&999u64, 64));
        assert!(matches!(small_pin.insert_if_under_cap(999, 77, 64), Err(InsertCapped::Full(77))));
        match small_pin.insert_if_under_cap(5, 88, 64) {
            Err(InsertCapped::Occupied(occ)) => {
                assert_eq!(*occ.current, 10);
                assert_eq!(occ.not_inserted, 88);
            }
            other => panic!("expected Occupied for existing key at cap, got {other:?}"),
        }

        // Sharded cap (>= SHARDS, 2 per shard): enforces <= 512 total across all 256 shards.
        let sharded: Map<u64, u64, FixedState, SharedAlloc<'static>, TestLock> = Map::new(MapOpts {
            name: "test.cap_sharded",
            hasher: FixedState,
            alloc,
            capacity: None,
        });
        let sharded_pin = sharded.pin();
        let mut inserted = 0usize;
        let mut full = 0usize;
        for k in 0u64..2048 {
            match sharded_pin.insert_if_under_cap(k, k, 512) {
                Ok(&v) => {
                    assert_eq!(v, k);
                    inserted += 1;
                }
                Err(InsertCapped::Full(v)) => {
                    assert_eq!(v, k);
                    full += 1;
                }
                Err(InsertCapped::Occupied(occ)) => panic!("unexpected duplicate {k}: {occ:?}"),
            }
        }
        assert!(inserted > 0 && inserted <= 512, "expected 0 < inserted <= 512, got {inserted}");
        assert!(full > 0);
        assert_eq!(sharded_pin.len(), inserted);
    }
}
