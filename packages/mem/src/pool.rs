//! Pools: a slab per type with free lists, a cache per worker in front, refilled and returned
//! 64 objects at a time (docs/plan/design/memory.md, "fixed-size objects that come and
//! go").
//!
//! A [`Pool<T>`] owns a reserved region of slots that never moves, so a slot's address and its
//! `u32` index are stable. Each worker allocates and frees through a [`Cache`] of its own: a
//! plain array of free indices, no atomic. When it runs dry it takes a batch of 64 from the
//! pool's stack of full batches (one popper at a time), and when it holds 128 it
//! returns 64 the same way. A [`Pooled`] dropped away from any cache returns its one slot to the
//! pool's stack of strays, which caches drain before carving new slots. Slots go back to the
//! pool, never to the kernel: the warm loop makes no system call and no global allocation.
//!
//! Objects readers may still hold when they are retired (under [`blaze_reclaim`] guards) go
//! to a [`Limbo`], which keeps them in their slots and returns them to the pool once their
//! grace has passed: no box per retirement and no list that grows in the warm loop.
//!
//! Cost: an allocation or free through a cache is an array push or pop and a write of the
//! value; one stack operation per 64 of them on the full stack. The batch's descriptor stays
//! with the cache that emptied it and fills its next spill; descriptors move between caches
//! four at a time.

use core::{
    fmt,
    marker::PhantomData,
    mem,
    ops::{Deref, DerefMut},
    ptr::{self, NonNull},
};

use blaze_reclaim::{Grace, Horizon};

use crate::{
    MemError, Region, Tag,
    error::fail,
    region_column::RegionColumn,
    stack::{LinkTable, Stack},
    sync::{abort, atomic::{AtomicU32, Ordering}},
    tag,
};

const BATCH_SLOTS: u32 = 64;
/// Objects moved between a cache and the pool at once.
pub const BATCH: usize = crate::index(BATCH_SLOTS);

const CACHE: usize = 2 * BATCH;

/// Empty batch descriptors a cache keeps, so moving a batch costs one operation on
/// the full stack: a refill keeps the descriptor it emptied, a spill fills one it keeps.
const STASH: usize = 8;

/// Descriptors moved between a cache's stash and the pool's empty stack at once (one
/// stack operation): half the stash, so a cache that only refills or only spills touches the
/// empty stack once per `MOVE` batches.
const MOVE: usize = STASH / 2;

/// A batch of free slot indices, one stack operation to move.
#[repr(C)]
struct Batch {
    items: [u32; BATCH],
}

/// Descriptors beyond the most full batches the slots can make, for those in flight between a
/// cache and a stack and those caches keep empty ([`STASH`] each): room for 2,048 caches of a
/// pool, 4 MB of address space, committed only as descriptors are made.
const SPARE_BATCHES: u32 = 16_384;

/// 128-byte cache-line padded wrapper isolating hot `Pool` atomics from adjacent stacks (rule 86).
#[repr(align(128))]
struct Padded<T>(T);

/// A slab of `T`s with free lists, shared by every worker; allocate through [`Pool::cache`].
pub struct Pool<T> {
    slots: Region,
    max: u32,
    carved: Padded<AtomicU32>,
    slot_links: LinkTable,
    /// Slots freed one at a time, away from any cache.
    stray: Stack,
    batches: Region,
    max_batches: u32,
    batches_carved: Padded<AtomicU32>,
    batch_links: LinkTable,
    full: Stack,
    empty: Stack,
    tag: Tag,
    _owns: PhantomData<T>,
}

// SAFETY: shared pool operations hand out disjoint slots through atomic cursors and
// release/acquire stacks. Only the owning handles expose T, with their own sharing bounds.
unsafe impl<T: Send> Sync for Pool<T> {}

impl<T> Pool<T> {
    const SIZE: usize = {
        assert!(mem::size_of::<T>() != 0, "a pool of a zero-sized type holds nothing");
        assert!(mem::align_of::<T>() <= 4096, "a pool's slots align to at most a page");
        mem::size_of::<T>()
    };

    /// Slots carved (and committed) at once: a batch, or as many as fit in 2 MiB when slots
    /// are large, so a pool of big slots commits no more than its first few objects need.
    const CARVE: usize = {
        let fit = (2 << 20) / Self::SIZE;
        if fit < 1 {
            1
        } else if fit > BATCH {
            BATCH
        } else {
            fit
        }
    };

    /// A pool of at most `max` objects for `tag`, reserving their room and committing none.
    pub fn new(max: u32, tag: Tag) -> Result<Pool<T>, MemError> {
        let max = max.min(crate::stack::NONE - 1);
        let max_batches = max / BATCH_SLOTS + SPARE_BATCHES;
        let slot_bytes = crate::index(max).checked_mul(Self::SIZE).ok_or(MemError::TooLarge {
            tag,
            what: "a pool's slot reservation",
            wanted: crate::index(max),
        })?;
        let batch_bytes =
            crate::index(max_batches).checked_mul(mem::size_of::<Batch>()).ok_or(MemError::TooLarge {
                tag,
                what: "a pool's batch reservation",
                wanted: crate::index(max_batches),
            })?;
        Ok(Pool {
            slots: Region::reserve(slot_bytes, tag)?,
            max,
            carved: Padded(AtomicU32::new(0)),
            slot_links: LinkTable::new(max, tag)?,
            stray: Stack::new(),
            batches: Region::reserve(batch_bytes, tag)?,
            max_batches,
            batches_carved: Padded(AtomicU32::new(0)),
            batch_links: LinkTable::new(max_batches, tag)?,
            full: Stack::new(),
            empty: Stack::new(),
            tag,
            _owns: PhantomData,
        })
    }

    pub fn tag(&self) -> Tag {
        self.tag
    }

    pub fn max(&self) -> u32 {
        self.max
    }

    /// Slots made so far, live or free.
    pub fn carved(&self) -> u32 {
        self.carved.0.load(Ordering::Relaxed).min(self.max)
    }

    /// A worker's cache into this pool.
    pub fn cache(&self) -> Cache<'_, T> {
        Cache { pool: self, items: [0; CACHE], len: 0, stash: [0; STASH], stashed: 0 }
    }

    /// Batch descriptors made so far.
    #[cfg(test)]
    pub(crate) fn descriptors_made(&self) -> u32 {
        self.batches_carved.0.load(Ordering::Relaxed).min(self.max_batches)
    }

    fn slot(&self, index: u32) -> NonNull<T> {
        self.slots.at(crate::index(index) * Self::SIZE).cast::<T>()
    }

    fn batch(&self, index: u32) -> NonNull<Batch> {
        self.batches.at(crate::index(index) * mem::size_of::<Batch>()).cast::<Batch>()
    }

    /// Up to `BATCH` new slots, committed, their links made; their first index and count.
    fn carve(&self) -> Result<(u32, u32), MemError> {
        let step = u32::try_from(Self::CARVE).unwrap_or_else(|_| abort());
        // SAFETY: this cursor uniquely dispenses slots in these two reservations.
        // Pool::new checked their capacities and CARVE and SIZE are positive.
        let (start, end) = unsafe {
            carve_committed(
                &self.carved.0, step, self.max, &self.slots, Self::SIZE, &self.slot_links,
            )
        }?;
        tag::allocated(self.tag, crate::index(end - start) * Self::SIZE);
        Ok((start, end - start))
    }

    /// A new batch descriptor of the caller's own, when the empty stack has none.
    fn new_descriptor(&self) -> Result<u32, MemError> {
        // SAFETY: this cursor uniquely dispenses descriptors and their links, with
        // positive step and stride and capacities checked in Pool::new.
        let (index, _) = unsafe {
            carve_committed(
                &self.batches_carved.0, 1, self.max_batches, &self.batches,
                mem::size_of::<Batch>(), &self.batch_links,
            )
        }?;
        Ok(index)
    }

    /// Returns one slot, its value already moved out or dropped.
    fn give_one(&self, index: u32) {
        self.stray.push(index, &self.slot_links);
    }
}

impl<T> Drop for Pool<T> {
    fn drop(&mut self) {
        // No safe handle can still access the slots. Forgotten handles leak their values.
    }
}

impl<T> fmt::Debug for Pool<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Pool")
            .field("tag", &self.tag)
            .field("max", &self.max)
            .field("carved", &self.carved())
            .finish()
    }
}

/// A worker's cache of free slots of a [`Pool`]. Allocating and freeing require exclusive access.
pub struct Cache<'p, T> {
    pool: &'p Pool<T>,
    items: [u32; CACHE],
    len: usize,
    /// Empty batch descriptors this cache holds: `stash[..stashed]`.
    stash: [u32; STASH],
    stashed: usize,
}

impl<'p, T> Cache<'p, T> {
    pub fn pool(&self) -> &'p Pool<T> {
        self.pool
    }

    /// Free slots it holds.
    pub fn cached(&self) -> usize {
        self.len
    }

    // A corrupt free list must stop before it can hand out an already owned slot.
    #[inline]
    fn take_slot(&mut self) -> Result<u32, MemError> {
        if self.len == 0 {
            self.refill()?;
        }
        self.len = self.len.checked_sub(1).unwrap_or_else(|| abort());
        Ok(*self.items.get(self.len).unwrap_or_else(|| abort()))
    }

    /// Places `value` in a slot of the pool.
    #[inline]
    pub fn try_alloc(&mut self, value: T) -> Result<Pooled<'p, T>, MemError> {
        let index = self.take_slot()?;
        let ptr = self.pool.slot(index);
        // SAFETY: a free slot is committed, aligned for `T`, holds no value and is held by
        // this cache alone; the `Pooled` made here becomes its one owner.
        unsafe { ptr.as_ptr().write(value) };
        Ok(Pooled { pool: self.pool, index, ptr })
    }

    /// Places `value` in a slot of the pool; stops when the pool is full.
    #[inline]
    #[track_caller]
    pub fn alloc(&mut self, value: T) -> Pooled<'p, T> {
        match self.try_alloc(value) {
            Ok(pooled) => pooled,
            Err(error) => fail(&error),
        }
    }

    /// Takes the value out and keeps its slot for the next allocation.
    #[inline]
    pub fn free(&mut self, pooled: Pooled<'p, T>) -> T {
        assert!(core::ptr::eq(pooled.pool, self.pool), "a Pooled of another pool");
        let pooled = mem::ManuallyDrop::new(pooled);
        // SAFETY: `assert!` above proved `pooled` belongs to `self.pool`; the slot holds the
        // value `pooled` owned, read out once; `pooled` is forgotten, so it neither drops the
        // value nor returns the slot.
        let value = unsafe { pooled.ptr.as_ptr().read() };
        self.keep(pooled.index);
        value
    }

    /// Drops the value and keeps its slot for the next allocation.
    #[inline]
    pub fn recycle(&mut self, pooled: Pooled<'p, T>) {
        drop(self.free(pooled));
    }

    #[inline]
    fn keep(&mut self, index: u32) {
        if self.len == CACHE {
            self.spill();
        }
        *self.items.get_mut(self.len).unwrap_or_else(|| abort()) = index;
        self.len += 1;
    }

    #[cold]
    fn refill(&mut self) -> Result<(), MemError> {
        let pool = self.pool;
        if let Some(batch) = pool.full.pop(&pool.batch_links) {
            // SAFETY: the batch was popped, so this cache holds it alone; its pusher wrote it
            // before the release push this pop synchronized with.
            let items = unsafe { pool.batch(batch).as_ref() }.items;
            self.items.get_mut(..BATCH).unwrap_or_else(|| abort()).copy_from_slice(&items);
            self.len = BATCH;
            self.stash_descriptor(batch);
            return Ok(());
        }
        for slot in self.items.iter_mut().take(BATCH) {
            match pool.stray.pop(&pool.slot_links) {
                Some(index) => {
                    *slot = index;
                    self.len += 1;
                }
                None => break,
            }
        }
        if self.len > 0 {
            return Ok(());
        }
        let (start, count) = pool.carve()?;
        for (slot, index) in self.items.iter_mut().zip(start..start + count) {
            *slot = index;
        }
        self.len = crate::index(count);
        Ok(())
    }

    /// Keeps the empty descriptor `batch`; a full stash first gives [`MOVE`] of its own back
    /// to the pool's empty stack, with one compare-and-swap.
    fn stash_descriptor(&mut self, batch: u32) {
        if self.stashed == STASH {
            let pool = self.pool;
            let tail = self.stash.get(STASH - MOVE..).unwrap_or_else(|| abort());
            pool.empty.push_all(tail, &pool.batch_links);
            self.stashed = STASH - MOVE;
        }
        *self.stash.get_mut(self.stashed).unwrap_or_else(|| abort()) = batch;
        self.stashed += 1;
    }

    /// An empty descriptor of this cache's own: from its stash, refilled with up to [`MOVE`]
    /// from the pool's empty stack in one pop, else a new one.
    fn take_descriptor(&mut self) -> Result<u32, MemError> {
        if self.stashed == 0 {
            let pool = self.pool;
            let first = self.stash.get_mut(..MOVE).unwrap_or_else(|| abort());
            self.stashed = pool.empty.pop_some(&pool.batch_links, first);
            if self.stashed == 0 {
                return pool.new_descriptor();
            }
        }
        self.stashed -= 1;
        Ok(*self.stash.get(self.stashed).unwrap_or_else(|| abort()))
    }

    #[cold]
    fn spill(&mut self) {
        let pool = self.pool;
        let descriptor = self.take_descriptor();
        let start = self.len.checked_sub(BATCH).unwrap_or_else(|| abort());
        let slots = self.items.get(start..self.len).unwrap_or_else(|| abort());
        match descriptor {
            Ok(batch) => {
                let items = slots.try_into().unwrap_or_else(|_| abort());
                // SAFETY: the descriptor is this cache's alone (popped or carved), committed
                // and aligned; the push below publishes it with a release store.
                unsafe { pool.batch(batch).as_ptr().write(Batch { items }) };
                pool.full.push(batch, &pool.batch_links);
            }
            // Every descriptor is in use: the slots still go back, one at a time.
            Err(_) => {
                for &index in slots {
                    pool.give_one(index);
                }
            }
        }
        self.len = start;
    }
}

impl<T> Drop for Cache<'_, T> {
    fn drop(&mut self) {
        while self.len >= BATCH {
            self.spill();
        }
        for &index in self.items.iter().take(self.len) {
            self.pool.give_one(index);
        }
        self.len = 0;
        let stash = self.stash.get(..self.stashed).unwrap_or_else(|| abort());
        self.pool.empty.push_all(stash, &self.pool.batch_links);
        self.stashed = 0;
    }
}

/// A `T` in a slot of a [`Pool`], owned like a `Box<T>`. Dropping it drops the value and
/// returns the slot to the pool (one compare-and-swap); [`Cache::free`] returns it to a cache
/// instead, which batches.
pub struct Pooled<'p, T> {
    pool: &'p Pool<T>,
    index: u32,
    ptr: NonNull<T>,
}

// SAFETY: moving the sole owner transfers T; T: Send also makes the borrowed pool Sync.
unsafe impl<T: Send> Send for Pooled<'_, T> {}
// SAFETY: &Pooled exposes only the index and &T, never the pool or a second owner.
unsafe impl<T: Sync> Sync for Pooled<'_, T> {}

impl<'p, T> Pooled<'p, T> {
    /// The slot's index: a `u32` ID, stable while this owns it.
    pub fn index(&self) -> u32 {
        self.index
    }

    /// The value's address, its slot kept: for a table that publishes it by pointer.
    /// [`Pooled::from_raw`] takes it back.
    pub fn into_raw(self) -> NonNull<T> {
        mem::ManuallyDrop::new(self).ptr
    }

    /// The `Pooled` [`Pooled::into_raw`] gave `ptr` for.
    ///
    /// # Safety
    ///
    /// `ptr` must be the original pointer from `into_raw` in this still-live pool, taken
    /// back once, with a valid T in the slot. The caller must prevent conflicting accesses
    /// through outstanding pointers, including on unwind and when dropping the owner.
    /// For guarded readers, unlink before retirement and keep the limbo and pool alive
    /// until those readers have finished.
    pub unsafe fn from_raw(pool: &'p Pool<T>, ptr: NonNull<T>) -> Pooled<'p, T> {
        let offset = ptr.as_ptr().addr().wrapping_sub(pool.slots.base().as_ptr().addr());
        let index = offset / Pool::<T>::SIZE;
        assert!(
            offset % Pool::<T>::SIZE == 0 && index < crate::index(pool.max),
            "a pointer into another pool"
        );
        let index = u32::try_from(index).unwrap_or_else(|_| abort());
        Pooled { pool, index, ptr }
    }

    /// Takes the value out; the slot goes back to the pool.
    pub fn into_inner(self) -> T {
        let this = mem::ManuallyDrop::new(self);
        // SAFETY: the slot holds the value this owned, read out once; `this` is forgotten.
        let value = unsafe { this.ptr.as_ptr().read() };
        this.pool.give_one(this.index);
        value
    }
}

impl<T> Deref for Pooled<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        // SAFETY: the slot holds this value for as long as `self` lives.
        unsafe { self.ptr.as_ref() }
    }
}

impl<T> DerefMut for Pooled<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: as for `deref`, and `&mut self` makes the borrow unique.
        unsafe { self.ptr.as_mut() }
    }
}

impl<T> Drop for Pooled<'_, T> {
    fn drop(&mut self) {
        let _return_slot = ReturnToPool { pool: self.pool, index: self.index };
        // SAFETY: the slot holds this value, dropped once; the slot is returned after.
        unsafe { self.ptr.as_ptr().drop_in_place() };
    }
}

impl<T: fmt::Debug> fmt::Debug for Pooled<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

/// The slot of a [`Shared`] value: the value and the count of its owners. A pool of shared
/// values is a `Pool<Counted<T>>`, and its caches make them with [`Cache::share`].
pub struct Counted<T> {
    owners: AtomicU32,
    value: T,
}

/// Owners past this abort, as `Arc` does: a count that wraps would free a value still held.
const MAX_OWNERS: u32 = u32::MAX >> 1;

impl<'p, T> Cache<'p, Counted<T>> {
    /// Places `value` in a slot of the pool with one owner.
    #[inline]
    pub fn try_share(&mut self, value: T) -> Result<Shared<'p, T>, MemError> {
        let pooled = self.try_alloc(Counted { owners: AtomicU32::new(1), value })?;
        let pooled = mem::ManuallyDrop::new(pooled);
        Ok(Shared { pool: pooled.pool, index: pooled.index, ptr: pooled.ptr })
    }

    /// Places `value` in a slot of the pool with one owner; stops when the pool is full.
    #[inline]
    #[track_caller]
    pub fn share(&mut self, value: T) -> Shared<'p, T> {
        match self.try_share(value) {
            Ok(shared) => shared,
            Err(error) => fail(&error),
        }
    }
}

impl<'p, E: Clone, const N: usize> Cache<'p, Counted<[E; N]>> {
    /// Places `head`, then clones of `fill` up to `N` elements, in a slot with one owner. Each
    /// element is written in place: the array never passes through the stack, so a slot of
    /// megabytes works, and a copy (`head` a whole array) is one pass over the slot.
    pub fn try_share_from(&mut self, head: &[E], fill: &E) -> Result<Shared<'p, [E; N]>, MemError> {
        if head.len() > N {
            return Err(MemError::TooLarge {
                tag: self.pool.tag(),
                what: "a pool slot's element count",
                wanted: head.len(),
            });
        }
        let index = self.take_slot()?;
        let ptr = self.pool.slot(index);
        let slot = ptr.as_ptr();
        // SAFETY: the cache exclusively owns this committed, aligned Counted slot. Raw
        // projections do not read the uninitialized fields. The array covers N aligned
        // elements within that slot, non-null even for an empty array or ZST elements.
        let items = unsafe {
            ptr::addr_of_mut!((*slot).owners).write(AtomicU32::new(1));
            let array = ptr::addr_of_mut!((*slot).value).cast::<mem::MaybeUninit<E>>();
            core::slice::from_raw_parts_mut(array, N)
        };
        let mut written = Written { pool: self.pool, index, items, len: 0 };
        let (prefix, tail) = written.items.split_at_mut(head.len());
        for (slot, item) in prefix.iter_mut().zip(head) {
            slot.write(item.clone());
            written.len += 1;
        }
        for slot in tail {
            slot.write(fill.clone());
            written.len += 1;
        }
        mem::forget(written);
        Ok(Shared { pool: self.pool, index, ptr })
    }

    /// As [`Cache::try_share_from`]; stops when the pool is full.
    #[inline]
    #[track_caller]
    pub fn share_from(&mut self, head: &[E], fill: &E) -> Shared<'p, [E; N]> {
        match self.try_share_from(head, fill) {
            Ok(shared) => shared,
            Err(error) => fail(&error),
        }
    }
}

/// The elements a `try_share_from` has written: dropped, and the slot returned, if a clone
/// panics.
struct Written<'p, E, T> {
    pool: &'p Pool<T>,
    index: u32,
    items: &'p mut [mem::MaybeUninit<E>],
    len: usize,
}

impl<E, T> Drop for Written<'_, E, T> {
    fn drop(&mut self) {
        let prefix = self.items.get_mut(..self.len).unwrap_or_else(|| abort());
        let items = prefix.as_mut_ptr().cast::<E>();
        // SAFETY: len counts successfully initialized elements in this exclusive slice.
        // MaybeUninit<E> has E's size and alignment, also for a zero-length prefix.
        unsafe { ptr::slice_from_raw_parts_mut(items, self.len).drop_in_place() };
        self.pool.give_one(self.index);
    }
}

/// A `T` in a slot of a [`Pool`], owned like an `Arc<T>`: [`Clone`] atomically adds an
/// owner, the last owner's drop drops the value and returns the slot, and [`Shared::make_mut`]
/// copies into a fresh slot only while the value is shared. For copy-on-write chunks that come
/// and go at a steady rate: their slots are reused, never freed to the global allocator.
pub struct Shared<'p, T> {
    pool: &'p Pool<Counted<T>>,
    index: u32,
    ptr: NonNull<Counted<T>>,
}

// SAFETY: as for `Arc`: owners on several threads read the value and the last one drops it.
unsafe impl<T: Send + Sync> Send for Shared<'_, T> {}
// SAFETY: as for `Arc`: `&Shared<T>` gives `&T` and can make another owner.
unsafe impl<T: Send + Sync> Sync for Shared<'_, T> {}

impl<'p, T> Shared<'p, T> {
    fn counted(&self) -> &Counted<T> {
        // SAFETY: the slot holds a value while any owner, such as `self`, lives.
        unsafe { self.ptr.as_ref() }
    }

    /// The slot's index: a `u32` ID, stable while any owner lives.
    pub fn index(this: &Self) -> u32 {
        this.index
    }

    /// How many owners the value has now.
    pub fn owners(this: &Self) -> u32 {
        this.counted().owners.load(Ordering::Acquire)
    }

    /// Whether both are owners of the same slot.
    pub fn ptr_eq(this: &Self, other: &Self) -> bool {
        this.ptr == other.ptr
    }

    /// The value to change in place, if `this` is its one owner.
    pub fn get_mut(this: &mut Self) -> Option<&mut T> {
        if Shared::owners(this) != 1 {
            return None;
        }
        // SAFETY: `this` is the one owner and is borrowed uniquely, so no other `Shared` of the
        // slot exists and none can be made meanwhile (only cloning `this` makes one). The
        // acquire load ordered every former owner's reads before this write.
        Some(unsafe { &mut (*this.ptr.as_ptr()).value })
    }

    /// The value to change in place: first copied into a fresh slot from `cache` while other
    /// owners share it, which then keep the old one.
    #[inline]
    #[track_caller]
    pub fn make_mut<'s>(this: &'s mut Self, cache: &mut Cache<'p, Counted<T>>) -> &'s mut T
    where
        T: Clone,
    {
        if Shared::owners(this) != 1 {
            *this = cache.share(T::clone(this));
        }
        // Failure here means even a fresh slot has conflicting owners.
        Shared::get_mut(this).unwrap_or_else(|| abort())
    }
}

impl<T> Clone for Shared<'_, T> {
    fn clone(&self) -> Self {
        // Reject before incrementing: even racing clones suspended on the abort path
        // cannot wrap the count. This owner already keeps the slot alive.
        let owners = &self.counted().owners;
        if owners.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
            if n < MAX_OWNERS { Some(n + 1) } else { None }
        }).is_err() {
            abort();
        }
        Shared { pool: self.pool, index: self.index, ptr: self.ptr }
    }
}

impl<T> Deref for Shared<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.counted().value
    }
}

impl<T> Drop for Shared<'_, T> {
    fn drop(&mut self) {
        if self.counted().owners.fetch_sub(1, Ordering::AcqRel) != 1 {
            return;
        }
        let _return_slot = ReturnToPool { pool: self.pool, index: self.index };
        // SAFETY: the count reached zero here, so this was the last owner, and the acquire half
        // ordered every other owner's reads before it: the value is dropped once, then the
        // slot returned.
        unsafe { self.ptr.as_ptr().drop_in_place() };
    }
}

impl<T: fmt::Debug> fmt::Debug for Shared<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

#[derive(Clone, Copy)]
struct Retired {
    grace: Grace,
    index: u32,
}

/// Objects of one pool that were unlinked while readers may still hold them, each kept in its
/// slot until its grace has passed (docs/plan/design/end-state.md D179: task boundaries
/// reclaim memory), then dropped and its slot returned directly to the pool. For
/// one owner (a writer of the table they were unlinked from).
///
/// Graces are held in start order, so the passed ones are a prefix and [`Limbo::collect`]
/// finds it with a binary search. Its column reserves one record per possible pool slot,
/// commits pages on demand and reuses a drained prefix in place.
pub struct Limbo<'p, T> {
    pool: &'p Pool<T>,
    held: RegionColumn<Retired>,
    /// Live entries start at head, wrapping only once the reservation fills.
    head: usize,
    len: usize,
}

impl<'p, T> Limbo<'p, T> {
    /// Reserves the column without committing pages for unused slots.
    pub fn new(pool: &'p Pool<T>) -> Result<Limbo<'p, T>, MemError> {
        let held = RegionColumn::new(crate::index(pool.max()), pool.tag())?;
        Ok(Limbo { pool, held, head: 0, len: 0 })
    }

    pub fn pool(&self) -> &'p Pool<T> {
        self.pool
    }

    /// Objects held, not yet collected.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Retires `pooled`, which the caller has unlinked (its release stores done): it is
    /// dropped once every task that may have read it has ended.
    pub fn retire(&mut self, pooled: Pooled<'p, T>) {
        self.hold(Grace::start(), pooled);
    }

    /// Retires `pooled` under a grace the caller started after unlinking it (one grace for a
    /// batch). A grace older than one held already is held as the newer one: later, never
    /// sooner.
    pub fn hold(&mut self, grace: Grace, pooled: Pooled<'p, T>) {
        // The slot may still have readers. Disarm before even the pool identity check:
        // unwinding before insertion must leak the slot rather than prematurely recycle it.
        let pooled = mem::ManuallyDrop::new(pooled);
        assert!(core::ptr::eq(pooled.pool, self.pool), "a Pooled of another pool");
        // Compact only after at least as many removals as entries moved. Once full,
        // reuse the drained prefix as a ring so collecting and retiring one object
        // repeatedly never shifts the entire live queue.
        if self.held.len() < self.held.max_len() && self.head != 0 && self.head >= self.len {
            self.held.copy_within(self.head.., 0);
            self.held.truncate(self.len);
            self.head = 0;
        }
        let grace = if self.len == 0 {
            grace
        } else {
            let last = self.held.get(self.position(self.len - 1)).unwrap_or_else(|| abort());
            grace.max(last.grace)
        };
        let at = self.position(self.len);
        let entry = Retired { grace, index: pooled.index };
        if at == self.held.len() {
            self.held.push(entry);
        } else {
            *self.held.get_mut(at).unwrap_or_else(|| abort()) = entry;
        }
        self.len += 1;
    }

    fn position(&self, offset: usize) -> usize {
        // Both fit the reservation, whose entries are larger than one byte.
        let at = self.head + offset;
        if at < self.held.max_len() { at } else { at - self.held.max_len() }
    }

    fn passed(&self, horizon: Horizon) -> usize {
        let held = self.held.as_slice();
        let tail = held.get(self.head..).unwrap_or_else(|| abort());
        let first = self.len.min(tail.len());
        let live = tail.get(..first).unwrap_or_else(|| abort());
        let count = live.partition_point(|entry| horizon.passed(entry.grace));
        if count < first {
            return count;
        }
        let wrapped = held.get(..self.len - first).unwrap_or_else(|| abort());
        first + wrapped.partition_point(|entry| horizon.passed(entry.grace))
    }

    fn pop_index(&mut self) -> u32 {
        let index = self.held.get(self.head).unwrap_or_else(|| abort()).index;
        self.head = self.position(1);
        self.len -= 1;
        index
    }

    /// Drops every object whose grace has passed and returns its slot to the pool. Returns how
    /// many it freed.
    pub fn collect(&mut self) -> usize {
        let passed = self.passed(Horizon::now());
        for _ in 0..passed {
            let index = self.pop_index();
            let _return_slot = ReturnToPool { pool: self.pool, index };
            // SAFETY: the slot holds the value its `Pooled` owned when it was retired (the
            // `Pooled` was forgotten), no reader can reach it once its grace has passed, and
            // `self.head` moved past it above so even if `T::drop` panics it is never dropped
            // twice; `_return_slot` returns the slot index on normal return and unwind alike.
            unsafe { self.pool.slot(index).as_ptr().drop_in_place() };
        }
        passed
    }

    /// Takes out up to `N` of the objects whose grace had passed by `horizon`, oldest first, for
    /// the caller to drop once it has let go of what guards this limbo ([`Passed`]). For a limbo
    /// behind a lock other threads wait on, so it does neither slow step under it: an object's
    /// drop takes as long as the object is big (a trait solver's cache of a whole crate is
    /// hundreds of megabytes of maps), and the scan of every reclaim slot that says which graces
    /// passed is the caller's, taken before it locks ([`Horizon::now`]); here it is a binary
    /// search of the held graces. [`Limbo::collect`] is for an owner no other thread waits on.
    pub fn take_passed<const N: usize>(&mut self, horizon: Horizon) -> Passed<'p, T, N> {
        let passed = self.passed(horizon).min(N);
        let mut taken = Passed { pool: self.pool, indices: [0; N], len: 0, dropped: 0 };
        for slot in taken.indices.iter_mut().take(passed) {
            *slot = self.pop_index();
            taken.len += 1;
        }
        taken
    }
}

/// Objects a [`Limbo`] let go of, each past its grace ([`Limbo::take_passed`]): each is dropped,
/// and its slot given back to the pool, when this drops.
#[must_use = "dropping it drops the objects: drop it once the limbo's lock is let go"]
pub struct Passed<'p, T, const N: usize> {
    pool: &'p Pool<T>,
    indices: [u32; N],
    len: usize,
    /// Slots before this index have already been dropped.
    dropped: usize,
}

impl<T, const N: usize> Passed<'_, T, N> {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl<T, const N: usize> Drop for Passed<'_, T, N> {
    fn drop(&mut self) {
        drain_on_drop(|| {
            while self.dropped < self.len {
                let index = *self.indices.get(self.dropped).unwrap_or_else(|| abort());
                self.dropped += 1;
                let _return_slot = ReturnToPool { pool: self.pool, index };
                // SAFETY: the limbo handed the slot over with the value retired into it, past its
                // grace (no reader can reach it), and moved its head past it, so only this drops it,
                // once (`dropped` moved first).
                unsafe { self.pool.slot(index).as_ptr().drop_in_place() };
            }
        });
    }
}

impl<T> Drop for Limbo<'_, T> {
    fn drop(&mut self) {
        // As `blaze_reclaim::Limbo`: its owner drops it only once no reader can reach what it
        // holds, so everything goes at once.
        drain_on_drop(|| {
            while !self.is_empty() {
                let index = self.pop_index();
                let _return_slot = ReturnToPool { pool: self.pool, index };
                // SAFETY: pop_index removed the sole owner before drop. Safe borrows ended
                // before retirement; from_raw requires readers to finish before limbo teardown.
                unsafe { self.pool.slot(index).as_ptr().drop_in_place() };
            }
        });
    }
}

/// Both queues advance before dropping each value. If a destructor panics, resume
/// at the next slot during unwinding so the rest of the pool's capacity is not lost.
fn drain_on_drop(mut drain: impl FnMut()) {
    struct Finish<'a, F: FnMut()>(&'a mut F);
    impl<F: FnMut()> Drop for Finish<'_, F> {
        fn drop(&mut self) {
            (self.0)();
        }
    }

    let finish = Finish(&mut drain);
    (finish.0)();
    mem::forget(finish);
}

/// Return an uncached slot even when the value's destructor unwinds.
struct ReturnToPool<'p, T> {
    pool: &'p Pool<T>,
    index: u32,
}

impl<T> Drop for ReturnToPool<'_, T> {
    fn drop(&mut self) {
        self.pool.give_one(self.index);
    }
}

/// Prepare both mappings before advancing the cursor. Failed commits leave the whole
/// range available for retry. Only the CAS winner may write the new links.
///
/// # Safety
///
/// This monotone cursor is the sole source of indices into these slots and links.
/// Both reservations hold at least `max` entries, and step and stride are positive.
pub(crate) unsafe fn carve_committed(
    cursor: &AtomicU32,
    step: u32,
    max: u32,
    slots: &Region,
    stride: usize,
    links: &LinkTable,
) -> Result<(u32, u32), MemError> {
    debug_assert!(step != 0 && crate::index(max) <= slots.reserved() / stride);
    let (start, end) = claim_prepared(
        cursor, step, max,
        |end| {
            // The entire range fits in the reservation by construction.
            slots.ensure(crate::index(end) * stride)?;
            links.ensure(end - 1)
        },
        |cur| MemError::Exhausted {
            tag: slots.tag(),
            reserved: crate::index(max) * stride,
            wanted: crate::index(cur).saturating_add(1).saturating_mul(stride),
        },
    )?;
    for index in start..end {
        // SAFETY: the CAS exclusively claimed this range after committing all its links.
        unsafe { links.init_committed(index) };
    }
    Ok((start, end))
}

#[cfg(all(test, not(blaze_check)))]
pub(crate) fn claim_range(cursor: &AtomicU32, step: u32, max: u32) -> Result<(u32, u32), u32> {
    claim_prepared(cursor, step, max, |_| Ok(()), |cur| cur)
}

fn claim_prepared<E>(
    cursor: &AtomicU32,
    step: u32,
    max: u32,
    prepare: impl Fn(u32) -> Result<(), E>,
    exhausted: impl Fn(u32) -> E,
) -> Result<(u32, u32), E> {
    let mut cur = cursor.load(Ordering::Relaxed);
    loop {
        if cur >= max {
            return Err(exhausted(cur));
        }
        let next = cur.saturating_add(step).min(max);
        prepare(next)?;
        match cursor.compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(start) => return Ok((start, next)),
            Err(actual) => cur = actual,
        }
    }
}

impl<T> fmt::Debug for Limbo<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Limbo")
            .field("tag", &self.pool.tag)
            .field("held", &self.len())
            .finish()
    }
}
