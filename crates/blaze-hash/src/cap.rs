//! Capability-threaded (`using alloc: Alloc<'_>`) zero-stored-allocator hash tables
//! (`docs/plan/design/using-alloc-unification.md`, Option A Wave 2).
//!
//! [`Map<K, V, S>`] and [`Set<T, S>`] store **zero allocator bytes** (`24 B` on 64-bit with a
//! zero-sized hasher such as [`FixedState`] or [`crate::BuildKeyHasher`], and `24 B` for
//! `Option<Self>` via `NonNull` niche optimization) and delegate 100% of SwissTable layout,
//! allocation, probing, growth, rehashing, and live-slot walking to [`crate::raw`] (Rule 30: one
//! concept, one home).
//!
//! Every allocating, growing, shrinking, or freeing method declares `using alloc: Alloc<'_>` with
//! zero ambient global heap and zero thread-local storage. Both types are `#[blaze::linear]` and
//! implement:
//! - [`DropWith<Alloc<'_>>`] (drops live entries and deallocates the backing slab),
//! - [`DropWith<Bump<'_>>`] and [`DropWith<Arena<'_>>`] (drops live entries with zero `deallocate`
//!   calls, eliding to **0 instructions** when `!needs_drop::<(K, V)>()`).

#[cfg(target_pointer_width = "64")]
use core::mem::size_of;
use core::{
    alloc::{Allocator, Layout},
    cell::UnsafeCell,
    hint,
    iter::FusedIterator,
    marker::PhantomData,
    mem,
    ptr::NonNull,
    slice,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering},
};

use blaze_own::{
    Alloc, AllocFailure, Arena, Bump, DropWith, Refused,
    cap::CompactVec,
};
use blaze_swiss::{At, Ctrl, DEAD, EMPTY, find, find_or_vacant, live_tag, vacant};

use crate::{
    DropGuard,
    Equivalent, FixedState, KeyHash,
    raw::{self, Live, SLOTS, WHAT, fail},
};

type Word = Ctrl<SLOTS>;

/// `SLOTS - 1` as `u32` (7 live/dead slots per 8-slot group).
const GROUP_LIMIT_U32: u32 = 7;

#[inline]
pub(crate) fn group_limit(groups: u32) -> Result<u32, AllocFailure> {
    groups.checked_mul(GROUP_LIMIT_U32).ok_or_else(|| AllocFailure::CapacityOverflow {
        what: "blaze_hash compact table groups",
        len: 0,
        additional: u32_usize(groups),
    })
}

/// Zero-cost lossless widening from `u32` to `usize` without an `as` cast.
#[inline(always)]
pub(crate) const fn u32_usize(v: u32) -> usize {
    #[cfg(target_pointer_width = "32")]
    { usize::from_ne_bytes(v.to_ne_bytes()) }
    #[cfg(target_pointer_width = "64")]
    {
        let [a, b, c, d] = v.to_le_bytes();
        usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
}

/// Zero-stored-allocator capability-threaded hash map of `K` to `V` hashed by `S` (`24 B` on
/// 64-bit with a zero-sized hasher such as [`FixedState`] or [`crate::BuildKeyHasher`]).
///
/// Mutating methods that may allocate or free declare `using alloc: Alloc<'_>`; tear down via
/// [`Map::free`], [`Map::drop_in_bump`], or [`DropWith`].
///
/// Invariants: `groups` is 0 (`ctrl` dangling, nothing allocated, `items == 0`,
/// `growth_left == 0`) or a power of two whose `limit` fits `u32`; `ctrl` points to a block
/// allocated via `raw::allocate::<(K, V), _>` in the active `Alloc`; a slot is initialized iff its
/// control tag is live; `items + growth_left + dead == limit(groups)`.
#[blaze::linear]
#[repr(C)]
pub struct Map<K, V, S = FixedState> {
    table: Compact<K, V, S, false>,
}

// One control block for all three owners. Keep destruction and allocation in the
// owners. FRAME selects only the frame-map simulation's planted removal fault.
#[repr(C)]
pub(crate) struct Compact<K, V, S, const FRAME: bool> {
    pub(crate) ctrl: NonNull<u64>,
    pub(crate) groups: u32,
    pub(crate) items: u32,
    pub(crate) growth_left: u32,
    pub(crate) hasher: S,
    _owns: PhantomData<(K, V)>,
}

/// Zero-stored-allocator capability-threaded hash set of `T` hashed by `S` (`24 B` on 64-bit with
/// a zero-sized hasher): a thin wrapper around [`Map<T, (), S>`].
#[blaze::linear]
pub struct Set<T, S = FixedState> {
    map: Map<T, (), S>,
}

// Compile-time layout proofs: zero stored allocator bytes and `NonNull` niche preserved.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Map<u64, u32>>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<Map<u64, u32>>>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Map<[u8; 32], u32, crate::BuildKeyHasher>>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Set<u64>>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<Set<u64>>>() == 24);

// SAFETY: ownership of the slab, its Send entries and the Send hasher transfers together.
unsafe impl<K: Send, V: Send, S: Send> Send for Map<K, V, S> {}
// SAFETY: shared access reads control words and shares only Sync keys, values and hasher.
unsafe impl<K: Sync, V: Sync, S: Sync> Sync for Map<K, V, S> {}

/// # Safety
/// `ctrl` points to a raw allocation for `groups` groups of `T`, or is dangling for zero groups.
#[inline]
pub(crate) unsafe fn slots_of<T>(ctrl: NonNull<u64>, groups: usize) -> NonNull<T> {
    if groups == 0 {
        return NonNull::dangling();
    }
    let offset = match raw::layout::<T>(groups) {
        Ok((_, offset)) => offset,
        Err(err) => fail(err),
    };
    // SAFETY: raw::layout checked the padded control span and aligned the slab for T.
    // For ZSTs the offset may point one past the allocation.
    unsafe { NonNull::new_unchecked(ctrl.cast::<u8>().as_ptr().add(offset).cast()) }
}

/// Drops all `items` live entries in `(ctrl, groups)` without freeing the slab.
///
/// # Safety
/// `ctrl` and `groups` must describe a valid `raw::allocate::<(K, V), _>` block (or `groups == 0`)
/// with exactly `items` live initialized slots; those slots must never be read or dropped again.
#[inline]
pub(crate) unsafe fn drop_live_entries<K, V>(ctrl: NonNull<u64>, groups: usize, items: usize) {
    if !mem::needs_drop::<(K, V)>() || items == 0 {
        return;
    }
    // SAFETY: the caller guarantees the layout of this slab.
    let slots = unsafe { slots_of::<(K, V)>(ctrl, groups) };
    let live = Live::over(ctrl, groups, items);
    // SAFETY: the caller transfers every live slot and retains the slab through cleanup.
    unsafe { live.drop_remaining(raw::Parts { ctrl, slots, groups }) };
}

/// Drops all `items` live entries and frees the slab in `alloc` (panic-safe via `DropGuard`).
///
/// # Safety
/// Same as [`drop_live_entries`], and when `groups != 0`, `ctrl` was allocated in `alloc` with
/// `raw::layout::<(K, V)>(groups)`.
#[inline]
unsafe fn free_parts<K, V>(ctrl: NonNull<u64>, groups: usize, items: usize, alloc: &Alloc<'_>) {
    let _slab = DropGuard::new((ctrl, groups), |(c, g)| {
        // SAFETY: live entries finish dropping before freeing `c`, which was
        // allocated in `alloc` for `g` groups.
        unsafe { raw::deallocate::<(K, V), _>(c, g, alloc) };
    });
    // SAFETY: the caller transfers all tagged pairs. The slab guard only frees the storage.
    unsafe { drop_live_entries::<K, V>(ctrl, groups, items) };
}

impl<K, V> Map<K, V, FixedState> {
    /// Creates an empty map on [`FixedState`] with zero allocations (requires no `Alloc`).
    #[inline]
    pub const fn new() -> Map<K, V, FixedState> {
        Map::with_hasher(FixedState)
    }
}

impl<K: Eq, V> Map<K, V, FixedState>
where
    FixedState: KeyHash<K>,
{
    /// Creates an empty map on [`FixedState`] with room for at least `capacity` entries.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Map<K, V, FixedState>, AllocFailure>
    using alloc: Alloc<'_>
    {
        Map::try_with_capacity_and_hasher(capacity, FixedState)
    }

    /// [`Self::try_with_capacity`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Map<K, V, FixedState> using alloc: Alloc<'_> {
        Map::with_capacity_and_hasher(capacity, FixedState)
    }
}

impl<K, V, S, const FRAME: bool> Compact<K, V, S, FRAME> {
    pub(crate) const fn new(hasher: S) -> Self {
        Self {
            ctrl: NonNull::dangling(),
            groups: 0,
            items: 0,
            growth_left: 0,
            hasher,
            _owns: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn groups_usize(&self) -> usize {
        u32_usize(self.groups)
    }

    #[inline]
    pub(crate) fn word(&self, group: usize) -> Word {
        debug_assert!(group < self.groups_usize());
        // SAFETY: `group < self.groups`, within the allocated control words.
        Ctrl::<SLOTS>(unsafe { *self.ctrl.as_ptr().add(group) })
    }

    #[inline]
    pub(crate) fn set_word(&mut self, group: usize, word: Word) {
        debug_assert!(group < self.groups_usize());
        // SAFETY: `group < self.groups`, exclusive access via `&mut self`.
        unsafe { *self.ctrl.as_ptr().add(group) = word.0 };
    }

    #[inline]
    pub(crate) fn slots(&self) -> NonNull<(K, V)> {
        // SAFETY: the map owns the raw allocation for these groups of pairs.
        unsafe { slots_of::<(K, V)>(self.ctrl, self.groups_usize()) }
    }

    #[inline]
    pub(crate) fn parts(&self) -> raw::Parts<(K, V)> {
        raw::Parts { ctrl: self.ctrl, slots: self.slots(), groups: self.groups_usize() }
    }

    #[inline]
    pub(crate) fn slot_ptr(&self, index: usize) -> *mut (K, V) {
        debug_assert!(index < self.groups_usize() * SLOTS);
        self.slots().as_ptr().wrapping_add(index)
    }

    #[inline]
    pub(crate) fn slot_entry(&self, index: usize) -> &(K, V) {
        // SAFETY: caller passes a live slot index from a probe or `Live` walk.
        unsafe { &*self.slot_ptr(index) }
    }

    #[inline]
    pub(crate) fn slot_entry_mut(&mut self, index: usize) -> &mut (K, V) {
        // SAFETY: caller passes a live slot index with unique `&mut self`.
        unsafe { &mut *self.slot_ptr(index) }
    }

    #[inline]
    pub(crate) fn find<Q: ?Sized + Equivalent<K>>(&self, hash: u64, key: &Q) -> Option<usize> {
        if self.groups == 0 {
            return None;
        }
        find(hash, live_tag(hash), self.groups_usize(), |group| self.word(group), |at| {
            let index = at.index();
            key.equivalent(&self.slot_entry(index).0).then_some(index)
        })
    }

    #[inline]
    pub(crate) fn put(&mut self, at: blaze_swiss::At<SLOTS>, hash: u64, entry: (K, V)) -> usize {
        debug_assert!(self.growth_left > 0 && self.word(at.group).tag_at(at.slot) == EMPTY);
        let index = at.index();
        // SAFETY: `at` is an EMPTY slot in this table's allocation.
        unsafe { raw::fill(self.parts(), at, hash, entry) };
        self.items += 1;
        self.growth_left -= 1;
        index
    }

    #[inline]
    pub(crate) fn live(&self) -> Live {
        Live::over(self.ctrl, self.groups_usize(), u32_usize(self.items))
    }

    /// Takes the entry out of live slot `index`, leaving its tag as `raw`'s removal does.
    pub(crate) fn take(&mut self, index: usize) -> (K, V) {
        let (group, slot) = (index / SLOTS, index % SLOTS);
        let word = self.word(group);
        debug_assert!(word.tag_at(slot) != DEAD && word.tag_at(slot) != EMPTY);
        #[cfg(test)]
        let planted = {
            use crate::frame_map::plant::{self, FrameMapPlant};
            FRAME && plant::on(FrameMapPlant::RemoveLeavesEmpty)
        };
        #[cfg(not(test))]
        let planted = false;
        let (mut left, room) = raw::removal(word);
        if room {
            self.growth_left += 1;
        } else if planted {
            // The planted bug leaves the room count alone, so the table keeps an empty slot
            // per group and a probe still ends: the bug shows as a lookup that stops short.
            left = EMPTY;
        }
        self.set_word(group, word.with(slot, left));
        self.items -= 1;
        // SAFETY: the slot was live and its tag no longer is, so the entry is read once.
        unsafe { self.slot_ptr(index).read() }
    }

    /// Iterates live `(&K, &V)` entries in slot order.
    #[inline]
    pub(crate) fn iter(&self) -> Iter<'_, K, V> {
        Iter {
            live: self.live(),
            ctrl: self.ctrl,
            groups: self.groups_usize(),
            slots: self.slots(),
            marker: PhantomData,
        }
    }

    /// Drops every entry and resets all control tags to empty, keeping the allocation.
    pub(crate) fn clear(&mut self) {
        let (ctrl, groups, items) = (self.ctrl, self.groups_usize(), u32_usize(self.items));
        self.items = 0;
        // Even if a destructor panics, no tag may still identify a dropped slot.
        let _untag = DropGuard::new(self, |map| {
            for group in 0..groups {
                map.set_word(group, Ctrl::<SLOTS>(0));
            }
            map.growth_left = match group_limit(map.groups) {
                Ok(room) => room,
                Err(err) => crate::raw::fail(err),
            };
        });
        // SAFETY: the table owned exactly these live slots before resetting its count.
        unsafe { drop_live_entries::<K, V>(ctrl, groups, items) };
    }

    /// Keeps entries where `keep(&k, &mut v)` returns `true`, dropping the rest.
    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let mut live = self.live();
        let ctrl = self.ctrl;
        let groups = self.groups_usize();
        while let Some(index) = live.next_in(ctrl, groups) {
            let (key, value) = self.slot_entry_mut(index);
            if !keep(key, value) {
                drop(self.take(index));
            }
        }
    }

    #[inline]
    pub(crate) fn probe<Q: ?Sized + Equivalent<K>>(&self, hash: u64, key: &Q) -> Result<usize, blaze_swiss::At<SLOTS>> {
        find_or_vacant(hash, live_tag(hash), self.groups_usize(), |group| self.word(group), |at| {
            let index = at.index();
            key.equivalent(&self.slot_entry(index).0).then_some(index)
        })
    }
}

impl<K: Eq, V, S: KeyHash<K>, const FRAME: bool> Compact<K, V, S, FRAME> {
    #[inline]
    pub(crate) fn hash_of(&self, key: &K) -> u64 {
        self.hasher.hash_for::<K>(key)
    }

    /// The live slot of `key`.
    #[inline]
    pub(crate) fn find_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<usize>
    where
        S: KeyHash<Q>,
    {
        let hash = self.hasher.hash_for::<K>(key);
        self.find(hash, key)
    }

    /// Looks up `key` without requiring an allocator.
    #[inline]
    pub(crate) fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        let index = self.find_key(key)?;
        Some(&self.slot_entry(index).1)
    }

    /// Looks up `key` mutably without requiring an allocator.
    #[inline]
    pub(crate) fn get_mut<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<&mut V>
    where
        S: KeyHash<Q>,
    {
        let index = self.find_key(key)?;
        Some(&mut self.slot_entry_mut(index).1)
    }

    /// Returns `true` if `key` is present.
    #[inline]
    pub(crate) fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.find_key(key).is_some()
    }
}

impl<K, V, S> Map<K, V, S> {
    /// Creates an empty map on `hasher` with zero allocations (requires no `Alloc`).
    #[inline]
    pub const fn with_hasher(hasher: S) -> Map<K, V, S> {
        Map { table: Compact::new(hasher) }
    }

    /// Number of live entries in the map.
    #[inline(always)]
    pub fn len(&self) -> usize {
        u32_usize(self.table.items)
    }

    /// Returns `true` if the map holds no entries.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.table.items == 0
    }

    /// Number of entries the map can hold without reallocating.
    #[inline(always)]
    pub fn capacity(&self) -> usize {
        u32_usize(self.table.items) + u32_usize(self.table.growth_left)
    }

    /// Borrows the map's hasher.
    #[inline(always)]
    pub const fn hasher(&self) -> &S {
        &self.table.hasher
    }

    /// Iterates live entries in slot order.
    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V> {
        self.table.iter()
    }

    /// Drops every entry, keeping the allocation.
    #[inline]
    pub fn clear(&mut self) {
        self.table.clear();
    }

    /// Keeps entries where `keep(&k, &mut v)` returns `true`, dropping the rest.
    #[inline]
    pub fn retain(&mut self, keep: impl FnMut(&K, &mut V) -> bool) {
        self.table.retain(keep);
    }

    /// Iterates live `(&K, &mut V)` entries in slot order.
    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<'_, K, V> {
        IterMut {
            live: self.table.live(),
            ctrl: self.table.ctrl,
            groups: self.table.groups_usize(),
            slots: self.table.slots(),
            marker: PhantomData,
        }
    }

    /// Iterates live keys in slot order.
    #[inline]
    pub fn keys(&self) -> Keys<'_, K, V> {
        Keys(self.iter())
    }

    /// Iterates live values in slot order.
    #[inline]
    pub fn values(&self) -> Values<'_, K, V> {
        Values(self.iter())
    }

    /// Iterates live mutable values in slot order.
    #[inline]
    pub fn values_mut(&mut self) -> ValuesMut<'_, K, V> {
        ValuesMut(self.iter_mut())
    }

    /// Clones `self` into a new map backed by the active `using alloc: Alloc<'_>`, preserving slot
    /// order.
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        K: Clone,
        V: Clone,
        S: Clone,
    {
        if self.table.groups == 0 {
            return Ok(Map::with_hasher(S::clone(&self.table.hasher)));
        }
        let groups = self.table.groups_usize();
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&alloc, groups)?;
        // Non-linear guard holding raw slab state so panic-unwinding during `K::clone`/`V::clone`
        // drops every already-cloned entry and frees the fresh slab without passing a linear `Map`
        // through a generic `DropGuard`.
        let mut guard = DropGuard::new((ctrl, groups, 0u32), |(c, g, cloned_items)| {
            // SAFETY: `c` was allocated in `alloc` for `g` groups and holds `cloned_items` live
            // entries tagged in `c`.
            unsafe { free_parts::<K, V>(c, g, u32_usize(cloned_items), &alloc) };
        });
        // SAFETY: raw::allocate zeroed these disjoint, exclusively owned control words.
        let words = unsafe { slice::from_raw_parts_mut(ctrl.as_ptr(), groups) };
        for (group, word) in words.iter_mut().enumerate() {
            let source = self.table.word(group);
            for slot in source.live() {
                let index = group * SLOTS + slot;
                let (k, v) = self.table.slot_entry(index);
                let pair = (K::clone(k), V::clone(v));
                // SAFETY: the destination has the same slot count and each slot is visited once.
                unsafe { slots.as_ptr().add(index).write(pair) };
                // Publish only complete pairs to the unwind guard before the next clone.
                *word = Ctrl::<SLOTS>(*word).with(slot, source.tag_at(slot)).0;
                guard.2 += 1;
            }
            *word = source.0; // Preserve tombstones once all live pairs are in place.
        }
        let hasher = S::clone(&self.table.hasher);
        let (ctrl, _, cloned_items) = DropGuard::dismiss(guard);
        Ok(Map {
            table: Compact {
                ctrl,
                groups: self.table.groups,
                items: cloned_items,
                growth_left: self.table.growth_left,
                hasher,
                _owns: PhantomData,
            },
        })
    }

    /// [`Self::try_clone_in`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self
    using alloc: Alloc<'_>
    where
        K: Clone,
        V: Clone,
        S: Clone,
    {
        match self.try_clone_in() {
            Ok(copy) => copy,
            Err(failure) => fail(failure),
        }
    }

    /// Drops every live entry and frees the backing slab via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { table: Compact { ctrl, groups, items, .. } } = self;
        // SAFETY: `ctrl` was allocated in `alloc` for `groups` groups with `items` live entries,
        // and `self` is consumed once.
        unsafe { free_parts::<K, V>(ctrl, u32_usize(groups), u32_usize(items), &alloc) };
    }

    /// Drops live entries without deallocating the backing slab (for O(1) bulk-reclaimed bump
    /// arenas). Compiles to 0 instructions when `!needs_drop::<(K, V)>()`.
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { table: Compact { ctrl, groups, items, .. } } = self;
        // SAFETY: `ctrl` holds `items` live entries and `self` is consumed once.
        unsafe { drop_live_entries::<K, V>(ctrl, u32_usize(groups), u32_usize(items)) };
    }
}

impl<'a, K, V, S> DropWith<Alloc<'a>> for Map<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { table: Compact { ctrl, groups, items, .. } } = self;
        // SAFETY: `ctrl` was allocated in `cx` for `groups` groups with `items` live entries.
        unsafe { free_parts::<K, V>(ctrl, u32_usize(groups), u32_usize(items), &cx) };
    }
}

impl<'a, K, V, S> DropWith<Bump<'a>> for Map<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { table: Compact { ctrl, groups, items, .. } } = self;
        // SAFETY: `ctrl` holds `items` live entries and `self` is consumed once.
        unsafe { drop_live_entries::<K, V>(ctrl, u32_usize(groups), u32_usize(items)) };
    }
}

impl<'a, K, V, S> DropWith<Arena<'a>> for Map<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { table: Compact { ctrl, groups, items, .. } } = self;
        // SAFETY: `ctrl` holds `items` live entries and `self` is consumed once.
        unsafe { drop_live_entries::<K, V>(ctrl, u32_usize(groups), u32_usize(items)) };
    }
}

impl<K: Eq, V, S: KeyHash<K>> Map<K, V, S> {
    /// Creates an empty map on `hasher` with room for at least `capacity` entries.
    pub fn try_with_capacity_and_hasher(
        capacity: usize,
        hasher: S,
    ) -> Result<Map<K, V, S>, AllocFailure> using alloc: Alloc<'_> {
        let mut map = Map::with_hasher(hasher);
        match map.try_reserve(capacity) {
            Ok(()) => Ok(map),
            Err(failure) => {
                map.free();
                Err(failure)
            }
        }
    }

    /// [`Self::try_with_capacity_and_hasher`], panicking with [`AllocFailure`] on failure.
    #[inline]
    #[track_caller]
    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Map<K, V, S>
    using alloc: Alloc<'_>
    {
        match Map::try_with_capacity_and_hasher(capacity, hasher) {
            Ok(map) => map,
            Err(failure) => fail(failure),
        }
    }

    /// Looks up `key` without requiring an allocator.
    #[inline]
    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        self.table.get(key)
    }

    /// Looks up `key` mutably without requiring an allocator.
    #[inline]
    pub fn get_mut<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<&mut V>
    where
        S: KeyHash<Q>,
    {
        self.table.get_mut(key)
    }

    /// Returns `true` if `key` is present.
    #[inline]
    pub fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.table.contains_key(key)
    }

    /// Reserves room for at least `additional` more entries without reallocating.
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        match raw::growth_plan(self.len(), u32_usize(self.table.growth_left), self.table.groups_usize(), additional)? {
            None => Ok(()),
            Some(capacity) => self.try_resize(capacity),
        }
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_reserve(additional) {
            fail(failure);
        }
    }

    /// Shrinks the table to the smallest allocation that holds `min` and all current entries.
    pub fn try_shrink_to(&mut self, min: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        if min >= raw::limit(self.table.groups_usize()) {
            return Ok(());
        }
        let target = min.max(self.len());
        let groups = raw::groups_for(target)?;
        if groups < self.table.groups_usize() {
            self.try_resize(target)?;
        }
        Ok(())
    }

    /// [`Self::try_shrink_to`], panicking on allocation failure.
    #[inline]
    #[track_caller]
    pub fn shrink_to(&mut self, min: usize) using alloc: Alloc<'_> {
        if let Err(failure) = self.try_shrink_to(min) {
            fail(failure);
        }
    }

    /// Shrinks the table to the smallest allocation that holds all current entries.
    #[inline]
    #[track_caller]
    pub fn shrink_to_fit(&mut self) using alloc: Alloc<'_> {
        self.shrink_to(0);
    }

    #[cold]
    #[inline(never)]
    fn try_resize(&mut self, capacity: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        debug_assert!(capacity >= self.len());
        let groups = raw::groups_for(capacity)?;
        if groups == 0 {
            let old_ctrl = self.table.ctrl;
            let old_groups = self.table.groups_usize();
            self.table.ctrl = NonNull::dangling();
            self.table.groups = 0;
            self.table.growth_left = 0;
            // SAFETY: `self.len() == 0`, so no live entries remain in `old_ctrl`.
            unsafe { raw::deallocate::<(K, V), _>(old_ctrl, old_groups, &alloc) };
            return Ok(());
        }
        let overflow = AllocFailure::CapacityOverflow {
            what: WHAT,
            len: self.len(),
            additional: capacity.saturating_sub(self.len()),
        };
        let Ok(groups32) = u32::try_from(groups) else {
            return Err(overflow);
        };
        let growth_left = group_limit(groups32)?.checked_sub(self.table.items).ok_or(overflow)?;
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&alloc, groups)?;
        // SAFETY: this block was just allocated for these groups of pairs.
        debug_assert_eq!(slots, unsafe { crate::cap::slots_of::<(K, V)>(ctrl, groups) });
        let fresh_guard = DropGuard::new((ctrl, groups), |(c, g)| {
            // SAFETY: fresh block allocated above in `alloc`, owns no live values on panic.
            unsafe { raw::deallocate::<(K, V), _>(c, g, &alloc) };
        });
        // SAFETY: `self.table.parts()` holds `self.len()` live values; fresh block has
        // `limit(groups) >= capacity >= len` and does not overlap `self`.
        let moved = unsafe {
            raw::rehash(
                self.table.parts(),
                self.len(),
                raw::Parts { ctrl, slots, groups },
                |entry: &(K, V)| self.table.hash_of(&entry.0),
            )
        };
        debug_assert_eq!(moved, self.len());
        let _ = DropGuard::dismiss(fresh_guard);
        let old_ctrl = self.table.ctrl;
        let old_groups = self.table.groups_usize();
        self.table.ctrl = ctrl;
        self.table.groups = groups32;
        self.table.growth_left = growth_left;
        // SAFETY: every live value was bitwise-moved into the new slab above; free the old slab.
        unsafe { raw::deallocate::<(K, V), _>(old_ctrl, old_groups, &alloc) };
        Ok(())
    }

    fn slot_for(&mut self, hash: u64, key: &K) -> Result<Result<usize, At<SLOTS>>, AllocFailure>
    using alloc: Alloc<'_>
    {
        if self.table.growth_left > 0 {
            return Ok(self.table.probe(hash, key));
        }
        if let Some(index) = self.table.find(hash, key) {
            return Ok(Ok(index));
        }
        self.try_reserve(1)?;
        Ok(Err(vacant(hash, self.table.groups_usize(), |group| self.table.word(group))))
    }

    /// Inserts `(key, value)`, returning the previous value if `key` was present.
    pub fn try_insert(&mut self, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>>
    using alloc: Alloc<'_>
    {
        let hash = self.table.hash_of(&key);
        match self.slot_for(hash, &key) {
            Ok(Ok(index)) => {
                let slot = self.table.slot_entry_mut(index);
                Ok(Some(blaze_own::replace_linear(&mut slot.1, value)))
            }
            Ok(Err(at)) => {
                self.table.put(at, hash, (key, value));
                Ok(None)
            }
            Err(why) => Err(Refused { value: (key, value), why }),
        }
    }

    /// [`Self::try_insert`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> using alloc: Alloc<'_> {
        match self.try_insert(key, value) {
            Ok(old) => old,
            Err(refused) => fail(refused.why),
        }
    }

    /// Returns an [`Entry`] for `key`, reserving room for one insertion up front if absent so
    /// [`VacantEntry::insert`] is infallible and needs no allocator.
    pub fn try_entry(&mut self, key: K) -> Result<Entry<'_, K, V, S>, Refused<K>>
    using alloc: Alloc<'_>
    {
        let hash = self.table.hash_of(&key);
        #[cfg(test)]
        {
            use crate::frame_map::plant::{self, FrameMapPlant};
            if plant::on(FrameMapPlant::EntryMissesHeld) && self.table.growth_left > 0 {
                let at = vacant(hash, self.table.groups_usize(), |group| self.table.word(group));
                return Ok(Entry::Vacant(VacantEntry { map: self, key, hash, at }));
            }
        }
        match self.slot_for(hash, &key) {
            Ok(Ok(index)) => Ok(Entry::Occupied(OccupiedEntry { map: self, index })),
            Ok(Err(at)) => Ok(Entry::Vacant(VacantEntry { map: self, key, hash, at })),
            Err(why) => Err(Refused { value: key, why }),
        }
    }

    /// [`Self::try_entry`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn entry(&mut self, key: K) -> Entry<'_, K, V, S> using alloc: Alloc<'_> {
        match self.try_entry(key) {
            Ok(entry) => entry,
            Err(refused) => fail(refused.why),
        }
    }

    /// Looks up `key`, or inserts `make(key)` on a miss with one hash and one probe.
    pub fn try_get_or_insert_with<Q: ?Sized + Equivalent<K>>(
        &mut self,
        key: &Q,
        make: impl FnOnce(&Q) -> (K, V),
    ) -> Result<&mut V, AllocFailure>
    using alloc: Alloc<'_>
    where
        S: KeyHash<Q>,
    {
        let hash = self.table.hasher.hash_for::<K>(key);
        if self.table.growth_left == 0 {
            if let Some(index) = self.table.find(hash, key) {
                return Ok(&mut self.table.slot_entry_mut(index).1);
            }
            self.try_reserve(1)?;
        }
        let slot = self.table.probe(hash, key);
        let index = match slot {
            Ok(index) => index,
            Err(at) => {
                let entry = make(key);
                debug_assert!(
                    key.equivalent(&entry.0) && self.table.hash_of(&entry.0) == hash,
                    "cap::Map::get_or_insert_with: `make` built a key not equal to the queried key"
                );
                self.table.put(at, hash, entry)
            }
        };
        Ok(&mut self.table.slot_entry_mut(index).1)
    }

    /// [`Self::try_get_or_insert_with`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn get_or_insert_with<Q: ?Sized + Equivalent<K>>(
        &mut self,
        key: &Q,
        make: impl FnOnce(&Q) -> (K, V),
    ) -> &mut V
    using alloc: Alloc<'_>
    where
        S: KeyHash<Q>,
    {
        match self.try_get_or_insert_with(key, make) {
            Ok(val) => val,
            Err(failure) => fail(failure),
        }
    }

    /// Looks up `key`, returning both `&K` and `&V`.
    #[inline]
    pub fn get_key_value<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<(&K, &V)>
    where
        S: KeyHash<Q>,
    {
        let index = self.table.find_key(key)?;
        let (k, v) = self.table.slot_entry(index);
        Some((k, v))
    }

    /// Removes `key`, returning its value if present.
    #[inline]
    pub fn remove<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<V>
    where
        S: KeyHash<Q>,
    {
        self.remove_entry(key).map(|(_, v)| v)
    }

    /// Removes `key`, returning its `(key, value)` pair if present.
    pub fn remove_entry<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<(K, V)>
    where
        S: KeyHash<Q>,
    {
        let index = self.table.find_key(key)?;
        Some(self.table.take(index))
    }
}

impl<K: Eq, V: PartialEq, S: KeyHash<K>> PartialEq for Map<K, V, S> {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        self.iter().all(|(k, v)| other.get(k).is_some_and(|ov| ov == v))
    }
}

impl<K: Eq, V: Eq, S: KeyHash<K>> Eq for Map<K, V, S> {}

/// Entry handle returned by [`Map::entry`] and [`Map::try_entry`].
pub enum Entry<'a, K, V, S = FixedState> {
    Occupied(OccupiedEntry<'a, K, V, S>),
    Vacant(VacantEntry<'a, K, V, S>),
}

/// View into an occupied slot of a [`Map`].
pub struct OccupiedEntry<'a, K, V, S = FixedState> {
    map: &'a mut Map<K, V, S>,
    index: usize,
}

/// View into a pre-reserved vacant slot of a [`Map`].
pub struct VacantEntry<'a, K, V, S = FixedState> {
    map: &'a mut Map<K, V, S>,
    key: K,
    hash: u64,
    at: At<SLOTS>,
}

impl<'a, K, V, S> Entry<'a, K, V, S> {
    /// Returns a reference to this entry's key.
    #[inline]
    pub fn key(&self) -> &K {
        match self {
            Entry::Occupied(e) => e.key(),
            Entry::Vacant(e) => e.key(),
        }
    }

    /// Inserts `default` if vacant and returns a mutable reference to the value.
    #[inline]
    pub fn or_insert(self, default: V) -> &'a mut V {
        match self {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => e.insert(default),
        }
    }

    /// Inserts `default()` if vacant and returns a mutable reference to the value.
    #[inline]
    pub fn or_insert_with(self, default: impl FnOnce() -> V) -> &'a mut V {
        match self {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => e.insert(default()),
        }
    }

    /// Provides in-place mutable access to an occupied entry before potential inserts.
    #[inline]
    pub fn and_modify(self, f: impl FnOnce(&mut V)) -> Self {
        match self {
            Entry::Occupied(mut e) => {
                f(e.get_mut());
                Entry::Occupied(e)
            }
            Entry::Vacant(e) => Entry::Vacant(e),
        }
    }
}

impl<'a, K, V, S> OccupiedEntry<'a, K, V, S> {
    #[inline]
    pub fn key(&self) -> &K {
        &self.map.table.slot_entry(self.index).0
    }

    #[inline]
    pub fn get(&self) -> &V {
        &self.map.table.slot_entry(self.index).1
    }

    #[inline]
    pub fn get_mut(&mut self) -> &mut V {
        &mut self.map.table.slot_entry_mut(self.index).1
    }

    #[inline]
    pub fn into_mut(self) -> &'a mut V {
        &mut self.map.table.slot_entry_mut(self.index).1
    }

    #[inline]
    pub fn insert(&mut self, value: V) -> V {
        blaze_own::replace_linear(&mut self.map.table.slot_entry_mut(self.index).1, value)
    }

    #[inline]
    pub fn remove(self) -> V {
        self.map.table.take(self.index).1
    }

    #[inline]
    pub fn remove_entry(self) -> (K, V) {
        self.map.table.take(self.index)
    }
}

impl<'a, K, V, S> VacantEntry<'a, K, V, S> {
    #[inline]
    pub fn key(&self) -> &K {
        &self.key
    }

    #[inline]
    pub fn into_key(self) -> K {
        self.key
    }

    #[inline]
    pub fn insert(self, value: V) -> &'a mut V {
        let index = self.map.table.put(self.at, self.hash, (self.key, value));
        &mut self.map.table.slot_entry_mut(index).1
    }
}

// -------------------------------------------------------------------------------------------------
// Set<T, S> — thin wrapper over Map<T, (), S> (Rule 30: one concept, one home)
// -------------------------------------------------------------------------------------------------

impl<T> Set<T, FixedState> {
    /// Creates an empty set on [`FixedState`] with zero allocations (requires no `Alloc`).
    #[inline]
    pub const fn new() -> Set<T, FixedState> {
        Set { map: Map::new() }
    }
}

impl<T: Eq> Set<T, FixedState>
where
    FixedState: KeyHash<T>,
{
    /// Creates an empty set on [`FixedState`] with room for at least `capacity` elements.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Set<T, FixedState>, AllocFailure>
    using alloc: Alloc<'_>
    {
        Ok(Set { map: Map::try_with_capacity(capacity)? })
    }

    /// [`Self::try_with_capacity`], panicking with [`AllocFailure`] on failure.
    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Set<T, FixedState> using alloc: Alloc<'_> {
        Set { map: Map::with_capacity(capacity) }
    }
}

impl<T, S> Set<T, S> {
    /// Creates an empty set on `hasher` with zero allocations (requires no `Alloc`).
    #[inline]
    pub const fn with_hasher(hasher: S) -> Set<T, S> {
        Set { map: Map::with_hasher(hasher) }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.map.capacity()
    }

    #[inline(always)]
    pub const fn hasher(&self) -> &S {
        self.map.hasher()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.map.clear();
    }

    #[inline]
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.map.retain(|k, ()| keep(k));
    }

    #[inline]
    pub fn iter(&self) -> SetIter<'_, T> {
        SetIter(self.map.keys())
    }

    /// Clones `self` into a new set backed by the active `using alloc: Alloc<'_>`.
    #[inline]
    pub fn try_clone_in(&self) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    where
        T: Clone,
        S: Clone,
    {
        Ok(Set { map: self.map.try_clone_in()? })
    }

    /// [`Self::try_clone_in`], panicking with [`AllocFailure`] on failure.
    #[inline]
    #[track_caller]
    pub fn clone_in(&self) -> Self
    using alloc: Alloc<'_>
    where
        T: Clone,
        S: Clone,
    {
        Set { map: self.map.clone_in() }
    }

    /// Drops every element and frees the backing slab via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { map } = self;
        map.free();
    }

    /// Drops live elements without deallocating (for O(1) bulk-reclaimed bump arenas).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { map } = self;
        map.drop_in_bump();
    }
}

// Automatic DropWith resolution can delegate a generic context only through a
// bare type parameter. All three set wrappers delegate through a concrete map.
impl<'a, T, S> DropWith<Alloc<'a>> for Set<T, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { map } = self;
        map.drop_with(cx);
    }
}

impl<'a, T, S> DropWith<Bump<'a>> for Set<T, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { map } = self;
        map.drop_with(cx);
    }
}

impl<'a, T, S> DropWith<Arena<'a>> for Set<T, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { map } = self;
        map.drop_with(cx);
    }
}

impl<T: Eq, S: KeyHash<T>> Set<T, S> {
    #[inline]
    pub fn try_with_capacity_and_hasher(
        capacity: usize,
        hasher: S,
    ) -> Result<Set<T, S>, AllocFailure> using alloc: Alloc<'_> {
        Ok(Set { map: Map::try_with_capacity_and_hasher(capacity, hasher)? })
    }

    #[inline]
    #[track_caller]
    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Set<T, S>
    using alloc: Alloc<'_>
    {
        Set { map: Map::with_capacity_and_hasher(capacity, hasher) }
    }

    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.map.try_reserve(additional)
    }

    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        self.map.reserve(additional);
    }

    #[inline]
    pub fn try_shrink_to(&mut self, min: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.map.try_shrink_to(min)
    }

    #[inline]
    #[track_caller]
    pub fn shrink_to(&mut self, min: usize) using alloc: Alloc<'_> {
        self.map.shrink_to(min);
    }

    #[inline]
    #[track_caller]
    pub fn shrink_to_fit(&mut self) using alloc: Alloc<'_> {
        self.map.shrink_to_fit();
    }

    /// Inserts `value`, returning `Ok(true)` if newly inserted or `Ok(false)` if already present.
    #[inline]
    pub fn try_insert(&mut self, value: T) -> Result<bool, Refused<T>> using alloc: Alloc<'_> {
        match self.map.try_entry(value) {
            Ok(Entry::Occupied(_)) => Ok(false),
            Ok(Entry::Vacant(e)) => {
                e.insert(());
                Ok(true)
            }
            Err(r) => Err(r),
        }
    }

    /// [`Self::try_insert`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn insert(&mut self, value: T) -> bool using alloc: Alloc<'_> {
        match self.try_insert(value) {
            Ok(added) => added,
            Err(refused) => fail(refused.why),
        }
    }

    /// Inserts `value`, replacing and returning any equal element already in the set.
    #[inline]
    pub fn try_replace(&mut self, value: T) -> Result<Option<T>, Refused<T>>
    using alloc: Alloc<'_>
    {
        let hash = self.map.table.hash_of(&value);
        match self.map.slot_for(hash, &value) {
            Ok(Ok(index)) => {
                let slot = self.map.table.slot_entry_mut(index);
                Ok(Some(blaze_own::replace_linear(&mut slot.0, value)))
            }
            Ok(Err(at)) => {
                self.map.table.put(at, hash, (value, ()));
                Ok(None)
            }
            Err(why) => Err(Refused { value, why }),
        }
    }

    /// [`Self::try_replace`], panicking with [`AllocFailure`] on failure.
    #[inline]
    #[track_caller]
    pub fn replace(&mut self, value: T) -> Option<T> using alloc: Alloc<'_> {
        match self.try_replace(value) {
            Ok(old) => old,
            Err(refused) => fail(refused.why),
        }
    }

    #[inline]
    pub fn contains<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.contains_key(value)
    }

    #[inline]
    pub fn get<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> Option<&T>
    where
        S: KeyHash<Q>,
    {
        self.map.get_key_value(value).map(|(k, _)| k)
    }

    #[inline]
    pub fn remove<Q: ?Sized + Equivalent<T>>(&mut self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.remove(value).is_some()
    }

    #[inline]
    pub fn take<Q: ?Sized + Equivalent<T>>(&mut self, value: &Q) -> Option<T>
    where
        S: KeyHash<Q>,
    {
        self.map.remove_entry(value).map(|(k, ())| k)
    }
}

impl<T: Eq, S: KeyHash<T>> PartialEq for Set<T, S> {
    fn eq(&self, other: &Self) -> bool {
        self.map == other.map
    }
}

impl<T: Eq, S: KeyHash<T>> Eq for Set<T, S> {}

// -------------------------------------------------------------------------------------------------
// Iterators
// -------------------------------------------------------------------------------------------------

/// Iterator over live `(&K, &V)` entries of a [`Map`].
pub struct Iter<'a, K, V> {
    live: Live,
    ctrl: NonNull<u64>,
    groups: usize,
    slots: NonNull<(K, V)>,
    marker: PhantomData<&'a (K, V)>,
}

impl<K, V> Iter<'_, K, V> {
    pub(crate) fn snapshot(&self) -> Self {
        Self { live: self.live.clone(), ctrl: self.ctrl, groups: self.groups, slots: self.slots, marker: PhantomData }
    }
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let index = self.live.next_in(self.ctrl, self.groups)?;
        // SAFETY: `index` is live and borrowed for `'a`.
        let (k, v) = unsafe { &*self.slots.as_ptr().add(index) };
        Some((k, v))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.live.left();
        (rem, Some(rem))
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {
    #[inline]
    fn len(&self) -> usize {
        self.live.left()
    }
}

impl<K, V> FusedIterator for Iter<'_, K, V> {}

/// Mutable iterator over live `(&K, &mut V)` entries of a [`Map`].
pub struct IterMut<'a, K, V> {
    live: Live,
    ctrl: NonNull<u64>,
    groups: usize,
    slots: NonNull<(K, V)>,
    marker: PhantomData<&'a mut (K, V)>,
}

impl<'a, K, V> Iterator for IterMut<'a, K, V> {
    type Item = (&'a K, &'a mut V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let index = self.live.next_in(self.ctrl, self.groups)?;
        // SAFETY: `index` is live and each slot is yielded at most once for `'a`.
        let (k, v) = unsafe { &mut *self.slots.as_ptr().add(index) };
        Some((k, v))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.live.left();
        (rem, Some(rem))
    }
}

impl<K, V> ExactSizeIterator for IterMut<'_, K, V> {
    #[inline]
    fn len(&self) -> usize {
        self.live.left()
    }
}

impl<K, V> FusedIterator for IterMut<'_, K, V> {}

/// Iterator over live `&K` keys of a [`Map`].
pub struct Keys<'a, K, V>(Iter<'a, K, V>);

/// Iterator over live `&V` values of a [`Map`].
pub struct Values<'a, K, V>(Iter<'a, K, V>);

/// Iterator over live `&mut V` values of a [`Map`].
pub struct ValuesMut<'a, K, V>(IterMut<'a, K, V>);

impl<'a, K, V> Iterator for Keys<'a, K, V> {
    type Item = &'a K;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|(k, _)| k)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K, V> ExactSizeIterator for Keys<'_, K, V> {}
impl<K, V> FusedIterator for Keys<'_, K, V> {}

impl<'a, K, V> Iterator for Values<'a, K, V> {
    type Item = &'a V;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|(_, v)| v)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K, V> ExactSizeIterator for Values<'_, K, V> {}
impl<K, V> FusedIterator for Values<'_, K, V> {}

impl<'a, K, V> Iterator for ValuesMut<'a, K, V> {
    type Item = &'a mut V;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|(_, v)| v)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K, V> ExactSizeIterator for ValuesMut<'_, K, V> {}
impl<K, V> FusedIterator for ValuesMut<'_, K, V> {}

/// Iterator over live `&T` elements of a [`Set`].
pub struct SetIter<'a, T>(Keys<'a, T, ()>);

impl<'a, T> Iterator for SetIter<'a, T> {
    type Item = &'a T;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<T> ExactSizeIterator for SetIter<'_, T> {
    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }
}

impl<T> FusedIterator for SetIter<'_, T> {}

// =================================================================================================
// OrderMap<K, V, S> & OrderSet<T, S> — zero-stored-allocator insertion-ordered hash tables
// =================================================================================================

struct OrderSlot<K, V> {
    hash: u64,
    key: K,
    value: V,
}

/// Zero-stored-allocator insertion-ordered hash map (**40 B** on 64-bit with a zero-sized hasher,
/// `Option<Self>` = **40 B**).
///
/// Entries live dense in a [`CompactVec`] in exact insertion order while a zero-stored-allocator
/// SwissTable of `u32` indices maps hashes to positions. Replaces `OrderMap<K, V, S, A>` and
/// `IndexMap<K, V, A>`.
#[blaze::linear]
pub struct OrderMap<K, V, S = FixedState> {
    entries: CompactVec<OrderSlot<K, V>>,
    idx_ctrl: NonNull<u64>,
    idx_groups: u32,
    idx_items: u32,
    idx_growth_left: u32,
    hasher: S,
}

/// Zero-stored-allocator insertion-ordered hash set (**40 B** on 64-bit with a zero-sized hasher):
/// thin wrapper over [`OrderMap<T, (), S>`]. Replaces `OrderSet<T, S, A>` and `IndexSet<T, A>`.
#[blaze::linear]
pub struct OrderSet<T, S = FixedState> {
    map: OrderMap<T, (), S>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<OrderMap<u64, u32>>() == 40);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<OrderMap<u64, u32>>>() == 40);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<OrderSet<u64>>() == 40);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<OrderSet<u64>>>() == 40);

// SAFETY: `OrderMap` uniquely owns its entries, index table, and hasher with zero stored allocator.
unsafe impl<K: Send, V: Send, S: Send> Send for OrderMap<K, V, S> {}
// SAFETY: `&OrderMap` exposes only `&K`, `&V`, and `&S`.
unsafe impl<K: Sync, V: Sync, S: Sync> Sync for OrderMap<K, V, S> {}

impl<K, V> OrderMap<K, V, FixedState> {
    /// Creates an empty insertion-ordered map on [`FixedState`] with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self::with_hasher(FixedState)
    }

    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Self::try_with_capacity_and_hasher(capacity, FixedState)
    }

    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self::with_capacity_and_hasher(capacity, FixedState)
    }
}

impl<K, V, S> OrderMap<K, V, S> {
    /// Creates an empty insertion-ordered map on `hasher` with zero allocations.
    #[inline]
    pub const fn with_hasher(hasher: S) -> Self {
        Self {
            entries: CompactVec::new(),
            idx_ctrl: NonNull::dangling(),
            idx_groups: 0,
            idx_items: 0,
            idx_growth_left: 0,
            hasher,
        }
    }

    pub fn try_with_capacity_and_hasher(capacity: usize, hasher: S) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    {
        let mut map = Self::with_hasher(hasher);
        if let Err(err) = map.try_reserve(capacity) {
            map.free();
            return Err(err);
        }
        Ok(map)
    }

    #[inline]
    #[track_caller]
    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Self using alloc: Alloc<'_> {
        match Self::try_with_capacity_and_hasher(capacity, hasher) {
            Ok(map) => map,
            Err(err) => fail(err),
        }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline(always)]
    pub fn capacity(&self) -> usize {
        let idx_cap = u32_usize(self.idx_items) + u32_usize(self.idx_growth_left);
        self.entries.capacity().min(idx_cap)
    }

    #[inline(always)]
    pub const fn hasher(&self) -> &S {
        &self.hasher
    }

    #[inline(always)]
    fn idx_groups_usize(&self) -> usize {
        u32_usize(self.idx_groups)
    }

    #[inline]
    fn idx_word(&self, group: usize) -> Word {
        debug_assert!(group < self.idx_groups_usize());
        // SAFETY: `group < idx_groups`, within allocated control words.
        Ctrl::<SLOTS>(unsafe { *self.idx_ctrl.as_ptr().add(group) })
    }

    #[inline]
    fn set_idx_word(&mut self, group: usize, word: Word) {
        debug_assert!(group < self.idx_groups_usize());
        // SAFETY: `group < idx_groups`, exclusive access via `&mut self`.
        unsafe { *self.idx_ctrl.as_ptr().add(group) = word.0 };
    }

    #[inline]
    fn idx_slots(&self) -> NonNull<u32> {
        // SAFETY: the index slab stores u32 entry positions.
        unsafe { slots_of::<u32>(self.idx_ctrl, self.idx_groups_usize()) }
    }

    #[inline]
    fn idx_parts(&self) -> raw::Parts<u32> {
        raw::Parts { ctrl: self.idx_ctrl, slots: self.idx_slots(), groups: self.idx_groups_usize() }
    }

    #[inline]
    fn idx_slot_get(&self, slot: usize) -> u32 {
        // SAFETY: `slot` is a live index slot within `idx_groups * SLOTS`.
        unsafe { *self.idx_slots().as_ptr().add(slot) }
    }

    #[inline]
    fn idx_slot_set(&mut self, slot: usize, val: u32) {
        // SAFETY: `slot` is a live index slot within `idx_groups * SLOTS` under `&mut self`.
        unsafe { *self.idx_slots().as_ptr().add(slot) = val };
    }

    /// Reserves room in both dense storage and the index. A refusal leaves both slabs intact.
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        let Some(capacity) = raw::growth_plan(
            u32_usize(self.idx_items),
            u32_usize(self.idx_growth_left),
            self.idx_groups_usize(),
            additional,
        )? else {
            return self.entries.try_reserve(additional);
        };
        let groups = raw::groups_for(capacity)?;
        let overflow = AllocFailure::CapacityOverflow {
            what: WHAT,
            len: self.len(),
            additional,
        };
        let Ok(groups32) = u32::try_from(groups) else {
            return Err(overflow);
        };
        let room = group_limit(groups32)?;
        // Reject an impossible dense layout before requesting the index slab.
        let needed = self.len().checked_add(additional).ok_or(overflow)?;
        raw::layout_for(Layout::array::<OrderSlot<K, V>>(needed), overflow)?;
        let (ctrl, _) = raw::allocate::<u32, _>(&alloc, groups)?;
        let pending = DropGuard::new(ctrl, |fresh| {
            // SAFETY: the fresh index is empty and unpublished until dense growth succeeds.
            unsafe { raw::deallocate::<u32, _>(fresh, groups, &alloc) };
        });
        self.entries.try_reserve(additional)?;
        let old_ctrl = self.idx_ctrl;
        let old_groups = self.idx_groups_usize();
        self.idx_ctrl = DropGuard::dismiss(pending);
        self.idx_groups = groups32;
        self.idx_items = 0;
        self.idx_growth_left = room;
        self.link_entries();
        // SAFETY: the new index was rebuilt from dense entries. The old slab owns only u32s.
        unsafe { raw::deallocate::<u32, _>(old_ctrl, old_groups, &alloc) };
        Ok(())
    }

    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        if let Err(err) = self.try_reserve(additional) {
            fail(err);
        }
    }

    #[inline]
    fn idx_insert_unique(&mut self, hash: u64, at: u32) {
        debug_assert!(self.idx_growth_left > 0);
        let slot = vacant(hash, self.idx_groups_usize(), |g| self.idx_word(g));
        // SAFETY: `slot` is an EMPTY slot in `self.idx_parts()`.
        unsafe { raw::fill(self.idx_parts(), slot, hash, at) };
        self.idx_items += 1;
        self.idx_growth_left -= 1;
    }

    fn idx_find_slot(&self, hash: u64, mut pred: impl FnMut(u32) -> bool) -> Option<usize> {
        if self.idx_groups == 0 {
            return None;
        }
        find(hash, live_tag(hash), self.idx_groups_usize(), |g| self.idx_word(g), |at| {
            let slot = at.index();
            pred(self.idx_slot_get(slot)).then_some(slot)
        })
    }

    fn idx_remove_slot(&mut self, slot: usize) {
        let (group, s) = (slot / SLOTS, slot % SLOTS);
        let word = self.idx_word(group);
        let (left, room) = raw::removal(word);
        if room {
            self.idx_growth_left += 1;
        }
        self.set_idx_word(group, word.with(s, left));
        self.idx_items -= 1;
    }

    fn idx_clear(&mut self) {
        let groups = self.idx_groups_usize();
        for g in 0..groups {
            self.set_idx_word(g, Ctrl::<SLOTS>(0));
        }
        self.idx_items = 0;
        self.idx_growth_left = match group_limit(self.idx_groups) {
            Ok(room) => room,
            Err(err) => fail(err),
        };
    }

    fn relink(&mut self) {
        self.idx_clear();
        self.link_entries();
    }

    fn link_entries(&mut self) {
        // Every insertion advances idx_items to the next dense position,
        // already bounded by the checked u32 capacity of the empty index.
        while let Some(entry) = self.entries.as_slice().get(u32_usize(self.idx_items)) {
            let hash = entry.hash;
            self.idx_insert_unique(hash, self.idx_items);
        }
    }

    /// Removes every entry while keeping allocated memory.
    pub fn clear(&mut self) {
        self.idx_clear();
        self.entries.clear();
    }

    #[inline]
    pub fn get_index(&self, index: usize) -> Option<(&K, &V)> {
        self.entries.as_slice().get(index).map(|s| (&s.key, &s.value))
    }

    #[inline]
    pub fn get_index_mut(&mut self, index: usize) -> Option<(&K, &mut V)> {
        self.entries.as_mut_slice().get_mut(index).map(|s| (&s.key, &mut s.value))
    }

    #[inline]
    pub fn first(&self) -> Option<(&K, &V)> {
        self.get_index(0)
    }

    #[inline]
    pub fn last(&self) -> Option<(&K, &V)> {
        self.entries.as_slice().last().map(|s| (&s.key, &s.value))
    }

    #[inline]
    pub fn iter(&self) -> OrderIter<'_, K, V> {
        OrderIter(self.entries.as_slice().iter())
    }

    #[inline]
    pub fn iter_mut(&mut self) -> OrderIterMut<'_, K, V> {
        OrderIterMut(self.entries.as_mut_slice().iter_mut())
    }

    #[inline]
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &K> + DoubleEndedIterator + Clone {
        self.entries.as_slice().iter().map(|s| &s.key)
    }

    #[inline]
    pub fn values(&self) -> impl ExactSizeIterator<Item = &V> + DoubleEndedIterator + Clone {
        self.entries.as_slice().iter().map(|s| &s.value)
    }

    #[inline]
    pub fn values_mut(&mut self) -> impl ExactSizeIterator<Item = &mut V> + DoubleEndedIterator {
        self.entries.as_mut_slice().iter_mut().map(|s| &mut s.value)
    }

    /// Removes the last inserted entry in O(1); no other entry's index changes.
    pub fn pop(&mut self) -> Option<(K, V)> {
        self.swap_remove_index(self.len().checked_sub(1)?)
    }

    /// Removes the entry at `index` in O(1) by swapping the last entry into its slot.
    pub fn swap_remove_index(&mut self, index: usize) -> Option<(K, V)> {
        let entries = self.entries.as_slice();
        let hash = entries.get(index)?.hash;
        let slot = self.idx_find_slot(hash, |v| u32_usize(v) == index)?;
        let last = self.idx_items.checked_sub(1)?;
        // Resolve both positions before changing either table.
        if index != u32_usize(last) {
            let moved = self.idx_find_slot(entries.last()?.hash, |v| v == last)?;
            self.idx_slot_set(moved, self.idx_slot_get(slot));
        }
        self.idx_remove_slot(slot);
        let removed = self.entries.remove_swap(index);
        Some((removed.key, removed.value))
    }

    /// Removes the entry at `index` in O(n), preserving insertion order of remaining entries.
    pub fn shift_remove_index(&mut self, index: usize) -> Option<(K, V)> {
        let hash = self.entries.as_slice().get(index)?.hash;
        let slot = self.idx_find_slot(hash, |v| u32_usize(v) == index)?;
        let from = self.idx_slot_get(slot);
        self.idx_remove_slot(slot);
        let removed = self.entries.remove_shift(index);
        let mut live = Live::over(self.idx_ctrl, self.idx_groups_usize(), u32_usize(self.idx_items));
        while let Some(slot) = live.next_in(self.idx_ctrl, self.idx_groups_usize()) {
            let cur = self.idx_slot_get(slot);
            if cur > from {
                self.idx_slot_set(slot, cur - 1);
            }
        }
        Some((removed.key, removed.value))
    }

    /// Keeps only entries where `keep(&k, &mut v)` returns `true`, preserving order.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let len = self.entries.len();
        // CompactVec restores its surviving prefix and unvisited suffix before this
        // guard runs, including when a predicate or an element destructor panics.
        let mut map = DropGuard::new(self, |map| {
            if map.entries.len() != len {
                map.relink();
            }
        });
        map.entries.retain_mut(|slot| keep(&slot.key, &mut slot.value));
    }

    /// Sorts entries by key in ascending order and relinks the index table.
    pub fn sort_keys(&mut self)
    where
        K: Ord,
    {
        // A panicking comparison can leave a partial permutation.
        let mut map = DropGuard::new(self, Self::relink);
        map.entries.as_mut_slice().sort_unstable_by(|a, b| a.key.cmp(&b.key));
    }

    /// Drops every entry and frees both buffers via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { entries, idx_ctrl, idx_groups, .. } = self;
        let _idx = DropGuard::new((idx_ctrl, idx_groups), |(c, g)| {
            // SAFETY: `c` was allocated via `raw::allocate::<u32, _>` in `alloc`.
            unsafe { raw::deallocate::<u32, _>(c, u32_usize(g), &alloc) };
        });
        entries.free();
    }

    /// Drops live entries without freeing backing memory (0 instructions when `!needs_drop::<(K, V)>()`).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { entries, .. } = self;
        entries.drop_in_bump();
    }
}

impl<'a, K, V, S> DropWith<Alloc<'a>> for OrderMap<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { entries, idx_ctrl, idx_groups, .. } = self;
        let _idx = DropGuard::new((idx_ctrl, idx_groups), |(c, g)| {
            // SAFETY: `c` was allocated via `raw::allocate::<u32, _>` in `cx`.
            unsafe { raw::deallocate::<u32, _>(c, u32_usize(g), &cx) };
        });
        entries.drop_with(cx);
    }
}

impl<'a, K, V, S> DropWith<Bump<'a>> for OrderMap<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { entries, .. } = self;
        entries.drop_with(cx);
    }
}

impl<'a, K, V, S> DropWith<Arena<'a>> for OrderMap<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { entries, .. } = self;
        entries.drop_with(cx);
    }
}

impl<K: Eq, V, S: KeyHash<K>> OrderMap<K, V, S> {
    #[inline]
    fn find_entry<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> (u64, Option<usize>)
    where
        S: KeyHash<Q>,
    {
        let hash = self.hasher.hash_for::<K>(key);
        let entries = self.entries.as_slice();
        let found = self
            .idx_find_slot(hash, |at| {
                entries.get(u32_usize(at)).is_some_and(|entry| key.equivalent(&entry.key))
            })
            .map(|slot| u32_usize(self.idx_slot_get(slot)));
        (hash, found)
    }

    pub fn try_insert_full(
        &mut self,
        key: K,
        value: V,
    ) -> Result<(usize, Option<V>), Refused<(K, V)>>
    using alloc: Alloc<'_>
    {
        let (hash, at) = self.find_entry(&key);
        if let Some(at) = at {
            if let Some(entry) = self.entries.as_mut_slice().get_mut(at) {
                return Ok((at, Some(blaze_own::replace_linear(&mut entry.value, value))));
            }
        }
        if let Err(why) = self.try_reserve(1) {
            return Err(Refused { value: (key, value), why });
        }
        let at = self.entries.len();
        let at_u32 = self.idx_items;
        self.entries.push(OrderSlot { hash, key, value });
        self.idx_insert_unique(hash, at_u32);
        Ok((at, None))
    }

    #[inline]
    #[track_caller]
    pub fn insert_full(&mut self, key: K, value: V) -> (usize, Option<V>) using alloc: Alloc<'_> {
        match self.try_insert_full(key, value) {
            Ok(res) => res,
            Err(refused) => fail(refused.why),
        }
    }

    #[inline]
    pub fn try_insert(&mut self, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>>
    using alloc: Alloc<'_>
    {
        self.try_insert_full(key, value).map(|(_, old)| old)
    }

    #[inline]
    #[track_caller]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> using alloc: Alloc<'_> {
        self.insert_full(key, value).1
    }

    #[inline]
    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        self.get_full(key).map(|(_, _, value)| value)
    }

    #[inline]
    pub fn get_mut<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<&mut V>
    where
        S: KeyHash<Q>,
    {
        let at = self.find_entry(key).1?;
        Some(&mut self.entries.as_mut_slice().get_mut(at)?.value)
    }

    #[inline]
    pub fn get_full<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<(usize, &K, &V)>
    where
        S: KeyHash<Q>,
    {
        let at = self.find_entry(key).1?;
        let slot = self.entries.as_slice().get(at)?;
        Some((at, &slot.key, &slot.value))
    }

    #[inline]
    pub fn get_index_of<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<usize>
    where
        S: KeyHash<Q>,
    {
        self.find_entry(key).1
    }

    #[inline]
    pub fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.find_entry(key).1.is_some()
    }

    #[inline]
    pub fn swap_remove<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<V>
    where
        S: KeyHash<Q>,
    {
        let at = self.find_entry(key).1?;
        self.swap_remove_index(at).map(|(_, v)| v)
    }

    #[inline]
    pub fn shift_remove<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<V>
    where
        S: KeyHash<Q>,
    {
        let at = self.find_entry(key).1?;
        self.shift_remove_index(at).map(|(_, v)| v)
    }
}

impl<K: PartialEq, V: PartialEq, S> PartialEq for OrderMap<K, V, S> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl<K: Eq, V: Eq, S> Eq for OrderMap<K, V, S> {}

/// Insertion-order iterator over `(&K, &V)` entries of an [`OrderMap`].
pub struct OrderIter<'a, K, V>(slice::Iter<'a, OrderSlot<K, V>>);

impl<'a, K, V> Iterator for OrderIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|s| (&s.key, &s.value))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K, V> DoubleEndedIterator for OrderIter<'_, K, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|s| (&s.key, &s.value))
    }
}

impl<K, V> ExactSizeIterator for OrderIter<'_, K, V> {}
impl<K, V> FusedIterator for OrderIter<'_, K, V> {}

/// Mutable insertion-order iterator over `(&K, &mut V)` entries of an [`OrderMap`].
pub struct OrderIterMut<'a, K, V>(slice::IterMut<'a, OrderSlot<K, V>>);

impl<'a, K, V> Iterator for OrderIterMut<'a, K, V> {
    type Item = (&'a K, &'a mut V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|s| (&s.key, &mut s.value))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K, V> DoubleEndedIterator for OrderIterMut<'_, K, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|s| (&s.key, &mut s.value))
    }
}

impl<K, V> ExactSizeIterator for OrderIterMut<'_, K, V> {}
impl<K, V> FusedIterator for OrderIterMut<'_, K, V> {}

impl<T> OrderSet<T, FixedState> {
    #[inline]
    pub const fn new() -> Self {
        Self { map: OrderMap::new() }
    }

    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { map: OrderMap::try_with_capacity(capacity)? })
    }

    #[inline]
    #[track_caller]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self { map: OrderMap::with_capacity(capacity) }
    }
}

impl<T, S> OrderSet<T, S> {
    #[inline]
    pub const fn with_hasher(hasher: S) -> Self {
        Self { map: OrderMap::with_hasher(hasher) }
    }

    #[inline]
    pub fn try_with_capacity_and_hasher(capacity: usize, hasher: S) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    {
        Ok(Self { map: OrderMap::try_with_capacity_and_hasher(capacity, hasher)? })
    }

    #[inline]
    #[track_caller]
    pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Self using alloc: Alloc<'_> {
        Self { map: OrderMap::with_capacity_and_hasher(capacity, hasher) }
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    #[inline(always)]
    pub fn capacity(&self) -> usize {
        self.map.capacity()
    }

    #[inline(always)]
    pub const fn hasher(&self) -> &S {
        self.map.hasher()
    }

    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        self.map.try_reserve(additional)
    }

    #[inline]
    #[track_caller]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        self.map.reserve(additional);
    }

    #[inline]
    pub fn clear(&mut self) {
        self.map.clear();
    }

    #[inline]
    pub fn get_index(&self, index: usize) -> Option<&T> {
        self.map.get_index(index).map(|(k, _)| k)
    }

    #[inline]
    pub fn first(&self) -> Option<&T> {
        self.map.first().map(|(k, _)| k)
    }

    #[inline]
    pub fn last(&self) -> Option<&T> {
        self.map.last().map(|(k, _)| k)
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.map.pop().map(|(k, ())| k)
    }

    #[inline]
    pub fn swap_remove_index(&mut self, index: usize) -> Option<T> {
        self.map.swap_remove_index(index).map(|(k, ())| k)
    }

    #[inline]
    pub fn shift_remove_index(&mut self, index: usize) -> Option<T> {
        self.map.shift_remove_index(index).map(|(k, ())| k)
    }

    #[inline]
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.map.retain(|k, ()| keep(k));
    }

    #[inline]
    pub fn sort(&mut self)
    where
        T: Ord,
    {
        self.map.sort_keys();
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &T> + DoubleEndedIterator + Clone {
        self.map.keys()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { map } = self;
        map.free();
    }

    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { map } = self;
        map.drop_in_bump();
    }
}

impl<T: Eq, S: KeyHash<T>> OrderSet<T, S> {
    #[inline]
    pub fn try_insert_full(&mut self, value: T) -> Result<(usize, bool), Refused<T>>
    using alloc: Alloc<'_>
    {
        match self.map.try_insert_full(value, ()) {
            Ok((idx, prev)) => Ok((idx, prev.is_none())),
            Err(Refused { value: (v, ()), why }) => Err(Refused { value: v, why }),
        }
    }

    #[inline]
    #[track_caller]
    pub fn insert_full(&mut self, value: T) -> (usize, bool) using alloc: Alloc<'_> {
        let (idx, prev) = self.map.insert_full(value, ());
        (idx, prev.is_none())
    }

    #[inline]
    pub fn try_insert(&mut self, value: T) -> Result<bool, Refused<T>> using alloc: Alloc<'_> {
        self.try_insert_full(value).map(|(_, added)| added)
    }

    #[inline]
    #[track_caller]
    pub fn insert(&mut self, value: T) -> bool using alloc: Alloc<'_> {
        self.insert_full(value).1
    }

    #[inline]
    pub fn contains<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.contains_key(value)
    }

    #[inline]
    pub fn get<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> Option<&T>
    where
        S: KeyHash<Q>,
    {
        self.map.get_full(value).map(|(_, k, _)| k)
    }

    #[inline]
    pub fn get_index_of<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> Option<usize>
    where
        S: KeyHash<Q>,
    {
        self.map.get_index_of(value)
    }

    #[inline]
    pub fn swap_remove<Q: ?Sized + Equivalent<T>>(&mut self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.swap_remove(value).is_some()
    }

    #[inline]
    pub fn shift_remove<Q: ?Sized + Equivalent<T>>(&mut self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.shift_remove(value).is_some()
    }
}

impl<'a, T, S> DropWith<Alloc<'a>> for OrderSet<T, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { map } = self;
        map.drop_with(cx);
    }
}

impl<'a, T, S> DropWith<Bump<'a>> for OrderSet<T, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { map } = self;
        map.drop_with(cx);
    }
}

impl<'a, T, S> DropWith<Arena<'a>> for OrderSet<T, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { map } = self;
        map.drop_with(cx);
    }
}

impl<T: PartialEq, S> PartialEq for OrderSet<T, S> {
    fn eq(&self, other: &Self) -> bool {
        self.map == other.map
    }
}

impl<T: Eq, S> Eq for OrderSet<T, S> {}

// =================================================================================================
// cap::shared::{Map, Set} — zero-stored-allocator sharded concurrent tables
// =================================================================================================

/// Zero-stored-allocator capability-threaded concurrent sharded hash tables (`shared::Map<K, V, S>`
/// and `shared::Set<T, S>`), replacing `SharedMap`, `SharedSet`, and `SharedByHash`.
///
/// Each of the [`SHARDS`] shards is isolated on its own 128-byte cache line (Rule 86) and backed
/// by a zero-stored-allocator [`super::Map<K, V, S>`] guarded by a bounded spinlock (Rule 18).
pub mod shared {
    #[cfg(target_pointer_width = "64")]
    use super::size_of;
    use super::{
        Alloc, AllocFailure, Allocator, Arena, AtomicBool, AtomicUsize, Bump, Compact, DropGuard,
        DropWith, Equivalent, FixedState, KeyHash, Layout, NonNull, Ordering, PhantomData, Refused,
        UnsafeCell, WHAT, fail, hint, mem, raw, slice, u32_usize,
    };

    /// Number of cache-line-isolated shards per concurrent table (power of two).
    pub const SHARDS: usize = 64;
    const _: () = assert!(SHARDS.is_power_of_two() && SHARDS >= 2);

    /// Maximum spin iterations before turning a stuck lock into a loud failure (Rule 18).
    const MAX_LOCK_SPINS: u32 = 1_000_000;

    #[repr(align(128))]
    struct Shard<K, V, S> {
        locked: AtomicBool,
        map: UnsafeCell<Compact<K, V, S, false>>,
    }

    struct ShardGuard<'a, K, V, S> {
        shard: &'a Shard<K, V, S>,
        count: Option<(&'a AtomicUsize, usize)>,
    }

    impl<'a, K, V, S> ShardGuard<'a, K, V, S> {
        #[inline]
        fn lock(shard: &'a Shard<K, V, S>) -> Self {
            for _ in 0..MAX_LOCK_SPINS {
                if shard
                    .locked
                    .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                    .is_ok()
                {
                    return Self { shard, count: None };
                }
                hint::spin_loop();
            }
            panic!("blaze_hash::cap::shared: shard lock exceeded bounded spin limit");
        }

        #[inline]
        fn map_ref(&self) -> &super::Map<K, V, S> {
            // SAFETY: super::Map is a single-field repr(C) wrapper around this Compact
            // at offset zero. The guard holds the shard lock for the borrow.
            unsafe { &*self.shard.map.get().cast::<super::Map<K, V, S>>() }
        }

        #[inline]
        fn map_mut(&mut self) -> &mut super::Map<K, V, S> {
            // SAFETY: same layout as in map_ref, exclusive access via lock and `&mut self`.
            unsafe { &mut *self.shard.map.get().cast::<super::Map<K, V, S>>() }
        }

        #[inline]
        fn lock_for_update(shard: &'a Shard<K, V, S>, total: &'a AtomicUsize) -> Self {
            let mut guard = Self::lock(shard);
            guard.count = Some((total, guard.map_ref().len()));
            guard
        }
    }

    impl<K, V, S> Drop for ShardGuard<'_, K, V, S> {
        #[inline]
        fn drop(&mut self) {
            // Commit the count before unlocking, including on callback or destructor
            // unwind. Entry access synchronizes through the shard lock.
            if let Some((total, before)) = self.count {
                let after = self.map_ref().len();
                if after > before {
                    total.fetch_add(after - before, Ordering::Relaxed);
                } else if after < before {
                    total.fetch_sub(before - after, Ordering::Relaxed);
                }
            }
            self.shard.locked.store(false, Ordering::Release);
        }
    }

    /// Zero-stored-allocator sharded concurrent hash map (`16 B` header with a ZST hasher,
    /// `Option<Self>` = `16 B`). Replaces `SharedMap`, `SharedByHash`, and `shared::Map<K,V,S,A,L>`.
    #[blaze::linear]
    pub struct Map<K, V, S = FixedState> {
        shards: NonNull<Shard<K, V, S>>,
        approx_len: AtomicUsize,
        hasher: S,
        _owns: PhantomData<(K, V)>,
    }

    /// Zero-stored-allocator sharded concurrent hash set (`16 B` header with a ZST hasher):
    /// thin wrapper over [`Map<T, (), S>`]. Replaces `SharedSet` and `shared::Set<T,S,A,L>`.
    #[blaze::linear]
    pub struct Set<T, S = FixedState> {
        map: Map<T, (), S>,
    }

    #[cfg(target_pointer_width = "64")]
    const _: () = assert!(size_of::<Map<u64, u32>>() == 16);
    #[cfg(target_pointer_width = "64")]
    const _: () = assert!(size_of::<Option<Map<u64, u32>>>() == 16);
    #[cfg(target_pointer_width = "64")]
    const _: () = assert!(size_of::<Set<u64>>() == 16);
    #[cfg(target_pointer_width = "64")]
    const _: () = assert!(size_of::<Option<Set<u64>>>() == 16);

    // SAFETY: the array is uniquely owned and all its keys, values and hashers are Send.
    unsafe impl<K: Send + Sync, V: Send + Sync, S: Send + Sync> Send for Map<K, V, S> {}
    // SAFETY: Acquire/Release shard locks serialize access to Send contents. The outer
    // hasher is Sync and the relaxed count is atomic and never authorizes entry access.
    unsafe impl<K: Send + Sync, V: Send + Sync, S: Send + Sync> Sync for Map<K, V, S> {}

    #[inline]
    fn shards_layout<K, V, S>() -> Result<Layout, AllocFailure> {
        raw::layout_for(
            Layout::array::<Shard<K, V, S>>(SHARDS),
            AllocFailure::CapacityOverflow { what: WHAT, len: 0, additional: SHARDS },
        )
    }

    impl<K, V> Map<K, V, FixedState> {
        #[inline]
        pub fn try_new() -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
            Self::try_with_hasher(FixedState)
        }

        #[inline]
        #[track_caller]
        pub fn new() -> Self using alloc: Alloc<'_> {
            Self::with_hasher(FixedState)
        }

        #[inline]
        pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure>
        using alloc: Alloc<'_>
        where
            K: Eq,
            FixedState: KeyHash<K>,
        {
            Self::try_with_capacity_and_hasher(capacity, FixedState)
        }

        #[inline]
        #[track_caller]
        pub fn with_capacity(capacity: usize) -> Self
        using alloc: Alloc<'_>
        where
            K: Eq,
            FixedState: KeyHash<K>,
        {
            Self::with_capacity_and_hasher(capacity, FixedState)
        }
    }

    impl<K, V, S: Clone> Map<K, V, S> {
        /// Allocates a sharded concurrent map on `hasher` from `using alloc: Alloc<'_>`.
        pub fn try_with_hasher(hasher: S) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
            Self::try_init_shards(hasher, |_| Ok(()))
        }

        fn try_init_shards(
            hasher: S,
            init: impl FnOnce(&[Shard<K, V, S>]) -> Result<(), AllocFailure>,
        ) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
            let layout = shards_layout::<K, V, S>()?;
            let block = alloc
                .allocate(layout)
                .map_err(|core::alloc::AllocError| AllocFailure::Refused { what: WHAT, layout })?;
            let shards: NonNull<Shard<K, V, S>> = block.cast();
            let mut initialized = DropGuard::new(0usize, |count| {
                // SAFETY: this unpublished array belongs to alloc. Only the counted prefix
                // has initialized shard states if cloning or reserving a shard fails.
                unsafe { free_shared_shards(shards, count, Some(&alloc)) };
            });
            for i in 0..SHARDS {
                let shard = Shard {
                    locked: AtomicBool::new(false),
                    map: UnsafeCell::new(Compact::new(hasher.clone())),
                };
                // SAFETY: `i < SHARDS` lies within the freshly allocated shard array.
                unsafe { shards.as_ptr().add(i).write(shard) };
                *initialized += 1;
            }
            // SAFETY: the guard owns all SHARDS initialized above until reservation succeeds.
            init(unsafe { slice::from_raw_parts(shards.as_ptr(), SHARDS) })?;
            let _ = DropGuard::dismiss(initialized);
            Ok(Self { shards, approx_len: AtomicUsize::new(0), hasher, _owns: PhantomData })
        }

        #[inline]
        #[track_caller]
        pub fn with_hasher(hasher: S) -> Self using alloc: Alloc<'_> {
            match Self::try_with_hasher(hasher) {
                Ok(m) => m,
                Err(err) => fail(err),
            }
        }

        pub fn try_with_capacity_and_hasher(
            capacity: usize,
            hasher: S,
        ) -> Result<Self, AllocFailure>
        using alloc: Alloc<'_>
        where
            K: Eq,
            S: KeyHash<K>,
        {
            Self::try_init_shards(hasher, |shards| {
                if capacity > 0 {
                    let per_shard = crate::raw::groups_needed(capacity, SHARDS);
                    for shard in shards {
                        ShardGuard::lock(shard).map_mut().try_reserve(per_shard)?;
                    }
                }
                Ok(())
            })
        }

        #[inline]
        #[track_caller]
        pub fn with_capacity_and_hasher(capacity: usize, hasher: S) -> Self
        using alloc: Alloc<'_>
        where
            K: Eq,
            S: KeyHash<K>,
        {
            match Self::try_with_capacity_and_hasher(capacity, hasher) {
                Ok(m) => m,
                Err(err) => fail(err),
            }
        }
    }

    impl<K, V, S> Map<K, V, S> {
        #[inline]
        fn shard_slice(&self) -> &[Shard<K, V, S>] {
            // SAFETY: `self.shards` points to `SHARDS` initialized shards live for `&self`.
            unsafe { slice::from_raw_parts(self.shards.as_ptr(), SHARDS) }
        }

        #[inline]
        fn shard_for_hash(&self, hash: u64) -> &Shard<K, V, S> {
            // The high log2(SHARDS) bits fit in usize on every target.
            let idx = usize::try_from(hash >> (u64::BITS - SHARDS.trailing_zeros()))
                .unwrap_or_else(|_| fail(AllocFailure::CapacityOverflow { what: WHAT, len: SHARDS, additional: 1 }));
            match self.shard_slice().get(idx) {
                Some(shard) => shard,
                None => fail(AllocFailure::CapacityOverflow { what: WHAT, len: SHARDS, additional: 1 }),
            }
        }

        /// Read one snapshot. Summing separately sampled shards can report zero
        /// even if a concurrent insert precedes removal of the last old entry.
        pub fn len(&self) -> usize {
            self.approx_len.load(Ordering::Relaxed)
        }

        /// O(1) approximate entry count.
        #[inline]
        pub fn approx_len(&self) -> usize {
            self.len()
        }

        #[inline]
        pub fn is_empty(&self) -> bool {
            self.len() == 0
        }

        #[inline]
        pub const fn hasher(&self) -> &S {
            &self.hasher
        }

        /// Visits every entry shard-by-shard under each shard's lock.
        pub fn for_each(&self, mut visit: impl FnMut(&K, &V)) {
            for shard in self.shard_slice() {
                let guard = ShardGuard::lock(shard);
                for (k, v) in guard.map_ref().iter() {
                    visit(k, v);
                }
            }
        }

        /// Keeps only entries where `keep(&k, &mut v)` returns `true`.
        pub fn retain(&self, mut keep: impl FnMut(&K, &mut V) -> bool) {
            for shard in self.shard_slice() {
                let mut guard = ShardGuard::lock_for_update(shard, &self.approx_len);
                guard.map_mut().retain(&mut keep);
            }
        }

        /// Clears all entries from every shard while keeping backing allocations.
        pub fn clear(&self) {
            for shard in self.shard_slice() {
                let mut guard = ShardGuard::lock_for_update(shard, &self.approx_len);
                guard.map_mut().clear();
            }
        }

        /// Frees every shard's table and the shard array via `using alloc: Alloc<'_>`.
        #[inline]
        #[blaze::consumes]
        pub fn free(self) using alloc: Alloc<'_> {
            let Self { shards, .. } = self;
            // SAFETY: `self` is consumed exclusively; every shard and the array belong to `alloc`.
            unsafe { free_shared_shards(shards, SHARDS, Some(&alloc)) };
        }

        /// Drops live entries across shards without freeing backing memory (0 instructions when
        /// `!needs_drop::<(K, V)>()`).
        #[inline]
        #[blaze::consumes]
        pub fn drop_in_bump(self) {
            let Self { shards, .. } = self;
            // SAFETY: `self` is consumed exclusively; bump arena reclaims slabs in O(1).
            unsafe { free_shared_shards(shards, SHARDS, None) };
        }
    }

    /// # Safety
    /// Transfer exclusive ownership of a full-sized array with exactly its first
    /// `initialized <= SHARDS` shards live. The array and slabs belong to the supplied
    /// allocator, or to an arena that will reclaim their storage when `alloc` is None.
    #[inline]
    unsafe fn free_shared_shards<K, V, S>(
        shards: NonNull<Shard<K, V, S>>,
        initialized: usize,
        alloc: Option<&Alloc<'_>>,
    ) {
        if alloc.is_none() && !mem::needs_drop::<(K, V)>() && !mem::needs_drop::<S>() {
            return;
        }
        let _array = DropGuard::new(alloc, |alloc| {
            if let Some(a) = alloc {
                let layout = match shards_layout::<K, V, S>() {
                    Ok(layout) => layout,
                    Err(err) => fail(err),
                };
                // SAFETY: the caller transfers the full array allocated in a, even for a prefix.
                unsafe { a.deallocate(shards.cast(), layout) };
            }
        });
        raw::finish_on_unwind(initialized, |remaining| {
            while *remaining != 0 {
                *remaining -= 1;
                // SAFETY: this shard just left the exclusively owned initialized prefix.
                let shard = unsafe { shards.as_ptr().add(*remaining).read() };
                let Compact { ctrl, groups, items, hasher, .. } = shard.map.into_inner();
                let slab = DropGuard::new((ctrl, u32_usize(groups), u32_usize(items)), |(c, g, n)| {
                    // SAFETY: the moved shard owns n live entries in g groups. Its slab
                    // belongs to the supplied allocator or will be reclaimed by the arena.
                    unsafe {
                        match alloc {
                            Some(a) => super::free_parts::<K, V>(c, g, n, a),
                            None => super::drop_live_entries::<K, V>(c, g, n),
                        }
                    }
                });
                drop(hasher);
                drop(slab);
            }
        });
    }

    impl<'a, K, V, S> DropWith<Alloc<'a>> for Map<K, V, S> {
        #[inline]
        #[blaze::consumes]
        fn drop_with(self, cx: Alloc<'a>) {
            let Self { shards, .. } = self;
            // SAFETY: `self` is consumed exclusively; shards were allocated in `cx`.
            unsafe { free_shared_shards(shards, SHARDS, Some(&cx)) };
        }
    }

    impl<'a, K, V, S> DropWith<Bump<'a>> for Map<K, V, S> {
        #[inline]
        #[blaze::consumes]
        fn drop_with(self, _cx: Bump<'a>) {
            let Self { shards, .. } = self;
            // SAFETY: `self` is consumed exclusively; bump arena reclaims memory in O(1).
            unsafe { free_shared_shards(shards, SHARDS, None) };
        }
    }

    impl<'a, K, V, S> DropWith<Arena<'a>> for Map<K, V, S> {
        #[inline]
        #[blaze::consumes]
        fn drop_with(self, _cx: Arena<'a>) {
            let Self { shards, .. } = self;
            // SAFETY: `self` is consumed exclusively; arena reclaims memory in O(1).
            unsafe { free_shared_shards(shards, SHARDS, None) };
        }
    }

    impl<K: Eq, V, S: KeyHash<K>> Map<K, V, S> {
        #[inline]
        fn hash_of<Q: ?Sized>(&self, key: &Q) -> u64
        where
            S: KeyHash<Q>,
        {
            self.hasher.hash_for::<K>(key)
        }

        pub fn try_insert(&self, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>>
        using alloc: Alloc<'_>
        {
            let hash = self.hash_of(&key);
            let shard = self.shard_for_hash(hash);
            let mut guard = ShardGuard::lock_for_update(shard, &self.approx_len);
            guard.map_mut().try_insert(key, value)
        }

        #[inline]
        #[track_caller]
        pub fn insert(&self, key: K, value: V) -> Option<V> using alloc: Alloc<'_> {
            match self.try_insert(key, value) {
                Ok(prev) => prev,
                Err(refused) => fail(refused.why),
            }
        }

        #[inline]
        pub fn get_with<Q: ?Sized + Equivalent<K>, R>(
            &self,
            key: &Q,
            f: impl FnOnce(&V) -> R,
        ) -> Option<R>
        where
            S: KeyHash<Q>,
        {
            let hash = self.hash_of(key);
            let guard = ShardGuard::lock(self.shard_for_hash(hash));
            guard.map_ref().get(key).map(f)
        }

        #[inline]
        pub fn get_cloned<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<V>
        where
            S: KeyHash<Q>,
            V: Clone,
        {
            self.get_with(key, Clone::clone)
        }

        #[inline]
        pub fn get_mut_with<Q: ?Sized + Equivalent<K>, R>(
            &self,
            key: &Q,
            f: impl FnOnce(&mut V) -> R,
        ) -> Option<R>
        where
            S: KeyHash<Q>,
        {
            let hash = self.hash_of(key);
            let mut guard = ShardGuard::lock(self.shard_for_hash(hash));
            guard.map_mut().get_mut(key).map(f)
        }

        pub fn try_get_or_insert_with<Q: ?Sized + Equivalent<K>, R>(
            &self,
            key: &Q,
            make: impl FnOnce(&Q) -> (K, V),
            f: impl FnOnce(&mut V) -> R,
        ) -> Result<R, AllocFailure>
        using alloc: Alloc<'_>
        where
            S: KeyHash<Q>,
        {
            let hash = self.hash_of(key);
            let mut guard = ShardGuard::lock_for_update(self.shard_for_hash(hash), &self.approx_len);
            let val = guard.map_mut().try_get_or_insert_with(key, make)?;
            Ok(f(val))
        }

        #[inline]
        #[track_caller]
        pub fn get_or_insert_with<Q: ?Sized + Equivalent<K>, R>(
            &self,
            key: &Q,
            make: impl FnOnce(&Q) -> (K, V),
            f: impl FnOnce(&mut V) -> R,
        ) -> R
        using alloc: Alloc<'_>
        where
            S: KeyHash<Q>,
        {
            match self.try_get_or_insert_with(key, make, f) {
                Ok(out) => out,
                Err(err) => fail(err),
            }
        }

        #[inline]
        pub fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
        where
            S: KeyHash<Q>,
        {
            let hash = self.hash_of(key);
            let guard = ShardGuard::lock(self.shard_for_hash(hash));
            guard.map_ref().contains_key(key)
        }

        #[inline]
        pub fn remove<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<V>
        where
            S: KeyHash<Q>,
        {
            self.remove_entry(key).map(|(_, v)| v)
        }

        pub fn remove_entry<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<(K, V)>
        where
            S: KeyHash<Q>,
        {
            let hash = self.hash_of(key);
            let mut guard = ShardGuard::lock_for_update(self.shard_for_hash(hash), &self.approx_len);
            guard.map_mut().remove_entry(key)
        }
    }

    impl<T> Set<T, FixedState> {
        #[inline]
        pub fn try_new() -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
            Ok(Self { map: Map::try_new()? })
        }

        #[inline]
        #[track_caller]
        pub fn new() -> Self using alloc: Alloc<'_> {
            Self { map: Map::new() }
        }

        #[inline]
        pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure>
        using alloc: Alloc<'_>
        where
            T: Eq,
            FixedState: KeyHash<T>,
        {
            Ok(Self { map: Map::try_with_capacity(capacity)? })
        }

        #[inline]
        #[track_caller]
        pub fn with_capacity(capacity: usize) -> Self
        using alloc: Alloc<'_>
        where
            T: Eq,
            FixedState: KeyHash<T>,
        {
            Self { map: Map::with_capacity(capacity) }
        }
    }

    impl<T, S: Clone> Set<T, S> {
        #[inline]
        pub fn try_with_hasher(hasher: S) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
            Ok(Self { map: Map::try_with_hasher(hasher)? })
        }

        #[inline]
        #[track_caller]
        pub fn with_hasher(hasher: S) -> Self using alloc: Alloc<'_> {
            Self { map: Map::with_hasher(hasher) }
        }
    }

    impl<T, S> Set<T, S> {
        #[inline]
        pub fn len(&self) -> usize {
            self.map.len()
        }

        #[inline]
        pub fn approx_len(&self) -> usize {
            self.map.approx_len()
        }

        #[inline]
        pub fn is_empty(&self) -> bool {
            self.map.is_empty()
        }

        #[inline]
        pub const fn hasher(&self) -> &S {
            self.map.hasher()
        }

        #[inline]
        pub fn clear(&self) {
            self.map.clear();
        }

        #[inline]
        pub fn retain(&self, mut keep: impl FnMut(&T) -> bool) {
            self.map.retain(|k, ()| keep(k));
        }

        #[inline]
        pub fn for_each(&self, mut visit: impl FnMut(&T)) {
            self.map.for_each(|k, ()| visit(k));
        }

        #[inline]
        #[blaze::consumes]
        pub fn free(self) using alloc: Alloc<'_> {
            let Self { map } = self;
            map.free();
        }

        #[inline]
        #[blaze::consumes]
        pub fn drop_in_bump(self) {
            let Self { map } = self;
            map.drop_in_bump();
        }
    }

    impl<T: Eq, S: KeyHash<T>> Set<T, S> {
        #[inline]
        pub fn try_insert(&self, value: T) -> Result<bool, Refused<T>> using alloc: Alloc<'_> {
            match self.map.try_insert(value, ()) {
                Ok(prev) => Ok(prev.is_none()),
                Err(Refused { value: (v, ()), why }) => Err(Refused { value: v, why }),
            }
        }

        #[inline]
        #[track_caller]
        pub fn insert(&self, value: T) -> bool using alloc: Alloc<'_> {
            self.map.insert(value, ()).is_none()
        }

        #[inline]
        pub fn contains<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> bool
        where
            S: KeyHash<Q>,
        {
            self.map.contains_key(value)
        }

        #[inline]
        pub fn remove<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> bool
        where
            S: KeyHash<Q>,
        {
            self.map.remove(value).is_some()
        }

        #[inline]
        pub fn take<Q: ?Sized + Equivalent<T>>(&self, value: &Q) -> Option<T>
        where
            S: KeyHash<Q>,
        {
            self.map.remove_entry(value).map(|(k, ())| k)
        }
    }

    impl<'a, T, S> DropWith<Alloc<'a>> for Set<T, S> {
        #[inline]
        #[blaze::consumes]
        fn drop_with(self, cx: Alloc<'a>) {
            let Self { map } = self;
            map.drop_with(cx);
        }
    }

    impl<'a, T, S> DropWith<Bump<'a>> for Set<T, S> {
        #[inline]
        #[blaze::consumes]
        fn drop_with(self, cx: Bump<'a>) {
            let Self { map } = self;
            map.drop_with(cx);
        }
    }

    impl<'a, T, S> DropWith<Arena<'a>> for Set<T, S> {
        #[inline]
        #[blaze::consumes]
        fn drop_with(self, cx: Arena<'a>) {
            let Self { map } = self;
            map.drop_with(cx);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::bounded;
    use core::{cell::Cell, mem::size_of};

    use blaze_own::{
        Alloc, AllocFailure, DropWith, Erased, Inline, Provide,
        testing::{Counting, FailAt, every_failure, heap},
    };

    use crate::{
        BuildKeyHasher,
        cap::{Entry, Map, Set},
    };

    fn run_map_roundtrip() -> (bool, usize, u32) using alloc: Alloc<'_> {
        let mut map: Map<u64, u32> = Map::with_capacity(8);
        for i in 0u64..128 {
            assert_eq!(map.insert(i, bounded::<u32>(i * 3)), None);
        }
        for i in 0u64..128 {
            assert_eq!(map.get(&i), Some(&bounded::<u32>(i * 3)));
            if i % 2 == 0 {
                assert_eq!(map.insert(i, bounded::<u32>(i * 7)), Some(bounded::<u32>(i * 3)));
            }
        }
        // Entry API: existing + vacant.
        match map.entry(2) {
            Entry::Occupied(mut o) => {
                assert_eq!(*o.get(), 14);
                *o.get_mut() = 200;
            }
            Entry::Vacant(_) => panic!("key 2 must exist"),
        }
        *map.entry(999).or_insert(555) += 1;
        assert_eq!(map.get(&999), Some(&556));

        // get_or_insert_with: hit + miss.
        let v_hit = map.get_or_insert_with(&999, |&k| (k, 0));
        assert_eq!(*v_hit, 556);
        let v_miss = map.get_or_insert_with(&1000, |&k| (k, 777));
        assert_eq!(*v_miss, 777);

        for i in (0u64..128).step_by(3) {
            assert!(map.remove(&i).is_some());
            assert!(!map.contains_key(&i));
        }
        map.retain(|_, v| *v % 5 != 0);
        let cloned = map.clone_in();
        let eq = map.eq(&cloned);
        cloned.free();

        map.shrink_to_fit();
        let len = map.len();
        let sum: u32 = map.values().copied().sum();
        map.clear();
        assert!(map.is_empty());
        map.free();
        (eq, len, sum)
    }

    fn run_set_roundtrip() -> (bool, usize) using alloc: Alloc<'_> {
        let mut set: Set<u64> = Set::with_capacity(4);
        for i in 0u64..64 {
            assert!(set.insert(i));
            assert!(!set.insert(i));
        }
        assert_eq!(set.replace(10), Some(10));
        assert!(set.remove(&5));
        assert_eq!(set.take(&6), Some(6));
        set.retain(|&x| x % 2 == 0);
        let copy = set.clone_in();
        let eq = set.eq(&copy);
        copy.free();
        let len = set.len();
        set.free();
        (eq, len)
    }

    fn run_fallible_growth() -> Result<usize, AllocFailure> using alloc: Alloc<'_> {
        let mut map: Map<u64, u32> = Map::new();
        for i in 0u64..48 {
            if let Err(refused) = map.try_insert(i, bounded::<u32>(i)) {
                map.free();
                return Err(refused.why);
            }
        }
        let n = map.len();
        map.free();
        Ok(n)
    }

    #[test]
    fn occupied_set_replacement_needs_no_growth() {
        #[derive(Debug, Eq)]
        struct Key(usize, bool);

        impl PartialEq for Key {
            fn eq(&self, other: &Self) -> bool {
                self.0 == other.0
            }
        }

        // Pack the first probe group. Removing key 0 would leave a tombstone
        // and require growth to put the replacement back.
        impl core::hash::Hash for Key {
            fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
                state.write_u8(0);
            }
        }

        let failing = FailAt::never(heap().alloc());
        let erased = Erased::new(&failing);
        with alloc = erased.provide() {
            let mut cap: Set<Key> = Set::with_capacity(14);
            let mut owned: crate::HashSet<Key, _> = crate::Set::with_capacity_in(14, &failing);
            let n = cap.capacity();
            assert_eq!(n, owned.capacity());
            for i in 0..n {
                assert!(cap.insert(Key(i, false)));
                assert!(owned.insert(Key(i, false)));
            }
            let next = failing.seen();
            failing.fail_at(next);
            assert!(matches!(cap.try_replace(Key(0, true)), Ok(Some(Key(_, false)))));
            assert!(matches!(owned.replace(Key(0, true)), Some(Key(_, false))));
            assert_eq!(failing.seen(), next);
            assert!(cap.try_replace(Key(n, true)).is_err());
            failing.fail_at(failing.seen());
            assert!(owned.try_replace(Key(n, true)).is_err());
            assert!(matches!(cap.get(&Key(0, false)), Some(Key(_, true))));
            assert!(matches!(owned.get(&Key(0, false)), Some(Key(_, true))));
            assert_eq!(cap.len(), n);
            assert_eq!(owned.len(), n);
            cap.free();
        }
    }

    #[test]
    fn cap_map_and_set_layout_zero_stored_allocator() {
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(size_of::<Map<u64, u32>>(), 24);
            assert_eq!(size_of::<Option<Map<u64, u32>>>(), 24);
            assert_eq!(size_of::<Map<[u8; 32], u32, BuildKeyHasher>>(), 24);
            assert_eq!(size_of::<Set<u64>>(), 24);
            assert_eq!(size_of::<Option<Set<u64>>>(), 24);
        }
    }

    #[test]
    fn cap_map_and_set_using_alloc_zero_leaks() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let ((map_eq, map_len, _), (set_eq, set_len)) = with alloc = erased.provide() {
            (run_map_roundtrip(), run_set_roundtrip())
        };
        assert!(map_eq);
        assert!(map_len > 0);
        assert!(set_eq);
        assert!(set_len > 0);
        assert_eq!(counting.live(), 0);
        assert_eq!(counting.live_bytes(), 0);
    }

    struct DropCount<'a>(&'a Cell<u32>);

    impl Drop for DropCount<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    #[test]
    fn cap_map_drop_in_bump_runs_element_destructors_without_dealloc() {
        let drops = Cell::new(0u32);
        let mut inline = Inline::<4096>::new();
        {
            let erased = Erased::new(&inline);
            with alloc = erased.handle() {
                let mut map: Map<u32, DropCount<'_>> = Map::new();
                for i in 0..16u32 {
                    map.insert(i, DropCount(&drops));
                }
                assert_eq!(drops.get(), 0);
                map.drop_in_bump();
            }
            assert_eq!(drops.get(), 16);
            assert!(inline.used() > 0);
        }
        inline.reset();
        assert_eq!(inline.used(), 0);
    }

    #[test]
    fn cap_map_drop_with_alloc_frees_all_memory() {
        let counting = Counting::new(heap().alloc());
        let erased = Erased::new(&counting);
        let handle = erased.handle();
        let map = with alloc = handle {
            let mut m: Map<u64, u64> = Map::with_capacity(16);
            for i in 0..20u64 {
                m.insert(i, i * 2);
            }
            m
        };
        assert!(counting.live() > 0);
        map.drop_with(handle);
        assert_eq!(counting.live(), 0);
        assert_eq!(counting.live_bytes(), 0);
    }

    #[test]
    fn cap_map_every_allocation_failure_leaves_zero_leaks() {
        let base = heap().alloc();
        let events = match every_failure(&base, |a| -> Result<(), AllocFailure> {
            let erased = Erased::new(a);
            let n = with alloc = erased.handle() {
                run_fallible_growth()?
            };
            assert_eq!(n, 48);
            Ok(())
        }) {
            Ok(events) => events,
            Err(error) => panic!("every allocation failure must leave zero leaks: {error:?}"),
        };
        assert!(events >= 3);
    }

    // ---------------------------------------------------------------------------------------------
    // Wave 2 OrderMap, OrderSet, shared::Map, and shared::Set tests
    // ---------------------------------------------------------------------------------------------

    #[test]
    fn cap_order_map_and_set_insertion_order_removal_and_drop_with() {
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(size_of::<crate::cap::OrderMap<u64, u32>>(), 40);
            assert_eq!(size_of::<Option<crate::cap::OrderMap<u64, u32>>>(), 40);
            assert_eq!(size_of::<crate::cap::OrderSet<u64>>(), 40);
            assert_eq!(size_of::<Option<crate::cap::OrderSet<u64>>>(), 40);
        }

        {
            let counting = Counting::new(heap().alloc());
            let erased = Erased::new(&counting);
            let handle = erased.handle();

            with alloc = handle {
                let mut map = crate::cap::OrderMap::<u32, u32>::with_capacity(4);
                let keys = [30u32, 10, 50, 20, 40];
                for (idx, &k) in keys.iter().enumerate() {
                    let (pos, old) = map.insert_full(k, k * 10);
                    assert_eq!(pos, idx);
                    assert_eq!(old, None);
                }
                // Updating an existing key preserves its original position.
                assert_eq!(map.insert_full(10, 999), (1, Some(100)));
                assert_eq!(map.get(&10), Some(&999));
                assert_eq!(map.get_index(1), Some((&10, &999)));

                // Exact insertion order preserved.
                let mut seen = blaze_own::cap::Vec::<u32>::new();
                for (&k, _) in map.iter() {
                    seen.push(k);
                }
                assert_eq!(seen.as_slice(), &[30, 10, 50, 20, 40]);
                seen.free();

                // shift_remove preserves order of remaining keys.
                assert_eq!(map.shift_remove(&50), Some(500));
                let mut after_shift = blaze_own::cap::Vec::<u32>::new();
                for (&k, _) in map.iter() {
                    after_shift.push(k);
                }
                assert_eq!(after_shift.as_slice(), &[30, 10, 20, 40]);
                after_shift.free();

                // swap_remove replaces removed slot with last entry in O(1).
                assert_eq!(map.swap_remove(&30), Some(300));
                assert_eq!(map.get_index(0), Some((&40, &400)));
                assert_eq!(map.get(&40), Some(&400));
                assert_eq!(map.get_index_of(&40), Some(0));

                // sort_keys reorders deterministically and updates index links.
                map.sort_keys();
                assert_eq!(map.first(), Some((&10, &999)));
                assert_eq!(map.last(), Some((&40, &400)));
                assert_eq!(map.get(&20), Some(&200));

                map.drop_with(handle);

                // OrderSet roundtrip + DropWith.
                let mut set = crate::cap::OrderSet::<u32>::new();
                assert!(set.insert(3));
                assert!(set.insert(1));
                assert!(set.insert(2));
                assert!(!set.insert(1));
                assert_eq!(set.get_index(0), Some(&3));
                assert_eq!(set.get_index(1), Some(&1));
                assert_eq!(set.get_index(2), Some(&2));
                assert!(set.shift_remove(&1));
                assert_eq!(set.get_index(1), Some(&2));
                assert_eq!(set.pop(), Some(2));
                assert_eq!(set.len(), 1);
                set.drop_with(handle);
            };
            counting.assert_empty();
        }

        // DropWith<Bump>: drops Drop values without calling deallocate.
        let drops = Cell::new(0u32);
        let mut inline = Inline::<4096>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            with alloc = erased_bump.handle() {
                let mut m = crate::cap::OrderMap::new();
                for i in 0..12u32 {
                    m.insert(i, DropCount(&drops));
                }
                m.drop_with(bump);
            };
            assert_eq!(drops.get(), 12);
            assert!(inline.used() > 0);
        }
        inline.reset();
    }

    #[test]
    fn cap_shared_map_and_set_ops_drop_with_and_bump_elision() {
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(size_of::<crate::cap::shared::Map<u64, u32>>(), 16);
            assert_eq!(size_of::<Option<crate::cap::shared::Map<u64, u32>>>(), 16);
            assert_eq!(size_of::<crate::cap::shared::Set<u64>>(), 16);
            assert_eq!(size_of::<Option<crate::cap::shared::Set<u64>>>(), 16);
        }

        {
            let counting = Counting::new(heap().alloc());
            let erased = Erased::new(&counting);
            let handle = erased.handle();

            with alloc = handle {
                let map = crate::cap::shared::Map::<u64, u32>::with_capacity(128);
                for i in 0u64..200 {
                    assert_eq!(map.insert(i, bounded::<u32>(i * 4)), None);
                }
                assert_eq!(map.len(), 200);
                assert_eq!(map.approx_len(), 200);
                assert_eq!(map.get_cloned(&42), Some(168));
                assert_eq!(map.insert(42, 999), Some(168));
                assert_eq!(map.get_with(&42, |&v| v + 1), Some(1000));
                let val = map.get_or_insert_with(&777, |&k| (k, 50), |v| {
                    *v += 5;
                    *v
                });
                assert_eq!(val, 55);
                assert_eq!(map.remove(&42), Some(999));
                assert!(!map.contains_key(&42));
                map.retain(|&k, _| k % 2 == 0);
                let mut visited = 0usize;
                map.for_each(|_, _| visited += 1);
                assert_eq!(visited, map.len());
                map.drop_with(handle);

                // shared::Set roundtrip + DropWith
                let set = crate::cap::shared::Set::<u64>::new();
                for i in 0u64..100 {
                    assert!(set.insert(i));
                    assert!(!set.insert(i));
                }
                assert_eq!(set.len(), 100);
                assert!(set.contains(&50));
                assert_eq!(set.take(&50), Some(50));
                assert!(!set.contains(&50));
                assert_eq!(set.len(), 99);
                set.drop_with(handle);

                // shared::Map with BuildKeyHasher (replacing SharedByHash)
                let by_hash = crate::cap::shared::Map::<[u8; 32], u32, BuildKeyHasher>::with_hasher(
                    BuildKeyHasher::default(),
                );
                let k = [7u8; 32];
                assert_eq!(by_hash.insert(k, 123), None);
                assert_eq!(by_hash.get_cloned(&k), Some(123));
                by_hash.free();
            };
            counting.assert_empty();
        }

        // DropWith<Bump> on shared::Map runs Drop on live entries without deallocating.
        let drops = Cell::new(0u32);
        let mut inline = Inline::<32768>::new();
        {
            let erased_bump = Erased::new(&inline);
            let bump = erased_bump.bump();
            with alloc = erased_bump.handle() {
                let map = crate::cap::shared::Map::new();
                for i in 0u64..16 {
                    map.insert(i, DropCount(&drops));
                }
                map.drop_with(bump);
            };
            assert_eq!(drops.get(), 16);
        }
        inline.reset();
    }
}
