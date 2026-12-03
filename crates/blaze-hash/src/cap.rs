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

use core::{
    iter::FusedIterator,
    marker::PhantomData,
    mem::{self, DropGuard, size_of},
    ptr::NonNull,
};

use blaze_own::{Alloc, AllocFailure, Arena, Bump, DropWith, Refused};
use blaze_swiss::{At, Ctrl, DEAD, EMPTY, find, find_or_vacant, live_tag, vacant};

use crate::{
    BuildKeyHasher, Equivalent, FixedState, KeyHash,
    raw::{self, Live, SLOTS, WHAT, fail},
};

type Word = Ctrl<SLOTS>;

/// `SLOTS - 1` as `u32` (7 live/dead slots per 8-slot group).
const GROUP_LIMIT_U32: u32 = 7;

/// Zero-cost lossless widening from `u32` to `usize` without an `as` cast.
#[inline(always)]
fn u32_usize(v: u32) -> usize {
    usize::try_from(v).unwrap_or(0)
}

/// Zero-stored-allocator capability-threaded hash map of `K` to `V` hashed by `S` (`24 B` on
/// 64-bit with a zero-sized hasher such as [`FixedState`] or [`BuildKeyHasher`]).
///
/// Mutating methods that may allocate or free declare `using alloc: Alloc<'_>`; tear down via
/// [`Map::free`], [`Map::drop_in_bump`], or [`DropWith`].
///
/// Invariants: `groups` is 0 (`ctrl` dangling, nothing allocated, `items == 0`,
/// `growth_left == 0`) or a power of two whose `limit` fits `u32`; `ctrl` points to a block
/// allocated via `raw::allocate::<(K, V), _>` in the active `Alloc`; a slot is initialized iff its
/// control tag is live; `items + growth_left + dead == limit(groups)`.
#[blaze::linear]
pub struct Map<K, V, S = FixedState> {
    ctrl: NonNull<u64>,
    groups: u32,
    items: u32,
    growth_left: u32,
    hasher: S,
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
const _: () = assert!(size_of::<Map<[u8; 32], u32, BuildKeyHasher>>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Set<u64>>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Option<Set<u64>>>() == 24);

// SAFETY: `Map` uniquely owns its entries and hasher and holds no allocator handle; `&Map` exposes
// only `&K`, `&V`, and `&S`.
unsafe impl<K: Send, V: Send, S: Send> Send for Map<K, V, S> {}
// SAFETY: as above.
unsafe impl<K: Sync, V: Sync, S: Sync> Sync for Map<K, V, S> {}

// SAFETY: `Set` delegates uniquely to `Map<T, (), S>`.
unsafe impl<T: Send, S: Send> Send for Set<T, S> {}
// SAFETY: as above.
unsafe impl<T: Sync, S: Sync> Sync for Set<T, S> {}

#[inline]
fn slots_of<K, V>(ctrl: NonNull<u64>, groups: usize) -> NonNull<(K, V)> {
    let offset = (groups * mem::size_of::<u64>()).next_multiple_of(mem::align_of::<(K, V)>());
    // SAFETY: matches `raw::layout::<(K, V)>(groups)` offset inside the allocation.
    unsafe { ctrl.cast::<u8>().add(offset).cast() }
}

/// Drops all `items` live entries in `(ctrl, groups)` without freeing the slab.
///
/// # Safety
/// `ctrl` and `groups` must describe a valid `raw::allocate::<(K, V), _>` block (or `groups == 0`)
/// with exactly `items` live initialized slots; those slots must never be read or dropped again.
#[inline]
unsafe fn drop_live_entries<K, V>(ctrl: NonNull<u64>, groups: usize, items: usize) {
    if !mem::needs_drop::<(K, V)>() || items == 0 {
        return;
    }
    let slots = slots_of::<K, V>(ctrl, groups);
    let mut live = Live::over(ctrl, groups, items);
    while let Some(index) = live.next_in(ctrl, groups) {
        // SAFETY: `index` is a live initialized slot owned by this table and dropped once.
        unsafe { slots.as_ptr().add(index).drop_in_place() };
    }
}

/// Drops all `items` live entries and frees the slab in `alloc` (panic-safe via `DropGuard`).
///
/// # Safety
/// Same as [`drop_live_entries`], and when `groups != 0`, `ctrl` was allocated in `alloc` with
/// `raw::layout::<(K, V)>(groups)`.
#[inline]
unsafe fn free_parts<K, V>(ctrl: NonNull<u64>, groups: usize, items: usize, alloc: &Alloc<'_>) {
    let _slab = DropGuard::new((ctrl, groups), |(c, g)| {
        // SAFETY: live entries are dropped (or leaked on panic) before freeing `c`, which was
        // allocated in `alloc` for `g` groups.
        unsafe { raw::deallocate::<(K, V), _>(c, g, alloc) };
    });
    // SAFETY: caller's contract.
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

impl<K, V, S> Map<K, V, S> {
    /// Creates an empty map on `hasher` with zero allocations (requires no `Alloc`).
    #[inline]
    pub const fn with_hasher(hasher: S) -> Map<K, V, S> {
        Map {
            ctrl: NonNull::dangling(),
            groups: 0,
            items: 0,
            growth_left: 0,
            hasher,
            _owns: PhantomData,
        }
    }

    /// Number of live entries in the map.
    #[inline(always)]
    pub fn len(&self) -> usize {
        u32_usize(self.items)
    }

    /// Returns `true` if the map holds no entries.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.items == 0
    }

    /// Number of entries the map can hold without reallocating.
    #[inline(always)]
    pub fn capacity(&self) -> usize {
        u32_usize(self.items) + u32_usize(self.growth_left)
    }

    /// Borrows the map's hasher.
    #[inline(always)]
    pub const fn hasher(&self) -> &S {
        &self.hasher
    }

    #[inline(always)]
    fn groups_usize(&self) -> usize {
        u32_usize(self.groups)
    }

    #[inline]
    fn word(&self, group: usize) -> Word {
        debug_assert!(group < self.groups_usize());
        // SAFETY: `group < self.groups`, within the allocated control words.
        Ctrl::<SLOTS>(unsafe { *self.ctrl.as_ptr().add(group) })
    }

    #[inline]
    fn set_word(&mut self, group: usize, word: Word) {
        debug_assert!(group < self.groups_usize());
        // SAFETY: `group < self.groups`, exclusive access via `&mut self`.
        unsafe { *self.ctrl.as_ptr().add(group) = word.0 };
    }

    #[inline]
    fn slots(&self) -> NonNull<(K, V)> {
        slots_of::<K, V>(self.ctrl, self.groups_usize())
    }

    #[inline]
    fn parts(&self) -> raw::Parts<(K, V)> {
        raw::Parts { ctrl: self.ctrl, slots: self.slots(), groups: self.groups_usize() }
    }

    #[inline]
    fn slot_ptr(&self, index: usize) -> *mut (K, V) {
        debug_assert!(index < self.groups_usize() * SLOTS);
        // SAFETY: `index < groups * SLOTS`, within the slots region.
        unsafe { self.slots().as_ptr().add(index) }
    }

    #[inline]
    fn slot_entry(&self, index: usize) -> &(K, V) {
        // SAFETY: caller passes a live slot index from a probe or `Live` walk.
        unsafe { &*self.slot_ptr(index) }
    }

    #[inline]
    fn slot_entry_mut(&mut self, index: usize) -> &mut (K, V) {
        // SAFETY: caller passes a live slot index with unique `&mut self`.
        unsafe { &mut *self.slot_ptr(index) }
    }

    #[inline]
    fn find<Q: ?Sized + Equivalent<K>>(&self, hash: u64, key: &Q) -> Option<usize> {
        if self.groups == 0 {
            return None;
        }
        find(hash, live_tag(hash), self.groups_usize(), |group| self.word(group), |at| {
            let index = at.index();
            key.equivalent(&self.slot_entry(index).0).then_some(index)
        })
    }

    #[inline]
    fn put(&mut self, at: At<SLOTS>, hash: u64, entry: (K, V)) -> usize {
        debug_assert!(self.growth_left > 0 && self.word(at.group).tag_at(at.slot) == EMPTY);
        let index = at.index();
        // SAFETY: `at` is an EMPTY slot in this table's allocation.
        unsafe { raw::fill(self.parts(), at, hash, entry) };
        self.items += 1;
        self.growth_left -= 1;
        index
    }

    #[inline]
    fn live(&self) -> Live {
        Live::over(self.ctrl, self.groups_usize(), self.len())
    }

    fn take(&mut self, index: usize) -> (K, V) {
        let (group, slot) = (index / SLOTS, index % SLOTS);
        let word = self.word(group);
        debug_assert!(word.tag_at(slot) != DEAD && word.tag_at(slot) != EMPTY);
        let (left, room) = raw::removal(word);
        if room {
            self.growth_left += 1;
        }
        self.set_word(group, word.with(slot, left));
        self.items -= 1;
        // SAFETY: slot was live and has just been untagged, so read once.
        unsafe { self.slot_ptr(index).read() }
    }

    /// Iterates live `(&K, &V)` entries in slot order.
    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter {
            live: self.live(),
            ctrl: self.ctrl,
            groups: self.groups_usize(),
            slots: self.slots(),
            marker: PhantomData,
        }
    }

    /// Iterates live `(&K, &mut V)` entries in slot order.
    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<'_, K, V> {
        IterMut {
            live: self.live(),
            ctrl: self.ctrl,
            groups: self.groups_usize(),
            slots: self.slots(),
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

    /// Drops every entry and resets all control tags to empty, keeping the allocation.
    pub fn clear(&mut self) {
        struct Untag<'m, K, V, S>(&'m mut Map<K, V, S>);
        impl<K, V, S> Drop for Untag<'_, K, V, S> {
            fn drop(&mut self) {
                let groups = self.0.groups_usize();
                for group in 0..groups {
                    self.0.set_word(group, Ctrl::<SLOTS>(0));
                }
                self.0.growth_left = self.0.groups * GROUP_LIMIT_U32;
            }
        }
        let mut live = self.live();
        self.items = 0;
        let (ctrl, groups) = (self.ctrl, self.groups_usize());
        let _untag = Untag(self);
        if mem::needs_drop::<(K, V)>() {
            let slots = slots_of::<K, V>(ctrl, groups);
            while let Some(index) = live.next_in(ctrl, groups) {
                // SAFETY: `index` was live before `clear` and is dropped once.
                unsafe { slots.as_ptr().add(index).drop_in_place() };
            }
        }
    }

    /// Keeps entries where `keep(&k, &mut v)` returns `true`, dropping the rest.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let mut live = self.live();
        let ctrl = self.ctrl;
        let groups = self.groups_usize();
        while let Some(index) = live.next_in(ctrl, groups) {
            // SAFETY: `index` is live and exclusively borrowed.
            let (key, value) = unsafe { &mut *self.slot_ptr(index) };
            if !keep(key, value) {
                drop(self.take(index));
            }
        }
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
        if self.groups == 0 {
            return Ok(Map::with_hasher(S::clone(&self.hasher)));
        }
        let groups = self.groups_usize();
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&alloc, groups)?;
        // Non-linear guard holding raw slab state so panic-unwinding during `K::clone`/`V::clone`
        // drops every already-cloned entry and frees the fresh slab without passing a linear `Map`
        // through a generic `DropGuard`.
        let mut guard = DropGuard::new((ctrl, groups, 0u32), |(c, g, cloned_items)| {
            // SAFETY: `c` was allocated in `alloc` for `g` groups and holds `cloned_items` live
            // entries tagged in `c`.
            unsafe { free_parts::<K, V>(c, g, u32_usize(cloned_items), &alloc) };
        });
        let mut live = self.live();
        while let Some(index) = live.next_in(self.ctrl, groups) {
            let (k, v) = self.slot_entry(index);
            // SAFETY: `index` is a slot in the freshly allocated slab with `groups` groups.
            unsafe { slots.as_ptr().add(index).write((K::clone(k), V::clone(v))) };
            let group = index / SLOTS;
            let slot = index % SLOTS;
            let tag = self.word(group).tag_at(slot);
            // SAFETY: `group < groups`, within the fresh slab's control words.
            unsafe {
                let dst = ctrl.as_ptr().add(group);
                *dst = Ctrl::<SLOTS>(*dst).with(slot, tag).0;
            }
            guard.2 += 1;
        }
        for group in 0..groups {
            let source = self.word(group);
            // SAFETY: `group < groups`, within the fresh slab's control words.
            let mut word = Ctrl::<SLOTS>(unsafe { *ctrl.as_ptr().add(group) });
            for slot in source.full() {
                if source.tag_at(slot) == DEAD {
                    word = word.with(slot, DEAD);
                }
            }
            // SAFETY: `group < groups`, exclusive write to the fresh slab.
            unsafe { *ctrl.as_ptr().add(group) = word.0 };
        }
        let hasher = S::clone(&self.hasher);
        let (ctrl, _, cloned_items) = DropGuard::dismiss(guard);
        Ok(Map {
            ctrl,
            groups: self.groups,
            items: cloned_items,
            growth_left: self.growth_left,
            hasher,
            _owns: PhantomData,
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
        let Self { ctrl, groups, items, .. } = self;
        // SAFETY: `ctrl` was allocated in `alloc` for `groups` groups with `items` live entries,
        // and `self` is consumed once.
        unsafe { free_parts::<K, V>(ctrl, u32_usize(groups), u32_usize(items), &alloc) };
    }

    /// Drops live entries without deallocating the backing slab (for O(1) bulk-reclaimed bump
    /// arenas). Compiles to 0 instructions when `!needs_drop::<(K, V)>()`.
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { ctrl, groups, items, .. } = self;
        // SAFETY: `ctrl` holds `items` live entries and `self` is consumed once.
        unsafe { drop_live_entries::<K, V>(ctrl, u32_usize(groups), u32_usize(items)) };
    }
}

impl<'a, K, V, S> DropWith<Alloc<'a>> for Map<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ctrl, groups, items, .. } = self;
        // SAFETY: `ctrl` was allocated in `cx` for `groups` groups with `items` live entries.
        unsafe { free_parts::<K, V>(ctrl, u32_usize(groups), u32_usize(items), &cx) };
    }
}

impl<'a, K, V, S> DropWith<Bump<'a>> for Map<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) {
        let Self { ctrl, groups, items, .. } = self;
        // SAFETY: `ctrl` holds `items` live entries and `self` is consumed once.
        unsafe { drop_live_entries::<K, V>(ctrl, u32_usize(groups), u32_usize(items)) };
    }
}

impl<'a, K, V, S> DropWith<Arena<'a>> for Map<K, V, S> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) {
        let Self { ctrl, groups, items, .. } = self;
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

    #[inline]
    fn hash_of(&self, key: &K) -> u64 {
        <S as KeyHash<K>>::hash_key(&self.hasher, key)
    }

    /// Reserves room for at least `additional` more entries without reallocating.
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        match raw::growth_plan(self.len(), u32_usize(self.growth_left), self.groups_usize(), additional)? {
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
        let target = min.max(self.len());
        let groups = raw::groups_for(target)?;
        if groups < self.groups_usize() {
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
            let old_ctrl = self.ctrl;
            let old_groups = self.groups_usize();
            self.ctrl = NonNull::dangling();
            self.groups = 0;
            self.growth_left = 0;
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
        let Some(room) = groups32.checked_mul(GROUP_LIMIT_U32) else {
            return Err(overflow);
        };
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&alloc, groups)?;
        debug_assert_eq!(slots, slots_of::<K, V>(ctrl, groups));
        let fresh_guard = DropGuard::new((ctrl, groups), |(c, g)| {
            // SAFETY: fresh block allocated above in `alloc`, owns no live values on panic.
            unsafe { raw::deallocate::<(K, V), _>(c, g, &alloc) };
        });
        // SAFETY: `self.parts()` holds `self.len()` live values; fresh block has
        // `limit(groups) >= capacity >= len` and does not overlap `self`.
        let moved = unsafe {
            raw::rehash(
                self.parts(),
                self.len(),
                raw::Parts { ctrl, slots, groups },
                |entry: &(K, V)| self.hash_of(&entry.0),
            )
        };
        debug_assert_eq!(moved, self.len());
        let _ = DropGuard::dismiss(fresh_guard);
        let old_ctrl = self.ctrl;
        let old_groups = self.groups_usize();
        self.ctrl = ctrl;
        self.groups = groups32;
        self.growth_left = room - self.items;
        // SAFETY: every live value was bitwise-moved into the new slab above; free the old slab.
        unsafe { raw::deallocate::<(K, V), _>(old_ctrl, old_groups, &alloc) };
        Ok(())
    }

    fn slot_for(&mut self, hash: u64, key: &K) -> Result<Result<usize, At<SLOTS>>, AllocFailure>
    using alloc: Alloc<'_>
    {
        if self.growth_left > 0 {
            return Ok(find_or_vacant(
                hash,
                live_tag(hash),
                self.groups_usize(),
                |group| self.word(group),
                |at| {
                    let index = at.index();
                    key.equivalent(&self.slot_entry(index).0).then_some(index)
                },
            ));
        }
        if let Some(index) = self.find(hash, key) {
            return Ok(Ok(index));
        }
        self.try_reserve(1)?;
        Ok(Err(vacant(hash, self.groups_usize(), |group| self.word(group))))
    }

    /// Inserts `(key, value)`, returning the previous value if `key` was present.
    pub fn try_insert(&mut self, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>>
    using alloc: Alloc<'_>
    {
        let hash = self.hash_of(&key);
        match self.slot_for(hash, &key) {
            Ok(Ok(index)) => {
                let slot = self.slot_entry_mut(index);
                Ok(Some(mem::replace(&mut slot.1, value)))
            }
            Ok(Err(at)) => {
                self.put(at, hash, (key, value));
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
        let hash = self.hash_of(&key);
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
        let hash = <S as KeyHash<Q>>::hash_key(&self.hasher, key);
        if self.growth_left == 0 {
            if let Some(index) = self.find(hash, key) {
                return Ok(&mut self.slot_entry_mut(index).1);
            }
            self.try_reserve(1)?;
        }
        let slot = find_or_vacant(
            hash,
            live_tag(hash),
            self.groups_usize(),
            |group| self.word(group),
            |at| {
                let index = at.index();
                key.equivalent(&self.slot_entry(index).0).then_some(index)
            },
        );
        let index = match slot {
            Ok(index) => index,
            Err(at) => {
                let entry = make(key);
                debug_assert!(
                    key.equivalent(&entry.0) && self.hash_of(&entry.0) == hash,
                    "cap::Map::get_or_insert_with: `make` built a key not equal to the queried key"
                );
                self.put(at, hash, entry)
            }
        };
        Ok(&mut self.slot_entry_mut(index).1)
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

    /// Looks up `key` without requiring an allocator.
    #[inline]
    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        let hash = <S as KeyHash<Q>>::hash_key(&self.hasher, key);
        let index = self.find(hash, key)?;
        Some(&self.slot_entry(index).1)
    }

    /// Looks up `key` mutably without requiring an allocator.
    #[inline]
    pub fn get_mut<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<&mut V>
    where
        S: KeyHash<Q>,
    {
        let hash = <S as KeyHash<Q>>::hash_key(&self.hasher, key);
        let index = self.find(hash, key)?;
        Some(&mut self.slot_entry_mut(index).1)
    }

    /// Looks up `key`, returning both `&K` and `&V`.
    #[inline]
    pub fn get_key_value<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<(&K, &V)>
    where
        S: KeyHash<Q>,
    {
        let hash = <S as KeyHash<Q>>::hash_key(&self.hasher, key);
        let index = self.find(hash, key)?;
        let (k, v) = self.slot_entry(index);
        Some((k, v))
    }

    /// Returns `true` if `key` is present.
    #[inline]
    pub fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.get(key).is_some()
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
        let hash = <S as KeyHash<Q>>::hash_key(&self.hasher, key);
        let index = self.find(hash, key)?;
        Some(self.take(index))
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
        &self.map.slot_entry(self.index).0
    }

    #[inline]
    pub fn get(&self) -> &V {
        &self.map.slot_entry(self.index).1
    }

    #[inline]
    pub fn get_mut(&mut self) -> &mut V {
        &mut self.map.slot_entry_mut(self.index).1
    }

    #[inline]
    pub fn into_mut(self) -> &'a mut V {
        &mut self.map.slot_entry_mut(self.index).1
    }

    #[inline]
    pub fn insert(&mut self, value: V) -> V {
        mem::replace(&mut self.map.slot_entry_mut(self.index).1, value)
    }

    #[inline]
    pub fn remove(self) -> V {
        self.map.take(self.index).1
    }

    #[inline]
    pub fn remove_entry(self) -> (K, V) {
        self.map.take(self.index)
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
        let index = self.map.put(self.at, self.hash, (self.key, value));
        &mut self.map.slot_entry_mut(index).1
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
        let old = self.take(&value);
        match self.map.try_insert(value, ()) {
            Ok(_) => Ok(old),
            Err(Refused { value: (v, ()), why }) => Err(Refused { value: v, why }),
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

impl<K, V> ExactSizeIterator for Keys<'_, K, V> {
    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }
}

impl<K, V> FusedIterator for Keys<'_, K, V> {}

/// Iterator over live `&V` values of a [`Map`].
pub struct Values<'a, K, V>(Iter<'a, K, V>);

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

impl<K, V> ExactSizeIterator for Values<'_, K, V> {
    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }
}

impl<K, V> FusedIterator for Values<'_, K, V> {}

/// Iterator over live `&mut V` values of a [`Map`].
pub struct ValuesMut<'a, K, V>(IterMut<'a, K, V>);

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

impl<K, V> ExactSizeIterator for ValuesMut<'_, K, V> {
    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }
}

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

#[cfg(test)]
mod tests {
    use core::{cell::Cell, mem::size_of};

    use blaze_own::{
        Alloc, AllocFailure, DropWith, Erased, Inline, Provide,
        testing::{Counting, every_failure, heap},
    };

    use crate::{
        BuildKeyHasher,
        cap::{Entry, Map, Set},
    };

    fn run_map_roundtrip() -> (bool, usize, u32) using alloc: Alloc<'_> {
        let mut map: Map<u64, u32> = Map::with_capacity(8);
        for i in 0u64..128 {
            assert_eq!(map.insert(i, (i * 3) as u32), None);
        }
        for i in 0u64..128 {
            assert_eq!(map.get(&i), Some(&((i * 3) as u32)));
            if i % 2 == 0 {
                assert_eq!(map.insert(i, (i * 7) as u32), Some((i * 3) as u32));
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
            if let Err(refused) = map.try_insert(i, i as u32) {
                map.free();
                return Err(refused.why);
            }
        }
        let n = map.len();
        map.free();
        Ok(n)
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
        let events = every_failure(&base, |a| -> Result<(), AllocFailure> {
            let erased = Erased::new(a);
            let n = with alloc = erased.handle() {
                run_fallible_growth()?
            };
            assert_eq!(n, 48);
            Ok(())
        })
        .expect("every allocation failure must leave zero leaks");
        assert!(events >= 3);
    }
}
