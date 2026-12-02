//! [`UnmanagedMap`]: zero-stored-allocator branded linear SwissTable (`24 B` with zero-sized
//! hasher) tied to a [`BrandedAlloc<'id, A>`](blaze_own::BrandedAlloc) and freed via
//! [`DropWith`](blaze_own::DropWith) (`docs/plan/design/drop-with.md`, Rule 11).
//!
//! Uses [`crate::raw`]'s allocator-free SwissTable core (`allocate`, `deallocate`, `fill`,
//! `removal`, `growth_plan`, `rehash`, `Live`) so probes, load factor, and slot order match
//! [`crate::Map`] and [`crate::FrameMap`] identically, while storing zero allocator handle and
//! freeing replaced/dropped slabs back to the branded allocator.

use core::{
    alloc::Allocator,
    fmt,
    iter::FusedIterator,
    marker::PhantomData,
    mem::{self, DropGuard},
    ptr::NonNull,
};

use blaze_own::{AllocFailure, Brand, BrandedAlloc, DropWith, Refused};
use blaze_swiss::{Ctrl, DEAD, EMPTY, find, find_or_vacant, live_tag};

use crate::{
    Equivalent, FixedState, KeyHash,
    raw::{self, Live, SLOTS, WHAT, fail, limit},
};

type Word = Ctrl<SLOTS>;

/// Zero-stored-allocator branded linear hash map of `K` to `V` hashed by `S` (`24 B` with
/// zero-sized `S` such as [`FixedState`] or [`crate::BuildKeyHasher`]).
///
/// Mutating operations that may allocate take `&BrandedAlloc<'id, A>`; tear down via
/// [`UnmanagedMap::free`] or [`DropWith::drop_with`] to drop live entries and free the slab.
///
/// Invariants: `groups` is 0 (`ctrl` dangling, nothing allocated, `items == 0`,
/// `growth_left == 0`) or a power of two whose `limit` fits `u32`; `ctrl` points to a block
/// allocated via `raw::allocate::<(K, V), _>` in the `'id`-branded allocator; a slot is
/// initialized iff its control tag is live; `items + growth_left + dead == limit(groups)`.
#[blaze::linear]
pub struct UnmanagedMap<'id, K, V, S = FixedState> {
    ctrl: NonNull<u64>,
    groups: u32,
    items: u32,
    growth_left: u32,
    hasher: S,
    _brand: Brand<'id>,
    _owns: PhantomData<(K, V)>,
}

// SAFETY: the map owns its entries and hasher and holds no allocator; `&UnmanagedMap` exposes
// only `&K`, `&V`, and `&S`.
unsafe impl<K: Send, V: Send, S: Send> Send for UnmanagedMap<'_, K, V, S> {}
// SAFETY: as above.
unsafe impl<K: Sync, V: Sync, S: Sync> Sync for UnmanagedMap<'_, K, V, S> {}

impl<'id, K, V> UnmanagedMap<'id, K, V, FixedState> {
    /// An empty map on [`FixedState`]: no allocation, no allocator needed.
    #[inline]
    pub const fn new() -> UnmanagedMap<'id, K, V, FixedState> {
        UnmanagedMap::with_hasher(FixedState)
    }
}

impl<'id, K: Eq, V> UnmanagedMap<'id, K, V, FixedState>
where
    FixedState: KeyHash<K>,
{
    /// An empty map on [`FixedState`] with room for `capacity` entries.
    pub fn try_with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        capacity: usize,
    ) -> Result<UnmanagedMap<'id, K, V, FixedState>, AllocFailure> {
        UnmanagedMap::try_with_capacity_and_hasher_in(alloc, capacity, FixedState)
    }

    /// [`Self::try_with_capacity_in`], panicking on allocation failure.
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        capacity: usize,
    ) -> UnmanagedMap<'id, K, V, FixedState> {
        UnmanagedMap::with_capacity_and_hasher_in(alloc, capacity, FixedState)
    }
}

impl<'id, K, V, S> UnmanagedMap<'id, K, V, S> {
    /// An empty map on `hasher`: no allocation, no allocator needed.
    #[inline]
    pub const fn with_hasher(hasher: S) -> UnmanagedMap<'id, K, V, S> {
        UnmanagedMap {
            ctrl: NonNull::dangling(),
            groups: 0,
            items: 0,
            growth_left: 0,
            hasher,
            _brand: Brand::PHANTOM,
            _owns: PhantomData,
        }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.items as usize
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.items == 0
    }

    #[inline]
    pub const fn capacity(&self) -> usize {
        (self.items + self.growth_left) as usize
    }

    #[inline]
    pub const fn hasher(&self) -> &S {
        &self.hasher
    }

    #[inline]
    fn word(&self, group: usize) -> Word {
        debug_assert!(group < self.groups as usize);
        // SAFETY: `group < self.groups`, within the allocated control words.
        Ctrl::<SLOTS>(unsafe { *self.ctrl.as_ptr().add(group) })
    }

    #[inline]
    fn set_word(&mut self, group: usize, word: Word) {
        debug_assert!(group < self.groups as usize);
        // SAFETY: `group < self.groups`, exclusive access via `&mut self`.
        unsafe { *self.ctrl.as_ptr().add(group) = word.0 };
    }

    #[inline]
    fn slots_of(ctrl: NonNull<u64>, groups: usize) -> NonNull<(K, V)> {
        let offset = (groups * mem::size_of::<u64>()).next_multiple_of(mem::align_of::<(K, V)>());
        // SAFETY: matches `raw::layout::<(K, V)>(groups)` offset inside the allocation.
        unsafe { ctrl.cast::<u8>().add(offset).cast() }
    }

    #[inline]
    fn slots(&self) -> NonNull<(K, V)> {
        Self::slots_of(self.ctrl, self.groups as usize)
    }

    #[inline]
    fn parts(&self) -> raw::Parts<(K, V)> {
        raw::Parts { ctrl: self.ctrl, slots: self.slots(), groups: self.groups as usize }
    }

    #[inline]
    fn slot_ptr(&self, index: usize) -> *mut (K, V) {
        debug_assert!(index < self.groups as usize * SLOTS);
        // SAFETY: `index < groups * SLOTS`, within the slots region.
        unsafe { self.slots().as_ptr().add(index) }
    }

    #[inline]
    fn slot_entry(&self, index: usize) -> &(K, V) {
        // SAFETY: caller passes a live slot index from a probe or `Live` walk.
        unsafe { &*self.slot_ptr(index) }
    }

    #[inline]
    fn find<Q: ?Sized + Equivalent<K>>(&self, hash: u64, key: &Q) -> Option<usize> {
        if self.groups == 0 {
            return None;
        }
        find(hash, live_tag(hash), self.groups as usize, |group| self.word(group), |at| {
            let index = at.index();
            key.equivalent(&self.slot_entry(index).0).then_some(index)
        })
    }

    #[inline]
    fn put(&mut self, at: blaze_swiss::At<SLOTS>, hash: u64, entry: (K, V)) -> usize {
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
        Live::over(self.ctrl, self.groups as usize, self.len())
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
            groups: self.groups as usize,
            slots: self.slots(),
            marker: PhantomData,
        }
    }

    /// Iterates live keys in slot order.
    #[inline]
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &K> + FusedIterator + '_ {
        self.iter().map(|(k, _)| k)
    }

    /// Iterates live values in slot order.
    #[inline]
    pub fn values(&self) -> impl ExactSizeIterator<Item = &V> + FusedIterator + '_ {
        self.iter().map(|(_, v)| v)
    }

    /// Drops every entry and resets all control tags to empty, keeping the allocation.
    pub fn clear(&mut self) {
        struct Untag<'m, 'id, K, V, S>(&'m mut UnmanagedMap<'id, K, V, S>);
        impl<K, V, S> Drop for Untag<'_, '_, K, V, S> {
            fn drop(&mut self) {
                let groups = self.0.groups as usize;
                for group in 0..groups {
                    self.0.set_word(group, Ctrl::<SLOTS>(0));
                }
                self.0.growth_left = limit(groups) as u32;
            }
        }
        let mut live = self.live();
        self.items = 0;
        let (ctrl, groups) = (self.ctrl, self.groups as usize);
        let _untag = Untag(self);
        while let Some(index) = live.next_in(ctrl, groups) {
            // SAFETY: `index` was live before `clear` and is dropped once.
            unsafe { Self::slots_of(ctrl, groups).as_ptr().add(index).drop_in_place() };
        }
    }

    /// Keeps entries where `keep(&k, &mut v)` returns `true`, dropping the rest.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let mut live = self.live();
        while let Some(index) = live.next_in(self.ctrl, self.groups as usize) {
            // SAFETY: `index` is live and exclusively borrowed.
            let (key, value) = unsafe { &mut *self.slot_ptr(index) };
            if !keep(key, value) {
                drop(self.take(index));
            }
        }
    }

    /// Drops every live entry and frees the backing slab in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(mut self, alloc: &BrandedAlloc<'id, A>) {
        // Guard guarantees the slab is freed even if an entry's `Drop` panics.
        let ctrl = self.ctrl;
        let groups = self.groups as usize;
        let _slab = DropGuard::new((ctrl, groups), |(c, g)| {
            // SAFETY: all live entries are dropped (or leaked on panic) before freeing `c`,
            // which was allocated in `alloc` for `g` groups.
            unsafe { raw::deallocate::<(K, V), A>(c, g, alloc.alloc()) };
        });
        self.clear();
        self.ctrl = NonNull::dangling();
        self.groups = 0;
        self.growth_left = 0;
    }
}

impl<'a, 'id, K, V, S, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for UnmanagedMap<'id, K, V, S>
{
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

impl<'id, K: Eq, V, S: KeyHash<K>> UnmanagedMap<'id, K, V, S> {
    /// An empty map on `hasher` with room for `capacity` entries.
    pub fn try_with_capacity_and_hasher_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        capacity: usize,
        hasher: S,
    ) -> Result<UnmanagedMap<'id, K, V, S>, AllocFailure> {
        let mut map = UnmanagedMap::with_hasher(hasher);
        match map.try_reserve(alloc, capacity) {
            Ok(()) => Ok(map),
            Err(failure) => {
                map.free(alloc);
                Err(failure)
            }
        }
    }

    /// [`Self::try_with_capacity_and_hasher_in`], panicking on allocation failure.
    #[track_caller]
    pub fn with_capacity_and_hasher_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        capacity: usize,
        hasher: S,
    ) -> UnmanagedMap<'id, K, V, S> {
        match UnmanagedMap::try_with_capacity_and_hasher_in(alloc, capacity, hasher) {
            Ok(map) => map,
            Err(failure) => fail(failure),
        }
    }

    #[inline]
    fn hash_of(&self, key: &K) -> u64 {
        <S as KeyHash<K>>::hash_key(&self.hasher, key)
    }

    /// Reserves room for `additional` more entries without reallocating.
    pub fn try_reserve<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        match raw::growth_plan(self.len(), self.growth_left as usize, self.groups as usize, additional)? {
            None => Ok(()),
            Some(capacity) => self.try_resize(alloc, capacity),
        }
    }

    /// [`Self::try_reserve`], panicking on allocation failure.
    #[track_caller]
    pub fn reserve<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, additional: usize) {
        if let Err(failure) = self.try_reserve(alloc, additional) {
            fail(failure);
        }
    }

    #[cold]
    #[inline(never)]
    fn try_resize<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        capacity: usize,
    ) -> Result<(), AllocFailure> {
        debug_assert!(capacity > self.len());
        let overflow = AllocFailure::CapacityOverflow {
            what: WHAT,
            len: self.len(),
            additional: capacity - self.len(),
        };
        let groups = raw::groups_for(capacity)?;
        let Ok(groups32) = u32::try_from(groups) else {
            return Err(overflow);
        };
        let Some(room) = groups32.checked_mul((SLOTS - 1) as u32) else {
            return Err(overflow);
        };
        let (ctrl, slots) = raw::allocate::<(K, V), _>(alloc.alloc(), groups)?;
        debug_assert_eq!(slots, Self::slots_of(ctrl, groups));
        // If `hash_of` panics during rehash, `self` still owns every entry and the fresh slab
        // owns nothing, so free the fresh slab on unwind.
        let fresh_guard = DropGuard::new((ctrl, groups), |(c, g)| {
            // SAFETY: fresh block allocated above in `alloc`, owns no live values on panic.
            unsafe { raw::deallocate::<(K, V), A>(c, g, alloc.alloc()) };
        });
        // SAFETY: `self.parts()` holds `self.len()` live values; fresh block has `limit(groups) >= capacity > len`
        // and does not overlap `self`.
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
        let old_groups = self.groups as usize;
        self.ctrl = ctrl;
        self.groups = groups32;
        self.growth_left = room - self.items;
        // SAFETY: every live value was bitwise-moved into the new slab above; free the old slab.
        unsafe { raw::deallocate::<(K, V), A>(old_ctrl, old_groups, alloc.alloc()) };
        Ok(())
    }

    fn slot_for<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        hash: u64,
        key: &K,
    ) -> Result<Result<usize, blaze_swiss::At<SLOTS>>, AllocFailure> {
        if self.growth_left > 0 {
            return Ok(find_or_vacant(
                hash,
                live_tag(hash),
                self.groups as usize,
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
        self.try_reserve(alloc, 1)?;
        Ok(Err(blaze_swiss::vacant(hash, self.groups as usize, |group| self.word(group))))
    }

    /// Inserts `(key, value)`, returning the previous value if `key` was present.
    pub fn try_insert<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        key: K,
        value: V,
    ) -> Result<Option<V>, Refused<(K, V)>> {
        let hash = self.hash_of(&key);
        match self.slot_for(alloc, hash, &key) {
            Ok(Ok(index)) => {
                // SAFETY: `index` is a live slot; replace its value in place.
                let slot = unsafe { &mut *self.slot_ptr(index) };
                Ok(Some(mem::replace(&mut slot.1, value)))
            }
            Ok(Err(at)) => {
                self.put(at, hash, (key, value));
                Ok(None)
            }
            Err(why) => Err(Refused { value: (key, value), why }),
        }
    }

    /// [`Self::try_insert`], panicking on allocation failure.
    #[track_caller]
    pub fn insert<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        key: K,
        value: V,
    ) -> Option<V> {
        match self.try_insert(alloc, key, value) {
            Ok(old) => old,
            Err(refused) => fail(refused.why),
        }
    }

    /// Looks up `key`.
    #[inline]
    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        let hash = self.hasher.hash_key(key);
        let index = self.find(hash, key)?;
        Some(&self.slot_entry(index).1)
    }

    /// Looks up `key` mutably.
    #[inline]
    pub fn get_mut<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<&mut V>
    where
        S: KeyHash<Q>,
    {
        let hash = self.hasher.hash_key(key);
        let index = self.find(hash, key)?;
        // SAFETY: `index` is live and uniquely borrowed via `&mut self`.
        Some(&mut unsafe { &mut *self.slot_ptr(index) }.1)
    }

    /// Whether `key` is present.
    #[inline]
    pub fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.get(key).is_some()
    }

    /// Removes `key`, returning its value if present.
    pub fn remove<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<V>
    where
        S: KeyHash<Q>,
    {
        let hash = self.hasher.hash_key(key);
        let index = self.find(hash, key)?;
        Some(self.take(index).1)
    }
}

impl<K: fmt::Debug, V: fmt::Debug, S> fmt::Debug for UnmanagedMap<'_, K, V, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// Iterator over live `(&K, &V)` entries of an [`UnmanagedMap`].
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

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use blaze_own::testing::Counting;
    use blaze_own::{BrandedAlloc, DropWith, with_brand};

    use crate::BuildKeyHasher;

    use super::UnmanagedMap;

    #[test]
    fn unmanaged_map_size_is_24_bytes_and_zero_leak_on_counting() {
        assert_eq!(size_of::<UnmanagedMap<'_, [u8; 32], u32, BuildKeyHasher>>(), 24);
        assert_eq!(size_of::<UnmanagedMap<'_, u64, u32>>(), 24);

        let counting = Counting::new(blaze_own::testing::heap().alloc());
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut map: UnmanagedMap<'_, [u8; 32], u32, BuildKeyHasher> =
                UnmanagedMap::with_hasher(BuildKeyHasher::default());
            assert!(map.is_empty());

            for i in 0u32..512 {
                let mut k = [0u8; 32];
                k[..4].copy_from_slice(&i.to_le_bytes());
                assert_eq!(map.insert(&alloc, k, i * 3), None);
            }
            assert_eq!(map.len(), 512);

            for i in 0u32..512 {
                let mut k = [0u8; 32];
                k[..4].copy_from_slice(&i.to_le_bytes());
                assert_eq!(map.get(&k), Some(&(i * 3)));
                if i % 2 == 0 {
                    assert_eq!(map.insert(&alloc, k, i * 7), Some(i * 3));
                }
            }
            for i in (0u32..512).step_by(3) {
                let mut k = [0u8; 32];
                k[..4].copy_from_slice(&i.to_le_bytes());
                assert!(map.remove(&k).is_some());
                assert!(!map.contains_key(&k));
            }
            map.retain(|_, v| *v % 5 != 0);
            assert_eq!(map.iter().count(), map.len());
            map.clear();
            assert!(map.is_empty());

            let k = [0xAAu8; 32];
            map.insert(&alloc, k, 99);
            *map.get_mut(&k).expect("present") = 100;
            assert_eq!(map.get(&k), Some(&100));

            map.drop_with(&alloc);
        });
        counting.assert_empty();
    }

    #[test]
    fn unmanaged_map_try_with_capacity_consumes_linear_map_on_error() {
        let counting = Counting::new(blaze_own::testing::heap().alloc());
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            match UnmanagedMap::<u64, u32>::try_with_capacity_in(&alloc, usize::MAX) {
                Ok(m) => {
                    m.free(&alloc);
                    panic!("usize::MAX capacity must fail");
                }
                Err(_) => {}
            }

            let mut map = UnmanagedMap::<u64, u32>::try_with_capacity_in(&alloc, 16)
                .expect("small capacity succeeds");
            assert!(map.capacity() >= 16);
            assert_eq!(map.insert(&alloc, 42, 7), None);
            assert_eq!(map.get(&42), Some(&7));
            map.free(&alloc);
        });
        counting.assert_empty();
    }
}
