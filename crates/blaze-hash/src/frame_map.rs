//! [`FrameMap`] and [`FrameSet`]: hash tables in an arena that do not carry their allocator
//! (blaze-own's `UNMANAGED-RULES.md` section 2: "`HashMap<K, V>` / `HashSet<K>`"). A method
//! that may grow takes the arena first (`map.insert(&arena, k, v)`); the hasher is a type
//! parameter whose default is the tree's fixed-seed [`FixedState`].
//!
//! **One path.** The table is [`raw`](crate::raw)'s SwissTable: groups of [`SLOTS`] slots,
//! each group's tags in one control word, probed by `blaze_swiss`'s [`find`],
//! [`find_or_vacant`] and [`vacant`], laid out and allocated by `raw`'s `layout` and `allocate`
//! and walked by its [`Live`]; the same removal rule (a slot is left [`EMPTY`] only if its
//! group has an empty slot, else [`DEAD`]) and the same growth rule (the same size again when
//! at most half the limit is live, else at least twice). What differs is only where the memory
//! goes: growth is a fresh table from the arena and a rehash into it, the old table left to the
//! arena, never freed (`Arena`'s point 1); dropping the map drops its entries and frees
//! nothing. `RawTable` itself stores its allocator and frees on resize, so it is not reused as
//! a value: extracting an allocator-free core both share is the follow-up (the report's).
//!
//! **Size.** 24 bytes with a zero-sized hasher (`FixedState`, `BuildKeyHasher`): the control
//! words' pointer and three `u32`s (groups, entries, room left); the slots follow the control
//! words in the one block, at an offset computed from the group count. `Option<FrameMap>` is
//! 24 too. A `SipKey` hasher adds its 16 bytes.
//!
//! **Order.** Iteration is in slot order, a function of the inserts, the removals, the hasher
//! and the growth points alone, so the same calls give the same order on every run; but it is
//! not insertion order and not stable across a change of hasher or capacity: no key, record
//! or output may depend on it (the tree's rule). A table whose order reaches an output is an
//! [`OrderMap`](crate::OrderMap), or a `FrameVec` of pairs kept sorted.

use core::{
    fmt,
    iter::FusedIterator,
    marker::PhantomData,
    mem,
    ptr::{self, NonNull},
};

use blaze_own::{AllocFailure, Arena, Refused};
use blaze_swiss::{Ctrl, DEAD, EMPTY, find, find_or_vacant, live_tag, vacant};

use crate::{
    Equivalent, FixedState, KeyHash,
    raw::{self, Live, SLOTS, WHAT, limit},
};

type Word = Ctrl<SLOTS>;

/// A hash map of `K` to `V` in the arena borrowed for `'a`, hashed by `S`.
///
/// Invariants: `groups` is 0 (then `ctrl` is dangling, nothing is allocated, `items` and
/// `growth_left` are 0) or a power of two whose `limit` fits a `u32`; then `ctrl` is a block of
/// the arena, live for `'a`, made by `raw::allocate::<(K, V), _>` for `groups` groups: the
/// control words, then the slots at [`FrameMap::slots`]; a slot is initialized exactly where its
/// tag is live; `items + growth_left + dead slots == limit(groups)`.
pub struct FrameMap<'a, K, V, S = FixedState> {
    ctrl: NonNull<u64>,
    groups: u32,
    items: u32,
    growth_left: u32,
    hasher: S,
    /// Invariant in `'a`, as blaze-own's `Brand`: the map never outlives the arena borrow.
    _brand: PhantomData<fn(&'a ()) -> &'a ()>,
    _owns: PhantomData<(K, V)>,
}

// SAFETY: the map owns its entries and its hasher and holds no allocator; `&FrameMap` hands out
// only `&K`, `&V` and `&S`.
unsafe impl<K: Send, V: Send, S: Send> Send for FrameMap<'_, K, V, S> {}
// SAFETY: as above.
unsafe impl<K: Sync, V: Sync, S: Sync> Sync for FrameMap<'_, K, V, S> {}

impl<'a, K, V> FrameMap<'a, K, V, FixedState> {
    /// An empty map on the fixed-seed hasher: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameMap<'a, K, V, FixedState> {
        FrameMap::with_hasher(FixedState)
    }
}

impl<'a, K, V, S> FrameMap<'a, K, V, S> {
    /// An empty map on `hasher`: no allocation, no arena.
    #[inline]
    pub const fn with_hasher(hasher: S) -> FrameMap<'a, K, V, S> {
        FrameMap {
            ctrl: NonNull::dangling(),
            groups: 0,
            items: 0,
            growth_left: 0,
            hasher,
            _brand: PhantomData,
            _owns: PhantomData,
        }
    }

    /// The entries held.
    #[inline]
    pub fn len(&self) -> usize {
        self.items as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.items == 0
    }

    /// The entries it holds before it is made again.
    #[inline]
    pub fn capacity(&self) -> usize {
        (self.items + self.growth_left) as usize
    }

    #[inline]
    pub fn hasher(&self) -> &S {
        &self.hasher
    }

    /// Group `group`'s control word.
    #[inline]
    fn word(&self, group: usize) -> Word {
        debug_assert!(group < self.groups as usize);
        // SAFETY: `group < groups`: a word of the block, written when it was made.
        Ctrl::<SLOTS>(unsafe { *self.ctrl.as_ptr().add(group) })
    }

    #[inline]
    fn set_word(&mut self, group: usize, word: Word) {
        debug_assert!(group < self.groups as usize);
        // SAFETY: as `word`, with `&mut self`.
        unsafe { *self.ctrl.as_ptr().add(group) = word.0 };
    }

    /// The first slot of a table of `groups` groups at `ctrl`: past the control words, rounded
    /// up to the slot's alignment, which is the offset `raw`'s `layout` gives (`Layout::extend`
    /// pads the words' `groups * 8` bytes to the next layout's alignment).
    #[inline]
    fn slots_of(ctrl: NonNull<u64>, groups: usize) -> NonNull<(K, V)> {
        let offset = (groups * mem::size_of::<u64>()).next_multiple_of(mem::align_of::<(K, V)>());
        // SAFETY: `offset` is inside the block (or 0 past a dangling pointer for no groups),
        // where the layout put the slots.
        unsafe { ctrl.cast::<u8>().add(offset).cast() }
    }

    #[inline]
    fn slots(&self) -> NonNull<(K, V)> {
        Self::slots_of(self.ctrl, self.groups as usize)
    }

    /// Slot `index`'s address.
    #[inline]
    fn slot_ptr(&self, index: usize) -> *mut (K, V) {
        debug_assert!(index < self.groups as usize * SLOTS);
        // SAFETY: `index` is below the block's `groups * SLOTS` slots.
        unsafe { self.slots().as_ptr().add(index) }
    }

    /// The entry in live slot `index`.
    #[inline]
    fn entry(&self, index: usize) -> &(K, V) {
        // SAFETY: the caller's index is a live slot (a probe's or a walk's since the last
        // change), whose entry is initialized.
        unsafe { &*self.slot_ptr(index) }
    }

    /// The live slot of `hash` whose key is `key`.
    #[inline]
    fn find<Q: ?Sized + Equivalent<K>>(&self, hash: u64, key: &Q) -> Option<usize> {
        if self.groups == 0 {
            return None;
        }
        find(hash, live_tag(hash), self.groups as usize, |group| self.word(group), |at| {
            let index = at.index();
            key.equivalent(&self.entry(index).0).then_some(index)
        })
    }

    /// A walk of the live slots now.
    #[inline]
    fn live(&self) -> Live {
        Live::over(self.ctrl, self.groups as usize, self.len())
    }

    /// Takes the entry out of live slot `index`, leaving its tag as `raw`'s removal does.
    fn take(&mut self, index: usize) -> (K, V) {
        let (group, slot) = (index / SLOTS, index % SLOTS);
        let word = self.word(group);
        debug_assert!(word.tag_at(slot) != DEAD && word.tag_at(slot) != EMPTY);
        #[cfg(test)]
        let planted = plant::on(plant::FrameMapPlant::RemoveLeavesEmpty);
        #[cfg(not(test))]
        let planted = false;
        let left = if word.empty().any() {
            self.growth_left += 1;
            EMPTY
        } else if planted {
            // The planted bug leaves the room count alone, so the table keeps an empty slot
            // per group and a probe still ends: the bug shows as a lookup that stops short.
            EMPTY
        } else {
            DEAD
        };
        self.set_word(group, word.with(slot, left));
        self.items -= 1;
        // SAFETY: the slot was live and its tag no longer is, so the entry is read once.
        unsafe { self.slot_ptr(index).read() }
    }

    /// The entries, in slot order (unspecified: see the module's documentation).
    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter { live: self.live(), ctrl: self.ctrl, groups: self.groups as usize, slots: self.slots(), marker: PhantomData }
    }

    /// The keys, in slot order.
    #[inline]
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &K> + FusedIterator + '_ {
        self.iter().map(|(key, _)| key)
    }

    /// The values, in slot order.
    #[inline]
    pub fn values(&self) -> impl ExactSizeIterator<Item = &V> + FusedIterator + '_ {
        self.iter().map(|(_, value)| value)
    }

    /// Keeps the entries `keep` accepts, dropping the rest.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let mut live = self.live();
        while let Some(index) = live.next_in(self.ctrl, self.groups as usize) {
            // SAFETY: `index` is live; the entry is lent alone for the call.
            let (key, value) = unsafe { &mut *self.slot_ptr(index) };
            if !keep(key, value) {
                drop(self.take(index));
            }
        }
    }

    /// Drops every entry and marks every slot empty, keeping the table.
    pub fn clear(&mut self) {
        /// Clears every tag when the drops end, a panicking one too: the entries not yet
        /// dropped leak, and none is dropped twice.
        struct Untag<'m, 'a, K, V, S>(&'m mut FrameMap<'a, K, V, S>);
        impl<K, V, S> Drop for Untag<'_, '_, K, V, S> {
            fn drop(&mut self) {
                let groups = self.0.groups as usize;
                for group in 0..groups {
                    self.0.set_word(group, Ctrl::<SLOTS>(0));
                }
                // `limit` fits a `u32` (the type's invariant).
                self.0.growth_left = limit(groups) as u32;
            }
        }
        let mut live = self.live();
        self.items = 0;
        let (ctrl, groups) = (self.ctrl, self.groups as usize);
        let _untag = Untag(self);
        while let Some(index) = live.next_in(ctrl, groups) {
            // SAFETY: `index` was live before this clear, and is dropped once.
            unsafe { Self::slots_of(ctrl, groups).as_ptr().add(index).drop_in_place() };
        }
    }
}

impl<'a, K: Eq, V, S: KeyHash<K>> FrameMap<'a, K, V, S> {
    /// An empty map on `hasher` with room for `capacity` entries.
    pub fn try_with_capacity_and_hasher_in(
        arena: &Arena<'a>,
        capacity: usize,
        hasher: S,
    ) -> Result<FrameMap<'a, K, V, S>, AllocFailure> {
        let mut map = FrameMap::with_hasher(hasher);
        map.try_reserve(arena, capacity)?;
        Ok(map)
    }

    /// `key`'s hash under the map's hasher.
    #[inline]
    fn hash_of(&self, key: &K) -> u64 {
        // Named, as `S` may be `KeyHash` of a borrowed form too.
        <S as KeyHash<K>>::hash_key(&self.hasher, key)
    }

    /// Room for `additional` more entries without making the table again; a refusal leaves
    /// the map as it was.
    pub fn try_reserve(&mut self, arena: &Arena<'a>, additional: usize) -> Result<(), AllocFailure> {
        if additional <= self.growth_left as usize {
            return Ok(());
        }
        let overflow = AllocFailure::CapacityOverflow { what: WHAT, len: self.len(), additional };
        let wanted = self.len().checked_add(additional).ok_or(overflow)?;
        let full = limit(self.groups as usize);
        // `raw`'s rule: mostly dead slots, the same size again; else twice at least.
        let capacity = if wanted <= full / 2 { full } else { wanted.max(full + 1) };
        self.try_resize(arena, capacity)
    }

    /// [`FrameMap::try_reserve`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn reserve(&mut self, arena: &Arena<'a>, additional: usize) {
        if let Err(failure) = self.try_reserve(arena, additional) {
            arena.fail(failure);
        }
    }

    /// A fresh table for `capacity` entries from the arena, every entry moved into it by its
    /// hash; the old block is left to the arena. A hasher that panics part way leaves the map
    /// as it was: the fresh block owns nothing until it is taken, and is never dropped.
    #[cold]
    #[inline(never)]
    fn try_resize(&mut self, arena: &Arena<'a>, capacity: usize) -> Result<(), AllocFailure> {
        debug_assert!(capacity > self.len());
        let overflow = AllocFailure::CapacityOverflow { what: WHAT, len: self.len(), additional: capacity - self.len() };
        let groups = raw::groups_for(capacity)?;
        let (Ok(groups32), Ok(room)) = (u32::try_from(groups), u32::try_from(limit(groups))) else {
            return Err(overflow);
        };
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&arena.bump(), groups)?;
        debug_assert_eq!(slots, Self::slots_of(ctrl, groups), "the slots' offset is `raw::layout`'s");
        let mut live = self.live();
        while let Some(index) = live.next_in(self.ctrl, self.groups as usize) {
            let entry = self.slot_ptr(index);
            let hash = self.hash_of(&self.entry(index).0);
            let at = vacant(hash, groups, |group| {
                // SAFETY: `group < groups`: a word of the fresh block, all written.
                Ctrl::<SLOTS>(unsafe { *ctrl.as_ptr().add(group) })
            });
            // SAFETY: `at` is an empty slot of the fresh block; the entry is copied, and its
            // old slot is never read again once the fresh table is taken below.
            unsafe { ptr::copy_nonoverlapping(entry, slots.as_ptr().add(at.index()), 1) };
            // SAFETY: as above, `at.group < groups`.
            unsafe { *ctrl.as_ptr().add(at.group) = at.tagged(live_tag(hash)).0 };
        }
        self.ctrl = ctrl;
        self.groups = groups32;
        self.growth_left = room - self.items;
        Ok(())
    }

    /// Puts the entry in the empty slot of `hash` that a probe found, with room for it.
    #[inline]
    fn put(&mut self, at: blaze_swiss::At<SLOTS>, hash: u64, entry: (K, V)) -> usize {
        debug_assert!(self.growth_left > 0 && self.word(at.group).tag_at(at.slot) == EMPTY);
        let index = at.index();
        // SAFETY: slot `index` is in the block and EMPTY, holding no entry to overwrite.
        unsafe { self.slot_ptr(index).write(entry) };
        self.set_word(at.group, at.tagged(live_tag(hash)));
        self.items += 1;
        self.growth_left -= 1;
        index
    }

    /// The slot `key` (of `hash`) is in, or else a slot made for it with room: one probe when
    /// there is room, a find and a growth first when there is not. A refused growth gives the
    /// key back.
    fn slot_for(&mut self, arena: &Arena<'a>, hash: u64, key: &K) -> Result<Result<usize, blaze_swiss::At<SLOTS>>, AllocFailure> {
        if self.growth_left > 0 {
            return Ok(find_or_vacant(hash, live_tag(hash), self.groups as usize, |group| self.word(group), |at| {
                let index = at.index();
                key.equivalent(&self.entry(index).0).then_some(index)
            }));
        }
        if let Some(index) = self.find(hash, key) {
            return Ok(Ok(index));
        }
        self.try_reserve(arena, 1)?;
        Ok(Err(vacant(hash, self.groups as usize, |group| self.word(group))))
    }

    /// Maps `key` to `value`, giving back the value it had; a refused growth gives both back
    /// with why, the map as it was.
    pub fn try_insert(&mut self, arena: &Arena<'a>, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>> {
        let hash = self.hash_of(&key);
        match self.slot_for(arena, hash, &key) {
            Ok(Ok(index)) => {
                // SAFETY: `index` is live, lent alone.
                let held = unsafe { &mut (*self.slot_ptr(index)).1 };
                Ok(Some(mem::replace(held, value)))
            }
            Ok(Err(at)) => {
                self.put(at, hash, (key, value));
                Ok(None)
            }
            Err(why) => Err(Refused { value: (key, value), why }),
        }
    }

    /// [`FrameMap::try_insert`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn insert(&mut self, arena: &Arena<'a>, key: K, value: V) -> Option<V> {
        match self.try_insert(arena, key, value) {
            Ok(old) => old,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// `key`'s value, made by `make` and inserted when it has none (`make` runs only then, and
    /// after the room is had); a refused growth gives the key back, `make` not run.
    pub fn try_get_or_insert_with(
        &mut self,
        arena: &Arena<'a>,
        key: K,
        make: impl FnOnce() -> V,
    ) -> Result<&mut V, Refused<K>> {
        let hash = self.hash_of(&key);
        let index = match self.slot_for(arena, hash, &key) {
            Ok(Ok(index)) => index,
            Ok(Err(at)) => self.put(at, hash, (key, make())),
            Err(why) => return Err(Refused { value: key, why }),
        };
        // SAFETY: `index` is live, lent with `&mut self`.
        Ok(unsafe { &mut (*self.slot_ptr(index)).1 })
    }

    /// [`FrameMap::try_get_or_insert_with`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn get_or_insert_with(&mut self, arena: &Arena<'a>, key: K, make: impl FnOnce() -> V) -> &mut V {
        match self.try_get_or_insert_with(arena, key, make) {
            Ok(value) => value,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// The live slot of `key`.
    #[inline]
    fn find_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<usize>
    where
        S: KeyHash<Q>,
    {
        let hash = <S as KeyHash<Q>>::hash_key(&self.hasher, key);
        self.find(hash, key)
    }

    /// `key`'s value.
    #[inline]
    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        self.find_key(key).map(|index| &self.entry(index).1)
    }

    /// `key`'s value, to change.
    #[inline]
    pub fn get_mut<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<&mut V>
    where
        S: KeyHash<Q>,
    {
        let index = self.find_key(key)?;
        // SAFETY: `index` is live, lent with `&mut self`.
        Some(unsafe { &mut (*self.slot_ptr(index)).1 })
    }

    /// The key held equal to `key`, and its value.
    #[inline]
    pub fn get_key_value<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<(&K, &V)>
    where
        S: KeyHash<Q>,
    {
        self.find_key(key).map(|index| {
            let (key, value) = self.entry(index);
            (key, value)
        })
    }

    #[inline]
    pub fn contains_key<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.find_key(key).is_some()
    }

    /// Takes `key`'s entry out, giving its value.
    #[inline]
    pub fn remove<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<V>
    where
        S: KeyHash<Q>,
    {
        self.remove_entry(key).map(|(_, value)| value)
    }

    /// Takes `key`'s entry out.
    #[inline]
    pub fn remove_entry<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<(K, V)>
    where
        S: KeyHash<Q>,
    {
        let index = self.find_key(key)?;
        Some(self.take(index))
    }
}

impl<K, V, S: Default> Default for FrameMap<'_, K, V, S> {
    #[inline]
    fn default() -> Self {
        FrameMap::with_hasher(S::default())
    }
}

// SAFETY (`may_dangle` on `K` and `V` only, as `raw`'s): the drop drops the entries it owns
// (`_owns` tells dropck) and reads no borrow an entry holds; NOT on `'a`, whose arena holds
// the entries the drop reads.
unsafe impl<'a, #[may_dangle] K, #[may_dangle] V, S> Drop for FrameMap<'a, K, V, S> {
    fn drop(&mut self) {
        if mem::needs_drop::<(K, V)>() && self.items != 0 {
            let mut live = self.live();
            self.items = 0;
            while let Some(index) = live.next_in(self.ctrl, self.groups as usize) {
                // SAFETY: `index` was live, and is dropped once.
                unsafe { self.slot_ptr(index).drop_in_place() };
            }
        }
    }
}

impl<K: fmt::Debug, V: fmt::Debug, S> fmt::Debug for FrameMap<'_, K, V, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<'r, K, V, S> IntoIterator for &'r FrameMap<'_, K, V, S> {
    type Item = (&'r K, &'r V);
    type IntoIter = Iter<'r, K, V>;

    #[inline]
    fn into_iter(self) -> Iter<'r, K, V> {
        self.iter()
    }
}

/// The entries of a [`FrameMap`] by reference, in slot order ([`FrameMap::iter`]).
pub struct Iter<'r, K, V> {
    live: Live,
    ctrl: NonNull<u64>,
    groups: usize,
    slots: NonNull<(K, V)>,
    marker: PhantomData<&'r (K, V)>,
}

impl<K, V> Clone for Iter<'_, K, V> {
    fn clone(&self) -> Self {
        Iter { live: self.live.clone(), ctrl: self.ctrl, groups: self.groups, slots: self.slots, marker: PhantomData }
    }
}

// SAFETY: an `Iter` lends `&K` and `&V` only, as a `&FrameMap` does.
unsafe impl<K: Sync, V: Sync> Send for Iter<'_, K, V> {}
// SAFETY: as above.
unsafe impl<K: Sync, V: Sync> Sync for Iter<'_, K, V> {}

impl<'r, K, V> Iterator for Iter<'r, K, V> {
    type Item = (&'r K, &'r V);

    #[inline]
    fn next(&mut self) -> Option<(&'r K, &'r V)> {
        let index = self.live.next_in(self.ctrl, self.groups)?;
        // SAFETY: `index` is live in the table this walk was made of, lent for `'r`.
        let (key, value) = unsafe { &*self.slots.as_ptr().add(index) };
        Some((key, value))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.live.left();
        (left, Some(left))
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}
impl<K, V> FusedIterator for Iter<'_, K, V> {}

/// A hash set of `K` in the arena borrowed for `'a`, hashed by `S`: a [`FrameMap`] of `K` to
/// `()`, 24 bytes with a zero-sized hasher.
pub struct FrameSet<'a, K, S = FixedState> {
    map: FrameMap<'a, K, (), S>,
}

impl<'a, K> FrameSet<'a, K, FixedState> {
    /// An empty set on the fixed-seed hasher: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameSet<'a, K, FixedState> {
        FrameSet { map: FrameMap::new() }
    }
}

impl<'a, K, S> FrameSet<'a, K, S> {
    /// An empty set on `hasher`.
    #[inline]
    pub const fn with_hasher(hasher: S) -> FrameSet<'a, K, S> {
        FrameSet { map: FrameMap::with_hasher(hasher) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.map.capacity()
    }

    /// The keys, in slot order (unspecified: see the module's documentation).
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &K> + FusedIterator + '_ {
        self.map.keys()
    }

    /// Keeps the keys `keep` accepts.
    pub fn retain(&mut self, mut keep: impl FnMut(&K) -> bool) {
        self.map.retain(|key, ()| keep(key));
    }

    /// Drops every key, keeping the table.
    pub fn clear(&mut self) {
        self.map.clear();
    }
}

impl<'a, K: Eq, S: KeyHash<K>> FrameSet<'a, K, S> {
    /// Adds `key`: whether it was not held already. A refused growth gives it back with why.
    pub fn try_insert(&mut self, arena: &Arena<'a>, key: K) -> Result<bool, Refused<K>> {
        match self.map.try_insert(arena, key, ()) {
            Ok(old) => Ok(old.is_none()),
            Err(refused) => Err(Refused { value: refused.value.0, why: refused.why }),
        }
    }

    /// [`FrameSet::try_insert`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn insert(&mut self, arena: &Arena<'a>, key: K) -> bool {
        self.map.insert(arena, key, ()).is_none()
    }

    /// Room for `additional` more keys.
    pub fn try_reserve(&mut self, arena: &Arena<'a>, additional: usize) -> Result<(), AllocFailure> {
        self.map.try_reserve(arena, additional)
    }

    /// [`FrameSet::try_reserve`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn reserve(&mut self, arena: &Arena<'a>, additional: usize) {
        self.map.reserve(arena, additional);
    }

    #[inline]
    pub fn contains<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.contains_key(key)
    }

    /// The key held equal to `key`.
    #[inline]
    pub fn get<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<&K>
    where
        S: KeyHash<Q>,
    {
        self.map.get_key_value(key).map(|(key, ())| key)
    }

    /// Takes `key` out: whether it was held.
    #[inline]
    pub fn remove<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.map.remove_entry(key).is_some()
    }

    /// Takes the key held equal to `key` out.
    #[inline]
    pub fn take<Q: ?Sized + Equivalent<K>>(&mut self, key: &Q) -> Option<K>
    where
        S: KeyHash<Q>,
    {
        self.map.remove_entry(key).map(|(key, ())| key)
    }
}

impl<K, S: Default> Default for FrameSet<'_, K, S> {
    #[inline]
    fn default() -> Self {
        FrameSet { map: FrameMap::default() }
    }
}

impl<K: fmt::Debug, S> fmt::Debug for FrameSet<'_, K, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.map.keys()).finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(mem::size_of::<FrameMap<'static, u64, u64>>() == 24);
    assert!(mem::size_of::<Option<FrameMap<'static, u64, u64>>>() == 24);
    assert!(mem::size_of::<FrameSet<'static, u64>>() == 24);
};

/// The test-only plant of [`FrameMap`]'s oracle control (rule 53): a removal that always leaves
/// its slot empty, so a probe stops short of an entry placed past a group that was full.
#[cfg(test)]
pub(crate) mod plant {
    use core::cell::Cell;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum FrameMapPlant {
        Clean,
        /// `FrameMap::take` leaves `EMPTY` in a full group, where it must leave `DEAD`.
        RemoveLeavesEmpty,
    }

    std::thread_local! {
        static PLANTED: Cell<FrameMapPlant> = const { Cell::new(FrameMapPlant::Clean) };
    }

    pub(crate) fn on(plant: FrameMapPlant) -> bool {
        PLANTED.with(Cell::get) == plant
    }

    /// Runs `body` with `plant` planted on this thread, the clean code put back after.
    pub(crate) fn with<R>(plant: FrameMapPlant, body: impl FnOnce() -> R) -> R {
        struct Back(FrameMapPlant);
        impl Drop for Back {
            fn drop(&mut self) {
                PLANTED.with(|p| p.set(self.0));
            }
        }
        let _back = Back(PLANTED.with(|p| p.replace(plant)));
        body()
    }
}

#[cfg(test)]
mod tests {
    use std::{collections::BTreeMap, string::String, vec::Vec};

    use blaze_own::{Erased, Inline, testing::CountingBump};
    use blaze_sim::{Broke, Config, Tape};

    use super::{
        FrameMap, FrameSet,
        plant::{self, FrameMapPlant},
    };
    use crate::{FixedState, raw_tests::Clustered};

    fn cases(n: u32) -> Config {
        Config::cases(if cfg!(miri) { n.min(16) } else { n })
    }

    /// A map of `u16` to `u32` on `S`, against a `BTreeMap`, over an arena that counts every
    /// free, grow and shrink (none may happen): inserts, removals (many, so full groups fill
    /// with dead slots and growth rehashes them away), get-or-insert, retain, reserve, clear,
    /// every key looked up after every step.
    fn map_case<S: core::hash::BuildHasher + Default>(tape: &Tape) -> Result<(), Broke> {
        let inline = Inline::<{ 1 << 16 }>::new();
        let counted = Erased::new(CountingBump::new(&inline));
        let arena = counted.arena();
        {
            let mut map: FrameMap<'_, u16, u32, S> = FrameMap::default();
            let mut model: BTreeMap<u16, u32> = BTreeMap::new();
            let keys = 1 + tape.below(200, "keys") as u16;
            for _ in 0..tape.index(200, "steps") {
                let key = tape.below(u64::from(keys), "key") as u16;
                let value = tape.below(1000, "value") as u32;
                match tape.below(9, "op") {
                    0..=2 => {
                        if map.insert(&arena, key, value) != model.insert(key, value) {
                            return Err(Broke::Oracle(format!("insert {key}: the old value differs from the model")));
                        }
                    }
                    3..=5 => {
                        if map.remove(&key) != model.remove(&key) {
                            return Err(Broke::Oracle(format!("remove {key}: differs from the model")));
                        }
                    }
                    6 => {
                        let got = *map.get_or_insert_with(&arena, key, || value);
                        let want = *model.entry(key).or_insert(value);
                        if got != want {
                            return Err(Broke::Oracle(format!("get_or_insert_with {key}: {got}, the model {want}")));
                        }
                    }
                    7 => {
                        let m = 2 + tape.below(3, "m") as u16;
                        map.retain(|k, _| k % m != 0);
                        model.retain(|k, _| k % m != 0);
                    }
                    _ if tape.coin("clear") => {
                        map.clear();
                        model.clear();
                    }
                    _ => map.reserve(&arena, tape.index(40, "additional")),
                }
                if map.len() != model.len() || map.capacity() < map.len() {
                    return Err(Broke::Oracle(format!(
                        "len {} capacity {}: differs from the model's len {}",
                        map.len(),
                        map.capacity(),
                        model.len()
                    )));
                }
                for probe in 0..keys {
                    if map.get(&probe) != model.get(&probe) {
                        return Err(Broke::Oracle(format!("get {probe}: differs from the model")));
                    }
                }
                let mut walked: Vec<(u16, u32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
                walked.sort_unstable();
                let modelled: Vec<(u16, u32)> = model.iter().map(|(k, v)| (*k, *v)).collect();
                if walked != modelled {
                    return Err(Broke::Oracle(String::from("the walk differs from the model")));
                }
            }
        }
        let bump = counted.inner();
        if bump.frees() + bump.grows() + bump.shrinks() != 0 {
            return Err(Broke::Oracle(format!(
                "the map called the arena back: {} deallocate, {} grow, {} shrink",
                bump.frees(),
                bump.grows(),
                bump.shrinks()
            )));
        }
        Ok(())
    }

    /// The refinement: `FrameMap` matches a `BTreeMap` on the tree's hasher and on one that
    /// crowds every key into two groups with one tag, and never calls the arena back.
    #[test]
    fn frame_map_matches_a_btree_map() {
        blaze_sim::check(cases(200), map_case::<FixedState>);
        blaze_sim::check(cases(200), map_case::<Clustered>);
    }

    #[test]
    #[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_map_matches_a_btree_map`")]
    fn the_oracle_catches_a_removal_that_leaves_a_full_group_empty() {
        let run = |tape: &Tape, p: FrameMapPlant| plant::with(p, || map_case::<Clustered>(tape));
        blaze_sim::control(cases(300), FrameMapPlant::Clean, FrameMapPlant::RemoveLeavesEmpty, "differs from the model", run);
    }

    #[test]
    fn a_refused_growth_keeps_the_map() {
        // Room for the first table (one group: 8 words + 8 slots of 8 bytes, 72 bytes), not a
        // second.
        let inline = Inline::<96>::new();
        let counted = Erased::new(CountingBump::new(&inline));
        let arena = counted.arena();
        let mut map: FrameMap<'_, u32, u32> = FrameMap::new();
        for key in 0..7 {
            map.insert(&arena, key, key * 10);
        }
        let refused = map.try_insert(&arena, 7, 70).expect_err("an eighth needs a second table");
        assert_eq!(refused.value, (7, 70), "the entry comes back");
        assert_eq!(map.len(), 7);
        for key in 0..7 {
            assert_eq!(map.get(&key), Some(&(key * 10)));
        }
        let refused = map.try_get_or_insert_with(&arena, 9, || unreachable!("not run on a refusal")).expect_err("full");
        assert_eq!(refused.value, 9);
        assert_eq!(map.try_insert(&arena, 3, 33).expect("a replace needs no room"), Some(30));
        counted.inner().assert_never_freed();
    }

    #[test]
    fn a_set_holds_each_key_once() {
        let arena = blaze_own::testing::arena();
        let mut set: FrameSet<'_, u64> = FrameSet::new();
        assert!(set.insert(&arena, 5));
        assert!(!set.insert(&arena, 5));
        assert!(set.contains(&5));
        assert!(set.remove(&5));
        assert!(!set.contains(&5));
        for key in 0..100 {
            set.insert(&arena, key);
        }
        assert_eq!(set.len(), 100);
        set.retain(|key| key % 2 == 0);
        assert_eq!(set.len(), 50);
        let mut keys: Vec<u64> = set.iter().copied().collect();
        keys.sort_unstable();
        assert_eq!(keys, (0..100).step_by(2).collect::<Vec<u64>>());
    }
}
