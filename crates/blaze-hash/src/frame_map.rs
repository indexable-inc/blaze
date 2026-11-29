//! [`FrameMap`] and [`FrameSet`]: hash tables in an arena that do not carry their allocator
//! (blaze-own's `UNMANAGED-RULES.md` section 2: "`HashMap<K, V>` / `HashSet<K>`"). A method
//! that may grow takes the arena first (`map.insert(&arena, k, v)`); the hasher is a type
//! parameter whose default is the tree's fixed-seed [`FixedState`].
//!
//! **One path.** The table is [`raw`](crate::raw)'s SwissTable: groups of [`SLOTS`] slots,
//! each group's tags in one control word, probed by `blaze_swiss`'s [`find`],
//! [`find_or_vacant`] and [`vacant`], laid out and allocated by `raw`'s `layout` and `allocate`
//! and walked by its [`Live`]. Placing an entry, the removal rule (a slot is left [`EMPTY`]
//! only if its group has an empty slot, else [`DEAD`]), the growth plan (the same size again
//! when at most half the limit is live, else at least twice) and the move into a grown table
//! are `raw`'s allocator-free core (`fill`, `removal`, `growth_plan`, `rehash`), the functions
//! `RawTable` calls too. What differs is only where the memory goes: growth is a fresh table
//! from the arena and a rehash into it, the old table left to the arena, never freed (`Arena`'s
//! point 1); dropping the map drops its entries and frees nothing. `RawTable` is not reused as
//! a value: it stores its allocator and frees what it replaces, and its `usize` counts and
//! slots pointer would make the map 40 bytes, not 24.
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
    ptr::NonNull,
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

// The sized constructors live on `FixedState` alone, as `new` does (std's `HashMap::new` and
// `with_capacity` on `RandomState`): a defaulted parameter does not drive inference in a
// value path, so a form generic in `S` left `FrameMap::with_capacity_in(&arena, n)` with its
// hasher unknown wherever the binding's type was not written. Another hasher sizes through
// `with_capacity_and_hasher_in(&arena, n, S::default())`.
impl<'a, K: Eq, V> FrameMap<'a, K, V, FixedState>
where
    FixedState: KeyHash<K>,
{
    /// An empty map on the tree's fixed seed with room for `capacity` entries: the form of
    /// `HashMap::with_capacity_in(n, alloc)`.
    pub fn try_with_capacity_in(arena: &Arena<'a>, capacity: usize) -> Result<FrameMap<'a, K, V, FixedState>, AllocFailure> {
        FrameMap::try_with_capacity_and_hasher_in(arena, capacity, FixedState)
    }

    /// [`FrameMap::try_with_capacity_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn with_capacity_in(arena: &Arena<'a>, capacity: usize) -> FrameMap<'a, K, V, FixedState> {
        FrameMap::with_capacity_and_hasher_in(arena, capacity, FixedState)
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

    /// The bare parts, for `raw`'s core.
    #[inline]
    fn parts(&self) -> raw::Parts<(K, V)> {
        raw::Parts { ctrl: self.ctrl, slots: self.slots(), groups: self.groups as usize }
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
    fn slot_entry(&self, index: usize) -> &(K, V) {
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
            key.equivalent(&self.slot_entry(index).0).then_some(index)
        })
    }

    /// Puts the entry in the empty slot of `hash` that a probe found, with room for it.
    #[inline]
    fn put(&mut self, at: blaze_swiss::At<SLOTS>, hash: u64, entry: (K, V)) -> usize {
        debug_assert!(self.growth_left > 0 && self.word(at.group).tag_at(at.slot) == EMPTY);
        let index = at.index();
        // SAFETY: slot `index` is in the block (a probe of this table with no change since)
        // and EMPTY, holding no entry to overwrite.
        unsafe { raw::fill(self.parts(), at, hash, entry) };
        self.items += 1;
        self.growth_left -= 1;
        index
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

    /// A clone of the map in `arena` (any arena: the copy's lifetime is that arena's). The table
    /// layout is copied, not re-inserted: each entry is cloned into the same slot under the same
    /// tag, and the dead slots stay dead, so the copy iterates in the source's order and its
    /// probes and growth points are the source's. A clone that panics leaves a copy holding
    /// exactly the entries cloned before it, which it drops.
    pub fn try_clone_in<'b>(&self, arena: &Arena<'b>) -> Result<FrameMap<'b, K, V, S>, AllocFailure>
    where
        K: Clone,
        V: Clone,
        S: Clone,
    {
        let mut copy = FrameMap::with_hasher(self.hasher.clone());
        let groups = self.groups as usize;
        if groups == 0 {
            return Ok(copy);
        }
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&arena.bump(), groups)?;
        copy.ctrl = ctrl;
        copy.groups = self.groups;
        debug_assert_eq!(slots, copy.slots(), "the slots' offset is `raw::layout`'s");
        // Each slot is tagged once its entry is written (the words start empty), so the copy
        // owns exactly the entries cloned so far, which a panicking clone has it drop.
        let mut live = self.live();
        while let Some(index) = live.next_in(self.ctrl, groups) {
            let (key, value) = self.slot_entry(index);
            let entry = (key.clone(), value.clone());
            // SAFETY: `index` is a slot of the copy's block, which has the source's groups, and
            // is EMPTY in it (not yet tagged), holding nothing to overwrite.
            unsafe { copy.slot_ptr(index).write(entry) };
            let (group, slot) = (index / SLOTS, index % SLOTS);
            let word = copy.word(group).with(slot, self.word(group).tag_at(slot));
            copy.set_word(group, word);
            copy.items += 1;
        }
        // The planted bug of the clone control: the dead tags left out, so the copy's probes
        // stop at an EMPTY slot where the source's go on.
        #[cfg(test)]
        let planted = plant::on(plant::FrameMapPlant::CloneDropsDead);
        #[cfg(not(test))]
        let planted = false;
        if !planted {
            // Every live tag is the source's now; the source's words add its dead ones.
            for group in 0..groups {
                copy.set_word(group, self.word(group));
            }
        }
        copy.growth_left = self.growth_left;
        Ok(copy)
    }

    /// [`FrameMap::try_clone_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn clone_in<'b>(&self, arena: &Arena<'b>) -> FrameMap<'b, K, V, S>
    where
        K: Clone,
        V: Clone,
        S: Clone,
    {
        match self.try_clone_in(arena) {
            Ok(copy) => copy,
            Err(failure) => arena.fail(failure),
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

    /// [`FrameMap::try_with_capacity_and_hasher_in`], panicking with the refusal, naming the
    /// arena.
    #[track_caller]
    pub fn with_capacity_and_hasher_in(arena: &Arena<'a>, capacity: usize, hasher: S) -> FrameMap<'a, K, V, S> {
        match FrameMap::try_with_capacity_and_hasher_in(arena, capacity, hasher) {
            Ok(map) => map,
            Err(failure) => arena.fail(failure),
        }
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
        match raw::growth_plan(self.len(), self.growth_left as usize, self.groups as usize, additional)? {
            None => Ok(()),
            Some(capacity) => self.try_resize(arena, capacity),
        }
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
        // SAFETY: `self.parts()` is the map's table with `self.len()` live; the fresh block was
        // just made by `allocate` for `groups` groups (words empty, `limit(groups) >= capacity
        // > len`), apart from the map's; the map takes it below only once every entry moved.
        let moved = unsafe {
            raw::rehash(self.parts(), self.len(), raw::Parts { ctrl, slots, groups }, |entry: &(K, V)| self.hash_of(&entry.0))
        };
        debug_assert_eq!(moved, self.len());
        self.ctrl = ctrl;
        self.groups = groups32;
        self.growth_left = room - self.items;
        Ok(())
    }

    /// The slot `key` (of `hash`) is in, or else a slot made for it with room: one probe when
    /// there is room, a find and a growth first when there is not. A refused growth gives the
    /// key back.
    fn slot_for(&mut self, arena: &Arena<'a>, hash: u64, key: &K) -> Result<Result<usize, blaze_swiss::At<SLOTS>>, AllocFailure> {
        if self.growth_left > 0 {
            return Ok(find_or_vacant(hash, live_tag(hash), self.groups as usize, |group| self.word(group), |at| {
                let index = at.index();
                key.equivalent(&self.slot_entry(index).0).then_some(index)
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

    /// Every entry of `items` inserted in order, a key already held getting the new value as
    /// [`FrameMap::insert`] gives it. Room is reserved first from the size hint's lower bound:
    /// all of it for an empty map, half of it otherwise (some keys may be held already, as
    /// hashbrown's `extend`). A refused growth is returned, the map holding what it held and
    /// every entry inserted before (the entry that did not fit and the rest of the iterator are
    /// dropped), as `FrameVec::try_extend`.
    pub fn try_extend(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = (K, V)>) -> Result<(), AllocFailure> {
        let items = items.into_iter();
        let hint = items.size_hint().0;
        self.try_reserve(arena, if self.is_empty() { hint } else { hint.div_ceil(2) })?;
        for (key, value) in items {
            if let Err(refused) = self.try_insert(arena, key, value) {
                return Err(refused.why);
            }
        }
        Ok(())
    }

    /// [`FrameMap::try_extend`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn extend(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = (K, V)>) {
        if let Err(failure) = self.try_extend(arena, items) {
            arena.fail(failure);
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

    /// `key`'s entry, found or made room for in one probe: [`FrameEntry::Occupied`] when the map
    /// holds `key`, else [`FrameEntry::Vacant`] with room for it already had, so nothing after
    /// takes the arena (`map.entry(&arena, k).or_insert(v)`, `.and_modify(f).or_default()`). A
    /// refused growth (only an absent key with no room left grows) gives the key back, the map
    /// as it was.
    pub fn try_entry<'m>(&'m mut self, arena: &Arena<'a>, key: K) -> Result<FrameEntry<'m, 'a, K, V, S>, Refused<K>> {
        let hash = self.hash_of(&key);
        // The planted bug of the entry control: a key the map holds taken as absent (the
        // probe for it skipped), so it is put in a second slot.
        #[cfg(test)]
        if plant::on(plant::FrameMapPlant::EntryMissesHeld) && self.growth_left > 0 {
            let at = vacant(hash, self.groups as usize, |group| self.word(group));
            return Ok(FrameEntry::Vacant(VacantFrameEntry { map: self, at, hash, key }));
        }
        match self.slot_for(arena, hash, &key) {
            Ok(Ok(index)) => Ok(FrameEntry::Occupied(OccupiedFrameEntry { map: self, index })),
            Ok(Err(at)) => Ok(FrameEntry::Vacant(VacantFrameEntry { map: self, at, hash, key })),
            Err(why) => Err(Refused { value: key, why }),
        }
    }

    /// [`FrameMap::try_entry`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn entry<'m>(&'m mut self, arena: &Arena<'a>, key: K) -> FrameEntry<'m, 'a, K, V, S> {
        match self.try_entry(arena, key) {
            Ok(entry) => entry,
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
        self.find_key(key).map(|index| &self.slot_entry(index).1)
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
            let (key, value) = self.slot_entry(index);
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

/// A key's place in a [`FrameMap`] ([`FrameMap::entry`]): held, or not held with room for it
/// already had, so no method here takes the arena. The map is borrowed for `'m`.
pub enum FrameEntry<'m, 'a, K, V, S> {
    Occupied(OccupiedFrameEntry<'m, 'a, K, V, S>),
    Vacant(VacantFrameEntry<'m, 'a, K, V, S>),
}

/// A key the map holds: its live slot.
pub struct OccupiedFrameEntry<'m, 'a, K, V, S> {
    map: &'m mut FrameMap<'a, K, V, S>,
    /// Live, found by the probe; the map unchanged since (it is borrowed here).
    index: usize,
}

/// A key the map does not hold, and the empty slot the probe ended on, with room for it
/// (`growth_left > 0`).
pub struct VacantFrameEntry<'m, 'a, K, V, S> {
    map: &'m mut FrameMap<'a, K, V, S>,
    /// EMPTY, found by the probe of `hash`; the map unchanged since.
    at: blaze_swiss::At<SLOTS>,
    hash: u64,
    key: K,
}

impl<'m, 'a, K, V, S> FrameEntry<'m, 'a, K, V, S> {
    /// The key: the held one, or the one given.
    #[inline]
    pub fn key(&self) -> &K {
        match self {
            FrameEntry::Occupied(entry) => entry.key(),
            FrameEntry::Vacant(entry) => entry.key(),
        }
    }

    /// The held value, or `value` put in.
    #[inline]
    pub fn or_insert(self, value: V) -> &'m mut V {
        match self {
            FrameEntry::Occupied(entry) => entry.into_mut(),
            FrameEntry::Vacant(entry) => entry.insert(value),
        }
    }

    /// The held value, or `make()`'s put in (`make` runs only then).
    #[inline]
    pub fn or_insert_with(self, make: impl FnOnce() -> V) -> &'m mut V {
        match self {
            FrameEntry::Occupied(entry) => entry.into_mut(),
            FrameEntry::Vacant(entry) => entry.insert(make()),
        }
    }

    /// The held value, or `make(&key)`'s put in.
    #[inline]
    pub fn or_insert_with_key(self, make: impl FnOnce(&K) -> V) -> &'m mut V {
        match self {
            FrameEntry::Occupied(entry) => entry.into_mut(),
            FrameEntry::Vacant(entry) => {
                let value = make(&entry.key);
                entry.insert(value)
            }
        }
    }

    /// The held value, or `V::default()` put in.
    #[inline]
    pub fn or_default(self) -> &'m mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }

    /// `change` run on the held value; a vacant entry is left as it is.
    #[inline]
    pub fn and_modify(self, change: impl FnOnce(&mut V)) -> Self {
        match self {
            FrameEntry::Occupied(mut entry) => {
                change(entry.get_mut());
                FrameEntry::Occupied(entry)
            }
            vacant => vacant,
        }
    }

    /// `value` as the key's value, held or not: the held entry's value replaced, or the entry
    /// put in. The occupied entry it then is.
    #[inline]
    pub fn insert_entry(self, value: V) -> OccupiedFrameEntry<'m, 'a, K, V, S> {
        match self {
            FrameEntry::Occupied(mut entry) => {
                entry.insert(value);
                entry
            }
            FrameEntry::Vacant(entry) => entry.insert_entry(value),
        }
    }
}

impl<'m, 'a, K, V, S> OccupiedFrameEntry<'m, 'a, K, V, S> {
    /// The held key.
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
        // SAFETY: `index` is live (the probe's, the map unchanged since), lent with `&mut self`.
        unsafe { &mut (*self.map.slot_ptr(self.index)).1 }
    }

    /// The value, lent for as long as the map was.
    #[inline]
    pub fn into_mut(self) -> &'m mut V {
        // SAFETY: as `get_mut`, for the map's borrow `'m`, which this entry gives up.
        unsafe { &mut (*self.map.slot_ptr(self.index)).1 }
    }

    /// `value` in place of the held value, which it gives back.
    #[inline]
    pub fn insert(&mut self, value: V) -> V {
        mem::replace(self.get_mut(), value)
    }

    /// Takes the entry out of the map, giving its value.
    #[inline]
    pub fn remove(self) -> V {
        self.remove_entry().1
    }

    /// Takes the entry out of the map.
    #[inline]
    pub fn remove_entry(self) -> (K, V) {
        self.map.take(self.index)
    }
}

impl<'m, 'a, K, V, S> VacantFrameEntry<'m, 'a, K, V, S> {
    /// The key given.
    #[inline]
    pub fn key(&self) -> &K {
        &self.key
    }

    /// The key given back, nothing put in.
    #[inline]
    pub fn into_key(self) -> K {
        self.key
    }

    /// Puts the key in with `value` (no probe again, no growth: the room was had), lending the
    /// value for as long as the map was.
    #[inline]
    pub fn insert(self, value: V) -> &'m mut V {
        self.insert_entry(value).into_mut()
    }

    /// Puts the key in with `value`; the occupied entry it is now.
    #[inline]
    pub fn insert_entry(self, value: V) -> OccupiedFrameEntry<'m, 'a, K, V, S> {
        let VacantFrameEntry { map, at, hash, key } = self;
        let index = map.put(at, hash, (key, value));
        OccupiedFrameEntry { map, index }
    }
}

impl<K: fmt::Debug, V: fmt::Debug, S> fmt::Debug for FrameEntry<'_, '_, K, V, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FrameEntry::Occupied(entry) => f.debug_tuple("Occupied").field(entry.key()).field(entry.get()).finish(),
            FrameEntry::Vacant(entry) => f.debug_tuple("Vacant").field(entry.key()).finish(),
        }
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

// On `FixedState` alone, as `FrameMap`'s sized constructors (why: there).
impl<'a, K: Eq> FrameSet<'a, K, FixedState>
where
    FixedState: KeyHash<K>,
{
    /// An empty set on the tree's fixed seed with room for `capacity` keys: the form of
    /// `HashSet::with_capacity_in(n, alloc)`.
    pub fn try_with_capacity_in(arena: &Arena<'a>, capacity: usize) -> Result<FrameSet<'a, K, FixedState>, AllocFailure> {
        Ok(FrameSet { map: FrameMap::try_with_capacity_in(arena, capacity)? })
    }

    /// [`FrameSet::try_with_capacity_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn with_capacity_in(arena: &Arena<'a>, capacity: usize) -> FrameSet<'a, K, FixedState> {
        FrameSet { map: FrameMap::with_capacity_in(arena, capacity) }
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

    /// A clone of the set in `arena`, in the source's slot order ([`FrameMap::try_clone_in`]:
    /// the table layout copied, not re-inserted).
    pub fn try_clone_in<'b>(&self, arena: &Arena<'b>) -> Result<FrameSet<'b, K, S>, AllocFailure>
    where
        K: Clone,
        S: Clone,
    {
        Ok(FrameSet { map: self.map.try_clone_in(arena)? })
    }

    /// [`FrameSet::try_clone_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn clone_in<'b>(&self, arena: &Arena<'b>) -> FrameSet<'b, K, S>
    where
        K: Clone,
        S: Clone,
    {
        FrameSet { map: self.map.clone_in(arena) }
    }
}

impl<'a, K: Eq, S: KeyHash<K>> FrameSet<'a, K, S> {
    /// An empty set on `hasher` with room for `capacity` keys.
    pub fn try_with_capacity_and_hasher_in(arena: &Arena<'a>, capacity: usize, hasher: S) -> Result<FrameSet<'a, K, S>, AllocFailure> {
        Ok(FrameSet { map: FrameMap::try_with_capacity_and_hasher_in(arena, capacity, hasher)? })
    }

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

    /// Every key of `items` added, in order ([`FrameMap::try_extend`]: room reserved first from
    /// the size hint; a refused growth returned with the keys added before kept, the rest
    /// dropped).
    pub fn try_extend(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = K>) -> Result<(), AllocFailure> {
        self.map.try_extend(arena, items.into_iter().map(|key| (key, ())))
    }

    /// [`FrameSet::try_extend`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn extend(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = K>) {
        self.map.extend(arena, items.into_iter().map(|key| (key, ())));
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

/// The test-only plants of [`FrameMap`]'s oracle controls (rule 53): a removal that always
/// leaves its slot empty, so a probe stops short of an entry placed past a group that was full;
/// an entry that never finds a held key; a clone that leaves the dead slots out.
#[cfg(test)]
pub(crate) mod plant {
    use core::cell::Cell;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum FrameMapPlant {
        Clean,
        /// `FrameMap::take` leaves `EMPTY` in a full group, where it must leave `DEAD`.
        RemoveLeavesEmpty,
        /// `FrameMap::try_entry` skips the probe for a held key when there is room: a held key
        /// comes back vacant and is put in a second slot.
        EntryMissesHeld,
        /// `FrameMap::try_clone_in` copies the live tags only: the source's dead slots are
        /// EMPTY in the copy, so a probe there stops short of an entry placed past them.
        CloneDropsDead,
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
        FrameEntry, FrameMap, FrameSet,
        plant::{self, FrameMapPlant},
    };
    use crate::{FixedState, raw_tests::Clustered};

    fn cases(n: u32) -> Config {
        Config::cases(if cfg!(miri) { n.min(16) } else { n })
    }

    /// A map of `u16` to `u32` on `S`, against a `BTreeMap`, over an arena that counts every
    /// free, grow and shrink (none may happen): inserts, removals (many, so full groups fill
    /// with dead slots and growth rehashes them away), get-or-insert, retain, reserve, clear,
    /// extend (an exact hint and none, keys repeated and held already), a clone into this arena
    /// and another that must walk in the source's order (the steps after go on with the copy),
    /// every key looked up after every step.
    fn map_case<S: core::hash::BuildHasher + Default + Clone>(tape: &Tape) -> Result<(), Broke> {
        // Room for every table a case leaves behind: the grown ones and one per clone (a table
        // of at most 64 groups of 72 bytes, 4.6 KiB, on a twelfth of 200 steps: past 64 KiB).
        let inline = Inline::<{ 1 << 18 }>::new();
        let counted = Erased::new(CountingBump::new(&inline));
        let arena = counted.arena();
        {
            let mut map: FrameMap<'_, u16, u32, S> = FrameMap::default();
            let mut model: BTreeMap<u16, u32> = BTreeMap::new();
            let keys = 1 + tape.below(200, "keys") as u16;
            for _ in 0..tape.index(200, "steps") {
                let key = tape.below(u64::from(keys), "key") as u16;
                let value = tape.below(1000, "value") as u32;
                match tape.below(12, "op") {
                    0..=2 => {
                        if map.insert(&arena, key, value) != model.insert(key, value) {
                            return Err(Broke::Oracle(format!("insert {key}: the old value differs from the model")));
                        }
                    }
                    9 => {
                        // Keys from `key` on, wrapping: some held, some repeated in the batch
                        // (the later value wins, as `insert`'s).
                        let pairs: Vec<(u16, u32)> = (0..tape.index(12, "n") as u16)
                            .map(|i| ((key + i % 5) % keys, value + u32::from(i)))
                            .collect();
                        map.extend(&arena, pairs.iter().copied());
                        model.extend(pairs.iter().copied());
                    }
                    10 => {
                        // A filter promises nothing: the table grows part way through.
                        let n = tape.index(12, "n") as u16;
                        let pairs = move || (0..n).filter(|i| i % 3 != 1).map(move |i| ((key + i) % keys, value + u32::from(i)));
                        map.try_extend(&arena, pairs())
                            .map_err(|failure| Broke::Oracle(format!("try_extend of {n} refused: {failure:?}")))?;
                        model.extend(pairs());
                    }
                    11 => {
                        let walked: Vec<(u16, u32)> = map.iter().map(|(k, v)| (*k, *v)).collect();
                        let elsewhere: Vec<(u16, u32)> = blaze_own::testing::with_arena(|other| {
                            map.clone_in(&other).iter().map(|(k, v)| (*k, *v)).collect()
                        });
                        if elsewhere != walked {
                            return Err(Broke::Oracle(String::from("a clone in another arena walks in an order that differs from the source's")));
                        }
                        let copy = map
                            .try_clone_in(&arena)
                            .map_err(|failure| Broke::Oracle(format!("try_clone_in refused: {failure:?}")))?;
                        if !copy.iter().eq(map.iter()) || copy.capacity() != map.capacity() {
                            return Err(Broke::Oracle(String::from("a clone's walk or capacity differs from the source's")));
                        }
                        // The steps after go on with the copy.
                        map = copy;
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
    #[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_map_matches_a_btree_map`")]
    fn the_oracle_catches_a_clone_that_leaves_the_dead_slots_out() {
        let run = |tape: &Tape, p: FrameMapPlant| plant::with(p, || map_case::<Clustered>(tape));
        blaze_sim::control(cases(300), FrameMapPlant::Clean, FrameMapPlant::CloneDropsDead, "differs from the model", run);
    }

    /// The entry API against `BTreeMap`'s: `or_insert`, `or_insert_with`, `or_default`,
    /// `and_modify`, an occupied entry's `insert` and `remove`, a vacant entry's `insert` and
    /// `into_key`, and `key`, every key looked up after every step, over a counting arena.
    fn entry_case(tape: &Tape) -> Result<(), Broke> {
        let inline = Inline::<{ 1 << 16 }>::new();
        let counted = Erased::new(CountingBump::new(&inline));
        let arena = counted.arena();
        let mut map: FrameMap<'_, u16, u32, Clustered> = FrameMap::default();
        let mut model: BTreeMap<u16, u32> = BTreeMap::new();
        let keys = 1 + tape.below(120, "keys") as u16;
        for _ in 0..tape.index(150, "steps") {
            let key = tape.below(u64::from(keys), "key") as u16;
            let value = tape.below(1000, "value") as u32;
            let (got, want) = match tape.below(8, "op") {
                0 => (*map.entry(&arena, key).or_insert(value), *model.entry(key).or_insert(value)),
                1 => (*map.entry(&arena, key).or_insert_with(|| value + 1), *model.entry(key).or_insert_with(|| value + 1)),
                2 => (*map.entry(&arena, key).or_default(), *model.entry(key).or_default()),
                3 => (
                    *map.entry(&arena, key).and_modify(|held| *held += 7).or_insert(value),
                    *model.entry(key).and_modify(|held| *held += 7).or_insert(value),
                ),
                4 => {
                    let ours = match map.entry(&arena, key) {
                        FrameEntry::Occupied(mut held) => held.insert(value),
                        FrameEntry::Vacant(empty) => {
                            if *empty.key() != key {
                                return Err(Broke::Oracle(format!("a vacant entry's key {} for {key}", empty.key())));
                            }
                            *empty.insert(value) + 1_000_000
                        }
                    };
                    let theirs = match model.entry(key) {
                        std::collections::btree_map::Entry::Occupied(mut held) => held.insert(value),
                        std::collections::btree_map::Entry::Vacant(empty) => *empty.insert(value) + 1_000_000,
                    };
                    (ours, theirs)
                }
                5 => {
                    let ours = match map.entry(&arena, key) {
                        FrameEntry::Occupied(held) => held.remove(),
                        FrameEntry::Vacant(empty) => u32::from(empty.into_key()) + 1_000_000,
                    };
                    let theirs = match model.entry(key) {
                        std::collections::btree_map::Entry::Occupied(held) => held.remove(),
                        std::collections::btree_map::Entry::Vacant(empty) => u32::from(*empty.key()) + 1_000_000,
                    };
                    (ours, theirs)
                }
                6 => (u32::from(*map.entry(&arena, key).key()), u32::from(key)),
                _ => {
                    // Plain removals, so groups fill with dead slots and the probe must walk past
                    // them.
                    (map.remove(&key).unwrap_or(0), model.remove(&key).unwrap_or(0))
                }
            };
            if got != want {
                return Err(Broke::Oracle(format!("entry {key}: {got}, differs from the model's {want}")));
            }
            if map.len() != model.len() {
                return Err(Broke::Oracle(format!("len {}: differs from the model's {}", map.len(), model.len())));
            }
            for probe in 0..keys {
                if map.get(&probe) != model.get(&probe) {
                    return Err(Broke::Oracle(format!("get {probe}: differs from the model")));
                }
            }
        }
        drop(map);
        counted.inner().assert_never_freed();
        Ok(())
    }

    /// The refinement: the entry API matches `BTreeMap`'s on a hasher that crowds keys together.
    #[test]
    fn frame_map_entries_match_a_btree_map() {
        blaze_sim::check(cases(300), entry_case);
    }

    #[test]
    #[cfg_attr(miri, ignore = "a planted bug: tests the oracle, not unsafe code; its clean half is `frame_map_entries_match_a_btree_map`")]
    fn the_oracle_catches_an_entry_that_misses_a_held_key() {
        let run = |tape: &Tape, p: FrameMapPlant| plant::with(p, || entry_case(tape));
        blaze_sim::control(cases(300), FrameMapPlant::Clean, FrameMapPlant::EntryMissesHeld, "differs from the model", run);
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

    /// A set's `extend` adds each key once (repeats and held keys too), and its clone, in this
    /// arena or another, walks in the source's slot order.
    #[test]
    fn a_set_extends_and_clones_in_slot_order() {
        blaze_own::testing::with_arena(|arena| {
            let mut set: FrameSet<'_, u64, Clustered> = FrameSet::default();
            set.extend(&arena, [3, 1, 3, 2]);
            set.try_extend(&arena, (0..40u64).filter(|key| key % 4 != 0)).expect("room in a test arena");
            // Removals, so the clone has dead slots to copy (the hasher crowds every key into
            // two groups).
            for key in (1..40u64).step_by(5) {
                set.remove(&key);
            }
            let mut keys: Vec<u64> = set.iter().copied().collect();
            keys.sort_unstable();
            let want: Vec<u64> = (0..40u64).filter(|key| key % 4 != 0 && key % 5 != 1).collect();
            assert_eq!(keys, want);
            let walked: Vec<u64> = set.iter().copied().collect();
            let copy = set.clone_in(&arena);
            assert!(copy.iter().copied().eq(walked.iter().copied()), "a clone walks in the source's order");
            let elsewhere: Vec<u64> = blaze_own::testing::with_arena(|other| set.clone_in(&other).iter().copied().collect());
            assert_eq!(elsewhere, walked, "a clone in another arena too");
            for key in 0..40u64 {
                assert_eq!(copy.contains(&key), set.contains(&key), "key {key}: the clone's probes are the source's");
            }
        });
    }

    /// A sized map or set takes its whole table once: filling it to the size asked takes not
    /// one more byte from the arena.
    #[test]
    fn a_sized_table_takes_no_more_room_up_to_its_size() {
        let test_arena = blaze_own::testing::TestArena::new(blaze_own::testing::TestArenaOpts { chunk: 64 << 10 });
        let arena = test_arena.arena();
        let mut map: FrameMap<'_, u64, u64> = FrameMap::with_capacity_in(&arena, 100);
        let mut set: FrameSet<'_, u64> = FrameSet::with_capacity_in(&arena, 100);
        assert!(map.capacity() >= 100 && set.capacity() >= 100, "{} {}", map.capacity(), set.capacity());
        let sized = test_arena.used();
        for key in 0..100 {
            map.insert(&arena, key, key + 1);
            set.insert(&arena, key);
        }
        assert_eq!(test_arena.used(), sized, "a fill up to the size asked grew a table");
        assert_eq!((map.len(), set.len()), (100, 100));
    }
}
