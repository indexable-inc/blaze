//! [`FrameMap`] is an arena hash table that does not carry its allocator. A method
//! that may grow takes the arena first (`map.insert(&arena, k, v)`); the hasher is a type
//! parameter whose default is the tree's fixed-seed [`FixedState`].
//!
//! **One path.** The table is [`raw`](crate::raw)'s SwissTable: groups of [`SLOTS`] slots,
//! each group's tags in one control word, probed by `blaze_swiss`'s [`blaze_swiss::find`],
//! [`blaze_swiss::find_or_vacant`] and [`vacant`], laid out and allocated by `raw`'s `layout` and `allocate`
//! and walked by its [`raw::Live`]. Placing an entry, the removal rule (a slot is left [`blaze_swiss::EMPTY`]
//! only if its group has an empty slot, else [`blaze_swiss::DEAD`]), the growth plan (the same size again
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
//! [`OrderMap`](crate::OrderMap), or a sorted [`blaze_own::cap::Vec`] of pairs.

use core::{
    fmt,
    iter::FusedIterator,
    marker::PhantomData,
    mem,
};

use blaze_own::{AllocFailure, Arena, Refused};
use blaze_swiss::vacant;

use crate::{
    Equivalent, FixedState, KeyHash,
    cap::{Compact, u32_usize},
    raw::{self, SLOTS, WHAT, limit},
};

/// A hash map of `K` to `V` in the arena borrowed for `'a`, hashed by `S`.
///
/// Invariants: `groups` is 0 (then `ctrl` is dangling, nothing is allocated, `items` and
/// `growth_left` are 0) or a power of two whose `limit` fits a `u32`; then `ctrl` is a block of
/// the arena, live for `'a`, made by `raw::allocate::<(K, V), _>` for `groups` groups: the
/// control words, then the slots at `table.slots()`; a slot is initialized exactly where its
/// tag is live; `items + growth_left + dead slots == limit(groups)`.
pub struct FrameMap<'a, K, V, S = FixedState> {
    table: Compact<K, V, S, true>,
    /// Invariant in `'a`, as blaze-own's `Brand`: the map never outlives the arena borrow.
    _brand: PhantomData<fn(&'a ()) -> &'a ()>,
}

// SAFETY: moving transfers exclusive ownership of the Send entries and hasher.
// The slab stays live for 'a and dropping the map never accesses the arena allocator.
unsafe impl<K: Send, V: Send, S: Send> Send for FrameMap<'_, K, V, S> {}
// SAFETY: shared access only reads tags and borrows Sync entries and the Sync hasher.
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
            table: Compact::new(hasher),
            _brand: PhantomData,
        }
    }

    /// The entries held.
    #[inline]
    pub fn len(&self) -> usize {
        u32_usize(self.table.items)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.table.items == 0
    }

    /// The entries it holds before it is made again.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.len() + u32_usize(self.table.growth_left)
    }

    #[inline]
    pub fn hasher(&self) -> &S {
        &self.table.hasher
    }

    /// Iterates live entries in slot order.
    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter(self.table.iter())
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
        let mut copy = FrameMap::with_hasher(self.table.hasher.clone());
        let groups = self.table.groups_usize();
        if groups == 0 {
            return Ok(copy);
        }
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&arena.bump(), groups)?;
        copy.table.ctrl = ctrl;
        copy.table.groups = self.table.groups;
        debug_assert_eq!(slots, copy.table.slots(), "the slots' offset is `raw::layout`'s");
        // Each slot is tagged once its entry is written (the words start empty), so the copy
        // owns exactly the entries cloned so far, which a panicking clone has it drop.
        let mut live = self.table.live();
        while let Some(index) = live.next_in(self.table.ctrl, groups) {
            let (key, value) = self.table.slot_entry(index);
            let entry = (key.clone(), value.clone());
            // SAFETY: `index` is a slot of the copy's block, which has the source's groups, and
            // is EMPTY in it (not yet tagged), holding nothing to overwrite.
            unsafe { copy.table.slot_ptr(index).write(entry) };
            let (group, slot) = (index / SLOTS, index % SLOTS);
            let word = copy.table.word(group).with(slot, self.table.word(group).tag_at(slot));
            copy.table.set_word(group, word);
            copy.table.items += 1;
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
                copy.table.set_word(group, self.table.word(group));
            }
        }
        copy.table.growth_left = self.table.growth_left;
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

    /// Room for `additional` more entries without making the table again; a refusal leaves
    /// the map as it was.
    pub fn try_reserve(&mut self, arena: &Arena<'a>, additional: usize) -> Result<(), AllocFailure> {
        match raw::growth_plan(self.len(), u32_usize(self.table.growth_left), self.table.groups_usize(), additional)? {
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
        let overflow = AllocFailure::CapacityOverflow {
            what: WHAT,
            len: self.len(),
            additional: capacity.saturating_sub(self.len()),
        };
        if capacity <= self.len() {
            return Err(overflow);
        }
        let groups = raw::groups_for(capacity)?;
        let (Ok(groups32), Ok(room)) = (u32::try_from(groups), u32::try_from(limit(groups))) else {
            return Err(overflow);
        };
        let growth_left = room.checked_sub(self.table.items).ok_or(overflow)?;
        let (ctrl, slots) = raw::allocate::<(K, V), _>(&arena.bump(), groups)?;
        // SAFETY: this block was just allocated for these groups of pairs.
        debug_assert_eq!(slots, unsafe { crate::cap::slots_of::<(K, V)>(ctrl, groups) });
        // SAFETY: `self.table.parts()` is the map's table with `self.len()` live; the fresh block was
        // just made by `allocate` for `groups` groups (words empty, `limit(groups) >= capacity
        // > len`), apart from the map's; the map takes it below only once every entry moved.
        let moved = unsafe {
            raw::rehash(self.table.parts(), self.len(), raw::Parts { ctrl, slots, groups }, |entry: &(K, V)| self.table.hash_of(&entry.0))
        };
        debug_assert_eq!(moved, self.len());
        self.table.ctrl = ctrl;
        self.table.groups = groups32;
        self.table.growth_left = growth_left;
        Ok(())
    }

    /// The slot `key` (of `hash`) is in, or else a slot made for it with room: one probe when
    /// there is room, a find and a growth first when there is not. A refused growth gives the
    /// key back.
    fn slot_for(&mut self, arena: &Arena<'a>, hash: u64, key: &K) -> Result<Result<usize, blaze_swiss::At<SLOTS>>, AllocFailure> {
        if self.table.growth_left > 0 {
            return Ok(self.table.probe(hash, key));
        }
        if let Some(index) = self.table.find(hash, key) {
            return Ok(Ok(index));
        }
        self.try_reserve(arena, 1)?;
        Ok(Err(vacant(hash, self.table.groups_usize(), |group| self.table.word(group))))
    }

    /// Maps `key` to `value`, giving back the value it had; a refused growth gives both back
    /// with why, the map as it was.
    pub fn try_insert(&mut self, arena: &Arena<'a>, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>> {
        let hash = self.table.hash_of(&key);
        match self.slot_for(arena, hash, &key) {
            Ok(Ok(index)) => Ok(Some(mem::replace(&mut self.table.slot_entry_mut(index).1, value))),
            Ok(Err(at)) => {
                self.table.put(at, hash, (key, value));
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
    /// every entry inserted before. The entry that did not fit and the rest of the iterator
    /// are dropped.
    pub fn try_extend(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = (K, V)>) -> Result<(), AllocFailure> {
        let items = items.into_iter();
        let hint = items.size_hint().0;
        self.try_reserve(arena, if self.is_empty() { hint } else { crate::raw::groups_needed(hint, 2) })?;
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
        let hash = self.table.hash_of(&key);
        let index = match self.slot_for(arena, hash, &key) {
            Ok(Ok(index)) => index,
            Ok(Err(at)) => self.table.put(at, hash, (key, make())),
            Err(why) => return Err(Refused { value: key, why }),
        };
        Ok(&mut self.table.slot_entry_mut(index).1)
    }

    /// [`FrameMap::try_get_or_insert_with`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn get_or_insert_with(&mut self, arena: &Arena<'a>, key: K, make: impl FnOnce() -> V) -> &mut V {
        match self.try_get_or_insert_with(arena, key, make) {
            Ok(value) => value,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// The key held equal to `key`, and its value.
    #[inline]
    pub fn get_key_value<Q: ?Sized + Equivalent<K>>(&self, key: &Q) -> Option<(&K, &V)>
    where
        S: KeyHash<Q>,
    {
        self.table.find_key(key).map(|index| {
            let (key, value) = self.table.slot_entry(index);
            (key, value)
        })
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
        let index = self.table.find_key(key)?;
        Some(self.table.take(index))
    }
}

impl<K, V, S: Default> Default for FrameMap<'_, K, V, S> {
    #[inline]
    fn default() -> Self {
        FrameMap::with_hasher(S::default())
    }
}

// SAFETY: Drop only runs drop glue on K and V, never inspecting their borrows.
// `_owns` retains dropck for owned entries with destructors, and 'a stays live.
unsafe impl<'a, #[may_dangle] K, #[may_dangle] V, S> Drop for FrameMap<'a, K, V, S> {
    fn drop(&mut self) {
        let items = crate::cap::u32_usize(mem::replace(&mut self.table.items, 0));
        // SAFETY: the arena outlives this drop. Exactly the saved count of tagged
        // pairs remains initialized, exclusively owned and never accessed afterward.
        unsafe { crate::cap::drop_live_entries::<K, V>(self.table.ctrl, self.table.groups_usize(), items) };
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
pub struct Iter<'a, K, V>(crate::cap::Iter<'a, K, V>);

impl<K, V> Clone for Iter<'_, K, V> {
    fn clone(&self) -> Self {
        Self(self.0.snapshot())
    }
}

// SAFETY: the map borrow keeps the slab live and read-only. Only the cursor
// moves with the iterator, and it lends shared references to Sync keys and values.
unsafe impl<K: Sync, V: Sync> Send for Iter<'_, K, V> {}
// SAFETY: advancing requires exclusive cursor access. Clones share only the
// borrowed controls and Sync pairs, each with its own cursor.
unsafe impl<K: Sync, V: Sync> Sync for Iter<'_, K, V> {}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}
impl<K, V> FusedIterator for Iter<'_, K, V> {}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(mem::size_of::<FrameMap<'static, u64, u64>>() == 24);
    assert!(mem::size_of::<Option<FrameMap<'static, u64, u64>>>() == 24);
};

/// The test-only controls for arena map removals and clones and capability map entries.
#[cfg(test)]
pub(crate) mod plant {
    use core::cell::Cell;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(crate) enum FrameMapPlant {
        Clean,
        /// `FrameMap::remove_entry` leaves `EMPTY` in a full group, where it must leave `DEAD`.
        RemoveLeavesEmpty,
        /// `cap::Map::try_entry` skips the probe for a held key when there is room: a held key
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
    use crate::tests::bounded;
    use std::{collections::BTreeMap, string::String, vec::Vec};

    use blaze_own::{Erased, Inline, testing::CountingBump};
    use blaze_sim::{Broke, Config, Tape};

    use super::{
        FrameMap,
        plant::{self, FrameMapPlant},
    };
    use crate::{FixedState, cap::{Entry, Map, Set}, raw_tests::Clustered};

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
            let keys = 1 + bounded::<u16>(tape.below(200, "keys"));
            for _ in 0..tape.index(200, "steps") {
                let key = bounded::<u16>(tape.below(u64::from(keys), "key"));
                let value = bounded::<u32>(tape.below(1000, "value"));
                match tape.below(12, "op") {
                    0..=2 => {
                        if map.insert(&arena, key, value) != model.insert(key, value) {
                            return Err(Broke::Oracle(format!("insert {key}: the old value differs from the model")));
                        }
                    }
                    9 => {
                        // Keys from `key` on, wrapping: some held, some repeated in the batch
                        // (the later value wins, as `insert`'s).
                        let pairs: Vec<(u16, u32)> = (0..bounded::<u16>(tape.index(12, "n")))
                            .map(|i| ((key + i % 5) % keys, value + u32::from(i)))
                            .collect();
                        map.extend(&arena, pairs.iter().copied());
                        model.extend(pairs.iter().copied());
                    }
                    10 => {
                        // A filter promises nothing: the table grows part way through.
                        let n = bounded::<u16>(tape.index(12, "n"));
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
                        let m = 2 + bounded::<u16>(tape.below(3, "m"));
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

    /// The entry API against `BTreeMap`'s: `or_insert`, `or_insert_with`, default insertion,
    /// `and_modify`, an occupied entry's `insert` and `remove`, a vacant entry's `insert` and
    /// `into_key`, and `key`, every key looked up after every step, in a bump arena.
    fn entry_case(tape: &Tape) -> Result<(), Broke> {
        blaze_own::testing::with_arena(|arena| with alloc = arena.alloc() {
            let mut map = Map::with_hasher(Clustered);
            let result = compare_entries(&mut map, tape);
            map.drop_in_bump();
            result
        })
    }

    fn compare_entries(map: &mut Map<u16, u32, Clustered>, tape: &Tape) -> Result<(), Broke>
    using alloc: blaze_own::Alloc<'_>
    {
        let mut model: BTreeMap<u16, u32> = BTreeMap::new();
        let keys = 1 + bounded::<u16>(tape.below(120, "keys"));
        for _ in 0..tape.index(150, "steps") {
            let key = bounded::<u16>(tape.below(u64::from(keys), "key"));
            let value = bounded::<u32>(tape.below(1000, "value"));
            let (got, want) = match tape.below(8, "op") {
                0 => (*map.entry(key).or_insert(value), *model.entry(key).or_insert(value)),
                1 => (*map.entry(key).or_insert_with(|| value + 1), *model.entry(key).or_insert_with(|| value + 1)),
                2 => (*map.entry(key).or_insert_with(u32::default), *model.entry(key).or_default()),
                3 => (
                    *map.entry(key).and_modify(|held| *held += 7).or_insert(value),
                    *model.entry(key).and_modify(|held| *held += 7).or_insert(value),
                ),
                4 => {
                    let ours = match map.entry(key) {
                        Entry::Occupied(mut held) => held.insert(value),
                        Entry::Vacant(empty) => {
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
                    let ours = match map.entry(key) {
                        Entry::Occupied(held) => held.remove(),
                        Entry::Vacant(empty) => u32::from(empty.into_key()) + 1_000_000,
                    };
                    let theirs = match model.entry(key) {
                        std::collections::btree_map::Entry::Occupied(held) => held.remove(),
                        std::collections::btree_map::Entry::Vacant(empty) => u32::from(*empty.key()) + 1_000_000,
                    };
                    (ours, theirs)
                }
                6 => (u32::from(*map.entry(key).key()), u32::from(key)),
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
        assert!(matches!(map.try_insert(&arena, 3, 33), Ok(Some(30))), "a replace needs no room");
        counted.inner().assert_never_freed();
    }

    #[test]
    fn a_set_holds_each_key_once() {
        with alloc = blaze_own::testing::heap().alloc() {
            let mut set: Set<u64> = Set::new();
            assert!(set.insert(5));
            assert!(!set.insert(5));
            assert!(set.contains(&5));
            assert!(set.remove(&5));
            assert!(!set.contains(&5));
            for key in 0..100 {
                set.insert(key);
            }
            assert_eq!(set.len(), 100);
            set.retain(|key| key % 2 == 0);
            assert_eq!(set.len(), 50);
            let mut keys: Vec<u64> = set.iter().copied().collect();
            keys.sort_unstable();
            assert_eq!(keys, (0..100).step_by(2).collect::<Vec<u64>>());
            set.free();
        }
    }

    /// Repeated insertion adds each key once (repeats and held keys too), and its clone, in this
    /// arena or another, walks in the source's slot order.
    #[test]
    fn a_set_extends_and_clones_in_slot_order() {
        blaze_own::testing::with_arena(|arena| {
            with alloc = arena.alloc() {
                let mut set = Set::with_hasher(Clustered);
                for key in [3, 1, 3, 2].into_iter().chain((0..40u64).filter(|key| key % 4 != 0)) {
                    if let Err(error) = set.try_insert(key) {
                        panic!("room in a test arena: {error:?}");
                    }
                }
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
                let copy = set.clone_in();
                assert!(copy.iter().copied().eq(walked.iter().copied()), "a clone walks in the source's order");
                let elsewhere = blaze_own::testing::with_arena(|other| {
                    let copy = with alloc = other.alloc() { set.clone_in() };
                    let keys: Vec<u64> = copy.iter().copied().collect();
                    copy.drop_in_bump();
                    keys
                });
                assert_eq!(elsewhere, walked, "a clone in another arena too");
                for key in 0..40u64 {
                    assert_eq!(copy.contains(&key), set.contains(&key), "key {key}: the clone's probes are the source's");
                }
                copy.drop_in_bump();
                set.drop_in_bump();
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
        let mut set: Set<u64> = with alloc = arena.alloc() { Set::with_capacity(100) };
        assert!(map.capacity() >= 100 && set.capacity() >= 100, "{} {}", map.capacity(), set.capacity());
        let sized = test_arena.used();
        for key in 0..100 {
            map.insert(&arena, key, key + 1);
            with alloc = arena.alloc() { set.insert(key); }
        }
        assert_eq!(test_arena.used(), sized, "a fill up to the size asked grew a table");
        assert_eq!((map.len(), set.len()), (100, 100));
        set.drop_in_bump();
    }
}
