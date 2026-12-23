//! The insertion-ordered tables, [`OrderMap`] and [`OrderSet`]: entries kept dense in a vector
//! in the order they were inserted, and a table of indices into it. [`IndexMap`](crate::IndexMap)
//! and [`IndexSet`](crate::IndexSet) are these on [`FixedState`](crate::FixedState).
//!
//! What it is for: a table whose iteration reaches an output (a diagnostic's order, a store
//! key, a written file). A [`HashMap`](crate::HashMap)'s order is its hasher's and its
//! capacity's; this one's is the order of the inserts, whatever the hasher, the allocator, the
//! capacity or the process, so nothing has to be sorted afterwards (rule deterministic-output).
//! It is also the table to index by position: an entry's index is dense and stays until an
//! entry before it is removed.
//!
//! How it differs from the `indexmap` crate it replaces in blaze's own code:
//!
//! - The allocator is in the type and has no default, as for every table here, and the hasher
//!   is named as a value (D125); both are fields of the one constructor's options (D126):
//!   `OrderMap::new(OrderMapOpts { hasher: FixedState, alloc: frame, capacity: None })`.
//! - The table holds `u32` indices, not `usize`: half the table's memory, and a lookup's probe
//!   reads half as many cache lines of it. A map holds at most `u32::MAX` entries, and one
//!   more is a panic that says so.
//! - Each entry keeps its key's hash, so growing the table hashes no key again and a removal
//!   finds its index's bucket without the key.
//! - There is no `remove`: a removal either moves the last entry into the hole
//!   ([`OrderMap::swap_remove`], O(1), the order of one entry changes) or shifts every later
//!   entry down ([`OrderMap::shift_remove`], O(n), the order is kept), and the call says which.
//! - Two maps are equal when they hold the same entries in the same order: the order is part
//!   of the value, since it is what a reader of the map sees.
//!
//! Cost: a lookup is one hash, one probe of the index table and one compare in the entries; an
//! insert appends; iteration is a walk of a vector. [`OrderMap::with_capacity_in`] makes two
//! allocations (the entries, the table) and none after while the map stays within it.

use core::{alloc::Allocator, fmt, ops::Index};

use blaze_own::{AllocFailure, Erased, cap::Vec};

use crate::{DropGuard, Equivalent, KeyHash, cap::u32_usize, raw::RawTable};

/// One entry: the key's hash, kept so that the table is rebuilt and searched without the key.
#[derive(Clone)]
struct Slot<K, V> {
    hash: u64,
    key: K,
    value: V,
}

impl<K, V> Slot<K, V> {
    #[inline]
    fn pair(&self) -> (&K, &V) {
        (&self.key, &self.value)
    }

    #[inline]
    fn pair_mut(&mut self) -> (&K, &mut V) {
        (&self.key, &mut self.value)
    }

    #[inline]
    fn into_pair(self) -> (K, V) {
        (self.key, self.value)
    }
}

/// A map that iterates in the order its keys were first inserted, on the hasher `S`, in the
/// allocator `A`.
pub struct OrderMap<K, V, S, A: Allocator + Clone> {
    entries: Vec<Slot<K, V>>,
    /// The index in `entries` of each entry, found by the entry's hash.
    table: RawTable<u32, A>,
    hasher: S,
}

impl<K: Clone, V: Clone, S: Clone, A: Allocator + Clone> Clone for OrderMap<K, V, S, A> {
    fn clone(&self) -> Self {
        let hasher = self.hasher.clone();
        let table = self.table.clone();
        let erased = Erased::new(table.allocator());
        let entries = with alloc = erased.handle() { self.entries.clone_in() };
        Self { entries, table, hasher }
    }
}

// SAFETY: the vector owns K and V and only runs their drop glue. The
// table's allocator stays live throughout teardown, including on unwind.
unsafe impl<#[may_dangle] K, #[may_dangle] V, S, A: Allocator + Clone> Drop for OrderMap<K, V, S, A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let erased = Erased::new(self.table.allocator());
        with alloc = erased.handle() { self.entries.clear_and_free() }
    }
}

/// The index `at` as the table holds it.
#[inline]
fn held(at: usize) -> u32 {
    match u32::try_from(at) {
        Ok(u32::MAX) | Err(_) => crate::raw::fail(AllocFailure::CapacityOverflow {
            what: "OrderMap", len: at, additional: 1,
        }),
        Ok(it) => it,
    }
}

/// The last usable index is one below u32::MAX. Check before allocating either buffer.
#[inline]
fn check_room(len: usize, additional: usize) {
    if additional > u32_usize(u32::MAX) - len {
        crate::raw::fail(AllocFailure::CapacityOverflow { what: "OrderMap", len, additional });
    }
}

// Rehashing and insertion must return the original hash or the inserted value.
// Only an internal table/vector mismatch can leave a published index out of bounds.
#[inline]
fn linked<T>(entry: Option<T>) -> T {
    match entry {
        Some(entry) => entry,
        None => panic!("OrderMap index outside its entries"),
    }
}

/// What an [`OrderMap`] is made from ([`OrderMap::new`], rule 83 options-struct): every field is
/// written at every use, the hasher too (D125):
/// `OrderMap::new(OrderMapOpts { hasher: FixedState, alloc: frame, capacity: None })`.
///
/// A call's named arguments: write it as a literal in the call that takes it (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct OrderMapOpts<S, A> {
    /// The hasher, as a value (`FixedState` for ordinary keys, a [`SipKey`](crate::SipKey) for
    /// keys an outsider picks). It decides no iteration order: that is the inserts'.
    pub hasher: S,
    /// The allocator the entries and the index table are in.
    pub alloc: A,
    /// Entries room is made for at once: `None` allocates nothing until the first insert,
    /// `Some(n)` makes two allocations with room for `n` and none after until it holds more.
    pub capacity: Option<usize>,
}

impl<K, V, S, A: Allocator + Clone> OrderMap<K, V, S, A> {
    /// The map `opts` describe: empty, on `opts.hasher` in `opts.alloc`, with room for
    /// `opts.capacity` entries. A map of an iterator's pairs is `new` then [`Extend::extend`]
    /// (a key given twice keeps its first place and its last value).
    #[inline]
    pub fn new(opts: OrderMapOpts<S, A>) -> Self {
        let capacity = opts.capacity.unwrap_or(0);
        check_room(0, capacity);
        let table = RawTable::with_capacity_in(capacity, opts.alloc);
        let erased = Erased::new(table.allocator());
        let entries = with alloc = erased.handle() { Vec::with_capacity(capacity) };
        OrderMap { entries, table, hasher: opts.hasher }
    }
}

impl<K, V, S: Default, A: Allocator + Clone> OrderMap<K, V, S, A> {
    /// An empty map in `alloc` on `S::default()`.
    ///
    /// D126: goes at the sweep; write
    /// `OrderMap::new(OrderMapOpts { hasher, alloc, capacity: None })`.
    #[inline]
    pub fn new_in(alloc: A) -> Self {
        OrderMap::new(OrderMapOpts { hasher: S::default(), alloc, capacity: None })
    }

    /// An empty map in `alloc` on `S::default()` with room for `capacity` entries.
    ///
    /// D126: goes at the sweep; write
    /// `OrderMap::new(OrderMapOpts { hasher, alloc, capacity: Some(n) })`.
    #[inline]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        OrderMap::new(OrderMapOpts { hasher: S::default(), alloc, capacity: Some(capacity) })
    }
}

impl<K: Eq, V, S: KeyHash<K> + Default, A: Allocator + Clone> OrderMap<K, V, S, A> {
    /// The map of `iter`'s pairs in `alloc` on `S::default()`, in `iter`'s order; a key given
    /// twice keeps its first place and its last value.
    ///
    /// D126: goes at the sweep; write `OrderMap::new(OrderMapOpts { hasher, alloc, capacity })`,
    /// then `extend`.
    pub fn from_iter_in<I: IntoIterator<Item = (K, V)>>(iter: I, alloc: A) -> Self {
        let iter = iter.into_iter();
        let mut map = Self::with_capacity_in(iter.size_hint().0, alloc);
        map.extend(iter);
        map
    }
}

impl<K, V, S, A: Allocator + Clone> OrderMap<K, V, S, A> {
    /// An empty map on `hasher` in `alloc`.
    ///
    /// D126: goes at the sweep; write
    /// `OrderMap::new(OrderMapOpts { hasher, alloc, capacity: None })`.
    #[inline]
    pub fn with_hasher_in(hasher: S, alloc: A) -> Self {
        OrderMap::new(OrderMapOpts { hasher, alloc, capacity: None })
    }

    /// An empty map on `hasher` in `alloc` with room for `capacity` entries.
    ///
    /// D126: goes at the sweep; write
    /// `OrderMap::new(OrderMapOpts { hasher, alloc, capacity: Some(n) })`.
    #[inline]
    pub fn with_capacity_and_hasher_in(capacity: usize, hasher: S, alloc: A) -> Self {
        OrderMap::new(OrderMapOpts { hasher, alloc, capacity: Some(capacity) })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// How many entries it holds without allocating again.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.entries.capacity().min(self.table.capacity()).min(u32_usize(u32::MAX))
    }

    /// Removes every entry and keeps the memory.
    pub fn clear(&mut self) {
        self.table.clear();
        self.entries.clear();
    }

    /// Room for `additional` more entries.
    pub fn reserve(&mut self, additional: usize) {
        let OrderMap { entries, table, .. } = self;
        check_room(entries.len(), additional);
        // Keep the replacement index private until the entries also have room.
        if let Err(failure) = table.try_reserve_before(
            additional,
            entries,
            |entries, &at| linked(entries.get(u32_usize(at))).hash,
            |entries, allocator| {
                let erased = Erased::new(allocator);
                with alloc = erased.handle() { entries.try_reserve(additional) }
            },
        ) {
            crate::raw::fail(failure);
        }
    }

    /// The entry at `index` in insertion order.
    #[inline]
    pub fn get_index(&self, index: usize) -> Option<(&K, &V)> {
        self.entries.get(index).map(Slot::pair)
    }

    /// The entry at `index`, its value to change.
    #[inline]
    pub fn get_index_mut(&mut self, index: usize) -> Option<(&K, &mut V)> {
        self.entries.get_mut(index).map(Slot::pair_mut)
    }

    /// The entry inserted first of those held.
    #[inline]
    pub fn first(&self) -> Option<(&K, &V)> {
        self.get_index(0)
    }

    /// The entry inserted last of those held.
    #[inline]
    pub fn last(&self) -> Option<(&K, &V)> {
        self.entries.last().map(Slot::pair)
    }

    /// The entries in insertion order.
    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter(self.entries.iter())
    }

    /// The entries in insertion order, their values to change.
    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<'_, K, V> {
        IterMut(self.entries.iter_mut())
    }

    /// The keys in insertion order.
    #[inline]
    pub fn keys(&self) -> impl ExactSizeIterator<Item = &K> + DoubleEndedIterator + Clone {
        self.entries.iter().map(|it| &it.key)
    }

    /// The values in the insertion order of their keys.
    #[inline]
    pub fn values(&self) -> impl ExactSizeIterator<Item = &V> + DoubleEndedIterator + Clone {
        self.entries.iter().map(|it| &it.value)
    }

    /// The values in the insertion order of their keys, to change.
    #[inline]
    pub fn values_mut(&mut self) -> impl ExactSizeIterator<Item = &mut V> + DoubleEndedIterator {
        self.entries.iter_mut().map(|it| &mut it.value)
    }

    /// Removes the entry inserted last of those held: no entry's index changes.
    pub fn pop(&mut self) -> Option<(K, V)> {
        let at = self.entries.len().checked_sub(1)?;
        self.unlink(at)?;
        let last = self.entries.pop()?;
        Some(last.into_pair())
    }

    /// Removes the entry at `index` by moving the last entry into its place: O(1), and the
    /// last entry's index becomes `index`.
    pub fn swap_remove_index(&mut self, index: usize) -> Option<(K, V)> {
        // Locate both slots before changing either structure. Removing a raw slot
        // only changes its tag, so the surviving slot stays in place.
        let last = self.entries.len().checked_sub(1)?;
        if index >= last {
            return if index == last { self.pop() } else { None };
        }
        let was = held(last);
        let slot = self.table.find(self.entries.last()?.hash, |&at| at == was)?;
        self.unlink(index)?;
        let removed = self.entries.remove_swap(index);
        *self.table.get_mut(slot) = held(index);
        Some(removed.into_pair())
    }

    /// Removes the entry at `index` and moves every later entry one index down: O(n), and the
    /// order of the entries left is as it was.
    pub fn shift_remove_index(&mut self, index: usize) -> Option<(K, V)> {
        self.unlink(index)?;
        let removed = self.entries.remove_shift(index);
        let from = held(index);
        for at in self.table.iter_mut() {
            if *at > from {
                *at -= 1;
            }
        }
        Some(removed.into_pair())
    }

    /// Keeps the entries `keep` says to, in their order.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let before = self.entries.len();
        // Vec closes gaps even if the predicate or a destructor unwinds.
        let mut map = DropGuard::new(self, |map: &mut Self| {
            if map.entries.len() != before {
                map.relink();
            }
        });
        map.entries.retain_mut(|it| keep(&it.key, &mut it.value));
    }

    /// Take an entry's index out of the table only if both structures hold it.
    fn unlink(&mut self, index: usize) -> Option<()> {
        let hash = self.entries.get(index)?.hash;
        let at = held(index);
        let slot = self.table.find(hash, |&it| it == at)?;
        self.table.remove(slot);
        Some(())
    }

    /// The table made again from the entries, after their indices changed.
    fn relink(&mut self) {
        let OrderMap { entries, table, .. } = self;
        table.clear();
        for (at, entry) in entries.iter().enumerate() {
            table.insert_unique(entry.hash, held(at), |&it| linked(entries.get(u32_usize(it))).hash);
        }
    }
}

impl<K: Eq, V, S: KeyHash<K>, A: Allocator + Clone> OrderMap<K, V, S, A> {
    /// Where `key` is, and its hash: by the one seam every table hashes at ([`KeyHash`]), so a
    /// `PlainKey` on `FixedState` is hashed by its bytes and a `DigestKey` on `DigestState` is
    /// its word, as in [`HashMap`](crate::HashMap).
    #[inline]
    fn find<Q: Equivalent<K> + ?Sized>(&self, key: &Q) -> (u64, Option<usize>)
    where
        S: KeyHash<Q>,
    {
        // Named, as `S` is `KeyHash` of both `K` and `Q` here.
        let hash = <S as KeyHash<Q>>::hash_for::<K>(&self.hasher, key);
        let entries = &self.entries;
        let slot = self.table.find(hash, |&at| {
            entries.get(u32_usize(at)).is_some_and(|entry| key.equivalent(&entry.key))
        });
        (hash, slot.map(|slot| u32_usize(*self.table.get(slot))))
    }

    /// `value` under `key`, at the end when the key is new; a key already held keeps its
    /// place and its key, and its old value is returned.
    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.insert_full(key, value).1
    }

    /// [`OrderMap::insert`], with the entry's index.
    pub fn insert_full(&mut self, key: K, value: V) -> (usize, Option<V>) {
        let (hash, at) = self.find(&key);
        match at {
            Some(at) => (at, Some(core::mem::replace(&mut linked(self.entries.get_mut(at)).value, value))),
            None => (self.push(hash, key, value), None),
        }
    }

    /// The value under `key`, made by `make` and put at the end when the key is new; with the
    /// entry's index.
    pub fn get_or_insert_with(&mut self, key: K, make: impl FnOnce() -> V) -> (usize, &mut V) {
        let (hash, at) = self.find(&key);
        let at = match at {
            Some(at) => at,
            None => self.push(hash, key, make()),
        };
        (at, &mut linked(self.entries.get_mut(at)).value)
    }

    /// A new entry at the end: its index.
    fn push(&mut self, hash: u64, key: K, value: V) -> usize {
        if self.entries.len() == self.capacity() {
            self.reserve(1);
        }
        let OrderMap { entries, table, .. } = self;
        let at = entries.len();
        let index = held(at);
        table.insert_unique(hash, index, |&it| linked(entries.get(u32_usize(it))).hash);
        let erased = Erased::new(table.allocator());
        with alloc = erased.handle() { entries.push(Slot { hash, key, value }); }
        at
    }

    #[inline]
    pub fn get<Q: Equivalent<K> + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        S: KeyHash<Q>,
    {
        self.get_index(self.find(key).1?).map(|(_, value)| value)
    }

    #[inline]
    pub fn get_mut<Q: Equivalent<K> + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
    where
        S: KeyHash<Q>,
    {
        let at = self.find(key).1?;
        self.get_index_mut(at).map(|(_, value)| value)
    }

    /// The entry of `key` with its index.
    #[inline]
    pub fn get_full<Q: Equivalent<K> + ?Sized>(&self, key: &Q) -> Option<(usize, &K, &V)>
    where
        S: KeyHash<Q>,
    {
        let at = self.find(key).1?;
        let entry = self.entries.get(at)?;
        Some((at, &entry.key, &entry.value))
    }

    /// The index of `key` in insertion order.
    #[inline]
    pub fn get_index_of<Q: Equivalent<K> + ?Sized>(&self, key: &Q) -> Option<usize>
    where
        S: KeyHash<Q>,
    {
        self.find(key).1
    }

    #[inline]
    pub fn contains_key<Q: Equivalent<K> + ?Sized>(&self, key: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.find(key).1.is_some()
    }

    /// Removes `key` as [`OrderMap::swap_remove_index`] does: O(1), the last entry takes its
    /// place.
    pub fn swap_remove<Q: Equivalent<K> + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        S: KeyHash<Q>,
    {
        let at = self.find(key).1?;
        self.swap_remove_index(at).map(|(_, value)| value)
    }

    /// Removes `key` as [`OrderMap::shift_remove_index`] does: O(n), the order is kept.
    pub fn shift_remove<Q: Equivalent<K> + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        S: KeyHash<Q>,
    {
        let at = self.find(key).1?;
        self.shift_remove_index(at).map(|(_, value)| value)
    }

    /// Sorts the entries by key; equal maps of other orders become equal.
    pub fn sort_keys(&mut self)
    where
        K: Ord,
    {
        // Unstable is exact here: the keys are distinct, so there are no ties to keep in order
        // (and core has no stable sort, which needs a buffer).
        // A comparator panic can leave the entries partially permuted.
        let mut map = DropGuard::new(self, Self::relink);
        map.entries.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    }
}

/// The entries of an [`OrderMap`] in insertion order.
pub struct Iter<'a, K, V>(core::slice::Iter<'a, Slot<K, V>>);

impl<K, V> Clone for Iter<'_, K, V> {
    fn clone(&self) -> Self {
        Iter(self.0.clone())
    }
}

/// The entries of an [`OrderMap`] in insertion order, their values to change.
pub struct IterMut<'a, K, V>(core::slice::IterMut<'a, Slot<K, V>>);

/// The entries of an [`OrderMap`] taken by value, in insertion order.
pub struct IntoIter<K, V, A: Allocator>(blaze_own::vec::IntoIter<Slot<K, V>, A>);

// Both directions expose the same entry without its cached hash.
impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Slot::pair)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<'a, K, V> DoubleEndedIterator for Iter<'a, K, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(Slot::pair)
    }
}

impl<'a, K, V> ExactSizeIterator for Iter<'a, K, V> {}

impl<'a, K, V> Iterator for IterMut<'a, K, V> {
    type Item = (&'a K, &'a mut V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Slot::pair_mut)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<'a, K, V> DoubleEndedIterator for IterMut<'a, K, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(Slot::pair_mut)
    }
}

impl<'a, K, V> ExactSizeIterator for IterMut<'a, K, V> {}

impl<K, V, A: Allocator> Iterator for IntoIter<K, V, A> {
    type Item = (K, V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Slot::into_pair)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K, V, A: Allocator> DoubleEndedIterator for IntoIter<K, V, A> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(Slot::into_pair)
    }
}

impl<K, V, A: Allocator> ExactSizeIterator for IntoIter<K, V, A> {}

impl<K, V, S, A: Allocator + Clone> IntoIterator for OrderMap<K, V, S, A> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V, A>;

    #[inline]
    fn into_iter(mut self) -> IntoIter<K, V, A> {
        let alloc = self.table.take_index_allocator();
        let entries = blaze_own::replace_linear(&mut self.entries, Vec::new());
        let (ptr, len, cap) = entries.into_raw_parts();
        // SAFETY: Erased forwarded every request to this exact allocator.
        // Transfer all initialized slots and the unchanged capacity once to
        // the owning iterator, which frees the block even on partial walks.
        let owned = unsafe { blaze_own::Vec::from_raw_parts_in(ptr, len, cap, alloc) };
        IntoIter(owned.into_iter())
    }
}

impl<'a, K, V, S, A: Allocator + Clone> IntoIterator for &'a OrderMap<K, V, S, A> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    #[inline]
    fn into_iter(self) -> Iter<'a, K, V> {
        self.iter()
    }
}

impl<'a, K, V, S, A: Allocator + Clone> IntoIterator for &'a mut OrderMap<K, V, S, A> {
    type Item = (&'a K, &'a mut V);
    type IntoIter = IterMut<'a, K, V>;

    #[inline]
    fn into_iter(self) -> IterMut<'a, K, V> {
        self.iter_mut()
    }
}

impl<K: Eq, V, S: KeyHash<K>, A: Allocator + Clone> Extend<(K, V)>
    for OrderMap<K, V, S, A>
{
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        let iter = iter.into_iter();
        self.reserve(iter.size_hint().0);
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

/// An empty map in the allocator's default, for a type that derives `Default`; code that makes
/// a map names its allocator ([`OrderMap::new_in`]).
impl<K, V, S: Default, A: Allocator + Clone + Default> Default for OrderMap<K, V, S, A> {
    fn default() -> Self {
        Self::new_in(A::default())
    }
}

impl<K: fmt::Debug, V: fmt::Debug, S, A: Allocator + Clone> fmt::Debug for OrderMap<K, V, S, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// The same entries in the same order.
impl<K: PartialEq, V: PartialEq, S, A: Allocator + Clone> PartialEq for OrderMap<K, V, S, A> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self.iter().zip(other.iter()).all(|(a, b)| a.0 == b.0 && a.1 == b.1)
    }
}

impl<K: Eq, V: Eq, S, A: Allocator + Clone> Eq for OrderMap<K, V, S, A> {}

/// The value at `index` in insertion order; out of range panics, as a slice's index does.
impl<K, V, S, A: Allocator + Clone> Index<usize> for OrderMap<K, V, S, A> {
    type Output = V;

    #[inline]
    fn index(&self, index: usize) -> &V {
        &linked(self.entries.get(index)).value
    }
}

/// A set that iterates in the order its values were first inserted, on the hasher `S`, in the
/// allocator `A`: an [`OrderMap`] of its values to nothing.
#[derive(Clone)]
pub struct OrderSet<T, S, A: Allocator + Clone>(OrderMap<T, (), S, A>);

/// What an [`OrderSet`] is made from ([`OrderSet::new`]), as [`OrderMapOpts`] for a map:
/// `OrderSet::new(OrderSetOpts { hasher: FixedState, alloc: frame, capacity: None })`.
///
/// A call's named arguments: write it as a literal in the call that takes it (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct OrderSetOpts<S, A> {
    /// The hasher, as a value (D125); it decides no iteration order.
    pub hasher: S,
    /// The allocator the values and the index table are in.
    pub alloc: A,
    /// Values room is made for at once: `None` allocates nothing until the first insert,
    /// `Some(n)` reserves room for `n`.
    pub capacity: Option<usize>,
}

impl<T, S, A: Allocator + Clone> OrderSet<T, S, A> {
    /// The set `opts` describe: empty, on `opts.hasher` in `opts.alloc`, with room for
    /// `opts.capacity` values. A set of an iterator's values is `new` then [`Extend::extend`]
    /// (each value at the place it first came).
    #[inline]
    pub fn new(opts: OrderSetOpts<S, A>) -> Self {
        OrderSet(OrderMap::new(OrderMapOpts {
            hasher: opts.hasher,
            alloc: opts.alloc,
            capacity: opts.capacity,
        }))
    }
}

impl<T, S: Default, A: Allocator + Clone> OrderSet<T, S, A> {
    /// An empty set in `alloc` on `S::default()`.
    ///
    /// D126: goes at the sweep; write
    /// `OrderSet::new(OrderSetOpts { hasher, alloc, capacity: None })`.
    #[inline]
    pub fn new_in(alloc: A) -> Self {
        OrderSet::new(OrderSetOpts { hasher: S::default(), alloc, capacity: None })
    }

    /// An empty set in `alloc` on `S::default()` with room for `capacity` values.
    ///
    /// D126: goes at the sweep; write
    /// `OrderSet::new(OrderSetOpts { hasher, alloc, capacity: Some(n) })`.
    #[inline]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        OrderSet::new(OrderSetOpts { hasher: S::default(), alloc, capacity: Some(capacity) })
    }
}

impl<T: Eq, S: KeyHash<T> + Default, A: Allocator + Clone> OrderSet<T, S, A> {
    /// The set of `iter`'s values in `alloc` on `S::default()`, each at the place it first came.
    ///
    /// D126: goes at the sweep; write `OrderSet::new(OrderSetOpts { hasher, alloc, capacity })`,
    /// then `extend`.
    pub fn from_iter_in<I: IntoIterator<Item = T>>(iter: I, alloc: A) -> Self {
        let iter = iter.into_iter();
        let mut set = Self::with_capacity_in(iter.size_hint().0, alloc);
        set.extend(iter);
        set
    }
}

impl<T, S, A: Allocator + Clone> OrderSet<T, S, A> {
    /// An empty set on `hasher` in `alloc`.
    ///
    /// D126: goes at the sweep; write
    /// `OrderSet::new(OrderSetOpts { hasher, alloc, capacity: None })`.
    #[inline]
    pub fn with_hasher_in(hasher: S, alloc: A) -> Self {
        OrderSet::new(OrderSetOpts { hasher, alloc, capacity: None })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn reserve(&mut self, additional: usize) {
        self.0.reserve(additional);
    }

    /// The value at `index` in insertion order.
    #[inline]
    pub fn get_index(&self, index: usize) -> Option<&T> {
        self.0.get_index(index).map(|(it, ())| it)
    }

    #[inline]
    pub fn first(&self) -> Option<&T> {
        self.get_index(0)
    }

    #[inline]
    pub fn last(&self) -> Option<&T> {
        self.0.last().map(|(it, ())| it)
    }

    /// The values in insertion order.
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &T> + DoubleEndedIterator + Clone {
        self.0.keys()
    }

    /// Removes the value inserted last of those held.
    pub fn pop(&mut self) -> Option<T> {
        self.0.pop().map(|(it, ())| it)
    }

    /// As [`OrderMap::swap_remove_index`].
    pub fn swap_remove_index(&mut self, index: usize) -> Option<T> {
        self.0.swap_remove_index(index).map(|(it, ())| it)
    }

    /// As [`OrderMap::shift_remove_index`].
    pub fn shift_remove_index(&mut self, index: usize) -> Option<T> {
        self.0.shift_remove_index(index).map(|(it, ())| it)
    }

    /// Keeps the values `keep` says to, in their order.
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.0.retain(|it, ()| keep(it));
    }

    /// Takes every value out in insertion order and keeps the memory, as [`OrderSet::clear`]
    /// does. The index table is emptied first, so a drain dropped part way leaves an empty set.
    pub fn drain(&mut self) -> impl Iterator<Item = T> + '_ {
        self.0.table.clear();
        let home = &mut self.0.entries;
        // Detach the buffer so even a forgotten drain leaves the set empty.
        let entries = blaze_own::replace_linear(home, Vec::new());
        let mut drain = DropGuard::new(entries, |rest| {
            // Restore ownership before invoking any remaining destructors.
            // The exclusive borrow kept the placeholder empty and unallocated.
            blaze_own::replace_linear(home, rest).drop_in_bump();
            home.reverse();
            home.clear();
        });
        drain.reverse();
        (0..drain.len()).map(move |_| linked(drain.pop()).key)
    }
}

/// The key of a set's entry, as the borrowing iterator gives it.
fn set_value<'a, T>((it, ()): (&'a T, &'a ())) -> &'a T {
    it
}

impl<'a, T, S, A: Allocator + Clone> IntoIterator for &'a OrderSet<T, S, A> {
    type Item = &'a T;
    type IntoIter = core::iter::Map<Iter<'a, T, ()>, fn((&'a T, &'a ())) -> &'a T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        let key: fn((&'a T, &'a ())) -> &'a T = set_value;
        self.0.iter().map(key)
    }
}

impl<T: Eq, S: KeyHash<T>, A: Allocator + Clone> OrderSet<T, S, A> {
    /// Adds `value` at the end if it is not held: whether it was added.
    #[inline]
    pub fn insert(&mut self, value: T) -> bool {
        self.insert_full(value).1
    }

    /// [`OrderSet::insert`], with the value's index.
    pub fn insert_full(&mut self, value: T) -> (usize, bool) {
        let (at, old) = self.0.insert_full(value, ());
        (at, old.is_none())
    }

    #[inline]
    pub fn contains<Q: Equivalent<T> + ?Sized>(&self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.0.contains_key(value)
    }

    /// The value held that equals `value`.
    #[inline]
    pub fn get<Q: Equivalent<T> + ?Sized>(&self, value: &Q) -> Option<&T>
    where
        S: KeyHash<Q>,
    {
        self.0.get_full(value).map(|(_, it, ())| it)
    }

    /// The index of `value` in insertion order.
    #[inline]
    pub fn get_index_of<Q: Equivalent<T> + ?Sized>(&self, value: &Q) -> Option<usize>
    where
        S: KeyHash<Q>,
    {
        self.0.get_index_of(value)
    }

    /// Removes `value` as [`OrderMap::swap_remove`] does: whether it was held.
    pub fn swap_remove<Q: Equivalent<T> + ?Sized>(&mut self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.0.swap_remove(value).is_some()
    }

    /// Removes `value` as [`OrderMap::shift_remove`] does: whether it was held.
    pub fn shift_remove<Q: Equivalent<T> + ?Sized>(&mut self, value: &Q) -> bool
    where
        S: KeyHash<Q>,
    {
        self.0.shift_remove(value).is_some()
    }

    /// Sorts the values.
    pub fn sort(&mut self)
    where
        T: Ord,
    {
        self.0.sort_keys();
    }
}

/// The values of an [`OrderSet`] taken by value, in insertion order.
pub struct SetIntoIter<T, A: Allocator>(IntoIter<T, (), A>);

impl<T, A: Allocator> Iterator for SetIntoIter<T, A> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        self.0.next().map(|(it, ())| it)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<T, A: Allocator> ExactSizeIterator for SetIntoIter<T, A> {}

impl<T, S, A: Allocator + Clone> IntoIterator for OrderSet<T, S, A> {
    type Item = T;
    type IntoIter = SetIntoIter<T, A>;

    #[inline]
    fn into_iter(self) -> SetIntoIter<T, A> {
        SetIntoIter(self.0.into_iter())
    }
}

impl<T: Eq, S: KeyHash<T>, A: Allocator + Clone> Extend<T> for OrderSet<T, S, A> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.0.extend(iter.into_iter().map(|value| (value, ())));
    }
}

impl<T, S: Default, A: Allocator + Clone + Default> Default for OrderSet<T, S, A> {
    fn default() -> Self {
        Self::new_in(A::default())
    }
}

impl<T: fmt::Debug, S, A: Allocator + Clone> fmt::Debug for OrderSet<T, S, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// The same values in the same order.
impl<T: PartialEq, S, A: Allocator + Clone> PartialEq for OrderSet<T, S, A> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T: Eq, S, A: Allocator + Clone> Eq for OrderSet<T, S, A> {}

/// The value at `index` in insertion order; out of range panics, as a slice's index does.
impl<T, S, A: Allocator + Clone> Index<usize> for OrderSet<T, S, A> {
    type Output = T;

    #[inline]
    fn index(&self, index: usize) -> &T {
        &linked(self.0.entries.get(index)).key
    }
}
