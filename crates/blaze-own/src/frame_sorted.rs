//! [`FrameSortedMap`] and [`FrameSortedSet`]: ordered by key over one sorted vector in an
//! arena, holding no allocator (`UNMANAGED-RULES` section 2: "small or read-mostly sorted maps").
//! Uses `sorted.rs`'s `search`, `range_of`, and `first_unsorted` (one home), with the same costs
//! (a lookup `O(log n)` compares on one array, an insert or remove `O(n)` moves; build from sorted
//! entries with `from_sorted` where you can), and a method that may grow takes the arena first
//! (`map.insert(&arena, k, v)`). It never frees, grows or shrinks through the arena
//! (`Arena`'s point 1); dropping it drops its entries.
//!
//! **Size.** 16 bytes, the vector's (pointer, `u32` length, `u32` capacity).

use core::{borrow::Borrow, cmp::Ordering, fmt, mem, ops::RangeBounds};

use crate::{
    brand::Arena,
    indexed_vec::FrameVecIdx,
    sorted::{Iter, IterMut, NotSorted, first_unsorted, range_of, search},
    vec::{Refused, out_of_bounds},
};

/// A map ordered by key in the arena borrowed for `'a`: one sorted vector of `(key, value)`.
///
/// Invariant: the keys are strictly increasing.
pub struct FrameSortedMap<'a, K, V> {
    entries: FrameVecIdx<'a, (K, V), u32>,
}

impl<'a, K, V> FrameSortedMap<'a, K, V> {
    /// An empty map: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameSortedMap<'a, K, V> {
        FrameSortedMap { entries: FrameVecIdx::new() }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The entries, in key order.
    #[inline]
    pub fn iter(&self) -> Iter<'_, K, V> {
        Iter::over(self.entries.as_slice())
    }

    /// The entries, values mutable, in key order.
    #[inline]
    pub fn iter_mut(&mut self) -> IterMut<'_, K, V> {
        IterMut::over(self.entries.as_mut_slice())
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &K> + ExactSizeIterator + '_ {
        self.entries.iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &V> + ExactSizeIterator + '_ {
        self.entries.iter().map(|(_, v)| v)
    }

    /// The entries as one slice, in key order.
    #[inline]
    pub fn as_slice(&self) -> &[(K, V)] {
        self.entries.as_slice()
    }

    // Only for indices held by an occupied entry or just found/inserted.
    fn entry_at(&self, at: usize) -> &(K, V) {
        self.as_slice().get(at).unwrap_or_else(|| out_of_bounds("FrameSortedMap entry", at, self.len()))
    }

    fn value_mut_at(&mut self, at: usize) -> &mut V {
        let len = self.len();
        let entry = self.entries.as_mut_slice().get_mut(at)
            .unwrap_or_else(|| out_of_bounds("FrameSortedMap entry", at, len));
        &mut entry.1
    }

    /// The entries as the sorted vector.
    #[inline]
    pub fn into_vec(self) -> FrameVecIdx<'a, (K, V), u32> {
        self.entries
    }

    pub fn first_key_value(&self) -> Option<(&K, &V)> {
        self.entries.first().map(|(k, v)| (k, v))
    }

    pub fn last_key_value(&self) -> Option<(&K, &V)> {
        self.entries.last().map(|(k, v)| (k, v))
    }

    pub fn pop_last(&mut self) -> Option<(K, V)> {
        self.entries.pop()
    }

    pub fn pop_first(&mut self) -> Option<(K, V)> {
        if self.entries.is_empty() { None } else { Some(self.entries.remove_shift(0)) }
    }

    pub fn clear(&mut self) {
        self.entries.clear();
    }

    /// Keeps the entries `keep` says yes to, in order.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.entries.retain_mut(|(k, v)| keep(k, v));
    }
}

impl<'a, K: Ord, V> FrameSortedMap<'a, K, V> {
    /// An empty map with room for `capacity` entries, panicking with a refusal naming the arena.
    #[track_caller]
    pub fn with_capacity_in(arena: &Arena<'a>, capacity: usize) -> FrameSortedMap<'a, K, V> {
        FrameSortedMap { entries: FrameVecIdx::with_capacity_in(arena, capacity) }
    }

    /// Takes over `entries` already strictly increasing by key, checked in `O(n)`; else gives
    /// where they are not, and the entries are dropped.
    pub fn from_sorted(entries: FrameVecIdx<'a, (K, V), u32>) -> Result<FrameSortedMap<'a, K, V>, NotSorted> {
        match first_unsorted(entries.as_slice()) {
            Some(unsorted) => Err(unsorted),
            None => Ok(FrameSortedMap { entries }),
        }
    }

    #[inline]
    fn find<Q: Ord + ?Sized>(&self, key: &Q) -> Result<usize, usize>
    where
        K: Borrow<Q>,
    {
        search(self.entries.as_slice(), key)
    }

    pub fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        let at = self.find(key).ok()?;
        Some(&self.as_slice().get(at)?.1)
    }

    pub fn get_key_value<Q: Ord + ?Sized>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
    {
        let at = self.find(key).ok()?;
        let (k, v) = self.as_slice().get(at)?;
        Some((k, v))
    }

    pub fn get_mut<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        let at = self.find(key).ok()?;
        Some(&mut self.entries.as_mut_slice().get_mut(at)?.1)
    }

    pub fn contains_key<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.find(key).is_ok()
    }

    /// Puts a new entry at `at`, where the search for its key left off, with room for it.
    fn put(&mut self, arena: &Arena<'a>, at: usize, entry: (K, V)) -> Result<(), Refused<(K, V)>> {
        #[cfg(test)]
        let at = if crate::plant::on(crate::plant::Plant::FrameSortedInsertAppends) { self.entries.len() } else { at };
        self.entries.try_insert_shift(arena, at, entry)
    }

    /// [`FrameSortedMap::insert`], the key and value given back with why when the map must
    /// grow and the arena refuses; the map as it was.
    pub fn try_insert(&mut self, arena: &Arena<'a>, key: K, value: V) -> Result<Option<V>, Refused<(K, V)>> {
        match self.find(&key) {
            Ok(at) => Ok(Some(mem::replace(self.value_mut_at(at), value))),
            Err(at) => self.put(arena, at, (key, value)).map(|()| None),
        }
    }

    /// Puts `value` under `key`, giving the value it replaced; `O(n)` moves when the key is new.
    /// A refusing arena panics naming it.
    #[track_caller]
    pub fn insert(&mut self, arena: &Arena<'a>, key: K, value: V) -> Option<V> {
        match self.try_insert(arena, key, value) {
            Ok(old) => old,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// The value under `key`; on a miss, `make(key)` gives the owned key and its value, put in
    /// where the one search left off (the owned key made only on a miss). A refusal gives the
    /// made pair back, the map as it was.
    ///
    /// # Panics
    ///
    /// When `make` gives a key not equal to `key` (it would sit out of order).
    #[track_caller]
    pub fn try_get_or_insert_with<Q: Ord + ?Sized>(
        &mut self,
        arena: &Arena<'a>,
        key: &Q,
        make: impl FnOnce(&Q) -> (K, V),
    ) -> Result<&mut V, Refused<(K, V)>>
    where
        K: Borrow<Q>,
    {
        let at = match self.find(key) {
            Ok(at) => return Ok(self.value_mut_at(at)),
            Err(at) => at,
        };
        let (owned, value) = make(key);
        if owned.borrow().cmp(key) != Ordering::Equal {
            panic!("FrameSortedMap::get_or_insert_with: `make` gave a key not equal to the one looked up");
        }
        self.put(arena, at, (owned, value))?;
        Ok(self.value_mut_at(at))
    }

    /// [`FrameSortedMap::try_get_or_insert_with`], panicking with a refusal naming the arena.
    #[track_caller]
    pub fn get_or_insert_with<Q: Ord + ?Sized>(&mut self, arena: &Arena<'a>, key: &Q, make: impl FnOnce(&Q) -> (K, V)) -> &mut V
    where
        K: Borrow<Q>,
    {
        match self.try_get_or_insert_with(arena, key, make) {
            Ok(value) => value,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// The place of `key`, found once; a vacant place already has room for the entry, so
    /// nothing after takes the arena. A refusal gives the key back.
    pub fn try_entry<'m>(&'m mut self, arena: &Arena<'a>, key: K) -> Result<FrameSortedEntry<'m, 'a, K, V>, Refused<K>> {
        match self.find(&key) {
            Ok(at) => Ok(FrameSortedEntry::Occupied(OccupiedFrameSortedEntry { map: self, at })),
            Err(at) => match self.entries.try_reserve(arena, 1) {
                Ok(()) => Ok(FrameSortedEntry::Vacant(VacantFrameSortedEntry { map: self, at, key, arena: *arena })),
                Err(why) => Err(Refused { value: key, why }),
            },
        }
    }

    /// [`FrameSortedMap::try_entry`], panicking with a refusal naming the arena.
    #[track_caller]
    pub fn entry<'m>(&'m mut self, arena: &Arena<'a>, key: K) -> FrameSortedEntry<'m, 'a, K, V> {
        match self.try_entry(arena, key) {
            Ok(entry) => entry,
            Err(refused) => arena.fail(refused.why),
        }
    }

    pub fn remove<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.remove_entry(key).map(|(_, v)| v)
    }

    pub fn remove_entry<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<(K, V)>
    where
        K: Borrow<Q>,
    {
        let at = self.find(key).ok()?;
        Some(self.entries.remove_shift(at))
    }

    /// The entries with keys in `range`, in key order: two searches, then a slice walk.
    pub fn range<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: R) -> Iter<'_, K, V>
    where
        K: Borrow<Q>,
    {
        let entries = self.as_slice();
        Iter::over(entries.get(range_of(entries, range)).unwrap_or_default())
    }
}

impl<K, V> Default for FrameSortedMap<'_, K, V> {
    #[inline]
    fn default() -> Self {
        FrameSortedMap::new()
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for FrameSortedMap<'_, K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<'m, K, V> IntoIterator for &'m FrameSortedMap<'_, K, V> {
    type Item = (&'m K, &'m V);
    type IntoIter = Iter<'m, K, V>;

    fn into_iter(self) -> Iter<'m, K, V> {
        self.iter()
    }
}

/// A key's place in a [`FrameSortedMap`] ([`FrameSortedMap::entry`]).
pub enum FrameSortedEntry<'m, 'a, K, V> {
    Occupied(OccupiedFrameSortedEntry<'m, 'a, K, V>),
    Vacant(VacantFrameSortedEntry<'m, 'a, K, V>),
}

/// A key the map holds, at index `at`.
pub struct OccupiedFrameSortedEntry<'m, 'a, K, V> {
    map: &'m mut FrameSortedMap<'a, K, V>,
    at: usize,
}

/// A key the map does not hold, the index its search left off at, and room for it already had
/// (the arena kept only to put it in, without growth).
pub struct VacantFrameSortedEntry<'m, 'a, K, V> {
    map: &'m mut FrameSortedMap<'a, K, V>,
    at: usize,
    key: K,
    arena: Arena<'a>,
}

impl<'m, 'a, K: Ord, V> FrameSortedEntry<'m, 'a, K, V> {
    pub fn key(&self) -> &K {
        match self {
            FrameSortedEntry::Occupied(entry) => entry.key(),
            FrameSortedEntry::Vacant(entry) => entry.key(),
        }
    }

    pub fn or_insert(self, value: V) -> &'m mut V {
        match self {
            FrameSortedEntry::Occupied(entry) => entry.into_mut(),
            FrameSortedEntry::Vacant(entry) => entry.insert(value),
        }
    }

    pub fn or_insert_with(self, make: impl FnOnce() -> V) -> &'m mut V {
        match self {
            FrameSortedEntry::Occupied(entry) => entry.into_mut(),
            FrameSortedEntry::Vacant(entry) => entry.insert(make()),
        }
    }

    pub fn or_default(self) -> &'m mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }

    pub fn and_modify(self, change: impl FnOnce(&mut V)) -> Self {
        match self {
            FrameSortedEntry::Occupied(mut entry) => {
                change(entry.get_mut());
                FrameSortedEntry::Occupied(entry)
            }
            FrameSortedEntry::Vacant(entry) => FrameSortedEntry::Vacant(entry),
        }
    }
}

impl<'m, 'a, K, V> OccupiedFrameSortedEntry<'m, 'a, K, V> {
    pub fn key(&self) -> &K {
        &self.map.entry_at(self.at).0
    }

    pub fn get(&self) -> &V {
        &self.map.entry_at(self.at).1
    }

    pub fn get_mut(&mut self) -> &mut V {
        self.map.value_mut_at(self.at)
    }

    pub fn into_mut(self) -> &'m mut V {
        self.map.value_mut_at(self.at)
    }

    pub fn insert(&mut self, value: V) -> V {
        mem::replace(self.get_mut(), value)
    }

    pub fn remove_entry(self) -> (K, V) {
        self.map.entries.remove_shift(self.at)
    }

    pub fn remove(self) -> V {
        self.remove_entry().1
    }
}

impl<'m, 'a, K: Ord, V> VacantFrameSortedEntry<'m, 'a, K, V> {
    pub fn key(&self) -> &K {
        &self.key
    }

    pub fn into_key(self) -> K {
        self.key
    }

    /// Puts the key in with `value` where the search left off; the room was had, so this
    /// cannot be refused.
    pub fn insert(self, value: V) -> &'m mut V {
        let VacantFrameSortedEntry { map, at, key, arena } = self;
        if let Err(refused) = map.put(&arena, at, (key, value)) {
            arena.fail(refused.why);
        }
        map.value_mut_at(at)
    }
}

/// A set ordered by value in the arena borrowed for `'a`: one sorted vector; costs as
/// [`FrameSortedMap`]'s.
///
/// Invariant: the values are strictly increasing.
pub struct FrameSortedSet<'a, T> {
    values: FrameVecIdx<'a, T, u32>,
}

impl<'a, T> FrameSortedSet<'a, T> {
    /// An empty set: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameSortedSet<'a, T> {
        FrameSortedSet { values: FrameVecIdx::new() }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.values.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// The values, in order.
    #[inline]
    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.values.iter()
    }

    /// The values as one slice, in order.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.values.as_slice()
    }

    #[inline]
    pub fn into_vec(self) -> FrameVecIdx<'a, T, u32> {
        self.values
    }

    pub fn first(&self) -> Option<&T> {
        self.values.first()
    }

    pub fn last(&self) -> Option<&T> {
        self.values.last()
    }

    pub fn clear(&mut self) {
        self.values.clear();
    }

    /// Keeps the values `keep` says yes to, in order.
    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.values.retain(keep);
    }
}

impl<'a, T: Ord> FrameSortedSet<'a, T> {
    /// Takes over `values` already strictly increasing, checked in `O(n)`.
    pub fn from_sorted(values: FrameVecIdx<'a, T, u32>) -> Result<FrameSortedSet<'a, T>, NotSorted> {
        match values.iter().zip(values.iter().skip(1)).position(|(a, b)| a >= b) {
            Some(at) => Err(NotSorted { at: at + 1 }),
            None => Ok(FrameSortedSet { values }),
        }
    }

    #[inline]
    fn find<Q: Ord + ?Sized>(&self, value: &Q) -> Result<usize, usize>
    where
        T: Borrow<Q>,
    {
        self.values.as_slice().binary_search_by(|held| held.borrow().cmp(value))
    }

    pub fn contains<Q: Ord + ?Sized>(&self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.find(value).is_ok()
    }

    pub fn get<Q: Ord + ?Sized>(&self, value: &Q) -> Option<&T>
    where
        T: Borrow<Q>,
    {
        let at = self.find(value).ok()?;
        self.values.as_slice().get(at)
    }

    /// [`FrameSortedSet::insert`], the value given back with why when the set must grow and
    /// the arena refuses.
    pub fn try_insert(&mut self, arena: &Arena<'a>, value: T) -> Result<bool, Refused<T>> {
        match self.find(&value) {
            Ok(_) => Ok(false),
            Err(at) => self.values.try_insert_shift(arena, at, value).map(|()| true),
        }
    }

    /// Puts `value` in; whether it was new. A refusing arena panics naming it.
    #[track_caller]
    pub fn insert(&mut self, arena: &Arena<'a>, value: T) -> bool {
        match self.try_insert(arena, value) {
            Ok(new) => new,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// Takes `value` out; whether it was held.
    pub fn remove<Q: Ord + ?Sized>(&mut self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.take(value).is_some()
    }

    /// Takes the value equal to `value` out.
    pub fn take<Q: Ord + ?Sized>(&mut self, value: &Q) -> Option<T>
    where
        T: Borrow<Q>,
    {
        let at = self.find(value).ok()?;
        Some(self.values.remove_shift(at))
    }
}

impl<T> Default for FrameSortedSet<'_, T> {
    #[inline]
    fn default() -> Self {
        FrameSortedSet::new()
    }
}

impl<T: fmt::Debug> fmt::Debug for FrameSortedSet<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    use core::mem::size_of;
    assert!(size_of::<FrameSortedMap<'static, u64, u64>>() == 16);
    assert!(size_of::<FrameSortedSet<'static, u64>>() == 16);
};
