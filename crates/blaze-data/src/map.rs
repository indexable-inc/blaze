//! [`Map`]: text keys, unique, in insertion order, with a sorted view.
//!
//! Entries are one column in insertion order; beside it, `order` holds the entries' indices
//! sorted by key bytes (which is code-point order), searched by halving. So a lookup is
//! O(log n), the sorted view costs nothing to read, and an insert moves only `usize`s of the
//! index. Writers choose which order they write and say so: JSON's default and deterministic
//! CBOR want the sorted one (CBOR's by encoded key, which a writer derives from this one), TOML
//! and a manifest built in code want insertion order.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::{fmt, mem, ops::ControlFlow};

use blaze_own::{
    Alloc, AllocFailure, BTreeMap, Erased, String, cap::Vec, replace_linear, swap_linear,
    planted::{NoPlant, Planted},
};

use crate::{DataPlant, Value};

/// Reverse a pop buffer without ever moving an owned value out of its slot pair.
pub(crate) fn reverse_linear<#[blaze::linear] T>(mut items: &mut [T]) {
    while let [first, middle @ .., last] = items {
        swap_linear(first, last);
        items = middle;
    }
}

pub struct Map<A: Allocator> {
    entries: Vec<(String<A>, Value<A>)>,
    /// Indices into `entries`, sorted by key.
    order: Vec<usize>,
    storage: A,
}

impl<A: Allocator> Drop for Map<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        // Release the index before an entry's destructor can unwind.
        replace_linear(&mut self.order, Vec::new()).drop_with_fn(&self.storage, drop);
        replace_linear(&mut self.entries, Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

/// Keep small objects compact. For wider objects build the sorted index once
/// at close, avoiding repeated shifts when keys arrive in descending order.
/// Only the builder sees the vacant key slots while the tree owns the keys.
pub(crate) struct MapBuilder<A: Allocator> {
    map: Map<A>,
    keys: BTreeMap<String<A>, usize, A>,
}

pub(crate) enum MapBuildError {
    Alloc(AllocFailure),
    InvalidIndex { index: usize, len: usize },
}

impl From<AllocFailure> for MapBuildError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

impl<A: Allocator + Clone> MapBuilder<A> {
    pub(crate) fn new(capacity: usize, alloc: A) -> Result<Self, AllocFailure> {
        Ok(Self {
            map: Map::try_with_capacity_in(capacity, alloc.clone())?,
            keys: BTreeMap::new_in(alloc),
        })
    }

    pub(crate) fn position(&self, key: &str) -> Option<usize> {
        if self.keys.is_empty() {
            self.map.position(key)
        } else {
            self.keys.get(key).copied()
        }
    }

    /// Callers discard the entire builder after a failure.
    pub(crate) fn try_insert(&mut self, key: String<A>, value: Value<A>) -> Result<(), MapBuildError> {
        if self.map.len() < INITIAL_ITEMS {
            drop(self.map.try_insert(key, value)?);
            return Ok(());
        }
        if let Some(index) = self.position(key.as_str()) {
            let len = self.map.len();
            let entry = self.map.entries.get_mut_at(index).ok_or(MapBuildError::InvalidIndex { index, len })?;
            entry.1 = value;
            return Ok(());
        }
        let storage = self.map.allocator().clone();
        if self.keys.is_empty() {
            for (index, (name, _)) in self.map.entries.as_mut_slice().iter_mut().enumerate() {
                let name = mem::replace(name, String::new_in(storage.clone()));
                let _previous = self.keys.try_insert(name, index).map_err(|r| r.why)?;
            }
            self.map.order.clear();
        }
        let _previous = self.keys.try_insert(key, self.map.len()).map_err(|r| r.why)?;
        let erased = Erased::new(&self.map.storage);
        with alloc = Alloc::of(&erased) {
            self.map.entries.try_push((String::new_in(storage), value)).map_err(|r| r.why)?;
        }
        Ok(())
    }

    pub(crate) fn finish(mut self) -> Result<Map<A>, MapBuildError> {
        let erased = Erased::new(&self.map.storage);
        with alloc = Alloc::of(&erased) {
            self.map.order.try_reserve(self.keys.len())?;
            let len = self.map.len();
            for (key, index) in self.keys {
                let entry = self.map.entries.get_mut_at(index).ok_or(MapBuildError::InvalidIndex { index, len })?;
                entry.0 = key;
                self.map.order.push(index);
            }
        }
        Ok(self.map)
    }
}

/// A decoder's count is only a hint until the corresponding values arrive.
pub(crate) const INITIAL_ITEMS: usize = 32;

/// An insert refused because the key is there: the entry handed back, and where the key was
/// first (its index in insertion order).
pub struct Taken<A: Allocator> {
    pub key: String<A>,
    pub value: Value<A>,
    pub first: usize,
}

impl<A: Allocator> Map<A> {
    pub(crate) fn allocator(&self) -> &A {
        &self.storage
    }

    pub fn new_in(alloc: A) -> Map<A>
    where
        A: Clone,
    {
        Map { entries: Vec::new(), order: Vec::new(), storage: alloc }
    }

    pub fn with_capacity_in(capacity: usize, alloc: A) -> Map<A>
    where
        A: Clone,
    {
        let mut map = Self::new_in(alloc);
        let erased = Erased::new(&map.storage);
        with alloc = Alloc::of(&erased) {
            map.entries.reserve_exact(capacity);
            map.order.reserve_exact(capacity);
        }
        map
    }

    pub(crate) fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<Map<A>, AllocFailure>
    where
        A: Clone,
    {
        let capacity = capacity.min(INITIAL_ITEMS);
        let mut map = Self::new_in(alloc);
        let erased = Erased::new(&map.storage);
        with alloc = Alloc::of(&erased) {
            map.entries.try_reserve_exact(capacity)?;
            map.order.try_reserve_exact(capacity)?;
        }
        Ok(map)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// A hit carries both the sorted slot and the insertion index.
    fn find(&self, key: &str) -> Result<(usize, usize), usize> {
        self.find_by(|k| k.cmp(key))
    }

    fn find_by(&self, mut cmp: impl FnMut(&str) -> core::cmp::Ordering) -> Result<(usize, usize), usize> {
        let slot = self.order.binary_search_by(|&i| {
            self.entry_at(i).map_or(core::cmp::Ordering::Less, |(key, _)| cmp(key))
        })?;
        self.order.get(slot).map(|&index| (slot, index)).ok_or(slot)
    }

    pub fn get(&self, key: &str) -> Option<&Value<A>> {
        self.entry_at(self.position(key)?).map(|(_, value)| value)
    }

    pub fn get_mut(&mut self, key: &str) -> Option<&mut Value<A>> {
        let index = self.position(key)?;
        self.entries.get_mut_at(index).map(|(_, value)| value)
    }

    #[cfg(not(blaze_stage0_rustc))]
    pub(crate) fn get_mut_by(&mut self, cmp: impl FnMut(&str) -> core::cmp::Ordering) -> Option<&mut Value<A>> {
        let (_, index) = self.find_by(cmp).ok()?;
        self.entries.get_mut_at(index).map(|(_, value)| value)
    }

    #[cfg(not(blaze_stage0_rustc))]
    pub(crate) fn into_entries(mut self) -> impl Iterator<Item = (String<A>, Value<A>)> {
        reverse_linear(self.entries.as_mut_slice());
        IntoEntries(self)
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.find(key).is_ok()
    }

    /// The insertion index of `key`'s entry.
    pub fn position(&self, key: &str) -> Option<usize> {
        self.find(key).ok().map(|(_, index)| index)
    }

    /// `key` set to `value`: a new key goes last in insertion order; a present one keeps its
    /// place and its old value is handed back.
    pub fn insert(&mut self, key: String<A>, value: Value<A>) -> Option<Value<A>> {
        self.insert_planted(key, value, NoPlant)
    }

    /// As `insert`, leaving the contents and sorted index intact on allocation failure.
    pub(crate) fn try_insert(
        &mut self,
        key: String<A>,
        value: Value<A>,
    ) -> Result<Option<Value<A>>, AllocFailure> {
        match self.find(key.as_str()) {
            Ok((_, index)) => Ok(self.entries.get_mut_at(index).map(|(_, old)| mem::replace(old, value))),
            Err(slot) => {
                let erased = Erased::new(&self.storage);
                with alloc = Alloc::of(&erased) {
                    self.entries.try_reserve(1)?;
                    self.order.try_reserve(1)?;
                }
                self.insert_at(slot, key, value);
                Ok(None)
            }
        }
    }

    fn insert_at(&mut self, slot: usize, key: String<A>, value: Value<A>) {
        // Once the index is published the push must not allocate, even on the
        // infallible path where a refused allocation can unwind.
        let erased = Erased::new(&self.storage);
        with alloc = Alloc::of(&erased) {
            self.entries.reserve(1);
            self.order.insert_shift(slot, self.entries.len());
            self.entries.push((key, value));
        }
    }

    /// The caller has already excluded existing and duplicate keys. Commit
    /// both columns together, sorting once rather than shifting per key.
    pub(crate) fn append_disjoint(&mut self, more: &mut Vec<(String<A>, Value<A>)>) {
        if more.is_empty() {
            return;
        }
        let erased = Erased::new(&self.storage);
        with alloc = Alloc::of(&erased) {
            self.order.reserve(more.len());
            self.entries.reserve(more.len());
            reverse_linear(more.as_mut_slice());
            while let Some(entry) = more.pop() {
                self.order.push(self.entries.len());
                self.entries.push(entry);
            }
        }
        let entries = &self.entries;
        self.order.as_mut_slice().sort_unstable_by_key(|&i| entries.get(i).map(|(key, _)| key.as_str()));
    }

    /// [`Map::insert`] with a control's plant: [`DataPlant::DuplicateOnHit`] adds a present key
    /// a second time. Shipped code calls [`Map::insert`].
    pub fn insert_planted(
        &mut self,
        key: String<A>,
        value: Value<A>,
        plant: impl Planted<DataPlant>,
    ) -> Option<Value<A>> {
        match self.find(key.as_str()) {
            Ok((_, index)) if !plant.has(DataPlant::DuplicateOnHit) => {
                Some(mem::replace(&mut self.entries.get_mut_at(index)?.1, value))
            }
            Ok((slot, _)) | Err(slot) => {
                self.insert_at(slot, key, value);
                None
            }
        }
    }

    /// `key` set to `value` only if it is not there: the readers' duplicate check.
    pub fn insert_new(&mut self, key: String<A>, value: Value<A>) -> Result<(), Taken<A>> {
        match self.find(key.as_str()) {
            Ok((_, first)) => Err(Taken { key, value, first }),
            Err(slot) => {
                self.insert_at(slot, key, value);
                Ok(())
            }
        }
    }

    /// The entry under `key` taken out; later entries move up one place in insertion order.
    pub fn remove(&mut self, key: &str) -> Option<Value<A>> {
        let (slot, _) = self.find(key).ok()?;
        let index = self.order.remove_shift(slot);
        for i in self.order.as_mut_slice() {
            if *i > index {
                *i -= 1;
            }
        }
        Some(self.entries.remove_shift(index).1)
    }

    /// Entries in insertion order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &Value<A>)> + '_ {
        self.entries.iter().map(|(k, v)| (k.as_str(), v))
    }

    /// Values in insertion order, mutably.
    pub fn values_mut(&mut self) -> impl ExactSizeIterator<Item = (&str, &mut Value<A>)> + '_ {
        self.entries.as_mut_slice().iter_mut().map(|(k, v)| (k.as_str(), v))
    }

    /// Entries sorted by key bytes (code-point order).
    pub fn sorted(&self) -> impl ExactSizeIterator<Item = (&str, &Value<A>)> + '_ {
        Sorted { map: self, indices: self.order.iter() }
    }

    /// The entry at `index` in insertion order.
    pub fn entry_at(&self, index: usize) -> Option<(&str, &Value<A>)> {
        self.entries.get(index).map(|(k, v)| (k.as_str(), v))
    }

    /// The entry at `index` in the sorted view: a walk with its own stack keeps an index, not
    /// an iterator.
    pub fn sorted_at(&self, index: usize) -> Option<(&str, &Value<A>)> {
        let &i = self.order.get(index)?;
        self.entry_at(i)
    }

    /// All entries taken out, leaving this map empty in the same allocator.
    pub fn take(&mut self) -> Map<A>
    where
        A: Clone,
    {
        let empty = Self::new_in(self.storage.clone());
        mem::replace(self, empty)
    }

    /// The last entry in insertion order taken out, the sorted index dropped: only for a drop,
    /// which takes every entry and needs no lookup meanwhile.
    pub(crate) fn pop_for_drop(&mut self) -> Option<(String<A>, Value<A>)> {
        self.order.clear();
        self.entries.pop()
    }

    /// The slot that `pop_for_drop` will remove, also usable after the index is cleared.
    pub(crate) fn last_mut_for_drop(&mut self) -> Option<&mut Value<A>> {
        self.entries.as_mut_slice().last_mut().map(|(_, value)| value)
    }

    pub fn copy_in<B: Allocator + Clone>(&self, alloc: B) -> Map<B> {
        let mut copy = MapCopy::new_in(self, alloc.clone());
        loop {
            match copy.next_entry() {
                ControlFlow::Break(map) => return map,
                ControlFlow::Continue((mut prefix, key, value)) => {
                    prefix.push(key, value.copy_in(alloc.clone()));
                    copy = prefix;
                }
            }
        }
    }
}

/// The map owns the remaining entries if a merge stops early.
#[cfg(not(blaze_stage0_rustc))]
struct IntoEntries<A: Allocator>(Map<A>);

#[cfg(not(blaze_stage0_rustc))]
impl<A: Allocator> Iterator for IntoEntries<A> {
    type Item = (String<A>, Value<A>);

    fn next(&mut self) -> Option<Self::Item> {
        self.0.pop_for_drop()
    }
}

/// The private order column contains one valid index per entry.
struct Sorted<'a, A: Allocator> {
    map: &'a Map<A>,
    indices: core::slice::Iter<'a, usize>,
}

impl<'a, A: Allocator> Iterator for Sorted<'a, A> {
    type Item = (&'a str, &'a Value<A>);

    fn next(&mut self) -> Option<Self::Item> {
        self.map.entry_at(*self.indices.next()?)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.indices.size_hint()
    }
}

impl<A: Allocator> ExactSizeIterator for Sorted<'_, A> {}

/// A prefix in insertion order. Only a complete copy can use the source's sorted index.
pub(crate) struct MapCopy<'v, A: Allocator, B: Allocator> {
    source: &'v Map<A>,
    prefix: Map<B>,
}

impl<'v, A: Allocator, B: Allocator + Clone> MapCopy<'v, A, B> {
    pub(crate) fn new_in(source: &'v Map<A>, alloc: B) -> Self {
        Self { source, prefix: Map::with_capacity_in(source.len(), alloc) }
    }

    pub(crate) fn push(&mut self, key: &str, value: Value<B>) {
        let key = String::from_str_in(key, self.prefix.storage.clone());
        let erased = Erased::new(&self.prefix.storage);
        with alloc = Alloc::of(&erased) {
            self.prefix.entries.push((key, value));
        }
    }

    /// Advance one source entry. Only exhaustion publishes the sorted index.
    pub(crate) fn next_entry(mut self) -> ControlFlow<Map<B>, (Self, &'v str, &'v Value<A>)> {
        if let Some((key, value)) = self.source.entry_at(self.prefix.len()) {
            return ControlFlow::Continue((self, key, value));
        }
        let erased = Erased::new(&self.prefix.storage);
        with alloc = Alloc::of(&erased) {
            self.prefix.order.extend_from_slice(self.source.order.as_slice());
        }
        ControlFlow::Break(self.prefix)
    }
}

impl<A: Allocator + Clone> Clone for Map<A> {
    fn clone(&self) -> Map<A> {
        self.copy_in(self.storage.clone())
    }
}

/// By content: the same keys with equal values, whatever the insertion orders.
impl<A: Allocator, B: Allocator> PartialEq<Map<B>> for Map<A> {
    fn eq(&self, other: &Map<B>) -> bool {
        self.len() == other.len()
            && self.sorted().zip(other.sorted()).all(|((ka, va), (kb, vb))| ka == kb && va == vb)
    }
}

impl<A: Allocator> Eq for Map<A> {}

impl<A: Allocator> fmt::Debug for Map<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (i, (k, v)) in self.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{k:?}: {v:?}")?;
        }
        f.write_str("}")
    }
}
