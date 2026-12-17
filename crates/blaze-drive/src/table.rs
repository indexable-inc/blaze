//! The drive's map keyed by content ids (drive.md, "Scheduling on many cores"; parallel.md
//! change 3), used by the engine's code pool: every lookup, insert and remove is constant time
//! on average, so a step costs the same at ten jobs and at a million.
//!
//! [`Table`] is open addressing with linear probing and backward-shift removal (no tombstones),
//! at most 75% full, doubling when it would pass that. Its keys are content ids or counters, so
//! the hash is the key's own bits ([`Hashed`]): no seed, no hasher state, and the layout is a
//! function of the insertions alone (rule 25: nothing printed or stored follows it; what is
//! written sorts first).
//!
//! Every probe is counted ([`Table::ops`]): the linearity test reads the machine's bookkeeping
//! as a count, not a time.

use core::alloc::Allocator;
use core::cell::Cell;

use blaze_own::brand::{replace_linear, swap_linear};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard};

use crate::key::{Key, Name};

/// A key whose bits are already uniform, or made so by one multiply.
pub trait Hashed: Copy + Eq {
    fn hash(&self) -> u64;
}

/// Select the low pointer-width bits, independent of host byte order.
#[blaze::pure]
fn home(hash: u64, mask: usize) -> usize {
    let mut bytes = [0; core::mem::size_of::<usize>()];
    for (dest, byte) in bytes.iter_mut().zip(hash.to_le_bytes()) {
        *dest = byte;
    }
    usize::from_le_bytes(bytes) & mask
}

/// Fibonacci hashing: a counter's low bits spread over the word.
pub(crate) fn spread(x: u64) -> u64 {
    x.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29)
}

impl Hashed for Name {
    fn hash(&self) -> u64 {
        blaze_hash::digest_word(&self.subject.0) ^ spread(u64::from(self.kind.wire_byte()) - 1)
    }
}

impl Hashed for Key {
    fn hash(&self) -> u64 {
        blaze_hash::digest_word(&self.0.0)
    }
}

impl Hashed for u32 {
    fn hash(&self) -> u64 {
        spread(u64::from(*self))
    }
}

impl Hashed for u64 {
    fn hash(&self) -> u64 {
        spread(*self)
    }
}

/// Control byte marking an unoccupied hash bucket; occupied buckets hold a 7-bit H2 hash tag in
/// `0x00..=0x7F`, so probes filter mismatches in L1 cache without touching entries.
const EMPTY: u8 = 0x80;

#[inline]
fn h2(hash: u64) -> u8 {
    let [top, ..] = hash.to_be_bytes();
    top >> 1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableError {
    Alloc(AllocFailure),
    Capacity,
    Inconsistent,
}

/// Width follows the dense entry count, independent of the number of buckets.
enum TableIndices {
    U32(CapVec<u32>),
    Usize(CapVec<usize>),
}

impl DropWith<Alloc<'_>> for TableIndices {
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::U32(indices) => indices.drop_with(alloc),
            Self::Usize(indices) => indices.drop_with(alloc),
        }
    }
}

impl TableIndices {
    fn at(&self, bucket: usize) -> Option<usize> {
        match self {
            Self::U32(indices) => match usize::try_from(*indices.get(bucket)?) {
                Ok(entry) => Some(entry),
                Err(_) => None,
            },
            Self::Usize(indices) => indices.get(bucket).copied(),
        }
    }

    fn set(&mut self, bucket: usize, entry: usize) -> Result<(), TableError> using alloc: Alloc<'_> {
        match self {
            Self::U32(indices) => {
                if let Ok(compact) = u32::try_from(entry) {
                    if compact != u32::MAX {
                        *indices.get_mut(bucket).ok_or(TableError::Inconsistent)? = compact;
                        return Ok(());
                    }
                }
                // Widen before publishing the new control byte.
                let mut wide = CapVec::try_with_capacity(indices.len()).map_err(TableError::Alloc)?;
                for &index in indices.iter() {
                    let Ok(index) = usize::try_from(index) else {
                        wide.drop_with(alloc);
                        return Err(TableError::Capacity);
                    };
                    if let Err(error) = wide.try_push(index) {
                        wide.drop_with(alloc);
                        return Err(TableError::Alloc(error.why));
                    }
                }
                let Some(slot) = wide.get_mut(bucket) else {
                    wide.drop_with(alloc);
                    return Err(TableError::Inconsistent);
                };
                *slot = entry;
                replace_linear(self, Self::Usize(wide)).drop_with(alloc);
            }
            Self::Usize(indices) => *indices.get_mut(bucket).ok_or(TableError::Inconsistent)? = entry,
        }
        Ok(())
    }

    fn copy_bucket(&mut self, from: usize, to: usize) -> Option<()> {
        match self {
            Self::U32(indices) => *indices.get_mut(to)? = *indices.get(from)?,
            Self::Usize(indices) => *indices.get_mut(to)? = *indices.get(from)?,
        }
        Some(())
    }
}

enum Probe {
    Found { bucket: usize, entry: usize },
    Empty { bucket: usize, tag: u8 },
}

/// Borrow one allocator for all bucket storage, even if its clones are distinct.
struct Buckets<A: Allocator> {
    /// EMPTY or the 7-bit H2 fingerprint of the occupant's hash.
    ctrl: CapVec<u8>,
    /// Dense entry index for each occupied bucket.
    indices: TableIndices,
    /// Reused list of buckets to shift, so a panicking hash leaves the table intact.
    shifts: CapVec<usize>,
    alloc: A,
}

impl<A: Allocator> Drop for Buckets<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        let alloc = erased.handle();
        with alloc = alloc { self.ctrl.clear_and_free(); }
        replace_linear(&mut self.indices, TableIndices::U32(CapVec::new())).drop_with(alloc);
        with alloc = alloc { self.shifts.clear_and_free(); }
    }
}

pub struct Table<K, V, A: Allocator + Clone> {
    buckets: Buckets<A>,
    entries: CapVec<(K, V)>,
    ops: Cell<u64>,
}

impl<K, V, A: Allocator + Clone> Drop for Table<K, V, A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.buckets.alloc);
        replace_linear(&mut self.entries, CapVec::new()).drop_with(erased.handle());
    }
}

impl<K: Hashed, V, A: Allocator + Clone> Table<K, V, A> {
    pub fn new_in(alloc: A) -> Table<K, V, A> {
        Table {
            entries: CapVec::new(),
            buckets: Buckets {
                ctrl: CapVec::new(),
                indices: TableIndices::U32(CapVec::new()),
                shifts: CapVec::new(),
                alloc,
            },
            ops: Cell::new(0),
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Probes made so far, growth included.
    pub fn ops(&self) -> u64 {
        self.ops.get()
    }

    fn tick(&self) {
        self.ops.set(self.ops.get().saturating_add(1));
    }

    /// Stop at the first empty bucket. Bound the walk even if the table's
    /// private load invariant is broken.
    fn find(&self, key: &K) -> Option<Probe> {
        let h = key.hash();
        let tag = h2(h);
        let mask = self.buckets.ctrl.len().checked_sub(1)?;
        let mut at = home(h, mask);
        for _ in 0..self.buckets.ctrl.len() {
            self.tick();
            let c = *self.buckets.ctrl.get(at)?;
            if c == EMPTY {
                return Some(Probe::Empty { bucket: at, tag });
            }
            if c == tag {
                let entry = self.buckets.indices.at(at)?;
                if self.entries.get(entry)?.0 == *key {
                    return Some(Probe::Found { bucket: at, entry });
                }
            }
            at = at.wrapping_add(1) & mask;
        }
        None
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        if self.entries.is_empty() {
            return None;
        }
        let Probe::Found { entry, .. } = self.find(key)? else { return None };
        Some(&self.entries.get(entry)?.1)
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        if self.entries.is_empty() {
            return None;
        }
        let Probe::Found { entry, .. } = self.find(key)? else { return None };
        Some(&mut self.entries.get_mut(entry)?.1)
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub fn insert(&mut self, key: K, value: V) -> Result<Option<V>, TableError> {
        // 75% load factor (`(len + 1) / cap > 3 / 4`).
        if self.entries.len() >= self.buckets.ctrl.len() / 4 * 3 {
            // Replacing a value needs no additional slot and cannot fail for lack of space.
            if let Some(old) = self.get_mut(&key) {
                return Ok(Some(core::mem::replace(old, value)));
            }
            self.grow()?;
        }
        match self.find(&key).ok_or(TableError::Inconsistent)? {
            Probe::Found { entry, .. } => {
                let pair = self.entries.get_mut(entry).ok_or(TableError::Inconsistent)?;
                Ok(Some(core::mem::replace(&mut pair.1, value)))
            }
            Probe::Empty { bucket, tag } => {
                let erased = Erased::new(&self.buckets.alloc);
                let alloc = erased.handle();
                let slot = self.buckets.ctrl.get_mut(bucket).ok_or(TableError::Inconsistent)?;
                with alloc = alloc { self.buckets.indices.set(bucket, self.entries.len()) }?;
                with alloc = alloc { self.entries.try_push((key, value)) }.map_err(|error| TableError::Alloc(error.why))?;
                *slot = tag;
                Ok(None)
            }
        }
    }

    fn grow(&mut self) -> Result<(), TableError> {
        let size = self.buckets.ctrl.len().checked_mul(2).ok_or(TableError::Capacity)?.max(16);
        let target_entries = size / 4 * 3;
        let erased = Erased::new(&self.buckets.alloc);
        let alloc = erased.handle();
        let additional = target_entries.checked_sub(self.entries.len()).ok_or(TableError::Capacity)?;
        // At most one shift per remaining entry. Removal cannot allocate midway through eviction.
        self.buckets.shifts.clear();
        with alloc = alloc {
            self.entries.try_reserve(additional).map_err(TableError::Alloc)?;
            self.buckets.shifts.try_reserve(target_entries).map_err(TableError::Alloc)?;
        }
        // The same bucket owner handles refused growth and unwinding from a key's hash.
        let mut next = Buckets {
            ctrl: with alloc = alloc { CapVec::try_from_elem(EMPTY, size) }.map_err(TableError::Alloc)?,
            indices: TableIndices::U32(CapVec::new()),
            shifts: CapVec::new(),
            alloc: &self.buckets.alloc,
        };
        let indices = with alloc = alloc {
            match &self.buckets.indices {
                TableIndices::U32(_) => TableIndices::U32(CapVec::try_from_elem(0, size).map_err(TableError::Alloc)?),
                TableIndices::Usize(_) => TableIndices::Usize(CapVec::try_from_elem(0, size).map_err(TableError::Alloc)?),
            }
        };
        replace_linear(&mut next.indices, indices).drop_with(alloc);
        let mask = size - 1;
        // Re-index existing entries in place without moving any `(K, V)` values.
        for (idx, (key, _)) in self.entries.iter().enumerate() {
            let h = key.hash();
            let mut at = home(h, mask);
            let bucket = (0..size).find_map(|_| {
                self.tick();
                let bucket = at;
                at = at.wrapping_add(1) & mask;
                (next.ctrl.get(bucket) == Some(&EMPTY)).then_some(bucket)
            }).ok_or(TableError::Inconsistent)?;
            *next.ctrl.get_mut(bucket).ok_or(TableError::Inconsistent)? = h2(h);
            with alloc = alloc { next.indices.set(bucket, idx) }?;
        }
        // Both swaps precede teardown of the old arrays.
        swap_linear(&mut self.buckets.ctrl, &mut next.ctrl);
        swap_linear(&mut self.buckets.indices, &mut next.indices);
        Ok(())
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        let last = self.entries.len().checked_sub(1)?;
        let Probe::Found { bucket: at, entry: removed_idx } = self.find(key)? else { return None };
        let moved = if removed_idx == last {
            None
        } else {
            // Refuse removal before mutation if a key changed its hash.
            match self.find(&self.entries.last()?.0)? {
                Probe::Found { bucket, entry } if entry == last => Some(bucket),
                Probe::Found { .. } | Probe::Empty { .. } => return None,
            }
        };
        // Backward shift over the compact ctrl/index arrays: each later bucket of the run moves
        // into the hole unless its home lies after the hole (cyclically), keeping probe chains
        // unbroken with no tombstones and without moving `(K, V)` payloads.
        let mask = self.buckets.ctrl.len().checked_sub(1)?;
        let erased = Erased::new(&self.buckets.alloc);
        let alloc = erased.handle();
        self.buckets.shifts.clear();
        let mut hole = at;
        let mut next = at.wrapping_add(1) & mask;
        while next != at {
            self.tick();
            if *self.buckets.ctrl.get(next)? == EMPTY {
                break;
            }
            let idx = self.buckets.indices.at(next)?;
            let origin = home(self.entries.get(idx)?.0.hash(), mask);
            if (next.wrapping_sub(origin) & mask) >= (next.wrapping_sub(hole) & mask) {
                with alloc = alloc { self.buckets.shifts.push(next); }
                hole = next;
            }
            next = next.wrapping_add(1) & mask;
        }
        if next == at {
            return None;
        }
        // All slots and dense indices have been checked before mutation.
        if let Some(bucket) = moved {
            self.buckets.indices.copy_bucket(at, bucket)?;
        }
        hole = at;
        for &next in self.buckets.shifts.iter() {
            *self.buckets.ctrl.get_mut(hole)? = *self.buckets.ctrl.get(next)?;
            self.buckets.indices.copy_bucket(next, hole)?;
            hole = next;
        }
        *self.buckets.ctrl.get_mut(hole)? = EMPTY;
        let (_, value) = self.entries.remove_swap(removed_idx);
        Some(value)
    }

    /// In slot order: callers that print, write or hash sort first.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> + '_ {
        self.entries.iter().map(|(key, value)| (key, value))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> + '_ {
        self.iter().map(|(key, _)| key)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.iter().map(|(_, value)| value)
    }

    /// Every entry in dense order. Dropping a partial drain releases the rest.
    pub fn take_all(&mut self) -> impl Iterator<Item = (K, V)> + '_ {
        let erased = Erased::new(&self.buckets.alloc);
        let alloc = erased.handle();
        replace_linear(&mut self.buckets.ctrl, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.buckets.indices, TableIndices::U32(CapVec::new())).drop_with(alloc);
        let owner = &self.buckets.alloc;
        let mut entries = LinearGuard::new(replace_linear(&mut self.entries, CapVec::new()), move |v: CapVec<(K, V)>| {
            let erased = Erased::new(owner);
            v.drop_with(erased.handle());
        });
        entries.reverse();
        core::iter::from_fn(move || entries.pop())
    }
}

/// A set over [`Table`].
pub struct Set<K, A: Allocator + Clone>(Table<K, (), A>);

impl<K: Hashed, A: Allocator + Clone> Set<K, A> {
    pub fn new_in(alloc: A) -> Set<K, A> {
        Set(Table::new_in(alloc))
    }

    /// Whether `key` was not in the set.
    pub fn insert(&mut self, key: K) -> Result<bool, TableError> {
        Ok(self.0.insert(key, ())?.is_none())
    }

    pub fn contains(&self, key: &K) -> bool {
        self.0.contains_key(key)
    }

    pub fn remove(&mut self, key: &K) -> bool {
        self.0.remove(key).is_some()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = &K> + '_ {
        self.0.keys()
    }

    pub fn ops(&self) -> u64 {
        self.0.ops()
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::format;

    use blaze_own::Alloc;
    use blaze_sim::{Broke, Config as SimConfig, check};

    use super::Table;
    #[cfg(target_pointer_width = "64")]
    use super::TableIndices;

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn widening_preserves_bucket_indices() -> Result<(), core::num::TryFromIntError> {
        use blaze_own::DropWith;

        let alloc = blaze_own::testing::heap().alloc();
        let limit = usize::try_from(u32::MAX)?;
        with alloc = alloc {
            let mut indices = TableIndices::U32(blaze_own::cap::Vec::from_elem(0, 3));
            let first = indices.set(0, limit - 1);
            let compact = matches!(&indices, TableIndices::U32(_));
            let second = indices.set(1, limit);
            let widened = matches!(&indices, TableIndices::Usize(_));
            let third = indices.set(2, limit + 1);
            let before = [indices.at(0), indices.at(1), indices.at(2)];
            let copied = indices.copy_bucket(2, 0);
            let after = indices.at(0);
            indices.drop_with(alloc);
            assert_eq!([first, second, third], [Ok(()); 3]);
            assert!(compact);
            assert!(widened);
            assert_eq!(before, [Some(limit - 1), Some(limit), Some(limit + 1)]);
            assert_eq!(copied, Some(()));
            assert_eq!(after, Some(limit + 1));
        }
        Ok(())
    }

    /// A model check against `BTreeMap`: any sequence of inserts and removes over a small key
    /// space (so chains collide and wrap) leaves the same map.
    #[test]
    fn the_table_is_a_map() {
        check(SimConfig::cases(500), |tape| {
            let mut table: Table<u32, u32, Alloc<'static>> = Table::new_in(blaze_own::testing::heap().alloc());
            let mut model = BTreeMap::new();
            for step in 0..crate::ok(u32::try_from(tape.index(400, "steps"))) {
                let key = crate::ok(u32::try_from(tape.index(64, "key")));
                match tape.one_in(3, "remove") {
                    true => {
                        if table.remove(&key) != model.remove(&key) {
                            return Err(Broke::Oracle(format!("remove {key} differs")));
                        }
                    }
                    false => {
                        if table.insert(key, step) != Ok(model.insert(key, step)) {
                            return Err(Broke::Oracle(format!("insert {key} differs")));
                        }
                    }
                }
                for probe in 0..64 {
                    if table.get(&probe) != model.get(&probe) {
                        return Err(Broke::Oracle(format!("get {probe} differs after step {step}")));
                    }
                }
            }
            match table.len() == model.len() {
                true => Ok(()),
                false => Err(Broke::Oracle(format!("len {} against {}", table.len(), model.len()))),
            }
        });
    }

    #[test]
    fn refused_growth_keeps_every_dense_entry_reachable() {
        use blaze_own::testing::{FailAt, heap};

        let mut offset = 0;
        loop {
            let failing = FailAt::never(heap().alloc());
            let mut table = Table::new_in(&failing);
            for key in 0..12u32 {
                assert_eq!(table.insert(key, key), Ok(None));
            }
            failing.fail_at(failing.seen() + offset);
            let inserted = table.insert(12, 12);
            if inserted == Ok(None) {
                assert!(offset > 0);
                break;
            }
            assert!(matches!(inserted, Err(super::TableError::Alloc(_))));
            assert_eq!(table.len(), 12);
            assert_eq!(table.get(&12), None);
            assert!(table.iter().map(|(&k, &v)| (k, v)).eq((0..12).map(|k| (k, k))));
            for key in 0..12 {
                assert_eq!(table.get(&key), Some(&key));
            }
            assert_eq!(table.remove(&3), Some(3));
            assert_eq!(table.get(&11), Some(&11));
            assert_eq!(table.insert(3, 3), Ok(None));
            assert_eq!(table.insert(12, 12), Ok(None));
            offset += 1;
        }
    }

    #[test]
    fn compact_table_respects_75_percent_load_and_take_all() {
        let mut table: Table<u64, u64, Alloc<'static>> = Table::new_in(blaze_own::testing::heap().alloc());
        // 12 entries fit in a 16-bucket table at 75% load factor without growing to 32.
        for i in 0..12u64 {
            assert_eq!(table.insert(i, i * 10), Ok(None));
        }
        assert_eq!(table.buckets.ctrl.len(), 16, "12 entries fit at 75% load factor");
        assert_eq!(table.len(), 12);
        assert_eq!(table.insert(3, 31), Ok(Some(30)));
        assert_eq!(table.insert(3, 30), Ok(Some(31)));
        assert_eq!(table.buckets.ctrl.len(), 16, "a replacement needs no growth");
        // 13th entry grows to 32.
        assert_eq!(table.insert(12, 120), Ok(None));
        assert_eq!(table.buckets.ctrl.len(), 32);
        for i in 0..13u64 {
            assert_eq!(table.get(&i), Some(&(i * 10)));
        }
        assert!(table.take_all().eq((0..13).map(|i| (i, i * 10))));
        assert_eq!(table.insert(1, 10), Ok(None));
        assert_eq!(table.insert(2, 20), Ok(None));
        assert_eq!(table.take_all().next(), Some((1, 10)));
        assert!(table.is_empty());
        assert_eq!(table.get(&0), None);
    }
}
