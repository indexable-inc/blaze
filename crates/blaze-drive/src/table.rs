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

use blaze_own::Vec;

use crate::key::{Key, Name};

/// A key whose bits are already uniform, or made so by one multiply.
pub trait Hashed: Copy + Eq {
    fn hash(&self) -> u64;
}

fn word(bytes: &[u8; 32]) -> u64 {
    u64::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]])
}

/// Fibonacci hashing: a counter's low bits spread over the word.
pub(crate) fn spread(x: u64) -> u64 {
    x.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29)
}

impl Hashed for Name {
    fn hash(&self) -> u64 {
        word(&self.subject.0) ^ spread(self.kind.index() as u64)
    }
}

impl Hashed for Key {
    fn hash(&self) -> u64 {
        word(&self.0.0)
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
    (hash >> 57) as u8
}

/// Width follows the dense entry count, independent of the number of buckets.
enum TableIndices<A: Allocator> {
    U32(Vec<u32, A>),
    Usize(Vec<usize, A>),
}

impl<A: Allocator + Clone> TableIndices<A> {
    fn at(&self, bucket: usize) -> usize {
        match self {
            Self::U32(indices) => indices[bucket] as usize,
            Self::Usize(indices) => indices[bucket],
        }
    }

    fn set(&mut self, bucket: usize, entry: usize) {
        match self {
            Self::U32(indices) if entry < u32::MAX as usize => indices[bucket] = entry as u32,
            Self::U32(indices) => {
                // The first insertion beyond u32::MAX entries widens before
                // the new control byte is published. Bucket positions stay put.
                let mut wide = Vec::with_capacity_in(indices.len(), indices.allocator().clone());
                for &index in indices.iter() {
                    wide.push(index as usize);
                }
                wide[bucket] = entry;
                *self = Self::Usize(wide);
            }
            Self::Usize(indices) => indices[bucket] = entry,
        }
    }

    fn copy_bucket(&mut self, from: usize, to: usize) {
        match self {
            Self::U32(indices) => indices[to] = indices[from],
            Self::Usize(indices) => indices[to] = indices[from],
        }
    }
}

pub struct Table<K, V, A: Allocator + Clone> {
    /// One byte per bucket: `EMPTY` or the 7-bit H2 fingerprint of the occupant's hash.
    ctrl: Vec<u8, A>,
    /// Bucket-to-entry index into `entries` (valid where `ctrl[i] != EMPTY`).
    indices: TableIndices<A>,
    /// Densely packed live `(K, V)` entries (zero `Option` discriminant or empty-slot waste).
    entries: Vec<(K, V), A>,
    /// Reused list of buckets to shift, so a panicking hash leaves the table intact.
    shifts: Vec<usize, A>,
    alloc: A,
    ops: Cell<u64>,
}

impl<K: Hashed, V, A: Allocator + Clone> Table<K, V, A> {
    pub fn new_in(alloc: A) -> Table<K, V, A> {
        Table {
            ctrl: Vec::new_in(alloc.clone()),
            indices: TableIndices::U32(Vec::new_in(alloc.clone())),
            entries: Vec::new_in(alloc.clone()),
            shifts: Vec::new_in(alloc.clone()),
            alloc,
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

    fn mask(&self) -> usize {
        self.ctrl.len() - 1
    }

    /// The key's bucket, or the empty bucket it would go in. The table stays at or below 75% load,
    /// so every probe terminates.
    fn find(&self, key: &K) -> Result<usize, usize> {
        let h = key.hash();
        let tag = h2(h);
        let mask = self.mask();
        let mut at = h as usize & mask;
        loop {
            self.tick();
            let c = self.ctrl[at];
            if c == EMPTY {
                return Err(at);
            }
            if c == tag {
                let idx = self.indices.at(at);
                if self.entries[idx].0 == *key {
                    return Ok(at);
                }
            }
            at = (at + 1) & mask;
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        if self.entries.is_empty() {
            return None;
        }
        let at = self.find(key).ok()?;
        Some(&self.entries[self.indices.at(at)].1)
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        if self.entries.is_empty() {
            return None;
        }
        let at = self.find(key).ok()?;
        let idx = self.indices.at(at);
        Some(&mut self.entries[idx].1)
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        // 75% load factor (`(len + 1) / cap > 3 / 4`).
        if self.entries.len() >= self.ctrl.len() / 4 * 3 {
            self.grow();
        }
        match self.find(&key) {
            Ok(at) => {
                let idx = self.indices.at(at);
                Some(core::mem::replace(&mut self.entries[idx].1, value))
            }
            Err(at) => {
                let tag = h2(key.hash());
                self.indices.set(at, self.entries.len());
                self.entries.push((key, value));
                self.ctrl[at] = tag;
                None
            }
        }
    }

    fn grow(&mut self) {
        let size = (self.ctrl.len() * 2).max(16);
        let target_entries = size / 4 * 3;
        if self.entries.capacity() < target_entries {
            self.entries.reserve(target_entries - self.entries.len());
        }
        let mut ctrl = Vec::from_elem_in(EMPTY, size, self.alloc.clone());
        let mut indices = match &self.indices {
            TableIndices::U32(_) => TableIndices::U32(Vec::from_elem_in(0, size, self.alloc.clone())),
            TableIndices::Usize(_) => TableIndices::Usize(Vec::from_elem_in(0, size, self.alloc.clone())),
        };
        let mask = size - 1;
        // Re-index existing entries in place without moving any `(K, V)` values.
        for (idx, (key, _)) in self.entries.iter().enumerate() {
            let h = key.hash();
            let mut at = h as usize & mask;
            loop {
                self.tick();
                if ctrl[at] == EMPTY {
                    ctrl[at] = h2(h);
                    indices.set(at, idx);
                    break;
                }
                at = (at + 1) & mask;
            }
        }
        // Commit both arrays before dropping either old allocator.
        let _old_ctrl = core::mem::replace(&mut self.ctrl, ctrl);
        let _old_indices = core::mem::replace(&mut self.indices, indices);
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        if self.entries.is_empty() {
            return None;
        }
        let at = self.find(key).ok()?;
        let removed_idx = self.indices.at(at);
        let last = self.entries.len() - 1;
        let moved = if removed_idx == last {
            None
        } else {
            // Refuse removal before mutation if a key changed its hash.
            match self.find(&self.entries[last].0) {
                Ok(bucket) if self.indices.at(bucket) == last => Some(bucket),
                Ok(_) | Err(_) => panic!("table invariant violated: last entry has no matching bucket"),
            }
        };
        // Backward shift over the compact ctrl/index arrays: each later bucket of the run moves
        // into the hole unless its home lies after the hole (cyclically), keeping probe chains
        // unbroken with no tombstones and without moving `(K, V)` payloads.
        let mask = self.mask();
        self.shifts.clear();
        let mut hole = at;
        let mut next = (at + 1) & mask;
        loop {
            self.tick();
            let c = self.ctrl[next];
            if c == EMPTY {
                break;
            }
            let idx = self.indices.at(next);
            let home = self.entries[idx].0.hash() as usize & mask;
            if (next.wrapping_sub(home) & mask) >= (next.wrapping_sub(hole) & mask) {
                self.shifts.push(next);
                hole = next;
            }
            next = (next + 1) & mask;
        }
        // All callbacks and allocations are complete. Patch the swap target first
        // so a shifted bucket carries its new dense index along with it.
        if let Some(bucket) = moved {
            self.indices.copy_bucket(at, bucket);
        }
        hole = at;
        for &next in self.shifts.iter() {
            self.ctrl[hole] = self.ctrl[next];
            self.indices.copy_bucket(next, hole);
            hole = next;
        }
        self.ctrl[hole] = EMPTY;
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

    /// Every entry, the table left empty.
    pub fn take_all(&mut self) -> <Vec<(K, V), A> as IntoIterator>::IntoIter {
        // Finish fallible allocator clones before detaching any of the arrays.
        let ctrl = Vec::new_in(self.alloc.clone());
        let indices = TableIndices::U32(Vec::new_in(self.alloc.clone()));
        let entries = Vec::new_in(self.alloc.clone());
        let _old_ctrl = core::mem::replace(&mut self.ctrl, ctrl);
        let _old_indices = core::mem::replace(&mut self.indices, indices);
        core::mem::replace(&mut self.entries, entries).into_iter()
    }
}

/// A set over [`Table`].
pub struct Set<K, A: Allocator + Clone>(Table<K, (), A>);

impl<K: Hashed, A: Allocator + Clone> Set<K, A> {
    pub fn new_in(alloc: A) -> Set<K, A> {
        Set(Table::new_in(alloc))
    }

    /// Whether `key` was not in the set.
    pub fn insert(&mut self, key: K) -> bool {
        self.0.insert(key, ()).is_none()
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
    use std::collections::BTreeMap;
    use std::format;

    use blaze_own::Alloc;
    use blaze_sim::{Broke, Config as SimConfig, check};

    use super::Table;
    #[cfg(target_pointer_width = "64")]
    use super::TableIndices;

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn widening_preserves_bucket_indices() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut indices = TableIndices::U32(blaze_own::Vec::from_elem_in(0, 3, alloc));
        let limit = u32::MAX as usize;
        indices.set(0, limit - 1);
        assert!(matches!(&indices, TableIndices::U32(_)));
        indices.set(1, limit);
        assert!(matches!(&indices, TableIndices::Usize(_)));
        indices.set(2, limit + 1);
        assert_eq!(indices.at(0), limit - 1);
        assert_eq!(indices.at(1), limit);
        assert_eq!(indices.at(2), limit + 1);
        indices.copy_bucket(2, 0);
        assert_eq!(indices.at(0), limit + 1);
    }

    /// A model check against `BTreeMap`: any sequence of inserts and removes over a small key
    /// space (so chains collide and wrap) leaves the same map.
    #[test]
    fn the_table_is_a_map() {
        check(SimConfig::cases(500), |tape| {
            let mut table: Table<u32, u32, Alloc<'static>> = Table::new_in(blaze_own::testing::heap().alloc());
            let mut model = BTreeMap::new();
            for step in 0..tape.index(400, "steps") as u32 {
                let key = tape.index(64, "key") as u32;
                match tape.one_in(3, "remove") {
                    true => {
                        if table.remove(&key) != model.remove(&key) {
                            return Err(Broke::Oracle(format!("remove {key} differs")));
                        }
                    }
                    false => {
                        if table.insert(key, step) != model.insert(key, step) {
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
    fn compact_table_respects_75_percent_load_and_take_all() {
        let mut table: Table<u64, u64, Alloc<'static>> = Table::new_in(blaze_own::testing::heap().alloc());
        // 12 entries fit in a 16-bucket table at 75% load factor without growing to 32.
        for i in 0..12u64 {
            assert_eq!(table.insert(i, i * 10), None);
        }
        assert_eq!(table.ctrl.len(), 16, "12 entries fit at 75% load factor");
        assert_eq!(table.len(), 12);
        // 13th entry grows to 32.
        assert_eq!(table.insert(12, 120), None);
        assert_eq!(table.ctrl.len(), 32);
        for i in 0..13u64 {
            assert_eq!(table.get(&i), Some(&(i * 10)));
        }
        let mut drained: std::vec::Vec<(u64, u64)> = table.take_all().collect();
        drained.sort_unstable();
        assert_eq!(drained.len(), 13);
        assert!(table.is_empty());
        assert_eq!(table.get(&0), None);
    }
}
