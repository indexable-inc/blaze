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
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, Vec};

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

    fn set(&mut self, bucket: usize, entry: usize) -> Option<()> using alloc: Alloc<'_> {
        match self {
            Self::U32(indices) => {
                if let Ok(compact) = u32::try_from(entry) {
                    if compact != u32::MAX {
                        *indices.get_mut(bucket)? = compact;
                        return Some(());
                    }
                }
                // Widen before publishing the new control byte.
                let mut wide = LinearGuard::new(CapVec::with_capacity(indices.len()), |v: CapVec<usize>| v.drop_with(alloc));
                for &index in indices.iter() {
                    let Ok(index) = usize::try_from(index) else { return None };
                    wide.push(index);
                }
                *wide.get_mut(bucket)? = entry;
                replace_linear(self, Self::Usize(LinearGuard::dismiss(wide))).drop_with(alloc);
            }
            Self::Usize(indices) => *indices.get_mut(bucket)? = entry,
        }
        Some(())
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
    /// These entries become the public `take_all` iterator without copying.
    entries: Vec<(K, V), A>,
    ops: Cell<u64>,
}

impl<K: Hashed, V, A: Allocator + Clone> Table<K, V, A> {
    pub fn new_in(alloc: A) -> Table<K, V, A> {
        Table {
            entries: Vec::new_in(alloc.clone()),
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

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        // 75% load factor (`(len + 1) / cap > 3 / 4`).
        if self.entries.len() >= self.buckets.ctrl.len() / 4 * 3 {
            self.grow()?;
        }
        match self.find(&key)? {
            Probe::Found { entry, .. } => Some(core::mem::replace(&mut self.entries.get_mut(entry)?.1, value)),
            Probe::Empty { bucket, tag } => {
                let erased = Erased::new(&self.buckets.alloc);
                let alloc = erased.handle();
                let slot = self.buckets.ctrl.get_mut(bucket)?;
                with alloc = alloc { self.buckets.indices.set(bucket, self.entries.len()) }?;
                self.entries.push((key, value));
                *slot = tag;
                None
            }
        }
    }

    fn grow(&mut self) -> Option<()> {
        let size = self.buckets.ctrl.len().checked_mul(2)?.max(16);
        let target_entries = size / 4 * 3;
        if self.entries.capacity() < target_entries {
            self.entries.reserve(target_entries.checked_sub(self.entries.len())?);
        }
        let erased = Erased::new(&self.buckets.alloc);
        let alloc = erased.handle();
        let ctrl = with alloc = alloc { CapVec::from_elem(EMPTY, size) };
        let mut ctrl = LinearGuard::new(ctrl, |v: CapVec<u8>| v.drop_with(alloc));
        let indices = with alloc = alloc {
            match &self.buckets.indices {
                TableIndices::U32(_) => TableIndices::U32(CapVec::from_elem(0, size)),
                TableIndices::Usize(_) => TableIndices::Usize(CapVec::from_elem(0, size)),
            }
        };
        let mut indices = LinearGuard::new(indices, |v: TableIndices| v.drop_with(alloc));
        let mask = size - 1;
        // Re-index existing entries in place without moving any `(K, V)` values.
        for (idx, (key, _)) in self.entries.iter().enumerate() {
            let h = key.hash();
            let mut at = home(h, mask);
            let bucket = (0..size).find_map(|_| {
                self.tick();
                let bucket = at;
                at = at.wrapping_add(1) & mask;
                (ctrl.get(bucket) == Some(&EMPTY)).then_some(bucket)
            })?;
            *ctrl.get_mut(bucket)? = h2(h);
            with alloc = alloc { indices.set(bucket, idx) }?;
        }
        // The guards now own the old arrays. Both swaps precede teardown.
        swap_linear(&mut self.buckets.ctrl, &mut *ctrl);
        swap_linear(&mut self.buckets.indices, &mut *indices);
        Some(())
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

    /// Every entry, the table left empty.
    pub fn take_all(&mut self) -> <Vec<(K, V), A> as IntoIterator>::IntoIter {
        // Finish the potentially panicking clone before detaching any array.
        let entries = Vec::new_in(self.buckets.alloc.clone());
        let erased = Erased::new(&self.buckets.alloc);
        let alloc = erased.handle();
        let ctrl = replace_linear(&mut self.buckets.ctrl, CapVec::new());
        let indices = replace_linear(&mut self.buckets.indices, TableIndices::U32(CapVec::new()));
        let old = core::mem::replace(&mut self.entries, entries);
        ctrl.drop_with(alloc);
        indices.drop_with(alloc);
        old.into_iter()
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
    fn widening_preserves_bucket_indices() -> Result<(), core::num::TryFromIntError> {
        use blaze_own::{DropWith, LinearGuard};

        let alloc = blaze_own::testing::heap().alloc();
        let limit = usize::try_from(u32::MAX)?;
        with alloc = alloc {
            let mut indices = LinearGuard::new(
                TableIndices::U32(blaze_own::cap::Vec::from_elem(0, 3)),
                |v: TableIndices| v.drop_with(alloc),
            );
            assert_eq!(indices.set(0, limit - 1), Some(()));
            assert!(matches!(&*indices, TableIndices::U32(_)));
            assert_eq!(indices.set(1, limit), Some(()));
            assert!(matches!(&*indices, TableIndices::Usize(_)));
            assert_eq!(indices.set(2, limit + 1), Some(()));
            assert_eq!(indices.at(0), Some(limit - 1));
            assert_eq!(indices.at(1), Some(limit));
            assert_eq!(indices.at(2), Some(limit + 1));
            assert_eq!(indices.copy_bucket(2, 0), Some(()));
            assert_eq!(indices.at(0), Some(limit + 1));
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
            for step in 0..u32::try_from(tape.index(400, "steps")).expect("under 400 steps") {
                let key = u32::try_from(tape.index(64, "key")).expect("under 64 keys");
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
        assert_eq!(table.buckets.ctrl.len(), 16, "12 entries fit at 75% load factor");
        assert_eq!(table.len(), 12);
        // 13th entry grows to 32.
        assert_eq!(table.insert(12, 120), None);
        assert_eq!(table.buckets.ctrl.len(), 32);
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
