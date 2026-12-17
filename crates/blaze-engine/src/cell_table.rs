//! The cell index shared by a phase's workers. A view borrows it immutably. Insertion,
//! replacement, removal and growth all require an exclusive borrow on the engine thread.

use blaze_own::SharedAlloc;

use crate::engine::{CellId, SVec};

/// Fold whole little-endian words of a subject or selector in wire order.
#[inline(always)]
pub(crate) fn fold_words(mut hash: u64, bytes: &[u8]) -> u64 {
    for word in bytes.chunks(8) {
        let part = u64::from_le_bytes(word.try_into().expect("whole digest word"));
        hash = blaze_hash::fold_part(hash, part);
    }
    hash
}

// Selectors and item keys may share prefixes. Mix all remaining words before
// XORing the first subject word so suffix-only differences reach the bucket.
fn tag(id: &CellId) -> u64 {
    let subject = &id.of.subject.0;
    let hash = fold_words(0, &subject[8..]);
    blaze_hash::digest_word(subject) ^ fold_words(hash, &id.cell.0)
}

// Equal tags, selectors and subject[8..] imply equal subject[0..8] by cancellation.
// Together with the kind this checks every bit of CellId.
fn same_remainder(a: &CellId, b: &CellId) -> bool {
    a.of.kind == b.of.kind && a.cell == b.cell && a.of.subject.0[8..] == b.of.subject.0[8..]
}

#[inline(always)]
fn home(tag: u64, mask: usize) -> usize {
    (tag as usize) & mask
}

#[derive(Clone, Copy)]
struct Slot {
    tag: u64,
    row: usize,
}

impl Slot {
    const EMPTY: Self = Self { tag: 0, row: usize::MAX };
}

/// A dense cell column indexed by linear probing. An allocated slot array has power-of-two
/// length and at least half its slots empty. A slot names exactly one live row. The full
/// digest and value occupy space only for live rows. Iteration uses a separate index in
/// ascending CellId order, shared across a finished working set's traversals.
pub struct CellTable<'a, V> {
    slots: SVec<'a, Slot>,
    rows: SVec<'a, (CellId, V)>,
    order: SVec<'a, usize>,
}

impl<'a, V> CellTable<'a, V> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self { slots: SVec::new_in(alloc), rows: SVec::new_in(alloc), order: SVec::new_in(alloc) }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    // On a populated slot array, find the exact entry or its first empty slot. The empty
    // half bounds the walk even when all the keys have the same tag.
    fn probe<const TAG_ONLY: bool>(&self, id: &CellId, tag: u64) -> Result<(usize, usize), usize> {
        let mask = self.slots.len() - 1;
        let mut at = home(tag, mask);
        loop {
            let slot = self.slots[at];
            if slot.row == usize::MAX {
                return Err(at);
            }
            if slot.tag == tag && (TAG_ONLY || same_remainder(&self.rows[slot.row].0, id)) {
                return Ok((at, slot.row));
            }
            at = (at + 1) & mask;
        }
    }

    pub fn get(&self, id: &CellId) -> Option<&V> {
        self.lookup::<false>(id)
    }

    pub fn get_mut(&mut self, id: &CellId) -> Option<&mut V> {
        if self.is_empty() {
            return None;
        }
        let (_, row) = self.probe::<false>(id, tag(id)).ok()?;
        Some(&mut self.rows[row].1)
    }

    fn lookup<const TAG_ONLY: bool>(&self, id: &CellId) -> Option<&V> {
        if self.is_empty() {
            return None;
        }
        let (_, row) = self.probe::<TAG_ONLY>(id, tag(id)).ok()?;
        Some(&self.rows[row].1)
    }

    pub fn contains_key(&self, id: &CellId) -> bool {
        self.get(id).is_some()
    }

    fn grow(&mut self) {
        // Slot size bounds any allocated length well below usize::MAX / 2.
        let size = (self.slots.len() * 2).max(2);
        let mask = size - 1;
        let mut slots = SVec::from_elem_in(Slot::EMPTY, size, *self.slots.allocator());
        for slot in self.slots.iter().filter(|slot| slot.row != usize::MAX) {
            let mut at = home(slot.tag, mask);
            while slots[at].row != usize::MAX {
                at = (at + 1) & mask;
            }
            slots[at] = *slot;
        }
        self.slots = slots;
    }

    pub fn insert(&mut self, id: CellId, value: V) -> Option<V> {
        let tag = tag(&id);
        if self.slots.is_empty() {
            self.grow();
        }
        let at = loop {
            match self.probe::<false>(&id, tag) {
                Ok((_, row)) => return Some(core::mem::replace(&mut self.rows[row].1, value)),
                Err(_) if self.len() == self.slots.len() / 2 => self.grow(),
                Err(at) => break at,
            }
        };
        let row = self.len();
        // Commit the row and slot together. If growing the optional order index
        // unwinds, its shorter length makes iter rebuild it from the live rows.
        self.rows.push((id, value));
        self.slots[at] = Slot { tag, row };
        // A cold answer is filled by the sorted fold. Keep its order as we append, so
        // encoding it needs no second sort. Unordered writes are sorted together at fold.
        if self.order.len() == row {
            if self.order.last().map_or(true, |&last| self.rows[last].0 < id) {
                self.order.push(row);
            } else {
                self.order.clear();
            }
        }
        None
    }

    pub fn remove(&mut self, id: &CellId) -> Option<V> {
        if self.is_empty() {
            return None;
        }
        let (mut hole, row) = self.probe::<false>(id, tag(id)).ok()?;
        // Resolve both slots before mutation. Backshifting copies the updated
        // row along with its tag even when the last cell crosses the hole.
        let last = self.len() - 1;
        if row != last {
            let moved = &self.rows[last].0;
            let (at, indexed) = self.probe::<false>(moved, tag(moved))
                .expect("CellTable::remove: last live cell has no slot");
            assert_eq!(indexed, last, "CellTable::remove: last cell points to a different row");
            self.slots[at].row = row;
        }
        let mask = self.slots.len() - 1;
        let mut next = (hole + 1) & mask;
        while self.slots[next].row != usize::MAX {
            let slot = self.slots[next];
            let slot_home = home(slot.tag, mask);
            // Shift a slot back if its probe from home crosses the hole, including wraparound.
            if (hole.wrapping_sub(slot_home) & mask) < (next.wrapping_sub(slot_home) & mask) {
                self.slots[hole] = slot;
                hole = next;
            }
            next = (next + 1) & mask;
        }
        self.slots[hole] = Slot::EMPTY;
        self.order.clear();
        Some(self.rows.remove_swap(row).1)
    }

    fn sorted_index(&self) -> SVec<'a, usize> {
        let mut order = SVec::with_capacity_in(self.len(), *self.rows.allocator());
        order.extend(0..self.len());
        order.sort_unstable_by(|&a, &b| self.rows[a].0.cmp(&self.rows[b].0));
        order
    }

    pub(crate) fn finish_order(&mut self) {
        if self.order.len() != self.len() {
            self.order = self.sorted_index();
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&CellId, &V)> + DoubleEndedIterator {
        // Newly assembled answers can also be iterated directly. Their iterator owns the
        // index until it is dropped. Point reads never build an index or take a lock.
        let scratch = (self.order.len() != self.len()).then(|| self.sorted_index());
        (0..self.len()).map(move |at| {
            let row = &self.rows[scratch.as_ref().unwrap_or(&self.order)[at]];
            (&row.0, &row.1)
        })
    }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = &CellId> + DoubleEndedIterator {
        self.iter().map(|(id, _)| id)
    }

    /// Visit every value in storage order without permitting changes to the indexed keys.
    pub(crate) fn values_mut_with_ids(&mut self) -> impl Iterator<Item = (&CellId, &mut V)> {
        self.rows.iter_mut().map(|(id, value)| (&*id, value))
    }
}

impl<'a, V> CellTable<'a, Option<V>> {
    /// Drops `None` tombstones and unwraps `Some` entries into a dense [`CellTable<'a, V>`].
    ///
    /// - **All-`Some` fast path** (`O(n)`, 0 rehashes, 0 `grow()`, 0 re-sort): unwraps `rows` in
    ///   one linear pass and moves `slots` and `order` directly since every row index is unchanged.
    /// - **Tombstone path** (`O(n)`, 1 slot allocation, 0 `grow()`): pre-sizes the power-of-two
    ///   slot array once to `(present * 2).next_power_of_two()` and populates in one pass,
    ///   projecting `order` linearly when already established.
    pub fn into_present(self) -> CellTable<'a, V> {
        let alloc = *self.rows.allocator();
        let old_len = self.rows.len();
        if old_len == 0 {
            return CellTable::new_in(alloc);
        }
        let present = self.rows.iter().filter(|(_, value)| value.is_some()).count();
        if present == 0 {
            return CellTable::new_in(alloc);
        }
        if present == old_len {
            let mut rows = SVec::with_capacity_in(present, alloc);
            for (id, value) in self.rows.into_iter() {
                if let Some(value) = value {
                    rows.push((id, value));
                }
            }
            return CellTable { slots: self.slots, rows, order: self.order };
        }
        let keep_order = self.order.len() == old_len;
        let size = present.saturating_mul(2).next_power_of_two().max(2);
        let mask = size - 1;
        let mut slots = SVec::from_elem_in(Slot::EMPTY, size, alloc);
        let mut rows = SVec::with_capacity_in(present, alloc);
        let mut remap = if keep_order { SVec::from_elem_in(usize::MAX, old_len, alloc) } else { SVec::new_in(alloc) };
        for (old_row, (id, value)) in self.rows.into_iter().enumerate() {
            let Some(value) = value else { continue };
            let new_row = rows.len();
            let t = tag(&id);
            let mut at = home(t, mask);
            while slots.get(at).is_some_and(|slot| slot.row != usize::MAX) {
                at = (at + 1) & mask;
            }
            if let Some(slot) = slots.get_mut(at) {
                *slot = Slot { tag: t, row: new_row };
            }
            rows.push((id, value));
            if let Some(slot) = remap.get_mut(old_row) {
                *slot = new_row;
            }
        }
        let order = if keep_order {
            let mut order = SVec::with_capacity_in(present, alloc);
            for &old_row in self.order.iter() {
                let new_row = remap[old_row];
                if new_row != usize::MAX {
                    order.push(new_row);
                }
            }
            order
        } else {
            SVec::new_in(alloc)
        };
        CellTable { slots, rows, order }
    }
}

impl<V: PartialEq> PartialEq for CellTable<'_, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.rows.iter().all(|(id, value)| other.get(id) == Some(value))
    }
}

impl<V: Eq> Eq for CellTable<'_, V> {}

#[cfg(test)]
#[path = "cell_table_sim.rs"]
mod tests;

#[cfg(test)]
mod into_present_tests {
    use super::*;
    use blaze_drive::cells::Cell;
    use blaze_drive::key::{Kind, Name};
    use blaze_id::ContentId;
    use blaze_sim::{Broke, Config, Tape, check};
    use crate::engine::Gen;
    use crate::sim::{broke_oracle, oracle_msg};

    fn make_key(seed: u64, i: u64) -> CellId {
        let mut subject = [0u8; 32];
        let mut selector = [0u8; 16];
        let mut kind = Kind::CrateScope;
        if i < 6 {
            subject[..8].copy_from_slice(&u64::MAX.to_le_bytes());
            subject[24..32].copy_from_slice(&seed.to_le_bytes());
            match i {
                1 => kind = Kind::Signature,
                2 => selector[15] = 1,
                3 => subject[31] ^= 1,
                4 => {
                    subject[0] ^= 1;
                    selector[0] ^= 1;
                }
                5 => {
                    subject[8] ^= 1;
                    subject[2] ^= 0x80;
                }
                _ => {}
            }
        } else {
            let input = (u128::from(seed) << 64) | u128::from(i);
            let digest = ContentId::of("cell_table into_present test", &input.to_le_bytes());
            subject = digest.0;
            selector[..8].copy_from_slice(&digest.0[..8]);
            selector[8..].copy_from_slice(&i.to_le_bytes());
        }
        CellId { of: Name::new(kind, ContentId(subject)), cell: Cell(selector) }
    }

    fn verify_same(dense: &CellTable<'_, (ContentId, Gen)>, reference: &CellTable<'_, (ContentId, Gen)>, probes: &[CellId]) -> Result<(), Broke> {
        if dense.len() != reference.len() {
            return Err(broke_oracle(format_args!("len mismatch: {} vs {}", dense.len(), reference.len())));
        }
        oracle_msg(dense.is_empty() == reference.is_empty(), "is_empty mismatch")?;
        if !dense.is_empty() && !(dense.slots.len().is_power_of_two() && dense.len() <= dense.slots.len() / 2) {
            return Err(broke_oracle(format_args!("slot invariant broken: len={} slots={}", dense.len(), dense.slots.len())));
        }
        oracle_msg(dense == reference, "table equality failed")?;
        oracle_msg(dense.keys().eq(reference.keys()), "ascending keys() order mismatch")?;
        oracle_msg(dense.iter().eq(reference.iter()), "iter() mismatch")?;
        for id in probes {
            if dense.get(id) != reference.get(id) {
                return Err(broke_oracle(format_args!("get mismatch for {id:?}")));
            }
            let mut other_kind = *id;
            other_kind.of.kind = Kind::Lint;
            oracle_msg(dense.get(&other_kind) == reference.get(&other_kind), "colliding-kind get mismatch")?;
        }
        Ok(())
    }

    #[test]
    fn into_present_all_some_fast_path_moves_slots_and_order_without_rehash() {
        let alloc = blaze_own::testing::heap().shared();
        check(Config::cases(16), |tape: &Tape| -> Result<(), Broke> {
            let seed = tape.next_u64("seed");
            let finish_first = tape.coin("finish order before into_present");
            for size in [0usize, 1, 2, 6, 64, 128, 129, 513] {
                let mut src: CellTable<'_, Option<(ContentId, Gen)>> = CellTable::new_in(alloc);
                let mut reference: CellTable<'_, (ContentId, Gen)> = CellTable::new_in(alloc);
                let mut probes = SVec::with_capacity_in(size + 2, alloc);
                for step in 0..size {
                    let i = step as u64;
                    let id = make_key(seed, i);
                    let val = (ContentId::of("val", &i.to_le_bytes()), Gen(i + 1));
                    src.insert(id, Some(val));
                    reference.insert(id, val);
                    probes.push(id);
                }
                probes.push(make_key(seed, size as u64 + 17));
                if finish_first {
                    src.finish_order();
                }
                let orig_slots_ptr = src.slots.as_ptr();
                let orig_slots_len = src.slots.len();
                let orig_order_ptr = src.order.as_ptr();
                let orig_order_len = src.order.len();

                let dense = src.into_present();
                if size > 0 {
                    oracle_msg(
                        dense.slots.as_ptr() == orig_slots_ptr && dense.slots.len() == orig_slots_len,
                        "all-Some fast path must move slots verbatim without rehashing",
                    )?;
                    if orig_order_len == size {
                        oracle_msg(
                            dense.order.as_ptr() == orig_order_ptr && dense.order.len() == orig_order_len,
                            "all-Some fast path must move order verbatim without re-sorting",
                        )?;
                    }
                }
                verify_same(&dense, &reference, &probes)?;
            }
            Ok(())
        });
    }

    #[test]
    fn into_present_mixed_tombstones_matches_element_insertion() {
        let alloc = blaze_own::testing::heap().shared();
        check(Config::cases(32), |tape: &Tape| -> Result<(), Broke> {
            let seed = tape.next_u64("seed");
            let size = usize::try_from(tape.below(260, "table size")).unwrap_or(0);
            let mode = tape.index(4, "tombstone density");
            let finish_first = tape.coin("finish order before into_present");
            let mut src: CellTable<'_, Option<(ContentId, Gen)>> = CellTable::new_in(alloc);
            let mut reference: CellTable<'_, (ContentId, Gen)> = CellTable::new_in(alloc);
            let mut probes = SVec::with_capacity_in(size + 2, alloc);
            for step in 0..size {
                let i = step as u64;
                let id = make_key(seed, i);
                let present = match mode {
                    0 => false,                  // all None
                    1 => step == size / 2,       // single Some
                    2 => tape.coin("present"),   // ~50% tombstones
                    _ => step != 0,              // single None tombstone
                };
                let entry = present.then(|| (ContentId::of("tomb", &i.to_le_bytes()), Gen(i + 1)));
                src.insert(id, entry);
                if let Some(val) = entry {
                    reference.insert(id, val);
                }
                probes.push(id);
            }
            probes.push(make_key(seed, size as u64 + 99));
            if finish_first {
                src.finish_order();
            }
            let had_order = src.order.len() == src.len();
            let mut dense = src.into_present();
            if had_order {
                oracle_msg(
                    dense.order.len() == dense.len(),
                    "tombstone path should preserve order index without re-sort",
                )?;
            }
            verify_same(&dense, &reference, &probes)?;
            // Verify subsequent mutations work cleanly on the compacted slot array.
            for &id in probes.iter().step_by(5) {
                oracle_msg(dense.remove(&id) == reference.remove(&id), "post-compact remove mismatch")?;
            }
            verify_same(&dense, &reference, &probes)?;
            Ok(())
        });
    }
}
