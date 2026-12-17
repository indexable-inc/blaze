//! The cell index shared by a phase's workers. A view borrows it immutably. Insertion,
//! replacement, removal and growth all require an exclusive borrow on the engine thread.

use blaze_own::{AllocFailure, LinearGuard, SharedAlloc, brand::replace_linear, cap::Vec};

use crate::engine::CellId;
use crate::last::{guard_column, guarded_column};

/// Fold whole little-endian words of a subject or selector in wire order.
#[inline(always)]
pub(crate) fn fold_words(mut hash: u64, bytes: &[u8]) -> u64 {
    let mut rest = bytes;
    while let [a, b, c, d, e, f, g, h, tail @ ..] = rest {
        let part = u64::from_le_bytes([*a, *b, *c, *d, *e, *f, *g, *h]);
        hash = blaze_hash::fold_part(hash, part);
        rest = tail;
    }
    // Fixed-width IDs always end on a word boundary. Zero-extend a partial
    // final word for arbitrary byte slices.
    if !rest.is_empty() {
        let mut tail = [0; 8];
        for (dst, &src) in tail.iter_mut().zip(rest) {
            *dst = src;
        }
        hash = blaze_hash::fold_part(hash, u64::from_le_bytes(tail));
    }
    hash
}

// Selectors and item keys may share prefixes. Mix all remaining words before
// XORing the first subject word so suffix-only differences reach the bucket.
fn tag(id: &CellId) -> u64 {
    let subject = &id.of.subject.0;
    let [_, _, _, _, _, _, _, _, suffix @ ..] = subject;
    let hash = fold_words(0, suffix);
    blaze_hash::digest_word(subject) ^ fold_words(hash, &id.cell.0)
}

// Equal tags, selectors and subject[8..] imply equal subject[0..8] by cancellation.
// Together with the kind this checks every bit of CellId.
fn same_remainder(a: &CellId, b: &CellId) -> bool {
    a.of.kind == b.of.kind && a.cell == b.cell && a.of.subject.0.get(8..) == b.of.subject.0.get(8..)
}

#[inline(always)]
fn home(tag: u64, mask: usize) -> usize {
    let mut low = [0; core::mem::size_of::<usize>()];
    for (dst, src) in low.iter_mut().zip(tag.to_le_bytes()) {
        *dst = src;
    }
    usize::from_le_bytes(low) & mask
}

#[derive(Clone, Copy)]
struct Slot {
    tag: u64,
    row: usize,
}

impl Slot {
    const EMPTY: Self = Self { tag: 0, row: usize::MAX };
}

// Both rebuild paths allocate at least twice as many slots as live rows.
fn place(slots: &mut [Slot], entry: Slot) {
    let mask = slots.len().saturating_sub(1);
    let mut at = home(entry.tag, mask);
    while let Some(slot) = slots.get_mut(at) {
        if slot.row == usize::MAX {
            *slot = entry;
            return;
        }
        at = at.wrapping_add(1) & mask;
    }
}

/// A dense cell column indexed by linear probing. An allocated slot array has power-of-two
/// length and at least half its slots empty. A slot names exactly one live row. The full
/// digest and value occupy space only for live rows. Iteration uses a separate index in
/// ascending CellId order, shared across a finished working set's traversals.
pub struct CellTable<'a, V> {
    alloc: SharedAlloc<'a>,
    slots: Vec<Slot>,
    rows: Vec<(CellId, V)>,
    order: Vec<usize>,
}

impl<V> Drop for CellTable<'_, V> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.order.clear_and_free();
            self.slots.clear_and_free();
            self.rows.clear_and_free();
        }
    }
}

impl<'a, V> CellTable<'a, V> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self { alloc, slots: Vec::new(), rows: Vec::new(), order: Vec::new() }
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
        let mask = self.slots.len().saturating_sub(1);
        let mut at = home(tag, mask);
        while let Some(slot) = self.slots.get(at) {
            if slot.row == usize::MAX {
                return Err(at);
            }
            if slot.tag == tag
                && (TAG_ONLY || self.rows.get(slot.row).map_or(false, |row| same_remainder(&row.0, id)))
            {
                return Ok((at, slot.row));
            }
            at = at.wrapping_add(1) & mask;
        }
        Err(at)
    }

    pub fn get(&self, id: &CellId) -> Option<&V> {
        self.lookup::<false>(id)
    }

    pub fn get_mut(&mut self, id: &CellId) -> Option<&mut V> {
        if self.is_empty() {
            return None;
        }
        let (_, row) = self.probe::<false>(id, tag(id)).ok()?;
        Some(&mut self.rows.get_mut(row)?.1)
    }

    fn lookup<const TAG_ONLY: bool>(&self, id: &CellId) -> Option<&V> {
        if self.is_empty() {
            return None;
        }
        let (_, row) = self.probe::<TAG_ONLY>(id, tag(id)).ok()?;
        Some(&self.rows.get(row)?.1)
    }

    pub fn contains_key(&self, id: &CellId) -> bool {
        self.get(id).is_some()
    }

    fn replace_slots(&mut self, slots: Vec<Slot>) {
        let cap = self.alloc.local();
        let mut slots = guard_column(slots, cap);
        for slot in self.slots.iter().filter(|slot| slot.row != usize::MAX) {
            place(&mut slots, *slot);
        }
        with alloc = cap { replace_linear(&mut self.slots, LinearGuard::dismiss(slots)).free() };
    }

    fn next_size(&self) -> usize {
        self.slots.len().saturating_mul(2).max(2)
    }

    /// Preflight all growing columns before publishing the row. A replacement
    /// never needs space, even at the half-full boundary.
    pub(crate) fn try_insert(&mut self, id: CellId, value: V) -> Result<Option<V>, AllocFailure> {
        let row = self.len();
        let grow = row == self.slots.len() / 2;
        if grow || self.rows.capacity() == row || self.order.capacity() == row {
            if let Some(old) = self.get_mut(&id) {
                return Ok(Some(core::mem::replace(old, value)));
            }
            with alloc = self.alloc.local() {
                self.rows.try_reserve(1)?;
                if self.order.len() == row {
                    self.order.try_reserve(1)?;
                }
                if grow {
                    let slots = Vec::try_from_elem(Slot::EMPTY, self.next_size())?;
                    self.replace_slots(slots);
                }
            }
        }
        Ok(self.insert(id, value))
    }

    pub fn insert(&mut self, id: CellId, value: V) -> Option<V> {
        let tag = tag(&id);
        let at = loop {
            match self.probe::<false>(&id, tag) {
                Ok((_, row)) => return Some(core::mem::replace(&mut self.rows.get_mut(row)?.1, value)),
                Err(_) if self.len() == self.slots.len() / 2 => {
                    let slots = with alloc = self.alloc.local() { Vec::from_elem(Slot::EMPTY, self.next_size()) };
                    self.replace_slots(slots);
                }
                Err(at) => break at,
            }
        };
        let row = self.len();
        let ordered = self.order.len() == row
            && self.order.last().map_or(true, |&last| self.rows.get(last).map_or(false, |prev| prev.0 < id));
        let slot = self.slots.get_mut(at)?;
        with alloc = self.alloc.local() {
            if ordered {
                self.order.reserve(1);
            }
            self.rows.push((id, value));
        }
        *slot = Slot { tag, row };
        // A cold answer is filled by the sorted fold. Keep its order as we append, so
        // encoding it needs no second sort. Unordered writes are sorted together at fold.
        if ordered {
            with alloc = self.alloc.local() { self.order.push(row) };
        } else {
            self.order.clear();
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
        let last = self.len().checked_sub(1)?;
        if row != last {
            let moved = &self.rows.last()?.0;
            let (at, indexed) = self.probe::<false>(moved, tag(moved)).ok()?;
            if indexed != last {
                return None;
            }
            self.slots.get_mut(at)?.row = row;
        }
        let mask = self.slots.len().checked_sub(1)?;
        let mut next = hole.wrapping_add(1) & mask;
        loop {
            let slot = *self.slots.get(next)?;
            if slot.row == usize::MAX {
                break;
            }
            let slot_home = home(slot.tag, mask);
            // Shift a slot back if its probe from home crosses the hole, including wraparound.
            if (hole.wrapping_sub(slot_home) & mask) < (next.wrapping_sub(slot_home) & mask) {
                *self.slots.get_mut(hole)? = slot;
                hole = next;
            }
            next = next.wrapping_add(1) & mask;
        }
        *self.slots.get_mut(hole)? = Slot::EMPTY;
        self.order.clear();
        Some(self.rows.remove_swap(row).1)
    }

    fn sorted_index(&self) -> Vec<usize> {
        let cap = self.alloc.local();
        let mut order = guarded_column(self.len(), cap);
        with alloc = cap { order.extend_from_iter(0..self.len()) };
        order.sort_unstable_by_key(|&at| self.rows.get(at).map(|row| &row.0));
        LinearGuard::dismiss(order)
    }

    pub(crate) fn finish_order(&mut self) {
        if self.order.len() != self.len() {
            let order = self.sorted_index();
            with alloc = self.alloc.local() { replace_linear(&mut self.order, order).free() };
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&CellId, &V)> + DoubleEndedIterator {
        // Newly assembled answers can also be iterated directly. Their iterator owns the
        // index until it is dropped. Point reads never build an index or take a lock.
        let scratch = (self.order.len() != self.len()).then(|| self.sorted_index());
        OrderedRows { table: self, scratch, remaining: 0..self.len() }
    }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = &CellId> + DoubleEndedIterator {
        self.iter().map(|(id, _)| id)
    }

    /// Visit every value in storage order without permitting changes to the indexed keys.
    pub(crate) fn values_mut_with_ids(&mut self) -> impl Iterator<Item = (&CellId, &mut V)> {
        self.rows.iter_mut().map(|(id, value)| (&*id, value))
    }
}

// Both indexes are permutations of 0..rows.len(). Borrowing the table
// prevents mutation while either end of the range is being consumed.
struct OrderedRows<'t, 'a, V> {
    table: &'t CellTable<'a, V>,
    scratch: Option<Vec<usize>>,
    remaining: core::ops::Range<usize>,
}

impl<V> Drop for OrderedRows<'_, '_, V> {
    fn drop(&mut self) {
        if let Some(order) = self.scratch.as_mut() {
            with alloc = self.table.alloc.local() { order.clear_and_free() };
        }
    }
}

impl<'t, 'a, V> OrderedRows<'t, 'a, V> {
    fn entry(&self, at: usize) -> Option<(&'t CellId, &'t V)> {
        let order = self.scratch.as_ref().unwrap_or(&self.table.order);
        let (id, value) = self.table.rows.get(*order.get(at)?)?;
        Some((id, value))
    }
}

impl<'t, 'a, V> Iterator for OrderedRows<'t, 'a, V> {
    type Item = (&'t CellId, &'t V);

    fn next(&mut self) -> Option<Self::Item> {
        let at = self.remaining.next()?;
        self.entry(at)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.remaining.size_hint()
    }
}

impl<V> DoubleEndedIterator for OrderedRows<'_, '_, V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        let at = self.remaining.next_back()?;
        self.entry(at)
    }
}

impl<V> ExactSizeIterator for OrderedRows<'_, '_, V> {}

impl<'a, V> CellTable<'a, Option<V>> {
    /// Drops `None` tombstones and unwraps `Some` entries into a dense [`CellTable<'a, V>`].
    ///
    /// - **All-`Some` fast path** (`O(n)`, 0 rehashes, 0 `grow()`, 0 re-sort): unwraps `rows` in
    ///   one linear pass and moves `slots` and `order` directly since every row index is unchanged.
    /// - **Tombstone path** (`O(n)`, 1 slot allocation, 0 `grow()`): pre-sizes the power-of-two
    ///   slot array once to `(present * 2).next_power_of_two()` and populates in one pass,
    ///   projecting `order` linearly when already established.
    pub fn into_present(mut self) -> Result<CellTable<'a, V>, AllocFailure> {
        let mut dense = CellTable::new_in(self.alloc);
        let old_len = self.rows.len();
        let present = self.rows.iter().filter(|(_, value)| value.is_some()).count();
        if present == 0 {
            return Ok(dense);
        }
        let cap = self.alloc.local();
        with alloc = cap { dense.rows.try_reserve_exact(present)?; }
        if present == old_len {
            for (id, value) in self.rows.iter_mut() {
                if let Some(value) = value.take() {
                    with alloc = cap { dense.rows.push((*id, value)) };
                }
            }
            blaze_own::brand::swap_linear(&mut dense.slots, &mut self.slots);
            blaze_own::brand::swap_linear(&mut dense.order, &mut self.order);
            return Ok(dense);
        }
        let keep_order = self.order.len() == old_len;
        // Shrink from the existing power of two, keeping at least half the slots empty.
        let mut size = self.slots.len();
        while present <= size / 4 {
            size /= 2;
        }
        let mut remap = guard_column(Vec::new(), cap);
        with alloc = cap {
            dense.slots.try_resize(size, Slot::EMPTY)?;
            if keep_order {
                remap.try_resize(old_len, usize::MAX)?;
                dense.order.try_reserve_exact(present)?;
            }
        }
        for (old_row, (id, value)) in self.rows.iter_mut().enumerate() {
            let Some(value) = value.take() else { continue };
            let new_row = dense.rows.len();
            place(&mut dense.slots, Slot { tag: tag(id), row: new_row });
            with alloc = cap { dense.rows.push((*id, value)) };
            if let Some(slot) = remap.get_mut(old_row) {
                *slot = new_row;
            }
        }
        if keep_order {
            for &old_row in self.order.iter() {
                if let Some(&new_row) = remap.get(old_row).filter(|&&row| row != usize::MAX) {
                    with alloc = cap { dense.order.push(new_row) };
                }
            }
        }
        Ok(dense)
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
    use super::{CellId, CellTable, guarded_column};
    use crate::test_support::Require;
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
                let mut probes = guarded_column(size + 2, alloc.local());
                let count = u64::try_from(size).require("simulation size fits u64");
                for i in 0..count {
                    let id = make_key(seed, i);
                    let val = (ContentId::of("val", &i.to_le_bytes()), Gen(i + 1));
                    src.insert(id, Some(val));
                    reference.insert(id, val);
                    with alloc = alloc.local() { probes.push(id) };
                }
                with alloc = alloc.local() { probes.push(make_key(seed, count + 17)) };
                if finish_first {
                    src.finish_order();
                }
                let orig_slots_ptr = src.slots.as_ptr();
                let orig_slots_len = src.slots.len();
                let orig_order_ptr = src.order.as_ptr();
                let orig_order_len = src.order.len();

                let dense = src.into_present().require("compact all present cells");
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
            let size = tape.index(260, "table size");
            let count = u64::try_from(size).require("simulation size fits u64");
            let mode = tape.index(4, "tombstone density");
            let finish_first = tape.coin("finish order before into_present");
            let mut src: CellTable<'_, Option<(ContentId, Gen)>> = CellTable::new_in(alloc);
            let mut reference: CellTable<'_, (ContentId, Gen)> = CellTable::new_in(alloc);
            let mut probes = guarded_column(size + 2, alloc.local());
            for i in 0..count {
                let id = make_key(seed, i);
                let present = match mode {
                    0 => false,                  // all None
                    1 => i == count / 2,         // single Some
                    2 => tape.coin("present"),   // ~50% tombstones
                    _ => i != 0,                 // single None tombstone
                };
                let entry = present.then(|| (ContentId::of("tomb", &i.to_le_bytes()), Gen(i + 1)));
                src.insert(id, entry);
                if let Some(val) = entry {
                    reference.insert(id, val);
                }
                with alloc = alloc.local() { probes.push(id) };
            }
            with alloc = alloc.local() { probes.push(make_key(seed, count + 99)) };
            if finish_first {
                src.finish_order();
            }
            let had_order = src.order.len() == src.len();
            let mut dense = src.into_present().require("compact cells with tombstones");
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
