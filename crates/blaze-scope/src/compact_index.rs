//! A minimal perfect hash over the names of a finished scope. The hash places members
//! exactly once. For nonmembers the fingerprints are a filter, not proof of membership.
//! Use `lookup_exact` when the caller can check the original name.

#![blaze::sans_io]

use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Int};

use crate::GuardedVec;

/// No entry in the packed body table.
pub const BODYLESS: u32 = u32::MAX;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemIndexRow {
    pub kind_vis_flags: u32,
    pub head_off: u32,
    pub body_off: u32,
}

const _: () = assert!(core::mem::size_of::<ItemIndexRow>() == 12);

impl ItemIndexRow {
    pub const fn pack(kind: u8, visibility: u8, edition: u8, flags: u8) -> u32 {
        u32::from_le_bytes([kind, visibility, edition, flags])
    }

    pub const fn kind(self) -> u8 {
        self.kind_vis_flags.to_le_bytes()[0]
    }

    pub const fn visibility(self) -> u8 {
        self.kind_vis_flags.to_le_bytes()[1]
    }

    pub const fn edition(self) -> u8 {
        self.kind_vis_flags.to_le_bytes()[2]
    }

    pub const fn flags(self) -> u8 {
        self.kind_vis_flags.to_le_bytes()[3]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactSymbolEntry {
    pub parent_mod: u32,
    pub name_sym: u32,
    pub ns: u8,
    pub item_id: u32,
    pub row: ItemIndexRow,
}

impl CompactSymbolEntry {
    fn key(&self) -> (u32, u32, u8) {
        (self.parent_mod, self.name_sym, self.ns)
    }
}

/// SplitMix64 finalizer. Mix the namespace before folding in the other 64 bits.
#[inline]
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
fn hash(parent: u32, name: u32, ns: u8, seed: u64) -> u64 {
    let pair = (u64::from(parent) << 32) | u64::from(name);
    mix(pair ^ mix(seed ^ u64::from(ns)))
}

#[inline]
fn range(h: u64, n: u32) -> u32 {
    // h < 2^64, so the high half is strictly below n for nonzero n.
    let bytes = (u128::from(h) * u128::from(n)).to_le_bytes();
    u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]])
}

#[inline]
fn slot(h: u64, pilot: u32, n: u32) -> usize {
    let salt = (u64::from(pilot) + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    idx(range(mix(h ^ salt), n))
}

// A byte usually suffices. Near full occupancy even a singleton can need thousands
// of trials. Escape to a local seed instead of repeatedly discarding the whole table.
// One prefix count per 64 buckets bounds the work to find an escaped seed.
const ESCAPE: u8 = 255;
const GROUP_BITS: u32 = 6;
const GROUP: usize = 1 << GROUP_BITS;

/// A compact table cannot represent these inputs within its slot and byte budgets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexError {
    TooManyEntries,
    ConflictingRows { item_id: u32 },
    PlacementExhausted,
}

#[derive(Debug)]
pub struct CompactSymbolIndex<'a> {
    refusal: Option<IndexError>,
    seed: u64,
    pilots: GuardedVec<'a, u8>,
    prefixes: GuardedVec<'a, u32>,
    seeds: GuardedVec<'a, u32>,
    fp8: GuardedVec<'a, u8>,
    verify16: GuardedVec<'a, u16>,
    item_ids: GuardedVec<'a, u32>,
    rows: GuardedVec<'a, ItemIndexRow>,
    dense_base: Option<u32>,
}

#[derive(Clone, Copy)]
struct Member {
    hash: u64,
    entry: u32,
    bucket: u32,
}

#[derive(Clone, Copy)]
struct Bucket {
    start: u32,
    len: u32,
}

const FREE: u32 = u32::MAX;

/// Try one seed. A tentative slot stores its member index, so collisions within a
/// bucket and collisions with earlier buckets take the same path. Undo only this
/// trial's writes. Scratch storage is reused across all trials and seeds.
fn place(
    members: &mut [Member],
    buckets: &mut GuardedVec<'_, Bucket>,
    pilots: &mut [u32],
    owners: &mut [u32],
) -> Option<()> {
    let n = u32::try_from(owners.len()).ok()?;
    owners.fill(FREE);
    pilots.fill(0);
    buckets.clear();
    members.sort_unstable_by_key(|m| (m.bucket, m.hash));
    let mut start = 0;
    while let Some(first) = members.get(start) {
        let mut end = start + 1;
        let mut previous = first.hash;
        while let Some(next) = members.get(end) {
            if next.bucket != first.bucket {
                break;
            }
            // Distinct keys with identical hashes collide for every displacement.
            if next.hash == previous {
                return None;
            }
            previous = next.hash;
            end += 1;
        }
        buckets.push(Bucket { start: u32::try_from(start).ok()?, len: u32::try_from(end - start).ok()? });
        start = end;
    }
    buckets.sort_unstable_by_key(|b| (core::cmp::Reverse(b.len), b.start));

    let mut free = 0;
    for bucket in buckets.iter() {
        let start = idx(bucket.start);
        let group = members.get(start..start.checked_add(idx(bucket.len))?)?;
        let first = group.first()?;
        let pilot = pilots.get_mut(idx(first.bucket))?;
        // A singleton can use the first remaining slot directly after the byte trials.
        // Larger buckets try further deterministic seeds, then rebuild with a new hash.
        let limit = if group.len() == 1 { 256 } else { 1 << 16 };
        let mut placed = false;
        for trial in 0..limit {
            let mut taken = 0;
            for m in group {
                let at = slot(m.hash, trial, n);
                let owner = owners.get_mut(at)?;
                if *owner != FREE {
                    break;
                }
                *owner = m.entry;
                taken += 1;
            }
            if taken == group.len() {
                *pilot = trial;
                placed = true;
                break;
            }
            for m in group.iter().take(taken) {
                *owners.get_mut(slot(m.hash, trial, n))? = FREE;
            }
        }
        if !placed {
            if group.len() != 1 {
                return None;
            }
            while *owners.get(free)? != FREE {
                free += 1;
            }
            *owners.get_mut(free)? = first.entry;
            *pilot = DIRECT | u32::try_from(free).ok()?;
        }
    }
    Some(())
}

// The high bit distinguishes a singleton's literal slot from a displacement.
const DIRECT: u32 = 1 << 31;

impl<'a> CompactSymbolIndex<'a> {
    /// First occurrence of a name wins. Aliases of an item must agree on its row.
    /// Keep scratch separate from the finished columns when using a bump allocator.
    ///
    /// A refused index answers no queries. Check [`Self::refusal`] or use
    /// [`Self::try_build`] to distinguish it from a valid empty table.
    pub fn build(entries: &[CompactSymbolEntry], scratch: Alloc<'_>, out: Alloc<'a>) -> Self {
        match Self::try_build(entries, scratch, out) {
            Ok(index) => index,
            Err(error) => Self {
                refusal: Some(error),
                seed: 0,
                pilots: GuardedVec::new_in(out),
                prefixes: GuardedVec::new_in(out),
                seeds: GuardedVec::new_in(out),
                fp8: GuardedVec::new_in(out),
                verify16: GuardedVec::new_in(out),
                item_ids: GuardedVec::new_in(out),
                rows: GuardedVec::new_in(out),
                dense_base: None,
            },
        }
    }

    pub fn refusal(&self) -> Option<IndexError> {
        self.refusal
    }

    pub fn try_build(entries: &[CompactSymbolEntry], scratch: Alloc<'_>, out: Alloc<'a>) -> Result<Self, IndexError> {
        if entries.len() > idx(DIRECT) {
            return Err(IndexError::TooManyEntries);
        }
        let mut order = GuardedVec::with_capacity_in(entries.len(), scratch);
        let len = u32::try_from(entries.len()).map_err(|_| IndexError::TooManyEntries)?;
        let entry_at = |i: u32| entries.get(idx(i));
        order.extend(0..len);
        order.sort_unstable_by_key(|&i| (entry_at(i).map(CompactSymbolEntry::key), i));
        order.dedup_by_key(|i| entry_at(*i).map(CompactSymbolEntry::key));
        order.sort_unstable_by_key(|&i| (entry_at(i).map(|e| e.item_id), i));
        let n = order.len();
        let dense_base = order.first().and_then(|&i| entry_at(i)).map(|e| e.item_id).filter(|&base| {
            (0u32..).zip(order.iter()).all(|(j, &i)| entry_at(i).and_then(|e| e.item_id.checked_sub(base)) == Some(j))
        });
        for (&left, &right) in order.iter().zip(order.iter().skip(1)) {
            let a = entry_at(left).ok_or(IndexError::PlacementExhausted)?;
            let b = entry_at(right).ok_or(IndexError::PlacementExhausted)?;
            if a.item_id == b.item_id && a.row != b.row {
                return Err(IndexError::ConflictingRows { item_id: a.item_id });
            }
        }

        let bucket_count = u32::try_from((n.widen_to::<u64>() * 5 + 15) / 16).map_err(|_| IndexError::TooManyEntries)?;
        let count = idx(bucket_count);
        let mut members = GuardedVec::with_capacity_in(n, scratch);
        let mut buckets = GuardedVec::with_capacity_in(count, scratch);
        let mut pilots = GuardedVec::with_capacity_in(count, scratch);
        pilots.resize(count, 0);
        let mut owners = GuardedVec::with_capacity_in(n, scratch);
        owners.resize(n, FREE);
        let mut seed = 0;
        let (escapes, groups) = loop {
            members.clear();
            for &entry in order.iter() {
                let e = entry_at(entry).ok_or(IndexError::PlacementExhausted)?;
                let h = hash(e.parent_mod, e.name_sym, e.ns, seed);
                members.push(Member { hash: h, entry, bucket: range(h, bucket_count) });
            }
            if place(&mut members, &mut buckets, &mut pilots, &mut owners).is_some() {
                let escapes = pilots.iter().filter(|&&p| p >= u32::from(ESCAPE)).count();
                let groups = if escapes == 0 { 0 } else { pilots.chunks(GROUP).len() };
                // The mandatory columns consume 19 bytes per key. Only commit
                // to the output arena once the remaining byte covers all pilots.
                if escapes + groups <= (n - count) / 4 {
                    break (escapes, groups);
                }
            }
            seed += 1;
            if seed == 64 {
                return Err(IndexError::PlacementExhausted);
            }
        };
        let mut index = Self {
            refusal: None,
            seed,
            pilots: GuardedVec::with_capacity_in(count, out),
            prefixes: GuardedVec::with_capacity_in(groups, out),
            seeds: GuardedVec::with_capacity_in(escapes, out),
            fp8: GuardedVec::with_capacity_in(n, out),
            verify16: GuardedVec::with_capacity_in(n, out),
            item_ids: GuardedVec::with_capacity_in(n, out),
            rows: GuardedVec::with_capacity_in(n, out),
            dense_base,
        };
        for (i, &p) in pilots.iter().enumerate() {
            if escapes != 0 && i % GROUP == 0 {
                index.prefixes.push(u32::try_from(index.seeds.len()).map_err(|_| IndexError::TooManyEntries)?);
            }
            if p >= u32::from(ESCAPE) {
                index.pilots.push(ESCAPE);
                index.seeds.push(p);
            } else {
                index.pilots.push(u8::try_from(p).map_err(|_| IndexError::PlacementExhausted)?);
            }
        }
        for &i in owners.iter() {
            let e = entry_at(i).ok_or(IndexError::PlacementExhausted)?;
            let h = hash(e.parent_mod, e.name_sym, e.ns, seed);
            let bytes = h.to_le_bytes();
            index.fp8.push(bytes[0]);
            index.verify16.push(u16::from_le_bytes([bytes[1], bytes[2]]));
            index.item_ids.push(e.item_id);
        }
        let row_order = if dense_base.is_some() { &order } else { &owners };
        for &i in row_order.iter() {
            index.rows.push(entry_at(i).ok_or(IndexError::PlacementExhausted)?.row);
        }
        Ok(index)
    }

    fn pilot(&self, b: usize) -> Option<u32> {
        let byte = *self.pilots.get(b)?;
        if byte == ESCAPE {
            let group = b >> GROUP_BITS;
            // The prefix counts earlier groups. Exclude b itself from the local rank.
            let before = self.pilots.get(group * GROUP..b)?.iter().filter(|&&p| p == ESCAPE).count();
            let prefix = idx(*self.prefixes.get(group)?);
            self.seeds.get(prefix.checked_add(before)?).copied()
        } else {
            Some(u32::from(byte))
        }
    }

    fn candidate(&self, parent_mod: u32, name_sym: u32, ns: u8) -> Option<usize> {
        if self.is_empty() {
            return None;
        }
        let h = hash(parent_mod, name_sym, ns, self.seed);
        let b = idx(range(h, u32::try_from(self.pilots.len()).ok()?));
        let pilot = self.pilot(b)?;
        let at = if pilot & DIRECT != 0 {
            idx(pilot & !DIRECT)
        } else {
            slot(h, pilot, u32::try_from(self.len()).ok()?)
        };
        let bytes = h.to_le_bytes();
        if *self.fp8.get(at)? != bytes[0] || *self.verify16.get(at)? != u16::from_le_bytes([bytes[1], bytes[2]]) {
            return None;
        }
        Some(at)
    }

    /// A nonmember passes both independent bit fields with probability about 2^-24.
    pub fn lookup(&self, parent_mod: u32, name_sym: u32, ns: u8) -> Option<u32> {
        self.candidate(parent_mod, name_sym, ns).and_then(|at| self.item_ids.get(at).copied())
    }

    /// Check the candidate against the caller's full key, including any aliases.
    pub fn lookup_exact(
        &self, parent_mod: u32, name_sym: u32, ns: u8,
        matches: impl FnOnce(u32, u32, u32, u8) -> bool,
    ) -> Option<u32> {
        let id = self.lookup(parent_mod, name_sym, ns)?;
        matches(id, parent_mod, name_sym, ns).then_some(id)
    }

    /// Contiguous ids index rows directly. Sparse ids and aliases use slot order
    /// and scan only for this reverse query, avoiding a second id table.
    pub fn row(&self, item_id: u32) -> Option<ItemIndexRow> {
        let at = match self.dense_base {
            Some(base) => idx(item_id.checked_sub(base)?),
            None => self.item_ids.iter().position(|&id| id == item_id)?,
        };
        self.rows.get(at).copied()
    }

    /// Same membership filter as `lookup`.
    pub fn lookup_row(&self, parent_mod: u32, name_sym: u32, ns: u8) -> Option<(u32, ItemIndexRow)> {
        let at = self.candidate(parent_mod, name_sym, ns)?;
        let id = *self.item_ids.get(at)?;
        let row = match self.dense_base {
            Some(base) => idx(id.checked_sub(base)?),
            None => at,
        };
        Some((id, *self.rows.get(row)?))
    }

    /// Exact retained column bytes, excluding the fixed handle and builder scratch.
    /// Each output column is reserved exactly once and filled to that capacity.
    pub fn memory_bytes(&self) -> usize {
        use core::mem::size_of_val;
        size_of_val(self.pilots.as_slice()) + size_of_val(self.prefixes.as_slice())
            + size_of_val(self.seeds.as_slice()) + size_of_val(self.fp8.as_slice())
            + size_of_val(self.verify16.as_slice()) + size_of_val(self.item_ids.as_slice())
            + size_of_val(self.rows.as_slice())
    }

    pub fn len(&self) -> usize {
        self.item_ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.item_ids.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(i: u32) -> CompactSymbolEntry {
        CompactSymbolEntry {
            parent_mod: i / 97,
            name_sym: i % 97,
            ns: (i % 3).truncate_to::<u8>(),
            item_id: i,
            row: ItemIndexRow {
                kind_vis_flags: ItemIndexRow::pack(i.truncate_to::<u8>(), 2, 3, 0x81),
                head_off: i * 7,
                body_off: if i % 2 == 0 { BODYLESS } else { i * 11 },
            },
        }
    }

    #[test]
    fn perfect_placement_and_column_budget() {
        let alloc = Alloc::global();
        for n in [0u32, 1, 2, 100, 10_000, 12_345] {
            let entries = GuardedVec::from_iter_in((0..n).rev().map(entry), alloc);
            let index = CompactSymbolIndex::build(&entries, alloc, alloc);
            assert_eq!(index.len(), idx(n));
            assert_eq!(index.is_empty(), n == 0);
            assert_eq!(index.row(n), None);
            assert_eq!(index.row(u32::MAX), None);
            assert_eq!(index.lookup(u32::MAX, 0, 0), None);
            for e in entries.iter() {
                let (p, s, ns) = e.key();
                assert_eq!(index.lookup(p, s, ns), Some(e.item_id));
                assert_eq!(index.lookup_row(p, s, ns), Some((e.item_id, e.row)));
                assert_eq!(index.row(e.item_id), Some(e.row));
                assert_eq!(index.lookup_exact(p, s, ns, |id, m, name, space| {
                    entry(id).key() == (m, name, space)
                }), Some(e.item_id));
                assert_eq!((e.row.kind(), e.row.visibility(), e.row.edition(), e.row.flags()),
                    (e.item_id.truncate_to::<u8>(), 2, 3, 0x81));
            }
            let bytes = 19 * idx(n) + (5 * idx(n) + 15) / 16
                + 4 * (index.prefixes.len() + index.seeds.len());
            assert_eq!(index.memory_bytes(), bytes);
            assert!(bytes <= idx(n) * 20);
        }
    }

    #[test]
    fn escaped_pilots_at_group_boundaries() {
        let alloc = Alloc::global();
        let mut index = CompactSymbolIndex::build(&[], alloc, alloc);
        index.pilots.resize(GROUP + 3, 254);
        index.prefixes.extend([0, 2]);
        let buckets = [0, GROUP - 1, GROUP, index.pilots.len() - 1];
        for b in buckets {
            index.pilots[b] = ESCAPE;
        }
        index.seeds.extend([255, 256, DIRECT, DIRECT | 1]);
        assert_eq!(index.pilot(1), Some(254));
        for (rank, b) in buckets.into_iter().enumerate() {
            assert_eq!(index.pilot(b), Some(index.seeds[rank]));
        }
    }

    #[test]
    fn dense_ids_can_end_at_the_largest_id() {
        let alloc = Alloc::global();
        let a = CompactSymbolEntry { item_id: u32::MAX, ..entry(0) };
        let b = CompactSymbolEntry { item_id: u32::MAX - 1, ..entry(1) };
        let index = CompactSymbolIndex::build(&[a, b], alloc, alloc);
        assert_eq!(index.row(0), None);
        for e in [a, b] {
            assert_eq!(index.row(e.item_id), Some(e.row));
            assert_eq!(index.lookup_row(e.parent_mod, e.name_sym, e.ns), Some((e.item_id, e.row)));
        }
    }

    #[test]
    fn aliases_cannot_disagree_on_the_row() {
        let alloc = Alloc::global();
        let alias = CompactSymbolEntry { item_id: 0, ..entry(1) };
        let index = CompactSymbolIndex::build(&[entry(0), alias], alloc, alloc);
        assert_eq!(index.refusal(), Some(IndexError::ConflictingRows { item_id: 0 }));
        assert_eq!(index.row(0), None);
        assert_eq!(index.lookup(alias.parent_mod, alias.name_sym, alias.ns), None);
    }

    #[test]
    fn absent_names_namespaces_and_unrelated_modules() {
        let alloc = Alloc::global();
        let entries = GuardedVec::from_iter_in((0..10_000).map(entry), alloc);
        let index = CompactSymbolIndex::build(&entries, alloc, alloc);
        for e in entries.iter() {
            let (p, s, ns) = e.key();
            assert_eq!(index.lookup(p, s + 97, ns), None);
            assert_eq!(index.lookup(p, s, (ns + 1) % 3), None);
            let bits = mix(1 + u64::from(e.item_id));
            let absent = (bits >> 32).truncate_to::<u32>() | 0x8000_0000;
            assert_eq!(index.lookup(absent, bits.truncate_to::<u32>(), ns), None);
        }
    }

    #[test]
    fn duplicate_names_sparse_ids_and_aliases() {
        let alloc = Alloc::global();
        let a = CompactSymbolEntry { item_id: u32::MAX, ..entry(0) };
        let duplicate = CompactSymbolEntry { item_id: 5, row: entry(5).row, ..a };
        let alias = CompactSymbolEntry { ns: 2, ..a };
        let index = CompactSymbolIndex::build(&[a, duplicate, entry(1), alias], alloc, alloc);
        assert_eq!(index.len(), 3);
        assert_eq!(index.lookup(0, 0, 0), Some(a.item_id));
        assert_eq!(index.lookup_row(0, 0, 2), Some((a.item_id, a.row)));
        assert_eq!(index.row(a.item_id), Some(a.row));
        assert_eq!(index.row(1), Some(entry(1).row));
        assert_eq!(index.row(5), None);
    }

    #[test]
    fn distinct_keys_with_identical_initial_hashes_reseed() {
        let alloc = Alloc::global();
        let a = entry(0);
        let pair = mix(1);
        let b = CompactSymbolEntry {
            parent_mod: (pair >> 32).truncate_to::<u32>(),
            name_sym: pair.truncate_to::<u32>(),
            ns: 1,
            ..entry(1)
        };
        assert_eq!(hash(0, 0, 0, 0), hash(b.parent_mod, b.name_sym, b.ns, 0));
        let index = CompactSymbolIndex::build(&[a, b], alloc, alloc);
        assert_ne!(index.seed, 0);
        assert_eq!(index.lookup(0, 0, 0), Some(0));
        assert_eq!(index.lookup(b.parent_mod, b.name_sym, b.ns), Some(1));
    }

    #[test]
    fn full_key_rejects_a_forced_fingerprint_collision() {
        let alloc = Alloc::global();
        let mut index = CompactSymbolIndex::build(&[entry(0)], alloc, alloc);
        let h = hash(0, 1, 0, index.seed);
        index.fp8[0] = h.truncate_to::<u8>();
        index.verify16[0] = (h >> 8).truncate_to::<u16>() ^ 1;
        assert_eq!(index.lookup(0, 1, 0), None);
        index.verify16[0] ^= 1;
        assert_eq!(index.lookup(0, 1, 0), Some(0));
        assert_eq!(index.lookup_exact(0, 1, 0, |id, p, s, ns| entry(id).key() == (p, s, ns)), None);
    }
}
