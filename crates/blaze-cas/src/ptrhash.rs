//! Minimal perfect hashing with skewed buckets, byte pilots and an overflow remap.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use crate::splitmix64 as mix;
use blaze_int::{Int, Narrowed};
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, cap::Vec, replace_linear};
use core::alloc::Allocator;

const HEADER: usize = 8;
const EMPTY: usize = usize::MAX;
const SEEDS: u32 = 8;
// Untagged seeds and the first pairwise mixer (0x8000_0000) are incompatible.
const MIXER_TAG: u32 = 0xc000_0000;
const MAX_BUCKET_MEMBERS: usize = 64;

pub struct PtrHash<A: Allocator> {
    alloc: A,
    bytes: Vec<u8>,
    n: usize,
    slots: usize,
    seed: u32,
    buckets: usize,
}

impl<A: Allocator> Drop for PtrHash<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.bytes, Vec::new()).drop_with(Erased::new(&self.alloc).handle());
    }
}

#[derive(Clone, Copy)]
pub struct PtrHashRef<'a> {
    n: usize,
    slots: usize,
    seed: u32,
    buckets: usize,
    bytes: &'a [u8],
}

fn sizes(n: u32) -> Option<(usize, usize, usize)> {
    let buckets = match crate::ceil_ratio_u64(u64::from(n) * 4, 13).narrow::<usize>() {
        Ok(count) => count,
        Err(Narrowed { .. }) => return None,
    };
    let n = blaze_int::idx(n);
    let slots = n.checked_add((n / 50).max(usize::from(n > 0)))?;
    Some((buckets, slots, remap_width(n)))
}

fn remap_width(n: usize) -> usize {
    if n <= 1 << 16 { 2 } else if n <= 1 << 24 { 3 } else { 4 }
}

fn reduce(hash: u64, size: usize) -> usize {
    // The high product is strictly less than size for nonempty tables.
    ((u128::from(hash) * size.widen_to::<u128>()) >> 64).saturate::<usize>()
}

fn key_hash(key: &[u8; 32]) -> (u64, u64) {
    let [first, second, _] = crate::index_words(key, 0x243f_6a88_85a3_08d3);
    (first, second)
}

fn bucket(hash: u64, seed: u32, buckets: usize) -> usize {
    let x = mix(hash ^ u64::from(seed));
    let square = ((u128::from(x) * u128::from(x)) >> 64).saturate::<u64>();
    let cube = ((u128::from(square) * u128::from(x)) >> 64).saturate::<u64>();
    reduce(x / 2 + cube / 2, buckets)
}

fn slot(hash: u64, salt: u64, slots: usize) -> usize {
    reduce(mix(hash ^ salt), slots)
}

fn scratch<'a, T: Clone>(
    len: usize,
    value: T,
    alloc: Alloc<'a>,
) -> Option<LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + 'a>> {
    let values = with (alloc = alloc) { Vec::try_from_elem(value, len) };
    let out = match values {
        Ok(out) => out,
        Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
    };
    Some(LinearGuard::new(out, move |v: Vec<T>| v.drop_with(alloc)))
}

impl<A: Allocator + Clone> PtrHash<A> {
    /// Keys must be distinct. Returns None if allocation or bounded pilot search fails.
    pub fn build(keys: &[[u8; 32]], alloc: A) -> Option<Self> {
        Self::build_with_hashes(keys, alloc).map(|(table, _)| table)
    }

    /// Retain the build hashes in input order for callers emitting a slot-to-row table.
    pub(crate) fn build_with_hashes(
        keys: &[[u8; 32]],
        alloc: A,
    ) -> Option<(Self, impl core::ops::Deref<Target = Vec<(u64, u64)>>)> {
        let n = match keys.len().narrow::<u32>() {
            Ok(n) => n,
            Err(Narrowed { .. }) => return None,
        };
        let (buckets, slots, remap_width) = sizes(n)?;
        let len = HEADER + buckets + (slots - keys.len()) * remap_width;
        let erased = Erased::new(&alloc);
        let cx = erased.handle();
        let mut bytes = scratch(len, 0u8, cx)?;
        bytes.get_mut(..4)?.copy_from_slice(&n.to_le_bytes());
        let owner = Erased::new(alloc.clone());
        let hash_alloc = owner.handle();
        let hashes = with (alloc = hash_alloc) { Vec::try_with_capacity(keys.len()) };
        let mut hashes = match hashes {
            Ok(hashes) => LinearGuard::new(hashes, |v: Vec<(u64, u64)>| v.drop_with(hash_alloc)),
            Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
        };
        with (alloc = hash_alloc) { hashes.extend_from_iter(keys.iter().map(key_hash)); }
        let seed = if n == 0 {
            0
        } else {
            with (alloc = cx) { Self::place(&mut bytes, &hashes, buckets, slots, remap_width) }?
        };
        bytes.get_mut(4..8)?.copy_from_slice(&(MIXER_TAG | seed).to_le_bytes());
        let hashes = LinearGuard::dismiss(hashes);
        let hashes = LinearGuard::new(hashes, move |v: Vec<(u64, u64)>| v.drop_with(owner.handle()));
        let bytes = LinearGuard::dismiss(bytes);
        Some((Self { bytes, alloc, n: keys.len(), slots, seed, buckets }, hashes))
    }

    fn place(
        bytes: &mut [u8],
        hashes: &[(u64, u64)],
        buckets: usize,
        slots: usize,
        remap_width: usize,
    ) -> Option<u32> using alloc: Alloc<'_> {
        let mut members = scratch(hashes.len(), (0usize, 0u64), alloc)?;
        let mut offsets = scratch(buckets + 1, 0usize, alloc)?;
        let mut order = scratch(buckets, 0usize, alloc)?;
        let mut owner = scratch(slots, EMPTY, alloc)?;
        // A displaced bucket is either queued or placed, never both.
        let mut pending = match Vec::try_with_capacity(buckets) {
            Ok(pending) => LinearGuard::new(pending, |v: Vec<usize>| v.drop_with(alloc)),
            Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
        };
        let salts: [u64; 256] = core::array::from_fn(|i| mix(i.widen_to::<u64>()));
        for seed in 0..SEEDS {
            let pilots = bytes.get_mut(HEADER..HEADER + buckets)?;
            pilots.fill(0);
            owner.fill(EMPTY);
            offsets.fill(0);
            pending.clear();
            for (dst, &(first, second)) in members.iter_mut().zip(hashes.iter()) {
                *dst = (bucket(first, seed, buckets), second);
            }
            // Equal second hashes in one bucket collide for every pilot. Retry the
            // seed since distinct first hashes may separate on the next attempt.
            members.sort_unstable();
            if members.windows(2).any(|pair| matches!(pair, [a, b] if a == b)) {
                continue;
            }
            for &(b, _) in members.iter() {
                *offsets.get_mut(b + 1)? += 1;
            }
            // Bound the work per pilot and per eviction, even for skewed inputs.
            if offsets.iter().any(|&count| count > MAX_BUCKET_MEMBERS) {
                continue;
            }
            for (b, item) in order.iter_mut().enumerate() {
                *item = b;
            }
            order.sort_unstable_by_key(|&b| offsets.get(b + 1).copied());
            for &b in order.iter() {
                if *offsets.get(b + 1)? != 0 {
                    pending.push(b);
                }
            }
            let mut total = 0;
            for count in offsets.iter_mut().skip(1) {
                total += *count;
                *count = total;
            }
            let members_of = |b: usize| {
                members.get(*offsets.get(b)?..*offsets.get(b + 1)?)
            };
            let mut steps = 0usize;
            // Protect recently placed and evicted buckets from short eviction cycles.
            let mut recent: [usize; 16] = [EMPTY; 16];
            let mut recent_at = 0usize;
            while let Some(b) = pending.pop() {
                steps = steps.checked_add(1)?;
                if steps > buckets.saturating_mul(4).max(256) {
                    break;
                }
                let group = members_of(b)?;
                let mut best = None;
                let mut cost_most = usize::MAX;
                // Change the visit order on each eviction to avoid deterministic cycles.
                let [start, ..] = mix(steps.widen_to::<u64>() ^ b.widen_to::<u64>().rotate_left(32)).to_le_bytes();
                for step in 0..=u8::MAX {
                    let pilot = start.wrapping_add(step);
                    let salt = *salts.get(usize::from(pilot))?;
                    let mut cost = 0usize;
                    for (i, &(_, h)) in group.iter().enumerate() {
                        let at = slot(h, salt, slots);
                        if group.get(..i)?.iter().any(|&(_, prev)| slot(prev, salt, slots) == at) {
                            cost = usize::MAX;
                            break;
                        }
                        let displaced = *owner.get(at)?;
                        if displaced != EMPTY {
                            if recent.contains(&displaced) {
                                cost = usize::MAX;
                                break;
                            }
                            let size = members_of(displaced)?.len();
                            cost = cost.saturating_add(size.saturating_mul(size));
                            if cost >= cost_most {
                                break;
                            }
                        }
                    }
                    if cost < cost_most {
                        best = Some(pilot);
                        cost_most = cost;
                        if cost == 0 {
                            break;
                        }
                    }
                }
                let Some(pilot) = best else {
                    break;
                };
                let salt = *salts.get(usize::from(pilot))?;
                for &(_, h) in group {
                    let at = slot(h, salt, slots);
                    let displaced = *owner.get(at)?;
                    if displaced != EMPTY {
                        let old_salt = *salts.get(usize::from(*pilots.get(displaced)?))?;
                        for &(_, old) in members_of(displaced)? {
                            *owner.get_mut(slot(old, old_salt, slots))? = EMPTY;
                        }
                        pending.push(displaced);
                        *recent.get_mut(recent_at)? = displaced;
                        recent_at = (recent_at + 1) % recent.len();
                    }
                }
                for &(_, h) in group {
                    *owner.get_mut(slot(h, salt, slots))? = b;
                }
                *recent.get_mut(recent_at)? = b;
                recent_at = (recent_at + 1) % recent.len();
                *pilots.get_mut(b)? = pilot;
            }
            if owner.iter().filter(|&&b| b != EMPTY).count() != hashes.len() {
                continue;
            }
            let mut holes = owner.iter().take(hashes.len()).enumerate()
                .filter_map(|(at, &b)| (b == EMPTY).then_some(at));
            for (entry, &b) in bytes.get_mut(HEADER + buckets..)?
                .chunks_exact_mut(remap_width).zip(owner.get(hashes.len()..)?) {
                let target = if b == EMPTY { 0 } else { holes.next()? };
                let word = match target.narrow::<u32>() {
                    Ok(row) => row.to_le_bytes(),
                    Err(Narrowed { .. }) => return None,
                };
                entry.copy_from_slice(word.get(..remap_width)?);
            }
            return Some(seed);
        }
        None
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn as_ref(&self) -> PtrHashRef<'_> {
        PtrHashRef { n: self.n, slots: self.slots, seed: self.seed, buckets: self.buckets, bytes: &self.bytes }
    }
}

impl<'a> PtrHashRef<'a> {
    pub(crate) fn len(&self) -> usize {
        self.n
    }

    pub(crate) fn from_verified_bytes(bytes: &'a [u8]) -> Option<Self> {
        let count = u32::from_le_bytes(*crate::prefix::<4>(bytes)?);
        let raw_seed = u32::from_le_bytes(*crate::prefix::<4>(bytes.get(4..)?)?);
        let seed = raw_seed.checked_sub(MIXER_TAG)?;
        let (buckets, slots, width) = sizes(count)?;
        let n = blaze_int::idx(count);
        if seed >= SEEDS || bytes.len() != HEADER + buckets + (slots - n) * width {
            return None;
        }
        Some(Self { n, slots, seed, buckets, bytes })
    }

    /// Validates the layout and remap bounds. Bijectivity depends on the original keys.
    pub fn from_bytes(bytes: &'a [u8]) -> Option<Self> {
        let view = Self::from_verified_bytes(bytes)?;
        let width = remap_width(view.n);
        view.bytes.get(HEADER + view.buckets..)?.chunks_exact(width)
            .all(|entry| read_target(entry).is_some_and(|target| target < view.n))
            .then_some(view)
    }

    /// Returns zero for an empty table. Nonmembers also map into the table, so compare the key.
    pub fn index(&self, key: &[u8; 32]) -> usize {
        if self.n <= 1 {
            return 0;
        }
        self.index_hashed(key_hash(key))
    }

    pub(crate) fn index_hashed(&self, (first, second): (u64, u64)) -> usize {
        let b = bucket(first, self.seed, self.buckets);
        // Empty tables have no pilot. A validated nonempty layout covers every bucket.
        let Some(&pilot) = self.bytes.get(HEADER + b) else { return 0 };
        let at = slot(second, mix(u64::from(pilot)), self.slots);
        if at < self.n {
            return at;
        }
        let width = remap_width(self.n);
        let offset = HEADER + self.buckets + (at - self.n) * width;
        // The layout reserves one entry per overflow slot. Candidates require a key check.
        self.bytes.get(offset..offset + width).and_then(read_target).unwrap_or(0)
    }
}

fn read_target(entry: &[u8]) -> Option<usize> {
    let mut bytes = [0; 4];
    bytes.get_mut(..entry.len())?.copy_from_slice(entry);
    Some(blaze_int::idx(u32::from_le_bytes(bytes)))
}

#[cfg(test)]
#[test]
fn retry_separates_an_overfull_bucket_and_persists_the_seed() {
    let alloc = crate::plain::test_root();
    const N: usize = MAX_BUCKET_MEMBERS + 1;
    let count = crate::must_ok(u32::try_from(N), "key count");
    let (buckets, _, _) = crate::must_some(sizes(count), "table dimensions");
    // Force seed zero past the bucket limit without assuming a hash collision.
    let mut candidates = (0..16_384u64).map(|i| {
        let mut key = [0; 32];
        key[..8].copy_from_slice(&i.to_le_bytes());
        key
    }).filter(|key| bucket(key_hash(key).0, 0, buckets) == 0);
    let keys: [[u8; 32]; N] = core::array::from_fn(|_| crate::must_some(candidates.next(), "bucket member"));
    let table = crate::must_some(PtrHash::build(&keys, &alloc), "retry with redistributed buckets");
    let view = crate::must_some(PtrHashRef::from_bytes(table.as_bytes()), "decode table");
    assert!(view.seed > 0);
    let mut indices = keys.map(|key| view.index(&key));
    indices.sort_unstable();
    assert_eq!(indices, core::array::from_fn::<_, N, _>(|i| i));
}

#[test]
fn only_current_tagged_seeds_decode() {
    let mut bytes = [0; HEADER];
    for seed in 0..=SEEDS {
        for tag in [0, 0x8000_0000, MIXER_TAG] {
            bytes[4..8].copy_from_slice(&(tag | seed).to_le_bytes());
            let accepted = tag == MIXER_TAG && seed < SEEDS;
            assert_eq!(PtrHashRef::from_verified_bytes(&bytes).is_some(), accepted);
            assert_eq!(PtrHashRef::from_bytes(&bytes).is_some(), accepted);
        }
    }
}
