//! Minimal perfect hashing with skewed buckets, byte pilots and an overflow remap.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use crate::splitmix64 as mix;
use blaze_int::{Int, Narrowed};
use blaze_own::{AllocFailure, Vec};
use core::alloc::Allocator;

const HEADER: usize = 8;
const EMPTY: usize = usize::MAX;
const SEEDS: u32 = 8;
// Untagged seeds and the first pairwise mixer (0x8000_0000) are incompatible.
const MIXER_TAG: u32 = 0xc000_0000;
const MAX_BUCKET_MEMBERS: usize = 64;

pub struct PtrHash<A: Allocator> {
    bytes: Vec<u8, A>,
}

#[derive(Clone, Copy)]
pub struct PtrHashRef<'a> {
    n: usize,
    slots: usize,
    seed: u32,
    pilots: &'a [u8],
    remap: &'a [u8],
}

fn sizes(n: u32) -> Option<(usize, usize, usize)> {
    let buckets = (u64::from(n) * 4).div_ceil(13) as usize;
    let slots = (n as usize).checked_add((n as usize / 50).max(usize::from(n > 0)))?;
    Some((buckets, slots, remap_width(n as usize)))
}

fn remap_width(n: usize) -> usize {
    if n <= 1 << 16 { 2 } else if n <= 1 << 24 { 3 } else { 4 }
}

fn reduce(hash: u64, size: usize) -> usize {
    ((u128::from(hash) * size as u128) >> 64) as usize
}

fn key_hash(key: &[u8; 32]) -> (u64, u64) {
    let [first, second, _] = crate::index_words(key, 0x243f_6a88_85a3_08d3);
    (first, second)
}

fn bucket(hash: u64, seed: u32, buckets: usize) -> usize {
    let x = mix(hash ^ u64::from(seed));
    let square = ((u128::from(x) * u128::from(x)) >> 64) as u64;
    let cube = ((u128::from(square) * u128::from(x)) >> 64) as u64;
    reduce(x / 2 + cube / 2, buckets)
}

fn slot(hash: u64, salt: u64, slots: usize) -> usize {
    reduce(mix(hash ^ salt), slots)
}

fn scratch<T: Clone, A: Allocator>(len: usize, value: T, alloc: A) -> Option<Vec<T, A>> {
    let mut out = match Vec::try_with_capacity_in(len, alloc) {
        Ok(out) => out,
        Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
    };
    out.resize(len, value);
    Some(out)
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
    ) -> Option<(Self, Vec<(u64, u64), A>)> {
        let n = match keys.len().narrow::<u32>() {
            Ok(n) => n,
            Err(Narrowed { .. }) => return None,
        };
        let (buckets, slots, remap_width) = sizes(n)?;
        let len = HEADER + buckets + (slots - keys.len()) * remap_width;
        let mut bytes = scratch(len, 0u8, alloc.clone())?;
        bytes[..4].copy_from_slice(&n.to_le_bytes());
        if n == 0 {
            bytes[4..8].copy_from_slice(&MIXER_TAG.to_le_bytes());
            return Some((Self { bytes }, Vec::new_in(alloc)));
        }
        let mut hashes = match Vec::try_with_capacity_in(keys.len(), alloc.clone()) {
            Ok(hashes) => hashes,
            Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
        };
        hashes.extend(keys.iter().map(key_hash));
        let mut members = scratch(keys.len(), (0usize, 0u64), alloc.clone())?;
        let mut offsets = scratch(buckets + 1, 0usize, alloc.clone())?;
        let mut order = scratch(buckets, 0usize, alloc.clone())?;
        let mut owner = scratch(slots, EMPTY, alloc.clone())?;
        // A displaced bucket is either queued or placed, never both.
        let mut pending = match Vec::try_with_capacity_in(buckets, alloc) {
            Ok(pending) => pending,
            Err(AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. }) => return None,
        };
        let salts: [u64; 256] = core::array::from_fn(|i| mix(i as u64));
        for seed in 0..SEEDS {
            let pilots = &mut bytes[HEADER..HEADER + buckets];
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
            if members.windows(2).any(|pair| pair[0] == pair[1]) {
                continue;
            }
            for &(b, _) in &members {
                offsets[b + 1] += 1;
            }
            for b in 0..buckets {
                offsets[b + 1] += offsets[b];
                order[b] = b;
            }
            let members_of = |b: usize| &members[offsets[b]..offsets[b + 1]];
            order.sort_unstable_by_key(|&b| members_of(b).len());
            // Bound the work per pilot and per eviction, even for skewed inputs.
            if order.last().is_some_and(|&b| members_of(b).len() > MAX_BUCKET_MEMBERS) {
                continue;
            }
            pending.extend(order.iter().copied().filter(|&b| !members_of(b).is_empty()));
            let mut steps = 0usize;
            // Protect recently placed and evicted buckets from short eviction cycles.
            let mut recent: [usize; 16] = [EMPTY; 16];
            let mut recent_at = 0usize;
            while let Some(b) = pending.pop() {
                steps += 1;
                if steps > (buckets * 4).max(256) {
                    break;
                }
                let group = members_of(b);
                let mut best = None;
                let mut cost_most = usize::MAX;
                // Change the visit order on each eviction to avoid deterministic cycles.
                let start = mix((steps as u64) ^ (b as u64).rotate_left(32)) as u8;
                for step in 0..=u8::MAX {
                    let pilot = start.wrapping_add(step);
                    let salt = salts[pilot as usize];
                    let mut cost = 0usize;
                    for (i, &(_, h)) in group.iter().enumerate() {
                        let at = slot(h, salt, slots);
                        if group[..i].iter().any(|&(_, prev)| slot(prev, salt, slots) == at) {
                            cost = usize::MAX;
                            break;
                        }
                        let displaced = owner[at];
                        if displaced != EMPTY {
                            if recent.contains(&displaced) {
                                cost = usize::MAX;
                                break;
                            }
                            let size = members_of(displaced).len();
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
                let salt = salts[pilot as usize];
                for &(_, h) in group {
                    let at = slot(h, salt, slots);
                    let displaced = owner[at];
                    if displaced != EMPTY {
                        let old_salt = salts[pilots[displaced] as usize];
                        for &(_, old) in members_of(displaced) {
                            owner[slot(old, old_salt, slots)] = EMPTY;
                        }
                        pending.push(displaced);
                        recent[recent_at] = displaced;
                        recent_at = (recent_at + 1) % recent.len();
                    }
                }
                for &(_, h) in group {
                    owner[slot(h, salt, slots)] = b;
                }
                recent[recent_at] = b;
                recent_at = (recent_at + 1) % recent.len();
                pilots[b] = pilot;
            }
            if owner.iter().filter(|&&b| b != EMPTY).count() != keys.len() {
                continue;
            }
            bytes[4..8].copy_from_slice(&(MIXER_TAG | seed).to_le_bytes());
            let mut holes = (0..keys.len()).filter(|&at| owner[at] == EMPTY);
            for (entry, &b) in bytes[HEADER + buckets..].chunks_exact_mut(remap_width).zip(&owner[keys.len()..]) {
                let target = if b == EMPTY { 0 } else { holes.next().expect("one hole per occupied overflow slot") };
                entry.copy_from_slice(&(target as u32).to_le_bytes()[..remap_width]);
            }
            return Some((Self { bytes }, hashes));
        }
        None
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn as_ref(&self) -> PtrHashRef<'_> {
        PtrHashRef::from_verified_bytes(self.as_bytes()).expect("built PtrHash layout")
    }
}

impl<'a> PtrHashRef<'a> {
    pub(crate) fn len(&self) -> usize {
        self.n
    }

    pub(crate) fn from_verified_bytes(bytes: &'a [u8]) -> Option<Self> {
        let count = u32::from_le_bytes(*bytes.first_chunk::<4>()?);
        let raw_seed = u32::from_le_bytes(*bytes.get(4..)?.first_chunk::<4>()?);
        let seed = raw_seed.checked_sub(MIXER_TAG)?;
        let (buckets, slots, width) = sizes(count)?;
        let n = count as usize;
        if seed >= SEEDS || bytes.len() != HEADER + buckets + (slots - n) * width {
            return None;
        }
        let (pilots, remap) = bytes[HEADER..].split_at(buckets);
        Some(Self { n, slots, seed, pilots, remap })
    }

    /// Validates the layout and remap bounds. Bijectivity depends on the original keys.
    pub fn from_bytes(bytes: &'a [u8]) -> Option<Self> {
        let view = Self::from_verified_bytes(bytes)?;
        let width = remap_width(view.n);
        view.remap.chunks_exact(width).all(|entry| read_target(entry) < view.n).then_some(view)
    }

    /// Returns zero for an empty table. Nonmembers also map into the table, so compare the key.
    pub fn index(&self, key: &[u8; 32]) -> usize {
        if self.n <= 1 {
            return 0;
        }
        self.index_hashed(key_hash(key))
    }

    pub(crate) fn index_hashed(&self, (first, second): (u64, u64)) -> usize {
        let b = bucket(first, self.seed, self.pilots.len());
        let at = slot(second, mix(u64::from(self.pilots[b])), self.slots);
        if at < self.n {
            return at;
        }
        let width = remap_width(self.n);
        let offset = (at - self.n) * width;
        read_target(&self.remap[offset..offset + width])
    }
}

fn read_target(entry: &[u8]) -> usize {
    let mut bytes = [0; 4];
    bytes[..entry.len()].copy_from_slice(entry);
    u32::from_le_bytes(bytes) as usize
}

#[cfg(test)]
#[test]
fn retry_separates_an_overfull_bucket_and_persists_the_seed() {
    let alloc = crate::plain::test_root();
    const N: usize = MAX_BUCKET_MEMBERS + 1;
    let buckets = sizes(N as u32).unwrap().0;
    // Force seed zero past the bucket limit without assuming a hash collision.
    let mut candidates = (0..16_384u64).map(|i| {
        let mut key = [0; 32];
        key[..8].copy_from_slice(&i.to_le_bytes());
        key
    }).filter(|key| bucket(key_hash(key).0, 0, buckets) == 0);
    let keys: [[u8; 32]; N] = core::array::from_fn(|_| candidates.next().unwrap());
    let table = PtrHash::build(&keys, &alloc).expect("retry with redistributed buckets");
    let view = PtrHashRef::from_bytes(table.as_bytes()).unwrap();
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
