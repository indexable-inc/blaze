//! A binary fuse filter of 8-bit fingerprints (Graf and Lemire, "Binary Fuse Filters: Fast and
//! Smaller Than Xor Filters", 2022): a set of `u64` keys that says a key it was built of is
//! in it, always, and one it was not is in it with probability about 1/256, in about 9 bits a
//! key. A probe reads three bytes, one in each of three segments in a row, so one or two
//! cache lines at the sizes a store's keys come in.
//!
//! Each key hashes to three slots, one in each of segments `s`, `s + 1` and `s + 2`; it is in
//! the filter when the xor of its slots is its fingerprint. Building peels: a slot only one
//! key still hashes to is that key's to set, so the key is set last, after the keys that
//! share its other slots. A seed whose hashes do not peel is retried with the next one.
//!
//! The keys must already be uniform (the first word of a BLAKE3 key is). The hash is
//! [`mix`] of the key plus the seed, a bijection, so distinct keys never share a hash.

use core::alloc::Allocator;

use blaze_own::Vec as OwnVec;

use crate::rng::{SplitMix64, mix};

#[cfg(test)]
mod tests;

/// The longest a segment is: past it, the three slots of a probe no longer share pages.
const SEGMENT_MOST: u32 = 1 << 18;
/// The first seed's stream, as the reference implementation starts it.
const SEEDS: u64 = 0x726b_2b9d_438b_9d4d;
/// Failed seeds after which the array grows a segment, so a build always ends.
const TRIES_PER_SIZE: u32 = 16;
/// How a filter starts its encoding: `seed`, segment length, segment count, fingerprints.
pub const HEADER: usize = 16;

/// Why [`Fuse8::decode_in`] refused bytes: each a way the bytes are not ones a build makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FuseError {
    /// Fewer bytes than [`HEADER`].
    ShortHeader,
    /// A segment length that is not a power of two up to 2^18.
    SegmentLength,
    /// No segments, or at least 2^32 slots including both trailing segments.
    SegmentCount,
    /// Fingerprints of another length than the segments take.
    FingerprintLength,
}

impl FuseError {
    /// What the bytes are, as a sentence's predicate ("the filter ...").
    pub const fn what(self) -> &'static str {
        match self {
            FuseError::ShortHeader => "is shorter than its header",
            FuseError::SegmentLength => {
                "has a segment length that is not a power of two up to 2^18"
            }
            FuseError::SegmentCount => "has no segments or at least 2^32 slots",
            FuseError::FingerprintLength => {
                "has fingerprints of another length than its segments take"
            }
        }
    }
}

impl core::fmt::Display for FuseError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the filter {}", self.what())
    }
}

/// The filter, its fingerprints in `A`, the allocator its maker names ([`Fuse8::of_in`],
/// [`Fuse8::decode_in`]).
#[derive(Clone)]
pub struct Fuse8<A: Allocator> {
    seed: u64,
    segment_length: u32,
    /// Slots the first of a key's three slots falls in: the segment count times its length.
    first_slots: u32,
    /// `first_slots` plus two segments.
    fingerprints: OwnVec<u8, A>,
}

impl<A: Allocator, B: Allocator> PartialEq<Fuse8<B>> for Fuse8<A> {
    fn eq(&self, other: &Fuse8<B>) -> bool {
        self.seed == other.seed
            && self.segment_length == other.segment_length
            && self.first_slots == other.first_slots
            && self.fingerprints.as_slice() == other.fingerprints.as_slice()
    }
}

impl<A: Allocator> Eq for Fuse8<A> {}

impl<A: Allocator> core::fmt::Debug for Fuse8<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Fuse8 {{ seed: {:#x}, {} bytes }}", self.seed, self.fingerprints.len())
    }
}

impl<A: Allocator + Clone> Fuse8<A> {
    /// The filter of `keys`, its fingerprints and a build's scratch in `alloc`; a key given
    /// twice is in it once.
    ///
    /// # Panics
    /// Panics if the filter outgrows its 32-bit slot space or addressable storage.
    pub fn of_in(keys: &[u64], alloc: A) -> Fuse8<A> {
        // alloc: a build's scratch, the keys sorted once per build
        let mut keys = OwnVec::from_slice_in(keys, alloc.clone());
        keys.sort_unstable();
        keys.dedup();
        let (segment_length, mut segments) = sizes(keys.len());
        let mut seeds = SplitMix64::new(SEEDS);
        let mut failed: u32 = 0;
        loop {
            let (first_slots, total_slots) = checked_slot_counts(segments, segment_length)
                .expect("filter slot count must fit in u32");
            let mut filter = Fuse8 {
                seed: seeds.next_u64(),
                segment_length,
                first_slots,
                // alloc: the filter's fingerprints, once per seed tried
                fingerprints: OwnVec::from_elem_in(
                    0,
                    usize::try_from(total_slots).expect("filter slot count must fit in usize"),
                    alloc.clone(),
                ),
            };
            if filter.fill(&keys, alloc.clone()) {
                return filter;
            }
            failed += 1;
            if failed == TRIES_PER_SIZE {
                failed = 0;
                segments = segments.checked_add(1).expect("filter segment count overflow");
            }
        }
    }

    /// The filter `bytes` encode, all of them, its fingerprints copied into `alloc`; refused,
    /// saying why, unless its sizes are ones a build makes and its fingerprints are exactly as
    /// long as they say.
    pub fn decode_in(bytes: &[u8], alloc: A) -> Result<Fuse8<A>, FuseError> {
        let Some((header, fingerprints)) = crate::split_prefix::<HEADER>(bytes) else {
            return Err(FuseError::ShortHeader);
        };
        let (seed, rest) = crate::split_prefix::<8>(header).ok_or(FuseError::ShortHeader)?;
        let (length, count) = crate::split_prefix::<4>(rest).ok_or(FuseError::ShortHeader)?;
        let seed = u64::from_le_bytes(*seed);
        let segment_length = u32::from_le_bytes(*length);
        let segments = u32::from_le_bytes(count.try_into().map_err(|_| FuseError::ShortHeader)?);
        if !segment_length.is_power_of_two() || segment_length > SEGMENT_MOST {
            return Err(FuseError::SegmentLength);
        }
        let (first_slots, total_slots) =
            checked_slot_counts(segments, segment_length).ok_or(FuseError::SegmentCount)?;
        if fingerprints.len() as u64 != u64::from(total_slots) {
            return Err(FuseError::FingerprintLength);
        }
        // alloc: the decoded filter owns its fingerprints, once per filter received
        let fingerprints = OwnVec::from_slice_in(fingerprints, alloc);
        Ok(Fuse8 { seed, segment_length, first_slots, fingerprints })
    }
}

impl<A: Allocator> Fuse8<A> {
    /// Its encoding, appended to `out`: [`HEADER`] bytes, then the fingerprints.
    pub fn encode_into(&self, out: &mut OwnVec<u8, impl Allocator>) {
        let additional = HEADER.checked_add(self.fingerprints.len()).expect("filter encoding size overflow");
        out.reserve(additional);
        out.extend_from_slice(&self.header());
        out.extend_from_slice(&self.fingerprints);
    }

    /// The first [`HEADER`] bytes of its encoding: seed, segment length, segment count.
    fn header(&self) -> [u8; HEADER] {
        let mut header = [0; HEADER];
        header[..8].copy_from_slice(&self.seed.to_le_bytes());
        header[8..12].copy_from_slice(&self.segment_length.to_le_bytes());
        header[12..].copy_from_slice(&(self.first_slots / self.segment_length).to_le_bytes());
        header
    }

    /// Whether `key` may be in it: always when it was built of `key`.
    #[inline]
    pub fn contains(&self, key: u64) -> bool {
        let hash = mix(key.wrapping_add(self.seed));
        let mut value = fingerprint(hash);
        for at in self.slots(hash) {
            let Some(byte) = self.fingerprints.get(at) else {
                // A missing fingerprint cannot rule out membership.
                return true;
            };
            value ^= *byte;
        }
        value == 0
    }

    /// The bytes of its encoding.
    pub fn encoded_len(&self) -> usize {
        HEADER + self.fingerprints.len()
    }

    /// The three slots of `hash`: the first by its high bits across the first slots, the
    /// other two one and two segments on, moved within their segment by other bits of it.
    #[inline]
    fn slots(&self, hash: u64) -> [usize; 3] {
        let first = ((u128::from(hash) * u128::from(self.first_slots)) >> 64) as u64;
        let length = u64::from(self.segment_length);
        let mask = length - 1;
        // The high product is below first_slots. XOR changes only the in-segment
        // offset, so all three indices fit the validated usize fingerprint length.
        [
            first as usize,
            ((first + length) ^ ((hash >> 18) & mask)) as usize,
            ((first + 2 * length) ^ (hash & mask)) as usize,
        ]
    }

    /// Sets the fingerprints so each of `keys` (distinct) is in it; false when its hashes
    /// under this seed do not peel. Its scratch is in `scratch`.
    fn fill<S: Allocator + Clone>(&mut self, keys: &[u64], scratch: S) -> bool {
        let slots = self.fingerprints.len();
        // alloc: a build's scratch, once per seed tried
        let mut hashes = OwnVec::with_capacity_in(keys.len(), scratch.clone());
        for &key in keys {
            hashes.push(mix(key.wrapping_add(self.seed)));
        }
        // In order of first slot, so the counts fill a segment at a time.
        hashes.sort_unstable();
        // Per slot: the keys hashing to it times four, plus the xor of which of each key's
        // three slots it is; and the xor of their hashes, which is the key's when one is left.
        // alloc: a build's scratch, once per seed tried
        let mut count = OwnVec::from_elem_in(0u8, slots, scratch.clone());
        // alloc: a build's scratch, once per seed tried
        let mut xor = OwnVec::from_elem_in(0u64, slots, scratch.clone());
        for &hash in hashes.iter() {
            for (which, at) in (0u8..).zip(self.slots(hash)) {
                let Some(degree) = count.get_mut(at) else { return false };
                let Some(value) = xor.get_mut(at) else { return false };
                if *degree >= u8::MAX - 4 {
                    return false;
                }
                *degree = (*degree + 4) ^ which;
                *value ^= hash;
            }
        }
        // alloc: a build's scratch, once per seed tried
        let mut alone = OwnVec::new_in(scratch.clone());
        for (at, &degree) in (0..u32::MAX).zip(count.iter()) {
            if degree >> 2 == 1 {
                alone.push(at);
            }
        }
        // alloc: a build's scratch, once per seed tried
        let mut peeled: OwnVec<(u64, u8), S> = OwnVec::with_capacity_in(keys.len(), scratch);
        while let Some(at) = alone.pop() {
            let Ok(at) = usize::try_from(at) else { return false };
            let Some(&degree) = count.get(at) else { return false };
            if degree >> 2 != 1 {
                continue;
            }
            let Some(&hash) = xor.get(at) else { return false };
            let found = degree & 3;
            peeled.push((hash, found));
            for (which, other) in (0u8..).zip(self.slots(hash)) {
                if which != found {
                    let Some(degree) = count.get_mut(other) else { return false };
                    let Some(value) = xor.get_mut(other) else { return false };
                    let Some(next) = degree.checked_sub(4) else { return false };
                    *degree = next ^ which;
                    *value ^= hash;
                    if *degree >> 2 == 1 {
                        let Ok(index) = u32::try_from(other) else { return false };
                        alone.push(index);
                    }
                }
            }
        }
        if peeled.len() != keys.len() {
            return false;
        }
        for &(hash, found) in peeled.iter().rev() {
            let slots = self.slots(hash);
            let mut value = fingerprint(hash);
            for (which, at) in (0u8..).zip(slots) {
                if which != found {
                    let Some(byte) = self.fingerprints.get(at) else { return false };
                    value ^= *byte;
                }
            }
            let Some(&at) = slots.get(usize::from(found)) else { return false };
            let Some(byte) = self.fingerprints.get_mut(at) else { return false };
            *byte = value;
        }
        true
    }
}

#[inline]
fn fingerprint(hash: u64) -> u8 {
    (hash ^ (hash >> 32)) as u8
}

/// The peel stack uses u32 indices, including for the two trailing segments.
fn checked_slot_counts(segments: u32, segment_length: u32) -> Option<(u32, u32)> {
    if segments == 0 {
        return None;
    }
    let first_slots = segments.checked_mul(segment_length)?;
    let two_segments = segment_length.checked_mul(2)?;
    Some((first_slots, first_slots.checked_add(two_segments)?))
}

/// The segment length and count for `keys` keys, as the reference sizes a filter of three
/// slots a key: segments longer as the filter grows, and a little more room than keys, more
/// for a small filter, which peels less readily.
fn sizes(keys: usize) -> (u32, u32) {
    if keys <= 1 {
        return (4, 1);
    }
    let size = keys as f64;
    let length =
        (1u32 << ((size.ln() / 3.33f64.ln() + 2.25).floor() as u32).min(18)).min(SEGMENT_MOST);
    let factor = (0.875 + 0.25 * 1e6f64.ln() / size.ln()).max(1.125);
    let room = (size * factor).round() as u64;
    let width = u64::from(length);
    let segments = (room / width + u64::from(room % width != 0)).saturating_sub(2).max(1);
    (length, u32::try_from(segments).expect("a filter of fewer than 2^31 keys"))
}
