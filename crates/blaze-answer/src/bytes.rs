//! Little-endian fixed-width fields, the bit-packed read lists and the dictionary's filter: the
//! only code that touches a byte of a segment by hand. Every read here indexes a slice whose
//! bounds the segment's open checked (segment.rs), so none of it fails on bytes that opened.

use blaze_own::{Alloc, LenIdx, cap};

/// Widen a host length to the wire format's 64-bit length field.
pub(crate) fn len64(len: usize) -> u64 {
    // The fixed-width reader zero-extends a 32-bit host word.
    u64_at(&len.to_le_bytes(), 0)
}

pub(crate) fn u16_at(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(arr(b, at))
}

pub(crate) fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(arr(b, at))
}

pub(crate) fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(arr(b, at))
}

pub(crate) fn arr<const N: usize>(b: &[u8], at: usize) -> [u8; N] {
    // Fixed fields have already been validated. Packed tails and the last
    // hash chunk deliberately read a short word with high bytes zeroed.
    if let Some(field) = b.get(at..at.saturating_add(N)) {
        if let Ok(bytes) = <[u8; N]>::try_from(field) {
            return bytes;
        }
    }
    let mut out = [0u8; N];
    for (dst, src) in out.iter_mut().zip(b.iter().skip(at)) {
        *dst = *src;
    }
    out
}

pub(crate) fn put_u16(out: &mut cap::Vec<u8>, v: u16) using alloc: Alloc<'_> {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn put_u32(out: &mut cap::Vec<u8>, v: u32) using alloc: Alloc<'_> {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn put_u64(out: &mut cap::Vec<u8>, v: u64) using alloc: Alloc<'_> {
    out.extend_from_slice(&v.to_le_bytes());
}

/// The bits `x` needs: 0 for 0, 32 for `u32::MAX`.
pub(crate) fn bits(x: u32) -> u32 {
    32 - x.leading_zeros()
}

/// The bytes `count` values of `width` bits pack into.
pub(crate) fn packed_bytes(count: usize, width: u32) -> usize {
    let bits = count * width.to_usize();
    bits / 8 + usize::from(bits % 8 != 0)
}

/// Appends `values`, each minus `base`, `width` bits apiece, low bits first: exactly
/// [`packed_bytes`] bytes. Every value is at least `base` and below `base + 2^width`.
pub(crate) fn pack(out: &mut cap::Vec<u8>, values: impl Iterator<Item = u32>, base: u32, width: u32) using alloc: Alloc<'_> {
    if width == 0 {
        return;
    }
    let mut acc: u64 = 0;
    let mut held: u32 = 0;
    for v in values {
        acc |= u64::from(v - base) << held;
        held += width;
        while held >= 8 {
            let [low, ..] = acc.to_le_bytes();
            out.push(low);
            acc >>= 8;
            held -= 8;
        }
    }
    if held > 0 {
        let [low, ..] = acc.to_le_bytes();
        out.push(low);
    }
}

/// The `i`th delta after the read list's four-byte base, plus `base`.
/// Validation supplies zero to inspect the delta before addition.
pub(crate) fn unpack(bytes: &[u8], i: usize, base: u32, width: u32) -> u32 {
    if width == 0 {
        return base;
    }
    let bit = i * width.to_usize();
    let at = 4 + bit / 8;
    let shift = bit % 8;
    let word = arr(bytes, at);
    let mask = (1u64 << width) - 1;
    // Wrapping: a segment's writer keeps every value in range; bytes from elsewhere are held to
    // their digest, and an out-of-range id is then refused where it is looked up, never a panic.
    let [a, b, c, d, ..] = ((u64::from_le_bytes(word) >> shift) & mask).to_le_bytes();
    base.wrapping_add(u32::from_le_bytes([a, b, c, d]))
}

/// The finaliser of SplitMix64: a key's bits spread over the word (keys of the simulation are
/// not digests, so the filter cannot take raw key bytes as uniform).
pub(crate) fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

/// One 64-bit hash of a key's bytes, in eight-byte chunks.
pub(crate) fn hash(parts: &[&[u8]]) -> u64 {
    let mut h: u64 = 0x9E37_79B9_7F4A_7C15;
    for part in parts {
        for chunk in part.chunks(8) {
            let word = arr(chunk, 0);
            h = mix(h ^ u64::from_le_bytes(word));
        }
    }
    h
}

/// The words of a filter over `n` keys: ten bits a key, a power of two, at least one.
pub(crate) fn filter_words(n: usize) -> usize {
    let tail = (n % 32) * 5;
    let words = (n / 32) * 5 + tail / 32 + usize::from(tail % 32 != 0);
    words.max(1).next_power_of_two()
}

/// The word index and bit mask of each of the three bits in a power-of-two filter.
fn filter_bits(h: u64, words: usize) -> [(usize, u64); 3] {
    let word_mask = words.saturating_sub(1);
    let step = mix(h) | 1;
    [h, h.wrapping_add(step), h.wrapping_add(step.wrapping_mul(2))]
        .map(|hash| {
            // Only the low host word can contribute to the masked index.
            let word = usize::from_le_bytes(arr(&(hash >> 6).to_le_bytes(), 0)) & word_mask;
            (word, 1 << (hash & 63))
        })
}

pub(crate) fn filter_set(words: &mut [u64], h: u64) {
    for (word, mask) in filter_bits(h, words.len()) {
        if let Some(bits) = words.get_mut(word) {
            *bits |= mask;
        }
    }
}

/// Whether the filter of `words` words at `at` in `b` may hold the key of hash `h`.
pub(crate) fn filter_has(b: &[u8], at: usize, words: usize, h: u64) -> bool {
    filter_bits(h, words).into_iter().all(|(word, mask)| u64_at(b, at + word * 8) & mask != 0)
}

/// The index of `needle` in the ascending `n` u32 column at `at`, or where it would go.
pub(crate) fn search_u32(b: &[u8], at: usize, n: usize, needle: u32) -> Result<usize, usize> {
    let (mut lo, mut hi) = (0, n);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match u32_at(b, at + mid * 4).cmp(&needle) {
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
            core::cmp::Ordering::Equal => return Ok(mid),
        }
    }
    Err(lo)
}
