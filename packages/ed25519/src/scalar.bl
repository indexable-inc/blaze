//! Integers modulo the group order L = 2^252 + 27742317777372353535851937790883648493, the
//! order of the base point (RFC 8032, section 5.1): the range check of S, the reduction of the
//! 512-bit challenge hash, and the signed-digit form the double-scalar multiplication walks.
//!
//! A scalar is four 64-bit limbs, little-endian.

use blaze_int::Cast;
use blaze_own::planted::Planted;

use crate::Plant;

/// L, little-endian limbs.
pub(crate) const L: [u64; 4] = [0x5812_631a_5cf5_d3ed, 0x14de_f9de_a2f7_9cd6, 0, 0x1000_0000_0000_0000];

/// floor(2^512 / L), Barrett's constant for [`reduce_wide`], computed by the compiler by long
/// division (`mu`); a test holds it to its definition, mu L <= 2^512 < (mu + 1) L.
pub(crate) const MU: [u64; 5] = mu();

const fn wide(x: u64) -> u128 {
    Cast::<u64, u128>::widen(x)
}

const fn low(x: u128) -> u64 {
    Cast::<u128, u64>::truncate(x)
}

/// The limbs of 32 little-endian bytes.
pub(crate) const fn from_bytes(bytes: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]]),
        u64::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15]]),
        u64::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23]]),
        u64::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31]]),
    ]
}

/// The 32 little-endian bytes of four limbs.
#[cfg(test)]
pub(crate) const fn to_bytes(limbs: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        out[i] = Cast::<u64, u8>::truncate(limbs[i / 8] >> (8 * (i % 8)));
        i += 1;
    }
    out
}

/// `a < b`.
pub(crate) const fn less(a: &[u64; 4], b: &[u64; 4]) -> bool {
    let mut left: &[u64] = a;
    let mut right: &[u64] = b;
    while let (Some((&x, xs)), Some((&y, ys))) = (left.split_last(), right.split_last()) {
        if x != y {
            return x < y;
        }
        left = xs;
        right = ys;
    }
    false
}

/// `a - b` modulo 2^256.
const fn sub(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    let mut out = *a;
    let mut left: &mut [u64] = &mut out;
    let mut right: &[u64] = b;
    let mut borrow = false;
    while let (Some((x, xs)), Some((&y, ys))) = (left.split_first_mut(), right.split_first()) {
        let (d, b1) = x.overflowing_sub(y);
        let (d, b2) = d.overflowing_sub(if borrow { 1 } else { 0 });
        *x = d;
        borrow = b1 | b2;
        left = xs;
        right = ys;
    }
    out
}

/// Whether the 32 bytes `s` encode an integer below L: RFC 8032 section 5.1.7 step 1's range
/// check of S, which keeps a signature from having a second form `S + L` (malleability).
pub(crate) fn is_canonical_planted(s: &[u8; 32], plant: impl Planted<Plant>) -> bool {
    if plant.has(Plant::SAtOrderTaken) {
        return !less(&L, &from_bytes(s));
    }
    if plant.has(Plant::STopLimbOnly) {
        return from_bytes(s)[3] <= L[3];
    }
    less(&from_bytes(s), &L)
}

/// [`is_canonical_planted`] with no plant: the tests'.
#[cfg(test)]
pub(crate) fn is_canonical(s: &[u8; 32]) -> bool {
    is_canonical_planted(s, blaze_own::planted::NoPlant)
}

const fn mu() -> [u64; 5] {
    // Bit by bit from bit 512 of 2^512 (its only set bit) down to bit 0; the remainder stays
    // below L < 2^253, so doubling it fits four limbs.
    let mut rem = [0u64; 4];
    let mut quotient = [0u64; 5];
    let mut bit = 513;
    while bit > 0 {
        bit -= 1;
        let incoming = if bit == 512 { 1 } else { 0 };
        rem = [rem[0] << 1 | incoming, rem[1] << 1 | rem[0] >> 63, rem[2] << 1 | rem[1] >> 63, rem[3] << 1 | rem[2] >> 63];
        let [q0, q1, q2, q3, q4] = quotient;
        quotient = [q0 << 1, q1 << 1 | q0 >> 63, q2 << 1 | q1 >> 63, q3 << 1 | q2 >> 63, q4 << 1 | q3 >> 63];
        if !less(&rem, &L) {
            rem = sub(&rem, &L);
            quotient[0] |= 1;
        }
    }
    quotient
}

/// The low `C` limbs of `a * b`.
fn mul_low<const A: usize, const B: usize, const C: usize>(a: &[u64; A], b: &[u64; B]) -> [u64; C] {
    let mut out = [0u64; C];
    for (i, &left) in a.iter().take(C).enumerate() {
        let mut slots = out.iter_mut().skip(i);
        let mut carry = 0u64;
        for (&right, slot) in b.iter().zip(&mut slots) {
            let t = wide(*slot) + wide(left) * wide(right) + wide(carry);
            *slot = low(t);
            carry = low(t >> 64);
        }
        if let Some(slot) = slots.next() {
            *slot = carry;
        }
    }
    out
}

/// A 512-bit little-endian integer modulo L (RFC 8032 section 5.1.7 step 2 reduces the challenge
/// hash so), by Barrett reduction: q = floor(x mu / 2^512) is floor(x / L) or one less, so
/// x - q L is below 2L and one conditional subtraction finishes it.
pub(crate) fn reduce_wide(bytes: &[u8; 64]) -> [u64; 4] {
    let mut x = [0u64; 8];
    for (limb, chunk) in x.iter_mut().zip(bytes.chunks_exact(8)) {
        if let &[a, b, c, d, e, f, g, h] = chunk {
            *limb = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
        }
    }
    let product: [u64; 13] = mul_low(&x, &MU);
    let q = [product[8], product[9], product[10], product[11], product[12]];
    let ql: [u64; 4] = mul_low(&q, &L);
    // The result fits four limbs, so subtraction modulo 2^256 suffices.
    let r = sub(&[x[0], x[1], x[2], x[3]], &ql);
    if less(&r, &L) { r } else { sub(&r, &L) }
}

/// The width-`w` non-adjacent form of `scalar` (below 2^255): digits `d[i]` with
/// `scalar = sum d[i] 2^i`, each zero or odd with `|d[i]| < 2^(w-1)`, and any `w` consecutive
/// digits holding at most one nonzero. Variable time: scalars here are public.
pub(crate) fn naf(scalar: &[u64; 4], w: u32) -> [i8; 256] {
    let x = [scalar[0], scalar[1], scalar[2], scalar[3], 0];
    let width = 1u64 << w;
    let window_mask = width - 1;
    let mut digits = [0i8; 256];
    let mut carry = 0u64;
    let mut skip = 0;
    for (pair, chunk) in x.windows(2).zip(digits.chunks_exact_mut(64)) {
        if let &[lo, hi] = pair {
            let bits = wide(lo) | (wide(hi) << 64);
            for (bit, digit) in chunk.iter_mut().enumerate() {
                if skip > 0 {
                    skip -= 1;
                    continue;
                }
                let window = carry + (low(bits >> bit) & window_mask);
                if window & 1 != 0 {
                    carry = u64::from(window >= width / 2);
                    *digit = Cast::<u64, i8>::truncate(window.wrapping_sub(carry * width));
                    skip = w - 1;
                }
            }
        }
    }
    digits
}
