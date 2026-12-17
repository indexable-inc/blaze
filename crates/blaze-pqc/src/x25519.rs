//! RFC 7748 X25519 Diffie-Hellman key agreement over `GF(2^255 - 19)` in 5x51-bit limbs.
//!
//! Pure `#![no_std]`, constant-time Montgomery ladder, zero `unsafe`, zero heap allocation,
//! zero integer narrowing casts, and zero panicking slice indexing.

use core::fmt;

use crate::ct::{Choice, ct_eq_bytes, zeroize_bytes, zeroize_u64};
use crate::limb::u128_lo;

/// Canonical RFC 7748 X25519 basepoint (`u = 9`).
pub const X25519_BASEPOINT: [u8; 32] = [
    9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// Returned by [`x25519_checked`] when a peer public key yields the all-zero low-order shared
/// secret (RFC 7748 §6.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WeakSharedSecret;

impl fmt::Display for WeakSharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("blaze-pqc::x25519: peer public key produced an all-zero shared secret")
    }
}

impl core::error::Error for WeakSharedSecret {}

const RADIX: u64 = 1u64 << 51;
const MASK51: u64 = RADIX - 1;

// BlazeCrypto.Curve25519.Limb5: decoded limbs are Tight (< 2^51).
// Arithmetic returns Weak (< 2^52) except add_loose, whose result satisfies
// AddBound (< 2^54) and goes directly to a product or a carry pass.
#[derive(Clone, Copy)]
pub(crate) struct Fe([u64; 5]);

#[inline]
const fn u128_low51(x: u128) -> u64 {
    u128_lo(x) & MASK51
}

impl Fe {
    pub(crate) fn wipe(&mut self) {
        zeroize_u64(&mut self.0);
    }

    pub(crate) const ZERO: Self = Self([0, 0, 0, 0, 0]);
    pub(crate) const ONE: Self = Self([1, 0, 0, 0, 0]);

    pub(crate) const fn from_bytes(bytes: &[u8; 32]) -> Self {
        let [
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
            b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,
        ] = *bytes;
        let l0 = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
        let l1 = u64::from_le_bytes([b6, b7, b8, b9, b10, b11, b12, b13]);
        let l2 = u64::from_le_bytes([b12, b13, b14, b15, b16, b17, b18, b19]);
        let l3 = u64::from_le_bytes([b19, b20, b21, b22, b23, b24, b25, b26]);
        let l4 = u64::from_le_bytes([b24, b25, b26, b27, b28, b29, b30, b31]);
        // Mask bit 255 per RFC 7748 §5.
        Self([
            l0 & MASK51,
            (l1 >> 3) & MASK51,
            (l2 >> 6) & MASK51,
            (l3 >> 1) & MASK51,
            (l4 >> 12) & MASK51,
        ])
    }

    pub(crate) fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        let [a0, a1, a2, a3, a4] = if_true.0;
        let [b0, b1, b2, b3, b4] = if_false.0;
        Self([
            cond.select_u64(a0, b0),
            cond.select_u64(a1, b1),
            cond.select_u64(a2, b2),
            cond.select_u64(a3, b3),
            cond.select_u64(a4, b4),
        ])
    }

    // carryPass: input limbs < 2^63 let carry_no_u64_overflow bound
    // both passes' unmasked sums below 2^64. Each carry is at most
    // 4096, so even the folded limb is < RADIX + 4096 * 19 (Weak).
    #[inline]
    const fn reduce_weak(self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;
        let a1 = a1 + (a0 >> 51);
        let a2 = a2 + (a1 >> 51);
        let a3 = a3 + (a2 >> 51);
        let a4 = a4 + (a3 >> 51);
        Self([
            (a0 & MASK51) + (a4 >> 51) * 19,
            a1 & MASK51,
            a2 & MASK51,
            a3 & MASK51,
            a4 & MASK51,
        ])
    }

    // Edwards formulas chain additions and need weak reduction between them.
    // The Montgomery ladder consumes loose sums directly in products.
    pub(crate) const fn add(self, rhs: Self) -> Self {
        self.add_loose(rhs).reduce_weak()
    }

    // add5_bounds_weak: two Weak inputs sum to < 2^53 per limb.
    const fn add_loose(self, rhs: Self) -> Self {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = rhs.0;
        Self([a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4])
    }

    pub(crate) const fn sub(self, rhs: Self) -> Self {
        // sub5: bias by 16p. Both inputs satisfy AddBound (< 8R per limb,
        // R = RADIX), so each bias limb exceeds b and a + bias < 24R.
        // Thus subtraction cannot borrow and carries are at most 23.
        const P16_0: u64 = 16 * (RADIX - 19);
        const P16_REST: u64 = 16 * MASK51;
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = rhs.0;
        let d0 = a0 + P16_0 - b0;
        let d1 = a1 + P16_REST - b1;
        let d2 = a2 + P16_REST - b2;
        let d3 = a3 + P16_REST - b3;
        let d4 = a4 + P16_REST - b4;
        // carriedParallel uses the original differences for all five
        // carries. Even the folded limb is < R + 23 * 19 (sub5_bounds).
        Self([
            (d0 & MASK51) + (d4 >> 51) * 19,
            (d1 & MASK51) + (d0 >> 51),
            (d2 & MASK51) + (d1 >> 51),
            (d3 & MASK51) + (d2 >> 51),
            (d4 & MASK51) + (d3 >> 51),
        ])
    }

    // mul5Raw on AddBound inputs has coefficient sums 77, 59, 41, 23, 5.
    // Each product before weighting is < 2^108, so raw limbs are < 2^115
    // (FitsU121), and carryStep returns Weak by mul5_bounds.
    pub(crate) fn mul(self, rhs: Self) -> Self {
        let [s0, s1, s2, s3, s4] = self.0;
        let [o0, o1, o2, o3, o4] = rhs.0;
        let a0 = u128::from(s0);
        let a1 = u128::from(s1);
        let a2 = u128::from(s2);
        let a3 = u128::from(s3);
        let a4 = u128::from(s4);

        let b0 = u128::from(o0);
        let b1 = u128::from(o1);
        let b2 = u128::from(o2);
        let b3 = u128::from(o3);
        let b4 = u128::from(o4);

        let b1_19 = b1 * 19;
        let b2_19 = b2 * 19;
        let b3_19 = b3 * 19;
        let b4_19 = b4 * 19;

        let t0 = a0 * b0 + a1 * b4_19 + a2 * b3_19 + a3 * b2_19 + a4 * b1_19;
        let mut t1 = a0 * b1 + a1 * b0 + a2 * b4_19 + a3 * b3_19 + a4 * b2_19;
        let mut t2 = a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4_19 + a4 * b3_19;
        let mut t3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4_19;
        let mut t4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0;

        t1 += t0 >> 51;
        let mut r0 = u128_low51(t0);
        t2 += t1 >> 51;
        let mut r1 = u128_low51(t1);
        t3 += t2 >> 51;
        let r2 = u128_low51(t2);
        t4 += t3 >> 51;
        let r3 = u128_low51(t3);
        // Incoming carries are < 2^64, so t4 < 6 * 2^108. Its carry
        // fits u64 and the fold is < RADIX + 19 * 6 * 2^57 < 2^64.
        let carry = u128_lo(t4 >> 51);
        let r4 = u128_low51(t4);

        r0 += carry * 19;
        r1 += r0 >> 51;
        r0 &= MASK51;

        Self([r0, r1, r2, r3, r4])
    }

    pub(crate) fn sq(self) -> Self {
        self.mul(self)
    }

    // mulA24: AddBound times A24 is < 2^71. Even including the incoming
    // carry each sum is < 2^72, so the fold adds < 19 * 2^21 to limb 0.
    fn mul_a24(self) -> Self {
        const A24: u128 = 121_665;
        let [s0, s1, s2, s3, s4] = self.0;
        let t0 = u128::from(s0) * A24;
        let t1 = u128::from(s1) * A24 + (t0 >> 51);
        let t2 = u128::from(s2) * A24 + (t1 >> 51);
        let t3 = u128::from(s3) * A24 + (t2 >> 51);
        let t4 = u128::from(s4) * A24 + (t3 >> 51);

        let mut r0 = u128_low51(t0) + u128_lo(t4 >> 51) * 19;
        let r1 = u128_low51(t1) + (r0 >> 51);
        r0 &= MASK51;
        Self([r0, r1, u128_low51(t2), u128_low51(t3), u128_low51(t4)])
    }

    fn pow2k(mut self, mut k: u32) -> Self {
        while k > 0 {
            self = self.sq();
            k -= 1;
        }
        self
    }

    /// Compute `self^(p - 2) mod p` (multiplicative inverse in `GF(2^255 - 19)`).
    pub(crate) fn invert(self) -> Self {
        let mut t0 = self.sq();
        let mut t1 = t0.sq().sq();
        let mut t2 = self.mul(t1);
        let mut t3 = t0.mul(t2);
        let mut t4 = t3.sq();
        let mut t5 = t2.mul(t4);
        let mut t6 = t5.pow2k(5).mul(t5);
        let mut t7 = t6.pow2k(10).mul(t6);
        let mut t8 = t7.pow2k(20).mul(t7);
        let mut t9 = t8.pow2k(10).mul(t6);
        let mut t10 = t9.pow2k(50).mul(t9);
        let mut t11 = t10.pow2k(100).mul(t10);
        let mut t12 = t11.pow2k(50).mul(t9);
        let inverse = t12.pow2k(5).mul(t3);
        for value in [
            &mut t0, &mut t1, &mut t2, &mut t3, &mut t4, &mut t5, &mut t6, &mut t7, &mut t8,
            &mut t9, &mut t10, &mut t11, &mut t12,
        ] {
            value.wipe();
        }
        inverse
    }

    /// Canonical little-endian encoding modulo `2^255 - 19`.
    pub(crate) fn to_bytes(self) -> [u8; 32] {
        // carry_bounds gives Tight limbs after two sequential passes.
        // Thus reduceTight's final q is a bit and one subtraction suffices.
        let [mut h0, mut h1, mut h2, mut h3, mut h4] = self.reduce_weak().reduce_weak().0;

        // Subtract p if h >= p (constant-time with optimization barrier).
        let mut q = (h0 + 19) >> 51;
        q = (h1 + q) >> 51;
        q = (h2 + q) >> 51;
        q = (h3 + q) >> 51;
        q = core::hint::black_box((h4 + q) >> 51);

        h0 += 19 * q;
        h1 += h0 >> 51;
        h0 &= MASK51;
        h2 += h1 >> 51;
        h1 &= MASK51;
        h3 += h2 >> 51;
        h2 &= MASK51;
        h4 += h3 >> 51;
        h3 &= MASK51;
        h4 &= MASK51;

        let [w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7] = (h0 | (h1 << 51)).to_le_bytes();
        let [w1_0, w1_1, w1_2, w1_3, w1_4, w1_5, w1_6, w1_7] =
            ((h1 >> 13) | (h2 << 38)).to_le_bytes();
        let [w2_0, w2_1, w2_2, w2_3, w2_4, w2_5, w2_6, w2_7] =
            ((h2 >> 26) | (h3 << 25)).to_le_bytes();
        let [w3_0, w3_1, w3_2, w3_3, w3_4, w3_5, w3_6, w3_7] =
            ((h3 >> 39) | (h4 << 12)).to_le_bytes();
        [
            w0_0, w0_1, w0_2, w0_3, w0_4, w0_5, w0_6, w0_7, w1_0, w1_1, w1_2, w1_3, w1_4, w1_5,
            w1_6, w1_7, w2_0, w2_1, w2_2, w2_3, w2_4, w2_5, w2_6, w2_7, w3_0, w3_1, w3_2, w3_3,
            w3_4, w3_5, w3_6, w3_7,
        ]
    }
}

#[inline]
fn cswap(swap: u64, a: &mut Fe, b: &mut Fe) {
    let mask = core::hint::black_box(0u64.wrapping_sub(swap));
    let [mut a0, mut a1, mut a2, mut a3, mut a4] = a.0;
    let [mut b0, mut b1, mut b2, mut b3, mut b4] = b.0;
    let x0 = mask & (a0 ^ b0);
    a0 ^= x0;
    b0 ^= x0;
    let x1 = mask & (a1 ^ b1);
    a1 ^= x1;
    b1 ^= x1;
    let x2 = mask & (a2 ^ b2);
    a2 ^= x2;
    b2 ^= x2;
    let x3 = mask & (a3 ^ b3);
    a3 ^= x3;
    b3 ^= x3;
    let x4 = mask & (a4 ^ b4);
    a4 ^= x4;
    b4 ^= x4;
    a.0 = [a0, a1, a2, a3, a4];
    b.0 = [b0, b1, b2, b3, b4];
}

/// RFC 7748 X25519 scalar multiplication (`scalar * u_coord` on Curve25519) in constant time.
///
/// Applies RFC 7748 §5 clamping to `scalar` and clears bit 255 of `u_coord`. For key agreement
/// where low-order peer keys must be refused, prefer [`x25519_checked`].
#[must_use]
pub fn x25519(mut scalar: [u8; 32], u_coord: [u8; 32]) -> [u8; 32] {
    ladder(&mut scalar, u_coord)
}

// RFC 7748 §5 and RFC 8032 §5.1.5 clear and set the same scalar bits.
pub(crate) fn clamp_scalar(scalar: &mut [u8; 32]) {
    let [lo, .., hi] = scalar;
    *lo &= 248;
    *hi = (*hi & 127) | 64;
}

// Borrow each entry point's scalar so the final wipe covers the original argument.
fn ladder(scalar: &mut [u8; 32], u_coord: [u8; 32]) -> [u8; 32] {
    clamp_scalar(scalar);

    let x_1 = Fe::from_bytes(&u_coord);
    let mut x_2 = Fe::ONE;
    let mut z_2 = Fe::ZERO;
    let mut x_3 = x_1;
    let mut z_3 = Fe::ONE;
    let mut swap = 0u64;

    let mut t = 255usize;
    while t > 0 {
        t -= 1;
        let byte = scalar.get(t >> 3).copied().unwrap_or(0);
        let k_t = u64::from((byte >> (t & 7)) & 1);
        swap ^= k_t;
        cswap(swap, &mut x_2, &mut x_3);
        cswap(swap, &mut z_2, &mut z_3);
        swap = k_t;

        let mut a = x_2.add_loose(z_2);
        let mut aa = a.sq();
        let mut b = x_2.sub(z_2);
        let mut bb = b.sq();
        let mut e = aa.sub(bb);
        let mut c = x_3.add_loose(z_3);
        let mut d = x_3.sub(z_3);
        let mut da = d.mul(a);
        let mut cb = c.mul(b);
        x_3 = da.add_loose(cb).sq();
        z_3 = x_1.mul(da.sub(cb).sq());
        x_2 = aa.mul(bb);
        z_2 = e.mul(aa.add_loose(e.mul_a24()));
        for value in [&mut a, &mut aa, &mut b, &mut bb, &mut e, &mut c, &mut d, &mut da, &mut cb] {
            value.wipe();
        }
    }

    cswap(swap, &mut x_2, &mut x_3);
    cswap(swap, &mut z_2, &mut z_3);

    zeroize_bytes(scalar);
    let mut inverse = z_2.invert();
    let mut affine = x_2.mul(inverse);
    inverse.wipe();
    let out = affine.to_bytes();
    for coord in [&mut x_2, &mut z_2, &mut x_3, &mut z_3, &mut affine] {
        coord.wipe();
    }
    out
}

/// Derive the 32-byte X25519 public key from a 32-byte secret key
/// (`x25519(secret, X25519_BASEPOINT)`).
#[inline]
#[must_use]
pub fn x25519_public_key(mut secret: [u8; 32]) -> [u8; 32] {
    ladder(&mut secret, X25519_BASEPOINT)
}

/// RFC 7748 X25519 Diffie-Hellman key agreement that refuses the all-zero low-order shared secret
/// in constant time (RFC 7748 §6.1).
pub fn x25519_checked(
    mut scalar: [u8; 32],
    peer_public: [u8; 32],
) -> Result<[u8; 32], WeakSharedSecret> {
    let mut shared = ladder(&mut scalar, peer_public);
    if ct_eq_bytes(&shared, &[0u8; 32]).declassify_bool() {
        zeroize_bytes(&mut shared);
        return Err(WeakSharedSecret);
    }
    Ok(shared)
}

#[cfg(test)]
mod tests {
    use super::{
        Fe, MASK51, RADIX, WeakSharedSecret, X25519_BASEPOINT, ladder, x25519, x25519_checked,
        x25519_public_key,
    };
    use crate::decode_hex;

    #[test]
    fn sub5_carries_in_parallel_at_add_bound() {
        const M: u64 = (1u64 << 54) - 1;
        let a = Fe([0, M, 0, M, 0]);
        let b = Fe([M, 0, M, 0, M]);
        // Alternating differences carry 7 and 23. A sequential pass would
        // propagate the overflow of the receiving limb a second time.
        let ab = a.sub(b);
        let ba = b.sub(a);
        assert_eq!(ab.0, [RADIX - 170, RADIX - 10, RADIX + 8, RADIX - 10, RADIX + 8]);
        assert_eq!(ba.0, [RADIX + 132, RADIX + 8, RADIX - 10, RADIX + 8, RADIX - 10]);
        assert_eq!(ab.add(ba).to_bytes(), [0; 32]);

        let weak = Fe([(1u64 << 52) - 1; 5]);
        assert_eq!(weak.add_loose(weak).0, [(1u64 << 53) - 2; 5]);
        let max = Fe([M; 5]);
        for result in [max.sq(), max.mul_a24()] {
            assert!(result.0.iter().all(|&limb| limb < 1u64 << 52));
        }
    }

    #[test]
    fn sequential_carry_and_canonical_reduction_boundaries() {
        let max = Fe([(1u64 << 63) - 1; 5]);
        let first = max.reduce_weak();
        assert_eq!(first.0, [MASK51 + 4096 * 19, 4094, 4095, 4095, 4095]);
        assert_eq!(first.reduce_weak().0, [4096 * 19 - 1, 4095, 4095, 4095, 4095]);

        let p = Fe([RADIX - 19, MASK51, MASK51, MASK51, MASK51]);
        assert_eq!(p.to_bytes(), [0; 32]);
        let mut below = [0xff; 32];
        below[0] = 0xec;
        below[31] = 0x7f;
        assert_eq!(p.sub(Fe::ONE).to_bytes(), below);
        let mut eighteen = [0; 32];
        eighteen[0] = 18;
        assert_eq!(Fe([MASK51; 5]).to_bytes(), eighteen);
    }

    #[test]
    fn ladder_wipes_scalar_before_peer_validation() {
        let mut scalar = [0xff; 32];
        let mut clamped = scalar;
        clamped[0] = 248;
        clamped[31] = 127;
        assert_eq!(ladder(&mut scalar, X25519_BASEPOINT), x25519_public_key(clamped));
        assert_eq!(scalar, [0; 32]);

        let mut one = [0; 32];
        one[0] = 1;
        let mut weak_scalar = clamped;
        assert_eq!(ladder(&mut weak_scalar, one), [0; 32]);
        assert_eq!(weak_scalar, [0; 32]);
        assert_eq!(x25519_checked(clamped, one), Err(WeakSharedSecret));
    }

    #[test]
    fn rfc7748_test_vectors() {
        // RFC 7748 §5.2 Vector 1
        let s1 = decode_hex::<32>(
            b"a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
        );
        let u1 = decode_hex::<32>(
            b"e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
        );
        let out1 = decode_hex::<32>(
            b"c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
        );
        assert_eq!(x25519(s1, u1), out1);

        // RFC 7748 §5.2 Vector 2
        let s2 = decode_hex::<32>(
            b"4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
        );
        let u2 = decode_hex::<32>(
            b"e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
        );
        let out2 = decode_hex::<32>(
            b"95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957",
        );
        assert_eq!(x25519(s2, u2), out2);

        // RFC 7748 §5.2 1,000-iteration test
        let mut k = X25519_BASEPOINT;
        let mut u = X25519_BASEPOINT;
        for _ in 0..1000 {
            let next = x25519(k, u);
            u = k;
            k = next;
        }
        assert_eq!(
            k,
            decode_hex::<32>(
                b"684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"
            )
        );

        // RFC 7748 §6.1 Alice/Bob DH key agreement
        let alice_priv = decode_hex::<32>(
            b"77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a",
        );
        let alice_pub_expected = decode_hex::<32>(
            b"8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a",
        );
        let bob_priv = decode_hex::<32>(
            b"5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb",
        );
        let bob_pub_expected = decode_hex::<32>(
            b"de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f",
        );
        let shared_expected = decode_hex::<32>(
            b"4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742",
        );

        let alice_pub = x25519_public_key(alice_priv);
        let bob_pub = x25519_public_key(bob_priv);
        assert_eq!(alice_pub, alice_pub_expected);
        assert_eq!(bob_pub, bob_pub_expected);
        assert_eq!(x25519_checked(alice_priv, bob_pub), Ok(shared_expected));
        assert_eq!(x25519_checked(bob_priv, alice_pub), Ok(shared_expected));

        // All-zero low-order point is rejected.
        assert_eq!(x25519_checked(alice_priv, [0u8; 32]), Err(WeakSharedSecret));
    }
}
