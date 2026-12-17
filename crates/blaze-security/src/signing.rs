//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, RFC 8032 Ed25519 signing
//! paired with strict verification from [`blaze_ed25519`].
//!
//! - Uses `blaze_ed25519::sha512::Sha512` for SHA-512 key expansion, deterministic nonce
//!   derivation, and challenge hashing.
//! - Uses fixed iteration counts and masked selection for secret scalars. Constant-time
//!   execution still depends on generated code and the target processor.
//! - Scrubs key fields on [`Drop`] on a best-effort basis and redacts [`core::fmt::Debug`] output.
//! - Verification always delegates directly to [`blaze_ed25519::VerifyingKey`] (strict RFC 8032
//!   cofactorless verification refusing small-order, mixed-order, non-canonical, and malleable
//!   signatures).

#![blaze::sans_io]

use core::fmt;

use blaze_ed25519::sha512::Sha512;
pub use blaze_ed25519::{Encoding, Refused, VerifyingKey, verify, verify_parts};
use bstd::Secret;
use bstd::secret::{self, Zeroize};

pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for (&left, &right) in a.iter().zip(b) {
        diff |= core::hint::black_box(left ^ right);
    }
    core::hint::black_box(diff) == 0
}

pub(crate) fn ct_is_zero_32(a: &[u8; 32]) -> bool {
    ct_eq_32(a, &[0; 32])
}

const MASK51: u64 = (1u64 << 51) - 1;
const MASK51_128: u128 = (1u128 << 51) - 1;

#[inline]
const fn lo64(x: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = x.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
const fn wide(x: u64) -> u128 {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = x.to_le_bytes();
    u128::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7, 0, 0, 0, 0, 0, 0, 0, 0])
}

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

#[inline]
const fn carry_wide(c: [u128; 5]) -> Fe {
    let [c0, c1, c2, c3, c4] = c;
    let c1 = c1 + (c0 >> 51);
    let c2 = c2 + (c1 >> 51);
    let c3 = c3 + (c2 >> 51);
    let c4 = c4 + (c3 >> 51);
    let l0 = (c0 & MASK51_128) + (c4 >> 51) * 19;
    let l1 = (c1 & MASK51_128) + (l0 >> 51);
    Fe([
        lo64(l0 & MASK51_128),
        lo64(l1),
        lo64(c2 & MASK51_128),
        lo64(c3 & MASK51_128),
        lo64(c4 & MASK51_128),
    ])
}

impl Fe {
    const ZERO: Fe = Fe([0; 5]);
    const ONE: Fe = Fe([1, 0, 0, 0, 0]);

    const fn from_bytes(bytes: &[u8; 32]) -> Fe {
        let [a, b, c, d] = scalar_from_32(bytes);
        Fe([
            a & MASK51,
            ((a >> 51) | (b << 13)) & MASK51,
            ((b >> 38) | (c << 26)) & MASK51,
            ((c >> 25) | (d << 39)) & MASK51,
            (d >> 12) & MASK51,
        ])
    }

    const fn carried(&self) -> Fe {
        let [mut l0, mut l1, mut l2, mut l3, mut l4] = self.0;
        l1 += l0 >> 51;
        l0 &= MASK51;
        l2 += l1 >> 51;
        l1 &= MASK51;
        l3 += l2 >> 51;
        l2 &= MASK51;
        l4 += l3 >> 51;
        l3 &= MASK51;
        l0 += (l4 >> 51) * 19;
        l4 &= MASK51;
        l1 += l0 >> 51;
        l0 &= MASK51;
        Fe([l0, l1, l2, l3, l4])
    }

    fn to_bytes(&self) -> [u8; 32] {
        let [mut l0, mut l1, mut l2, mut l3, mut l4] = self.carried().0;
        let mut q = (l0 + 19) >> 51;
        q = (l1 + q) >> 51;
        q = (l2 + q) >> 51;
        q = (l3 + q) >> 51;
        q = (l4 + q) >> 51;
        l0 += 19 * q;
        l1 += l0 >> 51;
        l0 &= MASK51;
        l2 += l1 >> 51;
        l1 &= MASK51;
        l3 += l2 >> 51;
        l2 &= MASK51;
        l4 += l3 >> 51;
        l3 &= MASK51;
        l4 &= MASK51;
        let words = [
            l0 | (l1 << 51),
            (l1 >> 13) | (l2 << 38),
            (l2 >> 26) | (l3 << 25),
            (l3 >> 39) | (l4 << 12),
        ];
        scalar_to_32(&words)
    }

    const fn add(&self, rhs: &Fe) -> Fe {
        let [l0, l1, l2, l3, l4] = self.0;
        let [r0, r1, r2, r3, r4] = rhs.0;
        Fe([l0 + r0, l1 + r1, l2 + r2, l3 + r3, l4 + r4]).carried()
    }

    const fn sub(&self, rhs: &Fe) -> Fe {
        const P4_0: u64 = 4 * ((1u64 << 51) - 19);
        const P4_REST: u64 = 4 * ((1u64 << 51) - 1);
        let [l0, l1, l2, l3, l4] = self.0;
        let [r0, r1, r2, r3, r4] = rhs.carried().0;
        Fe([
            (l0 + P4_0) - r0,
            (l1 + P4_REST) - r1,
            (l2 + P4_REST) - r2,
            (l3 + P4_REST) - r3,
            (l4 + P4_REST) - r4,
        ])
        .carried()
    }

    const fn mul(&self, rhs: &Fe) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = rhs.0;
        let (b1_19, b2_19, b3_19, b4_19) = (b1 * 19, b2 * 19, b3 * 19, b4 * 19);
        carry_wide([
            wide(a0) * wide(b0)
                + wide(a4) * wide(b1_19)
                + wide(a3) * wide(b2_19)
                + wide(a2) * wide(b3_19)
                + wide(a1) * wide(b4_19),
            wide(a1) * wide(b0)
                + wide(a0) * wide(b1)
                + wide(a4) * wide(b2_19)
                + wide(a3) * wide(b3_19)
                + wide(a2) * wide(b4_19),
            wide(a2) * wide(b0)
                + wide(a1) * wide(b1)
                + wide(a0) * wide(b2)
                + wide(a4) * wide(b3_19)
                + wide(a3) * wide(b4_19),
            wide(a3) * wide(b0)
                + wide(a2) * wide(b1)
                + wide(a1) * wide(b2)
                + wide(a0) * wide(b3)
                + wide(a4) * wide(b4_19),
            wide(a4) * wide(b0)
                + wide(a3) * wide(b1)
                + wide(a2) * wide(b2)
                + wide(a1) * wide(b3)
                + wide(a0) * wide(b4),
        ])
    }

    const fn square(&self) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let (a3_19, a4_19) = (a3 * 19, a4 * 19);
        let (d0, d1, d2) = (a0 * 2, a1 * 2, a2 * 2);
        carry_wide([
            wide(a0) * wide(a0) + wide(d1) * wide(a4_19) + wide(d2) * wide(a3_19),
            wide(a3) * wide(a3_19) + wide(d0) * wide(a1) + wide(d2) * wide(a4_19),
            wide(a1) * wide(a1) + wide(d0) * wide(a2) + wide(a4 * 2) * wide(a3_19),
            wide(a4) * wide(a4_19) + wide(d0) * wide(a3) + wide(d1) * wide(a2),
            wide(a2) * wide(a2) + wide(d0) * wide(a4) + wide(d1) * wide(a3),
        ])
    }

    const fn pow2k(&self, k: u32) -> Fe {
        let mut x = *self;
        let mut i = 0;
        while i < k {
            x = x.square();
            i += 1;
        }
        x
    }

    const fn invert(&self) -> Fe {
        let t0 = self.square();
        let t1 = t0.pow2k(2).mul(self);
        let t0 = t0.mul(&t1);
        let t2 = t0.square().mul(&t1);
        let t3 = t2.pow2k(5).mul(&t2);
        let t4 = t3.pow2k(10).mul(&t3);
        let t5 = t4.pow2k(20).mul(&t4);
        let t6 = t5.pow2k(10).mul(&t3);
        let t7 = t6.pow2k(50).mul(&t6);
        let t8 = t7.pow2k(100).mul(&t7);
        let t9 = t8.pow2k(50).mul(&t6);
        t9.pow2k(5).mul(&t0)
    }

    #[inline]
    const fn ct_select(mask: u64, if_zero: &Fe, if_one: &Fe) -> Fe {
        let [z0, z1, z2, z3, z4] = if_zero.0;
        let [o0, o1, o2, o3, o4] = if_one.0;
        Fe([
            (z0 & !mask) | (o0 & mask),
            (z1 & !mask) | (o1 & mask),
            (z2 & !mask) | (o2 & mask),
            (z3 & !mask) | (o3 & mask),
            (z4 & !mask) | (o4 & mask),
        ])
    }
}

const D: Fe = Fe::from_bytes(&[
    0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70,
    0x00, 0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c, 0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c,
    0x03, 0x52,
]);
const D2: Fe = D.add(&D);

const BX: Fe = Fe::from_bytes(&[
    26, 213, 37, 143, 96, 45, 86, 201, 178, 167, 37, 149, 96, 199, 44, 105, 92, 220, 214, 253, 49,
    226, 164, 192, 254, 83, 110, 205, 211, 54, 105, 33,
]);
const BY: Fe = Fe::from_bytes(&[
    88, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
    102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
]);

#[derive(Clone, Copy)]
struct ExtPoint {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl ExtPoint {
    const IDENTITY: ExtPoint = ExtPoint { x: Fe::ZERO, y: Fe::ONE, z: Fe::ONE, t: Fe::ZERO };

    fn basepoint() -> ExtPoint {
        ExtPoint { x: BX, y: BY, z: Fe::ONE, t: BX.mul(&BY) }
    }

    fn add(&self, other: &ExtPoint) -> ExtPoint {
        let a = self.y.sub(&self.x).mul(&other.y.sub(&other.x));
        let b = self.y.add(&self.x).mul(&other.y.add(&other.x));
        let c = self.t.mul(&other.t).mul(&D2);
        let d = self.z.mul(&other.z);
        let d = d.add(&d);
        let e = b.sub(&a);
        let f = d.sub(&c);
        let g = d.add(&c);
        let h = b.add(&a);
        ExtPoint { x: e.mul(&f), y: g.mul(&h), z: f.mul(&g), t: e.mul(&h) }
    }

    #[inline]
    fn ct_select(mask: u64, if_zero: &ExtPoint, if_one: &ExtPoint) -> ExtPoint {
        ExtPoint {
            x: Fe::ct_select(mask, &if_zero.x, &if_one.x),
            y: Fe::ct_select(mask, &if_zero.y, &if_one.y),
            z: Fe::ct_select(mask, &if_zero.z, &if_one.z),
            t: Fe::ct_select(mask, &if_zero.t, &if_one.t),
        }
    }

    fn encoded_base_multiple(scalar: &[u8; 32]) -> [u8; 32] {
        let base = ExtPoint::basepoint();
        let mut acc = ExtPoint::IDENTITY;
        for &byte in scalar.iter().rev() {
            for bit in (0..8).rev() {
                acc = acc.add(&acc);
                let added = acc.add(&base);
                let b = u64::from((byte >> bit) & 1);
                let mask = core::hint::black_box(0u64.wrapping_sub(b));
                acc = ExtPoint::ct_select(mask, &acc, &added);
            }
        }
        // Only the affine encoding is public. Clear the projective scale and coordinates.
        let mut z_inv = acc.z.invert();
        let x = acc.x.mul(&z_inv).to_bytes();
        let mut y = acc.y.mul(&z_inv).to_bytes();
        let [x0, ..] = x;
        let [.., y31] = &mut y;
        *y31 |= (x0 & 1) << 7;
        z_inv.0.zeroize();
        acc.x.0.zeroize();
        acc.y.0.zeroize();
        acc.z.0.zeroize();
        acc.t.0.zeroize();
        y
    }
}

const SCALAR_L: [u64; 4] =
    [0x5812_631a_5cf5_d3ed, 0x14de_f9de_a2f7_9cd6, 0, 0x1000_0000_0000_0000];

#[inline]
fn sub_4(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut borrow = false;
    for ((slot, &left), &right) in out.iter_mut().zip(a).zip(b) {
        let (d1, b1) = left.overflowing_sub(right);
        let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
        *slot = d2;
        borrow = b1 | b2;
    }
    (out, borrow)
}

fn reduce_512_mod_l(bytes: &[u8; 64]) -> [u64; 4] {
    let mut rem = [0u64; 4];
    for &byte in bytes.iter().rev() {
        for bit in (0..8).rev() {
            let incoming = u64::from((byte >> bit) & 1);
            let [r0, r1, r2, r3] = rem;
            let shifted = [
                (r0 << 1) | incoming,
                (r1 << 1) | (r0 >> 63),
                (r2 << 1) | (r1 >> 63),
                (r3 << 1) | (r2 >> 63),
            ];
            let ([s0, s1, s2, s3], borrow) = sub_4(&shifted, &SCALAR_L);
            let [r0, r1, r2, r3] = shifted;
            let mask = core::hint::black_box(0u64.wrapping_sub(u64::from(!borrow)));
            rem = [
                (r0 & !mask) | (s0 & mask),
                (r1 & !mask) | (s1 & mask),
                (r2 & !mask) | (s2 & mask),
                (r3 & !mask) | (s3 & mask),
            ];
        }
    }
    rem
}

#[inline]
const fn scalar_from_32(b: &[u8; 32]) -> [u64; 4] {
    let [
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,
    ] = *b;
    [
        u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]),
        u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15]),
        u64::from_le_bytes([b16, b17, b18, b19, b20, b21, b22, b23]),
        u64::from_le_bytes([b24, b25, b26, b27, b28, b29, b30, b31]),
    ]
}

#[inline]
fn scalar_to_32(limbs: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (slot, &limb) in out.chunks_exact_mut(8).zip(limbs.iter()) {
        slot.copy_from_slice(&limb.to_le_bytes());
    }
    out
}

fn mul_add_mod_l(r: &[u64; 4], k: &[u64; 4], a: &[u64; 4]) -> [u8; 32] {
    let mut bytes64 = Secret::<64>::zeroed();
    secret::Secret::new([0u64; 8]).expose_mut_with(|wide_sum| {
        for (i, &ki) in k.iter().enumerate() {
            let mut carry = 0u128;
            // Four product limbs and one carry fit in every row of the 8-limb sum.
            let row = wide_sum.iter_mut().skip(i);
            for (slot, aj) in row.zip(a.iter().copied().chain([0u64])) {
                let acc = wide(*slot) + wide(ki) * wide(aj) + carry;
                *slot = lo64(acc);
                carry = acc >> 64;
            }
        }
        let mut carry = 0u128;
        for (slot, addend) in wide_sum.iter_mut().zip(r.iter().copied().chain([0u64; 4])) {
            let acc = wide(*slot) + wide(addend) + carry;
            *slot = lo64(acc);
            carry = acc >> 64;
        }
        bytes64.expose_mut_with(|bytes| {
            for (slot, &word) in bytes.chunks_exact_mut(8).zip(wide_sum.iter()) {
                slot.copy_from_slice(&word.to_le_bytes());
            }
        });
    });
    scalar_to_32(&reduce_512_mod_l(bytes64.expose()))
}

/// Deterministic RFC 8032 Ed25519 signing keypair derived from a 32-byte secret seed.
///
/// [`Drop`] overwrites the two secret fields. This cannot guarantee erasure of copies
/// created by moves or compiler temporaries. [`fmt::Debug`] prints only public data.
pub struct Ed25519SigningKey {
    public_key: [u8; 32],
    clamped_scalar: Secret<32>,
    nonce_prefix: Secret<32>,
}

impl fmt::Debug for Ed25519SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [b0, b1, b2, b3, ..] = self.public_key;
        write!(
            f,
            "Ed25519SigningKey(pub={:02x}{:02x}{:02x}{:02x}..)",
            b0, b1, b2, b3
        )
    }
}

impl Ed25519SigningKey {
    /// Derives an Ed25519 signing keypair from a 32-byte secret seed (RFC 8032 section 5.1.5).
    /// The caller remains responsible for clearing its own copy of the seed.
    #[must_use]
    pub fn from_seed(mut seed: [u8; 32]) -> Self {
        let mut h = Sha512::new();
        {
            let protected_seed = Secret::new(seed);
            seed.zeroize();
            h.update(protected_seed.expose());
        }
        let mut key = Self {
            public_key: [0; 32],
            clamped_scalar: Secret::zeroed(),
            nonce_prefix: Secret::zeroed(),
        };
        Secret::new(h.finalize_and_clear()).expose_with(|digest| {
            let (scalar, prefix) = digest.split_at(32);
            key.clamped_scalar.expose_mut_with(|bytes| {
                bytes.copy_from_slice(scalar);
                let [first, .., last] = bytes;
                *first &= 248;
                *last &= 127;
                *last |= 64;
            });
            key.nonce_prefix.expose_mut_with(|bytes| bytes.copy_from_slice(prefix));
        });
        key.public_key = key.clamped_scalar.expose_with(ExtPoint::encoded_base_multiple);
        key
    }

    /// Returns the 32-byte canonical compressed Ed25519 public key.
    #[inline]
    #[must_use]
    pub const fn public_key(&self) -> &[u8; 32] {
        &self.public_key
    }

    /// Produces a deterministic 64-byte RFC 8032 Ed25519 signature over `message`.
    #[must_use]
    pub fn sign(&self, message: &[u8]) -> [u8; 64] {
        self.sign_parts(&[message])
    }

    /// Produces a deterministic 64-byte RFC 8032 Ed25519 signature over the concatenation of
    /// `parts` without allocating or copying them.
    #[must_use]
    pub fn sign_parts(&self, parts: &[&[u8]]) -> [u8; 64] {
        let mut h1 = Sha512::new();
        h1.update(self.nonce_prefix.expose());
        for part in parts {
            h1.update(part);
        }
        // The nonce must survive the second message pass, even for multipart input.
        let r_limbs = {
            let r_digest = Secret::new(h1.finalize_and_clear());
            secret::Secret::new(r_digest.expose_with(reduce_512_mod_l))
        };
        let r_point = {
            let r_bytes_scalar = Secret::new(r_limbs.expose_with(scalar_to_32));
            r_bytes_scalar.expose_with(ExtPoint::encoded_base_multiple)
        };

        let mut h2 = Sha512::new();
        h2.update(&r_point);
        h2.update(&self.public_key);
        for part in parts {
            h2.update(part);
        }
        let k_limbs = reduce_512_mod_l(&h2.finalize());
        let a_limbs = secret::Secret::new(self.clamped_scalar.expose_with(scalar_from_32));
        let s_bytes = r_limbs.expose_with(|r| {
            a_limbs.expose_with(|a| mul_add_mod_l(r, &k_limbs, a))
        });

        let mut sig = [0u8; 64];
        for (slot, &byte) in sig.iter_mut().zip(r_point.iter().chain(&s_bytes)) {
            *slot = byte;
        }
        sig
    }
}
