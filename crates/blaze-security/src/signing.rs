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
pub(crate) use blaze_ed25519::{scrub_bytes, scrub_u64s};
pub use blaze_ed25519::{Encoding, Refused, VerifyingKey, verify, verify_parts};

pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= core::hint::black_box(a[i] ^ b[i]);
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

#[inline]
const fn load8_le(b: &[u8; 32], at: usize) -> u64 {
    u64::from_le_bytes([
        b[at],
        b[at + 1],
        b[at + 2],
        b[at + 3],
        b[at + 4],
        b[at + 5],
        b[at + 6],
        b[at + 7],
    ])
}

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

#[inline]
const fn carry_wide(c: [u128; 5]) -> Fe {
    let c1 = c[1] + (c[0] >> 51);
    let c2 = c[2] + (c1 >> 51);
    let c3 = c[3] + (c2 >> 51);
    let c4 = c[4] + (c3 >> 51);
    let l0 = (c[0] & MASK51_128) + (c4 >> 51) * 19;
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
        Fe([
            load8_le(bytes, 0) & MASK51,
            (load8_le(bytes, 6) >> 3) & MASK51,
            (load8_le(bytes, 12) >> 6) & MASK51,
            (load8_le(bytes, 19) >> 1) & MASK51,
            (load8_le(bytes, 24) >> 12) & MASK51,
        ])
    }

    const fn carried(&self) -> Fe {
        let mut l = self.0;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        l[2] += l[1] >> 51;
        l[1] &= MASK51;
        l[3] += l[2] >> 51;
        l[2] &= MASK51;
        l[4] += l[3] >> 51;
        l[3] &= MASK51;
        l[0] += (l[4] >> 51) * 19;
        l[4] &= MASK51;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        Fe(l)
    }

    const fn to_bytes(&self) -> [u8; 32] {
        let mut l = self.carried().0;
        let mut q = (l[0] + 19) >> 51;
        q = (l[1] + q) >> 51;
        q = (l[2] + q) >> 51;
        q = (l[3] + q) >> 51;
        q = (l[4] + q) >> 51;
        l[0] += 19 * q;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        l[2] += l[1] >> 51;
        l[1] &= MASK51;
        l[3] += l[2] >> 51;
        l[2] &= MASK51;
        l[4] += l[3] >> 51;
        l[3] &= MASK51;
        l[4] &= MASK51;
        let words = [
            l[0] | (l[1] << 51),
            (l[1] >> 13) | (l[2] << 38),
            (l[2] >> 26) | (l[3] << 25),
            (l[3] >> 39) | (l[4] << 12),
        ];
        let mut out = [0u8; 32];
        let mut i = 0;
        while i < 4 {
            let b = words[i].to_le_bytes();
            out[8 * i] = b[0];
            out[8 * i + 1] = b[1];
            out[8 * i + 2] = b[2];
            out[8 * i + 3] = b[3];
            out[8 * i + 4] = b[4];
            out[8 * i + 5] = b[5];
            out[8 * i + 6] = b[6];
            out[8 * i + 7] = b[7];
            i += 1;
        }
        out
    }

    const fn add(&self, rhs: &Fe) -> Fe {
        Fe([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
        .carried()
    }

    const fn sub(&self, rhs: &Fe) -> Fe {
        const P4_0: u64 = 4 * ((1u64 << 51) - 19);
        const P4_REST: u64 = 4 * ((1u64 << 51) - 1);
        let r = rhs.carried().0;
        Fe([
            (self.0[0] + P4_0) - r[0],
            (self.0[1] + P4_REST) - r[1],
            (self.0[2] + P4_REST) - r[2],
            (self.0[3] + P4_REST) - r[3],
            (self.0[4] + P4_REST) - r[4],
        ])
        .carried()
    }

    const fn mul(&self, rhs: &Fe) -> Fe {
        let a = self.0;
        let b = rhs.0;
        let (b1_19, b2_19, b3_19, b4_19) = (b[1] * 19, b[2] * 19, b[3] * 19, b[4] * 19);
        carry_wide([
            wide(a[0]) * wide(b[0])
                + wide(a[4]) * wide(b1_19)
                + wide(a[3]) * wide(b2_19)
                + wide(a[2]) * wide(b3_19)
                + wide(a[1]) * wide(b4_19),
            wide(a[1]) * wide(b[0])
                + wide(a[0]) * wide(b[1])
                + wide(a[4]) * wide(b2_19)
                + wide(a[3]) * wide(b3_19)
                + wide(a[2]) * wide(b4_19),
            wide(a[2]) * wide(b[0])
                + wide(a[1]) * wide(b[1])
                + wide(a[0]) * wide(b[2])
                + wide(a[4]) * wide(b3_19)
                + wide(a[3]) * wide(b4_19),
            wide(a[3]) * wide(b[0])
                + wide(a[2]) * wide(b[1])
                + wide(a[1]) * wide(b[2])
                + wide(a[0]) * wide(b[3])
                + wide(a[4]) * wide(b4_19),
            wide(a[4]) * wide(b[0])
                + wide(a[3]) * wide(b[1])
                + wide(a[2]) * wide(b[2])
                + wide(a[1]) * wide(b[3])
                + wide(a[0]) * wide(b[4]),
        ])
    }

    const fn square(&self) -> Fe {
        let a = self.0;
        let (a3_19, a4_19) = (a[3] * 19, a[4] * 19);
        let (d0, d1, d2) = (a[0] * 2, a[1] * 2, a[2] * 2);
        carry_wide([
            wide(a[0]) * wide(a[0]) + wide(d1) * wide(a4_19) + wide(d2) * wide(a3_19),
            wide(a[3]) * wide(a3_19) + wide(d0) * wide(a[1]) + wide(d2) * wide(a4_19),
            wide(a[1]) * wide(a[1]) + wide(d0) * wide(a[2]) + wide(a[4] * 2) * wide(a3_19),
            wide(a[4]) * wide(a4_19) + wide(d0) * wide(a[3]) + wide(d1) * wide(a[2]),
            wide(a[2]) * wide(a[2]) + wide(d0) * wide(a[4]) + wide(d1) * wide(a[3]),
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
        Fe([
            (if_zero.0[0] & !mask) | (if_one.0[0] & mask),
            (if_zero.0[1] & !mask) | (if_one.0[1] & mask),
            (if_zero.0[2] & !mask) | (if_one.0[2] & mask),
            (if_zero.0[3] & !mask) | (if_one.0[3] & mask),
            (if_zero.0[4] & !mask) | (if_one.0[4] & mask),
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
        let mut bit = 256usize;
        while bit > 0 {
            bit -= 1;
            acc = acc.add(&acc);
            let added = acc.add(&base);
            let b = u64::from((scalar[bit / 8] >> (bit % 8)) & 1);
            let mask = core::hint::black_box(0u64.wrapping_sub(b));
            acc = ExtPoint::ct_select(mask, &acc, &added);
        }
        // Only the affine encoding is public. Clear the projective scale and coordinates.
        let mut z_inv = acc.z.invert();
        let x = acc.x.mul(&z_inv).to_bytes();
        let mut y = acc.y.mul(&z_inv).to_bytes();
        y[31] |= (x[0] & 1) << 7;
        scrub_u64s(&mut z_inv.0);
        scrub_u64s(&mut acc.x.0);
        scrub_u64s(&mut acc.y.0);
        scrub_u64s(&mut acc.z.0);
        scrub_u64s(&mut acc.t.0);
        y
    }
}

const SCALAR_L: [u64; 4] =
    [0x5812_631a_5cf5_d3ed, 0x14de_f9de_a2f7_9cd6, 0, 0x1000_0000_0000_0000];

// The nonce lives across the second message pass. Clear it even on unwind.
struct SecretScalar([u64; 4]);

impl Drop for SecretScalar {
    fn drop(&mut self) {
        scrub_u64s(&mut self.0);
    }
}

#[inline]
fn sub_4(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut borrow = false;
    let mut i = 0;
    while i < 4 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
        out[i] = d2;
        borrow = b1 | b2;
        i += 1;
    }
    (out, borrow)
}

fn reduce_512_mod_l(bytes: &[u8; 64]) -> [u64; 4] {
    let mut rem = [0u64; 4];
    let mut bit = 512usize;
    while bit > 0 {
        bit -= 1;
        let incoming = u64::from((bytes[bit / 8] >> (bit % 8)) & 1);
        rem = [
            (rem[0] << 1) | incoming,
            (rem[1] << 1) | (rem[0] >> 63),
            (rem[2] << 1) | (rem[1] >> 63),
            (rem[3] << 1) | (rem[2] >> 63),
        ];
        let (subbed, borrow) = sub_4(&rem, &SCALAR_L);
        let mask = core::hint::black_box(0u64.wrapping_sub(u64::from(!borrow)));
        rem = [
            (rem[0] & !mask) | (subbed[0] & mask),
            (rem[1] & !mask) | (subbed[1] & mask),
            (rem[2] & !mask) | (subbed[2] & mask),
            (rem[3] & !mask) | (subbed[3] & mask),
        ];
    }
    rem
}

#[inline]
fn scalar_from_32(bytes: &[u8; 32]) -> [u64; 4] {
    [
        load8_le(bytes, 0),
        load8_le(bytes, 8),
        load8_le(bytes, 16),
        load8_le(bytes, 24),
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
    let mut wide_sum = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let acc = wide(wide_sum[i + j]) + wide(k[i]) * wide(a[j]) + carry;
            wide_sum[i + j] = lo64(acc);
            carry = acc >> 64;
        }
        wide_sum[i + 4] = lo64(wide(wide_sum[i + 4]) + carry);
    }
    let mut carry = 0u128;
    for i in 0..4 {
        let acc = wide(wide_sum[i]) + wide(r[i]) + carry;
        wide_sum[i] = lo64(acc);
        carry = acc >> 64;
    }
    for slot in &mut wide_sum[4..8] {
        let acc = wide(*slot) + carry;
        *slot = lo64(acc);
        carry = acc >> 64;
    }
    let mut bytes64 = [0u8; 64];
    for (slot, &word) in bytes64.chunks_exact_mut(8).zip(wide_sum.iter()) {
        slot.copy_from_slice(&word.to_le_bytes());
    }
    scrub_u64s(&mut wide_sum);
    let result = scalar_to_32(&reduce_512_mod_l(&bytes64));
    scrub_bytes(&mut bytes64);
    result
}

/// Deterministic RFC 8032 Ed25519 signing keypair derived from a 32-byte secret seed.
///
/// [`Drop`] overwrites the two secret fields. This cannot guarantee erasure of copies
/// created by moves or compiler temporaries. [`fmt::Debug`] prints only public data.
pub struct Ed25519SigningKey {
    public_key: [u8; 32],
    clamped_scalar: [u8; 32],
    nonce_prefix: [u8; 32],
}

impl Drop for Ed25519SigningKey {
    fn drop(&mut self) {
        scrub_bytes(&mut self.clamped_scalar);
        scrub_bytes(&mut self.nonce_prefix);
    }
}

impl fmt::Debug for Ed25519SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Ed25519SigningKey(pub={:02x}{:02x}{:02x}{:02x}..)",
            self.public_key[0], self.public_key[1], self.public_key[2], self.public_key[3]
        )
    }
}

impl Ed25519SigningKey {
    /// Derives an Ed25519 signing keypair from a 32-byte secret seed (RFC 8032 section 5.1.5).
    /// The caller remains responsible for clearing its own copy of the seed.
    #[must_use]
    pub fn from_seed(mut seed: [u8; 32]) -> Self {
        let mut h = Sha512::new();
        h.update(&seed);
        scrub_bytes(&mut seed);
        let mut digest = h.finalize_and_clear();
        let mut key = Self {
            public_key: [0; 32],
            clamped_scalar: [0; 32],
            nonce_prefix: [0; 32],
        };
        key.clamped_scalar.copy_from_slice(&digest[..32]);
        key.clamped_scalar[0] &= 248;
        key.clamped_scalar[31] &= 127;
        key.clamped_scalar[31] |= 64;
        key.nonce_prefix.copy_from_slice(&digest[32..]);
        scrub_bytes(&mut digest);
        key.public_key = ExtPoint::encoded_base_multiple(&key.clamped_scalar);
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
        h1.update(&self.nonce_prefix);
        for part in parts {
            h1.update(part);
        }
        let mut r_digest = h1.finalize_and_clear();
        let r_limbs = SecretScalar(reduce_512_mod_l(&r_digest));
        scrub_bytes(&mut r_digest);
        let mut r_bytes_scalar = scalar_to_32(&r_limbs.0);
        let r_point = ExtPoint::encoded_base_multiple(&r_bytes_scalar);
        scrub_bytes(&mut r_bytes_scalar);

        let mut h2 = Sha512::new();
        h2.update(&r_point);
        h2.update(&self.public_key);
        for part in parts {
            h2.update(part);
        }
        let k_limbs = reduce_512_mod_l(&h2.finalize());
        let a_limbs = SecretScalar(scalar_from_32(&self.clamped_scalar));
        let s_bytes = mul_add_mod_l(&r_limbs.0, &k_limbs, &a_limbs.0);

        let mut sig = [0u8; 64];
        sig[0..32].copy_from_slice(&r_point);
        sig[32..64].copy_from_slice(&s_bytes);
        sig
    }
}
