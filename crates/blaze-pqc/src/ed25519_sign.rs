//! Pure `#![no_std]`, zero-`unsafe`, constant-time RFC 8032 Ed25519 signing.
//!
//! Used by `blaze-pqc::rustls_provider` (`KeyProvider`) and `blaze-remote` (`Signer`), with zero
//! dependency on `ring` or any C/assembly crate.
//!
//! Secret key material (clamped scalar `a` and nonce prefix) is redacted in `Debug` and zeroized
//! on `Drop`. Point multiplication uses a branchless constant-time double-and-add-always loop
//! over extended twisted Edwards coordinates `(X : Y : Z : T)` on `GF(2^255 - 19)`.

use core::fmt;
use core::hint::black_box;

use blaze_ed25519::sha512::Sha512;

use crate::ct::{Choice, zeroize_bytes, zeroize_u64};

const MASK51: u64 = (1u64 << 51) - 1;
const MASK51_128: u128 = (1u128 << 51) - 1;

#[inline]
const fn u128_low51(x: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = (x & MASK51_128).to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
const fn u128_low64(x: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = x.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

// ---------------------------------------------------------------------------
// Constant-time GF(2^255 - 19) field arithmetic (5x51-bit limbs)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

impl Fe {
    const ZERO: Self = Self([0, 0, 0, 0, 0]);
    const ONE: Self = Self([1, 0, 0, 0, 0]);

    const fn from_bytes(bytes: &[u8; 32]) -> Self {
        let [
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
            b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,
        ] = *bytes;
        let l0 = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
        let l1 = u64::from_le_bytes([b6, b7, b8, b9, b10, b11, b12, b13]);
        let l2 = u64::from_le_bytes([b12, b13, b14, b15, b16, b17, b18, b19]);
        let l3 = u64::from_le_bytes([b19, b20, b21, b22, b23, b24, b25, b26]);
        let l4 = u64::from_le_bytes([b24, b25, b26, b27, b28, b29, b30, b31]);
        Self([
            l0 & MASK51,
            (l1 >> 3) & MASK51,
            (l2 >> 6) & MASK51,
            (l3 >> 1) & MASK51,
            (l4 >> 12) & MASK51,
        ])
    }

    /// `d = -121665 / 121666 mod (2^255 - 19)` (RFC 8032 §5.1).
    const D: Self = Self::from_bytes(&[
        0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70,
        0x00, 0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c, 0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c,
        0x03, 0x52,
    ]);

    /// `2 * d mod p`.
    const D2: Self = Self::D.add(Self::D);

    /// Basepoint `B.x` (RFC 8032 §5.1).
    const BASE_X: Self = Self::from_bytes(&[
        0x1a, 0xd5, 0x25, 0x8f, 0x60, 0x2d, 0x56, 0xc9, 0xb2, 0xa7, 0x25, 0x95, 0x60, 0xc7, 0x2c,
        0x69, 0x5c, 0xdc, 0xd6, 0xfd, 0x31, 0xe2, 0xa4, 0xc0, 0xfe, 0x53, 0x6e, 0xcd, 0xd3, 0x36,
        0x69, 0x21,
    ]);

    /// Basepoint `B.y = 4 / 5 mod p` (RFC 8032 §5.1).
    const BASE_Y: Self = Self::from_bytes(&[
        0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
        0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
        0x66, 0x66,
    ]);

    #[inline]
    const fn reduce_weak(mut self) -> Self {
        let c0 = self.0[0] >> 51;
        self.0[0] &= MASK51;
        self.0[1] += c0;
        let c1 = self.0[1] >> 51;
        self.0[1] &= MASK51;
        self.0[2] += c1;
        let c2 = self.0[2] >> 51;
        self.0[2] &= MASK51;
        self.0[3] += c2;
        let c3 = self.0[3] >> 51;
        self.0[3] &= MASK51;
        self.0[4] += c3;
        let c4 = self.0[4] >> 51;
        self.0[4] &= MASK51;
        self.0[0] += c4 * 19;
        self
    }

    #[inline]
    const fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
        .reduce_weak()
    }

    #[inline]
    const fn sub(self, rhs: Self) -> Self {
        // Add 2*p so every limb subtraction is non-negative (inputs weakly reduced < 2^52).
        const TWO_P0: u64 = 0x000f_ffff_ffff_ffda;
        const TWO_P1234: u64 = 0x000f_ffff_ffff_fffe;
        Self([
            (self.0[0] + TWO_P0) - rhs.0[0],
            (self.0[1] + TWO_P1234) - rhs.0[1],
            (self.0[2] + TWO_P1234) - rhs.0[2],
            (self.0[3] + TWO_P1234) - rhs.0[3],
            (self.0[4] + TWO_P1234) - rhs.0[4],
        ])
        .reduce_weak()
    }

    fn mul(self, rhs: Self) -> Self {
        let [s0, s1, s2, s3, s4] = self.0;
        let [o0, o1, o2, o3, o4] = rhs.0;
        let (a0, a1, a2, a3, a4) = (
            u128::from(s0),
            u128::from(s1),
            u128::from(s2),
            u128::from(s3),
            u128::from(s4),
        );
        let (b0, b1, b2, b3, b4) = (
            u128::from(o0),
            u128::from(o1),
            u128::from(o2),
            u128::from(o3),
            u128::from(o4),
        );
        let (b1_19, b2_19, b3_19, b4_19) = (b1 * 19, b2 * 19, b3 * 19, b4 * 19);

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
        let carry = u128_low64(t4 >> 51);
        let r4 = u128_low51(t4);

        r0 += carry * 19;
        r1 += r0 >> 51;
        r0 &= MASK51;
        Self([r0, r1, r2, r3, r4])
    }

    #[inline]
    fn sq(self) -> Self {
        self.mul(self)
    }

    fn pow2k(mut self, mut k: u32) -> Self {
        while k > 0 {
            self = self.sq();
            k -= 1;
        }
        self
    }

    fn invert(self) -> Self {
        let t0 = self.sq();
        let t1 = t0.sq().sq();
        let t2 = self.mul(t1);
        let t3 = t0.mul(t2);
        let t4 = t3.sq();
        let t5 = t2.mul(t4);
        let t6 = t5.pow2k(5).mul(t5);
        let t7 = t6.pow2k(10).mul(t6);
        let t8 = t7.pow2k(20).mul(t7);
        let t9 = t8.pow2k(10).mul(t6);
        let t10 = t9.pow2k(50).mul(t9);
        let t11 = t10.pow2k(100).mul(t10);
        let t12 = t11.pow2k(50).mul(t9);
        t12.pow2k(5).mul(t3)
    }

    fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        Self([
            cond.select_u64(if_true.0[0], if_false.0[0]),
            cond.select_u64(if_true.0[1], if_false.0[1]),
            cond.select_u64(if_true.0[2], if_false.0[2]),
            cond.select_u64(if_true.0[3], if_false.0[3]),
            cond.select_u64(if_true.0[4], if_false.0[4]),
        ])
    }

    fn to_bytes(self) -> [u8; 32] {
        let [mut h0, mut h1, mut h2, mut h3, mut h4] = self.0;
        for _ in 0..2u8 {
            h1 += h0 >> 51;
            h0 &= MASK51;
            h2 += h1 >> 51;
            h1 &= MASK51;
            h3 += h2 >> 51;
            h2 &= MASK51;
            h4 += h3 >> 51;
            h3 &= MASK51;
            h0 += (h4 >> 51) * 19;
            h4 &= MASK51;
        }
        let mut q = (h0 + 19) >> 51;
        q = (h1 + q) >> 51;
        q = (h2 + q) >> 51;
        q = (h3 + q) >> 51;
        q = black_box((h4 + q) >> 51);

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

// ---------------------------------------------------------------------------
// Extended Twisted Edwards Point (X : Y : Z : T) — complete unified addition
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ExtPoint {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl ExtPoint {
    const IDENTITY: Self = Self { x: Fe::ZERO, y: Fe::ONE, z: Fe::ONE, t: Fe::ZERO };

    fn basepoint() -> Self {
        let x = Fe::BASE_X;
        let y = Fe::BASE_Y;
        Self { x, y, z: Fe::ONE, t: x.mul(y) }
    }

    /// Unified complete addition (Hisil–Wong–Carter–Dawson 2008, `add-2008-hwcd-3`, a = -1).
    /// Valid for all points including `P == Q`, `P == -Q`, and identity.
    fn add(self, other: Self) -> Self {
        let a = self.y.sub(self.x).mul(other.y.sub(other.x));
        let b = self.y.add(self.x).mul(other.y.add(other.x));
        let c = self.t.mul(Fe::D2).mul(other.t);
        let d = self.z.add(self.z).mul(other.z);
        let e = b.sub(a);
        let f = d.sub(c);
        let g = d.add(c);
        let h = b.add(a);
        Self { x: e.mul(f), y: g.mul(h), z: f.mul(g), t: e.mul(h) }
    }

    /// Dedicated doubling (`dbl-2008-hwcd`, a = -1).
    fn double(self) -> Self {
        let a = self.x.sq();
        let b = self.y.sq();
        let c = self.z.sq();
        let c2 = c.add(c);
        let g = b.add(a);
        let f = b.sub(a);
        let e = self.x.add(self.y).sq().sub(g);
        let h = c2.sub(f);
        Self { x: e.mul(h), y: g.mul(f), z: f.mul(h), t: e.mul(g) }
    }

    fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        Self {
            x: Fe::ct_select(cond, if_true.x, if_false.x),
            y: Fe::ct_select(cond, if_true.y, if_false.y),
            z: Fe::ct_select(cond, if_true.z, if_false.z),
            t: Fe::ct_select(cond, if_true.t, if_false.t),
        }
    }

    /// Constant-time basepoint scalar multiplication `[scalar]B` for any 256-bit little-endian scalar.
    fn mul_basepoint_ct(scalar: &[u8; 32]) -> Self {
        let base = Self::basepoint();
        let mut acc = Self::IDENTITY;
        let mut bit = 256usize;
        while bit > 0 {
            bit -= 1;
            acc = acc.double();
            let byte = scalar.get(bit >> 3).copied().unwrap_or(0);
            let b = Choice::from_u8_nz((byte >> (bit & 7)) & 1);
            let added = acc.add(base);
            acc = Self::ct_select(b, added, acc);
        }
        acc
    }

    /// Canonical RFC 8032 §5.1.2 compressed encoding: `y_le` with bit 255 = `x & 1`.
    fn encode(self) -> [u8; 32] {
        let z_inv = self.z.invert();
        let x_bytes = self.x.mul(z_inv).to_bytes();
        let mut y_bytes = self.y.mul(z_inv).to_bytes();
        y_bytes[31] |= (x_bytes[0] & 1) << 7;
        y_bytes
    }
}

// ---------------------------------------------------------------------------
// Constant-time scalar arithmetic mod L = 2^252 + 27742317777372353535851937790883648493
// ---------------------------------------------------------------------------

/// Group order `L` in little-endian 64-bit limbs.
const L: [u64; 4] = [0x5812_631a_5cf5_d3ed, 0x14de_f9de_a2f7_9cd6, 0, 0x1000_0000_0000_0000];

/// Reduce a 512-bit little-endian unsigned integer modulo `L` in constant time using schoolbook
/// bit-by-bit Barrett/shift-subtract (512 iterations, completely branchless, zero secret timing).
fn scalar_reduce_512(wide: &[u8; 64]) -> [u64; 4] {
    let mut rem = [0u64; 4];
    let mut bit = 512usize;
    while bit > 0 {
        bit -= 1;
        let byte = wide.get(bit >> 3).copied().unwrap_or(0);
        let in_bit = u64::from((byte >> (bit & 7)) & 1);

        // rem = (rem << 1) | in_bit, capturing overflow bit `top`.
        let top = rem[3] >> 63;
        rem[3] = (rem[3] << 1) | (rem[2] >> 63);
        rem[2] = (rem[2] << 1) | (rem[1] >> 63);
        rem[1] = (rem[1] << 1) | (rem[0] >> 63);
        rem[0] = (rem[0] << 1) | in_bit;

        // Constant-time conditional subtract L if (top != 0) || (rem >= L).
        let (d0, b0) = rem[0].overflowing_sub(L[0]);
        let (d1_a, b1a) = rem[1].overflowing_sub(L[1]);
        let (d1, b1b) = d1_a.overflowing_sub(u64::from(b0));
        let b1 = b1a | b1b;
        let (d2_a, b2a) = rem[2].overflowing_sub(L[2]);
        let (d2, b2b) = d2_a.overflowing_sub(u64::from(b1));
        let b2 = b2a | b2b;
        let (d3_a, b3a) = rem[3].overflowing_sub(L[3]);
        let (d3, b3b) = d3_a.overflowing_sub(u64::from(b2));
        let borrow = u64::from(b3a | b3b);

        let ge = Choice::from_u64_nz(top | (borrow ^ 1));
        rem[0] = ge.select_u64(d0, rem[0]);
        rem[1] = ge.select_u64(d1, rem[1]);
        rem[2] = ge.select_u64(d2, rem[2]);
        rem[3] = ge.select_u64(d3, rem[3]);
    }
    rem
}

fn scalar_from_le_32(bytes: &[u8; 32]) -> [u64; 4] {
    let mut out = [0u64; 4];
    for (dst, chunk) in out.iter_mut().zip(bytes.chunks_exact(8)) {
        if let Ok(arr) = <[u8; 8]>::try_from(chunk) {
            *dst = u64::from_le_bytes(arr);
        }
    }
    out
}

fn scalar_to_le_32(limbs: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (dst, &w) in out.chunks_exact_mut(8).zip(limbs.iter()) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// Compute `(r + k * a) mod L` in constant time, where `r`, `k`, `a` are 256-bit little-endian limbs.
fn scalar_mul_add_mod_l(r: &[u64; 4], k: &[u64; 4], a: &[u64; 4]) -> [u64; 4] {
    let mut prod = [0u128; 8];
    for (i, &ki) in k.iter().enumerate() {
        for (j, &aj) in a.iter().enumerate() {
            let p = u128::from(ki) * u128::from(aj);
            if let Some(slot) = prod.get_mut(i + j) {
                *slot += p & u128::from(u64::MAX);
            }
            if let Some(slot) = prod.get_mut(i + j + 1) {
                *slot += p >> 64;
            }
        }
    }
    for (i, &ri) in r.iter().enumerate() {
        if let Some(slot) = prod.get_mut(i) {
            *slot += u128::from(ri);
        }
    }
    let mut wide_limbs = [0u64; 8];
    let mut carry = 0u128;
    for (dst, &p) in wide_limbs.iter_mut().zip(prod.iter()) {
        let total = p + carry;
        *dst = u128_low64(total);
        carry = total >> 64;
    }
    let mut wide_bytes = [0u8; 64];
    for (dst, &w) in wide_bytes.chunks_exact_mut(8).zip(wide_limbs.iter()) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    let res = scalar_reduce_512(&wide_bytes);
    zeroize_u64(&mut wide_limbs);
    zeroize_bytes(&mut wide_bytes);
    res
}

// ---------------------------------------------------------------------------
// Public Ed25519 SigningKey API
// ---------------------------------------------------------------------------

/// Returned when a PKCS#8 Ed25519 private key encoding is malformed or unsupported.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InvalidEd25519Key;

impl fmt::Display for InvalidEd25519Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("blaze-pqc::ed25519_sign: invalid Ed25519 PKCS#8 private key")
    }
}

impl core::error::Error for InvalidEd25519Key {}

/// RFC 8032 Ed25519 signing key (constant-time, zero-`unsafe`, redacts secrets in `Debug`,
/// zeroizes scalar and prefix on `Drop`).
pub struct Ed25519SigningKey {
    scalar: [u8; 32],
    prefix: [u8; 32],
    public: [u8; 32],
}

impl Drop for Ed25519SigningKey {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.scalar);
        zeroize_bytes(&mut self.prefix);
    }
}

impl fmt::Debug for Ed25519SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Ed25519SigningKey([REDACTED])")
    }
}

impl Ed25519SigningKey {
    /// Construct an Ed25519 signing key from a 32-byte seed (RFC 8032 §5.1.5).
    #[must_use]
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        let mut h = blaze_ed25519::sha512::hash(seed);
        let mut scalar = [0u8; 32];
        let mut prefix = [0u8; 32];
        scalar.copy_from_slice(&h[..32]);
        prefix.copy_from_slice(&h[32..]);
        zeroize_bytes(&mut h);

        scalar[0] &= 248;
        scalar[31] &= 127;
        scalar[31] |= 64;

        let public = ExtPoint::mul_basepoint_ct(&scalar).encode();
        Self { scalar, prefix, public }
    }

    /// Parse an RFC 8410 PKCS#8 v1 or v2 DER-encoded Ed25519 private key.
    ///
    /// Supports both v1 (`SEQUENCE { INTEGER 0, SEQUENCE { OID 1.3.101.112 }, OCTET STRING { OCTET STRING(32) } }`)
    /// and v2 (with optional `[1] BIT STRING` public key, verifying that if present it matches).
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, InvalidEd25519Key> {
        const ED25519_ALG_ID: &[u8] = &[0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70];

        let outer = read_der_tlv(der, 0x30)?;
        if !outer.1.is_empty() {
            return Err(InvalidEd25519Key);
        }
        let (ver, rest) = read_der_tlv(outer.0, 0x02)?;
        if ver != [0x00] && ver != [0x01] {
            return Err(InvalidEd25519Key);
        }
        let rest = rest.strip_prefix(ED25519_ALG_ID).ok_or(InvalidEd25519Key)?;
        let (priv_outer, rest) = read_der_tlv(rest, 0x04)?;
        let (seed_slice, priv_tail) = read_der_tlv(priv_outer, 0x04)?;
        if !priv_tail.is_empty() || seed_slice.len() != 32 {
            return Err(InvalidEd25519Key);
        }
        let mut seed = [0u8; 32];
        seed.copy_from_slice(seed_slice);
        let key = Self::from_seed(&seed);
        zeroize_bytes(&mut seed);

        // Optional trailing v2 attributes ([0]) and/or publicKey ([1]).
        let mut tail = rest;
        if let Some((_attrs, next)) = read_der_tlv(tail, 0xa0).ok() {
            tail = next;
        }
        if !tail.is_empty() {
            let (pub_bits, after) = read_der_tlv(tail, 0x81)?;
            if !after.is_empty() {
                return Err(InvalidEd25519Key);
            }
            if pub_bits.len() != 33 || pub_bits[0] != 0x00 {
                return Err(InvalidEd25519Key);
            }
            if pub_bits[1..] != key.public {
                return Err(InvalidEd25519Key);
            }
        }
        Ok(key)
    }

    /// Return the 32-byte compressed Ed25519 public key.
    #[must_use]
    pub fn public_key(&self) -> &[u8; 32] {
        &self.public
    }

    /// Sign `message` (RFC 8032 §5.1.6).
    #[must_use]
    pub fn sign(&self, message: &[u8]) -> [u8; 64] {
        self.sign_parts(&[message])
    }

    /// Sign the concatenation of `parts` without allocating an intermediate buffer.
    #[must_use]
    pub fn sign_parts(&self, parts: &[&[u8]]) -> [u8; 64] {
        // 1. r = SHA-512(prefix || M) mod L
        let mut h_r = Sha512::new();
        h_r.update(&self.prefix);
        for &part in parts {
            h_r.update(part);
        }
        let mut r_wide = h_r.finalize();
        let mut r_limbs = scalar_reduce_512(&r_wide);
        zeroize_bytes(&mut r_wide);
        let mut r_bytes = scalar_to_le_32(&r_limbs);

        // 2. R = [r]B
        let big_r = ExtPoint::mul_basepoint_ct(&r_bytes).encode();
        zeroize_bytes(&mut r_bytes);

        // 3. k = SHA-512(R || A || M) mod L
        let mut h_k = Sha512::new();
        h_k.update(&big_r);
        h_k.update(&self.public);
        for &part in parts {
            h_k.update(part);
        }
        let k_wide = h_k.finalize();
        let k_limbs = scalar_reduce_512(&k_wide);

        // 4. S = (r + k * a) mod L
        let mut a_limbs = scalar_from_le_32(&self.scalar);
        let s_limbs = scalar_mul_add_mod_l(&r_limbs, &k_limbs, &a_limbs);
        zeroize_u64(&mut r_limbs);
        zeroize_u64(&mut a_limbs);
        let s_bytes = scalar_to_le_32(&s_limbs);

        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(&big_r);
        sig[32..].copy_from_slice(&s_bytes);
        sig
    }
}

fn read_der_tlv(input: &[u8], expected_tag: u8) -> Result<(&[u8], &[u8]), InvalidEd25519Key> {
    let (&tag, rest) = input.split_first().ok_or(InvalidEd25519Key)?;
    if tag != expected_tag {
        return Err(InvalidEd25519Key);
    }
    let (&len_byte, rest) = rest.split_first().ok_or(InvalidEd25519Key)?;
    let (len, rest) = if (len_byte & 0x80) == 0 {
        (usize::from(len_byte), rest)
    } else {
        let count = usize::from(len_byte & 0x7f);
        if count == 0 || count > 2 {
            return Err(InvalidEd25519Key);
        }
        let (len_bytes, rest) = rest.split_at_checked(count).ok_or(InvalidEd25519Key)?;
        if len_bytes[0] == 0 {
            return Err(InvalidEd25519Key);
        }
        let mut val = 0usize;
        for &b in len_bytes {
            val = (val << 8) | usize::from(b);
        }
        if val < 128 {
            return Err(InvalidEd25519Key);
        }
        (val, rest)
    };
    rest.split_at_checked(len).ok_or(InvalidEd25519Key)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode_hex;

    #[test]
    fn rfc8032_section_7_1_vectors() {
        // TEST 1: empty message
        {
            let seed = decode_hex::<32>(
                b"9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
            );
            let expected_pub = decode_hex::<32>(
                b"d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
            );
            let expected_sig = decode_hex::<64>(
                b"e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
                  5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
            );
            let sk = Ed25519SigningKey::from_seed(&seed);
            assert_eq!(sk.public_key(), &expected_pub);
            let sig = sk.sign(b"");
            assert_eq!(sig, expected_sig);
            assert_eq!(blaze_ed25519::verify(&expected_pub, b"", &sig), Ok(()));
        }

        // TEST 2: 1-byte message 0x72
        {
            let seed = decode_hex::<32>(
                b"4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
            );
            let expected_pub = decode_hex::<32>(
                b"3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
            );
            let expected_sig = decode_hex::<64>(
                b"92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da\
                  085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
            );
            let sk = Ed25519SigningKey::from_seed(&seed);
            assert_eq!(sk.public_key(), &expected_pub);
            let sig = sk.sign(&[0x72]);
            assert_eq!(sig, expected_sig);
            assert_eq!(blaze_ed25519::verify(&expected_pub, &[0x72], &sig), Ok(()));
        }

        // TEST 3: 2-byte message 0xaf82
        {
            let seed = decode_hex::<32>(
                b"c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
            );
            let expected_pub = decode_hex::<32>(
                b"fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
            );
            let expected_sig = decode_hex::<64>(
                b"6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac\
                  18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
            );
            let sk = Ed25519SigningKey::from_seed(&seed);
            assert_eq!(sk.public_key(), &expected_pub);
            let sig = sk.sign_parts(&[&[0xaf], &[0x82]]);
            assert_eq!(sig, expected_sig);
            assert_eq!(blaze_ed25519::verify(&expected_pub, &[0xaf, 0x82], &sig), Ok(()));
        }
    }

    #[test]
    fn pkcs8_v1_round_trip() {
        let seed = decode_hex::<32>(
            b"9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        );
        // RFC 8410 §10.3 PKCS#8 v1 wrapper around 32-byte seed.
        let mut der = [0u8; 48];
        der[..16].copy_from_slice(&[
            0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22,
            0x04, 0x20,
        ]);
        der[16..].copy_from_slice(&seed);
        let sk = Ed25519SigningKey::from_pkcs8_der(&der).expect("valid pkcs8 v1");
        let sig = sk.sign(b"blaze pure rust ed25519");
        assert_eq!(blaze_ed25519::verify(sk.public_key(), b"blaze pure rust ed25519", &sig), Ok(()));
    }
}
