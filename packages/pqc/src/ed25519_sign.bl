//! Pure `#![no_std]`, zero-`unsafe`, constant-time RFC 8032 Ed25519 signing.
//!
//! Used by `blaze-pqc::rustls_provider` (`KeyProvider`) and `blaze-remote` (`Signer`), with zero
//! dependency on `ring` or any C/assembly crate.
//!
//! Secret key material (clamped scalar `a` and nonce prefix) is redacted in `Debug` and zeroized
//! on `Drop`. Point multiplication uses a branchless constant-time double-and-add-always loop
//! over extended twisted Edwards coordinates `(X : Y : Z : T)` on `GF(2^255 - 19)`.

use core::fmt;

use blaze_ed25519::sha512::Sha512;

use crate::ct::{Choice, ct_eq_bytes, zeroize_bytes, zeroize_u64};
use crate::der::read_der_tlv;
use crate::limb::u128_lo;
use crate::x25519::{Fe, clamp_scalar};

impl Fe {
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
}

// ---------------------------------------------------------------------------
// Extended Twisted Edwards Point (X : Y : Z : T) — complete unified addition
// ---------------------------------------------------------------------------

struct ExtPoint {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl Drop for ExtPoint {
    fn drop(&mut self) {
        self.x.wipe();
        self.y.wipe();
        self.z.wipe();
        self.t.wipe();
    }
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
    fn add(&self, other: &Self) -> Self {
        let mut a = self.y.sub(self.x).mul(other.y.sub(other.x));
        let mut b = self.y.add(self.x).mul(other.y.add(other.x));
        let mut c = self.t.mul(Fe::D2).mul(other.t);
        let mut d = self.z.add(self.z).mul(other.z);
        let mut e = b.sub(a);
        let mut f = d.sub(c);
        let mut g = d.add(c);
        let mut h = b.add(a);
        let result = Self { x: e.mul(f), y: g.mul(h), z: f.mul(g), t: e.mul(h) };
        for value in [&mut a, &mut b, &mut c, &mut d, &mut e, &mut f, &mut g, &mut h] {
            value.wipe();
        }
        result
    }

    /// Dedicated doubling (`dbl-2008-hwcd`, a = -1).
    fn double(&self) -> Self {
        let mut a = self.x.sq();
        let mut b = self.y.sq();
        let mut c = self.z.sq();
        let mut c2 = c.add(c);
        let mut g = b.add(a);
        let mut f = b.sub(a);
        let mut e = self.x.add(self.y).sq().sub(g);
        let mut h = c2.sub(f);
        let result = Self { x: e.mul(h), y: g.mul(f), z: f.mul(h), t: e.mul(g) };
        for value in [&mut a, &mut b, &mut c, &mut c2, &mut e, &mut f, &mut g, &mut h] {
            value.wipe();
        }
        result
    }

    fn ct_select(cond: Choice, if_true: &Self, if_false: &Self) -> Self {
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
            let added = acc.add(&base);
            acc = Self::ct_select(b, &added, &acc);
        }
        acc
    }

    /// Canonical RFC 8032 §5.1.2 compressed encoding: `y_le` with bit 255 = `x & 1`.
    fn encode(self) -> [u8; 32] {
        let mut z_inv = self.z.invert();
        let mut x_bytes = self.x.mul(z_inv).to_bytes();
        let mut y_bytes = self.y.mul(z_inv).to_bytes();
        z_inv.wipe();
        let [lo, ..] = &x_bytes;
        let [.., hi] = &mut y_bytes;
        *hi |= (*lo & 1) << 7;
        zeroize_bytes(&mut x_bytes);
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
        let [r0, r1, r2, r3] = rem;
        let top = r3 >> 63;
        let r3 = (r3 << 1) | (r2 >> 63);
        let r2 = (r2 << 1) | (r1 >> 63);
        let r1 = (r1 << 1) | (r0 >> 63);
        let r0 = (r0 << 1) | in_bit;

        // Constant-time conditional subtract L if (top != 0) || (rem >= L).
        let [l0, l1, l2, l3] = L;
        let (d0, b0) = r0.overflowing_sub(l0);
        let (d1_a, b1a) = r1.overflowing_sub(l1);
        let (d1, b1b) = d1_a.overflowing_sub(u64::from(b0));
        let b1 = b1a | b1b;
        let (d2_a, b2a) = r2.overflowing_sub(l2);
        let (d2, b2b) = d2_a.overflowing_sub(u64::from(b1));
        let b2 = b2a | b2b;
        let (d3_a, b3a) = r3.overflowing_sub(l3);
        let (d3, b3b) = d3_a.overflowing_sub(u64::from(b2));
        let borrow = u64::from(b3a | b3b);

        let ge = Choice::from_u64_nz(top | (borrow ^ 1));
        rem = [
            ge.select_u64(d0, r0),
            ge.select_u64(d1, r1),
            ge.select_u64(d2, r2),
            ge.select_u64(d3, r3),
        ];
    }
    rem
}

fn scalar_from_le_32(bytes: &[u8; 32]) -> [u64; 4] {
    let mut out = [0u64; 4];
    for (dst, chunk) in out.iter_mut().zip(bytes.chunks_exact(8)) {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        *dst = u64::from_le_bytes(word);
        zeroize_bytes(&mut word);
    }
    out
}

fn scalar_to_le_32(limbs: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (dst, &w) in out.chunks_exact_mut(8).zip(limbs.iter()) {
        let mut word = w.to_le_bytes();
        dst.copy_from_slice(&word);
        zeroize_bytes(&mut word);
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
    let mut wide_bytes = [0u8; 64];
    let mut carry = 0u128;
    for (dst, &p) in wide_bytes.chunks_exact_mut(8).zip(prod.iter()) {
        let total = p + carry;
        let mut word = u128_lo(total).to_le_bytes();
        dst.copy_from_slice(&word);
        zeroize_bytes(&mut word);
        carry = total >> 64;
    }
    crate::ct::zeroize_u128(&mut prod);
    let res = scalar_reduce_512(&wide_bytes);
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

impl core::fmt::Debug for Ed25519SigningKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Ed25519SigningKey([REDACTED])")
    }
}

impl Drop for Ed25519SigningKey {
    fn drop(&mut self) {
        crate::zeroize_bytes(&mut self.scalar);
        crate::zeroize_bytes(&mut self.prefix);
    }
}

impl Ed25519SigningKey {
    /// Construct an Ed25519 signing key from a 32-byte seed (RFC 8032 §5.1.5).
    #[must_use]
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        let mut hash = Sha512::new();
        hash.update(seed);
        let mut h = hash.finalize_and_clear();
        let mut key = Self { scalar: [0; 32], prefix: [0; 32], public: [0; 32] };
        let (scalar, prefix) = h.split_at(32);
        key.scalar.copy_from_slice(scalar);
        key.prefix.copy_from_slice(prefix);
        zeroize_bytes(&mut h);

        clamp_scalar(&mut key.scalar);

        key.public = ExtPoint::mul_basepoint_ct(&key.scalar).encode();
        key
    }

    /// Parse an RFC 8410 PKCS#8 v1 or v2 DER-encoded Ed25519 private key.
    ///
    /// Supports both v1 (`SEQUENCE { INTEGER 0, SEQUENCE { OID 1.3.101.112 }, OCTET STRING { OCTET STRING(32) } }`)
    /// and v2 (with a matching `[1] BIT STRING` public key). Attributes are unsupported.
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, InvalidEd25519Key> {
        const ED25519_ALG_ID: &[u8] = &[0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70];

        let outer = read_der_tlv::<2>(der, 0x30).ok_or(InvalidEd25519Key)?;
        if !outer.1.is_empty() {
            return Err(InvalidEd25519Key);
        }
        let (ver, rest) = read_der_tlv::<2>(outer.0, 0x02).ok_or(InvalidEd25519Key)?;
        if ver != [0x00] && ver != [0x01] {
            return Err(InvalidEd25519Key);
        }
        let rest = rest.strip_prefix(ED25519_ALG_ID).ok_or(InvalidEd25519Key)?;
        let (priv_outer, rest) = read_der_tlv::<2>(rest, 0x04).ok_or(InvalidEd25519Key)?;
        let (seed_slice, priv_tail) = read_der_tlv::<2>(priv_outer, 0x04).ok_or(InvalidEd25519Key)?;
        if !priv_tail.is_empty() || (ver == [0x00]) != rest.is_empty() {
            return Err(InvalidEd25519Key);
        }
        let seed: &[u8; 32] = seed_slice.try_into().map_err(|_| InvalidEd25519Key)?;
        let key = Self::from_seed(seed);
        if ver == [0x01] {
            let (pub_bits, after) = read_der_tlv::<2>(rest, 0x81).ok_or(InvalidEd25519Key)?;
            if !after.is_empty() {
                return Err(InvalidEd25519Key);
            }
            let public = pub_bits.strip_prefix(&[0]).ok_or(InvalidEd25519Key)?;
            if public.len() != 32 || !ct_eq_bytes(public, &key.public).declassify_bool() {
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
        let mut r_wide = h_r.finalize_and_clear();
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
        let mut k_wide = h_k.finalize_and_clear();
        let mut k_limbs = scalar_reduce_512(&k_wide);
        zeroize_bytes(&mut k_wide);

        // 4. S = (r + k * a) mod L
        let mut a_limbs = scalar_from_le_32(&self.scalar);
        let mut s_limbs = scalar_mul_add_mod_l(&r_limbs, &k_limbs, &a_limbs);
        zeroize_u64(&mut r_limbs);
        zeroize_u64(&mut k_limbs);
        zeroize_u64(&mut a_limbs);
        let mut s_bytes = scalar_to_le_32(&s_limbs);
        zeroize_u64(&mut s_limbs);

        let mut sig = [0u8; 64];
        let (encoded_r, encoded_s) = sig.split_at_mut(32);
        encoded_r.copy_from_slice(&big_r);
        encoded_s.copy_from_slice(&s_bytes);
        zeroize_bytes(&mut s_bytes);
        sig
    }
}

#[cfg(test)]
mod tests {
    use super::Ed25519SigningKey;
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
        let sk = crate::ok(Ed25519SigningKey::from_pkcs8_der(&der), "valid pkcs8 v1");
        let mut v2 = [0u8; 83];
        v2[..48].copy_from_slice(&der);
        v2[1] = 81;
        v2[48..51].copy_from_slice(&[0x81, 33, 0]);
        v2[51..].copy_from_slice(sk.public_key());
        assert!(Ed25519SigningKey::from_pkcs8_der(&v2).is_err());
        v2[4] = 1;
        assert!(Ed25519SigningKey::from_pkcs8_der(&v2).is_ok());
        v2[82] ^= 1;
        assert!(Ed25519SigningKey::from_pkcs8_der(&v2).is_err());
        der[4] = 1;
        assert!(Ed25519SigningKey::from_pkcs8_der(&der).is_err());
        v2[1] = 48;
        v2[4] = 0;
        v2[48..50].copy_from_slice(&[0xa0, 0]);
        assert!(Ed25519SigningKey::from_pkcs8_der(&v2[..50]).is_err());
        let sig = sk.sign(b"blaze pure rust ed25519");
        assert_eq!(blaze_ed25519::verify(sk.public_key(), b"blaze pure rust ed25519", &sig), Ok(()));
    }
}
