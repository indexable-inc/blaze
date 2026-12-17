//! Pure `#![no_std]`, zero-`unsafe`, zero-heap-allocation RSA (2048–8192 bit) PKCS#1 v1.5 and
//! RSASSA-PSS signature verification and CRT signing (RFC 8017).
//!
//! Uses stack-allocated fixed-capacity `BigUint` (`[u64; 128]`, supporting up to 8192 bits) with
//! CIOS Montgomery modular exponentiation and strict ASN.1 DER parsing.

use core::fmt;

use blaze_ed25519::sha512::{Sha384, Sha512};
use blaze_sha256::Sha256;

use crate::ct::{Choice, ct_eq_bytes, zeroize_bytes, zeroize_u64};
use crate::der::{read_der_tlv, read_der_uint_bytes};
use crate::limb::{compute_n0_inv, u128_hi, u128_lo};

/// Maximum supported RSA modulus size in bits (8192 bits = 1024 bytes = 128 u64 limbs).
pub const MAX_RSA_BITS: usize = 8192;
/// Minimum accepted RSA modulus size in bits for WebPKI / TLS.
pub const MIN_RSA_BITS: usize = 2048;
/// Maximum supported RSA modulus size in bytes.
pub const MAX_RSA_BYTES: usize = MAX_RSA_BITS / 8;
const MAX_LIMBS: usize = MAX_RSA_BITS / 64;

// Count partial bytes or limbs without adding seven to a potentially full-width length.
fn groups_of_eight(len: usize) -> usize {
    (len / 8).saturating_add(usize::from((len & 7) != 0))
}

// ---------------------------------------------------------------------------
// Stack-allocated BigUint (up to 8192 bits) + CIOS Montgomery Exponentiation
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct BigUint {
    limbs: [u64; MAX_LIMBS],
    len: usize,
}

// Own the wipe here so failed parses and all CRT temporaries are covered.
impl Drop for BigUint {
    fn drop(&mut self) {
        zeroize_u64(&mut self.limbs);
    }
}

impl BigUint {
    const fn zero(len: usize) -> Self {
        Self { limbs: [0u64; MAX_LIMBS], len }
    }

    fn from_be_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.is_empty() || bytes.len() > MAX_RSA_BYTES {
            return None;
        }
        let len = groups_of_eight(bytes.len());
        let mut num = Self::zero(len);
        let mut idx = 0usize;
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(8);
            let mut val = 0u64;
            for &b in &bytes[start..end] {
                val = (val << 8) | u64::from(b);
            }
            num.limbs[idx] = val;
            idx += 1;
            end = start;
        }
        Some(num)
    }

    fn bit_len(&self) -> usize {
        let mut i = self.len;
        while i > 0 {
            i -= 1;
            let w = self.limbs[i];
            if w != 0 {
                return i * 64 + (64 - usize::try_from(w.leading_zeros()).unwrap_or(0));
            }
        }
        0
    }

    fn is_odd(&self) -> bool {
        self.len > 0 && (self.limbs[0] & 1) == 1
    }

    fn ct_eq(&self, other: &Self) -> Choice {
        let mut diff = 0u64;
        for i in 0..self.len.max(other.len) {
            diff |= core::hint::black_box(self.limbs[i] ^ other.limbs[i]);
        }
        Choice::from_u64_eq(diff, 0)
    }

    fn lt(&self, other: &Self) -> bool {
        let mut borrow = 0u64;
        for i in 0..self.len.max(other.len) {
            let (d, b1) = self.limbs[i].overflowing_sub(other.limbs[i]);
            let (_, b2) = d.overflowing_sub(borrow);
            borrow = u64::from(b1) | u64::from(b2);
        }
        Choice::from_u64_nz(borrow).declassify_bool()
    }

    /// Encode into `out` big-endian; returns `false` if value exceeds `out.len()` bytes.
    fn to_be_bytes_padded(&self, out: &mut [u8]) -> bool {
        let bl = self.bit_len();
        if groups_of_eight(bl) > out.len() {
            return false;
        }
        out.fill(0);
        let total = out.len();
        for (i, dst) in out.iter_mut().enumerate() {
            let byte_from_lsb = total - 1 - i;
            let limb_idx = byte_from_lsb >> 3;
            let shift = (byte_from_lsb & 7) * 8;
            let word = if limb_idx < self.len { self.limbs[limb_idx] } else { 0 };
            *dst = u8::try_from((word >> shift) & 0xff).unwrap_or(0);
        }
        true
    }
}

/// Montgomery context for an odd modulus `m` of `n = m.len` limbs (`1 <= n <= MAX_LIMBS`).
#[derive(Clone)]
struct MontCtx {
    m: BigUint,
    n: usize,
    n0_inv: u64,
    r: BigUint,
    r2: BigUint,
}

impl Drop for MontCtx {
    fn drop(&mut self) {
        zeroize_u64(core::slice::from_mut(&mut self.n0_inv));
    }
}

impl MontCtx {
    fn new(m: &BigUint) -> Option<Self> {
        if !m.is_odd() || m.len == 0 || m.len > MAX_LIMBS {
            return None;
        }
        let n = m.len;
        let bit_len = m.bit_len();
        if bit_len < 2 {
            return None;
        }
        let n0_inv = compute_n0_inv(m.limbs[0]);

        // Compute R = 2^(64*n) mod m starting from 2^(bit_len - 1) (< m) with at most 64 doublings.
        let mut r = BigUint::zero(n);
        let top_bit = bit_len - 1;
        r.limbs[top_bit >> 6] = 1u64 << (top_bit & 63);
        let doublings = 64 * n - top_bit;
        for _ in 0..doublings {
            r = Self::add_mod_raw(&r, &r, m, n);
        }

        let mut ctx = Self {
            m: m.clone(),
            n,
            n0_inv,
            r: r.clone(),
            r2: BigUint::zero(n),
        };

        // Compute R^2 mod m = (2 * R)^(64 * n) in Montgomery form (<= 26 Montgomery muls).
        let two_mont = Self::add_mod_raw(&r, &r, m, n);
        let exp = 64 * n;
        let mut acc = r;
        let mut base = two_mont;
        let mut e = exp;
        while e > 0 {
            if (e & 1) == 1 {
                acc = ctx.mont_mul(&acc, &base);
            }
            base = ctx.mont_mul(&base, &base);
            e >>= 1;
        }
        ctx.r2 = acc;
        Some(ctx)
    }

    fn ct_cond_sub_raw(a: &mut BigUint, extra_carry: u64, m: &BigUint, n: usize) {
        let mut diff = [0u64; MAX_LIMBS];
        let mut borrow = 0u64;
        for i in 0..n {
            let (d1, b1) = a.limbs[i].overflowing_sub(m.limbs[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            diff[i] = d2;
            borrow = u64::from(b1) | u64::from(b2);
        }
        let do_sub = Choice::from_u64_nz(extra_carry | (borrow ^ 1));
        for i in 0..n {
            a.limbs[i] = do_sub.select_u64(diff[i], a.limbs[i]);
        }
        zeroize_u64(&mut diff[..n]);
    }

    fn add_mod_raw(a: &BigUint, b: &BigUint, m: &BigUint, n: usize) -> BigUint {
        let mut out = BigUint::zero(n);
        let mut carry = 0u64;
        for i in 0..n {
            let sum = u128::from(a.limbs[i]) + u128::from(b.limbs[i]) + u128::from(carry);
            out.limbs[i] = u128_lo(sum);
            carry = u128_hi(sum);
        }
        Self::ct_cond_sub_raw(&mut out, carry, m, n);
        out
    }

    fn sub_mod(&self, a: &BigUint, b: &BigUint) -> BigUint {
        let n = self.n;
        let mut diff = [0u64; MAX_LIMBS];
        let mut borrow = 0u64;
        for i in 0..n {
            let (d1, b1) = a.limbs[i].overflowing_sub(b.limbs[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            diff[i] = d2;
            borrow = u64::from(b1) | u64::from(b2);
        }
        let add_m = Choice::from_u64_nz(borrow);
        let mut out = BigUint::zero(n);
        let mut carry = 0u64;
        for i in 0..n {
            let mi = add_m.select_u64(self.m.limbs[i], 0);
            let sum = u128::from(diff[i]) + u128::from(mi) + u128::from(carry);
            out.limbs[i] = u128_lo(sum);
            carry = u128_hi(sum);
        }
        zeroize_u64(&mut diff[..n]);
        out
    }

    /// CIOS Montgomery multiplication: `a * b * R^(-1) mod m`.
    fn mont_mul(&self, a: &BigUint, b: &BigUint) -> BigUint {
        let n = self.n;
        let mut t = BigUint::zero(n);
        let mut t_hi = 0u64;

        for i in 0..n {
            let ai = u128::from(a.limbs[i]);
            let mut carry = 0u64;
            for j in 0..n {
                let prod = ai * u128::from(b.limbs[j])
                    + u128::from(t.limbs[j])
                    + u128::from(carry);
                t.limbs[j] = u128_lo(prod);
                carry = u128_hi(prod);
            }
            let sum_hi = u128::from(t_hi) + u128::from(carry);
            let t_n = u128_lo(sum_hi);
            let t_n1 = u128_hi(sum_hi);

            let u = u128::from(t.limbs[0].wrapping_mul(self.n0_inv));
            let first = u * u128::from(self.m.limbs[0]) + u128::from(t.limbs[0]);
            let mut red_carry = u128_hi(first);
            for k in 1..n {
                let prod = u * u128::from(self.m.limbs[k])
                    + u128::from(t.limbs[k])
                    + u128::from(red_carry);
                t.limbs[k - 1] = u128_lo(prod);
                red_carry = u128_hi(prod);
            }
            let hi_sum = u128::from(t_n) + u128::from(red_carry);
            t.limbs[n - 1] = u128_lo(hi_sum);
            t_hi = t_n1.wrapping_add(u128_hi(hi_sum));
        }

        Self::ct_cond_sub_raw(&mut t, t_hi, &self.m, n);
        t
    }

    /// Public-exponent modular exponentiation `base^exp mod m` (for RSA verification).
    fn pow_mod_public(&self, base: &BigUint, exp: &BigUint) -> BigUint {
        let base_m = self.mont_mul(base, &self.r2);
        let mut acc = self.r.clone();
        let bits = exp.bit_len();
        let mut i = bits;
        while i > 0 {
            i -= 1;
            acc = self.mont_mul(&acc, &acc);
            let bit = (exp.limbs[i >> 6] >> (i & 63)) & 1;
            if bit == 1 {
                acc = self.mont_mul(&acc, &base_m);
            }
        }
        let mut one = BigUint::zero(self.n);
        one.limbs[0] = 1;
        self.mont_mul(&acc, &one)
    }

    /// Constant-time modular exponentiation `base^exp mod m` (square-and-multiply-always, for CRT signing).
    fn pow_mod_ct(&self, base: &BigUint, exp: &BigUint, exp_bits: usize) -> BigUint {
        let base_m = self.mont_mul(base, &self.r2);
        let mut acc = self.r.clone();
        let mut i = exp_bits;
        while i > 0 {
            i -= 1;
            acc = self.mont_mul(&acc, &acc);
            let bit = Choice::from_u64_nz((exp.limbs[i >> 6] >> (i & 63)) & 1);
            let mul = self.mont_mul(&acc, &base_m);
            for j in 0..self.n {
                acc.limbs[j] = bit.select_u64(mul.limbs[j], acc.limbs[j]);
            }
        }
        let mut one = BigUint::zero(self.n);
        one.limbs[0] = 1;
        self.mont_mul(&acc, &one)
    }

    /// Binary reduction also works for the even moduli p-1 and q-1.
    fn reduce_wide(x: &BigUint, modulus: &BigUint) -> BigUint {
        let mut rem = BigUint::zero(modulus.len);
        let mut i = x.len * 64;
        while i > 0 {
            i -= 1;
            let in_bit = (x.limbs[i >> 6] >> (i & 63)) & 1;
            let mut carry = in_bit;
            for j in 0..modulus.len {
                let next_carry = rem.limbs[j] >> 63;
                rem.limbs[j] = (rem.limbs[j] << 1) | carry;
                carry = next_carry;
            }
            Self::ct_cond_sub_raw(&mut rem, carry, modulus, modulus.len);
        }
        rem
    }
}

/// Schoolbook `a * b + c` where `a` and `b` have <= `MAX_LIMBS / 2` limbs (used in CRT recombination).
fn mul_add_wide(a: &BigUint, b: &BigUint, add: &BigUint, out_len: usize) -> BigUint {
    let mut out = BigUint::zero(out_len);
    for i in 0..a.len {
        let ai = u128::from(a.limbs[i]);
        let mut carry = 0u64;
        for j in 0..b.len {
            let idx = i + j;
            if idx < out_len {
                let prod = ai * u128::from(b.limbs[j])
                    + u128::from(out.limbs[idx])
                    + u128::from(carry);
                out.limbs[idx] = u128_lo(prod);
                carry = u128_hi(prod);
            }
        }
        // No earlier row reached this limb. The product fits by the
        // factor width bound at import and h*q + m2 < p*q at signing.
        let pos = i + b.len;
        if pos < out_len {
            out.limbs[pos] = carry;
        }
    }
    let mut carry = 0u64;
    for i in 0..out_len {
        let av = if i < add.len { add.limbs[i] } else { 0 };
        let sum = u128::from(out.limbs[i]) + u128::from(av) + u128::from(carry);
        out.limbs[i] = u128_lo(sum);
        carry = u128_hi(sum);
    }
    out
}

// ---------------------------------------------------------------------------
// Hash Abstraction + MGF1 + DigestInfo Prefixes
// ---------------------------------------------------------------------------

/// Hash algorithm used with RSA PKCS#1 v1.5 and RSASSA-PSS.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RsaHash {
    Sha256,
    Sha384,
    Sha512,
}

impl RsaHash {
    const fn digest_len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }

    const fn digest_info_prefix(self) -> &'static [u8] {
        // RFC 8017 §9.2 Notes 1 (DER DigestInfo prefixes with explicit NULL parameters).
        match self {
            Self::Sha256 => &[
                0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02,
                0x01, 0x05, 0x00, 0x04, 0x20,
            ],
            Self::Sha384 => &[
                0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02,
                0x02, 0x05, 0x00, 0x04, 0x30,
            ],
            Self::Sha512 => &[
                0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02,
                0x03, 0x05, 0x00, 0x04, 0x40,
            ],
        }
    }

    fn hash_parts(self, parts: &[&[u8]], out: &mut [u8; 64]) -> usize {
        match self {
            Self::Sha256 => {
                let mut h = Sha256::new();
                for &p in parts {
                    h.update(p);
                }
                let mut d = h.finish();
                out[..32].copy_from_slice(&d);
                zeroize_bytes(&mut d);
                32
            }
            Self::Sha384 => {
                let mut h = Sha384::new();
                for &p in parts {
                    h.update(p);
                }
                let mut d = h.finalize();
                out[..48].copy_from_slice(&d);
                zeroize_bytes(&mut d);
                48
            }
            Self::Sha512 => {
                let mut h = Sha512::new();
                for &p in parts {
                    h.update(p);
                }
                let mut d = h.finalize();
                out[..64].copy_from_slice(&d);
                zeroize_bytes(&mut d);
                64
            }
        }
    }

    /// XOR `MGF1(self, seed, buf.len())` into `buf` (RFC 8017 Appendix B.2.1).
    fn mgf1_xor(self, seed: &[u8], buf: &mut [u8]) {
        let mut counter = 0u32;
        let mut digest = [0u8; 64];
        let mut offset = 0usize;
        while offset < buf.len() {
            let ctr_be = counter.to_be_bytes();
            let dlen = self.hash_parts(&[seed, &ctr_be], &mut digest);
            let take = (buf.len() - offset).min(dlen);
            for (dst, &m) in buf[offset..offset + take].iter_mut().zip(digest[..take].iter()) {
                *dst ^= m;
            }
            offset += take;
            counter = counter.wrapping_add(1);
        }
        zeroize_bytes(&mut digest);
    }
}

// ---------------------------------------------------------------------------
// Strict ASN.1 DER Parsing for RSAPublicKey, PKCS#1 RSAPrivateKey, PKCS#8
// ---------------------------------------------------------------------------

fn read_der_biguint(input: &[u8]) -> Option<(BigUint, &[u8])> {
    let (bytes, rest) = read_der_uint_bytes::<3>(input)?;
    let num = BigUint::from_be_bytes(bytes)?;
    Some((num, rest))
}

// ---------------------------------------------------------------------------
// Public Verification API (PKCS#1 v1.5 and RSASSA-PSS)
// ---------------------------------------------------------------------------

/// Returned when an RSA public or private key DER encoding is invalid or out of supported range.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InvalidRsaKey;

impl fmt::Display for InvalidRsaKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("blaze-pqc::rsa: invalid or unsupported RSA key")
    }
}

impl core::error::Error for InvalidRsaKey {}

/// Parsed RSA public key (`2048..=8192` bits) ready for PKCS#1 v1.5 or RSASSA-PSS verification.
struct RsaPublicKey {
    mont: MontCtx,
    e: BigUint,
    mod_bits: usize,
    mod_bytes: usize,
}

impl RsaPublicKey {
    fn from_pkcs1_der(der: &[u8]) -> Result<Self, InvalidRsaKey> {
        let (seq, trailing) = read_der_tlv::<3>(der, 0x30).ok_or(InvalidRsaKey)?;
        if !trailing.is_empty() {
            return Err(InvalidRsaKey);
        }
        let (n, rest) = read_der_biguint(seq).ok_or(InvalidRsaKey)?;
        let (e, rest) = read_der_biguint(rest).ok_or(InvalidRsaKey)?;
        if !rest.is_empty() {
            return Err(InvalidRsaKey);
        }
        let mod_bits = n.bit_len();
        if !(MIN_RSA_BITS..=MAX_RSA_BITS).contains(&mod_bits) || !n.is_odd() {
            return Err(InvalidRsaKey);
        }
        // Require odd e >= 3 and e < n.
        if !e.is_odd() || e.bit_len() < 2 || !e.lt(&n) {
            return Err(InvalidRsaKey);
        }
        let mont = MontCtx::new(&n).ok_or(InvalidRsaKey)?;
        let mod_bytes = groups_of_eight(mod_bits);
        Ok(Self { mont, e, mod_bits, mod_bytes })
    }

    fn verify_pkcs1v15(&self, hash: RsaHash, message: &[u8], signature: &[u8]) -> bool {
        if signature.len() != self.mod_bytes {
            return false;
        }
        let Some(sig_int) = BigUint::from_be_bytes(signature) else {
            return false;
        };
        if !sig_int.lt(&self.mont.m) {
            return false;
        }
        let m = self.mont.pow_mod_public(&sig_int, &self.e);
        let mut em = [0u8; MAX_RSA_BYTES];
        let em_slice = &mut em[..self.mod_bytes];
        if !m.to_be_bytes_padded(em_slice) {
            return false;
        }

        let prefix = hash.digest_info_prefix();
        let mut digest = [0u8; 64];
        let h_len = hash.hash_parts(&[message], &mut digest);
        let t_len = prefix.len() + h_len;
        if self.mod_bytes < t_len + 11 {
            zeroize_bytes(&mut digest);
            return false;
        }
        let ps_len = self.mod_bytes - t_len - 3;

        let mut expected = [0u8; MAX_RSA_BYTES];
        let exp_slice = &mut expected[..self.mod_bytes];
        exp_slice[0] = 0x00;
        exp_slice[1] = 0x01;
        exp_slice[2..2 + ps_len].fill(0xff);
        exp_slice[2 + ps_len] = 0x00;
        exp_slice[3 + ps_len..3 + ps_len + prefix.len()].copy_from_slice(prefix);
        exp_slice[3 + ps_len + prefix.len()..].copy_from_slice(&digest[..h_len]);
        zeroize_bytes(&mut digest);

        let valid = ct_eq_bytes(em_slice, exp_slice);
        zeroize_bytes(exp_slice);
        zeroize_bytes(em_slice);
        valid.declassify_bool()
    }

    fn verify_pss(&self, hash: RsaHash, message: &[u8], signature: &[u8]) -> bool {
        if signature.len() != self.mod_bytes {
            return false;
        }
        let Some(sig_int) = BigUint::from_be_bytes(signature) else {
            return false;
        };
        if !sig_int.lt(&self.mont.m) {
            return false;
        }
        let m = self.mont.pow_mod_public(&sig_int, &self.e);

        let em_bits = self.mod_bits - 1;
        let em_len = groups_of_eight(em_bits);
        let h_len = hash.digest_len();
        let s_len = h_len; // TLS 1.3 & RFC 4055 RSA-PSS use saltLen == hashLen.
        if em_len < h_len + s_len + 2 {
            return false;
        }

        let mut em = [0u8; MAX_RSA_BYTES];
        let em_slice = &mut em[..em_len];
        if !m.to_be_bytes_padded(em_slice) {
            return false;
        }
        let trailer = Choice::from_u8_eq(em_slice[em_len - 1], 0xbc);

        let db_len = em_len - h_len - 1;
        let unused_bits = 8 * em_len - em_bits;
        let top_mask = 0xffu8 >> unused_bits;
        let high_bits = Choice::from_u8_eq(em_slice[0] & !top_mask, 0);

        let mut db = [0u8; MAX_RSA_BYTES];
        let db_slice = &mut db[..db_len];
        db_slice.copy_from_slice(&em_slice[..db_len]);
        let h = &em_slice[db_len..db_len + h_len];
        hash.mgf1_xor(h, db_slice);
        db_slice[0] &= top_mask;

        let ps_len = em_len - h_len - s_len - 2;
        let mut padding = Choice::from_u8_eq(db_slice[ps_len], 1);
        for &byte in &db_slice[..ps_len] {
            padding = padding.and(Choice::from_u8_eq(byte, 0));
        }
        let salt = &db_slice[ps_len + 1..];

        let mut m_hash = [0u8; 64];
        let _ = hash.hash_parts(&[message], &mut m_hash);
        let mut h_prime = [0u8; 64];
        let _ = hash.hash_parts(&[&[0u8; 8], &m_hash[..h_len], salt], &mut h_prime);

        let valid = trailer.and(high_bits).and(padding).and(ct_eq_bytes(&h_prime[..h_len], h));
        zeroize_bytes(&mut m_hash);
        zeroize_bytes(&mut h_prime);
        zeroize_bytes(db_slice);
        zeroize_bytes(em_slice);
        valid.declassify_bool()
    }
}

/// Verify an RSA PKCS#1 v1.5 signature given a DER `RSAPublicKey` (the `subjectPublicKey` bit
/// string payload from X.509 SPKI).
#[must_use]
pub fn rsa_verify_pkcs1v15(
    public_key_der: &[u8],
    hash: RsaHash,
    message: &[u8],
    signature: &[u8],
) -> bool {
    let Ok(key) = RsaPublicKey::from_pkcs1_der(public_key_der) else {
        return false;
    };
    key.verify_pkcs1v15(hash, message, signature)
}

/// Verify an RSASSA-PSS signature (with `salt_len == hash_len`, MGF1) given a DER `RSAPublicKey`.
#[must_use]
pub fn rsa_verify_pss(
    public_key_der: &[u8],
    hash: RsaHash,
    message: &[u8],
    signature: &[u8],
) -> bool {
    let Ok(key) = RsaPublicKey::from_pkcs1_der(public_key_der) else {
        return false;
    };
    key.verify_pss(hash, message, signature)
}

// ---------------------------------------------------------------------------
// RSA Private Key (PKCS#1 / PKCS#8) CRT Signing
// ---------------------------------------------------------------------------

const PKCS8_ALG_ID_RSA: &[u8] = &[
    0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00,
];

/// RSA private key supporting PKCS#1 v1.5 and RSASSA-PSS CRT signing (`2048..=8192` bits).
///
/// Redacts secrets in `Debug` and zeroizes all private components on `Drop`.
pub struct RsaSigningKey {
    pub_mont: MontCtx,
    e: BigUint,
    p_mont: MontCtx,
    q_mont: MontCtx,
    dp: BigUint,
    dq: BigUint,
    qinv: BigUint,
    mod_bits: usize,
    mod_bytes: usize,
    pub_key_der_buf: [u8; MAX_RSA_BYTES + 32],
    pub_key_der_len: usize,
}

redacted_debug!(RsaSigningKey);

impl RsaSigningKey {
    /// Parse a PKCS#1 DER `RSAPrivateKey`.
    pub fn from_pkcs1_der(der: &[u8]) -> Result<Self, InvalidRsaKey> {
        let (seq, trailing) = read_der_tlv::<3>(der, 0x30).ok_or(InvalidRsaKey)?;
        if !trailing.is_empty() {
            return Err(InvalidRsaKey);
        }
        let (ver, rest) = read_der_tlv::<3>(seq, 0x02).ok_or(InvalidRsaKey)?;
        if ver != [0x00] {
            return Err(InvalidRsaKey);
        }
        let (n_bytes, rest) = read_der_uint_bytes::<3>(rest).ok_or(InvalidRsaKey)?;
        let (e_bytes, rest) = read_der_uint_bytes::<3>(rest).ok_or(InvalidRsaKey)?;
        let (d, rest) = read_der_biguint(rest).ok_or(InvalidRsaKey)?;
        let (p, rest) = read_der_biguint(rest).ok_or(InvalidRsaKey)?;
        let (q, rest) = read_der_biguint(rest).ok_or(InvalidRsaKey)?;
        let (dp, rest) = read_der_biguint(rest).ok_or(InvalidRsaKey)?;
        let (dq, rest) = read_der_biguint(rest).ok_or(InvalidRsaKey)?;
        let (qinv, rest) = read_der_biguint(rest).ok_or(InvalidRsaKey)?;
        if !rest.is_empty() {
            return Err(InvalidRsaKey);
        }

        let n = BigUint::from_be_bytes(n_bytes).ok_or(InvalidRsaKey)?;
        let e = BigUint::from_be_bytes(e_bytes).ok_or(InvalidRsaKey)?;
        let mod_bits = n.bit_len();
        if !(MIN_RSA_BITS..=MAX_RSA_BITS).contains(&mod_bits) || !n.is_odd() {
            return Err(InvalidRsaKey);
        }
        if !e.is_odd() || e.bit_len() < 2 || !e.lt(&n) {
            return Err(InvalidRsaKey);
        }
        if !p.is_odd() || !q.is_odd() || p.len > MAX_LIMBS / 2 || q.len > MAX_LIMBS / 2 {
            return Err(InvalidRsaKey);
        }
        if !d.is_odd() || !d.lt(&n) || !qinv.lt(&p) {
            return Err(InvalidRsaKey);
        }

        // Compare the entire product, including limbs above n's encoded width.
        let zero = BigUint::zero(1);
        let pq = mul_add_wide(&p, &q, &zero, p.len + q.len);
        if !pq.ct_eq(&n).declassify_bool() {
            return Err(InvalidRsaKey);
        }

        let mut one = BigUint::zero(1);
        one.limbs[0] = 1;
        for (factor, exponent) in [(&p, &dp), (&q, &dq)] {
            if !one.lt(factor) || !exponent.lt(factor) {
                return Err(InvalidRsaKey);
            }
            let mut order = (*factor).clone();
            order.limbs[0] -= 1; // The factor is odd and greater than one.
            let residue = MontCtx::reduce_wide(&d, &order);
            let reduced_e = MontCtx::reduce_wide(&e, &order);
            let product = mul_add_wide(&reduced_e, exponent, &zero, 2 * factor.len);
            let inverse = MontCtx::reduce_wide(&product, &order);
            if !residue.ct_eq(exponent).and(inverse.ct_eq(&one)).declassify_bool() {
                return Err(InvalidRsaKey);
            }
        }
        let product = mul_add_wide(&q, &qinv, &zero, p.len + q.len);
        if !MontCtx::reduce_wide(&product, &p).ct_eq(&one).declassify_bool() {
            return Err(InvalidRsaKey);
        }

        let pub_mont = MontCtx::new(&n).ok_or(InvalidRsaKey)?;
        let p_mont = MontCtx::new(&p).ok_or(InvalidRsaKey)?;
        let q_mont = MontCtx::new(&q).ok_or(InvalidRsaKey)?;
        let mod_bytes = groups_of_eight(mod_bits);

        let mut pub_key_der_buf = [0u8; MAX_RSA_BYTES + 32];
        let pub_key_der_len = encode_rsa_pub_der(n_bytes, e_bytes, &mut pub_key_der_buf)
            .ok_or(InvalidRsaKey)?;

        Ok(Self {
            pub_mont,
            e,
            p_mont,
            q_mont,
            dp,
            dq,
            qinv,
            mod_bits,
            mod_bytes,
            pub_key_der_buf,
            pub_key_der_len,
        })
    }

    /// Parse attribute-free PKCS#8 v0 wrapping a PKCS#1 `RSAPrivateKey`.
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, InvalidRsaKey> {
        let pkcs1_bytes = crate::der::read_pkcs8::<3>(der, PKCS8_ALG_ID_RSA).ok_or(InvalidRsaKey)?;
        Self::from_pkcs1_der(pkcs1_bytes)
    }

    /// DER-encoded PKCS#1 `RSAPublicKey` (suitable for SPKI `subjectPublicKey`).
    #[must_use]
    pub fn public_key_pkcs1_der(&self) -> &[u8] {
        &self.pub_key_der_buf[..self.pub_key_der_len]
    }

    /// Modulus length in bytes (`256` for RSA-2048, `512` for RSA-4096, etc.).
    #[must_use]
    pub fn modulus_len(&self) -> usize {
        self.mod_bytes
    }

    /// Compute `c^d mod n` via CRT with public-exponent fault verification.
    fn raw_private_op(&self, em_bytes: &[u8], out: &mut [u8]) -> Result<(), InvalidRsaKey> {
        let c = BigUint::from_be_bytes(em_bytes).ok_or(InvalidRsaKey)?;
        if !c.lt(&self.pub_mont.m) {
            return Err(InvalidRsaKey);
        }

        let cp = MontCtx::reduce_wide(&c, &self.p_mont.m);
        let cq = MontCtx::reduce_wide(&c, &self.q_mont.m);
        let m1 = self.p_mont.pow_mod_ct(&cp, &self.dp, self.p_mont.n * 64);
        let m2 = self.q_mont.pow_mod_ct(&cq, &self.dq, self.q_mont.n * 64);

        let m2_mod_p = MontCtx::reduce_wide(&m2, &self.p_mont.m);
        let diff = self.p_mont.sub_mod(&m1, &m2_mod_p);
        let diff_m = self.p_mont.mont_mul(&diff, &self.p_mont.r2);
        let qinv_m = self.p_mont.mont_mul(&self.qinv, &self.p_mont.r2);
        let h_m = self.p_mont.mont_mul(&diff_m, &qinv_m);
        let mut one = BigUint::zero(self.p_mont.n);
        one.limbs[0] = 1;
        let h = self.p_mont.mont_mul(&h_m, &one);

        let s = mul_add_wide(&h, &self.q_mont.m, &m2, self.pub_mont.n);

        // Bellcore fault countermeasure: verify s^e mod n == c before releasing signature.
        let check = self.pub_mont.pow_mod_public(&s, &self.e);
        if !check.ct_eq(&c).declassify_bool() {
            return Err(InvalidRsaKey);
        }
        if !s.to_be_bytes_padded(out) {
            return Err(InvalidRsaKey);
        }
        Ok(())
    }

    /// Sign `message` with RSASSA-PKCS1-v1_5 into `out[..self.modulus_len()]`.
    pub fn sign_pkcs1v15(&self, hash: RsaHash, message: &[u8], out: &mut [u8]) -> Result<usize, InvalidRsaKey> {
        let k = self.mod_bytes;
        if out.len() < k {
            return Err(InvalidRsaKey);
        }
        let prefix = hash.digest_info_prefix();
        let mut digest = [0u8; 64];
        let h_len = hash.hash_parts(&[message], &mut digest);
        let t_len = prefix.len() + h_len;
        if k < t_len + 11 {
            zeroize_bytes(&mut digest);
            return Err(InvalidRsaKey);
        }
        let ps_len = k - t_len - 3;
        let mut em = [0u8; MAX_RSA_BYTES];
        let em_slice = &mut em[..k];
        em_slice[0] = 0x00;
        em_slice[1] = 0x01;
        em_slice[2..2 + ps_len].fill(0xff);
        em_slice[2 + ps_len] = 0x00;
        em_slice[3 + ps_len..3 + ps_len + prefix.len()].copy_from_slice(prefix);
        em_slice[3 + ps_len + prefix.len()..].copy_from_slice(&digest[..h_len]);
        zeroize_bytes(&mut digest);

        let res = self.raw_private_op(em_slice, &mut out[..k]);
        zeroize_bytes(em_slice);
        res?;
        Ok(k)
    }

    /// Sign `message` with RSASSA-PSS (`salt` must have length `hash.digest_len()`) into
    /// `out[..self.modulus_len()]`.
    pub fn sign_pss(
        &self,
        hash: RsaHash,
        message: &[u8],
        salt: &[u8],
        out: &mut [u8],
    ) -> Result<usize, InvalidRsaKey> {
        let k = self.mod_bytes;
        let h_len = hash.digest_len();
        if out.len() < k || salt.len() != h_len {
            return Err(InvalidRsaKey);
        }
        let em_bits = self.mod_bits - 1;
        let em_len = groups_of_eight(em_bits);
        if em_len < h_len + salt.len() + 2 {
            return Err(InvalidRsaKey);
        }

        let mut m_hash = [0u8; 64];
        let _ = hash.hash_parts(&[message], &mut m_hash);
        let mut h = [0u8; 64];
        let _ = hash.hash_parts(&[&[0u8; 8], &m_hash[..h_len], salt], &mut h);

        let db_len = em_len - h_len - 1;
        let ps_len = em_len - h_len - salt.len() - 2;
        let mut em = [0u8; MAX_RSA_BYTES];
        let em_slice = &mut em[..em_len];
        em_slice[..ps_len].fill(0x00);
        em_slice[ps_len] = 0x01;
        em_slice[ps_len + 1..db_len].copy_from_slice(salt);
        hash.mgf1_xor(&h[..h_len], &mut em_slice[..db_len]);

        let unused_bits = 8 * em_len - em_bits;
        em_slice[0] &= 0xffu8 >> unused_bits;
        em_slice[db_len..db_len + h_len].copy_from_slice(&h[..h_len]);
        em_slice[em_len - 1] = 0xbc;
        zeroize_bytes(&mut h);
        zeroize_bytes(&mut m_hash);

        let res = self.raw_private_op(em_slice, &mut out[..k]);
        zeroize_bytes(em_slice);
        res?;
        Ok(k)
    }
}

fn write_der_len(len: usize, out: &mut [u8], pos: &mut usize) -> Option<()> {
    if len < 128 {
        *out.get_mut(*pos)? = u8::try_from(len).ok()?;
        *pos += 1;
    } else if len < 256 {
        *out.get_mut(*pos)? = 0x81;
        *out.get_mut(*pos + 1)? = u8::try_from(len).ok()?;
        *pos += 2;
    } else {
        *out.get_mut(*pos)? = 0x82;
        *out.get_mut(*pos + 1)? = u8::try_from(len >> 8).ok()?;
        *out.get_mut(*pos + 2)? = u8::try_from(len & 0xff).ok()?;
        *pos += 3;
    }
    Some(())
}

fn der_uint_encoded_len(bytes: &[u8]) -> usize {
    let pad = usize::from(!bytes.is_empty() && (bytes[0] & 0x80) != 0);
    let body = bytes.len() + pad;
    let len_hdr = if body < 128 { 1 } else if body < 256 { 2 } else { 3 };
    1 + len_hdr + body
}

fn write_der_uint(bytes: &[u8], out: &mut [u8], pos: &mut usize) -> Option<()> {
    let pad = usize::from(!bytes.is_empty() && (bytes[0] & 0x80) != 0);
    *out.get_mut(*pos)? = 0x02;
    *pos += 1;
    write_der_len(bytes.len() + pad, out, pos)?;
    if pad == 1 {
        *out.get_mut(*pos)? = 0x00;
        *pos += 1;
    }
    out.get_mut(*pos..*pos + bytes.len())?.copy_from_slice(bytes);
    *pos += bytes.len();
    Some(())
}

fn encode_rsa_pub_der(n_bytes: &[u8], e_bytes: &[u8], out: &mut [u8]) -> Option<usize> {
    let seq_body_len = der_uint_encoded_len(n_bytes) + der_uint_encoded_len(e_bytes);
    let mut pos = 0usize;
    *out.get_mut(pos)? = 0x30;
    pos += 1;
    write_der_len(seq_body_len, out, &mut pos)?;
    write_der_uint(n_bytes, out, &mut pos)?;
    write_der_uint(e_bytes, out, &mut pos)?;
    Some(pos)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rsa_rejects_inconsistent_private_components() {
        let key = include_bytes!("../tests/testdata/rsa2048.pkcs1.der");
        let (mut rest, _) = read_der_tlv::<3>(key, 0x30).expect("sequence");
        for field in 0..9 {
            let (_, tail) = read_der_uint_bytes::<3>(rest).expect("integer");
            if field >= 3 {
                // Flip a non-parity bit while preserving the DER length and sign.
                let mut changed = *key;
                changed[key.len() - tail.len() - 1] ^= 2;
                assert!(RsaSigningKey::from_pkcs1_der(&changed).is_err());
            }
            rest = tail;
        }
    }

    #[test]
    fn rsa_2048_openssl_oracle_and_round_trip() {
        let pkcs8 = include_bytes!("../tests/testdata/rsa2048.pkcs8.der");
        let pkcs1 = include_bytes!("../tests/testdata/rsa2048.pkcs1.der");
        let pub_expected = include_bytes!("../tests/testdata/rsa2048.pub.der");
        let oracle_msg = include_bytes!("../tests/testdata/msg.bin");

        // 1. Verify OpenSSL-generated PKCS#1 v1.5 and RSASSA-PSS signatures with our pure-Rust verifier.
        assert!(rsa_verify_pkcs1v15(
            pub_expected,
            RsaHash::Sha256,
            oracle_msg,
            include_bytes!("../tests/testdata/sig_pkcs1_sha256.bin"),
        ));
        assert!(rsa_verify_pkcs1v15(
            pub_expected,
            RsaHash::Sha384,
            oracle_msg,
            include_bytes!("../tests/testdata/sig_pkcs1_sha384.bin"),
        ));
        assert!(rsa_verify_pkcs1v15(
            pub_expected,
            RsaHash::Sha512,
            oracle_msg,
            include_bytes!("../tests/testdata/sig_pkcs1_sha512.bin"),
        ));
        assert!(rsa_verify_pss(
            pub_expected,
            RsaHash::Sha256,
            oracle_msg,
            include_bytes!("../tests/testdata/sig_pss_sha256.bin"),
        ));
        assert!(rsa_verify_pss(
            pub_expected,
            RsaHash::Sha384,
            oracle_msg,
            include_bytes!("../tests/testdata/sig_pss_sha384.bin"),
        ));
        assert!(rsa_verify_pss(
            pub_expected,
            RsaHash::Sha512,
            oracle_msg,
            include_bytes!("../tests/testdata/sig_pss_sha512.bin"),
        ));

        // 2. Parse both PKCS#8 and PKCS#1 private keys and verify round-trip signing matches OpenSSL PKCS#1 v1.5 byte-for-byte.
        let sk1 = RsaSigningKey::from_pkcs8_der(pkcs8).expect("parse rsa2048 pkcs8");
        let sk2 = RsaSigningKey::from_pkcs1_der(pkcs1).expect("parse rsa2048 pkcs1");
        assert_eq!(sk1.modulus_len(), 256);
        assert_eq!(sk1.public_key_pkcs1_der(), pub_expected);
        assert_eq!(sk2.public_key_pkcs1_der(), pub_expected);

        let mut sig = [0u8; 256];
        let len = sk1.sign_pkcs1v15(RsaHash::Sha256, oracle_msg, &mut sig).expect("sign pkcs1");
        assert_eq!(len, 256);
        assert_eq!(&sig[..], include_bytes!("../tests/testdata/sig_pkcs1_sha256.bin"));

        for hash in [RsaHash::Sha256, RsaHash::Sha384, RsaHash::Sha512] {
            let msg = b"blaze pure-rust RSA-2048 round-trip";
            let len = sk1.sign_pkcs1v15(hash, msg, &mut sig).expect("sign pkcs1v15");
            assert_eq!(len, 256);
            assert!(rsa_verify_pkcs1v15(pub_expected, hash, msg, &sig));
            assert!(!rsa_verify_pkcs1v15(pub_expected, hash, b"tampered", &sig));
            let mut bad_sig = sig;
            bad_sig[128] ^= 0x01;
            assert!(!rsa_verify_pkcs1v15(pub_expected, hash, msg, &bad_sig));

            let salt = [0x42u8; 64];
            let salt_slice = &salt[..hash.digest_len()];
            let pss_len = sk1.sign_pss(hash, msg, salt_slice, &mut sig).expect("sign pss");
            assert_eq!(pss_len, 256);
            assert!(rsa_verify_pss(pub_expected, hash, msg, &sig));
            assert!(!rsa_verify_pss(pub_expected, hash, b"tampered", &sig));
            let mut bad_pss = sig;
            bad_pss[0] ^= 0x80;
            assert!(!rsa_verify_pss(pub_expected, hash, msg, &bad_pss));
        }
    }

    #[test]
    fn rsa_4096_openssl_oracle_and_sign() {
        let pkcs8 = include_bytes!("../tests/testdata/rsa4096.pkcs8.der");
        let pub_der = include_bytes!("../tests/testdata/rsa4096.pub.der");
        let oracle_msg = include_bytes!("../tests/testdata/msg.bin");
        assert!(rsa_verify_pss(
            pub_der,
            RsaHash::Sha384,
            oracle_msg,
            include_bytes!("../tests/testdata/rsa4096_pss_sha384.bin"),
        ));

        let sk = RsaSigningKey::from_pkcs8_der(pkcs8).expect("parse rsa4096 pkcs8");
        assert_eq!(sk.modulus_len(), 512);
        assert_eq!(sk.public_key_pkcs1_der(), pub_der);
        let mut sig = [0u8; 512];
        let len = sk.sign_pss(RsaHash::Sha384, b"rsa-4096 tls 1.3", &[0x11u8; 48], &mut sig).expect("sign");
        assert_eq!(len, 512);
        assert!(rsa_verify_pss(pub_der, RsaHash::Sha384, b"rsa-4096 tls 1.3", &sig));

        let msg = b"rsa-4096 tls 1.3";
        let mut extended = [0u8; 513];
        extended[..512].copy_from_slice(&sig);
        assert!(!rsa_verify_pss(pub_der, RsaHash::Sha384, msg, &extended));
        assert!(!rsa_verify_pss(pub_der, RsaHash::Sha384, msg, &sig[..511]));
        sig[511] ^= 1;
        assert!(!rsa_verify_pss(pub_der, RsaHash::Sha384, msg, &sig));

        let len = sk.sign_pkcs1v15(RsaHash::Sha384, msg, &mut extended).expect("sign v1.5");
        assert_eq!(len, 512);
        assert!(rsa_verify_pkcs1v15(pub_der, RsaHash::Sha384, msg, &extended[..512]));
        assert!(!rsa_verify_pkcs1v15(pub_der, RsaHash::Sha384, msg, &extended));
        assert!(!rsa_verify_pkcs1v15(pub_der, RsaHash::Sha384, msg, &extended[..511]));
        extended[511] ^= 1;
        assert!(!rsa_verify_pkcs1v15(pub_der, RsaHash::Sha384, msg, &extended[..512]));
    }
}
