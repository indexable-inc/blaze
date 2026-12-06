//! Complete FIPS 203 (August 2024 final standard) ML-KEM-768 and ML-KEM-1024 key encapsulation.
//!
//! Pure `#![no_std]`, zero `unsafe`, zero heap allocation, zero integer narrowing casts, and zero
//! panicking slice indexing.
//!
//! # Security properties
//!
//! - Exact FIPS 203 domain separation (`G(d || k)` with `k = 3` for ML-KEM-768 and `k = 4` for
//!   ML-KEM-1024).
//! - Strict FIPS 203 §7.2 encapsulation key validation: every decoded 12-bit coefficient is
//!   verified `< 3329` once when constructing [`MlKem768EncapKey`] / [`MlKem1024EncapKey`].
//! - Strict FIPS 203 §7.3 decapsulation key validation: verifies both `H(ek) == dk[h]` and the
//!   embedded `ek` modulus check when constructing [`MlKem768DecapKey`] / [`MlKem1024DecapKey`].
//! - Constant-time implicit rejection in decapsulation: ciphertext equality comparison and
//!   selection between `K'` and `J(z || c)` execute with zero secret-dependent branches.
//! - Barrett modular multiplication and compression use zero variable-time division instructions.
//! - Secret material ([`SharedSecret`], [`MlKem768DecapKey`], [`MlKem1024DecapKey`]) redacts
//!   itself in `Debug` and zeroizes on `Drop`.

use core::fmt;

use crate::sha3::{Sha3_512, Shake128, Shake256, sha3_256};
use crate::{ct_eq, ct_eq_mask, ct_select_bytes, zeroize_bytes};

/// ML-KEM-768 encapsulation (public) key length in bytes (`384 * 3 + 32`).
pub const MLKEM768_EK_LEN: usize = 1184;
/// ML-KEM-768 decapsulation (secret) key length in bytes (`768 * 3 + 96`).
pub const MLKEM768_DK_LEN: usize = 2400;
/// ML-KEM-768 ciphertext length in bytes (`32 * (10 * 3 + 4)`).
pub const MLKEM768_CT_LEN: usize = 1088;

/// ML-KEM-1024 encapsulation (public) key length in bytes (`384 * 4 + 32`).
pub const MLKEM1024_EK_LEN: usize = 1568;
/// ML-KEM-1024 decapsulation (secret) key length in bytes (`768 * 4 + 96`).
pub const MLKEM1024_DK_LEN: usize = 3168;
/// ML-KEM-1024 ciphertext length in bytes (`32 * (11 * 4 + 5)`).
pub const MLKEM1024_CT_LEN: usize = 1568;

/// Shared secret length in bytes (256 bits) for all ML-KEM parameter sets.
pub const SHARED_SECRET_LEN: usize = 32;

const Q: u16 = 3329;
const N: usize = 256;
const INV_128_MOD_Q: u16 = 3303;

/// Error returned when decoding or validating ML-KEM keys or ciphertexts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MlKemError {
    /// Byte slice length did not match the algorithm's fixed wire length.
    InvalidLength { expected: usize, got: usize },
    /// Encapsulation key failed FIPS 203 §7.2 modulus validation (`coeff >= 3329`).
    InvalidEncapsulationKey,
    /// Decapsulation key failed FIPS 203 §7.3 hash (`H(ek) != h`) or embedded `ek` modulus check.
    InvalidDecapsulationKey,
}

impl fmt::Display for MlKemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            MlKemError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::ml_kem: invalid byte length (expected {expected}, got {got})"
            ),
            MlKemError::InvalidEncapsulationKey => {
                f.write_str("blaze-pqc::ml_kem: encapsulation key coefficient >= 3329")
            }
            MlKemError::InvalidDecapsulationKey => {
                f.write_str("blaze-pqc::ml_kem: decapsulation key failed H(ek) or modulus check")
            }
        }
    }
}

impl core::error::Error for MlKemError {}

/// A 32-byte KEM shared secret that redacts itself in `Debug`, compares in constant time, and
/// wipes its storage on `Drop`.
pub struct SharedSecret([u8; SHARED_SECRET_LEN]);

impl SharedSecret {
    /// Construct a `SharedSecret` from 32 raw bytes.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; SHARED_SECRET_LEN]) -> Self {
        Self(bytes)
    }

    /// Borrow the 32 shared secret bytes.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; SHARED_SECRET_LEN] {
        &self.0
    }

    /// Copy out the 32 shared secret bytes and zeroize `self` on drop.
    #[inline]
    #[must_use]
    pub fn into_bytes(self) -> [u8; SHARED_SECRET_LEN] {
        self.0
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SharedSecret([REDACTED])")
    }
}

impl PartialEq for SharedSecret {
    fn eq(&self, other: &Self) -> bool {
        ct_eq(&self.0, &other.0)
    }
}

impl Eq for SharedSecret {}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.0);
    }
}

// ---------------------------------------------------------------------------
// Constant-time field arithmetic mod q = 3329 and compile-time NTT tables
// ---------------------------------------------------------------------------

#[inline]
fn add_mod(a: u16, b: u16) -> u16 {
    let s = a + b;
    let (diff, borrow) = s.overflowing_sub(Q);
    let mask = core::hint::black_box(0u16.wrapping_sub(u16::from(borrow)));
    (s & mask) | (diff & !mask)
}

#[inline]
fn sub_mod(a: u16, b: u16) -> u16 {
    let (diff, borrow) = a.overflowing_sub(b);
    let mask = core::hint::black_box(0u16.wrapping_sub(u16::from(borrow)));
    diff.wrapping_add(Q & mask)
}

#[inline]
fn mul_mod(a: u16, b: u16) -> u16 {
    // Exact Barrett reduction for q = 3329: floor(2^32 / 3329) = 1_290_167.
    // For a, b < 3329, prod <= 11_075_584, so rem < 2 * 3329. Zero hardware division.
    const BARRETT_M: u64 = 1_290_167;
    let prod = u64::from(a) * u64::from(b);
    let q_est = (prod * BARRETT_M) >> 32;
    let rem = prod - q_est * u64::from(Q);
    let [lo, hi, ..] = rem.to_le_bytes();
    let r = u16::from_le_bytes([lo, hi]);
    let (sub, borrow) = r.overflowing_sub(Q);
    let mask = core::hint::black_box(0u16.wrapping_sub(u16::from(borrow)));
    (r & mask) | (sub & !mask)
}

/// Compile-time-only modular multiplication used solely to build public `ZETAS`/`GAMMAS` tables.
const fn mul_mod_const(a: u16, b: u16) -> u16 {
    const BARRETT_M: u64 = 1_290_167;
    let prod = u64::from(a) * u64::from(b);
    let q_est = (prod * BARRETT_M) >> 32;
    let rem = prod - q_est * u64::from(Q);
    let [lo, hi, ..] = rem.to_le_bytes();
    let r = u16::from_le_bytes([lo, hi]);
    let (sub, borrow) = r.overflowing_sub(Q);
    let mask = 0u16.wrapping_sub(u16::from(borrow));
    (r & mask) | (sub & !mask)
}

const fn pow_mod(mut base: u16, mut exp: u16) -> u16 {
    let mut acc = 1u16;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = mul_mod_const(acc, base);
        }
        base = mul_mod_const(base, base);
        exp >>= 1;
    }
    acc
}

const fn bit_rev7(mut x: u16) -> u16 {
    let mut r = 0u16;
    let mut i = 0u8;
    while i < 7 {
        r = (r << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    r
}

const fn build_zetas() -> [u16; 128] {
    let mut table = [0u16; 128];
    let mut idx = 0usize;
    let mut i = 0u16;
    while idx < 128 {
        table[idx] = pow_mod(17, bit_rev7(i));
        idx += 1;
        i += 1;
    }
    table
}

const fn build_gammas() -> [u16; 128] {
    let mut table = [0u16; 128];
    let mut idx = 0usize;
    let mut i = 0u16;
    while idx < 128 {
        table[idx] = pow_mod(17, 2 * bit_rev7(i) + 1);
        idx += 1;
        i += 1;
    }
    table
}

/// `ZETAS[i] = 17^(BitRev7(i)) mod 3329` (FIPS 203 Algorithms 9 & 10).
const ZETAS: [u16; 128] = build_zetas();
/// `GAMMAS[i] = 17^(2 * BitRev7(i) + 1) mod 3329` (FIPS 203 Algorithm 11).
const GAMMAS: [u16; 128] = build_gammas();

// ---------------------------------------------------------------------------
// Polynomials in R_q = Z_3329[X]/(X^256 + 1)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Poly([u16; N]);

impl Poly {
    const ZERO: Self = Self([0u16; N]);

    fn zeroize(&mut self) {
        for c in self.0.iter_mut() {
            *c = 0;
        }
        core::hint::black_box(&self.0);
    }

    fn add_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(rhs.0.iter()) {
            *a = add_mod(*a, b);
        }
    }

    fn sub_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(rhs.0.iter()) {
            *a = sub_mod(*a, b);
        }
    }

    /// FIPS 203 Algorithm 9 (`NTT`).
    fn ntt(&mut self) {
        let mut idx = 1usize;
        let mut len = 128usize;
        while len >= 2 {
            let mut start = 0usize;
            while start < N {
                let zeta = ZETAS.get(idx).copied().unwrap_or(1);
                idx += 1;
                let mut j = start;
                while j < start + len {
                    let a = self.0.get(j).copied().unwrap_or(0);
                    let b = self.0.get(j + len).copied().unwrap_or(0);
                    let t = mul_mod(zeta, b);
                    if let Some(hi) = self.0.get_mut(j + len) {
                        *hi = sub_mod(a, t);
                    }
                    if let Some(lo) = self.0.get_mut(j) {
                        *lo = add_mod(a, t);
                    }
                    j += 1;
                }
                start += 2 * len;
            }
            len >>= 1;
        }
    }

    /// FIPS 203 Algorithm 10 (`NTT^-1`).
    fn inv_ntt(&mut self) {
        let mut idx = 127usize;
        let mut len = 2usize;
        while len <= 128 {
            let mut start = 0usize;
            while start < N {
                let zeta = ZETAS.get(idx).copied().unwrap_or(1);
                idx = idx.saturating_sub(1);
                let mut j = start;
                while j < start + len {
                    let a = self.0.get(j).copied().unwrap_or(0);
                    let b = self.0.get(j + len).copied().unwrap_or(0);
                    if let Some(lo) = self.0.get_mut(j) {
                        *lo = add_mod(a, b);
                    }
                    if let Some(hi) = self.0.get_mut(j + len) {
                        *hi = mul_mod(zeta, sub_mod(b, a));
                    }
                    j += 1;
                }
                start += 2 * len;
            }
            len <<= 1;
        }
        for c in self.0.iter_mut() {
            *c = mul_mod(*c, INV_128_MOD_Q);
        }
    }
}

/// FIPS 203 Algorithms 11 & 12 (`MultiplyNTTs` + `BaseCaseMultiply`).
fn multiply_ntts(f: &Poly, g: &Poly) -> Poly {
    let mut out = Poly::ZERO;
    for (i, &gamma) in GAMMAS.iter().enumerate() {
        let idx0 = 2 * i;
        let idx1 = idx0 + 1;
        let a0 = f.0.get(idx0).copied().unwrap_or(0);
        let a1 = f.0.get(idx1).copied().unwrap_or(0);
        let b0 = g.0.get(idx0).copied().unwrap_or(0);
        let b1 = g.0.get(idx1).copied().unwrap_or(0);

        let c0 = add_mod(mul_mod(a0, b0), mul_mod(mul_mod(a1, b1), gamma));
        let c1 = add_mod(mul_mod(a0, b1), mul_mod(a1, b0));
        if let Some(s0) = out.0.get_mut(idx0) {
            *s0 = c0;
        }
        if let Some(s1) = out.0.get_mut(idx1) {
            *s1 = c1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Compress / Decompress & ByteEncode / ByteDecode (FIPS 203 §4.2.1)
// ---------------------------------------------------------------------------

/// Constant-time exact `Compress_d(x) = round((2^d / q) * x) mod 2^d` for `d in {1, 4, 5, 10, 11}`.
#[inline]
const fn compress_d(x: u16, d: u32) -> u16 {
    // Exact Barrett division by 3329 using ceil(2^40 / 3329) = 330_282_857.
    // Verified exhaustively for all x in 0..3329 and d in {1, 4, 5, 10, 11}.
    const M40: u64 = 330_282_857;
    let num = (u64::from(x) << d) + 1664;
    let q_val = (num * M40) >> 40;
    let mask = (1u64 << d) - 1;
    let [lo, hi, ..] = (q_val & mask).to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

/// Exact `Decompress_d(y) = round((q / 2^d) * y)` for `d in {1, 4, 5, 10, 11}`.
#[inline]
const fn decompress_d(y: u16, d: u32) -> u16 {
    let val = (u32::from(Q) * u32::from(y) + (1u32 << (d - 1))) >> d;
    let [lo, hi, ..] = val.to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

/// FIPS 203 Algorithm 5 (`ByteEncode_d`) for `d in {1, 4, 5, 10, 11, 12}`.
fn byte_encode(poly: &Poly, d: u32, out: &mut [u8]) {
    let mask = (1u64 << d) - 1;
    let mut acc = 0u64;
    let mut bits = 0u32;
    let mut out_idx = 0usize;
    for &c in &poly.0 {
        acc |= (u64::from(c) & mask) << bits;
        bits += d;
        while bits >= 8 {
            if let Some(slot) = out.get_mut(out_idx) {
                let [lo, ..] = acc.to_le_bytes();
                *slot = lo;
            }
            out_idx += 1;
            acc >>= 8;
            bits -= 8;
        }
    }
}

/// FIPS 203 Algorithm 6 (`ByteDecode_d`) for `d in {1, 4, 5, 10, 11}`.
fn byte_decode_lt12(bytes: &[u8], d: u32) -> Poly {
    let mask = (1u64 << d) - 1;
    let mut poly = Poly::ZERO;
    let mut acc = 0u64;
    let mut bits = 0u32;
    let mut in_idx = 0usize;
    for slot in poly.0.iter_mut() {
        while bits < d {
            let b = bytes.get(in_idx).copied().unwrap_or(0);
            in_idx += 1;
            acc |= u64::from(b) << bits;
            bits += 8;
        }
        let val = acc & mask;
        acc >>= d;
        bits -= d;
        let [lo, hi, ..] = val.to_le_bytes();
        *slot = u16::from_le_bytes([lo, hi]);
    }
    poly
}

/// FIPS 203 Algorithm 6 (`ByteDecode_12`) with strict modulus check (`< 3329`, FIPS 203 §7.2).
fn byte_decode_12_checked(bytes: &[u8]) -> Result<Poly, MlKemError> {
    let mut poly = Poly::ZERO;
    for pair in 0..128usize {
        let base = pair * 3;
        let b0 = bytes.get(base).copied().unwrap_or(0);
        let b1 = bytes.get(base + 1).copied().unwrap_or(0);
        let b2 = bytes.get(base + 2).copied().unwrap_or(0);
        let c0 = u16::from(b0) | (u16::from(b1 & 0x0f) << 8);
        let c1 = u16::from(b1 >> 4) | (u16::from(b2) << 4);
        if c0 >= Q || c1 >= Q {
            return Err(MlKemError::InvalidEncapsulationKey);
        }
        if let Some(s0) = poly.0.get_mut(pair * 2) {
            *s0 = c0;
        }
        if let Some(s1) = poly.0.get_mut(pair * 2 + 1) {
            *s1 = c1;
        }
    }
    Ok(poly)
}

/// FIPS 203 Algorithm 6 (`ByteDecode_12`) reducing each 12-bit integer modulo `q` for `dk_pke`.
fn byte_decode_12_mod_q(bytes: &[u8]) -> Poly {
    let mut poly = Poly::ZERO;
    for pair in 0..128usize {
        let base = pair * 3;
        let b0 = bytes.get(base).copied().unwrap_or(0);
        let b1 = bytes.get(base + 1).copied().unwrap_or(0);
        let b2 = bytes.get(base + 2).copied().unwrap_or(0);
        let raw0 = u16::from(b0) | (u16::from(b1 & 0x0f) << 8);
        let raw1 = u16::from(b1 >> 4) | (u16::from(b2) << 4);
        let c0 = reduce_12bit(raw0);
        let c1 = reduce_12bit(raw1);
        if let Some(s0) = poly.0.get_mut(pair * 2) {
            *s0 = c0;
        }
        if let Some(s1) = poly.0.get_mut(pair * 2 + 1) {
            *s1 = c1;
        }
    }
    poly
}

#[inline]
fn reduce_12bit(x: u16) -> u16 {
    // 12-bit x <= 4095 < 2 * 3329, so one conditional subtraction brings it into [0, 3329).
    let (sub, borrow) = x.overflowing_sub(Q);
    let mask = core::hint::black_box(0u16.wrapping_sub(u16::from(borrow)));
    (x & mask) | (sub & !mask)
}

// ---------------------------------------------------------------------------
// Sampling: SampleNTT (Algorithm 7) & SamplePolyCBD_2 (Algorithm 8)
// ---------------------------------------------------------------------------

/// FIPS 203 Algorithm 7 (`SampleNTT`): rejection sampling from `SHAKE128(rho || col || row)`.
fn sample_ntt(rho: &[u8; 32], col: u8, row: u8) -> Poly {
    let mut xof = Shake128::new();
    xof.update(rho);
    xof.update(&[col, row]);
    let mut reader = xof.finalize_xof();

    let mut poly = Poly::ZERO;
    let mut j = 0usize;
    let mut buf = [0u8; 3];
    while j < N {
        reader.read(&mut buf);
        let [b0, b1, b2] = buf;
        let d1 = u16::from(b0) + 256 * u16::from(b1 & 0x0f);
        let d2 = u16::from(b1 >> 4) + 16 * u16::from(b2);
        if d1 < Q {
            if let Some(slot) = poly.0.get_mut(j) {
                *slot = d1;
            }
            j += 1;
        }
        if d2 < Q && j < N {
            if let Some(slot) = poly.0.get_mut(j) {
                *slot = d2;
            }
            j += 1;
        }
    }
    poly
}

/// FIPS 203 Algorithm 8 (`SamplePolyCBD_2`) for `eta = 2` (used by both ML-KEM-768 and ML-KEM-1024).
fn sample_poly_cbd2(sigma: &[u8; 32], nonce: u8) -> Poly {
    let mut xof = Shake256::new();
    xof.update(sigma);
    xof.update(&[nonce]);
    let mut bytes = [0u8; 128];
    xof.finalize_xof().read(&mut bytes);

    let mut poly = Poly::ZERO;
    for (idx, &b) in bytes.iter().enumerate() {
        let x0 = (b & 1) + ((b >> 1) & 1);
        let y0 = ((b >> 2) & 1) + ((b >> 3) & 1);
        let x1 = ((b >> 4) & 1) + ((b >> 5) & 1);
        let y1 = ((b >> 6) & 1) + ((b >> 7) & 1);
        if let Some(s0) = poly.0.get_mut(idx * 2) {
            *s0 = sub_mod(u16::from(x0), u16::from(y0));
        }
        if let Some(s1) = poly.0.get_mut(idx * 2 + 1) {
            *s1 = sub_mod(u16::from(x1), u16::from(y1));
        }
    }
    zeroize_bytes(&mut bytes);
    poly
}

/// Hash `G(a || b) -> (first_32, second_32)` via SHA3-512.
fn hash_g(a: &[u8], b: &[u8]) -> ([u8; 32], [u8; 32]) {
    let mut h = Sha3_512::new();
    h.update(a);
    h.update(b);
    let mut full = h.finalize();
    let mut first = [0u8; 32];
    let mut second = [0u8; 32];
    if let Some((l, r)) = full.split_at_checked(32) {
        first.copy_from_slice(l);
        second.copy_from_slice(r);
    }
    zeroize_bytes(&mut full);
    (first, second)
}

/// Hash `J(z || c) -> [u8; 32]` via SHAKE256.
fn hash_j(z: &[u8; 32], c: &[u8]) -> [u8; 32] {
    let mut xof = Shake256::new();
    xof.update(z);
    xof.update(c);
    let mut out = [0u8; 32];
    xof.finalize_xof().read(&mut out);
    out
}

// ---------------------------------------------------------------------------
// Generic FIPS 203 core parameterized over (K, DU, DV)
// ---------------------------------------------------------------------------

/// Validate `ek` per FIPS 203 §7.2: exact length and every 12-bit coefficient `< 3329`.
fn validate_ek<const K: usize>(ek: &[u8]) -> Result<(), MlKemError> {
    let expected = 384 * K + 32;
    if ek.len() != expected {
        return Err(MlKemError::InvalidLength { expected, got: ek.len() });
    }
    for i in 0..K {
        let start = i * 384;
        let chunk = ek.get(start..start + 384).ok_or(MlKemError::InvalidEncapsulationKey)?;
        let _ = byte_decode_12_checked(chunk)?;
    }
    Ok(())
}

/// Validate `dk` per FIPS 203 §7.3: length, embedded `ek` modulus check, and `H(ek) == h`.
fn validate_dk<const K: usize>(dk: &[u8]) -> Result<(), MlKemError> {
    let dk_pke_len = 384 * K;
    let ek_len = 384 * K + 32;
    let expected = dk_pke_len + ek_len + 64;
    if dk.len() != expected {
        return Err(MlKemError::InvalidLength { expected, got: dk.len() });
    }
    let ek = dk.get(dk_pke_len..dk_pke_len + ek_len).ok_or(MlKemError::InvalidDecapsulationKey)?;
    let h_stored = dk
        .get(dk_pke_len + ek_len..dk_pke_len + ek_len + 32)
        .ok_or(MlKemError::InvalidDecapsulationKey)?;
    validate_ek::<K>(ek).map_err(|_| MlKemError::InvalidDecapsulationKey)?;
    let h_computed = sha3_256(ek);
    if !ct_eq(&h_computed, h_stored) {
        return Err(MlKemError::InvalidDecapsulationKey);
    }
    Ok(())
}

/// FIPS 203 Algorithms 13 & 16 (`ML-KEM.KeyGen_internal`).
fn mlkem_keygen<const K: usize, const EK_LEN: usize, const DK_LEN: usize>(
    mut d: [u8; 32],
    mut z: [u8; 32],
) -> ([u8; EK_LEN], [u8; DK_LEN]) {
    let k_byte = u8::try_from(K).unwrap_or(0);
    let (rho, mut sigma) = hash_g(&d, &[k_byte]);

    let mut s_hat = [Poly::ZERO; K];
    let mut e_hat = [Poly::ZERO; K];
    let mut nonce = 0u8;
    for s in s_hat.iter_mut() {
        *s = sample_poly_cbd2(&sigma, nonce);
        s.ntt();
        nonce = nonce.wrapping_add(1);
    }
    for e in e_hat.iter_mut() {
        *e = sample_poly_cbd2(&sigma, nonce);
        e.ntt();
        nonce = nonce.wrapping_add(1);
    }

    let mut ek = [0u8; EK_LEN];
    let mut dk = [0u8; DK_LEN];

    // t_hat = A_hat * s_hat + e_hat; encode t_hat into ek and s_hat into dk_pke.
    for i in 0..K {
        let mut acc = e_hat.get(i).copied().unwrap_or(Poly::ZERO);
        let row_i = u8::try_from(i).unwrap_or(0);
        for (j, s_j) in s_hat.iter().enumerate() {
            let col_j = u8::try_from(j).unwrap_or(0);
            let a_ij = sample_ntt(&rho, col_j, row_i);
            let prod = multiply_ntts(&a_ij, s_j);
            acc.add_assign(&prod);
        }
        if let Some(slot) = ek.get_mut(i * 384..(i + 1) * 384) {
            byte_encode(&acc, 12, slot);
        }
        if let Some(slot) = dk.get_mut(i * 384..(i + 1) * 384) {
            let s_i = s_hat.get(i).copied().unwrap_or(Poly::ZERO);
            byte_encode(&s_i, 12, slot);
        }
    }

    let dk_pke_len = 384 * K;
    if let Some(rho_slot) = ek.get_mut(dk_pke_len..dk_pke_len + 32) {
        rho_slot.copy_from_slice(&rho);
    }

    // dk = dk_pke || ek || H(ek) || z
    let h_ek = sha3_256(&ek);
    if let Some(ek_slot) = dk.get_mut(dk_pke_len..dk_pke_len + EK_LEN) {
        ek_slot.copy_from_slice(&ek);
    }
    if let Some(h_slot) = dk.get_mut(dk_pke_len + EK_LEN..dk_pke_len + EK_LEN + 32) {
        h_slot.copy_from_slice(&h_ek);
    }
    if let Some(z_slot) = dk.get_mut(dk_pke_len + EK_LEN + 32..dk_pke_len + EK_LEN + 64) {
        z_slot.copy_from_slice(&z);
    }

    zeroize_bytes(&mut d);
    zeroize_bytes(&mut z);
    zeroize_bytes(&mut sigma);
    for p in s_hat.iter_mut() {
        p.zeroize();
    }
    for p in e_hat.iter_mut() {
        p.zeroize();
    }

    (ek, dk)
}

/// FIPS 203 Algorithm 14 (`K-PKE.Encrypt`).
fn kpke_encrypt<const K: usize, const DU: u32, const DV: u32, const CT_LEN: usize>(
    ek: &[u8],
    m: &[u8; 32],
    r: &[u8; 32],
) -> [u8; CT_LEN] {
    let dk_pke_len = 384 * K;
    let mut t_hat = [Poly::ZERO; K];
    for (i, slot) in t_hat.iter_mut().enumerate() {
        if let Some(chunk) = ek.get(i * 384..(i + 1) * 384) {
            *slot = byte_decode_12_mod_q(chunk);
        }
    }
    let mut rho = [0u8; 32];
    if let Some(rho_slice) = ek.get(dk_pke_len..dk_pke_len + 32) {
        rho.copy_from_slice(rho_slice);
    }

    let mut y_hat = [Poly::ZERO; K];
    let mut e1 = [Poly::ZERO; K];
    let mut nonce = 0u8;
    for y in y_hat.iter_mut() {
        *y = sample_poly_cbd2(r, nonce);
        y.ntt();
        nonce = nonce.wrapping_add(1);
    }
    for e in e1.iter_mut() {
        *e = sample_poly_cbd2(r, nonce);
        nonce = nonce.wrapping_add(1);
    }
    let mut e2 = sample_poly_cbd2(r, nonce);

    let mut ct = [0u8; CT_LEN];
    let u_poly_bytes = usize::try_from(32 * DU).unwrap_or(0);

    // u[i] = NTT^-1(sum_j A_hat[j][i] * y_hat[j]) + e1[i]
    for i in 0..K {
        let mut acc = Poly::ZERO;
        let col_i = u8::try_from(i).unwrap_or(0);
        for (j, y_j) in y_hat.iter().enumerate() {
            let row_j = u8::try_from(j).unwrap_or(0);
            // (A^T)[i][j] = A[j][i] = SampleNTT(rho || i || j).
            let a_ji = sample_ntt(&rho, col_i, row_j);
            let prod = multiply_ntts(&a_ji, y_j);
            acc.add_assign(&prod);
        }
        acc.inv_ntt();
        if let Some(e1_i) = e1.get(i) {
            acc.add_assign(e1_i);
        }
        for c in acc.0.iter_mut() {
            *c = compress_d(*c, DU);
        }
        if let Some(slot) = ct.get_mut(i * u_poly_bytes..(i + 1) * u_poly_bytes) {
            byte_encode(&acc, DU, slot);
        }
    }

    // mu = Decompress_1(ByteDecode_1(m))
    let mut mu = byte_decode_lt12(m, 1);
    for c in mu.0.iter_mut() {
        *c = decompress_d(*c, 1);
    }

    // v = NTT^-1(sum_i t_hat[i] * y_hat[i]) + e2 + mu
    let mut v = Poly::ZERO;
    for (t_i, y_i) in t_hat.iter().zip(y_hat.iter()) {
        let prod = multiply_ntts(t_i, y_i);
        v.add_assign(&prod);
    }
    v.inv_ntt();
    v.add_assign(&e2);
    v.add_assign(&mu);
    for c in v.0.iter_mut() {
        *c = compress_d(*c, DV);
    }

    let c1_len = K * u_poly_bytes;
    let c2_len = usize::try_from(32 * DV).unwrap_or(0);
    if let Some(slot) = ct.get_mut(c1_len..c1_len + c2_len) {
        byte_encode(&v, DV, slot);
    }

    for p in y_hat.iter_mut() {
        p.zeroize();
    }
    for p in e1.iter_mut() {
        p.zeroize();
    }
    e2.zeroize();
    mu.zeroize();

    ct
}

/// FIPS 203 Algorithm 15 (`K-PKE.Decrypt`).
fn kpke_decrypt<const K: usize, const DU: u32, const DV: u32>(
    dk_pke: &[u8],
    ct: &[u8],
) -> [u8; 32] {
    let u_poly_bytes = usize::try_from(32 * DU).unwrap_or(0);
    let c1_len = K * u_poly_bytes;
    let c2_len = usize::try_from(32 * DV).unwrap_or(0);

    let mut inner = Poly::ZERO;
    for i in 0..K {
        let mut u_i = ct
            .get(i * u_poly_bytes..(i + 1) * u_poly_bytes)
            .map(|chunk| byte_decode_lt12(chunk, DU))
            .unwrap_or(Poly::ZERO);
        for c in u_i.0.iter_mut() {
            *c = decompress_d(*c, DU);
        }
        u_i.ntt();

        let mut s_i = dk_pke
            .get(i * 384..(i + 1) * 384)
            .map(byte_decode_12_mod_q)
            .unwrap_or(Poly::ZERO);
        let prod = multiply_ntts(&s_i, &u_i);
        inner.add_assign(&prod);
        s_i.zeroize();
    }
    inner.inv_ntt();

    let mut v = ct
        .get(c1_len..c1_len + c2_len)
        .map(|chunk| byte_decode_lt12(chunk, DV))
        .unwrap_or(Poly::ZERO);
    for c in v.0.iter_mut() {
        *c = decompress_d(*c, DV);
    }

    v.sub_assign(&inner);
    for c in v.0.iter_mut() {
        *c = compress_d(*c, 1);
    }

    let mut m = [0u8; 32];
    byte_encode(&v, 1, &mut m);
    v.zeroize();
    inner.zeroize();
    m
}

/// FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`).
fn mlkem_encaps<const K: usize, const DU: u32, const DV: u32, const CT_LEN: usize>(
    ek: &[u8],
    mut m: [u8; 32],
) -> ([u8; CT_LEN], SharedSecret) {
    let h_ek = sha3_256(ek);
    let (k_shared, mut r) = hash_g(&m, &h_ek);
    let ct = kpke_encrypt::<K, DU, DV, CT_LEN>(ek, &m, &r);
    zeroize_bytes(&mut m);
    zeroize_bytes(&mut r);
    (ct, SharedSecret(k_shared))
}

/// FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`) with constant-time implicit rejection.
fn mlkem_decaps<
    const K: usize,
    const DU: u32,
    const DV: u32,
    const CT_LEN: usize,
    const PLANT_SKIP_IMPLICIT_REJECT: bool,
>(
    dk: &[u8],
    ct: &[u8; CT_LEN],
) -> SharedSecret {
    let dk_pke_len = 384 * K;
    let ek_len = 384 * K + 32;

    let dk_pke = dk.get(..dk_pke_len).unwrap_or(&[]);
    let ek_pke = dk.get(dk_pke_len..dk_pke_len + ek_len).unwrap_or(&[]);
    let h_slice = dk.get(dk_pke_len + ek_len..dk_pke_len + ek_len + 32).unwrap_or(&[]);
    let mut z = [0u8; 32];
    if let Some(z_slice) = dk.get(dk_pke_len + ek_len + 32..dk_pke_len + ek_len + 64) {
        z.copy_from_slice(z_slice);
    }

    let mut m_prime = kpke_decrypt::<K, DU, DV>(dk_pke, ct);
    let (mut k_prime, mut r_prime) = hash_g(&m_prime, h_slice);
    let mut k_bar = hash_j(&z, ct);
    let ct_prime = kpke_encrypt::<K, DU, DV, CT_LEN>(ek_pke, &m_prime, &r_prime);

    // Constant-time selection: 0xFF if ct == ct_prime, 0x00 otherwise (with black_box barrier).
    let eq_mask = if PLANT_SKIP_IMPLICIT_REJECT { 0xff } else { ct_eq_mask(ct, &ct_prime) };
    let mut out = [0u8; SHARED_SECRET_LEN];
    ct_select_bytes(eq_mask, &k_prime, &k_bar, &mut out);

    zeroize_bytes(&mut m_prime);
    zeroize_bytes(&mut r_prime);
    zeroize_bytes(&mut k_prime);
    zeroize_bytes(&mut k_bar);
    zeroize_bytes(&mut z);

    SharedSecret(out)
}

// ---------------------------------------------------------------------------
// Public ML-KEM-768 types
// ---------------------------------------------------------------------------

/// Validated FIPS 203 ML-KEM-768 encapsulation (public) key (`1184` bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MlKem768EncapKey {
    bytes: [u8; MLKEM768_EK_LEN],
}

impl MlKem768EncapKey {
    /// Decode and validate a 1184-byte ML-KEM-768 encapsulation key (FIPS 203 §7.2 modulus check).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlKemError> {
        validate_ek::<3>(bytes)?;
        let mut arr = [0u8; MLKEM768_EK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 1184-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MLKEM768_EK_LEN] {
        &self.bytes
    }

    /// Encapsulate a fresh shared secret using explicit 32-byte randomness `m` (FIPS 203 Alg. 17).
    #[must_use]
    pub fn encapsulate(&self, m: [u8; 32]) -> (MlKem768Ciphertext, SharedSecret) {
        let (ct, ss) = mlkem_encaps::<3, 10, 4, MLKEM768_CT_LEN>(&self.bytes, m);
        (MlKem768Ciphertext { bytes: ct }, ss)
    }
}

/// Validated FIPS 203 ML-KEM-768 decapsulation (secret) key (`2400` bytes).
///
/// Redacts itself in `Debug` and zeroizes its backing bytes on `Drop`.
pub struct MlKem768DecapKey {
    bytes: [u8; MLKEM768_DK_LEN],
}

impl MlKem768DecapKey {
    /// Decode and validate a 2400-byte ML-KEM-768 decapsulation key (FIPS 203 §7.3).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlKemError> {
        validate_dk::<3>(bytes)?;
        let mut arr = [0u8; MLKEM768_DK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 2400-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MLKEM768_DK_LEN] {
        &self.bytes
    }

    /// Decapsulate `ct` in constant time with implicit rejection (FIPS 203 Alg. 18).
    #[must_use]
    pub fn decapsulate(&self, ct: &MlKem768Ciphertext) -> SharedSecret {
        mlkem_decaps::<3, 10, 4, MLKEM768_CT_LEN, false>(&self.bytes, &ct.bytes)
    }
}

impl fmt::Debug for MlKem768DecapKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("MlKem768DecapKey([REDACTED])")
    }
}

impl Drop for MlKem768DecapKey {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

/// FIPS 203 ML-KEM-768 ciphertext (`1088` bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MlKem768Ciphertext {
    bytes: [u8; MLKEM768_CT_LEN],
}

impl MlKem768Ciphertext {
    /// Decode a 1088-byte ML-KEM-768 ciphertext.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlKemError> {
        if bytes.len() != MLKEM768_CT_LEN {
            return Err(MlKemError::InvalidLength {
                expected: MLKEM768_CT_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; MLKEM768_CT_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 1088-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MLKEM768_CT_LEN] {
        &self.bytes
    }
}

/// FIPS 203 ML-KEM-768 key pair.
pub struct MlKem768KeyPair {
    ek: MlKem768EncapKey,
    dk: MlKem768DecapKey,
}

impl MlKem768KeyPair {
    /// Deterministically generate an ML-KEM-768 key pair from explicit seeds `(d, z)`
    /// (FIPS 203 Alg. 16).
    #[must_use]
    pub fn generate(d: [u8; 32], z: [u8; 32]) -> Self {
        let (ek_bytes, dk_bytes) = mlkem_keygen::<3, MLKEM768_EK_LEN, MLKEM768_DK_LEN>(d, z);
        Self { ek: MlKem768EncapKey { bytes: ek_bytes }, dk: MlKem768DecapKey { bytes: dk_bytes } }
    }

    /// Borrow the encapsulation (public) key.
    #[inline]
    #[must_use]
    pub const fn encap_key(&self) -> &MlKem768EncapKey {
        &self.ek
    }

    /// Borrow the decapsulation (secret) key.
    #[inline]
    #[must_use]
    pub const fn decap_key(&self) -> &MlKem768DecapKey {
        &self.dk
    }

    /// Split into owned encapsulation (public) and decapsulation (secret) keys.
    #[inline]
    #[must_use]
    pub fn into_parts(self) -> (MlKem768EncapKey, MlKem768DecapKey) {
        (self.ek, self.dk)
    }
}

/// Crate-internal ML-KEM-768 encapsulation over an already-validated 1184-byte `ek` slice
/// (used by [`crate::hybrid::XWingPublicKey`] to uphold verify-once).
#[inline]
pub(crate) fn encapsulate_768_prevalidated(
    ek_bytes: &[u8],
    m: [u8; 32],
) -> (MlKem768Ciphertext, SharedSecret) {
    let (ct, ss) = mlkem_encaps::<3, 10, 4, MLKEM768_CT_LEN>(ek_bytes, m);
    (MlKem768Ciphertext { bytes: ct }, ss)
}

impl fmt::Debug for MlKem768KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MlKem768KeyPair")
            .field("ek", &self.ek)
            .field("dk", &"[REDACTED]")
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Public ML-KEM-1024 types
// ---------------------------------------------------------------------------

/// Validated FIPS 203 ML-KEM-1024 encapsulation (public) key (`1568` bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MlKem1024EncapKey {
    bytes: [u8; MLKEM1024_EK_LEN],
}

impl MlKem1024EncapKey {
    /// Decode and validate a 1568-byte ML-KEM-1024 encapsulation key (FIPS 203 §7.2 modulus check).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlKemError> {
        validate_ek::<4>(bytes)?;
        let mut arr = [0u8; MLKEM1024_EK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 1568-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MLKEM1024_EK_LEN] {
        &self.bytes
    }

    /// Encapsulate a fresh shared secret using explicit 32-byte randomness `m` (FIPS 203 Alg. 17).
    #[must_use]
    pub fn encapsulate(&self, m: [u8; 32]) -> (MlKem1024Ciphertext, SharedSecret) {
        let (ct, ss) = mlkem_encaps::<4, 11, 5, MLKEM1024_CT_LEN>(&self.bytes, m);
        (MlKem1024Ciphertext { bytes: ct }, ss)
    }
}

/// Validated FIPS 203 ML-KEM-1024 decapsulation (secret) key (`3168` bytes).
///
/// Redacts itself in `Debug` and zeroizes its backing bytes on `Drop`.
pub struct MlKem1024DecapKey {
    bytes: [u8; MLKEM1024_DK_LEN],
}

impl MlKem1024DecapKey {
    /// Decode and validate a 3168-byte ML-KEM-1024 decapsulation key (FIPS 203 §7.3).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlKemError> {
        validate_dk::<4>(bytes)?;
        let mut arr = [0u8; MLKEM1024_DK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 3168-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MLKEM1024_DK_LEN] {
        &self.bytes
    }

    /// Decapsulate `ct` in constant time with implicit rejection (FIPS 203 Alg. 18).
    #[must_use]
    pub fn decapsulate(&self, ct: &MlKem1024Ciphertext) -> SharedSecret {
        mlkem_decaps::<4, 11, 5, MLKEM1024_CT_LEN, false>(&self.bytes, &ct.bytes)
    }
}

impl fmt::Debug for MlKem1024DecapKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("MlKem1024DecapKey([REDACTED])")
    }
}

impl Drop for MlKem1024DecapKey {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

/// FIPS 203 ML-KEM-1024 ciphertext (`1568` bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MlKem1024Ciphertext {
    bytes: [u8; MLKEM1024_CT_LEN],
}

impl MlKem1024Ciphertext {
    /// Decode a 1568-byte ML-KEM-1024 ciphertext.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlKemError> {
        if bytes.len() != MLKEM1024_CT_LEN {
            return Err(MlKemError::InvalidLength {
                expected: MLKEM1024_CT_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; MLKEM1024_CT_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 1568-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MLKEM1024_CT_LEN] {
        &self.bytes
    }
}

/// FIPS 203 ML-KEM-1024 key pair.
pub struct MlKem1024KeyPair {
    ek: MlKem1024EncapKey,
    dk: MlKem1024DecapKey,
}

impl MlKem1024KeyPair {
    /// Deterministically generate an ML-KEM-1024 key pair from explicit seeds `(d, z)`
    /// (FIPS 203 Alg. 16).
    #[must_use]
    pub fn generate(d: [u8; 32], z: [u8; 32]) -> Self {
        let (ek_bytes, dk_bytes) = mlkem_keygen::<4, MLKEM1024_EK_LEN, MLKEM1024_DK_LEN>(d, z);
        Self {
            ek: MlKem1024EncapKey { bytes: ek_bytes },
            dk: MlKem1024DecapKey { bytes: dk_bytes },
        }
    }

    /// Borrow the encapsulation (public) key.
    #[inline]
    #[must_use]
    pub const fn encap_key(&self) -> &MlKem1024EncapKey {
        &self.ek
    }

    /// Borrow the decapsulation (secret) key.
    #[inline]
    #[must_use]
    pub const fn decap_key(&self) -> &MlKem1024DecapKey {
        &self.dk
    }

    /// Split into owned encapsulation (public) and decapsulation (secret) keys.
    #[inline]
    #[must_use]
    pub fn into_parts(self) -> (MlKem1024EncapKey, MlKem1024DecapKey) {
        (self.ek, self.dk)
    }
}

impl fmt::Debug for MlKem1024KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MlKem1024KeyPair")
            .field("ek", &self.ek)
            .field("dk", &"[REDACTED]")
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ntt_and_compression_exact_invariants() {
        // NTT(INTT(p)) == p and MultiplyNTTs matches schoolbook mod (X^256 + 1, 3329).
        let mut p1 = Poly::ZERO;
        let mut p2 = Poly::ZERO;
        for i in 0..N {
            let idx = u16::try_from(i).unwrap_or(0);
            p1.0[i] = (idx * 37 + 5) % Q;
            p2.0[i] = (idx * 113 + 19) % Q;
        }
        let mut f_ntt = p1;
        f_ntt.ntt();
        let mut f_back = f_ntt;
        f_back.inv_ntt();
        assert_eq!(f_back.0, p1.0);

        let mut g_ntt = p2;
        g_ntt.ntt();
        let mut prod_ntt = multiply_ntts(&f_ntt, &g_ntt);
        prod_ntt.inv_ntt();

        let mut school = Poly::ZERO;
        for i in 0..N {
            for j in 0..N {
                let term = mul_mod(p1.0[i], p2.0[j]);
                if i + j < N {
                    school.0[i + j] = add_mod(school.0[i + j], term);
                } else {
                    school.0[i + j - N] = sub_mod(school.0[i + j - N], term);
                }
            }
        }
        assert_eq!(prod_ntt.0, school.0);

        // Exhaustive check that Barrett compress_d matches exact integer rounding for every x < 3329.
        for d in [1u32, 4, 5, 10, 11] {
            let mask = (1u32 << d) - 1;
            for x in 0..Q {
                let expected = (((u32::from(x) << d) + 1664) / u32::from(Q)) & mask;
                assert_eq!(u32::from(compress_d(x, d)), expected);
            }
        }
    }

    #[test]
    fn mlkem768_round_trip_and_implicit_rejection() {
        let d = [0x11u8; 32];
        let z = [0x22u8; 32];
        let m = [0x33u8; 32];

        let kp = MlKem768KeyPair::generate(d, z);
        // Key serialization round-trip validates cleanly.
        let ek = MlKem768EncapKey::from_bytes(kp.encap_key().as_bytes()).expect("valid ek");
        let dk = MlKem768DecapKey::from_bytes(kp.decap_key().as_bytes()).expect("valid dk");

        // FIPS 203 §7.3 layout check: dk[1152..2336] == ek, dk[2336..2368] == H(ek), dk[2368..2400] == z.
        assert_eq!(&dk.as_bytes()[1152..2336], ek.as_bytes().as_slice());
        assert_eq!(&dk.as_bytes()[2336..2368], &sha3_256(ek.as_bytes()));
        assert_eq!(&dk.as_bytes()[2368..2400], &z);

        let (ct, ss_enc) = ek.encapsulate(m);
        let ct_rt = MlKem768Ciphertext::from_bytes(ct.as_bytes()).expect("valid ct");
        let ss_dec = dk.decapsulate(&ct_rt);
        assert_eq!(ss_enc, ss_dec);

        // Corrupted ciphertext must yield pseudorandom implicit-rejection secret J(z || ct_bad).
        let mut bad_ct_bytes = *ct.as_bytes();
        bad_ct_bytes[0] ^= 0x01;
        let bad_ct = MlKem768Ciphertext::from_bytes(&bad_ct_bytes).expect("bad ct len");
        let ss_rej = dk.decapsulate(&bad_ct);
        assert_ne!(ss_rej, ss_enc);
        let expected_rej = hash_j(&z, &bad_ct_bytes);
        assert_eq!(ss_rej.as_bytes(), &expected_rej);

        // Planted-bug control: skipping implicit rejection fails to match J(z || ct_bad).
        let ss_planted =
            mlkem_decaps::<3, 10, 4, MLKEM768_CT_LEN, true>(dk.as_bytes(), &bad_ct_bytes);
        assert_ne!(ss_planted.as_bytes(), &expected_rej);
    }

    #[test]
    fn mlkem1024_round_trip_and_implicit_rejection() {
        let d = [0x44u8; 32];
        let z = [0x55u8; 32];
        let m = [0x66u8; 32];

        let kp = MlKem1024KeyPair::generate(d, z);
        let ek = MlKem1024EncapKey::from_bytes(kp.encap_key().as_bytes()).expect("valid ek");
        let dk = MlKem1024DecapKey::from_bytes(kp.decap_key().as_bytes()).expect("valid dk");

        // FIPS 203 §7.3 layout check: dk[1536..3104] == ek, dk[3104..3136] == H(ek), dk[3136..3168] == z.
        assert_eq!(&dk.as_bytes()[1536..3104], ek.as_bytes().as_slice());
        assert_eq!(&dk.as_bytes()[3104..3136], &sha3_256(ek.as_bytes()));
        assert_eq!(&dk.as_bytes()[3136..3168], &z);

        let (ct, ss_enc) = ek.encapsulate(m);
        let ss_dec = dk.decapsulate(&ct);
        assert_eq!(ss_enc, ss_dec);

        let mut bad_ct_bytes = *ct.as_bytes();
        bad_ct_bytes[MLKEM1024_CT_LEN - 1] ^= 0x80;
        let bad_ct = MlKem1024Ciphertext::from_bytes(&bad_ct_bytes).expect("bad ct len");
        let ss_rej = dk.decapsulate(&bad_ct);
        assert_ne!(ss_rej, ss_enc);
        assert_eq!(ss_rej.as_bytes(), &hash_j(&z, &bad_ct_bytes));
    }

    #[test]
    fn fips203_modulus_and_dk_validation_rejects_malformed_keys() {
        let kp = MlKem768KeyPair::generate([0x01u8; 32], [0x02u8; 32]);

        // Set first 12-bit coefficient to 3329 (0x0D01) -> must be rejected.
        let mut bad_ek = *kp.encap_key().as_bytes();
        bad_ek[0] = 0x01;
        bad_ek[1] = (bad_ek[1] & 0xf0) | 0x0d;
        assert_eq!(
            MlKem768EncapKey::from_bytes(&bad_ek),
            Err(MlKemError::InvalidEncapsulationKey)
        );

        // Set first 12-bit coefficient to 4095 (0x0FFF) -> must be rejected.
        bad_ek[0] = 0xff;
        bad_ek[1] |= 0x0f;
        assert_eq!(
            MlKem768EncapKey::from_bytes(&bad_ek),
            Err(MlKemError::InvalidEncapsulationKey)
        );

        // Wrong length -> InvalidLength.
        assert_eq!(
            MlKem768EncapKey::from_bytes(&[0u8; 10]),
            Err(MlKemError::InvalidLength { expected: MLKEM768_EK_LEN, got: 10 })
        );

        // Corrupt H(ek) inside dk -> InvalidDecapsulationKey.
        let mut bad_dk = *kp.decap_key().as_bytes();
        bad_dk[2336] ^= 0x01;
        assert_eq!(
            MlKem768DecapKey::from_bytes(&bad_dk).err(),
            Some(MlKemError::InvalidDecapsulationKey)
        );

        // Corrupt embedded ek coefficient >= 3329 AND update H(ek) -> still rejected by modulus check.
        let mut bad_dk2 = *kp.decap_key().as_bytes();
        bad_dk2[1152] = 0xff;
        bad_dk2[1153] |= 0x0f;
        let new_h = sha3_256(&bad_dk2[1152..2336]);
        bad_dk2[2336..2368].copy_from_slice(&new_h);
        assert_eq!(
            MlKem768DecapKey::from_bytes(&bad_dk2).err(),
            Some(MlKemError::InvalidDecapsulationKey)
        );
    }

    #[test]
    fn fips203_domain_separation_differs_across_k() {
        // FIPS 203 final appends `k` to `d` before hashing with G: same `(d, z)` must produce
        // distinct `rho` seeds (last 32 bytes of `ek`) for ML-KEM-768 vs ML-KEM-1024.
        let d = [0xaa; 32];
        let z = [0xbb; 32];
        let kp768 = MlKem768KeyPair::generate(d, z);
        let kp1024 = MlKem1024KeyPair::generate(d, z);
        let rho768 = &kp768.encap_key().as_bytes()[MLKEM768_EK_LEN - 32..];
        let rho1024 = &kp1024.encap_key().as_bytes()[MLKEM1024_EK_LEN - 32..];
        assert_ne!(rho768, rho1024);

        // Verify rho768 matches first 32 bytes of SHA3-512(d || 3).
        let mut g768 = Sha3_512::new();
        g768.update(&d);
        g768.update(&[3]);
        assert_eq!(rho768, &g768.finalize()[..32]);

        let mut g1024 = Sha3_512::new();
        g1024.update(&d);
        g1024.update(&[4]);
        assert_eq!(rho1024, &g1024.finalize()[..32]);
    }
}
