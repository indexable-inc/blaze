//! Complete FIPS 204 (August 2024 final standard) `ML-DSA-65` post-quantum digital signatures.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero heap allocation,
//! zero integer narrowing `as` casts, zero panicking slice indexing, and zero ambient RNG.
//!
//! # Parameters (`ML-DSA-65`, FIPS 204 Table 1 & Table 2)
//!
//! - `q = 8_380_417` (`2^23 - 2^13 + 1`), `n = 256`, primitive 512th root `zeta = 1753`.
//! - `d = 13`, `k = 6`, `l = 5`, `eta = 4`, `tau = 49`, `beta = 196`.
//! - `gamma1 = 2^19 = 524_288`, `gamma2 = (q - 1) / 32 = 261_888`, `omega = 55`, `lambda = 192`.
//! - Public key: `1952` bytes (`rho (32) || t1 (6 * 320)`).
//! - Secret key: `4032` bytes (`rho (32) || K (32) || tr (64) || s1 (640) || s2 (768) || t0 (2496)`).
//! - Signature: `3309` bytes (`c_tilde (48) || z (3200) || h (61)`).
//!
//! # Security properties
//!
//! - Exact FIPS 204 domain separation in KeyGen (`SHAKE256(seed || k || l, 128)`), Sign (`H(tr || M')`,
//!   `H(K || rnd || mu)`), and Pure ML-DSA (`M' = 0x00 || len(ctx) || ctx || M`, `ctx.len() <= 255`).
//! - Constant-time Montgomery arithmetic, branchless `caddq`/`freeze`/`center_mod_q`/`Decompose`/
//!   `MakeHint`/`UseHint`/infinity-norm checks with `core::hint::black_box` barriers and zero
//!   secret-indexed table lookups (`ExpandA` and `SampleInBall` run exclusively on public inputs
//!   `rho` and `c_tilde`).
//! - Strict canonical verification: enforces `||z||_inf < gamma1 - beta` and all three FIPS 204
//!   Algorithm 21 canonical hint invariants (monotonic bounds `<= omega`, strictly increasing
//!   per-polynomial indices, and zero unused padding bytes).
//! - [`MlDsa65SecretKey`] redacts itself in `Debug` and zeroizes its backing bytes on `Drop`.

#![blaze::sans_io]

use core::fmt;
use core::hint::black_box;

use crate::ct::{Choice, zeroize_bytes};
use crate::sha3::{Shake128, Shake256};
use crate::ct_eq;

/// `ML-DSA-65` public key length in bytes (`32 + 6 * 320 = 1952`).
pub const ML_DSA_65_PK_LEN: usize = 1952;
/// `ML-DSA-65` secret key length in bytes (`32 + 32 + 64 + 5 * 128 + 6 * 128 + 6 * 416 = 4032`).
pub const ML_DSA_65_SK_LEN: usize = 4032;
/// `ML-DSA-65` signature length in bytes (`48 + 5 * 640 + 61 = 3309`).
pub const ML_DSA_65_SIG_LEN: usize = 3309;
/// `ML-DSA-65` key generation seed length in bytes (`xi`, 256 bits).
pub const ML_DSA_65_SEED_LEN: usize = 32;
/// `ML-DSA-65` signing randomness length in bytes (`rnd`, 256 bits; all-zero = deterministic mode).
pub const ML_DSA_65_RND_LEN: usize = 32;

const Q: i32 = 8_380_417;
const Q_I64: i64 = 8_380_417;
const Q_U64: u64 = 8_380_417;
const HALF_Q: i32 = (Q - 1) / 2; // 4_190_208
const HALF_Q_U64: u64 = 4_190_208;
const QINV: i32 = 58_728_449; // q^(-1) mod 2^32 (0x0380_2001)
const QINV_U64: u64 = 58_728_449;
const ZETA: u64 = 1753;

const N: usize = 256;
const D: usize = 13;
const K: usize = 6;
const L: usize = 5;
const K_U8: u8 = 6;
const L_U8: u8 = 5;
const L_U16: u16 = 5;
const ETA: i32 = 4;
const TWO_ETA_U8: u8 = 8;
const TAU: usize = 49;
const BETA: i32 = 196; // TAU * ETA
const GAMMA1: i32 = 1 << 19; // 524_288
const GAMMA2: i32 = (Q - 1) / 32; // 261_888
const OMEGA: usize = 55;
const OMEGA_U32: u32 = 55;
const C_TILDE_LEN: usize = 48; // lambda / 4 = 192 / 4

const POLY_T1_PACKED_LEN: usize = 320; // 256 * 10 / 8
const POLY_T0_PACKED_LEN: usize = 416; // 256 * 13 / 8
const POLY_ETA_PACKED_LEN: usize = 128; // 256 * 4 / 8
const POLY_Z_PACKED_LEN: usize = 640; // 256 * 20 / 8
const POLY_W1_PACKED_LEN: usize = 128; // 256 * 4 / 8
const HINT_PACKED_LEN: usize = OMEGA + K; // 61

const KEY_OFFSET: usize = 32;
const TR_OFFSET: usize = 64;
const S1_OFFSET: usize = 128;
const S2_OFFSET: usize = S1_OFFSET + L * POLY_ETA_PACKED_LEN; // 768
const T0_OFFSET: usize = S2_OFFSET + K * POLY_ETA_PACKED_LEN; // 1536

const SIG_Z_OFFSET: usize = C_TILDE_LEN; // 48
const SIG_HINT_OFFSET: usize = SIG_Z_OFFSET + L * POLY_Z_PACKED_LEN; // 3248

const R_MOD_Q: u64 = (1u64 << 32) % Q_U64; // 4_193_792
const R2_MOD_Q: u64 = (R_MOD_Q * R_MOD_Q) % Q_U64;
const INV_256_MOD_Q: u64 = 8_347_681; // 256^(-1) mod Q

/// Error returned by FIPS 204 `ML-DSA-65` key decoding, signing, or verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MlDsaError {
    /// Byte slice length did not match the algorithm's fixed wire length.
    InvalidLength { expected: usize, got: usize },
    /// Secret key encoding contained out-of-range `s1`/`s2` nibble values (`> 2 * eta`).
    InvalidSecretKey,
    /// Pure ML-DSA context string exceeded the 255-byte FIPS 204 limit.
    ContextTooLong { len: usize },
    /// Rejection sampling loop exhausted `u16` nonce space (malformed secret key).
    SigningFailed,
    /// Signature failed canonical decoding, norm bound, or commitment verification.
    VerificationFailed,
}

impl fmt::Display for MlDsaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            MlDsaError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::mldsa65: invalid byte length (expected {expected}, got {got})"
            ),
            MlDsaError::InvalidSecretKey => {
                f.write_str("blaze-pqc::mldsa65: secret key encoding is invalid")
            }
            MlDsaError::ContextTooLong { len } => write!(
                f,
                "blaze-pqc::mldsa65: context length {len} exceeds FIPS 204 maximum of 255 bytes"
            ),
            MlDsaError::SigningFailed => {
                f.write_str("blaze-pqc::mldsa65: signing rejection loop exhausted")
            }
            MlDsaError::VerificationFailed => {
                f.write_str("blaze-pqc::mldsa65: signature verification failed")
            }
        }
    }
}

impl core::error::Error for MlDsaError {}

// ---------------------------------------------------------------------------
// Zero-cast integer bit helpers & compile-time FIPS 204 NTT zeta table
// ---------------------------------------------------------------------------

#[inline]
const fn i64_low_i32(x: i64) -> i32 {
    let [b0, b1, b2, b3, ..] = x.to_le_bytes();
    i32::from_le_bytes([b0, b1, b2, b3])
}

#[inline]
const fn u64_low_i32(x: u64) -> i32 {
    let [b0, b1, b2, b3, ..] = x.to_le_bytes();
    i32::from_le_bytes([b0, b1, b2, b3])
}

#[inline]
const fn u32_low_u8(x: u32) -> u8 {
    let [b0, ..] = x.to_le_bytes();
    b0
}

#[inline]
const fn i32_to_u32_bits(x: i32) -> u32 {
    u32::from_le_bytes(x.to_le_bytes())
}

#[inline]
const fn to_centered_const(r: u64) -> i32 {
    if r > HALF_Q_U64 {
        u64_low_i32(r) - Q
    } else {
        u64_low_i32(r)
    }
}

const fn pow_mod_const(mut base: u64, mut exp: u32) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * base) % Q_U64;
        }
        base = (base * base) % Q_U64;
        exp >>= 1;
    }
    acc
}

const fn bit_rev8(mut x: u32) -> u32 {
    let mut r = 0u32;
    let mut i = 0u8;
    while i < 8 {
        r = (r << 1) | (x & 1);
        x >>= 1;
        i += 1;
    }
    r
}

const fn build_zetas() -> [i32; N] {
    let mut table = [0i32; N];
    let mut idx = 0usize;
    let mut k = 0u32;
    while idx < N {
        let z = pow_mod_const(ZETA, bit_rev8(k));
        table[idx] = to_centered_const((z * R_MOD_Q) % Q_U64);
        idx += 1;
        k += 1;
    }
    table
}

/// `256^(-1) * R^2 mod Q = 41978` (for `inv_ntt_from_mont` cancelling both `256` and `R^(-1)`).
const F_FROM_MONT: i32 = to_centered_const((INV_256_MOD_Q * R2_MOD_Q) % Q_U64);
/// `256^(-1) * R mod Q` (for standard `inv_ntt` cancelling `256` with normal-scale NTT output).
#[cfg(test)]
const F_NORMAL: i32 = to_centered_const((INV_256_MOD_Q * R_MOD_Q) % Q_U64);
/// `ZETAS[k] = 1753^(BitRev8(k)) * 2^32 mod q` in centered form `[-HALF_Q, HALF_Q]` (FIPS 204 §8).
const ZETAS: [i32; N] = build_zetas();

const _: () = {
    assert!(ML_DSA_65_PK_LEN == 32 + K * POLY_T1_PACKED_LEN);
    assert!(ML_DSA_65_SK_LEN == T0_OFFSET + K * POLY_T0_PACKED_LEN);
    assert!(ML_DSA_65_SIG_LEN == SIG_HINT_OFFSET + HINT_PACKED_LEN);
    assert!(R_MOD_Q == 4_193_792);
    assert!((256 * INV_256_MOD_Q) % Q_U64 == 1);
    assert!(pow_mod_const(ZETA, 256) == Q_U64 - 1);
    assert!(pow_mod_const(ZETA, 512) == 1);
    assert!((pow_mod_const(ZETA, 128) * pow_mod_const(ZETA, 128)) % Q_U64 == Q_U64 - 1);
    assert!(F_FROM_MONT == 41_978);
    assert!((QINV_U64.wrapping_mul(Q_U64) & 0xffff_ffff) == 1);
};

// ---------------------------------------------------------------------------
// Constant-time arithmetic mod q = 8_380_417 & rounding / decomposition
// ---------------------------------------------------------------------------

/// Signed Montgomery reduction: for `|a| < 2^31 * Q`, returns `r` in `(-Q, Q)` with
/// `r == a * 2^(-32) (mod Q)`. Zero branches, zero divisions.
#[inline]
fn montgomery_reduce(a: i64) -> i32 {
    let t = i64_low_i32(a).wrapping_mul(QINV);
    i64_low_i32((a - i64::from(t) * Q_I64) >> 32)
}

/// Reduce any `i32` modulo `Q` into `[-6_291_200, 6_291_200]` (strictly inside `(-Q, Q)`).
#[inline]
fn reduce32(a: i32) -> i32 {
    let t = (i64::from(a) + (1i64 << 22)) >> 23;
    i64_low_i32(i64::from(a) - t * Q_I64)
}

/// Branchless conditional addition of `Q`: maps `[-Q, Q - 1]` into `[0, Q - 1]`.
#[inline]
fn caddq(a: i32) -> i32 {
    let mask = black_box(a >> 31);
    a + (mask & Q)
}

/// Branchless canonical reduction modulo `Q`: maps any `i32` into `[0, Q - 1]`.
#[inline]
fn freeze(a: i32) -> i32 {
    caddq(reduce32(a))
}

/// Branchless centered reduction modulo `Q`: maps any `i32` into `[-(Q - 1) / 2, (Q - 1) / 2]`.
#[inline]
fn center_mod_q(a: i32) -> i32 {
    let r = freeze(a);
    let mask = black_box((HALF_Q - r) >> 31);
    r - (mask & Q)
}

/// FIPS 204 Algorithm 35 (`Power2Round(r)`): for canonical `r` in `[0, Q - 1]`, returns `(r1, r0)`
/// with `r = r1 * 2^13 + r0`, `r1` in `[0, 1023]`, and `r0` in `(-4096, 4096]`.
#[inline]
fn power2round(r: i32) -> (i32, i32) {
    let r1 = (r + (1 << (D - 1)) - 1) >> D;
    let r0 = r - (r1 << D);
    (r1, r0)
}

/// FIPS 204 Algorithm 36 (`Decompose(r)`) for `gamma2 = (Q - 1) / 32 = 261_888`: for canonical
/// `r` in `[0, Q - 1]`, returns `(r1, r0)` with `r1` in `[0, 15]`, `r0` in `[-gamma2, gamma2]`,
/// and `r1 * 2 * gamma2 + r0 == r (mod Q)`. Zero branches, zero divisions.
#[inline]
fn decompose(a: i32) -> (i32, i32) {
    let mut a1 = (a + 127) >> 7;
    a1 = (a1 * 1025 + (1 << 21)) >> 22;
    a1 &= 15;

    let mut a0 = a - a1 * 2 * GAMMA2;
    let mask = black_box((HALF_Q - a0) >> 31);
    a0 -= mask & Q;
    (a1, a0)
}

/// FIPS 204 Algorithm 37 (`HighBits(r)`).
#[inline]
fn high_bits(r: i32) -> i32 {
    decompose(r).0
}

/// FIPS 204 Algorithm 38 (`LowBits(r)`).
#[inline]
fn low_bits(r: i32) -> i32 {
    decompose(r).1
}

/// FIPS 204 Algorithm 39 (`MakeHint(z, r)`): returns `1` iff `HighBits(r) != HighBits(r + z)`
/// in constant time (with `r` and `r + z` reduced modulo `Q`).
#[inline]
fn make_hint(z: i32, r: i32) -> u8 {
    let r1 = high_bits(freeze(r));
    let v1 = high_bits(freeze(r + z));
    Choice::from_u32_nz(i32_to_u32_bits(r1 ^ v1)).select_u8(1, 0)
}

/// FIPS 204 Algorithm 40 (`UseHint(h, r)`): branchlessly recovers high bits from hint
/// `h in {0, 1}` and `r`.
#[inline]
fn use_hint(h: u8, r: i32) -> i32 {
    let (r1, r0) = decompose(freeze(r));
    let use_h = Choice::from_u8_nz(h);
    // r0 is in [-GAMMA2, GAMMA2], so -r0 never overflows; (-r0) >> 31 is -1 iff r0 > 0, else 0.
    let r0_pos = Choice::from_u32_nz(i32_to_u32_bits((-r0) >> 31));
    let up = (r1 + 1) & 15;
    let down = (r1 - 1) & 15;
    let shifted = i32::from_le_bytes(
        r0_pos
            .select_u32(i32_to_u32_bits(up), i32_to_u32_bits(down))
            .to_le_bytes(),
    );
    i32::from_le_bytes(
        use_h
            .select_u32(i32_to_u32_bits(shifted), i32_to_u32_bits(r1))
            .to_le_bytes(),
    )
}

// ---------------------------------------------------------------------------
// Polynomials in R_q = Z_q[X] / (X^256 + 1) & FIPS 204 NTT / INTT
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Poly([i32; N]);

impl Poly {
    const ZERO: Self = Self([0i32; N]);

    fn zeroize(&mut self) {
        for c in &mut self.0 {
            *c = 0;
        }
        black_box(&self.0);
    }

    fn reduce(&mut self) {
        for c in &mut self.0 {
            *c = reduce32(*c);
        }
    }

    fn freeze_in_place(&mut self) {
        for c in &mut self.0 {
            *c = freeze(*c);
        }
    }

    fn center_in_place(&mut self) {
        for c in &mut self.0 {
            *c = center_mod_q(*c);
        }
    }

    fn add_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(rhs.0.iter()) {
            *a += b;
        }
    }

    fn sub_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(rhs.0.iter()) {
            *a -= b;
        }
    }

    /// FIPS 204 Algorithm 41 (`NTT`): in-place forward Cooley-Tukey NTT.
    /// Input coefficients `|w[i]| < 2 * Q` produce output `|w_hat[i]| < 10 * Q` (standard scale).
    fn ntt(&mut self) {
        let mut k = 0usize;
        let mut len = 128usize;
        while len >= 1 {
            let mut start = 0usize;
            while start < N {
                k += 1;
                let zeta = i64::from(ZETAS.get(k).copied().unwrap_or(0));
                let mut j = start;
                while j < start + len {
                    let a = self.0.get(j).copied().unwrap_or(0);
                    let b = self.0.get(j + len).copied().unwrap_or(0);
                    let t = montgomery_reduce(zeta * i64::from(b));
                    if let Some(slot) = self.0.get_mut(j + len) {
                        *slot = a - t;
                    }
                    if let Some(slot) = self.0.get_mut(j) {
                        *slot = a + t;
                    }
                    j += 1;
                }
                start += 2 * len;
            }
            len >>= 1;
        }
    }

    /// FIPS 204 Algorithm 42 (`NTT^-1`): in-place Gentleman-Sande inverse NTT scaled by `scale`.
    /// Reduces input before layer 0 and mid-way after `len == 8` so intermediate sums stay within
    /// `16 * Q << i32::MAX` for any input polynomial.
    fn inv_ntt_scaled(&mut self, scale: i32) {
        self.reduce();
        let mut k = N;
        let mut len = 1usize;
        while len < N {
            let mut start = 0usize;
            while start < N {
                k -= 1;
                let neg_zeta = i64::from(-ZETAS.get(k).copied().unwrap_or(0));
                let mut j = start;
                while j < start + len {
                    let a = self.0.get(j).copied().unwrap_or(0);
                    let b = self.0.get(j + len).copied().unwrap_or(0);
                    if let Some(slot) = self.0.get_mut(j) {
                        *slot = a + b;
                    }
                    if let Some(slot) = self.0.get_mut(j + len) {
                        *slot = montgomery_reduce(neg_zeta * i64::from(a - b));
                    }
                    j += 1;
                }
                start += 2 * len;
            }
            if len == 8 {
                self.reduce();
            }
            len <<= 1;
        }

        let scale_i64 = i64::from(scale);
        for c in &mut self.0 {
            *c = montgomery_reduce(scale_i64 * i64::from(*c));
        }
    }

    /// Inverse NTT cancelling both `256` and the `R^(-1)` factor introduced by
    /// [`poly_pointwise_montgomery`] / [`poly_pointwise_montgomery_acc`].
    fn inv_ntt_from_mont(&mut self) {
        self.inv_ntt_scaled(F_FROM_MONT);
    }

    /// Exact inverse of [`Poly::ntt`] (normal-scale NTT output -> normal-scale polynomial).
    #[cfg(test)]
    fn inv_ntt(&mut self) {
        self.inv_ntt_scaled(F_NORMAL);
    }
}

fn zeroize_polys<const M: usize>(polys: &mut [Poly; M]) {
    for p in polys.iter_mut() {
        p.zeroize();
    }
}

/// Pointwise Montgomery multiplication in NTT domain: `out[i] = a[i] * b[i] * R^(-1) mod Q`.
fn poly_pointwise_montgomery(a: &Poly, b: &Poly, out: &mut Poly) {
    for ((dst, &x), &y) in out.0.iter_mut().zip(a.0.iter()).zip(b.0.iter()) {
        *dst = montgomery_reduce(i64::from(x) * i64::from(y));
    }
}

/// Pointwise Montgomery multiply-accumulate: `acc[i] += a[i] * b[i] * R^(-1) mod Q`.
fn poly_pointwise_montgomery_acc(acc: &mut Poly, a: &Poly, b: &Poly) {
    for ((dst, &x), &y) in acc.0.iter_mut().zip(a.0.iter()).zip(b.0.iter()) {
        *dst += montgomery_reduce(i64::from(x) * i64::from(y));
    }
}

/// Constant-time infinity-norm check: returns `Choice::TRUE` iff ANY coefficient `c` of `p`
/// satisfies `|center_mod_q(c)| >= bound` (for `0 <= bound <= HALF_Q`). Scans all 256 entries
/// without early exit.
fn poly_check_norm_exceeded(p: &Poly, bound: i32) -> Choice {
    let bound_u = i32_to_u32_bits(bound);
    let mut exceeded = Choice::FALSE;
    for &coeff in &p.0 {
        let c = center_mod_q(coeff);
        let sign = black_box(c >> 31);
        let abs_c = (c ^ sign).wrapping_sub(sign);
        let abs_u = i32_to_u32_bits(abs_c);
        exceeded = exceeded.or(Choice::from_u32_lt(abs_u, bound_u).not());
    }
    exceeded
}

// ---------------------------------------------------------------------------
// FIPS 204 Sampling: ExpandA, ExpandS, ExpandMask, SampleInBall
// ---------------------------------------------------------------------------

/// FIPS 204 Algorithm 30 (`RejNTTPoly`) & Algorithm 14 (`CoeffFromThreeBytes`):
/// samples one NTT-domain polynomial from `SHAKE128(rho || col_s || row_r)`.
fn rej_ntt_poly(rho: &[u8; 32], col_s: u8, row_r: u8, out: &mut Poly) {
    let mut xof = Shake128::new();
    xof.update(rho);
    xof.update(&[col_s, row_r]);
    let mut reader = xof.finalize_xof();

    let mut buf = [0u8; 168];
    let mut idx = 0usize;
    while idx < N {
        reader.read(&mut buf);
        for chunk in buf.chunks_exact(3) {
            let b0 = chunk.first().copied().unwrap_or(0);
            let b1 = chunk.get(1).copied().unwrap_or(0);
            let b2 = chunk.get(2).copied().unwrap_or(0) & 0x7f;
            let val = i32::from_le_bytes([b0, b1, b2, 0]);
            if val < Q {
                if let Some(slot) = out.0.get_mut(idx) {
                    *slot = val;
                }
                idx += 1;
                if idx == N {
                    break;
                }
            }
        }
    }
}

/// FIPS 204 Algorithm 32 (`ExpandA`): expands the `k x l` public matrix `A_hat` in NTT domain.
fn expand_a(rho: &[u8; 32], mat: &mut [[Poly; L]; K]) {
    for (r, row) in mat.iter_mut().enumerate() {
        let row_r = u8::try_from(r).unwrap_or(0);
        for (s, poly) in row.iter_mut().enumerate() {
            let col_s = u8::try_from(s).unwrap_or(0);
            rej_ntt_poly(rho, col_s, row_r, poly);
        }
    }
}

/// FIPS 204 Algorithm 31 (`RejBoundedPoly`) & Algorithm 15 (`CoeffFromHalfByte`, `eta = 4`):
/// samples one secret polynomial with coefficients in `[-4, 4]` from `SHAKE256(rho' || le16(nonce))`.
fn rej_bounded_poly(rho_prime: &[u8; 64], nonce: u16, out: &mut Poly) {
    let mut xof = Shake256::new();
    xof.update(rho_prime);
    xof.update(&nonce.to_le_bytes());
    let mut reader = xof.finalize_xof();

    let mut buf = [0u8; 136];
    let mut idx = 0usize;
    while idx < N {
        reader.read(&mut buf);
        for &byte in &buf {
            let z0 = byte & 0x0f;
            let z1 = byte >> 4;
            if z0 <= TWO_ETA_U8 {
                if let Some(slot) = out.0.get_mut(idx) {
                    *slot = ETA - i32::from(z0);
                }
                idx += 1;
                if idx == N {
                    break;
                }
            }
            if z1 <= TWO_ETA_U8 {
                if let Some(slot) = out.0.get_mut(idx) {
                    *slot = ETA - i32::from(z1);
                }
                idx += 1;
                if idx == N {
                    break;
                }
            }
        }
    }
    zeroize_bytes(&mut buf);
}

/// FIPS 204 Algorithm 33 (`ExpandS`): samples `(s1, s2)` with coefficients in `[-eta, eta]`.
fn expand_s(rho_prime: &[u8; 64], s1: &mut [Poly; L], s2: &mut [Poly; K]) {
    for (r, poly) in s1.iter_mut().enumerate() {
        let nonce = u16::try_from(r).unwrap_or(0);
        rej_bounded_poly(rho_prime, nonce, poly);
    }
    for (r, poly) in s2.iter_mut().enumerate() {
        let nonce = L_U16.wrapping_add(u16::try_from(r).unwrap_or(0));
        rej_bounded_poly(rho_prime, nonce, poly);
    }
}

/// FIPS 204 Algorithm 34 (`ExpandMask`): samples `y in R^l` with coefficients in `[-gamma1 + 1, gamma1]`.
fn expand_mask(rho_pp: &[u8; 64], kappa: u16, y: &mut [Poly; L]) {
    let mut buf = [0u8; POLY_Z_PACKED_LEN];
    for (r, poly) in y.iter_mut().enumerate() {
        let nonce = kappa.wrapping_add(u16::try_from(r).unwrap_or(0));
        let mut xof = Shake256::new();
        xof.update(rho_pp);
        xof.update(&nonce.to_le_bytes());
        xof.finalize_xof().read(&mut buf);
        unpack_z(&buf, poly);
    }
    zeroize_bytes(&mut buf);
}

/// FIPS 204 Algorithm 29 (`SampleInBall`): maps public 48-byte `c_tilde` to a polynomial with
/// exactly `tau = 49` coefficients in `{-1, +1}` and `207` zeros.
fn sample_in_ball(c_tilde: &[u8; C_TILDE_LEN], out: &mut Poly) {
    *out = Poly::ZERO;
    let mut xof = Shake256::new();
    xof.update(c_tilde);
    let mut reader = xof.finalize_xof();

    let mut sign_bytes = [0u8; 8];
    reader.read(&mut sign_bytes);
    let mut signs = u64::from_le_bytes(sign_bytes);

    let mut byte_buf = [0u8; 1];
    for i in (N - TAU)..N {
        let j = loop {
            reader.read(&mut byte_buf);
            let candidate = usize::from(byte_buf[0]);
            if candidate <= i {
                break candidate;
            }
        };
        let cj = out.0.get(j).copied().unwrap_or(0);
        if let Some(slot) = out.0.get_mut(i) {
            *slot = cj;
        }
        let val = if (signs & 1) == 0 { 1i32 } else { -1i32 };
        if let Some(slot) = out.0.get_mut(j) {
            *slot = val;
        }
        signs >>= 1;
    }
}

// ---------------------------------------------------------------------------
// FIPS 204 Bit-Packing & Unpacking (Algorithms 16-27)
// ---------------------------------------------------------------------------

/// `SimpleBitPack(t1, 1023)`: packs 256 10-bit coefficients into 320 bytes (4 coeffs -> 5 bytes).
fn pack_t1(poly: &Poly, out: &mut [u8]) {
    for (coeffs, dst) in poly.0.chunks_exact(4).zip(out.chunks_exact_mut(5)) {
        let c0 = i32_to_u32_bits(coeffs.first().copied().unwrap_or(0)) & 0x3ff;
        let c1 = i32_to_u32_bits(coeffs.get(1).copied().unwrap_or(0)) & 0x3ff;
        let c2 = i32_to_u32_bits(coeffs.get(2).copied().unwrap_or(0)) & 0x3ff;
        let c3 = i32_to_u32_bits(coeffs.get(3).copied().unwrap_or(0)) & 0x3ff;

        if let Some(b) = dst.first_mut() {
            *b = u32_low_u8(c0);
        }
        if let Some(b) = dst.get_mut(1) {
            *b = u32_low_u8((c0 >> 8) | (c1 << 2));
        }
        if let Some(b) = dst.get_mut(2) {
            *b = u32_low_u8((c1 >> 6) | (c2 << 4));
        }
        if let Some(b) = dst.get_mut(3) {
            *b = u32_low_u8((c2 >> 4) | (c3 << 6));
        }
        if let Some(b) = dst.get_mut(4) {
            *b = u32_low_u8(c3 >> 2);
        }
    }
}

/// `SimpleBitUnpack(t1, 1023)`: unpacks 320 bytes into 256 10-bit coefficients in `[0, 1023]`.
fn unpack_t1(bytes: &[u8], out: &mut Poly) {
    for (src, coeffs) in bytes.chunks_exact(5).zip(out.0.chunks_exact_mut(4)) {
        let b0 = u32::from(src.first().copied().unwrap_or(0));
        let b1 = u32::from(src.get(1).copied().unwrap_or(0));
        let b2 = u32::from(src.get(2).copied().unwrap_or(0));
        let b3 = u32::from(src.get(3).copied().unwrap_or(0));
        let b4 = u32::from(src.get(4).copied().unwrap_or(0));

        let c0 = (b0 | (b1 << 8)) & 0x3ff;
        let c1 = ((b1 >> 2) | (b2 << 6)) & 0x3ff;
        let c2 = ((b2 >> 4) | (b3 << 4)) & 0x3ff;
        let c3 = ((b3 >> 6) | (b4 << 2)) & 0x3ff;

        if let Some(slot) = coeffs.first_mut() {
            *slot = i32::from_le_bytes(c0.to_le_bytes());
        }
        if let Some(slot) = coeffs.get_mut(1) {
            *slot = i32::from_le_bytes(c1.to_le_bytes());
        }
        if let Some(slot) = coeffs.get_mut(2) {
            *slot = i32::from_le_bytes(c2.to_le_bytes());
        }
        if let Some(slot) = coeffs.get_mut(3) {
            *slot = i32::from_le_bytes(c3.to_le_bytes());
        }
    }
}

/// `BitPack(t0, 2^12 - 1, 2^12)`: packs 256 13-bit coefficients (`4096 - t0[i]`) into 416 bytes.
fn pack_t0(poly: &Poly, out: &mut [u8]) {
    const HALF_TWO_D: i32 = 1 << (D - 1); // 4096
    let mut packed = [0u8; 13];
    for (coeffs, dst) in poly.0.chunks_exact(8).zip(out.chunks_exact_mut(13)) {
        let t0 = i32_to_u32_bits(HALF_TWO_D - coeffs.first().copied().unwrap_or(0)) & 0x1fff;
        let t1 = i32_to_u32_bits(HALF_TWO_D - coeffs.get(1).copied().unwrap_or(0)) & 0x1fff;
        let t2 = i32_to_u32_bits(HALF_TWO_D - coeffs.get(2).copied().unwrap_or(0)) & 0x1fff;
        let t3 = i32_to_u32_bits(HALF_TWO_D - coeffs.get(3).copied().unwrap_or(0)) & 0x1fff;
        let t4 = i32_to_u32_bits(HALF_TWO_D - coeffs.get(4).copied().unwrap_or(0)) & 0x1fff;
        let t5 = i32_to_u32_bits(HALF_TWO_D - coeffs.get(5).copied().unwrap_or(0)) & 0x1fff;
        let t6 = i32_to_u32_bits(HALF_TWO_D - coeffs.get(6).copied().unwrap_or(0)) & 0x1fff;
        let t7 = i32_to_u32_bits(HALF_TWO_D - coeffs.get(7).copied().unwrap_or(0)) & 0x1fff;

        packed = [
            u32_low_u8(t0),
            u32_low_u8((t0 >> 8) | (t1 << 5)),
            u32_low_u8(t1 >> 3),
            u32_low_u8((t1 >> 11) | (t2 << 2)),
            u32_low_u8((t2 >> 6) | (t3 << 7)),
            u32_low_u8(t3 >> 1),
            u32_low_u8((t3 >> 9) | (t4 << 4)),
            u32_low_u8(t4 >> 4),
            u32_low_u8((t4 >> 12) | (t5 << 1)),
            u32_low_u8((t5 >> 7) | (t6 << 6)),
            u32_low_u8(t6 >> 2),
            u32_low_u8((t6 >> 10) | (t7 << 3)),
            u32_low_u8(t7 >> 5),
        ];
        dst.copy_from_slice(&packed);
    }
    zeroize_bytes(&mut packed);
}

/// `BitUnpack(t0, 2^12 - 1, 2^12)`: unpacks 416 bytes into 256 coefficients in `(-4096, 4096]`.
fn unpack_t0(bytes: &[u8], out: &mut Poly) {
    const HALF_TWO_D: i32 = 1 << (D - 1); // 4096
    for (src, coeffs) in bytes.chunks_exact(13).zip(out.0.chunks_exact_mut(8)) {
        let b0 = u32::from(src.first().copied().unwrap_or(0));
        let b1 = u32::from(src.get(1).copied().unwrap_or(0));
        let b2 = u32::from(src.get(2).copied().unwrap_or(0));
        let b3 = u32::from(src.get(3).copied().unwrap_or(0));
        let b4 = u32::from(src.get(4).copied().unwrap_or(0));
        let b5 = u32::from(src.get(5).copied().unwrap_or(0));
        let b6 = u32::from(src.get(6).copied().unwrap_or(0));
        let b7 = u32::from(src.get(7).copied().unwrap_or(0));
        let b8 = u32::from(src.get(8).copied().unwrap_or(0));
        let b9 = u32::from(src.get(9).copied().unwrap_or(0));
        let b10 = u32::from(src.get(10).copied().unwrap_or(0));
        let b11 = u32::from(src.get(11).copied().unwrap_or(0));
        let b12 = u32::from(src.get(12).copied().unwrap_or(0));

        let ts = [
            (b0 | (b1 << 8)) & 0x1fff,
            ((b1 >> 5) | (b2 << 3) | (b3 << 11)) & 0x1fff,
            ((b3 >> 2) | (b4 << 6)) & 0x1fff,
            ((b4 >> 7) | (b5 << 1) | (b6 << 9)) & 0x1fff,
            ((b6 >> 4) | (b7 << 4) | (b8 << 12)) & 0x1fff,
            ((b8 >> 1) | (b9 << 7)) & 0x1fff,
            ((b9 >> 6) | (b10 << 2) | (b11 << 10)) & 0x1fff,
            ((b11 >> 3) | (b12 << 5)) & 0x1fff,
        ];
        for (dst, &t) in coeffs.iter_mut().zip(ts.iter()) {
            *dst = HALF_TWO_D - i32::from_le_bytes(t.to_le_bytes());
        }
    }
}

/// `BitPack(s, eta, eta)` for `eta = 4`: packs 256 coefficients in `[-4, 4]` into 128 bytes.
fn pack_eta(poly: &Poly, out: &mut [u8]) {
    for (coeffs, dst) in poly.0.chunks_exact(2).zip(out.iter_mut()) {
        let t0 = i32_to_u32_bits(ETA - coeffs.first().copied().unwrap_or(0)) & 0x0f;
        let t1 = i32_to_u32_bits(ETA - coeffs.get(1).copied().unwrap_or(0)) & 0x0f;
        *dst = u32_low_u8(t0 | (t1 << 4));
    }
}

/// `BitUnpack(s, eta, eta)` for `eta = 4`: unpacks 128 bytes into 256 coefficients in `[-4, 4]`.
fn unpack_eta(bytes: &[u8], out: &mut Poly) {
    for (&byte, coeffs) in bytes.iter().zip(out.0.chunks_exact_mut(2)) {
        let t0 = i32::from(byte & 0x0f);
        let t1 = i32::from(byte >> 4);
        if let Some(slot) = coeffs.first_mut() {
            *slot = ETA - t0;
        }
        if let Some(slot) = coeffs.get_mut(1) {
            *slot = ETA - t1;
        }
    }
}

/// Constant-time check that every 4-bit nibble in `bytes` satisfies `nibble <= 2 * ETA` (`<= 8`).
fn validate_eta_packed_ct(bytes: &[u8]) -> Choice {
    let mut ok = Choice::TRUE;
    for &byte in bytes {
        let lo = byte & 0x0f;
        let hi = byte >> 4;
        ok = ok.and(Choice::from_u8_gt(lo, TWO_ETA_U8).not());
        ok = ok.and(Choice::from_u8_gt(hi, TWO_ETA_U8).not());
    }
    ok
}

/// `BitPack(z, gamma1 - 1, gamma1)` for `gamma1 = 2^19`: packs 256 20-bit values (`gamma1 - z[i]`)
/// into 640 bytes (2 coeffs -> 5 bytes).
fn pack_z(poly: &Poly, out: &mut [u8]) {
    for (coeffs, dst) in poly.0.chunks_exact(2).zip(out.chunks_exact_mut(5)) {
        let t0 = i32_to_u32_bits(GAMMA1 - coeffs.first().copied().unwrap_or(0)) & 0x0f_ffff;
        let t1 = i32_to_u32_bits(GAMMA1 - coeffs.get(1).copied().unwrap_or(0)) & 0x0f_ffff;

        let packed = [
            u32_low_u8(t0),
            u32_low_u8(t0 >> 8),
            u32_low_u8(((t0 >> 16) & 0x0f) | ((t1 & 0x0f) << 4)),
            u32_low_u8(t1 >> 4),
            u32_low_u8(t1 >> 12),
        ];
        dst.copy_from_slice(&packed);
    }
}

/// `BitUnpack(z, gamma1 - 1, gamma1)` for `gamma1 = 2^19`: unpacks 640 bytes into 256 coefficients
/// in `[-gamma1 + 1, gamma1]`.
fn unpack_z(bytes: &[u8], out: &mut Poly) {
    for (src, coeffs) in bytes.chunks_exact(5).zip(out.0.chunks_exact_mut(2)) {
        let b0 = u32::from(src.first().copied().unwrap_or(0));
        let b1 = u32::from(src.get(1).copied().unwrap_or(0));
        let b2 = u32::from(src.get(2).copied().unwrap_or(0));
        let b3 = u32::from(src.get(3).copied().unwrap_or(0));
        let b4 = u32::from(src.get(4).copied().unwrap_or(0));

        let t0 = (b0 | (b1 << 8) | (b2 << 16)) & 0x0f_ffff;
        let t1 = ((b2 >> 4) | (b3 << 4) | (b4 << 12)) & 0x0f_ffff;

        if let Some(slot) = coeffs.first_mut() {
            *slot = GAMMA1 - i32::from_le_bytes(t0.to_le_bytes());
        }
        if let Some(slot) = coeffs.get_mut(1) {
            *slot = GAMMA1 - i32::from_le_bytes(t1.to_le_bytes());
        }
    }
}

/// `w1Encode` for ML-DSA-65 (`gamma2 = (q - 1) / 32`, `w1[i] in [0, 15]`): 128 bytes/poly, 768 B total.
fn pack_w1(w1: &[Poly; K], out: &mut [u8; K * POLY_W1_PACKED_LEN]) {
    for (poly, poly_dst) in w1.iter().zip(out.chunks_exact_mut(POLY_W1_PACKED_LEN)) {
        for (coeffs, dst) in poly.0.chunks_exact(2).zip(poly_dst.iter_mut()) {
            let c0 = i32_to_u32_bits(coeffs.first().copied().unwrap_or(0)) & 0x0f;
            let c1 = i32_to_u32_bits(coeffs.get(1).copied().unwrap_or(0)) & 0x0f;
            *dst = u32_low_u8(c0 | (c1 << 4));
        }
    }
}

/// FIPS 204 Algorithm 20 (`HintBitPack`): packs `h` (`<= omega` ones) into `omega + k = 61` bytes.
fn pack_hints(h: &[[u8; N]; K], out: &mut [u8]) {
    out.fill(0);
    let mut index = 0usize;
    for (i, poly_h) in h.iter().enumerate() {
        for (j, &bit) in poly_h.iter().enumerate() {
            if bit != 0 {
                if let Some(slot) = out.get_mut(index) {
                    *slot = u8::try_from(j).unwrap_or(0);
                }
                index += 1;
            }
        }
        if let Some(slot) = out.get_mut(OMEGA + i) {
            *slot = u8::try_from(index).unwrap_or(0);
        }
    }
}

/// FIPS 204 Algorithm 21 (`HintBitUnpack`): strictly decodes `omega + k = 61` bytes, rejecting
/// non-monotonic end offsets, offsets `> omega`, non-strictly-increasing per-poly indices, or
/// non-zero unused padding bytes.
fn unpack_hints(bytes: &[u8]) -> Option<[[u8; N]; K]> {
    if bytes.len() != HINT_PACKED_LEN {
        return None;
    }
    let mut h = [[0u8; N]; K];
    let mut index = 0usize;
    for (i, poly_h) in h.iter_mut().enumerate() {
        let end = usize::from(bytes.get(OMEGA + i).copied()?);
        if end < index || end > OMEGA {
            return None;
        }
        let first = index;
        while index < end {
            let pos = usize::from(bytes.get(index).copied()?);
            if index > first {
                let prev = usize::from(bytes.get(index - 1).copied()?);
                if pos <= prev {
                    return None;
                }
            }
            if let Some(slot) = poly_h.get_mut(pos) {
                *slot = 1;
            }
            index += 1;
        }
    }
    for &pad in bytes.get(index..OMEGA)? {
        if pad != 0 {
            return None;
        }
    }
    Some(h)
}

// ---------------------------------------------------------------------------
// Public Key, Secret Key, Signature, and KeyPair wire types
// ---------------------------------------------------------------------------

/// FIPS 204 `ML-DSA-65` public (verifying) key (`1952` bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MlDsa65PublicKey {
    bytes: [u8; ML_DSA_65_PK_LEN],
}

impl MlDsa65PublicKey {
    /// Decode a 1952-byte `ML-DSA-65` public key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlDsaError> {
        if bytes.len() != ML_DSA_65_PK_LEN {
            return Err(MlDsaError::InvalidLength {
                expected: ML_DSA_65_PK_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; ML_DSA_65_PK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 1952-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; ML_DSA_65_PK_LEN] {
        &self.bytes
    }

    /// Verify a pure FIPS 204 `ML-DSA-65` signature over `(msg, ctx)` (`ctx.len() <= 255`).
    pub fn verify(
        &self,
        msg: &[u8],
        ctx: &[u8],
        sig: &MlDsa65Signature,
    ) -> Result<(), MlDsaError> {
        ml_dsa_65_verify(self, msg, ctx, sig)
    }

    /// Verify an internal FIPS 204 `ML-DSA-65` signature over pre-formatted `msg`.
    pub fn verify_internal(&self, msg: &[u8], sig: &MlDsa65Signature) -> Result<(), MlDsaError> {
        ml_dsa_65_verify_internal(self, msg, sig)
    }
}

/// FIPS 204 `ML-DSA-65` secret (signing) key (`4032` bytes).
///
/// Redacts itself in `Debug` and zeroizes its backing bytes on `Drop`.
pub struct MlDsa65SecretKey {
    bytes: [u8; ML_DSA_65_SK_LEN],
}

impl MlDsa65SecretKey {
    /// Decode and validate a 4032-byte `ML-DSA-65` secret key, checking `s1`/`s2` nibble bounds
    /// (`<= 2 * eta`) and `tr == SHAKE256(pk, 64)` in constant time.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlDsaError> {
        if bytes.len() != ML_DSA_65_SK_LEN {
            return Err(MlDsaError::InvalidLength {
                expected: ML_DSA_65_SK_LEN,
                got: bytes.len(),
            });
        }
        let eta_slice = bytes.get(S1_OFFSET..T0_OFFSET).ok_or(MlDsaError::InvalidSecretKey)?;
        if !validate_eta_packed_ct(eta_slice).declassify_bool() {
            return Err(MlDsaError::InvalidSecretKey);
        }
        let mut arr = [0u8; ML_DSA_65_SK_LEN];
        arr.copy_from_slice(bytes);
        let sk = Self { bytes: arr };

        let pk = sk.derive_public_key();
        let mut expected_tr = [0u8; 64];
        let mut tr_xof = Shake256::new();
        tr_xof.update(pk.as_bytes());
        tr_xof.finalize_xof().read(&mut expected_tr);
        let stored_tr = sk.bytes.get(TR_OFFSET..S1_OFFSET).ok_or(MlDsaError::InvalidSecretKey)?;
        if !ct_eq(stored_tr, &expected_tr) {
            return Err(MlDsaError::InvalidSecretKey);
        }
        Ok(sk)
    }

    /// Borrow the 4032-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; ML_DSA_65_SK_LEN] {
        &self.bytes
    }

    /// Derive the corresponding 1952-byte [`MlDsa65PublicKey`] directly from `(rho, s1, s2)`.
    #[must_use]
    pub fn derive_public_key(&self) -> MlDsa65PublicKey {
        let mut rho = [0u8; 32];
        if let Some(src) = self.bytes.get(..KEY_OFFSET) {
            rho.copy_from_slice(src);
        }
        let mut s1 = [Poly::ZERO; L];
        let mut s2 = [Poly::ZERO; K];
        for (i, poly) in s1.iter_mut().enumerate() {
            let off = S1_OFFSET + i * POLY_ETA_PACKED_LEN;
            if let Some(src) = self.bytes.get(off..off + POLY_ETA_PACKED_LEN) {
                unpack_eta(src, poly);
            }
        }
        for (i, poly) in s2.iter_mut().enumerate() {
            let off = S2_OFFSET + i * POLY_ETA_PACKED_LEN;
            if let Some(src) = self.bytes.get(off..off + POLY_ETA_PACKED_LEN) {
                unpack_eta(src, poly);
            }
        }

        let pk = compute_public_key_from_secrets(&rho, &s1, &s2);
        zeroize_polys(&mut s1);
        zeroize_polys(&mut s2);
        pk
    }

    /// Sign `(msg, ctx)` using pure FIPS 204 `ML-DSA-65` (`ctx.len() <= 255`).
    /// Pass `rnd = &[0u8; 32]` for FIPS 204 deterministic mode or caller-supplied 32-byte entropy
    /// for hedged mode.
    pub fn sign(
        &self,
        msg: &[u8],
        ctx: &[u8],
        rnd: &[u8; ML_DSA_65_RND_LEN],
    ) -> Result<MlDsa65Signature, MlDsaError> {
        ml_dsa_65_sign(self, msg, ctx, rnd)
    }

    /// Sign pre-formatted `msg` using FIPS 204 `ML-DSA.Sign_internal`.
    pub fn sign_internal(
        &self,
        msg: &[u8],
        rnd: &[u8; ML_DSA_65_RND_LEN],
    ) -> Result<MlDsa65Signature, MlDsaError> {
        ml_dsa_65_sign_internal(self, msg, rnd)
    }
}

impl fmt::Debug for MlDsa65SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("MlDsa65SecretKey([REDACTED])")
    }
}

impl Drop for MlDsa65SecretKey {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

/// FIPS 204 `ML-DSA-65` signature (`3309` bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MlDsa65Signature {
    bytes: [u8; ML_DSA_65_SIG_LEN],
}

impl MlDsa65Signature {
    /// Decode a 3309-byte `ML-DSA-65` signature.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, MlDsaError> {
        if bytes.len() != ML_DSA_65_SIG_LEN {
            return Err(MlDsaError::InvalidLength {
                expected: ML_DSA_65_SIG_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; ML_DSA_65_SIG_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 3309-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; ML_DSA_65_SIG_LEN] {
        &self.bytes
    }
}

/// FIPS 204 `ML-DSA-65` key pair.
pub struct MlDsa65KeyPair {
    pk: MlDsa65PublicKey,
    sk: MlDsa65SecretKey,
}

impl MlDsa65KeyPair {
    /// Deterministically generate an `ML-DSA-65` key pair from a 32-byte seed `xi`.
    #[must_use]
    pub fn generate(seed: &[u8; ML_DSA_65_SEED_LEN]) -> Self {
        let (pk, sk) = ml_dsa_65_keygen(seed);
        Self { pk, sk }
    }

    /// Borrow the 1952-byte public key.
    #[inline]
    #[must_use]
    pub const fn public_key(&self) -> &MlDsa65PublicKey {
        &self.pk
    }

    /// Borrow the 4032-byte secret key.
    #[inline]
    #[must_use]
    pub const fn secret_key(&self) -> &MlDsa65SecretKey {
        &self.sk
    }

    /// Split into `(MlDsa65PublicKey, MlDsa65SecretKey)`.
    #[inline]
    #[must_use]
    pub fn into_parts(self) -> (MlDsa65PublicKey, MlDsa65SecretKey) {
        (self.pk, self.sk)
    }
}

impl fmt::Debug for MlDsa65KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MlDsa65KeyPair")
            .field("pk", &self.pk)
            .field("sk", &"[REDACTED]")
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Core FIPS 204 Algorithms 2, 3, 6, 7, 8
// ---------------------------------------------------------------------------

/// Compute `pk = pkEncode(rho, Power2Round(NTT^-1(A_hat * NTT(s1)) + s2).0)` without materializing
/// the full `6 x 5` matrix on the stack.
fn compute_public_key_from_secrets(
    rho: &[u8; 32],
    s1: &[Poly; L],
    s2: &[Poly; K],
) -> MlDsa65PublicKey {
    let mut s1_hat = *s1;
    for poly in &mut s1_hat {
        poly.ntt();
    }

    let mut pk_bytes = [0u8; ML_DSA_65_PK_LEN];
    if let Some(dst) = pk_bytes.get_mut(0..32) {
        dst.copy_from_slice(rho);
    }

    let mut a_ij = Poly::ZERO;
    let mut t1_i = Poly::ZERO;
    for (r, s2_r) in s2.iter().enumerate() {
        let row_r = u8::try_from(r).unwrap_or(0);
        let mut t_i = Poly::ZERO;
        for (s, s1_s) in s1_hat.iter().enumerate() {
            let col_s = u8::try_from(s).unwrap_or(0);
            rej_ntt_poly(rho, col_s, row_r, &mut a_ij);
            poly_pointwise_montgomery_acc(&mut t_i, &a_ij, s1_s);
        }
        t_i.inv_ntt_from_mont();
        t_i.add_assign(s2_r);
        t_i.freeze_in_place();

        for (dst, &coeff) in t1_i.0.iter_mut().zip(t_i.0.iter()) {
            *dst = power2round(coeff).0;
        }
        t_i.zeroize();
        let off = 32 + r * POLY_T1_PACKED_LEN;
        if let Some(dst) = pk_bytes.get_mut(off..off + POLY_T1_PACKED_LEN) {
            pack_t1(&t1_i, dst);
        }
    }

    zeroize_polys(&mut s1_hat);
    MlDsa65PublicKey { bytes: pk_bytes }
}

/// FIPS 204 Algorithm 6 (`ML-DSA.KeyGen_internal`): deterministically generates an `ML-DSA-65`
/// `(pk, sk)` key pair from a 32-byte seed `xi`.
#[must_use]
pub fn ml_dsa_65_keygen(seed: &[u8; ML_DSA_65_SEED_LEN]) -> (MlDsa65PublicKey, MlDsa65SecretKey) {
    let mut expanded = [0u8; 128];
    let mut xof = Shake256::new();
    xof.update(seed);
    xof.update(&[K_U8, L_U8]);
    xof.finalize_xof().read(&mut expanded);

    let mut rho = [0u8; 32];
    let mut rho_prime = [0u8; 64];
    let mut key = [0u8; 32];
    if let Some(src) = expanded.get(0..32) {
        rho.copy_from_slice(src);
    }
    if let Some(src) = expanded.get(32..96) {
        rho_prime.copy_from_slice(src);
    }
    if let Some(src) = expanded.get(96..128) {
        key.copy_from_slice(src);
    }
    zeroize_bytes(&mut expanded);

    let mut s1 = [Poly::ZERO; L];
    let mut s2 = [Poly::ZERO; K];
    expand_s(&rho_prime, &mut s1, &mut s2);
    zeroize_bytes(&mut rho_prime);

    let mut s1_hat = s1;
    for poly in &mut s1_hat {
        poly.ntt();
    }

    let mut pk_bytes = [0u8; ML_DSA_65_PK_LEN];
    if let Some(dst) = pk_bytes.get_mut(0..32) {
        dst.copy_from_slice(&rho);
    }

    let mut t0 = [Poly::ZERO; K];
    let mut a_ij = Poly::ZERO;
    let mut t1_i = Poly::ZERO;
    for (r, (s2_r, t0_r)) in s2.iter().zip(t0.iter_mut()).enumerate() {
        let row_r = u8::try_from(r).unwrap_or(0);
        let mut t_i = Poly::ZERO;
        for (s, s1_s) in s1_hat.iter().enumerate() {
            let col_s = u8::try_from(s).unwrap_or(0);
            rej_ntt_poly(&rho, col_s, row_r, &mut a_ij);
            poly_pointwise_montgomery_acc(&mut t_i, &a_ij, s1_s);
        }
        t_i.inv_ntt_from_mont();
        t_i.add_assign(s2_r);
        t_i.freeze_in_place();

        for ((dst1, dst0), &coeff) in t1_i.0.iter_mut().zip(t0_r.0.iter_mut()).zip(t_i.0.iter()) {
            let (r1, r0) = power2round(coeff);
            *dst1 = r1;
            *dst0 = r0;
        }
        t_i.zeroize();
        let off = 32 + r * POLY_T1_PACKED_LEN;
        if let Some(dst) = pk_bytes.get_mut(off..off + POLY_T1_PACKED_LEN) {
            pack_t1(&t1_i, dst);
        }
    }

    let mut tr = [0u8; 64];
    let mut tr_xof = Shake256::new();
    tr_xof.update(&pk_bytes);
    tr_xof.finalize_xof().read(&mut tr);

    let mut sk_bytes = [0u8; ML_DSA_65_SK_LEN];
    if let Some(dst) = sk_bytes.get_mut(..KEY_OFFSET) {
        dst.copy_from_slice(&rho);
    }
    if let Some(dst) = sk_bytes.get_mut(KEY_OFFSET..TR_OFFSET) {
        dst.copy_from_slice(&key);
    }
    if let Some(dst) = sk_bytes.get_mut(TR_OFFSET..S1_OFFSET) {
        dst.copy_from_slice(&tr);
    }
    for (i, poly) in s1.iter().enumerate() {
        let off = S1_OFFSET + i * POLY_ETA_PACKED_LEN;
        if let Some(dst) = sk_bytes.get_mut(off..off + POLY_ETA_PACKED_LEN) {
            pack_eta(poly, dst);
        }
    }
    for (i, poly) in s2.iter().enumerate() {
        let off = S2_OFFSET + i * POLY_ETA_PACKED_LEN;
        if let Some(dst) = sk_bytes.get_mut(off..off + POLY_ETA_PACKED_LEN) {
            pack_eta(poly, dst);
        }
    }
    for (i, poly) in t0.iter().enumerate() {
        let off = T0_OFFSET + i * POLY_T0_PACKED_LEN;
        if let Some(dst) = sk_bytes.get_mut(off..off + POLY_T0_PACKED_LEN) {
            pack_t0(poly, dst);
        }
    }

    zeroize_bytes(&mut key);
    zeroize_polys(&mut s1);
    zeroize_polys(&mut s2);
    zeroize_polys(&mut s1_hat);
    zeroize_polys(&mut t0);

    (MlDsa65PublicKey { bytes: pk_bytes }, MlDsa65SecretKey { bytes: sk_bytes })
}

/// Core FIPS 204 Algorithm 7 (`ML-DSA.Sign_internal`) accepting zero-copy message parts.
fn sign_internal_parts(
    sk: &MlDsa65SecretKey,
    msg_parts: &[&[u8]],
    rnd: &[u8; ML_DSA_65_RND_LEN],
) -> Result<MlDsa65Signature, MlDsaError> {
    let mut rho = [0u8; 32];
    let mut key = [0u8; 32];
    let mut tr = [0u8; 64];
    if let Some(src) = sk.bytes.get(..KEY_OFFSET) {
        rho.copy_from_slice(src);
    }
    if let Some(src) = sk.bytes.get(KEY_OFFSET..TR_OFFSET) {
        key.copy_from_slice(src);
    }
    if let Some(src) = sk.bytes.get(TR_OFFSET..S1_OFFSET) {
        tr.copy_from_slice(src);
    }

    let mut s1_hat = [Poly::ZERO; L];
    let mut s2_hat = [Poly::ZERO; K];
    let mut t0_hat = [Poly::ZERO; K];
    for (i, poly) in s1_hat.iter_mut().enumerate() {
        let off = S1_OFFSET + i * POLY_ETA_PACKED_LEN;
        if let Some(src) = sk.bytes.get(off..off + POLY_ETA_PACKED_LEN) {
            unpack_eta(src, poly);
        }
        poly.ntt();
    }
    for (i, poly) in s2_hat.iter_mut().enumerate() {
        let off = S2_OFFSET + i * POLY_ETA_PACKED_LEN;
        if let Some(src) = sk.bytes.get(off..off + POLY_ETA_PACKED_LEN) {
            unpack_eta(src, poly);
        }
        poly.ntt();
    }
    for (i, poly) in t0_hat.iter_mut().enumerate() {
        let off = T0_OFFSET + i * POLY_T0_PACKED_LEN;
        if let Some(src) = sk.bytes.get(off..off + POLY_T0_PACKED_LEN) {
            unpack_t0(src, poly);
        }
        poly.ntt();
    }

    let mut a_hat = [[Poly::ZERO; L]; K];
    expand_a(&rho, &mut a_hat);

    // mu = SHAKE256(tr || M', 64)
    let mut mu = [0u8; 64];
    let mut mu_xof = Shake256::new();
    mu_xof.update(&tr);
    for &part in msg_parts {
        mu_xof.update(part);
    }
    mu_xof.finalize_xof().read(&mut mu);

    // rho'' = SHAKE256(K || rnd || mu, 64)
    let mut rho_pp = [0u8; 64];
    let mut rpp_xof = Shake256::new();
    rpp_xof.update(&key);
    rpp_xof.update(rnd);
    rpp_xof.update(&mu);
    rpp_xof.finalize_xof().read(&mut rho_pp);

    let mut y = [Poly::ZERO; L];
    let mut w = [Poly::ZERO; K];
    let mut w1 = [Poly::ZERO; K];
    let mut w1_packed = [0u8; K * POLY_W1_PACKED_LEN];
    let mut c_tilde = [0u8; C_TILDE_LEN];
    let mut c_hat = Poly::ZERO;
    let mut z = [Poly::ZERO; L];
    let mut cs2 = [Poly::ZERO; K];
    let mut w_minus_cs2 = [Poly::ZERO; K];
    let mut r0 = [Poly::ZERO; K];
    let mut ct0 = [Poly::ZERO; K];
    let mut hints = [[0u8; N]; K];

    let mut kappa = 0u16;
    let result = loop {
        if kappa > u16::MAX - L_U16 {
            break Err(MlDsaError::SigningFailed);
        }

        expand_mask(&rho_pp, kappa, &mut y);
        kappa = kappa.wrapping_add(L_U16);

        let mut y_hat = y;
        for poly in &mut y_hat {
            poly.ntt();
        }

        for (i, (w_i, a_row)) in w.iter_mut().zip(a_hat.iter()).enumerate() {
            *w_i = Poly::ZERO;
            for (a_ij, y_j) in a_row.iter().zip(y_hat.iter()) {
                poly_pointwise_montgomery_acc(w_i, a_ij, y_j);
            }
            w_i.inv_ntt_from_mont();
            w_i.freeze_in_place();
            if let Some(w1_i) = w1.get_mut(i) {
                for (dst, &coeff) in w1_i.0.iter_mut().zip(w_i.0.iter()) {
                    *dst = high_bits(coeff);
                }
            }
        }
        zeroize_polys(&mut y_hat);

        pack_w1(&w1, &mut w1_packed);
        let mut c_xof = Shake256::new();
        c_xof.update(&mu);
        c_xof.update(&w1_packed);
        c_xof.finalize_xof().read(&mut c_tilde);

        sample_in_ball(&c_tilde, &mut c_hat);
        c_hat.ntt();

        // z = y + INTT(c_hat * s1_hat)
        let mut z_bad = Choice::FALSE;
        for ((z_i, y_i), s1_i) in z.iter_mut().zip(y.iter()).zip(s1_hat.iter()) {
            poly_pointwise_montgomery(&c_hat, s1_i, z_i);
            z_i.inv_ntt_from_mont();
            z_i.add_assign(y_i);
            z_i.center_in_place();
            z_bad = z_bad.or(poly_check_norm_exceeded(z_i, GAMMA1 - BETA));
        }

        // r0 = LowBits(w - INTT(c_hat * s2_hat))
        let mut r0_bad = Choice::FALSE;
        for ((((cs2_i, wm_i), r0_i), w_i), s2_i) in cs2
            .iter_mut()
            .zip(w_minus_cs2.iter_mut())
            .zip(r0.iter_mut())
            .zip(w.iter())
            .zip(s2_hat.iter())
        {
            poly_pointwise_montgomery(&c_hat, s2_i, cs2_i);
            cs2_i.inv_ntt_from_mont();
            *wm_i = *w_i;
            wm_i.sub_assign(cs2_i);
            wm_i.freeze_in_place();
            for (dst, &coeff) in r0_i.0.iter_mut().zip(wm_i.0.iter()) {
                *dst = low_bits(coeff);
            }
            r0_bad = r0_bad.or(poly_check_norm_exceeded(r0_i, GAMMA2 - BETA));
        }

        // ct0 = INTT(c_hat * t0_hat), h = MakeHint(-ct0, w - cs2 + ct0).
        // Evaluated unconditionally before a single combined rejection decision so timing cannot
        // distinguish which norm/hint bound rejected a candidate.
        let mut ct0_bad = Choice::FALSE;
        let mut hint_count = 0u32;
        for (((ct0_i, t0_i), wm_i), h_i) in ct0
            .iter_mut()
            .zip(t0_hat.iter())
            .zip(w_minus_cs2.iter())
            .zip(hints.iter_mut())
        {
            poly_pointwise_montgomery(&c_hat, t0_i, ct0_i);
            ct0_i.inv_ntt_from_mont();
            ct0_i.center_in_place();
            ct0_bad = ct0_bad.or(poly_check_norm_exceeded(ct0_i, GAMMA2));

            for ((h_slot, &wm_coeff), &ct0_coeff) in
                h_i.iter_mut().zip(wm_i.0.iter()).zip(ct0_i.0.iter())
            {
                let bit = make_hint(-ct0_coeff, wm_coeff + ct0_coeff);
                *h_slot = bit;
                hint_count += u32::from(bit);
            }
        }

        let hint_bad = Choice::from_u32_gt(hint_count, OMEGA_U32);
        if z_bad.or(r0_bad).or(ct0_bad).or(hint_bad).declassify_bool() {
            continue;
        }

        // Accepted: encode sig = sigEncode(c_tilde, z, h).
        let mut sig_bytes = [0u8; ML_DSA_65_SIG_LEN];
        if let Some(dst) = sig_bytes.get_mut(0..C_TILDE_LEN) {
            dst.copy_from_slice(&c_tilde);
        }
        for (i, z_i) in z.iter().enumerate() {
            let off = SIG_Z_OFFSET + i * POLY_Z_PACKED_LEN;
            if let Some(dst) = sig_bytes.get_mut(off..off + POLY_Z_PACKED_LEN) {
                pack_z(z_i, dst);
            }
        }
        if let Some(dst) = sig_bytes.get_mut(SIG_HINT_OFFSET..SIG_HINT_OFFSET + HINT_PACKED_LEN) {
            pack_hints(&hints, dst);
        }
        break Ok(MlDsa65Signature { bytes: sig_bytes });
    };

    zeroize_bytes(&mut key);
    zeroize_bytes(&mut mu);
    zeroize_bytes(&mut rho_pp);
    zeroize_bytes(&mut w1_packed);
    zeroize_bytes(&mut c_tilde);
    c_hat.zeroize();
    for h_i in &mut hints {
        zeroize_bytes(h_i);
    }
    zeroize_polys(&mut s1_hat);
    zeroize_polys(&mut s2_hat);
    zeroize_polys(&mut t0_hat);
    zeroize_polys(&mut y);
    zeroize_polys(&mut w);
    zeroize_polys(&mut w1);
    zeroize_polys(&mut cs2);
    zeroize_polys(&mut w_minus_cs2);
    zeroize_polys(&mut r0);
    zeroize_polys(&mut ct0);
    zeroize_polys(&mut z);

    result
}

/// Core FIPS 204 Algorithm 8 (`ML-DSA.Verify_internal`) accepting zero-copy message parts.
fn verify_internal_parts(
    pk: &MlDsa65PublicKey,
    msg_parts: &[&[u8]],
    sig: &MlDsa65Signature,
) -> Result<(), MlDsaError> {
    let mut rho = [0u8; 32];
    if let Some(src) = pk.bytes.get(0..32) {
        rho.copy_from_slice(src);
    }

    let mut c_tilde = [0u8; C_TILDE_LEN];
    if let Some(src) = sig.bytes.get(0..C_TILDE_LEN) {
        c_tilde.copy_from_slice(src);
    }

    let mut z = [Poly::ZERO; L];
    let mut z_bad = Choice::FALSE;
    for (i, z_i) in z.iter_mut().enumerate() {
        let off = SIG_Z_OFFSET + i * POLY_Z_PACKED_LEN;
        let src = sig.bytes.get(off..off + POLY_Z_PACKED_LEN).ok_or(MlDsaError::VerificationFailed)?;
        unpack_z(src, z_i);
        z_bad = z_bad.or(poly_check_norm_exceeded(z_i, GAMMA1 - BETA));
    }
    if z_bad.declassify_bool() {
        return Err(MlDsaError::VerificationFailed);
    }

    let hint_slice = sig
        .bytes
        .get(SIG_HINT_OFFSET..SIG_HINT_OFFSET + HINT_PACKED_LEN)
        .ok_or(MlDsaError::VerificationFailed)?;
    let hints = unpack_hints(hint_slice).ok_or(MlDsaError::VerificationFailed)?;

    // tr = SHAKE256(pk, 64), mu = SHAKE256(tr || M', 64)
    let mut tr = [0u8; 64];
    let mut tr_xof = Shake256::new();
    tr_xof.update(&pk.bytes);
    tr_xof.finalize_xof().read(&mut tr);

    let mut mu = [0u8; 64];
    let mut mu_xof = Shake256::new();
    mu_xof.update(&tr);
    for &part in msg_parts {
        mu_xof.update(part);
    }
    mu_xof.finalize_xof().read(&mut mu);

    let mut c_hat = Poly::ZERO;
    sample_in_ball(&c_tilde, &mut c_hat);
    c_hat.ntt();

    for z_i in &mut z {
        z_i.ntt();
    }

    // Compute w1' = UseHint(h, INTT(A_hat * z_hat - c_hat * NTT(t1 * 2^d))) row by row.
    let mut w1_prime = [Poly::ZERO; K];
    let mut a_ij = Poly::ZERO;
    let mut t1_i = Poly::ZERO;
    let mut ct1_i = Poly::ZERO;

    for (r, (w1_r, h_r)) in w1_prime.iter_mut().zip(hints.iter()).enumerate() {
        let row_r = u8::try_from(r).unwrap_or(0);
        let mut w_approx = Poly::ZERO;
        for (s, z_s) in z.iter().enumerate() {
            let col_s = u8::try_from(s).unwrap_or(0);
            rej_ntt_poly(&rho, col_s, row_r, &mut a_ij);
            poly_pointwise_montgomery_acc(&mut w_approx, &a_ij, z_s);
        }

        let t1_off = 32 + r * POLY_T1_PACKED_LEN;
        let t1_src = pk
            .bytes
            .get(t1_off..t1_off + POLY_T1_PACKED_LEN)
            .ok_or(MlDsaError::VerificationFailed)?;
        unpack_t1(t1_src, &mut t1_i);
        for coeff in &mut t1_i.0 {
            *coeff <<= D;
        }
        t1_i.ntt();
        poly_pointwise_montgomery(&c_hat, &t1_i, &mut ct1_i);

        w_approx.sub_assign(&ct1_i);
        w_approx.inv_ntt_from_mont();

        for ((dst, &h_bit), &w_coeff) in
            w1_r.0.iter_mut().zip(h_r.iter()).zip(w_approx.0.iter())
        {
            *dst = use_hint(h_bit, w_coeff);
        }
    }

    let mut w1_packed = [0u8; K * POLY_W1_PACKED_LEN];
    pack_w1(&w1_prime, &mut w1_packed);

    let mut c_tilde_prime = [0u8; C_TILDE_LEN];
    let mut c_xof = Shake256::new();
    c_xof.update(&mu);
    c_xof.update(&w1_packed);
    c_xof.finalize_xof().read(&mut c_tilde_prime);

    if ct_eq(&c_tilde, &c_tilde_prime) {
        Ok(())
    } else {
        Err(MlDsaError::VerificationFailed)
    }
}

/// FIPS 204 Algorithm 7 (`ML-DSA.Sign_internal`): sign raw/pre-formatted `msg` with explicit
/// 32-byte `rnd` (`[0u8; 32]` = deterministic mode; caller entropy = hedged mode).
pub fn ml_dsa_65_sign_internal(
    sk: &MlDsa65SecretKey,
    msg: &[u8],
    rnd: &[u8; ML_DSA_65_RND_LEN],
) -> Result<MlDsa65Signature, MlDsaError> {
    sign_internal_parts(sk, &[msg], rnd)
}

/// FIPS 204 Algorithm 8 (`ML-DSA.Verify_internal`): verify raw/pre-formatted `msg`.
pub fn ml_dsa_65_verify_internal(
    pk: &MlDsa65PublicKey,
    msg: &[u8],
    sig: &MlDsa65Signature,
) -> Result<(), MlDsaError> {
    verify_internal_parts(pk, &[msg], sig)
}

/// FIPS 204 Algorithm 2 (`ML-DSA.Sign`): pure domain-separated `ML-DSA-65` signing with context
/// string `ctx` (`ctx.len() <= 255`) and explicit 32-byte `rnd` (`[0u8; 32]` = deterministic).
pub fn ml_dsa_65_sign(
    sk: &MlDsa65SecretKey,
    msg: &[u8],
    ctx: &[u8],
    rnd: &[u8; ML_DSA_65_RND_LEN],
) -> Result<MlDsa65Signature, MlDsaError> {
    let ctx_len = u8::try_from(ctx.len()).map_err(|_| MlDsaError::ContextTooLong { len: ctx.len() })?;
    let prefix = [0x00u8, ctx_len];
    sign_internal_parts(sk, &[&prefix, ctx, msg], rnd)
}

/// FIPS 204 Algorithm 3 (`ML-DSA.Verify`): pure domain-separated `ML-DSA-65` verification with
/// context string `ctx` (`ctx.len() <= 255`).
pub fn ml_dsa_65_verify(
    pk: &MlDsa65PublicKey,
    msg: &[u8],
    ctx: &[u8],
    sig: &MlDsa65Signature,
) -> Result<(), MlDsaError> {
    let ctx_len = u8::try_from(ctx.len()).map_err(|_| MlDsaError::ContextTooLong { len: ctx.len() })?;
    let prefix = [0x00u8, ctx_len];
    verify_internal_parts(pk, &[&prefix, ctx, msg], sig)
}

#[cfg(test)]
mod tests {
    use super::{
        BETA, D, GAMMA1, GAMMA2, ML_DSA_65_PK_LEN, ML_DSA_65_SIG_LEN, ML_DSA_65_SK_LEN,
        MlDsa65KeyPair, MlDsa65PublicKey, MlDsa65SecretKey, MlDsa65Signature, MlDsaError, N,
        OMEGA, POLY_ETA_PACKED_LEN, POLY_T0_PACKED_LEN, POLY_T1_PACKED_LEN, POLY_Z_PACKED_LEN,
        Poly, Q, Q_I64, SIG_HINT_OFFSET, center_mod_q, decompose, freeze, high_bits, make_hint,
        ml_dsa_65_keygen, ml_dsa_65_sign, ml_dsa_65_sign_internal, ml_dsa_65_verify,
        ml_dsa_65_verify_internal, pack_eta, pack_hints, pack_t0, pack_t1, pack_z,
        poly_check_norm_exceeded, poly_pointwise_montgomery, power2round, unpack_eta, unpack_hints,
        unpack_t0, unpack_t1, unpack_z, use_hint,
    };

    #[test]
    fn ntt_intt_round_trip_and_negacyclic_mul() {
        let mut a = Poly::ZERO;
        let mut b = Poly::ZERO;
        for (i, (slot_a, slot_b)) in a.0.iter_mut().zip(b.0.iter_mut()).enumerate() {
            let idx = i32::try_from(i).unwrap_or(0);
            *slot_a = freeze(idx * 12_345 + 7);
            *slot_b = freeze((idx * 54_321 + 19) * if (i & 1) == 0 { 1 } else { -1 });
        }

        // NTT -> INTT round-trip preserves every coefficient mod q.
        let mut rt = a;
        rt.ntt();
        rt.inv_ntt();
        rt.freeze_in_place();
        assert_eq!(rt.0, a.0);

        // Schoolbook negacyclic convolution in Z_q[X] / (X^256 + 1) matches NTT multiplication.
        let mut expected = [0i64; N];
        for (i, &ai) in a.0.iter().enumerate() {
            for (j, &bj) in b.0.iter().enumerate() {
                let prod = i64::from(ai) * i64::from(bj);
                if i + j < N {
                    expected[i + j] = (expected[i + j] + prod).rem_euclid(Q_I64);
                } else {
                    expected[i + j - N] = (expected[i + j - N] - prod).rem_euclid(Q_I64);
                }
            }
        }

        let mut a_hat = a;
        let mut b_hat = b;
        a_hat.ntt();
        b_hat.ntt();
        let mut prod = Poly::ZERO;
        poly_pointwise_montgomery(&a_hat, &b_hat, &mut prod);
        prod.inv_ntt_from_mont();
        prod.freeze_in_place();

        for (i, (&got, &want)) in prod.0.iter().zip(expected.iter()).enumerate() {
            assert_eq!(i64::from(got), want, "mismatch at coeff {i}");
        }
    }

    #[test]
    fn power2round_decompose_and_hint_identities() {
        // Boundary and strided coverage across [0, Q - 1].
        let critical_points = [
            0,
            1,
            4095,
            4096,
            4097,
            GAMMA2 - 1,
            GAMMA2,
            GAMMA2 + 1,
            2 * GAMMA2 - 1,
            2 * GAMMA2,
            2 * GAMMA2 + 1,
            Q - GAMMA2 - 1,
            Q - GAMMA2,
            Q - GAMMA2 + 1,
            Q - 2,
            Q - 1,
        ];
        for &r in &critical_points {
            let (t1, t0) = power2round(r);
            assert!((0..1024).contains(&t1));
            assert!((-4095..=4096).contains(&t0));
            assert_eq!((t1 << D) + t0, r);

            let (r1, r0) = decompose(r);
            assert!((0..=15).contains(&r1));
            assert!((-GAMMA2..=GAMMA2).contains(&r0));
            assert_eq!(freeze(r1 * 2 * GAMMA2 + r0), r);

            for z in [-GAMMA2, -GAMMA2 + 1, -1000, -1, 0, 1, 1000, GAMMA2 - 1, GAMMA2] {
                let h = make_hint(z, r);
                assert!(h <= 1);
                let recovered = use_hint(h, r);
                assert_eq!(recovered, high_bits(freeze(r + z)), "r={r}, z={z}");
            }
        }

        // Dense stride over entire field [0, Q - 1].
        let mut r = 0i32;
        while r < Q {
            let (r1, r0) = decompose(r);
            assert!((0..=15).contains(&r1));
            assert!((-GAMMA2..=GAMMA2).contains(&r0));
            assert_eq!(freeze(r1 * 2 * GAMMA2 + r0), r);
            r += 997;
        }
    }

    #[test]
    fn bit_packing_and_strict_hint_canonicality() {
        let mut p_t1 = Poly::ZERO;
        let mut p_t0 = Poly::ZERO;
        let mut p_eta = Poly::ZERO;
        let mut p_z = Poly::ZERO;
        for (i, (((s_t1, s_t0), s_eta), s_z)) in p_t1
            .0
            .iter_mut()
            .zip(p_t0.0.iter_mut())
            .zip(p_eta.0.iter_mut())
            .zip(p_z.0.iter_mut())
            .enumerate()
        {
            let idx = i32::try_from(i).unwrap_or(0);
            *s_t1 = (idx * 17) & 0x3ff;
            *s_t0 = ((idx * 31) % 8192) - 4095;
            *s_eta = (idx % 9) - 4;
            *s_z = ((idx * 4099) % (2 * GAMMA1)) - (GAMMA1 - 1);
        }

        let mut buf_t1 = [0u8; POLY_T1_PACKED_LEN];
        let mut out_t1 = Poly::ZERO;
        pack_t1(&p_t1, &mut buf_t1);
        unpack_t1(&buf_t1, &mut out_t1);
        assert_eq!(out_t1.0, p_t1.0);

        let mut buf_t0 = [0u8; POLY_T0_PACKED_LEN];
        let mut out_t0 = Poly::ZERO;
        pack_t0(&p_t0, &mut buf_t0);
        unpack_t0(&buf_t0, &mut out_t0);
        assert_eq!(out_t0.0, p_t0.0);

        let mut buf_eta = [0u8; POLY_ETA_PACKED_LEN];
        let mut out_eta = Poly::ZERO;
        pack_eta(&p_eta, &mut buf_eta);
        unpack_eta(&buf_eta, &mut out_eta);
        assert_eq!(out_eta.0, p_eta.0);

        let mut buf_z = [0u8; POLY_Z_PACKED_LEN];
        let mut out_z = Poly::ZERO;
        pack_z(&p_z, &mut buf_z);
        unpack_z(&buf_z, &mut out_z);
        assert_eq!(out_z.0, p_z.0);

        // Strict canonical hint decoding checks.
        let mut hints = [[0u8; N]; 6];
        hints[0][3] = 1;
        hints[0][42] = 1;
        hints[3][255] = 1;
        let mut packed = [0u8; 61];
        pack_hints(&hints, &mut packed);
        assert_eq!(unpack_hints(&packed), Some(hints));

        // 1) Non-zero trailing padding byte rejected.
        let mut bad_pad = packed;
        bad_pad[10] = 1;
        assert_eq!(unpack_hints(&bad_pad), None);

        // 2) Duplicate / non-increasing indices within same poly rejected.
        let mut bad_order = packed;
        bad_order[0] = 42;
        bad_order[1] = 3;
        assert_eq!(unpack_hints(&bad_order), None);

        // 3) Cumulative offset > omega rejected.
        let mut bad_omega = packed;
        bad_omega[OMEGA + 5] = u8::try_from(OMEGA + 1).unwrap_or(56);
        assert_eq!(unpack_hints(&bad_omega), None);

        // 4) Non-monotonic cumulative offsets rejected.
        let mut bad_mono = packed;
        bad_mono[OMEGA + 1] = 1;
        assert_eq!(unpack_hints(&bad_mono), None);
    }

    #[test]
    fn norm_check_boundary_exactness() {
        let mut p = Poly::ZERO;
        p.0[0] = GAMMA1 - BETA - 1;
        p.0[1] = -(GAMMA1 - BETA - 1);
        assert!(!poly_check_norm_exceeded(&p, GAMMA1 - BETA).declassify_bool());

        p.0[2] = GAMMA1 - BETA;
        assert!(poly_check_norm_exceeded(&p, GAMMA1 - BETA).declassify_bool());

        p.0[2] = -(GAMMA1 - BETA);
        assert!(poly_check_norm_exceeded(&p, GAMMA1 - BETA).declassify_bool());

        // Modular wrap equivalence: Q - 1 centers to -1.
        assert_eq!(center_mod_q(Q - 1), -1);
    }

    #[test]
    fn mldsa65_keygen_sign_verify_and_tamper_rejection() {
        let seed = [0x42u8; 32];
        let (pk, sk) = ml_dsa_65_keygen(&seed);
        assert_eq!(pk.as_bytes().len(), ML_DSA_65_PK_LEN);
        assert_eq!(sk.as_bytes().len(), ML_DSA_65_SK_LEN);
        assert_eq!(sk.derive_public_key(), pk);

        // Wire round-trip.
        let pk_rt = MlDsa65PublicKey::from_bytes(pk.as_bytes()).expect("pk round-trip");
        let sk_rt = MlDsa65SecretKey::from_bytes(sk.as_bytes()).expect("sk round-trip");
        assert_eq!(pk_rt, pk);

        // Internal deterministic + hedged modes.
        let msg = b"blaze fips 204 ml-dsa-65 verification message";
        let det_rnd = [0u8; 32];
        let hedged_rnd = [0x99u8; 32];
        let sig_det1 = ml_dsa_65_sign_internal(&sk_rt, msg, &det_rnd).expect("det sign 1");
        let sig_det2 = ml_dsa_65_sign_internal(&sk_rt, msg, &det_rnd).expect("det sign 2");
        assert_eq!(sig_det1, sig_det2);
        assert_eq!(sig_det1.as_bytes().len(), ML_DSA_65_SIG_LEN);
        assert_eq!(ml_dsa_65_verify_internal(&pk_rt, msg, &sig_det1), Ok(()));

        let sig_hedged = ml_dsa_65_sign_internal(&sk_rt, msg, &hedged_rnd).expect("hedged sign");
        assert_ne!(sig_hedged, sig_det1);
        assert_eq!(ml_dsa_65_verify_internal(&pk_rt, msg, &sig_hedged), Ok(()));

        // Pure FIPS 204 domain-separated sign/verify with context.
        let ctx = b"blaze-tlog-v1";
        let sig = ml_dsa_65_sign(&sk, msg, ctx, &det_rnd).expect("pure sign");
        assert_eq!(ml_dsa_65_verify(&pk, msg, ctx, &sig), Ok(()));

        // Wrong context rejected.
        assert_eq!(
            ml_dsa_65_verify(&pk, msg, b"blaze-tlog-v2", &sig),
            Err(MlDsaError::VerificationFailed)
        );
        assert_eq!(
            ml_dsa_65_verify(&pk, msg, b"", &sig),
            Err(MlDsaError::VerificationFailed)
        );

        // Context > 255 bytes rejected loudly.
        let long_ctx = [b'x'; 256];
        assert_eq!(
            ml_dsa_65_sign(&sk, msg, &long_ctx, &det_rnd),
            Err(MlDsaError::ContextTooLong { len: 256 })
        );
        assert_eq!(
            ml_dsa_65_verify(&pk, msg, &long_ctx, &sig),
            Err(MlDsaError::ContextTooLong { len: 256 })
        );

        // 1-bit tamper on message rejected.
        let mut bad_msg = *msg;
        bad_msg[0] ^= 0x01;
        assert_eq!(
            ml_dsa_65_verify(&pk, &bad_msg, ctx, &sig),
            Err(MlDsaError::VerificationFailed)
        );

        // 1-bit tamper on public key rejected.
        let mut bad_pk_bytes = *pk.as_bytes();
        bad_pk_bytes[40] ^= 0x01;
        let bad_pk = MlDsa65PublicKey::from_bytes(&bad_pk_bytes).expect("pk len");
        assert_eq!(
            ml_dsa_65_verify(&bad_pk, msg, ctx, &sig),
            Err(MlDsaError::VerificationFailed)
        );

        // 1-bit tamper on signature (c_tilde, z, and hint regions) rejected.
        for flip_pos in [0usize, 24, 48, 500, SIG_HINT_OFFSET + OMEGA] {
            let mut bad_sig_bytes = *sig.as_bytes();
            bad_sig_bytes[flip_pos] ^= 0x01;
            let bad_sig = MlDsa65Signature::from_bytes(&bad_sig_bytes).expect("sig len");
            assert_eq!(
                ml_dsa_65_verify(&pk, msg, ctx, &bad_sig),
                Err(MlDsaError::VerificationFailed),
                "tamper at byte {flip_pos} must fail verification"
            );
        }

        // Cross-key verification rejected.
        let kp_other = MlDsa65KeyPair::generate(&[0x43u8; 32]);
        assert_eq!(
            kp_other.public_key().verify(msg, ctx, &sig),
            Err(MlDsaError::VerificationFailed)
        );

        // Invalid secret key nibble (> 8) rejected in from_bytes.
        let mut bad_sk_bytes = *sk.as_bytes();
        bad_sk_bytes[128] = 0x99;
        assert_eq!(
            MlDsa65SecretKey::from_bytes(&bad_sk_bytes).err(),
            Some(MlDsaError::InvalidSecretKey)
        );

        // Corrupted tr digest in secret key rejected in from_bytes.
        let mut bad_tr_bytes = *sk.as_bytes();
        bad_tr_bytes[64] ^= 0x01;
        assert_eq!(
            MlDsa65SecretKey::from_bytes(&bad_tr_bytes).err(),
            Some(MlDsaError::InvalidSecretKey)
        );
    }
}
