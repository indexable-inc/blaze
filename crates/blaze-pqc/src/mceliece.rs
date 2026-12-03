//! Classic McEliece (`mceliece348864`) post-quantum key encapsulation mechanism.
//!
//! Pure `#![no_std]`, zero-`unsafe`, zero-allocation, sans-IO binary Goppa code KEM over
//! `GF(2^12) = GF(2)[z] / (z^12 + z^3 + 1)` with parameters `m = 12`, `n = 3488`, `t = 64`,
//! `k = n - m * t = 2720`.
//!
//! # Security & Engineering Properties
//!
//! - **Code-based hardness**: relies strictly on the syndrome decoding problem for binary Goppa
//!   codes (45+ years of cryptanalysis; zero lattices, zero ECC, zero factoring).
//! - **Wire sizes**:
//!   - Public key `T` (systematic parity-check matrix `[I_768 | T]`): `261,120` bytes (`768 * 340`).
//!   - Ciphertext `C` (768-bit syndrome): `96` bytes.
//!   - Secret key: `7,136` bytes (`s: [u8; 32]` || `g: [u16; 64]` || `alpha: [u16; 3488]`).
//!     Note: this layout stores the expanded support `alpha` directly as 3,488 little-endian
//!     `GF(2^12)` elements instead of Benes network control bits for clean, auditable,
//!     zero-`unsafe` `#![no_std]` decoding while keeping the `mceliece348864` public key `T`,
//!     96-byte ciphertext `C`, and binary Goppa security properties intact.
//! - **Stack safety**: keygen operates in a caller-owned [`KeygenScratch`] and writes the 261 KiB
//!   public key directly into `&mut [u8; MCELIECE_348864_PK_LEN]`; neither keygen, encapsulation,
//!   nor decapsulation places the public key or parity-check matrix on the stack.
//! - **Constant-time operations**: `GF(2^12)` multiplication/squaring/inversion, Bitonic support
//!   sorting, Gaussian elimination, Berlekamp-Massey, Chien search, weight/syndrome verification,
//!   and implicit rejection execute without secret-dependent branches or secret-indexed memory
//!   lookups.
//! - **Hygiene**: secret keys and keygen scratch wipe their backing storage on `Drop`, secret keys
//!   redact themselves in `Debug`, and every randomness input is passed explicitly.

use core::fmt;

use crate::ml_kem::SharedSecret;
use crate::sha3::Shake256;
use crate::zeroize_bytes;

/// Code length `n` in bits (`mceliece348864`).
pub const MCELIECE_348864_N: usize = 3488;
/// Error-correcting capability `t` (degree of irreducible Goppa polynomial).
pub const MCELIECE_348864_T: usize = 64;
/// Public key length in bytes (`768 * 340 = 261,120`).
pub const MCELIECE_348864_PK_LEN: usize = 261_120;
/// Secret key length in bytes (`32 + 64 * 2 + 3488 * 2 = 7,136`).
pub const MCELIECE_348864_SK_LEN: usize = 7_136;
/// Ciphertext length in bytes (`768 / 8 = 96`).
pub const MCELIECE_348864_CT_LEN: usize = 96;
/// Seed / randomness length in bytes (`32`).
pub const MCELIECE_348864_SEED_LEN: usize = 32;

const GF_BITS: usize = 12;
const GF_SIZE: usize = 1 << GF_BITS; // 4096
const GF_MASK: u16 = 0x0fff;
const GF_MASK_U64: u64 = 0x0fff;
/// Indeterminate `z` in `GF(2^12) = GF(2)[z] / (z^12 + z^3 + 1)`.
const GF_Z: u16 = 0x0002;

/// Number of parity-check rows `m * t = 12 * 64 = 768`.
const MT: usize = GF_BITS * MCELIECE_348864_T;
/// Bytes per row of `T` (`(n - mt) / 8 = 2720 / 8 = 340`).
const PK_ROW_BYTES: usize = (MCELIECE_348864_N - MT) / 8;
/// Number of `u64` words per row of the `768 x 3488` binary parity-check matrix (`ceil(3488 / 64)`).
const ROW_WORDS: usize = MCELIECE_348864_N.div_ceil(64); // 55
/// Number of `u64` words in the left `768`-column identity block (`768 / 64 = 12`, exact).
const LEFT_WORDS: usize = MT / 64; // 12
/// Number of full `u64` words in each row of `T` (`floor(2720 / 64) = 42`, plus 4 trailing bytes).
const T_FULL_WORDS: usize = (MCELIECE_348864_N - MT) / 64; // 42
/// Error vector byte length (`n / 8 = 436`).
const E_BYTES: usize = MCELIECE_348864_N / 8;

/// Secret key field byte offsets.
const SK_S_LEN: usize = 32;
const SK_G_OFFSET: usize = SK_S_LEN;
const SK_G_LEN: usize = MCELIECE_348864_T * 2;
const SK_ALPHA_OFFSET: usize = SK_G_OFFSET + SK_G_LEN;

const _: () = {
    assert!(MCELIECE_348864_PK_LEN == MT * PK_ROW_BYTES);
    assert!(MCELIECE_348864_SK_LEN == SK_ALPHA_OFFSET + MCELIECE_348864_N * 2);
    assert!(MCELIECE_348864_CT_LEN == MT / 8);
    assert!(LEFT_WORDS * 64 == MT);
    assert!(T_FULL_WORDS * 8 + 4 == PK_ROW_BYTES);
    assert!((ROW_WORDS - 1) * 8 + 4 == E_BYTES);
    assert!(LEFT_WORDS + T_FULL_WORDS + 1 == ROW_WORDS);
};

/// Upper bound on deterministic keygen attempts before returning [`McElieceError::KeygenExhausted`].
///
/// Each independent random `768 x 768` binary matrix is invertible with probability ~`0.289`, so
/// 1024 attempts fail with probability `< 10^-150`.
const MAX_KEYGEN_ATTEMPTS: u32 = 1024;

/// Error returned by Classic McEliece (`mceliece348864`) operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum McElieceError {
    /// Byte slice length did not match the fixed wire size.
    InvalidLength { expected: usize, got: usize },
    /// Deterministic keygen exhausted its bounded retry budget without finding an invertible matrix.
    KeygenExhausted,
}

impl fmt::Display for McElieceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            McElieceError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::mceliece: invalid byte length (expected {expected}, got {got})"
            ),
            McElieceError::KeygenExhausted => {
                f.write_str("blaze-pqc::mceliece: keygen exhausted retry bound")
            }
        }
    }
}

impl core::error::Error for McElieceError {}

/// Caller-owned scratch buffer (~370 KiB) for [`keygen_into`].
///
/// Holding the `768 x 3488` binary parity-check matrix, minimal-polynomial matrix, and support
/// sorting buffer in a caller-owned struct lets callers place it in a frame, static, or heap
/// allocation without risking stack overflow. All internal buffers are zeroized on `Drop`.
pub struct KeygenScratch {
    mat: [[u64; ROW_WORDS]; MT],
    poly_mat: [[u16; MCELIECE_348864_T + 1]; MCELIECE_348864_T],
    perm: [u64; GF_SIZE],
}

impl KeygenScratch {
    /// Create a zero-initialized keygen scratch buffer.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            mat: [[0u64; ROW_WORDS]; MT],
            poly_mat: [[0u16; MCELIECE_348864_T + 1]; MCELIECE_348864_T],
            perm: [0u64; GF_SIZE],
        }
    }

    fn zeroize(&mut self) {
        for row in &mut self.mat {
            zeroize_u64s(row);
        }
        for row in &mut self.poly_mat {
            zeroize_u16s(row);
        }
        zeroize_u64s(&mut self.perm);
    }
}

impl Default for KeygenScratch {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for KeygenScratch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("KeygenScratch([REDACTED])")
    }
}

impl Drop for KeygenScratch {
    fn drop(&mut self) {
        self.zeroize();
    }
}

/// Classic McEliece `mceliece348864` secret key (`7,136` bytes).
///
/// Layout: `s: [u8; 32]` (implicit-rejection secret) || `g: [u16; 64]` (little-endian coefficients
/// `g_0..g_63` of the monic degree-64 irreducible Goppa polynomial) || `alpha: [u16; 3488]`
/// (little-endian expanded support elements in `GF(2^12)`).
///
/// Redacts itself in `Debug` and zeroizes its backing bytes on `Drop`.
pub struct McEliece348864SecretKey {
    bytes: [u8; MCELIECE_348864_SK_LEN],
}

impl McEliece348864SecretKey {
    /// Construct a zeroed placeholder secret key for passing into [`keygen_into`].
    #[inline]
    #[must_use]
    pub const fn zeroed() -> Self {
        Self { bytes: [0u8; MCELIECE_348864_SK_LEN] }
    }

    /// Decode a 7,136-byte `mceliece348864` secret key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, McElieceError> {
        if bytes.len() != MCELIECE_348864_SK_LEN {
            return Err(McElieceError::InvalidLength {
                expected: MCELIECE_348864_SK_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; MCELIECE_348864_SK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 7,136-byte serialized secret key.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MCELIECE_348864_SK_LEN] {
        &self.bytes
    }
}

impl Default for McEliece348864SecretKey {
    fn default() -> Self {
        Self::zeroed()
    }
}

impl fmt::Debug for McEliece348864SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("McEliece348864SecretKey([REDACTED])")
    }
}

impl Drop for McEliece348864SecretKey {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

/// Classic McEliece `mceliece348864` ciphertext (`96` bytes — the 768-bit syndrome `C = H * e`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct McEliece348864Ciphertext([u8; MCELIECE_348864_CT_LEN]);

impl McEliece348864Ciphertext {
    /// Decode a 96-byte `mceliece348864` ciphertext.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, McElieceError> {
        if bytes.len() != MCELIECE_348864_CT_LEN {
            return Err(McElieceError::InvalidLength {
                expected: MCELIECE_348864_CT_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; MCELIECE_348864_CT_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self(arr))
    }

    /// Borrow the 96-byte ciphertext wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; MCELIECE_348864_CT_LEN] {
        &self.0
    }
}

// ---------------------------------------------------------------------------
// Constant-time masks & zeroization helpers
// ---------------------------------------------------------------------------

#[inline]
fn zeroize_u16s(words: &mut [u16]) {
    for slot in words.iter_mut() {
        *slot = 0;
    }
    core::hint::black_box(words);
}

#[inline]
fn zeroize_u64s(words: &mut [u64]) {
    for slot in words.iter_mut() {
        *slot = 0;
    }
    core::hint::black_box(words);
}

/// Constant-time mask: `0xFFFF` if `x != 0`, else `0x0000`.
#[inline]
fn ct_nz_mask_u16(x: u16) -> u16 {
    let x = core::hint::black_box(x);
    let (_, borrow) = 0u16.overflowing_sub(x);
    core::hint::black_box(0u16.wrapping_sub(u16::from(borrow)))
}

/// Constant-time mask: `0xFFFF` if `x == 0`, else `0x0000`.
#[inline]
fn ct_zero_mask_u16(x: u16) -> u16 {
    core::hint::black_box(!ct_nz_mask_u16(x))
}

/// Constant-time mask: `0xFFFF` if `a <= b`, else `0x0000`.
#[inline]
fn ct_le_mask_u16(a: u16, b: u16) -> u16 {
    let a = core::hint::black_box(a);
    let b = core::hint::black_box(b);
    let (_, borrow) = b.overflowing_sub(a);
    core::hint::black_box(u16::from(borrow).wrapping_sub(1))
}

/// Constant-time mask: `!0u64` if `a == b`, else `0u64`.
#[inline]
fn ct_eq_mask_usize(a: usize, b: usize) -> u64 {
    let diff = core::hint::black_box(a ^ b);
    let (_, borrow) = 0usize.overflowing_sub(diff);
    core::hint::black_box(u64::from(borrow).wrapping_sub(1))
}

/// Constant-time mask: `!0u64` if `a == b`, else `0u64`.
#[inline]
fn ct_eq_mask_u64(a: u64, b: u64) -> u64 {
    let diff = core::hint::black_box(a ^ b);
    let (_, borrow) = 0u64.overflowing_sub(diff);
    core::hint::black_box(u64::from(borrow).wrapping_sub(1))
}

/// Constant-time mask: `!0u64` if `bit == 1`, else `0u64` (for `bit in {0, 1}`).
#[inline]
fn ct_bit_mask_u64(bit: u64) -> u64 {
    core::hint::black_box(0u64.wrapping_sub(core::hint::black_box(bit) & 1))
}

#[inline]
const fn u32_low_u16(x: u32) -> u16 {
    let [lo, hi, ..] = x.to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

#[inline]
const fn u64_low_u16(x: u64) -> u16 {
    let [lo, hi, ..] = x.to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

#[inline]
const fn usize_low_u16(x: usize) -> u16 {
    let [lo, hi, ..] = x.to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

// ---------------------------------------------------------------------------
// Constant-time GF(2^12) arithmetic mod z^12 + z^3 + 1
// ---------------------------------------------------------------------------

/// Reduce a degree-`<= 22` binary polynomial in `t` modulo `z^12 + z^3 + 1`.
#[inline]
const fn gf_reduce(mut t: u32) -> u16 {
    // First fold: bits 12..=22 (degree <= 10) * (z^3 + 1) -> degree <= 13.
    let hi1 = t >> 12;
    t = (t & 0x0fff) ^ (hi1 << 3) ^ hi1;
    // Second fold: bits 12..=13 (degree <= 1) * (z^3 + 1) -> degree <= 4.
    let hi2 = t >> 12;
    t = (t & 0x0fff) ^ (hi2 << 3) ^ hi2;
    u32_low_u16(t)
}

/// Constant-time multiplication in `GF(2^12) = GF(2)[z] / (z^12 + z^3 + 1)`.
#[inline]
#[must_use]
fn gf_mul(a: u16, b: u16) -> u16 {
    let a32 = u32::from(a & GF_MASK);
    let b32 = core::hint::black_box(u32::from(b & GF_MASK));
    let mut t = 0u32;
    let mut i = 0u32;
    while i < 12 {
        let mask = core::hint::black_box(0u32.wrapping_sub((b32 >> i) & 1));
        t ^= (a32 << i) & mask;
        i += 1;
    }
    gf_reduce(t)
}

/// Constant-time squaring in `GF(2^12)` via bit interleaving and exact reduction.
#[inline]
#[must_use]
const fn gf_sq(a: u16) -> u16 {
    let mut x = u32::from(a & GF_MASK);
    x = (x | (x << 8)) & 0x00ff_00ff;
    x = (x | (x << 4)) & 0x0f0f_0f0f;
    x = (x | (x << 2)) & 0x3333_3333;
    x = (x | (x << 1)) & 0x5555_5555;
    gf_reduce(x)
}

/// Constant-time multiplicative inverse in `GF(2^12)` via `a^(2^12 - 2) = a^4094`.
///
/// Uses an optimal 11-squaring, 5-multiplication addition chain (`1 -> 2 -> 3 -> 5 -> 10 -> 11`
/// one-bits, then one final squaring). Returns `0` for `a == 0`.
#[inline]
#[must_use]
fn gf_inv(a: u16) -> u16 {
    let a2 = gf_sq(a);
    let a3 = gf_mul(a2, a); // 2 ones
    let a6 = gf_sq(a3);
    let a7 = gf_mul(a6, a); // 3 ones
    let a28 = gf_sq(gf_sq(a7));
    let a31 = gf_mul(a28, a3); // 5 ones
    let a992 = gf_sq(gf_sq(gf_sq(gf_sq(gf_sq(a31)))));
    let a1023 = gf_mul(a992, a31); // 10 ones
    let a2046 = gf_sq(a1023);
    let a2047 = gf_mul(a2046, a); // 11 ones
    gf_sq(a2047) // a^4094 = a^(2^12 - 2)
}

// ---------------------------------------------------------------------------
// Polynomials over GF(2^12) and extension field GF((2^12)^64)
// ---------------------------------------------------------------------------

/// Multiply two elements of `GF(2^12)[y] / (y^64 + y^3 + y + z)`.
fn ext_mul(
    a: &[u16; MCELIECE_348864_T],
    b: &[u16; MCELIECE_348864_T],
) -> [u16; MCELIECE_348864_T] {
    let mut prod = [0u16; 2 * MCELIECE_348864_T - 1];
    for (i, &ai) in a.iter().enumerate() {
        for (j, &bj) in b.iter().enumerate() {
            if let Some(slot) = prod.get_mut(i + j) {
                *slot ^= gf_mul(ai, bj);
            }
        }
    }

    // Reduce y^64 = y^3 + y + z from highest degree (126) down to 64.
    let mut i = 2 * MCELIECE_348864_T - 2;
    while i >= MCELIECE_348864_T {
        let coeff = prod.get(i).copied().unwrap_or(0);
        let k = i - MCELIECE_348864_T;
        if let Some(slot) = prod.get_mut(k + 3) {
            *slot ^= coeff;
        }
        if let Some(slot) = prod.get_mut(k + 1) {
            *slot ^= coeff;
        }
        if let Some(slot) = prod.get_mut(k) {
            *slot ^= gf_mul(coeff, GF_Z);
        }
        i -= 1;
    }

    let mut out = [0u16; MCELIECE_348864_T];
    if let Some(low) = prod.get(..MCELIECE_348864_T) {
        out.copy_from_slice(low);
    }
    out
}

/// Compute the monic degree-64 minimal polynomial `g(x) = x^64 + sum_{i=0}^{63} g_i x^i` of `beta`
/// in `GF(2^12)[y] / (y^64 + y^3 + y + z)`.
///
/// Returns `true` iff `1, beta, ..., beta^63` are linearly independent over `GF(2^12)`, which
/// guarantees `g` is irreducible of degree 64 over `GF(2^12)` and therefore has no roots in
/// `GF(2^12)`.
fn gen_irreducible_goppa(
    beta: &[u16; MCELIECE_348864_T],
    g_out: &mut [u16; MCELIECE_348864_T],
    mat: &mut [[u16; MCELIECE_348864_T + 1]; MCELIECE_348864_T],
) -> bool {
    // Column `col` holds `beta^col` for `col in 0..=64`.
    let mut cur = [0u16; MCELIECE_348864_T];
    cur[0] = 1;
    for col in 0..=MCELIECE_348864_T {
        for (row, &val) in mat.iter_mut().zip(cur.iter()) {
            if let Some(slot) = row.get_mut(col) {
                *slot = val;
            }
        }
        if col < MCELIECE_348864_T {
            cur = ext_mul(&cur, beta);
        }
    }

    // Constant-time Gauss-Jordan elimination over GF(2^12) on the 64 x 65 augmented matrix.
    for j in 0..MCELIECE_348864_T {
        let mut piv = mat.get(j).copied().unwrap_or([0u16; MCELIECE_348864_T + 1]);
        if let Some(below) = mat.get((j + 1)..) {
            for other in below {
                let piv_j = piv.get(j).copied().unwrap_or(0);
                let mask = ct_zero_mask_u16(piv_j);
                if let (Some(p_tail), Some(o_tail)) = (piv.get_mut(j..), other.get(j..)) {
                    for (p, &o) in p_tail.iter_mut().zip(o_tail.iter()) {
                        *p ^= o & mask;
                    }
                }
            }
        }

        let piv_val = piv.get(j).copied().unwrap_or(0);
        if piv_val == 0 {
            zeroize_u16s(&mut cur);
            zeroize_u16s(&mut piv);
            return false;
        }

        let inv = gf_inv(piv_val);
        if let Some(p_tail) = piv.get_mut(j..) {
            for p in p_tail.iter_mut() {
                *p = gf_mul(*p, inv);
            }
        }
        if let Some(dst) = mat.get_mut(j) {
            *dst = piv;
        }

        for (k, row) in mat.iter_mut().enumerate() {
            if k == j {
                continue;
            }
            let factor = row.get(j).copied().unwrap_or(0);
            if let (Some(r_tail), Some(p_tail)) = (row.get_mut(j..), piv.get(j..)) {
                for (r, &p) in r_tail.iter_mut().zip(p_tail.iter()) {
                    *r ^= gf_mul(p, factor);
                }
            }
        }
        zeroize_u16s(&mut piv);
    }

    zeroize_u16s(&mut cur);
    for (dst, row) in g_out.iter_mut().zip(mat.iter()) {
        *dst = row.get(MCELIECE_348864_T).copied().unwrap_or(0);
    }
    true
}

/// Evaluate monic degree-64 Goppa polynomial `g(x) = x^64 + sum_{i=0}^{63} g_i x^i` at `x`.
#[inline]
#[must_use]
fn eval_goppa(g: &[u16; MCELIECE_348864_T], x: u16) -> u16 {
    let mut acc = 1u16;
    for &coeff in g.iter().rev() {
        acc = gf_mul(acc, x) ^ coeff;
    }
    acc
}

/// Evaluate error-locator polynomial `sigma(x) = sum_{i=0}^{64} sigma_i x^i` at `x`.
#[inline]
#[must_use]
fn eval_sigma(sigma: &[u16; MCELIECE_348864_T + 1], x: u16) -> u16 {
    let mut acc = 0u16;
    for &coeff in sigma.iter().rev() {
        acc = gf_mul(acc, x) ^ coeff;
    }
    acc
}

// ---------------------------------------------------------------------------
// Constant-time Bitonic sort (N = 4096) and binary Gaussian elimination
// ---------------------------------------------------------------------------

/// Constant-time Bitonic sort of `4096` `u64` values in ascending order.
fn bitonic_sort_4096(arr: &mut [u64; GF_SIZE]) {
    let mut k = 2usize;
    while k <= GF_SIZE {
        let mut j = k >> 1;
        while j > 0 {
            for i in 0..GF_SIZE {
                let l = i ^ j;
                if l > i {
                    let ascending = (i & k) == 0;
                    let x = arr.get(i).copied().unwrap_or(0);
                    let y = arr.get(l).copied().unwrap_or(0);
                    // Constant-time comparison: borrow == true iff y < x (i.e. x > y).
                    let (_, x_gt_y) = y.overflowing_sub(x);
                    let swap_bit = u64::from(x_gt_y) ^ u64::from(!ascending);
                    let mask = ct_bit_mask_u64(swap_bit);
                    let diff = (x ^ y) & mask;
                    if let Some(slot) = arr.get_mut(i) {
                        *slot = x ^ diff;
                    }
                    if let Some(slot) = arr.get_mut(l) {
                        *slot = y ^ diff;
                    }
                }
            }
            j >>= 1;
        }
        k <<= 1;
    }
}

/// Reduce the `768 x 3488` binary matrix `mat` into systematic form `[I_768 | T]`.
///
/// Returns `false` if the left `768 x 768` submatrix is singular.
fn gauss_elim_systematic(mat: &mut [[u64; ROW_WORDS]; MT]) -> bool {
    for row in 0..MT {
        let word = row >> 6;
        let bit = row & 63;

        let mut pivot_row = mat.get(row).copied().unwrap_or([0u64; ROW_WORDS]);
        if let Some(below) = mat.get((row + 1)..) {
            for other in below {
                let piv_word = pivot_row.get(word).copied().unwrap_or(0);
                let pivot_bit = (piv_word >> bit) & 1;
                // All-1s mask if pivot_bit == 0, else 0.
                let mask = ct_bit_mask_u64(pivot_bit ^ 1);
                if let (Some(p_tail), Some(o_tail)) = (pivot_row.get_mut(word..), other.get(word..))
                {
                    for (p, &o) in p_tail.iter_mut().zip(o_tail.iter()) {
                        *p ^= o & mask;
                    }
                }
            }
        }

        let piv_word = pivot_row.get(word).copied().unwrap_or(0);
        if ((piv_word >> bit) & 1) == 0 {
            zeroize_u64s(&mut pivot_row);
            return false;
        }

        if let Some(dst) = mat.get_mut(row) {
            *dst = pivot_row;
        }

        for (k, dst_row) in mat.iter_mut().enumerate() {
            if k == row {
                continue;
            }
            let target_word = dst_row.get(word).copied().unwrap_or(0);
            let target_bit = (target_word >> bit) & 1;
            let mask = ct_bit_mask_u64(target_bit);
            if let (Some(d_tail), Some(p_tail)) = (dst_row.get_mut(word..), pivot_row.get(word..)) {
                for (d, &p) in d_tail.iter_mut().zip(p_tail.iter()) {
                    *d ^= p & mask;
                }
            }
        }
        zeroize_u64s(&mut pivot_row);
    }
    true
}

// ---------------------------------------------------------------------------
// Berlekamp-Massey over GF(2^12)
// ---------------------------------------------------------------------------

/// Constant-time Berlekamp-Massey algorithm over `GF(2^12)`.
///
/// Takes the `2t = 128` double-length Goppa syndromes `S_i = sum_j e_j alpha_j^i / g(alpha_j)^2`
/// and returns the degree-`<= 64` error-locator polynomial `sigma(x) = sum_{k=0}^{64} sigma_k x^k`
/// whose roots in `GF(2^12)` are directly the error support elements `alpha_j` (including
/// `alpha_j == 0`).
fn berlekamp_massey(s: &[u16; 2 * MCELIECE_348864_T]) -> [u16; MCELIECE_348864_T + 1] {
    let mut c = [0u16; MCELIECE_348864_T + 1];
    let mut b_poly = [0u16; MCELIECE_348864_T + 1];
    let mut t_poly = [0u16; MCELIECE_348864_T + 1];

    c[0] = 1;
    b_poly[1] = 1;

    let mut l = 0u16;
    let mut b = 1u16;

    for n in 0..(2 * MCELIECE_348864_T) {
        let mut d = 0u16;
        let limit = n.min(MCELIECE_348864_T);
        for i in 0..=limit {
            let ci = c.get(i).copied().unwrap_or(0);
            let sni = s.get(n - i).copied().unwrap_or(0);
            d ^= gf_mul(ci, sni);
        }

        let n_u16 = usize_low_u16(n);
        let mne = ct_nz_mask_u16(d);
        let mle = ct_le_mask_u16(l.wrapping_mul(2), n_u16);
        let update_b = core::hint::black_box(mne & mle);

        let f = gf_mul(d, gf_inv(b));
        t_poly.copy_from_slice(&c);

        for (ci, &bi) in c.iter_mut().zip(b_poly.iter()) {
            *ci ^= gf_mul(f, bi);
        }

        for (bi, &ti) in b_poly.iter_mut().zip(t_poly.iter()) {
            *bi = (*bi & !update_b) | (ti & update_b);
        }

        let new_l = n_u16.wrapping_add(1).wrapping_sub(l);
        l = (l & !update_b) | (new_l & update_b);
        b = (b & !update_b) | (d & update_b);

        // Shift B(x) <- x * B(x).
        let mut i = MCELIECE_348864_T;
        while i > 0 {
            let prev = b_poly.get(i - 1).copied().unwrap_or(0);
            if let Some(slot) = b_poly.get_mut(i) {
                *slot = prev;
            }
            i -= 1;
        }
        b_poly[0] = 0;
    }

    // Reverse C(x) to sigma(x) = x^t * C(x^-1) so roots are alpha_j directly (handles alpha_j = 0).
    let mut sigma = [0u16; MCELIECE_348864_T + 1];
    for (k, dst) in sigma.iter_mut().enumerate() {
        *dst = c.get(MCELIECE_348864_T - k).copied().unwrap_or(0);
    }

    zeroize_u16s(&mut c);
    zeroize_u16s(&mut b_poly);
    zeroize_u16s(&mut t_poly);
    sigma
}

// ---------------------------------------------------------------------------
// Public KEM API: keygen_into, encapsulate, decapsulate
// ---------------------------------------------------------------------------

/// Deterministically generate a Classic McEliece `mceliece348864` key pair from `seed`.
///
/// Writes the 261,120-byte systematic public key `T` into `pk_out` and the 7,136-byte secret key
/// into `sk_out` using caller-owned `scratch` to avoid large stack frames.
pub fn keygen_into(
    seed: &[u8; MCELIECE_348864_SEED_LEN],
    pk_out: &mut [u8; MCELIECE_348864_PK_LEN],
    sk_out: &mut McEliece348864SecretKey,
    scratch: &mut KeygenScratch,
) -> Result<(), McElieceError> {
    let mut s = [0u8; SK_S_LEN];
    let mut beta_bytes = [0u8; SK_G_LEN];
    let mut beta = [0u16; MCELIECE_348864_T];
    let mut g = [0u16; MCELIECE_348864_T];

    for attempt in 0..MAX_KEYGEN_ATTEMPTS {
        let mut xof = Shake256::new();
        xof.update(b"blaze-mceliece348864-keygen");
        xof.update(seed);
        xof.update(&attempt.to_le_bytes());
        let mut reader = xof.finalize_xof();

        // 1. Implicit-rejection secret `s`.
        reader.read(&mut s);

        // 2. Irreducible degree-64 Goppa polynomial `g(x)` over GF(2^12).
        reader.read(&mut beta_bytes);
        for (dst, chunk) in beta.iter_mut().zip(beta_bytes.chunks_exact(2)) {
            let pair: [u8; 2] = chunk.try_into().unwrap_or([0u8; 2]);
            *dst = u16::from_le_bytes(pair) & GF_MASK;
        }
        if !gen_irreducible_goppa(&beta, &mut g, &mut scratch.poly_mat) {
            continue;
        }

        // 3. Uniform permutation of all 4096 GF(2^12) elements via 52-bit random sort keys.
        let mut key_buf = [0u8; 8];
        for (idx, dst) in scratch.perm.iter_mut().enumerate() {
            reader.read(&mut key_buf);
            let r = u64::from_le_bytes(key_buf);
            *dst = (r & !GF_MASK_U64) | u64::from(usize_low_u16(idx));
        }
        zeroize_bytes(&mut key_buf);
        bitonic_sort_4096(&mut scratch.perm);

        // Reject if any two sort keys collided (guarantees exact uniformity).
        let mut collision_mask = 0u64;
        for pair in scratch.perm.windows(2) {
            let a = pair.first().copied().unwrap_or(0) >> GF_BITS;
            let b = pair.get(1).copied().unwrap_or(0) >> GF_BITS;
            collision_mask |= ct_eq_mask_u64(a, b);
        }
        if collision_mask != 0 {
            continue;
        }

        // 4. Assemble 768 x 3488 binary parity-check matrix H_g:
        //    block i in 0..64 (12 binary rows) holds alpha_j^i / g(alpha_j).
        for row in &mut scratch.mat {
            *row = [0u64; ROW_WORDS];
        }
        for (j, &perm_entry) in scratch.perm.iter().take(MCELIECE_348864_N).enumerate() {
            let alpha_j = u64_low_u16(perm_entry & GF_MASK_U64);
            let mut cur = gf_inv(eval_goppa(&g, alpha_j));
            let word = j >> 6;
            let bit_mask = 1u64 << (j & 63);
            for i in 0..MCELIECE_348864_T {
                let row_base = i * GF_BITS;
                for b in 0..GF_BITS {
                    let bit_set = u64::from((cur >> b) & 1);
                    let set_mask = ct_bit_mask_u64(bit_set);
                    if let Some(slot) = scratch
                        .mat
                        .get_mut(row_base + b)
                        .and_then(|r| r.get_mut(word))
                    {
                        *slot |= bit_mask & set_mask;
                    }
                }
                cur = gf_mul(cur, alpha_j);
            }
        }

        // 5. Put H_g into systematic form [I_768 | T].
        if !gauss_elim_systematic(&mut scratch.mat) {
            continue;
        }

        // 6. Export T (columns 768..3488 = 42 full u64 words + 4 trailing bytes per row).
        for (mat_row, pk_row) in scratch
            .mat
            .iter()
            .zip(pk_out.chunks_exact_mut(PK_ROW_BYTES))
        {
            if let (Some((pk_head, pk_tail)), Some(t_words)) = (
                pk_row.split_at_mut_checked(T_FULL_WORDS * 8),
                mat_row.get(LEFT_WORDS..(LEFT_WORDS + T_FULL_WORDS)),
            ) {
                for (dst, &w) in pk_head.chunks_exact_mut(8).zip(t_words.iter()) {
                    dst.copy_from_slice(&w.to_le_bytes());
                }
                if let Some(&last_word) = mat_row.get(LEFT_WORDS + T_FULL_WORDS) {
                    let last_le = last_word.to_le_bytes();
                    if let Some(low4) = last_le.get(..4) {
                        pk_tail.copy_from_slice(low4);
                    }
                }
            }
        }

        // 7. Serialize secret key: s (32 B) || g (128 B) || alpha (6,976 B).
        if let Some(dst_s) = sk_out.bytes.get_mut(..SK_S_LEN) {
            dst_s.copy_from_slice(&s);
        }
        if let Some(dst_g) = sk_out.bytes.get_mut(SK_G_OFFSET..SK_ALPHA_OFFSET) {
            for (dst, &coeff) in dst_g.chunks_exact_mut(2).zip(g.iter()) {
                dst.copy_from_slice(&coeff.to_le_bytes());
            }
        }
        if let Some(dst_alpha) = sk_out.bytes.get_mut(SK_ALPHA_OFFSET..) {
            for (dst, &perm_entry) in dst_alpha
                .chunks_exact_mut(2)
                .zip(scratch.perm.iter().take(MCELIECE_348864_N))
            {
                let alpha_j = u64_low_u16(perm_entry & GF_MASK_U64);
                dst.copy_from_slice(&alpha_j.to_le_bytes());
            }
        }

        zeroize_bytes(&mut s);
        zeroize_bytes(&mut beta_bytes);
        zeroize_u16s(&mut beta);
        zeroize_u16s(&mut g);
        scratch.zeroize();
        return Ok(());
    }

    zeroize_bytes(&mut s);
    zeroize_bytes(&mut beta_bytes);
    zeroize_u16s(&mut beta);
    zeroize_u16s(&mut g);
    scratch.zeroize();
    Err(McElieceError::KeygenExhausted)
}

/// Sample `t = 64` distinct error positions in `0..3488` from explicit 32-byte randomness `rand`.
fn sample_fixed_weight_positions(rand: &[u8; MCELIECE_348864_SEED_LEN]) -> [u16; MCELIECE_348864_T] {
    let mut xof = Shake256::new();
    xof.update(b"blaze-mceliece348864-fixed-weight");
    xof.update(rand);
    let mut reader = xof.finalize_xof();

    let mut pos = [0u16; MCELIECE_348864_T];
    let mut count = 0usize;
    let mut buf = [0u8; 2];

    while count < MCELIECE_348864_T {
        reader.read(&mut buf);
        let cand = u16::from_le_bytes(buf) & GF_MASK;
        if usize::from(cand) >= MCELIECE_348864_N {
            continue;
        }
        let mut dup_mask = 0u16;
        if let Some(chosen) = pos.get(..count) {
            for &prev in chosen {
                dup_mask |= ct_zero_mask_u16(prev ^ cand);
            }
        }
        if dup_mask != 0 {
            continue;
        }
        if let Some(slot) = pos.get_mut(count) {
            *slot = cand;
        }
        count += 1;
    }

    zeroize_bytes(&mut buf);
    pos
}

/// Encapsulate a fresh 32-byte shared secret against public key `pk` using explicit 32-byte
/// randomness `rand`.
///
/// Computes a uniform weight-64 error vector `e`, syndrome ciphertext `C = [I_768 | T] * e`
/// (96 bytes), and shared secret `K = SHAKE256(0x01 || e (436 B) || C (96 B))`.
#[must_use]
pub fn encapsulate(
    pk: &[u8; MCELIECE_348864_PK_LEN],
    rand: &[u8; MCELIECE_348864_SEED_LEN],
) -> (McEliece348864Ciphertext, SharedSecret) {
    let mut pos = sample_fixed_weight_positions(rand);

    // Build bit-packed error vector `e` in constant time without secret-indexed writes.
    let mut e_words = [0u64; ROW_WORDS];
    for &p in &pos {
        let p_usize = usize::from(p);
        let target_word = p_usize >> 6;
        let bit_val = 1u64 << (p_usize & 63);
        for (w_idx, word) in e_words.iter_mut().enumerate() {
            let mask = ct_eq_mask_usize(w_idx, target_word);
            *word |= bit_val & mask;
        }
    }

    // Serialize `e` to 436 bytes (54 full u64 words + low 4 bytes of word 54).
    let mut e_bytes = [0u8; E_BYTES];
    if let Some((full_bytes, tail_bytes)) = e_bytes.split_at_mut_checked((ROW_WORDS - 1) * 8) {
        for (dst, &w) in full_bytes.chunks_exact_mut(8).zip(e_words.iter()) {
            dst.copy_from_slice(&w.to_le_bytes());
        }
        if let Some(&last_word) = e_words.get(ROW_WORDS - 1) {
            let last_le = last_word.to_le_bytes();
            if let Some(low4) = last_le.get(..4) {
                tail_bytes.copy_from_slice(low4);
            }
        }
    }

    // Compute syndrome C = [I_768 | T] * e (96 bytes).
    let e_tail_full = e_words
        .get(LEFT_WORDS..(LEFT_WORDS + T_FULL_WORDS))
        .unwrap_or(&[]);
    let e_tail_last = e_words
        .get(LEFT_WORDS + T_FULL_WORDS)
        .copied()
        .unwrap_or(0)
        & 0xffff_ffff;

    let mut ct = [0u8; MCELIECE_348864_CT_LEN];
    for (r, pk_row) in pk.chunks_exact(PK_ROW_BYTES).enumerate() {
        let mut acc = 0u64;
        if let Some((head, tail)) = pk_row.split_at_checked(T_FULL_WORDS * 8) {
            for (chunk, &ew) in head.chunks_exact(8).zip(e_tail_full.iter()) {
                let bytes: [u8; 8] = chunk.try_into().unwrap_or([0u8; 8]);
                acc ^= u64::from_le_bytes(bytes) & ew;
            }
            let tail_arr: [u8; 4] = tail.try_into().unwrap_or([0u8; 4]);
            acc ^= u64::from(u32::from_le_bytes(tail_arr)) & e_tail_last;
        }
        let t_bit = (acc.count_ones() & 1).to_le_bytes()[0];
        let e0_word = e_words.get(r >> 6).copied().unwrap_or(0);
        let e0_bit = ((e0_word >> (r & 63)) & 1).to_le_bytes()[0];
        let c_bit = e0_bit ^ t_bit;
        if let Some(slot) = ct.get_mut(r >> 3) {
            *slot |= c_bit << (r & 7);
        }
    }

    // K = SHAKE256(0x01 || e_bytes (436 B) || C (96 B)) (32 bytes).
    let mut kdf = Shake256::new();
    kdf.update(&[0x01u8]);
    kdf.update(&e_bytes);
    kdf.update(&ct);
    let mut ss = [0u8; 32];
    kdf.finalize_xof().read(&mut ss);

    zeroize_u16s(&mut pos);
    zeroize_u64s(&mut e_words);
    zeroize_bytes(&mut e_bytes);

    (McEliece348864Ciphertext(ct), SharedSecret::from_bytes(ss))
}

fn decapsulate_inner(
    sk: &McEliece348864SecretKey,
    ct: &McEliece348864Ciphertext,
    skip_validation: bool,
) -> SharedSecret {
    let s_secret = sk.bytes.get(..SK_S_LEN).unwrap_or(&[]);
    let g_bytes = sk.bytes.get(SK_G_OFFSET..SK_ALPHA_OFFSET).unwrap_or(&[]);
    let alpha_bytes = sk.bytes.get(SK_ALPHA_OFFSET..).unwrap_or(&[]);

    let mut g = [0u16; MCELIECE_348864_T];
    for (dst, chunk) in g.iter_mut().zip(g_bytes.chunks_exact(2)) {
        let pair: [u8; 2] = chunk.try_into().unwrap_or([0u8; 2]);
        *dst = u16::from_le_bytes(pair) & GF_MASK;
    }

    // 1. Compute double-length Goppa syndrome S_i = sum_{j=0}^{767} v_j * alpha_j^i / g(alpha_j)^2
    //    for i = 0..128, where v = (C || 0^2720).
    let mut synd = [0u16; 2 * MCELIECE_348864_T];
    for (j, chunk) in alpha_bytes.chunks_exact(2).take(MT).enumerate() {
        let pair: [u8; 2] = chunk.try_into().unwrap_or([0u8; 2]);
        let alpha_j = u16::from_le_bytes(pair) & GF_MASK;
        let v_byte = ct.0.get(j >> 3).copied().unwrap_or(0);
        let v_bit = (v_byte >> (j & 7)) & 1;
        let v_mask = ct_nz_mask_u16(u16::from(v_bit));

        let g_val = eval_goppa(&g, alpha_j);
        let mut cur = gf_inv(gf_sq(g_val)) & v_mask;
        for slot in &mut synd {
            *slot ^= cur;
            cur = gf_mul(cur, alpha_j);
        }
    }

    // 2. Recover degree-<=64 error locator polynomial sigma(x) via Berlekamp-Massey.
    let mut sigma = berlekamp_massey(&synd);

    // 3. Chien search over all 3488 support points + simultaneous exact syndrome re-check
    //    delta_i = sum_{j=0}^{3487} (e'_j ^ v_j) * alpha_j^i / g(alpha_j) for i = 0..64.
    //    Since H_pub = A * H_g with invertible A, H_g * (e' + v) == 0 iff [I_768 | T] * e' == C.
    let mut e_bytes = [0u8; E_BYTES];
    let mut weight = 0usize;
    let mut delta = [0u16; MCELIECE_348864_T];

    for (j, chunk) in alpha_bytes
        .chunks_exact(2)
        .take(MCELIECE_348864_N)
        .enumerate()
    {
        let pair: [u8; 2] = chunk.try_into().unwrap_or([0u8; 2]);
        let alpha_j = u16::from_le_bytes(pair) & GF_MASK;

        let sigma_val = eval_sigma(&sigma, alpha_j);
        let is_root_u16 = ct_zero_mask_u16(sigma_val) & 1;
        let is_root_u8 = is_root_u16.to_le_bytes()[0];
        if let Some(dst) = e_bytes.get_mut(j >> 3) {
            *dst |= is_root_u8 << (j & 7);
        }
        weight += usize::from(is_root_u16);

        let v_bit = if j < MT {
            let v_byte = ct.0.get(j >> 3).copied().unwrap_or(0);
            (v_byte >> (j & 7)) & 1
        } else {
            0
        };
        let diff_bit = is_root_u16 ^ u16::from(v_bit);
        let diff_mask = ct_nz_mask_u16(diff_bit);

        let g_val = eval_goppa(&g, alpha_j);
        let mut cur = gf_inv(g_val) & diff_mask;
        for slot in &mut delta {
            *slot ^= cur;
            cur = gf_mul(cur, alpha_j);
        }
    }

    // 4. Verify weight(e') == 64 AND H_g * (e' + v) == 0 in constant time.
    let mut delta_or = 0u16;
    for &d in &delta {
        delta_or |= d;
    }
    let syndrome_ok = ct_zero_mask_u16(delta_or);
    let weight_ok = ct_zero_mask_u16(usize_low_u16(weight ^ MCELIECE_348864_T));
    let valid_mask_u16 = if skip_validation {
        0xffff
    } else {
        core::hint::black_box(weight_ok & syndrome_ok)
    };
    let valid_mask_u8 = core::hint::black_box(valid_mask_u16.to_le_bytes()[0]); // 0xFF or 0x00
    let prefix = valid_mask_u8 & 1; // 0x01 if valid else 0x00

    // 5. Constant-time implicit rejection: always absorb 1 + 436 + 96 = 533 bytes into SHAKE256.
    //    When valid:  SHAKE256(0x01 || e' (436 B) || C (96 B))
    //    When failed: SHAKE256(0x00 || s (32 B) || 0^404 || C (96 B))
    let mut payload = [0u8; E_BYTES];
    for (idx, (dst, &eb)) in payload.iter_mut().zip(e_bytes.iter()).enumerate() {
        let sb = if idx < SK_S_LEN {
            s_secret.get(idx).copied().unwrap_or(0)
        } else {
            0
        };
        *dst = (eb & valid_mask_u8) | (sb & !valid_mask_u8);
    }

    let mut kdf = Shake256::new();
    kdf.update(&[prefix]);
    kdf.update(&payload);
    kdf.update(&ct.0);
    let mut ss = [0u8; 32];
    kdf.finalize_xof().read(&mut ss);

    zeroize_u16s(&mut g);
    zeroize_u16s(&mut synd);
    zeroize_u16s(&mut sigma);
    zeroize_u16s(&mut delta);
    zeroize_bytes(&mut e_bytes);
    zeroize_bytes(&mut payload);

    SharedSecret::from_bytes(ss)
}

/// Decapsulate ciphertext `ct` under secret key `sk` with constant-time implicit rejection.
#[must_use]
pub fn decapsulate(sk: &McEliece348864SecretKey, ct: &McEliece348864Ciphertext) -> SharedSecret {
    decapsulate_inner(sk, ct, false)
}

#[cfg(test)]
mod tests {
    use std::boxed::Box;
    use std::format;
    use std::vec;

    use super::{
        E_BYTES, GF_MASK, KeygenScratch, MCELIECE_348864_CT_LEN, MCELIECE_348864_PK_LEN,
        MCELIECE_348864_SK_LEN, MCELIECE_348864_T, McEliece348864Ciphertext,
        McEliece348864SecretKey, McElieceError, SK_S_LEN, decapsulate, decapsulate_inner,
        encapsulate, eval_goppa, ext_mul, gen_irreducible_goppa, gf_inv, gf_mul, gf_sq,
        keygen_into,
    };
    use crate::sha3::Shake256;

    fn alloc_pk() -> Box<[u8; MCELIECE_348864_PK_LEN]> {
        let slice = vec![0u8; MCELIECE_348864_PK_LEN].into_boxed_slice();
        slice.try_into().expect("exact pk length")
    }

    fn expected_reject_secret(
        sk: &McEliece348864SecretKey,
        ct: &McEliece348864Ciphertext,
    ) -> [u8; 32] {
        let mut payload = [0u8; E_BYTES];
        payload[..SK_S_LEN].copy_from_slice(&sk.as_bytes()[..SK_S_LEN]);
        let mut kdf = Shake256::new();
        kdf.update(&[0x00u8]);
        kdf.update(&payload);
        kdf.update(ct.as_bytes());
        let mut out = [0u8; 32];
        kdf.finalize_xof().read(&mut out);
        out
    }

    #[test]
    fn gf4096_arithmetic() {
        // Reduction mod z^12 + z^3 + 1:
        // z^11 * z = z^12 == z^3 + 1 == 0x0009.
        assert_eq!(gf_mul(1 << 11, 1 << 1), 0x0009);
        // z^11 * z^11 = z^22 = z^10 * (z^3 + 1) = z^13 + z^10 = z^10 + z^4 + z.
        assert_eq!(gf_mul(1 << 11, 1 << 11), (1 << 10) ^ (1 << 4) ^ (1 << 1));
        assert_eq!(gf_sq(1 << 11), (1 << 10) ^ (1 << 4) ^ (1 << 1));

        // Zero inverse is defined as 0; every nonzero element satisfies a * a^-1 == 1.
        assert_eq!(gf_inv(0), 0);
        for a in 0u16..4096 {
            assert_eq!(gf_sq(a), gf_mul(a, a), "gf_sq mismatch at {a}");
            if a != 0 {
                let inv = gf_inv(a);
                assert_ne!(inv, 0, "zero inverse for nonzero {a}");
                assert_eq!(gf_mul(a, inv), 1, "a * inv(a) != 1 at {a}");
            }
        }

        // Commutativity and distributivity across sample triples.
        let samples = [0u16, 1, 2, 3, 7, 0x0123, 0x07ab, 0x0fed, 0x0fff];
        for &a in &samples {
            for &b in &samples {
                assert_eq!(gf_mul(a, b), gf_mul(b, a));
                for &c in &samples {
                    assert_eq!(gf_mul(a, b ^ c), gf_mul(a, b) ^ gf_mul(a, c));
                }
            }
        }
    }

    #[test]
    fn goppa_irr_poly_has_no_field_roots() {
        let mut poly_mat = [[0u16; MCELIECE_348864_T + 1]; MCELIECE_348864_T];
        let mut g = [0u16; MCELIECE_348864_T];

        for seed_byte in 1u8..=4 {
            let mut xof = Shake256::new();
            xof.update(b"test-goppa-irr");
            xof.update(&[seed_byte; 32]);
            let mut reader = xof.finalize_xof();

            let mut beta_bytes = [0u8; MCELIECE_348864_T * 2];
            reader.read(&mut beta_bytes);
            let mut beta = [0u16; MCELIECE_348864_T];
            for (dst, chunk) in beta.iter_mut().zip(beta_bytes.chunks_exact(2)) {
                let pair: [u8; 2] = chunk.try_into().expect("2-byte chunk");
                *dst = u16::from_le_bytes(pair) & GF_MASK;
            }

            assert!(
                gen_irreducible_goppa(&beta, &mut g, &mut poly_mat),
                "minimal polynomial generation failed for seed {seed_byte}"
            );

            // An irreducible degree-64 polynomial over GF(2^12) has zero roots in GF(2^12).
            for a in 0u16..4096 {
                assert_ne!(
                    eval_goppa(&g, a),
                    0,
                    "generated Goppa polynomial has root {a} for seed {seed_byte}"
                );
            }

            // Also verify g(beta) == 0 inside the extension field GF(2^12)[y] / (y^64 + y^3 + y + z).
            let mut acc = [0u16; MCELIECE_348864_T];
            let mut pow = [0u16; MCELIECE_348864_T];
            pow[0] = 1;
            for &coeff in &g {
                for (a_slot, &p_val) in acc.iter_mut().zip(pow.iter()) {
                    *a_slot ^= gf_mul(coeff, p_val);
                }
                pow = ext_mul(&pow, &beta);
            }
            // Add monic leading term beta^64.
            for (a_slot, &p_val) in acc.iter_mut().zip(pow.iter()) {
                *a_slot ^= p_val;
            }
            assert_eq!(acc, [0u16; MCELIECE_348864_T], "g(beta) != 0 in extension field");
        }
    }

    #[test]
    fn mceliece348864_kem_roundtrip() {
        let mut scratch = Box::<KeygenScratch>::default();
        let mut pk = alloc_pk();
        let mut sk = McEliece348864SecretKey::zeroed();
        let seed = [0x42u8; 32];

        keygen_into(&seed, &mut pk, &mut sk, &mut scratch).expect("keygen succeeds");
        assert!(pk.iter().any(|&b| b != 0), "public key should be nonzero");
        assert_eq!(format!("{sk:?}"), "McEliece348864SecretKey([REDACTED])");

        // Secret key serialization round-trip and length error checks.
        let sk_rt = McEliece348864SecretKey::from_bytes(sk.as_bytes()).expect("valid sk bytes");
        assert_eq!(
            McEliece348864SecretKey::from_bytes(&[0u8; 16]).err(),
            Some(McElieceError::InvalidLength { expected: MCELIECE_348864_SK_LEN, got: 16 })
        );
        assert_eq!(
            McEliece348864Ciphertext::from_bytes(&[0u8; 10]).err(),
            Some(McElieceError::InvalidLength { expected: MCELIECE_348864_CT_LEN, got: 10 })
        );

        // Multiple encapsulations with distinct randomness must all recover exact shared secrets.
        let (ct1, ss_enc1) = encapsulate(&pk, &[0x11u8; 32]);
        let (ct2, ss_enc2) = encapsulate(&pk, &[0x22u8; 32]);
        assert_ne!(ct1, ct2);
        assert_ne!(ss_enc1, ss_enc2);

        let ct1_rt = McEliece348864Ciphertext::from_bytes(ct1.as_bytes()).expect("valid ct bytes");
        let ss_dec1 = decapsulate(&sk_rt, &ct1_rt);
        let ss_dec2 = decapsulate(&sk_rt, &ct2);
        assert_eq!(ss_enc1, ss_dec1);
        assert_eq!(ss_enc2, ss_dec2);
    }

    #[test]
    fn mceliece348864_corrupted_ciphertext_implicit_rejection() {
        let mut scratch = Box::<KeygenScratch>::default();
        let mut pk = alloc_pk();
        let mut sk = McEliece348864SecretKey::zeroed();
        keygen_into(&[0x7au8; 32], &mut pk, &mut sk, &mut scratch).expect("keygen succeeds");

        let (ct, ss_enc) = encapsulate(&pk, &[0x99u8; 32]);
        assert_eq!(decapsulate(&sk, &ct), ss_enc);

        // Flip 1 bit in the 96-byte ciphertext -> deterministic implicit rejection != ss_enc.
        let mut bad_bytes_a = *ct.as_bytes();
        bad_bytes_a[0] ^= 0x01;
        let bad_ct_a = McEliece348864Ciphertext::from_bytes(&bad_bytes_a).expect("valid ct len");
        let ss_rej_a1 = decapsulate(&sk, &bad_ct_a);
        let ss_rej_a2 = decapsulate(&sk, &bad_ct_a);
        assert_ne!(ss_rej_a1, ss_enc);
        assert_eq!(ss_rej_a1, ss_rej_a2, "implicit rejection must be deterministic");
        assert_eq!(ss_rej_a1.as_bytes(), &expected_reject_secret(&sk, &bad_ct_a));

        // Flipping a different bit must yield a distinct deterministic rejection secret.
        let mut bad_bytes_b = *ct.as_bytes();
        bad_bytes_b[MCELIECE_348864_CT_LEN - 1] ^= 0x80;
        let bad_ct_b = McEliece348864Ciphertext::from_bytes(&bad_bytes_b).expect("valid ct len");
        let ss_rej_b = decapsulate(&sk, &bad_ct_b);
        assert_ne!(ss_rej_b, ss_enc);
        assert_ne!(ss_rej_b, ss_rej_a1);
        assert_eq!(ss_rej_b.as_bytes(), &expected_reject_secret(&sk, &bad_ct_b));
    }

    #[test]
    fn mceliece348864_planted_bug_control() {
        let mut scratch = Box::<KeygenScratch>::default();
        let mut pk = alloc_pk();
        let mut sk = McEliece348864SecretKey::zeroed();
        keygen_into(&[0xc3u8; 32], &mut pk, &mut sk, &mut scratch).expect("keygen succeeds");

        let (ct, _ss_enc) = encapsulate(&pk, &[0x5du8; 32]);
        let mut bad_bytes = *ct.as_bytes();
        bad_bytes[17] ^= 0x04;
        let bad_ct = McEliece348864Ciphertext::from_bytes(&bad_bytes).expect("valid ct len");

        let expected_rej = expected_reject_secret(&sk, &bad_ct);
        let honest = decapsulate(&sk, &bad_ct);
        assert_eq!(honest.as_bytes(), &expected_rej);

        // Planted bug: skipping weight-64 and syndrome verification fails to trigger implicit
        // rejection on corrupted ciphertexts (and on the all-zero weight-0 ciphertext).
        let planted_corrupt = decapsulate_inner(&sk, &bad_ct, true);
        assert_ne!(
            planted_corrupt.as_bytes(),
            &expected_rej,
            "planted bug skipping validation must be caught on corrupted ciphertext"
        );

        let zero_ct =
            McEliece348864Ciphertext::from_bytes(&[0u8; MCELIECE_348864_CT_LEN]).expect("zero ct");
        let zero_expected_rej = expected_reject_secret(&sk, &zero_ct);
        assert_eq!(decapsulate(&sk, &zero_ct).as_bytes(), &zero_expected_rej);
        let planted_zero = decapsulate_inner(&sk, &zero_ct, true);
        assert_ne!(
            planted_zero.as_bytes(),
            &zero_expected_rej,
            "planted bug skipping weight-64 check must be caught on zero ciphertext"
        );
    }
}
