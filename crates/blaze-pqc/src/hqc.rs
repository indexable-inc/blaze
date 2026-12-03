//! HQC-128 (Hamming Quasi-Cyclic) code-based post-quantum key encapsulation mechanism.
//!
//! Pure `#![no_std]`, zero `unsafe`, zero heap allocation, zero integer narrowing casts, and zero
//! panicking slice indexing. Provides an independent error-correcting-code hardness assumption
//! (quasi-cyclic syndrome decoding over $\mathbb{F}_2[X] / (X^{17669} - 1)$) alongside lattice
//! (ML-KEM) and hash-based (SLH-DSA) primitives.
//!
//! # Side-Channel Resistance
//!
//! Every secret-touching primitive is strictly constant-time with zero secret-dependent branches,
//! zero secret-dependent memory accesses (no secret-indexed lookup tables or scatter/gather), and
//! zero secret-dependent shift amounts:
//! - $\mathbb{F}_{2^8}$ multiplication and Fermat inversion (`a^254`) are bit-by-bit with
//!   `core::hint::black_box`-guarded masks (no log/exp tables).
//! - Polynomial multiplication (`h * y`, `u * y`, `h * r2`, `s * r2`) uses a 15-stage oblivious
//!   public-distance cyclic rotation (`2^0..2^14`) with masked conditional moves, and sparse-to-dense
//!   expansion scans all 277 words obliviously.
//! - Duplicated `RM(1, 7)` FHT argmax scans all 128 bins with masked updates.
//! - Reed-Solomon `[46, 16, 31]` syndrome, Berlekamp-Massey, Chien search, and Forney evaluation
//!   run fixed iteration counts with masked updates (never early-exiting on zero syndrome or zero
//!   discrepancy).
//! - FO decapsulation compares `(u, v) == (u', v')` and selects between `K` and `K_rej` in constant
//!   time, and zeroizes all temporary secret buffers.
//!
//! # Parameters (NIST HQC-128, Category 1)
//!
//! - Binary cyclic ring $\mathcal{R} = \mathbb{F}_2[X] / (X^n - 1)$ with $n = 17669$
//!   (`VEC_N_SIZE_BYTES = 2209`, `VEC_N_SIZE_64 = 277`, top 5 bits active in byte 2208 / word 276).
//! - Fixed weights: $\omega = 66$ (secret `x`, `y`), $\omega_r = 75$ (ephemeral `r1`, `r2`),
//!   $\omega_e = 75$ (error `e`).
//! - Concatenated error-correcting code `[17664, 128]` (padded to $n = 17669$ with 5 zero bits):
//!   - Outer code: shortened systematic Reed-Solomon `[46, 16, 31]` over $\mathbb{F}_{2^8}$
//!     ($x^8 + x^4 + x^3 + x^2 + 1$, $\alpha = 2$), correcting up to $\delta = 15$ byte errors.
//!   - Inner code: 3× duplicated first-order Reed-Muller `RM(1, 7)` `[384, 8, 192]`.
//!
//! # Wire Layouts
//!
//! - `Hqc128PublicKey` (`2249` bytes): `pk_seed (40) || s (2209)`
//! - `Hqc128SecretKey` (`2305` bytes): `sk_seed (40) || sigma (16) || pk (2249)`
//! - `Hqc128Ciphertext` (`4434` bytes): `u (2209) || v (2209) || salt (16)`
//! - Keygen seed (`96` bytes): `sk_seed (40) || pk_seed (40) || sigma (16)`
//! - Encaps seed (`32` bytes): `m (16) || salt (16)`

use core::fmt;
use core::hint::black_box;

use crate::ml_kem::SharedSecret;
use crate::sha3::{Sha3_256, Shake256, XofReader, sha3_256};
use crate::{ct_eq, ct_eq_mask, zeroize_bytes};

// ---------------------------------------------------------------------------
// Public constants
// ---------------------------------------------------------------------------

/// HQC-128 public key length in bytes (`pk_seed (40) || s (2209)`).
pub const HQC128_PK_LEN: usize = 2249;

/// HQC-128 secret key length in bytes (`sk_seed (40) || sigma (16) || pk (2249)`).
pub const HQC128_SK_LEN: usize = 2305;

/// HQC-128 ciphertext length in bytes (`u (2209) || v (2209) || salt (16)`).
pub const HQC128_CT_LEN: usize = 4434;

/// HQC-128 explicit keygen seed length in bytes (`sk_seed (40) || pk_seed (40) || sigma (16)`).
pub const HQC128_KEYGEN_SEED_LEN: usize = 96;

/// HQC-128 explicit encapsulation seed length in bytes (`m (16) || salt (16)`).
pub const HQC128_ENCAPS_SEED_LEN: usize = 32;

// ---------------------------------------------------------------------------
// Internal HQC-128 parameters
// ---------------------------------------------------------------------------

const PARAM_N: usize = 17669;
const PARAM_N_U16: u16 = 17669;
const VEC_N_SIZE_BYTES: usize = 2209;
const VEC_N_SIZE_64: usize = 277;

/// Active bits in the top word (`17669 % 64 = 5`) and top byte (`17669 % 8 = 5`).
const TOP_WORD_MASK: u64 = (1u64 << 5) - 1;
const TOP_BYTE_MASK: u8 = (1u8 << 5) - 1;

const PARAM_K: usize = 16;
const PARAM_N1: usize = 46;
const PARAM_DELTA: usize = 15;
const PARAM_DELTA_U8: u8 = 15;

const PARAM_OMEGA: usize = 66;
const PARAM_OMEGA_R: usize = 75;
const PARAM_OMEGA_E: usize = 75;

const SEED_SIZE: usize = 40;
const SIGMA_SIZE: usize = 16;
const SALT_SIZE: usize = 16;

/// Primitive polynomial $x^8 + x^4 + x^3 + x^2 + 1$ (`0x11d`) low 8 bits.
const GF_REDUCE: u8 = 0x1d;
/// Primitive element $\alpha = 2 \in \mathbb{F}_{2^8}$.
const GF_ALPHA: u8 = 0x02;
/// Multiplicative inverse $\alpha^{-1} = \alpha^{254} \in \mathbb{F}_{2^8}$.
const ALPHA_INV: u8 = gf_pow_const(GF_ALPHA, 254);

const DS_H: &[u8] = b"blaze-hqc128-h\0";
const DS_XY: &[u8] = b"blaze-hqc128-xy\0";
const DS_THETA: &[u8] = b"blaze-hqc128-theta\0";
const DS_KEY: &[u8] = b"blaze-hqc128-K\0";
const DS_REJ: &[u8] = b"blaze-hqc128-rej\0";

// ---------------------------------------------------------------------------
// Error type
// ---------------------------------------------------------------------------

/// Error returned when decoding or validating HQC-128 keys or ciphertexts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HqcError {
    /// Byte slice length did not match the algorithm's fixed wire length.
    InvalidLength { expected: usize, got: usize },
    /// Public key (or embedded public key inside a secret key) had non-zero top padding bits.
    InvalidPublicKey,
    /// Ciphertext polynomial `u` or `v` had non-zero top padding bits.
    InvalidCiphertext,
}

impl fmt::Display for HqcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HqcError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::hqc: invalid byte length (expected {expected}, got {got})"
            ),
            HqcError::InvalidPublicKey => {
                f.write_str("blaze-pqc::hqc: public key has non-canonical top padding bits")
            }
            HqcError::InvalidCiphertext => {
                f.write_str("blaze-pqc::hqc: ciphertext has non-canonical top padding bits")
            }
        }
    }
}

impl core::error::Error for HqcError {}

// ---------------------------------------------------------------------------
// Strictly constant-time mask, selection, slice, and zeroization helpers
// ---------------------------------------------------------------------------

/// Returns `0xff` if `x != 0`, else `0x00`, without branching.
#[inline]
fn ct_nonzero_u8(x: u8) -> u8 {
    let x = black_box(x);
    let is_zero = (u16::from(x).wrapping_sub(1) >> 8).to_le_bytes()[0];
    black_box(!is_zero)
}

/// Returns `0xff` if `x == 0`, else `0x00`, without branching.
#[inline]
fn ct_zero_u8(x: u8) -> u8 {
    black_box(!ct_nonzero_u8(x))
}

/// Returns `0xff` if `a <= b`, else `0x00`, without branching.
#[inline]
fn ct_le_u8(a: u8, b: u8) -> u8 {
    let diff = black_box(u16::from(b).wrapping_sub(u16::from(a)));
    let borrow = (diff >> 15).to_le_bytes()[0];
    black_box(borrow.wrapping_sub(1))
}

/// Constant-time byte selection: `when_true` when `mask == 0xff`, `when_false` when `mask == 0x00`.
#[inline]
fn ct_select_u8(mask: u8, when_true: u8, when_false: u8) -> u8 {
    let m = black_box(mask);
    (when_true & m) | (when_false & !m)
}

/// Constant-time `u16` selection: `when_true` when `mask == 0xffff`, `when_false` when `0x0000`.
#[inline]
fn ct_select_u16(mask: u16, when_true: u16, when_false: u16) -> u16 {
    let m = black_box(mask);
    (when_true & m) | (when_false & !m)
}

/// Returns `0xffff_ffff_ffff_ffff` if `(bit & 1) == 1`, else `0`, with an optimization barrier.
#[inline]
fn ct_mask_from_lsb64(bit: u64) -> u64 {
    black_box(0u64.wrapping_sub(black_box(bit) & 1))
}

/// Returns `0xffff` if `a == b`, else `0x0000`, without branching.
#[inline]
fn ct_eq_u16_mask16(a: u16, b: u16) -> u16 {
    let diff = black_box(u32::from(a ^ b));
    let eq_bit = (diff.wrapping_sub(1) >> 31).to_le_bytes()[0];
    black_box(0u16.wrapping_sub(u16::from(eq_bit)))
}

/// Returns `0xffff_ffff_ffff_ffff` if `a == b`, else `0`, without branching.
#[inline]
fn ct_eq_u16_mask64(a: u16, b: u16) -> u64 {
    let diff = black_box(u32::from(a ^ b));
    let eq_bit = u64::from(diff.wrapping_sub(1) >> 31);
    black_box(0u64.wrapping_sub(eq_bit))
}

/// Returns `0xffff_ffff_ffff_ffff` if `a < b`, else `0`, without branching.
#[inline]
fn ct_lt_u16_mask64(a: u16, b: u16) -> u64 {
    let diff = black_box(u32::from(a).wrapping_sub(u32::from(b)));
    let lt_bit = u64::from(diff >> 31);
    black_box(0u64.wrapping_sub(lt_bit))
}

/// Constant-time `1u64 << (bit & 63)` using only compile-time-constant shift distances (zero
/// secret-dependent shift amounts, zero lookup tables).
#[inline]
fn ct_bit64(bit: u8) -> u64 {
    let b = black_box(bit);
    let mut x = 1u64;
    let m0 = ct_mask_from_lsb64(u64::from(b));
    x = ((x << 1) & m0) | (x & !m0);
    let m1 = ct_mask_from_lsb64(u64::from(b >> 1));
    x = ((x << 2) & m1) | (x & !m1);
    let m2 = ct_mask_from_lsb64(u64::from(b >> 2));
    x = ((x << 4) & m2) | (x & !m2);
    let m3 = ct_mask_from_lsb64(u64::from(b >> 3));
    x = ((x << 8) & m3) | (x & !m3);
    let m4 = ct_mask_from_lsb64(u64::from(b >> 4));
    x = ((x << 16) & m4) | (x & !m4);
    let m5 = ct_mask_from_lsb64(u64::from(b >> 5));
    x = ((x << 32) & m5) | (x & !m5);
    x
}

#[inline]
fn read_array<const N: usize>(src: &[u8], offset: usize) -> [u8; N] {
    let mut out = [0u8; N];
    if let Some(slice) = src.get(offset..offset + N) {
        out.copy_from_slice(slice);
    }
    out
}

#[inline]
fn write_slice(dst: &mut [u8], offset: usize, src: &[u8]) {
    if let Some(slot) = dst.get_mut(offset..offset + src.len()) {
        slot.copy_from_slice(src);
    }
}

#[inline]
fn zeroize_i16(words: &mut [i16]) {
    for w in words.iter_mut() {
        *w = 0;
    }
    black_box(words);
}

#[inline]
fn zeroize_u16(words: &mut [u16]) {
    for w in words.iter_mut() {
        *w = 0;
    }
    black_box(words);
}

#[inline]
fn zeroize_u64(words: &mut [u64]) {
    for w in words.iter_mut() {
        *w = 0;
    }
    black_box(words);
}

// ---------------------------------------------------------------------------
// Finite field GF(2^8) with primitive polynomial x^8 + x^4 + x^3 + x^2 + 1
// ---------------------------------------------------------------------------

/// Compile-time multiplication in $\mathbb{F}_{2^8}$ used only for public constants (`RS_GEN`,
/// `ALPHA_INV`).
const fn gf_mul_const(mut a: u8, mut b: u8) -> u8 {
    let mut acc = 0u8;
    let mut i = 0u8;
    while i < 8 {
        let b_mask = 0u8.wrapping_sub(b & 1);
        acc ^= a & b_mask;
        let hi_mask = 0u8.wrapping_sub(a >> 7);
        a = (a << 1) ^ (GF_REDUCE & hi_mask);
        b >>= 1;
        i += 1;
    }
    acc
}

/// Compile-time exponentiation in $\mathbb{F}_{2^8}$ used only for public constants.
const fn gf_pow_const(mut base: u8, mut exp: u8) -> u8 {
    let mut res = 1u8;
    let mut i = 0u8;
    while i < 8 {
        let mask = 0u8.wrapping_sub(exp & 1);
        let prod = gf_mul_const(res, base);
        res = (prod & mask) | (res & !mask);
        base = gf_mul_const(base, base);
        exp >>= 1;
        i += 1;
    }
    res
}

/// Strictly constant-time bit-by-bit multiplication in $\mathbb{F}_{2^8}$ (zero lookup tables,
/// `black_box`-guarded bit masks).
#[inline]
fn gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut acc = 0u8;
    for _ in 0..8u8 {
        let b_mask = black_box(0u8.wrapping_sub(b & 1));
        acc ^= a & b_mask;
        let hi_mask = black_box(0u8.wrapping_sub(a >> 7));
        a = (a << 1) ^ (GF_REDUCE & hi_mask);
        b >>= 1;
    }
    acc
}

/// Strictly constant-time squaring in $\mathbb{F}_{2^8}$.
#[inline]
fn gf_sq(a: u8) -> u8 {
    gf_mul(a, a)
}

/// Strictly constant-time Fermat multiplicative inverse in $\mathbb{F}_{2^8}$ (`a^254`, with
/// `gf_inv(0) = 0`), zero lookup tables.
#[inline]
fn gf_inv(a: u8) -> u8 {
    let a2 = gf_sq(a);
    let a4 = gf_sq(a2);
    let a8 = gf_sq(a4);
    let a16 = gf_sq(a8);
    let a32 = gf_sq(a16);
    let a64 = gf_sq(a32);
    let a128 = gf_sq(a64);
    let p1 = gf_mul(a2, a4); // a^6
    let p2 = gf_mul(a8, a16); // a^24
    let p3 = gf_mul(a32, a64); // a^96
    let p4 = gf_mul(p1, p2); // a^30
    let p5 = gf_mul(p3, a128); // a^224
    gf_mul(p4, p5) // a^254
}

// ---------------------------------------------------------------------------
// Outer code: shortened systematic Reed-Solomon [n1 = 46, k = 16, d = 31]
// ---------------------------------------------------------------------------

/// Generator polynomial $g(X) = \prod_{i=1}^{30} (X + \alpha^i)$ over $\mathbb{F}_{2^8}$,
/// stored low-degree first with `RS_GEN[30] == 1`.
const RS_GEN: [u8; 2 * PARAM_DELTA + 1] = compute_rs_generator();

const fn compute_rs_generator() -> [u8; 2 * PARAM_DELTA + 1] {
    let mut g = [0u8; 2 * PARAM_DELTA + 1];
    g[0] = 1;
    let mut root = 1u8;
    let mut deg = 0usize;
    while deg < 2 * PARAM_DELTA {
        root = gf_mul_const(root, GF_ALPHA);
        let mut j = deg + 1;
        while j > 0 {
            g[j] = g[j - 1] ^ gf_mul_const(g[j], root);
            j -= 1;
        }
        g[0] = gf_mul_const(g[0], root);
        deg += 1;
    }
    g
}

/// Systematic constant-time RS `[46, 16, 31]` encoder: returns `parity[0..30] || msg[0..16]`.
fn rs_encode(msg: &[u8; PARAM_K]) -> [u8; PARAM_N1] {
    let mut rem = [0u8; 2 * PARAM_DELTA];
    let g0 = RS_GEN.first().copied().unwrap_or(0);
    for &m_byte in msg.iter().rev() {
        let top = rem.get(2 * PARAM_DELTA - 1).copied().unwrap_or(0);
        let feedback = m_byte ^ top;
        let mut j = 2 * PARAM_DELTA - 1;
        while j > 0 {
            let prev = rem.get(j - 1).copied().unwrap_or(0);
            let g_j = RS_GEN.get(j).copied().unwrap_or(0);
            if let Some(slot) = rem.get_mut(j) {
                *slot = prev ^ gf_mul(feedback, g_j);
            }
            j -= 1;
        }
        if let Some(slot) = rem.get_mut(0) {
            *slot = gf_mul(feedback, g0);
        }
    }
    let mut cw = [0u8; PARAM_N1];
    write_slice(&mut cw, 0, &rem);
    write_slice(&mut cw, 2 * PARAM_DELTA, msg);
    zeroize_bytes(&mut rem);
    cw
}

/// Compute the 30 syndromes $S_j = y(\alpha^j)$ for $j = 1, \dots, 30$ (fixed iteration count).
fn rs_syndromes(received: &[u8; PARAM_N1]) -> [u8; 2 * PARAM_DELTA] {
    let mut syndromes = [0u8; 2 * PARAM_DELTA];
    let mut alpha_j = 1u8;
    for slot in syndromes.iter_mut() {
        alpha_j = gf_mul(alpha_j, GF_ALPHA);
        let mut acc = 0u8;
        for &coeff in received.iter().rev() {
            acc = gf_mul(acc, alpha_j) ^ coeff;
        }
        *slot = acc;
    }
    syndromes
}

/// Strictly constant-time RS `[46, 16, 31]` decoder (fixed-iteration syndromes -> Berlekamp-Massey
/// -> $\Omega(X)$ -> Chien search -> Forney evaluation), correcting up to $\delta = 15$ byte
/// errors with zero early exits, zero secret-dependent branches, and zero secret-indexed tables.
fn rs_decode(received: &[u8; PARAM_N1]) -> [u8; PARAM_K] {
    const BM_LEN: usize = 2 * PARAM_DELTA + 1;

    let mut syndromes = rs_syndromes(received);

    // Fixed 30-step Berlekamp-Massey finding sigma(X) = 1 + sigma_1 X + ... + sigma_L X^L.
    let mut sigma = [0u8; BM_LEN];
    if let Some(slot) = sigma.get_mut(0) {
        *slot = 1;
    }
    let mut b_poly = [0u8; BM_LEN];
    if let Some(slot) = b_poly.get_mut(1) {
        *slot = 1;
    }
    let mut l = 0u8;
    let mut b_val = 1u8;

    for r in 0..2 * PARAM_DELTA {
        let mut d = 0u8;
        for i in 0..=r {
            let sig_i = sigma.get(i).copied().unwrap_or(0);
            let syn = syndromes.get(r - i).copied().unwrap_or(0);
            d ^= gf_mul(sig_i, syn);
        }

        let r_u8 = u8::try_from(r).unwrap_or(0);
        let d_nz = ct_nonzero_u8(d);
        let update_b = black_box(d_nz & ct_le_u8(2 * l, r_u8));
        let scale = gf_mul(d, gf_inv(b_val));
        let mut old_sigma = sigma;

        for (s_slot, &b_i) in sigma.iter_mut().zip(b_poly.iter()) {
            *s_slot ^= gf_mul(scale, b_i);
        }

        let new_l = (r_u8 + 1).wrapping_sub(l);
        l = ct_select_u8(update_b, new_l, l);
        b_val = ct_select_u8(update_b, d, b_val);

        let mut next_b = [0u8; BM_LEN];
        for i in 1..BM_LEN {
            let from_old = old_sigma.get(i - 1).copied().unwrap_or(0);
            let from_cur = b_poly.get(i - 1).copied().unwrap_or(0);
            if let Some(slot) = next_b.get_mut(i) {
                *slot = ct_select_u8(update_b, from_old, from_cur);
            }
        }
        b_poly = next_b;
        zeroize_bytes(&mut old_sigma);
    }

    // Error evaluator polynomial Omega(X) = sigma(X) * S(X) mod X^delta (deg < delta = 15).
    let mut omega = [0u8; PARAM_DELTA];
    for (k, slot) in omega.iter_mut().enumerate() {
        let mut acc = 0u8;
        for i in 0..=k {
            let sig_i = sigma.get(i).copied().unwrap_or(0);
            let syn = syndromes.get(k - i).copied().unwrap_or(0);
            acc ^= gf_mul(sig_i, syn);
        }
        *slot = acc;
    }

    // Fixed 46-position Chien search + Forney error evaluation.
    // Because g(X) starts at alpha^1, the error value at root x_inv = alpha^(-p) is
    // e_p = Omega(x_inv) / sigma'(x_inv).
    let valid_degree = ct_le_u8(l, PARAM_DELTA_U8);
    let sigma_0 = sigma.first().copied().unwrap_or(1);
    let mut corrected = *received;
    let mut x_inv = 1u8;

    for slot in corrected.iter_mut() {
        let mut sigma_val = sigma_0;
        let mut sigma_prime = 0u8;
        let mut x_pow = 1u8;
        for i in 1..=PARAM_DELTA {
            let c = sigma.get(i).copied().unwrap_or(0);
            if (i & 1) == 1 {
                sigma_prime ^= gf_mul(c, x_pow);
            }
            x_pow = gf_mul(x_pow, x_inv);
            sigma_val ^= gf_mul(c, x_pow);
        }

        let mut omega_val = 0u8;
        for &c in omega.iter().rev() {
            omega_val = gf_mul(omega_val, x_inv) ^ c;
        }

        let is_root = black_box(ct_zero_u8(sigma_val) & valid_degree);
        let err_mag = gf_mul(omega_val, gf_inv(sigma_prime));
        *slot ^= err_mag & is_root;

        x_inv = gf_mul(x_inv, ALPHA_INV);
    }

    let msg = read_array::<PARAM_K>(&corrected, 2 * PARAM_DELTA);

    zeroize_bytes(&mut syndromes);
    zeroize_bytes(&mut sigma);
    zeroize_bytes(&mut b_poly);
    zeroize_bytes(&mut omega);
    zeroize_bytes(&mut corrected);

    msg
}

// ---------------------------------------------------------------------------
// Inner code: 3x duplicated first-order Reed-Muller RM(1, 7) [384, 8, 192]
// ---------------------------------------------------------------------------

#[inline]
fn bit_mask64(byte: u8, bit: u32) -> u64 {
    ct_mask_from_lsb64(u64::from(byte >> bit))
}

/// Encode 1 byte into a 128-bit `RM(1, 7)` codeword `[w0, w1]` in strictly constant time.
///
/// Bit `x` (`0..128`) equals `m_7 ^ popcount((m & 0x7f) & x) mod 2`.
#[inline]
fn rm_encode_128(m: u8) -> [u64; 2] {
    let mut w0 = bit_mask64(m, 7);
    w0 ^= bit_mask64(m, 0) & 0xaaaa_aaaa_aaaa_aaaa;
    w0 ^= bit_mask64(m, 1) & 0xcccc_cccc_cccc_cccc;
    w0 ^= bit_mask64(m, 2) & 0xf0f0_f0f0_f0f0_f0f0;
    w0 ^= bit_mask64(m, 3) & 0xff00_ff00_ff00_ff00;
    w0 ^= bit_mask64(m, 4) & 0xffff_0000_ffff_0000;
    w0 ^= bit_mask64(m, 5) & 0xffff_ffff_0000_0000;
    let w1 = w0 ^ bit_mask64(m, 6);
    [w0, w1]
}

/// 7-stage in-place Walsh-Hadamard transform over 128 signed integers (data-independent schedule).
fn hadamard_transform(f: &mut [i16; 128]) {
    let mut step = 1usize;
    while step < 128 {
        let mut i = 0usize;
        while i < 128 {
            let mut j = 0usize;
            while j < step {
                let a = f.get(i + j).copied().unwrap_or(0);
                let b = f.get(i + j + step).copied().unwrap_or(0);
                if let Some(slot) = f.get_mut(i + j) {
                    *slot = a + b;
                }
                if let Some(slot) = f.get_mut(i + j + step) {
                    *slot = a - b;
                }
                j += 1;
            }
            i += step * 2;
        }
        step *= 2;
    }
}

/// Soft-decision strictly constant-time decoder for 3× duplicated `RM(1, 7)` (`[384, 8, 192]`).
/// Fixed 128-step peak scan with `black_box`-guarded masks (zero branches on secret data).
fn rm_decode_384(c0: [u64; 2], c1: [u64; 2], c2: [u64; 2]) -> u8 {
    let mut f = [0i16; 128];
    for half in 0..2usize {
        let w0 = c0.get(half).copied().unwrap_or(0);
        let w1 = c1.get(half).copied().unwrap_or(0);
        let w2 = c2.get(half).copied().unwrap_or(0);
        let base = half * 64;
        for bit in 0..64u32 {
            let b0 = ((w0 >> bit) & 1).to_le_bytes()[0];
            let b1 = ((w1 >> bit) & 1).to_le_bytes()[0];
            let b2 = ((w2 >> bit) & 1).to_le_bytes()[0];
            let count = i16::from(b0 + b1 + b2);
            // Exact soft bipolar sum: (-1)^b0 + (-1)^b1 + (-1)^b2 = 3 - 2*(b0 + b1 + b2).
            let idx = base + usize::try_from(bit).unwrap_or(0);
            if let Some(slot) = f.get_mut(idx) {
                *slot = 3 - 2 * count;
            }
        }
    }

    hadamard_transform(&mut f);

    let mut best_abs = 0u16;
    let mut best_idx = 0u8;
    let mut best_neg = 0u8;

    for (i, &val) in f.iter().enumerate() {
        let bytes = val.to_le_bytes();
        let raw = u16::from_le_bytes(bytes);
        let is_neg = bytes[1] >> 7;
        let sign_mask = black_box(0u16.wrapping_sub(u16::from(is_neg)));
        let abs_val = (raw ^ sign_mask).wrapping_sub(sign_mask);

        // gt_bit = 1 iff abs_val > best_abs (both in 0..=384).
        let gt_bit = (black_box(best_abs.wrapping_sub(abs_val)) >> 15).to_le_bytes()[0];
        let mask8 = black_box(0u8.wrapping_sub(gt_bit));
        let mask16 = black_box(0u16.wrapping_sub(u16::from(gt_bit)));
        let idx_u8 = u8::try_from(i).unwrap_or(0);

        best_abs = ct_select_u16(mask16, abs_val, best_abs);
        best_idx = ct_select_u8(mask8, idx_u8, best_idx);
        best_neg = ct_select_u8(mask8, is_neg, best_neg);
    }

    zeroize_i16(&mut f);
    (best_neg << 7) | (best_idx & 0x7f)
}

// ---------------------------------------------------------------------------
// Concatenated RS + duplicated RM(1, 7) codec over R
// ---------------------------------------------------------------------------

/// Encode a 16-byte message into a polynomial in $\mathcal{R}$ (`276` active `u64` words = 17664
/// codeword bits, plus 5 trailing zero bits in word 276).
fn code_encode(msg: &[u8; PARAM_K]) -> Poly {
    let mut rs_cw = rs_encode(msg);
    let mut words = [0u64; VEC_N_SIZE_64];
    for (i, &byte) in rs_cw.iter().enumerate() {
        let [w0, w1] = rm_encode_128(byte);
        let base = i * 6;
        if let Some(chunk) = words.get_mut(base..base + 6) {
            chunk.copy_from_slice(&[w0, w1, w0, w1, w0, w1]);
        }
    }
    zeroize_bytes(&mut rs_cw);
    Poly(words)
}

/// Decode a noisy polynomial in $\mathcal{R}$ back to a 16-byte message.
fn code_decode(noisy: &Poly) -> [u8; PARAM_K] {
    let mut rs_rx = [0u8; PARAM_N1];
    for (i, dst) in rs_rx.iter_mut().enumerate() {
        let base = i * 6;
        let c0 = [
            noisy.0.get(base).copied().unwrap_or(0),
            noisy.0.get(base + 1).copied().unwrap_or(0),
        ];
        let c1 = [
            noisy.0.get(base + 2).copied().unwrap_or(0),
            noisy.0.get(base + 3).copied().unwrap_or(0),
        ];
        let c2 = [
            noisy.0.get(base + 4).copied().unwrap_or(0),
            noisy.0.get(base + 5).copied().unwrap_or(0),
        ];
        *dst = rm_decode_384(c0, c1, c2);
    }
    let msg = rs_decode(&rs_rx);
    zeroize_bytes(&mut rs_rx);
    msg
}

// ---------------------------------------------------------------------------
// Binary cyclic ring R = F_2[X] / (X^17669 - 1)
// ---------------------------------------------------------------------------

/// Dense element of $\mathcal{R} = \mathbb{F}_2[X] / (X^{17669} - 1)$ stored as 277 `u64` words.
/// Invariant: `self.0[276] & !TOP_WORD_MASK == 0`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
struct Poly([u64; VEC_N_SIZE_64]);

impl Poly {
    fn xor_assign(&mut self, rhs: &Self) {
        for (a, &b) in self.0.iter_mut().zip(rhs.0.iter()) {
            *a ^= b;
        }
        if let Some(top) = self.0.get_mut(VEC_N_SIZE_64 - 1) {
            *top &= TOP_WORD_MASK;
        }
    }

    fn zeroize(&mut self) {
        zeroize_u64(&mut self.0);
    }
}

#[inline]
fn poly_cmov(dst: &mut Poly, src: &Poly, mask: u64) {
    let m = black_box(mask);
    let keep = !m;
    for (d, &s) in dst.0.iter_mut().zip(src.0.iter()) {
        *d = (s & m) | (*d & keep);
    }
}

fn poly_to_bytes(p: &Poly) -> [u8; VEC_N_SIZE_BYTES] {
    let mut out = [0u8; VEC_N_SIZE_BYTES];
    for (word, chunk) in p.0.iter().take(VEC_N_SIZE_64 - 1).zip(out.chunks_exact_mut(8)) {
        chunk.copy_from_slice(&word.to_le_bytes());
    }
    if let (Some(&top), Some(last)) = (
        p.0.get(VEC_N_SIZE_64 - 1),
        out.get_mut(VEC_N_SIZE_BYTES - 1),
    ) {
        *last = top.to_le_bytes()[0] & TOP_BYTE_MASK;
    }
    out
}

fn poly_from_bytes(bytes: &[u8; VEC_N_SIZE_BYTES]) -> Poly {
    let mut words = [0u64; VEC_N_SIZE_64];
    for (slot, chunk) in words.iter_mut().take(VEC_N_SIZE_64 - 1).zip(bytes.chunks_exact(8)) {
        let arr: [u8; 8] = chunk.try_into().unwrap_or([0u8; 8]);
        *slot = u64::from_le_bytes(arr);
    }
    if let (Some(&last), Some(top)) = (
        bytes.get(VEC_N_SIZE_BYTES - 1),
        words.get_mut(VEC_N_SIZE_64 - 1),
    ) {
        *top = u64::from(last & TOP_BYTE_MASK);
    }
    Poly(words)
}

/// Strictly constant-time oblivious conversion from secret sparse bit positions to a dense `Poly`.
/// Scans all 277 words for every position with zero secret-dependent memory accesses or shifts.
fn poly_from_sparse(positions: &[u16]) -> Poly {
    let mut words = [0u64; VEC_N_SIZE_64];
    for &pos in positions {
        let target_word = pos >> 6;
        let bit_val = ct_bit64(pos.to_le_bytes()[0] & 63);
        let in_range = ct_lt_u16_mask64(pos, PARAM_N_U16);
        let masked_bit = bit_val & in_range;
        for (w_idx, slot) in words.iter_mut().enumerate() {
            let w_u16 = u16::try_from(w_idx).unwrap_or(0);
            let eq_mask = ct_eq_u16_mask64(target_word, w_u16);
            *slot ^= masked_bit & eq_mask;
        }
    }
    if let Some(top) = words.get_mut(VEC_N_SIZE_64 - 1) {
        *top &= TOP_WORD_MASK;
    }
    Poly(words)
}

/// Cyclic left rotation by a public bit distance `shift` in `1..=32` mod `(X^17669 - 1)`.
fn poly_rot_bits_public(src: &Poly, shift: u32) -> Poly {
    let inv_shift = 64 - shift;
    let mut out = [0u64; VEC_N_SIZE_64];
    let mut prev = 0u64;
    for (dst, &w) in out.iter_mut().zip(src.0.iter()) {
        *dst = (w << shift) | (prev >> inv_shift);
        prev = w;
    }
    // Top word (index 276) had 5 valid bits; after shifting by <= 32, overflow bits past 17669
    // sit in bits 5..(5 + shift) of out[276] and wrap cleanly into the zeroed low bits of out[0].
    let mut wrap = 0u64;
    if let Some(top) = out.get_mut(VEC_N_SIZE_64 - 1) {
        wrap = *top >> 5;
        *top &= TOP_WORD_MASK;
    }
    if let Some(first) = out.get_mut(0) {
        *first ^= wrap;
    }
    Poly(out)
}

/// Cyclic left rotation by a public word distance `word_shift * 64` bits mod `(X^17669 - 1)`.
fn poly_rot_words_public(src: &Poly, word_shift: usize) -> Poly {
    const RED_WORD: usize = PARAM_N / 64; // 276
    const RED_SHIFT: u32 = 5; // 17669 % 64
    const RED_INV_SHIFT: u32 = 64 - RED_SHIFT; // 59

    let read = |idx: usize| -> u64 {
        if idx >= word_shift {
            src.0.get(idx - word_shift).copied().unwrap_or(0)
        } else {
            0
        }
    };

    let mut out = [0u64; VEC_N_SIZE_64];
    for (i, dst) in out.iter_mut().enumerate() {
        let low = read(i);
        let hi_lo = read(i + RED_WORD) >> RED_SHIFT;
        let hi_hi = read(i + RED_WORD + 1) << RED_INV_SHIFT;
        *dst = low ^ hi_lo ^ hi_hi;
    }
    if let Some(top) = out.get_mut(VEC_N_SIZE_64 - 1) {
        *top &= TOP_WORD_MASK;
    }
    Poly(out)
}

/// Strictly constant-time oblivious multiplication of a dense polynomial by a secret sparse
/// polynomial in $\mathbb{F}_2[X] / (X^{17669} - 1)$.
///
/// Decomposes each 15-bit position $p \in [0, 17669)$ into its binary bits $p_0, \dots, p_{14}$
/// and applies 15 public-distance cyclic rotations ($2^0, 2^1, \dots, 2^{14}$ bits) selected via
/// `black_box`-guarded conditional moves. Zero secret-dependent memory accesses, zero
/// secret-dependent shift amounts, and zero secret-dependent branches.
fn poly_mul_sparse_ct(dense: &Poly, sparse: &[u16]) -> Poly {
    const BIT_SHIFTS: [u32; 6] = [1, 2, 4, 8, 16, 32];
    const WORD_SHIFTS: [usize; 9] = [1, 2, 4, 8, 16, 32, 64, 128, 256];

    let mut acc = [0u64; VEC_N_SIZE_64];

    for &pos in sparse {
        let in_range = ct_lt_u16_mask64(pos, PARAM_N_U16);
        let mut cur = *dense;

        // Bits 0..6: public bit-level cyclic rotations by 1, 2, 4, 8, 16, 32 bits.
        for (bit_k, &shift) in BIT_SHIFTS.iter().enumerate() {
            let bit = u64::from((pos >> u32::try_from(bit_k).unwrap_or(0)) & 1);
            let mask = ct_mask_from_lsb64(bit);
            let mut rotated = poly_rot_bits_public(&cur, shift);
            poly_cmov(&mut cur, &rotated, mask);
            rotated.zeroize();
        }

        // Bits 6..15: public word-level cyclic rotations by 64, 128, ..., 16384 bits.
        for (word_k, &w_shift) in WORD_SHIFTS.iter().enumerate() {
            let bit = u64::from((pos >> (6 + u32::try_from(word_k).unwrap_or(0))) & 1);
            let mask = ct_mask_from_lsb64(bit);
            let mut rotated = poly_rot_words_public(&cur, w_shift);
            poly_cmov(&mut cur, &rotated, mask);
            rotated.zeroize();
        }

        for (dst, &src) in acc.iter_mut().zip(cur.0.iter()) {
            *dst ^= src & in_range;
        }
        cur.zeroize();
    }

    if let Some(top) = acc.get_mut(VEC_N_SIZE_64 - 1) {
        *top &= TOP_WORD_MASK;
    }
    Poly(acc)
}

// ---------------------------------------------------------------------------
// Sampling (SHAKE256 dense & constant-time Fisher-Yates fixed-weight)
// ---------------------------------------------------------------------------

/// Expand dense public polynomial $h \in \mathcal{R}$ from `pk_seed`.
fn expand_h(pk_seed: &[u8; SEED_SIZE]) -> Poly {
    let mut xof = Shake256::new();
    xof.update(DS_H);
    xof.update(pk_seed);
    let mut reader = xof.finalize_xof();
    let mut bytes = [0u8; VEC_N_SIZE_BYTES];
    reader.read(&mut bytes);
    if let Some(last) = bytes.get_mut(VEC_N_SIZE_BYTES - 1) {
        *last &= TOP_BYTE_MASK;
    }
    poly_from_bytes(&bytes)
}

/// Strictly constant-time backwards Fisher-Yates (Floyd / NIST HQC `SampleFixedWeight2`): samples
/// `W` strictly distinct bit positions uniformly from `0..17669` with zero secret branches.
fn sample_fixed_weight<const W: usize>(reader: &mut XofReader) -> [u16; W] {
    let mut support = [0u16; W];
    let mut raw = [0u8; 8];
    let mut idx = W;

    while idx > 0 {
        idx -= 1;
        let idx_u16 = u16::try_from(idx).unwrap_or(0);
        reader.read(&mut raw);
        let r64 = u64::from_le_bytes(raw);
        let bound = PARAM_N_U16 - idx_u16;
        // High 64 bits of (r64 * bound): in 0..bound with < 2^-49 statistical distance.
        let prod = u128::from(r64) * u128::from(bound);
        let prod_bytes = prod.to_le_bytes();
        let delta = u16::from_le_bytes([prod_bytes[8], prod_bytes[9]]);
        let cand = idx_u16 + delta;

        // Constant-time duplicate check against support[idx + 1 .. W].
        let mut found = 0u16;
        let mut j = idx + 1;
        while j < W {
            let existing = support.get(j).copied().unwrap_or(0);
            found |= ct_eq_u16_mask16(cand, existing);
            j += 1;
        }

        let chosen = ct_select_u16(found, idx_u16, cand);
        if let Some(slot) = support.get_mut(idx) {
            *slot = chosen;
        }
    }

    zeroize_bytes(&mut raw);
    support
}

/// Expand secret sparse polynomials `(x, y)` of weight `66` each from `sk_seed`.
fn expand_xy(sk_seed: &[u8; SEED_SIZE]) -> ([u16; PARAM_OMEGA], [u16; PARAM_OMEGA]) {
    let mut xof = Shake256::new();
    xof.update(DS_XY);
    xof.update(sk_seed);
    let mut reader = xof.finalize_xof();
    let x = sample_fixed_weight::<PARAM_OMEGA>(&mut reader);
    let y = sample_fixed_weight::<PARAM_OMEGA>(&mut reader);
    (x, y)
}

// ---------------------------------------------------------------------------
// Core PKE & FO-KEM operations
// ---------------------------------------------------------------------------

fn hash_shared_secret(
    domain: &[u8],
    secret_input: &[u8; PARAM_K],
    u_bytes: &[u8; VEC_N_SIZE_BYTES],
    v_bytes: &[u8; VEC_N_SIZE_BYTES],
    salt: &[u8; SALT_SIZE],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(domain);
    h.update(secret_input);
    h.update(u_bytes);
    h.update(v_bytes);
    h.update(salt);
    h.finalize()
}

/// Deterministic HQC-128 PKE encryption driven by `theta = SHAKE256(DS_THETA || m || H(pk) || salt)`.
fn pke_encrypt(
    pk_bytes: &[u8; HQC128_PK_LEN],
    h: &Poly,
    s: &Poly,
    m: &[u8; PARAM_K],
    salt: &[u8; SALT_SIZE],
) -> ([u8; VEC_N_SIZE_BYTES], [u8; VEC_N_SIZE_BYTES]) {
    let pk_hash = sha3_256(pk_bytes);
    let mut xof = Shake256::new();
    xof.update(DS_THETA);
    xof.update(m);
    xof.update(&pk_hash);
    xof.update(salt);
    let mut reader = xof.finalize_xof();

    let mut r1 = sample_fixed_weight::<PARAM_OMEGA_R>(&mut reader);
    let mut r2 = sample_fixed_weight::<PARAM_OMEGA_R>(&mut reader);
    let mut e = sample_fixed_weight::<PARAM_OMEGA_E>(&mut reader);

    // u = r1 + h * r2
    let mut u = poly_mul_sparse_ct(h, &r2);
    let mut r1_dense = poly_from_sparse(&r1);
    u.xor_assign(&r1_dense);

    // v = encode(m) + s * r2 + e
    let mut v = code_encode(m);
    let mut sr2 = poly_mul_sparse_ct(s, &r2);
    let mut e_dense = poly_from_sparse(&e);
    v.xor_assign(&sr2);
    v.xor_assign(&e_dense);

    let u_bytes = poly_to_bytes(&u);
    let v_bytes = poly_to_bytes(&v);

    zeroize_u16(&mut r1);
    zeroize_u16(&mut r2);
    zeroize_u16(&mut e);
    r1_dense.zeroize();
    sr2.zeroize();
    e_dense.zeroize();
    u.zeroize();
    v.zeroize();

    (u_bytes, v_bytes)
}

fn hqc128_decaps(
    sk_bytes: &[u8; HQC128_SK_LEN],
    ct_bytes: &[u8; HQC128_CT_LEN],
    skip_fo_check: bool,
) -> SharedSecret {
    let mut sk_seed = read_array::<SEED_SIZE>(sk_bytes, 0);
    let mut sigma = read_array::<SIGMA_SIZE>(sk_bytes, SEED_SIZE);
    let pk_bytes = read_array::<HQC128_PK_LEN>(sk_bytes, SEED_SIZE + SIGMA_SIZE);
    let pk_seed = read_array::<SEED_SIZE>(&pk_bytes, 0);
    let s_bytes = read_array::<VEC_N_SIZE_BYTES>(&pk_bytes, SEED_SIZE);

    let u_bytes = read_array::<VEC_N_SIZE_BYTES>(ct_bytes, 0);
    let v_bytes = read_array::<VEC_N_SIZE_BYTES>(ct_bytes, VEC_N_SIZE_BYTES);
    let salt = read_array::<SALT_SIZE>(ct_bytes, 2 * VEC_N_SIZE_BYTES);

    let (mut x, mut y) = expand_xy(&sk_seed);
    let h = expand_h(&pk_seed);
    let s = poly_from_bytes(&s_bytes);
    let u = poly_from_bytes(&u_bytes);
    let v = poly_from_bytes(&v_bytes);

    // Decrypt: m' = decode(v - u * y) using strictly constant-time polynomial multiplication.
    let mut noisy = poly_mul_sparse_ct(&u, &y);
    noisy.xor_assign(&v);
    let mut m_prime = code_decode(&noisy);

    // Re-encrypt (u', v') and compare in constant time.
    let (mut u_prime_bytes, mut v_prime_bytes) = pke_encrypt(&pk_bytes, &h, &s, &m_prime, &salt);
    let valid_mask = if skip_fo_check {
        0xff
    } else {
        black_box(ct_eq_mask(&u_bytes, &u_prime_bytes) & ct_eq_mask(&v_bytes, &v_prime_bytes))
    };

    // Derive both honest and implicit-rejection keys unconditionally, then select in constant time.
    let mut k_ok = hash_shared_secret(DS_KEY, &m_prime, &u_bytes, &v_bytes, &salt);
    let mut k_rej = hash_shared_secret(DS_REJ, &sigma, &u_bytes, &v_bytes, &salt);
    let mut out = [0u8; 32];
    for ((dst, &ok), &rej) in out.iter_mut().zip(k_ok.iter()).zip(k_rej.iter()) {
        *dst = ct_select_u8(valid_mask, ok, rej);
    }

    zeroize_bytes(&mut sk_seed);
    zeroize_bytes(&mut sigma);
    zeroize_u16(&mut x);
    zeroize_u16(&mut y);
    noisy.zeroize();
    zeroize_bytes(&mut m_prime);
    zeroize_bytes(&mut u_prime_bytes);
    zeroize_bytes(&mut v_prime_bytes);
    zeroize_bytes(&mut k_ok);
    zeroize_bytes(&mut k_rej);

    let ss = SharedSecret::from_bytes(out);
    zeroize_bytes(&mut out);
    ss
}

fn validate_poly_top_byte(last_byte: u8) -> bool {
    (last_byte & !TOP_BYTE_MASK) == 0
}

// ---------------------------------------------------------------------------
// Public API types
// ---------------------------------------------------------------------------

/// Validated HQC-128 public key (`2249` bytes: `pk_seed (40) || s (2209)`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Hqc128PublicKey {
    bytes: [u8; HQC128_PK_LEN],
}

impl Hqc128PublicKey {
    /// Decode and validate a 2249-byte HQC-128 public key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HqcError> {
        if bytes.len() != HQC128_PK_LEN {
            return Err(HqcError::InvalidLength {
                expected: HQC128_PK_LEN,
                got: bytes.len(),
            });
        }
        let top_byte = bytes.get(HQC128_PK_LEN - 1).copied().unwrap_or(0xff);
        if !validate_poly_top_byte(top_byte) {
            return Err(HqcError::InvalidPublicKey);
        }
        let mut arr = [0u8; HQC128_PK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 2249-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; HQC128_PK_LEN] {
        &self.bytes
    }

    /// Encapsulate a fresh 32-byte shared secret using explicit 32-byte randomness
    /// `rand = m (16) || salt (16)`.
    #[must_use]
    pub fn encapsulate(
        &self,
        rand: &[u8; HQC128_ENCAPS_SEED_LEN],
    ) -> (Hqc128Ciphertext, SharedSecret) {
        let mut m = read_array::<PARAM_K>(rand, 0);
        let salt = read_array::<SALT_SIZE>(rand, PARAM_K);

        let pk_seed = read_array::<SEED_SIZE>(&self.bytes, 0);
        let s_bytes = read_array::<VEC_N_SIZE_BYTES>(&self.bytes, SEED_SIZE);
        let h = expand_h(&pk_seed);
        let s = poly_from_bytes(&s_bytes);

        let (u_bytes, v_bytes) = pke_encrypt(&self.bytes, &h, &s, &m, &salt);
        let mut key_bytes = hash_shared_secret(DS_KEY, &m, &u_bytes, &v_bytes, &salt);

        let mut ct_bytes = [0u8; HQC128_CT_LEN];
        write_slice(&mut ct_bytes, 0, &u_bytes);
        write_slice(&mut ct_bytes, VEC_N_SIZE_BYTES, &v_bytes);
        write_slice(&mut ct_bytes, 2 * VEC_N_SIZE_BYTES, &salt);

        let ss = SharedSecret::from_bytes(key_bytes);
        zeroize_bytes(&mut m);
        zeroize_bytes(&mut key_bytes);
        (Hqc128Ciphertext { bytes: ct_bytes }, ss)
    }
}

/// Validated HQC-128 secret key (`2305` bytes: `sk_seed (40) || sigma (16) || pk (2249)`).
///
/// Redacts itself in `Debug`, compares in constant time, and zeroizes its backing bytes on `Drop`.
pub struct Hqc128SecretKey {
    bytes: [u8; HQC128_SK_LEN],
}

impl Hqc128SecretKey {
    /// Decode and validate a 2305-byte HQC-128 secret key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HqcError> {
        if bytes.len() != HQC128_SK_LEN {
            return Err(HqcError::InvalidLength {
                expected: HQC128_SK_LEN,
                got: bytes.len(),
            });
        }
        let pk_top_byte = bytes.get(HQC128_SK_LEN - 1).copied().unwrap_or(0xff);
        if !validate_poly_top_byte(pk_top_byte) {
            return Err(HqcError::InvalidPublicKey);
        }
        let mut arr = [0u8; HQC128_SK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 2305-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; HQC128_SK_LEN] {
        &self.bytes
    }

    /// Decapsulate `ct` in strictly constant time with Fujisaki-Okamoto implicit rejection.
    #[must_use]
    pub fn decapsulate(&self, ct: &Hqc128Ciphertext) -> SharedSecret {
        hqc128_decaps(&self.bytes, &ct.bytes, false)
    }
}

impl fmt::Debug for Hqc128SecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Hqc128SecretKey([REDACTED])")
    }
}

impl PartialEq for Hqc128SecretKey {
    fn eq(&self, other: &Self) -> bool {
        ct_eq(&self.bytes, &other.bytes)
    }
}

impl Eq for Hqc128SecretKey {}

impl Drop for Hqc128SecretKey {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

/// Validated HQC-128 ciphertext (`4434` bytes: `u (2209) || v (2209) || salt (16)`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Hqc128Ciphertext {
    bytes: [u8; HQC128_CT_LEN],
}

impl Hqc128Ciphertext {
    /// Decode and validate a 4434-byte HQC-128 ciphertext.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HqcError> {
        if bytes.len() != HQC128_CT_LEN {
            return Err(HqcError::InvalidLength {
                expected: HQC128_CT_LEN,
                got: bytes.len(),
            });
        }
        let u_top = bytes.get(VEC_N_SIZE_BYTES - 1).copied().unwrap_or(0xff);
        let v_top = bytes.get(2 * VEC_N_SIZE_BYTES - 1).copied().unwrap_or(0xff);
        if !validate_poly_top_byte(u_top) || !validate_poly_top_byte(v_top) {
            return Err(HqcError::InvalidCiphertext);
        }
        let mut arr = [0u8; HQC128_CT_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 4434-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; HQC128_CT_LEN] {
        &self.bytes
    }
}

/// HQC-128 key pair (`Hqc128PublicKey` + zeroizing `Hqc128SecretKey`).
pub struct Hqc128KeyPair {
    pk: Hqc128PublicKey,
    sk: Hqc128SecretKey,
}

impl Hqc128KeyPair {
    /// Deterministically generate an HQC-128 key pair from explicit 96-byte seed
    /// `sk_seed (40) || pk_seed (40) || sigma (16)`.
    #[must_use]
    pub fn generate(seed: &[u8; HQC128_KEYGEN_SEED_LEN]) -> Self {
        let mut sk_seed = read_array::<SEED_SIZE>(seed, 0);
        let pk_seed = read_array::<SEED_SIZE>(seed, SEED_SIZE);
        let mut sigma = read_array::<SIGMA_SIZE>(seed, 2 * SEED_SIZE);

        let h = expand_h(&pk_seed);
        let (mut x, mut y) = expand_xy(&sk_seed);

        // s = x + h * y in F_2[X] / (X^17669 - 1)
        let mut s = poly_mul_sparse_ct(&h, &y);
        let mut x_dense = poly_from_sparse(&x);
        s.xor_assign(&x_dense);
        let s_bytes = poly_to_bytes(&s);

        let mut pk_bytes = [0u8; HQC128_PK_LEN];
        write_slice(&mut pk_bytes, 0, &pk_seed);
        write_slice(&mut pk_bytes, SEED_SIZE, &s_bytes);

        let mut sk_bytes = [0u8; HQC128_SK_LEN];
        write_slice(&mut sk_bytes, 0, &sk_seed);
        write_slice(&mut sk_bytes, SEED_SIZE, &sigma);
        write_slice(&mut sk_bytes, SEED_SIZE + SIGMA_SIZE, &pk_bytes);

        zeroize_bytes(&mut sk_seed);
        zeroize_bytes(&mut sigma);
        zeroize_u16(&mut x);
        zeroize_u16(&mut y);
        x_dense.zeroize();

        Self {
            pk: Hqc128PublicKey { bytes: pk_bytes },
            sk: Hqc128SecretKey { bytes: sk_bytes },
        }
    }

    /// Borrow the public key.
    #[inline]
    #[must_use]
    pub const fn public_key(&self) -> &Hqc128PublicKey {
        &self.pk
    }

    /// Borrow the secret key.
    #[inline]
    #[must_use]
    pub const fn secret_key(&self) -> &Hqc128SecretKey {
        &self.sk
    }
}

impl fmt::Debug for Hqc128KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Hqc128KeyPair")
            .field("pk", &self.pk)
            .field("sk", &"[REDACTED]")
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha3::shake256;

    #[test]
    fn gf256_arithmetic() {
        // Inverse of 0 is 0; every nonzero element has an exact multiplicative inverse.
        assert_eq!(gf_inv(0), 0);
        for a in 1u8..=255u8 {
            let inv = gf_inv(a);
            assert_ne!(inv, 0, "inverse of {a} must be nonzero");
            assert_eq!(gf_mul(a, inv), 1, "a * inv(a) != 1 for a={a}");
            assert_eq!(gf_mul(inv, a), 1, "inv(a) * a != 1 for a={a}");
            assert_eq!(gf_pow_const(a, 254), inv, "a^254 != inv(a) for a={a}");
        }

        // Commutativity, associativity, and distributivity over representative triples.
        let samples = [0u8, 1, 2, 3, 7, 0x1d, 0x57, 0x80, 0xab, 0xfe, 0xff];
        for &a in &samples {
            for &b in &samples {
                assert_eq!(gf_mul(a, b), gf_mul(b, a));
                assert_eq!(gf_mul(a, b), gf_mul_const(a, b));
                for &c in &samples {
                    assert_eq!(gf_mul(gf_mul(a, b), c), gf_mul(a, gf_mul(b, c)));
                    assert_eq!(gf_mul(a, b ^ c), gf_mul(a, b) ^ gf_mul(a, c));
                }
            }
        }

        // Primitive element alpha = 2 must have exact multiplicative order 255 and visit all 255
        // nonzero field elements.
        let mut seen = [false; 256];
        let mut cur = 1u8;
        for exp in 1u8..=254u8 {
            cur = gf_mul(cur, GF_ALPHA);
            assert_ne!(cur, 1, "alpha^{exp} prematurely hit 1");
            assert_eq!(cur, gf_pow_const(GF_ALPHA, exp));
            let idx = usize::from(cur);
            assert!(!seen[idx], "duplicate power at exp={exp}");
            seen[idx] = true;
        }
        cur = gf_mul(cur, GF_ALPHA);
        assert_eq!(cur, 1, "alpha^255 must equal 1");
        assert_eq!(gf_pow_const(GF_ALPHA, 255), 1);
        seen[1] = true;
        assert!(!seen[0]);
        for (elem, &was_seen) in seen.iter().enumerate().skip(1) {
            assert!(was_seen, "element {elem} not generated by alpha");
        }
    }

    #[test]
    fn reed_muller_roundtrip_and_noise() {
        // Verify RM(1, 7) codeword minimum weight is 64 (and 128 for 0x80).
        assert_eq!(rm_encode_128(0), [0, 0]);
        for byte in 1u8..=255u8 {
            let [w0, w1] = rm_encode_128(byte);
            let wt = w0.count_ones() + w1.count_ones();
            if byte == 0x80 {
                assert_eq!(wt, 128);
            } else {
                assert_eq!(wt, 64, "unexpected RM(1,7) weight for byte {byte:#04x}");
            }
        }

        // Roundtrip all 256 byte values cleanly and with 90 bit flips out of 384 (<= 95 radius).
        for byte in 0u8..=255u8 {
            let cw = rm_encode_128(byte);
            assert_eq!(rm_decode_384(cw, cw, cw), byte);

            let mut copies = [cw, cw, cw];
            // Pick 90 distinct bit positions in 0..384 using a coprime stride (gcd(13, 384) = 1).
            let start = usize::from(byte) * 7;
            for step in 0..90usize {
                let pos = (start + step * 13) % 384;
                let copy_idx = pos / 128;
                let in_copy = pos % 128;
                let word_idx = in_copy / 64;
                let bit_idx = u32::try_from(in_copy % 64).unwrap_or(0);
                copies[copy_idx][word_idx] ^= 1u64 << bit_idx;
            }
            assert_eq!(
                rm_decode_384(copies[0], copies[1], copies[2]),
                byte,
                "RM(1,7) failed to correct 90 bit flips for byte {byte:#04x}"
            );
        }
    }

    #[test]
    fn reed_solomon_corrects_15_byte_errors() {
        // Verify RS generator polynomial has degree 30 and vanishes at alpha^1..alpha^30.
        assert_eq!(RS_GEN[2 * PARAM_DELTA], 1);
        for j in 1u8..=30u8 {
            let root = gf_pow_const(GF_ALPHA, j);
            let mut eval = 0u8;
            for &c in RS_GEN.iter().rev() {
                eval = gf_mul(eval, root) ^ c;
            }
            assert_eq!(eval, 0, "RS_GEN(alpha^{j}) != 0");
        }

        // Test 24 pseudorandom messages with 0 and 15 byte errors across diverse patterns.
        for trial in 0u8..24u8 {
            let mut stream = [0u8; 160];
            shake256(&[b'R', b'S', trial], &mut stream);
            let msg = read_array::<PARAM_K>(&stream, 0);
            let cw = rs_encode(&msg);

            // Clean codeword has all-zero syndromes and decodes identically.
            assert_eq!(rs_syndromes(&cw), [0u8; 2 * PARAM_DELTA]);
            assert_eq!(rs_decode(&cw), msg);

            // Test boundary patterns and pseudorandom 15-error patterns.
            let mut positions = [0usize; PARAM_DELTA];
            match trial {
                // First 15 parity bytes (includes index 0).
                0 => {
                    for (i, slot) in positions.iter_mut().enumerate() {
                        *slot = i;
                    }
                }
                // Last 15 message bytes (includes index 45).
                1 => {
                    for (i, slot) in positions.iter_mut().enumerate() {
                        *slot = PARAM_N1 - PARAM_DELTA + i;
                    }
                }
                // Straddling parity/message boundary (indices 23..38).
                2 => {
                    for (i, slot) in positions.iter_mut().enumerate() {
                        *slot = 23 + i;
                    }
                }
                // Pseudorandom 15 distinct positions in 0..46.
                _ => {
                    let mut used = [false; PARAM_N1];
                    let mut picked = 0usize;
                    let mut cursor = 16usize;
                    while picked < PARAM_DELTA {
                        let p = usize::from(stream[cursor % stream.len()]) % PARAM_N1;
                        cursor += 1;
                        if !used[p] {
                            used[p] = true;
                            positions[picked] = p;
                            picked += 1;
                        }
                    }
                }
            }

            let mut corrupted = cw;
            for (i, &pos) in positions.iter().enumerate() {
                // Guarantee non-zero error magnitude.
                let err = stream[80 + i] | 1;
                corrupted[pos] ^= err;
            }
            assert_eq!(
                rs_decode(&corrupted),
                msg,
                "RS decode failed on 15 byte errors (trial {trial})"
            );
        }
    }

    #[test]
    fn poly_mul_mod_xn_minus_1() {
        let mut xof = Shake256::new();
        xof.update(b"blaze-hqc128-poly-test");
        let mut reader = xof.finalize_xof();

        let mut a_bytes = [0u8; VEC_N_SIZE_BYTES];
        let mut b_bytes = [0u8; VEC_N_SIZE_BYTES];
        reader.read(&mut a_bytes);
        reader.read(&mut b_bytes);
        a_bytes[VEC_N_SIZE_BYTES - 1] &= TOP_BYTE_MASK;
        b_bytes[VEC_N_SIZE_BYTES - 1] &= TOP_BYTE_MASK;
        let a = poly_from_bytes(&a_bytes);
        let b = poly_from_bytes(&b_bytes);

        // Verify ct_bit64 across all 64 bit positions.
        for bit in 0u8..64u8 {
            assert_eq!(ct_bit64(bit), 1u64 << u32::from(bit));
        }

        // Identity: a * X^0 == a.
        assert_eq!(poly_mul_sparse_ct(&a, &[0]), a);

        // Shift-by-1: bit k moves to (k + 1) mod 17669.
        let shifted = poly_mul_sparse_ct(&a, &[1]);
        for k in 0..PARAM_N {
            let src_bit = (a.0[k >> 6] >> u32::try_from(k & 63).unwrap_or(0)) & 1;
            let dst = (k + 1) % PARAM_N;
            let dst_bit = (shifted.0[dst >> 6] >> u32::try_from(dst & 63).unwrap_or(0)) & 1;
            assert_eq!(dst_bit, src_bit, "shift-by-1 mismatch at bit {k} -> {dst}");
        }

        // Verify cyclic rotation at every power-of-two shift and wrap-around boundary.
        let x_last = poly_from_sparse(&[PARAM_N_U16 - 1]);
        // X^17668 * X^1 = X^17669 == 1.
        assert_eq!(poly_mul_sparse_ct(&x_last, &[1]), poly_from_sparse(&[0]));
        // X^17668 * X^17668 = X^35336 == X^17667.
        assert_eq!(
            poly_mul_sparse_ct(&x_last, &[PARAM_N_U16 - 1]),
            poly_from_sparse(&[PARAM_N_U16 - 2])
        );
        // X^63 * X^17606 = X^17669 == 1.
        let x_63 = poly_from_sparse(&[63]);
        assert_eq!(poly_mul_sparse_ct(&x_63, &[17606]), poly_from_sparse(&[0]));
        // X^63 * X^17668 = X^17731 == X^62.
        assert_eq!(
            poly_mul_sparse_ct(&x_63, &[PARAM_N_U16 - 1]),
            poly_from_sparse(&[62])
        );
        // Arbitrary single-monomial check across bit/word boundaries.
        let x_1000 = poly_from_sparse(&[1000]);
        assert_eq!(
            poly_mul_sparse_ct(&x_1000, &[16669]),
            poly_from_sparse(&[0])
        );
        assert_eq!(
            poly_mul_sparse_ct(&x_1000, &[17000]),
            poly_from_sparse(&[331])
        );

        // Fixed-weight sampling properties (exact weight, in-bounds, distinct).
        let s1 = sample_fixed_weight::<PARAM_OMEGA>(&mut reader);
        let s2 = sample_fixed_weight::<PARAM_OMEGA_R>(&mut reader);
        for (i, &p) in s1.iter().enumerate() {
            assert!(p < PARAM_N_U16);
            for &q in &s1[i + 1..] {
                assert_ne!(p, q);
            }
        }
        for (i, &p) in s2.iter().enumerate() {
            assert!(p < PARAM_N_U16);
            for &q in &s2[i + 1..] {
                assert_ne!(p, q);
            }
        }

        // Distributivity: (a + b) * s1 == a * s1 + b * s1.
        let mut ab = a;
        ab.xor_assign(&b);
        let lhs = poly_mul_sparse_ct(&ab, &s1);
        let mut rhs = poly_mul_sparse_ct(&a, &s1);
        rhs.xor_assign(&poly_mul_sparse_ct(&b, &s1));
        assert_eq!(lhs, rhs);

        // Commutativity: dense(s1) * s2 == dense(s2) * s1.
        let d1 = poly_from_sparse(&s1);
        let d2 = poly_from_sparse(&s2);
        assert_eq!(poly_mul_sparse_ct(&d1, &s2), poly_mul_sparse_ct(&d2, &s1));

        // Serialization roundtrip.
        assert_eq!(poly_from_bytes(&poly_to_bytes(&a)), a);
    }

    #[test]
    fn hqc128_kem_roundtrip() {
        for trial in 0u8..8u8 {
            let mut keygen_seed = [0u8; HQC128_KEYGEN_SEED_LEN];
            let mut encaps_seed = [0u8; HQC128_ENCAPS_SEED_LEN];
            if trial > 0 {
                shake256(&[b'K', b'G', trial], &mut keygen_seed);
                shake256(&[b'E', b'N', trial], &mut encaps_seed);
            }

            let kp = Hqc128KeyPair::generate(&keygen_seed);
            let pk = Hqc128PublicKey::from_bytes(kp.public_key().as_bytes()).expect("valid pk");
            let sk = Hqc128SecretKey::from_bytes(kp.secret_key().as_bytes()).expect("valid sk");

            let (ct, ss_enc) = pk.encapsulate(&encaps_seed);
            let ct_rt = Hqc128Ciphertext::from_bytes(ct.as_bytes()).expect("valid ct");
            let ss_dec = sk.decapsulate(&ct_rt);
            assert_eq!(ss_enc, ss_dec, "KEM roundtrip mismatch on trial {trial}");

            // Different encaps randomness yields distinct ciphertext and shared secret.
            let mut encaps_seed2 = encaps_seed;
            encaps_seed2[0] ^= 0x01;
            let (ct2, ss_enc2) = pk.encapsulate(&encaps_seed2);
            assert_ne!(ct, ct2);
            assert_ne!(ss_enc, ss_enc2);
            assert_eq!(sk.decapsulate(&ct2), ss_enc2);
        }

        // Validation errors: wrong lengths and non-canonical top padding bits.
        assert_eq!(
            Hqc128PublicKey::from_bytes(&[0u8; 10]),
            Err(HqcError::InvalidLength { expected: HQC128_PK_LEN, got: 10 })
        );
        assert_eq!(
            Hqc128SecretKey::from_bytes(&[0u8; 10]),
            Err(HqcError::InvalidLength { expected: HQC128_SK_LEN, got: 10 })
        );
        assert_eq!(
            Hqc128Ciphertext::from_bytes(&[0u8; 10]),
            Err(HqcError::InvalidLength { expected: HQC128_CT_LEN, got: 10 })
        );

        let kp = Hqc128KeyPair::generate(&[0x42u8; HQC128_KEYGEN_SEED_LEN]);
        let mut bad_pk = *kp.public_key().as_bytes();
        bad_pk[HQC128_PK_LEN - 1] |= 0x20;
        assert_eq!(Hqc128PublicKey::from_bytes(&bad_pk), Err(HqcError::InvalidPublicKey));

        let mut bad_sk = *kp.secret_key().as_bytes();
        bad_sk[HQC128_SK_LEN - 1] |= 0x80;
        assert_eq!(Hqc128SecretKey::from_bytes(&bad_sk), Err(HqcError::InvalidPublicKey));

        let (ct, _) = kp.public_key().encapsulate(&[0x11u8; HQC128_ENCAPS_SEED_LEN]);
        let mut bad_ct_u = *ct.as_bytes();
        bad_ct_u[VEC_N_SIZE_BYTES - 1] |= 0x40;
        assert_eq!(Hqc128Ciphertext::from_bytes(&bad_ct_u), Err(HqcError::InvalidCiphertext));

        let mut bad_ct_v = *ct.as_bytes();
        bad_ct_v[2 * VEC_N_SIZE_BYTES - 1] |= 0x20;
        assert_eq!(Hqc128Ciphertext::from_bytes(&bad_ct_v), Err(HqcError::InvalidCiphertext));
    }

    #[test]
    fn hqc128_corrupted_ciphertext_implicit_rejection() {
        let mut keygen_seed = [0u8; HQC128_KEYGEN_SEED_LEN];
        let mut encaps_seed = [0u8; HQC128_ENCAPS_SEED_LEN];
        shake256(b"hqc128-rej-kg", &mut keygen_seed);
        shake256(b"hqc128-rej-enc", &mut encaps_seed);

        let kp = Hqc128KeyPair::generate(&keygen_seed);
        let sigma = read_array::<SIGMA_SIZE>(&keygen_seed, 2 * SEED_SIZE);
        let (ct, ss_honest) = kp.public_key().encapsulate(&encaps_seed);
        assert_eq!(kp.secret_key().decapsulate(&ct), ss_honest);

        // Corrupt a bit in u, in v, and in salt independently.
        let flip_offsets = [0usize, VEC_N_SIZE_BYTES + 17, 2 * VEC_N_SIZE_BYTES + 5];
        let mut rej_secrets = [[0u8; 32]; 3];

        for (idx, &offset) in flip_offsets.iter().enumerate() {
            let mut bad_bytes = *ct.as_bytes();
            bad_bytes[offset] ^= 0x01;
            let bad_ct = Hqc128Ciphertext::from_bytes(&bad_bytes).expect("canonical bad ct");

            let ss_rej_1 = kp.secret_key().decapsulate(&bad_ct);
            let ss_rej_2 = kp.secret_key().decapsulate(&bad_ct);
            assert_eq!(ss_rej_1, ss_rej_2, "implicit rejection must be deterministic");
            assert_ne!(ss_rej_1, ss_honest, "corrupted ct must not yield honest secret");

            let u_b = read_array::<VEC_N_SIZE_BYTES>(&bad_bytes, 0);
            let v_b = read_array::<VEC_N_SIZE_BYTES>(&bad_bytes, VEC_N_SIZE_BYTES);
            let salt_b = read_array::<SALT_SIZE>(&bad_bytes, 2 * VEC_N_SIZE_BYTES);
            let expected_rej = hash_shared_secret(DS_REJ, &sigma, &u_b, &v_b, &salt_b);
            assert_eq!(ss_rej_1.as_bytes(), &expected_rej);
            rej_secrets[idx] = *ss_rej_1.as_bytes();
        }

        // Distinct corruptions yield distinct rejection keys.
        assert_ne!(rej_secrets[0], rej_secrets[1]);
        assert_ne!(rej_secrets[0], rej_secrets[2]);
        assert_ne!(rej_secrets[1], rej_secrets[2]);
    }

    #[test]
    fn hqc128_planted_bug_control() {
        let mut keygen_seed = [0u8; HQC128_KEYGEN_SEED_LEN];
        let mut encaps_seed = [0u8; HQC128_ENCAPS_SEED_LEN];
        shake256(b"hqc128-planted-kg", &mut keygen_seed);
        shake256(b"hqc128-planted-enc", &mut encaps_seed);

        let kp = Hqc128KeyPair::generate(&keygen_seed);
        let sk_seed = read_array::<SEED_SIZE>(&keygen_seed, 0);
        let sigma = read_array::<SIGMA_SIZE>(&keygen_seed, 2 * SEED_SIZE);
        let m_orig = read_array::<PARAM_K>(&encaps_seed, 0);

        let (ct, ss_honest) = kp.public_key().encapsulate(&encaps_seed);
        assert_eq!(kp.secret_key().decapsulate(&ct), ss_honest);

        // Flip 1 bit in `v`: well within the RS+RM error-correcting radius, so raw PKE decryption
        // still recovers the exact plaintext `m_orig`.
        let mut perturbed_bytes = *ct.as_bytes();
        perturbed_bytes[VEC_N_SIZE_BYTES] ^= 0x01;
        let perturbed_ct =
            Hqc128Ciphertext::from_bytes(&perturbed_bytes).expect("canonical perturbed ct");

        let u_bytes = read_array::<VEC_N_SIZE_BYTES>(&perturbed_bytes, 0);
        let v_bytes = read_array::<VEC_N_SIZE_BYTES>(&perturbed_bytes, VEC_N_SIZE_BYTES);
        let salt = read_array::<SALT_SIZE>(&perturbed_bytes, 2 * VEC_N_SIZE_BYTES);

        // Confirm raw PKE decode still recovers `m_orig` despite the 1-bit perturbation.
        let (_x, y) = expand_xy(&sk_seed);
        let mut noisy = poly_mul_sparse_ct(&poly_from_bytes(&u_bytes), &y);
        noisy.xor_assign(&poly_from_bytes(&v_bytes));
        assert_eq!(code_decode(&noisy), m_orig);

        // Planted bug: skipping the FO re-encryption check accepts the perturbed ciphertext and
        // derives K(m_orig, u, v_perturbed, salt) instead of rejecting.
        let ss_buggy = hqc128_decaps(kp.secret_key().as_bytes(), perturbed_ct.as_bytes(), true);
        let expected_unverified = hash_shared_secret(DS_KEY, &m_orig, &u_bytes, &v_bytes, &salt);
        assert_eq!(ss_buggy.as_bytes(), &expected_unverified);

        // Real decapsulation runs the FO re-encryption check, sees v' != v_perturbed, and returns
        // the implicit-rejection key K_rej(sigma, u, v_perturbed, salt).
        let ss_real = kp.secret_key().decapsulate(&perturbed_ct);
        let expected_rej = hash_shared_secret(DS_REJ, &sigma, &u_bytes, &v_bytes, &salt);
        assert_eq!(ss_real.as_bytes(), &expected_rej);
        assert_ne!(ss_real, ss_buggy, "FO check must catch 1-bit perturbation");
    }
}
