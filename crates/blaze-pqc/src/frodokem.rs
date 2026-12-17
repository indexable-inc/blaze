//! Unsalted FrodoKEM-976-SHAKE (NIST Round 3, now eFrodoKEM) for ephemeral keys.
//! Key generation uses a Blaze-specific 48-byte noise seed. Encapsulation and
//! re-encryption use the Round 3 192-bit seedSE.
//!
//! FrodoKEM bases its security strictly on the **plain Learning With Errors (LWE)** problem over
//! unstructured random matrices — with zero ring, module, or ideal algebraic structure — providing
//! mathematical diversity against potential advances on structured-lattice schemes.
//!
//! Pure `#![no_std]`, zero `unsafe`, zero heap allocation, zero integer narrowing casts, and zero
//! panicking slice indexing.
//!
//! # Parameters (`FrodoKEM-976-SHAKE`, NIST Round 3)
//!
//! - `n = 976`, `q = 2^16` (`D = 16`), `B = 3`, `m_bar = n_bar = 8`.
//! - Public key: `15_632` bytes (`seed_A (16) || Pack(B) (15_616)`).
//! - Secret key: `31_296` bytes (`s (24) || pk (15_632) || S^T (15_616) || pkh (24)`).
//! - Ciphertext: `15_744` bytes (`Pack(B') (15_616) || Pack(C) (128)`).
//! - Raw shared secret: `24` bytes (192 bits), plus domain-separated 32-byte expansion
//!   ([`encapsulate_ss32_into`] / [`decapsulate_ss32`]) into [`crate::ml_kem::SharedSecret`].
//!
//! # Memory & Constant-Time Properties
//!
//! - The `976 x 976` public matrix `A` (~1.9 MB) is NEVER materialized in memory: rows are
//!   generated on the fly via `SHAKE128(le16(row_index) || seed_A)` and consumed immediately.
//! - Noise sampling from `chi_976` uses branchless constant-time CDF comparisons and sign negation.
//! - Fujisaki-Okamoto decapsulation compares the full re-encrypted `(c1', c2')` against `(c1, c2)`
//!   and selects between `k'` and `s` in constant time with zero secret-dependent branches.
//! - Wire encoding follows NIST Round 3. `Frodo.Pack` / `Frodo.Unpack` encodes
//!   `D = 16`-bit matrix entries MSB-first (big-endian bytes), while `S^T`, `A` rows, and error
//!   samples `r` use little-endian 16-bit encoding.
//! - Secret keys redact themselves in `Debug` and zeroize their backing storage on `Drop`.

use core::fmt;

use crate::ct::zeroize_u16;
use crate::ml_kem::{SHARED_SECRET_LEN, SharedSecret};
use crate::sha3::{Shake128, Shake256, XofReader, shake256};
use crate::{ct_select_bytes, zeroize_bytes};

/// FrodoKEM-976-SHAKE public key length in bytes (`16 + 15_616 = 15_632`).
pub const FRODO976_PK_LEN: usize = 15_632;
/// FrodoKEM-976-SHAKE secret key length in bytes (`24 + 15_632 + 15_616 + 24 = 31_296`).
pub const FRODO976_SK_LEN: usize = 31_296;
/// FrodoKEM-976-SHAKE ciphertext length in bytes (`15_616 + 128 = 15_744`).
pub const FRODO976_CT_LEN: usize = 15_744;
/// FrodoKEM-976-SHAKE raw shared secret length in bytes (192 bits).
pub const FRODO976_SS_LEN: usize = 24;
/// FrodoKEM-976-SHAKE key generation seed length in bytes (`s (24) || seedSE (48) || z (16)`).
pub const FRODO976_KEYGEN_SEED_LEN: usize = 88;
/// FrodoKEM-976-SHAKE encapsulation seed length in bytes (`mu`, 192 bits).
pub const FRODO976_ENCAPS_SEED_LEN: usize = 24;

const N: usize = 976;
const NBAR: usize = 8;
const LOGQ: u32 = 16;
const EXTRACTED_BITS: u32 = 3;

const LEN_SEED_A: usize = 16;
const LEN_Z: usize = 16;
const LEN_MU: usize = 24;
const LEN_KEYGEN_SEED_SE: usize = 48;
const LEN_SEED_SE: usize = 24;
const LEN_S: usize = 24;
const LEN_K: usize = 24;
const LEN_PKH: usize = 24;

const B_MATRIX_LEN: usize = N * NBAR * 2; // 15_616

const SK_S_OFFSET: usize = 0;
const SK_PK_OFFSET: usize = LEN_S; // 24
const SK_ST_OFFSET: usize = SK_PK_OFFSET + FRODO976_PK_LEN; // 15_656
const SK_PKH_OFFSET: usize = SK_ST_OFFSET + B_MATRIX_LEN; // 31_272

const DOMAIN_KEYGEN_SE: u8 = 0x5F;
const DOMAIN_ENCAPS_SE: u8 = 0x96;

/// Domain separation prefix for expanding the 24-byte FrodoKEM-976 shared secret to 32 bytes.
const SS32_DOMAIN_PREFIX: &[u8] = b"blaze-frodo976-ss32\0";

/// FrodoKEM-976 discrete Gaussian half-CDF table `T_chi` (`s = 10`, 11 entries).
const CDF_TABLE: [u16; 11] = [
    5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767,
];

/// Error returned when decoding FrodoKEM-976 keys or ciphertexts from byte slices.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrodoError {
    /// Input byte slice length did not match the algorithm's fixed wire length.
    InvalidLength { expected: usize, got: usize },
}

impl fmt::Display for FrodoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            FrodoError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::frodokem: invalid byte length (expected {expected}, got {got})"
            ),
        }
    }
}

impl core::error::Error for FrodoError {}

// ---------------------------------------------------------------------------
// Internal helpers: constant-time sampling, Encode/Decode, Pack/Unpack
// ---------------------------------------------------------------------------

/// Constant-time discrete Gaussian sampling from `chi_976` (FrodoKEM Algorithm 5).
///
/// Uses fixed-order CDF comparisons with `core::hint::black_box` mask barriers and branchless
/// two's complement sign negation (zero secret-dependent branches or secret-indexed lookups).
#[inline]
fn sample_chi(r: u16) -> u16 {
    let r = core::hint::black_box(r);
    let prnd = r >> 1;
    let sign = core::hint::black_box(r & 1);
    let mut sample = 0u16;
    // Iterate over all 10 interior thresholds (all <= 32766) in fixed order. Because
    // `prnd <= 32767`, `cdf.wrapping_sub(prnd) >> 15` is 1 iff `cdf < prnd`, and 0 otherwise.
    for &cdf in CDF_TABLE.iter().take(10) {
        let cmp = core::hint::black_box(cdf.wrapping_sub(prnd)) >> 15;
        sample = sample.wrapping_add(cmp);
    }
    let neg_mask = core::hint::black_box(0u16.wrapping_sub(sign));
    (sample ^ neg_mask).wrapping_add(sign)
}

fn byte_pairs(bytes: &[u8]) -> impl Iterator<Item = [u8; 2]> + '_ {
    bytes.chunks_exact(2).map(|chunk| {
        let mut pair = [0; 2];
        pair.copy_from_slice(chunk);
        pair
    })
}

/// Constant-time equality of `Pack(vals)` (big-endian `u16`s) against `packed`, returning
/// `0xFF` iff every byte matches and `0x00` otherwise without branching on content.
#[inline(never)]
fn ct_eq_packed_u16_mask(vals: &[u16], packed: &[u8]) -> u8 {
    if packed.len() != vals.len() * 2 {
        return 0;
    }
    let mut diff = 0u8;
    for (&val, [a, b]) in vals.iter().zip(byte_pairs(packed)) {
        let [hi, lo] = val.to_be_bytes();
        diff |= core::hint::black_box((hi ^ a) | (lo ^ b));
    }
    crate::ct_eq_mask(&[diff], &[0])
}

/// Domain-separated stream for secret and error matrices.
fn noise_reader(domain: &[u8; 1], seed_se: &[u8]) -> XofReader {
    let mut xof = Shake256::new();
    xof.update(domain);
    xof.update(seed_se);
    xof.finalize_xof()
}

/// Stream 16-bit little-endian values from `reader` and sample each entry via [`sample_chi`].
fn sample_matrix_from_xof(reader: &mut XofReader, out: &mut [u16]) {
    let mut buf = [0u8; 256];
    for chunk in out.chunks_mut(128) {
        let byte_len = chunk.len() * 2;
        if let Some(slice) = buf.get_mut(..byte_len) {
            reader.read(slice);
            for (dst, bytes) in chunk.iter_mut().zip(byte_pairs(slice)) {
                *dst = sample_chi(u16::from_le_bytes(bytes));
            }
        }
    }
    zeroize_bytes(&mut buf);
}

/// Generate a single row `A[row_idx][0..N]` on the fly via `SHAKE128(le16(row_idx) || seed_A)`.
fn gen_a_row(seed_a: &[u8; LEN_SEED_A], row_idx: usize, out: &mut [u16; N]) {
    let idx_u16 = u16::try_from(row_idx).unwrap_or(0);
    let mut xof = Shake128::new();
    xof.update(&idx_u16.to_le_bytes());
    xof.update(seed_a);
    let mut row_bytes = [0u8; N * 2];
    xof.finalize_xof().read(&mut row_bytes);
    for (dst, bytes) in out.iter_mut().zip(byte_pairs(&row_bytes)) {
        *dst = u16::from_le_bytes(bytes);
    }
}

/// Pack `D = 16`-bit matrix entries into bytes per FrodoKEM Algorithm 3 (`Frodo.Pack`, MSB-first).
#[inline]
fn pack_matrix(src: &[u16], dst: &mut [u8]) {
    for (&val, pair) in src.iter().zip(dst.chunks_exact_mut(2)) {
        pair.copy_from_slice(&val.to_be_bytes());
    }
}

/// Unpack bytes into `D = 16`-bit matrix entries per FrodoKEM Algorithm 4 (`Frodo.Unpack`, MSB-first).
#[inline]
fn unpack_matrix(src: &[u8], dst: &mut [u16]) {
    for (bytes, out) in byte_pairs(src).zip(dst.iter_mut()) {
        *out = u16::from_be_bytes(bytes);
    }
}

/// Encode `S^T` matrix entries as little-endian 16-bit integers per FrodoKEM Algorithm 12.
#[inline]
fn encode_u16_le(src: &[u16], dst: &mut [u8]) {
    for (&val, pair) in src.iter().zip(dst.chunks_exact_mut(2)) {
        pair.copy_from_slice(&val.to_le_bytes());
    }
}

/// Encode a 24-byte (`192`-bit) message `mu` into an `8 x 8` matrix over `Z_{2^16}` (`B = 3` bits
/// per entry shifted left by `16 - 3 = 13`, FrodoKEM Algorithm 1).
fn encode(mu: &[u8; LEN_MU]) -> [u16; NBAR * NBAR] {
    let mut out = [0u16; NBAR * NBAR];
    for (row_bytes, out_row) in mu.chunks_exact(3).zip(out.chunks_exact_mut(NBAR)) {
        let [b0, b1, b2]: [u8; 3] = row_bytes.try_into().unwrap_or([0u8; 3]);
        let mut bits24 = u32::from(b0) | (u32::from(b1) << 8) | (u32::from(b2) << 16);
        for dst in out_row.iter_mut() {
            let [lo, ..] = (bits24 & 0x7).to_le_bytes();
            *dst = u16::from(lo) << (LOGQ - EXTRACTED_BITS);
            bits24 >>= EXTRACTED_BITS;
        }
    }
    out
}

/// Decode an `8 x 8` matrix over `Z_{2^16}` back into a 24-byte (`192`-bit) message `mu`
/// (adding rounding bias `2^12` and shifting right by `13`, FrodoKEM Algorithm 2).
fn decode(mat: &[u16; NBAR * NBAR]) -> [u8; LEN_MU] {
    const ROUND_BIAS: u16 = 1u16 << (LOGQ - EXTRACTED_BITS - 1);
    let mut out = [0u8; LEN_MU];
    for (in_row, out_bytes) in mat.chunks_exact(NBAR).zip(out.chunks_exact_mut(3)) {
        let mut bits24 = 0u32;
        for (j, &val) in in_row.iter().enumerate() {
            let decoded_3bit = (val.wrapping_add(ROUND_BIAS) >> (LOGQ - EXTRACTED_BITS)) & 0x7;
            let shift = u32::try_from(j).unwrap_or(0) * EXTRACTED_BITS;
            bits24 |= u32::from(decoded_3bit) << shift;
        }
        let [b0, b1, b2, _] = bits24.to_le_bytes();
        out_bytes.copy_from_slice(&[b0, b1, b2]);
    }
    out
}

/// Derive `(seedSE || k) = SHAKE256(pkh || mu, 24 + 24)`.
fn derive_seed_se_and_k(
    pkh: &[u8],
    mu: &[u8; LEN_MU],
    seed_se_out: &mut [u8; LEN_SEED_SE],
    k_out: &mut [u8; LEN_K],
) {
    let mut xof = Shake256::new();
    xof.update(pkh);
    xof.update(mu);
    let mut reader = xof.finalize_xof();
    reader.read(seed_se_out);
    reader.read(k_out);
}

/// Compute `B' = S' * A + E'` (`8 x 976`) and `C = S' * B + E'' + Encode(mu)` (`8 x 8`)
/// using on-the-fly row generation of `A` and row-by-row streaming of `B`.
fn compute_bp_and_c(
    pk: &[u8],
    mu: &[u8; LEN_MU],
    seed_se: &[u8; LEN_SEED_SE],
    bp_out: &mut [u16; NBAR * N],
    c_out: &mut [u16; NBAR * NBAR],
) {
    let mut seed_a = [0u8; LEN_SEED_A];
    if let Some(src) = pk.get(0..LEN_SEED_A) {
        seed_a.copy_from_slice(src);
    }
    let b_packed = pk.get(LEN_SEED_A..FRODO976_PK_LEN).unwrap_or(&[]);

    // r = SHAKE256(0x96 || seedSE) -> S' (8 x 976), E' (8 x 976), E'' (8 x 8).
    let mut reader = noise_reader(&[DOMAIN_ENCAPS_SE], seed_se);

    let mut sp = [0u16; NBAR * N];
    sample_matrix_from_xof(&mut reader, &mut sp);
    sample_matrix_from_xof(&mut reader, bp_out); // bp_out = E'
    sample_matrix_from_xof(&mut reader, c_out); // c_out = E''
    drop(reader);

    // B' = S' * A + E', generating one row of A at a time.
    let mut a_row = [0u16; N];
    for i in 0..N {
        gen_a_row(&seed_a, i, &mut a_row);
        for (sp_row, bp_row) in sp.chunks_exact(N).zip(bp_out.chunks_exact_mut(N)) {
            let s_ki = sp_row.get(i).copied().unwrap_or(0);
            for (bp_kj, &a_ij) in bp_row.iter_mut().zip(a_row.iter()) {
                *bp_kj = bp_kj.wrapping_add(s_ki.wrapping_mul(a_ij));
            }
        }
    }

    // V = S' * B + E'', streaming B one 8-element row at a time from pk.
    let mut b_row = [0u16; NBAR];
    for (i, b_row_bytes) in b_packed.chunks_exact(NBAR * 2).enumerate() {
        unpack_matrix(b_row_bytes, &mut b_row);
        for (sp_row, v_row) in sp.chunks_exact(N).zip(c_out.chunks_exact_mut(NBAR)) {
            let s_ki = sp_row.get(i).copied().unwrap_or(0);
            for (v_kl, &b_il) in v_row.iter_mut().zip(b_row.iter()) {
                *v_kl = v_kl.wrapping_add(s_ki.wrapping_mul(b_il));
            }
        }
    }

    // C = V + Encode(mu).
    let mut encoded_mu = encode(mu);
    for (c_val, &m_val) in c_out.iter_mut().zip(encoded_mu.iter()) {
        *c_val = c_val.wrapping_add(m_val);
    }

    zeroize_u16(&mut sp);
    zeroize_u16(&mut encoded_mu);
}

/// Expand the 24-byte FrodoKEM-976 shared secret into a 32-byte [`SharedSecret`] via
/// `SHAKE256("blaze-frodo976-ss32\0" || ss_24)`.
fn expand_ss24_to_ss32(ss24: &[u8; FRODO976_SS_LEN]) -> SharedSecret {
    let mut xof = Shake256::new();
    xof.update(SS32_DOMAIN_PREFIX);
    xof.update(ss24);
    let mut out = [0u8; SHARED_SECRET_LEN];
    xof.finalize_xof().read(&mut out);
    SharedSecret::take_from(&mut out)
}

fn derive_secret(ct: &[u8], key: &[u8; LEN_K], out: &mut [u8; FRODO976_SS_LEN]) {
    let mut xof = Shake256::new();
    xof.update(ct);
    xof.update(key);
    xof.finalize_xof().read(out);
}

/// Internal Fujisaki-Okamoto decapsulation with an optional planted-bug toggle for tests.
fn decapsulate_internal(
    sk: &[u8; FRODO976_SK_LEN],
    ct: &[u8; FRODO976_CT_LEN],
    ss_out: &mut [u8; FRODO976_SS_LEN],
    _plant_skip_reencrypt_check: bool,
) {
    let s = sk.get(SK_S_OFFSET..SK_PK_OFFSET).unwrap_or(&[]);
    let pk = sk.get(SK_PK_OFFSET..SK_ST_OFFSET).unwrap_or(&[]);
    let s_t_bytes = sk.get(SK_ST_OFFSET..SK_PKH_OFFSET).unwrap_or(&[]);
    let pkh = sk.get(SK_PKH_OFFSET..FRODO976_SK_LEN).unwrap_or(&[]);

    let c1 = ct.get(0..B_MATRIX_LEN).unwrap_or(&[]);
    let c2 = ct.get(B_MATRIX_LEN..FRODO976_CT_LEN).unwrap_or(&[]);

    // 1. M = C - B' * S (streaming B' one 976-element row at a time).
    let mut m = [0u16; NBAR * NBAR];
    unpack_matrix(c2, &mut m);

    let mut bp_row = [0u16; N];
    for (c1_row_bytes, m_row) in c1.chunks_exact(N * 2).zip(m.chunks_exact_mut(NBAR)) {
        unpack_matrix(c1_row_bytes, &mut bp_row);
        for (m_kl, s_t_row_bytes) in m_row.iter_mut().zip(s_t_bytes.chunks_exact(N * 2)) {
            let mut dot = 0u16;
            for (&bp_ki, bytes) in bp_row.iter().zip(byte_pairs(s_t_row_bytes)) {
                let s_li = u16::from_le_bytes(bytes);
                dot = dot.wrapping_add(bp_ki.wrapping_mul(s_li));
            }
            *m_kl = m_kl.wrapping_sub(dot);
        }
    }
    zeroize_u16(&mut bp_row);

    // 2. mu' = Decode(M).
    let mut mu_prime = decode(&m);
    zeroize_u16(&mut m);

    // 3. (seedSE' || k') = SHAKE256(pkh || mu', 24 + 24).
    let mut seed_se_prime = [0u8; LEN_SEED_SE];
    let mut k_prime = [0u8; LEN_K];
    derive_seed_se_and_k(pkh, &mu_prime, &mut seed_se_prime, &mut k_prime);

    // 4. Re-encrypt (B'', C') from (pk, mu', seedSE').
    let mut bp_prime = [0u16; NBAR * N];
    let mut c_prime = [0u16; NBAR * NBAR];
    compute_bp_and_c(pk, &mu_prime, &seed_se_prime, &mut bp_prime, &mut c_prime);
    zeroize_bytes(&mut mu_prime);
    zeroize_bytes(&mut seed_se_prime);

    // 5. Constant-time comparison of (Pack(B''), Pack(C')) against (c1, c2).
    let c1_eq_mask = ct_eq_packed_u16_mask(&bp_prime, c1);
    let c2_eq_mask = ct_eq_packed_u16_mask(&c_prime, c2);
    zeroize_u16(&mut bp_prime);
    zeroize_u16(&mut c_prime);

    let eq_mask = core::hint::black_box(c1_eq_mask & c2_eq_mask);
    #[cfg(test)]
    let eq_mask = if _plant_skip_reencrypt_check { 0xff } else { eq_mask };

    // 6. Constant-time selection: k_sel = (eq_mask == 0xFF) ? k' : s.
    let mut k_sel = [0u8; LEN_K];
    ct_select_bytes(eq_mask, &k_prime, s, &mut k_sel);
    zeroize_bytes(&mut k_prime);

    // 7. ss = SHAKE256(c1 || c2 || k_sel, 24).
    derive_secret(ct, &k_sel, ss_out);

    zeroize_bytes(&mut k_sel);
}

// ---------------------------------------------------------------------------
// Public low-level output-buffer API
// ---------------------------------------------------------------------------

/// Deterministically generate a FrodoKEM-976-SHAKE key pair directly into `pk_out` and `sk_out`
/// from a Blaze-specific 88-byte seed (`s (24) || seedSE (48) || z (16)`).
pub fn keygen_into(
    seed: &[u8; FRODO976_KEYGEN_SEED_LEN],
    pk_out: &mut [u8; FRODO976_PK_LEN],
    sk_out: &mut [u8; FRODO976_SK_LEN],
) {
    let s = seed.get(0..LEN_S).unwrap_or(&[]);
    let seed_se = seed.get(LEN_S..LEN_S + LEN_KEYGEN_SEED_SE).unwrap_or(&[]);
    let z = seed
        .get(LEN_S + LEN_KEYGEN_SEED_SE..LEN_S + LEN_KEYGEN_SEED_SE + LEN_Z)
        .unwrap_or(&[]);

    // 1. seed_A = SHAKE256(z, 16).
    let mut seed_a = [0u8; LEN_SEED_A];
    shake256(z, &mut seed_a);
    if let Some(pk_seed_a) = pk_out.get_mut(0..LEN_SEED_A) {
        pk_seed_a.copy_from_slice(&seed_a);
    }

    // 2. r = SHAKE256(0x5F || seedSE) -> sample S^T (8 x 976), then stream E (976 x 8).
    let mut reader = noise_reader(&[DOMAIN_KEYGEN_SE], seed_se);

    let mut s_t = [0u16; NBAR * N];
    sample_matrix_from_xof(&mut reader, &mut s_t);

    // 3. B = A * S + E row-by-row, packing each 8-element row directly into pk_out.
    let mut a_row = [0u16; N];
    let mut e_row = [0u16; NBAR];
    let mut b_row = [0u16; NBAR];
    if let Some(pk_b_bytes) = pk_out.get_mut(LEN_SEED_A..FRODO976_PK_LEN) {
        for (i, pk_row_bytes) in pk_b_bytes.chunks_exact_mut(NBAR * 2).enumerate() {
            sample_matrix_from_xof(&mut reader, &mut e_row);
            gen_a_row(&seed_a, i, &mut a_row);
            for ((b_ik, &e_ik), s_row) in b_row
                .iter_mut()
                .zip(e_row.iter())
                .zip(s_t.chunks_exact(N))
            {
                let mut acc = e_ik;
                for (&a_ij, &s_kj) in a_row.iter().zip(s_row.iter()) {
                    acc = acc.wrapping_add(a_ij.wrapping_mul(s_kj));
                }
                *b_ik = acc;
            }
            pack_matrix(&b_row, pk_row_bytes);
        }
    }

    drop(reader);
    zeroize_u16(&mut e_row);
    zeroize_u16(&mut b_row);

    // 4. pkh = SHAKE256(pk, 24).
    let mut pkh = [0u8; LEN_PKH];
    shake256(pk_out, &mut pkh);

    // 5. sk = s || pk || encode_le16(S^T) || pkh.
    if let Some(dst) = sk_out.get_mut(SK_S_OFFSET..SK_PK_OFFSET) {
        dst.copy_from_slice(s);
    }
    if let Some(dst) = sk_out.get_mut(SK_PK_OFFSET..SK_ST_OFFSET) {
        dst.copy_from_slice(pk_out);
    }
    if let Some(dst) = sk_out.get_mut(SK_ST_OFFSET..SK_PKH_OFFSET) {
        encode_u16_le(&s_t, dst);
    }
    if let Some(dst) = sk_out.get_mut(SK_PKH_OFFSET..FRODO976_SK_LEN) {
        dst.copy_from_slice(&pkh);
    }

    zeroize_u16(&mut s_t);
}

/// Encapsulate a 24-byte shared secret to `pk` using caller-supplied 24-byte entropy `mu`,
/// writing the `15_744`-byte ciphertext into `ct_out` and raw 24-byte secret into `ss_out`
/// (FrodoKEM Algorithm 13).
pub fn encapsulate_into(
    pk: &[u8; FRODO976_PK_LEN],
    mu: &[u8; FRODO976_ENCAPS_SEED_LEN],
    ct_out: &mut [u8; FRODO976_CT_LEN],
    ss_out: &mut [u8; FRODO976_SS_LEN],
) {
    // 1. pkh = SHAKE256(pk, 24).
    let mut pkh = [0u8; LEN_PKH];
    shake256(pk, &mut pkh);

    // 2. (seedSE || k) = SHAKE256(pkh || mu, 24 + 24).
    let mut seed_se = [0u8; LEN_SEED_SE];
    let mut k = [0u8; LEN_K];
    derive_seed_se_and_k(&pkh, mu, &mut seed_se, &mut k);

    // 3. B' = S' * A + E' and C = S' * B + E'' + Encode(mu).
    let mut bp = [0u16; NBAR * N];
    let mut c = [0u16; NBAR * NBAR];
    compute_bp_and_c(pk, mu, &seed_se, &mut bp, &mut c);
    zeroize_bytes(&mut seed_se);

    // 4. ct = Pack(B') || Pack(C).
    if let Some(c1_dst) = ct_out.get_mut(0..B_MATRIX_LEN) {
        pack_matrix(&bp, c1_dst);
    }
    if let Some(c2_dst) = ct_out.get_mut(B_MATRIX_LEN..FRODO976_CT_LEN) {
        pack_matrix(&c, c2_dst);
    }

    zeroize_u16(&mut bp);
    zeroize_u16(&mut c);

    // 5. ss = SHAKE256(c1 || c2 || k, 24).
    derive_secret(ct_out, &k, ss_out);
    zeroize_bytes(&mut k);
}

/// Decapsulate `ct` under `sk` with constant-time Fujisaki-Okamoto implicit rejection, writing
/// the 24-byte shared secret into `ss_out` (FrodoKEM Algorithm 14).
pub fn decapsulate_into(
    sk: &[u8; FRODO976_SK_LEN],
    ct: &[u8; FRODO976_CT_LEN],
    ss_out: &mut [u8; FRODO976_SS_LEN],
) {
    decapsulate_internal(sk, ct, ss_out, false);
}

/// Encapsulate to `pk` using `mu`, writing the ciphertext into `ct_out` and returning a
/// domain-separated 32-byte [`SharedSecret`] (`SHAKE256("blaze-frodo976-ss32\0" || ss_24)`)
/// suitable for uniform 256-bit hybrid KEM combiners.
#[must_use]
pub fn encapsulate_ss32_into(
    pk: &[u8; FRODO976_PK_LEN],
    mu: &[u8; FRODO976_ENCAPS_SEED_LEN],
    ct_out: &mut [u8; FRODO976_CT_LEN],
) -> SharedSecret {
    let mut ss24 = [0u8; FRODO976_SS_LEN];
    encapsulate_into(pk, mu, ct_out, &mut ss24);
    let ss32 = expand_ss24_to_ss32(&ss24);
    zeroize_bytes(&mut ss24);
    ss32
}

/// Decapsulate `ct` under `sk` with constant-time implicit rejection and return the
/// domain-separated 32-byte [`SharedSecret`] (`SHAKE256("blaze-frodo976-ss32\0" || ss_24)`).
#[must_use]
pub fn decapsulate_ss32(
    sk: &[u8; FRODO976_SK_LEN],
    ct: &[u8; FRODO976_CT_LEN],
) -> SharedSecret {
    let mut ss24 = [0u8; FRODO976_SS_LEN];
    decapsulate_into(sk, ct, &mut ss24);
    let ss32 = expand_ss24_to_ss32(&ss24);
    zeroize_bytes(&mut ss24);
    ss32
}

// ---------------------------------------------------------------------------
// Typed wrapper structs
// ---------------------------------------------------------------------------

/// FrodoKEM-976-SHAKE public key (`15_632` bytes: `seed_A || Pack(B)`).
#[derive(Clone, Eq)]
pub struct Frodo976PublicKey {
    bytes: [u8; FRODO976_PK_LEN],
}

impl PartialEq for Frodo976PublicKey {
    fn eq(&self, other: &Self) -> bool {
        crate::ct_eq(&self.bytes, &other.bytes)
    }
}

impl Frodo976PublicKey {
    /// Construct a zeroed output buffer for key generation or encapsulation.
    #[inline]
    #[must_use]
    pub const fn zeroed() -> Self {
        Self { bytes: [0u8; FRODO976_PK_LEN] }
    }

    /// Copy a fixed-size wire buffer.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: &[u8; FRODO976_PK_LEN]) -> Self {
        Self { bytes: *bytes }
    }

    /// Decode the fixed-size wire representation, rejecting any other length.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, FrodoError> {
        let bytes = crate::wire_bytes(bytes, |expected, got| {
            FrodoError::InvalidLength { expected, got }
        })?;
        Ok(Self { bytes })
    }

    /// Borrow the wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; FRODO976_PK_LEN] {
        &self.bytes
    }

    /// Mutably borrow the wire buffer.
    #[inline]
    pub fn as_bytes_mut(&mut self) -> &mut [u8; FRODO976_PK_LEN] {
        &mut self.bytes
    }

    /// Encapsulate a raw 24-byte shared secret into `ct_out` and `ss_out`.
    pub fn encapsulate_into(
        &self,
        mu: &[u8; FRODO976_ENCAPS_SEED_LEN],
        ct_out: &mut Frodo976Ciphertext,
        ss_out: &mut [u8; FRODO976_SS_LEN],
    ) {
        encapsulate_into(&self.bytes, mu, &mut ct_out.bytes, ss_out);
    }

    /// Encapsulate a domain-separated 32-byte [`SharedSecret`] into `ct_out`.
    #[must_use]
    pub fn encapsulate_ss32_into(
        &self,
        mu: &[u8; FRODO976_ENCAPS_SEED_LEN],
        ct_out: &mut Frodo976Ciphertext,
    ) -> SharedSecret {
        encapsulate_ss32_into(&self.bytes, mu, &mut ct_out.bytes)
    }
}

impl fmt::Debug for Frodo976PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Frodo976PublicKey")
            .field("len", &FRODO976_PK_LEN)
            .finish()
    }
}

/// FrodoKEM-976-SHAKE secret key (`31_296` bytes: `s || pk || S^T || pkh`).
///
/// Redacts itself in `Debug` and zeroizes its entire backing array on `Drop`.
pub struct Frodo976SecretKey {
    bytes: [u8; FRODO976_SK_LEN],
}

impl Frodo976SecretKey {
    /// Construct a zeroed output buffer for key generation or encapsulation.
    #[inline]
    #[must_use]
    pub const fn zeroed() -> Self {
        Self { bytes: [0u8; FRODO976_SK_LEN] }
    }

    /// Copy a fixed-size wire buffer.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: &[u8; FRODO976_SK_LEN]) -> Self {
        Self { bytes: *bytes }
    }

    /// Decode the fixed-size wire representation, rejecting any other length.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, FrodoError> {
        let bytes = crate::wire_bytes(bytes, |expected, got| {
            FrodoError::InvalidLength { expected, got }
        })?;
        Ok(Self { bytes })
    }

    /// Borrow the wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; FRODO976_SK_LEN] {
        &self.bytes
    }

    /// Mutably borrow the wire buffer.
    #[inline]
    pub fn as_bytes_mut(&mut self) -> &mut [u8; FRODO976_SK_LEN] {
        &mut self.bytes
    }

    /// Decapsulate `ct` into the raw 24-byte shared secret `ss_out`.
    pub fn decapsulate_into(
        &self,
        ct: &Frodo976Ciphertext,
        ss_out: &mut [u8; FRODO976_SS_LEN],
    ) {
        decapsulate_into(&self.bytes, &ct.bytes, ss_out);
    }

    /// Decapsulate `ct` into a domain-separated 32-byte [`SharedSecret`].
    #[must_use]
    pub fn decapsulate_ss32(&self, ct: &Frodo976Ciphertext) -> SharedSecret {
        decapsulate_ss32(&self.bytes, &ct.bytes)
    }
}

impl core::fmt::Debug for Frodo976SecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Frodo976SecretKey([REDACTED])")
    }
}

impl Drop for Frodo976SecretKey {
    fn drop(&mut self) {
        crate::zeroize_bytes(&mut self.bytes);
    }
}

/// FrodoKEM-976-SHAKE ciphertext (`15_744` bytes: `Pack(B') || Pack(C)`).
#[derive(Clone, Eq)]
pub struct Frodo976Ciphertext {
    bytes: [u8; FRODO976_CT_LEN],
}

impl PartialEq for Frodo976Ciphertext {
    fn eq(&self, other: &Self) -> bool {
        crate::ct_eq(&self.bytes, &other.bytes)
    }
}

impl Frodo976Ciphertext {
    /// Construct a zeroed output buffer for key generation or encapsulation.
    #[inline]
    #[must_use]
    pub const fn zeroed() -> Self {
        Self { bytes: [0u8; FRODO976_CT_LEN] }
    }

    /// Copy a fixed-size wire buffer.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: &[u8; FRODO976_CT_LEN]) -> Self {
        Self { bytes: *bytes }
    }

    /// Decode the fixed-size wire representation, rejecting any other length.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, FrodoError> {
        let bytes = crate::wire_bytes(bytes, |expected, got| {
            FrodoError::InvalidLength { expected, got }
        })?;
        Ok(Self { bytes })
    }

    /// Borrow the wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; FRODO976_CT_LEN] {
        &self.bytes
    }

    /// Mutably borrow the wire buffer.
    #[inline]
    pub fn as_bytes_mut(&mut self) -> &mut [u8; FRODO976_CT_LEN] {
        &mut self.bytes
    }
}

impl fmt::Debug for Frodo976Ciphertext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Frodo976Ciphertext")
            .field("len", &FRODO976_CT_LEN)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::{
        B_MATRIX_LEN, FRODO976_CT_LEN, FRODO976_ENCAPS_SEED_LEN, FRODO976_KEYGEN_SEED_LEN,
        FRODO976_PK_LEN, FRODO976_SK_LEN, FRODO976_SS_LEN, Frodo976Ciphertext, Frodo976PublicKey,
        Frodo976SecretKey, FrodoError, LEN_K, LEN_MU, LEN_SEED_SE, SK_PKH_OFFSET, SK_PK_OFFSET,
        SK_S_OFFSET, Shake256, ct_eq_packed_u16_mask, decapsulate_internal, decapsulate_into,
        decapsulate_ss32,
        decode, derive_seed_se_and_k, encapsulate_into, encode, expand_ss24_to_ss32, keygen_into,
        shake256,
    };

    #[test]
    fn unsalted_seed_and_key_split_at_192_bits() {
        let mut input = [0x11; 48];
        input[24..].fill(0x22);
        let mut expected = [0u8; 48];
        shake256(&input, &mut expected);
        let mut seed = [0u8; LEN_SEED_SE];
        let mut key = [0u8; LEN_K];
        derive_seed_se_and_k(&[0x11; 24], &[0x22; 24], &mut seed, &mut key);
        assert_eq!(&seed[..], &expected[..24]);
        assert_eq!(&key[..], &expected[24..]);
    }

    #[test]
    fn packed_comparison_checks_both_bytes_of_every_word() {
        let words = [0x1234, 0xabcd];
        let packed = [0x12, 0x34, 0xab, 0xcd];
        assert_eq!(ct_eq_packed_u16_mask(&words, &packed), 0xff);
        assert_eq!(ct_eq_packed_u16_mask(&words, &packed[..3]), 0);
        for i in 0..packed.len() {
            let mut changed = packed;
            changed[i] ^= 1;
            assert_eq!(ct_eq_packed_u16_mask(&words, &changed), 0);
        }
    }

    fn compute_implicit_rejection(
        ct: &[u8; FRODO976_CT_LEN],
        sk: &[u8; FRODO976_SK_LEN],
    ) -> [u8; FRODO976_SS_LEN] {
        let s = sk.get(SK_S_OFFSET..SK_PK_OFFSET).unwrap_or(&[]);
        let mut xof = Shake256::new();
        xof.update(ct);
        xof.update(s);
        let mut expected = [0u8; FRODO976_SS_LEN];
        xof.finalize_xof().read(&mut expected);
        expected
    }

    #[test]
    fn encode_decode_roundtrip() {
        let mut patterns = [[0u8; LEN_MU]; 8];
        patterns[0] = [0x00u8; LEN_MU];
        patterns[1] = [0xFFu8; LEN_MU];
        patterns[2] = [0x55u8; LEN_MU];
        patterns[3] = [0xAAu8; LEN_MU];
        for (i, dst) in patterns[4].iter_mut().enumerate() {
            *dst = u8::try_from(i).unwrap_or(0);
        }
        for (i, dst) in patterns[5].iter_mut().enumerate() {
            *dst = u8::try_from(255 - i * 7).unwrap_or(0);
        }
        shake256(b"frodo976-encode-decode-pat-6", &mut patterns[6]);
        shake256(b"frodo976-encode-decode-pat-7", &mut patterns[7]);

        // Exact noise-free roundtrip and tolerance up to +-(2^12 - 1) = +-4095.
        let noise_levels: [u16; 7] = [
            0,
            1,
            0u16.wrapping_sub(1),
            2048,
            0u16.wrapping_sub(2048),
            4095,
            0u16.wrapping_sub(4095),
        ];

        for pattern in &patterns {
            let encoded = encode(pattern);
            assert_eq!(decode(&encoded), *pattern);

            for &noise in &noise_levels {
                let mut noisy = encoded;
                for val in noisy.iter_mut() {
                    *val = val.wrapping_add(noise);
                }
                assert_eq!(decode(&noisy), *pattern);
            }

            // Mixed per-entry positive and negative noise within +-(2^12 - 1).
            let mut mixed_noisy = encoded;
            for (idx, val) in mixed_noisy.iter_mut().enumerate() {
                let mag = u16::try_from((idx * 63) & 0x0FFF).unwrap_or(0);
                let delta = if (idx & 1) == 0 {
                    mag
                } else {
                    0u16.wrapping_sub(mag)
                };
                *val = val.wrapping_add(delta);
            }
            assert_eq!(decode(&mixed_noisy), *pattern);
        }

        // Boundary check: adding +4096 (= 2^12) crosses the rounding threshold and flips symbol 0 -> 1.
        let zero_encoded = encode(&[0u8; LEN_MU]);
        let mut boundary = zero_encoded;
        boundary[0] = boundary[0].wrapping_add(4096);
        assert_ne!(decode(&boundary), [0u8; LEN_MU]);
    }

    #[test]
    fn frodo976_roundtrip() {
        let mut pk = Frodo976PublicKey::zeroed();
        let mut sk = Frodo976SecretKey::zeroed();
        let mut ct = Frodo976Ciphertext::zeroed();

        for round in 0u8..2 {
            let mut seed = [0u8; FRODO976_KEYGEN_SEED_LEN];
            shake256(&[b'K', round], &mut seed);
            let mut mu = [0u8; FRODO976_ENCAPS_SEED_LEN];
            shake256(&[b'M', round], &mut mu);

            keygen_into(&seed, pk.as_bytes_mut(), sk.as_bytes_mut());

            let mut ss_enc = [0u8; FRODO976_SS_LEN];
            let mut ss_dec = [0u8; FRODO976_SS_LEN];
            pk.encapsulate_into(&mu, &mut ct, &mut ss_enc);
            sk.decapsulate_into(&ct, &mut ss_dec);
            assert_eq!(ss_enc, ss_dec, "raw 24-byte shared secret mismatch");
            assert_ne!(ss_enc, [0u8; FRODO976_SS_LEN]);

            // 32-byte hybrid-ready shared secret path must also agree and match expand(ss_24).
            let mut ct32 = Frodo976Ciphertext::zeroed();
            let ss32_enc = pk.encapsulate_ss32_into(&mu, &mut ct32);
            let ss32_dec = sk.decapsulate_ss32(&ct32);
            assert_eq!(ct, ct32);
            assert_eq!(ss32_enc, ss32_dec);
            assert_eq!(ss32_enc, expand_ss24_to_ss32(&ss_enc));

            // Wrapper from_slice / from_bytes roundtrip and invalid-length checks.
            let pk_copy = crate::ok(Frodo976PublicKey::from_slice(pk.as_bytes()), "valid pk");
            assert_eq!(pk_copy, pk);
            assert_eq!(Frodo976PublicKey::from_bytes(pk.as_bytes()), pk);
            assert_eq!(
                Frodo976PublicKey::from_slice(&[0u8; 32]),
                Err(FrodoError::InvalidLength { expected: FRODO976_PK_LEN, got: 32 })
            );

            let ct_copy = crate::ok(Frodo976Ciphertext::from_slice(ct.as_bytes()), "valid ct");
            assert_eq!(ct_copy, ct);
            assert_eq!(Frodo976Ciphertext::from_bytes(ct.as_bytes()), ct);
            assert_eq!(
                Frodo976Ciphertext::from_slice(&[0u8; 16]),
                Err(FrodoError::InvalidLength { expected: FRODO976_CT_LEN, got: 16 })
            );

            let sk_copy = crate::ok(Frodo976SecretKey::from_slice(sk.as_bytes()), "valid sk");
            assert_eq!(sk_copy.as_bytes(), sk.as_bytes());
            assert_eq!(
                Frodo976SecretKey::from_slice(&[0u8; 16]).unwrap_err(),
                FrodoError::InvalidLength { expected: FRODO976_SK_LEN, got: 16 }
            );
            assert_eq!(format!("{sk:?}"), "Frodo976SecretKey([REDACTED])");
        }
    }

    #[test]
    fn frodo976_corrupted_ciphertext_implicit_rejection() {
        let mut seed = [0u8; FRODO976_KEYGEN_SEED_LEN];
        shake256(b"frodo976-implicit-reject-seed", &mut seed);
        let mut mu = [0u8; FRODO976_ENCAPS_SEED_LEN];
        shake256(b"frodo976-implicit-reject-mu", &mut mu);

        let mut pk = Frodo976PublicKey::zeroed();
        let mut sk = Frodo976SecretKey::zeroed();
        let mut ct = Frodo976Ciphertext::zeroed();
        keygen_into(&seed, pk.as_bytes_mut(), sk.as_bytes_mut());

        let mut ss_honest = [0u8; FRODO976_SS_LEN];
        encapsulate_into(pk.as_bytes(), &mu, ct.as_bytes_mut(), &mut ss_honest);
        let ss32_honest = expand_ss24_to_ss32(&ss_honest);

        // Flip 1 bit in c1 (start and middle) and in c2 (start and end).
        let flip_positions: [(usize, u8); 4] = [
            (0, 0x01),
            (B_MATRIX_LEN / 2, 0x80),
            (B_MATRIX_LEN, 0x01),
            (FRODO976_CT_LEN - 1, 0x01),
        ];

        for (pos, mask) in flip_positions {
            let mut ct_bad = ct.clone();
            if let Some(byte) = ct_bad.as_bytes_mut().get_mut(pos) {
                *byte ^= mask;
            }
            let expected_reject = compute_implicit_rejection(ct_bad.as_bytes(), sk.as_bytes());

            let mut ss_bad = [0u8; FRODO976_SS_LEN];
            decapsulate_into(sk.as_bytes(), ct_bad.as_bytes(), &mut ss_bad);
            assert_eq!(ss_bad, expected_reject);
            assert_ne!(ss_bad, ss_honest);

            let ss32_bad = decapsulate_ss32(sk.as_bytes(), ct_bad.as_bytes());
            assert_eq!(ss32_bad, expand_ss24_to_ss32(&expected_reject));
            assert_ne!(ss32_bad, ss32_honest);
        }
    }

    #[test]
    fn frodo976_planted_bug_detection() {
        let mut seed = [0u8; FRODO976_KEYGEN_SEED_LEN];
        shake256(b"frodo976-planted-bug-seed", &mut seed);
        let mut mu = [0u8; FRODO976_ENCAPS_SEED_LEN];
        shake256(b"frodo976-planted-bug-mu", &mut mu);

        let mut pk = Frodo976PublicKey::zeroed();
        let mut sk = Frodo976SecretKey::zeroed();
        let mut ct = Frodo976Ciphertext::zeroed();
        keygen_into(&seed, pk.as_bytes_mut(), sk.as_bytes_mut());

        let mut ss_honest = [0u8; FRODO976_SS_LEN];
        encapsulate_into(pk.as_bytes(), &mu, ct.as_bytes_mut(), &mut ss_honest);

        // Planted bug 1: flip the LSB of C[0, 0] (big-endian low byte at B_MATRIX_LEN + 1).
        // Because +-1 is far below the +-4095 decoding threshold, Decode(M) still recovers the
        // exact honest mu', so ONLY the Fujisaki-Okamoto re-encryption check detects tampering.
        let mut ct_tampered = ct.clone();
        if let Some(lsb) = ct_tampered.as_bytes_mut().get_mut(B_MATRIX_LEN + 1) {
            *lsb ^= 0x01;
        }
        let expected_reject = compute_implicit_rejection(ct_tampered.as_bytes(), sk.as_bytes());

        let mut ss_checked = [0u8; FRODO976_SS_LEN];
        decapsulate_internal(sk.as_bytes(), ct_tampered.as_bytes(), &mut ss_checked, false);
        assert_eq!(ss_checked, expected_reject);
        assert_ne!(ss_checked, ss_honest);

        let mut ss_planted_bug = [0u8; FRODO976_SS_LEN];
        decapsulate_internal(
            sk.as_bytes(),
            ct_tampered.as_bytes(),
            &mut ss_planted_bug,
            true,
        );
        assert_ne!(
            ss_planted_bug, expected_reject,
            "skipping FO re-encryption check must be caught by implicit-rejection oracle"
        );

        // Planted bug 2: corrupting a byte of `pkh` inside `sk` breaks seedSE'/k' re-derivation
        // and forces decapsulation onto the implicit rejection path.
        let mut sk_corrupt_pkh = Frodo976SecretKey::from_bytes(sk.as_bytes());
        if let Some(pkh_byte) = sk_corrupt_pkh.as_bytes_mut().get_mut(SK_PKH_OFFSET) {
            *pkh_byte ^= 0x40;
        }
        let mut ss_bad_pkh = [0u8; FRODO976_SS_LEN];
        decapsulate_into(sk_corrupt_pkh.as_bytes(), ct.as_bytes(), &mut ss_bad_pkh);
        let expected_reject_orig_ct = compute_implicit_rejection(ct.as_bytes(), sk.as_bytes());
        assert_eq!(ss_bad_pkh, expected_reject_orig_ct);
        assert_ne!(ss_bad_pkh, ss_honest);
    }
}
