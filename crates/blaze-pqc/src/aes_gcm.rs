//! Strictly constant-time bitsliced AES-256-GCM (FIPS 197 + NIST SP 800-38D) and
//! multi-family [`CascadedAead`] (`ChaCha20-Poly1305` ARX wrapped inside `AES-256-GCM` SPN).
//!
//! Pure `#![no_std]`, zero `unsafe`, zero heap allocation, zero panicking indexing, zero integer
//! narrowing `as` casts, zero secret-dependent branches, and **zero lookup tables** (no S-box
//! table, no T-tables, no GHASH tables — even AES-256 key expansion evaluates the algebraic
//! bitsliced $\text{GF}(2^8)$ S-box purely via XOR/AND over 8 bit-planes).
//!
//! # Defense-in-Depth (`CascadedAead`)
//!
//! [`CascadedAead`] derives two independent 256-bit subkeys from a 32-byte master key via the
//! 3-family multi-hash combiner `SHA3-256 ⊕ BLAKE3 ⊕ SHA-256`:
//!
//! - Inner layer: constant-time **ChaCha20-Poly1305** (ARX stream cipher, RFC 8439) under
//!   `K_chacha`.
//! - Outer layer: constant-time **bitsliced AES-256-GCM** (SPN block cipher, NIST SP 800-38D)
//!   under `K_aes`, encrypting the inner ciphertext and authenticating `inner_tag || aad || ct`.
//!
//! Decryption verifies the outer AES-256-GCM tag first in constant time, then the inner Poly1305
//! tag in constant time, and wipes the caller's buffer to zeros on any failure.

use core::fmt;
use core::hint::black_box;

use blaze_blake3::Hasher as Blake3Hasher;
use blaze_sha256::Sha256;

use crate::ct::{
    Choice, ct_eq_bytes, zeroize_bytes, zeroize_u16, zeroize_u32, zeroize_u64, zeroize_u128,
};
use crate::limb::u128_lo;
use crate::sha3::Sha3_256;

/// AES-128 key length in bytes (128 bits).
pub const AES128_KEY_LEN: usize = 16;

/// AES-256 key length in bytes (256 bits).
pub const AES256_KEY_LEN: usize = 32;

/// ChaCha20-Poly1305 key length in bytes (256 bits).
pub const CHACHA20_KEY_LEN: usize = 32;

/// AES-GCM and Cascaded AEAD nonce length in bytes (96 bits).
pub const AES_GCM_NONCE_LEN: usize = 12;

/// AES-GCM authentication tag length in bytes (128 bits).
pub const AES_GCM_TAG_LEN: usize = 16;

/// Cascaded AEAD combined tag length in bytes (16-byte inner Poly1305 tag + 16-byte outer
/// AES-256-GCM tag).
pub const CASCADED_TAG_LEN: usize = 32;

const AES128_ROUNDS: usize = 10;
const AES128_ROUND_KEYS: usize = AES128_ROUNDS + 1;
const AES256_ROUNDS: usize = 14;
const AES256_ROUND_KEYS: usize = AES256_ROUNDS + 1;
const CASCADE_CHACHA_DOMAIN: &[u8] = b"blaze-cascade-chacha-v1";
const CASCADE_AES_DOMAIN: &[u8] = b"blaze-cascade-aes-v1";

/// Returned on AEAD length violations or authentication failure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AesGcmAuthError;

impl fmt::Display for AesGcmAuthError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("blaze-pqc::aes_gcm: authentication tag verification failed")
    }
}

impl core::error::Error for AesGcmAuthError {}

// ---------------------------------------------------------------------------
// 3-Family Multi-Hash Combiner: SHA3-256 ⊕ BLAKE3 ⊕ SHA-256
// ---------------------------------------------------------------------------

/// Length-prefixed 3-family hash combiner (`SHA3-256 ⊕ BLAKE3 ⊕ SHA-256`) over an explicit
/// domain label and an ordered sequence of byte slices.
///
/// Even if two of the three independent hash families (Keccak sponge, BLAKE3 ARX Merkle tree,
/// SHA-256 Merkle-Damgård) were broken, the combined 256-bit output remains pseudorandom as long
/// as the third remains secure.
#[must_use]
pub(crate) fn multi_hash_parts(domain: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let domain_len = u64::try_from(domain.len()).unwrap_or(u64::MAX).to_le_bytes();
    let part_count = u64::try_from(parts.len()).unwrap_or(u64::MAX).to_le_bytes();

    let mut h_sha3 = Sha3_256::new();
    let mut h_blake3 = Blake3Hasher::new();
    let mut h_sha256 = Sha256::new();

    h_sha3.update(&domain_len);
    h_blake3.update(&domain_len);
    h_sha256.update(&domain_len);

    h_sha3.update(domain);
    h_blake3.update(domain);
    h_sha256.update(domain);

    h_sha3.update(&part_count);
    h_blake3.update(&part_count);
    h_sha256.update(&part_count);

    for &part in parts {
        let len_le = u64::try_from(part.len()).unwrap_or(u64::MAX).to_le_bytes();
        h_sha3.update(&len_le);
        h_blake3.update(&len_le);
        h_sha256.update(&len_le);

        h_sha3.update(part);
        h_blake3.update(part);
        h_sha256.update(part);
    }

    let mut d_sha3 = h_sha3.finalize();
    let mut d_blake3 = h_blake3.finalize();
    let mut d_sha256 = h_sha256.finish();

    let mut out = [0u8; 32];
    for (((dst, &a), &b), &c) in out
        .iter_mut()
        .zip(d_sha3.iter())
        .zip(d_blake3.iter())
        .zip(d_sha256.iter())
    {
        *dst = a ^ b ^ c;
    }

    zeroize_bytes(&mut d_sha3);
    zeroize_bytes(&mut d_blake3);
    zeroize_bytes(&mut d_sha256);
    out
}

// ---------------------------------------------------------------------------
// 100% Constant-Time Bitsliced AES-256 (FIPS 197) — ZERO Lookup Tables
// ---------------------------------------------------------------------------

/// Pack 16 state bytes into 8 `u16` bit-planes (`planes[k]` holds bit `k` of all 16 bytes).
#[inline]
fn pack_16(bytes: &[u8; 16]) -> [u16; 8] {
    let mut planes = [0u16; 8];
    let [p0, p1, p2, p3, p4, p5, p6, p7] = &mut planes;
    for (idx, &b) in bytes.iter().enumerate() {
        let shift = u32::try_from(idx).unwrap_or(0);
        let b16 = u16::from(b);
        *p0 |= (b16 & 1) << shift;
        *p1 |= ((b16 >> 1) & 1) << shift;
        *p2 |= ((b16 >> 2) & 1) << shift;
        *p3 |= ((b16 >> 3) & 1) << shift;
        *p4 |= ((b16 >> 4) & 1) << shift;
        *p5 |= ((b16 >> 5) & 1) << shift;
        *p6 |= ((b16 >> 6) & 1) << shift;
        *p7 |= ((b16 >> 7) & 1) << shift;
    }
    planes
}

/// Unpack 8 `u16` bit-planes back into 16 state bytes.
#[inline]
fn unpack_16(planes: &[u16; 8]) -> [u8; 16] {
    let [p0, p1, p2, p3, p4, p5, p6, p7] = *planes;
    let mut out = [0u8; 16];
    for (idx, dst) in out.iter_mut().enumerate() {
        let shift = u32::try_from(idx).unwrap_or(0);
        let [b0, _] = ((p0 >> shift) & 1).to_le_bytes();
        let [b1, _] = ((p1 >> shift) & 1).to_le_bytes();
        let [b2, _] = ((p2 >> shift) & 1).to_le_bytes();
        let [b3, _] = ((p3 >> shift) & 1).to_le_bytes();
        let [b4, _] = ((p4 >> shift) & 1).to_le_bytes();
        let [b5, _] = ((p5 >> shift) & 1).to_le_bytes();
        let [b6, _] = ((p6 >> shift) & 1).to_le_bytes();
        let [b7, _] = ((p7 >> shift) & 1).to_le_bytes();
        *dst = b0
            | (b1 << 1)
            | (b2 << 2)
            | (b3 << 3)
            | (b4 << 4)
            | (b5 << 5)
            | (b6 << 6)
            | (b7 << 7);
    }
    out
}

/// Bitsliced multiplication in `GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)` across 16 bytes
/// in parallel using pure XOR and AND instructions (zero branches, zero tables).
#[inline]
fn gf256_mul_bs(mut a: [u16; 8], b: &[u16; 8]) -> [u16; 8] {
    let mut acc = [0u16; 8];
    let [c0, c1, c2, c3, c4, c5, c6, c7] = &mut acc;
    for &bi in b {
        let [a0, a1, a2, a3, a4, a5, a6, a7] = a;
        *c0 ^= a0 & bi;
        *c1 ^= a1 & bi;
        *c2 ^= a2 & bi;
        *c3 ^= a3 & bi;
        *c4 ^= a4 & bi;
        *c5 ^= a5 & bi;
        *c6 ^= a6 & bi;
        *c7 ^= a7 & bi;

        // Multiply `a` by x mod (x^8 + x^4 + x^3 + x + 1): reduce bit 7 into bits 0, 1, 3, 4.
        let hi = a7;
        a = [hi, a0 ^ hi, a1, a2 ^ hi, a3 ^ hi, a4, a5, a6];
    }
    zeroize_u16(&mut a);
    acc
}

/// Bitsliced squaring in `GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)` (linear in char. 2:
/// 15 XOR gates, zero AND gates).
#[inline]
fn gf256_sq_bs(a: &[u16; 8]) -> [u16; 8] {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = *a;
    // x^8  = x^4 + x^3 + x + 1
    // x^10 = x^6 + x^5 + x^3 + x^2
    // x^12 = x^7 + x^5 + x^3 + x + 1
    // x^14 = x^7 + x^4 + x^3 + x
    [
        a0 ^ a4 ^ a6,
        a4 ^ a6 ^ a7,
        a1 ^ a5,
        a4 ^ a5 ^ a6 ^ a7,
        a2 ^ a4 ^ a7,
        a5 ^ a6,
        a3 ^ a5,
        a6 ^ a7,
    ]
}

/// Bitsliced AES S-box over 16 parallel bytes: multiplicative inverse `x^254` in `GF(2^8)` (4
/// multiplications + 7 squarings, mapping `0 -> 0`) followed by the FIPS 197 §5.1.1 affine map
/// with constant `0x63`.
#[inline]
fn sbox_bs(x: &[u16; 8]) -> [u16; 8] {
    // Reuse a single scratch value for the addition chain ending at 254 = 252 + 2.
    let mut x2 = gf256_sq_bs(x);
    let mut x3 = gf256_mul_bs(x2, x);
    let mut x6 = gf256_sq_bs(&x3);
    let mut b = gf256_sq_bs(&x6);
    b = gf256_mul_bs(b, &x3); // x^15
    b = gf256_sq_bs(&b);
    b = gf256_sq_bs(&b);
    b = gf256_sq_bs(&b); // x^120
    b = gf256_mul_bs(b, &x6);
    b = gf256_sq_bs(&b);
    b = gf256_mul_bs(b, &x2);
    zeroize_u16(&mut x2);
    zeroize_u16(&mut x3);
    zeroize_u16(&mut x6);

    // FIPS 197 §5.1.1 affine map: s_i = b_i ^ b_{i+4} ^ b_{i+5} ^ b_{i+6} ^ b_{i+7} ^ c_i
    // with c = 0x63 = 0b0110_0011 (bits 0, 1, 5, 6 inverted).
    let [b0, b1, b2, b3, b4, b5, b6, b7] = b;
    let out = [
        !(b0 ^ b4 ^ b5 ^ b6 ^ b7),
        !(b1 ^ b5 ^ b6 ^ b7 ^ b0),
        b2 ^ b6 ^ b7 ^ b0 ^ b1,
        b3 ^ b7 ^ b0 ^ b1 ^ b2,
        b4 ^ b0 ^ b1 ^ b2 ^ b3,
        !(b5 ^ b1 ^ b2 ^ b3 ^ b4),
        !(b6 ^ b2 ^ b3 ^ b4 ^ b5),
        b7 ^ b3 ^ b4 ^ b5 ^ b6,
    ];
    zeroize_u16(&mut b);
    out
}

/// Apply the bitsliced AES S-box to all 16 bytes of `state` simultaneously.
#[inline]
fn sub_bytes(state: &mut [u8; 16]) {
    let mut planes = pack_16(state);
    let mut out_planes = sbox_bs(&planes);
    *state = unpack_16(&out_planes);
    zeroize_u16(&mut planes);
    zeroize_u16(&mut out_planes);
}

/// Apply the bitsliced AES S-box to a 4-byte key-schedule word (zero table lookups).
#[inline]
fn sub_word(word: &[u8; 4]) -> [u8; 4] {
    let [a, b, c, d] = *word;
    let mut block = [a, b, c, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    sub_bytes(&mut block);
    let [a, b, c, d, ..] = block;
    let out = [a, b, c, d];
    zeroize_bytes(&mut block);
    out
}

/// FIPS 197 §5.1.2 ShiftRows on column-major 16-byte state.
#[inline]
fn shift_rows(s: &mut [u8; 16]) {
    let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = *s;
    *s = [
        b0, b5, b10, b15, b4, b9, b14, b3, b8, b13, b2, b7, b12, b1, b6, b11,
    ];
}

/// Constant-time multiplication by `x` in `GF(2^8)` mod `0x11b`.
#[inline]
fn xtime(b: u8) -> u8 {
    let hi_mask = black_box(0u8.wrapping_sub(b >> 7));
    (b << 1) ^ (0x1bu8 & hi_mask)
}

/// FIPS 197 §5.1.3 MixColumns on column-major 16-byte state (branchless).
#[inline]
fn mix_columns(s: &mut [u8; 16]) {
    for col in s.chunks_exact_mut(4) {
        let a0 = col.first().copied().unwrap_or(0);
        let a1 = col.get(1).copied().unwrap_or(0);
        let a2 = col.get(2).copied().unwrap_or(0);
        let a3 = col.get(3).copied().unwrap_or(0);
        let t = a0 ^ a1 ^ a2 ^ a3;
        if let Some(d) = col.first_mut() {
            *d = a0 ^ t ^ xtime(a0 ^ a1);
        }
        if let Some(d) = col.get_mut(1) {
            *d = a1 ^ t ^ xtime(a1 ^ a2);
        }
        if let Some(d) = col.get_mut(2) {
            *d = a2 ^ t ^ xtime(a2 ^ a3);
        }
        if let Some(d) = col.get_mut(3) {
            *d = a3 ^ t ^ xtime(a3 ^ a0);
        }
    }
}

#[inline]
fn add_round_key(state: &mut [u8; 16], rk: &[u8; 16]) {
    for (s, &k) in state.iter_mut().zip(rk.iter()) {
        *s ^= k;
    }
}

/// FIPS 197 §5.2. The public key length sets Nk to 4 or 8 words. Only AES-256
/// substitutes an extra word halfway through each set of Nk words.
fn expand_key<const KEY: usize, const WORDS: usize, const KEYS: usize>(
    key: &[u8; KEY],
) -> [[u8; 16]; KEYS] {
    const {
        assert!(WORDS == 4 * KEYS);
        assert!((KEY == AES128_KEY_LEN && KEYS == AES128_ROUND_KEYS)
            || (KEY == AES256_KEY_LEN && KEYS == AES256_ROUND_KEYS));
    }
    const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];
    let nk = KEY / 4;

    let mut w = [[0u8; 4]; WORDS];
    for (dst, chunk) in w.iter_mut().zip(key.chunks_exact(4)) {
        dst.copy_from_slice(chunk);
    }

    for i in nk..WORDS {
        let mut temp = w.get(i - 1).copied().unwrap_or([0u8; 4]);
        if i % nk == 0 {
            let [a, b, c, d] = temp;
            temp = sub_word(&[b, c, d, a]);
            let [first, ..] = &mut temp;
            *first ^= RCON.get(i / nk - 1).copied().unwrap_or(0);
        } else if nk == 8 && i % nk == 4 {
            temp = sub_word(&temp);
        }
        let mut prev = w.get(i - nk).copied().unwrap_or([0u8; 4]);
        if let Some(slot) = w.get_mut(i) {
            let [a, b, c, d] = prev;
            let [e, f, g, h] = temp;
            *slot = [a ^ e, b ^ f, c ^ g, d ^ h];
        }
        zeroize_bytes(&mut prev);
        zeroize_bytes(&mut temp);
    }

    let mut round_keys = [[0u8; 16]; KEYS];
    for (rk, words) in round_keys.iter_mut().zip(w.chunks_exact(4)) {
        for (dst, word) in rk.chunks_exact_mut(4).zip(words) {
            dst.copy_from_slice(word);
        }
    }

    for word in &mut w {
        zeroize_bytes(word);
    }
    round_keys
}

/// FIPS 197 §5.1. The final round omits MixColumns.
fn aes_encrypt_block<const KEYS: usize>(
    round_keys: &[[u8; 16]; KEYS],
    mut state: [u8; 16],
) -> [u8; 16] {
    const { assert!(KEYS == AES128_ROUND_KEYS || KEYS == AES256_ROUND_KEYS) }
    for (round, rk) in round_keys.iter().enumerate() {
        if round != 0 {
            sub_bytes(&mut state);
            shift_rows(&mut state);
            if round + 1 != KEYS {
                mix_columns(&mut state);
            }
        }
        add_round_key(&mut state, rk);
    }
    state
}

// ---------------------------------------------------------------------------
// 100% Constant-Time GHASH over GF(2^128) (NIST SP 800-38D §6.3 - §6.4)
// ---------------------------------------------------------------------------

/// Constant-time multiplication in `GF(2^128)` mod `x^128 + x^7 + x^2 + x + 1`
/// (NIST SP 800-38D Algorithm 1, MSB-first bit ordering).
///
/// Fixed 128 iterations with `black_box`-guarded masks — zero secret branches and zero tables.
fn ghash_mul(x: u128, y: u128) -> u128 {
    const R: u128 = 0xe100_0000_0000_0000_0000_0000_0000_0000;
    let mut z = 0u128;
    let mut v = y;
    for i in 0u32..128 {
        let x_bit = (x >> (127 - i)) & 1;
        let x_mask = black_box(0u128.wrapping_sub(black_box(x_bit)));
        z ^= v & x_mask;

        let lsb = v & 1;
        let r_mask = black_box(0u128.wrapping_sub(black_box(lsb)));
        v = (v >> 1) ^ (R & r_mask);
    }
    zeroize_u128(core::slice::from_mut(&mut v));
    z
}

#[inline]
fn ghash_update_block(acc: &mut u128, h: u128, block: [u8; 16]) {
    *acc = ghash_mul(*acc ^ u128::from_be_bytes(block), h);
}

fn padded_blocks(data: &[u8], mut update: impl FnMut([u8; 16])) {
    let mut chunks = data.chunks_exact(16);
    for chunk in &mut chunks {
        if let Ok(block) = <[u8; 16]>::try_from(chunk) {
            update(block);
        }
    }
    let rem = chunks.remainder();
    if !rem.is_empty() {
        let mut padded = [0u8; 16];
        if let Some(dst) = padded.get_mut(..rem.len()) {
            dst.copy_from_slice(rem);
        }
        update(padded);
    }
}

// GCM reserves 0 and 1. Apply the same byte budget to total AAD by policy.
const GCM_LIMIT: u64 = ((1u64 << 32) - 2) * 16;
const CHACHA_LIMIT: u64 = ((1u64 << 32) - 1) * 64;

struct TagLengths {
    aad: [u8; 8],
    text: [u8; 8],
}

impl TagLengths {
    fn gcm(aad: usize, text: usize, prefix: u64) -> Result<Self, AesGcmAuthError> {
        let aad = u64::try_from(aad).map_err(|_| AesGcmAuthError)?
            .checked_add(prefix).ok_or(AesGcmAuthError)?;
        let text = u64::try_from(text).map_err(|_| AesGcmAuthError)?;
        if aad > GCM_LIMIT || text > GCM_LIMIT {
            return Err(AesGcmAuthError);
        }
        Ok(Self { aad: (aad * 8).to_be_bytes(), text: (text * 8).to_be_bytes() })
    }

    fn chacha(aad: usize, text: usize) -> Result<Self, AesGcmAuthError> {
        let aad = u64::try_from(aad).map_err(|_| AesGcmAuthError)?;
        let text = u64::try_from(text).map_err(|_| AesGcmAuthError)?;
        if text > CHACHA_LIMIT {
            return Err(AesGcmAuthError);
        }
        Ok(Self { aad: aad.to_le_bytes(), text: text.to_le_bytes() })
    }
}

/// Wipe the computed tag on both paths, and the caller's buffer on failure.
fn verify_tag(
    expected: &mut [u8; 16],
    tag: &[u8; 16],
    buf: &mut [u8],
) -> Result<(), AesGcmAuthError> {
    let ok = ct_eq_bytes(expected, tag).declassify_bool();
    zeroize_bytes(expected);
    if !ok {
        zeroize_bytes(buf);
        return Err(AesGcmAuthError);
    }
    Ok(())
}

struct Gcm<const KEYS: usize> {
    round_keys: [[u8; 16]; KEYS],
    h: u128,
}

impl<const KEYS: usize> Gcm<KEYS> {
    /// Encrypt a single 16-byte AES block (used for QUIC RFC 9001 §5.4.3 header protection).
    #[must_use]
    fn encrypt_block(&self, input: [u8; 16]) -> [u8; 16] {
        aes_encrypt_block(&self.round_keys, input)
    }

    #[inline]
    fn make_counter_block(nonce: [u8; AES_GCM_NONCE_LEN], counter: u32) -> [u8; 16] {
        let [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11] = nonce;
        let [c0, c1, c2, c3] = counter.to_be_bytes();
        [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, c0, c1, c2, c3]
    }

    /// GCTR encryption/decryption starting from `inc_32(J0)` (counter = 2).
    fn gctr_in_place(&self, nonce: [u8; AES_GCM_NONCE_LEN], buf: &mut [u8]) {
        for (chunk, counter) in buf.chunks_mut(16).zip(2u32..=u32::MAX) {
            let ctr_block = Self::make_counter_block(nonce, counter);
            let mut keystream = self.encrypt_block(ctr_block);
            for (dst, &ks) in chunk.iter_mut().zip(keystream.iter()) {
                *dst ^= ks;
            }
            zeroize_bytes(&mut keystream);
        }
    }

    /// Compute the 16-byte GCM authentication tag over optional 16-byte AAD prefix + `aad` +
    /// `ciphertext`.
    fn compute_tag(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        prefix_aad: Option<&[u8; 16]>,
        aad: &[u8],
        ciphertext: &[u8],
        lengths: TagLengths,
    ) -> [u8; AES_GCM_TAG_LEN] {
        let mut acc = 0u128;
        if let Some(prefix) = prefix_aad {
            ghash_update_block(&mut acc, self.h, *prefix);
        }
        padded_blocks(aad, |block| ghash_update_block(&mut acc, self.h, block));
        padded_blocks(ciphertext, |block| ghash_update_block(&mut acc, self.h, block));

        let [a0, a1, a2, a3, a4, a5, a6, a7] = lengths.aad;
        let [c0, c1, c2, c3, c4, c5, c6, c7] = lengths.text;
        let len_block = [a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6, c7];
        ghash_update_block(&mut acc, self.h, len_block);

        let mut s = acc.to_be_bytes();
        zeroize_u128(core::slice::from_mut(&mut acc));
        let j0 = Self::make_counter_block(nonce, 1);
        let mut mask = self.encrypt_block(j0);

        let mut tag = [0u8; AES_GCM_TAG_LEN];
        for ((dst, &sb), &mb) in tag.iter_mut().zip(s.iter()).zip(mask.iter()) {
            *dst = sb ^ mb;
        }
        zeroize_bytes(&mut s);
        zeroize_bytes(&mut mask);
        tag
    }

    /// Seal with a unique nonce. Reject oversized inputs before modifying `buf`.
    fn try_seal_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; AES_GCM_TAG_LEN], AesGcmAuthError> {
        let lengths = TagLengths::gcm(aad.len(), buf.len(), 0)?;
        self.gctr_in_place(nonce, buf);
        Ok(self.compute_tag(nonce, None, aad, buf, lengths))
    }

    /// Authenticate `tag` over `(aad, buf)` in constant time; on success, decrypt `buf` in place.
    /// On authentication failure, wipes `buf` to all zeros and returns [`AesGcmAuthError`].
    fn open_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; AES_GCM_TAG_LEN],
    ) -> Result<(), AesGcmAuthError> {
        let lengths = match TagLengths::gcm(aad.len(), buf.len(), 0) {
            Ok(lengths) => lengths,
            Err(error) => {
                zeroize_bytes(buf);
                return Err(error);
            }
        };
        let mut expected = self.compute_tag(nonce, None, aad, buf, lengths);
        verify_tag(&mut expected, tag, buf)?;
        self.gctr_in_place(nonce, buf);
        Ok(())
    }
}

impl<const KEYS: usize> Drop for Gcm<KEYS> {
    fn drop(&mut self) {
        for rk in &mut self.round_keys {
            zeroize_bytes(rk);
        }
        zeroize_u128(core::slice::from_mut(&mut self.h));
    }
}

/// Bitsliced, table-free, constant-time **AES-GCM** (FIPS 197 + NIST SP 800-38D).
///
/// Redacts itself in `Debug` and zeroizes all round keys and the GHASH subkey `H` on `Drop`.
pub struct Aes128Gcm {
    state: Gcm<AES128_ROUND_KEYS>,
}

impl Aes128Gcm {
    /// Expand the key schedule
    /// and GHASH subkey `H = AES_K(0^128)` without any table lookups.
    #[must_use]
    pub fn new(mut key: [u8; AES128_KEY_LEN]) -> Self {
        let mut round_keys = expand_key::<AES128_KEY_LEN, { AES128_ROUND_KEYS * 4 }, AES128_ROUND_KEYS>(&key);
        zeroize_bytes(&mut key);
        let mut h_bytes = aes_encrypt_block(&round_keys, [0u8; 16]);
        let cipher = Self { state: Gcm { round_keys, h: u128::from_be_bytes(h_bytes) } };
        zeroize_bytes(&mut h_bytes);
        for rk in &mut round_keys {
            zeroize_bytes(rk);
        }
        cipher
    }

    /// Encrypt a single 16-byte AES block (used for QUIC RFC 9001 §5.4.3 header protection).
    #[must_use]
    pub fn encrypt_block(&self, input: [u8; 16]) -> [u8; 16] {
        self.state.encrypt_block(input)
    }

    /// Encrypt `buf` in place and return the 16-byte GCM authentication tag.
    /// Never reuse a nonce with this key. Panics before encryption if either
    /// input exceeds 2^36 − 32 bytes.
    #[must_use]
    pub fn seal_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
    ) -> [u8; AES_GCM_TAG_LEN] {
        match self.try_seal_in_place(nonce, aad, buf) {
            Ok(tag) => tag,
            Err(error) => panic!("GCM length limit exceeded: {error:?}"),
        }
    }

    /// Seal with a unique nonce. Reject oversized inputs before modifying `buf`.
    pub fn try_seal_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; AES_GCM_TAG_LEN], AesGcmAuthError> {
        self.state.try_seal_in_place(nonce, aad, buf)
    }

    /// Authenticate `tag` over `(aad, buf)` in constant time; on success, decrypt `buf` in place.
    /// On authentication failure, wipes `buf` to all zeros and returns [`AesGcmAuthError`].
    pub fn open_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; AES_GCM_TAG_LEN],
    ) -> Result<(), AesGcmAuthError> {
        self.state.open_in_place(nonce, aad, buf, tag)
    }
}

impl core::fmt::Debug for Aes128Gcm {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Aes128Gcm([REDACTED])")
    }
}

/// Bitsliced, table-free, constant-time **AES-GCM** (FIPS 197 + NIST SP 800-38D).
///
/// Redacts itself in `Debug` and zeroizes all round keys and the GHASH subkey `H` on `Drop`.
pub struct Aes256Gcm {
    state: Gcm<AES256_ROUND_KEYS>,
}

impl Aes256Gcm {
    /// Expand the key schedule
    /// and GHASH subkey `H = AES_K(0^128)` without any table lookups.
    #[must_use]
    pub fn new(mut key: [u8; AES256_KEY_LEN]) -> Self {
        let mut round_keys = expand_key::<AES256_KEY_LEN, { AES256_ROUND_KEYS * 4 }, AES256_ROUND_KEYS>(&key);
        zeroize_bytes(&mut key);
        let mut h_bytes = aes_encrypt_block(&round_keys, [0u8; 16]);
        let cipher = Self { state: Gcm { round_keys, h: u128::from_be_bytes(h_bytes) } };
        zeroize_bytes(&mut h_bytes);
        for rk in &mut round_keys {
            zeroize_bytes(rk);
        }
        cipher
    }

    /// Encrypt a single 16-byte AES block (used for QUIC RFC 9001 §5.4.3 header protection).
    #[must_use]
    pub fn encrypt_block(&self, input: [u8; 16]) -> [u8; 16] {
        self.state.encrypt_block(input)
    }

    /// Encrypt `buf` in place and return the 16-byte GCM authentication tag.
    /// Never reuse a nonce with this key. Panics before encryption if either
    /// input exceeds 2^36 − 32 bytes.
    #[must_use]
    pub fn seal_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
    ) -> [u8; AES_GCM_TAG_LEN] {
        match self.try_seal_in_place(nonce, aad, buf) {
            Ok(tag) => tag,
            Err(error) => panic!("GCM length limit exceeded: {error:?}"),
        }
    }

    /// Seal with a unique nonce. Reject oversized inputs before modifying `buf`.
    pub fn try_seal_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; AES_GCM_TAG_LEN], AesGcmAuthError> {
        self.state.try_seal_in_place(nonce, aad, buf)
    }

    /// Authenticate `tag` over `(aad, buf)` in constant time; on success, decrypt `buf` in place.
    /// On authentication failure, wipes `buf` to all zeros and returns [`AesGcmAuthError`].
    pub fn open_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; AES_GCM_TAG_LEN],
    ) -> Result<(), AesGcmAuthError> {
        self.state.open_in_place(nonce, aad, buf, tag)
    }
}

impl core::fmt::Debug for Aes256Gcm {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Aes256Gcm([REDACTED])")
    }
}

// ---------------------------------------------------------------------------
// Self-Contained Constant-Time ChaCha20-Poly1305 (RFC 8439) for CascadedAead
// ---------------------------------------------------------------------------

#[inline]
const fn quarter_round(mut a: u32, mut b: u32, mut c: u32, mut d: u32) -> (u32, u32, u32, u32) {
    a = a.wrapping_add(b);
    d = (d ^ a).rotate_left(16);

    c = c.wrapping_add(d);
    b = (b ^ c).rotate_left(12);

    a = a.wrapping_add(b);
    d = (d ^ a).rotate_left(8);

    c = c.wrapping_add(d);
    b = (b ^ c).rotate_left(7);

    (a, b, c, d)
}

#[inline]
fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let [
        k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19,
        k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31,
    ] = *key;
    let [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11] = *nonce;

    let s0: u32 = 0x6170_7865;
    let s1: u32 = 0x3320_646e;
    let s2: u32 = 0x7962_2d32;
    let s3: u32 = 0x6b20_6574;
    let s4 = u32::from_le_bytes([k0, k1, k2, k3]);
    let s5 = u32::from_le_bytes([k4, k5, k6, k7]);
    let s6 = u32::from_le_bytes([k8, k9, k10, k11]);
    let s7 = u32::from_le_bytes([k12, k13, k14, k15]);
    let s8 = u32::from_le_bytes([k16, k17, k18, k19]);
    let s9 = u32::from_le_bytes([k20, k21, k22, k23]);
    let s10 = u32::from_le_bytes([k24, k25, k26, k27]);
    let s11 = u32::from_le_bytes([k28, k29, k30, k31]);
    let s12 = counter;
    let s13 = u32::from_le_bytes([n0, n1, n2, n3]);
    let s14 = u32::from_le_bytes([n4, n5, n6, n7]);
    let s15 = u32::from_le_bytes([n8, n9, n10, n11]);

    let (mut x0, mut x1, mut x2, mut x3) = (s0, s1, s2, s3);
    let (mut x4, mut x5, mut x6, mut x7) = (s4, s5, s6, s7);
    let (mut x8, mut x9, mut x10, mut x11) = (s8, s9, s10, s11);
    let (mut x12, mut x13, mut x14, mut x15) = (s12, s13, s14, s15);

    for _ in 0..10u8 {
        (x0, x4, x8, x12) = quarter_round(x0, x4, x8, x12);
        (x1, x5, x9, x13) = quarter_round(x1, x5, x9, x13);
        (x2, x6, x10, x14) = quarter_round(x2, x6, x10, x14);
        (x3, x7, x11, x15) = quarter_round(x3, x7, x11, x15);

        (x0, x5, x10, x15) = quarter_round(x0, x5, x10, x15);
        (x1, x6, x11, x12) = quarter_round(x1, x6, x11, x12);
        (x2, x7, x8, x13) = quarter_round(x2, x7, x8, x13);
        (x3, x4, x9, x14) = quarter_round(x3, x4, x9, x14);
    }

    let mut words = [
        x0.wrapping_add(s0),
        x1.wrapping_add(s1),
        x2.wrapping_add(s2),
        x3.wrapping_add(s3),
        x4.wrapping_add(s4),
        x5.wrapping_add(s5),
        x6.wrapping_add(s6),
        x7.wrapping_add(s7),
        x8.wrapping_add(s8),
        x9.wrapping_add(s9),
        x10.wrapping_add(s10),
        x11.wrapping_add(s11),
        x12.wrapping_add(s12),
        x13.wrapping_add(s13),
        x14.wrapping_add(s14),
        x15.wrapping_add(s15),
    ];
    let mut out = [0u8; 64];
    for (dst, &w) in out.chunks_exact_mut(4).zip(words.iter()) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    zeroize_u32(&mut words);
    out
}

fn chacha20_xor_from_one(key: &[u8; 32], nonce: &[u8; 12], buf: &mut [u8]) {
    for (chunk, counter) in buf.chunks_mut(64).zip(1u32..=u32::MAX) {
        let mut block = chacha20_block(key, counter, nonce);
        for (dst, &ks) in chunk.iter_mut().zip(block.iter()) {
            *dst ^= ks;
        }
        zeroize_bytes(&mut block);
    }
}

const M44: u64 = (1u64 << 44) - 1;
const M42: u64 = (1u64 << 42) - 1;
const M44_128: u128 = (1u128 << 44) - 1;
const M42_128: u128 = (1u128 << 42) - 1;

struct Poly1305 {
    r: [u64; 3],
    s: [u64; 2],
    pad: [u8; 16],
    h: [u64; 3],
}

impl Drop for Poly1305 {
    fn drop(&mut self) {
        zeroize_u64(&mut self.r);
        zeroize_u64(&mut self.s);
        zeroize_bytes(&mut self.pad);
        zeroize_u64(&mut self.h);
    }
}

impl Poly1305 {
    fn new(mut otk: [u8; 32]) -> Self {
        let [
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, p0, p1, p2, p3,
            p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
        ] = otk;
        zeroize_bytes(&mut otk);

        let lo = u64::from_le_bytes([b0, b1, b2, b3 & 0x0f, b4 & 0xfc, b5, b6, b7 & 0x0f]);
        let hi = u64::from_le_bytes([
            b8 & 0xfc, b9, b10, b11 & 0x0f, b12 & 0xfc, b13, b14, b15 & 0x0f,
        ]);
        let r0 = lo & M44;
        let r1 = ((lo >> 44) | (hi << 20)) & M44;
        let r2 = hi >> 24;
        Self {
            r: [r0, r1, r2],
            s: [r1 * 20, r2 * 20],
            pad: [
                p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
            ],
            h: [0, 0, 0],
        }
    }

    fn update_full_block(&mut self, block: [u8; 16]) {
        let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = block;
        let blo = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
        let bhi = u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15]);

        let [h0, h1, h2] = self.h;
        let h0 = u128::from(h0 + (blo & M44));
        let h1 = u128::from(h1 + (((blo >> 44) | (bhi << 20)) & M44));
        let h2 = u128::from(h2 + ((bhi >> 24) | (1u64 << 40)));

        let [r0, r1, r2] = self.r.map(u128::from);
        let [s1, s2] = self.s.map(u128::from);

        let d0 = h0 * r0 + h1 * s2 + h2 * s1;
        let d1 = h0 * r1 + h1 * r0 + h2 * s2;
        let d2 = h0 * r2 + h1 * r1 + h2 * r0;

        let next_h0_raw = d0 & M44_128;
        let carry0 = d0 >> 44;

        let t1 = d1 + carry0;
        let next_h1_base = t1 & M44_128;
        let carry1 = t1 >> 44;

        let t2 = d2 + carry1;
        let next_h2 = t2 & M42_128;
        let carry2 = t2 >> 42;

        let t0 = next_h0_raw + carry2 * 5;
        let next_h0 = t0 & M44_128;
        let carry3 = t0 >> 44;

        self.h = [u128_lo(next_h0), u128_lo(next_h1_base + carry3), u128_lo(next_h2)];
    }

    fn finish(self) -> [u8; 16] {
        let [mut h0, mut h1, mut h2] = self.h;

        let c1 = h1 >> 44;
        h1 &= M44;
        h2 += c1;

        let c2 = h2 >> 42;
        h2 &= M42;
        h0 += c2 * 5;

        let c3 = h0 >> 44;
        h0 &= M44;
        h1 += c3;

        let c4 = h1 >> 44;
        h1 &= M44;
        h2 += c4;

        // Constant-time conditional subtraction of p = 2^130 - 5 behind black_box barrier.
        let mut g0 = h0.wrapping_add(5);
        let gc0 = g0 >> 44;
        g0 &= M44;

        let mut g1 = h1.wrapping_add(gc0);
        let gc1 = g1 >> 44;
        g1 &= M44;

        let g2 = h2.wrapping_add(gc1);
        let mask = Choice::from_u64_nz(g2 >> 42).mask_u64();

        let f0 = (h0 & !mask) | (g0 & mask);
        let f1 = (h1 & !mask) | (g1 & mask);
        let f2 = (h2 & !mask) | ((g2 & M42) & mask);

        let h_lo = f0 | (f1 << 44);
        let h_hi = (f1 >> 20) | (f2 << 24);
        let [l0, l1, l2, l3, l4, l5, l6, l7] = h_lo.to_le_bytes();
        let [u0, u1, u2, u3, u4, u5, u6, u7] = h_hi.to_le_bytes();
        let h128 = u128::from_le_bytes([
            l0, l1, l2, l3, l4, l5, l6, l7, u0, u1, u2, u3, u4, u5, u6, u7,
        ]);
        let s128 = u128::from_le_bytes(self.pad);
        h128.wrapping_add(s128).to_le_bytes()
    }
}

/// Constant-time **ChaCha20-Poly1305** AEAD (RFC 8439).
///
/// Redacts itself in `Debug` and zeroizes its key on `Drop`.
pub struct ChaCha20Poly1305 {
    key: [u8; CHACHA20_KEY_LEN],
}

impl core::fmt::Debug for ChaCha20Poly1305 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("ChaCha20Poly1305([REDACTED])")
    }
}

impl Drop for ChaCha20Poly1305 {
    fn drop(&mut self) {
        crate::zeroize_bytes(&mut self.key);
    }
}

impl ChaCha20Poly1305 {
    /// Construct a `ChaCha20Poly1305` instance from a 256-bit key.
    #[must_use]
    pub fn new(mut key: [u8; CHACHA20_KEY_LEN]) -> Self {
        let cipher = Self { key };
        zeroize_bytes(&mut key);
        cipher
    }

    /// Compute the 5-byte QUIC header protection mask (RFC 9001 §5.4.4) from a 16-byte sample:
    /// `counter = LE32(sample[0..4])`, `nonce = sample[4..16]`, returning `ChaCha20(key, counter, nonce)[0..5]`.
    #[must_use]
    pub fn quic_header_mask(&self, sample: [u8; 16]) -> [u8; 5] {
        let [a, b, c, d, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11] = sample;
        let counter = u32::from_le_bytes([a, b, c, d]);
        let nonce = [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11];
        let mut block = chacha20_block(&self.key, counter, &nonce);
        let [a, b, c, d, e, ..] = block;
        let mask = [a, b, c, d, e];
        zeroize_bytes(&mut block);
        mask
    }

    fn compute_tag(
        &self,
        nonce: [u8; 12],
        aad: &[u8],
        ciphertext: &[u8],
        lengths: TagLengths,
    ) -> [u8; 16] {
        let mut block0 = chacha20_block(&self.key, 0, &nonce);
        let mut otk = [0u8; 32];
        if let Some(src) = block0.get(..32) {
            otk.copy_from_slice(src);
        }
        zeroize_bytes(&mut block0);

        let mut poly = Poly1305::new(otk);
        zeroize_bytes(&mut otk);
        padded_blocks(aad, |block| poly.update_full_block(block));
        padded_blocks(ciphertext, |block| poly.update_full_block(block));

        let [a0, a1, a2, a3, a4, a5, a6, a7] = lengths.aad;
        let [c0, c1, c2, c3, c4, c5, c6, c7] = lengths.text;
        poly.update_full_block([a0, a1, a2, a3, a4, a5, a6, a7, c0, c1, c2, c3, c4, c5, c6, c7]);
        poly.finish()
    }

    /// Encrypt `buf` in place and return the 16-byte Poly1305 authentication tag.
    /// Never reuse a nonce with this key. Panics before encryption if more than
    /// 2^32 − 1 ChaCha20 blocks are needed.
    #[must_use]
    pub fn seal_in_place(&self, nonce: [u8; 12], aad: &[u8], buf: &mut [u8]) -> [u8; 16] {
        match self.try_seal_in_place(nonce, aad, buf) {
            Ok(tag) => tag,
            Err(error) => panic!("ChaCha20-Poly1305 length limit exceeded: {error:?}"),
        }
    }

    /// Seal with a unique nonce. Reject oversized inputs before modifying `buf`.
    pub fn try_seal_in_place(
        &self,
        nonce: [u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], AesGcmAuthError> {
        let lengths = TagLengths::chacha(aad.len(), buf.len())?;
        chacha20_xor_from_one(&self.key, &nonce, buf);
        Ok(self.compute_tag(nonce, aad, buf, lengths))
    }

    /// Authenticate `tag` over `(aad, buf)` in constant time; on success, decrypt `buf` in place.
    /// On failure, wipes `buf` to all zeros and returns [`AesGcmAuthError`].
    pub fn open_in_place(
        &self,
        nonce: [u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), AesGcmAuthError> {
        let lengths = match TagLengths::chacha(aad.len(), buf.len()) {
            Ok(lengths) => lengths,
            Err(error) => {
                zeroize_bytes(buf);
                return Err(error);
            }
        };
        let mut expected = self.compute_tag(nonce, aad, buf, lengths);
        verify_tag(&mut expected, tag, buf)?;
        chacha20_xor_from_one(&self.key, &nonce, buf);
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Cascaded AEAD: ChaCha20-Poly1305 (ARX) wrapped inside AES-256-GCM (SPN)
// ---------------------------------------------------------------------------

/// Defense-in-depth cascaded AEAD wrapping two independent symmetric cipher families:
///
/// 1. Inner layer: **ChaCha20-Poly1305** (ARX, RFC 8439) keyed by `K_chacha`.
/// 2. Outer layer: **Bitsliced AES-256-GCM** (SPN, NIST SP 800-38D) keyed by `K_aes`.
///
/// Both subkeys are derived from a 32-byte master key via `SHA3-256 ⊕ BLAKE3 ⊕ SHA-256` with
/// distinct domain labels. The 32-byte tag holds `inner_tag (16 B) || outer_tag (16 B)` where
/// `outer_tag` authenticates `inner_tag || aad || outer_ciphertext`.
///
/// Redacts itself in `Debug` and zeroizes both sub-ciphers on `Drop`.
pub struct CascadedAead {
    chacha: ChaCha20Poly1305,
    aes: Aes256Gcm,
}

impl CascadedAead {
    /// Derive independent ChaCha20-Poly1305 and AES-256-GCM subkeys from `master_key` via the
    /// 3-family multi-hash KDF (`SHA3-256 ⊕ BLAKE3 ⊕ SHA-256`).
    #[must_use]
    pub fn new(mut master_key: [u8; 32]) -> Self {
        let mut k_chacha = multi_hash_parts(CASCADE_CHACHA_DOMAIN, &[&master_key]);
        let mut k_aes = multi_hash_parts(CASCADE_AES_DOMAIN, &[&master_key]);
        zeroize_bytes(&mut master_key);
        let cipher = Self {
            chacha: ChaCha20Poly1305::new(k_chacha),
            aes: Aes256Gcm::new(k_aes),
        };
        zeroize_bytes(&mut k_chacha);
        zeroize_bytes(&mut k_aes);
        cipher
    }

    /// Seal with a unique nonce through ChaCha20-Poly1305 then AES-256-GCM.
    /// Return the combined tag `inner_tag || outer_tag`.
    /// Reject oversized inputs before modifying `buf`.
    pub fn try_seal_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; CASCADED_TAG_LEN], AesGcmAuthError> {
        let lengths = TagLengths::gcm(aad.len(), buf.len(), 16)?;
        let mut inner_tag = self.chacha.try_seal_in_place(nonce, aad, buf)?;
        self.aes.state.gctr_in_place(nonce, buf);
        let mut outer_tag = self.aes.state.compute_tag(nonce, Some(&inner_tag), aad, buf, lengths);

        let mut tag = [0u8; CASCADED_TAG_LEN];
        if let Some(dst) = tag.get_mut(..16) {
            dst.copy_from_slice(&inner_tag);
        }
        if let Some(dst) = tag.get_mut(16..32) {
            dst.copy_from_slice(&outer_tag);
        }
        zeroize_bytes(&mut inner_tag);
        zeroize_bytes(&mut outer_tag);
        Ok(tag)
    }

    /// Authenticate and decrypt `buf` in place: verifies the outer AES-256-GCM tag first in
    /// constant time, decrypts the outer layer, verifies the inner ChaCha20-Poly1305 tag in
    /// constant time, and decrypts the inner layer. Wipes `buf` to zeros on any failure.
    pub fn open_in_place(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; CASCADED_TAG_LEN],
    ) -> Result<(), AesGcmAuthError> {
        self.open_in_place_inner(nonce, aad, buf, tag, false, false)
    }

    fn open_in_place_inner(
        &self,
        nonce: [u8; AES_GCM_NONCE_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; CASCADED_TAG_LEN],
        plant_skip_outer: bool,
        plant_skip_inner: bool,
    ) -> Result<(), AesGcmAuthError> {
        let lengths = match TagLengths::gcm(aad.len(), buf.len(), 16) {
            Ok(lengths) => lengths,
            Err(error) => {
                zeroize_bytes(buf);
                return Err(error);
            }
        };
        let (inner, outer) = tag.split_at(AES_GCM_TAG_LEN);
        let (Ok(inner_tag), Ok(outer_tag)) =
            (<&[u8; 16]>::try_from(inner), <&[u8; 16]>::try_from(outer))
        else {
            zeroize_bytes(buf);
            return Err(AesGcmAuthError);
        };

        if !cfg!(test) || !plant_skip_outer {
            let mut expected_outer = self.aes.state.compute_tag(nonce, Some(inner_tag), aad, buf, lengths);
            verify_tag(&mut expected_outer, outer_tag, buf)?;
        }

        self.aes.state.gctr_in_place(nonce, buf);

        if cfg!(test) && plant_skip_inner {
            chacha20_xor_from_one(&self.chacha.key, &nonce, buf);
            return Ok(());
        }
        self.chacha.open_in_place(nonce, aad, buf, inner_tag)
    }
}

impl core::fmt::Debug for CascadedAead {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("CascadedAead([REDACTED])")
    }
}

#[cfg(test)]
mod tests {
    use std::format;
    use std::vec::Vec;

    use super::{
        Aes128Gcm, Aes256Gcm, AesGcmAuthError, CascadedAead, ChaCha20Poly1305, TagLengths,
        sub_bytes, verify_tag,
    };
    use crate::decode_hex;

    #[test]
    fn tag_check_always_wipes_expected_and_only_wipes_failed_payloads() {
        let tag = [0xa5; 16];
        let mut expected = tag;
        let mut payload = [0x5a; 17];
        assert_eq!(verify_tag(&mut expected, &tag, &mut payload), Ok(()));
        assert_eq!(expected, [0; 16]);
        assert_eq!(payload, [0x5a; 17]);

        let mut bad = tag;
        for offset in 0..tag.len() {
            bad[offset] ^= 1;
            expected = tag;
            payload.fill(0x5a);
            assert_eq!(verify_tag(&mut expected, &bad, &mut payload), Err(AesGcmAuthError));
            assert_eq!(expected, [0; 16]);
            assert_eq!(payload, [0; 17]);
            bad[offset] ^= 1;
        }
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn aead_counter_and_aad_limits() {
        let max = (1usize << 36) - 32;
        let Ok(lengths) = TagLengths::gcm(max - 16, max, 16) else {
            panic!("maximum GCM lengths rejected");
        };
        assert_eq!(lengths.aad, ((1u64 << 39) - 256).to_be_bytes());
        assert_eq!(lengths.text, lengths.aad);
        assert!(TagLengths::gcm(max - 15, 0, 16).is_err());
        assert!(TagLengths::gcm(max + 1, 0, 0).is_err());
        assert!(TagLengths::gcm(0, max + 1, 0).is_err());
        assert!(TagLengths::gcm(usize::MAX, 0, 16).is_err());
        let max = (1usize << 38) - 64;
        assert!(TagLengths::chacha(0, max).is_ok());
        assert!(TagLengths::chacha(0, max + 1).is_err());
    }

    #[test]
    fn bitsliced_sbox_and_fips197_aes256_kat() {
        // Spot-check bitsliced S-box against FIPS 197 §5.1.1 Table 4.
        let mut sample = [
            0x00, 0x01, 0x02, 0x03, 0x53, 0x8d, 0x9a, 0xff, 0x10, 0x20, 0x40, 0x80, 0xca, 0xfe,
            0xba, 0xbe,
        ];
        sub_bytes(&mut sample);
        assert_eq!(
            sample,
            [
                0x63, 0x7c, 0x77, 0x7b, 0xed, 0x5d, 0xb8, 0x16, 0xca, 0xb7, 0x09, 0xcd, 0x74, 0xbb,
                0xf4, 0xae,
            ]
        );

        // Official FIPS 197 Appendix C.3 AES-256 block encryption vector.
        let key = decode_hex::<32>(
            b"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
        );
        let pt = decode_hex::<16>(b"00112233445566778899aabbccddeeff");
        let expected_ct = decode_hex::<16>(b"8ea2b7ca516745bfeafc49904b496089");
        assert_eq!(Aes256Gcm::new(key).encrypt_block(pt), expected_ct);
    }

    #[test]
    fn nist_sp800_38d_aes256_gcm_test_cases_13_to_16() {
        // Test Case 13: AES-256-GCM, empty plaintext, empty AAD.
        {
            let key = [0u8; 32];
            let iv = [0u8; 12];
            let expected_tag = decode_hex::<16>(b"530f8afbc74536b9a963b4f1c4cb738b");

            let gcm = Aes256Gcm::new(key);
            assert_eq!(format!("{gcm:?}"), "Aes256Gcm([REDACTED])");
            let mut buf = [];
            let tag = gcm.seal_in_place(iv, b"", &mut buf);
            assert_eq!(tag, expected_tag);
            assert_eq!(gcm.open_in_place(iv, b"", &mut buf, &tag), Ok(()));
        }

        // Test Case 14: AES-256-GCM, 16-byte all-zero plaintext, empty AAD.
        {
            let key = [0u8; 32];
            let iv = [0u8; 12];
            let expected_ct = decode_hex::<16>(b"cea7403d4d606b6e074ec5d3baf39d18");
            let expected_tag = decode_hex::<16>(b"d0d1c8a799996bf0265b98b5d48ab919");

            let gcm = Aes256Gcm::new(key);
            let mut buf = [0u8; 16];
            let tag = gcm.seal_in_place(iv, b"", &mut buf);
            assert_eq!(buf, expected_ct);
            assert_eq!(tag, expected_tag);

            assert_eq!(gcm.open_in_place(iv, b"", &mut buf, &tag), Ok(()));
            assert_eq!(buf, [0u8; 16]);
        }

        // Test Case 15: AES-256-GCM, 64-byte plaintext, empty AAD.
        {
            let key = decode_hex::<32>(
                b"feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308",
            );
            let iv = decode_hex::<12>(b"cafebabefacedbaddecaf888");
            let pt = decode_hex::<64>(
                b"d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72\
                  1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255",
            );
            let expected_ct = decode_hex::<64>(
                b"522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa\
                  8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662898015ad",
            );
            let expected_tag = decode_hex::<16>(b"b094dac5d93471bdec1a502270e3cc6c");

            let gcm = Aes256Gcm::new(key);
            let mut buf = pt;
            let tag = gcm.seal_in_place(iv, b"", &mut buf);
            assert_eq!(buf, expected_ct);
            assert_eq!(tag, expected_tag);

            assert_eq!(gcm.open_in_place(iv, b"", &mut buf, &tag), Ok(()));
            assert_eq!(buf, pt);
        }

        // Test Case 16: AES-256-GCM, 60-byte plaintext, 20-byte AAD.
        {
            let key = decode_hex::<32>(
                b"feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308",
            );
            let iv = decode_hex::<12>(b"cafebabefacedbaddecaf888");
            let pt = decode_hex::<60>(
                b"d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72\
                  1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
            );
            let aad = decode_hex::<20>(b"feedfacedeadbeeffeedfacedeadbeefabaddad2");
            let expected_ct = decode_hex::<60>(
                b"522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa\
                  8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f662",
            );
            let expected_tag = decode_hex::<16>(b"76fc6ece0f4e1768cddf8853bb2d551b");

            let gcm = Aes256Gcm::new(key);
            let mut buf = pt;
            let tag = gcm.seal_in_place(iv, &aad, &mut buf);
            assert_eq!(buf, expected_ct);
            assert_eq!(tag, expected_tag);

            assert_eq!(gcm.open_in_place(iv, &aad, &mut buf, &tag), Ok(()));
            assert_eq!(buf, pt);

            // Tampering with tag must fail and wipe buf to zeros.
            let mut tampered = expected_ct;
            let mut bad_tag = tag;
            bad_tag[15] ^= 0x01;
            assert_eq!(
                gcm.open_in_place(iv, &aad, &mut tampered, &bad_tag),
                Err(AesGcmAuthError)
            );
            assert!(tampered.iter().all(|&b| b == 0));
        }
    }

    #[test]
    fn rfc8439_inner_chacha20_poly1305_kat() {
        let key = decode_hex::<32>(
            b"808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f",
        );
        let nonce = decode_hex::<12>(b"070000004041424344454647");
        let aad = decode_hex::<12>(b"50515253c0c1c2c3c4c5c6c7");
        let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
        let expected_ct = decode_hex::<114>(
            b"d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6\
              3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36\
              92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc\
              3ff4def08e4b7a9de576d26586cec64b6116",
        );
        let expected_tag = decode_hex::<16>(b"1ae10b594f09e26a7e902ecbd0600691");

        let cc = ChaCha20Poly1305::new(key);
        let mut buf = *pt;
        let tag = cc.seal_in_place(nonce, &aad, &mut buf);
        assert_eq!(buf, expected_ct);
        assert_eq!(tag, expected_tag);
        assert_eq!(cc.open_in_place(nonce, &aad, &mut buf, &tag), Ok(()));
        assert_eq!(&buf, pt);
    }

    #[test]
    fn fips197_and_nist_sp800_38d_aes128_gcm_kat() {
        // FIPS 197 Appendix C.1 AES-128 block encryption vector.
        let key = decode_hex::<16>(b"000102030405060708090a0b0c0d0e0f");
        let pt = decode_hex::<16>(b"00112233445566778899aabbccddeeff");
        let expected_ct = decode_hex::<16>(b"69c4e0d86a7b0430d8cdb78070b4c55a");
        let aes = Aes128Gcm::new(key);
        assert_eq!(format!("{aes:?}"), "Aes128Gcm([REDACTED])");
        assert_eq!(aes.encrypt_block(pt), expected_ct);

        // NIST SP 800-38D Test Case 1: AES-128-GCM, empty plaintext, empty AAD.
        {
            let gcm = Aes128Gcm::new([0u8; 16]);
            let mut buf = [];
            let tag = gcm.seal_in_place([0u8; 12], b"", &mut buf);
            assert_eq!(tag, decode_hex::<16>(b"58e2fccefa7e3061367f1d57a4e7455a"));
            assert_eq!(gcm.open_in_place([0u8; 12], b"", &mut buf, &tag), Ok(()));
        }

        // NIST SP 800-38D Test Case 4: AES-128-GCM, 60-byte plaintext, 20-byte AAD.
        {
            let key = decode_hex::<16>(b"feffe9928665731c6d6a8f9467308308");
            let iv = decode_hex::<12>(b"cafebabefacedbaddecaf888");
            let pt = decode_hex::<60>(
                b"d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72\
                  1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
            );
            let aad = decode_hex::<20>(b"feedfacedeadbeeffeedfacedeadbeefabaddad2");
            let expected_ct = decode_hex::<60>(
                b"42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e\
                  21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091",
            );
            let expected_tag = decode_hex::<16>(b"5bc94fbc3221a5db94fae95ae7121a47");

            let gcm = Aes128Gcm::new(key);
            let mut buf = pt;
            let tag = gcm.seal_in_place(iv, &aad, &mut buf);
            assert_eq!(buf, expected_ct);
            assert_eq!(tag, expected_tag);
            assert_eq!(gcm.open_in_place(iv, &aad, &mut buf, &tag), Ok(()));
            assert_eq!(buf, pt);

            let mut bad = expected_ct;
            let mut bad_tag = tag;
            bad_tag[0] ^= 0x80;
            assert_eq!(gcm.open_in_place(iv, &aad, &mut bad, &bad_tag), Err(AesGcmAuthError));
            assert!(bad.iter().all(|&b| b == 0));
        }
    }

    #[test]
    fn cascaded_aead_round_trip_and_tamper_rejection() {
        let master = [0x42u8; 32];
        let nonce = [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c];
        let aad = b"blaze-pqc-cascaded-header";
        let aead = CascadedAead::new(master);
        assert_eq!(format!("{aead:?}"), "CascadedAead([REDACTED])");

        for len in [0usize, 1, 15, 16, 17, 64, 137] {
            let pt: Vec<u8> = (0..len)
                .map(|i| u8::try_from((i * 31 + 7) & 0xff).unwrap_or(0))
                .collect();
            let mut buf = pt.clone();
            let Ok(tag) = aead.try_seal_in_place(nonce, aad, &mut buf) else {
                panic!("valid input length {len} rejected");
            };
            if len > 0 {
                assert_ne!(buf, pt);
            }
            let ct = buf.clone();

            // Valid open restores plaintext.
            assert_eq!(aead.open_in_place(nonce, aad, &mut buf, &tag), Ok(()));
            assert_eq!(buf, pt);

            // Tamper inner Poly1305 tag -> rejected + wiped.
            let mut bad_inner = tag;
            bad_inner[0] ^= 0x80;
            let mut attempt = ct.clone();
            assert_eq!(
                aead.open_in_place(nonce, aad, &mut attempt, &bad_inner),
                Err(AesGcmAuthError)
            );
            assert!(attempt.iter().all(|&b| b == 0));

            // Tamper outer AES-GCM tag -> rejected + wiped.
            let mut bad_outer = tag;
            bad_outer[31] ^= 0x01;
            let mut attempt = ct.clone();
            assert_eq!(
                aead.open_in_place(nonce, aad, &mut attempt, &bad_outer),
                Err(AesGcmAuthError)
            );
            assert!(attempt.iter().all(|&b| b == 0));

            // Tamper ciphertext -> rejected + wiped.
            if len > 0 {
                let mut attempt = ct.clone();
                attempt[len / 2] ^= 0x04;
                assert_eq!(
                    aead.open_in_place(nonce, aad, &mut attempt, &tag),
                    Err(AesGcmAuthError)
                );
                assert!(attempt.iter().all(|&b| b == 0));
            }

            // Tamper AAD -> rejected + wiped.
            let mut attempt = ct.clone();
            assert_eq!(
                aead.open_in_place(nonce, b"blaze-pqc-cascaded-headeR", &mut attempt, &tag),
                Err(AesGcmAuthError)
            );
            assert!(attempt.iter().all(|&b| b == 0));
        }
    }

    #[test]
    fn cascaded_aead_planted_bug_detection() {
        let aead = CascadedAead::new([0x99u8; 32]);
        let nonce = [0x11u8; 12];
        let aad = b"planted-bug-aad";
        let pt = b"confidential cascaded payload";

        let mut ct = *pt;
        let Ok(tag) = aead.try_seal_in_place(nonce, aad, &mut ct) else {
            panic!("valid input lengths rejected");
        };

        // 1. Tamper outer tag only: honest code rejects; skipping outer check lets inner succeed!
        let mut bad_outer = tag;
        bad_outer[16] ^= 0x01;
        let mut honest_buf = ct;
        assert_eq!(
            aead.open_in_place(nonce, aad, &mut honest_buf, &bad_outer),
            Err(AesGcmAuthError)
        );
        let mut planted_buf = ct;
        assert_eq!(
            aead.open_in_place_inner(nonce, aad, &mut planted_buf, &bad_outer, true, false),
            Ok(())
        );
        assert_eq!(&planted_buf, pt);

        // 2. Tamper inner tag AND recompute matching outer tag (simulating an outer AES-GCM break):
        //    honest code MUST still reject via the independent inner ChaCha20-Poly1305 tag, whereas
        //    skipping inner check accepts!
        let mut forged_inner = [0u8; 16];
        forged_inner.copy_from_slice(&tag[..16]);
        forged_inner[0] ^= 0x01;
        let Ok(lengths) = TagLengths::gcm(aad.len(), ct.len(), 16) else {
            panic!("valid GCM lengths rejected");
        };
        let matching_outer = aead.aes.state.compute_tag(nonce, Some(&forged_inner), aad, &ct, lengths);
        let mut forged_tag = [0u8; 32];
        forged_tag[..16].copy_from_slice(&forged_inner);
        forged_tag[16..32].copy_from_slice(&matching_outer);

        let mut honest_buf = ct;
        assert_eq!(
            aead.open_in_place(nonce, aad, &mut honest_buf, &forged_tag),
            Err(AesGcmAuthError)
        );
        assert!(honest_buf.iter().all(|&b| b == 0));

        let mut planted_buf = ct;
        assert_eq!(
            aead.open_in_place_inner(nonce, aad, &mut planted_buf, &forged_tag, false, true),
            Ok(())
        );
    }
}
