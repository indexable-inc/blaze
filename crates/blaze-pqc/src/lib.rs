//! Pure `#![no_std]`, zero-`unsafe`, sans-IO post-quantum and hybrid cryptography for blaze.
//!
//! # Modules
//!
//! - [`sha3`]: FIPS 202 Keccak-f\[1600\] — SHA3-256, SHA3-512, SHAKE128, and SHAKE256.
//! - [`x25519`]: RFC 7748 X25519 Diffie-Hellman key agreement over `GF(2^255 - 19)`.
//! - [`ml_kem`]: Complete FIPS 203 ML-KEM-768 and ML-KEM-1024 key encapsulation mechanisms with
//!   strict encapsulation/decapsulation key validation and constant-time implicit rejection.
//! - [`mldsa65`]: Complete FIPS 204 `ML-DSA-65` post-quantum digital signatures (constant-time
//!   Montgomery NTT/INTT, `Decompose`/`MakeHint`/`UseHint`, deterministic & hedged signing, strict
//!   canonical verification).
//! - [`hybrid_sig`]: Hybrid `Ed25519 + ML-DSA-65` composite signatures over the domain-separated
//!   `"blaze-hybrid-sig-v1"` transcript requiring both classical and lattice components to pass.
//! - [`slh_dsa`]: Complete FIPS 205 SLH-DSA-SHAKE-128s stateless hash-based digital signatures
//!   (relying solely on SHAKE256 — zero lattice, ECC, or factoring assumptions).
//! - [`hybrid`]: X-Wing (`draft-connolly-cfrg-xwing-kem`: ML-KEM-768 + X25519), pre-shared key
//!   defense-in-depth mixing ([`hybrid::Psk`] / [`hybrid::mix_psk`]), and hybrid
//!   `Ed25519 + SLH-DSA-SHAKE-128s` signature verification.
//! - [`recommended`]: Opinionated high-level defaults and December 2026 threat-model guidance.
//!
//! # Design invariants
//!
//! - `#![forbid(unsafe_code)]`, zero implicit allocations in core algorithms, zero panicking slice
//!   indexing, zero narrowing `as` casts, and no ambient RNG: every keygen, encapsulation, and
//!   randomized signing call takes explicit caller-supplied seed or entropy bytes.
//! - Secret keys and shared secrets redact themselves in `Debug` and zeroize their backing storage
//!   on `Drop`.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![feature(const_convert, const_trait_impl, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

pub mod aes_gcm;
pub mod channel;
pub mod ct;
pub mod ed25519_sign;
pub mod frodokem;
pub mod hmac;
pub mod hqc;
pub mod hybrid;
pub mod hybrid_sig;
pub mod mceliece;
pub mod ml_kem;
pub mod mldsa65;
pub mod nist_ecc;
pub mod recommended;
pub mod rsa;
pub mod sha3;
pub mod slh_dsa;
pub mod x25519;

/// Overwrite every byte of `bytes` with zero and emit an optimization barrier so the compiler
/// cannot elide the wipe.
#[inline]
pub fn zeroize_bytes(bytes: &mut [u8]) {
    for slot in bytes.iter_mut() {
        *slot = 0;
    }
    core::hint::black_box(bytes);
}

/// Overwrite every `u64` word of `words` with zero with an optimization barrier.
#[inline]
pub(crate) fn zeroize_u64s(words: &mut [u64]) {
    for slot in words.iter_mut() {
        *slot = 0;
    }
    core::hint::black_box(words);
}

/// Constant-time byte-slice equality returning `0xFF` when equal (same length and identical bytes)
/// and `0x00` otherwise, without branching on content.
#[inline(never)]
pub(crate) fn ct_eq_mask(a: &[u8], b: &[u8]) -> u8 {
    if a.len() != b.len() {
        return 0;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    let diff = core::hint::black_box(diff);
    let mask16 = u16::from(diff).wrapping_sub(1) >> 8;
    let [lo, _] = mask16.to_le_bytes();
    core::hint::black_box(lo)
}

/// Constant-time conditional select into `out`: when `mask == 0xFF`, copies `when_ff`; when
/// `mask == 0x00`, copies `when_00`. Uses an optimization barrier on `mask` so LLVM cannot lower
/// the selection back into a secret-dependent branch.
#[inline(never)]
pub(crate) fn ct_select_bytes(mask: u8, when_ff: &[u8], when_00: &[u8], out: &mut [u8]) {
    let m = core::hint::black_box(mask);
    let inv = !m;
    for ((dst, &a), &b) in out.iter_mut().zip(when_ff.iter()).zip(when_00.iter()) {
        *dst = (a & m) | (b & inv);
    }
}

/// Constant-time equality comparison for equal-length byte slices.
#[inline(never)]
#[must_use]
pub(crate) fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    ct_eq_mask(a, b) == 0xff
}

/// Constant-time hex decode helper shared across unit tests.
#[cfg(test)]
pub(crate) fn decode_hex<const N: usize>(hex: &[u8]) -> [u8; N] {
    assert_eq!(hex.len(), N * 2, "hex length mismatch");
    let mut out = [0u8; N];
    let nibble = |b: u8| -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex byte: {b}"),
        }
    };
    for (idx, dst) in out.iter_mut().enumerate() {
        let hi = hex.get(idx * 2).copied().unwrap_or(0);
        let lo = hex.get(idx * 2 + 1).copied().unwrap_or(0);
        *dst = (nibble(hi) << 4) | nibble(lo);
    }
    out
}
