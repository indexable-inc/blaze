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

// Only for types where every bit pattern of the specified length is valid.
macro_rules! wire_codec {
    ($len:ident, $error:ident) => {
        wire_codec!($len, $error, from_bytes);
    };
    ($len:ident, $error:ident, $decode:ident) => {
        /// Decode the fixed-size wire representation, rejecting any other length.
        pub fn $decode(bytes: &[u8]) -> Result<Self, $error> {
            let bytes = bytes.try_into().map_err(|_| $error::InvalidLength {
                expected: $len,
                got: bytes.len(),
            })?;
            Ok(Self { bytes })
        }

        /// Borrow the wire representation.
        #[inline]
        #[must_use]
        pub const fn as_bytes(&self) -> &[u8; $len] {
            &self.bytes
        }
    };
}

// Never format secret contents. For byte-backed secrets, list each field to wipe on drop.
macro_rules! redacted_debug {
    ($name:ident $(, wipe $($field:tt),+)?) => {
        impl core::fmt::Debug for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.write_str(concat!(stringify!($name), "([REDACTED])"))
            }
        }

        $(
            impl Drop for $name {
                fn drop(&mut self) {
                    $($crate::zeroize_bytes(&mut self.$field);)+
                }
            }
        )?
    };
}

// Only the public field is read. The secret label need not name a field.
macro_rules! keypair_debug {
    ($name:ident, $public:ident, $secret:ident) => {
        impl core::fmt::Debug for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_struct(stringify!($name))
                    .field(stringify!($public), &self.$public)
                    .field(stringify!($secret), &"[REDACTED]")
                    .finish()
            }
        }
    };
}

pub mod aes_gcm;
pub mod channel;
pub mod ct;
mod der;
pub mod ed25519_sign;
pub mod frodokem;
pub mod hmac;
pub mod hqc;
pub mod hybrid;
pub mod hybrid_sig;
mod limb;
pub mod mceliece;
pub mod ml_kem;
pub mod mldsa65;
pub mod nist_ecc;
pub mod recommended;
pub mod rsa;
pub mod sha3;
pub mod slh_dsa;
pub mod x25519;

pub use ct::zeroize_bytes;

/// Constant-time byte-slice equality returning `0xFF` when equal (same length and identical bytes)
/// and `0x00` otherwise, without branching on content.
#[inline]
pub(crate) fn ct_eq_mask(a: &[u8], b: &[u8]) -> u8 {
    ct::ct_eq_bytes(a, b).mask_u8()
}

/// Constant-time conditional select into `out`: when `mask == 0xFF`, copies `when_ff`; when
/// `mask == 0x00`, copies `when_00`. Separate optimization barriers obscure the relationship
/// between the masks to discourage lowering the selection to a branch.
#[inline(never)]
pub(crate) fn ct_select_bytes(mask: u8, when_ff: &[u8], when_00: &[u8], out: &mut [u8]) {
    let m = core::hint::black_box(mask);
    let inv = core::hint::black_box(!m);
    for ((dst, &a), &b) in out.iter_mut().zip(when_ff.iter()).zip(when_00.iter()) {
        *dst = (a & m) | (b & inv);
    }
}

/// Constant-time equality comparison for equal-length byte slices.
#[inline(never)]
#[must_use]
pub(crate) fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    ct::ct_eq_bytes(a, b).declassify_bool()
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
