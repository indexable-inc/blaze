//! RFC 9591 Section 6.1 domain-separated SHA-512 hash functions for `FROST(Ed25519, SHA-512)`
//! plus the Pedersen DKG challenge hash.
//!
//! Uses [`blaze_ed25519::sha512::Sha512`] directly so there is one canonical SHA-512
//! implementation in the workspace:
//! - [`h1`] / [`h1_binding_factor`]: RFC 9591 §6.1 `SHA-512(contextString || "rho" || m) mod L`
//! - [`h2`] / [`h2_challenge`]: RFC 9591 §6.1 / RFC 8032 `SHA-512(R || PK || msg) mod L` (no context prefix)
//! - [`h3`] / [`h3_nonce`]: RFC 9591 §6.1 `SHA-512(contextString || "nonce" || m) mod L`
//! - [`h4_message`]: RFC 9591 §6.1 `SHA-512(contextString || "msg" || msg)` (64-byte digest)
//! - [`h5`] / [`h5_commitments`]: RFC 9591 §6.1 `SHA-512(contextString || "com" || encoded_commitments)` (64-byte digest)
//! - [`h_dkg_challenge`]: Pedersen DKG challenge `SHA-512(contextString || "dkg" || id || C_0 || R) mod L`

use blaze_ed25519::sha512::Sha512;

use crate::ParticipantId;
use crate::group::{GroupElement, Scalar, zeroize_bytes};
use crate::signing::SigningCommitments;

/// RFC 9591 Section 6.1 ciphersuite context string for `FROST(Ed25519, SHA-512)`.
pub const CONTEXT_STRING: &[u8] = b"FROST-ED25519-SHA512-v1";

/// RFC 9591 Section 6.1 `H1(m)`: `SHA-512(contextString || "rho" || m) mod L`.
#[must_use]
pub fn h1(input: &[u8]) -> Scalar {
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"rho");
    hasher.update(input);
    let digest = hasher.finalize();
    Scalar::reduce_wide(&digest)
}

/// Computes binding factor `rho_i = H1(group_pk || H4(msg) || H5(commitments) || id)` without
/// allocating an intermediate buffer (RFC 9591 Section 4.4).
#[must_use]
pub(crate) fn h1_binding_factor(rho_input_prefix: &[u8; 160], id: ParticipantId) -> Scalar {
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"rho");
    hasher.update(rho_input_prefix);
    hasher.update(&id.to_bytes());
    let digest = hasher.finalize();
    Scalar::reduce_wide(&digest)
}

/// RFC 9591 Section 6.1 `H2(m)`: raw RFC 8032 `SHA-512(m) mod L` (no `contextString` prefix).
#[must_use]
pub fn h2(input: &[u8]) -> Scalar {
    let mut hasher = Sha512::new();
    hasher.update(input);
    let digest = hasher.finalize();
    Scalar::reduce_wide(&digest)
}

/// RFC 9591 Section 4.6 / RFC 8032 Ed25519 challenge `H2(R || PK || msg) mod L`.
///
/// Matches RFC 8032 byte-for-byte so aggregated FROST signatures verify directly under standard
/// Ed25519 verifiers including [`blaze_ed25519::verify`].
#[must_use]
pub fn h2_challenge(
    group_commitment: &GroupElement,
    group_public_key: &GroupElement,
    message: &[u8],
) -> Scalar {
    let mut hasher = Sha512::new();
    hasher.update(group_commitment.as_bytes());
    hasher.update(group_public_key.as_bytes());
    hasher.update(message);
    let digest = hasher.finalize();
    Scalar::reduce_wide(&digest)
}

/// RFC 9591 Section 6.1 `H3(m)`: `SHA-512(contextString || "nonce" || m) mod L`.
#[must_use]
pub fn h3(input: &[u8]) -> Scalar {
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"nonce");
    hasher.update(input);
    let mut digest = hasher.finalize_and_clear();
    let scalar = Scalar::reduce_wide(&digest);
    zeroize_bytes(&mut digest);
    scalar
}

/// RFC 9591 Section 4.1 `nonce_generate(secret, random_bytes)`:
/// `H3(random_bytes || SerializeScalar(secret))`, zeroizing temporary secret byte buffers.
#[must_use]
pub(crate) fn h3_nonce(random_bytes: &[u8; 32], secret: &Scalar) -> Scalar {
    let mut secret_bytes = secret.to_bytes();
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"nonce");
    hasher.update(random_bytes);
    hasher.update(&secret_bytes);
    zeroize_bytes(&mut secret_bytes);
    let mut digest = hasher.finalize_and_clear();
    let scalar = Scalar::reduce_wide(&digest);
    zeroize_bytes(&mut digest);
    scalar
}

/// RFC 9591 Section 6.1 `H4(msg)`: `SHA-512(contextString || "msg" || msg)`.
#[must_use]
pub fn h4_message(message: &[u8]) -> [u8; 64] {
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"msg");
    hasher.update(message);
    hasher.finalize()
}

/// RFC 9591 Section 6.1 `H5(encoded_commitments)`: `SHA-512(contextString || "com" || encoded)`.
#[must_use]
pub fn h5(encoded_commitments: &[u8]) -> [u8; 64] {
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"com");
    hasher.update(encoded_commitments);
    hasher.finalize()
}

/// Streaming RFC 9591 Section 4.3 + 6.1 `H5(encode_group_commitment_list(commitments))`.
///
/// Expects `commitments` to be sorted in ascending order of [`ParticipantId`] with no duplicates.
#[must_use]
pub(crate) fn h5_commitments(commitments: &[SigningCommitments]) -> [u8; 64] {
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"com");
    for item in commitments {
        hasher.update(&item.identifier.to_bytes());
        hasher.update(item.hiding.as_bytes());
        hasher.update(item.binding.as_bytes());
    }
    hasher.finalize()
}

/// Pedersen DKG Schnorr proof-of-knowledge challenge:
/// `HDKG(SerializeScalar(id) || SerializeElement(C_0) || SerializeElement(R))`.
#[must_use]
pub fn h_dkg_challenge(
    id: ParticipantId,
    commitment_0: &GroupElement,
    r: &GroupElement,
) -> Scalar {
    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"dkg");
    hasher.update(&id.to_bytes());
    hasher.update(commitment_0.as_bytes());
    hasher.update(r.as_bytes());
    let digest = hasher.finalize();
    Scalar::reduce_wide(&digest)
}

/// Deterministically derives a non-zero scalar from an explicit caller-supplied 32-byte CSPRNG
/// `seed`, optional `secret_binding`, and domain separation tag (pure sans-IO; zero ambient RNG).
///
/// Callers MUST supply a fresh, secret, high-entropy CSPRNG `seed` per key-generation ceremony.
#[must_use]
pub(crate) fn derive_nonzero_scalar(
    domain: &[u8],
    seed: &[u8; 32],
    secret_binding: Option<&Scalar>,
    participant: u16,
    index: u32,
) -> Scalar {
    let mut counter = 0u32;
    loop {
        let mut hasher = Sha512::new();
        hasher.update(CONTEXT_STRING);
        hasher.update(b"derive");
        hasher.update(domain);
        hasher.update(seed);
        if let Some(secret) = secret_binding {
            let mut secret_bytes = secret.to_bytes();
            hasher.update(&secret_bytes);
            zeroize_bytes(&mut secret_bytes);
        }
        hasher.update(&participant.to_le_bytes());
        hasher.update(&index.to_le_bytes());
        hasher.update(&counter.to_le_bytes());
        let mut digest = hasher.finalize_and_clear();
        let candidate = Scalar::reduce_wide(&digest);
        zeroize_bytes(&mut digest);
        if !candidate.is_zero() {
            return candidate;
        }
        counter = counter.wrapping_add(1);
    }
}
