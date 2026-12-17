//! `blaze-frost`: RFC 9591 `FROST(Ed25519, SHA-512)` Threshold Signing and Pedersen Distributed
//! Key Generation (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero third-party
//! dependencies).
//!
//! Produces standard 64-byte RFC 8032 Ed25519 signatures verifiable directly by
//! [`blaze_ed25519::verify`] and any standard Ed25519 verifier.
//!
//! # Architecture
//! - [`group`]: Constant-time Curve25519 prime-order subgroup (`L`-order Edwards25519) point and
//!   scalar arithmetic, strict canonical RFC 8032 point validation rejecting identity, small-order,
//!   and mixed-order elements, and Lagrange interpolation coefficients over distinct non-zero
//!   [`ParticipantId`]s.
//! - [`hash`]: Exact RFC 9591 Section 6.1 domain-separated SHA-512 hash-to-scalar and digest
//!   functions (`H1`..`H5`) with context string `"FROST-ED25519-SHA512-v1"`, raw RFC 8032
//!   challenge `H2(R || PK || msg)`, and Pedersen DKG challenge `HDKG`.
//! - [`keys`]: Zeroize-on-drop secret key types ([`SigningShare`], [`KeyPackage`]), public
//!   [`PublicKeyPackage`], and Feldman [`VerifiableSecretSharingCommitment`].
//! - [`dkg`]: 3-round zero-single-owner Pedersen Distributed Key Generation with Schnorr
//!   proof-of-knowledge and Feldman VSS share verification.
//! - [`dealer`]: Deterministic trusted-dealer key generation and secret splitting for tests and
//!   offline ceremonies.
//! - [`signing`]: 2-round FROST threshold signing with single-use consumed-by-value
//!   [`SigningNonces`] (callers must supply fresh entropy per commitment), per-share verification
//!   with exact cheater blame ([`FrostError::InvalidSignatureShare`]), and final RFC 8032
//!   cross-verification via [`blaze_ed25519::verify`].

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(
    blaze::sans_io_core,
    blaze::std_use,
    blaze::implicit_allocator,
    blaze::process_static,
    blaze::as_cast
)]

pub mod dealer;
pub mod dkg;
pub mod group;
pub mod hash;
pub mod keys;
pub mod signing;

#[cfg(test)]
mod tests;

use core::fmt;
use core::num::NonZeroU16;

pub use dealer::{DealerKeygenOutput, trusted_dealer_keygen, trusted_dealer_split};
pub use dkg::{
    ProofOfKnowledge, Round1Package, Round1SecretPackage, Round2Package, Round2Packages,
    Round2SecretPackage,
};
pub use group::{GROUP_ORDER_L, GroupElement, Scalar, lagrange_coefficient};
pub use hash::CONTEXT_STRING;
pub use keys::{
    KeyPackage, PublicKeyPackage, SigningShare, VerifiableSecretSharingCommitment, VerifyingShare,
    VerifyingShareEntry,
};
pub use signing::{
    Signature, SignatureShare, SigningCommitments, SigningNonces, SigningPackage, aggregate,
    commit, sign, verify_signature_share,
};

/// Maximum number of participants supported in a zero-allocation `#![no_std]` FROST group.
pub const MAX_PARTICIPANTS: usize = 32;

/// Minimum threshold `t` for a FROST signing group (RFC 9591 Section 5).
pub const MIN_THRESHOLD: u16 = 2;

/// Encoded byte length of a compressed Edwards25519 group element (`Ne = 32`).
pub const ELEMENT_LEN: usize = 32;

/// Encoded byte length of a canonical Edwards25519 scalar (`Ns = 32`).
pub const SCALAR_LEN: usize = 32;

/// Encoded byte length of a standard RFC 8032 Ed25519 signature (`R || z`).
pub const SIGNATURE_LEN: usize = 64;

/// A validated non-zero FROST participant identifier (`1..=65535`).
///
/// Storing [`NonZeroU16`] makes a zero participant identifier (which would leak the secret
/// polynomial's constant term `f(0)`) unrepresentable by construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParticipantId(NonZeroU16);

impl ParticipantId {
    /// Constructs a participant identifier from a non-zero `u16`.
    pub const fn new(raw: u16) -> Result<Self, FrostError> {
        match NonZeroU16::new(raw) {
            Some(nz) => Ok(Self(nz)),
            None => Err(FrostError::ZeroParticipantId),
        }
    }

    /// Wraps an already non-zero `u16`.
    #[must_use]
    pub const fn from_non_zero(id: NonZeroU16) -> Self {
        Self(id)
    }

    /// Returns the raw non-zero `u16` value.
    #[must_use]
    pub const fn get(self) -> u16 {
        self.0.get()
    }

    /// Converts this identifier into its corresponding non-zero Edwards25519 scalar.
    #[must_use]
    pub const fn to_scalar(self) -> Scalar {
        Scalar::from_u16(self.0.get())
    }

    /// Serializes this identifier as a 32-byte little-endian scalar per RFC 9591 Section 4.1.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; SCALAR_LEN] {
        self.to_scalar().to_bytes()
    }
}

impl fmt::Display for ParticipantId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0.get())
    }
}

/// Lossless, typed error surface for every FROST group, DKG, dealer, and signing failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrostError {
    /// Invalid threshold or participant count (`min_signers < 2`, `min_signers > max_signers`, or
    /// `max_signers > MAX_PARTICIPANTS`).
    InvalidParameters { min_signers: u16, max_signers: u16 },
    /// Participant identifier 0 is forbidden (it evaluates a Shamir polynomial at the secret `f(0)`).
    ZeroParticipantId,
    /// The same participant identifier appeared more than once in a participant or package list.
    DuplicateParticipant(ParticipantId),
    /// Expected participant identifier was not found in the active signing set or key package.
    UnknownParticipant(ParticipantId),
    /// Participant or commitment slice exceeded [`MAX_PARTICIPANTS`].
    TooManyParticipants { max: usize, actual: usize },
    /// Fewer than `min_signers` participants committed or signed.
    InsufficientSigners { required: u16, actual: usize },
    /// Number of signature shares did not match the number of signing commitments.
    ShareCountMismatch { expected: usize, actual: usize },
    /// A 32-byte point failed strict canonical RFC 8032 decoding (`y >= p`, off-curve, or `-0`).
    InvalidPointEncoding,
    /// A group element decoded to or evaluated to the Edwards25519 identity element.
    IdentityElement,
    /// A group element lies in the 8-element cofactor torsion subgroup (`[8]P == O`).
    SmallOrderElement,
    /// A group element has a non-trivial torsion component (`[L]P != O`).
    NonPrimeOrderElement,
    /// A 32-byte scalar encoding was not strictly below the prime group order `L`.
    InvalidScalarEncoding,
    /// A secret scalar or signing share was zero.
    ZeroSecret,
    /// A derived hiding or binding nonce was zero.
    ZeroNonce,
    /// Caller-supplied signing entropy was degenerate (identical 32-byte hiding and binding halves).
    InvalidEntropy,
    /// A DKG Round 1 Schnorr proof-of-knowledge failed verification for `culprit`.
    InvalidProofOfKnowledge { culprit: ParticipantId },
    /// A DKG Round 1 package carried the wrong number of Feldman VSS commitments.
    InvalidVssCommitmentCount { sender: ParticipantId, expected: usize, actual: usize },
    /// A DKG Round 2 share failed Feldman VSS verification against the sender's commitments.
    InvalidVssShare { sender: ParticipantId, recipient: ParticipantId },
    /// Wrong number of DKG Round 1 packages for `max_signers - 1` peers.
    InvalidRound1PackageCount { expected: usize, actual: usize },
    /// Wrong number of DKG Round 2 packages for `max_signers - 1` peers.
    InvalidRound2PackageCount { expected: usize, actual: usize },
    /// A DKG Round 2 package was addressed to a different participant than the caller.
    WrongRecipient { expected: ParticipantId, actual: ParticipantId },
    /// A DKG Round 2 package sender did not match the peer set from Round 1.
    MissingRound1Package(ParticipantId),
    /// The Round 1 packages passed to DKG Round 3 did not match the Round 1 transcript verified
    /// during Round 2.
    TranscriptMismatch,
    /// A signer's own commitments in [`SigningPackage`] did not match its [`SigningNonces`].
    CommitmentMismatch(ParticipantId),
    /// The aggregated group commitment `R = sum(D_i + rho_i * E_i)` evaluated to the identity.
    IdentityGroupCommitment,
    /// Participant `culprit` produced a signature share failing `[z_i]G == D_i + [rho_i]E_i + [lambda_i * c]Y_i`.
    InvalidSignatureShare { culprit: ParticipantId },
    /// Final aggregated signature failed strict RFC 8032 [`blaze_ed25519::verify`] cross-check.
    Ed25519VerificationFailed(blaze_ed25519::Refused),
}

impl fmt::Display for FrostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FrostError::InvalidParameters { min_signers, max_signers } => write!(
                f,
                "FROST: invalid threshold parameters (min_signers={min_signers}, max_signers={max_signers}, max_supported={MAX_PARTICIPANTS})"
            ),
            FrostError::ZeroParticipantId => {
                f.write_str("FROST: participant identifier 0 is invalid")
            }
            FrostError::DuplicateParticipant(id) => {
                write!(f, "FROST: duplicate participant identifier {id}")
            }
            FrostError::UnknownParticipant(id) => {
                write!(f, "FROST: unknown participant identifier {id}")
            }
            FrostError::TooManyParticipants { max, actual } => {
                write!(f, "FROST: too many participants ({actual} exceeds maximum {max})")
            }
            FrostError::InsufficientSigners { required, actual } => {
                write!(f, "FROST: insufficient signers ({actual} provided, need at least {required})")
            }
            FrostError::ShareCountMismatch { expected, actual } => {
                write!(f, "FROST: signature share count mismatch (expected {expected}, got {actual})")
            }
            FrostError::InvalidPointEncoding => {
                f.write_str("FROST: point encoding is not a canonical RFC 8032 Edwards25519 point")
            }
            FrostError::IdentityElement => {
                f.write_str("FROST: identity element is forbidden in the FROST prime-order group")
            }
            FrostError::SmallOrderElement => {
                f.write_str("FROST: small-order Edwards25519 point is forbidden")
            }
            FrostError::NonPrimeOrderElement => {
                f.write_str("FROST: mixed-order Edwards25519 point is not in the prime-order subgroup")
            }
            FrostError::InvalidScalarEncoding => {
                f.write_str("FROST: scalar encoding is not strictly below group order L")
            }
            FrostError::ZeroSecret => f.write_str("FROST: secret scalar must be non-zero"),
            FrostError::ZeroNonce => f.write_str("FROST: signing nonce must be non-zero"),
            FrostError::InvalidEntropy => f.write_str(
                "FROST: signing entropy halves for hiding and binding nonces must be distinct",
            ),
            FrostError::InvalidProofOfKnowledge { culprit } => {
                write!(f, "FROST DKG: invalid Round 1 proof-of-knowledge from participant {culprit}")
            }
            FrostError::InvalidVssCommitmentCount { sender, expected, actual } => write!(
                f,
                "FROST DKG: participant {sender} sent {actual} VSS commitments (expected {expected})"
            ),
            FrostError::InvalidVssShare { sender, recipient } => write!(
                f,
                "FROST DKG: Feldman VSS share from participant {sender} to {recipient} failed verification"
            ),
            FrostError::InvalidRound1PackageCount { expected, actual } => write!(
                f,
                "FROST DKG: expected {expected} Round 1 peer packages, got {actual}"
            ),
            FrostError::InvalidRound2PackageCount { expected, actual } => write!(
                f,
                "FROST DKG: expected {expected} Round 2 peer packages, got {actual}"
            ),
            FrostError::WrongRecipient { expected, actual } => write!(
                f,
                "FROST DKG: Round 2 package addressed to participant {actual}, expected {expected}"
            ),
            FrostError::MissingRound1Package(id) => {
                write!(f, "FROST DKG: missing Round 1 package for participant {id}")
            }
            FrostError::TranscriptMismatch => f.write_str(
                "FROST DKG: Round 1 packages in part3 do not match the transcript verified in part2",
            ),
            FrostError::CommitmentMismatch(id) => {
                write!(f, "FROST: signing commitment mismatch for participant {id}")
            }
            FrostError::IdentityGroupCommitment => {
                f.write_str("FROST: group commitment R evaluated to the identity element")
            }
            FrostError::InvalidSignatureShare { culprit } => {
                write!(f, "FROST: invalid signature share from culprit participant {culprit}")
            }
            FrostError::Ed25519VerificationFailed(err) => {
                write!(f, "FROST: aggregated Ed25519 signature failed verification: {err}")
            }
        }
    }
}

impl core::error::Error for FrostError {}
