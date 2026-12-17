//! RFC 9591 2-round FROST (`FROST(Ed25519, SHA-512)`) threshold signing and signature aggregation.
//!
//! - **Round 1 ([`commit`])**: Derives hiding and binding nonces via RFC 9591 `H3`, returning
//!   single-use [`SigningNonces`] (non-`Copy`, non-`Clone`, zeroize-on-drop, consumed by value in
//!   [`sign`]) and public [`SigningCommitments`]. Each call requires fresh entropy.
//! - **Round 2 ([`sign`])**: Consumes [`SigningNonces`] by value, verifies the signer's own
//!   commitments in [`SigningPackage`], computes RFC 9591 binding factors `rho_i`, group
//!   commitment `R`, RFC 8032 challenge `c = H2(R || PK || msg)`, Lagrange coefficient `lambda_i`,
//!   and signature share `z_i = d_i + e_i * rho_i + lambda_i * s_i * c mod L`.
//! - **Aggregation & Blame ([`aggregate`])**: Verifies every participant's signature share
//!   individually (`[z_i]G == D_i + [rho_i]E_i + [lambda_i * c]Y_i`), identifying the exact
//!   cheater via [`FrostError::InvalidSignatureShare`], sums `z = sum(z_i) mod L`, formats the
//!   standard 64-byte RFC 8032 Ed25519 signature `(R, z)`, and cross-checks it with
//!   [`blaze_ed25519::verify`].

use core::fmt;
use core::num::NonZeroU16;

use crate::group::{GroupElement, Point, Scalar, SecretScalar, ct_bytes_eq, lagrange_coefficient};
use crate::hash::{h1_binding_factor, h2_challenge, h3_nonce, h4_message, h5_commitments};
use crate::keys::{KeyPackage, PublicKeyPackage, VerifyingShare, participant_slots};
use crate::{FrostError, MAX_PARTICIPANTS, MIN_THRESHOLD, ParticipantId, SCALAR_LEN, SIGNATURE_LEN};

/// Standard 64-byte RFC 8032 Ed25519 signature (`R || z`).
pub type Signature = [u8; SIGNATURE_LEN];

/// Public Round 1 nonce commitments `(D_i, E_i)` published by participant `identifier`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SigningCommitments {
    pub identifier: ParticipantId,
    pub hiding: GroupElement,
    pub binding: GroupElement,
}

/// Single-use secret signing nonces `(d_i, e_i)` generated in Round 1.
///
/// Linear-style safety: neither `Copy` nor `Clone`, redacted in `Debug`, zeroized on `Drop`,
/// and consumed by value by [`sign`] so accidental nonce reuse is a compile-time error.
pub struct SigningNonces {
    identifier: ParticipantId,
    verifying_share: VerifyingShare,
    group_public_key: GroupElement,
    hiding: SecretScalar,
    binding: SecretScalar,
    commitments: SigningCommitments,
}

impl SigningNonces {
    /// Participant identifier owning these nonces.
    #[must_use]
    pub const fn identifier(&self) -> ParticipantId {
        self.identifier
    }

    /// Corresponding public Round 1 commitments `(D_i, E_i)`.
    #[must_use]
    pub const fn commitments(&self) -> SigningCommitments {
        self.commitments
    }
}

impl fmt::Debug for SigningNonces {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningNonces")
            .field("identifier", &self.identifier)
            .field("hiding", &"[REDACTED]")
            .field("binding", &"[REDACTED]")
            .field("commitments", &self.commitments)
            .finish()
    }
}

/// Canonical, sorted, deduplicated set of Round 1 commitments bound to a message for Round 2.
#[derive(Clone, Debug)]
pub struct SigningPackage<'a> {
    commitments: [SigningCommitments; MAX_PARTICIPANTS],
    len: usize,
    message: &'a [u8],
}

impl PartialEq for SigningPackage<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.message == other.message && self.commitments() == other.commitments()
    }
}

impl Eq for SigningPackage<'_> {}

impl<'a> SigningPackage<'a> {
    /// Constructs a validated [`SigningPackage`], sorting commitments in ascending order of
    /// [`ParticipantId`] (RFC 9591 Section 4.3). Requires at least [`MIN_THRESHOLD`] distinct
    /// participants. Signing and aggregation also enforce the group's specific threshold.
    pub fn new(commitments: &[SigningCommitments], message: &'a [u8]) -> Result<Self, FrostError> {
        if commitments.len() < usize::from(MIN_THRESHOLD) {
            return Err(FrostError::InsufficientSigners {
                required: MIN_THRESHOLD,
                actual: commitments.len(),
            });
        }
        let placeholder = SigningCommitments {
            identifier: ParticipantId::from_non_zero(NonZeroU16::MIN),
            hiding: GroupElement::BASEPOINT,
            binding: GroupElement::BASEPOINT,
        };
        let mut buf = [placeholder; MAX_PARTICIPANTS];
        let entries = participant_slots(&mut buf, commitments.len())?;
        entries.copy_from_slice(commitments);
        entries.sort_unstable_by_key(|item| item.identifier);
        for (a, b) in entries.iter().zip(entries.iter().skip(1)) {
            if a.identifier == b.identifier {
                return Err(FrostError::DuplicateParticipant(a.identifier));
            }
        }
        Ok(Self { commitments: buf, len: commitments.len(), message })
    }

    /// Sorted slice of Round 1 commitments.
    #[must_use]
    pub fn commitments(&self) -> &[SigningCommitments] {
        self.commitments.get(..self.len).unwrap_or_default()
    }

    /// Message being signed.
    #[must_use]
    pub const fn message(&self) -> &'a [u8] {
        self.message
    }
}

/// A participant's Round 2 signature share `z_i`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SignatureShare {
    pub identifier: ParticipantId,
    pub share: Scalar,
}

impl SignatureShare {
    /// Serializes `z_i` as 32 little-endian bytes (`SerializeScalar`).
    #[must_use]
    pub const fn to_bytes(&self) -> [u8; SCALAR_LEN] {
        self.share.to_bytes()
    }

    /// Deserializes a canonical signature share strictly below `L`.
    pub const fn from_bytes(
        identifier: ParticipantId,
        bytes: &[u8; SCALAR_LEN],
    ) -> Result<Self, FrostError> {
        match Scalar::from_canonical_bytes(bytes) {
            Ok(share) => Ok(Self { identifier, share }),
            Err(e) => Err(e),
        }
    }
}

/// Round 1 (`commit`): generates single-use [`SigningNonces`] and public [`SigningCommitments`]
/// from 64 bytes of fresh caller-supplied CSPRNG entropy (RFC 9591 Section 5.1).
///
/// # Security Requirement
/// `entropy` MUST be drawn from a cryptographically secure RNG freshly for EVERY signing session.
/// Reusing the same `entropy` with the same `key_package` across two different signing transcripts
/// allows recovery of the participant's secret signing share. Identical 32-byte hiding and binding
/// halves are rejected with [`FrostError::InvalidEntropy`].
pub fn commit(
    key_package: &KeyPackage,
    entropy: &[u8; 64],
) -> Result<(SigningNonces, SigningCommitments), FrostError> {
    let hiding_bytes = entropy.get(..32).ok_or(FrostError::InvalidEntropy)?;
    let binding_bytes = entropy.get(32..).ok_or(FrostError::InvalidEntropy)?;
    let rand_d: &[u8; 32] = hiding_bytes.try_into().map_err(|_| FrostError::InvalidEntropy)?;
    let rand_e: &[u8; 32] = binding_bytes.try_into().map_err(|_| FrostError::InvalidEntropy)?;
    if ct_bytes_eq(rand_d, rand_e) {
        return Err(FrostError::InvalidEntropy);
    }

    let secret = key_package.signing_share().as_scalar();
    let d = SecretScalar::new(h3_nonce(rand_d, secret));
    let e = SecretScalar::new(h3_nonce(rand_e, secret));

    if d.as_scalar().is_zero() | e.as_scalar().is_zero() {
        return Err(FrostError::ZeroNonce);
    }
    let hiding = GroupElement::mul_base(d.as_scalar())?;
    let binding = GroupElement::mul_base(e.as_scalar())?;

    let commitments =
        SigningCommitments { identifier: key_package.identifier(), hiding, binding };
    let nonces = SigningNonces {
        identifier: key_package.identifier(),
        verifying_share: key_package.verifying_share(),
        group_public_key: key_package.group_public_key(),
        hiding: d,
        binding: e,
        commitments,
    };
    Ok((nonces, commitments))
}

/// Computes RFC 9591 Section 4.4 binding factors `rho_i` aligned 1-to-1 with the canonical sorted
/// commitments in `signing_package`.
#[must_use]
pub fn compute_binding_factors(
    group_public_key: &GroupElement,
    signing_package: &SigningPackage<'_>,
) -> [Scalar; MAX_PARTICIPANTS] {
    let commitments = signing_package.commitments();
    let mut prefix = [0u8; 160];
    let bytes = group_public_key.as_bytes().iter().copied()
        .chain(h4_message(signing_package.message()))
        .chain(h5_commitments(commitments));
    for (dst, byte) in prefix.iter_mut().zip(bytes) {
        *dst = byte;
    }

    let mut factors = [Scalar::ZERO; MAX_PARTICIPANTS];
    for (dst, item) in factors.iter_mut().zip(commitments) {
        *dst = h1_binding_factor(&prefix, item.identifier);
    }
    factors
}

/// Computes RFC 9591 Section 4.5 group commitment `R = sum_i (D_i + [rho_i] E_i)`.
pub fn compute_group_commitment(
    signing_package: &SigningPackage<'_>,
    binding_factors: &[Scalar],
) -> Result<GroupElement, FrostError> {
    let commitments = signing_package.commitments();
    if binding_factors.len() < commitments.len() {
        return Err(FrostError::ShareCountMismatch {
            expected: commitments.len(),
            actual: binding_factors.len(),
        });
    }
    let mut acc = Point::IDENTITY;
    for (item, rho) in commitments.iter().zip(binding_factors) {
        let term = item.hiding.to_point().add(&item.binding.to_point().scalar_mul(rho));
        acc = acc.add(&term);
    }
    if acc.is_identity() {
        return Err(FrostError::IdentityGroupCommitment);
    }
    GroupElement::from_prime_order_point(&acc)
}

/// Round 2 (`sign`): consumes single-use [`SigningNonces`] by value and produces a participant's
/// signature share `z_i = d_i + e_i * rho_i + lambda_i * s_i * c mod L` (RFC 9591 Section 5.2).
pub fn sign(
    nonces: SigningNonces,
    key_package: &KeyPackage,
    signing_package: &SigningPackage<'_>,
) -> Result<SignatureShare, FrostError> {
    let own_commitments = nonces.commitments;
    let my_id = key_package.identifier();
    if own_commitments.identifier != my_id
        || nonces.verifying_share != key_package.verifying_share()
        || nonces.group_public_key != key_package.group_public_key()
    {
        return Err(FrostError::CommitmentMismatch(my_id));
    }

    let commitments = signing_package.commitments();
    if commitments.len() < usize::from(key_package.min_signers()) {
        return Err(FrostError::InsufficientSigners {
            required: key_package.min_signers(),
            actual: commitments.len(),
        });
    }
    if commitments.len() > usize::from(key_package.max_signers()) {
        return Err(FrostError::TooManyParticipants {
            max: usize::from(key_package.max_signers()),
            actual: commitments.len(),
        });
    }

    let my_idx = match commitments.binary_search_by_key(&my_id, |c| c.identifier) {
        Ok(idx) => idx,
        Err(_) => return Err(FrostError::UnknownParticipant(my_id)),
    };
    if commitments.get(my_idx) != Some(&own_commitments) {
        return Err(FrostError::CommitmentMismatch(my_id));
    }

    let pk = key_package.group_public_key();
    let binding_factors = compute_binding_factors(&pk, signing_package);
    let group_commitment = compute_group_commitment(signing_package, &binding_factors)?;
    let challenge = h2_challenge(&group_commitment, &pk, signing_package.message());

    let mut ids = [my_id; MAX_PARTICIPANTS];
    let ids = participant_slots(&mut ids, commitments.len())?;
    for (dst, item) in ids.iter_mut().zip(commitments) {
        *dst = item.identifier;
    }
    let lambda_i = lagrange_coefficient(my_id, ids)?;
    let rho_i = binding_factors.get(my_idx).ok_or(FrostError::UnknownParticipant(my_id))?;

    let secret = key_package.signing_share().as_scalar();
    let z_i = nonces
        .hiding
        .as_scalar()
        .add(&nonces.binding.as_scalar().mul(rho_i))
        .add(&lambda_i.mul(secret).mul(&challenge));

    Ok(SignatureShare { identifier: my_id, share: z_i })
}

/// Verifies a single participant's signature share against its Round 1 commitments and verifying
/// share (RFC 9591 Section 5.3 / Section 4.6):
///
/// `[z_i]G == (D_i + [rho_i]E_i) + [lambda_i * c]Y_i`.
pub fn verify_signature_share(
    commitments: &SigningCommitments,
    binding_factor: &Scalar,
    lambda_i: &Scalar,
    challenge: &Scalar,
    verifying_share: &VerifyingShare,
    signature_share: &SignatureShare,
) -> Result<(), FrostError> {
    let id = commitments.identifier;
    if signature_share.identifier != id {
        return Err(FrostError::InvalidSignatureShare { culprit: signature_share.identifier });
    }
    let r_i = commitments.hiding.to_point().add(&commitments.binding.to_point().scalar_mul(binding_factor));
    let lambda_c = lambda_i.mul(challenge);
    let rhs = r_i.add(&verifying_share.as_element().to_point().scalar_mul(&lambda_c));
    let lhs = Point::mul_base(&signature_share.share);
    if lhs.equals(&rhs) {
        Ok(())
    } else {
        Err(FrostError::InvalidSignatureShare { culprit: id })
    }
}

/// Aggregation & blame (`aggregate`): verifies every participant's signature share individually
/// (identifying exact cheater `ParticipantId` on failure), sums `z = sum(z_i) mod L`, encodes the
/// standard 64-byte RFC 8032 Ed25519 signature `(R, z)`, and cross-verifies it via
/// [`blaze_ed25519::verify`].
pub fn aggregate(
    signing_package: &SigningPackage<'_>,
    signature_shares: &[SignatureShare],
    pubkeys: &PublicKeyPackage,
) -> Result<Signature, FrostError> {
    let commitments = signing_package.commitments();
    let count = commitments.len();
    if count < usize::from(pubkeys.min_signers()) {
        return Err(FrostError::InsufficientSigners {
            required: pubkeys.min_signers(),
            actual: count,
        });
    }
    if count > pubkeys.verifying_shares().len() {
        return Err(FrostError::TooManyParticipants {
            max: pubkeys.verifying_shares().len(),
            actual: count,
        });
    }
    if signature_shares.len() != count {
        return Err(FrostError::ShareCountMismatch {
            expected: count,
            actual: signature_shares.len(),
        });
    }

    // Align incoming signature shares 1-to-1 with sorted commitments, catching unknown/duplicate IDs.
    let mut aligned: [Option<SignatureShare>; MAX_PARTICIPANTS] = [None; MAX_PARTICIPANTS];
    for &share in signature_shares {
        let idx = match commitments.binary_search_by_key(&share.identifier, |c| c.identifier) {
            Ok(idx) => idx,
            Err(_) => return Err(FrostError::UnknownParticipant(share.identifier)),
        };
        let slot = aligned.get_mut(idx).ok_or(FrostError::UnknownParticipant(share.identifier))?;
        if slot.is_some() {
            return Err(FrostError::DuplicateParticipant(share.identifier));
        }
        *slot = Some(share);
    }

    let pk = pubkeys.group_public_key();
    let binding_factors = compute_binding_factors(&pk, signing_package);
    let group_commitment = compute_group_commitment(signing_package, &binding_factors)?;
    let challenge = h2_challenge(&group_commitment, &pk, signing_package.message());

    let mut ids = [ParticipantId::from_non_zero(NonZeroU16::MIN); MAX_PARTICIPANTS];
    let ids = participant_slots(&mut ids, count)?;
    for (dst, item) in ids.iter_mut().zip(commitments) {
        *dst = item.identifier;
    }

    let mut z_sum = Scalar::ZERO;
    for ((commitment, slot), factor) in commitments.iter().zip(&aligned).zip(&binding_factors) {
        let id = commitment.identifier;
        let share = match slot {
            Some(s) => s,
            None => return Err(FrostError::UnknownParticipant(id)),
        };
        let verifying_share = match pubkeys.verifying_share(id) {
            Some(vs) => vs,
            None => return Err(FrostError::UnknownParticipant(id)),
        };
        let lambda_i = lagrange_coefficient(id, ids)?;
        verify_signature_share(
            commitment,
            factor,
            &lambda_i,
            &challenge,
            &verifying_share,
            share,
        )?;
        z_sum = z_sum.add(&share.share);
    }

    let mut signature = [0u8; SIGNATURE_LEN];
    let bytes = group_commitment.as_bytes().iter().copied().chain(z_sum.to_bytes());
    for (dst, byte) in signature.iter_mut().zip(bytes) {
        *dst = byte;
    }

    // RFC 9591 §6.1 checks [8][z]B = [8]R + [8][c]PK. Here B, R and PK all have
    // prime order L, so multiplication by 8 is invertible and the strict Ed25519
    // equation below is equivalent. This relies on both GroupElement invariants.
    if let Err(err) = blaze_ed25519::verify(pk.as_bytes(), signing_package.message(), &signature) {
        return Err(FrostError::Ed25519VerificationFailed(err));
    }

    Ok(signature)
}
