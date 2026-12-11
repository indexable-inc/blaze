//! RFC 9591 2-round FROST (`FROST(Ed25519, SHA-512)`) threshold signing and signature aggregation.
//!
//! - **Round 1 ([`commit`])**: Derives hiding and binding nonces via RFC 9591 `H3`, returning
//!   single-use [`SigningNonces`] (non-`Copy`, non-`Clone`, zeroize-on-drop, consumed by value in
//!   [`sign`] so nonce reuse is impossible by construction) and public [`SigningCommitments`].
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
use core::mem;
use core::num::NonZeroU16;

use crate::group::{GroupElement, Point, Scalar, SecretScalar, ct_bytes_eq, lagrange_coefficient};
use crate::hash::{h1_binding_factor, h2_challenge, h3_nonce, h4_message, h5_commitments};
use crate::keys::{KeyPackage, PublicKeyPackage, VerifyingShare};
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
    hiding: Scalar,
    binding: Scalar,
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

    /// Consumes these nonces by value, moving `(hiding, binding)` into RAII zeroizing guards so
    /// every exit path of [`sign`] clears secret nonces.
    fn consume(
        mut self,
    ) -> (SecretScalar, SecretScalar, SigningCommitments, VerifyingShare, GroupElement) {
        let hiding = mem::replace(&mut self.hiding, Scalar::ZERO);
        let binding = mem::replace(&mut self.binding, Scalar::ZERO);
        let commitments = self.commitments;
        let verifying_share = self.verifying_share;
        let group_public_key = self.group_public_key;
        (SecretScalar::new(hiding), SecretScalar::new(binding), commitments, verifying_share, group_public_key)
    }
}

impl Drop for SigningNonces {
    fn drop(&mut self) {
        self.hiding.zeroize();
        self.binding.zeroize();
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
    /// [`ParticipantId`] (RFC 9591 Section 4.3) and rejecting empty lists, oversized lists, and
    /// duplicate participants.
    pub fn new(commitments: &[SigningCommitments], message: &'a [u8]) -> Result<Self, FrostError> {
        if commitments.is_empty() {
            return Err(FrostError::InsufficientSigners { required: MIN_THRESHOLD, actual: 0 });
        }
        if commitments.len() > MAX_PARTICIPANTS {
            return Err(FrostError::TooManyParticipants {
                max: MAX_PARTICIPANTS,
                actual: commitments.len(),
            });
        }
        let placeholder = SigningCommitments {
            identifier: ParticipantId::from_non_zero(NonZeroU16::MIN),
            hiding: GroupElement::BASEPOINT,
            binding: GroupElement::BASEPOINT,
        };
        let mut buf = [placeholder; MAX_PARTICIPANTS];
        buf[..commitments.len()].copy_from_slice(commitments);
        buf[..commitments.len()].sort_unstable_by_key(|item| item.identifier);
        for pair in buf[..commitments.len()].windows(2) {
            if pair[0].identifier == pair[1].identifier {
                return Err(FrostError::DuplicateParticipant(pair[0].identifier));
            }
        }
        Ok(Self { commitments: buf, len: commitments.len(), message })
    }

    /// Sorted slice of Round 1 commitments.
    #[must_use]
    pub fn commitments(&self) -> &[SigningCommitments] {
        &self.commitments[..self.len]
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
    let mut rand_d = [0u8; 32];
    let mut rand_e = [0u8; 32];
    rand_d.copy_from_slice(&entropy[..32]);
    rand_e.copy_from_slice(&entropy[32..]);

    if ct_bytes_eq(&rand_d, &rand_e) {
        crate::group::zeroize_bytes(&mut rand_d);
        crate::group::zeroize_bytes(&mut rand_e);
        return Err(FrostError::InvalidEntropy);
    }

    let mut d = h3_nonce(&rand_d, key_package.signing_share().as_scalar());
    let mut e = h3_nonce(&rand_e, key_package.signing_share().as_scalar());
    crate::group::zeroize_bytes(&mut rand_d);
    crate::group::zeroize_bytes(&mut rand_e);

    if d.is_zero() || e.is_zero() {
        d.zeroize();
        e.zeroize();
        return Err(FrostError::ZeroNonce);
    }

    let hiding = match GroupElement::mul_base(&d) {
        Ok(elem) => elem,
        Err(err) => {
            d.zeroize();
            e.zeroize();
            return Err(err);
        }
    };
    let binding = match GroupElement::mul_base(&e) {
        Ok(elem) => elem,
        Err(err) => {
            d.zeroize();
            e.zeroize();
            return Err(err);
        }
    };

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
    prefix[..32].copy_from_slice(group_public_key.as_bytes());
    prefix[32..96].copy_from_slice(&h4_message(signing_package.message()));
    prefix[96..160].copy_from_slice(&h5_commitments(commitments));

    let mut factors = [Scalar::ZERO; MAX_PARTICIPANTS];
    for (dst, item) in factors[..commitments.len()].iter_mut().zip(commitments) {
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
    let (hiding, binding, own_commitments, nonce_verifying_share, nonce_group_pk) =
        nonces.consume();
    let my_id = key_package.identifier();
    if own_commitments.identifier != my_id
        || nonce_verifying_share != key_package.verifying_share()
        || nonce_group_pk != key_package.group_public_key()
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
    if commitments[my_idx] != own_commitments {
        return Err(FrostError::CommitmentMismatch(my_id));
    }

    let pk = key_package.group_public_key();
    let binding_factors = compute_binding_factors(&pk, signing_package);
    let group_commitment =
        compute_group_commitment(signing_package, &binding_factors[..commitments.len()])?;
    let challenge = h2_challenge(&group_commitment, &pk, signing_package.message());

    let mut ids = [my_id; MAX_PARTICIPANTS];
    for (dst, item) in ids[..commitments.len()].iter_mut().zip(commitments) {
        *dst = item.identifier;
    }
    let lambda_i = lagrange_coefficient(my_id, &ids[..commitments.len()])?;
    let rho_i = binding_factors[my_idx];

    let secret = SecretScalar::new(*key_package.signing_share().as_scalar());
    let z_i = hiding
        .as_scalar()
        .add(&binding.as_scalar().mul(&rho_i))
        .add(&lambda_i.mul(secret.as_scalar()).mul(&challenge));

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
        if aligned[idx].is_some() {
            return Err(FrostError::DuplicateParticipant(share.identifier));
        }
        aligned[idx] = Some(share);
    }

    let pk = pubkeys.group_public_key();
    let binding_factors = compute_binding_factors(&pk, signing_package);
    let group_commitment = compute_group_commitment(signing_package, &binding_factors[..count])?;
    let challenge = h2_challenge(&group_commitment, &pk, signing_package.message());

    let mut ids = [commitments[0].identifier; MAX_PARTICIPANTS];
    for (dst, item) in ids[..count].iter_mut().zip(commitments) {
        *dst = item.identifier;
    }

    let mut z_sum = Scalar::ZERO;
    for idx in 0..count {
        let id = commitments[idx].identifier;
        let share = match aligned[idx] {
            Some(s) => s,
            None => return Err(FrostError::UnknownParticipant(id)),
        };
        let verifying_share = match pubkeys.verifying_share(id) {
            Some(vs) => vs,
            None => return Err(FrostError::UnknownParticipant(id)),
        };
        let lambda_i = lagrange_coefficient(id, &ids[..count])?;
        verify_signature_share(
            &commitments[idx],
            &binding_factors[idx],
            &lambda_i,
            &challenge,
            &verifying_share,
            &share,
        )?;
        z_sum = z_sum.add(&share.share);
    }

    let mut signature = [0u8; SIGNATURE_LEN];
    signature[..32].copy_from_slice(group_commitment.as_bytes());
    signature[32..].copy_from_slice(&z_sum.to_bytes());

    if let Err(err) = blaze_ed25519::verify(pk.as_bytes(), signing_package.message(), &signature) {
        return Err(FrostError::Ed25519VerificationFailed(err));
    }

    Ok(signature)
}
