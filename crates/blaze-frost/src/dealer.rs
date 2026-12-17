//! Trusted-dealer Shamir / Feldman VSS key generation for tests and offline key ceremonies.
//!
//! For zero-single-owner distributed key generation, use [`crate::dkg`].

use crate::group::{GroupElement, Scalar, SecretScalar};
use crate::hash::derive_nonzero_scalar;
use crate::keys::{
    KeyPackage, PublicKeyPackage, SecretPolynomial, SigningShare, VerifiableSecretSharingCommitment,
    VerifyingShareEntry, eval_polynomial, participant_slots, validate_threshold_params,
};
use crate::{FrostError, MAX_PARTICIPANTS, ParticipantId};

/// Complete output of a trusted-dealer key generation ceremony.
#[derive(Debug)]
pub struct DealerKeygenOutput {
    key_packages: [Option<KeyPackage>; MAX_PARTICIPANTS],
    len: usize,
    public_key_package: PublicKeyPackage,
    commitment: VerifiableSecretSharingCommitment,
}

impl DealerKeygenOutput {
    /// Number of generated participant key packages (`max_signers`).
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no key packages are stored.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the key package at index `idx` (`0..self.len()`).
    #[must_use]
    pub fn get(&self, idx: usize) -> Option<&KeyPackage> {
        self.key_packages.get(idx)?.as_ref()
    }

    /// Looks up the key package belonging to `id`.
    #[must_use]
    pub fn for_participant(&self, id: ParticipantId) -> Option<&KeyPackage> {
        self.get(usize::from(id.get().checked_sub(1)?))
    }

    /// Public verification package shared with all participants and the coordinator.
    #[must_use]
    pub const fn public_key_package(&self) -> &PublicKeyPackage {
        &self.public_key_package
    }

    /// Feldman VSS commitment to the dealer's degree `t - 1` polynomial.
    #[must_use]
    pub const fn commitment(&self) -> &VerifiableSecretSharingCommitment {
        &self.commitment
    }
}

/// Deterministically generates a `t`-of-`n` FROST group key and participant shares from a
/// secret, fresh 32-byte CSPRNG `seed` (`1..=max_signers`).
///
/// Callers MUST supply a fresh, high-entropy CSPRNG `seed` per key ceremony and never reuse it.
pub fn trusted_dealer_keygen(
    min_signers: u16,
    max_signers: u16,
    seed: &[u8; 32],
) -> Result<DealerKeygenOutput, FrostError> {
    validate_threshold_params(min_signers, max_signers)?;
    let secret = SecretScalar::new(derive_nonzero_scalar(b"dealer-secret", seed, None, 0, 0));
    trusted_dealer_split(secret.as_scalar(), min_signers, max_signers, seed)
}

/// Splits an existing non-zero Ed25519 scalar `secret` into `t`-of-`n` Shamir shares for
/// participants `1..=max_signers` using a Feldman VSS polynomial derived from a secret, fresh
/// 32-byte CSPRNG `seed` bound to `secret`.
///
/// Callers MUST supply a fresh, high-entropy CSPRNG `seed` per split ceremony.
pub fn trusted_dealer_split(
    secret: &Scalar,
    min_signers: u16,
    max_signers: u16,
    seed: &[u8; 32],
) -> Result<DealerKeygenOutput, FrostError> {
    validate_threshold_params(min_signers, max_signers)?;
    if secret.is_zero() {
        return Err(FrostError::ZeroSecret);
    }

    let t = usize::from(min_signers);
    let n = usize::from(max_signers);

    let mut polynomial = SecretPolynomial([Scalar::ZERO; MAX_PARTICIPANTS]);
    let coeffs = participant_slots(&mut polynomial.0, t)?;
    let (constant, higher) = coeffs.split_first_mut()
        .ok_or(FrostError::InvalidParameters { min_signers, max_signers })?;
    *constant = *secret;
    for (idx, slot) in (1..u32::from(min_signers)).zip(higher) {
        *slot = derive_nonzero_scalar(b"dealer-poly", seed, Some(secret), 0, idx);
    }

    let mut commit_elems = [GroupElement::BASEPOINT; MAX_PARTICIPANTS];
    let commit_elems = participant_slots(&mut commit_elems, t)?;
    for (dst, coeff) in commit_elems.iter_mut().zip(coeffs.iter()) {
        *dst = GroupElement::mul_base(coeff)?;
    }

    let commitment = VerifiableSecretSharingCommitment::new(commit_elems)?;
    let group_public_key = commitment.group_public_key();

    let mut key_packages: [Option<KeyPackage>; MAX_PARTICIPANTS] = [const { None }; MAX_PARTICIPANTS];
    let default_id = ParticipantId::new(1)?;
    let mut verifying_entries = [VerifyingShareEntry {
        identifier: default_id,
        verifying_share: crate::keys::VerifyingShare::from_element(GroupElement::BASEPOINT),
    }; MAX_PARTICIPANTS];

    let entries = participant_slots(&mut verifying_entries, n)?;
    for ((entry, package), raw_id) in entries.iter_mut().zip(&mut key_packages).zip(1..=max_signers) {
        let id = ParticipantId::new(raw_id)?;
        let share_scalar = eval_polynomial(coeffs, id);
        if !commitment.verify_share(id, share_scalar.as_scalar()) {
            return Err(FrostError::InvalidVssShare { sender: id, recipient: id });
        }
        let signing_share = SigningShare::from_scalar(*share_scalar.as_scalar())?;
        let key_pkg = KeyPackage::new(id, signing_share, group_public_key, min_signers, max_signers)?;
        *entry =
            VerifyingShareEntry { identifier: id, verifying_share: key_pkg.verifying_share() };
        *package = Some(key_pkg);
    }

    let public_key_package =
        PublicKeyPackage::new(group_public_key, entries, min_signers)?;

    Ok(DealerKeygenOutput { key_packages, len: n, public_key_package, commitment })
}
