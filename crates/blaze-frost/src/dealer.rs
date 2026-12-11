//! Trusted-dealer Shamir / Feldman VSS key generation for tests and offline key ceremonies.
//!
//! For zero-single-owner distributed key generation, use [`crate::dkg`].

use blaze_int::Cast;

use crate::group::{GroupElement, Scalar};
use crate::hash::derive_nonzero_scalar;
use crate::keys::{
    KeyPackage, PublicKeyPackage, SigningShare, VerifiableSecretSharingCommitment,
    VerifyingShareEntry, eval_polynomial, validate_threshold_params,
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
        if idx < self.len { self.key_packages[idx].as_ref() } else { None }
    }

    /// Looks up the key package belonging to `id`.
    #[must_use]
    pub fn for_participant(&self, id: ParticipantId) -> Option<&KeyPackage> {
        for slot in &self.key_packages[..self.len] {
            if let Some(pkg) = slot
                && pkg.identifier() == id
            {
                return Some(pkg);
            }
        }
        None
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
    let mut secret = derive_nonzero_scalar(b"dealer-secret", seed, None, 0, 0);
    let result = trusted_dealer_split(&secret, min_signers, max_signers, seed);
    secret.zeroize();
    result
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

    let mut coeffs = [Scalar::ZERO; MAX_PARTICIPANTS];
    coeffs[0] = *secret;
    for (k, slot) in coeffs[1..t].iter_mut().enumerate() {
        let idx = Cast::<usize, u32>::narrow_or_stop(k + 1);
        *slot = derive_nonzero_scalar(b"dealer-poly", seed, Some(secret), 0, idx);
    }

    let mut commit_elems = [GroupElement::BASEPOINT; MAX_PARTICIPANTS];
    for (dst, coeff) in commit_elems[..t].iter_mut().zip(&coeffs[..t]) {
        *dst = match GroupElement::mul_base(coeff) {
            Ok(elem) => elem,
            Err(e) => {
                zeroize_scalars(&mut coeffs[..t]);
                return Err(e);
            }
        };
    }

    let commitment = match VerifiableSecretSharingCommitment::new(&commit_elems[..t]) {
        Ok(c) => c,
        Err(e) => {
            zeroize_scalars(&mut coeffs[..t]);
            return Err(e);
        }
    };
    let group_public_key = commitment.group_public_key();

    let mut key_packages: [Option<KeyPackage>; MAX_PARTICIPANTS] = [const { None }; MAX_PARTICIPANTS];
    let default_id = ParticipantId::new(1)?;
    let mut verifying_entries = [VerifyingShareEntry {
        identifier: default_id,
        verifying_share: crate::keys::VerifyingShare::from_element(GroupElement::BASEPOINT),
    }; MAX_PARTICIPANTS];

    for idx in 0..n {
        let raw_id = Cast::<usize, u16>::narrow_or_stop(idx + 1);
        let id = ParticipantId::new(raw_id)?;
        let mut share_scalar = eval_polynomial(&coeffs[..t], id);
        if !commitment.verify_share(id, &share_scalar) {
            share_scalar.zeroize();
            zeroize_scalars(&mut coeffs[..t]);
            return Err(FrostError::InvalidVssShare { sender: id, recipient: id });
        }
        let signing_share = match SigningShare::from_scalar(share_scalar) {
            Ok(s) => {
                share_scalar.zeroize();
                s
            }
            Err(e) => {
                share_scalar.zeroize();
                zeroize_scalars(&mut coeffs[..t]);
                return Err(e);
            }
        };
        let key_pkg = match KeyPackage::new(id, signing_share, group_public_key, min_signers, max_signers) {
            Ok(pkg) => pkg,
            Err(e) => {
                zeroize_scalars(&mut coeffs[..t]);
                return Err(e);
            }
        };
        verifying_entries[idx] =
            VerifyingShareEntry { identifier: id, verifying_share: key_pkg.verifying_share() };
        key_packages[idx] = Some(key_pkg);
    }

    zeroize_scalars(&mut coeffs[..t]);

    let public_key_package =
        PublicKeyPackage::new(group_public_key, &verifying_entries[..n], min_signers)?;

    Ok(DealerKeygenOutput { key_packages, len: n, public_key_package, commitment })
}

fn zeroize_scalars(slice: &mut [Scalar]) {
    for scalar in slice.iter_mut() {
        scalar.zeroize();
    }
}
