//! Key packages, verifying shares, and Feldman Verifiable Secret Sharing commitments.
//!
//! Secret key material ([`SigningShare`], [`KeyPackage`]) is non-`Copy`, redacts secrets in
//! `Debug`, and zeroizes its scalar limbs on `Drop`.

use core::fmt;
use core::num::NonZeroU16;

use crate::group::{GroupElement, Point, Scalar, SecretScalar};
use crate::{FrostError, MAX_PARTICIPANTS, MIN_THRESHOLD, ParticipantId, SCALAR_LEN};

/// A participant's long-lived secret signing share `s_i` (`1 <= s_i < L`).
///
/// Non-`Copy`, redacted in `Debug`, and zeroized on `Drop`.
pub struct SigningShare(Scalar);

impl SigningShare {
    /// Constructs a signing share from a non-zero scalar.
    pub const fn from_scalar(scalar: Scalar) -> Result<Self, FrostError> {
        if scalar.is_zero() {
            return Err(FrostError::ZeroSecret);
        }
        Ok(Self(scalar))
    }

    /// Deserializes a canonical non-zero 32-byte little-endian signing share.
    pub const fn from_bytes(bytes: &[u8; SCALAR_LEN]) -> Result<Self, FrostError> {
        let scalar = match Scalar::from_canonical_bytes(bytes) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        Self::from_scalar(scalar)
    }

    /// Exports the canonical 32-byte little-endian encoding of this signing share.
    #[must_use]
    pub const fn to_bytes(&self) -> [u8; SCALAR_LEN] {
        self.0.to_bytes()
    }

    /// Computes the corresponding public verifying share `Y_i = [s_i]G`.
    pub const fn verifying_share(&self) -> Result<VerifyingShare, FrostError> {
        match GroupElement::mul_base(&self.0) {
            Ok(elem) => Ok(VerifyingShare(elem)),
            Err(e) => Err(e),
        }
    }

    /// Borrows the underlying scalar for internal cryptographic computations.
    #[must_use]
    pub(crate) const fn as_scalar(&self) -> &Scalar {
        &self.0
    }
}

impl Drop for SigningShare {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl fmt::Debug for SigningShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SigningShare([REDACTED])")
    }
}

/// A participant's public verifying share `Y_i = [s_i]G` in the prime-order subgroup.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifyingShare(GroupElement);

impl VerifyingShare {
    /// Wraps a validated prime-order [`GroupElement`].
    #[must_use]
    pub const fn from_element(element: GroupElement) -> Self {
        Self(element)
    }

    /// Deserializes and strictly validates a 32-byte verifying share.
    pub const fn from_bytes(bytes: &[u8; 32]) -> Result<Self, FrostError> {
        match GroupElement::from_bytes(bytes) {
            Ok(elem) => Ok(Self(elem)),
            Err(e) => Err(e),
        }
    }

    /// Returns the underlying [`GroupElement`].
    #[must_use]
    pub const fn as_element(&self) -> &GroupElement {
        &self.0
    }

    /// Returns the canonical 32-byte encoding.
    #[must_use]
    pub const fn to_bytes(&self) -> [u8; 32] {
        self.0.to_bytes()
    }
}

/// Feldman Verifiable Secret Sharing polynomial commitments `[C_0, C_1, ..., C_{t-1}]` where
/// `C_k = [a_k]G` for a degree `t - 1` Shamir polynomial.
#[derive(Clone, Debug)]
pub struct VerifiableSecretSharingCommitment {
    commitments: [GroupElement; MAX_PARTICIPANTS],
    len: usize,
}

impl PartialEq for VerifiableSecretSharingCommitment {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for VerifiableSecretSharingCommitment {}

impl VerifiableSecretSharingCommitment {
    /// Constructs a validated Feldman VSS commitment vector of length `t`
    /// (`MIN_THRESHOLD <= t <= MAX_PARTICIPANTS`).
    pub fn new(slice: &[GroupElement]) -> Result<Self, FrostError> {
        if slice.len() < usize::from(MIN_THRESHOLD) {
            return Err(FrostError::InsufficientSigners {
                required: MIN_THRESHOLD,
                actual: slice.len(),
            });
        }
        if slice.len() > MAX_PARTICIPANTS {
            return Err(FrostError::TooManyParticipants {
                max: MAX_PARTICIPANTS,
                actual: slice.len(),
            });
        }
        let mut commitments = [GroupElement::BASEPOINT; MAX_PARTICIPANTS];
        commitments[..slice.len()].copy_from_slice(slice);
        Ok(Self { commitments, len: slice.len() })
    }

    /// Number of polynomial commitments (threshold `t`).
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no commitments are stored (always `false` for valid instances).
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Active slice of `t` polynomial commitments `[C_0, ..., C_{t-1}]`.
    #[must_use]
    pub fn as_slice(&self) -> &[GroupElement] {
        &self.commitments[..self.len]
    }

    /// Constant-term commitment `C_0 = [a_0]G`.
    #[must_use]
    pub const fn group_public_key(&self) -> GroupElement {
        self.commitments[0]
    }

    /// Evaluates `sum_{k=0}^{t-1} [id^k] C_k` using Horner's method on Edwards points.
    #[must_use]
    pub fn evaluate_at(&self, id: ParticipantId) -> Point {
        let slice = self.as_slice();
        let mut acc = slice[slice.len() - 1].to_point();
        let mut k = slice.len() - 1;
        while k > 0 {
            k -= 1;
            acc = acc.mul_u16(id.get()).add(&slice[k].to_point());
        }
        acc
    }

    /// Feldman VSS verification: returns `true` iff `[share]G == sum_{k=0}^{t-1} [id^k] C_k`.
    #[must_use]
    pub fn verify_share(&self, id: ParticipantId, share: &Scalar) -> bool {
        let lhs = Point::mul_base(share);
        let rhs = self.evaluate_at(id);
        lhs.equals(&rhs)
    }
}

/// Long-lived per-participant FROST key package (output of DKG Round 3 or trusted dealer).
///
/// Redacts `signing_share` in `Debug` and zeroizes it on `Drop`.
pub struct KeyPackage {
    identifier: ParticipantId,
    signing_share: SigningShare,
    verifying_share: VerifyingShare,
    group_public_key: GroupElement,
    min_signers: u16,
    max_signers: u16,
}

impl KeyPackage {
    /// Constructs a validated [`KeyPackage`], verifying `verifying_share == [signing_share]G` and
    /// valid threshold parameters.
    pub fn new(
        identifier: ParticipantId,
        signing_share: SigningShare,
        group_public_key: GroupElement,
        min_signers: u16,
        max_signers: u16,
    ) -> Result<Self, FrostError> {
        validate_threshold_params(min_signers, max_signers)?;
        let verifying_share = signing_share.verifying_share()?;
        Ok(Self {
            identifier,
            signing_share,
            verifying_share,
            group_public_key,
            min_signers,
            max_signers,
        })
    }

    /// This participant's non-zero identifier.
    #[must_use]
    pub const fn identifier(&self) -> ParticipantId {
        self.identifier
    }

    /// This participant's secret signing share.
    #[must_use]
    pub const fn signing_share(&self) -> &SigningShare {
        &self.signing_share
    }

    /// This participant's public verifying share `Y_i = [s_i]G`.
    #[must_use]
    pub const fn verifying_share(&self) -> VerifyingShare {
        self.verifying_share
    }

    /// Group Ed25519 verifying key `PK`.
    #[must_use]
    pub const fn group_public_key(&self) -> GroupElement {
        self.group_public_key
    }

    /// Threshold `t` (minimum number of signers required).
    #[must_use]
    pub const fn min_signers(&self) -> u16 {
        self.min_signers
    }

    /// Total number of participants `n` in the group.
    #[must_use]
    pub const fn max_signers(&self) -> u16 {
        self.max_signers
    }
}

impl fmt::Debug for KeyPackage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyPackage")
            .field("identifier", &self.identifier)
            .field("signing_share", &"[REDACTED]")
            .field("verifying_share", &self.verifying_share)
            .field("group_public_key", &self.group_public_key)
            .field("min_signers", &self.min_signers)
            .field("max_signers", &self.max_signers)
            .finish()
    }
}

/// Pair associating a participant identifier with its public verifying share.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifyingShareEntry {
    pub identifier: ParticipantId,
    pub verifying_share: VerifyingShare,
}

/// Public verification material shared by all participants and the coordinator.
///
/// Stores the group Ed25519 public key `PK`, threshold `min_signers`, and the sorted,
/// deduplicated list of per-participant verifying shares `Y_i` used for signature-share blame.
#[derive(Clone, Debug)]
pub struct PublicKeyPackage {
    group_public_key: GroupElement,
    verifying_shares: [VerifyingShareEntry; MAX_PARTICIPANTS],
    len: usize,
    min_signers: u16,
}

impl PartialEq for PublicKeyPackage {
    fn eq(&self, other: &Self) -> bool {
        self.group_public_key == other.group_public_key
            && self.min_signers == other.min_signers
            && self.verifying_shares() == other.verifying_shares()
    }
}

impl Eq for PublicKeyPackage {}

impl PublicKeyPackage {
    /// Constructs a validated [`PublicKeyPackage`], sorting verifying shares by [`ParticipantId`]
    /// and rejecting duplicate identifiers or insufficient participant counts.
    pub fn new(
        group_public_key: GroupElement,
        shares: &[VerifyingShareEntry],
        min_signers: u16,
    ) -> Result<Self, FrostError> {
        if min_signers < MIN_THRESHOLD {
            return Err(FrostError::InvalidParameters {
                min_signers,
                max_signers: blaze_int::Cast::<usize, u16>::saturate(shares.len()),
            });
        }
        if shares.len() > MAX_PARTICIPANTS {
            return Err(FrostError::TooManyParticipants {
                max: MAX_PARTICIPANTS,
                actual: shares.len(),
            });
        }
        if shares.len() < usize::from(min_signers) {
            return Err(FrostError::InsufficientSigners {
                required: min_signers,
                actual: shares.len(),
            });
        }

        let placeholder = VerifyingShareEntry {
            identifier: ParticipantId::from_non_zero(NonZeroU16::MIN),
            verifying_share: VerifyingShare::from_element(GroupElement::BASEPOINT),
        };
        let mut buf = [placeholder; MAX_PARTICIPANTS];
        buf[..shares.len()].copy_from_slice(shares);
        buf[..shares.len()].sort_unstable_by_key(|entry| entry.identifier);
        for pair in buf[..shares.len()].windows(2) {
            if pair[0].identifier == pair[1].identifier {
                return Err(FrostError::DuplicateParticipant(pair[0].identifier));
            }
        }
        Ok(Self { group_public_key, verifying_shares: buf, len: shares.len(), min_signers })
    }

    /// Standard 32-byte Ed25519 group verifying key `PK`.
    #[must_use]
    pub const fn group_public_key(&self) -> GroupElement {
        self.group_public_key
    }

    /// Threshold `t` (minimum number of signers required).
    #[must_use]
    pub const fn min_signers(&self) -> u16 {
        self.min_signers
    }

    /// Sorted slice of all `(ParticipantId, VerifyingShare)` entries.
    #[must_use]
    pub fn verifying_shares(&self) -> &[VerifyingShareEntry] {
        &self.verifying_shares[..self.len]
    }

    /// Looks up the public verifying share `Y_i` for `id`.
    #[must_use]
    pub fn verifying_share(&self, id: ParticipantId) -> Option<VerifyingShare> {
        let slice = self.verifying_shares();
        slice
            .binary_search_by_key(&id, |entry| entry.identifier)
            .ok()
            .map(|idx| slice[idx].verifying_share)
    }
}

/// Validates threshold parameters (`MIN_THRESHOLD <= min_signers <= max_signers <= MAX_PARTICIPANTS`).
pub(crate) fn validate_threshold_params(min_signers: u16, max_signers: u16) -> Result<(), FrostError> {
    if min_signers < MIN_THRESHOLD
        || min_signers > max_signers
        || usize::from(max_signers) > MAX_PARTICIPANTS
    {
        return Err(FrostError::InvalidParameters { min_signers, max_signers });
    }
    Ok(())
}

/// Owns the coefficients from generation through the last share evaluation.
pub(crate) struct SecretPolynomial(pub(crate) [Scalar; MAX_PARTICIPANTS]);

impl Drop for SecretPolynomial {
    fn drop(&mut self) {
        for coeff in &mut self.0 {
            coeff.zeroize();
        }
    }
}

/// Evaluates a secret polynomial `f(x) = sum_{k=0}^{t-1} coeffs[k] * x^k mod L` using Horner's method.
pub(crate) fn eval_polynomial(coeffs: &[Scalar], x: ParticipantId) -> SecretScalar {
    let x_scalar = x.to_scalar();
    let mut acc = Scalar::ZERO;
    for coeff in coeffs.iter().rev() {
        acc = acc.mul(&x_scalar).add(coeff);
    }
    SecretScalar::new(acc)
}
