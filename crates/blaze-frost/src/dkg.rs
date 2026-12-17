//! 3-round zero-single-owner Pedersen Distributed Key Generation (DKG) for FROST
//! (`FROST(Ed25519, SHA-512)`).
//!
//! - **Round 1 ([`part1`])**: Each participant samples a degree `t - 1` secret polynomial from a
//!   fresh, secret CSPRNG `seed`, broadcasts Feldman VSS commitments `[C_0, ..., C_{t-1}]`, and
//!   attaches a Schnorr proof-of-knowledge of the secret constant term `a_0` bound to its
//!   [`ParticipantId`].
//! - **Round 2 ([`part2`])**: Consumes [`Round1SecretPackage`] by value (preventing multi-roster
//!   polynomial extraction), verifies every peer's Schnorr PoK, binds the canonical Round 1
//!   transcript digest and validated public keys into [`Round2SecretPackage`], and evaluates confidential [`Round2Package`]s
//!   addressed to each peer.
//! - **Round 3 ([`part3`])**: Consumes [`Round2SecretPackage`] by value, verifies the Round 1
//!   transcript matches Round 2, verifies every incoming share `s_{j->i}` against the sender's
//!   Feldman VSS commitments (`[s_{j->i}]G == sum_{k=0}^{t-1} [i^k] C_{j,k}`), sums its final
//!   secret share `s_i = sum_j f_j(i) mod L`, and checks it against the [`PublicKeyPackage`]
//!   computed in Round 2.
//!
//! # Transport Security Requirements
//! This module is pure `#![blaze::sans_io]`. Callers MUST deliver:
//! - Round 1 [`Round1Package`]s over an **authenticated consistent-broadcast** channel so every
//!   honest participant receives the same Round 1 transcript.
//! - Round 2 [`Round2Package`]s over an **authenticated, confidential** point-to-point channel.

use core::fmt;

use blaze_ed25519::sha512::Sha512;

use crate::group::{GroupElement, Point, Scalar, SecretScalar, ct_bytes_eq_64};
use crate::hash::{CONTEXT_STRING, derive_nonzero_scalar, h_dkg_challenge};
use crate::keys::{
    KeyPackage, PublicKeyPackage, SecretPolynomial, SigningShare, VerifiableSecretSharingCommitment,
    VerifyingShare, VerifyingShareEntry, eval_polynomial, participant_slots, validate_threshold_params,
};
use crate::{FrostError, MAX_PARTICIPANTS, ParticipantId};

/// Schnorr proof-of-knowledge of a participant's secret constant term `a_{i,0}` in Round 1.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProofOfKnowledge {
    /// Commitment `R = [k]G`.
    pub r: GroupElement,
    /// Response `z = k + a_{i,0} * HDKG(id || C_0 || R) mod L`.
    pub z: Scalar,
}

impl ProofOfKnowledge {
    /// Verifies `[z]G == R + [HDKG(sender || C_0 || R)] C_0`.
    #[must_use]
    pub fn verify(&self, sender: ParticipantId, commitment_0: &GroupElement) -> bool {
        let challenge = h_dkg_challenge(sender, commitment_0, &self.r);
        let lhs = Point::mul_base(&self.z);
        let rhs = self.r.to_point().add(&commitment_0.to_point().scalar_mul(&challenge));
        lhs.equals(&rhs)
    }
}

/// Public broadcast package produced by a participant in DKG Round 1.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Round1Package {
    pub sender: ParticipantId,
    pub commitment: VerifiableSecretSharingCommitment,
    pub proof_of_knowledge: ProofOfKnowledge,
}

/// Secret state retained locally by a participant between DKG Round 1 and Round 2.
///
/// Redacted in `Debug` and zeroizes all secret polynomial coefficients on `Drop`.
pub struct Round1SecretPackage {
    identifier: ParticipantId,
    min_signers: u16,
    max_signers: u16,
    coefficients: SecretPolynomial,
    commitment: VerifiableSecretSharingCommitment,
}

impl Round1SecretPackage {
    /// This participant's identifier.
    #[must_use]
    pub const fn identifier(&self) -> ParticipantId {
        self.identifier
    }

    /// Threshold `t`.
    #[must_use]
    pub const fn min_signers(&self) -> u16 {
        self.min_signers
    }

    /// Total participant count `n`.
    #[must_use]
    pub const fn max_signers(&self) -> u16 {
        self.max_signers
    }
}

impl fmt::Debug for Round1SecretPackage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Round1SecretPackage")
            .field("identifier", &self.identifier)
            .field("min_signers", &self.min_signers)
            .field("max_signers", &self.max_signers)
            .field("coefficients", &"[REDACTED]")
            .finish()
    }
}

/// Confidential point-to-point share package sent from `sender` to `recipient` in DKG Round 2.
///
/// Redacts `signing_share` in `Debug` and zeroizes it on `Drop`.
pub struct Round2Package {
    sender: ParticipantId,
    recipient: ParticipantId,
    signing_share: SigningShare,
}

impl Round2Package {
    /// Constructs a Round 2 share package addressed from `sender` to `recipient`.
    #[must_use]
    pub const fn new(
        sender: ParticipantId,
        recipient: ParticipantId,
        signing_share: SigningShare,
    ) -> Self {
        Self { sender, recipient, signing_share }
    }

    /// Sending participant identifier.
    #[must_use]
    pub const fn sender(&self) -> ParticipantId {
        self.sender
    }

    /// Intended recipient participant identifier.
    #[must_use]
    pub const fn recipient(&self) -> ParticipantId {
        self.recipient
    }

    /// Confidential evaluated polynomial share `f_sender(recipient)`.
    #[must_use]
    pub const fn signing_share(&self) -> &SigningShare {
        &self.signing_share
    }
}

impl fmt::Debug for Round2Package {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Round2Package")
            .field("sender", &self.sender)
            .field("recipient", &self.recipient)
            .field("signing_share", &"[REDACTED]")
            .finish()
    }
}

/// Zero-allocation bounded collection of outbound [`Round2Package`]s produced by [`part2`].
#[derive(Debug)]
pub struct Round2Packages {
    entries: [Option<Round2Package>; MAX_PARTICIPANTS],
    len: usize,
}

impl Round2Packages {
    /// Number of outbound peer share packages (`max_signers - 1`).
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no outbound packages are stored.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Borrows the package at slot `idx`.
    #[must_use]
    pub fn get(&self, idx: usize) -> Option<&Round2Package> {
        self.entries.get(idx)?.as_ref()
    }

    /// Borrows the outbound package addressed to `recipient`.
    #[must_use]
    pub fn for_recipient(&self, recipient: ParticipantId) -> Option<&Round2Package> {
        self.entries.iter().flatten().find(|pkg| pkg.recipient == recipient)
    }

    /// Moves out the outbound package addressed to `recipient` without cloning secret shares,
    /// maintaining a dense `0..self.len()` prefix.
    #[must_use]
    pub fn take_for_recipient(&mut self, recipient: ParticipantId) -> Option<Round2Package> {
        let entries = self.entries.get_mut(..self.len)?;
        let idx = entries
            .iter()
            .position(|slot| matches!(slot, Some(pkg) if pkg.recipient == recipient))?;
        let last = self.len.checked_sub(1)?;
        let taken = entries.get_mut(idx)?.take();
        if idx != last {
            let replacement = entries.get_mut(last)?.take();
            *entries.get_mut(idx)? = replacement;
        }
        self.len = last;
        taken
    }
}

/// Secret state retained locally by a participant between DKG Round 2 and Round 3.
///
/// Redacted in `Debug`, binds the verified Round 1 transcript digest, and zeroizes `own_share` on
/// `Drop`. Consumed by value by [`part3`].
pub struct Round2SecretPackage {
    identifier: ParticipantId,
    min_signers: u16,
    max_signers: u16,
    own_share: SigningShare,
    public_keys: PublicKeyPackage,
    round1_digest: [u8; 64],
}

impl Round2SecretPackage {
    /// This participant's identifier.
    #[must_use]
    pub const fn identifier(&self) -> ParticipantId {
        self.identifier
    }

    fn consume(
        self,
    ) -> (ParticipantId, u16, u16, SigningShare, PublicKeyPackage, [u8; 64]) {
        (
            self.identifier,
            self.min_signers,
            self.max_signers,
            self.own_share,
            self.public_keys,
            self.round1_digest,
        )
    }
}

impl fmt::Debug for Round2SecretPackage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Round2SecretPackage")
            .field("identifier", &self.identifier)
            .field("min_signers", &self.min_signers)
            .field("max_signers", &self.max_signers)
            .field("own_share", &"[REDACTED]")
            .finish()
    }
}

/// DKG Round 1: samples a degree `min_signers - 1` polynomial from a secret, fresh 32-byte CSPRNG
/// `seed`, computes Feldman VSS commitments, and generates a Schnorr proof-of-knowledge of the
/// secret constant term.
///
/// Callers MUST supply a fresh, secret, high-entropy CSPRNG `seed` per DKG ceremony.
pub fn part1(
    identifier: ParticipantId,
    min_signers: u16,
    max_signers: u16,
    seed: &[u8; 32],
) -> Result<(Round1SecretPackage, Round1Package), FrostError> {
    validate_threshold_params(min_signers, max_signers)?;
    let t = usize::from(min_signers);

    let mut coefficients = SecretPolynomial([Scalar::ZERO; MAX_PARTICIPANTS]);
    let coeffs = participant_slots(&mut coefficients.0, t)?;
    for (idx, slot) in (0..u32::from(min_signers)).zip(coeffs.iter_mut()) {
        *slot = derive_nonzero_scalar(b"dkg-poly", seed, None, identifier.get(), idx);
    }

    let mut commit_elems = [GroupElement::BASEPOINT; MAX_PARTICIPANTS];
    let commit_elems = participant_slots(&mut commit_elems, t)?;
    for (dst, coeff) in commit_elems.iter_mut().zip(coeffs) {
        *dst = GroupElement::mul_base(coeff)?;
    }

    let commitment = VerifiableSecretSharingCommitment::new(commit_elems)?;

    // Schnorr PoK of a_{i,0}: k <- H(seed), R = [k]G, c = HDKG(i || C_0 || R), z = k + a_0 * c.
    let pok_nonce =
        SecretScalar::new(derive_nonzero_scalar(b"dkg-pok", seed, None, identifier.get(), 0));
    let pok_r = GroupElement::mul_base(pok_nonce.as_scalar())?;
    let pok_c = h_dkg_challenge(identifier, &commitment.group_public_key(), &pok_r);
    let [constant, ..] = &coefficients.0;
    let pok_z = pok_nonce.as_scalar().add(&constant.mul(&pok_c));
    let proof_of_knowledge = ProofOfKnowledge { r: pok_r, z: pok_z };

    let round1_pkg =
        Round1Package { sender: identifier, commitment: commitment.clone(), proof_of_knowledge };
    let secret_pkg =
        Round1SecretPackage { identifier, min_signers, max_signers, coefficients, commitment };

    Ok((secret_pkg, round1_pkg))
}

/// DKG Round 2: consumes [`Round1SecretPackage`] by value (preventing multi-roster polynomial
/// extraction), verifies all `max_signers - 1` peer Round 1 packages (commitment counts and
/// Schnorr proofs-of-knowledge), binds the Round 1 transcript digest, rejects cancellation of
/// combined polynomial coefficients or verifying shares, and evaluates confidential shares.
pub fn part2(
    secret_package: Round1SecretPackage,
    round1_packages: &[Round1Package],
) -> Result<(Round2SecretPackage, Round2Packages), FrostError> {
    let Round1SecretPackage {
        identifier: self_id,
        min_signers,
        max_signers,
        coefficients: secret_poly,
        commitment: own_commitment,
    } = secret_package;
    validate_round1_packages(self_id, min_signers, max_signers, round1_packages)?;
    let round1_digest = compute_round1_transcript_digest(round1_packages)?;

    let t = usize::from(min_signers);
    // Validate the aggregate before releasing any evaluations. Nonzero individual
    // coefficients can cancel, leaving fewer than t unknown coefficients.
    let mut combined = [Point::IDENTITY; MAX_PARTICIPANTS];
    let combined = participant_slots(&mut combined, t)?;
    for (k, (dst, own)) in combined.iter_mut().zip(own_commitment.as_slice()).enumerate() {
        let mut acc = own.to_point();
        for peer in round1_packages {
            let coefficient = peer.commitment.as_slice().get(k).ok_or(
                FrostError::InvalidVssCommitmentCount {
                    sender: peer.sender, expected: t, actual: peer.commitment.len(),
                },
            )?;
            acc = acc.add(&coefficient.to_point());
        }
        if acc.is_identity() {
            return Err(FrostError::IdentityElement);
        }
        *dst = acc;
    }

    let invalid = FrostError::InvalidParameters { min_signers, max_signers };
    let group_public_key = GroupElement::from_prime_order_point(combined.first().ok_or(invalid)?)?;
    let mut entries = [VerifyingShareEntry {
        identifier: self_id,
        verifying_share: VerifyingShare::from_element(group_public_key),
    }; MAX_PARTICIPANTS];
    let roster = core::iter::once(self_id).chain(round1_packages.iter().map(|peer| peer.sender));
    for (entry, id) in entries.iter_mut().zip(roster) {
        let point = eval_points_horner(combined, id);
        let element = GroupElement::from_prime_order_point(&point)?;
        *entry = VerifyingShareEntry {
            identifier: id,
            verifying_share: VerifyingShare::from_element(element),
        };
    }
    let entries = participant_slots(&mut entries, usize::from(max_signers))?;
    let public_keys = PublicKeyPackage::new(group_public_key, entries, min_signers)?;

    let coeffs = secret_poly.0.get(..t)
        .ok_or(FrostError::InvalidParameters { min_signers, max_signers })?;
    let own_share = SigningShare::from_scalar(*eval_polynomial(coeffs, self_id).as_scalar())?;

    let mut outbound: [Option<Round2Package>; MAX_PARTICIPANTS] = [const { None }; MAX_PARTICIPANTS];
    for (slot, peer_pkg) in outbound.iter_mut().zip(round1_packages) {
        let scalar = eval_polynomial(coeffs, peer_pkg.sender);
        let share = SigningShare::from_scalar(*scalar.as_scalar())?;
        *slot = Some(Round2Package::new(self_id, peer_pkg.sender, share));
    }

    let round2_secret = Round2SecretPackage {
        identifier: self_id,
        min_signers,
        max_signers,
        own_share,
        public_keys,
        round1_digest,
    };

    Ok((round2_secret, Round2Packages { entries: outbound, len: round1_packages.len() }))
}

/// DKG Round 3: consumes [`Round2SecretPackage`] by value, verifies the Round 1 transcript matches
/// Round 2, verifies every peer's Feldman VSS share, aggregates the participant's long-lived
/// [`KeyPackage`], and returns the matching group [`PublicKeyPackage`].
pub fn part3(
    round2_secret: Round2SecretPackage,
    round1_packages: &[Round1Package],
    round2_packages: &[Round2Package],
) -> Result<(KeyPackage, PublicKeyPackage), FrostError> {
    let (self_id, min_signers, max_signers, own_share, public_keys, expected_r1_digest) =
        round2_secret.consume();
    validate_round1_packages(self_id, min_signers, max_signers, round1_packages)?;

    let actual_r1_digest = compute_round1_transcript_digest(round1_packages)?;
    if !ct_bytes_eq_64(&actual_r1_digest, &expected_r1_digest) {
        return Err(FrostError::TranscriptMismatch);
    }

    let expected_peers = round1_packages.len();
    if round2_packages.len() != expected_peers {
        return Err(FrostError::InvalidRound2PackageCount {
            expected: expected_peers,
            actual: round2_packages.len(),
        });
    }

    // Validate recipients, uniqueness of senders, and Feldman VSS equation for every incoming share.
    let mut remaining = round2_packages.iter();
    while let Some(r2) = remaining.next() {
        if r2.recipient != self_id {
            return Err(FrostError::WrongRecipient { expected: self_id, actual: r2.recipient });
        }
        if r2.sender == self_id {
            return Err(FrostError::DuplicateParticipant(r2.sender));
        }
        for other in remaining.as_slice() {
            if r2.sender == other.sender {
                return Err(FrostError::DuplicateParticipant(r2.sender));
            }
        }
        let sender_r1 = match round1_packages.iter().find(|pkg| pkg.sender == r2.sender) {
            Some(pkg) => pkg,
            None => return Err(FrostError::MissingRound1Package(r2.sender)),
        };
        if !sender_r1.commitment.verify_share(self_id, r2.signing_share.as_scalar()) {
            return Err(FrostError::InvalidVssShare { sender: r2.sender, recipient: self_id });
        }
    }

    // Sum final signing share: s_i = f_i(i) + sum_{j != i} f_j(i) mod L.
    let mut sum_share = *own_share.as_scalar();
    for r2 in round2_packages {
        sum_share = sum_share.add(r2.signing_share.as_scalar());
    }
    let signing_share = match SigningShare::from_scalar(sum_share) {
        Ok(s) => {
            sum_share.zeroize();
            s
        }
        Err(e) => {
            sum_share.zeroize();
            return Err(e);
        }
    };

    let group_public_key = public_keys.group_public_key();
    let key_package =
        KeyPackage::new(self_id, signing_share, group_public_key, min_signers, max_signers)?;

    if public_keys.verifying_share(self_id) != Some(key_package.verifying_share()) {
        return Err(FrostError::InvalidVssShare { sender: self_id, recipient: self_id });
    }
    Ok((key_package, public_keys))
}

/// Computes an order-independent canonical SHA-512 digest of the peer Round 1 packages.
fn compute_round1_transcript_digest(round1_packages: &[Round1Package]) -> Result<[u8; 64], FrostError> {
    let first = round1_packages.first().ok_or(FrostError::InvalidRound1PackageCount {
        expected: 1, actual: 0,
    })?;
    let mut order = [first; MAX_PARTICIPANTS];
    let peers = participant_slots(&mut order, round1_packages.len())?;
    for (slot, peer) in peers.iter_mut().zip(round1_packages) {
        *slot = peer;
    }
    peers.sort_unstable_by_key(|peer| peer.sender);

    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"dkg-r1-transcript");
    for pkg in peers.iter() {
        hasher.update(&pkg.sender.to_bytes());
        for elem in pkg.commitment.as_slice() {
            hasher.update(elem.as_bytes());
        }
        hasher.update(pkg.proof_of_knowledge.r.as_bytes());
        hasher.update(&pkg.proof_of_knowledge.z.to_bytes());
    }
    Ok(hasher.finalize())
}

fn validate_round1_packages(
    self_id: ParticipantId,
    min_signers: u16,
    max_signers: u16,
    round1_packages: &[Round1Package],
) -> Result<(), FrostError> {
    validate_threshold_params(min_signers, max_signers)?;
    let expected_peers = usize::from(max_signers).checked_sub(1)
        .ok_or(FrostError::InvalidParameters { min_signers, max_signers })?;
    if round1_packages.len() != expected_peers {
        return Err(FrostError::InvalidRound1PackageCount {
            expected: expected_peers,
            actual: round1_packages.len(),
        });
    }
    let expected_commitments = usize::from(min_signers);
    let mut remaining = round1_packages.iter();
    while let Some(pkg) = remaining.next() {
        if pkg.sender == self_id {
            return Err(FrostError::DuplicateParticipant(self_id));
        }
        for other in remaining.as_slice() {
            if pkg.sender == other.sender {
                return Err(FrostError::DuplicateParticipant(pkg.sender));
            }
        }
        if pkg.commitment.len() != expected_commitments {
            return Err(FrostError::InvalidVssCommitmentCount {
                sender: pkg.sender,
                expected: expected_commitments,
                actual: pkg.commitment.len(),
            });
        }
        if !pkg.proof_of_knowledge.verify(pkg.sender, &pkg.commitment.group_public_key()) {
            return Err(FrostError::InvalidProofOfKnowledge { culprit: pkg.sender });
        }
    }
    Ok(())
}

fn eval_points_horner(commitments: &[Point], id: ParticipantId) -> Point {
    commitments.iter().rev().copied()
        .reduce(|acc, point| acc.mul_u16(id.get()).add(&point))
        .unwrap_or(Point::IDENTITY)
}
