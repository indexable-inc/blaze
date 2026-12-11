//! 3-round zero-single-owner Pedersen Distributed Key Generation (DKG) for FROST
//! (`FROST(Ed25519, SHA-512)`).
//!
//! - **Round 1 ([`part1`])**: Each participant samples a degree `t - 1` secret polynomial from a
//!   fresh, secret CSPRNG `seed`, broadcasts Feldman VSS commitments `[C_0, ..., C_{t-1}]`, and
//!   attaches a Schnorr proof-of-knowledge of the secret constant term `a_0` bound to its
//!   [`ParticipantId`].
//! - **Round 2 ([`part2`])**: Consumes [`Round1SecretPackage`] by value (preventing multi-roster
//!   polynomial extraction), verifies every peer's Schnorr PoK, binds the canonical Round 1
//!   transcript digest into [`Round2SecretPackage`], and evaluates confidential [`Round2Package`]s
//!   addressed to each peer.
//! - **Round 3 ([`part3`])**: Consumes [`Round2SecretPackage`] by value, verifies the Round 1
//!   transcript matches Round 2, verifies every incoming share `s_{j->i}` against the sender's
//!   Feldman VSS commitments (`[s_{j->i}]G == sum_{k=0}^{t-1} [i^k] C_{j,k}`), sums its final
//!   secret share `s_i = sum_j f_j(i) mod L`, and derives the identical group public key
//!   `PK = sum_j C_{j,0}` and [`PublicKeyPackage`].
//!
//! # Transport Security Requirements
//! This module is pure `#![blaze::sans_io]`. Callers MUST deliver:
//! - Round 1 [`Round1Package`]s over an **authenticated consistent-broadcast** channel so every
//!   honest participant receives the same Round 1 transcript.
//! - Round 2 [`Round2Package`]s over an **authenticated, confidential** point-to-point channel.

use core::fmt;
use core::mem;

use blaze_ed25519::sha512::Sha512;
use blaze_int::Cast;

use crate::group::{GroupElement, Point, Scalar, SecretScalar, ct_bytes_eq_64};
use crate::hash::{CONTEXT_STRING, derive_nonzero_scalar, h_dkg_challenge};
use crate::keys::{
    KeyPackage, PublicKeyPackage, SigningShare, VerifiableSecretSharingCommitment, VerifyingShare,
    VerifyingShareEntry, eval_polynomial, validate_threshold_params,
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
    coefficients: [Scalar; MAX_PARTICIPANTS],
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

    fn consume(
        mut self,
    ) -> (ParticipantId, u16, u16, SecretPolynomial, VerifiableSecretSharingCommitment) {
        let coeffs = mem::replace(&mut self.coefficients, [Scalar::ZERO; MAX_PARTICIPANTS]);
        let commitment = self.commitment.clone();
        (self.identifier, self.min_signers, self.max_signers, SecretPolynomial(coeffs), commitment)
    }
}

struct SecretPolynomial([Scalar; MAX_PARTICIPANTS]);

impl Drop for SecretPolynomial {
    fn drop(&mut self) {
        zeroize_scalars(&mut self.0);
    }
}

impl Drop for Round1SecretPackage {
    fn drop(&mut self) {
        for coeff in &mut self.coefficients {
            coeff.zeroize();
        }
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
        if idx < self.len { self.entries[idx].as_ref() } else { None }
    }

    /// Borrows the outbound package addressed to `recipient`.
    #[must_use]
    pub fn for_recipient(&self, recipient: ParticipantId) -> Option<&Round2Package> {
        for slot in &self.entries[..self.len] {
            if let Some(pkg) = slot
                && pkg.recipient == recipient
            {
                return Some(pkg);
            }
        }
        None
    }

    /// Moves out the outbound package addressed to `recipient` without cloning secret shares,
    /// maintaining a dense `0..self.len()` prefix.
    #[must_use]
    pub fn take_for_recipient(&mut self, recipient: ParticipantId) -> Option<Round2Package> {
        let mut found = None;
        for (idx, slot) in self.entries[..self.len].iter().enumerate() {
            if let Some(pkg) = slot
                && pkg.recipient == recipient
            {
                found = Some(idx);
                break;
            }
        }
        let idx = found?;
        let taken = self.entries[idx].take();
        let last = self.len - 1;
        if idx != last {
            self.entries[idx] = self.entries[last].take();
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
    own_commitment: VerifiableSecretSharingCommitment,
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
    ) -> (ParticipantId, u16, u16, SigningShare, VerifiableSecretSharingCommitment, [u8; 64]) {
        (
            self.identifier,
            self.min_signers,
            self.max_signers,
            self.own_share,
            self.own_commitment,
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

    let mut coefficients = [Scalar::ZERO; MAX_PARTICIPANTS];
    for (k, slot) in coefficients[..t].iter_mut().enumerate() {
        let idx = Cast::<usize, u32>::narrow_or_stop(k);
        *slot = derive_nonzero_scalar(b"dkg-poly", seed, None, identifier.get(), idx);
    }

    let mut commit_elems = [GroupElement::BASEPOINT; MAX_PARTICIPANTS];
    for (dst, coeff) in commit_elems[..t].iter_mut().zip(&coefficients[..t]) {
        *dst = match GroupElement::mul_base(coeff) {
            Ok(elem) => elem,
            Err(e) => {
                zeroize_scalars(&mut coefficients[..t]);
                return Err(e);
            }
        };
    }

    let commitment = match VerifiableSecretSharingCommitment::new(&commit_elems[..t]) {
        Ok(c) => c,
        Err(e) => {
            zeroize_scalars(&mut coefficients[..t]);
            return Err(e);
        }
    };

    // Schnorr PoK of a_{i,0}: k <- H(seed), R = [k]G, c = HDKG(i || C_0 || R), z = k + a_0 * c.
    let pok_nonce =
        SecretScalar::new(derive_nonzero_scalar(b"dkg-pok", seed, None, identifier.get(), 0));
    let pok_r = match GroupElement::mul_base(pok_nonce.as_scalar()) {
        Ok(r) => r,
        Err(e) => {
            zeroize_scalars(&mut coefficients[..t]);
            return Err(e);
        }
    };
    let pok_c = h_dkg_challenge(identifier, &commitment.group_public_key(), &pok_r);
    let pok_z = pok_nonce.as_scalar().add(&coefficients[0].mul(&pok_c));
    let proof_of_knowledge = ProofOfKnowledge { r: pok_r, z: pok_z };

    let round1_pkg =
        Round1Package { sender: identifier, commitment: commitment.clone(), proof_of_knowledge };
    let secret_pkg =
        Round1SecretPackage { identifier, min_signers, max_signers, coefficients, commitment };

    Ok((secret_pkg, round1_pkg))
}

/// DKG Round 2: consumes [`Round1SecretPackage`] by value (preventing multi-roster polynomial
/// extraction), verifies all `max_signers - 1` peer Round 1 packages (commitment counts and
/// Schnorr proofs-of-knowledge), binds the Round 1 transcript digest, and evaluates confidential
/// polynomial shares for each peer.
pub fn part2(
    secret_package: Round1SecretPackage,
    round1_packages: &[Round1Package],
) -> Result<(Round2SecretPackage, Round2Packages), FrostError> {
    let (self_id, min_signers, max_signers, secret_poly, own_commitment) = secret_package.consume();
    validate_round1_packages(self_id, min_signers, max_signers, round1_packages)?;
    let round1_digest = compute_round1_transcript_digest(round1_packages);

    let t = usize::from(min_signers);
    let mut own_scalar = eval_polynomial(&secret_poly.0[..t], self_id);
    let own_share = match SigningShare::from_scalar(own_scalar) {
        Ok(s) => {
            own_scalar.zeroize();
            s
        }
        Err(e) => {
            own_scalar.zeroize();
            return Err(e);
        }
    };

    let mut outbound: [Option<Round2Package>; MAX_PARTICIPANTS] = [const { None }; MAX_PARTICIPANTS];
    for (idx, peer_pkg) in round1_packages.iter().enumerate() {
        let mut peer_scalar = eval_polynomial(&secret_poly.0[..t], peer_pkg.sender);
        let share = match SigningShare::from_scalar(peer_scalar) {
            Ok(s) => {
                peer_scalar.zeroize();
                s
            }
            Err(e) => {
                peer_scalar.zeroize();
                return Err(e);
            }
        };
        outbound[idx] = Some(Round2Package::new(self_id, peer_pkg.sender, share));
    }

    let round2_secret = Round2SecretPackage {
        identifier: self_id,
        min_signers,
        max_signers,
        own_share,
        own_commitment,
        round1_digest,
    };

    Ok((round2_secret, Round2Packages { entries: outbound, len: round1_packages.len() }))
}

/// DKG Round 3: consumes [`Round2SecretPackage`] by value, verifies the Round 1 transcript matches
/// Round 2, verifies every peer's Feldman VSS share, aggregates the participant's long-lived
/// [`KeyPackage`], and derives the group [`PublicKeyPackage`].
pub fn part3(
    round2_secret: Round2SecretPackage,
    round1_packages: &[Round1Package],
    round2_packages: &[Round2Package],
) -> Result<(KeyPackage, PublicKeyPackage), FrostError> {
    let (self_id, min_signers, max_signers, own_share, own_commitment, expected_r1_digest) =
        round2_secret.consume();
    validate_round1_packages(self_id, min_signers, max_signers, round1_packages)?;

    let actual_r1_digest = compute_round1_transcript_digest(round1_packages);
    if !ct_bytes_eq_64(&actual_r1_digest, &expected_r1_digest) {
        return Err(FrostError::TranscriptMismatch);
    }

    let expected_peers = usize::from(max_signers) - 1;
    if round2_packages.len() != expected_peers {
        return Err(FrostError::InvalidRound2PackageCount {
            expected: expected_peers,
            actual: round2_packages.len(),
        });
    }

    // Validate recipients, uniqueness of senders, and Feldman VSS equation for every incoming share.
    for (idx, r2) in round2_packages.iter().enumerate() {
        if r2.recipient != self_id {
            return Err(FrostError::WrongRecipient { expected: self_id, actual: r2.recipient });
        }
        if r2.sender == self_id {
            return Err(FrostError::DuplicateParticipant(r2.sender));
        }
        for other in &round2_packages[idx + 1..] {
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

    // Combine Feldman VSS polynomial commitments C_k = C_{i,k} + sum_{j != i} C_{j,k}.
    let t = usize::from(min_signers);
    let mut combined_commitments = [Point::IDENTITY; MAX_PARTICIPANTS];
    for (k, dst) in combined_commitments[..t].iter_mut().enumerate() {
        let mut acc = own_commitment.as_slice()[k].to_point();
        for r1 in round1_packages {
            acc = acc.add(&r1.commitment.as_slice()[k].to_point());
        }
        *dst = acc;
    }

    let group_public_key = GroupElement::from_prime_order_point(&combined_commitments[0])?;
    let key_package =
        KeyPackage::new(self_id, signing_share, group_public_key, min_signers, max_signers)?;

    // Derive every participant's verifying share Y_m = sum_{k=0}^{t-1} [m^k] C_k.
    let n = usize::from(max_signers);
    let mut entries = [VerifyingShareEntry {
        identifier: self_id,
        verifying_share: key_package.verifying_share(),
    }; MAX_PARTICIPANTS];

    // Cross-check our own verifying share against the combined polynomial commitment.
    let own_expected = eval_points_horner(&combined_commitments[..t], self_id);
    if !own_expected.equals(&key_package.verifying_share().as_element().to_point()) {
        return Err(FrostError::InvalidVssShare { sender: self_id, recipient: self_id });
    }
    entries[0] = VerifyingShareEntry {
        identifier: self_id,
        verifying_share: key_package.verifying_share(),
    };

    for (idx, r1) in round1_packages.iter().enumerate() {
        let y_point = eval_points_horner(&combined_commitments[..t], r1.sender);
        let y_elem = GroupElement::from_prime_order_point(&y_point)?;
        entries[idx + 1] = VerifyingShareEntry {
            identifier: r1.sender,
            verifying_share: VerifyingShare::from_element(y_elem),
        };
    }

    let public_key_package = PublicKeyPackage::new(group_public_key, &entries[..n], min_signers)?;

    Ok((key_package, public_key_package))
}

/// Computes an order-independent canonical SHA-512 digest of the peer Round 1 packages.
fn compute_round1_transcript_digest(round1_packages: &[Round1Package]) -> [u8; 64] {
    let mut order = [0usize; MAX_PARTICIPANTS];
    let len = round1_packages.len();
    for (idx, slot) in order[..len].iter_mut().enumerate() {
        *slot = idx;
    }
    order[..len].sort_unstable_by_key(|&idx| round1_packages[idx].sender);

    let mut hasher = Sha512::new();
    hasher.update(CONTEXT_STRING);
    hasher.update(b"dkg-r1-transcript");
    for &idx in &order[..len] {
        let pkg = &round1_packages[idx];
        hasher.update(&pkg.sender.to_bytes());
        for elem in pkg.commitment.as_slice() {
            hasher.update(elem.as_bytes());
        }
        hasher.update(pkg.proof_of_knowledge.r.as_bytes());
        hasher.update(&pkg.proof_of_knowledge.z.to_bytes());
    }
    hasher.finalize()
}

fn validate_round1_packages(
    self_id: ParticipantId,
    min_signers: u16,
    max_signers: u16,
    round1_packages: &[Round1Package],
) -> Result<(), FrostError> {
    validate_threshold_params(min_signers, max_signers)?;
    let expected_peers = usize::from(max_signers) - 1;
    if round1_packages.len() != expected_peers {
        return Err(FrostError::InvalidRound1PackageCount {
            expected: expected_peers,
            actual: round1_packages.len(),
        });
    }
    let expected_commitments = usize::from(min_signers);
    for (idx, pkg) in round1_packages.iter().enumerate() {
        if pkg.sender == self_id {
            return Err(FrostError::DuplicateParticipant(self_id));
        }
        for other in &round1_packages[idx + 1..] {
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
    let mut acc = commitments[commitments.len() - 1];
    let mut k = commitments.len() - 1;
    while k > 0 {
        k -= 1;
        acc = acc.mul_u16(id.get()).add(&commitments[k]);
    }
    acc
}

fn zeroize_scalars(slice: &mut [Scalar]) {
    for scalar in slice.iter_mut() {
        scalar.zeroize();
    }
}
