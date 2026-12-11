//! Hybrid post-quantum digital signatures combining classical RFC 8032 **Ed25519** and
//! FIPS 204 **ML-DSA-65** (`Ed25519 + ML-DSA-65`).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero heap allocation,
//! zero integer narrowing `as` casts, zero panicking slice indexing, and zero ambient RNG.
//!
//! # Construction & Security Properties
//!
//! - **Domain-separated composite transcript (`"blaze-hybrid-sig-v1"`):**
//!   `T = SHA3-512("blaze-hybrid-sig-v1\0" || le64(ctx.len()) || ctx || ed25519_pk (32) || mldsa65_pk (1952) || msg)`.
//!   Binding both public keys into `T` enforces non-separability (BUFF / composite-key binding):
//!   neither component signature can be re-attributed to a different hybrid verifying key.
//! - **Dual signature (`3373` bytes = `64 + 3309`):**
//!   - Bytes `0..64`: RFC 8032 Ed25519 signature over `T`.
//!   - Bytes `64..3373`: FIPS 204 pure `ML-DSA-65` signature over `T` with FIPS 204 context
//!     `b"blaze-hybrid-sig-v1"`.
//! - **Strict AND verification:** BOTH classical Ed25519 (`blaze-ed25519` strict RFC 8032 §5.1.7)
//!   AND FIPS 204 `ML-DSA-65` MUST verify; failure of either component returns a typed error loudly.
//!   Designed for drop-in use in `tlog.rs`, `hop_chain.rs`, `blaze-p2p`, and `ActorCapToken`.

#![blaze::sans_io]

use core::fmt;

use crate::ct::zeroize_bytes;
use crate::ed25519_sign::Ed25519SigningKey;
use crate::mldsa65::{
    ML_DSA_65_PK_LEN, ML_DSA_65_RND_LEN, ML_DSA_65_SEED_LEN, ML_DSA_65_SIG_LEN, MlDsa65PublicKey,
    MlDsa65SecretKey, MlDsa65Signature, MlDsaError, ml_dsa_65_keygen, ml_dsa_65_sign,
    ml_dsa_65_verify,
};
use crate::sha3::{Sha3_512, Shake256};

/// Classical Ed25519 public key length in bytes.
pub const ED25519_PK_LEN: usize = 32;
/// Classical Ed25519 signature length in bytes.
pub const ED25519_SIG_LEN: usize = 64;
/// Hybrid `Ed25519 + ML-DSA-65` verifying (public) key length in bytes (`32 + 1952 = 1984`).
pub const HYBRID_SIG_PK_LEN: usize = ED25519_PK_LEN + ML_DSA_65_PK_LEN;
/// Hybrid `Ed25519 + ML-DSA-65` signature length in bytes (`64 + 3309 = 3373`).
pub const HYBRID_SIG_LEN: usize = ED25519_SIG_LEN + ML_DSA_65_SIG_LEN;
/// Master seed length in bytes for [`HybridSigningKey::generate`].
pub const HYBRID_SIG_SEED_LEN: usize = 32;

/// Domain-separation label for hybrid `Ed25519 + ML-DSA-65` transcripts and FIPS 204 context.
pub const HYBRID_SIG_DOMAIN: &[u8] = b"blaze-hybrid-sig-v1";
const HYBRID_SIG_TRANSCRIPT_PREFIX: &[u8] = b"blaze-hybrid-sig-v1\0";
const HYBRID_KEYGEN_DOMAIN_PREFIX: &[u8] = b"blaze-hybrid-keygen-v1\0";

const _: () = {
    assert!(HYBRID_SIG_PK_LEN == 1984);
    assert!(HYBRID_SIG_LEN == 3373);
    assert!(HYBRID_SIG_DOMAIN.len() <= 255);
};

/// Error returned by hybrid `Ed25519 + ML-DSA-65` decoding, signing, or verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HybridSigError {
    /// Wire slice length did not match the fixed hybrid key or signature size.
    InvalidLength { expected: usize, got: usize },
    /// The classical Ed25519 signature component failed strict RFC 8032 verification.
    Ed25519Invalid,
    /// The post-quantum FIPS 204 `ML-DSA-65` component failed decoding, signing, or verification.
    MlDsa(MlDsaError),
}

impl From<MlDsaError> for HybridSigError {
    #[inline]
    fn from(err: MlDsaError) -> Self {
        Self::MlDsa(err)
    }
}

impl fmt::Display for HybridSigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HybridSigError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::hybrid_sig: invalid byte length (expected {expected}, got {got})"
            ),
            HybridSigError::Ed25519Invalid => {
                f.write_str("blaze-pqc::hybrid_sig: Ed25519 signature component is invalid")
            }
            HybridSigError::MlDsa(err) => {
                write!(f, "blaze-pqc::hybrid_sig: ML-DSA-65 component failed ({err})")
            }
        }
    }
}

impl core::error::Error for HybridSigError {}

/// Compute the 64-byte domain-separated SHA3-512 transcript signed by BOTH Ed25519 and ML-DSA-65:
/// `SHA3-512("blaze-hybrid-sig-v1\0" || le64(ctx.len()) || ctx || ed25519_pk || mldsa65_pk || msg)`.
#[must_use]
pub fn hybrid_sig_transcript(vk: &HybridVerifyingKey, ctx: &[u8], msg: &[u8]) -> [u8; 64] {
    let ctx_len = u64::try_from(ctx.len()).unwrap_or(u64::MAX).to_le_bytes();
    let mut h = Sha3_512::new();
    h.update(HYBRID_SIG_TRANSCRIPT_PREFIX);
    h.update(&ctx_len);
    h.update(ctx);
    h.update(&vk.ed25519);
    h.update(vk.mldsa65.as_bytes());
    h.update(msg);
    h.finalize()
}

/// Hybrid `Ed25519 + ML-DSA-65` verifying (public) key (`1984` bytes: `ed25519 (32) || mldsa65 (1952)`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HybridVerifyingKey {
    ed25519: [u8; ED25519_PK_LEN],
    mldsa65: MlDsa65PublicKey,
}

impl HybridVerifyingKey {
    /// Construct a hybrid verifying key from its classical Ed25519 and post-quantum `ML-DSA-65`
    /// public keys.
    #[inline]
    #[must_use]
    pub fn from_parts(ed25519: [u8; ED25519_PK_LEN], mldsa65: MlDsa65PublicKey) -> Self {
        Self { ed25519, mldsa65 }
    }

    /// Decode a 1984-byte wire-encoded hybrid verifying key (`ed25519 (32) || mldsa65 (1952)`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HybridSigError> {
        if bytes.len() != HYBRID_SIG_PK_LEN {
            return Err(HybridSigError::InvalidLength {
                expected: HYBRID_SIG_PK_LEN,
                got: bytes.len(),
            });
        }
        let mut ed25519 = [0u8; ED25519_PK_LEN];
        if let Some(src) = bytes.get(..ED25519_PK_LEN) {
            ed25519.copy_from_slice(src);
        }
        let pq_slice = bytes.get(ED25519_PK_LEN..HYBRID_SIG_PK_LEN).ok_or(
            HybridSigError::InvalidLength { expected: HYBRID_SIG_PK_LEN, got: bytes.len() },
        )?;
        let mldsa65 = MlDsa65PublicKey::from_bytes(pq_slice)?;
        Ok(Self { ed25519, mldsa65 })
    }

    /// Encode as a canonical 1984-byte array (`ed25519 (32) || mldsa65 (1952)`).
    #[must_use]
    pub fn to_bytes(&self) -> [u8; HYBRID_SIG_PK_LEN] {
        let mut out = [0u8; HYBRID_SIG_PK_LEN];
        if let Some(dst) = out.get_mut(..ED25519_PK_LEN) {
            dst.copy_from_slice(&self.ed25519);
        }
        if let Some(dst) = out.get_mut(ED25519_PK_LEN..HYBRID_SIG_PK_LEN) {
            dst.copy_from_slice(self.mldsa65.as_bytes());
        }
        out
    }

    /// Borrow the 32-byte classical Ed25519 public key.
    #[inline]
    #[must_use]
    pub const fn ed25519_bytes(&self) -> &[u8; ED25519_PK_LEN] {
        &self.ed25519
    }

    /// Borrow the 1952-byte post-quantum `ML-DSA-65` public key.
    #[inline]
    #[must_use]
    pub const fn mldsa65(&self) -> &MlDsa65PublicKey {
        &self.mldsa65
    }

    /// Verify BOTH the classical Ed25519 signature AND the post-quantum FIPS 204 `ML-DSA-65`
    /// signature over the domain-separated `"blaze-hybrid-sig-v1"` transcript.
    ///
    /// Fails loudly if either component fails.
    pub fn verify(
        &self,
        msg: &[u8],
        ctx: &[u8],
        sig: &HybridSignature,
    ) -> Result<(), HybridSigError> {
        let transcript = hybrid_sig_transcript(self, ctx, msg);

        let mut ed_sig = [0u8; ED25519_SIG_LEN];
        if let Some(src) = sig.bytes.get(..ED25519_SIG_LEN) {
            ed_sig.copy_from_slice(src);
        }
        blaze_ed25519::verify(&self.ed25519, &transcript, &ed_sig)
            .map_err(|_| HybridSigError::Ed25519Invalid)?;

        let pq_slice = sig.bytes.get(ED25519_SIG_LEN..HYBRID_SIG_LEN).ok_or(
            HybridSigError::InvalidLength { expected: HYBRID_SIG_LEN, got: sig.bytes.len() },
        )?;
        let pq_sig = MlDsa65Signature::from_bytes(pq_slice)?;
        ml_dsa_65_verify(&self.mldsa65, &transcript, HYBRID_SIG_DOMAIN, &pq_sig)
            .map_err(HybridSigError::from)
    }
}

/// Hybrid `Ed25519 + ML-DSA-65` signature (`3373` bytes: `ed25519 (64) || mldsa65 (3309)`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HybridSignature {
    bytes: [u8; HYBRID_SIG_LEN],
}

impl HybridSignature {
    /// Decode a 3373-byte hybrid signature.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HybridSigError> {
        if bytes.len() != HYBRID_SIG_LEN {
            return Err(HybridSigError::InvalidLength {
                expected: HYBRID_SIG_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; HYBRID_SIG_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Assemble a hybrid signature from its 64-byte Ed25519 and 3309-byte `ML-DSA-65` components.
    #[must_use]
    pub fn from_parts(ed25519: &[u8; ED25519_SIG_LEN], mldsa65: &MlDsa65Signature) -> Self {
        let mut bytes = [0u8; HYBRID_SIG_LEN];
        if let Some(dst) = bytes.get_mut(..ED25519_SIG_LEN) {
            dst.copy_from_slice(ed25519);
        }
        if let Some(dst) = bytes.get_mut(ED25519_SIG_LEN..HYBRID_SIG_LEN) {
            dst.copy_from_slice(mldsa65.as_bytes());
        }
        Self { bytes }
    }

    /// Borrow the canonical 3373-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; HYBRID_SIG_LEN] {
        &self.bytes
    }

    /// Extract the 64-byte classical Ed25519 signature component.
    #[must_use]
    pub fn ed25519_bytes(&self) -> [u8; ED25519_SIG_LEN] {
        let mut out = [0u8; ED25519_SIG_LEN];
        if let Some(src) = self.bytes.get(..ED25519_SIG_LEN) {
            out.copy_from_slice(src);
        }
        out
    }

    /// Extract the 3309-byte post-quantum `ML-DSA-65` signature component.
    pub fn mldsa65(&self) -> Result<MlDsa65Signature, HybridSigError> {
        let pq_slice = self.bytes.get(ED25519_SIG_LEN..HYBRID_SIG_LEN).ok_or(
            HybridSigError::InvalidLength { expected: HYBRID_SIG_LEN, got: self.bytes.len() },
        )?;
        MlDsa65Signature::from_bytes(pq_slice).map_err(HybridSigError::from)
    }
}

/// Hybrid `Ed25519 + ML-DSA-65` signing key.
///
/// Redacts all secret key material in `Debug` and zeroizes both underlying secret keys on `Drop`.
pub struct HybridSigningKey {
    ed25519: Ed25519SigningKey,
    mldsa65: MlDsa65SecretKey,
    verifying_key: HybridVerifyingKey,
}

impl HybridSigningKey {
    /// Deterministically derive a hybrid `Ed25519 + ML-DSA-65` signing key from a single 32-byte
    /// master seed via `SHAKE256("blaze-hybrid-keygen-v1\0" || seed, 64)`.
    #[must_use]
    pub fn generate(seed: &[u8; HYBRID_SIG_SEED_LEN]) -> Self {
        let mut expanded = [0u8; 64];
        let mut xof = Shake256::new();
        xof.update(HYBRID_KEYGEN_DOMAIN_PREFIX);
        xof.update(seed);
        xof.finalize_xof().read(&mut expanded);

        let mut ed_seed = [0u8; 32];
        let mut pq_seed = [0u8; ML_DSA_65_SEED_LEN];
        if let Some(src) = expanded.get(0..32) {
            ed_seed.copy_from_slice(src);
        }
        if let Some(src) = expanded.get(32..64) {
            pq_seed.copy_from_slice(src);
        }
        zeroize_bytes(&mut expanded);

        let key = Self::from_seeds(&ed_seed, &pq_seed);
        zeroize_bytes(&mut ed_seed);
        zeroize_bytes(&mut pq_seed);
        key
    }

    /// Deterministically construct a hybrid signing key from separate 32-byte Ed25519 and
    /// `ML-DSA-65` seeds.
    #[must_use]
    pub fn from_seeds(ed25519_seed: &[u8; 32], mldsa65_seed: &[u8; ML_DSA_65_SEED_LEN]) -> Self {
        let ed25519 = Ed25519SigningKey::from_seed(ed25519_seed);
        let (mldsa65_pk, mldsa65) = ml_dsa_65_keygen(mldsa65_seed);
        let verifying_key = HybridVerifyingKey::from_parts(*ed25519.public_key(), mldsa65_pk);
        Self { ed25519, mldsa65, verifying_key }
    }

    /// Construct a hybrid signing key from existing classical and post-quantum signing keys,
    /// deriving the corresponding [`HybridVerifyingKey`].
    #[must_use]
    pub fn from_components(ed25519: Ed25519SigningKey, mldsa65: MlDsa65SecretKey) -> Self {
        let mldsa65_pk = mldsa65.derive_public_key();
        let verifying_key = HybridVerifyingKey::from_parts(*ed25519.public_key(), mldsa65_pk);
        Self { ed25519, mldsa65, verifying_key }
    }

    /// Borrow the 1984-byte hybrid verifying key.
    #[inline]
    #[must_use]
    pub const fn verifying_key(&self) -> &HybridVerifyingKey {
        &self.verifying_key
    }

    /// Sign `(msg, ctx)` with BOTH Ed25519 and FIPS 204 `ML-DSA-65` over the domain-separated
    /// `"blaze-hybrid-sig-v1"` transcript.
    ///
    /// Pass `rnd = &[0u8; 32]` for deterministic `ML-DSA-65` signing or explicit 32-byte entropy
    /// for hedged mode.
    pub fn sign(
        &self,
        msg: &[u8],
        ctx: &[u8],
        rnd: &[u8; ML_DSA_65_RND_LEN],
    ) -> Result<HybridSignature, HybridSigError> {
        let transcript = hybrid_sig_transcript(&self.verifying_key, ctx, msg);
        let ed_sig = self.ed25519.sign(&transcript);
        let pq_sig = ml_dsa_65_sign(&self.mldsa65, &transcript, HYBRID_SIG_DOMAIN, rnd)?;
        Ok(HybridSignature::from_parts(&ed_sig, &pq_sig))
    }

    /// Deterministically sign `(msg, ctx)` (FIPS 204 deterministic mode `rnd = [0u8; 32]`).
    pub fn sign_deterministic(
        &self,
        msg: &[u8],
        ctx: &[u8],
    ) -> Result<HybridSignature, HybridSigError> {
        self.sign(msg, ctx, &[0u8; ML_DSA_65_RND_LEN])
    }
}

impl fmt::Debug for HybridSigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HybridSigningKey")
            .field("verifying_key", &self.verifying_key)
            .field("secret", &"[REDACTED]")
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use std::format;

    use super::{
        ED25519_SIG_LEN, HYBRID_SIG_LEN, HYBRID_SIG_PK_LEN, HybridSigError, HybridSignature,
        HybridSigningKey, HybridVerifyingKey, hybrid_sig_transcript,
    };
    use crate::mldsa65::{MlDsaError, ml_dsa_65_keygen, ml_dsa_65_sign};

    #[test]
    fn hybrid_sign_verify_round_trip_and_wire_encoding() {
        let sk = HybridSigningKey::generate(&[0x11u8; 32]);
        let vk = sk.verifying_key();
        assert!(format!("{sk:?}").contains("[REDACTED]"));

        // Wire round-trip for verifying key.
        let vk_bytes = vk.to_bytes();
        assert_eq!(vk_bytes.len(), HYBRID_SIG_PK_LEN);
        let vk_rt = HybridVerifyingKey::from_bytes(&vk_bytes).expect("vk round-trip");
        assert_eq!(&vk_rt, vk);

        let msg = b"blaze transparency log signed tree head v1";
        let ctx = b"blaze-tlog-sth";
        let sig_det = sk.sign_deterministic(msg, ctx).expect("det sign");
        assert_eq!(sig_det.as_bytes().len(), HYBRID_SIG_LEN);
        assert_eq!(vk_rt.verify(msg, ctx, &sig_det), Ok(()));

        // Hedged signing differs in bytes yet verifies identically.
        let sig_hedged = sk.sign(msg, ctx, &[0x77u8; 32]).expect("hedged sign");
        assert_ne!(sig_hedged, sig_det);
        assert_eq!(vk_rt.verify(msg, ctx, &sig_hedged), Ok(()));

        // Signature wire round-trip.
        let sig_rt = HybridSignature::from_bytes(sig_det.as_bytes()).expect("sig round-trip");
        assert_eq!(vk_rt.verify(msg, ctx, &sig_rt), Ok(()));

        // Wrong message or wrong context fails loudly.
        assert_eq!(
            vk_rt.verify(b"blaze transparency log signed tree head v2", ctx, &sig_det),
            Err(HybridSigError::Ed25519Invalid)
        );
        assert_eq!(
            vk_rt.verify(msg, b"blaze-hop-chain", &sig_det),
            Err(HybridSigError::Ed25519Invalid)
        );
    }

    #[test]
    fn hybrid_rejects_single_component_and_cross_key_forgeries() {
        let sk_a = HybridSigningKey::generate(&[0xa1u8; 32]);
        let sk_b = HybridSigningKey::generate(&[0xb2u8; 32]);
        let vk_a = sk_a.verifying_key();
        let vk_b = sk_b.verifying_key();

        let msg = b"actor capability token payload";
        let ctx = b"actor-cap-token";
        let sig_a = sk_a.sign_deterministic(msg, ctx).expect("sign a");
        let sig_b = sk_b.sign_deterministic(msg, ctx).expect("sign b");

        // 1) Valid ML-DSA-65 + tampered Ed25519 -> Ed25519Invalid.
        let mut bad_ed = *sig_a.as_bytes();
        bad_ed[0] ^= 0x01;
        let bad_ed_sig = HybridSignature::from_bytes(&bad_ed).expect("len");
        assert_eq!(vk_a.verify(msg, ctx, &bad_ed_sig), Err(HybridSigError::Ed25519Invalid));

        // 2) Valid Ed25519 + tampered ML-DSA-65 -> MlDsa(VerificationFailed).
        let mut bad_pq = *sig_a.as_bytes();
        bad_pq[ED25519_SIG_LEN] ^= 0x01;
        let bad_pq_sig = HybridSignature::from_bytes(&bad_pq).expect("len");
        assert_eq!(
            vk_a.verify(msg, ctx, &bad_pq_sig),
            Err(HybridSigError::MlDsa(MlDsaError::VerificationFailed))
        );

        // 3) Cross-component splice: Ed25519 half from A + ML-DSA-65 half from B -> rejected.
        let spliced_ab =
            HybridSignature::from_parts(&sig_a.ed25519_bytes(), &sig_b.mldsa65().expect("pq b"));
        assert_eq!(
            vk_a.verify(msg, ctx, &spliced_ab),
            Err(HybridSigError::MlDsa(MlDsaError::VerificationFailed))
        );

        // 4) Key-substitution splice: mixed verifying key (ed25519 from A, mldsa65 from B)
        // rejects spliced_ab because BOTH public keys are bound into the transcript.
        let mixed_vk = HybridVerifyingKey::from_parts(*vk_a.ed25519_bytes(), vk_b.mldsa65().clone());
        assert_eq!(mixed_vk.verify(msg, ctx, &spliced_ab), Err(HybridSigError::Ed25519Invalid));

        // 5) Standalone ML-DSA-65 signature with empty context over the same transcript cannot be
        // substituted into a hybrid signature (FIPS 204 domain separation).
        let (_pq_pk, pq_sk) = ml_dsa_65_keygen(&[0xc3u8; 32]);
        let sk_c = HybridSigningKey::from_seeds(&[0xd4u8; 32], &[0xc3u8; 32]);
        let sig_c = sk_c.sign_deterministic(msg, ctx).expect("sign c");
        let transcript_c = hybrid_sig_transcript(sk_c.verifying_key(), ctx, msg);
        let raw_pq_sig =
            ml_dsa_65_sign(&pq_sk, &transcript_c, b"", &[0u8; 32]).expect("raw pq sign");
        let domain_stripped = HybridSignature::from_parts(&sig_c.ed25519_bytes(), &raw_pq_sig);
        assert_eq!(
            sk_c.verifying_key().verify(msg, ctx, &domain_stripped),
            Err(HybridSigError::MlDsa(MlDsaError::VerificationFailed))
        );
    }
}
