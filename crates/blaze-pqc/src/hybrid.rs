//! Hybrid post-quantum constructions:
//!
//! - **X-Wing** (`draft-connolly-cfrg-xwing-kem`): ML-KEM-768 + X25519 hybrid KEM combined via
//!   `SHA3-256(ss_M || ss_X || ct_X || pk_X || \.//^\)`.
//! - **Pre-Shared Key (PSK) defense-in-depth**: [`Psk`] and [`mix_psk`] mix a 256-bit symmetric
//!   secret into any KEM shared secret under an explicit domain tag via SHA3-256.
//! - **Hybrid signature verification**: [`HybridVerifyingKey`] verifies BOTH classical Ed25519
//!   (`blaze-ed25519`) AND stateless hash-based `SLH-DSA-SHAKE-128s` over the domain-separated
//!   SHA3-512 digest [`hybrid_sign_digest`].
//!
//! Pure `#![no_std]`, zero `unsafe`, zero heap allocation, zero integer narrowing casts, and zero
//! panicking slice indexing.

use core::fmt;

use crate::ml_kem::{
    MLKEM768_CT_LEN, MLKEM768_EK_LEN, MlKem768Ciphertext, MlKem768EncapKey, MlKem768KeyPair,
    SharedSecret, encapsulate_768_prevalidated,
};
use crate::sha3::{Sha3_256, Sha3_512, Shake256};
use crate::slh_dsa::{SlhDsaError, SlhDsaShake128sPublicKey, SlhDsaShake128sSignature};
use crate::x25519::{x25519_checked, x25519_public_key};
use crate::zeroize_bytes;

/// X-Wing public key length in bytes (`MLKEM768_EK_LEN (1184) + X25519 (32) = 1216`).
pub const XWING_PK_LEN: usize = MLKEM768_EK_LEN + 32;
/// X-Wing ciphertext length in bytes (`MLKEM768_CT_LEN (1088) + X25519 (32) = 1120`).
pub const XWING_CT_LEN: usize = MLKEM768_CT_LEN + 32;
/// X-Wing secret seed length in bytes (256 bits).
pub const XWING_SEED_LEN: usize = 32;
/// Canonical X-Wing combiner label (`\.//^\`, `draft-connolly-cfrg-xwing-kem`).
pub const XWING_LABEL: [u8; 6] = [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c];

const PSK_MIX_DOMAIN_PREFIX: &[u8] = b"blaze-psk-mix-v1\0";
const HYBRID_SIG_DOMAIN_PREFIX: &[u8] = b"blaze-hybrid-sig-v1\0";

/// Error returned by X-Wing key decoding, encapsulation, or decapsulation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum XWingError {
    /// Byte slice length did not match the fixed X-Wing wire length.
    InvalidLength { expected: usize, got: usize },
    /// Embedded ML-KEM-768 encapsulation key failed FIPS 203 §7.2 modulus validation.
    InvalidMlKemKey,
    /// X25519 component produced the all-zero low-order shared secret (RFC 7748 §6.1).
    WeakClassicalShare,
}

impl fmt::Display for XWingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            XWingError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::hybrid::xwing: invalid byte length (expected {expected}, got {got})"
            ),
            XWingError::InvalidMlKemKey => {
                f.write_str("blaze-pqc::hybrid::xwing: embedded ML-KEM-768 key is invalid")
            }
            XWingError::WeakClassicalShare => {
                f.write_str("blaze-pqc::hybrid::xwing: X25519 share yielded all-zero secret")
            }
        }
    }
}

impl core::error::Error for XWingError {}

// Both X-Wing and hybrid signatures concatenate two fixed-width wire components.
pub(crate) fn join_components<const A: usize, const B: usize, const N: usize>(
    first: &[u8; A],
    second: &[u8; B],
) -> [u8; N] {
    const { assert!(N == A + B) };
    let mut bytes = [0u8; N];
    let (left, right) = bytes.split_at_mut(A);
    left.copy_from_slice(first);
    right.copy_from_slice(second);
    bytes
}

/// Expand a 32-byte X-Wing seed via SHAKE256(seed, 96) per spec §5.2.
fn expand_xwing_seed(seed: &[u8; XWING_SEED_LEN], sk_x: &mut [u8; 32]) -> MlKem768KeyPair {
    let mut xof = Shake256::new();
    xof.update(seed);
    let mut reader = xof.finalize_xof();
    let mut d = [0u8; 32];
    let mut z = [0u8; 32];
    reader.read(&mut d);
    reader.read(&mut z);
    reader.read(sk_x);
    drop(reader);
    let kp_m = MlKem768KeyPair::generate(d, z);
    zeroize_bytes(&mut d);
    zeroize_bytes(&mut z);
    kp_m
}

/// X-Wing combiner: `SHA3-256(ss_M || ss_X || ct_X || pk_X || XWING_LABEL)`.
fn xwing_combiner(
    ss_m: &[u8; 32],
    ss_x: &[u8; 32],
    ct_x: &[u8; 32],
    pk_x: &[u8; 32],
) -> SharedSecret {
    let mut h = Sha3_256::new();
    h.update(ss_m);
    h.update(ss_x);
    h.update(ct_x);
    h.update(pk_x);
    h.update(&XWING_LABEL);
    SharedSecret::take_from(&mut h.finalize())
}

/// Validated X-Wing hybrid public key (`1216` bytes: `ML-KEM-768 ek || X25519 pk`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct XWingPublicKey {
    bytes: [u8; XWING_PK_LEN],
}

impl XWingPublicKey {
    /// Decode and validate a 1216-byte X-Wing public key (verifies embedded ML-KEM-768 modulus).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, XWingError> {
        if bytes.len() != XWING_PK_LEN {
            return Err(XWingError::InvalidLength { expected: XWING_PK_LEN, got: bytes.len() });
        }
        let ek_slice = bytes.get(..MLKEM768_EK_LEN).ok_or(XWingError::InvalidMlKemKey)?;
        let _ = MlKem768EncapKey::from_bytes(ek_slice).map_err(|_| XWingError::InvalidMlKemKey)?;
        let mut arr = [0u8; XWING_PK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 1216-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; XWING_PK_LEN] {
        &self.bytes
    }

    /// Encapsulate a fresh hybrid shared secret using explicit 64-byte randomness `rand`
    /// (`rand[0..32]` -> ML-KEM-768 `m`, `rand[32..64]` -> X25519 ephemeral scalar `ek_x`).
    pub fn encapsulate(&self, mut rand: [u8; 64]) -> Result<(XWingCiphertext, SharedSecret), XWingError> {
        let (ek_slice, tail) = self.bytes.split_at(MLKEM768_EK_LEN);
        let Ok(pk_x) = <&[u8; 32]>::try_from(tail) else {
            zeroize_bytes(&mut rand);
            return Err(XWingError::InvalidMlKemKey);
        };

        let mut m = [0u8; 32];
        let mut ek_x = [0u8; 32];
        let (a, b) = rand.split_at(32);
        m.copy_from_slice(a);
        ek_x.copy_from_slice(b);
        zeroize_bytes(&mut rand);

        let (ct_m, ss_m) = encapsulate_768_prevalidated(ek_slice, &mut m);

        let ct_x = x25519_public_key(ek_x);
        let mut ss_x_res = x25519_checked(ek_x, *pk_x);
        zeroize_bytes(&mut ek_x);
        let ss_x = ss_x_res.as_mut().map_err(|_| XWingError::WeakClassicalShare)?;

        let ss = xwing_combiner(ss_m.as_bytes(), ss_x, &ct_x, pk_x);
        zeroize_bytes(ss_x);

        let ct_bytes = join_components(ct_m.as_bytes(), &ct_x);
        Ok((XWingCiphertext { bytes: ct_bytes }, ss))
    }
}

/// Compact X-Wing secret key holding its 32-byte seed (expanded on demand per X-Wing §5.2).
///
/// Redacts itself in `Debug` and zeroizes on `Drop`.
pub struct XWingSecretKey {
    seed: [u8; XWING_SEED_LEN],
}

impl XWingSecretKey {
    /// Construct an X-Wing secret key directly from its 32-byte seed.
    #[inline]
    #[must_use]
    pub const fn from_seed(seed: [u8; XWING_SEED_LEN]) -> Self {
        Self { seed }
    }

    /// Decapsulate an X-Wing ciphertext, combining ML-KEM-768 implicit rejection with checked
    /// X25519 agreement.
    pub fn decapsulate(&self, ct: &XWingCiphertext) -> Result<SharedSecret, XWingError> {
        let (ct_m_slice, tail) = ct.bytes.split_at(MLKEM768_CT_LEN);
        let ct_x = <&[u8; 32]>::try_from(tail).map_err(|_|
            XWingError::InvalidLength { expected: XWING_CT_LEN, got: ct.bytes.len() },
        )?;
        let ct_m = MlKem768Ciphertext::from_bytes(ct_m_slice).map_err(|_| {
            XWingError::InvalidLength { expected: MLKEM768_CT_LEN, got: ct_m_slice.len() }
        })?;
        let mut sk_x = [0u8; 32];
        let kp_m = expand_xwing_seed(&self.seed, &mut sk_x);
        let pk_x = x25519_public_key(sk_x);
        let ss_m = kp_m.decap_key().decapsulate(&ct_m);
        let mut ss_x_res = x25519_checked(sk_x, *ct_x);
        zeroize_bytes(&mut sk_x);
        let ss_x = ss_x_res.as_mut().map_err(|_| XWingError::WeakClassicalShare)?;

        let ss = xwing_combiner(ss_m.as_bytes(), ss_x, ct_x, &pk_x);
        zeroize_bytes(ss_x);
        Ok(ss)
    }
}

impl core::fmt::Debug for XWingSecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("XWingSecretKey([REDACTED])")
    }
}

impl Drop for XWingSecretKey {
    fn drop(&mut self) {
        crate::zeroize_bytes(&mut self.seed);
    }
}

/// X-Wing ciphertext (`1120` bytes: `ML-KEM-768 ct || X25519 ephemeral pk`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct XWingCiphertext {
    bytes: [u8; XWING_CT_LEN],
}

impl XWingCiphertext {
    /// Decode the fixed-size wire representation, rejecting any other length.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, XWingError> {
        let bytes = crate::wire_bytes(bytes, |expected, got| {
            XWingError::InvalidLength { expected, got }
        })?;
        Ok(Self { bytes })
    }

    /// Borrow the wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; XWING_CT_LEN] {
        &self.bytes
    }
}

/// X-Wing hybrid KEM key pair (`ML-KEM-768 + X25519`).
pub struct XWingKeyPair {
    pk: XWingPublicKey,
    sk: XWingSecretKey,
}

impl XWingKeyPair {
    /// Deterministically generate an X-Wing key pair from a 32-byte seed (`SHAKE256(seed, 96)`).
    #[must_use]
    pub fn generate(mut seed: [u8; XWING_SEED_LEN]) -> Self {
        let mut sk_x = [0u8; 32];
        let kp_m = expand_xwing_seed(&seed, &mut sk_x);
        let pk_x = x25519_public_key(sk_x);
        zeroize_bytes(&mut sk_x);
        let pk_bytes = join_components(kp_m.encap_key().as_bytes(), &pk_x);
        let sk = XWingSecretKey { seed };
        zeroize_bytes(&mut seed);
        Self { pk: XWingPublicKey { bytes: pk_bytes }, sk }
    }

    /// Borrow the 1216-byte X-Wing public key.
    #[inline]
    #[must_use]
    pub const fn public_key(&self) -> &XWingPublicKey {
        &self.pk
    }

    /// Borrow the X-Wing secret key.
    #[inline]
    #[must_use]
    pub const fn secret_key(&self) -> &XWingSecretKey {
        &self.sk
    }
}

impl core::fmt::Debug for XWingKeyPair {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("XWingKeyPair")
            .field("pk", &self.pk)
            .field("sk", &"[REDACTED]")
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Pre-Shared Key (PSK) defense-in-depth mixer
// ---------------------------------------------------------------------------

/// A 256-bit symmetric pre-shared key for defense-in-depth mixing into asymmetric key exchange.
///
/// Redacts itself in `Debug` and zeroizes its storage on `Drop`.
pub struct Psk([u8; 32]);

impl Psk {
    /// Construct a `Psk` from 32 secret bytes.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Borrow the 32 PSK bytes.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl core::fmt::Debug for Psk {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Psk([REDACTED])")
    }
}

impl Drop for Psk {
    fn drop(&mut self) {
        crate::zeroize_bytes(&mut self.0);
    }
}

/// Mix a 256-bit pre-shared key `psk` and explicit `domain` into `shared_secret`:
/// `SHA3-256("blaze-psk-mix-v1\0" || le64(domain.len()) || domain || shared_secret || psk)`.
///
/// Preserves confidentiality even if both classical and lattice KEM assumptions were broken,
/// provided the 256-bit symmetric PSK remains secret and SHA3-256 remains preimage-resistant.
#[must_use]
pub fn mix_psk(shared_secret: &SharedSecret, psk: &Psk, domain: &[u8]) -> SharedSecret {
    let domain_len = u64::try_from(domain.len()).unwrap_or(u64::MAX).to_le_bytes();
    let mut h = Sha3_256::new();
    h.update(PSK_MIX_DOMAIN_PREFIX);
    h.update(&domain_len);
    h.update(domain);
    h.update(shared_secret.as_bytes());
    h.update(psk.as_bytes());
    SharedSecret::take_from(&mut h.finalize())
}

// ---------------------------------------------------------------------------
// Hybrid signature verification (Ed25519 + SLH-DSA-SHAKE-128s)
// ---------------------------------------------------------------------------

/// Error returned when hybrid (`Ed25519 + SLH-DSA-SHAKE-128s`) verification fails.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HybridSignError {
    /// The classical Ed25519 signature component failed strict verification.
    Ed25519Invalid,
    /// The hash-based SLH-DSA-SHAKE-128s signature component failed verification.
    SlhDsa(SlhDsaError),
}

impl From<SlhDsaError> for HybridSignError {
    #[inline]
    fn from(err: SlhDsaError) -> Self {
        Self::SlhDsa(err)
    }
}

impl fmt::Display for HybridSignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HybridSignError::Ed25519Invalid => {
                f.write_str("blaze-pqc::hybrid: Ed25519 signature component is invalid")
            }
            HybridSignError::SlhDsa(err) => {
                write!(f, "blaze-pqc::hybrid: SLH-DSA component failed ({err})")
            }
        }
    }
}

impl core::error::Error for HybridSignError {}

/// Domain-separated SHA3-512 message digest signed by both Ed25519 and SLH-DSA-SHAKE-128s:
/// `SHA3-512("blaze-hybrid-sig-v1\0" || le64(ctx.len()) || ctx || msg)`.
#[must_use]
pub fn hybrid_sign_digest(ctx: &[u8], msg: &[u8]) -> [u8; 64] {
    let mut h = signature_prefix(ctx);
    h.update(msg);
    h.finalize()
}

pub(crate) fn signature_prefix(ctx: &[u8]) -> Sha3_512 {
    let ctx_len = u64::try_from(ctx.len()).unwrap_or(u64::MAX).to_le_bytes();
    let mut h = Sha3_512::new();
    h.update(HYBRID_SIG_DOMAIN_PREFIX);
    h.update(&ctx_len);
    h.update(ctx);
    h
}

/// Dual verifying key requiring BOTH classical Ed25519 and hash-based SLH-DSA-SHAKE-128s
/// signatures to pass.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HybridVerifyingKey {
    /// Classical 32-byte Ed25519 public key (strict RFC 8032 §5.1.7 verification).
    pub ed25519: [u8; 32],
    /// Post-quantum hash-based 32-byte `SLH-DSA-SHAKE-128s` public key.
    pub slh_dsa: SlhDsaShake128sPublicKey,
}

/// Dual signature carrying both Ed25519 (64 bytes) and `SLH-DSA-SHAKE-128s` (7856 bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HybridSignature {
    /// Classical 64-byte Ed25519 signature over [`hybrid_sign_digest`].
    pub ed25519: [u8; 64],
    /// Hash-based 7856-byte `SLH-DSA-SHAKE-128s` signature over `(&digest, ctx)`.
    pub slh_dsa: SlhDsaShake128sSignature,
}

impl HybridVerifyingKey {
    /// Verify BOTH the Ed25519 signature over `hybrid_sign_digest(ctx, msg)` AND the
    /// `SLH-DSA-SHAKE-128s` signature over `(&digest, ctx)`. Fails if either component fails.
    pub fn verify(
        &self,
        msg: &[u8],
        ctx: &[u8],
        sig: &HybridSignature,
    ) -> Result<(), HybridSignError> {
        if ctx.len() > 255 {
            return Err(SlhDsaError::ContextTooLong { len: ctx.len() }.into());
        }
        let mut digest = hybrid_sign_digest(ctx, msg);
        let result = blaze_ed25519::verify(&self.ed25519, &digest, &sig.ed25519)
            .map_err(|_| HybridSignError::Ed25519Invalid)
            .and_then(|()| self.slh_dsa.verify(&digest, ctx, &sig.slh_dsa).map_err(HybridSignError::from));
        zeroize_bytes(&mut digest);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::{
        HybridSignError, HybridSignature, HybridVerifyingKey, MLKEM768_CT_LEN, MLKEM768_EK_LEN,
        Psk, SharedSecret, XWING_CT_LEN, XWING_PK_LEN, XWING_SEED_LEN, XWingCiphertext,
        XWingError, XWingKeyPair, XWingPublicKey, XWingSecretKey, hybrid_sign_digest, mix_psk,
    };
    use crate::slh_dsa::SlhDsaShake128sKeyPair;

    #[test]
    fn xwing_rejects_truncated_and_extended_encodings() {
        assert!(XWingPublicKey::from_bytes(&[0; XWING_PK_LEN - 1]).is_err());
        assert!(XWingPublicKey::from_bytes(&[0; XWING_PK_LEN + 1]).is_err());
        assert!(XWingCiphertext::from_bytes(&[0; XWING_CT_LEN - 1]).is_err());
        assert!(XWingCiphertext::from_bytes(&[0; XWING_CT_LEN + 1]).is_err());
    }

    #[test]
    fn xwing_round_trip_and_tamper_resistance() {
        let seed = [0x42u8; XWING_SEED_LEN];
        let kp = XWingKeyPair::generate(seed);

        let pk = crate::ok(XWingPublicKey::from_bytes(kp.public_key().as_bytes()), "valid pk");
        let sk = XWingSecretKey::from_seed(seed);

        let mut rand = [0u8; 64];
        for (i, slot) in rand.iter_mut().enumerate() {
            *slot = u8::try_from(i).unwrap_or(0).wrapping_add(1);
        }

        let (ct, ss_enc) = crate::ok(pk.encapsulate(rand), "encaps");
        let ct_rt = crate::ok(XWingCiphertext::from_bytes(ct.as_bytes()), "valid ct");
        let ss_dec = crate::ok(sk.decapsulate(&ct_rt), "decaps");
        assert_eq!(ss_enc, ss_dec);
        assert_eq!(crate::ok(kp.secret_key().decapsulate(&ct_rt), "kp decaps"), ss_enc);

        // Corrupting the ML-KEM half yields a distinct secret (implicit rejection + combiner).
        let mut bad_mlkem_ct = *ct.as_bytes();
        bad_mlkem_ct[0] ^= 0x01;
        let bad_ct1 = crate::ok(XWingCiphertext::from_bytes(&bad_mlkem_ct), "len");
        let ss_bad1 = crate::ok(sk.decapsulate(&bad_ct1), "decaps bad mlkem");
        assert_ne!(ss_bad1, ss_enc);

        // Corrupting the X25519 half to all-zero low-order share is explicitly rejected.
        let mut bad_x25519_ct = *ct.as_bytes();
        for b in &mut bad_x25519_ct[MLKEM768_CT_LEN..XWING_CT_LEN] {
            *b = 0;
        }
        let bad_ct2 = crate::ok(XWingCiphertext::from_bytes(&bad_x25519_ct), "len");
        assert_eq!(sk.decapsulate(&bad_ct2).err(), Some(XWingError::WeakClassicalShare));

        let mut weak_pk = *pk.as_bytes();
        weak_pk[MLKEM768_EK_LEN..].fill(0);
        let weak = crate::ok(XWingPublicKey::from_bytes(&weak_pk), "valid ML-KEM part");
        assert_eq!(weak.encapsulate([7; 64]).err(), Some(XWingError::WeakClassicalShare));

        // Corrupting embedded ML-KEM ek coefficient >= 3329 is rejected in XWingPublicKey::from_bytes.
        let mut bad_pk = *pk.as_bytes();
        bad_pk[0] = 0xff;
        bad_pk[1] |= 0x0f;
        assert_eq!(XWingPublicKey::from_bytes(&bad_pk), Err(XWingError::InvalidMlKemKey));
    }

    #[test]
    fn psk_mixing_binds_secret_psk_and_domain() {
        let ss = SharedSecret::from_bytes([0x11u8; 32]);
        let psk1 = Psk::from_bytes([0x22u8; 32]);
        let psk2 = Psk::from_bytes([0x23u8; 32]);

        let out_a = mix_psk(&ss, &psk1, b"session-a");
        let out_a_again = mix_psk(&ss, &psk1, b"session-a");
        let out_b = mix_psk(&ss, &psk1, b"session-b");
        let out_other_psk = mix_psk(&ss, &psk2, b"session-a");

        assert_eq!(out_a, out_a_again);
        assert_ne!(out_a, ss);
        assert_ne!(out_a, out_b);
        assert_ne!(out_a, out_other_psk);
    }

    #[test]
    fn hybrid_verify_rejects_invalid_ed25519_component() {
        let slh_kp = SlhDsaShake128sKeyPair::generate([0x07u8; 48]);
        let ctx = b"blaze-release-v1";
        let msg = b"payload";
        let digest = hybrid_sign_digest(ctx, msg);
        let slh_sig = crate::ok(slh_kp.secret_key().sign(&digest, ctx, None), "slh sign");

        let vk = HybridVerifyingKey {
            ed25519: [0u8; 32],
            slh_dsa: *slh_kp.public_key(),
        };
        let sig = HybridSignature { ed25519: [0u8; 64], slh_dsa: slh_sig };
        assert_eq!(vk.verify(msg, ctx, &sig), Err(HybridSignError::Ed25519Invalid));
    }
}
