//! Non-downgradable Post-Quantum Cryptographic Suite Policy (`CryptoSuitePolicy`).
//!
//! Enforces hybrid post-quantum key exchange (`X25519MLKEM768` / `X-Wing`, `X25519MLKEM1024`, or
//! 5-family `MaxSkeptic`), dual post-quantum digital signatures (`Ed25519 + ML-DSA-65/87` or
//! `Ed25519 + SLH-DSA-SHAKE-128s`), and 256-bit AEADs (`CascadedChaCha20Aes256Gcm`, `Aes256Gcm`,
//! `ChaCha20Poly1305`).
//!
//! Legacy classical-only or sub-256-bit cipher suites are explicitly modeled and loudly refused
//! with [`CryptoError::DowngradeRefused`]. Policy has **no relaxation or legacy escape hatch**;
//! combining policies via [`CryptoSuitePolicy::attenuate`] is strictly monotone (tightening only).

use core::fmt;

use blaze_pqc::hybrid::{XWingCiphertext, XWingError, XWingPublicKey};
use blaze_pqc::ml_kem::SharedSecret;

/// Key exchange suites (hybrid post-quantum vs. legacy classical-only downgrade candidates).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyExchangeSuite {
    /// IETF hybrid X25519 + FIPS 203 ML-KEM-768 (`X25519MLKEM768` / `X-Wing`).
    X25519MlKem768,
    /// Hybrid X25519 + FIPS 203 ML-KEM-1024.
    X25519MlKem1024,
    /// Blaze 5-family maximal skepticism (`X25519 + ML-KEM-1024 + FrodoKEM-976 + HQC-128 +
    /// Classic McEliece 348864`).
    MaxSkeptic5Family,
    /// Classical-only X25519 (vulnerable to harvest-now-decrypt-later quantum adversaries).
    LegacyX25519Only,
    /// Classical-only NIST P-256 ECDHE.
    LegacyP256Only,
    /// Classical RSA-2048 key transport.
    LegacyRsa2048,
    /// Weak 1024-bit finite-field Diffie-Hellman.
    LegacyDh1024,
}

impl KeyExchangeSuite {
    /// Canonical wire/diagnostic suite name.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            KeyExchangeSuite::X25519MlKem768 => "X25519MLKEM768",
            KeyExchangeSuite::X25519MlKem1024 => "X25519MLKEM1024",
            KeyExchangeSuite::MaxSkeptic5Family => "BlazeMaxSkeptic5Family",
            KeyExchangeSuite::LegacyX25519Only => "X25519 (legacy-classical)",
            KeyExchangeSuite::LegacyP256Only => "P256 (legacy-classical)",
            KeyExchangeSuite::LegacyRsa2048 => "RSA-2048 (legacy-classical)",
            KeyExchangeSuite::LegacyDh1024 => "DH-1024 (legacy-broken)",
        }
    }

    /// Whether this suite combines classical + post-quantum key exchange.
    #[inline]
    #[must_use]
    pub const fn is_pqc_hybrid(self) -> bool {
        match self {
            KeyExchangeSuite::X25519MlKem768
            | KeyExchangeSuite::X25519MlKem1024
            | KeyExchangeSuite::MaxSkeptic5Family => true,
            KeyExchangeSuite::LegacyX25519Only
            | KeyExchangeSuite::LegacyP256Only
            | KeyExchangeSuite::LegacyRsa2048
            | KeyExchangeSuite::LegacyDh1024 => false,
        }
    }

    #[inline]
    const fn rank(self) -> u8 {
        match self {
            KeyExchangeSuite::MaxSkeptic5Family => 3,
            KeyExchangeSuite::X25519MlKem1024 => 2,
            KeyExchangeSuite::X25519MlKem768 => 1,
            KeyExchangeSuite::LegacyX25519Only
            | KeyExchangeSuite::LegacyP256Only
            | KeyExchangeSuite::LegacyRsa2048
            | KeyExchangeSuite::LegacyDh1024 => 0,
        }
    }
}

/// Digital signature suites (dual classical+PQ vs. legacy classical-only downgrade candidates).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SignatureSuite {
    /// Dual Ed25519 + FIPS 204 ML-DSA-65.
    Ed25519MlDsa65,
    /// Dual Ed25519 + FIPS 204 ML-DSA-87.
    Ed25519MlDsa87,
    /// Dual Ed25519 + FIPS 205 SLH-DSA-SHAKE-128s (stateless hash-based, backed by `blaze-pqc`).
    Ed25519SlhDsaShake128s,
    /// Classical-only Ed25519.
    LegacyEd25519Only,
    /// Classical-only ECDSA P-256.
    LegacyEcdsaP256Only,
    /// Classical RSA PKCS#1 v1.5 SHA-256.
    LegacyRsaPkcs1Sha256,
    /// Broken SHA-1 RSA.
    LegacySha1Rsa,
}

impl SignatureSuite {
    /// Canonical wire/diagnostic suite name.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            SignatureSuite::Ed25519MlDsa65 => "Ed25519+ML-DSA-65",
            SignatureSuite::Ed25519MlDsa87 => "Ed25519+ML-DSA-87",
            SignatureSuite::Ed25519SlhDsaShake128s => "Ed25519+SLH-DSA-SHAKE-128s",
            SignatureSuite::LegacyEd25519Only => "Ed25519 (legacy-classical)",
            SignatureSuite::LegacyEcdsaP256Only => "ECDSA-P256 (legacy-classical)",
            SignatureSuite::LegacyRsaPkcs1Sha256 => "RSA-PKCS1-SHA256 (legacy-classical)",
            SignatureSuite::LegacySha1Rsa => "RSA-SHA1 (legacy-broken)",
        }
    }

    /// Whether this suite mandates dual classical + post-quantum verification.
    #[inline]
    #[must_use]
    pub const fn is_pqc_dual(self) -> bool {
        match self {
            SignatureSuite::Ed25519MlDsa65
            | SignatureSuite::Ed25519MlDsa87
            | SignatureSuite::Ed25519SlhDsaShake128s => true,
            SignatureSuite::LegacyEd25519Only
            | SignatureSuite::LegacyEcdsaP256Only
            | SignatureSuite::LegacyRsaPkcs1Sha256
            | SignatureSuite::LegacySha1Rsa => false,
        }
    }

    #[inline]
    const fn rank(self) -> u8 {
        match self {
            SignatureSuite::Ed25519SlhDsaShake128s => 3,
            SignatureSuite::Ed25519MlDsa87 => 2,
            SignatureSuite::Ed25519MlDsa65 => 1,
            SignatureSuite::LegacyEd25519Only
            | SignatureSuite::LegacyEcdsaP256Only
            | SignatureSuite::LegacyRsaPkcs1Sha256
            | SignatureSuite::LegacySha1Rsa => 0,
        }
    }
}

/// Symmetric AEAD suites (256-bit PQ-safe vs. <256-bit / legacy ciphers).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AeadSuite {
    /// Layered `ChaCha20-Poly1305` inside bitsliced `AES-256-GCM` (`blaze_pqc::aes_gcm::CascadedAead`).
    CascadedChaCha20Aes256Gcm,
    /// Bitsliced `AES-256-GCM` (128-bit Grover post-quantum margin).
    Aes256Gcm,
    /// `ChaCha20-Poly1305` (256-bit key, 128-bit Grover post-quantum margin).
    ChaCha20Poly1305,
    /// Legacy 128-bit AES-GCM (64-bit Grover margin — refused by strict PQC policy).
    LegacyAes128Gcm,
    /// Legacy AES-128-CBC-HMAC-SHA1.
    LegacyAes128CbcSha1,
    /// Broken RC4-MD5.
    LegacyRc4Md5,
}

impl AeadSuite {
    /// Canonical wire/diagnostic suite name.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            AeadSuite::CascadedChaCha20Aes256Gcm => "Cascaded(ChaCha20-Poly1305+AES-256-GCM)",
            AeadSuite::Aes256Gcm => "AES-256-GCM",
            AeadSuite::ChaCha20Poly1305 => "ChaCha20-Poly1305",
            AeadSuite::LegacyAes128Gcm => "AES-128-GCM (legacy-128bit)",
            AeadSuite::LegacyAes128CbcSha1 => "AES-128-CBC-SHA1 (legacy-broken)",
            AeadSuite::LegacyRc4Md5 => "RC4-MD5 (legacy-broken)",
        }
    }

    /// Whether this AEAD provides >= 256-bit symmetric key security.
    #[inline]
    #[must_use]
    pub const fn is_256bit_pqc_safe(self) -> bool {
        match self {
            AeadSuite::CascadedChaCha20Aes256Gcm
            | AeadSuite::Aes256Gcm
            | AeadSuite::ChaCha20Poly1305 => true,
            AeadSuite::LegacyAes128Gcm
            | AeadSuite::LegacyAes128CbcSha1
            | AeadSuite::LegacyRc4Md5 => false,
        }
    }

    #[inline]
    const fn rank(self) -> u8 {
        match self {
            AeadSuite::CascadedChaCha20Aes256Gcm => 3,
            AeadSuite::Aes256Gcm => 2,
            AeadSuite::ChaCha20Poly1305 => 1,
            AeadSuite::LegacyAes128Gcm
            | AeadSuite::LegacyAes128CbcSha1
            | AeadSuite::LegacyRc4Md5 => 0,
        }
    }
}

/// Complete cipher suite tuple offered during handshake negotiation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OfferedSuite {
    pub kex: KeyExchangeSuite,
    pub sig: SignatureSuite,
    pub aead: AeadSuite,
}

/// Policy dimension that rejected a downgrade offer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PolicyDimension {
    KeyExchange,
    Signature,
    Aead,
}

impl PolicyDimension {
    /// Human-readable dimension label.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            PolicyDimension::KeyExchange => "key-exchange",
            PolicyDimension::Signature => "signature",
            PolicyDimension::Aead => "aead",
        }
    }
}

/// Typed cryptographic policy and handshake errors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CryptoError {
    /// Peer offered a legacy or weaker suite that violates the non-downgradable PQC policy.
    DowngradeRefused {
        dimension: PolicyDimension,
        offered: &'static str,
        required: &'static str,
    },
    /// Peer presented zero suite offers.
    EmptyOfferList,
    /// `blaze-pqc` X-Wing (`X25519MLKEM768`) encapsulation/decapsulation error.
    XWingFailed(XWingError),
    /// Negotiated suite does not match the handshake algorithm invoked.
    SuiteAlgorithmMismatch {
        negotiated: &'static str,
        expected: &'static str,
    },
}

impl fmt::Display for CryptoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CryptoError::DowngradeRefused { dimension, offered, required } => write!(
                f,
                "blaze-ifc::pqc_policy: downgrade refused on {}: peer offered `{offered}`, policy requires `{required}`",
                dimension.as_str()
            ),
            CryptoError::EmptyOfferList => {
                f.write_str("blaze-ifc::pqc_policy: peer presented an empty cipher suite offer list")
            }
            CryptoError::XWingFailed(err) => {
                write!(f, "blaze-ifc::pqc_policy: X-Wing handshake failed: {err}")
            }
            CryptoError::SuiteAlgorithmMismatch { negotiated, expected } => write!(
                f,
                "blaze-ifc::pqc_policy: negotiated suite `{negotiated}` does not match `{expected}`"
            ),
        }
    }
}

impl core::error::Error for CryptoError {}

/// Non-downgradable post-quantum cryptographic suite policy.
///
/// Only strict PQC presets ([`Self::pqc_strict`], [`Self::max_skeptic`]) and monotone tightening
/// ([`Self::attenuate`]) exist — there is no legacy fallback or downgrade method.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CryptoSuitePolicy {
    min_kex_rank: u8,
    min_sig_rank: u8,
    min_aead_rank: u8,
    require_cascaded_aead: bool,
    require_hash_based_sig: bool,
    require_max_skeptic_kex: bool,
}

impl CryptoSuitePolicy {
    /// Strict 2040 PQC baseline:
    /// - Hybrid PQ KEX (`X25519MLKEM768`, `X25519MLKEM1024`, or `MaxSkeptic5Family`),
    /// - Dual PQ signing (`Ed25519+ML-DSA-65`, `Ed25519+ML-DSA-87`, or
    ///   `Ed25519+SLH-DSA-SHAKE-128s`),
    /// - 256-bit AEAD (`CascadedChaCha20Aes256Gcm`, `Aes256Gcm`, or `ChaCha20Poly1305`).
    ///
    /// Loudly refuses every legacy/classical-only KEX, signature, or 128-bit AEAD with
    /// [`CryptoError::DowngradeRefused`].
    #[inline]
    #[must_use]
    pub const fn pqc_strict() -> Self {
        Self {
            min_kex_rank: 1,
            min_sig_rank: 1,
            min_aead_rank: 1,
            require_cascaded_aead: false,
            require_hash_based_sig: false,
            require_max_skeptic_kex: false,
        }
    }

    /// Maximal-skepticism policy hedging against both classical AND structured-lattice breaks:
    /// mandates `MaxSkeptic5Family` KEX + `Ed25519+SLH-DSA-SHAKE-128s` + `CascadedAead`.
    #[inline]
    #[must_use]
    pub const fn max_skeptic() -> Self {
        Self {
            min_kex_rank: 3,
            min_sig_rank: 3,
            min_aead_rank: 3,
            require_cascaded_aead: true,
            require_hash_based_sig: true,
            require_max_skeptic_kex: true,
        }
    }

    /// Monotone policy intersection: produces a policy at least as strict as BOTH `self` and
    /// `other`. Can never loosen requirements.
    #[inline]
    #[must_use]
    pub const fn attenuate(&self, other: &Self) -> Self {
        const fn max_u8(a: u8, b: u8) -> u8 {
            if a >= b { a } else { b }
        }
        Self {
            min_kex_rank: max_u8(self.min_kex_rank, other.min_kex_rank),
            min_sig_rank: max_u8(self.min_sig_rank, other.min_sig_rank),
            min_aead_rank: max_u8(self.min_aead_rank, other.min_aead_rank),
            require_cascaded_aead: self.require_cascaded_aead || other.require_cascaded_aead,
            require_hash_based_sig: self.require_hash_based_sig || other.require_hash_based_sig,
            require_max_skeptic_kex: self.require_max_skeptic_kex || other.require_max_skeptic_kex,
        }
    }

    /// Validate a single peer offer against this policy and mint a verified [`NegotiatedSuite`].
    pub fn negotiate(&self, offered: OfferedSuite) -> Result<NegotiatedSuite, CryptoError> {
        if !offered.kex.is_pqc_hybrid()
            || offered.kex.rank() < self.min_kex_rank
            || (self.require_max_skeptic_kex
                && !matches!(offered.kex, KeyExchangeSuite::MaxSkeptic5Family))
        {
            return Err(CryptoError::DowngradeRefused {
                dimension: PolicyDimension::KeyExchange,
                offered: offered.kex.as_str(),
                required: if self.require_max_skeptic_kex {
                    "BlazeMaxSkeptic5Family"
                } else {
                    "X25519MLKEM768+"
                },
            });
        }
        if !offered.sig.is_pqc_dual()
            || offered.sig.rank() < self.min_sig_rank
            || (self.require_hash_based_sig
                && !matches!(offered.sig, SignatureSuite::Ed25519SlhDsaShake128s))
        {
            return Err(CryptoError::DowngradeRefused {
                dimension: PolicyDimension::Signature,
                offered: offered.sig.as_str(),
                required: if self.require_hash_based_sig {
                    "Ed25519+SLH-DSA-SHAKE-128s"
                } else {
                    "Ed25519+ML-DSA-65+ or Ed25519+SLH-DSA-SHAKE-128s"
                },
            });
        }
        if !offered.aead.is_256bit_pqc_safe()
            || offered.aead.rank() < self.min_aead_rank
            || (self.require_cascaded_aead
                && !matches!(offered.aead, AeadSuite::CascadedChaCha20Aes256Gcm))
        {
            return Err(CryptoError::DowngradeRefused {
                dimension: PolicyDimension::Aead,
                offered: offered.aead.as_str(),
                required: if self.require_cascaded_aead {
                    "Cascaded(ChaCha20-Poly1305+AES-256-GCM)"
                } else {
                    "256-bit AEAD (Cascaded / AES-256-GCM / ChaCha20-Poly1305)"
                },
            });
        }

        Ok(NegotiatedSuite {
            kex: offered.kex,
            sig: offered.sig,
            aead: offered.aead,
        })
    }

    /// Select the highest-strength acceptable suite from `peer_offers`.
    ///
    /// If no offered suite satisfies the policy, returns the exact [`CryptoError::DowngradeRefused`]
    /// from the peer's first rejected offer rather than silently falling back.
    pub fn negotiate_best(
        &self,
        peer_offers: &[OfferedSuite],
    ) -> Result<NegotiatedSuite, CryptoError> {
        if peer_offers.is_empty() {
            return Err(CryptoError::EmptyOfferList);
        }

        let mut best: Option<NegotiatedSuite> = None;
        let mut best_score: u16 = 0;
        let mut first_err: Option<CryptoError> = None;

        for &offer in peer_offers {
            match self.negotiate(offer) {
                Ok(suite) => {
                    let score = u16::from(suite.kex.rank())
                        .saturating_mul(16)
                        .saturating_add(u16::from(suite.sig.rank()).saturating_mul(4))
                        .saturating_add(u16::from(suite.aead.rank()));
                    if best.is_none() || score > best_score {
                        best = Some(suite);
                        best_score = score;
                    }
                }
                Err(err) => {
                    if first_err.is_none() {
                        first_err = Some(err);
                    }
                }
            }
        }

        if let Some(suite) = best {
            Ok(suite)
        } else if let Some(err) = first_err {
            Err(err)
        } else {
            Err(CryptoError::EmptyOfferList)
        }
    }
}

/// Rule-74 verify-once proof token attesting that a suite passed [`CryptoSuitePolicy`].
///
/// Private fields guarantee no handshake can proceed with an unverified or downgraded cipher suite.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use = "NegotiatedSuite proves PQC policy compliance"]
pub struct NegotiatedSuite {
    kex: KeyExchangeSuite,
    sig: SignatureSuite,
    aead: AeadSuite,
}

impl NegotiatedSuite {
    /// Verified hybrid post-quantum key exchange suite.
    #[inline]
    #[must_use]
    pub const fn kex(&self) -> KeyExchangeSuite {
        self.kex
    }

    /// Verified dual post-quantum signature suite.
    #[inline]
    #[must_use]
    pub const fn sig(&self) -> SignatureSuite {
        self.sig
    }

    /// Verified 256-bit AEAD suite.
    #[inline]
    #[must_use]
    pub const fn aead(&self) -> AeadSuite {
        self.aead
    }
}

/// Execute a real `blaze-pqc` X-Wing (`X25519MLKEM768`) encapsulation gated on a verified
/// [`NegotiatedSuite`] proof token.
pub fn perform_xwing_handshake(
    suite: &NegotiatedSuite,
    server_pk: &XWingPublicKey,
    entropy: [u8; 64],
) -> Result<(XWingCiphertext, SharedSecret), CryptoError> {
    if !matches!(suite.kex(), KeyExchangeSuite::X25519MlKem768) {
        return Err(CryptoError::SuiteAlgorithmMismatch {
            negotiated: suite.kex().as_str(),
            expected: KeyExchangeSuite::X25519MlKem768.as_str(),
        });
    }
    server_pk.encapsulate(entropy).map_err(CryptoError::XWingFailed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_pqc::hybrid::XWingKeyPair;

    #[test]
    fn pqc_strict_accepts_x25519_mlkem768_and_executes_real_xwing_handshake() {
        let policy = CryptoSuitePolicy::pqc_strict();
        let offer = OfferedSuite {
            kex: KeyExchangeSuite::X25519MlKem768,
            sig: SignatureSuite::Ed25519MlDsa65,
            aead: AeadSuite::CascadedChaCha20Aes256Gcm,
        };
        let negotiated = policy.negotiate(offer).expect("strict PQC accepts X25519MLKEM768");
        assert_eq!(negotiated.kex(), KeyExchangeSuite::X25519MlKem768);
        assert_eq!(negotiated.sig(), SignatureSuite::Ed25519MlDsa65);
        assert_eq!(negotiated.aead(), AeadSuite::CascadedChaCha20Aes256Gcm);

        // Execute real end-to-end X-Wing (ML-KEM-768 + X25519) key agreement via blaze-pqc.
        let server_kp = XWingKeyPair::generate([0x11u8; 32]);
        let (ct, client_ss) =
            perform_xwing_handshake(&negotiated, server_kp.public_key(), [0x22u8; 64])
                .expect("X-Wing encapsulation succeeds");
        let server_ss = server_kp
            .secret_key()
            .decapsulate(&ct)
            .expect("X-Wing decapsulation succeeds");
        assert_eq!(client_ss, server_ss);
    }

    #[test]
    fn pqc_strict_refuses_all_legacy_downgrade_suites_loudly() {
        let policy = CryptoSuitePolicy::pqc_strict();

        // 1. Legacy classical KEX downgrade (X25519-only, P256, RSA-2048, DH-1024).
        let legacy_kexes = [
            KeyExchangeSuite::LegacyX25519Only,
            KeyExchangeSuite::LegacyP256Only,
            KeyExchangeSuite::LegacyRsa2048,
            KeyExchangeSuite::LegacyDh1024,
        ];
        for kex in legacy_kexes {
            let res = policy.negotiate(OfferedSuite {
                kex,
                sig: SignatureSuite::Ed25519MlDsa65,
                aead: AeadSuite::Aes256Gcm,
            });
            assert!(matches!(
                res,
                Err(CryptoError::DowngradeRefused {
                    dimension: PolicyDimension::KeyExchange,
                    ..
                })
            ));
        }

        // 2. Legacy classical signature downgrade (Ed25519-only, ECDSA, RSA).
        let legacy_sigs = [
            SignatureSuite::LegacyEd25519Only,
            SignatureSuite::LegacyEcdsaP256Only,
            SignatureSuite::LegacyRsaPkcs1Sha256,
            SignatureSuite::LegacySha1Rsa,
        ];
        for sig in legacy_sigs {
            let res = policy.negotiate(OfferedSuite {
                kex: KeyExchangeSuite::X25519MlKem768,
                sig,
                aead: AeadSuite::Aes256Gcm,
            });
            assert!(matches!(
                res,
                Err(CryptoError::DowngradeRefused {
                    dimension: PolicyDimension::Signature,
                    ..
                })
            ));
        }

        // 3. Legacy 128-bit / broken AEAD downgrade (AES-128-GCM, CBC-SHA1, RC4).
        let legacy_aeads = [
            AeadSuite::LegacyAes128Gcm,
            AeadSuite::LegacyAes128CbcSha1,
            AeadSuite::LegacyRc4Md5,
        ];
        for aead in legacy_aeads {
            let res = policy.negotiate(OfferedSuite {
                kex: KeyExchangeSuite::X25519MlKem768,
                sig: SignatureSuite::Ed25519SlhDsaShake128s,
                aead,
            });
            assert!(matches!(
                res,
                Err(CryptoError::DowngradeRefused { dimension: PolicyDimension::Aead, .. })
            ));
        }
    }

    #[test]
    fn negotiate_best_ignores_downgrade_decoys_and_attenuate_never_loosens() {
        let strict = CryptoSuitePolicy::pqc_strict();
        let offers = [
            OfferedSuite {
                kex: KeyExchangeSuite::LegacyX25519Only,
                sig: SignatureSuite::LegacyEd25519Only,
                aead: AeadSuite::LegacyAes128Gcm,
            },
            OfferedSuite {
                kex: KeyExchangeSuite::X25519MlKem768,
                sig: SignatureSuite::Ed25519MlDsa65,
                aead: AeadSuite::Aes256Gcm,
            },
            OfferedSuite {
                kex: KeyExchangeSuite::MaxSkeptic5Family,
                sig: SignatureSuite::Ed25519SlhDsaShake128s,
                aead: AeadSuite::CascadedChaCha20Aes256Gcm,
            },
        ];

        let chosen = strict.negotiate_best(&offers).expect("picks strongest PQC suite");
        assert_eq!(chosen.kex(), KeyExchangeSuite::MaxSkeptic5Family);
        assert_eq!(chosen.sig(), SignatureSuite::Ed25519SlhDsaShake128s);
        assert_eq!(chosen.aead(), AeadSuite::CascadedChaCha20Aes256Gcm);

        // Attenuating strict with max_skeptic tightens to max_skeptic (never loosens).
        let tightened = strict.attenuate(&CryptoSuitePolicy::max_skeptic());
        assert!(matches!(
            tightened.negotiate(OfferedSuite {
                kex: KeyExchangeSuite::X25519MlKem768,
                sig: SignatureSuite::Ed25519MlDsa65,
                aead: AeadSuite::Aes256Gcm,
            }),
            Err(CryptoError::DowngradeRefused {
                dimension: PolicyDimension::KeyExchange,
                ..
            })
        ));

        // All-legacy offer list is refused loudly.
        let legacy_only = [OfferedSuite {
            kex: KeyExchangeSuite::LegacyRsa2048,
            sig: SignatureSuite::LegacyRsaPkcs1Sha256,
            aead: AeadSuite::LegacyAes128CbcSha1,
        }];
        assert!(matches!(
            strict.negotiate_best(&legacy_only),
            Err(CryptoError::DowngradeRefused {
                dimension: PolicyDimension::KeyExchange,
                ..
            })
        ));
    }
}
