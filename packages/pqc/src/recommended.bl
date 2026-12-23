//! Opinionated, defense-in-depth post-quantum defaults for blaze (`recommended`).
//!
//! # December 2026 Threat Model & Cryptographic Strategy
//!
//! Cryptographic agility is no longer theoretical:
//!
//! 1. **Classical public-key pressure (RSA / ECC / discrete log):** Long-lived traffic recorded
//!    today is vulnerable to harvest-now-decrypt-later (HNDL) adversaries, and accelerated
//!    classical/AI-assisted cryptanalysis + quantum roadmaps steadily compress the safety margin
//!    of stand-alone classical RSA and elliptic-curve handshakes.
//! 2. **Structured-lattice asymptotic caution (November 30, 2026):** Structured lattice problems
//!    (Module-LWE / Module-SIS underlying ML-KEM and ML-DSA) remain unbroken at deployed parameters,
//!    yet ongoing algebraic and asymptotic advances warrant hedging rather than betting all
//!    confidentiality or authenticity on a single mathematical family.
//! 3. **Symmetric & hash-function resilience:** 256-bit symmetric ciphers (AES-256-GCM,
//!    ChaCha20-Poly1305) and 256/512-bit cryptographic hashes (SHA-3, SHAKE256, SHA-256/384/512,
//!    BLAKE3) retain >= 128 bits of post-quantum security even under Grover's algorithm and suffer
//!    no algebraic structure comparable to number-theoretic or lattice schemes.
//!
//! # Why these defaults wrap classical + lattice + hash-based + PSK
//!
//! - **Key exchange ([`KeyExchange`] = X-Wing: ML-KEM-768 + X25519):** Combining a classical
//!   Curve25519 share with FIPS 203 ML-KEM-768 through a domain-separated SHA3-256 combiner ensures
//!   the derived shared secret remains confidential as long as *either* X25519 *or* ML-KEM-768
//!   holds.
//! - **Pre-shared key defense-in-depth ([`encapsulate_with_psk`] / [`decapsulate_with_psk`]):**
//!   For high-value or controlled links (e.g. build cache origins, cluster links, private tunnels),
//!   mixing a 256-bit [`PreSharedKey`] via SHA3-256 protects confidentiality even in a worst-case
//!   scenario where *both* classical and lattice assumptions were simultaneously broken.
//! - **Stateless hash-based signatures ([`HashSignatureKeyPair`] = FIPS 205 `SLH-DSA-SHAKE-128s`):**
//!   Software signing, release manifests, and long-term roots of trust should never depend solely
//!   on ECC or lattices. `SLH-DSA-SHAKE-128s` relies exclusively on SHAKE256 preimage/second-preimage
//!   resistance.
//! - **Hybrid verification ([`HybridVerifyingKey`] = Ed25519 + SLH-DSA-SHAKE-128s):** Requires
//!   *both* classical Ed25519 and hash-based SLH-DSA to verify over a shared domain-separated
//!   SHA3-512 digest, preventing silent downgrade while preserving classical compatibility.

//! - **Unstructured LWE & Code-Based Maximal Skepticism ([`SecureChannel`], [`MaxSkepticHandshake`]):**
//!   For Blaze-to-Blaze links where there is no 64 KiB TLS 1.3 `u16` key-share cap,
//!   [`MaxSkepticHandshake`] wraps **five independent vetted KEM families** (`X25519` +
//!   `ML-KEM-1024` + `FrodoKEM-976` + `HQC-128` + `Classic McEliece mceliece348864`) + optional
//!   256-bit [`PreSharedKey`] + multi-hash KDF (`SHA3-256 ⊕ BLAKE3 ⊕ SHA-256`) + `SLH-DSA-SHAKE-128s`
//!   authentication + [`CascadedAead`] (`ChaCha20-Poly1305` wrapped inside bitsliced `AES-256-GCM`).
//! - **Constant-time type enforcement ([`Secret`], [`Choice`]):** Secret scalars and keys wrapped
//!   in [`Secret`] deliberately omit `PartialEq`, `Ord`, `Div`, `Rem`, and `Index`, turning
//!   secret-dependent branches, KyberSlash divisions, and table-indexing side channels into
//!   compile-time errors.

use crate::hybrid::{XWingError, mix_psk};

/// Type-level constant-time secret wrapper (`Secret<T>` omits `PartialEq`, `Ord`, `Div`, `Rem`, `Index`).
pub type Secret<T> = crate::ct::Secret<T>;
/// Constant-time secret boolean mask (`Choice`, guarded by `core::hint::black_box`).
pub type Choice = crate::ct::Choice;

/// Table-free bitsliced constant-time AES-256-GCM AEAD (NIST SP 800-38D).
pub type Aes256Gcm = crate::aes_gcm::Aes256Gcm;
/// Layered AEAD wrapping RFC 8439 ChaCha20-Poly1305 (ARX) inside bitsliced AES-256-GCM (SPN).
pub type CascadedAead = crate::aes_gcm::CascadedAead;

/// Sans-IO `u32`-framed 5-family Blaze-to-Blaze handshake (wraps X25519 + ML-KEM-1024 +
/// FrodoKEM-976 + HQC-128 + Classic McEliece 348864 + optional 256-bit PSK + SLH-DSA).
pub type MaxSkepticHandshake = crate::channel::MaxSkepticHandshake;
/// Sans-IO `u32`-framed bidirectional record channel encrypted with [`CascadedAead`].
pub type SecureChannel = crate::channel::SecureChannel;

/// Recommended hybrid post-quantum key exchange key pair (`X-Wing`: ML-KEM-768 + X25519).
pub type KeyExchange = crate::hybrid::XWingKeyPair;
/// Recommended hybrid post-quantum public key (`X-Wing`, 1216 bytes).
pub type PublicKey = crate::hybrid::XWingPublicKey;
/// Recommended hybrid post-quantum secret key (`X-Wing`, 32-byte seed).
pub type SecretKey = crate::hybrid::XWingSecretKey;
/// Recommended hybrid post-quantum ciphertext (`X-Wing`, 1120 bytes).
pub type Ciphertext = crate::hybrid::XWingCiphertext;
/// 32-byte KEM shared secret (constant-time `PartialEq`, zeroized on `Drop`).
pub type SharedSecret = crate::ml_kem::SharedSecret;
/// 256-bit symmetric pre-shared key for defense-in-depth key exchange mixing.
pub type PreSharedKey = crate::hybrid::Psk;

/// Recommended stateless hash-based signature key pair (`SLH-DSA-SHAKE-128s`).
pub type HashSignatureKeyPair = crate::slh_dsa::SlhDsaShake128sKeyPair;
/// Recommended stateless hash-based verifying (public) key (`SLH-DSA-SHAKE-128s`, 32 bytes).
pub type HashVerifyingKey = crate::slh_dsa::SlhDsaShake128sPublicKey;
/// Recommended stateless hash-based signing (secret) key (`SLH-DSA-SHAKE-128s`, 64 bytes).
pub type HashSigningKey = crate::slh_dsa::SlhDsaShake128sSecretKey;
/// Recommended stateless hash-based signature (`SLH-DSA-SHAKE-128s`, 7856 bytes).
pub type HashSignature = crate::slh_dsa::SlhDsaShake128sSignature;

/// Recommended dual verifying key (`Ed25519 + SLH-DSA-SHAKE-128s`).
pub type HybridVerifyingKey = crate::hybrid::HybridVerifyingKey;
/// Recommended dual signature (`Ed25519 + SLH-DSA-SHAKE-128s`).
pub type HybridSignature = crate::hybrid::HybridSignature;

/// Encapsulate to `pk` using X-Wing and mix in a 256-bit [`PreSharedKey`] under `domain` for
/// triple-layer (classical + lattice + 256-bit symmetric) confidentiality.
pub fn encapsulate_with_psk(
    pk: &PublicKey,
    mut rand: [u8; 64],
    psk: &PreSharedKey,
    domain: &[u8],
) -> Result<(Ciphertext, SharedSecret), XWingError> {
    let result = pk.encapsulate(rand);
    crate::zeroize_bytes(&mut rand);
    let (ct, ss) = result?;
    Ok((ct, mix_psk(&ss, psk, domain)))
}

/// Decapsulate `ct` using `sk` (X-Wing) and mix in a 256-bit [`PreSharedKey`] under `domain`.
pub fn decapsulate_with_psk(
    sk: &SecretKey,
    ct: &Ciphertext,
    psk: &PreSharedKey,
    domain: &[u8],
) -> Result<SharedSecret, XWingError> {
    let ss = sk.decapsulate(ct)?;
    Ok(mix_psk(&ss, psk, domain))
}

#[cfg(test)]
mod tests {
    use super::{KeyExchange, PreSharedKey, decapsulate_with_psk, encapsulate_with_psk};

    #[test]
    fn recommended_xwing_psk_round_trip() {
        let kp = KeyExchange::generate([0x99u8; 32]);
        let psk = PreSharedKey::from_bytes([0x55u8; 32]);
        let rand = [0x77u8; 64];
        let domain = b"blaze-cluster-link-v1";

        let (ct, ss_enc) =
            crate::ok(encapsulate_with_psk(kp.public_key(), rand, &psk, domain), "encaps with psk");
        let ss_dec =
            crate::ok(decapsulate_with_psk(kp.secret_key(), &ct, &psk, domain), "decaps with psk");
        assert_eq!(ss_enc, ss_dec);

        // Wrong PSK yields a completely different shared secret.
        let wrong_psk = PreSharedKey::from_bytes([0x56u8; 32]);
        let ss_wrong =
            crate::ok(decapsulate_with_psk(kp.secret_key(), &ct, &wrong_psk, domain), "decaps");
        assert_ne!(ss_enc, ss_wrong);
    }
}
