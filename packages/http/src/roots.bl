//! Root certificate trust store and native TLS 1.3 client configuration for blaze's HTTP/1.1
//! client, powered directly by `blaze-tls` (zero third-party crates!).
//!
//! Defaults to `TlsPolicy::HybridPostQuantumPreferred` (`X25519MLKEM768` + `X25519` on flight 1,
//! 256-bit TLS 1.3 cipher suites preferred), verifying servers strictly against the roots passed
//! in (rule 75), with no client certificate and only HTTP/1.1 in ALPN.

use core::fmt;

use blaze_own::Alloc;
use blaze_tls::{PublicKey, RootStore, TlsClientConfig, TrustAnchor, X509Error, parse_trust_anchor};

use crate::tls::{Tls, TlsInner};

/// Where [`system`] looks on Linux, from the caller's environment (rule 75).
pub use blaze_core::trust::Places;
pub use blaze_tls::TlsPolicy;

/// Why a certificate could not be added to the trust store.
#[derive(Debug)]
pub enum RootError {
    Certificate(X509Error),
    Storage(std::collections::TryReserveError),
}

impl fmt::Display for RootError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Certificate(why) => fmt::Display::fmt(why, f),
            Self::Storage(why) => write!(f, "trust store allocation failed: {why}"),
        }
    }
}

impl core::error::Error for RootError {}

/// Parsed X.509 trust anchors with subject names and keys in one contiguous byte slab.
#[derive(Clone, Debug)]
pub struct RootCertStore {
    bytes: std::vec::Vec<u8>,
    anchors: std::vec::Vec<StoredAnchor>,
    remaining_der: u64,
}

#[derive(Clone, Debug)]
struct StoredAnchor {
    subject: core::ops::Range<usize>,
    public_key: StoredKey,
    not_before: u64,
    not_after: u64,
    cert_sha256: [u8; 32],
}

#[derive(Clone, Debug)]
enum StoredKey {
    Ed25519([u8; 32]),
    EcdsaP256(core::ops::Range<usize>),
    EcdsaP384(core::ops::Range<usize>),
    Rsa(core::ops::Range<usize>),
}

impl RootCertStore {
    /// Create an empty root store that refuses every TLS server certificate.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            bytes: std::vec::Vec::new(),
            anchors: std::vec::Vec::new(),
            remaining_der: blaze_core::trust::MOST_FILE,
        }
    }

    /// Validate and append a single DER-encoded X.509 root certificate.
    /// Explicit stores use the same per-root size and count limits as system roots.
    /// The combined DER size also cannot exceed one system bundle (16 MiB).
    pub fn add_der(&mut self, der: &[u8]) -> Result<(), RootError> {
        use blaze_core::trust::{MOST_DER, MOST_ROOTS};

        if der.len() > MOST_DER {
            return Err(RootError::Certificate(X509Error::InvalidDerLength));
        }
        if !u32::try_from(self.anchors.len()).is_ok_and(|n| n < MOST_ROOTS) {
            return Err(RootError::Certificate(X509Error::RootStoreFull));
        }
        let len = u64::try_from(der.len())
            .map_err(|_| RootError::Certificate(X509Error::InvalidDerLength))?;
        let remaining_der = self.remaining_der.checked_sub(len)
            .ok_or(RootError::Certificate(X509Error::RootStoreFull))?;
        let anchor = parse_trust_anchor(der).map_err(RootError::Certificate)?;
        // The leaf verifier's fixed-size RSA buffer is narrower than parse_trust_anchor.
        // Keep the parsed bytes so adding a root preserves the parser's acceptance set.
        let key: &[u8] = match anchor.public_key {
            PublicKey::Ed25519(_) => &[],
            PublicKey::EcdsaP256(k) | PublicKey::EcdsaP384(k) | PublicKey::Rsa(k) => k,
        };
        let extra = anchor.subject_raw.len().checked_add(key.len())
            .ok_or(RootError::Certificate(X509Error::RootStoreFull))?;
        if extra > der.len() {
            return Err(RootError::Certificate(X509Error::InvalidDerLength));
        }
        self.anchors.try_reserve(1).map_err(RootError::Storage)?;
        self.bytes.try_reserve(extra).map_err(RootError::Storage)?;
        let start = self.bytes.len();
        self.bytes.extend_from_slice(anchor.subject_raw);
        let subject = start..self.bytes.len();
        let key_start = self.bytes.len();
        self.bytes.extend_from_slice(key);
        let range = key_start..self.bytes.len();
        let public_key = match anchor.public_key {
            PublicKey::Ed25519(k) => StoredKey::Ed25519(k),
            PublicKey::EcdsaP256(_) => StoredKey::EcdsaP256(range),
            PublicKey::EcdsaP384(_) => StoredKey::EcdsaP384(range),
            PublicKey::Rsa(_) => StoredKey::Rsa(range),
        };
        self.anchors.push(StoredAnchor {
            subject,
            public_key,
            not_before: anchor.not_before,
            not_after: anchor.not_after,
            cert_sha256: anchor.cert_sha256,
        });
        self.remaining_der = remaining_der;
        Ok(())
    }

    /// Number of stored root certificates.
    #[must_use]
    pub fn len(&self) -> usize {
        self.anchors.len()
    }

    /// Whether the store has no roots.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.anchors.is_empty()
    }

    #[cfg(feature = "h3")]
    pub(crate) fn certificate_hashes(&self) -> impl Iterator<Item = &[u8; 32]> {
        self.anchors.iter().map(|anchor| &anchor.cert_sha256)
    }
}

impl RootStore for RootCertStore {
    fn anchor_count(&self) -> usize {
        self.anchors.len()
    }

    fn anchor(&self, index: usize) -> Option<TrustAnchor<'_>> {
        let anchor = self.anchors.get(index)?;
        Some(TrustAnchor {
            subject_raw: self.bytes.get(anchor.subject.clone())?,
            public_key: match &anchor.public_key {
                StoredKey::Ed25519(k) => PublicKey::Ed25519(*k),
                StoredKey::EcdsaP256(r) => PublicKey::EcdsaP256(self.bytes.get(r.clone())?),
                StoredKey::EcdsaP384(r) => PublicKey::EcdsaP384(self.bytes.get(r.clone())?),
                StoredKey::Rsa(r) => PublicKey::Rsa(self.bytes.get(r.clone())?),
            },
            not_before: anchor.not_before,
            not_after: anchor.not_after,
            cert_sha256: anchor.cert_sha256,
        })
    }
}

/// Why the client's TLS can't be set up.
#[derive(Debug)]
pub enum TlsSetup {
    /// No root was given to check servers with.
    NoRoots,
    /// The machine's store gave no root, or would not read: every place looked.
    Untrusted(blaze_core::trust::TrustError),
    /// Validation or storage failed for the root at index `at`.
    BadRoot { at: usize, why: RootError },
}

impl fmt::Display for TlsSetup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TlsSetup::NoRoots => f.write_str("no root certificate was given to check servers with"),
            TlsSetup::Untrusted(error) => write!(f, "{error}"),
            TlsSetup::BadRoot { at, why } => {
                write!(f, "root {at} of the trust anchors given is refused: {why}")
            }
        }
    }
}

impl core::error::Error for TlsSetup {}

/// Native `blaze-tls` with post-quantum hybrid defaults (`X25519MLKEM768` + `X25519`, 256-bit
/// TLS 1.3 cipher suites preferred) and the machine's roots read from the OS trust store
/// ([`blaze_core::trust::system`]).
pub fn system(places: blaze_core::trust::Places<'_>, alloc: Alloc<'_>) -> Result<Tls, TlsSetup> {
    let roots = blaze_core::trust::system(places, alloc).map_err(TlsSetup::Untrusted)?;
    // System stores on macOS/Linux occasionally include legacy SHA-1 or unsupported-curve
    // roots alongside modern SHA-256/384/512 RSA/ECDSA/Ed25519 roots; accept all valid modern
    // roots. Report malformed DER and storage failures even in a mixed bundle.
    let mut store = RootCertStore::empty();
    let mut last_err = TlsSetup::NoRoots;
    for (at, der) in roots.each().enumerate() {
        match store.add_der(der) {
            Ok(()) => {}
            Err(why @ RootError::Certificate(X509Error::UnsupportedSignatureAlgorithm
                | X509Error::UnsupportedPublicKey
                | X509Error::UnsupportedVersion(_)
                | X509Error::UnsupportedCriticalExtension)) => last_err = TlsSetup::BadRoot { at, why },
            Err(why) => return Err(TlsSetup::BadRoot { at, why }),
        }
    }
    if store.is_empty() {
        return Err(last_err);
    }
    with_roots(store)
}

/// Native `blaze-tls` checking servers strictly against the DER roots `ders` gives.
///
/// Every DER in `ders` must be valid (never skipped: malformed DER returns [`TlsSetup::BadRoot`]);
/// an empty iterator returns [`TlsSetup::NoRoots`].
pub fn with_der<'d>(ders: impl Iterator<Item = &'d [u8]>) -> Result<Tls, TlsSetup> {
    let mut roots = RootCertStore::empty();
    for (at, der) in ders.enumerate() {
        roots.add_der(der).map_err(|why| TlsSetup::BadRoot { at, why })?;
    }
    if roots.is_empty() {
        return Err(TlsSetup::NoRoots);
    }
    with_roots(roots)
}

/// An empty root store for plain-HTTP-only clients (such as LAN peer fetches) that must refuse
/// any accidental TLS handshake.
pub fn empty_roots() -> RootCertStore {
    RootCertStore::empty()
}

/// Native `blaze-tls` with post-quantum hybrid defaults checking servers against `roots`.
pub fn with_roots(roots: RootCertStore) -> Result<Tls, TlsSetup> {
    with_roots_policy(roots, TlsPolicy::HybridPostQuantumPreferred)
}

/// Native `blaze-tls` configured with an explicit [`TlsPolicy`] (for example
/// [`TlsPolicy::PostQuantumRequired`] to refuse classical-only servers with zero fallback).
pub fn with_roots_policy(roots: RootCertStore, policy: TlsPolicy) -> Result<Tls, TlsSetup> {
    let mut client = TlsClientConfig::with_policy(policy);
    // TlsSetup describes trust roots only. Carry ALPN errors to session startup,
    // where they can be reported as handshake errors before sending any bytes.
    let alpn = client.alpn.push(crate::tls::HTTP_11)
        .then_some(()).ok_or(blaze_tls::HandshakeError::InvalidAlpn);
    Ok(Tls(std::sync::Arc::new(TlsInner { roots, client, alpn })))
}

/// Draw entropy for a TLS handshake, QUIC connection ID or ticket key.
pub(crate) fn os_random<const N: usize>() -> Result<[u8; N], blaze_sys::Errno> {
    let mut bytes = [0; N];
    blaze_sys::fill_os_random(&mut bytes)?;
    Ok(bytes)
}

/// Current Unix timestamp for X.509 validity checks.
pub(crate) fn wall_clock_unix_secs() -> Result<u64, std::time::SystemTimeError> {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs())
}

#[cfg(test)]
mod tests {
    use super::{RootCertStore, RootError, X509Error};

    #[test]
    fn root_bundle_charges_only_accepted_der_and_stops_at_limit() {
        let der = crate::test_cert::self_signed_localhost_now().cert_der;
        let mut roots = RootCertStore::empty();
        assert_eq!(roots.remaining_der, blaze_core::trust::MOST_FILE);
        // Exercise the last certificate without building a full-sized bundle.
        roots.remaining_der = crate::must_ok(u64::try_from(der.len()), "DER length fits in the root budget");
        assert!(roots.add_der(b"invalid").is_err());
        assert!(roots.add_der(&der).is_ok());
        assert_eq!(roots.remaining_der, 0);
        let stored = roots.bytes.len();
        assert!(matches!(
            roots.add_der(&der),
            Err(RootError::Certificate(X509Error::RootStoreFull))
        ));
        assert_eq!(roots.len(), 1);
        assert_eq!(roots.bytes.len(), stored);
    }
}
