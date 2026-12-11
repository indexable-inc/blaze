//! Root certificate trust store and native TLS 1.3 client configuration for blaze's HTTP/1.1
//! client, powered directly by `blaze-tls` (zero third-party crates!).
//!
//! Defaults to `TlsPolicy::HybridPostQuantumPreferred` (`X25519MLKEM768` + `X25519` on flight 1,
//! 256-bit TLS 1.3 cipher suites preferred), verifying servers strictly against the roots passed
//! in (rule 75), with no client certificate and no ALPN (HTTP/1.1 only).

use core::fmt;

use blaze_own::Alloc;
use blaze_tls::{RootStore, TlsClientConfig, TrustAnchor, X509Error, parse_trust_anchor};

use crate::tls::{Tls, TlsInner};

/// Where [`system`] looks on Linux, from the caller's environment (rule 75).
pub use blaze_core::trust::Places;
pub use blaze_tls::TlsPolicy;

/// Heap-backed flat-slab root certificate store holding validated X.509 DER trust anchors
/// (handles 200+ OS system CAs in a single contiguous byte slab).
#[derive(Clone, Debug)]
pub struct RootCertStore {
    der_bytes: std::vec::Vec<u8>,
    ranges: std::vec::Vec<(usize, usize)>,
}

impl RootCertStore {
    /// Create an empty root store that refuses every TLS server certificate.
    #[must_use]
    pub fn empty() -> Self {
        Self { der_bytes: std::vec::Vec::new(), ranges: std::vec::Vec::new() }
    }

    /// Validate and append a single DER-encoded X.509 root certificate.
    pub fn add_der(&mut self, der: &[u8]) -> Result<(), X509Error> {
        let _validated = parse_trust_anchor(der)?;
        let start = self.der_bytes.len();
        self.der_bytes.extend_from_slice(der);
        let end = self.der_bytes.len();
        self.ranges.push((start, end));
        Ok(())
    }

    /// Number of stored root certificates.
    #[must_use]
    pub fn len(&self) -> usize {
        self.ranges.len()
    }

    /// Whether the store has no roots.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }
}

impl RootStore for RootCertStore {
    fn anchor_count(&self) -> usize {
        self.ranges.len()
    }

    fn anchor(&self, index: usize) -> Option<TrustAnchor<'_>> {
        let &(start, end) = self.ranges.get(index)?;
        parse_trust_anchor(&self.der_bytes[start..end]).ok()
    }
}

/// Why the client's TLS can't be set up.
#[derive(Debug)]
pub enum TlsSetup {
    /// No root was given to check servers with.
    NoRoots,
    /// The machine's store gave no root, or would not read: every place looked.
    Untrusted(blaze_core::trust::TrustError),
    /// The root at `at` of the list given was refused by `blaze-tls`: why.
    BadRoot { at: usize, why: X509Error },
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
    // roots and refuse only if zero valid roots were loaded.
    let mut store = RootCertStore::empty();
    let mut last_err: Option<(usize, X509Error)> = None;
    for (at, der) in roots.each().enumerate() {
        match store.add_der(der) {
            Ok(()) => {}
            Err(why) => last_err = Some((at, why)),
        }
    }
    if store.is_empty() {
        return match last_err {
            Some((at, why)) => Err(TlsSetup::BadRoot { at, why }),
            None => Err(TlsSetup::NoRoots),
        };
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
    Ok(Tls(std::sync::Arc::new(TlsInner {
        roots,
        client: TlsClientConfig::with_policy(policy),
    })))
}

/// Host OS boundary: gather 32 bytes of CSPRNG entropy (CID seed / ephemeral ticket key).
pub(crate) fn os_random_32() -> Result<[u8; 32], ()> {
    let mut bytes = [0u8; 32];
    blaze_sys::fill_os_random(&mut bytes).map_err(|_| ())?;
    Ok(bytes)
}

/// Host OS boundary: gather 64 bytes of CSPRNG entropy for a TLS 1.3 client handshake.
pub(crate) fn os_handshake_seed() -> Result<[u8; 64], ()> {
    let mut seed = [0u8; 64];
    blaze_sys::fill_os_random(&mut seed).map_err(|_| ())?;
    Ok(seed)
}

/// Host OS boundary: current UTC Unix timestamp in seconds for X.509 certificate validity checks.
pub(crate) fn wall_clock_unix_secs() -> Result<u64, ()> {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .map_err(|_| ())
}
