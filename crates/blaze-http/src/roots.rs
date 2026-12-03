//! Third-party boundary, and a driver call: the TLS every `https` connection of blaze's HTTP
//! client makes, rustls over `blaze-pqc`'s post-quantum hybrid provider (defaulting to
//! `X25519MLKEM768` key exchange and 256-bit TLS 1.3 cipher suites) at its safe default versions,
//! checking servers against the roots it is given (rule 75), with no client certificate and no
//! ALPN (this client speaks HTTP/1.1 only). It names `std` by path for rustls's `Arc`'d provider
//! and config, and [`system`] reads the machine's store. The roots are the operating system's,
//! read when a client first connects ([`system`]), or a configured bundle's ([`with_der`]); never
//! a list built in.

use core::fmt;

#[cfg(any(target_os = "linux", target_os = "macos"))]
use blaze_own::Alloc;

use crate::tls::Tls;

/// Where [`system`] looks on Linux, from the caller's environment (rule 75).
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use blaze_core::trust::Places;
pub use blaze_pqc::rustls_provider::TlsPolicy;

/// Why the client's TLS can't be set up.
#[derive(Debug)]
pub enum TlsSetup {
    /// No root was given to check servers with.
    NoRoots,
    /// The machine's store gave no root, or would not read: every place looked.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    Untrusted(blaze_core::trust::TrustError),
    /// rustls with blaze-pqc refused its safe default TLS versions: why.
    Versions(rustls::Error),
    /// The root at `at` of the list given was refused by rustls: why.
    BadRoot { at: usize, why: rustls::Error },
}

impl fmt::Display for TlsSetup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TlsSetup::NoRoots => f.write_str("no root certificate was given to check servers with"),
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            TlsSetup::Untrusted(error) => write!(f, "{error}"),
            TlsSetup::BadRoot { at, why } => write!(f, "root {at} of the trust anchors given is refused: {why}"),
            TlsSetup::Versions(why) => {
                write!(f, "rustls with blaze-pqc has no safe default TLS versions: {why}")
            }
        }
    }
}

impl core::error::Error for TlsSetup {}

/// rustls with `blaze-pqc`'s post-quantum hybrid defaults (`X25519MLKEM768` + 256-bit TLS 1.3
/// cipher suites) and the machine's roots, read now from the operating system's store
/// ([`blaze_core::trust::system`]: Security.framework opened at this call on macOS, the PEM
/// bundles `places` and the standard paths name on Linux), the roots as read held in `alloc`
/// until rustls has taken them (then freed). Call it when a client first connects, never at
/// start; a store that gives no root is [`TlsSetup::Untrusted`] naming every place looked.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn system(places: blaze_core::trust::Places<'_>, alloc: Alloc<'_>) -> Result<Tls, TlsSetup> {
    let roots = blaze_core::trust::system(places, alloc).map_err(TlsSetup::Untrusted)?;
    with_der(roots.each())
}

/// rustls with `blaze-pqc`'s post-quantum hybrid defaults (`X25519MLKEM768` + 256-bit TLS 1.3
/// cipher suites) checking servers against the roots whose DERs `ders` gives: the system's,
/// as `blaze_core::trust` read them on first use, or a configured bundle's. A DER rustls
/// cannot take is [`TlsSetup::BadRoot`] naming its place in the list, never skipped; none is
/// [`TlsSetup::NoRoots`].
pub fn with_der<'d>(ders: impl Iterator<Item = &'d [u8]>) -> Result<Tls, TlsSetup> {
    let mut roots = rustls::RootCertStore::empty();
    for (at, der) in ders.enumerate() {
        roots
            .add(rustls::pki_types::CertificateDer::from_slice(der))
            .map_err(|why| TlsSetup::BadRoot { at, why })?;
    }
    if roots.is_empty() {
        return Err(TlsSetup::NoRoots);
    }
    with_roots(roots)
}

/// An empty root store for plain-HTTP-only clients (such as LAN peer fetches) that must refuse
/// any accidental TLS handshake.
pub fn empty_roots() -> rustls::RootCertStore {
    rustls::RootCertStore::empty()
}

/// rustls with `blaze-pqc`'s post-quantum hybrid defaults (`X25519MLKEM768` + 256-bit TLS 1.3
/// cipher suites) at its safe default versions, checking servers against `roots`, with no client
/// certificate and no ALPN. rustls's provider and config are in its heap (the third party's,
/// std's `Arc`), made once per client.
pub fn with_roots(roots: rustls::RootCertStore) -> Result<Tls, TlsSetup> {
    let provider = std::sync::Arc::new(blaze_pqc::rustls_provider::default_provider());
    let config = rustls::ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .map_err(TlsSetup::Versions)?
        .with_root_certificates(roots)
        .with_no_client_auth();
    Ok(Tls(std::sync::Arc::new(config)))
}

/// rustls configured with an explicit [`TlsPolicy`] (for example [`TlsPolicy::PostQuantumRequired`]
/// to refuse any classical-only server with zero fallback), checking servers against `roots`, with
/// no client certificate and no ALPN.
pub fn with_roots_policy(
    roots: rustls::RootCertStore,
    policy: blaze_pqc::rustls_provider::TlsPolicy,
) -> Result<Tls, TlsSetup> {
    let provider = std::sync::Arc::new(blaze_pqc::rustls_provider::provider_with_policy(policy));
    let builder = rustls::ClientConfig::builder_with_provider(provider);
    let builder = if matches!(
        policy,
        TlsPolicy::PostQuantumRequired | TlsPolicy::BlazeQuadHybridRequired
    ) {
        builder.with_protocol_versions(&[&rustls::version::TLS13])
    } else {
        builder.with_safe_default_protocol_versions()
    };
    let config = builder
        .map_err(TlsSetup::Versions)?
        .with_root_certificates(roots)
        .with_no_client_auth();
    Ok(Tls(std::sync::Arc::new(config)))
}
