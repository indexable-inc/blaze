//! Windows' roots, through CryptoAPI (`crypt32.dll`, `CERT_STORE_PROV_SYSTEM_W` `"ROOT"`).
//!
//! Opens the current user's logical `"ROOT"` system store read-only (which merges Current User,
//! Local Machine, Enterprise, and AuthRoot roots), enumerates every X.509 ASN.1 DER certificate
//! that is currently within its `[NotBefore, NotAfter]` validity window, and keeps each unique
//! DER within [`super::MOST_ROOTS`] and [`super::MOST_DER`].
//!
//! Zero `unsafe` here: all `crypt32.dll` `raw-dylib` calls and context lifetimes live in
//! `blaze_sys::windows::crypto`.

use core::alloc::Allocator;

use blaze_sys::windows::crypto::CertStore;

use super::{Looked, Place, Roots, TrustError, Why};

const STORE_NAME: &str = "Windows CryptoAPI ROOT store";

/// Reads valid X.509 root certificates from Windows' system `"ROOT"` store into `alloc`.
pub fn roots<A: Allocator + Clone>(alloc: A) -> Result<Roots<A>, TrustError> {
    let fail = |why: Why| {
        Err(TrustError { looked: [Looked { place: Place::System(STORE_NAME), why }].into() })
    };
    let store = match CertStore::open_system_root_readonly() {
        Ok(store) => store,
        Err(err) => {
            return fail(Why::Status {
                call: "CertOpenStore",
                status: i32::from_ne_bytes(err.code().to_ne_bytes()),
            });
        }
    };

    let mut roots = Roots::new_in(alloc);
    // One read of the store made these: the count is the value's ([`Roots::reads`]).
    roots.reads = 1;

    let mut cursor = store.cursor();
    loop {
        let cert = match cursor.next_cert() {
            Ok(Some(cert)) => cert,
            Ok(None) => break,
            Err(err) => {
                return fail(Why::Status {
                    call: "CertEnumCertificatesInStore",
                    status: i32::from_ne_bytes(err.code().to_ne_bytes()),
                });
            }
        };
        if !cert.is_x509_asn() || !cert.is_time_valid_now() {
            continue;
        }
        let der = cert.der();
        if der.is_empty() {
            continue;
        }
        if let Err(over) = roots.add(der) {
            return fail(Why::Over(over));
        }
    }

    if roots.is_empty() {
        return fail(Why::NoCertificate);
    }
    Ok(roots)
}
