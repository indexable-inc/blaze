//! Windows CryptoAPI (`crypt32.dll`) system certificate store enumeration (`wincrypt.h`).
//!
//! All imports use `#[link(name = "crypt32", kind = "raw-dylib")]` with zero SDK `.lib` files,
//! zero allocation, and zero panics (Rule 87, Rule 99).

use core::ffi::c_void;
use core::mem::{align_of, size_of};

use super::{
    Bool, WinError,
    foundation::{ERROR_INVALID_DATA, ERROR_NO_MORE_FILES, ERROR_SUCCESS, FILETIME, set_last_error},
    fs::WideCStr,
    u32_to_usize,
};

/// `HCERTSTORE` (wincrypt.h): an open certificate store handle; null on failure.
pub type HCERTSTORE = *mut c_void;
/// `HCRYPTPROV_LEGACY` (wincrypt.h): legacy CSP handle (`ULONG_PTR`); 0 for none.
pub type HCRYPTPROV_LEGACY = usize;

/// `CERT_STORE_PROV_SYSTEM_W` (`(LPCSTR)10`, wincrypt.h): open a system certificate store by UTF-16 name.
pub const CERT_STORE_PROV_SYSTEM_W: *const c_void = 10usize as *const c_void;

/// `X509_ASN_ENCODING` (`0x00000001`, wincrypt.h): X.509 ASN.1 DER certificate encoding.
pub const X509_ASN_ENCODING: u32 = 0x0000_0001;
/// `PKCS_7_ASN_ENCODING` (`0x00010000`, wincrypt.h).
pub const PKCS_7_ASN_ENCODING: u32 = 0x0001_0000;

/// `CERT_STORE_OPEN_EXISTING_FLAG` (`0x00004000`, wincrypt.h): fail rather than creating an empty store.
pub const CERT_STORE_OPEN_EXISTING_FLAG: u32 = 0x0000_4000;
/// `CERT_STORE_READONLY_FLAG` (`0x00008000`, wincrypt.h): open read-only without write privileges.
pub const CERT_STORE_READONLY_FLAG: u32 = 0x0000_8000;

/// `CERT_SYSTEM_STORE_CURRENT_USER` (`1 << 16`, wincrypt.h): current user's merged system store
/// (automatically includes Local Machine and Enterprise/AuthRoot roots for `"ROOT"`).
pub const CERT_SYSTEM_STORE_CURRENT_USER: u32 = 1u32 << 16;
/// `CERT_SYSTEM_STORE_LOCAL_MACHINE` (`2 << 16`, wincrypt.h): local machine system store.
pub const CERT_SYSTEM_STORE_LOCAL_MACHINE: u32 = 2u32 << 16;

/// `CRYPT_E_NOT_FOUND` (`0x80092004`, winerror.h): returned by `CertEnumCertificatesInStore`
/// when the store is empty or enumeration has reached the end.
pub const CRYPT_E_NOT_FOUND: u32 = 0x8009_2004;

/// `CERT_CONTEXT` (wincrypt.h): one certificate in a store, exposing its encoded DER bytes and
/// decoded `CERT_INFO` pointer.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct CERT_CONTEXT {
    pub dwCertEncodingType: u32,
    pub pbCertEncoded: *const u8,
    pub cbCertEncoded: u32,
    pub pCertInfo: *const c_void,
    pub hCertStore: HCERTSTORE,
}

// wincrypt.h, x86-64 and arm64 Windows (LLP64, 8-byte pointers).
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const _: () = {
    assert!(size_of::<CERT_CONTEXT>() == 40 && align_of::<CERT_CONTEXT>() == 8);
    assert!(core::mem::offset_of!(CERT_CONTEXT, dwCertEncodingType) == 0);
    assert!(core::mem::offset_of!(CERT_CONTEXT, pbCertEncoded) == 8);
    assert!(core::mem::offset_of!(CERT_CONTEXT, cbCertEncoded) == 16);
    assert!(core::mem::offset_of!(CERT_CONTEXT, pCertInfo) == 24);
    assert!(core::mem::offset_of!(CERT_CONTEXT, hCertStore) == 32);
};

// SAFETY: wincrypt.h uses WINAPI, pointer-sized store/provider handles, DWORD
// flags, 32-bit BOOL/LONG results and pointers to the C layouts above.
#[link(name = "crypt32", kind = "raw-dylib")]
unsafe extern "system" {
    /// `CertOpenStore` (wincrypt.h): opens a certificate store; returns null on failure.
    pub fn CertOpenStore(
        lpszstoreprovider: *const c_void,
        dwencodingtype: u32,
        hcryptprov: HCRYPTPROV_LEGACY,
        dwflags: u32,
        pvpara: *const c_void,
    ) -> HCERTSTORE;

    /// `CertEnumCertificatesInStore` (wincrypt.h): returns the next certificate context in
    /// `hcertstore`, ALWAYS freeing a non-null `pprevcertcontext` even on end-of-store or error.
    pub fn CertEnumCertificatesInStore(
        hcertstore: HCERTSTORE,
        pprevcertcontext: *const CERT_CONTEXT,
    ) -> *const CERT_CONTEXT;

    /// `CertFreeCertificateContext` (wincrypt.h): decrements the reference count of a certificate
    /// context and frees it when it reaches zero.
    pub fn CertFreeCertificateContext(pcertcontext: *const CERT_CONTEXT) -> Bool;

    /// `CertCloseStore` (wincrypt.h): closes an open certificate store handle.
    pub fn CertCloseStore(hcertstore: HCERTSTORE, dwflags: u32) -> Bool;

    /// `CertVerifyTimeValidity` (wincrypt.h): compares `pcertinfo`'s `NotBefore`/`NotAfter`
    /// against `ptimetoverify` (null = current system time): `-1` before, `0` valid, `+1` expired.
    pub fn CertVerifyTimeValidity(
        ptimetoverify: *const FILETIME,
        pcertinfo: *const c_void,
    ) -> i32;
}

/// Which logical Windows CryptoAPI system store location to open.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StoreLocation {
    /// `CERT_SYSTEM_STORE_CURRENT_USER` (merges user, machine, enterprise, and third-party roots).
    CurrentUser,
    /// `CERT_SYSTEM_STORE_LOCAL_MACHINE`.
    LocalMachine,
}

impl StoreLocation {
    #[blaze::noalloc]
    #[blaze::nopanic]
    const fn flag(self) -> u32 {
        match self {
            StoreLocation::CurrentUser => CERT_SYSTEM_STORE_CURRENT_USER,
            StoreLocation::LocalMachine => CERT_SYSTEM_STORE_LOCAL_MACHINE,
        }
    }
}

/// Owned read-only Windows CryptoAPI certificate store; closed via `CertCloseStore` on [`Drop`].
#[repr(transparent)]
pub struct CertStore(HCERTSTORE);

// SAFETY: the read-only system store has no thread affinity. Moving the sole
// owner excludes live cursor borrows and transfers the single close obligation.
unsafe impl Send for CertStore {}

impl CertStore {
    /// Opens the current user's logical `"ROOT"` system store read-only (`CERT_STORE_PROV_SYSTEM_W`
    /// with `CERT_SYSTEM_STORE_CURRENT_USER | CERT_STORE_OPEN_EXISTING_FLAG | CERT_STORE_READONLY_FLAG`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn open_system_root_readonly() -> Result<CertStore, WinError> {
        let root_w: [u16; 5] = [u16::from(b'R'), u16::from(b'O'), u16::from(b'O'), u16::from(b'T'), 0];
        let Some(name) = WideCStr::new(&root_w) else {
            return Err(WinError(super::foundation::ERROR_INVALID_PARAMETER));
        };
        CertStore::open_system_readonly(name, StoreLocation::CurrentUser)
    }

    /// Opens the named Windows system store at `location` read-only (`OPEN_EXISTING | READONLY`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn open_system_readonly(name: WideCStr<'_>, location: StoreLocation) -> Result<CertStore, WinError> {
        let flags = location.flag() | CERT_STORE_OPEN_EXISTING_FLAG | CERT_STORE_READONLY_FLAG;
        // SAFETY: `CERT_STORE_PROV_SYSTEM_W` expects `pvpara` to be a NUL-terminated UTF-16 store
        // name (`WideCStr`); `dwencodingtype = 0` and `hcryptprov = 0` are documented defaults.
        let handle = unsafe {
            CertOpenStore(CERT_STORE_PROV_SYSTEM_W, 0, 0, flags, name.as_ptr().cast())
        };
        if handle.is_null() {
            return Err(WinError::last());
        }
        Ok(CertStore(handle))
    }

    /// Returns a lending cursor that enumerates every certificate in this store with zero
    /// allocations and statically prevents use-after-free across steps.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn cursor(&self) -> CertCursor<'_> {
        CertCursor { store: self, current: core::ptr::null(), done: false }
    }
}

impl Drop for CertStore {
    fn drop(&mut self) {
        if !self.0.is_null() {
            // SAFETY: this owner closes once. Flags zero preserve any outstanding
            // context references, including those leaked by a forgotten cursor.
            unsafe { CertCloseStore(self.0, 0) };
        }
    }
}

/// Lending cursor over certificates in a [`CertStore`].
///
/// Each [`CertCursor::next_cert`] call borrows `&mut self`, so Rust's borrow checker statically
/// enforces that the previous [`CertRef`] (and its DER slice) is no longer live when
/// `CertEnumCertificatesInStore` frees the previous `CERT_CONTEXT`.
pub struct CertCursor<'store> {
    store: &'store CertStore,
    current: *const CERT_CONTEXT,
    done: bool,
}

impl<'store> CertCursor<'store> {
    /// Advances to the next certificate in the store, or returns `Ok(None)` at the end.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn next_cert(&mut self) -> Result<Option<CertRef<'_>>, WinError> {
        if self.done {
            return Ok(None);
        }
        set_last_error(ERROR_SUCCESS);
        let prev = self.current;
        // SAFETY: `self.store.0` is a live `HCERTSTORE` and `prev` is either null or the exact
        // context returned by the previous `CertEnumCertificatesInStore` call; the API always
        // frees `prev` even if it returns null.
        let next = unsafe { CertEnumCertificatesInStore(self.store.0, prev) };
        self.current = next;
        if next.is_null() {
            self.done = true;
            let err = WinError::last();
            return match err.code() {
                ERROR_SUCCESS | ERROR_NO_MORE_FILES | CRYPT_E_NOT_FOUND => Ok(None),
                _ => Err(err),
            };
        }
        // SAFETY: CryptoAPI returned an aligned, initialized, read-only context.
        // The cursor owns it and cannot advance or drop during this borrow.
        let ctx = unsafe { &*next };
        let len = u32_to_usize(ctx.cbCertEncoded);
        if len > usize::from_ne_bytes(isize::MAX.to_ne_bytes()) || (len != 0 && ctx.pbCertEncoded.is_null()) {
            self.done = true;
            // Keep current for Drop, just as for early termination.
            return Err(WinError(ERROR_INVALID_DATA));
        }
        Ok(Some(CertRef { ctx }))
    }
}

impl Drop for CertCursor<'_> {
    fn drop(&mut self) {
        if !self.current.is_null() {
            // SAFETY: `self.current` is the live context from the last `CertEnumCertificatesInStore`
            // call and has not yet been passed back to `CertEnumCertificatesInStore`.
            unsafe { CertFreeCertificateContext(self.current) };
            self.current = core::ptr::null();
        }
    }
}

/// Borrowed view of one enumerated Windows CryptoAPI certificate context.
pub struct CertRef<'a> {
    ctx: &'a CERT_CONTEXT,
}

impl<'a> CertRef<'a> {
    /// Raw CryptoAPI encoding type flags (`X509_ASN_ENCODING`, `PKCS_7_ASN_ENCODING`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn encoding_type(&self) -> u32 {
        self.ctx.dwCertEncodingType
    }

    /// Whether this certificate carries X.509 ASN.1 DER encoding (`X509_ASN_ENCODING`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn is_x509_asn(&self) -> bool {
        (self.ctx.dwCertEncodingType & X509_ASN_ENCODING) != 0
    }

    /// Encoded DER bytes of this certificate, or empty if the context holds none.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn der(&self) -> &'a [u8] {
        let len = u32_to_usize(self.ctx.cbCertEncoded);
        if len == 0 {
            return &[];
        }
        // SAFETY: next_cert checked non-null and the isize bound. The context
        // owns one initialized, immutable DER buffer for the cursor borrow 'a.
        unsafe { core::slice::from_raw_parts(self.ctx.pbCertEncoded, len) }
    }

    /// Returns `true` iff the certificate is currently within its `[NotBefore, NotAfter]` validity
    /// window according to `CertVerifyTimeValidity(NULL, pCertInfo)`.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn is_time_valid_now(&self) -> bool {
        if self.ctx.pCertInfo.is_null() {
            return false;
        }
        // SAFETY: `pCertInfo` is a valid `PCERT_INFO` owned by the live `CERT_CONTEXT`; passing
        // null for `ptimetoverify` compares against current system time.
        unsafe { CertVerifyTimeValidity(core::ptr::null(), self.ctx.pCertInfo) == 0 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_root_store_enumerates_valid_x509_certificates() {
        let store = CertStore::open_system_root_readonly().expect("open Windows ROOT store");
        let mut cursor = store.cursor();
        let mut valid_count = 0usize;
        while let Some(cert) = cursor.next_cert().expect("enumerate ROOT store") {
            if cert.is_x509_asn() && cert.is_time_valid_now() && !cert.der().is_empty() {
                assert_eq!(cert.der().first(), Some(&0x30), "X.509 DER must begin with ASN.1 SEQUENCE");
                valid_count += 1;
            }
        }
        assert!(valid_count > 0, "expected at least one valid X.509 root certificate in Windows ROOT store");
    }
}
