//! Generativity-branded multi-tenant isolation (`TenantToken<'t>` & `TenantData<'t, T>`).
//!
//! # Compile-Time Isolation Guarantee
//!
//! [`TenantToken<'t>`] and [`TenantData<'t, T>`] both carry an **invariant** lifetime brand
//! `PhantomData<fn(&'t ()) -> &'t ()>`. A [`TenantToken<'t>`] can be minted ONLY inside
//! [`with_tenant_scope`], which uses a higher-rank lifetime bound (`for<'t> FnOnce(TenantToken<'t>)
//! -> R`). Because `'a` and `'b` minted by two nested or separate `with_tenant_scope` calls are
//! invariant existential lifetimes:
//!
//! - Passing `TenantData<'b, Row>` into a [`TenantResponseWriter<'a, '_>`] bound to
//!   `TenantToken<'a>` is a **compile-time lifetime error**.
//! - Neither `TenantToken<'t>` nor `TenantData<'t, T>` can escape `with_tenant_scope`.
//!
//! At persistence boundaries where rows from multiple tenants share a storage table,
//! [`TenantStore`] additionally verifies `entry.tenant_id == token.tenant_id()` at runtime and
//! stamps returned rows with the caller's `'t` brand.

use core::fmt;
use core::marker::PhantomData;

use blaze_pqc::ct::zeroize_bytes;

/// Non-zero domain newtype identifying a tenant.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TenantId(u64);

impl TenantId {
    /// Construct a validated non-zero [`TenantId`].
    pub const fn new(raw: u64) -> Result<Self, TenantError> {
        if raw == 0 {
            return Err(TenantError::InvalidTenantId);
        }
        Ok(Self(raw))
    }

    /// Raw numeric identifier.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
}

/// Typed errors for tenant branding and storage isolation boundaries.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TenantError {
    /// Tenant ID `0` is reserved and refused.
    InvalidTenantId,
    /// Cross-tenant read or overwrite attempted against a row owned by another tenant.
    CrossTenantAccessDenied { requested: TenantId, owner: TenantId, key: u64 },
    /// Requested key does not exist in the tenant store.
    KeyNotFound { tenant: TenantId, key: u64 },
    /// Fixed-capacity tenant store has reached its maximum entry count.
    StoreFull { capacity: usize },
    /// Value exceeds the store's per-entry fixed byte ceiling.
    ValueTooLarge { got: usize, max: usize },
    /// Response writer buffer did not have enough remaining space.
    ResponseBufferOverflow { needed: usize, remaining: usize },
}

impl fmt::Display for TenantError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TenantError::InvalidTenantId => {
                f.write_str("blaze-ifc::tenant: tenant id 0 is invalid")
            }
            TenantError::CrossTenantAccessDenied { requested, owner, key } => write!(
                f,
                "blaze-ifc::tenant: cross-tenant access denied for key {key} (requested tenant {}, owner tenant {})",
                requested.as_u64(),
                owner.as_u64()
            ),
            TenantError::KeyNotFound { tenant, key } => write!(
                f,
                "blaze-ifc::tenant: key {key} not found for tenant {}",
                tenant.as_u64()
            ),
            TenantError::StoreFull { capacity } => {
                write!(f, "blaze-ifc::tenant: store full (capacity {capacity})")
            }
            TenantError::ValueTooLarge { got, max } => {
                write!(f, "blaze-ifc::tenant: value length {got} exceeds max {max}")
            }
            TenantError::ResponseBufferOverflow { needed, remaining } => write!(
                f,
                "blaze-ifc::tenant: response writer overflow (needed {needed}, remaining {remaining})"
            ),
        }
    }
}

impl core::error::Error for TenantError {}

/// Unforgeable, non-`Copy`, non-`Clone` capability token bound to an invariant tenant scope `'t`.
///
/// Can ONLY be obtained inside [`with_tenant_scope`].
#[must_use = "TenantToken<'t> witnesses active authority for a single tenant scope"]
pub struct TenantToken<'t> {
    tenant_id: TenantId,
    _brand: PhantomData<fn(&'t ()) -> &'t ()>,
}

impl<'t> TenantToken<'t> {
    /// Tenant identifier owned by this scope.
    #[inline]
    #[must_use]
    pub const fn tenant_id(&self) -> TenantId {
        self.tenant_id
    }

    /// Brand an owned value `T` with this tenant's invariant lifetime `'t`.
    #[inline]
    pub const fn tag<T>(&self, value: T) -> TenantData<'t, T> {
        TenantData {
            value,
            tenant_id: self.tenant_id,
            _brand: PhantomData,
        }
    }

    /// Open a [`TenantResponseWriter<'t, 'w>`] bound strictly to this tenant's brand `'t`.
    #[inline]
    pub fn open_writer<'w>(&self, buf: &'w mut [u8]) -> TenantResponseWriter<'t, 'w> {
        TenantResponseWriter {
            tenant_id: self.tenant_id,
            buf,
            written: 0,
            _brand: PhantomData,
        }
    }
}

impl<'t> fmt::Debug for TenantToken<'t> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TenantToken(tenant_id={})", self.tenant_id.as_u64())
    }
}

/// Data branded with invariant tenant lifetime `'t`.
///
/// The payload cannot be read or written to a response without presenting a matching
/// [`TenantToken<'t>`] (or [`TenantResponseWriter<'t, '_>`]) from the exact same tenant scope.
///
/// Only [`with_tenant_scope`] mints tokens, and its `for<'t>` callback gives each scope
/// a fresh brand. Both types are invariant in `'t`, and their private constructors
/// preserve the tenant ID for that brand. A matching token thus proves ownership.
#[must_use = "TenantData<'t, T> is isolated to tenant scope 't"]
pub struct TenantData<'t, T> {
    value: T,
    tenant_id: TenantId,
    _brand: PhantomData<fn(&'t ()) -> &'t ()>,
}

impl<'t, T> TenantData<'t, T> {
    /// Tenant ID attached to this value.
    #[inline]
    #[must_use]
    pub const fn tenant_id(&self) -> TenantId {
        self.tenant_id
    }

    /// Borrow the inner value by presenting the matching [`TenantToken<'t>`].
    #[inline]
    #[must_use]
    pub fn read<'a>(&'a self, _token: &TenantToken<'t>) -> &'a T {
        &self.value
    }

    /// Transform the payload within the same tenant brand `'t`.
    #[inline]
    pub fn map<U>(self, token: &TenantToken<'t>, f: impl FnOnce(T) -> U) -> TenantData<'t, U> {
        token.tag(f(self.value))
    }

    /// Consume the branded wrapper inside the owning tenant's scope.
    #[inline]
    #[must_use]
    pub fn into_inner(self, _token: &TenantToken<'t>) -> T {
        self.value
    }
}

impl<'t, T> fmt::Debug for TenantData<'t, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TenantData(tenant_id={}, [ISOLATED])", self.tenant_id.as_u64())
    }
}

/// Response writer permanently bound to invariant tenant brand `'t`.
///
/// Trying to pass `TenantData<'b, &[u8]>` from another tenant scope into a writer created from
/// `TenantToken<'a>` is a compile-time lifetime error.
#[must_use = "TenantResponseWriter<'t, 'w> accepts only data branded with 't"]
pub struct TenantResponseWriter<'t, 'w> {
    tenant_id: TenantId,
    buf: &'w mut [u8],
    written: usize,
    _brand: PhantomData<fn(&'t ()) -> &'t ()>,
}

impl<'t, 'w> TenantResponseWriter<'t, 'w> {
    /// Tenant ID bound to this response writer.
    #[inline]
    #[must_use]
    pub const fn tenant_id(&self) -> TenantId {
        self.tenant_id
    }

    /// Write a byte slice branded with the EXACT same tenant lifetime `'t`.
    pub fn write_bytes(&mut self, data: &TenantData<'t, &[u8]>) -> Result<usize, TenantError> {
        if self.tenant_id != data.tenant_id {
            return Err(TenantError::CrossTenantAccessDenied {
                requested: data.tenant_id,
                owner: self.tenant_id,
                key: 0,
            });
        }
        let src = data.value;
        let remaining = self.buf.len().saturating_sub(self.written);
        let Some(end) = self.written.checked_add(src.len()) else {
            return Err(TenantError::ResponseBufferOverflow {
                needed: src.len(),
                remaining,
            });
        };
        let Some(dst) = self.buf.get_mut(self.written..end) else {
            return Err(TenantError::ResponseBufferOverflow {
                needed: src.len(),
                remaining,
            });
        };
        dst.copy_from_slice(src);
        self.written = end;
        Ok(src.len())
    }

    /// Write a UTF-8 string slice branded with the EXACT same tenant lifetime `'t`.
    pub fn write_str(&mut self, data: &TenantData<'t, &str>) -> Result<usize, TenantError> {
        let branded_bytes = TenantData {
            value: data.value.as_bytes(),
            tenant_id: data.tenant_id,
            _brand: PhantomData,
        };
        self.write_bytes(&branded_bytes)
    }

    /// Bytes written to the response buffer so far.
    #[inline]
    #[must_use]
    pub fn written(&self) -> &[u8] {
        // Never expose unwritten bytes if the cursor is invalid.
        self.buf.get(..self.written).unwrap_or(&[])
    }
}

/// Mint a fresh existential invariant tenant scope `'t` for `tenant_id`.
///
/// Callers must authenticate and authorize the tenant ID before minting a scope.
/// Any caller can construct a nonzero ID. The brand only prevents scope mixups.
///
/// This is the ONLY constructor for [`TenantToken<'t>`]. Because `f` must work `for<'t>`,
/// neither the token nor any [`TenantData<'t, T>`] can escape the closure, and two scopes can
/// never unify their lifetimes.
pub fn with_tenant_scope<R, F>(tenant_id: TenantId, f: F) -> R
where
    F: for<'t> FnOnce(TenantToken<'t>) -> R,
{
    let token = TenantToken {
        tenant_id,
        _brand: PhantomData,
    };
    f(token)
}

#[derive(Clone, Copy)]
struct StoreSlot<const MAX_VAL: usize> {
    occupied: bool,
    key: u64,
    owner: TenantId,
    len: usize,
    data: [u8; MAX_VAL],
}

impl<const MAX_VAL: usize> StoreSlot<MAX_VAL> {
    const EMPTY: Self = Self {
        occupied: false,
        key: 0,
        owner: TenantId(0),
        len: 0,
        data: [0u8; MAX_VAL],
    };

    fn replace(&mut self, bytes: &[u8]) -> Result<(), TenantError> {
        let end = self.len.max(bytes.len());
        let storage = self.data.get_mut(..end)
            .ok_or(TenantError::ValueTooLarge { got: end, max: MAX_VAL })?;
        // Both the old and new extents are valid before we modify the row.
        let (dst, tail) = storage.split_at_mut(bytes.len());
        dst.copy_from_slice(bytes);
        zeroize_bytes(tail);
        self.len = bytes.len();
        Ok(())
    }
}

/// Fixed-capacity `#![no_std]` multi-tenant KV store bridging runtime tenant ownership checks to
/// compile-time [`TenantData<'t, &[u8]>`] brands.
pub struct TenantStore<const MAX_ENTRIES: usize, const MAX_VAL: usize> {
    slots: [StoreSlot<MAX_VAL>; MAX_ENTRIES],
}

impl<const MAX_ENTRIES: usize, const MAX_VAL: usize> TenantStore<MAX_ENTRIES, MAX_VAL> {
    /// Create an empty tenant-isolated store.
    #[must_use]
    pub const fn new() -> Self {
        Self { slots: [StoreSlot::EMPTY; MAX_ENTRIES] }
    }

    /// Insert or update a row owned by `token.tenant_id()`. Refuses overwriting a key owned by a
    /// different tenant with [`TenantError::CrossTenantAccessDenied`].
    pub fn insert<'t>(
        &mut self,
        token: &TenantToken<'t>,
        key: u64,
        value: &TenantData<'t, &[u8]>,
    ) -> Result<(), TenantError> {
        if value.tenant_id() != token.tenant_id() {
            return Err(TenantError::CrossTenantAccessDenied {
                requested: token.tenant_id(),
                owner: value.tenant_id(),
                key,
            });
        }
        let bytes = value.value;
        if bytes.len() > MAX_VAL {
            return Err(TenantError::ValueTooLarge { got: bytes.len(), max: MAX_VAL });
        }

        let mut free_idx: Option<usize> = None;
        for (idx, slot) in self.slots.iter_mut().enumerate() {
            if slot.occupied && slot.key == key {
                if slot.owner != token.tenant_id() {
                    return Err(TenantError::CrossTenantAccessDenied {
                        requested: token.tenant_id(),
                        owner: slot.owner,
                        key,
                    });
                }
                return slot.replace(bytes);
            }
            if !slot.occupied && free_idx.is_none() {
                free_idx = Some(idx);
            }
        }

        let Some(idx) = free_idx else {
            return Err(TenantError::StoreFull { capacity: MAX_ENTRIES });
        };
        let Some(slot) = self.slots.get_mut(idx) else {
            return Err(TenantError::StoreFull { capacity: MAX_ENTRIES });
        };
        slot.replace(bytes)?;
        slot.key = key;
        slot.owner = token.tenant_id();
        slot.occupied = true;
        Ok(())
    }

    /// Fetch a row strictly owned by `token.tenant_id()` and return it branded with `'t`.
    ///
    /// If `key` belongs to another tenant, refuses loudly with
    /// [`TenantError::CrossTenantAccessDenied`].
    pub fn fetch<'s, 't>(
        &'s self,
        token: &TenantToken<'t>,
        key: u64,
    ) -> Result<TenantData<'t, &'s [u8]>, TenantError> {
        for slot in self.slots.iter() {
            if slot.occupied && slot.key == key {
                if slot.owner != token.tenant_id() {
                    return Err(TenantError::CrossTenantAccessDenied {
                        requested: token.tenant_id(),
                        owner: slot.owner,
                        key,
                    });
                }
                let slice = slot.data.get(..slot.len)
                    .ok_or(TenantError::ValueTooLarge { got: slot.len, max: MAX_VAL })?;
                return Ok(token.tag(slice));
            }
        }
        Err(TenantError::KeyNotFound { tenant: token.tenant_id(), key })
    }
}

impl<const MAX_ENTRIES: usize, const MAX_VAL: usize> Drop
    for TenantStore<MAX_ENTRIES, MAX_VAL>
{
    fn drop(&mut self) {
        for slot in self.slots.iter_mut() {
            if slot.occupied {
                zeroize_bytes(&mut slot.data);
                slot.occupied = false;
                slot.len = 0;
            }
        }
    }
}

impl<const MAX_ENTRIES: usize, const MAX_VAL: usize> Default
    for TenantStore<MAX_ENTRIES, MAX_VAL>
{
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tenant_scope_isolates_reads_and_response_writes() {
        let tenant_a = TenantId::new(101).expect("valid tenant a");
        let tenant_b = TenantId::new(202).expect("valid tenant b");
        assert!(matches!(TenantId::new(0), Err(TenantError::InvalidTenantId)));

        let mut store: TenantStore<8, 64> = TenantStore::new();

        // Tenant A inserts its secret row and writes it to a response bound to Tenant A.
        let mut resp_a = [0u8; 64];
        let written_len = with_tenant_scope(tenant_a, |tok_a| {
            let row_a: TenantData<'_, &[u8]> = tok_a.tag(b"tenant-a-invoice-99");
            store.insert(&tok_a, 1, &row_a).expect("tenant A inserts key 1");

            let fetched_a = store.fetch(&tok_a, 1).expect("tenant A reads key 1");
            let mut writer_a = tok_a.open_writer(&mut resp_a);
            writer_a.write_bytes(&fetched_a).expect("write same-tenant data");
            writer_a.written().len()
        });
        assert_eq!(resp_a.get(..written_len), Some(b"tenant-a-invoice-99".as_slice()));

        // Tenant B cannot read or overwrite Tenant A's key 1 at runtime, AND cannot pass
        // TenantData<'b, _> into TenantResponseWriter<'a, _> at compile time (invariant 'a != 'b).
        with_tenant_scope(tenant_b, |tok_b| {
            assert!(matches!(
                store.fetch(&tok_b, 1),
                Err(TenantError::CrossTenantAccessDenied {
                    requested,
                    owner,
                    key: 1,
                }) if requested == tenant_b && owner == tenant_a
            ));

            let forged_b = tok_b.tag(b"overwrite".as_slice());
            assert!(matches!(
                store.insert(&tok_b, 1, &forged_b),
                Err(TenantError::CrossTenantAccessDenied {
                    requested,
                    owner,
                    key: 1,
                }) if requested == tenant_b && owner == tenant_a
            ));

            // Tenant B's own key 2 works cleanly inside Tenant B's scope.
            let row_b = tok_b.tag(b"tenant-b-data".as_slice());
            store.insert(&tok_b, 2, &row_b).expect("tenant B inserts key 2");
            let fetched_b = store.fetch(&tok_b, 2).expect("tenant B reads key 2");
            assert_eq!(*fetched_b.read(&tok_b), b"tenant-b-data");
        });
    }

    #[test]
    fn nested_tenant_scopes_keep_distinct_invariant_brands() {
        let tenant_a = TenantId::new(1).expect("a");
        let tenant_b = TenantId::new(2).expect("b");

        let mut buf_a = [0u8; 32];
        let mut buf_b = [0u8; 32];

        let (len_a, len_b) = with_tenant_scope(tenant_a, |tok_a| {
            with_tenant_scope(tenant_b, |tok_b| {
                let data_a = tok_a.tag("alpha");
                let data_b = tok_b.tag("beta");

                let mut w_a = tok_a.open_writer(&mut buf_a);
                let mut w_b = tok_b.open_writer(&mut buf_b);

                // `w_a.write_str(&data_b)` fails to compile: lifetime `'b` != invariant `'a`.
                // `w_b.write_str(&data_a)` fails to compile: lifetime `'a` != invariant `'b`.
                w_a.write_str(&data_a).expect("write a");
                w_b.write_str(&data_b).expect("write b");

                (w_a.written().len(), w_b.written().len())
            })
        });

        assert_eq!(buf_a.get(..len_a), Some(b"alpha".as_slice()));
        assert_eq!(buf_b.get(..len_b), Some(b"beta".as_slice()));
    }

    #[test]
    fn shorter_overwrite_zeroizes_residual_tail_bytes() {
        let tenant = TenantId::new(77).expect("tenant");
        let mut store: TenantStore<4, 32> = TenantStore::new();
        with_tenant_scope(tenant, |tok| {
            let long_val = tok.tag(b"super-secret-long-payload".as_slice());
            store.insert(&tok, 9, &long_val).expect("insert long");
            let short_val = tok.tag(b"ok".as_slice());
            store.insert(&tok, 9, &short_val).expect("overwrite short");
            let fetched = store.fetch(&tok, 9).expect("fetch short");
            assert_eq!(*fetched.read(&tok), b"ok");
        });
        assert_eq!(store.slots.first().and_then(|s| s.data.get(2..)), Some([0u8; 30].as_slice()));
    }
}
