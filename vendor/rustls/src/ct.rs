//! Constant-time byte comparison and volatile secret zeroization helpers.
//!
//! Replaces the external `subtle` and `zeroize` crates inside vendored `rustls`.

use alloc::vec::Vec;
use core::hint::black_box;
use core::ops::{Deref, DerefMut};
use core::ptr;
use core::sync::atomic::{Ordering, compiler_fence};

/// Best-effort constant-time equality comparison over two byte slices.
///
/// Returns `false` immediately if lengths differ (lengths of MACs/verify-data/ECH
/// confirmations are public protocol constants). Otherwise XOR-accumulates every
/// byte behind [`black_box`] to discourage the compiler from introducing a
/// data-dependent early exit (best-effort optimization barrier, matching `blaze-pqc`).
#[inline]
pub(crate) fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= black_box(x ^ y);
    }
    black_box(diff) == 0
}

/// Overwrite `len` contiguous bytes starting at `ptr` with zeros via volatile writes
/// so dead-store elimination cannot elide secret scrubbing before deallocation.
///
/// # Safety
/// `ptr` must be valid for writes of `len` contiguous bytes for the duration of this call.
#[inline]
#[allow(unsafe_code)]
unsafe fn zeroize_raw(ptr: *mut u8, len: usize) {
    for i in 0..len {
        // SAFETY: Caller guarantees `ptr` is valid for writes of `len` contiguous bytes,
        // so `ptr.add(i)` is in-bounds and properly aligned for `u8` (alignment 1).
        unsafe {
            ptr::write_volatile(ptr.add(i), 0u8);
        }
    }
    compiler_fence(Ordering::SeqCst);
}

/// Scrub secret bytes in place so they do not linger in memory after drop.
pub(crate) trait Zeroize {
    /// Overwrite the secret contents with zero bytes using volatile stores.
    fn zeroize(&mut self);
}

impl Zeroize for [u8] {
    #[inline]
    #[allow(unsafe_code)]
    fn zeroize(&mut self) {
        // SAFETY: `self` is a valid, exclusively-borrowed mutable slice of `self.len()` bytes.
        unsafe {
            zeroize_raw(self.as_mut_ptr(), self.len());
        }
    }
}

impl<const N: usize> Zeroize for [u8; N] {
    #[inline]
    fn zeroize(&mut self) {
        self.as_mut_slice().zeroize();
    }
}

impl Zeroize for Vec<u8> {
    #[inline]
    #[allow(unsafe_code)]
    fn zeroize(&mut self) {
        // SAFETY: `Vec<u8>` exclusively owns `self.capacity()` contiguous writable bytes
        // starting at `self.as_mut_ptr()` (even when `capacity() == 0`, `zeroize_raw` does
        // zero iterations). Writing initialized zero bytes to spare capacity is sound for `u8`.
        unsafe {
            zeroize_raw(self.as_mut_ptr(), self.capacity());
        }
        self.clear();
    }
}

/// Wrapper that automatically calls [`Zeroize::zeroize`] on drop.
#[derive(Clone)]
pub(crate) struct Zeroizing<Z: Zeroize>(Z);

impl<Z: Zeroize> Zeroizing<Z> {
    #[inline]
    pub(crate) fn new(value: Z) -> Self {
        Self(value)
    }
}

impl<Z: Zeroize> Deref for Zeroizing<Z> {
    type Target = Z;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<Z: Zeroize> DerefMut for Zeroizing<Z> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<Z: Zeroize> Drop for Zeroizing<Z> {
    #[inline]
    fn drop(&mut self) {
        self.0.zeroize();
    }
}
