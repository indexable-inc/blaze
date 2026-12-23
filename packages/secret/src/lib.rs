//! Compiler-enforced constant-time secrets and guaranteed volatile zeroize-on-drop.
//!
//! [`Secret<T>`] and [`SecretBytes<N>`] intentionally do **not** implement `Display`,
//! `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Clone`, `Copy`, or `Hash`:
//! - Only [`SecretBytes<N>`] implements `Debug`, always printing `[REDACTED]`.
//! - Accidental short-circuiting comparison (`a == b`) is a compile error; callers must use
//!   [`Secret::ct_eq`] or [`ct_eq_bytes`].
//! - Accidental silent duplication (`secret.clone()`) is a compile error.
//! - Dropping a [`Secret<T>`] always runs `T`'s destructor and then overwrites the entire
//!   `size_of::<T>()` inline byte footprint using `core::ptr::write_volatile` followed by
//!   `core::sync::atomic::compiler_fence(Ordering::SeqCst)` so dead-store elimination cannot
//!   remove the wipe.

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]
#![expect(
    unsafe_code,
    reason = "volatile byte zeroization (`write_volatile` + `compiler_fence`) and volatile constant-time optimization barriers (`read_volatile`), each with an explicit SAFETY proof"
)]
#![blaze::sans_io]

use core::fmt;
use core::mem::{ManuallyDrop, size_of};
use core::ptr;
use core::sync::atomic::{Ordering, compiler_fence};

use blaze_own::pod::{Pod, as_bytes, as_bytes_mut};

// Keep both impls here. Only this crate can rule out a future Debug impl for Secret.
/// How a field is displayed by `reflect_fmt`. Ordinary values use `Debug`, including
/// [`SecretBytes`] whose own implementation is already redacted.
#[cfg(blaze)]
pub trait ReflectValue {
    /// Write the field value without its name or surrounding separators.
    fn fmt_value(&self, out: &mut dyn fmt::Write) -> fmt::Result;
}

#[cfg(blaze)]
impl<T: fmt::Debug + ?Sized> ReflectValue for T {
    fn fmt_value(&self, out: &mut dyn fmt::Write) -> fmt::Result {
        write!(out, "{self:?}")
    }
}

#[cfg(blaze)]
impl<T> ReflectValue for Secret<T> {
    fn fmt_value(&self, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("[REDACTED]")
    }
}

// ---------------------------------------------------------------------------
// Non-eliminable volatile zeroization
// ---------------------------------------------------------------------------

/// Overwrites `len` bytes starting at `ptr` with `0x00` via volatile writes and a
/// `SeqCst` compiler fence so dead-store elimination cannot drop the wipe.
///
/// # Safety
/// - `ptr` must be valid for writes of `len` contiguous bytes within a single allocated object.
/// - No other thread or reference may concurrently read or write `ptr..ptr.add(len)`.
#[inline(never)]
unsafe fn zeroize_raw_volatile(ptr: *mut u8, len: usize) {
    let mut i = 0usize;
    while i < len {
        // SAFETY: Caller guarantees `ptr` is valid and exclusively owned for `len` contiguous
        // bytes, and `i < len`, so `ptr.add(i)` stays in bounds of the allocation. `u8` has
        // alignment 1, so every byte offset is properly aligned for `write_volatile`.
        unsafe {
            ptr::write_volatile(ptr.add(i), 0u8);
        }
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
}

/// Wipes every byte of `buf` to `0x00` using volatile byte writes and a `SeqCst` compiler
/// fence so the optimizer cannot eliminate the zeroization even when `buf` is about to go
/// out of scope.
#[inline(never)]
pub fn zeroize_slice_volatile(buf: &mut [u8]) {
    // SAFETY: `buf` is a live `&mut [u8]`, so `buf.as_mut_ptr()` is valid and exclusively
    // writable for `buf.len()` contiguous bytes.
    unsafe {
        zeroize_raw_volatile(buf.as_mut_ptr(), buf.len());
    }
}

// ---------------------------------------------------------------------------
// Opaque constant-time optimization barriers & branchless primitives
// ---------------------------------------------------------------------------

/// Passes `value` through a volatile load barrier so downstream optimizers cannot infer
/// value ranges or convert branchless bitwise logic into secret-dependent branches.
#[inline(never)]
#[must_use]
pub fn ct_barrier_u8(value: u8) -> u8 {
    // SAFETY: `&value` is a valid, aligned, initialized stack binding of type `u8`.
    unsafe { ptr::read_volatile(&value) }
}

/// Passes `value` through a volatile load barrier so downstream optimizers cannot convert
/// branchless constant-time arithmetic into secret-dependent branches.
#[inline(never)]
#[must_use]
pub fn ct_barrier_u64(value: u64) -> u64 {
    // SAFETY: `&value` is a valid, aligned, initialized stack binding of type `u64`.
    unsafe { ptr::read_volatile(&value) }
}

/// Returns `u64::MAX` if `x == 0`, or `0` if `x != 0`, without secret-dependent branches.
#[inline]
#[must_use]
pub fn ct_is_zero_u64(x: u64) -> u64 {
    let x = ct_barrier_u64(x);
    // For any nonzero `x`, either `x` or `-x` has the top bit set; for `0`, both have bit 63 == 0.
    let nonzero = (x | x.wrapping_neg()) >> 63;
    nonzero.wrapping_sub(1)
}

/// Converts a boolean into a full-width constant-time selection mask (`u64::MAX` for `true`,
/// `0` for `false`).
#[inline]
#[must_use]
pub fn ct_mask_from_bool(choice: bool) -> u64 {
    let bit = ct_barrier_u64(u64::from(choice));
    0u64.wrapping_sub(bit)
}

/// Converts a boolean into a byte-wide constant-time selection mask (`0xFF` for `true`,
/// `0x00` for `false`).
#[inline]
#[must_use]
pub fn ct_mask_from_bool_u8(choice: bool) -> u8 {
    let bit = ct_barrier_u8(u8::from(choice));
    0u8.wrapping_sub(bit)
}

/// Returns `u64::MAX` if `a == b`, or `0` otherwise, without branching on secret values.
#[inline]
#[must_use]
pub fn ct_eq_u64_mask(a: u64, b: u64) -> u64 {
    ct_is_zero_u64(a ^ b)
}

/// Constant-time equality for two `u64` values.
#[inline]
#[must_use]
pub fn ct_eq_u64(a: u64, b: u64) -> bool {
    ct_eq_u64_mask(a, b) != 0
}

/// Constant-time byte-slice equality using branchless XOR accumulation and a volatile
/// optimization barrier.
///
/// Lengths are public. Visit every byte of both inputs, padding the shorter
/// with zeros and folding the length mismatch into the result separately.
#[inline(never)]
#[must_use]
pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut diff = u8::from(a.len() != b.len());
    let padded = short.iter().copied().chain(core::iter::repeat(0));
    for (&x, y) in long.iter().zip(padded) {
        diff |= core::hint::black_box(x ^ y);
    }
    let opaque = u16::from(ct_barrier_u8(diff));
    // `opaque == 0` => `0u16.wrapping_sub(1) == 0xFFFF` => `>> 8 == 0xFF` (nonzero).
    // `opaque in 1..=255` => `(opaque - 1) in 0..=254` => `>> 8 == 0`.
    (opaque.wrapping_sub(1) >> 8) != 0
}

/// Constant-time bitwise selection over `u64`: returns `(a & mask) | (b & !mask)`.
///
/// Pass `u64::MAX` to select `a` or `0` to select `b` (for example from [`ct_mask_from_bool`]
/// or [`ct_eq_u64_mask`]).
#[inline(never)]
#[must_use]
pub fn ct_select_u64(choice_mask: u64, a: u64, b: u64) -> u64 {
    let mask = ct_barrier_u64(choice_mask);
    (a & mask) | (b & !mask)
}

/// Constant-time bitwise selection over `u8`: returns `(a & mask) | (b & !mask)`.
///
/// Pass `0xFF` to select `a` or `0x00` to select `b`.
#[inline(never)]
#[must_use]
pub fn ct_select_u8(choice_mask: u8, a: u8, b: u8) -> u8 {
    let mask = ct_barrier_u8(choice_mask);
    (a & mask) | (b & !mask)
}

/// Constant-time bytewise selection into `out`: writes `(a[i] & mask) | (b[i] & !mask)` for
/// every index `i`.
///
/// Pass `0xFF` in `choice_mask` to select `a` and `0x00` to select `b`.
/// Returns `false` without panicking if `a`, `b`, and `out` do not have identical lengths.
#[inline(never)]
#[must_use]
pub fn ct_select_bytes(choice_mask: u8, a: &[u8], b: &[u8], out: &mut [u8]) -> bool {
    if a.len() != b.len() || a.len() != out.len() {
        return false;
    }
    let mask = ct_barrier_u8(choice_mask);
    let inv = !mask;
    for ((dst, &x), &y) in out.iter_mut().zip(a.iter()).zip(b.iter()) {
        *dst = (x & mask) | (y & inv);
    }
    true
}

/// Constant-time selection between two fixed-size byte arrays without branching or panicking.
///
/// Pass `0xFF` in `choice_mask` to select `a` and `0x00` to select `b`.
#[inline(never)]
#[must_use]
pub fn ct_select_array<const N: usize>(choice_mask: u8, a: &[u8; N], b: &[u8; N]) -> [u8; N] {
    let mut out = [0u8; N];
    let ok = ct_select_bytes(choice_mask, a, b, &mut out);
    debug_assert!(ok);
    out
}

// ---------------------------------------------------------------------------
// Traits: Zeroize & CtEq
// ---------------------------------------------------------------------------

/// Types whose backing storage can be overwritten in place via non-eliminable volatile zeroing.
pub trait Zeroize {
    /// Overwrites all secret bytes in `self` with `0x00` via volatile stores + `SeqCst` fence.
    fn zeroize(&mut self);
}

// Restrict the shared implementations to integers. Other Pod types (e.g.
// floats) need not have a unique byte representation for equal values.
trait SecretInteger: Pod + Default {}
impl SecretInteger for u8 {}
impl SecretInteger for u16 {}
impl SecretInteger for u32 {}
impl SecretInteger for u64 {}
impl SecretInteger for u128 {}
impl SecretInteger for usize {}
impl SecretInteger for i8 {}
impl SecretInteger for i16 {}
impl SecretInteger for i32 {}
impl SecretInteger for i64 {}
impl SecretInteger for i128 {}
impl SecretInteger for isize {}

impl<T: SecretInteger> Zeroize for T {
    #[inline(never)]
    fn zeroize(&mut self) {
        // SAFETY: The integer is aligned and exclusively borrowed. Its default is zero.
        unsafe { ptr::write_volatile(self, T::default()) }
        compiler_fence(Ordering::SeqCst);
    }
}

impl Zeroize for [u8] {
    #[inline]
    fn zeroize(&mut self) {
        zeroize_slice_volatile(self);
    }
}

impl<const N: usize> Zeroize for [u8; N] {
    #[inline]
    fn zeroize(&mut self) {
        zeroize_slice_volatile(self.as_mut_slice());
    }
}

impl<const N: usize> Zeroize for [u32; N] {
    #[inline]
    fn zeroize(&mut self) {
        zeroize_slice_volatile(as_bytes_mut(self));
    }
}

impl<const N: usize> Zeroize for [u64; N] {
    #[inline]
    fn zeroize(&mut self) {
        zeroize_slice_volatile(as_bytes_mut(self));
    }
}

/// Constant-time equality comparison for secret-bearing values.
pub trait CtEq {
    /// Returns `true` iff `self` and `other` hold equal contents, without secret-dependent
    /// branches or short-circuiting.
    #[must_use]
    fn ct_eq(&self, other: &Self) -> bool;
}

impl<T: SecretInteger> CtEq for T {
    #[inline]
    fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_bytes(as_bytes(self), as_bytes(other))
    }
}

impl CtEq for [u8] {
    #[inline]
    fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_bytes(self, other)
    }
}

impl<const N: usize> CtEq for [u8; N] {
    #[inline]
    fn ct_eq(&self, other: &Self) -> bool {
        ct_eq_bytes(self.as_slice(), other.as_slice())
    }
}

// ---------------------------------------------------------------------------
// Secret<T> and SecretBytes<N>
// ---------------------------------------------------------------------------

/// A compiler-enforced secret wrapper with guaranteed volatile zeroization on drop.
///
/// Intentionally does **not** implement `Debug`, `Display`, `PartialEq`, `Eq`, `PartialOrd`,
/// `Ord`, `Clone`, `Copy`, or `Hash` so logging, non-constant-time `==`, and silent copies
/// fail at compile time.
#[repr(transparent)]
pub struct Secret<T> {
    inner: ManuallyDrop<T>,
}

impl<T> Secret<T> {
    /// Wraps `value` in a [`Secret<T>`] that will be volatile-zeroized on drop.
    #[inline]
    pub const fn new(value: T) -> Self {
        Self { inner: ManuallyDrop::new(value) }
    }

    /// Explicitly scopes read-only access to the underlying secret value.
    #[inline]
    pub fn expose_with<R>(&self, f: impl FnOnce(&T) -> R) -> R {
        f(&self.inner)
    }

    /// Explicitly scopes mutable access to the underlying secret value (for example,
    /// populating key material directly into stack storage without creating an extra copy).
    #[inline]
    pub fn expose_mut_with<R>(&mut self, f: impl FnOnce(&mut T) -> R) -> R {
        f(&mut self.inner)
    }
}

impl<T: CtEq> Secret<T> {
    /// Compares two secrets for equality in constant time.
    #[inline]
    #[must_use]
    pub fn ct_eq(&self, other: &Self) -> bool {
        self.inner.ct_eq(&other.inner)
    }
}

impl<T: AsRef<[u8]>> Secret<T> {
    /// Compares the secret's byte representation against `other` in constant time.
    #[inline]
    #[must_use]
    pub fn ct_eq_slice(&self, other: &[u8]) -> bool {
        ct_eq_bytes(self.inner.as_ref(), other)
    }
}

impl<T: Zeroize> Secret<T> {
    /// Explicitly wipes the secret's storage immediately rather than waiting for `Drop`.
    #[inline]
    pub fn zeroize_now(&mut self) {
        self.inner.zeroize();
    }
}

impl<T> Drop for Secret<T> {
    #[inline(never)]
    fn drop(&mut self) {
        /// Drop guard ensuring the inline secret footprint is volatile-wiped even if `T::drop`
        /// panics and unwinds.
        struct WipeOnDrop {
            ptr: *mut u8,
            len: usize,
        }

        impl Drop for WipeOnDrop {
            fn drop(&mut self) {
                // SAFETY: `self.ptr..self.ptr + self.len` is the inline backing storage of
                // `Secret<T>`'s `ManuallyDrop<T>`, derived from the same raw pointer passed to
                // `ptr::drop_in_place` below so no intermediate `&mut` reborrow invalidates it
                // under Stacked/Tree Borrows.
                unsafe {
                    zeroize_raw_volatile(self.ptr, self.len);
                }
            }
        }

        let inner_ptr: *mut T = (&raw mut self.inner).cast::<T>();
        let _wipe: WipeOnDrop = WipeOnDrop {
            ptr: inner_ptr.cast::<u8>(),
            len: size_of::<T>(),
        };
        // SAFETY: `Secret::drop` runs at most once, `ManuallyDrop<T>` is `#[repr(transparent)]`,
        // and `self.inner` is never accessed as a `T` afterward. Dropping through `inner_ptr`
        // shares provenance with `_wipe.ptr` and preserves `T`'s drop invariants; `_wipe` runs
        // unconditionally afterward, even if `T::drop` panics and unwinds.
        unsafe {
            ptr::drop_in_place(inner_ptr);
        }
    }
}

/// Fixed-size stack-allocated secret byte array (`[u8; N]`) with constant-time equality,
/// constant-time selection, and guaranteed volatile zeroize-on-drop.
///
/// `Debug` always prints `[REDACTED]`. Intentionally omits `Display`, `PartialEq`, `Eq`,
/// `PartialOrd`, `Ord`, `Clone`, `Copy`, and `Hash`.
#[repr(transparent)]
pub struct SecretBytes<const N: usize> {
    inner: Secret<[u8; N]>,
}

impl<const N: usize> fmt::Debug for SecretBytes<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[REDACTED]")
    }
}

impl<const N: usize> SecretBytes<N> {
    /// Constructs a fixed-size stack secret from `bytes`.
    #[inline]
    pub const fn new(bytes: [u8; N]) -> Self {
        Self { inner: Secret::new(bytes) }
    }

    /// Constructs an all-zero `SecretBytes<N>` ready to be filled via [`Self::expose_mut_with`].
    #[inline]
    pub const fn zeroed() -> Self {
        Self::new([0u8; N])
    }

    /// Copies `slice` into a stack `SecretBytes<N>`, returning `None` if `slice.len() != N`.
    #[inline]
    #[must_use]
    pub fn from_slice(slice: &[u8]) -> Option<Self> {
        if slice.len() != N {
            return None;
        }
        let mut out = Self::zeroed();
        out.expose_mut_with(|buf| buf.copy_from_slice(slice));
        Some(out)
    }

    /// Fixed byte length `N`.
    #[inline]
    pub const fn len(&self) -> usize {
        N
    }

    /// Whether `N == 0`.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        N == 0
    }

    /// Borrows the secret bytes. The caller must wipe any copies it makes.
    #[inline]
    pub fn expose(&self) -> &[u8; N] {
        &self.inner.inner
    }

    /// Explicitly scopes read-only access to the underlying secret bytes.
    #[inline]
    pub fn expose_with<R>(&self, f: impl FnOnce(&[u8; N]) -> R) -> R {
        f(self.expose())
    }

    /// Explicitly scopes mutable access to the underlying secret bytes.
    #[inline]
    pub fn expose_mut_with<R>(&mut self, f: impl FnOnce(&mut [u8; N]) -> R) -> R {
        self.inner.expose_mut_with(f)
    }

    /// Compares two `SecretBytes<N>` values in constant time.
    #[inline]
    #[must_use]
    pub fn ct_eq(&self, other: &Self) -> bool {
        self.inner.ct_eq(&other.inner)
    }

    /// Compares the secret bytes against an arbitrary byte slice in constant time.
    #[inline]
    #[must_use]
    pub fn ct_eq_bytes(&self, other: &[u8]) -> bool {
        self.inner.ct_eq_slice(other)
    }

    /// Constant-time selection between two `SecretBytes<N>`: selects `a` when
    /// `choice_mask == 0xFF` and `b` when `choice_mask == 0x00`.
    #[inline]
    #[must_use]
    pub fn ct_select(choice_mask: u8, a: &Self, b: &Self) -> Self {
        let selected = a.expose_with(|ab| b.expose_with(|bb| ct_select_array(choice_mask, ab, bb)));
        Self::new(selected)
    }

    /// Immediately wipes the secret bytes in place via volatile zeroization.
    #[inline]
    pub fn zeroize_now(&mut self) {
        self.inner.zeroize_now();
    }
}

#[cfg(test)]
mod tests {
    use core::mem::MaybeUninit;
    use core::sync::atomic::{AtomicUsize, Ordering};

    use super::*;

    #[test]
    fn zero_padding_never_hides_length_mismatch() {
        let mut empty = SecretBytes::<0>::from_slice(&[]).expect("empty key");
        empty.zeroize_now();
        assert!(empty.is_empty());
        assert!(empty.ct_eq(&SecretBytes::zeroed()));
        assert!(!empty.ct_eq_bytes(&[0; 256]));

        let key = SecretBytes::new([0x80, 0]);
        for other in [&[0x80][..], &[0x80, 0, 0]] {
            assert!(!key.ct_eq_bytes(other));
            assert!(!other.ct_eq(key.expose()));
        }
    }

    #[test]
    fn signed_and_wide_secrets_compare_every_bit_and_wipe() {
        let mut signed = Secret::new(i128::MIN);
        assert!(!signed.ct_eq(&Secret::new(0)));
        assert!(!signed.ct_eq(&Secret::new(i128::MIN + 1)));
        signed.zeroize_now();
        assert!(signed.ct_eq(&Secret::new(0)));

        let mut words = Secret::new([u64::MAX; 3]);
        words.zeroize_now();
        words.expose_with(|key| assert_eq!(*key, [0; 3]));
    }

    #[test]
    fn ct_eq_bytes_handles_equal_diff_at_every_position_and_length_mismatch() {
        assert!(ct_eq_bytes(&[], &[]));
        assert!(!ct_eq_bytes(&[], &[0]));
        assert!(!ct_eq_bytes(&[1, 2], &[1, 2, 3]));

        let a = [0x11u8, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
        let mut b = a;
        assert!(ct_eq_bytes(&a, &b));

        for idx in 0..a.len() {
            for bit in 0..8u8 {
                b[idx] ^= 1u8 << bit;
                assert!(!ct_eq_bytes(&a, &b), "missed diff at byte {idx} bit {bit}");
                b[idx] ^= 1u8 << bit;
            }
        }
        assert!(ct_eq_bytes(&a, &b));
    }

    #[test]
    fn ct_select_u64_and_bytes_select_branchlessly() {
        let a = 0x0123_4567_89AB_CDEFu64;
        let b = 0xFEDC_BA98_7654_3210u64;
        assert_eq!(ct_select_u64(u64::MAX, a, b), a);
        assert_eq!(ct_select_u64(0, a, b), b);
        assert_eq!(ct_select_u64(ct_mask_from_bool(true), a, b), a);
        assert_eq!(ct_select_u64(ct_mask_from_bool(false), a, b), b);
        assert_eq!(ct_select_u64(0xFFFF_0000_FFFF_0000, a, b), 0x0123_BA98_89AB_3210);

        assert_eq!(ct_is_zero_u64(0), u64::MAX);
        assert_eq!(ct_is_zero_u64(1), 0);
        assert_eq!(ct_is_zero_u64(1u64 << 63), 0);
        assert_eq!(ct_is_zero_u64(u64::MAX), 0);
        assert!(ct_eq_u64(a, a));
        assert!(!ct_eq_u64(a, b));

        let lhs = [0xAAu8, 0xBB, 0xCC, 0xDD];
        let rhs = [0x11u8, 0x22, 0x33, 0x44];
        let mut out = [0u8; 4];
        assert!(ct_select_bytes(0xFF, &lhs, &rhs, &mut out));
        assert_eq!(out, lhs);
        assert!(ct_select_bytes(0x00, &lhs, &rhs, &mut out));
        assert_eq!(out, rhs);

        // Length mismatch returns false without panicking.
        let mut short = [0u8; 3];
        assert!(!ct_select_bytes(0xFF, &lhs, &rhs, &mut short));
    }

    #[test]
    fn secret_ct_eq_and_expose_with_work_for_arrays_and_scalars() {
        let key_a = Secret::new([0x42u8; 32]);
        let key_b = Secret::new([0x42u8; 32]);
        let mut diff_arr = [0x42u8; 32];
        diff_arr[31] ^= 1;
        let key_c = Secret::new(diff_arr);

        assert!(key_a.ct_eq(&key_b));
        assert!(!key_a.ct_eq(&key_c));
        assert!(key_a.ct_eq_slice(&[0x42u8; 32]));
        assert!(!key_a.ct_eq_slice(&[0x42u8; 31]));

        let first = key_a.expose_with(|bytes| bytes[0]);
        assert_eq!(first, 0x42);

        let s1 = Secret::new(0xCAFE_BABE_DEAD_BEEFu64);
        let s2 = Secret::new(0xCAFE_BABE_DEAD_BEEFu64);
        let s3 = Secret::new(0xCAFE_BABE_DEAD_BEEEu64);
        assert!(s1.ct_eq(&s2));
        assert!(!s1.ct_eq(&s3));
    }

    #[test]
    fn secret_bytes_stack_api_and_ct_select() {
        let a = SecretBytes::<16>::from_slice(&[0x5Au8; 16]).expect("exact length");
        assert!(SecretBytes::<16>::from_slice(&[0x5Au8; 15]).is_none());
        let b = SecretBytes::<16>::new([0xA5u8; 16]);
        assert!(!a.ct_eq(&b));

        let picked_a = SecretBytes::ct_select(ct_mask_from_bool_u8(true), &a, &b);
        let picked_b = SecretBytes::ct_select(ct_mask_from_bool_u8(false), &a, &b);
        assert!(picked_a.ct_eq(&a));
        assert!(picked_b.ct_eq(&b));
        assert!(picked_a.ct_eq_bytes(&[0x5Au8; 16]));

        let mut mutable = SecretBytes::<8>::new([0x77u8; 8]);
        mutable.zeroize_now();
        assert!(mutable.ct_eq_bytes(&[0x00u8; 8]));
    }

    #[test]
    fn drop_genuinely_wipes_underlying_stack_bytes_to_zero() {
        // 1. SecretBytes<64> stack storage wipe check.
        let mut slot = MaybeUninit::new(SecretBytes::<64>::new([0xA5u8; 64]));
        // SAFETY: `slot` is initialized and uniquely owned on this stack frame; `drop_in_place`
        // runs `Secret::drop` while `slot`'s stack bytes remain live, allowing volatile readback.
        unsafe {
            let value = slot.as_mut_ptr();
            let raw = value.cast::<u8>();
            // Verify secret bytes are genuinely present before drop.
            assert_eq!(ptr::read_volatile(raw), 0xA5);
            assert_eq!(ptr::read_volatile(raw.add(63)), 0xA5);

            ptr::drop_in_place(value);

            for i in 0..64 {
                assert_eq!(
                    ptr::read_volatile(raw.add(i)),
                    0x00,
                    "stack byte {i} was not zeroized on SecretBytes drop"
                );
            }
        }

        // 2. Secret<u64> stack storage wipe check.
        let mut scalar_slot = MaybeUninit::new(Secret::new(0xDEAD_BEEF_CAFE_BABEu64));
        // SAFETY: Same live-stack `MaybeUninit` contract as above.
        unsafe {
            let value = scalar_slot.as_mut_ptr();
            let raw = value.cast::<u8>();
            assert_ne!(ptr::read_volatile(raw), 0x00);

            ptr::drop_in_place(value);

            for i in 0..size_of::<u64>() {
                assert_eq!(
                    ptr::read_volatile(raw.add(i)),
                    0x00,
                    "scalar byte {i} was not zeroized on Secret<u64> drop"
                );
            }
        }
    }

    #[test]
    fn drop_runs_inner_destructor_then_wipes_struct_bytes() {
        struct TrackedSecret<'a> {
            key: [u8; 16],
            drops: &'a AtomicUsize,
        }
        impl Drop for TrackedSecret<'_> {
            fn drop(&mut self) {
                // Inner destructor must observe intact key bytes before Secret wipes them.
                assert_eq!(self.key, [0xCCu8; 16]);
                self.drops.fetch_add(1, Ordering::SeqCst);
            }
        }

        let drops = AtomicUsize::new(0);
        let mut slot = MaybeUninit::new(Secret::new(TrackedSecret {
            key: [0xCCu8; 16],
            drops: &drops,
        }));
        // SAFETY: `slot` is initialized and uniquely owned on this stack frame.
        unsafe {
            ptr::drop_in_place(slot.as_mut_ptr());
            assert_eq!(drops.load(Ordering::SeqCst), 1);

            let raw = slot.as_ptr().cast::<u8>();
            for i in 0..size_of::<TrackedSecret<'_>>() {
                assert_eq!(
                    ptr::read_volatile(raw.add(i)),
                    0x00,
                    "struct byte {i} was not zeroized after inner drop"
                );
            }
        }
    }

    #[test]
    fn drop_still_wipes_secret_bytes_when_inner_drop_panics() {
        struct PanickingSecret {
            key: [u8; 32],
        }
        impl Drop for PanickingSecret {
            fn drop(&mut self) {
                assert_eq!(self.key, [0xEEu8; 32]);
                panic!("simulated inner destructor panic");
            }
        }

        let mut slot: MaybeUninit<Secret<PanickingSecret>> =
            MaybeUninit::new(Secret::new(PanickingSecret { key: [0xEEu8; 32] }));
        let ptr_to_slot: *mut Secret<PanickingSecret> = slot.as_mut_ptr();
        let panicked: bool = std::panic::catch_unwind(core::panic::AssertUnwindSafe(move || {
            // SAFETY: `ptr_to_slot` points to initialized stack storage dropped once here.
            unsafe {
                ptr::drop_in_place(ptr_to_slot);
            }
        }))
        .is_err();
        assert!(panicked, "inner drop must panic");

        // SAFETY: `slot` remains live on this stack frame; verify every secret byte was zeroized
        // despite the inner `Drop` unwinding.
        unsafe {
            let raw: *const u8 = slot.as_ptr().cast::<u8>();
            for i in 0..size_of::<PanickingSecret>() {
                assert_eq!(
                    ptr::read_volatile(raw.add(i)),
                    0x00,
                    "secret byte {i} was not zeroized when inner drop panicked"
                );
            }
        }
    }
}
