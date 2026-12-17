//! Safe plain-old-data (`Pod`), zero-initialization (`Zeroable`), checked bit-pattern decoding
//! (`CheckedBitPattern`), and transparent wrapper conversions (`TransparentWrapper`) — `#![no_std]`,
//! zero third-party dependencies, and zero `core::mem::transmute`.
//!
//! This module is Blaze's canonical replacement for raw `core::mem::transmute` /
//! `core::mem::transmute_copy` / `core::mem::zeroed` across `blaze-own`, `blaze-core`, and `bstd`:
//!
//! | need | use | replaces |
//! |---|---|---|
//! | zero-initialized value / slice / `Vec` | [`zeroed`], [`write_zeroes`], [`fill_zeroes`], [`zeroed_vec_in`] | `unsafe { core::mem::zeroed() }` |
//! | value bit-cast (compile-time size check) | [`cast`], [`must_cast`], [`try_cast`] | `unsafe { core::mem::transmute(x) }` |
//! | reference bit-cast (alignment + size checked) | [`cast_ref`], [`try_cast_ref`], [`cast_mut`], [`try_cast_mut`] | `unsafe { &*(p as *const U) }` |
//! | view value or slice as raw bytes | [`bytes_of`], [`bytes_of_mut`], [`bytes_of_slice`], [`bytes_of_slice_mut`] | `unsafe { slice::from_raw_parts(p.cast(), size_of::<T>()) }` |
//! | decode value or slice from raw bytes | [`from_bytes`], [`try_from_bytes`], [`pod_read_unaligned`], [`try_pod_read_unaligned`] | `unsafe { ptr::read_unaligned(...) }` / `transmute` |
//! | slice element reinterpretation | [`cast_slice`], [`try_cast_slice`], [`cast_slice_mut`], [`try_cast_slice_mut`] | `unsafe { slice::from_raw_parts(...) }` |
//! | fallible decode for types with niches (`bool`, `char`, `NonZero*`, enums) | [`CheckedBitPattern`], [`try_checked_from_bytes`], [`try_checked_read_unaligned`], [`try_checked_cast`] | `unsafe { core::mem::transmute(...) }` |
//! | zero-cost `#[repr(transparent)]` newtype peeling/wrapping | [`TransparentWrapper`] | `unsafe { core::mem::transmute(...) }` |
//!
//! # Soundness & Miri
//!
//! Every `unsafe` operation inside this module upholds strict Rust aliasing, provenance, alignment,
//! and initialization invariants (no `core::mem::transmute` or `core::mem::transmute_copy` is used
//! anywhere). All size-sensitive value casts enforce `size_of::<A>() == size_of::<B>()` at compile
//! time via `const { assert!(...) }` where applicable.

use core::alloc::Allocator;
use core::fmt;
use core::marker::PhantomData;
use core::mem::{MaybeUninit, align_of, size_of};
use core::num::{
    NonZeroI8, NonZeroI16, NonZeroI32, NonZeroI64, NonZeroI128, NonZeroIsize, NonZeroU8, NonZeroU16,
    NonZeroU32, NonZeroU64, NonZeroU128, NonZeroUsize, Wrapping,
};
use core::ptr;
use core::slice;

use crate::{AllocFailure, Vec};

/// Why a fallible `pod` conversion was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CastError {
    /// Input and output types have different sizes (or byte slice length != `size_of::<T>()`).
    SizeMismatch,
    /// Input reference alignment is strictly less than output type alignment and the pointer is
    /// not aligned for the target type.
    TargetAlignmentGreaterAndInputNotAligned,
    /// Output slice element size does not evenly divide the input slice byte length.
    OutputSliceWouldHaveSlop,
    /// Input slice is not aligned to the output element type.
    AlignmentMismatch,
    /// Raw bits do not represent a valid value of the target [`CheckedBitPattern`] type.
    InvalidBitPattern,
}

impl fmt::Display for CastError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CastError::SizeMismatch => f.write_str("pod cast refused: size mismatch"),
            CastError::TargetAlignmentGreaterAndInputNotAligned => {
                f.write_str("pod cast refused: pointer is not aligned for the target type")
            }
            CastError::OutputSliceWouldHaveSlop => {
                f.write_str("pod slice cast refused: byte length is not a multiple of target element size")
            }
            CastError::AlignmentMismatch => f.write_str("pod slice cast refused: alignment mismatch"),
            CastError::InvalidBitPattern => {
                f.write_str("pod checked cast refused: bit pattern is invalid for target type")
            }
        }
    }
}

impl core::error::Error for CastError {}

/// Canonical error type returned by fallible `bstd::pod` casts (`from_bytes`, `from_bytes_mut`,
/// `cast_slice`, `cast_slice_mut`).
pub type PodCastError = CastError;

// -------------------------------------------------------------------------------------------------
// Core Marker Traits
// -------------------------------------------------------------------------------------------------

/// Types for which an all-zero byte pattern is a valid, properly initialized value.
///
/// # Safety
///
/// Implementing this trait guarantees that `MaybeUninit::<Self>::zeroed().assume_init()` produces
/// a valid value of `Self` with no undefined behavior (no non-null references, no `NonZero*`
/// fields, no enums without a `0` discriminant, etc.).
pub unsafe trait Zeroable: Sized {}

/// Types whose entire in-memory byte representation (`size_of::<Self>()` bytes) contains no
/// uninitialized bytes (such as struct padding) and no interior mutability (`UnsafeCell`).
///
/// # Safety
///
/// Implementing this trait guarantees:
/// - `Self` has no padding bytes (every byte in `0..size_of::<Self>()` is always initialized),
/// - `Self` contains no `UnsafeCell` (so reading bytes through `&Self` cannot data-race),
/// - `Self` contains no references or raw pointers whose provenance would be stripped or
///   misinterpreted when viewed as plain bytes (matching `blaze_ty::pod_ty::check_no_padding_layout`),
/// - `Self: Copy + 'static` (no drop glue, no non-`'static` lifetimes).
pub unsafe trait NoUninit: Sized + Copy + 'static {}

/// Types for which **any** initialized byte pattern of length `size_of::<Self>()` is a valid
/// value of `Self`.
///
/// # Safety
///
/// Implementing this trait guarantees:
/// - Every bit pattern of `size_of::<Self>()` initialized bytes is a valid instance of `Self`,
/// - `Self` contains no `UnsafeCell` and no references/pointers with validity invariants,
/// - `Self: Zeroable + Copy + 'static`.
pub unsafe trait AnyBitPattern: Zeroable + Copy + 'static {}

/// Plain-Old-Data types: both [`NoUninit`] (no padding, safe to read as bytes) and
/// [`AnyBitPattern`] (any byte pattern is valid, safe to write arbitrary bytes into).
///
/// # Safety
///
/// Implementing this trait guarantees all invariants of [`Zeroable`], [`NoUninit`], and
/// [`AnyBitPattern`]. In particular, any `&Self` / `&mut Self` may be safely reinterpreted as
/// `&[u8]` / `&mut [u8]` and vice versa (subject to size and alignment).
pub unsafe trait Pod: Zeroable + NoUninit + AnyBitPattern {}

/// Types that may have invalid bit patterns (such as `bool`, `char`, `NonZero*`, or `#[repr(u8)]`
/// enums), but can validate raw bits before constructing a value safely.
///
/// # Safety
///
/// Implementing this trait guarantees:
/// - `size_of::<Self>() == size_of::<Self::Bits>()` and `align_of::<Self>() == align_of::<Self::Bits>()`,
/// - Whenever `Self::is_valid_bit_pattern(&bits)` returns `true`, reinterpreting `bits` as `Self`
///   produces a completely valid value of `Self` with no UB.
pub unsafe trait CheckedBitPattern: Copy + 'static {
    /// Underlying [`AnyBitPattern`] representation with identical size and alignment.
    type Bits: AnyBitPattern;

    /// Returns `true` iff `bits` encodes a valid value of `Self`.
    fn is_valid_bit_pattern(bits: &Self::Bits) -> bool;
}

/// Alias for [`CheckedBitPattern`]: types with compiler- or runtime-checked bit validity.
pub use CheckedBitPattern as BitValid;

#[inline(always)]
const fn assert_transparent_layout<A, B>() {
    assert!(size_of::<A>() == size_of::<B>(), "TransparentWrapper size mismatch");
    assert!(align_of::<A>() == align_of::<B>(), "TransparentWrapper align mismatch");
}

/// Marker for `#[repr(transparent)]` wrappers around `Inner`, enabling zero-cost safe wrapping
/// and peeling of values, references, and slices without `transmute`.
///
/// # Safety
///
/// `Self` must be `#[repr(transparent)]` over `Inner` (identical ABI, size, and alignment), and
/// must impose no additional safety invariants beyond those of `Inner`.
pub unsafe trait TransparentWrapper<Inner: ?Sized> {
    #[inline]
    fn wrap(s: Inner) -> Self
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        let s = MaybeUninit::new(s);
        // SAFETY: `Self` is `#[repr(transparent)]` over `Inner` with identical size & alignment,
        // and `MaybeUninit` prevents `s` from being dropped after moving ownership into `Self`.
        unsafe { ptr::read(s.as_ptr().cast::<Self>()) }
    }

    #[inline]
    fn peel(self) -> Inner
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        let me = MaybeUninit::new(self);
        // SAFETY: `Self` is `#[repr(transparent)]` over `Inner`; `MaybeUninit` prevents double-drop.
        unsafe { ptr::read(me.as_ptr().cast::<Inner>()) }
    }

    #[inline]
    fn wrap_ref(s: &Inner) -> &Self
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: the transparent wrapper preserves layout and validity for the same borrow.
        unsafe { &*(s as *const Inner).cast::<Self>() }
    }

    #[inline]
    fn peel_ref(&self) -> &Inner
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: the transparent wrapper preserves layout and validity for the same borrow.
        unsafe { &*(self as *const Self).cast::<Inner>() }
    }

    #[inline]
    fn wrap_mut(s: &mut Inner) -> &mut Self
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: identical layout and validity in both directions preserve the exclusive borrow.
        unsafe { &mut *(s as *mut Inner).cast::<Self>() }
    }

    #[inline]
    fn peel_mut(&mut self) -> &mut Inner
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: identical layout and validity in both directions preserve the exclusive borrow.
        unsafe { &mut *(self as *mut Self).cast::<Inner>() }
    }

    #[inline]
    fn wrap_slice(s: &[Inner]) -> &[Self]
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: `Self` is `#[repr(transparent)]` over `Inner`, so `[Inner]` and `[Self]` have
        // identical stride, size, alignment, and validity for all `s.len()` elements.
        unsafe { slice::from_raw_parts(s.as_ptr().cast::<Self>(), s.len()) }
    }

    #[inline]
    fn peel_slice(s: &[Self]) -> &[Inner]
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: `Self` is `#[repr(transparent)]` over `Inner`.
        unsafe { slice::from_raw_parts(s.as_ptr().cast::<Inner>(), s.len()) }
    }

    #[inline]
    fn wrap_slice_mut(s: &mut [Inner]) -> &mut [Self]
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: `Self` is `#[repr(transparent)]` over `Inner`.
        unsafe { slice::from_raw_parts_mut(s.as_mut_ptr().cast::<Self>(), s.len()) }
    }

    #[inline]
    fn peel_slice_mut(s: &mut [Self]) -> &mut [Inner]
    where
        Self: Sized,
        Inner: Sized,
    {
        const { assert_transparent_layout::<Self, Inner>() };
        // SAFETY: `Self` is `#[repr(transparent)]` over `Inner`.
        unsafe { slice::from_raw_parts_mut(s.as_mut_ptr().cast::<Inner>(), s.len()) }
    }
}

// -------------------------------------------------------------------------------------------------
// Audited Minimal Core Unsafe Helpers
// -------------------------------------------------------------------------------------------------

/// Audited core helper: produces an all-zero initialized value of `T: Zeroable`.
#[inline]
fn pod_zeroed<T: Zeroable>() -> T {
    // SAFETY: `T: Zeroable` guarantees the all-zero bit pattern is a valid value of `T`.
    unsafe { MaybeUninit::<T>::zeroed().assume_init() }
}

/// Audited core helper: views `&[T]` (`T: NoUninit`) as a contiguous byte slice `&[u8]`.
#[inline]
fn pod_as_bytes<T: NoUninit>(s: &[T]) -> &[u8] {
    let byte_len = core::mem::size_of_val(s);
    // SAFETY: `s` holds `s.len()` initialized `NoUninit` elements totaling `byte_len` bytes with
    // no padding or interior mutability; `u8` has alignment 1.
    unsafe { slice::from_raw_parts(s.as_ptr().cast::<u8>(), byte_len) }
}

/// Audited core helper: views `&mut [T]` (`T: Pod`) as a contiguous mutable byte slice `&mut [u8]`.
#[inline]
fn pod_as_bytes_mut<T: Pod>(s: &mut [T]) -> &mut [u8] {
    let byte_len = core::mem::size_of_val(s);
    // SAFETY: `s` holds `s.len()` initialized `Pod` elements totaling `byte_len` bytes; any byte
    // writes leave valid initialized `Pod` elements.
    unsafe { slice::from_raw_parts_mut(s.as_mut_ptr().cast::<u8>(), byte_len) }
}

/// Audited core helper: borrows `bytes` as `&T` (`T: AnyBitPattern`) after size & alignment checks.
#[inline]
fn pod_from_bytes<T: AnyBitPattern>(bytes: &[u8]) -> Result<&T, CastError> {
    if bytes.len() != size_of::<T>() {
        return Err(CastError::SizeMismatch);
    }
    let ptr = bytes.as_ptr().cast::<T>();
    if (ptr as usize) % align_of::<T>() != 0 {
        return Err(CastError::TargetAlignmentGreaterAndInputNotAligned);
    }
    // SAFETY: `bytes.len() == size_of::<T>()`, `ptr` is aligned for `T`, and `T: AnyBitPattern`.
    Ok(unsafe { &*ptr })
}

/// Audited core helper: mutably borrows `bytes` as `&mut T` (`T: Pod`) after size & alignment checks.
#[inline]
fn pod_from_bytes_mut<T: Pod>(bytes: &mut [u8]) -> Result<&mut T, CastError> {
    if bytes.len() != size_of::<T>() {
        return Err(CastError::SizeMismatch);
    }
    let ptr = bytes.as_mut_ptr().cast::<T>();
    if (ptr as usize) % align_of::<T>() != 0 {
        return Err(CastError::TargetAlignmentGreaterAndInputNotAligned);
    }
    // SAFETY: `bytes.len() == size_of::<T>()`, `ptr` is aligned for `T`, and `T: Pod`.
    Ok(unsafe { &mut *ptr })
}

/// Audited core helper: reads `T: AnyBitPattern` by value from unaligned `bytes`.
#[inline]
fn pod_read_unaligned_bytes<T: AnyBitPattern>(bytes: &[u8]) -> Result<T, CastError> {
    if bytes.len() != size_of::<T>() {
        return Err(CastError::SizeMismatch);
    }
    // SAFETY: `bytes` holds `size_of::<T>()` initialized bytes and `T: AnyBitPattern`;
    // `read_unaligned` handles arbitrary pointer alignment safely.
    Ok(unsafe { ptr::read_unaligned(bytes.as_ptr().cast::<T>()) })
}

/// Audited core helper: reinterprets `&[A]` as `&[B]` after ZST, divisibility, and alignment checks.
#[inline]
fn pod_cast_slice<A: NoUninit, B: AnyBitPattern>(a: &[A]) -> Result<&[B], CastError> {
    let (ptr, new_len) = if size_of::<A>() == 0 || size_of::<B>() == 0 {
        if size_of::<A>() != size_of::<B>() {
            return Err(CastError::SizeMismatch);
        }
        (ptr::NonNull::<B>::dangling().as_ptr().cast_const(), a.len())
    } else {
        let byte_len = core::mem::size_of_val(a);
        if byte_len % size_of::<B>() != 0 {
            return Err(CastError::OutputSliceWouldHaveSlop);
        }
        let ptr = a.as_ptr().cast::<B>();
        if (ptr as usize) % align_of::<B>() != 0 {
            return Err(CastError::AlignmentMismatch);
        }
        (ptr, byte_len / size_of::<B>())
    };
    // SAFETY: Either both `A` and `B` are zero-sized `Copy` types (dangling aligned ptr of `a.len()`),
    // or `ptr` is aligned for `B`, `new_len * size_of::<B>() == size_of_val(a)`, `A: NoUninit`,
    // and `B: AnyBitPattern`.
    Ok(unsafe { slice::from_raw_parts(ptr, new_len) })
}

/// Audited core helper: reinterprets `&mut [A]` as `&mut [B]` after ZST, divisibility, and alignment checks.
#[inline]
fn pod_cast_slice_mut<A: Pod, B: Pod>(a: &mut [A]) -> Result<&mut [B], CastError> {
    let (ptr, new_len) = if size_of::<A>() == 0 || size_of::<B>() == 0 {
        if size_of::<A>() != size_of::<B>() {
            return Err(CastError::SizeMismatch);
        }
        (ptr::NonNull::<B>::dangling().as_ptr(), a.len())
    } else {
        let byte_len = core::mem::size_of_val(a);
        if byte_len % size_of::<B>() != 0 {
            return Err(CastError::OutputSliceWouldHaveSlop);
        }
        let ptr = a.as_mut_ptr().cast::<B>();
        if (ptr as usize) % align_of::<B>() != 0 {
            return Err(CastError::AlignmentMismatch);
        }
        (ptr, byte_len / size_of::<B>())
    };
    // SAFETY: Either both `A` and `B` are zero-sized `Pod` types, or `ptr` is aligned for `B`,
    // `new_len * size_of::<B>() == size_of_val(a)`, and both `A` and `B` are `Pod`.
    Ok(unsafe { slice::from_raw_parts_mut(ptr, new_len) })
}

/// Audited core helper: validates `&T::Bits` and reinterprets it as `&T` for `T: CheckedBitPattern`.
#[inline]
fn pod_checked_ref<T: CheckedBitPattern>(bits: &T::Bits) -> Result<&T, CastError> {
    const {
        assert!(size_of::<T>() == size_of::<T::Bits>(), "CheckedBitPattern size mismatch");
        assert!(align_of::<T>() == align_of::<T::Bits>(), "CheckedBitPattern align mismatch");
    }
    if !T::is_valid_bit_pattern(bits) {
        return Err(CastError::InvalidBitPattern);
    }
    // SAFETY: `bits` has identical size and alignment to `T` and `T::is_valid_bit_pattern(bits)`
    // returned `true`.
    Ok(unsafe { &*(bits as *const T::Bits).cast::<T>() })
}

// -------------------------------------------------------------------------------------------------
// Safe Operations (Zero Direct `unsafe` — Delegated to Audited Core Helpers Above)
// -------------------------------------------------------------------------------------------------

/// Returns an all-zero value of `T`. Safe replacement for `unsafe { core::mem::zeroed() }`.
#[inline]
#[must_use]
pub fn zeroed<T: Zeroable>() -> T {
    pod_zeroed()
}

/// Initializes an uninitialized [`crate::out_ref::OutRef`] slot with all-zero bytes, consuming
/// the linear output reference and returning `&mut T` with zero `unsafe`.
#[inline]
pub fn zeroed_out<'a, T: Zeroable>(dst: crate::out_ref::OutRef<'a, T>) -> &'a mut T {
    dst.write(pod_zeroed())
}

/// Overwrites `dst` with all-zero bytes in place.
#[inline]
pub fn write_zeroes<T: Zeroable>(dst: &mut T) {
    *dst = pod_zeroed();
}

/// Overwrites every element of `dst` with zeroes in place.
#[inline]
pub fn fill_zeroed<T: Zeroable>(dst: &mut [T]) {
    if size_of::<T>() == 0 && !core::mem::needs_drop::<T>() {
        return;
    }
    for item in dst.iter_mut() {
        *item = pod_zeroed();
    }
}

/// Alias for [`fill_zeroed`]: overwrites every element of `dst` with zeroes in place.
#[inline]
pub fn fill_zeroes<T: Zeroable>(dst: &mut [T]) {
    fill_zeroed(dst);
}

/// Allocates a [`Vec<T, A>`] of `len` zeroed elements in `alloc`, returning [`AllocFailure`] on OOM.
#[inline]
pub fn try_zeroed_vec_in<T: Zeroable, A: Allocator>(len: usize, alloc: A) -> Result<Vec<T, A>, AllocFailure> {
    let mut v = Vec::try_with_capacity_in(len, alloc)?;
    for _ in 0..len {
        v.push(pod_zeroed());
    }
    Ok(v)
}

/// Allocates a [`Vec<T, A>`] of `len` zeroed elements in `alloc`.
#[inline]
#[must_use]
pub fn zeroed_vec_in<T: Zeroable, A: Allocator>(len: usize, alloc: A) -> Vec<T, A> {
    try_zeroed_vec_in(len, alloc).unwrap_or_else(|e| panic!("zeroed_vec_in failed: {e}"))
}

/// Compile-time-checked value bit-cast from `A` to `B` (fails to compile if `size_of::<A>() != size_of::<B>()`).
///
/// Safe replacement for `unsafe { core::mem::transmute::<A, B>(a) }`.
#[inline]
#[must_use]
pub fn cast<A: NoUninit, B: AnyBitPattern>(a: A) -> B {
    const {
        assert!(size_of::<A>() == size_of::<B>(), "pod::cast requires size_of::<A>() == size_of::<B>()");
    }
    try_cast(a).unwrap_or_else(|e| panic!("pod::cast failed: {e}"))
}

/// Alias for [`cast`] emphasizing the compile-time size proof.
#[inline]
#[must_use]
pub fn must_cast<A: NoUninit, B: AnyBitPattern>(a: A) -> B {
    cast(a)
}

/// Fallible value bit-cast from `A` to `B`, returning [`CastError::SizeMismatch`] if sizes differ.
#[inline]
pub fn try_cast<A: NoUninit, B: AnyBitPattern>(a: A) -> Result<B, CastError> {
    pod_read_unaligned_bytes(bytes_of(&a))
}

/// Fallible reference bit-cast `&A -> &B`, checking both size and pointer alignment.
#[inline]
pub fn try_cast_ref<A: NoUninit, B: AnyBitPattern>(a: &A) -> Result<&B, CastError> {
    pod_from_bytes(bytes_of(a))
}

/// Panicking reference bit-cast `&A -> &B`.
#[inline]
#[must_use]
pub fn cast_ref<A: NoUninit, B: AnyBitPattern>(a: &A) -> &B {
    match try_cast_ref(a) {
        Ok(b) => b,
        Err(e) => panic!("{e}"),
    }
}

/// Fallible mutable reference bit-cast `&mut A -> &mut B`, checking size and pointer alignment.
#[inline]
pub fn try_cast_mut<A: Pod, B: Pod>(a: &mut A) -> Result<&mut B, CastError> {
    pod_from_bytes_mut(bytes_of_mut(a))
}

/// Panicking mutable reference bit-cast `&mut A -> &mut B`.
#[inline]
#[must_use]
pub fn cast_mut<A: Pod, B: Pod>(a: &mut A) -> &mut B {
    match try_cast_mut(a) {
        Ok(b) => b,
        Err(e) => panic!("{e}"),
    }
}

/// Reinterprets `&T` as a byte slice `&[u8]` of length `size_of::<T>()` at 0 ns runtime cost.
#[inline]
#[must_use]
pub fn as_bytes<T: NoUninit>(val: &T) -> &[u8] {
    pod_as_bytes(slice::from_ref(val))
}

/// Reinterprets `&mut T` as a mutable byte slice `&mut [u8]` of length `size_of::<T>()` at 0 ns runtime cost.
#[inline]
#[must_use]
pub fn as_bytes_mut<T: Pod>(val: &mut T) -> &mut [u8] {
    pod_as_bytes_mut(slice::from_mut(val))
}

/// Reinterprets `&[T]` as a contiguous byte slice `&[u8]` at 0 ns runtime cost.
#[inline]
#[must_use]
pub fn as_bytes_slice<T: NoUninit>(s: &[T]) -> &[u8] {
    pod_as_bytes(s)
}

/// Reinterprets `&mut [T]` as a contiguous mutable byte slice `&mut [u8]` at 0 ns runtime cost.
#[inline]
#[must_use]
pub fn as_bytes_slice_mut<T: Pod>(s: &mut [T]) -> &mut [u8] {
    pod_as_bytes_mut(s)
}

/// Reinterprets `&T` as a byte slice `&[u8]` of length `size_of::<T>()`.
#[inline]
#[must_use]
pub fn bytes_of<T: NoUninit>(t: &T) -> &[u8] {
    as_bytes(t)
}

/// Reinterprets `&mut T` as a mutable byte slice `&mut [u8]` of length `size_of::<T>()`.
#[inline]
#[must_use]
pub fn bytes_of_mut<T: Pod>(t: &mut T) -> &mut [u8] {
    as_bytes_mut(t)
}

/// Reinterprets `&[T]` as a contiguous byte slice `&[u8]`.
#[inline]
#[must_use]
pub fn bytes_of_slice<T: NoUninit>(s: &[T]) -> &[u8] {
    as_bytes_slice(s)
}

/// Reinterprets `&mut [T]` as a contiguous mutable byte slice `&mut [u8]`.
#[inline]
#[must_use]
pub fn bytes_of_slice_mut<T: Pod>(s: &mut [T]) -> &mut [u8] {
    as_bytes_slice_mut(s)
}

/// Borrows `bytes` as `&T`, verifying exact length (`size_of::<T>()`) and pointer alignment.
#[inline]
pub fn from_bytes<T: AnyBitPattern>(bytes: &[u8]) -> Result<&T, PodCastError> {
    pod_from_bytes(bytes)
}

/// Alias for [`from_bytes`]: fallible borrow of `bytes` as `&T`.
#[inline]
pub fn try_from_bytes<T: AnyBitPattern>(bytes: &[u8]) -> Result<&T, PodCastError> {
    pod_from_bytes(bytes)
}

/// Panicking borrow of `bytes` as `&T`. Prefer [`from_bytes`] for fallible decoding.
#[inline]
#[must_use]
pub fn must_from_bytes<T: AnyBitPattern>(bytes: &[u8]) -> &T {
    match from_bytes(bytes) {
        Ok(v) => v,
        Err(e) => panic!("{e}"),
    }
}

/// Mutably borrows `bytes` as `&mut T`, verifying exact length (`size_of::<T>()`) and alignment.
#[inline]
pub fn from_bytes_mut<T: Pod>(bytes: &mut [u8]) -> Result<&mut T, PodCastError> {
    pod_from_bytes_mut(bytes)
}

/// Alias for [`from_bytes_mut`]: fallible mutable borrow of `bytes` as `&mut T`.
#[inline]
pub fn try_from_bytes_mut<T: Pod>(bytes: &mut [u8]) -> Result<&mut T, PodCastError> {
    pod_from_bytes_mut(bytes)
}

/// Panicking mutable borrow of `bytes` as `&mut T`. Prefer [`from_bytes_mut`].
#[inline]
#[must_use]
pub fn must_from_bytes_mut<T: Pod>(bytes: &mut [u8]) -> &mut T {
    match from_bytes_mut(bytes) {
        Ok(v) => v,
        Err(e) => panic!("{e}"),
    }
}

/// Reads a `T` by value from `bytes` regardless of alignment (requires `bytes.len() == size_of::<T>()`).
#[inline]
pub fn try_pod_read_unaligned<T: AnyBitPattern>(bytes: &[u8]) -> Result<T, PodCastError> {
    pod_read_unaligned_bytes(bytes)
}

/// Panicking unaligned read of `T` from `bytes`.
#[inline]
#[must_use]
pub fn pod_read_unaligned<T: AnyBitPattern>(bytes: &[u8]) -> T {
    match try_pod_read_unaligned(bytes) {
        Ok(v) => v,
        Err(e) => panic!("{e}"),
    }
}

/// Reinterprets `&[A]` as `&[B]`, checking element size divisibility and pointer alignment.
#[inline]
pub fn cast_slice<A: NoUninit, B: AnyBitPattern>(s: &[A]) -> Result<&[B], PodCastError> {
    pod_cast_slice(s)
}

/// Alias for [`cast_slice`]: fallible slice cast `&[A] -> &[B]`.
#[inline]
pub fn try_cast_slice<A: NoUninit, B: AnyBitPattern>(a: &[A]) -> Result<&[B], PodCastError> {
    pod_cast_slice(a)
}

/// Panicking slice cast `&[A] -> &[B]`. Prefer [`cast_slice`].
#[inline]
#[must_use]
pub fn must_cast_slice<A: NoUninit, B: AnyBitPattern>(a: &[A]) -> &[B] {
    match cast_slice(a) {
        Ok(s) => s,
        Err(e) => panic!("{e}"),
    }
}

/// Reinterprets `&mut [A]` as `&mut [B]`, checking element size divisibility and pointer alignment.
#[inline]
pub fn cast_slice_mut<A: Pod, B: Pod>(s: &mut [A]) -> Result<&mut [B], PodCastError> {
    pod_cast_slice_mut(s)
}

/// Alias for [`cast_slice_mut`]: fallible mutable slice cast `&mut [A] -> &mut [B]`.
#[inline]
pub fn try_cast_slice_mut<A: Pod, B: Pod>(a: &mut [A]) -> Result<&mut [B], PodCastError> {
    pod_cast_slice_mut(a)
}

/// Panicking mutable slice cast `&mut [A] -> &mut [B]`. Prefer [`cast_slice_mut`].
#[inline]
#[must_use]
pub fn must_cast_slice_mut<A: Pod, B: Pod>(a: &mut [A]) -> &mut [B] {
    match cast_slice_mut(a) {
        Ok(s) => s,
        Err(e) => panic!("{e}"),
    }
}

/// Validates and borrows `bytes` as `&T` for a [`CheckedBitPattern`] type `T`.
#[inline]
pub fn try_checked_from_bytes<T: CheckedBitPattern>(bytes: &[u8]) -> Result<&T, CastError> {
    let bits: &T::Bits = try_from_bytes(bytes)?;
    pod_checked_ref(bits)
}

/// Validates and reads `T` by value from unaligned `bytes` for a [`CheckedBitPattern`] type `T`.
#[inline]
pub fn try_checked_read_unaligned<T: CheckedBitPattern>(bytes: &[u8]) -> Result<T, CastError> {
    let bits: T::Bits = try_pod_read_unaligned(bytes)?;
    Ok(*pod_checked_ref(&bits)?)
}

/// Validates and bit-casts `a: A` to `B: CheckedBitPattern` (e.g. `u8 -> bool`, `u32 -> char`, `u32 -> NonZeroU32`).
#[inline]
pub fn try_checked_cast<A: NoUninit, B: CheckedBitPattern>(a: A) -> Result<B, CastError> {
    try_checked_read_unaligned(bytes_of(&a))
}

/// Panicking checked bit-cast `A -> B: CheckedBitPattern`.
#[inline]
#[must_use]
pub fn checked_cast<A: NoUninit, B: CheckedBitPattern>(a: A) -> B {
    match try_checked_cast(a) {
        Ok(v) => v,
        Err(e) => panic!("{e}"),
    }
}

// -------------------------------------------------------------------------------------------------
// Built-in Implementations
// -------------------------------------------------------------------------------------------------

macro_rules! impl_primitive_pod {
    ($($t:ty),* $(,)?) => {
        $(
            // SAFETY: zero encodes numeric zero or the sole unit value.
            unsafe impl Zeroable for $t {}
            // SAFETY: these primitives have no padding or interior mutability.
            unsafe impl NoUninit for $t {}
            // SAFETY: every representation is valid, including all floating-point NaNs.
            unsafe impl AnyBitPattern for $t {}
            // SAFETY: each primitive permits both reading and replacing all its bytes.
            unsafe impl Pod for $t {}
        )*
    };
}

impl_primitive_pod!((), u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, f32, f64);

// SAFETY: zeroing the array gives each element a valid zero representation.
unsafe impl<T: Zeroable, const N: usize> Zeroable for [T; N] {}
// SAFETY: arrays add no padding or interior mutability to their elements.
unsafe impl<T: NoUninit, const N: usize> NoUninit for [T; N] {}
// SAFETY: every pattern splits into N valid element representations.
unsafe impl<T: AnyBitPattern, const N: usize> AnyBitPattern for [T; N] {}
// SAFETY: the array consists solely of contiguous, independently writable Pod elements.
unsafe impl<T: Pod, const N: usize> Pod for [T; N] {}

// SAFETY: `Wrapping<T>` is `#[repr(transparent)]` over `T`.
unsafe impl<T: Zeroable> Zeroable for Wrapping<T> {}
// SAFETY: the transparent wrapper adds no padding or interior mutability.
unsafe impl<T: NoUninit> NoUninit for Wrapping<T> {}
// SAFETY: Wrapping accepts every representation accepted by T.
unsafe impl<T: AnyBitPattern> AnyBitPattern for Wrapping<T> {}
// SAFETY: reading and replacing the wrapper bytes is equivalent to doing so for T.
unsafe impl<T: Pod> Pod for Wrapping<T> {}
// SAFETY: Wrapping is repr(transparent) and adds no validity constraints to T.
unsafe impl<T> TransparentWrapper<T> for Wrapping<T> {}

// SAFETY: `MaybeUninit<T>` has no validity invariant on its bytes, so all-zeroes is always valid.
unsafe impl<T> Zeroable for MaybeUninit<T> {}

// SAFETY: `PhantomData<T>` is zero-sized (0 bytes).
unsafe impl<T: ?Sized> Zeroable for PhantomData<T> {}
// SAFETY: the marker stores neither bytes nor an instance of T.
unsafe impl<T: ?Sized + 'static> NoUninit for PhantomData<T> {}
// SAFETY: the only possible representation is the empty byte sequence, which is valid.
unsafe impl<T: ?Sized + 'static> AnyBitPattern for PhantomData<T> {}
// SAFETY: reading or writing the empty representation cannot access a T.
unsafe impl<T: ?Sized + 'static> Pod for PhantomData<T> {}

// SAFETY: a null raw pointer (`0`) is always a valid raw pointer value.
unsafe impl<T> Zeroable for *const T {}
// SAFETY: a thin mutable raw pointer also permits the all-zero null value.
unsafe impl<T> Zeroable for *mut T {}

// SAFETY: zero encodes false.
unsafe impl Zeroable for bool {}
// SAFETY: a bool occupies one initialized byte with no padding or interior mutability.
unsafe impl NoUninit for bool {}
// SAFETY: bool has the layout of u8 and the check accepts exactly 0 and 1.
unsafe impl CheckedBitPattern for bool {
    type Bits = u8;
    #[inline]
    fn is_valid_bit_pattern(bits: &u8) -> bool {
        *bits <= 1
    }
}

// SAFETY: `char` is 4 bytes with no padding; valid bit patterns are Unicode scalar values.
unsafe impl NoUninit for char {}
// SAFETY: char has the layout of u32 and from_u32 accepts only Unicode scalar values.
unsafe impl CheckedBitPattern for char {
    type Bits = u32;
    #[inline]
    fn is_valid_bit_pattern(bits: &u32) -> bool {
        core::char::from_u32(*bits).is_some()
    }
}

macro_rules! impl_nonzero_checked {
    ($($nz:ty => $raw:ty),* $(,)?) => {
        $(
            // SAFETY: the nonzero type has the same fully initialized bytes as its integer.
            unsafe impl NoUninit for $nz {}
            // SAFETY: Option uses the reserved zero representation for None.
            unsafe impl Zeroable for Option<$nz> {}
            // SAFETY: the layout matches the integer and the check excludes its only invalid value.
            unsafe impl CheckedBitPattern for $nz {
                type Bits = $raw;
                #[inline]
                fn is_valid_bit_pattern(bits: &$raw) -> bool {
                    *bits != 0
                }
            }
        )*
    };
}

impl_nonzero_checked!(
    NonZeroU8 => u8,
    NonZeroU16 => u16,
    NonZeroU32 => u32,
    NonZeroU64 => u64,
    NonZeroU128 => u128,
    NonZeroUsize => usize,
    NonZeroI8 => i8,
    NonZeroI16 => i16,
    NonZeroI32 => i32,
    NonZeroI64 => i64,
    NonZeroI128 => i128,
    NonZeroIsize => isize,
);

// -------------------------------------------------------------------------------------------------
// Compile-Time-Checked Declarative Macros for Structs
// -------------------------------------------------------------------------------------------------

/// Infer the field type without an expected type at the call site. The separate
/// assignment checks it invariantly, so even a lifetime change is rejected.
#[doc(hidden)]
pub const fn field_witness<T>(_: &T) -> core::marker::PhantomData<fn(T) -> T> {
    core::marker::PhantomData
}

/// Implements [`Zeroable`] for a struct while verifying at compile time that every field is
/// listed exhaustively, matches its declared type, and implements [`Zeroable`].
///
/// A shared reference to the field could dereference to `&u8`, but the witness
/// records the field's actual type `&'static u8`, which cannot be zeroed.
///
/// ```compile_fail
/// struct Ref { byte: &'static u8 }
/// blaze_own::impl_zeroable!(Ref { byte: u8 });
/// ```
#[macro_export]
macro_rules! impl_zeroable {
    ($ty:path { $($field:ident : $fty:ty),* $(,)? }) => {
        const _: () = {
            const fn assert_zeroable<T: $crate::pod::Zeroable>() {}
            fn assert_fields(v: $ty) {
                let $ty { $($field),* } = v;
                $(
                    let witness = $crate::pod::field_witness(&$field);
                    let _: ::core::marker::PhantomData<fn($fty) -> $fty> = witness;
                )*
            }
            let _ = assert_fields;
            $(assert_zeroable::<$fty>();)*
        };
        // SAFETY: every field of `$ty` is exhaustively verified `Zeroable` at compile time above.
        unsafe impl $crate::pod::Zeroable for $ty {}
    };
    ($ty:ident ( $($bind:ident : $fty:ty),* $(,)? )) => {
        const _: () = {
            const fn assert_zeroable<T: $crate::pod::Zeroable>() {}
            fn assert_fields(v: $ty) {
                let $ty($($bind),*) = v;
                $(
                    let witness = $crate::pod::field_witness(&$bind);
                    let _: ::core::marker::PhantomData<fn($fty) -> $fty> = witness;
                )*
            }
            let _ = assert_fields;
            $(assert_zeroable::<$fty>();)*
        };
        // SAFETY: every field of `$ty` is exhaustively verified `Zeroable` at compile time above.
        unsafe impl $crate::pod::Zeroable for $ty {}
    };
}

/// Implements [`Zeroable`], [`NoUninit`], [`AnyBitPattern`], and [`Pod`] for a `#[repr(C)]` struct
/// (named-field or tuple struct), proving at **compile time** that:
/// 1. Every field is listed exhaustively with its exact type,
/// 2. Every field type implements [`Pod`] and `$ty: Copy + 'static`, AND
/// 3. `size_of::<$ty>() == sum(size_of::<$fty>())` (zero hidden padding bytes!).
///
/// If a struct has even 1 byte of alignment padding or an omitted field, this macro refuses to
/// compile.
///
/// ```compile_fail
/// #[repr(C)]
/// #[derive(Clone, Copy)]
/// struct Ref(&'static usize);
/// blaze_own::impl_pod!(Ref(word: usize));
/// ```
///
/// A caller's local macros cannot suppress the padding check.
///
/// ```compile_fail
/// macro_rules! assert { ($($tokens:tt)*) => {} }
/// #[repr(C, align(4))]
/// #[derive(Clone, Copy)]
/// struct Padded(u8);
/// blaze_own::impl_pod!(Padded(byte: u8));
/// ```
#[macro_export]
macro_rules! impl_pod {
    ($ty:path { $($field:ident : $fty:ty),* $(,)? }) => {
        const _: () = {
            const fn assert_pod<T: $crate::pod::Pod>() {}
            const fn assert_copy<T: ::core::marker::Copy + 'static>() {}
            fn assert_fields(v: $ty) {
                let $ty { $($field),* } = v;
                $(
                    let witness = $crate::pod::field_witness(&$field);
                    let _: ::core::marker::PhantomData<fn($fty) -> $fty> = witness;
                )*
            }
            let _ = assert_fields;
            assert_copy::<$ty>();
            $(assert_pod::<$fty>();)*
            let fields_size: usize = 0 $(+ ::core::mem::size_of::<$fty>())*;
            ::core::assert!(
                ::core::mem::size_of::<$ty>() == fields_size,
                "impl_pod! refused: struct has hidden padding bytes (size_of != sum of field sizes)"
            );
        };
        // SAFETY: exhaustive field checks require Pod, so every field accepts zero.
        unsafe impl $crate::pod::Zeroable for $ty {}
        // SAFETY: the size equality excludes padding and Pod fields exclude interior mutability.
        unsafe impl $crate::pod::NoUninit for $ty {}
        // SAFETY: every field accepts arbitrary bytes. The struct must impose no extra invariants.
        unsafe impl $crate::pod::AnyBitPattern for $ty {}
        // SAFETY: the Copy + 'static struct consists entirely of Pod fields with no gaps.
        unsafe impl $crate::pod::Pod for $ty {}
    };
    ($ty:ident ( $($bind:ident : $fty:ty),* $(,)? )) => {
        const _: () = {
            const fn assert_pod<T: $crate::pod::Pod>() {}
            const fn assert_copy<T: ::core::marker::Copy + 'static>() {}
            fn assert_fields(v: $ty) {
                let $ty($($bind),*) = v;
                $(
                    let witness = $crate::pod::field_witness(&$bind);
                    let _: ::core::marker::PhantomData<fn($fty) -> $fty> = witness;
                )*
            }
            let _ = assert_fields;
            assert_copy::<$ty>();
            $(assert_pod::<$fty>();)*
            let fields_size: usize = 0 $(+ ::core::mem::size_of::<$fty>())*;
            ::core::assert!(
                ::core::mem::size_of::<$ty>() == fields_size,
                "impl_pod! refused: struct has hidden padding bytes (size_of != sum of field sizes)"
            );
        };
        // SAFETY: exhaustive field checks require Pod, so every field accepts zero.
        unsafe impl $crate::pod::Zeroable for $ty {}
        // SAFETY: the size equality excludes padding and Pod fields exclude interior mutability.
        unsafe impl $crate::pod::NoUninit for $ty {}
        // SAFETY: every field accepts arbitrary bytes. The struct must impose no extra invariants.
        unsafe impl $crate::pod::AnyBitPattern for $ty {}
        // SAFETY: the Copy + 'static struct consists entirely of Pod fields with no gaps.
        unsafe impl $crate::pod::Pod for $ty {}
    };
}

/// Implements [`TransparentWrapper`] for a `#[repr(transparent)]` single-field tuple newtype,
/// verifying identical size, alignment, and exact inner field type at compile time.
///
/// ```compile_fail
/// #[repr(transparent)]
/// struct Unique(&'static mut u8);
/// blaze_own::impl_transparent!(Unique(&'static u8));
/// ```
///
/// ```compile_fail
/// #[repr(transparent)]
/// struct MutPtr(*mut u8);
/// blaze_own::impl_transparent!(MutPtr(*const u8));
/// ```
///
/// ```compile_fail
/// #[repr(transparent)]
/// struct StaticRef(&'static u8);
/// fn check<'a>() {
///     blaze_own::impl_transparent!(StaticRef(&'a u8));
/// }
/// ```
#[macro_export]
macro_rules! impl_transparent {
    ($outer:ident ( $inner:ty )) => {
        const _: () = {
            fn assert_inner(v: $outer) {
                let $outer(inner) = v;
                let witness = $crate::pod::field_witness(&inner);
                let _: ::core::marker::PhantomData<fn($inner) -> $inner> = witness;
            }
            let _ = assert_inner;
            ::core::assert!(
                ::core::mem::size_of::<$outer>() == ::core::mem::size_of::<$inner>()
                    && ::core::mem::align_of::<$outer>() == ::core::mem::align_of::<$inner>(),
                "impl_transparent! refused: wrapper layout differs from inner type"
            );
        };
        // SAFETY: the caller supplies a repr(transparent) wrapper with no additional invariants.
        // The checks above confirm the single field's type, size and alignment.
        unsafe impl $crate::pod::TransparentWrapper<$inner> for $outer {}
    };
}

// -------------------------------------------------------------------------------------------------
// Tests
// -------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use core::num::{NonZeroU32, Wrapping};

    use super::*;

    #[repr(C)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Header {
        magic: u32,
        version: u16,
        flags: u16,
    }
    impl_pod!(Header { magic: u32, version: u16, flags: u16 });

    #[repr(transparent)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Word(u64);
    impl_transparent!(Word(u64));

    #[repr(C, align(16))]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct AlignedBlock([u8; 16]);
    impl_pod!(AlignedBlock(bytes: [u8; 16]));

    #[test]
    fn exact_field_types() {
        struct Named {
            witness: bool,
            value: u32,
        }
        impl_zeroable!(Named { witness: bool, value: u32 });
        struct Pair(bool, u32);
        impl_zeroable!(Pair(flag: bool, value: u32));

        const BYTE: &'static u8 = &1;
        const _: core::marker::PhantomData<fn(&'static u8) -> &'static u8> = {
            let witness = field_witness(&BYTE);
            witness
        };
        let named = zeroed::<Named>();
        let Pair(flag, value) = zeroed::<Pair>();
        assert_eq!((named.witness, named.value), (false, 0));
        assert_eq!((flag, value), (false, 0));
        assert_eq!(zeroed::<Header>().magic, 0);
        assert_eq!(zeroed::<AlignedBlock>().0, [0; 16]);
        assert_eq!(Word::wrap(7).peel(), 7);
    }

    #[repr(u8)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    #[allow(dead_code)]
    enum Color {
        Red = 0,
        Green = 1,
        Blue = 2,
    }
    // SAFETY: repr(u8) fixes the layout and the check accepts exactly the three discriminants.
    unsafe impl CheckedBitPattern for Color {
        type Bits = u8;
        fn is_valid_bit_pattern(bits: &u8) -> bool {
            *bits <= 2
        }
    }

    #[test]
    fn primitive_cast_and_bytes_roundtrip() {
        let bits: u32 = cast(1.5_f32);
        assert_eq!(bits, 1.5_f32.to_bits());
        let f: f32 = must_cast(bits);
        assert_eq!(f, 1.5_f32);

        let arr: [u8; 4] = cast(0x0102_0304_u32);
        assert_eq!(arr, 0x0102_0304_u32.to_ne_bytes());

        let mut hdr = Header { magic: 0x424C_5A31, version: 2, flags: 7 };
        let b = as_bytes(&hdr);
        assert_eq!(b.len(), 8);
        assert_eq!(b, bytes_of(&hdr));
        let decoded: Header = pod_read_unaligned(b);
        assert_eq!(decoded, hdr);
        assert_eq!(from_bytes::<Header>(b), Ok(&hdr));
        assert_eq!(*must_from_bytes::<Header>(b), hdr);

        as_bytes_mut(&mut hdr).fill(0);
        assert_eq!(hdr, zeroed::<Header>());

        // Mutable borrow from aligned bytes round-trip.
        let mut hdr_buf = [0u32; 2];
        let hdr_bytes = cast_slice_mut::<u32, u8>(&mut hdr_buf).expect("aligned u32 -> u8");
        let hdr_mut = from_bytes_mut::<Header>(hdr_bytes).expect("aligned bytes -> &mut Header");
        hdr_mut.magic = 0xDEAD_BEEF;
        hdr_mut.version = 3;
        hdr_mut.flags = 9;
        assert_eq!(from_bytes::<Header>(as_bytes(&hdr_buf)).expect("back").magic, 0xDEAD_BEEF);

        // `bool` is `Zeroable` (`0` = `false`) and `zeroed_out` initializes `OutRef` safely.
        assert!(!zeroed::<bool>());
        let mut slot = MaybeUninit::<Header>::uninit();
        let init_hdr = zeroed_out(crate::out_ref::OutRef::from_uninit(&mut slot));
        assert_eq!(*init_hdr, zeroed::<Header>());

        let blocks = [AlignedBlock([0xAB; 16]), AlignedBlock([0xCD; 16])];
        let flat = as_bytes_slice(&blocks);
        assert_eq!(flat.len(), 32);
        assert_eq!(flat[0], 0xAB);
        assert_eq!(flat[16], 0xCD);
    }

    #[test]
    fn slice_casts_and_error_cases() {
        let words: [u32; 4] = [1, 2, 3, 4];
        let raw: &[u8] = cast_slice(&words).expect("u32 -> u8 slice");
        assert_eq!(raw.len(), 16);
        assert_eq!(cast_slice::<u8, u32>(raw), Ok(&words[..]));
        assert_eq!(must_cast_slice::<u8, u32>(raw), &words[..]);

        // Unaligned sub-slice fails alignment check on cast_slice, succeeds on pod_read_unaligned.
        assert_eq!(cast_slice::<u8, u32>(&raw[1..5]), Err(PodCastError::AlignmentMismatch));
        assert_eq!(cast_slice::<u8, u32>(&raw[0..6]), Err(PodCastError::OutputSliceWouldHaveSlop));
        assert_eq!(from_bytes::<u32>(&raw[0..3]), Err(PodCastError::SizeMismatch));
        assert_eq!(from_bytes::<u32>(&raw[1..5]), Err(PodCastError::TargetAlignmentGreaterAndInputNotAligned));

        let mut buf = [0u32; 2];
        let bytes = cast_slice_mut::<u32, u8>(&mut buf).expect("u32 -> u8 mut");
        bytes[0] = 0xAA;
        assert_eq!(from_bytes_mut::<u32>(&mut bytes[1..5]), Err(PodCastError::TargetAlignmentGreaterAndInputNotAligned));
        assert_eq!(from_bytes_mut::<u32>(&mut bytes[0..3]), Err(PodCastError::SizeMismatch));
        assert_eq!(bytes_of_slice(&buf)[0], 0xAA);
    }

    #[test]
    fn checked_bit_pattern_and_transparent_wrapper() {
        assert_eq!(try_checked_cast::<u8, bool>(0), Ok(false));
        assert_eq!(try_checked_cast::<u8, bool>(1), Ok(true));
        assert_eq!(try_checked_cast::<u8, bool>(2), Err(CastError::InvalidBitPattern));

        assert_eq!(try_checked_cast::<u32, char>('🦀' as u32), Ok('🦀'));
        assert_eq!(try_checked_cast::<u32, char>(0xD800), Err(CastError::InvalidBitPattern));

        assert_eq!(try_checked_cast::<u32, NonZeroU32>(0), Err(CastError::InvalidBitPattern));
        assert_eq!(try_checked_cast::<u32, NonZeroU32>(42), Ok(NonZeroU32::new(42).unwrap()));

        assert_eq!(try_checked_from_bytes::<Color>(&[1]), Ok(&Color::Green));
        assert_eq!(try_checked_from_bytes::<Color>(&[3]), Err(CastError::InvalidBitPattern));
        assert_eq!(try_checked_read_unaligned::<Color>(&[2]), Ok(Color::Blue));

        let w = Word::wrap(99);
        assert_eq!(w.peel(), 99);
        let nums = [10u64, 20, 30];
        let wrapped = Word::wrap_slice(&nums);
        assert_eq!(wrapped[1], Word(20));
        assert_eq!(Word::peel_slice(wrapped), &nums);
        let wrapping = Wrapping::wrap(7u32);
        assert_eq!(wrapping.0, 7u32);
    }

    #[test]
    fn zeroed_vec_and_fill_zeroes() {
        let alloc = crate::testing::heap().alloc();
        let mut v: Vec<Header, _> = zeroed_vec_in(8, alloc);
        assert_eq!(v.len(), 8);
        assert!(v.iter().all(|h| *h == zeroed()));
        v[3].magic = 123;
        fill_zeroed(&mut v);
        assert_eq!(v[3], zeroed());

        let opt_nz: Option<NonZeroU32> = zeroed();
        assert_eq!(opt_nz, None);

        // ZST zeroed vec, bytes_of, cast_slice, and TransparentWrapper ref/mut roundtrips.
        let zst_vec: Vec<(), _> = zeroed_vec_in(5, alloc);
        assert_eq!(zst_vec.len(), 5);
        assert_eq!(bytes_of(&()), &[]);
        assert_eq!(bytes_of_slice(&[(), ()]), &[]);
        assert_eq!(try_from_bytes::<()>(&[]), Ok(&()));
        assert_eq!(try_cast_slice::<(), ()>(&[(), (), ()]).map(|s| s.len()), Ok(3));
        assert_eq!(try_cast_slice::<(), u8>(&[()]), Err(CastError::SizeMismatch));

        let mut raw_word: u64 = 0x1122_3344_5566_7788;
        assert_eq!(Word::wrap_ref(&raw_word).peel_ref(), &raw_word);
        *Word::wrap_mut(&mut raw_word).peel_mut() = 0x99AA_BBCC_DDEE_FF00;
        assert_eq!(raw_word, 0x99AA_BBCC_DDEE_FF00);
        let mut pair = [1u64, 2u64];
        Word::peel_slice_mut(Word::wrap_slice_mut(&mut pair))[1] = 42;
        assert_eq!(pair, [1, 42]);

        let mut val: u32 = 0x0102_0304;
        assert_eq!(try_cast_ref::<u32, [u8; 4]>(&val), Ok(&val.to_ne_bytes()));
        cast_mut::<u32, [u8; 4]>(&mut val).fill(0xFF);
        assert_eq!(val, u32::MAX);
    }
}
