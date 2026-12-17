//! Type-level Information-Flow Control (IFC) and constant-time cryptographic primitives.
//!
//! Pure `#![no_std]`, zero heap allocation, zero panicking indexing, zero integer
//! narrowing `as` casts, zero secret-dependent branches, and zero secret-indexed lookups.
//!
//! # Security Model
//!
//! - [`Choice`] represents a secret boolean strictly normalized to `0` or `1`. It deliberately
//!   does **not** implement `Into<bool>`, `From<Choice> for bool`, `PartialEq`, or `Eq`: branching
//!   on a `Choice` requires calling the explicit, auditable [`Choice::declassify_bool`] boundary.
//! - [`Secret<T>`] wraps classified secret data and deliberately omits `PartialEq`, `Eq`,
//!   `PartialOrd`, `Ord`, `Div`, `Rem`, `Index`, `Display`, and transparent `Debug` (formatting
//!   as `"Secret([REDACTED])"`). Secret data can only flow through constant-time operations or
//!   leave via the explicit [`Secret::declassify_public`] boundary.
//! - Mask construction and comparison use [`core::hint::black_box`] as a best-effort barrier.
//!   Timing still depends on the target and generated code. Wipes use a volatile store per
//!   element followed by a compiler fence. They cover only the supplied storage.

use core::fmt;
use core::hint::black_box;

/// A secret boolean strictly holding `0` (`FALSE`) or `1` (`TRUE`).
///
/// Does not implement `Into<bool>`, `PartialEq`, or `Eq` so secret predicates cannot silently
/// control branches. Convert to a public `bool` only at an explicit [`Choice::declassify_bool`]
/// declassification point.
#[derive(Clone, Copy)]
pub struct Choice(u8);

impl Choice {
    /// Constant-time false (`0`).
    pub const FALSE: Self = Self(0);

    /// Constant-time true (`1`).
    pub const TRUE: Self = Self(1);

    /// Logical negation (`!self`) in constant time.
    #[inline]
    #[must_use]
    pub fn not(self) -> Self {
        Self(black_box(self.0 ^ 1))
    }

    /// Logical conjunction (`self & rhs`) in constant time.
    #[inline]
    #[must_use]
    pub fn and(self, rhs: Self) -> Self {
        Self(black_box(self.0 & rhs.0))
    }

    /// Logical disjunction (`self | rhs`) in constant time.
    #[inline]
    #[must_use]
    pub fn or(self, rhs: Self) -> Self {
        Self(black_box(self.0 | rhs.0))
    }

    /// Logical exclusive-or (`self ^ rhs`) in constant time.
    #[inline]
    #[must_use]
    pub fn xor(self, rhs: Self) -> Self {
        Self(black_box(self.0 ^ rhs.0))
    }

    /// Expand `self` to `u128::MAX` (`TRUE`) or `0` (`FALSE`) behind an optimization barrier.
    #[inline]
    #[must_use]
    pub fn mask_u128(self) -> u128 {
        black_box(0u128.wrapping_sub(u128::from(black_box(self.0))))
    }

    /// Constant-time byte-slice selection into `out`: copies `a` when `self` is `TRUE`,
    /// copies `b` when `self` is `FALSE`, up to `min(a.len(), b.len(), out.len())` bytes.
    #[inline(never)]
    pub fn select_bytes(self, a: &[u8], b: &[u8], out: &mut [u8]) {
        crate::ct_select_bytes(self.mask_u8(), a, b, out);
    }

    /// Constant-time conditional swap of `a` and `b` when `self` is `TRUE`.
    #[inline]
    pub fn cswap_u64(self, a: &mut u64, b: &mut u64) {
        let m = self.mask_u64();
        let diff = m & (*a ^ *b);
        *a ^= diff;
        *b ^= diff;
    }

    /// Explicit, auditable declassification boundary from secret [`Choice`] to public `bool`.
    #[inline]
    #[must_use]
    pub fn declassify_bool(self) -> bool {
        black_box(self.0) != 0
    }
}

impl core::fmt::Debug for Choice {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Choice([REDACTED])")
    }
}

/// Values that support branchless constant-time selection inside [`Secret<T>`].
pub trait CtSelectable: Sized {
    /// Select `if_true` when `cond` is `Choice::TRUE`, else `if_false`.
    fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self;
}

impl<const N: usize> CtSelectable for [u8; N] {
    #[inline]
    fn ct_select(cond: Choice, mut if_true: Self, mut if_false: Self) -> Self {
        let mut out = [0u8; N];
        cond.select_bytes(&if_true, &if_false, &mut out);
        zeroize_bytes(&mut if_true);
        zeroize_bytes(&mut if_false);
        out
    }
}

/// Unsigned fixed-width integers supporting constant-time arithmetic, bitwise, and comparison
/// operations inside [`Secret<T>`] (excluding `/` and `%` by construction).
pub trait CtInt: Copy {
    fn ct_add(self, rhs: Self) -> Self;
    fn ct_sub(self, rhs: Self) -> Self;
    fn ct_mul(self, rhs: Self) -> Self;
    fn ct_bitand(self, rhs: Self) -> Self;
    fn ct_bitor(self, rhs: Self) -> Self;
    fn ct_bitxor(self, rhs: Self) -> Self;
    fn ct_eq(self, rhs: Self) -> Choice;
    fn ct_lt(self, rhs: Self) -> Choice;
    fn ct_gt(self, rhs: Self) -> Choice;
}

// The top bit of a double-width wrapping difference is the unsigned borrow.
impl Choice {
    /// Returns `Choice::TRUE` iff `x != 0`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u8_nz(x: u8) -> Self {
        let x = black_box(x);
        let [bit, ..] = ((x | x.wrapping_neg()) >> (u8::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a == b`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u8_eq(a: u8, b: u8) -> Self {
        Self::from_u8_nz(a ^ b).not()
    }

    /// Returns `Choice::TRUE` iff `a < b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u8_lt(a: u8, b: u8) -> Self {
        let diff = u16::from(black_box(a)).wrapping_sub(u16::from(black_box(b)));
        let [bit, ..] = (diff >> (u16::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a > b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u8_gt(a: u8, b: u8) -> Self {
        Self::from_u8_lt(b, a)
    }

    /// Expand `self` to `all ones` (`TRUE`) or `0` (`FALSE`) behind an optimization barrier.
    #[inline]
    #[must_use]
    pub fn mask_u8(self) -> u8 {
        black_box(u8::MIN.wrapping_sub(u8::from(black_box(self.0))))
    }

    /// Constant-time selection: returns `if_true` when `self` is `TRUE`, else `if_false`.
    #[inline]
    #[must_use]
    pub fn select_u8(self, if_true: u8, if_false: u8) -> u8 {
        let m = self.mask_u8();
        // Mirror ct_select_bytes: obscure the relation between the masks.
        let inv = black_box(!m);
        (if_true & m) | (if_false & inv)
    }
}

impl CtSelectable for u8 {
    #[inline]
    fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        cond.select_u8(if_true, if_false)
    }
}

impl CtInt for u8 {
    #[inline]
    fn ct_add(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }
    #[inline]
    fn ct_sub(self, rhs: Self) -> Self {
        self.wrapping_sub(rhs)
    }
    #[inline]
    fn ct_mul(self, rhs: Self) -> Self {
        self.wrapping_mul(rhs)
    }
    #[inline]
    fn ct_bitand(self, rhs: Self) -> Self {
        self & rhs
    }
    #[inline]
    fn ct_bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline]
    fn ct_bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn ct_eq(self, rhs: Self) -> Choice {
        Choice::from_u8_eq(self, rhs)
    }
    #[inline]
    fn ct_lt(self, rhs: Self) -> Choice {
        Choice::from_u8_lt(self, rhs)
    }
    #[inline]
    fn ct_gt(self, rhs: Self) -> Choice {
        Choice::from_u8_gt(self, rhs)
    }
}

impl Choice {
    /// Returns `Choice::TRUE` iff `x != 0`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u16_nz(x: u16) -> Self {
        let x = black_box(x);
        let [bit, ..] = ((x | x.wrapping_neg()) >> (u16::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a == b`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u16_eq(a: u16, b: u16) -> Self {
        Self::from_u16_nz(a ^ b).not()
    }

    /// Returns `Choice::TRUE` iff `a < b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u16_lt(a: u16, b: u16) -> Self {
        let diff = u32::from(black_box(a)).wrapping_sub(u32::from(black_box(b)));
        let [bit, ..] = (diff >> (u32::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a > b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u16_gt(a: u16, b: u16) -> Self {
        Self::from_u16_lt(b, a)
    }

    /// Expand `self` to `all ones` (`TRUE`) or `0` (`FALSE`) behind an optimization barrier.
    #[inline]
    #[must_use]
    pub fn mask_u16(self) -> u16 {
        black_box(u16::MIN.wrapping_sub(u16::from(black_box(self.0))))
    }

    /// Constant-time selection: returns `if_true` when `self` is `TRUE`, else `if_false`.
    #[inline]
    #[must_use]
    pub fn select_u16(self, if_true: u16, if_false: u16) -> u16 {
        let m = self.mask_u16();
        // Mirror ct_select_bytes: obscure the relation between the masks.
        let inv = black_box(!m);
        (if_true & m) | (if_false & inv)
    }
}

impl CtSelectable for u16 {
    #[inline]
    fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        cond.select_u16(if_true, if_false)
    }
}

impl CtInt for u16 {
    #[inline]
    fn ct_add(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }
    #[inline]
    fn ct_sub(self, rhs: Self) -> Self {
        self.wrapping_sub(rhs)
    }
    #[inline]
    fn ct_mul(self, rhs: Self) -> Self {
        self.wrapping_mul(rhs)
    }
    #[inline]
    fn ct_bitand(self, rhs: Self) -> Self {
        self & rhs
    }
    #[inline]
    fn ct_bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline]
    fn ct_bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn ct_eq(self, rhs: Self) -> Choice {
        Choice::from_u16_eq(self, rhs)
    }
    #[inline]
    fn ct_lt(self, rhs: Self) -> Choice {
        Choice::from_u16_lt(self, rhs)
    }
    #[inline]
    fn ct_gt(self, rhs: Self) -> Choice {
        Choice::from_u16_gt(self, rhs)
    }
}

impl Choice {
    /// Returns `Choice::TRUE` iff `x != 0`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u32_nz(x: u32) -> Self {
        let x = black_box(x);
        let [bit, ..] = ((x | x.wrapping_neg()) >> (u32::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a == b`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u32_eq(a: u32, b: u32) -> Self {
        Self::from_u32_nz(a ^ b).not()
    }

    /// Returns `Choice::TRUE` iff `a < b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u32_lt(a: u32, b: u32) -> Self {
        let diff = u64::from(black_box(a)).wrapping_sub(u64::from(black_box(b)));
        let [bit, ..] = (diff >> (u64::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a > b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u32_gt(a: u32, b: u32) -> Self {
        Self::from_u32_lt(b, a)
    }

    /// Expand `self` to `all ones` (`TRUE`) or `0` (`FALSE`) behind an optimization barrier.
    #[inline]
    #[must_use]
    pub fn mask_u32(self) -> u32 {
        black_box(u32::MIN.wrapping_sub(u32::from(black_box(self.0))))
    }

    /// Constant-time selection: returns `if_true` when `self` is `TRUE`, else `if_false`.
    #[inline]
    #[must_use]
    pub fn select_u32(self, if_true: u32, if_false: u32) -> u32 {
        let m = self.mask_u32();
        // Mirror ct_select_bytes: obscure the relation between the masks.
        let inv = black_box(!m);
        (if_true & m) | (if_false & inv)
    }
}

impl CtSelectable for u32 {
    #[inline]
    fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        cond.select_u32(if_true, if_false)
    }
}

impl CtInt for u32 {
    #[inline]
    fn ct_add(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }
    #[inline]
    fn ct_sub(self, rhs: Self) -> Self {
        self.wrapping_sub(rhs)
    }
    #[inline]
    fn ct_mul(self, rhs: Self) -> Self {
        self.wrapping_mul(rhs)
    }
    #[inline]
    fn ct_bitand(self, rhs: Self) -> Self {
        self & rhs
    }
    #[inline]
    fn ct_bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline]
    fn ct_bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn ct_eq(self, rhs: Self) -> Choice {
        Choice::from_u32_eq(self, rhs)
    }
    #[inline]
    fn ct_lt(self, rhs: Self) -> Choice {
        Choice::from_u32_lt(self, rhs)
    }
    #[inline]
    fn ct_gt(self, rhs: Self) -> Choice {
        Choice::from_u32_gt(self, rhs)
    }
}

impl Choice {
    /// Returns `Choice::TRUE` iff `x != 0`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u64_nz(x: u64) -> Self {
        let x = black_box(x);
        let [bit, ..] = ((x | x.wrapping_neg()) >> (u64::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a == b`, without branching.
    #[inline]
    #[must_use]
    pub fn from_u64_eq(a: u64, b: u64) -> Self {
        Self::from_u64_nz(a ^ b).not()
    }

    /// Returns `Choice::TRUE` iff `a < b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u64_lt(a: u64, b: u64) -> Self {
        let diff = u128::from(black_box(a)).wrapping_sub(u128::from(black_box(b)));
        let [bit, ..] = (diff >> (u128::BITS - 1)).to_le_bytes();
        Self(black_box(bit))
    }

    /// Returns `Choice::TRUE` iff `a > b` (unsigned), without branching.
    #[inline]
    #[must_use]
    pub fn from_u64_gt(a: u64, b: u64) -> Self {
        Self::from_u64_lt(b, a)
    }

    /// Expand `self` to `all ones` (`TRUE`) or `0` (`FALSE`) behind an optimization barrier.
    #[inline]
    #[must_use]
    pub fn mask_u64(self) -> u64 {
        black_box(u64::MIN.wrapping_sub(u64::from(black_box(self.0))))
    }

    /// Constant-time selection: returns `if_true` when `self` is `TRUE`, else `if_false`.
    #[inline]
    #[must_use]
    pub fn select_u64(self, if_true: u64, if_false: u64) -> u64 {
        let m = self.mask_u64();
        // Mirror ct_select_bytes: obscure the relation between the masks.
        let inv = black_box(!m);
        (if_true & m) | (if_false & inv)
    }
}

impl CtSelectable for u64 {
    #[inline]
    fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        cond.select_u64(if_true, if_false)
    }
}

impl CtInt for u64 {
    #[inline]
    fn ct_add(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }
    #[inline]
    fn ct_sub(self, rhs: Self) -> Self {
        self.wrapping_sub(rhs)
    }
    #[inline]
    fn ct_mul(self, rhs: Self) -> Self {
        self.wrapping_mul(rhs)
    }
    #[inline]
    fn ct_bitand(self, rhs: Self) -> Self {
        self & rhs
    }
    #[inline]
    fn ct_bitor(self, rhs: Self) -> Self {
        self | rhs
    }
    #[inline]
    fn ct_bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
    #[inline]
    fn ct_eq(self, rhs: Self) -> Choice {
        Choice::from_u64_eq(self, rhs)
    }
    #[inline]
    fn ct_lt(self, rhs: Self) -> Choice {
        Choice::from_u64_lt(self, rhs)
    }
    #[inline]
    fn ct_gt(self, rhs: Self) -> Choice {
        Choice::from_u64_gt(self, rhs)
    }
}

/// Type-level Information-Flow Control wrapper for classified secret values.
///
/// Deliberately does **not** implement `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Div`, `Rem`,
/// `Index`, `Display`, or transparent `Debug` — attempting to branch, divide, index, or format
/// a `Secret<T>` fails at compile time.
#[derive(Clone, Copy)]
pub struct Secret<T>(T);

impl<T> Secret<T> {
    /// Classify `val` as secret.
    #[inline]
    #[must_use]
    pub const fn new(val: T) -> Self {
        Self(val)
    }

    /// Explicit, auditable declassification boundary from secret `T` to public `T`.
    #[inline]
    #[must_use]
    pub fn declassify_public(self) -> T {
        black_box(self.0)
    }
}

impl<T: CtSelectable> Secret<T> {
    /// Branchless constant-time selection between two secret values.
    #[inline]
    #[must_use]
    pub fn ct_select(cond: Choice, if_true: Self, if_false: Self) -> Self {
        Self(T::ct_select(cond, if_true.0, if_false.0))
    }
}

impl<T: CtInt> Secret<T> {
    /// Constant-time wrapping addition.
    #[inline]
    #[must_use]
    pub fn ct_add(self, rhs: Self) -> Self {
        Self(self.0.ct_add(rhs.0))
    }

    /// Constant-time wrapping subtraction.
    #[inline]
    #[must_use]
    pub fn ct_sub(self, rhs: Self) -> Self {
        Self(self.0.ct_sub(rhs.0))
    }

    /// Constant-time wrapping multiplication.
    #[inline]
    #[must_use]
    pub fn ct_mul(self, rhs: Self) -> Self {
        Self(self.0.ct_mul(rhs.0))
    }

    /// Constant-time bitwise AND.
    #[inline]
    #[must_use]
    pub fn ct_bitand(self, rhs: Self) -> Self {
        Self(self.0.ct_bitand(rhs.0))
    }

    /// Constant-time bitwise OR.
    #[inline]
    #[must_use]
    pub fn ct_bitor(self, rhs: Self) -> Self {
        Self(self.0.ct_bitor(rhs.0))
    }

    /// Constant-time bitwise XOR.
    #[inline]
    #[must_use]
    pub fn ct_bitxor(self, rhs: Self) -> Self {
        Self(self.0.ct_bitxor(rhs.0))
    }

    /// Constant-time equality returning a secret [`Choice`].
    #[inline]
    #[must_use]
    pub fn ct_eq(self, rhs: Self) -> Choice {
        self.0.ct_eq(rhs.0)
    }

    /// Constant-time unsigned less-than returning a secret [`Choice`].
    #[inline]
    #[must_use]
    pub fn ct_lt(self, rhs: Self) -> Choice {
        self.0.ct_lt(rhs.0)
    }

    /// Constant-time unsigned greater-than returning a secret [`Choice`].
    #[inline]
    #[must_use]
    pub fn ct_gt(self, rhs: Self) -> Choice {
        self.0.ct_gt(rhs.0)
    }
}

impl<T> fmt::Debug for Secret<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Secret([REDACTED])")
    }
}

/// Constant-time byte-slice equality returning [`Choice::TRUE`] iff `a` and `b` have the same
/// length and identical contents, without branching on secret byte values.
#[inline(never)]
#[must_use]
pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> Choice {
    if a.len() != b.len() {
        return Choice::FALSE;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        // Keep every byte comparison observable even after an earlier mismatch.
        diff |= black_box(x ^ y);
    }
    Choice::from_u8_nz(diff).not()
}

#[inline]
fn zeroize_slice<T: Copy + From<u8>>(buf: &mut [T]) {
    let zero = T::from(0u8);
    for slot in buf.iter_mut() {
        #[expect(unsafe_code, reason = "volatile writes keep secret erasure observable")]
        // SAFETY: Each exclusive slice element is aligned and writable for one T.
        // The replacement is a valid T and Copy precludes a destructor.
        unsafe {
            core::ptr::write_volatile(slot, zero);
        }
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Overwrite each element with a volatile zero store and fence the wipe.
#[inline]
pub fn zeroize_bytes(buf: &mut [u8]) {
    zeroize_slice(buf);
}

/// Overwrite each element with a volatile zero store and fence the wipe.
#[inline]
pub fn zeroize_u16(buf: &mut [u16]) {
    zeroize_slice(buf);
}

/// Overwrite each element with a volatile zero store and fence the wipe.
#[inline]
pub fn zeroize_u32(buf: &mut [u32]) {
    zeroize_slice(buf);
}

/// Overwrite each element with a volatile zero store and fence the wipe.
#[inline]
pub fn zeroize_u64(buf: &mut [u64]) {
    zeroize_slice(buf);
}

/// Overwrite each element with a volatile zero store and fence the wipe.
#[inline]
pub(crate) fn zeroize_u128(buf: &mut [u128]) {
    zeroize_slice(buf);
}

/// Overwrite each element with a volatile zero store and fence the wipe.
#[inline]
pub(crate) fn zeroize_i16(buf: &mut [i16]) {
    zeroize_slice(buf);
}

/// Overwrite each element with a volatile zero store and fence the wipe.
#[inline]
pub(crate) fn zeroize_i32(buf: &mut [i32]) {
    zeroize_slice(buf);
}

#[cfg(test)]
mod tests {
    use std::format;

    use super::{
        Choice, Secret, ct_eq_bytes, zeroize_bytes, zeroize_i16, zeroize_i32, zeroize_u128,
        zeroize_u16, zeroize_u32, zeroize_u64,
    };

    #[test]
    fn choice_predicates_and_logic() {
        assert!(!Choice::FALSE.declassify_bool());
        assert!(Choice::TRUE.declassify_bool());
        assert_eq!(format!("{:?}", Choice::TRUE), "Choice([REDACTED])");
        assert_eq!(format!("{:?}", Choice::FALSE), "Choice([REDACTED])");

        // Non-zero checks across boundary values.
        for x in [0u8, 1, 2, 127, 128, 254, 255] {
            assert_eq!(Choice::from_u8_nz(x).declassify_bool(), x != 0);
        }
        for x in [0u16, 1, 0x7fff, 0x8000, u16::MAX] {
            assert_eq!(Choice::from_u16_nz(x).declassify_bool(), x != 0);
        }
        for x in [0u32, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            assert_eq!(Choice::from_u32_nz(x).declassify_bool(), x != 0);
        }
        for x in [0u64, 1, 1 << 63, u64::MAX - 1, u64::MAX] {
            assert_eq!(Choice::from_u64_nz(x).declassify_bool(), x != 0);
        }

        // Equality and unsigned ordering checks across boundary values.
        let vals16 = [0u16, 1, 2, 0x7fff, 0x8000, u16::MAX - 1, u16::MAX];
        for &a in &vals16 {
            for &b in &vals16 {
                assert_eq!(Choice::from_u16_eq(a, b).declassify_bool(), a == b);
                assert_eq!(Choice::from_u16_lt(a, b).declassify_bool(), a < b);
                assert_eq!(Choice::from_u16_gt(a, b).declassify_bool(), a > b);
            }
        }
        let vals32 = [0u32, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX - 1, u32::MAX];
        for &a in &vals32 {
            for &b in &vals32 {
                assert_eq!(Choice::from_u32_eq(a, b).declassify_bool(), a == b);
                assert_eq!(Choice::from_u32_lt(a, b).declassify_bool(), a < b);
                assert_eq!(Choice::from_u32_gt(a, b).declassify_bool(), a > b);
            }
        }
        for a in [0u8, 1, 127, 128, 255] {
            for b in [0u8, 1, 127, 128, 255] {
                assert_eq!(Choice::from_u8_eq(a, b).declassify_bool(), a == b);
                assert_eq!(Choice::from_u8_lt(a, b).declassify_bool(), a < b);
                assert_eq!(Choice::from_u8_gt(a, b).declassify_bool(), a > b);
            }
        }

        // Boolean algebra truth table.
        for a in [Choice::FALSE, Choice::TRUE] {
            let ab = a.declassify_bool();
            assert_eq!(a.not().declassify_bool(), !ab);
            for b in [Choice::FALSE, Choice::TRUE] {
                let bb = b.declassify_bool();
                assert_eq!(a.and(b).declassify_bool(), ab && bb);
                assert_eq!(a.or(b).declassify_bool(), ab || bb);
                assert_eq!(a.xor(b).declassify_bool(), ab ^ bb);
            }
        }
    }

    #[test]
    fn choice_select_and_cswap() {
        assert_eq!(Choice::TRUE.select_u8(0xaa, 0x55), 0xaa);
        assert_eq!(Choice::FALSE.select_u8(0xaa, 0x55), 0x55);
        assert_eq!(Choice::TRUE.select_u16(0x1234, 0x5678), 0x1234);
        assert_eq!(Choice::FALSE.select_u16(0x1234, 0x5678), 0x5678);
        assert_eq!(Choice::TRUE.select_u32(0xdead_beef, 0xcafe_babe), 0xdead_beef);
        assert_eq!(Choice::FALSE.select_u32(0xdead_beef, 0xcafe_babe), 0xcafe_babe);
        assert_eq!(
            Choice::TRUE.select_u64(0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210),
            0x0123_4567_89ab_cdef
        );
        assert_eq!(
            Choice::FALSE.select_u64(0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210),
            0xfedc_ba98_7654_3210
        );

        let a = [0x11u8, 0x22, 0x33, 0x44];
        let b = [0xaau8, 0xbb, 0xcc, 0xdd];
        let mut out = [0u8; 4];
        Choice::TRUE.select_bytes(&a, &b, &mut out);
        assert_eq!(out, a);
        Choice::FALSE.select_bytes(&a, &b, &mut out);
        assert_eq!(out, b);

        let mut x = 0x1111_2222_3333_4444u64;
        let mut y = 0xaaaa_bbbb_cccc_ddddu64;
        Choice::FALSE.cswap_u64(&mut x, &mut y);
        assert_eq!((x, y), (0x1111_2222_3333_4444, 0xaaaa_bbbb_cccc_dddd));
        Choice::TRUE.cswap_u64(&mut x, &mut y);
        assert_eq!((x, y), (0xaaaa_bbbb_cccc_dddd, 0x1111_2222_3333_4444));
    }

    #[test]
    fn secret_ops_select_and_redaction() {
        let s1 = Secret::new(0x1234u16);
        let s2 = Secret::new(0x5678u16);
        assert_eq!(format!("{s1:?}"), "Secret([REDACTED])");
        assert_eq!(s1.ct_add(s2).declassify_public(), 0x1234u16.wrapping_add(0x5678));
        assert_eq!(s1.ct_sub(s2).declassify_public(), 0x1234u16.wrapping_sub(0x5678));
        assert_eq!(s1.ct_mul(s2).declassify_public(), 0x1234u16.wrapping_mul(0x5678));
        assert_eq!(s1.ct_bitand(s2).declassify_public(), 0x1234u16 & 0x5678);
        assert_eq!(s1.ct_bitor(s2).declassify_public(), 0x1234u16 | 0x5678);
        assert_eq!(s1.ct_bitxor(s2).declassify_public(), 0x1234u16 ^ 0x5678);
        assert!(s1.ct_lt(s2).declassify_bool());
        assert!(!s1.ct_gt(s2).declassify_bool());
        assert!(s1.ct_eq(Secret::new(0x1234u16)).declassify_bool());
        assert!(!s1.ct_eq(s2).declassify_bool());

        let a32 = Secret::new(0xffff_fff0u32);
        let b32 = Secret::new(0x0000_0020u32);
        assert_eq!(a32.ct_add(b32).declassify_public(), 0x10u32);
        assert!(a32.ct_gt(b32).declassify_bool());
        assert_eq!(Secret::ct_select(Choice::TRUE, a32, b32).declassify_public(), 0xffff_fff0);
        assert_eq!(Secret::ct_select(Choice::FALSE, a32, b32).declassify_public(), 0x20);

        let a64 = Secret::new(100u64);
        let b64 = Secret::new(200u64);
        assert!(a64.ct_lt(b64).declassify_bool());
        assert_eq!(a64.ct_mul(b64).declassify_public(), 20_000u64);
        assert_eq!(Secret::ct_select(Choice::FALSE, a64, b64).declassify_public(), 200u64);

        let arr_a = Secret::new([0x12u8; 8]);
        let arr_b = Secret::new([0x34u8; 8]);
        assert_eq!(format!("{arr_a:?}"), "Secret([REDACTED])");
        assert_eq!(Secret::ct_select(Choice::TRUE, arr_a, arr_b).declassify_public(), [0x12u8; 8]);
        assert_eq!(Secret::ct_select(Choice::FALSE, arr_a, arr_b).declassify_public(), [0x34u8; 8]);
    }

    #[test]
    fn equality_mask_covers_every_byte() {
        let a = [0xa5u8; 65];
        let mut b = a;
        assert_eq!(crate::ct_eq_mask(&a, &b), u8::MAX);
        for i in 0..a.len() {
            b[i] ^= 0x80;
            assert_eq!(crate::ct_eq_mask(&a, &b), 0);
            b[i] ^= 0x80;
        }
    }

    #[test]
    fn wipe_respects_slice_boundaries() {
        let mut bytes = [0xa5; 35];
        let [first, middle @ .., last] = &mut bytes;
        zeroize_bytes(middle);
        assert_eq!((*first, *last), (0xa5, 0xa5));
        assert_eq!(*middle, [0; 33]);
        let mut words = [u128::MAX; 4];
        zeroize_u128(&mut words[1..3]);
        zeroize_u128(&mut words[..0]);
        assert_eq!(words, [u128::MAX, 0, 0, u128::MAX]);
        let mut signed = [i16::MIN, -1, i16::MAX];
        zeroize_i16(&mut signed);
        assert_eq!(signed, [0; 3]);
        let mut wide = [i32::MIN, -1, i32::MAX];
        zeroize_i32(&mut wide);
        assert_eq!(wide, [0; 3]);
    }

    #[test]
    fn ct_eq_bytes_and_zeroize() {
        let a = [0x01u8, 0x02, 0x03, 0x04, 0x05];
        let b = [0x01u8, 0x02, 0x03, 0x04, 0x05];
        let c = [0x01u8, 0x02, 0x03, 0x04, 0x06];
        assert!(ct_eq_bytes(&a, &b).declassify_bool());
        assert!(!ct_eq_bytes(&a, &c).declassify_bool());
        assert!(!ct_eq_bytes(&a, &a[..4]).declassify_bool());
        assert!(ct_eq_bytes(&[], &[]).declassify_bool());

        let mut b8 = [0xaau8; 32];
        zeroize_bytes(&mut b8);
        assert!(b8.iter().all(|&x| x == 0));

        let mut b16 = [0x5555u16; 16];
        zeroize_u16(&mut b16);
        assert!(b16.iter().all(|&x| x == 0));

        let mut b32 = [0xdead_beefu32; 8];
        zeroize_u32(&mut b32);
        assert!(b32.iter().all(|&x| x == 0));

        let mut b64 = [0x0123_4567_89ab_cdefu64; 4];
        zeroize_u64(&mut b64);
        assert!(b64.iter().all(|&x| x == 0));
    }
}
