//! Integer conversions that say what they do, in place of `as` (after Zig, where `@intCast` is
//! checked, `@truncate` drops bits on purpose and wrapping and saturating arithmetic are
//! operators of their own). `x as u32` means one of five things, and the reader has to work out
//! which; each has a name here:
//!
//! | method | what happens | exists for |
//! |---|---|---|
//! | [`widen_to`](Int::widen_to) | the same value in a wider type | only pairs where no value of the source is lost on any supported target: a compile error otherwise, because the impl does not exist |
//! | [`narrow`](Int::narrow) | the same value, or a [`Narrowed`] naming the value and both types | every other pair |
//! | [`narrow_or_stop`](Int::narrow_or_stop) | the same value, or a panic naming it and both types, at the caller (`#[track_caller]`) | the pairs of `narrow`, where a value that does not fit is a bug: say the invariant in a comment beside it |
//! | [`truncate_to`](Int::truncate_to) | the low bits, kept on purpose (hash mixing, codecs) | pairs whose target has no more bits than the source on every supported target |
//! | [`saturate`](Int::saturate) | the value, clamped to the target's range | the pairs of `narrow` |
//! | `T::from_ne_bytes(x.to_ne_bytes())` | the same bits read with the other sign | pairs of equal width |
//!
//! `use blaze_int::Int` brings the methods; `x.widen_to::<u64>()` names the target where
//! inference does not. A conversion that `as` does in one step and that is two things, such as
//! `i32 as u64` (sign-extend, then reinterpret), is written as its two steps here:
//! `u64::from_ne_bytes(x.widen_to::<i64>().to_ne_bytes())`, or
//! `u32::from_ne_bytes(x.to_ne_bytes()).widen_to::<u64>()` to zero-extend.
//!
//! Why `widen_to` and `truncate_to`, not `widen` and `truncate`: the pinned nightly's `core` has
//! unstable inherent `widen` and `truncate` (`integer_widen_truncate`, rust-lang/rust#154330)
//! for same-sign pairs only and with `usize` taken as possibly 16 bits (no `u32 -> usize`, no
//! `usize -> u64`, the two the tree needs most). A trait method of the same name draws
//! `unstable_name_collisions` at every call today, and once they are stable the inherent method
//! wins and every pair it lacks stops compiling. Fixed-width same-sign pairs use these
//! primitives inside `Cast` so const evaluation does not copy each byte in a loop.
//! Equal-width reinterpretations use
//! `core`'s const native-endian byte conversions, which also work during bootstrap.
//!
//! Every conversion is also a `const fn` of [`Cast`], the one home of the code:
//! `Cast::<u64, u32>::narrow(x)`, `Cast::<u32, usize>::widen(x)`; the traits call it. Trait
//! methods cannot be `const` on stable Rust, so a `const` item or `const fn` uses `Cast`. The
//! one difference: `Cast::narrow_or_stop`'s panic names the two types but not the value (a
//! `const fn` cannot format one); the trait method's names all three.
//!
//! `usize` and `isize` are 32 or 64 bits: a pair with one of them is a widening only where it
//! loses nothing at both widths, so `u32 -> usize` and `usize -> u64` widen, while `u64 ->
//! usize` and `usize -> u32` narrow (and truncate). The widenings that need a pointer of at
//! least 32 bits (`u32 -> usize`, `u16 -> isize`, `i32 -> isize`, and [`idx`]) are left out
//! on a 16-bit target, which blaze does not build for.
//!
//! Ids in the tree are 32-bit and lengths are `usize`: [`idx`] makes an index of an id, and
//! [`len32`] an id or a stored length of a length.
//!
//! Overflow in arithmetic is not this crate's: `wrapping_*`, `checked_*`, `saturating_*` and
//! `overflowing_*` of `core` already name what is meant, and the profiles' `overflow-checks`
//! decide what a plain `+` does.
//!
//! The crate also holds time as a number ([`time`]): [`Nanos`], [`Deadline`] and the [`Clock`]
//! trait a core is handed, since this is the one crate every other may depend on.

#![no_std]
#![feature(integer_widen_truncate)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
// The first crate opted in to the effect check: time.rs's 17 `#[blaze::pure]` fns are held to
// `panic, alloc, diverge` once the `blaze check` hook runs (docs/plan/design/effect-check.md).
#![blaze::effects]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

use core::{fmt, marker::PhantomData};

mod narrow;
mod truncate;
mod widen;

/// Names a source and target for const conversions such as `Cast::<u64, u32>::narrow(x)`.
pub struct Cast<S, T>(PhantomData<fn(S) -> T>);

/// A value that did not fit, as wide as any integer: unsigned when its type is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Unsigned(u128),
    Signed(i128),
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Unsigned(it) => write!(f, "{it}"),
            Value::Signed(it) => write!(f, "{it}"),
        }
    }
}

/// A narrowing that failed: the value, its type and the type it does not fit in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Narrowed {
    pub value: Value,
    /// The source type's name (`"u64"`).
    pub from: &'static str,
    /// The target type's name (`"u32"`).
    pub to: &'static str,
}

impl Narrowed {
    /// Panics with this failure, at the caller: what [`Int::narrow_or_stop`] does when the
    /// value does not fit.
    #[cold]
    #[track_caller]
    pub fn stop(self) -> ! {
        panic!("blaze_int: narrow_or_stop: {self} (an invariant the caller states was broken)")
    }
}

impl fmt::Display for Narrowed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the {} {} does not fit in {}", self.from, self.value, self.to)
    }
}

impl core::error::Error for Narrowed {}

/// `Self` to `T` with no value lost. Implemented only for such pairs.
pub trait Widen<T>: Copy {
    fn widened(self) -> T;
}

/// `Self` to `T`, checked. Implemented for every pair that is not a [`Widen`] (and not `T`
/// to itself).
pub trait Narrow<T>: Copy {
    fn narrowed(self) -> Result<T, Narrowed>;
}

/// `Self`'s low bits as a `T`. Implemented where `T` has no more bits than `Self`.
pub trait Truncate<T>: Copy {
    fn truncated(self) -> T;
}

/// `Self` clamped to `T`'s range. Implemented for the pairs of [`Narrow`].
pub trait Saturate<T>: Copy {
    fn saturated(self) -> T;
}

/// The conversions as methods with the target as a type parameter: `x.widen_to::<u64>()`,
/// `x.narrow::<u32>()?`. Implemented for every primitive integer.
pub trait Int: Copy {
    /// The same value in a wider type; the pair must lose nothing.
    #[inline(always)]
    fn widen_to<T>(self) -> T
    where
        Self: Widen<T>,
    {
        self.widened()
    }

    /// The same value, or a [`Narrowed`] naming it and both types.
    #[inline(always)]
    fn narrow<T>(self) -> Result<T, Narrowed>
    where
        Self: Narrow<T>,
    {
        self.narrowed()
    }

    /// The same value; one that does not fit is a bug, and panics at the caller naming the
    /// value and both types. Say beside the call which invariant makes it fit.
    #[inline(always)]
    #[track_caller]
    fn narrow_or_stop<T>(self) -> T
    where
        Self: Narrow<T>,
    {
        match self.narrowed() {
            Ok(it) => it,
            Err(e) => e.stop(),
        }
    }

    /// The low bits, on purpose.
    #[inline(always)]
    fn truncate_to<T>(self) -> T
    where
        Self: Truncate<T>,
    {
        self.truncated()
    }

    /// The value clamped to `T`'s range.
    #[inline(always)]
    fn saturate<T>(self) -> T
    where
        Self: Saturate<T>,
    {
        self.saturated()
    }
}

impl Int for u8 {}
impl Int for u16 {}
impl Int for u32 {}
impl Int for u64 {}
impl Int for u128 {}
impl Int for usize {}
impl Int for i8 {}
impl Int for i16 {}
impl Int for i32 {}
impl Int for i64 {}
impl Int for i128 {}
impl Int for isize {}

/// An id as an index: `u32` to `usize`, which loses nothing where `usize` has 32 bits or more.
#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
#[inline(always)]
pub const fn idx(id: u32) -> usize {
    Cast::<u32, usize>::widen(id)
}

/// A length as a 32-bit id or stored length, or a [`Narrowed`] when it has more than
/// `u32::MAX` elements.
#[inline(always)]
pub const fn len32(len: usize) -> Result<u32, Narrowed> {
    Cast::<usize, u32>::narrow(len)
}

// Copy the low bytes in significance order, extending with the source sign
// byte when needed. Both lengths are constants fixed by integer types.
#[inline(always)]
const fn resize_le<const N: usize>(mut src: &[u8], extension: u8) -> [u8; N] {
    let mut bytes = [extension; N];
    let mut dst: &mut [u8] = &mut bytes;
    while let (Some((byte, rest)), Some((slot, tail))) = (src.split_first(), dst.split_first_mut()) {
        *slot = *byte;
        src = rest;
        dst = tail;
    }
    bytes
}

/// A `usize` statically proved strictly less than `N` (checked once at construction,
/// Rule 74 `verify-once` and Rule 76 `correct-by-construction`).
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Idx<const N: usize>(usize);

impl<const N: usize> Idx<N> {
    /// Construct an `Idx<N>` if `value < N`.
    #[inline(always)]
    #[must_use]
    pub const fn new(value: usize) -> Option<Self> {
        if value < N { Some(Self(value)) } else { None }
    }

    /// Construct an `Idx<N>` from `value & (N - 1)`. Compile-time asserts that `N` is a
    /// non-zero power of two.
    #[inline(always)]
    #[must_use]
    pub const fn from_masked(value: usize) -> Self {
        let mask = const {
            assert!(N.is_power_of_two(), "Idx::from_masked requires a non-zero power-of-two N");
            N - 1
        };
        Self(value & mask)
    }

    /// Construct an `Idx<N>` from any `u8`. Compile-time asserts that `256 <= N`.
    #[inline(always)]
    #[must_use]
    pub const fn from_u8(value: u8) -> Self {
        const {
            assert!(256 <= N, "Idx::from_u8 requires N >= 256");
        }
        Self(Cast::<u8, usize>::widen(value))
    }

    /// The proven in-bounds `usize` value (`< N`).
    #[inline(always)]
    #[must_use]
    pub const fn get(self) -> usize {
        self.0
    }
}

// Time as a number: `Nanos`, `Deadline` and the handed-in `Clock` (the module's doc).
pub mod time;

pub use time::{Clock, Deadline, Nanos};

#[cfg(test)]
mod pair_tests;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod idx_tests {
    use super::Idx;

    #[test]
    fn idx_new_checks_bounds() {
        assert_eq!(Idx::<0>::new(0), None);
        assert_eq!(Idx::<4>::new(0).map(Idx::get), Some(0));
        assert_eq!(Idx::<4>::new(3).map(Idx::get), Some(3));
        assert_eq!(Idx::<4>::new(4), None);
        assert_eq!(Idx::<4>::new(usize::MAX), None);
    }

    #[test]
    fn idx_from_masked_wraps_to_power_of_two() {
        assert_eq!(Idx::<1>::from_masked(0).get(), 0);
        assert_eq!(Idx::<1>::from_masked(99).get(), 0);
        assert_eq!(Idx::<16>::from_masked(0).get(), 0);
        assert_eq!(Idx::<16>::from_masked(15).get(), 15);
        assert_eq!(Idx::<16>::from_masked(16).get(), 0);
        assert_eq!(Idx::<16>::from_masked(usize::MAX).get(), 15);
    }

    #[test]
    fn idx_from_u8_covers_all_bytes() {
        for b in 0u8..=u8::MAX {
            assert_eq!(Idx::<256>::from_u8(b).get(), usize::from(b));
            assert_eq!(Idx::<512>::from_u8(b).get(), usize::from(b));
        }
    }
}
