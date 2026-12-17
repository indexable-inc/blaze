//! Explicit newtypes, affine spaces (`Offset` vs `Len`), and Kotlin-style selective delegation
//! (rules 76 `correct-by-construction` & 85 `newtypes-and-named-returns`).
//!
//! # Why explicit newtypes instead of blanket `Deref`
//!
//! Putting `Deref<Target = u64>` on both `ByteOffset` and `ByteLen` defeats the newtype: any
//! function taking `&u64` accepts both, and `*offset + *offset` compiles silently. Instead:
//!
//! - **Affine pairs (`Offset` + `Len` → `Offset`, `Offset - Offset` → `Len`)**: positions and
//!   displacements are distinct types, just like `Instant` vs `Duration`. `ByteOffset + ByteOffset`
//!   is a compile error; `ByteOffset + ByteLen` yields `ByteOffset`; `ByteOffset - ByteOffset`
//!   yields `ByteLen`.
//! - **Quantities (`Count`, `Capacity`, `Stride`)**: additive scalars with explicit `::new` /
//!   `.get()` and checked/saturating arithmetic, never implicit `From<usize>`.
//! - **Opaque identifiers (`Port`, `LineNo`, `ColNo`)**: equality, ordering, and hashing only —
//!   no arithmetic at all.
//! - **Selective method delegation (`wrap ... delegate { ... }`)**: Kotlin `by`-style forwarding
//!   of ONLY the methods that preserve the wrapper's invariant (plus nightly `#[feature(fn_delegation)]`
//!   `reuse Trait::{...} { self.0 }` for trait delegation). Read-only `Deref` is reserved strictly
//!   for transparent slice/view wrappers (`view`) whose borrowed target cannot break invariants.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::num::NonZeroUsize;
use core::ops::{Add, AddAssign, Range, Sub, SubAssign};

/// A transparent value distinguished by its tag. The tag requires no trait implementations.
///
/// ```
/// use blaze_kit::Newtype;
/// struct Customer;
/// type CustomerNumber = Newtype<u32, Customer>;
/// const FIRST: CustomerNumber = CustomerNumber::new(1);
/// assert_eq!(FIRST.get(), 1);
/// ```
#[repr(transparent)]
pub struct Newtype<T, Tag>(T, PhantomData<fn(Tag) -> Tag>);

impl<T, Tag> Newtype<T, Tag> {
    pub const fn new(value: T) -> Self {
        Self(value, PhantomData)
    }

    pub const fn get(self) -> T
    where
        T: Copy,
    {
        self.0
    }

    pub const fn inner(&self) -> &T {
        &self.0
    }

    pub fn into_inner(self) -> T {
        self.0
    }
}

impl<T: Clone, Tag> Clone for Newtype<T, Tag> {
    fn clone(&self) -> Self {
        Self::new(self.0.clone())
    }
}

impl<T: Copy, Tag> Copy for Newtype<T, Tag> {}

impl<T: PartialEq, Tag> PartialEq for Newtype<T, Tag> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T: Eq, Tag> Eq for Newtype<T, Tag> {}

impl<T: PartialOrd, Tag> PartialOrd for Newtype<T, Tag> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.0.partial_cmp(&other.0)
    }
}

impl<T: Ord, Tag> Ord for Newtype<T, Tag> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.cmp(&other.0)
    }
}

impl<T: Hash, Tag> Hash for Newtype<T, Tag> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl<T: Default, Tag> Default for Newtype<T, Tag> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: fmt::Debug, Tag> fmt::Debug for Newtype<T, Tag> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

impl<T: fmt::Display, Tag> fmt::Display for Newtype<T, Tag> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

// Mixed-width affine arithmetic for external declarations. Keep the magnitude
// unsigned until the destination range has been checked.
#[doc(hidden)]
pub mod affine {
    const fn resize_le<const N: usize>(mut src: &[u8]) -> [u8; N] {
        let mut bytes = [0; N];
        let mut dst: &mut [u8] = &mut bytes;
        while let (Some((byte, rest)), Some((slot, tail))) =
            (src.split_first(), dst.split_first_mut())
        {
            *slot = *byte;
            src = rest;
            dst = tail;
        }
        bytes
    }

    pub const fn shifted<const N: usize>(
        base: &[u8],
        amount: &[u8],
        room: &[u8],
        down: bool,
    ) -> Option<[u8; N]> {
        let amount = u128::from_le_bytes(resize_le(amount));
        if amount > u128::from_le_bytes(resize_le(room)) {
            return None;
        }
        let base = u128::from_le_bytes(resize_le(base));
        let bits = if down { base.wrapping_sub(amount) } else { base.wrapping_add(amount) };
        Some(resize_le(&bits.to_le_bytes()))
    }
}

/// Declare custom affine spaces, quantities, opaque values, delegating wrappers or views.
/// Arithmetic operators saturate at the result type's bounds. Use the checked
/// methods when overflow must be reported. For simple tags, see [`Newtype`].
#[macro_export]
macro_rules! newtype {
    // 1. Affine space: Point + Delta + Span (Offset vs Len).
    (
        affine {
            $(#[$pmeta:meta])* $pvis:vis struct $point:ident($pty:ty);
            $(#[$dmeta:meta])* $dvis:vis struct $delta:ident($dty:ty);
            $(#[$smeta:meta])* $svis:vis struct $span:ident;
        }
    ) => {
        $(#[$pmeta])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
        #[repr(transparent)]
        $pvis struct $point($pty);

        $(#[$dmeta])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
        #[repr(transparent)]
        $dvis struct $delta($dty);

        $(#[$smeta])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
        $svis struct $span {
            start: $point,
            len: $delta,
        }

        impl $point {
            pub const ZERO: Self = Self(0);

            #[inline(always)]
            pub const fn new(raw: $pty) -> Self {
                Self(raw)
            }

            #[inline(always)]
            pub const fn get(self) -> $pty {
                self.0
            }

            #[inline(always)]
            pub fn as_usize(self) -> ::core::option::Option<usize> {
                usize::try_from(self.0).ok()
            }

            #[inline(always)]
            const fn shifted(self, len: $delta, subtract: bool) -> ::core::option::Option<Self> {
                let down = (len.0 < $delta::ZERO.0) != subtract;
                let bound = if down { <$pty>::MIN } else { <$pty>::MAX };
                match $crate::newtype::affine::shifted(
                    &self.0.to_le_bytes(),
                    &len.0.abs_diff(0).to_le_bytes(),
                    &self.0.abs_diff(bound).to_le_bytes(),
                    down,
                ) {
                    ::core::option::Option::Some(bytes) =>
                        ::core::option::Option::Some(Self(<$pty>::from_le_bytes(bytes))),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub const fn checked_add(self, len: $delta) -> ::core::option::Option<Self> {
                self.shifted(len, false)
            }

            #[inline(always)]
            pub const fn saturating_add(self, len: $delta) -> Self {
                match self.checked_add(len) {
                    ::core::option::Option::Some(v) => v,
                    ::core::option::Option::None if len.0 < $delta::ZERO.0 => Self(<$pty>::MIN),
                    ::core::option::Option::None => Self(<$pty>::MAX),
                }
            }

            #[inline(always)]
            pub const fn checked_sub(self, len: $delta) -> ::core::option::Option<Self> {
                self.shifted(len, true)
            }

            #[inline(always)]
            pub const fn checked_diff(self, earlier: Self) -> ::core::option::Option<$delta> {
                let negative = self.0 < earlier.0;
                let bound = if negative { <$dty>::MIN } else { <$dty>::MAX };
                match $crate::newtype::affine::shifted(
                    &[],
                    &self.0.abs_diff(earlier.0).to_le_bytes(),
                    &bound.abs_diff(0).to_le_bytes(),
                    negative,
                ) {
                    ::core::option::Option::Some(bytes) =>
                        ::core::option::Option::Some($delta(<$dty>::from_le_bytes(bytes))),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub const fn span(self, len: $delta) -> $span {
                $span { start: self, len }
            }
        }

        impl $delta {
            pub const ZERO: Self = Self(0);
            pub const ONE: Self = Self(1);

            #[inline(always)]
            pub const fn new(raw: $dty) -> Self {
                Self(raw)
            }

            #[inline(always)]
            pub const fn get(self) -> $dty {
                self.0
            }

            #[inline(always)]
            pub const fn is_zero(self) -> bool {
                self.0 == 0
            }

            #[inline(always)]
            pub fn as_usize(self) -> ::core::option::Option<usize> {
                usize::try_from(self.0).ok()
            }

            #[inline(always)]
            pub const fn checked_add(self, rhs: Self) -> ::core::option::Option<Self> {
                match self.0.checked_add(rhs.0) {
                    ::core::option::Option::Some(v) => ::core::option::Option::Some(Self(v)),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub const fn saturating_add(self, rhs: Self) -> Self {
                Self(self.0.saturating_add(rhs.0))
            }

            #[inline(always)]
            pub const fn checked_sub(self, rhs: Self) -> ::core::option::Option<Self> {
                match self.0.checked_sub(rhs.0) {
                    ::core::option::Option::Some(v) => ::core::option::Option::Some(Self(v)),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub const fn saturating_sub(self, rhs: Self) -> Self {
                Self(self.0.saturating_sub(rhs.0))
            }

            #[inline(always)]
            pub const fn checked_mul(self, factor: $dty) -> ::core::option::Option<Self> {
                match self.0.checked_mul(factor) {
                    ::core::option::Option::Some(v) => ::core::option::Option::Some(Self(v)),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }
        }

        impl ::core::ops::Add<$delta> for $point {
            type Output = $point;
            #[inline(always)]
            #[track_caller]
            fn add(self, rhs: $delta) -> $point {
                self.saturating_add(rhs)
            }
        }

        impl ::core::ops::AddAssign<$delta> for $point {
            #[inline(always)]
            #[track_caller]
            fn add_assign(&mut self, rhs: $delta) {
                *self = *self + rhs;
            }
        }

        impl ::core::ops::Sub<$delta> for $point {
            type Output = $point;
            #[inline(always)]
            #[track_caller]
            fn sub(self, rhs: $delta) -> $point {
                match self.checked_sub(rhs) {
                    ::core::option::Option::Some(value) => value,
                    ::core::option::Option::None if rhs < $delta::ZERO => Self(<$pty>::MAX),
                    ::core::option::Option::None => Self(<$pty>::MIN),
                }
            }
        }

        impl ::core::ops::SubAssign<$delta> for $point {
            #[inline(always)]
            #[track_caller]
            fn sub_assign(&mut self, rhs: $delta) {
                *self = *self - rhs;
            }
        }

        impl ::core::ops::Sub<$point> for $point {
            type Output = $delta;
            #[inline(always)]
            #[track_caller]
            fn sub(self, earlier: $point) -> $delta {
                match self.checked_diff(earlier) {
                    ::core::option::Option::Some(value) => value,
                    ::core::option::Option::None if self < earlier => $delta(<$dty>::MIN),
                    ::core::option::Option::None => $delta(<$dty>::MAX),
                }
            }
        }

        impl ::core::ops::Add<$delta> for $delta {
            type Output = $delta;
            #[inline(always)]
            #[track_caller]
            fn add(self, rhs: $delta) -> $delta {
                self.saturating_add(rhs)
            }
        }

        impl ::core::ops::AddAssign<$delta> for $delta {
            #[inline(always)]
            #[track_caller]
            fn add_assign(&mut self, rhs: $delta) {
                *self = *self + rhs;
            }
        }

        impl ::core::ops::Sub<$delta> for $delta {
            type Output = $delta;
            #[inline(always)]
            #[track_caller]
            fn sub(self, rhs: $delta) -> $delta {
                self.saturating_sub(rhs)
            }
        }

        impl ::core::ops::SubAssign<$delta> for $delta {
            #[inline(always)]
            #[track_caller]
            fn sub_assign(&mut self, rhs: $delta) {
                *self = *self - rhs;
            }
        }

        impl $span {
            pub const EMPTY: Self = Self { start: $point::ZERO, len: $delta::ZERO };

            #[inline(always)]
            pub const fn new(start: $point, len: $delta) -> Self {
                Self { start, len }
            }

            #[inline(always)]
            pub const fn between(start: $point, end: $point) -> ::core::option::Option<Self> {
                match end.checked_diff(start) {
                    ::core::option::Option::Some(len) => ::core::option::Option::Some(Self { start, len }),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub const fn start(self) -> $point {
                self.start
            }

            #[inline(always)]
            pub const fn len(self) -> $delta {
                self.len
            }

            #[inline(always)]
            pub const fn is_empty(self) -> bool {
                self.len.is_zero()
            }

            #[inline(always)]
            pub const fn end(self) -> ::core::option::Option<$point> {
                self.start.checked_add(self.len)
            }

            #[inline(always)]
            pub const fn contains(self, pos: $point) -> bool {
                match self.end() {
                    ::core::option::Option::Some(end) => pos.0 >= self.start.0 && pos.0 < end.0,
                    ::core::option::Option::None => false,
                }
            }

            #[inline(always)]
            pub fn range(self) -> ::core::option::Option<::core::ops::Range<usize>> {
                let start = self.start.as_usize()?;
                let end = self.end()?.as_usize()?;
                ::core::option::Option::Some(start..end)
            }

            #[inline(always)]
            pub fn slice<'a, T>(self, buf: &'a [T]) -> ::core::option::Option<&'a [T]> {
                buf.get(self.range()?)
            }
        }

        impl ::core::fmt::Debug for $point {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::write!(f, "{}({})", ::core::stringify!($point), self.0)
            }
        }

        impl ::core::fmt::Display for $point {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::fmt::Display::fmt(&self.0, f)
            }
        }

        impl ::core::fmt::Debug for $delta {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::write!(f, "{}({})", ::core::stringify!($delta), self.0)
            }
        }

        impl ::core::fmt::Display for $delta {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::fmt::Display::fmt(&self.0, f)
            }
        }

        impl ::core::fmt::Debug for $span {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::write!(f, "{}({}..+{})", ::core::stringify!($span), self.start.0, self.len.0)
            }
        }
    };

    // 2. Additive quantity newtype (Count, Capacity, Stride, etc.).
    (
        quantity $(#[$meta:meta])* $vis:vis struct $name:ident($ty:ty);
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
        #[repr(transparent)]
        $vis struct $name($ty);

        impl $name {
            pub const ZERO: Self = Self(0);
            pub const ONE: Self = Self(1);

            #[inline(always)]
            pub const fn new(raw: $ty) -> Self {
                Self(raw)
            }

            #[inline(always)]
            pub const fn get(self) -> $ty {
                self.0
            }

            #[inline(always)]
            pub const fn is_zero(self) -> bool {
                self.0 == 0
            }

            #[inline(always)]
            pub fn as_usize(self) -> ::core::option::Option<usize> {
                usize::try_from(self.0).ok()
            }

            #[inline(always)]
            pub const fn checked_add(self, rhs: Self) -> ::core::option::Option<Self> {
                match self.0.checked_add(rhs.0) {
                    ::core::option::Option::Some(v) => ::core::option::Option::Some(Self(v)),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub const fn saturating_add(self, rhs: Self) -> Self {
                Self(self.0.saturating_add(rhs.0))
            }

            #[inline(always)]
            pub const fn checked_sub(self, rhs: Self) -> ::core::option::Option<Self> {
                match self.0.checked_sub(rhs.0) {
                    ::core::option::Option::Some(v) => ::core::option::Option::Some(Self(v)),
                    ::core::option::Option::None => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub const fn saturating_sub(self, rhs: Self) -> Self {
                Self(self.0.saturating_sub(rhs.0))
            }
        }

        impl ::core::ops::Add for $name {
            type Output = Self;
            #[inline(always)]
            #[track_caller]
            fn add(self, rhs: Self) -> Self {
                self.saturating_add(rhs)
            }
        }

        impl ::core::ops::AddAssign for $name {
            #[inline(always)]
            #[track_caller]
            fn add_assign(&mut self, rhs: Self) {
                *self = *self + rhs;
            }
        }

        impl ::core::ops::Sub for $name {
            type Output = Self;
            #[inline(always)]
            #[track_caller]
            fn sub(self, rhs: Self) -> Self {
                self.saturating_sub(rhs)
            }
        }

        impl ::core::ops::SubAssign for $name {
            #[inline(always)]
            #[track_caller]
            fn sub_assign(&mut self, rhs: Self) {
                *self = *self - rhs;
            }
        }

        impl ::core::fmt::Debug for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::write!(f, "{}({})", ::core::stringify!($name), self.0)
            }
        }

        impl ::core::fmt::Display for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::fmt::Display::fmt(&self.0, f)
            }
        }
    };

    // 3. Opaque non-arithmetic newtype (Port, Epoch, LineNo, Generation, etc.).
    (
        opaque $(#[$meta:meta])* $vis:vis struct $name:ident($ty:ty);
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(transparent)]
        $vis struct $name($ty);

        impl $name {
            #[inline(always)]
            pub const fn new(raw: $ty) -> Self {
                Self(raw)
            }

            #[inline(always)]
            pub const fn get(self) -> $ty {
                self.0
            }
        }

        impl ::core::fmt::Debug for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::write!(f, "{}({})", ::core::stringify!($name), self.0)
            }
        }

        impl ::core::fmt::Display for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::fmt::Display::fmt(&self.0, f)
            }
        }
    };

    // 4. Kotlin `by`-style selective method delegation on a wrapper newtype (never leaks DerefMut).
    (
        wrap $(#[$meta:meta])* $vis:vis struct $name:ident($inner:ty) {
            delegate {
                $(
                    $mvis:vis fn $mname:ident(&self $(, $arg:ident : $aty:ty)*) $(-> $ret:ty)?;
                )*
            }
        }
    ) => {
        $(#[$meta])*
        #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        #[repr(transparent)]
        $vis struct $name($inner);

        impl $name {
            #[inline(always)]
            $vis const fn new(inner: $inner) -> Self {
                Self(inner)
            }

            #[inline(always)]
            $vis const fn inner(&self) -> &$inner {
                &self.0
            }

            #[inline(always)]
            $vis fn into_inner(self) -> $inner {
                self.0
            }

            $(
                #[inline(always)]
                $mvis fn $mname(&self $(, $arg: $aty)*) $(-> $ret)? {
                    self.0.$mname($($arg),*)
                }
            )*
        }
    };

    // 5. Read-only transparent view wrapper (`Deref<Target = Inner>`, never `DerefMut`).
    (
        view $(#[$meta:meta])* $vis:vis struct $name:ident($inner:ty);
    ) => {
        $(#[$meta])*
        #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        #[repr(transparent)]
        $vis struct $name($inner);

        impl $name {
            #[inline(always)]
            $vis const fn new(inner: $inner) -> Self {
                Self(inner)
            }

            #[inline(always)]
            $vis fn into_inner(self) -> $inner {
                self.0
            }
        }

        impl ::core::ops::Deref for $name {
            type Target = $inner;
            #[inline(always)]
            fn deref(&self) -> &$inner {
                &self.0
            }
        }

        impl ::core::convert::AsRef<$inner> for $name {
            #[inline(always)]
            fn as_ref(&self) -> &$inner {
                &self.0
            }
        }
    };
}

// --- Built-in universal newtypes ---

/// Byte offset.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct ByteOffset(u64);

impl ByteOffset {
    pub const ZERO: Self = Self(0);

    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u64 {
        self.0
    }

    pub fn as_usize(self) -> Option<usize> {
        match usize::try_from(self.0) {
            Ok(value) => Some(value),
            Err(_) => None,
        }
    }

    pub const fn checked_add(self, rhs: ByteLen) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_add(self, rhs: ByteLen) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn checked_sub(self, rhs: ByteLen) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn checked_diff(self, earlier: Self) -> Option<ByteLen> {
        match self.0.checked_sub(earlier.0) {
            Some(value) => Some(ByteLen(value)),
            None => None,
        }
    }

    pub const fn span(self, len: ByteLen) -> ByteSpan {
        ByteSpan::new(self, len)
    }
}

impl Add<ByteLen> for ByteOffset {
    type Output = Self;

    fn add(self, rhs: ByteLen) -> Self {
        self.saturating_add(rhs)
    }
}

impl AddAssign<ByteLen> for ByteOffset {
    fn add_assign(&mut self, rhs: ByteLen) {
        *self = *self + rhs;
    }
}

impl Sub<ByteLen> for ByteOffset {
    type Output = Self;

    fn sub(self, rhs: ByteLen) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl SubAssign<ByteLen> for ByteOffset {
    fn sub_assign(&mut self, rhs: ByteLen) {
        *self = *self - rhs;
    }
}

impl Sub for ByteOffset {
    type Output = ByteLen;

    fn sub(self, earlier: Self) -> ByteLen {
        ByteLen(self.0.saturating_sub(earlier.0))
    }
}

impl fmt::Debug for ByteOffset {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ByteOffset({})", self.0)
    }
}

impl fmt::Display for ByteOffset {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Byte length.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct ByteLen(u64);

impl ByteLen {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u64 {
        self.0
    }

    pub fn as_usize(self) -> Option<usize> {
        match usize::try_from(self.0) {
            Ok(value) => Some(value),
            Err(_) => None,
        }
    }

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }

    pub const fn checked_mul(self, factor: u64) -> Option<Self> {
        match self.0.checked_mul(factor) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }
}

impl Add for ByteLen {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.saturating_add(rhs)
    }
}

impl AddAssign for ByteLen {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for ByteLen {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self.saturating_sub(rhs)
    }
}

impl SubAssign for ByteLen {
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl fmt::Debug for ByteLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ByteLen({})", self.0)
    }
}

impl fmt::Display for ByteLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Half-open byte span `[start, start + len)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct ByteSpan {
    start: ByteOffset,
    len: ByteLen,
}

impl ByteSpan {
    pub const EMPTY: Self = Self::new(ByteOffset::ZERO, ByteLen::ZERO);

    pub const fn new(start: ByteOffset, len: ByteLen) -> Self {
        Self { start, len }
    }

    pub const fn between(start: ByteOffset, end: ByteOffset) -> Option<Self> {
        match end.checked_diff(start) {
            Some(len) => Some(Self::new(start, len)),
            None => None,
        }
    }

    pub const fn start(self) -> ByteOffset {
        self.start
    }

    pub const fn len(self) -> ByteLen {
        self.len
    }

    pub const fn is_empty(self) -> bool {
        self.len.is_zero()
    }

    pub const fn end(self) -> Option<ByteOffset> {
        self.start.checked_add(self.len)
    }

    pub const fn contains(self, pos: ByteOffset) -> bool {
        match self.end() {
            Some(end) => pos.0 >= self.start.0 && pos.0 < end.0,
            None => false,
        }
    }

    pub fn range(self) -> Option<Range<usize>> {
        Some(self.start.as_usize()?..self.end()?.as_usize()?)
    }

    pub fn slice<T>(self, buf: &[T]) -> Option<&[T]> {
        buf.get(self.range()?)
    }
}

impl fmt::Debug for ByteSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ByteSpan({}..+{})", self.start.0, self.len.0)
    }
}

/// Item-relative UTF-8 byte offset.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct TextOffset(u32);

impl TextOffset {
    pub const ZERO: Self = Self(0);

    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u32 {
        self.0
    }

    pub fn as_usize(self) -> Option<usize> {
        Some(blaze_int::idx(self.0))
    }

    pub const fn checked_add(self, rhs: TextLen) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_add(self, rhs: TextLen) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn checked_sub(self, rhs: TextLen) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn checked_diff(self, earlier: Self) -> Option<TextLen> {
        match self.0.checked_sub(earlier.0) {
            Some(value) => Some(TextLen(value)),
            None => None,
        }
    }

    pub const fn span(self, len: TextLen) -> TextSpan {
        TextSpan::new(self, len)
    }
}

impl Add<TextLen> for TextOffset {
    type Output = Self;

    fn add(self, rhs: TextLen) -> Self {
        self.saturating_add(rhs)
    }
}

impl AddAssign<TextLen> for TextOffset {
    fn add_assign(&mut self, rhs: TextLen) {
        *self = *self + rhs;
    }
}

impl Sub<TextLen> for TextOffset {
    type Output = Self;

    fn sub(self, rhs: TextLen) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl SubAssign<TextLen> for TextOffset {
    fn sub_assign(&mut self, rhs: TextLen) {
        *self = *self - rhs;
    }
}

impl Sub for TextOffset {
    type Output = TextLen;

    fn sub(self, earlier: Self) -> TextLen {
        TextLen(self.0.saturating_sub(earlier.0))
    }
}

impl fmt::Debug for TextOffset {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TextOffset({})", self.0)
    }
}

impl fmt::Display for TextOffset {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Item-relative UTF-8 byte length.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct TextLen(u32);

impl TextLen {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u32 {
        self.0
    }

    pub fn as_usize(self) -> Option<usize> {
        Some(blaze_int::idx(self.0))
    }

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }

    pub const fn checked_mul(self, factor: u32) -> Option<Self> {
        match self.0.checked_mul(factor) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }
}

impl Add for TextLen {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.saturating_add(rhs)
    }
}

impl AddAssign for TextLen {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for TextLen {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self.saturating_sub(rhs)
    }
}

impl SubAssign for TextLen {
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl fmt::Debug for TextLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TextLen({})", self.0)
    }
}

impl fmt::Display for TextLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Half-open text span `[start, start + len)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct TextSpan {
    start: TextOffset,
    len: TextLen,
}

impl TextSpan {
    pub const EMPTY: Self = Self::new(TextOffset::ZERO, TextLen::ZERO);

    pub const fn new(start: TextOffset, len: TextLen) -> Self {
        Self { start, len }
    }

    pub const fn between(start: TextOffset, end: TextOffset) -> Option<Self> {
        match end.checked_diff(start) {
            Some(len) => Some(Self::new(start, len)),
            None => None,
        }
    }

    pub const fn start(self) -> TextOffset {
        self.start
    }

    pub const fn len(self) -> TextLen {
        self.len
    }

    pub const fn is_empty(self) -> bool {
        self.len.is_zero()
    }

    pub const fn end(self) -> Option<TextOffset> {
        self.start.checked_add(self.len)
    }

    pub const fn contains(self, pos: TextOffset) -> bool {
        match self.end() {
            Some(end) => pos.0 >= self.start.0 && pos.0 < end.0,
            None => false,
        }
    }

    pub fn range(self) -> Option<Range<usize>> {
        Some(self.start.as_usize()?..self.end()?.as_usize()?)
    }

    pub fn slice<T>(self, buf: &[T]) -> Option<&[T]> {
        buf.get(self.range()?)
    }
}

impl fmt::Debug for TextSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TextSpan({}..+{})", self.start.0, self.len.0)
    }
}

/// Non-negative item count.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct Count(u64);

impl Count {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub const fn new(raw: u64) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u64 {
        self.0
    }

    pub fn as_usize(self) -> Option<usize> {
        match usize::try_from(self.0) {
            Ok(value) => Some(value),
            Err(_) => None,
        }
    }

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl Add for Count {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.saturating_add(rhs)
    }
}

impl AddAssign for Count {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Count {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self.saturating_sub(rhs)
    }
}

impl SubAssign for Count {
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl fmt::Debug for Count {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Count({})", self.0)
    }
}

impl fmt::Display for Count {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Pre-allocated element capacity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct Capacity(usize);

impl Capacity {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub const fn new(raw: usize) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> usize {
        self.0
    }

    pub fn as_usize(self) -> Option<usize> {
        Some(self.0)
    }

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl Add for Capacity {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.saturating_add(rhs)
    }
}

impl AddAssign for Capacity {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Capacity {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self.saturating_sub(rhs)
    }
}

impl SubAssign for Capacity {
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl fmt::Debug for Capacity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Capacity({})", self.0)
    }
}

impl fmt::Display for Capacity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Fixed element stride in bytes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct Stride(usize);

impl Stride {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub const fn new(raw: usize) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> usize {
        self.0
    }

    pub fn as_usize(self) -> Option<usize> {
        Some(self.0)
    }

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(value) => Some(Self(value)),
            None => None,
        }
    }

    pub const fn saturating_sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl Add for Stride {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.saturating_add(rhs)
    }
}

impl AddAssign for Stride {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Stride {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self.saturating_sub(rhs)
    }
}

impl SubAssign for Stride {
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl fmt::Debug for Stride {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Stride({})", self.0)
    }
}

impl fmt::Display for Stride {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// TCP/UDP network port number.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Port(u16);

impl Port {
    pub const fn new(raw: u16) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u16 {
        self.0
    }
}

impl fmt::Debug for Port {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Port({})", self.0)
    }
}

impl fmt::Display for Port {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// One-based source line number for display.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct LineNo(u32);

impl LineNo {
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u32 {
        self.0
    }
}

impl fmt::Debug for LineNo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "LineNo({})", self.0)
    }
}

impl fmt::Display for LineNo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// One-based source column number for display.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct ColNo(u32);

impl ColNo {
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    pub const fn get(self) -> u32 {
        self.0
    }
}

impl fmt::Debug for ColNo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ColNo({})", self.0)
    }
}

impl fmt::Display for ColNo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// Power-of-two byte alignment, validated once at construction (`correct-by-construction`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Alignment(NonZeroUsize);

impl Alignment {
    pub const ONE: Self = Self(NonZeroUsize::MIN);

    /// Construct an alignment if `bytes` is a power of two (`1, 2, 4, 8, ...`).
    #[inline(always)]
    pub const fn new(bytes: usize) -> Option<Self> {
        if bytes.is_power_of_two() {
            match NonZeroUsize::new(bytes) {
                Some(nz) => Some(Self(nz)),
                None => None,
            }
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn get(self) -> usize {
        self.0.get()
    }

    /// True if `offset` is a multiple of this alignment.
    #[inline(always)]
    pub const fn is_aligned(self, offset: ByteOffset) -> bool {
        (offset.get() & (blaze_int::Cast::<usize, u64>::widen(self.0.get()) - 1)) == 0
    }

    /// Round `offset` up to the next multiple of this alignment, or `None` on overflow.
    #[inline(always)]
    pub const fn align_up(self, offset: ByteOffset) -> Option<ByteOffset> {
        let mask = blaze_int::Cast::<usize, u64>::widen(self.0.get()) - 1;
        match offset.get().checked_add(mask) {
            Some(v) => Some(ByteOffset::new(v & !mask)),
            None => None,
        }
    }

    /// Padding needed to advance `offset` to the next multiple of this alignment.
    #[inline(always)]
    pub const fn padding_for(self, offset: ByteOffset) -> Option<ByteLen> {
        match self.align_up(offset) {
            Some(aligned) => aligned.checked_diff(offset),
            None => None,
        }
    }
}

impl core::fmt::Debug for Alignment {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Alignment({})", self.0.get())
    }
}

impl core::fmt::Display for Alignment {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.0.get(), f)
    }
}

#[cfg(test)]
mod tests {
    #![forbid(unsafe_code)]

    use core::fmt;

    use super::{Alignment, ByteLen, ByteOffset, ByteSpan, Count, Newtype, Port, TextLen, TextOffset};

    struct Label;
    type NonEmptyLabel = Newtype<&'static str, Label>;

    impl Newtype<&'static str, Label> {
        fn len(&self) -> usize {
            self.inner().len()
        }

        fn is_empty(&self) -> bool {
            self.inner().is_empty()
        }

        fn as_bytes(&self) -> &[u8] {
            self.inner().as_bytes()
        }
    }

    struct ReadOnly;
    type ReadOnlyTag = Newtype<&'static str, ReadOnly>;

    impl core::ops::Deref for Newtype<&'static str, ReadOnly> {
        type Target = &'static str;

        fn deref(&self) -> &Self::Target {
            self.inner()
        }
    }

    impl AsRef<&'static str> for Newtype<&'static str, ReadOnly> {
        fn as_ref(&self) -> &&'static str {
            self.inner()
        }
    }

    newtype! {
        affine {
            struct TinyOffset(u8);
            struct WideDelta(i16);
            struct TinySpan;
        }
    }

    newtype! {
        affine {
            struct WideOffset(i16);
            struct TinyDelta(u8);
            struct WideSpan;
        }
    }

    #[test]
    fn mixed_width_affine_arithmetic_never_truncates() {
        let p = TinyOffset::new(1);
        let large = WideDelta::new(256);
        assert_eq!(p.checked_add(large), None);
        assert_eq!(p.checked_sub(large), None);
        assert_eq!(p.saturating_add(large), TinyOffset::new(255));
        assert_eq!(p.checked_add(WideDelta::new(-1)), Some(TinyOffset::ZERO));
        assert_eq!(p.checked_add(WideDelta::new(i16::MIN)), None);
        assert_eq!(p.saturating_add(WideDelta::new(i16::MIN)), TinyOffset::ZERO);
        assert_eq!(p.span(large).slice(b"abc"), None);
        let low = WideOffset::new(-1);
        assert_eq!(WideOffset::new(254).checked_diff(low), Some(TinyDelta::new(255)));
        assert_eq!(WideSpan::between(low, WideOffset::new(255)), None);
        assert_eq!(low.checked_diff(WideOffset::ZERO), None);
    }

    #[test]
    fn transparent_tags_and_named_units() {
        struct Other;
        // These implementations would overlap if tags did not distinguish types.
        trait Tagged {}
        impl Tagged for Newtype<u64, Label> {}
        impl Tagged for Newtype<u64, Other> {}
        fn tagged(_: impl Tagged) {}
        const VALUE: Newtype<u64, Label> = Newtype::new(9);
        const RAW: u64 = VALUE.get();
        tagged(VALUE);
        tagged(Newtype::<u64, Other>::new(RAW));
        assert_eq!(core::mem::size_of_val(&VALUE), core::mem::size_of::<u64>());
        assert_eq!(VALUE.into_inner(), RAW);
        assert_eq!(Count::ZERO - Count::ONE, Count::ZERO);
        assert_eq!(ByteOffset::new(u64::MAX) + ByteLen::ONE, ByteOffset::new(u64::MAX));
        assert_eq!(TextOffset::new(u32::MAX).span(TextLen::ONE).slice(b"abc"), None);
    }

    #[test]
    fn named_unit_formatting() -> fmt::Result {
        use core::fmt::Write;
        struct Expected(&'static str);
        impl Write for Expected {
            fn write_str(&mut self, text: &str) -> fmt::Result {
                self.0 = self.0.strip_prefix(text).ok_or(fmt::Error)?;
                Ok(())
            }
        }
        let mut expected = Expected("ByteOffset(10) 6 TextSpan(1..+1) Port(80)");
        write!(
            expected,
            "{:?} {} {:?} {:?}",
            ByteOffset::new(10),
            ByteLen::new(6),
            TextOffset::new(1).span(TextLen::ONE),
            Port::new(80),
        )?;
        assert!(expected.0.is_empty());
        Ok(())
    }

    #[test]
    fn affine_offset_len_span_algebra() {
        let base = ByteOffset::new(10);
        let len = ByteLen::new(6);
        let end = base + len;
        assert_eq!(end, ByteOffset::new(16));
        assert_eq!(end - base, len);
        assert_eq!(end - len, base);
        assert_eq!(len + ByteLen::new(4), ByteLen::new(10));

        let span = base.span(len);
        assert_eq!(span.end(), Some(end));
        assert!(span.contains(ByteOffset::new(10)));
        assert!(span.contains(ByteOffset::new(15)));
        assert!(!span.contains(ByteOffset::new(16)));
        let buf = b"0123456789abcdef0123";
        assert_eq!(span.slice(buf), Some(&b"abcdef"[..]));
        assert_eq!(ByteSpan::between(base, end), Some(span));
        assert_eq!(ByteSpan::between(end, base), None);
    }

    #[test]
    fn alignment_power_of_two_and_padding() {
        assert_eq!(Alignment::new(0), None);
        assert_eq!(Alignment::new(3), None);
        let Some(a8) = Alignment::new(8) else { panic!("8 is a power of two") };
        assert!(a8.is_aligned(ByteOffset::new(16)));
        assert!(!a8.is_aligned(ByteOffset::new(13)));
        assert_eq!(a8.align_up(ByteOffset::new(13)), Some(ByteOffset::new(16)));
        assert_eq!(a8.padding_for(ByteOffset::new(13)), Some(ByteLen::new(3)));
    }

    #[test]
    fn selective_delegation_and_readonly_view() {
        let lbl = NonEmptyLabel::new("blaze");
        assert_eq!(lbl.len(), 5);
        assert!(!lbl.is_empty());
        assert_eq!(lbl.as_bytes(), b"blaze");

        let tag = ReadOnlyTag::new("v2");
        assert_eq!(*tag, "v2");
        assert_eq!(*tag.as_ref(), "v2");
    }
}
