//! [`RadixKey`]: a type whose values map one-to-one, and in order, onto fixed-width unsigned
//! integers, so it sorts by counting digits instead of comparing, and elements that compare
//! equal are the same value, so a stable sort and an unstable one give the same bytes.
//!
//! | type | image | order |
//! |---|---|---|
//! | `u8` .. `u128`, `usize` | itself | the integer's |
//! | `i8` .. `i128`, `isize` | its bits with the sign bit flipped | the integer's |
//! | `bool` | 0, 1 | `false < true` |
//! | `char` | its scalar value | `char`'s |
//! | `f32`, `f64` | its bits, all flipped when negative, else the sign bit set | `total_cmp`'s: `-NaN < -inf < .. < -0.0 < +0.0 < .. < +inf < +NaN` |
//! | `NonZero<_>` of the above | the integer's image | the integer's |
//! | `[K; N]`, `(A, ..)` up to four | the images end to end, the first most significant | lexicographic, as derived `Ord` is |
//! | an id over a `u32` | [`radix_key!`] | the id's own |
//!
//! # Why a marker trait, not reflection or plain data
//!
//! "Plain old data" is not the property: a `(key, payload)` struct with a hand-written `Ord`
//! on the key is plain data, and a stable sort of it is observably not an unstable one.
//! Reflection (`core::mem::type_info`) sees fields, not whether `Ord` is derived or written
//! by hand, so it cannot tell that struct from one whose order is all its fields; and it
//! panics the pinned compiler on tuples. The property is the type's promise, so it is a
//! trait: implemented here for the types whose order is known, and by a type's own crate,
//! with [`radix_key!`], where the author knows it.
//!
//! The trait is a `#[rustc_specialization_trait]`, as blaze-hash's `PlainKey` is, so the
//! generic front doors ([`sort_stable_in`](crate::sort_stable_in),
//! [`sort_unstable`](crate::sort_unstable)) take the radix path for these types without the
//! caller asking. Every impl is always applicable: no lifetime, no type parameter twice, bounds
//! only on other `RadixKey`s.

use core::cmp::Ordering;
use core::num::NonZero;

use blaze_own::Int;

use crate::plant::{self, Plant};

/// A type whose values have a fixed-width unsigned image that is one-to-one and preserves the
/// type's order, so it sorts by the image's digits.
///
/// The image is `BYTES` bytes wide. [`image`](RadixKey::image) gives its low 128 bits, all of
/// it when `BYTES <= 16`; [`byte`](RadixKey::byte) gives any byte of it (0 the least
/// significant) and [`cmp_image`](RadixKey::cmp_image) compares two whole images: the wider
/// keys override both.
///
/// The order a sort here gives is the images' order. For a type that is `Ord` it is `Ord`'s;
/// for `f32` and `f64`, which are not, it is `total_cmp`'s.
///
/// # Safety
///
/// An implementor promises, for every value of the type:
///
/// - the image is a pure function of the value. Every successful call to `image` or `byte`
///   must reflect the same image, even after a move, a copy to a different address or a
///   panic. The sorts count digits in one pass and scatter by them in another. A changed
///   digit could cause an out-of-bounds write or leave a slot uninitialized;
/// - two values have one image exactly when they are the same value, nothing about them told
///   apart by any code (so a stable and an unstable sort give the same bytes);
/// - where the type is `Ord`, `a.cmp(b)` is the images' order (so the front doors may sort an
///   `Ord` type by its images and call no `cmp`);
/// - `byte` and `cmp_image` agree with the image as their documentation says.
#[rustc_specialization_trait]
pub unsafe trait RadixKey: Copy {
    /// The image's width in bytes.
    const BYTES: usize;

    /// The image's low 128 bits; the whole image when `BYTES <= 16`.
    fn image(&self) -> u128;

    /// Byte `at` of the image, 0 the least significant. The built-in keys
    /// zero-extend the image for `at >= BYTES`.
    #[inline(always)]
    fn byte(&self, at: usize) -> u8 {
        if at < Self::BYTES && at < 16 {
            self.image().to_le_bytes().get(at).copied().unwrap_or(0)
        } else {
            0
        }
    }

    /// The order of the two whole images.
    #[inline(always)]
    fn cmp_image(&self, other: &Self) -> Ordering {
        self.image().cmp(&other.image())
    }
}

// SAFETY: zero-extension preserves the entire unsigned value and its order.
unsafe impl RadixKey for u8 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        u128::from(*self)
    }
}

// SAFETY: zero-extension preserves the entire unsigned value and its order.
unsafe impl RadixKey for u16 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        u128::from(*self)
    }
}

// SAFETY: zero-extension preserves the entire unsigned value and its order.
unsafe impl RadixKey for u32 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        u128::from(*self)
    }
}

// SAFETY: zero-extension preserves the entire unsigned value and its order.
unsafe impl RadixKey for u64 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        u128::from(*self)
    }
}

// SAFETY: zero-extension preserves the entire unsigned value and its order.
unsafe impl RadixKey for u128 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        *self
    }
}

// SAFETY: zero-extension preserves the entire unsigned value and its order.
unsafe impl RadixKey for usize {
    const BYTES: usize = size_of::<usize>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.widen_to::<u128>()
    }
}

#[inline(always)]
fn signed_image(bits: u128, width: u32) -> u128 {
    if plant::on(Plant::SignNotFlipped) { bits } else { bits ^ (1 << (width - 1)) }
}

// SAFETY: flipping the sign bit maps two’s complement to ordered offset binary.
unsafe impl RadixKey for i8 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = u8::from_ne_bytes(self.to_ne_bytes());
        signed_image(bits.image(), Self::BITS)
    }
}

// SAFETY: flipping the sign bit maps two’s complement to ordered offset binary.
unsafe impl RadixKey for i16 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = u16::from_ne_bytes(self.to_ne_bytes());
        signed_image(bits.image(), Self::BITS)
    }
}

// SAFETY: flipping the sign bit maps two’s complement to ordered offset binary.
unsafe impl RadixKey for i32 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = u32::from_ne_bytes(self.to_ne_bytes());
        signed_image(bits.image(), Self::BITS)
    }
}

// SAFETY: flipping the sign bit maps two’s complement to ordered offset binary.
unsafe impl RadixKey for i64 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = u64::from_ne_bytes(self.to_ne_bytes());
        signed_image(bits.image(), Self::BITS)
    }
}

// SAFETY: flipping the sign bit maps two’s complement to ordered offset binary.
unsafe impl RadixKey for i128 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = u128::from_ne_bytes(self.to_ne_bytes());
        signed_image(bits.image(), Self::BITS)
    }
}

// SAFETY: flipping the sign bit maps two’s complement to ordered offset binary.
unsafe impl RadixKey for isize {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = usize::from_ne_bytes(self.to_ne_bytes());
        signed_image(bits.image(), Self::BITS)
    }
}

// SAFETY: `false` is 0 and `true` is 1, in `bool`'s order.
unsafe impl RadixKey for bool {
    const BYTES: usize = 1;
    #[inline(always)]
    fn image(&self) -> u128 {
        u128::from(*self)
    }
}

// SAFETY: a `char` is its scalar value, and `char`'s order is that value's.
unsafe impl RadixKey for char {
    const BYTES: usize = 4;
    #[inline(always)]
    fn image(&self) -> u128 {
        u128::from(u32::from(*self))
    }
}

// SAFETY: this bijection preserves total_cmp, including signed zeros and NaN payloads.
unsafe impl RadixKey for f32 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = if plant::on(Plant::ZerosMerged) && *self == 0.0 { 0 } else { self.to_bits() };
        let sign = bits >> 31;
        u128::from(bits ^ (sign.wrapping_neg() | (1 << 31)))
    }
}

// SAFETY: this bijection preserves total_cmp, including signed zeros and NaN payloads.
unsafe impl RadixKey for f64 {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        let bits = if plant::on(Plant::ZerosMerged) && *self == 0.0 { 0 } else { self.to_bits() };
        let sign = bits >> 63;
        u128::from(bits ^ (sign.wrapping_neg() | (1 << 63)))
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<u8> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<u16> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<u32> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<u64> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<u128> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<usize> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<i8> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<i16> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<i32> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<i64> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<i128> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

// SAFETY: the underlying integer has the same order and identity.
unsafe impl RadixKey for NonZero<isize> {
    const BYTES: usize = size_of::<Self>();

    #[inline(always)]
    fn image(&self) -> u128 {
        self.get().image()
    }
}

/// `high`'s image above `low_bytes` bytes of `low`'s: the low 128 bits of the two end to end.
#[inline(always)]
fn join(high: u128, low_bytes: usize, low: u128) -> u128 {
    if low_bytes >= 16 { low } else { (high << (8 * low_bytes)) | low }
}

#[cfg(test)]
#[test]
fn a_wide_suffix_displaces_every_high_bit() {
    assert_eq!(join(1, 1usize << 29, 2), 2);
}

// SAFETY: the images end to end, each element's of `T::BYTES`, the first most significant:
// pure as each is; one to one, as each part is and the parts have fixed widths; and in the
// lexicographic order, which is the order of the concatenation, as `[T; N]`'s `Ord` is.
// `byte` reads the element that holds byte `at`, `cmp_image` compares element by element.
unsafe impl<T: RadixKey, const N: usize> RadixKey for [T; N] {
    const BYTES: usize = T::BYTES * N;

    #[inline(always)]
    fn image(&self) -> u128 {
        if T::BYTES == 0 {
            return 0;
        }
        let mut image = 0u128;
        for item in self {
            image = join(image, T::BYTES, item.image());
        }
        image
    }

    #[inline(always)]
    fn byte(&self, at: usize) -> u8 {
        // An empty array or a zero-width element has no image bytes.
        if T::BYTES == 0 || at >= Self::BYTES {
            return 0;
        }
        // With a nonzero width, at < N * T::BYTES implies at / T::BYTES < N.
        self.get(N - 1 - at / T::BYTES).map_or(0, |item| item.byte(at % T::BYTES))
    }

    #[inline]
    fn cmp_image(&self, other: &Self) -> Ordering {
        if size_of::<T>() == 0 {
            return Ordering::Equal;
        }
        for (a, b) in self.iter().zip(other) {
            match a.cmp_image(b) {
                Ordering::Equal => {}
                unequal @ (Ordering::Less | Ordering::Greater) => return unequal,
            }
        }
        Ordering::Equal
    }
}

// SAFETY: fixed-width concatenation preserves identity and lexicographic order.
unsafe impl<A: RadixKey> RadixKey for (A,) {
    const BYTES: usize = A::BYTES;

    #[inline(always)]
    fn image(&self) -> u128 {
        self.0.image()
    }

    #[inline(always)]
    fn byte(&self, at: usize) -> u8 {
        if at < A::BYTES {
            return self.0.byte(at);
        }
        0
    }

    #[inline]
    fn cmp_image(&self, other: &Self) -> Ordering {
        self.0.cmp_image(&other.0)
    }
}

// SAFETY: fixed-width concatenation preserves identity and lexicographic order.
unsafe impl<A: RadixKey, B: RadixKey> RadixKey for (A, B) {
    const BYTES: usize = A::BYTES + B::BYTES;

    #[inline(always)]
    fn image(&self) -> u128 {
        let image = self.0.image();
        join(image, B::BYTES, self.1.image())
    }

    #[inline(always)]
    fn byte(&self, at: usize) -> u8 {
        if at < B::BYTES {
            return self.1.byte(at);
        }
        let at = at - B::BYTES;
        if at < A::BYTES {
            return self.0.byte(at);
        }
        0
    }

    #[inline]
    fn cmp_image(&self, other: &Self) -> Ordering {
        self.0.cmp_image(&other.0)
            .then_with(|| self.1.cmp_image(&other.1))
    }
}

// SAFETY: fixed-width concatenation preserves identity and lexicographic order.
unsafe impl<A: RadixKey, B: RadixKey, C: RadixKey> RadixKey for (A, B, C) {
    const BYTES: usize = A::BYTES + B::BYTES + C::BYTES;

    #[inline(always)]
    fn image(&self) -> u128 {
        let image = self.0.image();
        let image = join(image, B::BYTES, self.1.image());
        join(image, C::BYTES, self.2.image())
    }

    #[inline(always)]
    fn byte(&self, at: usize) -> u8 {
        if at < C::BYTES {
            return self.2.byte(at);
        }
        let at = at - C::BYTES;
        if at < B::BYTES {
            return self.1.byte(at);
        }
        let at = at - B::BYTES;
        if at < A::BYTES {
            return self.0.byte(at);
        }
        0
    }

    #[inline]
    fn cmp_image(&self, other: &Self) -> Ordering {
        self.0.cmp_image(&other.0)
            .then_with(|| self.1.cmp_image(&other.1))
            .then_with(|| self.2.cmp_image(&other.2))
    }
}

// SAFETY: fixed-width concatenation preserves identity and lexicographic order.
unsafe impl<A: RadixKey, B: RadixKey, C: RadixKey, D: RadixKey> RadixKey for (A, B, C, D) {
    const BYTES: usize = A::BYTES + B::BYTES + C::BYTES + D::BYTES;

    #[inline(always)]
    fn image(&self) -> u128 {
        let image = self.0.image();
        let image = join(image, B::BYTES, self.1.image());
        let image = join(image, C::BYTES, self.2.image());
        join(image, D::BYTES, self.3.image())
    }

    #[inline(always)]
    fn byte(&self, at: usize) -> u8 {
        if at < D::BYTES {
            return self.3.byte(at);
        }
        let at = at - D::BYTES;
        if at < C::BYTES {
            return self.2.byte(at);
        }
        let at = at - C::BYTES;
        if at < B::BYTES {
            return self.1.byte(at);
        }
        let at = at - B::BYTES;
        if at < A::BYTES {
            return self.0.byte(at);
        }
        0
    }

    #[inline]
    fn cmp_image(&self, other: &Self) -> Ordering {
        self.0.cmp_image(&other.0)
            .then_with(|| self.1.cmp_image(&other.1))
            .then_with(|| self.2.cmp_image(&other.2))
            .then_with(|| self.3.cmp_image(&other.3))
    }
}

/// `RadixKey` for a type that is one integer key in order: a typed id over a `u32`, an index,
/// a timestamp. The `unsafe` is written at the call, as the promise is the caller's: the
/// expression is a pure function of the value, one-to-one, and the type's `Ord` (if any) is
/// the order of what it gives.
///
/// ```ignore
/// #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
/// struct FileId(u32);
/// blaze_sort::radix_key!(unsafe FileId => u32, |id| id.0);
/// ```
///
/// The crate that writes it turns on `#![feature(min_specialization)]`, as an impl of any
/// `#[rustc_specialization_trait]` asks.
#[macro_export]
macro_rules! radix_key {
    (unsafe $ty:ty => $inner:ty, |$value:ident| $image:expr) => {
        // SAFETY: the caller's promise, written `unsafe` at the macro: `$image` is pure and
        // one-to-one, and `$ty`'s order is `$inner`'s order of it.
        unsafe impl $crate::RadixKey for $ty {
            const BYTES: usize = <$inner as $crate::RadixKey>::BYTES;
            #[inline(always)]
            fn image(&self) -> u128 {
                let project = |$value: &$ty| -> $inner { $image };
                <$inner as $crate::RadixKey>::image(&project(self))
            }

            #[inline(always)]
            fn byte(&self, at: usize) -> u8 {
                let project = |$value: &$ty| -> $inner { $image };
                <$inner as $crate::RadixKey>::byte(&project(self), at)
            }

            #[inline(always)]
            fn cmp_image(&self, other: &Self) -> ::core::cmp::Ordering {
                let project = |$value: &$ty| -> $inner { $image };
                <$inner as $crate::RadixKey>::cmp_image(&project(self), &project(other))
            }
        }
    };
}
