//! Compile-time reflection & derive bridge (`bstd::comptime`).
//!
//! When compiled by Blaze (`cfg(blaze)`), version-gated helpers dispatch to native compile-time
//! reflection (`blaze_comptime`) with zero proc-macro crate or token-stream serialization overhead.
//! Under interim `cargo`/`rustc` builds (`cfg(not(blaze))`), the exact same API works cleanly via
//! `core::mem::discriminant` and declarative macros so crates stay single-source across both builders.

use core::hash::{Hash as _, Hasher as _};

/// True when compiled by Blaze with native comptime reflection enabled.
pub const IS_BLAZE_COMPTIME: bool = cfg!(blaze);

/// Minimum Blaze compiler major version supporting native comptime reflection derives.
pub const BLAZE_COMPTIME_MIN_VERSION: u32 = 2;

/// Compact deterministic 64-bit discriminant tag of any enum value without hand-writing a
/// variant-by-variant `match` table (`blaze::hand_written_derivable`).
#[inline]
pub fn discriminant_tag<T>(value: &T) -> u64 {
    struct Fnv(u64);
    impl core::hash::Hasher for Fnv {
        #[inline]
        fn finish(&self) -> u64 {
            let mut x = self.0;
            x ^= x >> 30;
            x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
            x ^= x >> 27;
            x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
            x ^ (x >> 31)
        }
        #[inline]
        fn write(&mut self, bytes: &[u8]) {
            let mut h = self.0;
            for &b in bytes {
                h = h.wrapping_mul(0x0100_0000_01B3) ^ u64::from(b);
            }
            self.0 = h;
        }
    }
    let mut h = Fnv(0xCBF2_9CE4_8422_2325);
    core::mem::discriminant(value).hash(&mut h);
    h.finish()
}

/// Trait for types that expose a dense, zero-boilerplate variant tag (`u16`) without a
/// proc-macro crate. Under `cfg(blaze)`, Blaze's comptime reflection can synthesize this;
/// under both builders, [`crate::enum_tags!`] generates it at compile time with zero proc macros.
pub trait TaggedEnum {
    const VARIANT_COUNT: usize;
    fn tag(&self) -> u16;
    fn variant_name(&self) -> &'static str;
}

/// Zero-proc-macro declarative derive for dense enum tags and names (`TaggedEnum`), keeping
/// `VARIANT_COUNT`, `tag()`, and `variant_name()` guaranteed in sync at compile time.
#[macro_export]
macro_rules! enum_tags {
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident {
            $( $(#[$vmeta:meta])* $variant:ident ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr(u16)]
        $vis enum $name {
            $( $(#[$vmeta])* $variant ),+
        }

        impl $crate::comptime::TaggedEnum for $name {
            const VARIANT_COUNT: usize = {
                let mut n = 0usize;
                $( let _ = stringify!($variant); n += 1; )+
                n
            };

            #[inline]
            fn tag(&self) -> u16 {
                *self as u16
            }

            #[inline]
            fn variant_name(&self) -> &'static str {
                match self {
                    $( $name::$variant => stringify!($variant) ),+
                }
            }
        }
    };
}

/// Zero-proc-macro declarative macro that generates `From<Inner>` for each single-payload
/// variant of an enum without hand-writing repetitive `impl From<...> for ...` blocks.
///
/// The canonical definition lives in [`blaze_own::enum_from!`] so leaf crates can use it without
/// depending on `blaze-std`. Use [`crate::define_union!`] when defining a concrete closed
/// error/value union enum (which also generates `Display`, `Error`, `narrow`, and `widen_into`),
/// and `bstd::enum_from!` for enums with lifetimes, generics, `where` clauses, or mixed
/// unit/struct variants.
///
/// # Examples
/// ```ignore
/// bstd::enum_from!(AppError { Io(IoErr), Parse(ParseErr) });
/// bstd::enum_from!(<'a, T: Copy> GenericErr<'a, T> { Borrowed(&'a str), Val(T) });
/// ```
pub use blaze_own::enum_from;

#[doc(hidden)]
pub mod __enum_from_reexport {
    pub use blaze_own::enum_from;
}

/// Crate-root forwarding alias for [`blaze_own::enum_from!`] so `bstd::enum_from!` and
/// `crate::enum_from!` keep working identically across the crate and its dependents.
#[macro_export]
macro_rules! enum_from {
    ($($tt:tt)*) => {
        $crate::comptime::__enum_from_reexport::enum_from!($($tt)*);
    };
}

#[cfg(test)]
mod enum_from_tests {
    #[derive(Debug, PartialEq, Eq)]
    struct Alpha(u32);
    #[derive(Debug, PartialEq, Eq)]
    struct Beta(u8);

    #[derive(Debug, PartialEq, Eq)]
    enum Simple {
        A(Alpha),
        B(Beta),
        Unit,
    }
    crate::enum_from!(Simple { A(Alpha), B(Beta) });

    #[derive(Debug, PartialEq, Eq)]
    enum Generic<'a, T> {
        Text(&'a str),
        Owned(T),
    }
    crate::enum_from!(<'a, T> Generic<'a, T> { Text(&'a str), Owned(T) });

    #[test]
    fn enum_from_generates_concrete_and_generic_impls() {
        let a: Simple = Alpha(7).into();
        let b: Simple = Beta(3).into();
        assert_eq!(a, Simple::A(Alpha(7)));
        assert_eq!(b, Simple::B(Beta(3)));
        assert_ne!(a, Simple::Unit);

        let t: Generic<'_, u64> = "hi".into();
        let o: Generic<'_, u64> = 42u64.into();
        assert_eq!(t, Generic::Text("hi"));
        assert_eq!(o, Generic::Owned(42));
    }
}
