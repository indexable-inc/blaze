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

/// Const byte-slice equality (zero indexing, `#![no_std]`).
#[inline]
const fn bytes_eq(mut a: &[u8], mut b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    while let (Some((&a0, ar)), Some((&b0, br))) = (a.split_first(), b.split_first()) {
        if a0 != b0 {
            return false;
        }
        a = ar;
        b = br;
    }
    true
}

/// Returns `true` iff every tag in `tags` is pairwise distinct (compile-time uniqueness guard
/// used by [`crate::vocab!`]).
pub const fn unique_tags(mut tags: &[&str]) -> bool {
    while let Some((&head, rest)) = tags.split_first() {
        let mut scan = rest;
        while let Some((&other, tail)) = scan.split_first() {
            if bytes_eq(head.as_bytes(), other.as_bytes()) {
                return false;
            }
            scan = tail;
        }
        tags = rest;
    }
    true
}

/// Zero-proc-macro closed-vocabulary enum macro (`bstd::vocab!`).
///
/// Generates a `#[repr(u16)]` fieldless enum with:
/// - `const ALL: &'static [Self]` and `const NAMES: &'static [&'static str]` (and `impl EnumVocab`),
/// - `const fn as_str(&self) -> &'static str` and `fn from_str(s: &str) -> Option<Self>`,
/// - `impl core::fmt::Display` and `impl TaggedEnum`,
/// - a compile-time `const _: () = assert!($crate::comptime::unique_tags(NAMES));` collision guard
///   so duplicate wire tags fail to compile immediately instead of silently shadowing an arm.
///
/// # Example
/// ```ignore
/// bstd::vocab! {
///     #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
///     pub enum TargetTriple {
///         MacArm64 => "aarch64-apple-darwin",
///         LinuxArm64 => "aarch64-unknown-linux-gnu",
///     }
/// }
/// ```
#[macro_export]
macro_rules! vocab {
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident {
            $( $(#[$vmeta:meta])* $variant:ident => $tag:literal ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr(u16)]
        $vis enum $name {
            $( $(#[$vmeta])* $variant ),+
        }

        impl $name {
            /// Every variant of this vocabulary in declaration order.
            pub const ALL: &'static [Self] = &[ $( Self::$variant ),+ ];

            /// Canonical wire strings in the same order as [`Self::ALL`].
            pub const NAMES: &'static [&'static str] = &[ $( $tag ),+ ];

            /// Returns the canonical wire string for this variant.
            #[inline]
            pub const fn as_str(&self) -> &'static str {
                match self {
                    $( Self::$variant => $tag ),+
                }
            }

            /// Parses a wire string into its exact vocabulary variant, if known.
            #[inline]
            pub fn from_str(s: &str) -> core::option::Option<Self> {
                match s {
                    $( $tag => core::option::Option::Some(Self::$variant), )+
                    _ => core::option::Option::None,
                }
            }
        }

        const _: () = assert!($crate::comptime::unique_tags($name::NAMES));

        impl $crate::reflect::EnumVocab for $name {
            const ALL: &'static [Self] = $name::ALL;
            const NAMES: &'static [&'static str] = $name::NAMES;
        }

        impl $crate::comptime::TaggedEnum for $name {
            const VARIANT_COUNT: usize = $name::ALL.len();

            #[inline]
            fn tag(&self) -> u16 {
                let mut idx: u16 = 0;
                $(
                    if matches!(self, Self::$variant) {
                        return idx;
                    }
                    idx += 1;
                )+
                idx
            }

            #[inline]
            fn variant_name(&self) -> &'static str {
                self.as_str()
            }
        }

        impl core::fmt::Display for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.write_str(self.as_str())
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
    struct Wrap<T>(T);

    #[derive(Debug, PartialEq, Eq)]
    enum Generic<'a, T> {
        Text(&'a str),
        Owned(Wrap<T>),
    }
    crate::enum_from!(<'a, T> Generic<'a, T> { Text(&'a str), Owned(Wrap<T>) });

    #[test]
    fn enum_from_generates_concrete_and_generic_impls() {
        let a: Simple = Alpha(7).into();
        let b: Simple = Beta(3).into();
        assert_eq!(a, Simple::A(Alpha(7)));
        assert_eq!(b, Simple::B(Beta(3)));
        assert_ne!(a, Simple::Unit);

        let t: Generic<'_, u64> = "hi".into();
        let o: Generic<'_, u64> = Wrap(42u64).into();
        assert_eq!(t, Generic::Text("hi"));
        assert_eq!(o, Generic::Owned(Wrap(42)));
    }

    crate::vocab! {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        enum CliFlag {
            EmitMir => "--emit-mir",
            NoOpt => "--no-opt",
            Target => "--target",
        }
    }

    #[test]
    fn vocab_lookup_round_trips_and_unique_tags_detects_collisions() {
        use crate::comptime::{TaggedEnum, unique_tags};
        use crate::reflect::EnumVocab;

        assert_eq!(<CliFlag as EnumVocab>::ALL, &[CliFlag::EmitMir, CliFlag::NoOpt, CliFlag::Target]);
        assert_eq!(<CliFlag as EnumVocab>::NAMES, &["--emit-mir", "--no-opt", "--target"]);
        assert_eq!(CliFlag::VARIANT_COUNT, 3);
        for (idx, (&v, &name)) in CliFlag::ALL.iter().zip(CliFlag::NAMES.iter()).enumerate() {
            assert_eq!(v.as_str(), name);
            assert_eq!(v.variant_name(), name);
            assert_eq!(v.tag(), idx as u16);
            assert_eq!(CliFlag::from_str(name), Some(v));
        }
        assert_eq!(CliFlag::from_str("--unknown"), None);

        // Display writes exact canonical wire tag without allocation.
        let mut buf = [0u8; 32];
        struct FixedBuf<'a> {
            buf: &'a mut [u8],
            len: usize,
        }
        impl core::fmt::Write for FixedBuf<'_> {
            fn write_str(&mut self, s: &str) -> core::fmt::Result {
                let bytes = s.as_bytes();
                let end = self.len + bytes.len();
                let Some(dst) = self.buf.get_mut(self.len..end) else {
                    return Err(core::fmt::Error);
                };
                dst.copy_from_slice(bytes);
                self.len = end;
                Ok(())
            }
        }
        let mut w = FixedBuf { buf: &mut buf, len: 0 };
        core::fmt::Write::write_fmt(&mut w, format_args!("{}", CliFlag::EmitMir)).unwrap();
        assert_eq!(&w.buf[..w.len], b"--emit-mir");

        // Compile-time uniqueness guard accepts distinct vocabularies and rejects collisions.
        const OK_UNIQUE: bool = unique_tags(&["--emit-mir", "--no-opt", "--target"]);
        const BAD_DUP_ADJ: bool = unique_tags(&["--emit-mir", "--emit-mir"]);
        const BAD_DUP_FAR: bool = unique_tags(&["a", "b", "c", "a"]);
        const OK_EMPTY: bool = unique_tags(&[]);
        const OK_SINGLE: bool = unique_tags(&["only"]);
        assert!(OK_UNIQUE);
        assert!(!BAD_DUP_ADJ);
        assert!(!BAD_DUP_FAR);
        assert!(OK_EMPTY);
        assert!(OK_SINGLE);
    }
}
