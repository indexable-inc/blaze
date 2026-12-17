//! Packed flag types for compact boolean columns.

#![forbid(unsafe_code)]

/// Defines a zero-cost, `#[repr(transparent)]` packed bitflags newtype over `u8`, `u16`, or
/// `u32` (with zero `unsafe`, zero proc macros, and compile-time bit-width overflow checking).
///
/// Ideal for replacing 3–16 parallel boolean columns with a single compact
/// [`blaze_own::cap::Soa`] flag column.
///
/// # Examples
/// ```ignore
/// // Auto-assigned dense bit positions (`1 << 0`, `1 << 1`, ...):
/// bstd::packed_flags! {
///     pub struct NodeFlags: u8 {
///         VISITED,
///         LIVE,
///         PINNED,
///         DIRTY,
///     }
/// }
///
/// // Explicit bit values or composite masks:
/// bstd::packed_flags! {
///     pub struct PassFlags: u16 {
///         CONST_FOLD = 1 << 0,
///         DCE = 1 << 1,
///         BOTH = (1 << 0) | (1 << 1),
///     }
/// }
/// ```
#[macro_export]
macro_rules! packed_flags {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident : $repr:ty {
            $( $(#[$fmeta:meta])* $flag:ident ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr(transparent)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
        $vis struct $name($repr);

        impl $name {
            /// Empty flag set (no bits set).
            pub const EMPTY: Self = Self(0);

            $crate::__packed_flags_auto_consts!($repr, 0u32, $( $(#[$fmeta])* $flag ),+);

            /// Bitwise union of every declared flag.
            pub const ALL: Self = Self(0 $( | Self::$flag.0 )+);

            $crate::__packed_flags_methods!($repr);
        }

        $crate::__packed_flags_ops!($name);
    };

    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident : $repr:ty {
            $( $(#[$fmeta:meta])* $flag:ident = $val:expr ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr(transparent)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
        $vis struct $name($repr);

        impl $name {
            /// Empty flag set (no bits set).
            pub const EMPTY: Self = Self(0);

            $(
                $(#[$fmeta])*
                pub const $flag: Self = Self($val);
            )+

            /// Bitwise union of every declared flag.
            pub const ALL: Self = Self(0 $( | Self::$flag.0 )+);

            $crate::__packed_flags_methods!($repr);
        }

        $crate::__packed_flags_ops!($name);
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __packed_flags_auto_consts {
    ($repr:ty, $shift:expr, $(#[$fmeta:meta])* $flag:ident) => {
        $(#[$fmeta])*
        pub const $flag: Self = {
            let one: $repr = 1;
            Self(one << ($shift))
        };
    };
    ($repr:ty, $shift:expr, $(#[$fmeta:meta])* $flag:ident, $($rest:tt)+) => {
        $(#[$fmeta])*
        pub const $flag: Self = {
            let one: $repr = 1;
            Self(one << ($shift))
        };
        $crate::__packed_flags_auto_consts!($repr, ($shift) + 1u32, $($rest)+);
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __packed_flags_methods {
    ($repr:ty) => {
        /// Construct a flag set from raw packed bits.
        #[inline]
        pub const fn from_bits(bits: $repr) -> Self {
            Self(bits)
        }

        /// Underlying raw packed bits.
        #[inline]
        pub const fn bits(self) -> $repr {
            self.0
        }

        /// True if no flags are set.
        #[inline]
        pub const fn is_empty(self) -> bool {
            self.0 == 0
        }

        /// True if every bit in `flag` is set in `self`.
        #[inline]
        pub const fn has(self, flag: Self) -> bool {
            (self.0 & flag.0) == flag.0
        }

        /// Set every bit in `flag`.
        #[inline]
        pub const fn set(&mut self, flag: Self) {
            self.0 |= flag.0;
        }

        /// Clear every bit in `flag`.
        #[inline]
        pub const fn clear(&mut self, flag: Self) {
            self.0 &= !flag.0;
        }

        /// Set `flag` when `val` is `true`, or clear it when `val` is `false`.
        #[inline]
        pub const fn set_to(&mut self, flag: Self, val: bool) {
            if val {
                self.0 |= flag.0;
            } else {
                self.0 &= !flag.0;
            }
        }

        /// Flip every bit in `flag`.
        #[inline]
        pub const fn toggle(&mut self, flag: Self) {
            self.0 ^= flag.0;
        }

        /// True if at least one bit in `mask` is set in `self`.
        #[inline]
        pub const fn any(self, mask: Self) -> bool {
            (self.0 & mask.0) != 0
        }

        /// True if every bit in `mask` is set in `self`.
        #[inline]
        pub const fn all(self, mask: Self) -> bool {
            (self.0 & mask.0) == mask.0
        }

        /// Bitwise union (`self | other`).
        #[inline]
        pub const fn union(self, other: Self) -> Self {
            Self(self.0 | other.0)
        }

        /// Bitwise intersection (`self & other`).
        #[inline]
        pub const fn intersect(self, other: Self) -> Self {
            Self(self.0 & other.0)
        }

        /// Bitwise difference (`self & !other`).
        #[inline]
        pub const fn difference(self, other: Self) -> Self {
            Self(self.0 & !other.0)
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __packed_flags_ops {
    ($name:ident) => {
        impl ::core::ops::BitOr for $name {
            type Output = Self;
            #[inline]
            fn bitor(self, rhs: Self) -> Self {
                Self(self.0 | rhs.0)
            }
        }

        impl ::core::ops::BitOrAssign for $name {
            #[inline]
            fn bitor_assign(&mut self, rhs: Self) {
                self.0 |= rhs.0;
            }
        }

        impl ::core::ops::BitAnd for $name {
            type Output = Self;
            #[inline]
            fn bitand(self, rhs: Self) -> Self {
                Self(self.0 & rhs.0)
            }
        }

        impl ::core::ops::BitAndAssign for $name {
            #[inline]
            fn bitand_assign(&mut self, rhs: Self) {
                self.0 &= rhs.0;
            }
        }

        impl ::core::ops::BitXor for $name {
            type Output = Self;
            #[inline]
            fn bitxor(self, rhs: Self) -> Self {
                Self(self.0 ^ rhs.0)
            }
        }

        impl ::core::ops::BitXorAssign for $name {
            #[inline]
            fn bitxor_assign(&mut self, rhs: Self) {
                self.0 ^= rhs.0;
            }
        }

        impl ::core::ops::Not for $name {
            type Output = Self;
            #[inline]
            fn not(self) -> Self {
                Self(!self.0)
            }
        }
    };
}

#[cfg(test)]
mod tests {
    packed_flags! {
        struct NodeFlags: u8 {
            VISITED,
            LIVE,
            PINNED,
            DIRTY,
        }
    }

    packed_flags! {
        struct PassFlags: u16 {
            FOLD = 1 << 0,
            DCE = 1 << 1,
            LICM = 1 << 2,
            OPT_CORE = (1 << 0) | (1 << 1),
        }
    }

    packed_flags! {
        struct WideFlags: u32 {
            A,
            B,
            C,
        }
    }

    #[test]
    fn packed_flags_are_transparent_and_exact() {
        assert_eq!(core::mem::size_of::<NodeFlags>(), 1);
        assert_eq!(core::mem::size_of::<PassFlags>(), 2);
        assert_eq!(core::mem::size_of::<WideFlags>(), 4);

        let mut f = NodeFlags::EMPTY;
        assert!(f.is_empty());
        assert!(!f.has(NodeFlags::VISITED));
        assert!(!f.any(NodeFlags::ALL));

        f.set(NodeFlags::VISITED);
        f.set_to(NodeFlags::LIVE, true);
        f.set_to(NodeFlags::PINNED, false);
        assert!(f.has(NodeFlags::VISITED));
        assert!(f.has(NodeFlags::LIVE));
        assert!(!f.has(NodeFlags::PINNED));
        assert!(f.all(NodeFlags::VISITED | NodeFlags::LIVE));
        assert!(!f.all(NodeFlags::VISITED | NodeFlags::DIRTY));
        assert!(f.any(NodeFlags::LIVE | NodeFlags::DIRTY));

        f.clear(NodeFlags::VISITED);
        assert!(!f.has(NodeFlags::VISITED));
        f.toggle(NodeFlags::DIRTY);
        assert_eq!(f, NodeFlags::LIVE | NodeFlags::DIRTY);
        assert_eq!(f.bits(), (1u8 << 1) | (1u8 << 3));

        let mut p = PassFlags::OPT_CORE;
        assert!(p.all(PassFlags::FOLD | PassFlags::DCE));
        assert!(!p.has(PassFlags::LICM));
        p.set_to(PassFlags::DCE, false);
        assert_eq!(p, PassFlags::FOLD);
        assert_eq!(WideFlags::C.bits(), 1u32 << 2);
    }
}
