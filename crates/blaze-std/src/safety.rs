//! Checked values, relative source spans, slice operations, deterministic map traversal,
//! bounded recursion, wire reads and atomic publication.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::num::NonZeroUsize;

mod entries;
mod narrow;
mod slice;
mod span;
mod wire;

pub use entries::sorted_entries;
pub use narrow::IntNarrowExt;
pub use slice::{LenMismatch, SliceSafeExt};
pub use span::{FileOffset, RelSpan};
pub use wire::WireSlice;

pub use crate::sync::{MonotonicCounter, PublishedBool, PublishedU64, PublishedUsize};

/// A nonzero power of two, in bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Align(NonZeroUsize);

impl Align {
    #[blaze::pure]
    pub const fn new(bytes: usize) -> Option<Self> {
        match NonZeroUsize::new(bytes) {
            Some(n) if bytes.is_power_of_two() => Some(Self(n)),
            Some(_) | None => None,
        }
    }

    #[blaze::pure]
    pub const fn from_pow2_shift(shift: u32) -> Option<Self> {
        match 1usize.checked_shl(shift) {
            Some(bytes) => Self::new(bytes),
            None => None,
        }
    }

    #[blaze::pure]
    pub const fn get(self) -> usize {
        self.0.get()
    }

    #[blaze::pure]
    pub const fn is_aligned(self, value: usize) -> bool {
        self.down(value) == value
    }

    /// The least aligned value at or above `value`, if representable.
    #[blaze::pure]
    pub const fn checked_up(self, value: usize) -> Option<usize> {
        match value.checked_add(self.get() - 1) {
            Some(top) => Some(self.down(top)),
            None => None,
        }
    }

    #[blaze::pure]
    pub const fn down(self, value: usize) -> usize {
        value & !(self.get() - 1)
    }
}

macro_rules! finite_float {
    ($name:ident, $float:ty) => {
        /// A finite float with one representation for zero, suitable for ordered and hashed keys.
        #[derive(Debug, Clone, Copy, Default, PartialEq)]
        pub struct $name($float);

        impl $name {
            #[blaze::pure]
            pub fn new(v: $float) -> Option<Self> {
                if !v.is_finite() {
                    return None;
                }
                Some(Self(if v == 0.0 { 0.0 } else { v }))
            }

            #[blaze::pure]
            pub const fn get(self) -> $float {
                self.0
            }
        }

        impl Eq for $name {}

        impl Ord for $name {
            fn cmp(&self, other: &Self) -> Ordering {
                if self.0 < other.0 {
                    Ordering::Less
                } else if self.0 > other.0 {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            }
        }

        impl PartialOrd for $name {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }

        impl Hash for $name {
            fn hash<H: Hasher>(&self, state: &mut H) {
                self.0.to_bits().hash(state);
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(&self.0, f)
            }
        }
    };
}

finite_float!(FiniteF32, f32);
finite_float!(FiniteF64, f64);

/// Depth along one recursion path. Pass a child to each recursive call and reuse
/// the parent for siblings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Depth<const MAX: u16>(u16);

/// Descending would exceed the inclusive recursion limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DepthExceeded {
    pub limit: u16,
}

impl fmt::Display for DepthExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "recursion depth would exceed {}", self.limit)
    }
}

impl core::error::Error for DepthExceeded {}

impl<const MAX: u16> Depth<MAX> {
    #[blaze::pure]
    pub const fn root() -> Self {
        Self(0)
    }

    #[blaze::pure]
    pub const fn current(self) -> u16 {
        self.0
    }

    #[blaze::pure]
    pub const fn remaining(self) -> u16 {
        MAX - self.0
    }

    #[blaze::pure]
    pub const fn descend(self) -> Result<Self, DepthExceeded> {
        if self.0 < MAX {
            Ok(Self(self.0 + 1))
        } else {
            Err(DepthExceeded { limit: MAX })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alignment_accepts_exactly_powers_of_two() {
        for invalid in [0, 3, 6, usize::MAX] {
            assert_eq!(Align::new(invalid), None);
        }
        for shift in 0..usize::BITS {
            let bytes = 1usize << shift;
            let align = Align::from_pow2_shift(shift).expect("representable power");
            assert_eq!(align.get(), bytes);
            assert_eq!(Align::new(bytes), Some(align));
            assert_eq!(align.checked_up(0), Some(0));
            assert_eq!(align.checked_up(1), Some(bytes));
            let last = usize::MAX - (bytes - 1);
            assert_eq!(align.down(usize::MAX), last);
            assert_eq!(align.checked_up(last), Some(last));
            if bytes > 1 {
                assert_eq!(align.checked_up(last + 1), None);
                assert_eq!(align.checked_up(usize::MAX), None);
            }
        }
        assert_eq!(Align::from_pow2_shift(usize::BITS), None);
        assert_eq!(Align::from_pow2_shift(u32::MAX), None);
    }

    #[test]
    fn alignment_rounds_in_both_directions() {
        let a = Align::new(8).expect("power of two");
        assert!(a.is_aligned(16));
        assert!(!a.is_aligned(17));
        assert_eq!(a.down(17), 16);
        assert_eq!(a.checked_up(16), Some(16));
        assert_eq!(a.checked_up(17), Some(24));
    }

    // Record the exact bytes of a single 32- or 64-bit hash input.
    struct Bits(u64);

    impl Hasher for Bits {
        fn write(&mut self, bytes: &[u8]) {
            for &byte in bytes {
                self.0 = (self.0 << 8) | u64::from(byte);
            }
        }

        fn finish(&self) -> u64 {
            self.0
        }
    }

    fn hash(value: impl Hash) -> u64 {
        let mut bits = Bits(0);
        value.hash(&mut bits);
        bits.finish()
    }

    macro_rules! finite_tests {
        ($test:ident, $name:ident, $float:ty) => {
            #[test]
            fn $test() {
                for invalid in [<$float>::NAN, <$float>::INFINITY, <$float>::NEG_INFINITY] {
                    assert_eq!($name::new(invalid), None);
                }
                let zero = $name::new(0.0).expect("zero");
                let neg_zero = $name::new(-0.0).expect("negative zero");
                assert_eq!(neg_zero.get().to_bits(), 0);
                assert_eq!(zero, $name::default());
                assert_eq!(neg_zero, zero);
                assert_eq!(neg_zero.cmp(&zero), Ordering::Equal);
                assert_eq!(hash(neg_zero), hash(zero));

                let tiny = <$float>::from_bits(1);
                let mut previous = $name::new(<$float>::MIN).expect("finite minimum");
                for v in [-1.0, -tiny, 0.0, tiny, 1.0, <$float>::MAX] {
                    let next = $name::new(v).expect("finite");
                    assert_eq!(next.get(), v);
                    assert_eq!(hash(next), hash(v.to_bits()));
                    assert!(previous < next);
                    assert_eq!(next.cmp(&previous), Ordering::Greater);
                    previous = next;
                }
            }
        };
    }

    finite_tests!(finite_f32_keys, FiniteF32, f32);
    finite_tests!(finite_f64_keys, FiniteF64, f64);

    fn depth_path<const MAX: u16>() {
        let mut depth = Depth::<MAX>::root();
        for level in 0..MAX {
            assert_eq!(depth.current(), level);
            assert_eq!(depth.remaining(), MAX - level);
            depth = depth.descend().expect("below limit");
        }
        assert_eq!(depth.current(), MAX);
        assert_eq!(depth.remaining(), 0);
        assert_eq!(depth.descend(), Err(DepthExceeded { limit: MAX }));
    }

    #[test]
    fn depth_stops_at_the_limit_without_wrapping() {
        depth_path::<0>();
        depth_path::<3>();
        depth_path::<{ u16::MAX }>();
    }
}
