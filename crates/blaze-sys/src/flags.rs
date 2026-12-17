//! Typed flag sets. A domain identifies one kernel operation and adds no storage.

use core::{fmt, marker::PhantomData, ops::BitOr};

pub trait Domain {
    const NAME: &'static str;
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Flags<Bits, D>(Bits, PhantomData<D>);

impl<Bits: fmt::Debug, D: Domain> fmt::Debug for Flags<Bits, D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple(D::NAME).field(&self.0).finish()
    }
}

impl<Bits: Copy, D> Flags<Bits, D> {
    /// The bits, as the kernel takes them.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn bits(self) -> Bits {
        self.0
    }

    /// Preserve even bits the kernel knows but this domain does not name.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn from_bits(bits: Bits) -> Self {
        Self(bits, PhantomData)
    }
}

impl<Bits: BitOr<Output = Bits>, D> BitOr for Flags<Bits, D> {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        Self(self.0 | other.0, PhantomData)
    }
}

// BitOr and BitAnd are not const traits on Rust 1.85. Specialize only
// the const operations that need primitive integer operators.
impl<D> Flags<u32, D> {
    pub const NONE: Self = Self::from_bits(0);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn with(self, other: Self) -> Self {
        Self::from_bits(self.0 | other.0)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }
}

impl<D> Flags<u64, D> {
    pub const NONE: Self = Self::from_bits(0);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn with(self, other: Self) -> Self {
        Self::from_bits(self.0 | other.0)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }
}

impl<D> Flags<usize, D> {
    pub const NONE: Self = Self::from_bits(0);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn with(self, other: Self) -> Self {
        Self::from_bits(self.0 | other.0)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }
}

impl<D> Flags<u16, D> {
    pub const NONE: Self = Self::from_bits(0);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn with(self, other: Self) -> Self {
        Self::from_bits(self.0 | other.0)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }
}

impl<D> Flags<i16, D> {
    pub const NONE: Self = Self::from_bits(0);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn with(self, other: Self) -> Self {
        Self::from_bits(self.0 | other.0)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }
}

impl<D> Flags<i32, D> {
    pub const NONE: Self = Self::from_bits(0);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn with(self, other: Self) -> Self {
        Self::from_bits(self.0 | other.0)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }
}
