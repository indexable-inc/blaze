//! A set of named bits over an unsigned integer.
//!
//! Define a marker for each set and list its flags in display order. Deriving the
//! mask from that table also excludes any entries disabled by configuration.
//!
//! ```
//! use blaze_bitflags::{FlagBits, FlagSet};
//!
//! struct Permission;
//! type Perm = FlagSet<Permission, u8>;
//! const READ: Perm = Perm::bit(1);
//! const WRITE: Perm = Perm::bit(2);
//!
//! impl FlagBits for Permission {
//!     type Repr = u8;
//!     const TYPE_NAME: &'static str = "Perm";
//!     const FLAGS: &'static [(&'static str, Perm)] = &[("READ", READ), ("WRITE", WRITE)];
//!     const ALL: u8 = Perm::mask_of(Self::FLAGS);
//! }
//!
//! assert_eq!(READ.union(WRITE), Perm::ALL);
//! ```
//!
//! `from_bits_checked` rejects unknown bits, `from_bits_truncate` drops them,
//! and `from_bits_retain` preserves them. Complement keeps only declared bits.
//! Custom representations can implement [`Flags`] directly to use [`iter`] and [`parser`].

#![no_std]
#![feature(register_tool)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

#[cfg(test)]
mod tests;

use core::{
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    marker::PhantomData,
    ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Not, Sub, SubAssign},
};

/// The integers a set of flags can be over.
pub trait Bits:
    Copy + Eq + BitAnd<Output = Self> + BitOr<Output = Self> + Not<Output = Self> + fmt::LowerHex
{
    const EMPTY: Self;
}

impl Bits for u8 {
    const EMPTY: Self = 0;
}

impl Bits for u16 {
    const EMPTY: Self = 0;
}

impl Bits for u32 {
    const EMPTY: Self = 0;
}

impl Bits for u64 {
    const EMPTY: Self = 0;
}

impl Bits for u128 {
    const EMPTY: Self = 0;
}

impl Bits for usize {
    const EMPTY: Self = 0;
}

/// A set's integer and named flags, in declaration order.
pub trait Flags: Sized + 'static {
    type Bits: Bits;
    const FLAGS: &'static [(&'static str, Self)];
    fn bits(&self) -> Self::Bits;
    fn from_bits_retain(bits: Self::Bits) -> Self;
}

/// The iterators of a set.
pub mod iter {
    use crate::{Bits, Flags};

    /// The named flags a set holds, in declaration order, each once it adds a bit not yet
    /// yielded: a flag that is all of two earlier ones is yielded only when it adds a bit.
    pub struct IterNames<F: Flags> {
        index: usize,
        source: F::Bits,
        remaining: F::Bits,
    }

    impl<F: Flags> IterNames<F> {
        pub fn new(flags: &F) -> IterNames<F> {
            let bits = flags.bits();
            IterNames { index: 0, source: bits, remaining: bits }
        }

        /// The bits no flag yielded so far covers.
        pub fn remaining(&self) -> F {
            F::from_bits_retain(self.remaining)
        }
    }

    impl<F: Flags> Iterator for IterNames<F> {
        type Item = (&'static str, F);

        fn next(&mut self) -> Option<(&'static str, F)> {
            while let Some((name, flag)) = F::FLAGS.get(self.index) {
                if self.remaining == <F::Bits as Bits>::EMPTY {
                    return None;
                }
                self.index += 1;
                if name.is_empty() {
                    continue;
                }
                let bits = flag.bits();
                if self.source & bits == bits && self.remaining & bits != <F::Bits as Bits>::EMPTY {
                    self.remaining = self.remaining & !bits;
                    return Some((*name, F::from_bits_retain(bits)));
                }
            }
            None
        }
    }

    /// The named flags of [`IterNames`], then the bits no flag names as one value, if any.
    pub struct Iter<F: Flags> {
        names: IterNames<F>,
        done: bool,
    }

    impl<F: Flags> Iter<F> {
        pub fn new(flags: &F) -> Iter<F> {
            Iter { names: IterNames::new(flags), done: false }
        }
    }

    impl<F: Flags> Iterator for Iter<F> {
        type Item = F;

        fn next(&mut self) -> Option<F> {
            if let Some((_, flag)) = self.names.next() {
                return Some(flag);
            }
            if self.done {
                return None;
            }
            self.done = true;
            let rest = self.names.remaining;
            (rest != <F::Bits as Bits>::EMPTY).then(|| F::from_bits_retain(rest))
        }
    }
}

/// The text form of a set.
pub mod parser {
    use core::fmt;

    use crate::{Bits, Flags, iter::IterNames};

    /// `A | B`, then any bits no flag names as `0x..`; nothing for the empty set.
    pub fn to_writer<F: Flags>(flags: &F, mut writer: impl fmt::Write) -> fmt::Result {
        let mut first = true;
        let mut names = IterNames::new(flags);
        for (name, _) in &mut names {
            if !first {
                writer.write_str(" | ")?;
            }
            first = false;
            writer.write_str(name)?;
        }
        let rest = names.remaining().bits();
        if rest != <F::Bits as Bits>::EMPTY {
            if !first {
                writer.write_str(" | ")?;
            }
            write!(writer, "{rest:#x}")?;
        }
        Ok(())
    }
}

/// The declaration shared by every set with marker `Self`.
pub trait FlagBits: Sized + 'static {
    type Repr: Bits + 'static;
    const TYPE_NAME: &'static str;
    /// Union of the entries in `FLAGS`. Use the set's `mask_of` to compute this.
    const ALL: Self::Repr;
    const FLAGS: &'static [(&'static str, FlagSet<Self, Self::Repr>)];
}

/// A transparent bit mask. Only the representation contributes to layout and traits.
#[repr(transparent)]
pub struct FlagSet<E, R = u32> {
    bits: R,
    _marker: PhantomData<fn(E) -> E>,
}

impl<E, R: Clone> Clone for FlagSet<E, R> {
    fn clone(&self) -> Self {
        Self { bits: self.bits.clone(), _marker: PhantomData }
    }
}

impl<E, R: Copy> Copy for FlagSet<E, R> {}

impl<E, R: PartialEq> PartialEq for FlagSet<E, R> {
    fn eq(&self, other: &Self) -> bool {
        self.bits == other.bits
    }
}

impl<E, R: Eq> Eq for FlagSet<E, R> {}

impl<E, R: PartialOrd> PartialOrd for FlagSet<E, R> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.bits.partial_cmp(&other.bits)
    }
}

impl<E, R: Ord> Ord for FlagSet<E, R> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.bits.cmp(&other.bits)
    }
}

impl<E, R: Hash> Hash for FlagSet<E, R> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bits.hash(state);
    }
}

impl<E, R: Default> Default for FlagSet<E, R> {
    fn default() -> Self {
        Self { bits: R::default(), _marker: PhantomData }
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> FlagSet<E, R> {
    pub const EMPTY: Self = Self::from_bits_retain(R::EMPTY);
    pub const ALL: Self = Self::from_bits_retain(E::ALL);

    pub const fn empty() -> Self {
        Self::EMPTY
    }

    pub const fn all() -> Self {
        Self::ALL
    }

    /// Declare a flag, including a composite, without consulting the set's mask.
    pub const fn bit(bits: R) -> Self {
        Self::from_bits_retain(bits)
    }

    pub const fn bits(&self) -> R {
        self.bits
    }

    pub const fn from_bits_retain(bits: R) -> Self {
        Self { bits, _marker: PhantomData }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        for (declared, flag) in E::FLAGS {
            if name == *declared {
                return Some(*flag);
            }
        }
        None
    }

    pub fn iter(&self) -> iter::Iter<Self> {
        iter::Iter::new(self)
    }

    pub fn iter_names(&self) -> iter::IterNames<Self> {
        iter::IterNames::new(self)
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> Flags for FlagSet<E, R> {
    type Bits = R;
    const FLAGS: &'static [(&'static str, Self)] = E::FLAGS;

    fn bits(&self) -> R {
        self.bits
    }

    fn from_bits_retain(bits: R) -> Self {
        Self::from_bits_retain(bits)
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> fmt::Debug for FlagSet<E, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(E::TYPE_NAME)?;
        f.write_str("(")?;
        if self.bits == R::EMPTY {
            f.write_str("0x0")?;
        } else {
            parser::to_writer(self, &mut *f)?;
        }
        f.write_str(")")
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> BitOr for FlagSet<E, R> {
    type Output = Self;

    fn bitor(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits | other.bits)
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> BitOrAssign for FlagSet<E, R> {
    fn bitor_assign(&mut self, other: Self) {
        *self = *self | other;
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> BitAnd for FlagSet<E, R> {
    type Output = Self;

    fn bitand(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & other.bits)
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> BitAndAssign for FlagSet<E, R> {
    fn bitand_assign(&mut self, other: Self) {
        *self = *self & other;
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + BitXor<Output = R> + 'static> BitXor for FlagSet<E, R> {
    type Output = Self;

    fn bitxor(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits ^ other.bits)
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + BitXor<Output = R> + 'static> BitXorAssign for FlagSet<E, R> {
    fn bitxor_assign(&mut self, other: Self) {
        *self = *self ^ other;
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> Sub for FlagSet<E, R> {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & !other.bits)
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> SubAssign for FlagSet<E, R> {
    fn sub_assign(&mut self, other: Self) {
        *self = *self - other;
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> Not for FlagSet<E, R> {
    type Output = Self;

    fn not(self) -> Self {
        Self::from_bits_retain(!self.bits & E::ALL)
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> Extend<Self> for FlagSet<E, R> {
    fn extend<I: IntoIterator<Item = Self>>(&mut self, flags: I) {
        for flag in flags {
            *self |= flag;
        }
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> FromIterator<Self> for FlagSet<E, R> {
    fn from_iter<I: IntoIterator<Item = Self>>(flags: I) -> Self {
        let mut set = Self::EMPTY;
        set.extend(flags);
        set
    }
}

impl<E: FlagBits<Repr = R>, R: Bits + 'static> IntoIterator for FlagSet<E, R> {
    type Item = Self;
    type IntoIter = iter::Iter<Self>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

// The built-in integer operators are const even on Stage-0, where the generic
// BitAnd, BitOr, BitXor and Not trait methods cannot be called in const fns.
impl<E: FlagBits<Repr = u8>> FlagSet<E, u8> {
    pub const fn mask_of(mut flags: &[(&str, Self)]) -> u8 {
        let mut mask = 0;
        while let [(_, flag), rest @ ..] = flags {
            mask |= flag.bits;
            flags = rest;
        }
        mask
    }

    pub const fn from_bits_checked(bits: u8) -> Option<Self> {
        if bits & !E::ALL == 0 { Some(Self::from_bits_retain(bits)) } else { None }
    }

    pub const fn from_bits(bits: u8) -> Option<Self> {
        Self::from_bits_checked(bits)
    }

    pub const fn from_bits_truncate(bits: u8) -> Self {
        Self::from_bits_retain(bits & E::ALL)
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits | other.bits)
    }

    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & other.bits)
    }

    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & !other.bits)
    }

    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        self.without(other)
    }

    #[must_use]
    pub const fn symmetric_difference(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits ^ other.bits)
    }

    #[must_use]
    pub const fn complement(self) -> Self {
        Self::from_bits_truncate(!self.bits)
    }

    pub const fn contains(&self, other: Self) -> bool {
        self.bits & other.bits == other.bits
    }

    pub const fn intersects(&self, other: Self) -> bool {
        self.bits & other.bits != 0
    }

    pub const fn is_empty(&self) -> bool {
        self.bits == 0
    }

    pub const fn is_all(&self) -> bool {
        self.contains(Self::ALL)
    }

    pub const fn insert(&mut self, other: Self) {
        *self = self.union(other);
    }

    pub const fn remove(&mut self, other: Self) {
        *self = self.without(other);
    }

    pub const fn toggle(&mut self, other: Self) {
        *self = self.symmetric_difference(other);
    }

    pub const fn set(&mut self, other: Self, value: bool) {
        if value {
            self.insert(other);
        } else {
            self.remove(other);
        }
    }
}

impl<E: FlagBits<Repr = u16>> FlagSet<E, u16> {
    pub const fn mask_of(mut flags: &[(&str, Self)]) -> u16 {
        let mut mask = 0;
        while let [(_, flag), rest @ ..] = flags {
            mask |= flag.bits;
            flags = rest;
        }
        mask
    }

    pub const fn from_bits_checked(bits: u16) -> Option<Self> {
        if bits & !E::ALL == 0 { Some(Self::from_bits_retain(bits)) } else { None }
    }

    pub const fn from_bits(bits: u16) -> Option<Self> {
        Self::from_bits_checked(bits)
    }

    pub const fn from_bits_truncate(bits: u16) -> Self {
        Self::from_bits_retain(bits & E::ALL)
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits | other.bits)
    }

    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & other.bits)
    }

    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & !other.bits)
    }

    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        self.without(other)
    }

    #[must_use]
    pub const fn symmetric_difference(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits ^ other.bits)
    }

    #[must_use]
    pub const fn complement(self) -> Self {
        Self::from_bits_truncate(!self.bits)
    }

    pub const fn contains(&self, other: Self) -> bool {
        self.bits & other.bits == other.bits
    }

    pub const fn intersects(&self, other: Self) -> bool {
        self.bits & other.bits != 0
    }

    pub const fn is_empty(&self) -> bool {
        self.bits == 0
    }

    pub const fn is_all(&self) -> bool {
        self.contains(Self::ALL)
    }

    pub const fn insert(&mut self, other: Self) {
        *self = self.union(other);
    }

    pub const fn remove(&mut self, other: Self) {
        *self = self.without(other);
    }

    pub const fn toggle(&mut self, other: Self) {
        *self = self.symmetric_difference(other);
    }

    pub const fn set(&mut self, other: Self, value: bool) {
        if value {
            self.insert(other);
        } else {
            self.remove(other);
        }
    }
}

impl<E: FlagBits<Repr = u32>> FlagSet<E, u32> {
    pub const fn mask_of(mut flags: &[(&str, Self)]) -> u32 {
        let mut mask = 0;
        while let [(_, flag), rest @ ..] = flags {
            mask |= flag.bits;
            flags = rest;
        }
        mask
    }

    pub const fn from_bits_checked(bits: u32) -> Option<Self> {
        if bits & !E::ALL == 0 { Some(Self::from_bits_retain(bits)) } else { None }
    }

    pub const fn from_bits(bits: u32) -> Option<Self> {
        Self::from_bits_checked(bits)
    }

    pub const fn from_bits_truncate(bits: u32) -> Self {
        Self::from_bits_retain(bits & E::ALL)
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits | other.bits)
    }

    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & other.bits)
    }

    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & !other.bits)
    }

    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        self.without(other)
    }

    #[must_use]
    pub const fn symmetric_difference(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits ^ other.bits)
    }

    #[must_use]
    pub const fn complement(self) -> Self {
        Self::from_bits_truncate(!self.bits)
    }

    pub const fn contains(&self, other: Self) -> bool {
        self.bits & other.bits == other.bits
    }

    pub const fn intersects(&self, other: Self) -> bool {
        self.bits & other.bits != 0
    }

    pub const fn is_empty(&self) -> bool {
        self.bits == 0
    }

    pub const fn is_all(&self) -> bool {
        self.contains(Self::ALL)
    }

    pub const fn insert(&mut self, other: Self) {
        *self = self.union(other);
    }

    pub const fn remove(&mut self, other: Self) {
        *self = self.without(other);
    }

    pub const fn toggle(&mut self, other: Self) {
        *self = self.symmetric_difference(other);
    }

    pub const fn set(&mut self, other: Self, value: bool) {
        if value {
            self.insert(other);
        } else {
            self.remove(other);
        }
    }
}

impl<E: FlagBits<Repr = u64>> FlagSet<E, u64> {
    pub const fn mask_of(mut flags: &[(&str, Self)]) -> u64 {
        let mut mask = 0;
        while let [(_, flag), rest @ ..] = flags {
            mask |= flag.bits;
            flags = rest;
        }
        mask
    }

    pub const fn from_bits_checked(bits: u64) -> Option<Self> {
        if bits & !E::ALL == 0 { Some(Self::from_bits_retain(bits)) } else { None }
    }

    pub const fn from_bits(bits: u64) -> Option<Self> {
        Self::from_bits_checked(bits)
    }

    pub const fn from_bits_truncate(bits: u64) -> Self {
        Self::from_bits_retain(bits & E::ALL)
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits | other.bits)
    }

    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & other.bits)
    }

    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & !other.bits)
    }

    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        self.without(other)
    }

    #[must_use]
    pub const fn symmetric_difference(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits ^ other.bits)
    }

    #[must_use]
    pub const fn complement(self) -> Self {
        Self::from_bits_truncate(!self.bits)
    }

    pub const fn contains(&self, other: Self) -> bool {
        self.bits & other.bits == other.bits
    }

    pub const fn intersects(&self, other: Self) -> bool {
        self.bits & other.bits != 0
    }

    pub const fn is_empty(&self) -> bool {
        self.bits == 0
    }

    pub const fn is_all(&self) -> bool {
        self.contains(Self::ALL)
    }

    pub const fn insert(&mut self, other: Self) {
        *self = self.union(other);
    }

    pub const fn remove(&mut self, other: Self) {
        *self = self.without(other);
    }

    pub const fn toggle(&mut self, other: Self) {
        *self = self.symmetric_difference(other);
    }

    pub const fn set(&mut self, other: Self, value: bool) {
        if value {
            self.insert(other);
        } else {
            self.remove(other);
        }
    }
}

impl<E: FlagBits<Repr = u128>> FlagSet<E, u128> {
    pub const fn mask_of(mut flags: &[(&str, Self)]) -> u128 {
        let mut mask = 0;
        while let [(_, flag), rest @ ..] = flags {
            mask |= flag.bits;
            flags = rest;
        }
        mask
    }

    pub const fn from_bits_checked(bits: u128) -> Option<Self> {
        if bits & !E::ALL == 0 { Some(Self::from_bits_retain(bits)) } else { None }
    }

    pub const fn from_bits(bits: u128) -> Option<Self> {
        Self::from_bits_checked(bits)
    }

    pub const fn from_bits_truncate(bits: u128) -> Self {
        Self::from_bits_retain(bits & E::ALL)
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits | other.bits)
    }

    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & other.bits)
    }

    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & !other.bits)
    }

    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        self.without(other)
    }

    #[must_use]
    pub const fn symmetric_difference(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits ^ other.bits)
    }

    #[must_use]
    pub const fn complement(self) -> Self {
        Self::from_bits_truncate(!self.bits)
    }

    pub const fn contains(&self, other: Self) -> bool {
        self.bits & other.bits == other.bits
    }

    pub const fn intersects(&self, other: Self) -> bool {
        self.bits & other.bits != 0
    }

    pub const fn is_empty(&self) -> bool {
        self.bits == 0
    }

    pub const fn is_all(&self) -> bool {
        self.contains(Self::ALL)
    }

    pub const fn insert(&mut self, other: Self) {
        *self = self.union(other);
    }

    pub const fn remove(&mut self, other: Self) {
        *self = self.without(other);
    }

    pub const fn toggle(&mut self, other: Self) {
        *self = self.symmetric_difference(other);
    }

    pub const fn set(&mut self, other: Self, value: bool) {
        if value {
            self.insert(other);
        } else {
            self.remove(other);
        }
    }
}

impl<E: FlagBits<Repr = usize>> FlagSet<E, usize> {
    pub const fn mask_of(mut flags: &[(&str, Self)]) -> usize {
        let mut mask = 0;
        while let [(_, flag), rest @ ..] = flags {
            mask |= flag.bits;
            flags = rest;
        }
        mask
    }

    pub const fn from_bits_checked(bits: usize) -> Option<Self> {
        if bits & !E::ALL == 0 { Some(Self::from_bits_retain(bits)) } else { None }
    }

    pub const fn from_bits(bits: usize) -> Option<Self> {
        Self::from_bits_checked(bits)
    }

    pub const fn from_bits_truncate(bits: usize) -> Self {
        Self::from_bits_retain(bits & E::ALL)
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits | other.bits)
    }

    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & other.bits)
    }

    #[must_use]
    pub const fn without(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits & !other.bits)
    }

    #[must_use]
    pub const fn difference(self, other: Self) -> Self {
        self.without(other)
    }

    #[must_use]
    pub const fn symmetric_difference(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits ^ other.bits)
    }

    #[must_use]
    pub const fn complement(self) -> Self {
        Self::from_bits_truncate(!self.bits)
    }

    pub const fn contains(&self, other: Self) -> bool {
        self.bits & other.bits == other.bits
    }

    pub const fn intersects(&self, other: Self) -> bool {
        self.bits & other.bits != 0
    }

    pub const fn is_empty(&self) -> bool {
        self.bits == 0
    }

    pub const fn is_all(&self) -> bool {
        self.contains(Self::ALL)
    }

    pub const fn insert(&mut self, other: Self) {
        *self = self.union(other);
    }

    pub const fn remove(&mut self, other: Self) {
        *self = self.without(other);
    }

    pub const fn toggle(&mut self, other: Self) {
        *self = self.symmetric_difference(other);
    }

    pub const fn set(&mut self, other: Self, value: bool) {
        if value {
            self.insert(other);
        } else {
            self.remove(other);
        }
    }
}
