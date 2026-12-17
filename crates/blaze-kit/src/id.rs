//! [`TypedId`] implements [`Id`] over a [`NonMax`] so `Option<TypedId<Tag>>` is 4 bytes.
//!
//! An id of one table cannot index another: each [`Table`](crate::Table) is indexed only by its
//! own id type, so `Vec<T>[usize]`'s "any integer indexes anything" is a compile error here
//! (`refusals/wrong_table_index.txt`). `u32` is an `Id` too, for a structure whose caller has no
//! id type of its own; a table of `u32` gives that check up, on purpose.

#![forbid(unsafe_code)]

use core::{cmp::Ordering, fmt, hash, marker::PhantomData, num::NonZeroU32};

/// A typed 32-bit id: a dense index, `0..u32::MAX` (the top value is not an id, so an
/// `Option` of a [`TypedId`] costs nothing).
pub trait Id: Copy + Eq {
    /// Whether `from_u32(u32::MAX)` is supported as an exclusive range end.
    /// This sentinel is never a valid element index.
    const RANGE_END_MAX: bool = false;

    /// The id of index `raw`. Only types with `RANGE_END_MAX` may accept
    /// `u32::MAX` as an exclusive end. [`TypedId`] panics on that value.
    fn from_u32(raw: u32) -> Self;

    /// The index this id names.
    fn to_u32(self) -> u32;

    /// The index as a `usize`, for a slice.
    #[inline(always)]
    fn index(self) -> usize {
        blaze_int::idx(self.to_u32())
    }
}

impl Id for u32 {
    const RANGE_END_MAX: bool = true;

    #[inline(always)]
    fn from_u32(raw: u32) -> u32 {
        raw
    }

    #[inline(always)]
    fn to_u32(self) -> u32 {
        self
    }
}

/// A `u32` that is never `u32::MAX`, stored as its complement in a `NonZeroU32`, so
/// `Option<NonMax>` is 4 bytes. Ordered, compared and hashed by its value.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct NonMax(NonZeroU32);

impl NonMax {
    /// The largest value: `u32::MAX - 1`.
    pub const MAX: u32 = u32::MAX - 1;

    /// `raw`, or `None` when it is `u32::MAX`.
    #[inline(always)]
    pub const fn new(raw: u32) -> Option<NonMax> {
        match NonZeroU32::new(!raw) {
            Some(inverted) => Some(NonMax(inverted)),
            None => None,
        }
    }

    /// `raw`, which must be below `u32::MAX`; `u32::MAX` panics at the caller naming `what`.
    #[inline(always)]
    #[track_caller]
    pub fn new_or_stop(raw: u32, what: &'static str) -> NonMax {
        match NonMax::new(raw) {
            Some(it) => it,
            None => crate::table::out_of_range(what, blaze_int::idx(raw), blaze_int::idx(u32::MAX)),
        }
    }

    #[inline(always)]
    pub const fn get(self) -> u32 {
        !self.0.get()
    }
}

impl PartialOrd for NonMax {
    #[inline]
    fn partial_cmp(&self, other: &NonMax) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for NonMax {
    #[inline]
    fn cmp(&self, other: &NonMax) -> Ordering {
        self.get().cmp(&other.get())
    }
}

impl hash::Hash for NonMax {
    #[inline]
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        state.write_u32(self.get());
    }
}

impl fmt::Debug for NonMax {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.get())
    }
}

/// A dense index whose tag identifies the table it belongs to. The tag needs no traits.
/// Like [`Table`](crate::Table), this is invariant in its tag so subtyping cannot change tables.
///
/// ```compile_fail
/// use blaze_kit::TypedId;
/// struct Row;
/// struct Column;
/// let row = TypedId::<Row>::new(0);
/// let column: Option<TypedId<Column>> = row;
/// ```
#[repr(transparent)]
pub struct TypedId<Tag>(NonMax, PhantomData<fn(Tag) -> Tag>);

impl<Tag> TypedId<Tag> {
    /// Returns `None` for the reserved value `u32::MAX`.
    #[inline]
    pub const fn new(raw: u32) -> Option<Self> {
        match NonMax::new(raw) {
            Some(value) => Some(Self::from_non_max(value)),
            None => None,
        }
    }

    #[inline]
    pub const fn from_non_max(raw: NonMax) -> Self {
        Self(raw, PhantomData)
    }

    #[inline]
    pub const fn get(self) -> u32 {
        self.0.get()
    }

    #[inline]
    pub const fn non_max(self) -> NonMax {
        self.0
    }

    /// Panics at the caller naming `what` if `raw` is `u32::MAX`.
    #[inline]
    #[track_caller]
    pub fn from_u32_or_stop(raw: u32, what: &'static str) -> Self {
        Self::from_non_max(NonMax::new_or_stop(raw, what))
    }
}

impl<Tag> Id for TypedId<Tag> {
    #[inline]
    #[track_caller]
    fn from_u32(raw: u32) -> Self {
        Self::from_u32_or_stop(raw, "TypedId")
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.get()
    }
}

impl<Tag> Clone for TypedId<Tag> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<Tag> Copy for TypedId<Tag> {}

impl<Tag> PartialEq for TypedId<Tag> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<Tag> Eq for TypedId<Tag> {}

impl<Tag> PartialOrd for TypedId<Tag> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<Tag> Ord for TypedId<Tag> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.cmp(&other.0)
    }
}

impl<Tag> hash::Hash for TypedId<Tag> {
    #[inline]
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        hash::Hash::hash(&self.0, state);
    }
}

impl<Tag> fmt::Debug for TypedId<Tag> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Id#{}", self.get())
    }
}

/// Declares an id type: a `#[repr(transparent)]` newtype over a [`NonMax`], `Copy`, ordered
/// and hashed by its index, an [`Id`], printed as `Name#index`.
#[macro_export]
macro_rules! id {
    ($(#[$meta:meta])* $vis:vis struct $name:ident;) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(transparent)]
        $vis struct $name($crate::NonMax);

        impl $crate::Id for $name {
            #[inline(always)]
            #[track_caller]
            fn from_u32(raw: u32) -> $name {
                $name($crate::NonMax::new_or_stop(raw, ::core::stringify!($name)))
            }

            #[inline(always)]
            fn to_u32(self) -> u32 {
                self.0.get()
            }
        }

        impl ::core::fmt::Debug for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                ::core::write!(f, "{}#{}", ::core::stringify!($name), self.0.get())
            }
        }
    };
}
