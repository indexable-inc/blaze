//! [`ToOwnedIn`]: making an owned copy of a borrowed value in an allocator the caller names.

use core::{alloc::Allocator, borrow::Borrow};

use crate::{boxed::Box, vec::Vec};

/// A borrowed value that can make an owned copy of itself in an allocator.
pub trait ToOwnedIn<A: Allocator> {
    /// The owned form; it borrows back as `Self`.
    type Owned: Borrow<Self>;

    /// A copy owned in `alloc`.
    fn to_owned_in(&self, alloc: A) -> Self::Owned;
}

impl<T: Clone, A: Allocator> ToOwnedIn<A> for [T] {
    type Owned = Vec<T, A>;

    fn to_owned_in(&self, alloc: A) -> Vec<T, A> {
        Vec::from_slice_in(self, alloc)
    }
}

impl<T: Clone, A: Allocator> ToOwnedIn<A> for T {
    type Owned = Box<T, A>;

    /// A sized value is owned boxed, so every owned form is a block in `A`.
    fn to_owned_in(&self, alloc: A) -> Box<T, A> {
        Box::new_in(self.clone(), alloc)
    }
}
