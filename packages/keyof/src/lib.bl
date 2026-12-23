//! Typed field access for logical table and struct column projections.

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;

/// Zero-cost typed field accessor carrying a compile-time field name (`&'static str`),
/// declaration index (`u16`), shared getter `fn(&T) -> &V`, and mutable accessor
/// `fn(&mut T) -> &mut V`.
///
/// Safe (`#![forbid(unsafe_code)]`) and `Copy` for all `T` and `V` (even non-`Copy` types):
/// after inlining, `get` and `get_mut` lower directly to a single struct field offset.
pub struct FieldLens<T, V> {
    name: &'static str,
    index: u16,
    get: fn(&T) -> &V,
    get_mut: fn(&mut T) -> &mut V,
}

impl<T, V> Copy for FieldLens<T, V> {}

impl<T, V> Clone for FieldLens<T, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T, V> fmt::Debug for FieldLens<T, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FieldLens")
            .field("name", &self.name)
            .field("index", &self.index)
            .finish()
    }
}

impl<T, V> FieldLens<T, V> {
    /// Constructs a [`FieldLens`] from compile-time field metadata and safe field accessors.
    #[inline]
    #[must_use]
    pub const fn new(
        name: &'static str,
        index: u16,
        get: fn(&T) -> &V,
        get_mut: fn(&mut T) -> &mut V,
    ) -> Self {
        Self { name, index, get, get_mut }
    }

    /// Borrows the field value from `target`.
    #[inline]
    #[must_use]
    pub fn get<'a>(&self, target: &'a T) -> &'a V {
        (self.get)(target)
    }

    /// Mutably borrows the field value from `target`.
    #[inline]
    #[must_use]
    pub fn get_mut<'a>(&self, target: &'a mut T) -> &'a mut V {
        (self.get_mut)(target)
    }
}
