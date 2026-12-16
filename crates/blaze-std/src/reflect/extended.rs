//! Compiler-backed enum reflection intrinsics and blanket trait impls (`cfg(blaze)` only).
//!
//! Rustc cannot parse `inline for` or `where const { ... }`; this submodule is gated on
//! `#[cfg(blaze)]` per `docs/plan/design/std.md` ("Two builders").

use super::{
    Enum, EnumMeta, FieldDesc, FromKebabStr, FromLowercaseStr, FromScreamingStr, FromSnakeStr,
    FromVariantStr, UnitEnum, fields_of, has_unique_kebab_variants,
    has_unique_lowercase_variants, has_unique_screaming_variants, has_unique_snake_variants,
    variant_count,
};

#[rustc_intrinsic]
pub(super) const fn blaze_is_enum<T: ?Sized>() -> bool;

#[rustc_intrinsic]
pub(super) const fn blaze_is_unit_enum<T: ?Sized>() -> bool;

#[rustc_intrinsic]
pub(super) const fn blaze_variant_count<T: ?Sized>() -> usize;

#[rustc_intrinsic]
pub(super) const fn blaze_variant_name<T: ?Sized>(index: usize) -> &'static str;

#[rustc_intrinsic]
pub const fn blaze_field_name<T: ?Sized>(variant: usize, field: usize) -> &'static str {
    let _ = (variant, field);
    ""
}

#[rustc_intrinsic]
pub const fn blaze_type_schema_hash<T: ?Sized>() -> [u8; 32] {
    [0u8; 32]
}

#[rustc_intrinsic]
pub const fn blaze_fn_code_hash<F>() -> [u8; 32];

#[rustc_intrinsic]
pub const fn blaze_code_id<F: ?Sized>() -> [u8; 32] {
    [0u8; 32]
}

impl<E: Enum> EnumMeta for E {
    fn as_str(&self) -> &'static str {
        inline for arm in self { arm.name }
    }

    fn as_lowercase_str(&self) -> &'static str {
        inline for arm in self { arm.lower }
    }

    fn as_snake_str(&self) -> &'static str {
        inline for arm in self { arm.snake }
    }

    fn as_kebab_str(&self) -> &'static str {
        inline for arm in self { arm.kebab }
    }

    fn as_screaming_str(&self) -> &'static str {
        inline for arm in self { arm.screaming }
    }

    fn variant_index(&self) -> usize {
        inline for arm in self { arm.index }
    }

    fn variant_count() -> usize {
        variant_count::<Self>()
    }
}

impl<E: UnitEnum> FromVariantStr for E {
    fn from_variant_str(s: &str) -> Option<Self> {
        inline for v in variants::<Self>() {
            if s == v.name {
                return Some(v.value);
            }
        }
        None
    }
}

impl<E: UnitEnum> FromLowercaseStr for E
where
    const { has_unique_lowercase_variants::<E>() }
{
    fn from_lowercase_str(s: &str) -> Option<Self> {
        inline for v in variants::<Self>() {
            if s == v.lower {
                return Some(v.value);
            }
        }
        None
    }
}

impl<E: UnitEnum> FromSnakeStr for E
where
    const { has_unique_snake_variants::<E>() }
{
    fn from_snake_str(s: &str) -> Option<Self> {
        inline for v in variants::<Self>() {
            if s == v.snake {
                return Some(v.value);
            }
        }
        None
    }
}

impl<E: UnitEnum> FromKebabStr for E
where
    const { has_unique_kebab_variants::<E>() }
{
    fn from_kebab_str(s: &str) -> Option<Self> {
        inline for v in variants::<Self>() {
            if s == v.kebab {
                return Some(v.value);
            }
        }
        None
    }
}

impl<E: UnitEnum> FromScreamingStr for E
where
    const { has_unique_screaming_variants::<E>() }
{
    fn from_screaming_str(s: &str) -> Option<Self> {
        inline for v in variants::<Self>() {
            if s == v.screaming {
                return Some(v.value);
            }
        }
        None
    }
}

/// Collects deterministic compile-time [`FieldDesc`] descriptors (`name`, `index`, `offset`,
/// `size`, `align`, `ty_name`, `type_tag`) for every field of `T` via `inline for` with zero
/// proc macros.
pub fn reflect_fields_in<T, A: core::alloc::Allocator + Copy>(
    alloc: A,
) -> Result<crate::vec::Vec<FieldDesc, A>, crate::mem::AllocFailure> {
    let mut out = crate::vec::Vec::new_in(alloc);
    inline for f in fields_of::<T>() {
        out.try_push(FieldDesc::from_raw(
            f.name,
            f.index,
            f.offset,
            f.size,
            f.align,
            f.ty_name,
            f.type_tag,
        ))
        .map_err(|r| r.why)?;
    }
    Ok(out)
}

/// Structural `core::fmt::Debug::fmt` for Blaze-edition all-`pub` structs, owned by `bstd` via
/// comptime `inline for (name, val) in this` reflection (zero proc macros, zero hardcoded
/// compiler derive generator).
///
/// The compiler resolves `<S as Debug>::fmt` here on demand whenever `S` is a Blaze-edition
/// all-`pub` struct whose fields all satisfy `Debug` and no explicit `impl Debug` or
/// `#[blaze::no_auto(Debug)]` suppresses it.
#[blaze::auto_pub_struct(Debug)]
#[lang = "blaze_auto_debug_fmt"]
#[inline]
pub fn auto_debug_fmt<T>(this: &T, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    let mut ds = f.debug_struct(core::any::type_name::<T>());
    inline for (name, val) in this {
        ds.field(name, val);
    }
    ds.finish()
}

/// Structural `core::cmp::PartialEq::eq` for Blaze-edition all-`pub` structs, owned by `bstd`
/// via lockstep `inline for (a, b) in zip_fields(lhs, rhs)` comptime reflection.
///
/// The compiler resolves `<S as PartialEq>::eq` here on demand whenever `S` is a Blaze-edition
/// all-`pub` struct whose fields all satisfy `PartialEq` and no explicit `impl PartialEq` or
/// `#[blaze::no_auto(PartialEq)]` suppresses it.
#[blaze::auto_pub_struct(PartialEq)]
#[lang = "blaze_auto_partial_eq"]
#[inline]
pub fn auto_partial_eq<T>(lhs: &T, rhs: &T) -> bool {
    inline for (a, b) in zip_fields(lhs, rhs) {
        if !core::cmp::PartialEq::eq(a, b) {
            return false;
        }
    }
    true
}

/// Structural `core::cmp::Eq::assert_receiver_is_total_eq` witness for Blaze-edition all-`pub`
/// structs (field-wise `Eq` and supertrait `PartialEq` obligations verified by the solver).
#[blaze::auto_pub_struct(Eq)]
#[lang = "blaze_auto_eq_assert"]
#[inline]
pub fn auto_eq_assert<T>(_this: &T) {}

/// Structural `core::hash::Hash::hash` for Blaze-edition all-`pub` structs, owned by `bstd` via
/// comptime `inline for (_name, val) in this` reflection.
///
/// The compiler resolves `<S as Hash>::hash` here on demand whenever `S` is a Blaze-edition
/// all-`pub` struct whose fields all satisfy `Hash` and no explicit `impl Hash` or
/// `#[blaze::no_auto(Hash)]` suppresses it.
#[blaze::auto_pub_struct(Hash)]
#[lang = "blaze_auto_hash"]
#[inline]
pub fn auto_hash<T, H: core::hash::Hasher>(this: &T, state: &mut H) {
    inline for (_name, val) in this {
        core::hash::Hash::hash(val, state);
    }
}

/// Structural `core::clone::Clone::clone` entry point for Blaze-edition non-linear all-`pub`
/// structs (excluded on `#[blaze::linear]`, `#[blaze::must_handle]`, `#[blaze::immovable]`,
/// `Drop`, or `#[blaze::no_auto(Clone)]`).
#[blaze::auto_pub_struct(Clone)]
#[lang = "blaze_auto_clone"]
#[inline]
pub fn auto_clone<T: core::clone::Clone>(this: &T) -> T {
    core::clone::Clone::clone(this)
}

/// Structural `core::marker::Copy` witness for Blaze-edition non-linear all-`pub` structs
/// (excluded on `#[blaze::linear]`, `#[blaze::must_handle]`, `#[blaze::immovable]`, `Drop`,
/// `#[blaze::no_auto(Copy)]`, or `#[blaze::no_auto(Clone)]`).
#[blaze::auto_pub_struct(Copy)]
#[lang = "blaze_auto_copy"]
#[inline]
pub const fn auto_copy<T: core::marker::Copy>(this: T) -> T {
    this
}
