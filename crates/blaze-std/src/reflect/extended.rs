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
