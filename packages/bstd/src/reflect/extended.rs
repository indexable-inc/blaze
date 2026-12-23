//! Compiler-backed enum reflection intrinsics and blanket trait impls (`cfg(blaze)` only).
//!
//! Rustc cannot parse `inline for` or `where const { ... }`; this submodule is gated on
//! `#[cfg(blaze)]` per `docs/plan/design/std.md` ("Two builders").

use core::fmt;

use super::{
    Enum, EnumMeta, FieldDesc, FromKebabStr, FromLowercaseStr, FromScreamingStr, FromSnakeStr,
    FromVariantStr, UnitEnum, has_unique_kebab_variants,
    has_unique_lowercase_variants, has_unique_screaming_variants, has_unique_snake_variants,
    variant_count,
};
use crate::secret::Secret;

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
) -> Result<crate::vec::Vec<FieldDesc, A>, blaze_own::AllocFailure> {
    let mut out = crate::vec::Vec::new_in(alloc);
    inline for f in crate::reflect::fields_of::<T>() {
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

/// How a field is displayed by [`reflect_fmt`]. Ordinary values use `Debug`, including
/// [`crate::secret::SecretBytes`] whose own implementation is already redacted.
pub trait ReflectValue {
    /// Write the field value without its name or surrounding separators.
    fn fmt_value(&self, out: &mut dyn fmt::Write) -> fmt::Result;
}

impl<T: fmt::Debug + ?Sized> ReflectValue for T {
    fn fmt_value(&self, out: &mut dyn fmt::Write) -> fmt::Result {
        write!(out, "{self:?}")
    }
}

impl<T> ReflectValue for Secret<T> {
    fn fmt_value(&self, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("[REDACTED]")
    }
}

// Each unrolled field has its own concrete type. Method lookup first tries the
// by-value leaf implementation, then borrows the wrapper for a reflected record.
// The two receiver types are disjoint even when a record implements Debug.
struct Field<'a, T>(&'a T);

trait WriteField {
    fn write_value(self, out: &mut dyn fmt::Write) -> fmt::Result;
}

impl<T: ReflectValue> WriteField for Field<'_, T> {
    fn write_value(self, out: &mut dyn fmt::Write) -> fmt::Result {
        self.0.fmt_value(out)
    }
}

impl<T> WriteField for &Field<'_, T> {
    fn write_value(self, out: &mut dyn fmt::Write) -> fmt::Result {
        out.write_str("{")?;
        reflect_fmt(self.0, out)?;
        out.write_str("}")
    }
}

/// Write `name=value, name=value` in declaration order, stopping on the first writer error.
/// Fields use [`ReflectValue`] when available. Other reflected records are written
/// recursively as `{name=value, ...}`. An empty top-level record writes nothing.
#[inline]
pub fn reflect_fmt<T>(this: &T, out: &mut dyn fmt::Write) -> fmt::Result {
    let mut first = true;
    inline for (name, val) in this {
        if !first {
            out.write_str(", ")?;
        }
        first = false;
        out.write_str(name)?;
        out.write_str("=")?;
        Field(val).write_value(out)?;
    }
    Ok(())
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

#[cfg(test)]
mod tests {
    use core::fmt;
    use core::hash::{Hash, Hasher};

    use blaze_own::FixedString;

    use crate::hash::FixedHasher;
    use crate::reflect::{reflect_eq, reflect_fmt, reflect_hash};
    use crate::secret::{Secret, SecretBytes};

    #[blaze::reflect]
    struct Empty {}

    #[test]
    fn empty_records_compare_equal_and_write_nothing() {
        let empty = Empty {};
        assert!(reflect_eq(&empty, &Empty {}));
        let mut state = FixedHasher::default();
        let before = state.finish();
        reflect_hash(&empty, &mut state);
        assert_eq!(state.finish(), before);
        let mut out = FixedString::<1>::new();
        assert_eq!(reflect_fmt(&empty, &mut out), Ok(()));
        assert!(out.is_empty());
    }

    #[blaze::reflect]
    struct Pair {
        first: u32,
        second: u32,
    }

    fn digest(pair: &Pair) -> u64 {
        let mut state = FixedHasher::default();
        reflect_hash(pair, &mut state);
        state.finish()
    }

    #[test]
    fn equality_and_hash_visit_both_fields_in_order() {
        let pair = Pair { first: 2, second: 5 };
        let same = Pair { first: 2, second: 5 };
        assert!(reflect_eq(&pair, &same));
        assert_eq!(digest(&pair), digest(&same));
        let mut expected = FixedHasher::default();
        pair.first.hash(&mut expected);
        pair.second.hash(&mut expected);
        assert_eq!(digest(&pair), expected.finish());

        for other in [
            Pair { first: 1, second: 5 },
            Pair { first: 2, second: 6 },
            Pair { first: 5, second: 2 },
        ] {
            assert!(!reflect_eq(&pair, &other));
            assert_ne!(digest(&pair), digest(&other));
        }
    }

    #[blaze::reflect]
    struct Login {
        user: &'static str,
        token: Secret<u64>,
        key: SecretBytes<4>,
        active: bool,
    }

    fn login() -> Login {
        Login {
            user: "Zoë",
            token: Secret::new(987654),
            key: SecretBytes::new(*b"hide"),
            active: true,
        }
    }

    #[test]
    fn formatting_redacts_both_secret_types_and_preserves_field_order() {
        let mut out = FixedString::<96>::new();
        assert_eq!(reflect_fmt(&login(), &mut out), Ok(()));
        assert_eq!(out.as_str(), "user=\"Zoë\", token=[REDACTED], key=[REDACTED], active=true");
    }

    #[blaze::reflect]
    struct Session {
        login: Login,
        id: u32,
    }

    #[test]
    fn nested_records_redact_secrets_without_debug() {
        let session = Session { login: login(), id: 42 };
        let mut out = FixedString::<96>::new();
        assert_eq!(reflect_fmt(&session, &mut out), Ok(()));
        assert_eq!(
            out.as_str(),
            "login={user=\"Zoë\", token=[REDACTED], key=[REDACTED], active=true}, id=42"
        );

        let mut short = FixedString::<12>::new();
        assert_eq!(reflect_fmt(&session, &mut short), Err(fmt::Error));
        assert_eq!(short.as_str(), "login={user=");
    }

    #[test]
    fn formatting_propagates_value_write_failure() {
        let mut out = FixedString::<6>::new();
        assert_eq!(reflect_fmt(&Pair { first: 2, second: 5 }, &mut out), Err(fmt::Error));
        assert_eq!(out.as_str(), "first=");
    }

    #[test]
    fn type_struct_from_synthesizes_partial_and_soa_columns_via_bstd_reflect() {
        use blaze_own::DropWith;

        use crate::reflect::{
            ComptimeTypeArena, FieldVis, PrimType, StructDesc, StructFieldDesc, StructRepr, Type,
            TypeExprKind, TypeKey,
        };
        use crate::test::expect_ok;

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let f32_ty = expect_ok(arena.prim(PrimType::F32));
            let u64_ty = expect_ok(arena.prim(PrimType::U64));
            let opt_u64 = expect_ok(Type::option_of(&mut arena, u64_ty));
            let vec_f32 = expect_ok(Type::vec_of(&mut arena, f32_ty));

            let synth = expect_ok(Type::struct_from(
                &mut arena,
                TypeKey::of_named("demo::CustomPatch"),
                &[],
                StructDesc {
                    fields: &[
                        StructFieldDesc { name: "id", ty: opt_u64, vis: FieldVis::Pub },
                        StructFieldDesc { name: "xs", ty: vec_f32, vis: FieldVis::Pub },
                    ],
                    repr: StructRepr::C,
                },
            ));

            let Some(entry) = arena.get_synthesized_by_ty(synth) else {
                panic!("missing synthesized struct");
            };
            assert_eq!(entry.repr, StructRepr::C);
            let [id, xs] = arena.synthesized_fields(entry) else {
                panic!("expected two synthesized fields");
            };
            assert_eq!(arena.str_at(id.name), "id");
            assert_eq!(arena.kind_of(id.ty), Some(TypeExprKind::OptionOf(u64_ty)));
            assert_eq!(arena.str_at(xs.name), "xs");
            assert_eq!(arena.kind_of(xs.ty), Some(TypeExprKind::VecOf(f32_ty)));

            arena.drop_with(alloc);
        }
    }
}
