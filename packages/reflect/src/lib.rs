//! Compile-time reflection for functions, enums and structural values.
//!
//! [`fn_info`] exposes a reflected function's signature, purity and transitive code identity.
//!
//! Under Blaze, `reflect_eq`, `reflect_hash` and `reflect_fmt` walk the fields of a
//! `#[blaze::reflect]` struct in declaration order. Each operation requires only its own
//! field traits. Formatting descends into reflected records that lack a leaf formatter.
//! Secrets support redacted formatting but deliberately omit equality and hashing.
//!
//! - [`Enum`] and [`UnitEnum`] are compiler-builtin marker traits automatically satisfied by
//!   every `enum` (and every fieldless `enum` for [`UnitEnum`]) under Blaze, and provably
//!   disjoint from structs and primitives during coherence.
//! - [`EnumMeta`] gives every enum zero-cost `as_str`, `as_lowercase_str`, `as_snake_str`,
//!   `variant_index`, and `variant_count` methods (without moving non-`Copy` payloads).
//! - [`FromVariantStr`] parses any fieldless enum by its exact Rust variant name (always
//!   unambiguous because Rust forbids duplicate variant identifiers).
//! - [`FromLowercaseStr`] and [`FromSnakeStr`] parse fieldless enums by ASCII-lowercase or
//!   `snake_case` variant name, gated by `where const { has_unique_lowercase_variants::<E>() }`
//!   and `where const { has_unique_snake_variants::<E>() }` so case-colliding enums (such as
//!   `enum Weird { SomeEnum, someenum }` or `enum Ambig { FooBar, foo_bar }`) fail to compile
//!   instead of silently shadowing a variant.
//!
//! Under `rustc` (`cfg(not(blaze))`), the traits and `const fn` helpers compile cleanly as plain
//! Rust ("Two builders"), while the compiler-backed `#[rustc_intrinsic]` declarations and
//! `inline for` / `where const` blanket impls live in `extended.rs` (`cfg(blaze)`).

#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items, adt_const_params, unsized_const_params))]
#![feature(allocator_ext, custom_inner_attributes, intrinsics, register_tool, rustc_attrs)]
#![register_tool(blaze)]
#![allow(internal_features, reason = "compiler-backed reflection intrinsics")]
#![deny(unsafe_code)]

#![deny(blaze::std_use)]

pub mod comptime;

mod function;
pub use function::{CodeDigest, FnInfo, FnParamInfo, ReflectFn, fn_info};

#[cfg(blaze)]
mod extended;

#[cfg(blaze)]
pub use extended::{
    ReflectValue, auto_clone, auto_copy, auto_debug_fmt, auto_eq_assert, auto_hash, auto_partial_eq,
    reflect_fmt,
};

/// Compare fields of the same type in declaration order using each field's `PartialEq`.
/// The shared type parameter fixes both field count and order.
#[cfg(blaze)]
pub use extended::auto_partial_eq as reflect_eq;

/// Hash each field using its `Hash` implementation in declaration order. For reproducible
/// hashes use deterministic fields and the same seed, e.g. `blaze_hash::FixedHasher::default()`.
#[cfg(blaze)]
pub use extended::auto_hash as reflect_hash;

/// Compiler-builtin marker trait satisfied by every `enum` type (unit or payload, including
/// uninhabited enums). Provably disjoint from structs, unions, and primitives.
///
/// Under Blaze (`cfg(blaze)`), this is `core::reflect::Enum` (`#[lang = "blaze_enum"]`).
#[cfg(blaze)]
pub use core::reflect::Enum;

/// Compiler-builtin marker trait satisfied by every `enum` type (unit or payload, including
/// uninhabited enums). Plain Rust stub under `rustc` (`cfg(not(blaze))`).
#[cfg(not(blaze))]
pub trait Enum {}

/// Compiler-builtin marker trait satisfied by every fieldless (`CtorKind::Unit`) `enum` type.
///
/// Under Blaze (`cfg(blaze)`), this is `core::reflect::UnitEnum` (`#[lang = "blaze_unit_enum"]`).
#[cfg(blaze)]
pub use core::reflect::UnitEnum;

/// Compiler-builtin marker trait satisfied by every fieldless (`CtorKind::Unit`) `enum` type.
/// Plain Rust stub under `rustc` (`cfg(not(blaze))`).
#[cfg(not(blaze))]
pub trait UnitEnum: Enum {}

/// Zero-cost compile-time metadata reflection for every enum (`E: Enum`).
pub trait EnumMeta: Enum {
    /// Exact Rust declaration name of the active variant (with any raw `r#` prefix stripped).
    fn as_str(&self) -> &'static str;
    /// ASCII-lowercased name of the active variant.
    fn as_lowercase_str(&self) -> &'static str;
    /// `snake_case` name of the active variant.
    fn as_snake_str(&self) -> &'static str;
    /// `kebab-case` name of the active variant.
    fn as_kebab_str(&self) -> &'static str;
    /// `SCREAMING_SNAKE_CASE` name of the active variant.
    fn as_screaming_str(&self) -> &'static str;
    /// Zero-based declaration index of the active variant.
    fn variant_index(&self) -> usize;
    /// Total number of declared variants on `Self`.
    fn variant_count() -> usize;
}

/// Closed-vocabulary enum exposing its complete variant slice and canonical wire names
/// as compile-time constants (`ALL`, `NAMES`).
pub trait EnumVocab: Sized + 'static {
    /// Every variant of `Self` in declaration order.
    const ALL: &'static [Self];
    /// Canonical wire name of each variant in [`Self::ALL`] (same length and order).
    const NAMES: &'static [&'static str];
}

/// Exact variant-name parsing for every fieldless enum (`E: UnitEnum`).
pub trait FromVariantStr: UnitEnum + Sized {
    /// Parses `s` against each variant's exact declaration name (with any `r#` prefix stripped).
    fn from_variant_str(s: &str) -> Option<Self>;
}

/// ASCII-lowercase variant-name parsing for fieldless enums with pairwise-distinct lowercase
/// variant names (`where const { has_unique_lowercase_variants::<Self>() }`).
pub trait FromLowercaseStr: UnitEnum + Sized {
    /// Parses `s` against each variant's ASCII-lowercased name.
    fn from_lowercase_str(s: &str) -> Option<Self>;
}

/// `snake_case` variant-name parsing for fieldless enums with pairwise-distinct `snake_case`
/// variant names (`where const { has_unique_snake_variants::<Self>() }`).
pub trait FromSnakeStr: UnitEnum + Sized {
    /// Parses `s` against each variant's `snake_case` name.
    fn from_snake_str(s: &str) -> Option<Self>;
}

/// `kebab-case` variant-name parsing for fieldless enums with pairwise-distinct `kebab-case`
/// variant names (`where const { has_unique_kebab_variants::<Self>() }`).
pub trait FromKebabStr: UnitEnum + Sized {
    /// Parses `s` against each variant's `kebab-case` name.
    fn from_kebab_str(s: &str) -> Option<Self>;
}

/// `SCREAMING_SNAKE_CASE` variant-name parsing for fieldless enums with pairwise-distinct
/// `SCREAMING_SNAKE_CASE` variant names (`where const { has_unique_screaming_variants::<Self>() }`).
pub trait FromScreamingStr: UnitEnum + Sized {
    /// Parses `s` against each variant's `SCREAMING_SNAKE_CASE` name.
    fn from_screaming_str(s: &str) -> Option<Self>;
}

/// Returns `true` if `T` is an `enum` type.
pub const fn is_enum<T: ?Sized>() -> bool {
    #[cfg(blaze)]
    {
        extended::blaze_is_enum::<T>()
    }
    #[cfg(not(blaze))]
    {
        false
    }
}

/// Returns `true` if `T` is a fieldless (`UnitEnum`) `enum` type.
pub const fn is_unit_enum<T: ?Sized>() -> bool {
    #[cfg(blaze)]
    {
        extended::blaze_is_unit_enum::<T>()
    }
    #[cfg(not(blaze))]
    {
        false
    }
}

/// Returns the number of declared variants of `T` (`0` for non-enums and uninhabited enums).
pub const fn variant_count<T: ?Sized>() -> usize {
    #[cfg(blaze)]
    {
        extended::blaze_variant_count::<T>()
    }
    #[cfg(not(blaze))]
    {
        0
    }
}

/// Returns the declared name of variant `index` of enum `T` (with any `r#` prefix stripped), or
/// `""` if `T` is not an enum or `index >= variant_count::<T>()`.
pub const fn variant_name<T: ?Sized>(index: usize) -> &'static str {
    #[cfg(blaze)]
    {
        extended::blaze_variant_name::<T>(index)
    }
    #[cfg(not(blaze))]
    {
        let _ = index;
        ""
    }
}

/// Compiler-backed intrinsic wrapper returning the declared name of field `field` of variant
/// `variant` of `T` (with any `r#` prefix stripped; decimal index for tuple fields), or `""` if
/// out of range or `T` has no fields.
pub const fn blaze_field_name<T: ?Sized>(variant: usize, field: usize) -> &'static str {
    #[cfg(blaze)]
    {
        extended::blaze_field_name::<T>(variant, field)
    }
    #[cfg(not(blaze))]
    {
        let _ = (variant, field);
        ""
    }
}

/// Compiler-backed intrinsic wrapper returning the deterministic 32-byte BLAKE3 structural schema
/// hash of persistable ground type `T`.
pub const fn blaze_type_schema_hash<T: ?Sized>() -> [u8; 32] {
    #[cfg(blaze)]
    {
        extended::blaze_type_schema_hash::<T>()
    }
    #[cfg(not(blaze))]
    {
        [0u8; 32]
    }
}

/// Hashes a concrete function item or closure and its signature at compile time.
/// Host builds lack compiler body facts and cannot supply this identity.
pub const fn blaze_fn_code_hash<F>() -> [u8; 32] {
    #[cfg(blaze)]
    {
        const { extended::blaze_fn_code_hash::<F>() }
    }
    #[cfg(not(blaze))]
    {
        panic!("blaze_fn_code_hash requires Blaze compiler body facts")
    }
}

/// Compiler-backed intrinsic wrapper returning the deterministic 32-byte code identity of
/// concrete function item or closure type `F` (refuses `fn` pointers at compile time).
pub const fn blaze_code_id<F: ?Sized>() -> [u8; 32] {
    #[cfg(blaze)]
    {
        extended::blaze_code_id::<F>()
    }
    #[cfg(not(blaze))]
    {
        [0u8; 32]
    }
}

/// Single-home deterministic compile-time field & type reflection descriptors
/// (`FieldDesc` / `FieldInfo`, `TypeReflect`, `TypeTag`, `ReflectType`).
pub use blaze_data::reflect::{FieldDesc, FieldDesc as FieldInfo, ReflectType, TypeReflect, TypeTag};

/// Single-home typed comptime structural type construction (`Type::struct_from`, `StructDesc`,
/// `FieldVis`, `StructRepr`, `SynthesizedStructKey`) and checked `comptime for` impl expansion
/// (Rule 30: re-exported directly from [`blaze_comptime`], zero duplicate reflection subsystems).
pub use blaze_comptime::impl_for;
pub use blaze_comptime::types as meta;
pub use blaze_comptime::types::{
    ComptimeType, ComptimeTypeArena, FieldDesc as StructFieldDesc, FieldVis, IdentError, PrimType,
    SourceStructEntry, StructDesc, StructRepr, SynthesizedField, SynthesizedStructEntry,
    SynthesizedStructKey, Type, TypeExprKind, TypeKey, TypeSynthesisError, diff_fn_key, is_rust_keyword,
    partial_fn_key, soa_columns_fn_key, synthesize_diff, synthesize_mapped_fields,
    synthesize_partial, synthesize_soa_columns, validate_ident,
};

/// Zero-sized compile-time field iterable marker returned by [`fields_of`].
///
/// Consumed at compile time by `inline for f in fields_of::<T>() { ... }`, where Blaze unrolls
/// the loop body once per declared field of `T`, binding `f` to
/// `{ name, index, offset, size, align, ty_name, type_tag }` and rewriting `x.[f]` to direct
/// field access `x.<field>`.
pub struct FieldsOf<T: ?Sized>(core::marker::PhantomData<fn(T) -> T>);

impl<T: ?Sized> Clone for FieldsOf<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ?Sized> Copy for FieldsOf<T> {}

/// Returns the compile-time field iterable marker for `T`.
///
/// Recognized directly by Blaze's `inline for f in bstd::reflect::fields_of::<T>() { ... }`
/// (or `use bstd::reflect::fields_of; inline for f in fields_of::<T>() { ... }`) to unroll
/// over every declared field of a named struct, tuple struct, tuple, or structural record.
#[inline(always)]
pub const fn fields_of<T: ?Sized>() -> FieldsOf<T> {
    FieldsOf(core::marker::PhantomData)
}

#[cfg(blaze)]
pub use extended::reflect_fields_in;

/// Returns the declared name of field `field` of variant `variant` of type `T` (with any `r#`
/// prefix stripped; decimal index for tuple fields), or `""` if out of range or `T` has no
/// fields.
pub const fn field_name<T: 'static>(variant: usize, field: usize) -> &'static str {
    blaze_field_name::<T>(variant, field)
}

/// Returns the deterministic 32-byte BLAKE3 structural schema hash of persistable type `T`.
pub const fn type_schema_hash<T: 'static>() -> [u8; 32] {
    blaze_type_schema_hash::<T>()
}

/// Hashes the transitive implementation, signature and capture types of `F`.
/// Function pointers have no statically determined implementation. Captured values
/// are runtime inputs and must be included separately in a memoization key.
pub const fn fn_code_hash<F>() -> [u8; 32] {
    blaze_fn_code_hash::<F>()
}

/// Returns the deterministic 128-bit structural schema fingerprint of persistable type `T`,
/// derived from the low 16 bytes of [`type_schema_hash::<T>()`].
///
/// Matches compiler-emitted `blaze_build::hot_schema::HotTypeSchema::schema_hash` bit-for-bit so
/// user-written `#[comptime]` migration helpers and Blaze's runtime hot-state migrator share one
/// canonical schema identity.
pub const fn type_schema_hash_u128<T: 'static>() -> u128 {
    let d = type_schema_hash::<T>();
    u128::from_le_bytes([
        d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
        d[8], d[9], d[10], d[11], d[12], d[13], d[14], d[15],
    ])
}

/// Returns the deterministic 32-byte code identity of concrete function item or closure `F`.
///
/// Passing a `fn` pointer is refused at compile time.
pub const fn code_id_of<F: Copy>(_: F) -> [u8; 32] {
    blaze_code_id::<F>()
}

#[inline(always)]
const fn is_ascii_upper(b: u8) -> bool {
    b >= b'A' && b <= b'Z'
}

#[inline(always)]
const fn is_ascii_lower(b: u8) -> bool {
    b >= b'a' && b <= b'z'
}

#[inline(always)]
const fn is_ascii_digit(b: u8) -> bool {
    b >= b'0' && b <= b'9'
}

#[inline(always)]
const fn to_ascii_lower(b: u8) -> u8 {
    if is_ascii_upper(b) { b + 32 } else { b }
}

#[inline(always)]
const fn to_ascii_upper(b: u8) -> u8 {
    if is_ascii_lower(b) { b - 32 } else { b }
}

/// Streaming byte-level equality of `a` and `b` after ASCII lowercasing (UTF-8 safe).
pub const fn ascii_lower_eq(a: &str, b: &str) -> bool {
    let mut ab = a.as_bytes();
    let mut bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    while let (Some((&a0, a_rest)), Some((&b0, b_rest))) = (ab.split_first(), bb.split_first()) {
        if to_ascii_lower(a0) != to_ascii_lower(b0) {
            return false;
        }
        ab = a_rest;
        bb = b_rest;
    }
    true
}

/// Yields the next byte of `rest` converted into separated-word case (`snake_case`, `kebab-case`,
/// or `SCREAMING_SNAKE_CASE`) using the exact same boundary rule as Blaze's `inline for`
/// case-conversion helper (UTF-8 safe, zero allocation, zero indexing).
#[inline(always)]
const fn next_separated_byte(
    rest: &[u8],
    prev: Option<u8>,
    emitted_sep: bool,
    sep: u8,
    upper: bool,
) -> Option<(u8, &[u8], Option<u8>, bool)> {
    let Some((&b, tail)) = rest.split_first() else {
        return None;
    };
    if is_ascii_upper(b) {
        if let (Some(p), false) = (prev, emitted_sep) {
            let next = match tail.first() {
                Some(&n) => n,
                None => 0,
            };
            let boundary = p != b'_'
                && p != b'-'
                && (is_ascii_lower(p)
                    || is_ascii_digit(p)
                    || p >= 0x80
                    || (is_ascii_upper(p) && is_ascii_lower(next)));
            if boundary {
                return Some((sep, rest, prev, true));
            }
        }
        let out_b = if upper { b } else { b + 32 };
        Some((out_b, tail, Some(b), false))
    } else if b == b'_' {
        Some((sep, tail, Some(b), false))
    } else {
        let out_b = if upper { to_ascii_upper(b) } else { b };
        Some((out_b, tail, Some(b), false))
    }
}

/// Streaming byte-level equality of `a` and `b` after separated-word case conversion (UTF-8 safe).
const fn separated_eq(a: &str, b: &str, sep: u8, upper: bool) -> bool {
    let mut a_rest = a.as_bytes();
    let mut a_prev: Option<u8> = None;
    let mut a_sep = false;
    let mut b_rest = b.as_bytes();
    let mut b_prev: Option<u8> = None;
    let mut b_sep = false;
    loop {
        match (
            next_separated_byte(a_rest, a_prev, a_sep, sep, upper),
            next_separated_byte(b_rest, b_prev, b_sep, sep, upper),
        ) {
            (None, None) => return true,
            (Some((ac, na, npa, nas)), Some((bc, nb, npb, nbs))) => {
                if ac != bc {
                    return false;
                }
                a_rest = na;
                a_prev = npa;
                a_sep = nas;
                b_rest = nb;
                b_prev = npb;
                b_sep = nbs;
            }
            (Some(_), None) | (None, Some(_)) => return false,
        }
    }
}

/// Streaming byte-level equality of `a` and `b` after `snake_case` conversion (UTF-8 safe).
pub const fn snake_eq(a: &str, b: &str) -> bool {
    separated_eq(a, b, b'_', false)
}

/// Streaming byte-level equality of `a` and `b` after `kebab-case` conversion (UTF-8 safe).
pub const fn kebab_eq(a: &str, b: &str) -> bool {
    separated_eq(a, b, b'-', false)
}

/// Streaming byte-level equality of `a` and `b` after `SCREAMING_SNAKE_CASE` conversion (UTF-8 safe).
pub const fn screaming_eq(a: &str, b: &str) -> bool {
    separated_eq(a, b, b'_', true)
}

const fn has_unique_separated_variants<E: ?Sized>(sep: u8, upper: bool) -> bool {
    if !is_enum::<E>() {
        return false;
    }
    let n = variant_count::<E>();
    let mut i = 0;
    while i < n {
        let a = variant_name::<E>(i);
        let mut j = i + 1;
        while j < n {
            if separated_eq(a, variant_name::<E>(j), sep, upper) {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Returns `true` iff `E` is an enum whose declared variant names are pairwise distinct after
/// ASCII lowercasing.
pub const fn has_unique_lowercase_variants<E: ?Sized>() -> bool {
    if !is_enum::<E>() {
        return false;
    }
    let n = variant_count::<E>();
    let mut i = 0;
    while i < n {
        let a = variant_name::<E>(i);
        let mut j = i + 1;
        while j < n {
            if ascii_lower_eq(a, variant_name::<E>(j)) {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Returns `true` iff `E` is an enum whose declared variant names are pairwise distinct after
/// `snake_case` conversion.
pub const fn has_unique_snake_variants<E: ?Sized>() -> bool {
    has_unique_separated_variants::<E>(b'_', false)
}

/// Returns `true` iff `E` is an enum whose declared variant names are pairwise distinct after
/// `kebab-case` conversion.
pub const fn has_unique_kebab_variants<E: ?Sized>() -> bool {
    has_unique_separated_variants::<E>(b'-', false)
}

/// Returns `true` iff `E` is an enum whose declared variant names are pairwise distinct after
/// `SCREAMING_SNAKE_CASE` conversion.
pub const fn has_unique_screaming_variants<E: ?Sized>() -> bool {
    has_unique_separated_variants::<E>(b'_', true)
}

#[cfg(test)]
mod tests {
    use super::{
        FieldDesc, FieldInfo, FieldsOf, TypeReflect, TypeTag, ascii_lower_eq, fields_of, kebab_eq,
        screaming_eq, snake_eq,
    };

    #[test]
    fn fields_of_marker_is_zst_and_copy() {
        struct NonCopy {
            _value: u32,
        }
        let f: FieldsOf<NonCopy> = fields_of::<NonCopy>();
        let f2 = f;
        let _ = (f, f2);
        assert_eq!(core::mem::size_of::<FieldsOf<NonCopy>>(), 0);
        let info = FieldInfo::of::<u32>("x", 0, 0, "u32", TypeTag::U32);
        assert_eq!(info.name, "x");
        assert_eq!(info.size, 4);
        assert_eq!(info.align, 4);
        assert_eq!(info.ty_name, "u32");
        assert!(info.type_tag == TypeTag::U32);
        let from_raw = FieldDesc::from_raw("y", 1, 4, 8, 8, "f64", "f64");
        assert!(from_raw.type_tag == TypeTag::F64);
        let tr = TypeReflect::of::<NonCopy>("NonCopy", 0, &[]);
        assert_eq!(tr.size, 4);
        assert_eq!(tr.align, 4);
    }

    #[test]
    fn type_schema_hash_u128_matches_low_16_bytes_of_type_schema_hash() {
        let full = super::type_schema_hash::<u64>();
        let low = u128::from_le_bytes([
            full[0], full[1], full[2], full[3], full[4], full[5], full[6], full[7],
            full[8], full[9], full[10], full[11], full[12], full[13], full[14], full[15],
        ]);
        assert_eq!(super::type_schema_hash_u128::<u64>(), low);
    }

    #[test]
    fn ascii_lower_eq_detects_case_collisions() {
        assert!(ascii_lower_eq("SomeEnum", "someenum"));
        assert!(ascii_lower_eq("HTTPServer", "httpserver"));
        assert!(!ascii_lower_eq("Inspector", "Graph"));
        assert!(ascii_lower_eq("Café", "café"));
        assert!(!ascii_lower_eq("Café", "cafe"));
    }

    #[test]
    fn snake_eq_detects_snake_collisions_and_preserves_utf8() {
        assert!(snake_eq("FooBar", "foo_bar"));
        assert!(snake_eq("OnDeleteCascade", "on_delete_cascade"));
        assert!(snake_eq("HTTPServer", "http_server"));
        assert!(snake_eq("F32", "f32"));
        assert!(snake_eq("A1B", "a1_b"));
        assert!(snake_eq("A_B", "a_b"));
        assert!(!snake_eq("FooBar", "foobar"));
        assert!(snake_eq("CaféItem", "café_item"));
        assert!(!snake_eq("CaféItem", "cafe_item"));
    }

    #[test]
    fn kebab_and_screaming_eq_detect_collisions_and_preserve_utf8() {
        assert!(kebab_eq("FooBar", "foo_bar"));
        assert!(kebab_eq("OnDeleteCascade", "on-delete-cascade"));
        assert!(kebab_eq("HTTPServer", "http-server"));
        assert!(kebab_eq("A_B", "a-b"));
        assert!(!kebab_eq("FooBar", "foobar"));
        assert!(kebab_eq("CaféItem", "café-item"));
        assert!(screaming_eq("FooBar", "FOO_BAR"));
        assert!(screaming_eq("foo_bar", "FOO_BAR"));
        assert!(screaming_eq("HTTPServer", "HTTP_SERVER"));
        assert!(screaming_eq("F32", "f32"));
        assert!(!screaming_eq("FooBar", "FOOBAR"));
    }
}

/// A type description for a constant block in type position.
#[cfg(blaze)]
#[lang = "blaze_type_desc"]
#[derive(PartialEq, Eq, core::marker::ConstParamTy)]
pub enum TypeDesc {
    Existing(TypeKey),
    Record(&'static [FieldDesc]),
    Error(&'static str),
}

/// The private payload prevents constructing an identity from an integer.
#[cfg(blaze)]
#[repr(transparent)]
#[derive(PartialEq, Eq, core::marker::ConstParamTy)]
pub struct TypeKey(u128);

#[cfg(blaze)]
#[derive(PartialEq, Eq, core::marker::ConstParamTy)]
pub struct FieldDesc {
    pub name: &'static str,
    pub ty: TypeDesc,
}

#[cfg(blaze)]
#[rustc_intrinsic]
const fn type_id<T: ?Sized>() -> TypeKey;

#[cfg(blaze)]
impl TypeDesc {
    /// Preserve the identity of a concrete type, including its type arguments.
    pub const fn of<T: ?Sized + 'static>() -> Self {
        Self::Existing(type_id::<T>())
    }
}

/// The compiler leaves this projection open while a description needs arguments.
#[cfg(blaze)]
#[doc(hidden)]
#[lang = "blaze_described"]
pub trait Described<const VALUE: TypeDesc> {
    type Output;
}
