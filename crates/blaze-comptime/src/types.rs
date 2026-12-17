//! Typed comptime structural type construction (`comptime fn(T: Type) -> Type` and
//! `Type::struct_from(.{ fields, repr })`) — single canonical home across `bstd::reflect`,
//! `blaze-zir`, `blaze-typeck`, and `blaze-consteval` (Rule 30).
//!
//! Every synthesized struct receives a deterministic content-addressed [`SynthesizedStructKey`]
//! derived solely from `(comptime_fn_key, arg_type_keys, repr, fields)` with zero machine state
//! or file-relative spans (Rule 21), and is validated against invalid Rust identifiers, duplicate
//! field names, and direct or indirect recursive value-embedding cycles before registration.

#![blaze::sans_io]

use core::fmt;

use crate::{len64, wide};

use blaze_blake3::Hasher;
use blaze_own::cap::{BTreeMap, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, TextHead};

/// Domain separator for [`SynthesizedStructKey`] derivation.
pub const SYNTHESIZED_STRUCT_DOMAIN: &str = "blaze.comptime.synthesized_struct.v1";

/// Domain separator for [`SynthesizedEnumKey`] derivation (`Type::enum_from`, `KeyOf<T>`).
pub const SYNTHESIZED_ENUM_DOMAIN: &str = "blaze.comptime.synthesized_enum.v1";

/// Domain separator for [`TypeKey`] structural type derivations.
pub const TYPE_KEY_DOMAIN: &str = "blaze.comptime.type_key.v1";

/// Maximum number of fields permitted in one synthesized struct (Rule 18).
pub const MAX_SYNTHESIZED_FIELDS: usize = 1024;

/// Maximum number of unit variants permitted in a compact 1-byte `#[repr(u8)]` synthesized enum
/// (including `KeyOf<T>`).
pub const MAX_SYNTHESIZED_VARIANTS: usize = 256;

/// Maximum recursion depth for recursive value-embedding cycle checks (Rule 18).
pub const MAX_CYCLE_DEPTH: usize = 64;

/// Maximum total type-graph visits during one cycle check (Rule 18).
pub const MAX_CYCLE_VISITS: usize = MAX_SYNTHESIZED_FIELDS * 4;

/// Maximum number of generic arguments on a single `GenericApp` comptime type.
pub const MAX_GENERIC_ARGS: usize = 64;

/// Canonical 32-byte BLAKE3 content-addressed identity of a compile-time type or comptime
/// type-constructor function.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct TypeKey(pub [u8; 32]);

impl TypeKey {
    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Wraps an existing 32-byte content digest.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Low 128 bits of this content key (deterministic 128-bit `TypeId` fingerprint).
    #[inline]
    pub const fn low_u128(&self) -> u128 {
        let b = self.0;
        u128::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
        ])
    }

    /// Deterministic key for a primitive type.
    pub fn of_primitive(prim: PrimType) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[0u8, prim.as_u8()]);
        Self(h.finalize())
    }

    /// Deterministic key for a named item or comptime function path (e.g. `"crate::User"`,
    /// `"blaze::comptime::Partial"`).
    pub fn of_named(canonical_path: &str) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[1u8]);
        h.update(&len64(canonical_path.len()).to_le_bytes());
        h.update(canonical_path.as_bytes());
        Self(h.finalize())
    }

    /// Deterministic key for `Option<inner>`.
    pub fn of_option(inner: TypeKey) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[2u8]);
        h.update(&inner.0);
        Self(h.finalize())
    }

    /// Deterministic key for `[inner]` / slice.
    pub fn of_slice(inner: TypeKey) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[3u8]);
        h.update(&inner.0);
        Self(h.finalize())
    }

    /// Deterministic key for `Vec<inner>`.
    pub fn of_vec(inner: TypeKey) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[4u8]);
        h.update(&inner.0);
        Self(h.finalize())
    }

    /// Deterministic key for `&inner` or `&mut inner`.
    pub fn of_ref(mutable: bool, inner: TypeKey) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[5u8, u8::from(mutable)]);
        h.update(&inner.0);
        Self(h.finalize())
    }

    /// Deterministic key for `[elem; len]`.
    pub fn of_array(elem: TypeKey, len: u64) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[6u8]);
        h.update(&elem.0);
        h.update(&len.to_le_bytes());
        Self(h.finalize())
    }

    /// Deterministic key for a generic type application `Ctor<args..>`.
    pub fn of_generic(ctor_key: TypeKey, arg_keys: &[TypeKey]) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[7u8]);
        h.update(&ctor_key.0);
        h.update(&len64(arg_keys.len()).to_le_bytes());
        for arg in arg_keys {
            h.update(&arg.0);
        }
        Self(h.finalize())
    }
}

impl fmt::Debug for TypeKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "TypeKey({:02x}{:02x}{:02x}{:02x}..)",
            self.0[0], self.0[1], self.0[2], self.0[3]
        )
    }
}

/// Deterministic content-addressed identity of a comptime-synthesized struct:
/// `hash(comptime_fn_key, arg_type_keys, fields, repr)` (Rule 21: zero machine state,
/// zero source spans, 100% cacheable across invocations and crates).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct SynthesizedStructKey(pub [u8; 32]);

impl SynthesizedStructKey {
    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Converts this synthesized struct key into a [`TypeKey`].
    #[inline]
    pub const fn as_type_key(self) -> TypeKey {
        TypeKey(self.0)
    }

    /// Deterministic 128-bit `TypeId` fingerprint (low 16 little-endian bytes).
    #[inline]
    pub const fn type_id_u128(self) -> u128 {
        self.as_type_key().low_u128()
    }

    /// Derives the canonical [`SynthesizedStructKey`] from a comptime function key, argument
    /// type keys, representation, and ordered `(name, vis, ty_key)` field descriptors.
    pub fn derive<'a, I>(
        comptime_fn_key: TypeKey,
        arg_type_keys: &[TypeKey],
        repr: StructRepr,
        fields: I,
    ) -> Self
    where
        I: ExactSizeIterator<Item = (&'a str, FieldVis, TypeKey)>,
    {
        let mut h = Hasher::new_derive_key(SYNTHESIZED_STRUCT_DOMAIN);
        h.update(&comptime_fn_key.0);
        h.update(&len64(arg_type_keys.len()).to_le_bytes());
        for arg in arg_type_keys {
            h.update(&arg.0);
        }
        h.update(&[repr.as_u8()]);
        h.update(&len64(fields.len()).to_le_bytes());
        for (name, vis, ty_key) in fields {
            h.update(&len64(name.len()).to_le_bytes());
            h.update(name.as_bytes());
            h.update(&[vis.as_u8()]);
            h.update(&ty_key.0);
        }
        Self(h.finalize())
    }
}

impl fmt::Debug for SynthesizedStructKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "SynthesizedStructKey({:02x}{:02x}{:02x}{:02x}..)",
            self.0[0], self.0[1], self.0[2], self.0[3]
        )
    }
}

/// Deterministic content-addressed identity of a comptime-synthesized enum
/// (`Type::enum_from` / `KeyOf<T>`): `hash(comptime_fn_key, arg_type_keys, name, repr, variants)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct SynthesizedEnumKey(pub [u8; 32]);

impl SynthesizedEnumKey {
    /// Returns the raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Converts this synthesized enum key into a [`TypeKey`].
    #[inline]
    pub const fn as_type_key(self) -> TypeKey {
        TypeKey(self.0)
    }

    /// Deterministic 128-bit `TypeId` fingerprint (low 16 little-endian bytes).
    #[inline]
    pub const fn type_id_u128(self) -> u128 {
        self.as_type_key().low_u128()
    }

    /// Derives the canonical [`SynthesizedEnumKey`] from a comptime function key, argument type
    /// keys, enum name, representation, and ordered `(variant_name, discriminant)` pairs.
    pub fn derive<'a, I>(
        comptime_fn_key: TypeKey,
        arg_type_keys: &[TypeKey],
        enum_name: &str,
        repr: EnumRepr,
        variants: I,
    ) -> Self
    where
        I: ExactSizeIterator<Item = (&'a str, u16)>,
    {
        let mut h = Hasher::new_derive_key(SYNTHESIZED_ENUM_DOMAIN);
        h.update(&comptime_fn_key.0);
        h.update(&len64(arg_type_keys.len()).to_le_bytes());
        for arg in arg_type_keys {
            h.update(&arg.0);
        }
        h.update(&len64(enum_name.len()).to_le_bytes());
        h.update(enum_name.as_bytes());
        h.update(&[repr.as_u8()]);
        h.update(&len64(variants.len()).to_le_bytes());
        for (name, disc) in variants {
            h.update(&len64(name.len()).to_le_bytes());
            h.update(name.as_bytes());
            h.update(&disc.to_le_bytes());
        }
        Self(h.finalize())
    }
}

impl fmt::Debug for SynthesizedEnumKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "SynthesizedEnumKey({:02x}{:02x}{:02x}{:02x}..)",
            self.0[0], self.0[1], self.0[2], self.0[3]
        )
    }
}

/// Discriminant representation of a comptime-synthesized enum (`Type::enum_from` / `KeyOf<T>`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[repr(u8)]
pub enum EnumRepr {
    /// Compact 1-byte `#[repr(u8)]` (default for `KeyOf<T>` and unit enums with <= 256 variants).
    #[default]
    U8 = 0,
    /// 2-byte `#[repr(u16)]`.
    U16 = 1,
    /// 4-byte `#[repr(u32)]`.
    U32 = 2,
    /// Default Rust enum representation (`#[repr(Rust)]`).
    Rust = 3,
}

impl EnumRepr {
    /// Canonical numeric tag for hashing.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::U8 => 0,
            Self::U16 => 1,
            Self::U32 => 2,
            Self::Rust => 3,
        }
    }

    /// Canonical `#[repr(...)]` spelling.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::Rust => "Rust",
        }
    }

    /// Discriminant byte width of a fieldless enum with this representation and `variant_count`.
    #[inline]
    pub const fn byte_size_for_count(self, variant_count: usize) -> u32 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::Rust => {
                if variant_count <= 1 {
                    0
                } else if variant_count <= MAX_SYNTHESIZED_VARIANTS {
                    1
                } else {
                    2
                }
            }
        }
    }

    /// Discriminant byte width of a non-empty fieldless enum with this representation.
    #[inline]
    pub const fn byte_size(self) -> u32 {
        self.byte_size_for_count(2)
    }

    /// Maximum discriminant value representable under this representation.
    #[inline]
    pub const fn max_discriminant(self) -> u16 {
        match self {
            Self::U8 => 255,
            Self::U16 | Self::U32 | Self::Rust => u16::MAX,
        }
    }

    /// Maximum number of unit variants permitted under this representation.
    #[inline]
    pub const fn max_variants(self) -> usize {
        match self {
            Self::U8 => MAX_SYNTHESIZED_VARIANTS,
            Self::U16 | Self::U32 | Self::Rust => MAX_SYNTHESIZED_FIELDS,
        }
    }
}

/// Field visibility for a comptime-constructed struct field.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[repr(u8)]
pub enum FieldVis {
    #[default]
    Private = 0,
    Pub = 1,
    PubCrate = 2,
    PubSuper = 3,
}

impl FieldVis {
    pub(crate) const fn as_u8(self) -> u8 {
        match self {
            Self::Private => 0,
            Self::Pub => 1,
            Self::PubCrate => 2,
            Self::PubSuper => 3,
        }
    }

    /// Canonical Rust visibility spelling (`""` for private).
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Private => "",
            Self::Pub => "pub",
            Self::PubCrate => "pub(crate)",
            Self::PubSuper => "pub(super)",
        }
    }

    /// Returns `true` when the field is publicly visible (`pub`).
    #[inline]
    pub const fn is_pub(self) -> bool {
        matches!(self, Self::Pub)
    }
}

/// Memory layout representation of a comptime-constructed struct.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[repr(u8)]
pub enum StructRepr {
    #[default]
    Rust = 0,
    C = 1,
    Packed = 2,
    Wire = 3,
}

impl StructRepr {
    const fn as_u8(self) -> u8 {
        match self {
            Self::Rust => 0,
            Self::C => 1,
            Self::Packed => 2,
            Self::Wire => 3,
        }
    }

    /// Canonical `#[repr(...)]` spelling.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "Rust",
            Self::C => "C",
            Self::Packed => "packed",
            Self::Wire => "wire",
        }
    }
}

/// Built-in primitive types representable directly in comptime type construction.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum PrimType {
    Bool = 0,
    I8 = 1,
    I16 = 2,
    I32 = 3,
    I64 = 4,
    I128 = 5,
    Isize = 6,
    U8 = 7,
    U16 = 8,
    U32 = 9,
    U64 = 10,
    U128 = 11,
    Usize = 12,
    F16 = 13,
    F32 = 14,
    F64 = 15,
    F128 = 16,
    Char = 17,
    Str = 18,
    Unit = 19,
    Never = 20,
}

impl PrimType {
    const fn as_u8(self) -> u8 {
        match self {
            Self::Bool => 0,
            Self::I8 => 1,
            Self::I16 => 2,
            Self::I32 => 3,
            Self::I64 => 4,
            Self::I128 => 5,
            Self::Isize => 6,
            Self::U8 => 7,
            Self::U16 => 8,
            Self::U32 => 9,
            Self::U64 => 10,
            Self::U128 => 11,
            Self::Usize => 12,
            Self::F16 => 13,
            Self::F32 => 14,
            Self::F64 => 15,
            Self::F128 => 16,
            Self::Char => 17,
            Self::Str => 18,
            Self::Unit => 19,
            Self::Never => 20,
        }
    }

    /// Canonical Rust type spelling.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
            Self::Usize => "usize",
            Self::F16 => "f16",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::F128 => "f128",
            Self::Char => "char",
            Self::Str => "str",
            Self::Unit => "()",
            Self::Never => "!",
        }
    }

    /// Deterministic [`TypeKey`] of this primitive.
    #[inline]
    pub fn type_key(self) -> TypeKey {
        TypeKey::of_primitive(self)
    }
}

/// Compact 4-byte handle to a first-class comptime `Type` inside a [`ComptimeTypeArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ComptimeType(pub u32);

/// Byte range into a [`ComptimeTypeArena`]'s flat UTF-8 string pool.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct TextSpan {
    pub start: u32,
    pub len: u32,
}

/// Descriptor for one field passed to `Type::struct_from(.{ fields, repr })`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldDesc<'a> {
    pub name: &'a str,
    pub ty: ComptimeType,
    pub vis: FieldVis,
}

impl<'a> FieldDesc<'a> {
    /// Constructs a field descriptor with explicit visibility.
    #[inline]
    pub const fn new(name: &'a str, ty: ComptimeType, vis: FieldVis) -> Self {
        Self { name, ty, vis }
    }

    /// Constructs a `pub` field descriptor.
    #[inline]
    pub const fn pub_field(name: &'a str, ty: ComptimeType) -> Self {
        Self { name, ty, vis: FieldVis::Pub }
    }

    /// Constructs a private field descriptor.
    #[inline]
    pub const fn private_field(name: &'a str, ty: ComptimeType) -> Self {
        Self { name, ty, vis: FieldVis::Private }
    }
}

/// Field descriptor paired with an optional doc string preserved across `Pick`, `Omit`,
/// `Partial`, and `Required`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DocumentedFieldDesc<'a> {
    pub field: FieldDesc<'a>,
    pub doc: &'a str,
}

impl<'a> DocumentedFieldDesc<'a> {
    /// Constructs a documented field descriptor with explicit visibility.
    #[inline]
    pub const fn new(name: &'a str, ty: ComptimeType, vis: FieldVis, doc: &'a str) -> Self {
        Self { field: FieldDesc::new(name, ty, vis), doc }
    }

    /// Constructs a documented `pub` field descriptor.
    #[inline]
    pub const fn pub_field(name: &'a str, ty: ComptimeType, doc: &'a str) -> Self {
        Self { field: FieldDesc::pub_field(name, ty), doc }
    }
}

/// Descriptor for one unit variant passed to `Type::enum_from`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EnumVariantDesc<'a> {
    pub name: &'a str,
    pub discriminant: u16,
}

impl<'a> EnumVariantDesc<'a> {
    /// Constructs a unit enum variant descriptor.
    #[inline]
    pub const fn unit(name: &'a str, discriminant: u16) -> Self {
        Self { name, discriminant }
    }
}

/// Complete unit-enum description passed to `Type::enum_from(desc)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EnumDesc<'a> {
    pub name: &'a str,
    pub repr: EnumRepr,
    pub variants: &'a [EnumVariantDesc<'a>],
}

impl<'a> EnumDesc<'a> {
    /// Constructs a compact 1-byte `#[repr(u8)]` [`EnumDesc`].
    #[inline]
    pub const fn repr_u8(name: &'a str, variants: &'a [EnumVariantDesc<'a>]) -> Self {
        Self { name, repr: EnumRepr::U8, variants }
    }

    /// Constructs an [`EnumDesc`] with an explicit [`EnumRepr`].
    #[inline]
    pub const fn with_repr(
        name: &'a str,
        repr: EnumRepr,
        variants: &'a [EnumVariantDesc<'a>],
    ) -> Self {
        Self { name, repr, variants }
    }
}

/// Complete structural description passed to `Type::struct_from(desc)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StructDesc<'a> {
    pub fields: &'a [FieldDesc<'a>],
    pub repr: StructRepr,
}

impl<'a> StructDesc<'a> {
    /// Constructs a [`StructDesc`] with default `StructRepr::Rust`.
    #[inline]
    pub const fn rust(fields: &'a [FieldDesc<'a>]) -> Self {
        Self { fields, repr: StructRepr::Rust }
    }

    /// Constructs a [`StructDesc`] with an explicit representation.
    #[inline]
    pub const fn with_repr(fields: &'a [FieldDesc<'a>], repr: StructRepr) -> Self {
        Self { fields, repr }
    }
}

/// Reason a candidate identifier was refused by [`validate_ident`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IdentError {
    /// Identifier is empty (or empty after `r#`).
    Empty,
    /// Single underscore `_` is a wildcard pattern, not a valid field or method identifier.
    SingleUnderscore,
    /// First character cannot start a Rust identifier (must be alphabetic or `_`).
    InvalidStart { ch: char },
    /// Subsequent character cannot continue a Rust identifier (must be alphanumeric or `_`).
    InvalidContinue { ch: char, byte_offset: usize },
    /// Identifier is a strict or reserved Rust keyword without raw `r#` escaping (or an
    /// un-escapable raw keyword such as `r#crate`, `r#self`, `r#Self`, `r#super`, `r#_`).
    ReservedKeyword,
}

impl fmt::Display for IdentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Empty => f.write_str("identifier cannot be empty"),
            Self::SingleUnderscore => f.write_str("`_` is not a valid field or item identifier"),
            Self::InvalidStart { ch } => {
                write!(f, "character `{ch}` cannot start a Rust identifier")
            }
            Self::InvalidContinue { ch, byte_offset } => {
                write!(
                    f,
                    "character `{ch}` at byte {byte_offset} cannot continue a Rust identifier"
                )
            }
            Self::ReservedKeyword => f.write_str("identifier is a reserved Rust keyword"),
        }
    }
}

/// Returns `true` if `s` is a strict or reserved Rust keyword across editions 2015..=2024.
pub const fn is_rust_keyword(s: &str) -> bool {
    let b = s.as_bytes();
    matches!(
        b,
        b"as"
            | b"async"
            | b"await"
            | b"break"
            | b"const"
            | b"continue"
            | b"crate"
            | b"dyn"
            | b"else"
            | b"enum"
            | b"extern"
            | b"false"
            | b"fn"
            | b"for"
            | b"gen"
            | b"if"
            | b"impl"
            | b"in"
            | b"let"
            | b"loop"
            | b"match"
            | b"mod"
            | b"move"
            | b"mut"
            | b"pub"
            | b"ref"
            | b"return"
            | b"self"
            | b"Self"
            | b"static"
            | b"struct"
            | b"super"
            | b"trait"
            | b"true"
            | b"type"
            | b"unsafe"
            | b"use"
            | b"where"
            | b"while"
            | b"abstract"
            | b"become"
            | b"box"
            | b"do"
            | b"final"
            | b"macro"
            | b"override"
            | b"priv"
            | b"try"
            | b"typeof"
            | b"unsized"
            | b"virtual"
            | b"yield"
    )
}

/// Validates a candidate Rust identifier (plain or raw `r#ident`) for synthesized struct fields
/// and `comptime for` interpolated associated items.
pub fn validate_ident(name: &str) -> Result<(), IdentError> {
    let (raw, body) = match name.strip_prefix("r#") {
        Some(rest) => (true, rest),
        None => (false, name),
    };
    if body.is_empty() {
        return Err(IdentError::Empty);
    }
    if body == "_" {
        return Err(if raw { IdentError::ReservedKeyword } else { IdentError::SingleUnderscore });
    }
    if raw {
        if matches!(body, "crate" | "self" | "Self" | "super") {
            return Err(IdentError::ReservedKeyword);
        }
    } else if is_rust_keyword(body) {
        return Err(IdentError::ReservedKeyword);
    }
    let mut chars = body.char_indices();
    if let Some((_, first)) = chars.next() {
        if !(first == '_' || blaze_unicode::is_xid_start(first)) {
            return Err(IdentError::InvalidStart { ch: first });
        }
    }
    let prefix_len = if raw { 2 } else { 0 };
    for (idx, ch) in chars {
        if !blaze_unicode::is_xid_continue(ch) {
            return Err(IdentError::InvalidContinue { ch, byte_offset: prefix_len + idx });
        }
    }
    Ok(())
}

/// Strips any leading `r#` raw-identifier prefix so `foo` and `r#foo` compare equal for
/// collision and duplicate-field checks.
#[inline]
pub fn strip_raw_ident(name: &str) -> &str {
    name.strip_prefix("r#").unwrap_or(name)
}

/// Typed diagnostic emitted when comptime structural type synthesis fails.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TypeSynthesisError {
    /// A field name failed Rust identifier validation.
    InvalidFieldName { field_index: usize, name: TextHead<64>, reason: IdentError },
    /// Two fields in the same [`StructDesc`] share the same name.
    DuplicateField { name: TextHead<64>, first_index: usize, duplicate_index: usize },
    /// Direct or indirect by-value recursive self-embedding cycle detected.
    SelfEmbeddingCycle {
        struct_key: SynthesizedStructKey,
        field_index: usize,
        field_name: TextHead<64>,
    },
    /// A field referenced a [`ComptimeType`] handle not present in this arena.
    UnknownTypeHandle { field_index: usize, handle: ComptimeType },
    /// Field count exceeded [`MAX_SYNTHESIZED_FIELDS`].
    TooManyFields { count: usize, max: usize },
    /// Generic argument list exceeded [`MAX_GENERIC_ARGS`].
    TooManyGenericArgs { count: usize, max: usize },
    /// Type graph walk exceeded [`MAX_CYCLE_DEPTH`] during cycle detection.
    DepthLimitExceeded { max_depth: usize },
    /// The entire traversal exhausted its work budget.
    VisitLimitExceeded { max_visits: usize },
    /// Layout or field offset exceeds the representable byte range.
    LayoutOverflow,
    /// An existing type key describes a different type or metadata.
    ConflictingTypeKey { key: TypeKey },
    /// Target type passed to a reflection helper has no reflected struct fields.
    NotAStruct { ty: ComptimeType },
    /// Indexed access (`T[K]`) or `Pick`/`Omit` referenced a field key absent on `target`,
    /// carrying an edit-distance suggestion (when a close match exists) and valid field names.
    /// Sized <= 112 bytes so `TypeSynthesisError` stays within `clippy::result_large_err` (128 B).
    UnknownFieldKey {
        target: ComptimeType,
        key: TextHead<24>,
        suggestion: Option<TextHead<24>>,
        valid_keys: TextHead<48>,
    },
    /// `Pick` or `Omit` key list contained the same field key more than once.
    DuplicateFieldKey { key: TextHead<64>, first_index: usize, duplicate_index: usize },
    /// An enum or variant name failed Rust identifier validation.
    InvalidVariantName { variant_index: usize, name: TextHead<64>, reason: IdentError },
    /// Two variants in the same [`EnumDesc`] share the same name.
    DuplicateVariant { name: TextHead<64>, first_index: usize, duplicate_index: usize },
    /// Two variants in the same [`EnumDesc`] share the same discriminant value.
    DuplicateDiscriminant { discriminant: u16, first_index: usize, duplicate_index: usize },
    /// A variant discriminant exceeded the range of `repr` (e.g. > 255 for `#[repr(u8)]`).
    DiscriminantOutOfRange { variant_index: usize, discriminant: u16, repr: EnumRepr },
    /// Variant count exceeded the representation's limit (e.g. 256 for `#[repr(u8)]`).
    TooManyVariants { count: usize, max: usize },
    /// Lifetime argument to `Borrowed<'a, T>` / `BorrowedExcept<'a, T, ...>` was malformed.
    InvalidLifetime { lifetime: TextHead<64> },
    /// Target struct contained a non-wire-safe primitive (such as `usize`/`isize`) in `Archived<T>`.
    UnsupportedWirePrimitive { prim: PrimType },
    /// Explicit allocator refused growth.
    AllocFailed,
}

impl From<AllocFailure> for TypeSynthesisError {
    #[inline]
    fn from(_: AllocFailure) -> Self {
        Self::AllocFailed
    }
}

impl fmt::Display for TypeSynthesisError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidFieldName { field_index, name, reason } => write!(
                f,
                "invalid synthesized field name `{}` at index {field_index}: {reason}",
                name.kept()
            ),
            Self::DuplicateField { name, first_index, duplicate_index } => write!(
                f,
                "duplicate synthesized field `{}` (first at index {first_index}, repeated at index {duplicate_index})",
                name.kept()
            ),
            Self::SelfEmbeddingCycle { struct_key, field_index, field_name } => write!(
                f,
                "recursive self-embedding cycle in synthesized struct {struct_key:?} via field `{}` (index {field_index})",
                field_name.kept()
            ),
            Self::UnknownTypeHandle { field_index, handle } => write!(
                f,
                "unknown comptime type handle {} on field index {field_index}",
                handle.0
            ),
            Self::TooManyFields { count, max } => {
                write!(f, "synthesized struct has {count} fields (limit is {max})")
            }
            Self::TooManyGenericArgs { count, max } => {
                write!(f, "generic type application has {count} arguments (limit is {max})")
            }
            Self::DepthLimitExceeded { max_depth } => {
                write!(f, "comptime type cycle check exceeded depth limit {max_depth}")
            }
            Self::VisitLimitExceeded { max_visits } => {
                write!(f, "comptime traversal exceeded {max_visits} visits")
            }
            Self::LayoutOverflow => f.write_str("comptime layout exceeds u32 byte range"),
            Self::ConflictingTypeKey { key } => write!(f, "conflicting definitions for {key:?}"),
            Self::NotAStruct { ty } => {
                write!(f, "comptime type handle {} has no reflected struct fields", ty.0)
            }
            Self::UnknownFieldKey { target, key, suggestion, valid_keys } => {
                if let Some(hint) = suggestion {
                    write!(
                        f,
                        "unknown field key `{}` on type handle {}; did you mean `{}`? (valid keys: {})",
                        key.kept(),
                        target.0,
                        hint.kept(),
                        valid_keys.kept()
                    )
                } else {
                    write!(
                        f,
                        "unknown field key `{}` on type handle {} (valid keys: {})",
                        key.kept(),
                        target.0,
                        valid_keys.kept()
                    )
                }
            }
            Self::DuplicateFieldKey { key, first_index, duplicate_index } => write!(
                f,
                "duplicate field key `{}` in comptime projection (first at index {first_index}, repeated at index {duplicate_index})",
                key.kept()
            ),
            Self::InvalidVariantName { variant_index, name, reason } => write!(
                f,
                "invalid synthesized enum variant `{}` at index {variant_index}: {reason}",
                name.kept()
            ),
            Self::DuplicateVariant { name, first_index, duplicate_index } => write!(
                f,
                "duplicate synthesized enum variant `{}` (first at index {first_index}, repeated at index {duplicate_index})",
                name.kept()
            ),
            Self::DuplicateDiscriminant { discriminant, first_index, duplicate_index } => write!(
                f,
                "duplicate synthesized enum discriminant {discriminant} (first at index {first_index}, repeated at index {duplicate_index})"
            ),
            Self::DiscriminantOutOfRange { variant_index, discriminant, repr } => write!(
                f,
                "enum discriminant {discriminant} at index {variant_index} exceeds #[repr({})]",
                repr.as_str()
            ),
            Self::TooManyVariants { count, max } => {
                write!(f, "synthesized enum has {count} variants (limit is {max})")
            }
            Self::InvalidLifetime { lifetime } => {
                write!(f, "invalid comptime lifetime `{}` (expected `'a`, `'static`, or `'_`)", lifetime.kept())
            }
            Self::UnsupportedWirePrimitive { prim } => {
                write!(
                    f,
                    "primitive `{}` has no fixed cross-architecture wire representation in `Archived<T>`",
                    prim.as_str()
                )
            }
            Self::AllocFailed => f.write_str("allocator refused growth during comptime type synthesis"),
        }
    }
}

/// Flat kind of a first-class comptime [`ComptimeType`] stored in [`ComptimeTypeArena`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TypeExprKind {
    Primitive(PrimType),
    Named { key: TypeKey, name: TextSpan },
    OptionOf(ComptimeType),
    SliceOf(ComptimeType),
    VecOf(ComptimeType),
    RefOf { mutable: bool, inner: ComptimeType },
    ArrayOf { elem: ComptimeType, len: u64 },
    GenericApp { ctor_key: TypeKey, ctor_name: TextSpan, args_start: u32, args_len: u32 },
    /// A comptime-synthesized struct registered via `Type::struct_from`.
    Synthesized(SynthesizedStructKey),
    /// Placeholder referring to a struct currently being constructed (used to detect direct
    /// self-embedding cycles).
    PendingSelf(SynthesizedStructKey),
}

/// Stored metadata of one field inside a reflected source struct or synthesized struct.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SynthesizedField {
    pub name: TextSpan,
    pub ty: ComptimeType,
    pub ty_key: TypeKey,
    pub vis: FieldVis,
    /// Optional doc comment span preserved across `Pick`, `Omit`, `Partial`, and `Required`.
    pub doc: TextSpan,
}

/// Stored metadata of one unit variant inside a comptime-synthesized enum (`Type::enum_from` /
/// `KeyOf<T>`). For `KeyOf<T>` enums, `field_name`, `field_index`, `field_ty`, `field_ty_key`,
/// and `byte_offset` carry the source struct's compile-time field metadata.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SynthesizedEnumVariant {
    pub name: TextSpan,
    pub discriminant: u16,
    pub field_name: TextSpan,
    pub field_index: u16,
    pub field_ty: Option<ComptimeType>,
    pub field_ty_key: TypeKey,
    pub byte_offset: u32,
}

impl SynthesizedEnumVariant {
    /// Deterministic 128-bit field type id (`field_ty_key.low_u128()`).
    #[inline]
    pub const fn field_ty_id(&self) -> u128 {
        self.field_ty_key.low_u128()
    }
}

/// Stored metadata of a validated, content-addressed synthesized enum produced by
/// `Type::enum_from` or `Type::key_of` (`KeyOf<T>`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SynthesizedEnumEntry {
    pub key: SynthesizedEnumKey,
    pub comptime_fn_key: TypeKey,
    pub name: TextSpan,
    pub repr: EnumRepr,
    pub variants_start: u32,
    pub variants_len: u32,
    pub args_start: u32,
    pub args_len: u32,
    pub source_struct: Option<ComptimeType>,
    pub ty: ComptimeType,
}

/// Borrowed compile-time field metadata view for one variant of `KeyOf<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KeyOfFieldMeta<'a> {
    pub variant_name: &'a str,
    pub field_name: &'a str,
    pub field_index: u16,
    pub field_ty: ComptimeType,
    pub field_ty_id: u128,
    pub field_ty_key: TypeKey,
    pub byte_offset: u32,
}

/// Stored metadata of a reflected source struct (`T::FIELDS`) registered in [`ComptimeTypeArena`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SourceStructEntry {
    pub ty: ComptimeType,
    pub key: TypeKey,
    pub name: TextSpan,
    pub repr: StructRepr,
    pub fields_start: u32,
    pub fields_len: u32,
}

/// Stored metadata of a validated, content-addressed synthesized struct produced by
/// `Type::struct_from`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SynthesizedStructEntry {
    pub key: SynthesizedStructKey,
    pub comptime_fn_key: TypeKey,
    pub repr: StructRepr,
    pub fields_start: u32,
    pub fields_len: u32,
    pub args_start: u32,
    pub args_len: u32,
    pub ty: ComptimeType,
}

/// Flat zero-stored-allocator arena & content-addressed memoization cache for comptime
/// structural type construction (Rule 11, Rule 21, Rule 95).
///
/// Keep the allocation region alive for the arena's lifetime. Supply the same
/// `using alloc: Alloc<'_>` to all growing methods and to [`DropWith<Alloc<'_>>`].
/// Even a rolled-back operation can retain capacity in that region.
#[blaze::linear]
pub struct ComptimeTypeArena {
    /// One canonical handle and optional row in its corresponding metadata table.
    index: BTreeMap<TypeKey, (ComptimeType, Option<usize>)>,
    /// Parallel columns for all interned `ComptimeType` nodes.
    ty_kinds: CapVec<TypeExprKind>,
    ty_keys: CapVec<TypeKey>,
    /// Flat generic argument handle pool for `TypeExprKind::GenericApp`.
    generic_args: CapVec<ComptimeType>,
    /// Flat field pool shared by reflected source structs (`T::FIELDS`) and synthesized structs.
    fields: CapVec<SynthesizedField>,
    /// Flat argument type key pool recorded per synthesized struct.
    synth_arg_keys: CapVec<TypeKey>,
    /// Reflected source structs (`T::FIELDS`).
    source_structs: CapVec<SourceStructEntry>,
    /// Memoized synthesized structs indexed by deterministic [`SynthesizedStructKey`].
    synthesized: CapVec<SynthesizedStructEntry>,
    /// Flat enum variant pool backing `Type::enum_from` and `KeyOf<T>`.
    enum_variants: CapVec<SynthesizedEnumVariant>,
    /// Memoized synthesized enums indexed by deterministic [`SynthesizedEnumKey`].
    synthesized_enums: CapVec<SynthesizedEnumEntry>,
    /// Flat UTF-8 text pool addressed by [`TextSpan`].
    text: CapVec<u8>,
    /// Cache hit counter for `Type::struct_from` / `Type::enum_from` memoization (Rule 23).
    cache_hits: u64,
    /// Cache miss counter for `Type::struct_from` / `Type::enum_from` memoization.
    cache_misses: u64,
}

impl ComptimeTypeArena {
    /// Creates an empty arena with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            index: BTreeMap::new(),
            ty_kinds: CapVec::new(),
            ty_keys: CapVec::new(),
            generic_args: CapVec::new(),
            fields: CapVec::new(),
            synth_arg_keys: CapVec::new(),
            source_structs: CapVec::new(),
            synthesized: CapVec::new(),
            enum_variants: CapVec::new(),
            synthesized_enums: CapVec::new(),
            text: CapVec::new(),
            cache_hits: 0,
            cache_misses: 0,
        }
    }

    /// Number of memoized cache hits in [`Self::struct_from`].
    #[inline]
    pub const fn cache_hits(&self) -> u64 {
        self.cache_hits
    }

    /// Number of newly synthesized structs in [`Self::struct_from`].
    #[inline]
    pub const fn cache_misses(&self) -> u64 {
        self.cache_misses
    }

    /// Total number of unique synthesized structs registered in this arena.
    #[inline]
    pub fn synthesized_count(&self) -> usize {
        self.synthesized.len()
    }

    /// Borrows the UTF-8 string stored at `span`.
    #[inline]
    pub fn str_at(&self, span: TextSpan) -> &str {
        let start = wide(span.start);
        let end = start.saturating_add(wide(span.len));
        match self.text.as_slice().get(start..end) {
            Some(bytes) => core::str::from_utf8(bytes).unwrap_or(""),
            None => "",
        }
    }

    /// Returns the kind of `ty`, if valid.
    #[inline]
    pub fn kind_of(&self, ty: ComptimeType) -> Option<TypeExprKind> {
        self.ty_kinds.as_slice().get(wide(ty.0)).copied()
    }

    /// Returns the deterministic [`TypeKey`] of `ty`, if valid.
    #[inline]
    pub fn key_of(&self, ty: ComptimeType) -> Option<TypeKey> {
        self.ty_keys.as_slice().get(wide(ty.0)).copied()
    }

    /// Returns the generic argument slice of a `TypeExprKind::GenericApp`.
    #[inline]
    pub fn generic_args_of(&self, start: u32, len: u32) -> &[ComptimeType] {
        let lo = wide(start);
        let hi = lo.saturating_add(wide(len));
        self.generic_args.as_slice().get(lo..hi).unwrap_or(&[])
    }

    /// Looks up a synthesized struct entry by its [`SynthesizedStructKey`].
    #[inline]
    pub fn get_synthesized(&self, key: SynthesizedStructKey) -> Option<&SynthesizedStructEntry> {
        let row = self.index.get(&key.as_type_key())?.1?;
        self.synthesized.as_slice().get(row).filter(|e| e.key == key)
    }

    /// Looks up a synthesized struct entry by its [`ComptimeType`] handle.
    #[inline]
    pub fn get_synthesized_by_ty(&self, ty: ComptimeType) -> Option<&SynthesizedStructEntry> {
        let TypeExprKind::Synthesized(key) = self.kind_of(ty)? else {
            return None;
        };
        self.get_synthesized(key)
    }

    /// Returns all synthesized struct entries in registration order.
    #[inline]
    pub fn synthesized_structs(&self) -> &[SynthesizedStructEntry] {
        self.synthesized.as_slice()
    }

    /// Total number of unique synthesized enums registered in this arena.
    #[inline]
    pub fn synthesized_enum_count(&self) -> usize {
        self.synthesized_enums.len()
    }

    /// Looks up a synthesized enum entry by its [`SynthesizedEnumKey`].
    #[inline]
    pub fn get_synthesized_enum(&self, key: SynthesizedEnumKey) -> Option<&SynthesizedEnumEntry> {
        let row = self.index.get(&key.as_type_key())?.1?;
        self.synthesized_enums.as_slice().get(row).filter(|e| e.key == key)
    }

    /// Looks up a synthesized enum entry by its [`ComptimeType`] handle.
    #[inline]
    pub fn get_synthesized_enum_by_ty(&self, ty: ComptimeType) -> Option<&SynthesizedEnumEntry> {
        self.get_synthesized_enum(SynthesizedEnumKey(self.key_of(ty)?.0))
    }

    /// Returns all synthesized enum entries in registration order.
    #[inline]
    pub fn synthesized_enums(&self) -> &[SynthesizedEnumEntry] {
        self.synthesized_enums.as_slice()
    }

    /// Returns the unit variants of a synthesized enum entry.
    #[inline]
    pub fn synthesized_enum_variants(
        &self,
        entry: &SynthesizedEnumEntry,
    ) -> &[SynthesizedEnumVariant] {
        let lo = usize::try_from(entry.variants_start).unwrap_or(usize::MAX);
        let len = usize::try_from(entry.variants_len).unwrap_or(0);
        let hi = lo.saturating_add(len);
        self.enum_variants.as_slice().get(lo..hi).unwrap_or(&[])
    }

    /// Returns the borrowed compile-time [`KeyOfFieldMeta`] for variant `idx` of a `KeyOf<T>` enum.
    pub fn key_of_field_meta(
        &self,
        entry: &SynthesizedEnumEntry,
        idx: usize,
    ) -> Option<KeyOfFieldMeta<'_>> {
        let variant = self.synthesized_enum_variants(entry).get(idx)?;
        let field_ty = variant.field_ty?;
        Some(KeyOfFieldMeta {
            variant_name: self.str_at(variant.name),
            field_name: self.str_at(variant.field_name),
            field_index: variant.field_index,
            field_ty,
            field_ty_id: variant.field_ty_id(),
            field_ty_key: variant.field_ty_key,
            byte_offset: variant.byte_offset,
        })
    }

    /// Looks up compile-time field metadata inside a `KeyOf<T>` enum by field name (normalizing `r#`).
    pub fn find_key_of_field(
        &self,
        key_of_ty: ComptimeType,
        field_name: &str,
    ) -> Option<KeyOfFieldMeta<'_>> {
        let entry = self.get_synthesized_enum_by_ty(key_of_ty)?;
        let needle = strip_raw_ident(field_name);
        for (i, v) in self.synthesized_enum_variants(entry).iter().enumerate() {
            if strip_raw_ident(self.str_at(v.field_name)) == needle {
                return self.key_of_field_meta(entry, i);
            }
        }
        None
    }

    /// Returns the fields of a synthesized struct entry.
    #[inline]
    pub fn synthesized_fields(&self, entry: &SynthesizedStructEntry) -> &[SynthesizedField] {
        let lo = wide(entry.fields_start);
        let hi = lo.saturating_add(wide(entry.fields_len));
        self.fields.as_slice().get(lo..hi).unwrap_or(&[])
    }

    /// Returns the doc comment string attached to a field (empty string if undocumented).
    #[inline]
    pub fn field_doc(&self, field: &SynthesizedField) -> &str {
        self.str_at(field.doc)
    }

    fn source_entry(&self, ty: ComptimeType) -> Option<&SourceStructEntry> {
        let row = self.index.get(&self.key_of(ty)?)?.1?;
        self.source_structs.as_slice().get(row).filter(|s| s.ty == ty)
    }

    /// Returns the reflected fields (`T::FIELDS`) of either a registered source struct or a
    /// previously synthesized struct, enabling chained transforms like `Partial(SoaColumns(T))`.
    pub fn fields_of(&self, ty: ComptimeType) -> Option<&[SynthesizedField]> {
        if let Some(entry) = self.get_synthesized_by_ty(ty) {
            return Some(self.synthesized_fields(entry));
        }
        let src = self.source_entry(ty)?;
        let lo = wide(src.fields_start);
        let hi = lo.saturating_add(wide(src.fields_len));
        self.fields.as_slice().get(lo..hi)
    }

    /// Returns the [`StructRepr`] of a registered source struct or synthesized struct.
    pub fn struct_repr_of(&self, ty: ComptimeType) -> Option<StructRepr> {
        if let Some(entry) = self.get_synthesized_by_ty(ty) {
            return Some(entry.repr);
        }
        self.source_entry(ty).map(|s| s.repr)
    }

    /// Returns the display name of a registered source struct (if `ty` is a source struct).
    pub fn source_struct_name_of(&self, ty: ComptimeType) -> Option<&str> {
        self.source_entry(ty)
            .map(|s| self.str_at(s.name))
    }

    /// Returns `true` iff two reflected or synthesized structs have identical field names,
    /// visibilities, and field type keys in declaration order (e.g. `Required<Partial<T>> == T`).
    pub fn structurally_equal_fields(&self, a: ComptimeType, b: ComptimeType) -> bool {
        let (Some(fa), Some(fb)) = (self.fields_of(a), self.fields_of(b)) else {
            return false;
        };
        if fa.len() != fb.len() {
            return false;
        }
        fa.iter().zip(fb.iter()).all(|(l, r)| {
            strip_raw_ident(self.str_at(l.name)) == strip_raw_ident(self.str_at(r.name))
                && l.vis == r.vis
                && l.ty_key == r.ty_key
        })
    }

    /// Looks up a registered reflected source struct by name.
    pub fn source_struct_by_name(&self, name: &str) -> Option<&SourceStructEntry> {
        self.source_structs
            .as_slice()
            .iter()
            .find(|s| self.str_at(s.name) == name)
    }

    /// Interns a UTF-8 string into the flat text pool.
    fn intern_str(&mut self, s: &str) -> Result<TextSpan, TypeSynthesisError> using alloc: Alloc<'_> {
        let start = u32::try_from(self.text.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        let len = u32::try_from(s.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        start.checked_add(len).ok_or(TypeSynthesisError::AllocFailed)?;
        self.text.try_extend_from_slice(s.as_bytes())?;
        Ok(TextSpan { start, len })
    }

    /// Appends a type expression node and returns its handle.
    fn push_type(
        &mut self,
        kind: TypeExprKind,
        key: TypeKey,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        if let Some(&(ty, _)) = self.index.get(&key) {
            return if self.kind_of(ty) == Some(kind) {
                Ok(ty)
            } else {
                Err(TypeSynthesisError::ConflictingTypeKey { key })
            };
        }
        let id = u32::try_from(self.ty_kinds.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        self.ty_kinds.try_push(kind).map_err(|r| r.why)?;
        if self.ty_keys.try_push(key).is_err() {
            let _ = self.ty_kinds.pop();
            return Err(TypeSynthesisError::AllocFailed);
        }
        if self.index.try_insert(key, (ComptimeType(id), None)).is_err() {
            let _ = self.ty_keys.pop();
            let _ = self.ty_kinds.pop();
            return Err(TypeSynthesisError::AllocFailed);
        }
        Ok(ComptimeType(id))
    }

    fn rollback_types(&mut self, len: usize) using alloc: Alloc<'_> {
        while self.ty_keys.len() > len {
            let key = self.ty_keys.pop().expect("nonempty type column");
            self.index.remove(&key).expect("interned type in rollback range");
        }
        self.ty_kinds.truncate(len);
    }

    fn publish_metadata(&mut self, key: TypeKey, row: usize) {
        self.index.get_mut(&key).expect("type already interned").1 = Some(row);
    }

    /// Interns a primitive type (`u32`, `f32`, `bool`, `str`, ...).
    pub fn prim(&mut self, prim: PrimType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        self.push_type(TypeExprKind::Primitive(prim), prim.type_key())
    }

    /// Interns a named type by canonical path (`"crate::User"`, `"bstd::text::String"`, ...),
    /// deduplicating identical `(key, name)` entries without duplicating string pool bytes.
    pub fn named(
        &mut self,
        key: TypeKey,
        name: &str,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        if let Some(&(ty, _)) = self.index.get(&key) {
            if let Some(TypeExprKind::Named { name: span, .. }) = self.kind_of(ty) {
                if self.str_at(span) == name {
                    return Ok(ty);
                }
            }
            return Err(TypeSynthesisError::ConflictingTypeKey { key });
        }
        let saved_text = self.text.len();
        let span = self.intern_str(name)?;
        let result = self.push_type(TypeExprKind::Named { key, name: span }, key);
        if result.is_err() {
            self.text.truncate(saved_text);
        }
        result
    }

    /// Interns the canonical owned Blaze string type (`bstd::text::String` / `String`).
    pub fn string(&mut self) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        self.named(TypeKey::of_named("bstd::text::String"), "String")
    }

    /// Constructs `Box<inner>` (`Type::box_of(ty)`).
    pub fn box_of(&mut self, inner: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        self.generic_app(TypeKey::of_named("bstd::boxed::Box"), "Box", &[inner])
    }

    /// Constructs `Option<inner>` (`Type::option_of(ty)`).
    pub fn option_of(&mut self, inner: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        let inner_key = self
            .key_of(inner)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: inner })?;
        self.push_type(TypeExprKind::OptionOf(inner), TypeKey::of_option(inner_key))
    }

    /// Constructs `[inner]` / slice (`Type::slice_of(ty)`).
    pub fn slice_of(&mut self, inner: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        let inner_key = self
            .key_of(inner)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: inner })?;
        self.push_type(TypeExprKind::SliceOf(inner), TypeKey::of_slice(inner_key))
    }

    /// Constructs `Vec<inner>` (`Type::vec_of(ty)`).
    pub fn vec_of(&mut self, inner: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        let inner_key = self
            .key_of(inner)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: inner })?;
        self.push_type(TypeExprKind::VecOf(inner), TypeKey::of_vec(inner_key))
    }

    /// Constructs `&inner` or `&mut inner`.
    pub fn ref_of(
        &mut self,
        mutable: bool,
        inner: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        let inner_key = self
            .key_of(inner)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: inner })?;
        self.push_type(TypeExprKind::RefOf { mutable, inner }, TypeKey::of_ref(mutable, inner_key))
    }

    /// Constructs `[elem; len]`.
    pub fn array_of(
        &mut self,
        elem: ComptimeType,
        len: u64,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        let elem_key = self
            .key_of(elem)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: elem })?;
        self.push_type(TypeExprKind::ArrayOf { elem, len }, TypeKey::of_array(elem_key, len))
    }

    /// Constructs a direct generic type application `Ctor<args..>` (e.g. `Option<f.ty>`,
    /// `SmallVec<f.ty>`).
    pub fn generic_app(
        &mut self,
        ctor_key: TypeKey,
        ctor_name: &str,
        args: &[ComptimeType],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        if args.len() > MAX_GENERIC_ARGS {
            return Err(TypeSynthesisError::TooManyGenericArgs {
                count: args.len(),
                max: MAX_GENERIC_ARGS,
            });
        }
        let mut arg_keys = [TypeKey([0u8; 32]); MAX_GENERIC_ARGS];
        for (i, &arg) in args.iter().enumerate() {
            arg_keys[i] = self
                .key_of(arg)
                .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: i, handle: arg })?;
        }
        let key = TypeKey::of_generic(ctor_key, &arg_keys[..args.len()]);
        if let Some(&(ty, _)) = self.index.get(&key) {
            if let Some(TypeExprKind::GenericApp {
                ctor_key: existing_ctor, ctor_name: existing_name, args_start, args_len,
            }) = self.kind_of(ty) {
                if existing_ctor == ctor_key && self.str_at(existing_name) == ctor_name
                    && self.generic_args_of(args_start, args_len) == args
                {
                    return Ok(ty);
                }
            }
            return Err(TypeSynthesisError::ConflictingTypeKey { key });
        }
        let args_start =
            u32::try_from(self.generic_args.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        let args_len = u32::try_from(args.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        args_start.checked_add(args_len).ok_or(TypeSynthesisError::AllocFailed)?;
        let saved_text = self.text.len();
        let saved_args = self.generic_args.len();
        self.generic_args.try_reserve(args.len())?;
        let ctor_span = self.intern_str(ctor_name)?;
        self.generic_args.try_extend_from_slice(args)?;
        let result = self.push_type(
            TypeExprKind::GenericApp { ctor_key, ctor_name: ctor_span, args_start, args_len },
            key,
        );
        if result.is_err() {
            self.text.truncate(saved_text);
            self.generic_args.truncate(saved_args);
        }
        result
    }

    /// Creates an explicit recursive placeholder referencing a struct key that has not yet been
    /// finalized, enabling cycle-detection tests and recursive type construction guards.
    pub fn pending_self(
        &mut self,
        key: SynthesizedStructKey,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        self.push_type(TypeExprKind::PendingSelf(key), key.as_type_key())
    }

    /// Registers a `#[blaze::reflect]` source struct so comptime functions can inspect `T::FIELDS`.
    pub fn register_source_struct(
        &mut self,
        name: &str,
        key: TypeKey,
        repr: StructRepr,
        fields: &[FieldDesc<'_>],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        if fields.len() > MAX_SYNTHESIZED_FIELDS {
            return Err(TypeSynthesisError::TooManyFields {
                count: fields.len(),
                max: MAX_SYNTHESIZED_FIELDS,
            });
        }
        let mut docs = LinearGuard::new(
            CapVec::<DocumentedFieldDesc<'_>>::new(),
            move |v: CapVec<DocumentedFieldDesc<'_>>| with alloc = alloc { v.free() },
        );
        for &f in fields {
            docs.try_push(DocumentedFieldDesc { field: f, doc: "" })
                .map_err(|r| r.why)?;
        }
        self.register_source_struct_with_docs(name, key, repr, docs.as_slice())
    }

    /// Registers a `#[blaze::reflect]` source struct with per-field doc strings preserved across
    /// `Pick`, `Omit`, `Partial`, and `Required`.
    pub fn register_source_struct_with_docs(
        &mut self,
        name: &str,
        key: TypeKey,
        repr: StructRepr,
        fields: &[DocumentedFieldDesc<'_>],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        if fields.len() > MAX_SYNTHESIZED_FIELDS {
            return Err(TypeSynthesisError::TooManyFields {
                count: fields.len(),
                max: MAX_SYNTHESIZED_FIELDS,
            });
        }
        validate_documented_field_list(fields)?;
        // Validate every field handle before mutating arena columns so failed registrations
        // leave zero orphaned entries.
        for (i, df) in fields.iter().enumerate() {
            if self.key_of(df.field.ty).is_none() {
                return Err(TypeSynthesisError::UnknownTypeHandle {
                    field_index: i,
                    handle: df.field.ty,
                });
            }
        }
        if let Some(&(ty, Some(_))) = self.index.get(&key) {
            if let Some(src) = self.source_entry(ty) {
                let existing = self.fields_of(ty).expect("registered field range");
                if self.str_at(src.name) == name && src.repr == repr && existing.len() == fields.len()
                    && existing.iter().zip(fields).all(|(old, df)| {
                        self.str_at(old.name) == df.field.name && old.ty == df.field.ty
                            && old.vis == df.field.vis && self.field_doc(old) == df.doc
                    })
                {
                    return Ok(ty);
                }
            }
            return Err(TypeSynthesisError::ConflictingTypeKey { key });
        }
        let target = SynthesizedStructKey(key.0);
        let mut visits = 0;
        for (i, df) in fields.iter().enumerate() {
            if self.check_value_embedding_cycle(df.field.ty, target, target, &mut visits)? {
                return Err(TypeSynthesisError::SelfEmbeddingCycle {
                    struct_key: target,
                    field_index: i,
                    field_name: TextHead::of(df.field.name),
                });
            }
        }
        let saved_fields = self.fields.len();
        let saved_text = self.text.len();
        let saved_kinds = self.ty_kinds.len();

        let commit = (|| -> Result<ComptimeType, TypeSynthesisError> {
            with alloc = alloc {
                let ty = self.named(key, name)?;
                let name_span = self.intern_str(name)?;
                let fields_start =
                    u32::try_from(self.fields.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                let fields_len =
                    u32::try_from(fields.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                for (i, df) in fields.iter().enumerate() {
                    let f = df.field;
                    let ty_key = self
                        .key_of(f.ty)
                        .ok_or(TypeSynthesisError::UnknownTypeHandle {
                            field_index: i,
                            handle: f.ty,
                        })?;
                    let f_name = self.intern_str(f.name)?;
                    let f_doc = if df.doc.is_empty() {
                        TextSpan::default()
                    } else {
                        self.intern_str(df.doc)?
                    };
                    self.fields
                        .try_push(SynthesizedField {
                            name: f_name,
                            ty: f.ty,
                            ty_key,
                            vis: f.vis,
                            doc: f_doc,
                        })
                        .map_err(|r| r.why)?;
                }
                self.source_structs
                    .try_push(SourceStructEntry {
                        ty,
                        key,
                        name: name_span,
                        repr,
                        fields_start,
                        fields_len,
                    })
                    .map_err(|r| r.why)?;
                self.publish_metadata(key, self.source_structs.len() - 1);
                Ok(ty)
            }
        })();
        if commit.is_err() {
            self.fields.truncate(saved_fields);
            self.text.truncate(saved_text);
            self.rollback_types(saved_kinds);
        }
        commit
    }

    /// Evaluates `Type::struct_from(desc)` with full identifier validation, duplicate detection,
    /// deterministic content-addressed [`SynthesizedStructKey`] derivation, memoized cache lookup,
    /// and direct/indirect recursive value-embedding cycle rejection.
    pub fn struct_from(
        &mut self,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: StructDesc<'_>,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        self.struct_from_internal(comptime_fn_key, arg_types, desc, None, &[])
    }

    /// Like [`Self::struct_from`], additionally preserving per-field doc strings (parallel to
    /// `desc.fields`, or empty for undocumented fields).
    pub fn struct_from_with_docs(
        &mut self,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: StructDesc<'_>,
        docs: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        self.struct_from_internal(comptime_fn_key, arg_types, desc, None, docs)
    }

    /// Like [`Self::struct_from`], additionally checking for recursive self-embedding cycles
    /// against an explicit `self_key_hint` (used when evaluating mutually recursive or
    /// self-referencing comptime struct constructors).
    pub fn struct_from_with_key_hint(
        &mut self,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: StructDesc<'_>,
        self_key_hint: Option<SynthesizedStructKey>,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        self.struct_from_internal(comptime_fn_key, arg_types, desc, self_key_hint, &[])
    }

    fn struct_from_internal(
        &mut self,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: StructDesc<'_>,
        self_key_hint: Option<SynthesizedStructKey>,
        docs: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        if desc.fields.len() > MAX_SYNTHESIZED_FIELDS {
            return Err(TypeSynthesisError::TooManyFields {
                count: desc.fields.len(),
                max: MAX_SYNTHESIZED_FIELDS,
            });
        }
        validate_field_list(desc.fields)?;

        // Resolve argument type keys.
        let mut arg_keys = LinearGuard::new(
            CapVec::<TypeKey>::new(),
            move |v: CapVec<TypeKey>| with alloc = alloc { v.free() },
        );
        for (i, &arg) in arg_types.iter().enumerate() {
            let k = self
                .key_of(arg)
                .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: i, handle: arg })?;
            arg_keys.try_push(k).map_err(|r| r.why)?;
        }

        // Resolve field type keys.
        let mut field_keys = LinearGuard::new(
            CapVec::<TypeKey>::new(),
            move |v: CapVec<TypeKey>| with alloc = alloc { v.free() },
        );
        for (i, f) in desc.fields.iter().enumerate() {
            let k = self
                .key_of(f.ty)
                .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: i, handle: f.ty })?;
            field_keys.try_push(k).map_err(|r| r.why)?;
        }

        let synth_key = SynthesizedStructKey::derive(
            comptime_fn_key,
            arg_keys.as_slice(),
            desc.repr,
            desc.fields
                .iter()
                .zip(field_keys.as_slice().iter())
                .map(|(f, &tk)| (f.name, f.vis, tk)),
        );

        // Validate direct/indirect by-value self-embedding cycles BEFORE cache lookup so an
        // unresolved `PendingSelf` can never be cached or returned as a valid hit.
        let cycle_target = self_key_hint.unwrap_or(synth_key);
        let mut visits = 0;
        for (i, f) in desc.fields.iter().enumerate() {
            if self.check_value_embedding_cycle(
                f.ty,
                cycle_target,
                synth_key,
                &mut visits,
            )? {
                return Err(TypeSynthesisError::SelfEmbeddingCycle {
                    struct_key: cycle_target,
                    field_index: i,
                    field_name: TextHead::of(f.name),
                });
            }
        }

        // Check memoized cache (Rule 21 / Rule 23).
        if let Some(existing) = self.get_synthesized(synth_key) {
            for (i, field) in self.synthesized_fields(existing).iter().enumerate() {
                if self.field_doc(field) != docs.get(i).copied().unwrap_or("") {
                    return Err(TypeSynthesisError::ConflictingTypeKey { key: synth_key.as_type_key() });
                }
            }
            let ty = existing.ty;
            self.cache_hits = self.cache_hits.saturating_add(1);
            return Ok(ty);
        }

        // Commit synthesized struct entry and fields atomically into flat SoA columns
        // (truncating back on OOM so failed registrations leave zero orphaned entries).
        let saved_fields = self.fields.len();
        let saved_text = self.text.len();
        let saved_args = self.synth_arg_keys.len();
        let saved_kinds = self.ty_kinds.len();

        let commit = (|| -> Result<ComptimeType, TypeSynthesisError> {
            with alloc = alloc {
                let fields_start =
                    u32::try_from(self.fields.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                let fields_len = u32::try_from(desc.fields.len())
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                for (i, (f, &ty_key)) in
                    desc.fields.iter().zip(field_keys.as_slice().iter()).enumerate()
                {
                    let name_span = self.intern_str(f.name)?;
                    let doc_str = docs.get(i).copied().unwrap_or("");
                    let doc_span = if doc_str.is_empty() {
                        TextSpan::default()
                    } else {
                        self.intern_str(doc_str)?
                    };
                    self.fields
                        .try_push(SynthesizedField {
                            name: name_span,
                            ty: f.ty,
                            ty_key,
                            vis: f.vis,
                            doc: doc_span,
                        })
                        .map_err(|r| r.why)?;
                }

                let args_start = u32::try_from(self.synth_arg_keys.len())
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                let args_len =
                    u32::try_from(arg_keys.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                self.synth_arg_keys.try_extend_from_slice(arg_keys.as_slice())?;

                let ty =
                    self.push_type(TypeExprKind::Synthesized(synth_key), synth_key.as_type_key())?;
                self.synthesized
                    .try_push(SynthesizedStructEntry {
                        key: synth_key,
                        comptime_fn_key,
                        repr: desc.repr,
                        fields_start,
                        fields_len,
                        args_start,
                        args_len,
                        ty,
                    })
                    .map_err(|r| r.why)?;
                self.publish_metadata(synth_key.as_type_key(), self.synthesized.len() - 1);
                Ok(ty)
            }
        })();
        match commit {
            Ok(ty) => {
                self.cache_misses = self.cache_misses.saturating_add(1);
                Ok(ty)
            }
            Err(err) => {
                self.fields.truncate(saved_fields);
                self.text.truncate(saved_text);
                self.synth_arg_keys.truncate(saved_args);
                self.rollback_types(saved_kinds);
                Err(err)
            }
        }
    }

    /// Evaluates `Type::enum_from(desc)` with full identifier validation, duplicate variant
    /// detection, representation variant-count bounds, deterministic content-addressed
    /// [`SynthesizedEnumKey`] derivation, and memoized cache lookup.
    pub fn enum_from(
        &mut self,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: EnumDesc<'_>,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        if let Err(reason) = validate_ident(desc.name) {
            return Err(TypeSynthesisError::InvalidVariantName {
                variant_index: 0,
                name: TextHead::of(desc.name),
                reason,
            });
        }
        self.enum_from_internal(comptime_fn_key, arg_types, desc, None, &[])
    }

    fn enum_from_internal(
        &mut self,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: EnumDesc<'_>,
        source_struct: Option<ComptimeType>,
        field_meta: &[(&str, u16, ComptimeType, TypeKey, u32)],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        let max_variants = desc.repr.max_variants();
        if desc.variants.len() > max_variants {
            return Err(TypeSynthesisError::TooManyVariants {
                count: desc.variants.len(),
                max: max_variants,
            });
        }
        validate_variant_list(desc.variants, desc.repr)?;

        let mut arg_keys = LinearGuard::new(
            CapVec::<TypeKey>::new(),
            move |v: CapVec<TypeKey>| with alloc = alloc { v.free() },
        );
        for (i, &arg) in arg_types.iter().enumerate() {
            let k = self
                .key_of(arg)
                .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: i, handle: arg })?;
            arg_keys.try_push(k).map_err(|r| r.why)?;
        }

        let enum_key = SynthesizedEnumKey::derive(
            comptime_fn_key,
            arg_keys.as_slice(),
            desc.name,
            desc.repr,
            desc.variants.iter().map(|v| (v.name, v.discriminant)),
        );

        // Check memoized cache (Rule 21 / Rule 23).
        if let Some(existing) = self.get_synthesized_enum(enum_key) {
            // A named field can acquire its reflected layout after the first KeyOf
            // request. The enum key covers variant identities, not field offsets.
            let variants = self.synthesized_enum_variants(existing);
            if existing.source_struct != source_struct
                || (source_struct.is_some() && variants.len() != field_meta.len())
                || variants.iter().zip(field_meta).any(|(v, &(name, index, ty, key, offset))| {
                    self.str_at(v.field_name) != name || v.field_index != index
                        || v.field_ty != Some(ty) || v.field_ty_key != key || v.byte_offset != offset
                })
            {
                return Err(TypeSynthesisError::ConflictingTypeKey { key: enum_key.as_type_key() });
            }
            let ty = existing.ty;
            self.cache_hits = self.cache_hits.saturating_add(1);
            return Ok(ty);
        }

        let saved_variants = self.enum_variants.len();
        let saved_text = self.text.len();
        let saved_args = self.synth_arg_keys.len();
        let saved_kinds = self.ty_kinds.len();

        let commit = (|| -> Result<ComptimeType, TypeSynthesisError> {
            with alloc = alloc {
                let name_span = self.intern_str(desc.name)?;
                let variants_start = u32::try_from(self.enum_variants.len())
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                let variants_len = u32::try_from(desc.variants.len())
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                for (i, v) in desc.variants.iter().enumerate() {
                    let v_name = self.intern_str(v.name)?;
                    let (field_name, field_index, field_ty, field_ty_key, byte_offset) =
                        match field_meta.get(i) {
                            Some(&(fname, fidx, fty, fkey, offset)) => {
                                (self.intern_str(fname)?, fidx, Some(fty), fkey, offset)
                            }
                            None => (TextSpan::default(), v.discriminant, None, TypeKey::default(), 0),
                        };
                    self.enum_variants
                        .try_push(SynthesizedEnumVariant {
                            name: v_name,
                            discriminant: v.discriminant,
                            field_name,
                            field_index,
                            field_ty,
                            field_ty_key,
                            byte_offset,
                        })
                        .map_err(|r| r.why)?;
                }

                let args_start = u32::try_from(self.synth_arg_keys.len())
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                let args_len =
                    u32::try_from(arg_keys.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                self.synth_arg_keys.try_extend_from_slice(arg_keys.as_slice())?;

                let ty = self.push_type(
                    TypeExprKind::Named { key: enum_key.as_type_key(), name: name_span },
                    enum_key.as_type_key(),
                )?;
                self.synthesized_enums
                    .try_push(SynthesizedEnumEntry {
                        key: enum_key,
                        comptime_fn_key,
                        name: name_span,
                        repr: desc.repr,
                        variants_start,
                        variants_len,
                        args_start,
                        args_len,
                        source_struct,
                        ty,
                    })
                    .map_err(|r| r.why)?;
                self.publish_metadata(enum_key.as_type_key(), self.synthesized_enums.len() - 1);
                Ok(ty)
            }
        })();
        match commit {
            Ok(ty) => {
                self.cache_misses = self.cache_misses.saturating_add(1);
                Ok(ty)
            }
            Err(err) => {
                self.enum_variants.truncate(saved_variants);
                self.text.truncate(saved_text);
                self.synth_arg_keys.truncate(saved_args);
                self.rollback_types(saved_kinds);
                Err(err)
            }
        }
    }

    /// Evaluates `KeyOf<T>` (`Type::key_of(T)`): synthesizes a compact 1-byte `#[repr(u8)]` unit
    /// enum with one variant per reflected field of `T`, carrying compile-time field metadata
    /// (`field_name`, `field_index`, `field_ty`, `field_ty_id`, `byte_offset`).
    pub fn synthesize_key_of(&mut self, target: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        synthesize_key_of(self, target)
    }

    /// Evaluates `T[K]` indexed access (`Type::field_type(T, key_name)`): resolves the exact
    /// field type of `T` for compile-time key `key_name`, or returns a rich
    /// [`TypeSynthesisError::UnknownFieldKey`] diagnostic suggesting close matches and listing
    /// all valid keys of `T`.
    pub fn field_type(
        &self,
        target: ComptimeType,
        key_name: &str,
    ) -> Result<ComptimeType, TypeSynthesisError> {
        let Some(fields) = self.fields_of(target) else {
            return Err(TypeSynthesisError::NotAStruct { ty: target });
        };
        let needle = strip_raw_ident(key_name);
        for f in fields {
            if strip_raw_ident(self.str_at(f.name)) == needle {
                return Ok(f.ty);
            }
        }
        Err(self.unknown_field_key_error(target, key_name, fields))
    }

    /// Evaluates `Pick<T, keys>` (`Type::pick`): synthesizes a struct containing ONLY the named
    /// fields of `T` (preserving field types, visibilities, repr, and docs), refusing unknown
    /// or duplicate keys.
    pub fn pick(
        &mut self,
        target: ComptimeType,
        keys: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_pick(self, target, keys)
    }

    /// Evaluates `Omit<T, keys>` (`Type::omit`): synthesizes a struct with the named fields of
    /// `T` removed (preserving remaining field order, types, visibilities, repr, and docs),
    /// refusing unknown or duplicate keys.
    pub fn omit(
        &mut self,
        target: ComptimeType,
        keys: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_omit(self, target, keys)
    }

    /// Evaluates `Partial<T>` (`Type::partial`): wraps every field of `T` in `Option<V>`.
    pub fn partial(&mut self, target: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        synthesize_partial(self, target)
    }

    /// Evaluates `Required<T>` (`Type::required`): unwraps one layer of `Option<V>` back to `V`
    /// on every field of `T` (exact structural inverse of `Partial<T>`).
    pub fn required(&mut self, target: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        synthesize_required(self, target)
    }

    /// Evaluates `Borrowed<'a, T>` (`Type::borrowed`): rewrites `String -> &'a str`,
    /// `Vec<U> -> &'a [U]`, `Box<U> -> &'a U`, recursively preserving `Copy`/primitive fields.
    pub fn borrowed(
        &mut self,
        target: ComptimeType,
        lifetime: &str,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_borrowed(self, target, lifetime)
    }

    /// Evaluates `BorrowedExcept<'a, T, owned_keys>` (`Type::borrowed_except`): keeps `owned_keys`
    /// owned while borrowing all remaining fields zero-copy as `&'a`, refusing unknown keys with
    /// a typo suggestion.
    pub fn borrowed_except(
        &mut self,
        target: ComptimeType,
        lifetime: &str,
        owned_keys: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_borrowed_except(self, target, lifetime, owned_keys)
    }

    /// Evaluates `Archived<T>` (`Type::archived`): rewrites `String -> RelStr`,
    /// `Vec<U> -> RelSlice<Archived<U>>`, `Box<U> -> RelPtr<Archived<U>>`, and multi-byte numeric
    /// primitives to `Le*`, pinning `#[repr(wire)]` layout.
    pub fn archived(&mut self, target: ComptimeType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        synthesize_archived(self, target)
    }

    /// Unwraps one layer of `Option<V>` back to `V`, leaving non-optional types unchanged.
    pub fn unwrap_option_type(&self, ty: ComptimeType) -> ComptimeType {
        let Some(kind) = self.kind_of(ty) else {
            return ty;
        };
        match kind {
            TypeExprKind::OptionOf(inner) => inner,
            TypeExprKind::GenericApp { ctor_key, args_start, args_len, .. } => {
                if args_len == 1 && is_option_ctor(ctor_key) {
                    self.generic_args_of(args_start, args_len).first().copied().unwrap_or(ty)
                } else {
                    ty
                }
            }
            TypeExprKind::Primitive(_)
            | TypeExprKind::Named { .. }
            | TypeExprKind::SliceOf(_)
            | TypeExprKind::VecOf(_)
            | TypeExprKind::RefOf { .. }
            | TypeExprKind::ArrayOf { .. }
            | TypeExprKind::Synthesized(_)
            | TypeExprKind::PendingSelf(_) => ty,
        }
    }

    /// Deterministic compile-time `(size_bytes, align_bytes)` estimate for `ty` used to compute
    /// `KeyOf<T>` field `byte_offset` metadata without machine-state dependence (Rule 21).
    /// Returns (0, 1) for unavailable estimates. Metadata synthesis uses the fallible walk.
    pub fn deterministic_layout_of(&self, ty: ComptimeType) -> (u32, u32) {
        self.layout_of_bounded(ty, 0, &mut 0).unwrap_or((0, 1))
    }

    fn layout_of_bounded(
        &self,
        ty: ComptimeType,
        depth: usize,
        visits: &mut usize,
    ) -> Result<(u32, u32), TypeSynthesisError> {
        if depth >= MAX_CYCLE_DEPTH {
            return Err(TypeSynthesisError::DepthLimitExceeded { max_depth: MAX_CYCLE_DEPTH });
        }
        if *visits >= MAX_CYCLE_VISITS {
            return Err(TypeSynthesisError::VisitLimitExceeded { max_visits: MAX_CYCLE_VISITS });
        }
        *visits += 1;
        let kind = self.kind_of(ty).ok_or(TypeSynthesisError::UnknownTypeHandle {
            field_index: 0, handle: ty,
        })?;
        Ok(match kind {
            TypeExprKind::Primitive(p) => match p {
                PrimType::Bool | PrimType::I8 | PrimType::U8 => (1, 1),
                PrimType::I16 | PrimType::U16 | PrimType::F16 => (2, 2),
                PrimType::I32 | PrimType::U32 | PrimType::F32 | PrimType::Char => (4, 4),
                PrimType::I64
                | PrimType::U64
                | PrimType::F64
                | PrimType::Isize
                | PrimType::Usize => (8, 8),
                PrimType::I128 | PrimType::U128 | PrimType::F128 => (16, 16),
                PrimType::Str | PrimType::Unit | PrimType::Never => (0, 1),
            },
            TypeExprKind::RefOf { inner, .. } => match self.kind_of(inner) {
                Some(TypeExprKind::Primitive(PrimType::Str) | TypeExprKind::SliceOf(_)) => (16, 8),
                Some(
                    TypeExprKind::Primitive(_)
                    | TypeExprKind::Named { .. }
                    | TypeExprKind::OptionOf(_)
                    | TypeExprKind::VecOf(_)
                    | TypeExprKind::RefOf { .. }
                    | TypeExprKind::ArrayOf { .. }
                    | TypeExprKind::GenericApp { .. }
                    | TypeExprKind::Synthesized(_)
                    | TypeExprKind::PendingSelf(_),
                )
                | None => (8, 8),
            },
            TypeExprKind::SliceOf(_) => (0, 1),
            TypeExprKind::VecOf(_) => (24, 8),
            TypeExprKind::ArrayOf { elem, len } => {
                let (es, ea) = self.layout_of_bounded(elem, depth + 1, visits)?;
                let stride = align_up_u32(es, ea)?;
                let bytes = u64::from(stride).checked_mul(len)
                    .ok_or(TypeSynthesisError::LayoutOverflow)?;
                (u32::try_from(bytes).map_err(|_| TypeSynthesisError::LayoutOverflow)?, ea)
            }
            TypeExprKind::OptionOf(inner) => self.option_layout(inner, depth, visits)?,
            TypeExprKind::GenericApp { ctor_key, args_start, args_len, .. } => {
                if is_vec_ctor(ctor_key) && args_len == 1 {
                    (24, 8)
                } else if is_option_ctor(ctor_key) && args_len == 1 {
                    let inner = self.generic_args_of(args_start, args_len)[0];
                    self.option_layout(inner, depth, visits)?
                } else if ctor_key == TypeKey::of_named("bstd::archive::RelPtr") {
                    (4, 1)
                } else if ctor_key == TypeKey::of_named("bstd::archive::RelSlice") {
                    (8, 1)
                } else {
                    (8, 8)
                }
            }
            TypeExprKind::Named { key, .. } => {
                if let Some(en) = self.get_synthesized_enum_by_ty(ty) {
                    let count = usize::try_from(en.variants_len).unwrap_or(usize::MAX);
                    let sz = en.repr.byte_size_for_count(count);
                    let wide = en.repr == EnumRepr::Rust && count > 1 && sz == 1
                        && self.synthesized_enum_variants(en).iter().any(|v| v.discriminant > 255);
                    return Ok(if wide { (2, 2) } else { (sz, sz.max(1)) });
                }
                if let Some(src) = self.source_entry(ty) {
                    let fields = self.fields_of(ty).ok_or(TypeSynthesisError::NotAStruct { ty })?;
                    return self.struct_layout_bounded(src.repr, fields, depth + 1, visits);
                }
                if is_string_type(key) {
                    (24, 8)
                } else if key == TypeKey::of_named("bstd::archive::LeU16")
                    || key == TypeKey::of_named("bstd::archive::LeI16")
                {
                    (2, 1)
                } else if key == TypeKey::of_named("bstd::archive::LeU32")
                    || key == TypeKey::of_named("bstd::archive::LeI32")
                    || key == TypeKey::of_named("bstd::archive::LeF32")
                {
                    (4, 1)
                } else if key == TypeKey::of_named("bstd::archive::LeU64")
                    || key == TypeKey::of_named("bstd::archive::LeI64")
                    || key == TypeKey::of_named("bstd::archive::LeF64")
                    || key == TypeKey::of_named("bstd::archive::RelStr")
                {
                    (8, 1)
                } else {
                    (8, 8)
                }
            }
            TypeExprKind::Synthesized(k) => {
                if let Some(entry) = self.get_synthesized(k) {
                    let fields = self.synthesized_fields(entry);
                    self.struct_layout_bounded(entry.repr, fields, depth + 1, visits)?
                } else {
                    return Err(TypeSynthesisError::NotAStruct { ty });
                }
            }
            TypeExprKind::PendingSelf(_) => return Err(TypeSynthesisError::NotAStruct { ty }),
        })
    }

    fn option_layout(
        &self,
        inner: ComptimeType,
        depth: usize,
        visits: &mut usize,
    ) -> Result<(u32, u32), TypeSynthesisError> {
        let (size, align) = self.layout_of_bounded(inner, depth + 1, visits)?;
        if matches!(self.kind_of(inner), Some(
            TypeExprKind::RefOf { .. } | TypeExprKind::Primitive(PrimType::Bool | PrimType::Char)
        )) {
            return Ok((size, align));
        }
        let tagged = align.checked_add(size).ok_or(TypeSynthesisError::LayoutOverflow)?;
        Ok((align_up_u32(tagged, align)?, align))
    }

    fn struct_layout_bounded(
        &self,
        repr: StructRepr,
        fields: &[SynthesizedField],
        depth: usize,
        visits: &mut usize,
    ) -> Result<(u32, u32), TypeSynthesisError> {
        let mut offset = 0u32;
        let mut max_align = 1u32;
        for f in fields {
            let (sz, raw_align) = self.layout_of_bounded(f.ty, depth, visits)?;
            let align = match repr {
                StructRepr::Packed => 1,
                StructRepr::Rust | StructRepr::C | StructRepr::Wire => raw_align.max(1),
            };
            if align > max_align {
                max_align = align;
            }
            offset = align_up_u32(offset, align)?.checked_add(sz)
                .ok_or(TypeSynthesisError::LayoutOverflow)?;
        }
        Ok((align_up_u32(offset, max_align)?, max_align))
    }

    fn unknown_field_key_error(
        &self,
        target: ComptimeType,
        key_name: &str,
        fields: &[SynthesizedField],
    ) -> TypeSynthesisError {
        let mut best_dist = usize::MAX;
        let mut best_name: Option<&str> = None;
        let stripped_key = strip_raw_ident(key_name);
        if !stripped_key.is_empty() {
            for f in fields {
                let candidate = self.str_at(f.name);
                let stripped_cand = strip_raw_ident(candidate);
                let dist = damerau_levenshtein_ci(stripped_key, stripped_cand);
                let max_len = stripped_key.len().max(stripped_cand.len()).max(2);
                if dist <= 2 && dist.saturating_mul(2) <= max_len && dist < best_dist {
                    best_dist = dist;
                    best_name = Some(candidate);
                }
            }
        }
        let valid_keys = format_valid_keys(self, fields);
        TypeSynthesisError::UnknownFieldKey {
            target,
            key: TextHead::of(key_name),
            suggestion: best_name.map(TextHead::of),
            valid_keys,
        }
    }

    /// Iterative by-value reachability check for recursive self-embedding cycles.
    ///
    /// Indirection (`RefOf`, `SliceOf`, `VecOf`) provides heap/pointer indirection and breaks
    /// infinite-size cycles; value containers (`OptionOf`, `ArrayOf`, `GenericApp`,
    /// nested `Synthesized`, and registered reflected `Named` structs) propagate value containment.
    fn check_value_embedding_cycle(
        &self,
        root: ComptimeType,
        target_a: SynthesizedStructKey,
        target_b: SynthesizedStructKey,
        visits: &mut usize,
    ) -> Result<bool, TypeSynthesisError> using alloc: Alloc<'_> {
        let mut stack = LinearGuard::new(
            CapVec::<(ComptimeType, usize)>::new(),
            move |v: CapVec<(ComptimeType, usize)>| with alloc = alloc { v.free() },
        );
        stack.try_push((root, 0)).map_err(|r| r.why)?;
        while let Some((cur, depth)) = stack.pop() {
            if *visits >= MAX_CYCLE_VISITS {
                return Err(TypeSynthesisError::VisitLimitExceeded { max_visits: MAX_CYCLE_VISITS });
            }
            *visits += 1;
            if depth >= MAX_CYCLE_DEPTH {
                return Err(TypeSynthesisError::DepthLimitExceeded { max_depth: MAX_CYCLE_DEPTH });
            }
            let kind = self.kind_of(cur).ok_or(TypeSynthesisError::UnknownTypeHandle {
                field_index: 0, handle: cur,
            })?;
            match kind {
                TypeExprKind::Primitive(_)
                | TypeExprKind::RefOf { .. }
                | TypeExprKind::SliceOf(_)
                | TypeExprKind::VecOf(_) => {}
                TypeExprKind::Named { key, .. } => {
                    if key == target_a.as_type_key() || key == target_b.as_type_key() {
                        return Ok(true);
                    }
                    if let Some(fields) = self.fields_of(cur) {
                        for f in fields {
                            stack.try_push((f.ty, depth + 1))
                                .map_err(|r| r.why)?;
                        }
                    }
                }
                TypeExprKind::PendingSelf(_) => return Ok(true),
                TypeExprKind::Synthesized(k) => {
                    if k == target_a || k == target_b {
                        return Ok(true);
                    }
                    if let Some(entry) = self.get_synthesized(k) {
                        for f in self.synthesized_fields(entry) {
                            stack
                                .try_push((f.ty, depth + 1))
                                .map_err(|r| r.why)?;
                        }
                    }
                }
                // Even a zero-length array depends on the element alignment.
                TypeExprKind::OptionOf(inner) | TypeExprKind::ArrayOf { elem: inner, .. } => {
                    stack
                        .try_push((inner, depth + 1))
                        .map_err(|r| r.why)?;
                }
                TypeExprKind::GenericApp { ctor_key, args_start, args_len, .. } => {
                    if !is_indirect_generic_ctor(ctor_key) {
                        for &arg in self.generic_args_of(args_start, args_len) {
                            stack
                                .try_push((arg, depth + 1))
                                .map_err(|r| TypeSynthesisError::from(r.why))?;
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    /// Formats a human-readable type spelling for `ty` into `out` (zero hidden allocs).
    pub fn format_type_name(
        &self,
        ty: ComptimeType,
        out: &mut CapVec<u8>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.format_type_name_bounded(ty, out, 0, &mut 0)
    }

    fn format_type_name_bounded(
        &self,
        ty: ComptimeType,
        out: &mut CapVec<u8>,
        depth: usize,
        visits: &mut usize,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if *visits >= MAX_CYCLE_VISITS {
            return out.try_extend_from_slice(b"...");
        }
        *visits += 1;
        if depth >= MAX_CYCLE_DEPTH {
            return out.try_extend_from_slice(b"...");
        }
        let Some(kind) = self.kind_of(ty) else {
            return out.try_extend_from_slice(b"<unknown>");
        };
        match kind {
            TypeExprKind::Primitive(p) => out.try_extend_from_slice(p.as_str().as_bytes()),
            TypeExprKind::Named { name, .. } => {
                out.try_extend_from_slice(self.str_at(name).as_bytes())
            }
            TypeExprKind::OptionOf(inner) => {
                out.try_extend_from_slice(b"Option<")?;
                self.format_type_name_bounded(inner, out, depth + 1, visits)?;
                out.try_extend_from_slice(b">")
            }
            TypeExprKind::SliceOf(inner) => {
                out.try_extend_from_slice(b"[")?;
                self.format_type_name_bounded(inner, out, depth + 1, visits)?;
                out.try_extend_from_slice(b"]")
            }
            TypeExprKind::VecOf(inner) => {
                out.try_extend_from_slice(b"Vec<")?;
                self.format_type_name_bounded(inner, out, depth + 1, visits)?;
                out.try_extend_from_slice(b">")
            }
            TypeExprKind::RefOf { mutable, inner } => {
                out.try_extend_from_slice(if mutable { b"&mut " } else { b"&" })?;
                self.format_type_name_bounded(inner, out, depth + 1, visits)
            }
            TypeExprKind::ArrayOf { elem, len } => {
                out.try_extend_from_slice(b"[")?;
                self.format_type_name_bounded(elem, out, depth + 1, visits)?;
                out.try_extend_from_slice(b"; ")?;
                push_u64_decimal(len, out)?;
                out.try_extend_from_slice(b"]")
            }
            TypeExprKind::GenericApp { ctor_name, args_start, args_len, .. } => {
                out.try_extend_from_slice(self.str_at(ctor_name).as_bytes())?;
                out.try_extend_from_slice(b"<")?;
                let args = self.generic_args_of(args_start, args_len);
                for (i, &arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.try_extend_from_slice(b", ")?;
                    }
                    self.format_type_name_bounded(arg, out, depth + 1, visits)?;
                    if *visits >= MAX_CYCLE_VISITS && i + 1 < args.len() {
                        out.try_extend_from_slice(b", ...")?;
                        break;
                    }
                }
                out.try_extend_from_slice(b">")
            }
            TypeExprKind::Synthesized(key) | TypeExprKind::PendingSelf(key) => {
                out.try_extend_from_slice(b"__synth_")?;
                push_hex_prefix(&key.0[..8], out)
            }
        }
    }
}

impl Default for ComptimeTypeArena {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl DropWith<Alloc<'_>> for ComptimeTypeArena {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self {
            index, ty_kinds, ty_keys, generic_args, fields, synth_arg_keys,
            source_structs, synthesized, enum_variants, synthesized_enums, text, ..
        } = self;
        // Pair teardown guards the remaining columns if an earlier release unwinds.
        let types = ((index, ty_kinds), (ty_keys, generic_args));
        let structs = ((fields, synth_arg_keys), (source_structs, synthesized));
        let enums = (enum_variants, synthesized_enums);
        (types, (structs, (enums, text))).drop_with(alloc);
    }
}

#[cfg(test)]
mod arena_tests {
    use super::*;

    #[test]
    fn canonical_keys_refuse_conflicts_and_source_cycles() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut a = ComptimeTypeArena::new();
            let key = TypeKey::of_named("app::Node");
            let node = a.named(key, "Node").unwrap();
            assert_eq!(a.named(key, "Other"), Err(TypeSynthesisError::ConflictingTypeKey { key }));
            let fake_box = a.generic_app(TypeKey::of_named("app::Box"), "Box", &[node]).unwrap();
            assert!(matches!(a.register_source_struct("Node", key, StructRepr::Rust,
                &[FieldDesc::pub_field("next", fake_box)]),
                Err(TypeSynthesisError::SelfEmbeddingCycle { .. })));
            let pointer = a.box_of(node).unwrap();
            let fields = [FieldDesc::pub_field("next", pointer)];
            for _ in 0..2 {
                assert_eq!(a.register_source_struct("Node", key, StructRepr::Rust, &fields), Ok(node));
            }
            assert_eq!(a.source_structs.len(), 1);
            assert_eq!(a.register_source_struct("Node", key, StructRepr::Rust, &[]),
                Err(TypeSynthesisError::ConflictingTypeKey { key }));
            assert_eq!(a.field_type(node, "next"), Ok(pointer));
            let desc = StructDesc::rust(&fields);
            a.struct_from_with_docs(key, &[], desc, &["first"]).unwrap();
            assert!(matches!(a.struct_from_with_docs(key, &[], desc, &["second"]),
                Err(TypeSynthesisError::ConflictingTypeKey { .. })));
            a.drop_with(alloc);
        }
    }

    #[test]
    fn wide_dag_charges_one_budget_and_hints_cannot_hide_pending_fields() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut a = ComptimeTypeArena::new();
            let key = TypeKey::of_named("app::Pair");
            let mut ty = a.prim(PrimType::Bool).unwrap();
            for _ in 0..11 {
                ty = a.generic_app(key, "Pair", &[ty, ty]).unwrap();
            }
            let fields = [FieldDesc::pub_field("a", ty), FieldDesc::pub_field("b", ty)];
            assert!(matches!(a.struct_from(key, &[], StructDesc::rust(&fields)),
                Err(TypeSynthesisError::VisitLimitExceeded { .. })));
            let wide = a.generic_app(key, "Pair", &[ty, ty]).unwrap();
            let mut out = CapVec::new();
            a.format_type_name(wide, &mut out).unwrap();
            assert!(out.as_slice().windows(3).any(|w| w == b"..."));
            out.free();
            let pending = a.pending_self(SynthesizedStructKey([1; 32])).unwrap();
            assert!(matches!(a.struct_from_with_key_hint(key, &[],
                StructDesc::rust(&[FieldDesc::pub_field("a", pending)]),
                Some(SynthesizedStructKey([2; 32]))),
                Err(TypeSynthesisError::SelfEmbeddingCycle { .. })));
            a.drop_with(alloc);
        }
    }

    #[test]
    fn empty_array_still_needs_the_element_layout() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut a = ComptimeTypeArena::new();
            let key = TypeKey::of_named("app::Loop");
            let node = a.named(key, "Loop").unwrap();
            let empty = a.array_of(node, 0).unwrap();
            assert!(matches!(a.register_source_struct("Loop", key, StructRepr::C,
                &[FieldDesc::pub_field("items", empty)]),
                Err(TypeSynthesisError::SelfEmbeddingCycle { .. })));
            a.drop_with(alloc);
        }
    }

    #[test]
    fn key_of_refuses_stale_offsets_after_late_reflection() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut a = ComptimeTypeArena::new();
            let key = TypeKey::of_named("app::Inner");
            let inner = a.named(key, "Inner").unwrap();
            let byte = a.prim(PrimType::U8).unwrap();
            let outer = a.register_source_struct("Outer", TypeKey::of_named("app::Outer"),
                StructRepr::C, &[FieldDesc::pub_field("first", inner),
                    FieldDesc::pub_field("second", byte)]).unwrap();
            let keys = a.synthesize_key_of(outer).unwrap();
            assert_eq!(a.synthesize_key_of(outer), Ok(keys));
            assert_eq!(a.find_key_of_field(keys, "second").unwrap().byte_offset, 8);
            a.register_source_struct("Inner", key, StructRepr::C,
                &[FieldDesc::pub_field("value", byte)]).unwrap();
            let hits = a.cache_hits();
            assert_eq!(a.synthesize_key_of(outer),
                Err(TypeSynthesisError::ConflictingTypeKey { key: a.key_of(keys).unwrap() }));
            assert_eq!(a.cache_hits(), hits);
            a.drop_with(alloc);
        }
    }

    #[test]
    fn layout_rejects_overflow_and_sizes_sparse_enums() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut a = ComptimeTypeArena::new();
            let key = TypeKey::of_named("app::Big");
            let word = a.prim(PrimType::U32).unwrap();
            let huge = a.array_of(word, u64::MAX).unwrap();
            let big = a.register_source_struct("Big", key, StructRepr::C,
                &[FieldDesc::pub_field("data", huge)]).unwrap();
            assert_eq!(a.synthesize_key_of(big), Err(TypeSynthesisError::LayoutOverflow));
            let byte = a.prim(PrimType::U8).unwrap();
            let tail = a.array_of(byte, u64::from(u32::MAX - 4)).unwrap();
            let padded = a.register_source_struct("Padded", TypeKey::of_named("app::Padded"),
                StructRepr::C, &[FieldDesc::pub_field("head", word),
                    FieldDesc::pub_field("tail", tail)]).unwrap();
            assert_eq!(a.synthesize_key_of(padded), Err(TypeSynthesisError::LayoutOverflow));
            assert_eq!(a.synthesized_enum_count(), 0);
            let variants = [EnumVariantDesc::unit("A", 0), EnumVariantDesc::unit("B", 256)];
            let sparse = a.enum_from(key, &[], EnumDesc::with_repr("Sparse", EnumRepr::Rust, &variants)).unwrap();
            assert_eq!(a.deterministic_layout_of(sparse), (2, 2));
            let opt = a.generic_app(TypeKey::of_named("core::option::Option"), "O", &[word]).unwrap();
            let direct = a.option_of(word).unwrap();
            assert_eq!(a.deterministic_layout_of(opt), a.deterministic_layout_of(direct));
            assert_eq!(a.unwrap_option_type(opt), word);
            a.drop_with(alloc);
        }
    }
}

/// Validates every field identifier and reports the earliest duplicate in declaration order.
fn validate_field_list(fields: &[FieldDesc<'_>]) -> Result<(), TypeSynthesisError> {
    validate_field_names(fields.len(), |i| fields[i].name)
}

fn validate_documented_field_list(
    fields: &[DocumentedFieldDesc<'_>],
) -> Result<(), TypeSynthesisError> {
    validate_field_names(fields.len(), |i| fields[i].field.name)
}

// Sort only indices so source order and error priority never depend on sort stability.
// All callers bound the input to MAX_SYNTHESIZED_FIELDS before validation.
fn first_duplicate<K: Ord>(len: usize, key: impl Fn(usize) -> K) -> Option<(usize, usize)> {
    let mut indices = [0usize; MAX_SYNTHESIZED_FIELDS];
    let order = &mut indices[..len];
    for (i, slot) in order.iter_mut().enumerate() {
        *slot = i;
    }
    order.sort_unstable_by_key(|&i| (key(i), i));
    order.windows(2)
        .filter(|pair| key(pair[0]) == key(pair[1]))
        .map(|pair| (pair[1], pair[0]))
        .min()
}

fn validate_field_names<'a>(
    len: usize,
    name: impl Fn(usize) -> &'a str,
) -> Result<(), TypeSynthesisError> {
    let duplicate = first_duplicate(len, |i| strip_raw_ident(name(i)));
    for i in 0..len {
        if let Err(reason) = validate_ident(name(i)) {
            return Err(TypeSynthesisError::InvalidFieldName {
                field_index: i,
                name: TextHead::of(name(i)),
                reason,
            });
        }
        if let Some((duplicate_index, first_index)) = duplicate {
            if duplicate_index == i {
                return Err(TypeSynthesisError::DuplicateField {
                    name: TextHead::of(name(i)),
                    first_index,
                    duplicate_index,
                });
            }
        }
    }
    Ok(())
}

fn validate_variant_list(
    variants: &[EnumVariantDesc<'_>],
    repr: EnumRepr,
) -> Result<(), TypeSynthesisError> {
    let names = first_duplicate(variants.len(), |i| strip_raw_ident(variants[i].name));
    let discs = first_duplicate(variants.len(), |i| variants[i].discriminant);
    let duplicate = names.into_iter().chain(discs).min();
    for (i, v) in variants.iter().enumerate() {
        if let Err(reason) = validate_ident(v.name) {
            return Err(TypeSynthesisError::InvalidVariantName {
                variant_index: i,
                name: TextHead::of(v.name),
                reason,
            });
        }
        if v.discriminant > repr.max_discriminant() {
            return Err(TypeSynthesisError::DiscriminantOutOfRange {
                variant_index: i,
                discriminant: v.discriminant,
                repr,
            });
        }
        if let Some((duplicate_index, first_index)) = duplicate {
            if duplicate_index == i {
                if names == duplicate {
                    return Err(TypeSynthesisError::DuplicateVariant {
                        name: TextHead::of(v.name), first_index, duplicate_index,
                    });
                }
                return Err(TypeSynthesisError::DuplicateDiscriminant {
                    discriminant: v.discriminant, first_index, duplicate_index,
                });
            }
        }
    }
    Ok(())
}

fn validate_unique_keys(keys: &[&str]) -> Result<(), TypeSynthesisError> {
    if let Some((duplicate_index, first_index)) =
        first_duplicate(keys.len(), |i| strip_raw_ident(keys[i]))
    {
        return Err(TypeSynthesisError::DuplicateFieldKey {
            key: TextHead::of(keys[duplicate_index]), first_index, duplicate_index,
        });
    }
    Ok(())
}

/// Resolve requested keys once, retaining both request order and field membership.
fn resolve_keys(
    arena: &ComptimeTypeArena,
    target: ComptimeType,
    fields: &[SynthesizedField],
    keys: &[&str],
    positions: &mut [usize],
) -> Result<[bool; MAX_SYNTHESIZED_FIELDS], TypeSynthesisError> {
    let mut indices = [0usize; MAX_SYNTHESIZED_FIELDS];
    let order = &mut indices[..fields.len()];
    for (i, slot) in order.iter_mut().enumerate() {
        *slot = i;
    }
    let name = |i: usize| strip_raw_ident(arena.str_at(fields[i].name));
    order.sort_unstable_by_key(|&i| name(i));
    let mut selected = [false; MAX_SYNTHESIZED_FIELDS];
    for (index, &key) in keys.iter().enumerate() {
        let needle = strip_raw_ident(key);
        let Ok(at) = order.binary_search_by(|&i| name(i).cmp(needle)) else {
            return Err(arena.unknown_field_key_error(target, key, fields));
        };
        positions[index] = order[at];
        selected[order[at]] = true;
    }
    Ok(selected)
}

/// Align without manufacturing an unaligned offset on overflow.
#[inline]
fn align_up_u32(offset: u32, align: u32) -> Result<u32, TypeSynthesisError> {
    if align <= 1 || offset % align == 0 {
        return Ok(offset);
    }
    offset.checked_add(align - offset % align).ok_or(TypeSynthesisError::LayoutOverflow)
}

/// Zero-allocation case-insensitive optimal-string-alignment (Damerau-Levenshtein) distance
/// capped at 64 ASCII bytes, used to suggest close field names on typos (`"emial"` -> `"email"`).
fn damerau_levenshtein_ci(a: &str, b: &str) -> usize {
    const CAP: usize = 64;
    let ab_raw = a.as_bytes();
    let bb_raw = b.as_bytes();
    if ab_raw.len() > CAP || bb_raw.len() > CAP {
        return usize::MAX;
    }
    let m = ab_raw.len();
    let n = bb_raw.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut ab = [0u8; CAP];
    let mut bb = [0u8; CAP];
    for (dst, &src) in ab.iter_mut().zip(ab_raw.iter()).take(m) {
        *dst = src.to_ascii_lowercase();
    }
    for (dst, &src) in bb.iter_mut().zip(bb_raw.iter()).take(n) {
        *dst = src.to_ascii_lowercase();
    }

    let mut prev2 = [0u8; CAP + 1];
    let mut prev1 = [0u8; CAP + 1];
    let mut curr = [0u8; CAP + 1];
    for (j, slot) in prev1.iter_mut().enumerate().take(n + 1) {
        *slot = u8::try_from(j).unwrap_or(u8::MAX);
    }

    for i in 1..=m {
        curr[0] = u8::try_from(i).unwrap_or(u8::MAX);
        for j in 1..=n {
            let cost = u8::from(ab[i - 1] != bb[j - 1]);
            let del = prev1[j].saturating_add(1);
            let ins = curr[j - 1].saturating_add(1);
            let sub = prev1[j - 1].saturating_add(cost);
            let mut best = del.min(ins).min(sub);
            if i > 1 && j > 1 && ab[i - 1] == bb[j - 2] && ab[i - 2] == bb[j - 1] {
                let trans = prev2[j - 2].saturating_add(1);
                if trans < best {
                    best = trans;
                }
            }
            curr[j] = best;
        }
        prev2 = prev1;
        prev1 = curr;
    }
    usize::from(prev1[n])
}

/// Formats a comma-separated preview of valid struct field keys into a fixed [`TextHead<48>`]
/// with zero heap allocation.
fn format_valid_keys(arena: &ComptimeTypeArena, fields: &[SynthesizedField]) -> TextHead<48> {
    let mut buf = [0u8; 48];
    let mut pos = 0usize;
    for (i, f) in fields.iter().enumerate() {
        let sep: &[u8] = if i == 0 { b"" } else { b", " };
        let name = arena.str_at(f.name).as_bytes();
        if pos.saturating_add(sep.len()).saturating_add(name.len()) > buf.len() {
            break;
        }
        buf[pos..pos + sep.len()].copy_from_slice(sep);
        pos += sep.len();
        buf[pos..pos + name.len()].copy_from_slice(name);
        pos += name.len();
    }
    TextHead::of(core::str::from_utf8(&buf[..pos]).unwrap_or(""))
}

/// Converts a Rust field identifier (e.g. `user_id`, `r#type`, `email`) into a valid PascalCase
/// unit-enum variant name (`UserId`, `Type`, `Email`) appended to `out`.
fn push_pascal_variant_name(
    field_name: &str,
    field_index: usize,
    out: &mut CapVec<u8>,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    let start = out.len();
    let stripped = strip_raw_ident(field_name);
    let mut cap_next = true;
    for ch in stripped.chars() {
        if ch == '_' {
            cap_next = true;
            continue;
        }
        let mut enc = [0u8; 4];
        let mapped = if cap_next { ch.to_ascii_uppercase() } else { ch };
        cap_next = false;
        out.try_extend_from_slice(mapped.encode_utf8(&mut enc).as_bytes())?;
    }
    let candidate = core::str::from_utf8(&out.as_slice()[start..]).unwrap_or("");
    if candidate.is_empty() {
        out.try_extend_from_slice(b"Field")?;
        push_u64_decimal(len64(field_index), out)?;
    } else if validate_ident(candidate).is_err() {
        // Prefix with `"Field"` when PascalCase hits a keyword (`Self`) or leading digit (`_1` -> `1`).
        let mut tmp = LinearGuard::new(
            CapVec::<u8>::new(),
            move |v: CapVec<u8>| with alloc = alloc { v.free() },
        );
        tmp.try_extend_from_slice(b"Field")?;
        tmp.try_extend_from_slice(&out.as_slice()[start..])?;
        out.truncate(start);
        out.try_extend_from_slice(tmp.as_slice())?;
    }
    Ok(())
}

/// Appends decimal ASCII digits of `n` to `out` without `core::fmt`.
pub(crate) fn push_u64_decimal(mut n: u64, out: &mut CapVec<u8>) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
{
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    if n == 0 {
        return out.try_extend_from_slice(b"0");
    }
    while n > 0 {
        i -= 1;
        let [digit, ..] = (n % 10).to_le_bytes();
        buf[i] = b'0' + digit;
        n /= 10;
    }
    out.try_extend_from_slice(&buf[i..])
}

/// Appends lowercase hexadecimal digits for `bytes` to `out`.
fn push_hex_prefix(bytes: &[u8], out: &mut CapVec<u8>) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
{
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in bytes {
        out.try_push(HEX[usize::from(b >> 4)]).map_err(|r| r.why)?;
        out.try_push(HEX[usize::from(b & 0x0f)]).map_err(|r| r.why)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// First-class `Type` namespace (1-line comptime construction & reflection)
// ---------------------------------------------------------------------------

/// First-class comptime `Type` namespace providing 1-line structural type construction
/// (`Type::prim`, `Type::named`, `Type::string`, `Type::struct_from`, `Type::enum_from`,
/// `Type::key_of`, `Type::field_type`, `Type::pick`, `Type::omit`, `Type::partial`,
/// `Type::required`, `Type::diff`, `Type::soa_columns`).
pub struct Type;

impl Type {
    /// Interns a primitive type (`Type::prim(arena, PrimType::U64)`).
    #[inline]
    pub fn prim(
        arena: &mut ComptimeTypeArena,
        prim: PrimType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.prim(prim)
    }

    /// Interns a named type (`Type::named(arena, key, "User")`).
    #[inline]
    pub fn named(
        arena: &mut ComptimeTypeArena,
        key: TypeKey,
        name: &str,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.named(key, name)
    }

    /// Interns the canonical owned string type (`bstd::text::String`).
    #[inline]
    pub fn string(arena: &mut ComptimeTypeArena) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        arena.string()
    }

    /// Constructs `Box<ty>`.
    #[inline]
    pub fn box_of(
        arena: &mut ComptimeTypeArena,
        ty: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.box_of(ty)
    }

    /// Constructs `Option<ty>`.
    #[inline]
    pub fn option_of(
        arena: &mut ComptimeTypeArena,
        ty: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.option_of(ty)
    }

    /// Constructs `[ty]`.
    #[inline]
    pub fn slice_of(
        arena: &mut ComptimeTypeArena,
        ty: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.slice_of(ty)
    }

    /// Constructs `Vec<ty>`.
    #[inline]
    pub fn vec_of(
        arena: &mut ComptimeTypeArena,
        ty: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.vec_of(ty)
    }

    /// Constructs `&ty` or `&mut ty`.
    #[inline]
    pub fn ref_of(
        arena: &mut ComptimeTypeArena,
        mutable: bool,
        ty: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.ref_of(mutable, ty)
    }

    /// Constructs `[elem; len]`.
    #[inline]
    pub fn array_of(
        arena: &mut ComptimeTypeArena,
        elem: ComptimeType,
        len: u64,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.array_of(elem, len)
    }

    /// Constructs `ctor_name<args..>`.
    #[inline]
    pub fn generic_app(
        arena: &mut ComptimeTypeArena,
        ctor_key: TypeKey,
        ctor_name: &str,
        args: &[ComptimeType],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.generic_app(ctor_key, ctor_name, args)
    }

    /// Synthesizes a validated, content-addressed struct (`Type::struct_from`).
    #[inline]
    pub fn struct_from(
        arena: &mut ComptimeTypeArena,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: StructDesc<'_>,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.struct_from(comptime_fn_key, arg_types, desc)
    }

    /// Synthesizes a validated, content-addressed unit enum (`Type::enum_from`).
    #[inline]
    pub fn enum_from(
        arena: &mut ComptimeTypeArena,
        comptime_fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: EnumDesc<'_>,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        arena.enum_from(comptime_fn_key, arg_types, desc)
    }

    /// Evaluates `KeyOf<T>`: synthesizes a compact 1-byte `#[repr(u8)]` unit enum with one
    /// variant per field of `T` plus compile-time field metadata (`field_name`, `field_index`,
    /// `field_ty_id`, `byte_offset`).
    #[inline]
    pub fn key_of(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_key_of(arena, target)
    }

    /// Evaluates `T[K]` indexed access (`FieldType<T, K>`): resolves the exact field type of `T`
    /// for compile-time key `key_name`, refusing unknown keys with a suggestion & valid key list.
    #[inline]
    pub fn field_type(
        arena: &ComptimeTypeArena,
        target: ComptimeType,
        key_name: &str,
    ) -> Result<ComptimeType, TypeSynthesisError> {
        arena.field_type(target, key_name)
    }

    /// Evaluates `Pick<T, keys>`: synthesizes a struct containing ONLY the named fields of `T`.
    #[inline]
    pub fn pick(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
        keys: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_pick(arena, target, keys)
    }

    /// Evaluates `Omit<T, keys>`: synthesizes a struct with the named fields of `T` removed.
    #[inline]
    pub fn omit(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
        keys: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_omit(arena, target, keys)
    }

    /// Evaluates `Partial<T>`: wraps every field of `T` in `Option<V>`.
    #[inline]
    pub fn partial(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_partial(arena, target)
    }

    /// Evaluates `Required<T>`: unwraps `Option<V>` fields of `T` back to `V`.
    #[inline]
    pub fn required(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_required(arena, target)
    }

    /// Evaluates `Diff<T>`: wraps every field of `T` in `Option<V>` under `Diff`'s key.
    #[inline]
    pub fn diff(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_diff(arena, target)
    }

    /// Evaluates `SoaColumns<T>`: wraps every field of `T` in `Vec<V>`.
    #[inline]
    pub fn soa_columns(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_soa_columns(arena, target)
    }

    /// Evaluates `Borrowed<'a, T>`: rewrites `String -> &'a str`, `Vec<U> -> &'a [U]`,
    /// `Box<U> -> &'a U`, recursively preserving `Copy`/primitive fields untouched (0 `Cow` tags).
    #[inline]
    pub fn borrowed(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
        lifetime: &str,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_borrowed(arena, target, lifetime)
    }

    /// Evaluates `BorrowedExcept<'a, T, owned_keys>`: keeps listed keys as owned while borrowing
    /// all remaining fields zero-copy as `&'a` (erroring on unknown keys with typo suggestion).
    #[inline]
    pub fn borrowed_except(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
        lifetime: &str,
        owned_keys: &[&str],
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_borrowed_except(arena, target, lifetime, owned_keys)
    }

    /// Evaluates `Archived<T>`: rewrites `String -> RelStr`, `Vec<U> -> RelSlice<Archived<U>>`,
    /// `Box<U> -> RelPtr<Archived<U>>`, and `u16/u32/u64/i32/i64/f32/f64 -> Le*`, pinning
    /// `#[repr(wire)]` layout.
    #[inline]
    pub fn archived(
        arena: &mut ComptimeTypeArena,
        target: ComptimeType,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        synthesize_archived(arena, target)
    }
}

// ---------------------------------------------------------------------------
// Canonical built-in comptime type constructors:
// Partial, Required, Diff, SoaColumns, KeyOf, Pick, Omit
// ---------------------------------------------------------------------------

/// Canonical comptime function key for `Partial(T)`.
pub fn partial_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Partial")
}

/// Canonical comptime function key for `Required(T)`.
pub fn required_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Required")
}

/// Canonical comptime function key for `Diff(T)`.
pub fn diff_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Diff")
}

/// Canonical comptime function key for `SoaColumns(T)`.
pub fn soa_columns_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::SoaColumns")
}

/// Canonical comptime function key for `KeyOf(T)`.
pub fn key_of_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::KeyOf")
}

/// Canonical comptime function key for `Pick(T, ...)`.
pub fn pick_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Pick")
}

/// Canonical comptime function key for `Omit(T, ...)`.
pub fn omit_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Omit")
}

/// Validates a comptime lifetime token (`"'a"`, `"'buf"`, `"'static"`, or `"'_"`).
pub fn validate_lifetime(lifetime: &str) -> Result<&str, TypeSynthesisError> {
    let Some(rest) = lifetime.strip_prefix('\'') else {
        return Err(TypeSynthesisError::InvalidLifetime { lifetime: TextHead::of(lifetime) });
    };
    if rest == "_" || rest == "static" || validate_ident(rest).is_ok() {
        return Ok(lifetime);
    }
    Err(TypeSynthesisError::InvalidLifetime { lifetime: TextHead::of(lifetime) })
}

/// Canonical comptime function key for `Borrowed<'a, T>` parameterized by lifetime name.
pub fn borrowed_fn_key(lifetime: &str) -> TypeKey {
    let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
    h.update(b"blaze::comptime::Borrowed");
    h.update(&[0u8]);
    let len_u64 = if let Ok(v) = u64::try_from(lifetime.len()) { v } else { u64::MAX };
    h.update(&len_u64.to_le_bytes());
    h.update(lifetime.as_bytes());
    TypeKey(h.finalize())
}

/// Canonical comptime function key for `BorrowedExcept<'a, T, ...>` parameterized by lifetime name.
pub fn borrowed_except_fn_key(lifetime: &str) -> TypeKey {
    let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
    h.update(b"blaze::comptime::BorrowedExcept");
    h.update(&[0u8]);
    let len_u64 = if let Ok(v) = u64::try_from(lifetime.len()) { v } else { u64::MAX };
    h.update(&len_u64.to_le_bytes());
    h.update(lifetime.as_bytes());
    TypeKey(h.finalize())
}

/// Canonical comptime function key for `Archived<T>`.
pub fn archived_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Archived")
}

// Display names are not identities. A user-defined Box<T> may store T inline.
fn is_string_type(key: TypeKey) -> bool {
    ["bstd::text::String", "bstd::cap::String", "bstd::mem::String",
        "alloc::string::String", "std::string::String"]
        .iter().any(|path| key == TypeKey::of_named(path))
}

fn is_vec_ctor(key: TypeKey) -> bool {
    ["bstd::vec::Vec", "bstd::cap::Vec", "alloc::vec::Vec", "std::vec::Vec"]
        .iter().any(|path| key == TypeKey::of_named(path))
}

fn is_box_ctor(key: TypeKey) -> bool {
    ["bstd::boxed::Box", "bstd::cap::Box", "alloc::boxed::Box", "std::boxed::Box"]
        .iter().any(|path| key == TypeKey::of_named(path))
}

fn is_option_ctor(key: TypeKey) -> bool {
    key == TypeKey::of_named("core::option::Option") || key == TypeKey::of_named("std::option::Option")
}

fn is_indirect_generic_ctor(key: TypeKey) -> bool {
    is_box_ctor(key)
        || is_vec_ctor(key)
        || key == TypeKey::of_named("bstd::archive::RelPtr")
        || key == TypeKey::of_named("bstd::archive::RelSlice")
}

/// Evaluates `Borrowed<'a, T>`: rewrites `String -> &'a str`, `Vec<U> -> &'a [U]`,
/// `Box<U> -> &'a U`, recursively borrowing nested structs while preserving `Copy`/primitive
/// fields untouched (0 `Cow` tags).
///
/// Lifetime `'a` is folded into the content-addressed [`borrowed_fn_key`] while field handles
/// reuse `TypeExprKind::RefOf { mutable: false, inner }` so downstream `TypeExprKind` consumers
/// remain unchanged.
pub fn synthesize_borrowed(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
    lifetime: &str,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    let valid_lt = validate_lifetime(lifetime)?;
    let mut visits = 0usize;
    let mut in_progress = LinearGuard::new(
        CapVec::<ComptimeType>::new(),
        move |v: CapVec<ComptimeType>| with alloc = alloc { v.free() },
    );
    synthesize_borrowed_bounded(arena, target, valid_lt, 0, &mut in_progress, &mut visits)
}

fn synthesize_borrowed_bounded(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
    lifetime: &str,
    depth: usize,
    in_progress: &mut CapVec<ComptimeType>,
    visits: &mut usize,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    if depth >= MAX_CYCLE_DEPTH {
        return Err(TypeSynthesisError::DepthLimitExceeded { max_depth: MAX_CYCLE_DEPTH });
    }
    let fn_key = borrowed_fn_key(lifetime);
    if in_progress.as_slice().contains(&target) {
        let target_key = arena
            .key_of(target)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: target })?;
        let self_key = SynthesizedStructKey::derive(
            fn_key,
            &[target_key],
            StructRepr::Rust,
            core::iter::empty(),
        );
        return arena.pending_self(self_key);
    }
    let Some(repr) = arena.struct_repr_of(target) else {
        return Err(TypeSynthesisError::NotAStruct { ty: target });
    };
    in_progress.try_push(target).map_err(|r| TypeSynthesisError::from(r.why))?;
    let res = synthesize_mapped_fields(arena, fn_key, target, repr, |a, fty, al| {
        with alloc = al { borrow_type_bounded(a, fty, lifetime, depth + 1, in_progress, visits) }
    });
    in_progress.pop();
    res
}

fn borrow_type_bounded(
    arena: &mut ComptimeTypeArena,
    ty: ComptimeType,
    lifetime: &str,
    depth: usize,
    in_progress: &mut CapVec<ComptimeType>,
    visits: &mut usize,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    if depth >= MAX_CYCLE_DEPTH {
        return Err(TypeSynthesisError::DepthLimitExceeded { max_depth: MAX_CYCLE_DEPTH });
    }
    if *visits >= MAX_CYCLE_VISITS {
        return Err(TypeSynthesisError::VisitLimitExceeded { max_visits: MAX_CYCLE_VISITS });
    }
    *visits += 1;
    let Some(kind) = arena.kind_of(ty) else {
        return Err(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: ty });
    };
    match kind {
        TypeExprKind::Primitive(_)
        | TypeExprKind::SliceOf(_)
        | TypeExprKind::RefOf { .. }
        | TypeExprKind::PendingSelf(_) => Ok(ty),
        TypeExprKind::Named { key, .. } => {
            if is_string_type(key) {
                let str_prim = arena.prim(PrimType::Str)?;
                arena.ref_of(false, str_prim)
            } else if arena.fields_of(ty).is_some() {
                synthesize_borrowed_bounded(arena, ty, lifetime, depth, in_progress, visits)
            } else {
                Ok(ty)
            }
        }
        TypeExprKind::VecOf(inner) => {
            let slice_ty = arena.slice_of(inner)?;
            arena.ref_of(false, slice_ty)
        }
        TypeExprKind::OptionOf(inner) => {
            let mapped = borrow_type_bounded(arena, inner, lifetime, depth + 1, in_progress, visits)?;
            if mapped == inner { Ok(ty) } else { arena.option_of(mapped) }
        }
        TypeExprKind::ArrayOf { elem, len } => {
            let mapped = borrow_type_bounded(arena, elem, lifetime, depth + 1, in_progress, visits)?;
            if mapped == elem { Ok(ty) } else { arena.array_of(mapped, len) }
        }
        TypeExprKind::GenericApp { ctor_key, args_start, args_len, .. } => {
            if args_len == 1 {
                let Some(&inner) = arena.generic_args_of(args_start, args_len).first() else {
                    return Err(TypeSynthesisError::UnknownTypeHandle {
                        field_index: 0,
                        handle: ty,
                    });
                };
                if is_vec_ctor(ctor_key) {
                    let slice_ty = arena.slice_of(inner)?;
                    return arena.ref_of(false, slice_ty);
                }
                if is_box_ctor(ctor_key) {
                    let mapped =
                        borrow_type_bounded(arena, inner, lifetime, depth + 1, in_progress, visits)?;
                    // Avoid double-referencing (`Box<String> -> &str`, `Box<Vec<U>> -> &[U]`)
                    // or unborrowable `&Borrowed<'a, Nested>` (return the borrowed view directly).
                    return match arena.kind_of(mapped) {
                        Some(TypeExprKind::RefOf { .. } | TypeExprKind::Synthesized(_)) => {
                            Ok(mapped)
                        }
                        Some(
                            TypeExprKind::Primitive(_)
                            | TypeExprKind::Named { .. }
                            | TypeExprKind::OptionOf(_)
                            | TypeExprKind::SliceOf(_)
                            | TypeExprKind::VecOf(_)
                            | TypeExprKind::ArrayOf { .. }
                            | TypeExprKind::GenericApp { .. }
                            | TypeExprKind::PendingSelf(_),
                        )
                        | None => arena.ref_of(false, mapped),
                    };
                }
                if is_option_ctor(ctor_key) {
                    let mapped =
                        borrow_type_bounded(arena, inner, lifetime, depth + 1, in_progress, visits)?;
                    return if mapped == inner { Ok(ty) } else { arena.option_of(mapped) };
                }
            }
            Ok(ty)
        }
        TypeExprKind::Synthesized(_) => {
            synthesize_borrowed_bounded(arena, ty, lifetime, depth, in_progress, visits)
        }
    }
}

/// Evaluates `BorrowedExcept<'a, T, owned_keys>`: keeps every field listed in `owned_keys` as its
/// original owned type (`String`, `Vec<U>`, `Box<U>`, ...) while borrowing all remaining fields
/// zero-copy as `&'a`, refusing unknown or duplicate keys with typo suggestions.
pub fn synthesize_borrowed_except(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
    lifetime: &str,
    owned_keys: &[&str],
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    let valid_lt = validate_lifetime(lifetime)?;
    if owned_keys.len() > MAX_SYNTHESIZED_FIELDS {
        return Err(TypeSynthesisError::TooManyFields {
            count: owned_keys.len(),
            max: MAX_SYNTHESIZED_FIELDS,
        });
    }
    validate_unique_keys(owned_keys)?;

    let Some(repr) = arena.struct_repr_of(target) else {
        return Err(TypeSynthesisError::NotAStruct { ty: target });
    };

    let mut src_fields = LinearGuard::new(
        CapVec::<(TextSpan, ComptimeType, FieldVis, TextSpan, bool)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, FieldVis, TextSpan, bool)>| {
            with alloc = alloc { v.free() }
        },
    );
    {
        let Some(fields) = arena.fields_of(target) else {
            return Err(TypeSynthesisError::NotAStruct { ty: target });
        };
        let mut positions = [0usize; MAX_SYNTHESIZED_FIELDS];
        let selected = resolve_keys(arena, target, fields, owned_keys, &mut positions)?;
        for (i, f) in fields.iter().enumerate() {
            let keep_owned = selected[i];
            src_fields
                .try_push((f.name, f.ty, f.vis, f.doc, keep_owned))
                .map_err(|r| TypeSynthesisError::from(r.why))?;
        }
    }

    let mut visits = 0usize;
    let mut in_progress = LinearGuard::new(
        CapVec::<ComptimeType>::new(),
        move |v: CapVec<ComptimeType>| with alloc = alloc { v.free() },
    );
    in_progress.try_push(target).map_err(|r| TypeSynthesisError::from(r.why))?;

    let mut mapped = LinearGuard::new(
        CapVec::<(TextSpan, ComptimeType, FieldVis, TextSpan)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, FieldVis, TextSpan)>| {
            with alloc = alloc { v.free() }
        },
    );
    for &(name_span, fty, vis, doc_span, keep_owned) in src_fields.as_slice() {
        let new_ty = if keep_owned {
            fty
        } else {
            borrow_type_bounded(arena, fty, valid_lt, 1, &mut in_progress, &mut visits)?
        };
        mapped
            .try_push((name_span, new_ty, vis, doc_span))
            .map_err(|r| TypeSynthesisError::from(r.why))?;
    }

    synthesize_from_snapshot(arena, borrowed_except_fn_key(valid_lt), target, repr, mapped.as_slice())
}

/// Evaluates `Archived<T>`: rewrites `String -> RelStr`, `Vec<U> -> RelSlice<Archived<U>>`,
/// `Box<U> -> RelPtr<Archived<U>>`, and `u16/u32/u64/i16/i32/i64/f32/f64 -> Le*`, recursively
/// archiving nested structs, refusing non-wire-safe primitives (`usize`/`isize`/etc.), and
/// pinning `#[repr(wire)]` layout.
pub fn synthesize_archived(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    let mut visits = 0usize;
    let mut in_progress = LinearGuard::new(
        CapVec::<ComptimeType>::new(),
        move |v: CapVec<ComptimeType>| with alloc = alloc { v.free() },
    );
    synthesize_archived_bounded(arena, target, 0, &mut in_progress, &mut visits)
}

fn synthesize_archived_bounded(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
    depth: usize,
    in_progress: &mut CapVec<ComptimeType>,
    visits: &mut usize,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    if depth >= MAX_CYCLE_DEPTH {
        return Err(TypeSynthesisError::DepthLimitExceeded { max_depth: MAX_CYCLE_DEPTH });
    }
    let fn_key = archived_fn_key();
    if in_progress.as_slice().contains(&target) {
        let target_key = arena
            .key_of(target)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: target })?;
        let self_key = SynthesizedStructKey::derive(
            fn_key,
            &[target_key],
            StructRepr::Wire,
            core::iter::empty(),
        );
        return arena.pending_self(self_key);
    }
    if arena.struct_repr_of(target).is_none() {
        return Err(TypeSynthesisError::NotAStruct { ty: target });
    }
    in_progress.try_push(target).map_err(|r| TypeSynthesisError::from(r.why))?;
    let res = synthesize_mapped_fields(
        arena,
        fn_key,
        target,
        StructRepr::Wire,
        |a, fty, al| with alloc = al { archive_type_bounded(a, fty, depth + 1, in_progress, visits) },
    );
    in_progress.pop();
    res
}

fn archive_type_bounded(
    arena: &mut ComptimeTypeArena,
    ty: ComptimeType,
    depth: usize,
    in_progress: &mut CapVec<ComptimeType>,
    visits: &mut usize,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    if depth >= MAX_CYCLE_DEPTH {
        return Err(TypeSynthesisError::DepthLimitExceeded { max_depth: MAX_CYCLE_DEPTH });
    }
    if *visits >= MAX_CYCLE_VISITS {
        return Err(TypeSynthesisError::VisitLimitExceeded { max_visits: MAX_CYCLE_VISITS });
    }
    *visits += 1;
    let Some(kind) = arena.kind_of(ty) else {
        return Err(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: ty });
    };
    match kind {
        TypeExprKind::Primitive(p) => match p {
            PrimType::U16 => arena.named(TypeKey::of_named("bstd::archive::LeU16"), "LeU16"),
            PrimType::U32 => arena.named(TypeKey::of_named("bstd::archive::LeU32"), "LeU32"),
            PrimType::U64 => arena.named(TypeKey::of_named("bstd::archive::LeU64"), "LeU64"),
            PrimType::I16 => arena.named(TypeKey::of_named("bstd::archive::LeI16"), "LeI16"),
            PrimType::I32 => arena.named(TypeKey::of_named("bstd::archive::LeI32"), "LeI32"),
            PrimType::I64 => arena.named(TypeKey::of_named("bstd::archive::LeI64"), "LeI64"),
            PrimType::F32 => arena.named(TypeKey::of_named("bstd::archive::LeF32"), "LeF32"),
            PrimType::F64 => arena.named(TypeKey::of_named("bstd::archive::LeF64"), "LeF64"),
            PrimType::Bool | PrimType::I8 | PrimType::U8 | PrimType::Unit => Ok(ty),
            PrimType::I128
            | PrimType::U128
            | PrimType::Isize
            | PrimType::Usize
            | PrimType::F16
            | PrimType::F128
            | PrimType::Char
            | PrimType::Str
            | PrimType::Never => Err(TypeSynthesisError::UnsupportedWirePrimitive { prim: p }),
        },
        TypeExprKind::Named { key, .. } => {
            if is_string_type(key) {
                arena.named(TypeKey::of_named("bstd::archive::RelStr"), "RelStr")
            } else if arena.fields_of(ty).is_some() {
                synthesize_archived_bounded(arena, ty, depth, in_progress, visits)
            } else {
                Ok(ty)
            }
        }
        TypeExprKind::VecOf(inner) => {
            let archived_inner = archive_type_bounded(arena, inner, depth + 1, in_progress, visits)?;
            arena.generic_app(
                TypeKey::of_named("bstd::archive::RelSlice"),
                "RelSlice",
                &[archived_inner],
            )
        }
        TypeExprKind::OptionOf(inner) => {
            let archived_inner = archive_type_bounded(arena, inner, depth + 1, in_progress, visits)?;
            if archived_inner == inner { Ok(ty) } else { arena.option_of(archived_inner) }
        }
        TypeExprKind::ArrayOf { elem, len } => {
            let archived_elem = archive_type_bounded(arena, elem, depth + 1, in_progress, visits)?;
            if archived_elem == elem { Ok(ty) } else { arena.array_of(archived_elem, len) }
        }
        TypeExprKind::GenericApp { ctor_key, args_start, args_len, .. } => {
            if args_len == 1 {
                let Some(&inner) = arena.generic_args_of(args_start, args_len).first() else {
                    return Err(TypeSynthesisError::UnknownTypeHandle {
                        field_index: 0,
                        handle: ty,
                    });
                };
                if is_vec_ctor(ctor_key) {
                    let archived_inner =
                        archive_type_bounded(arena, inner, depth + 1, in_progress, visits)?;
                    return arena.generic_app(
                        TypeKey::of_named("bstd::archive::RelSlice"),
                        "RelSlice",
                        &[archived_inner],
                    );
                }
                if is_box_ctor(ctor_key) {
                    let archived_inner =
                        archive_type_bounded(arena, inner, depth + 1, in_progress, visits)?;
                    return arena.generic_app(
                        TypeKey::of_named("bstd::archive::RelPtr"),
                        "RelPtr",
                        &[archived_inner],
                    );
                }
                if is_option_ctor(ctor_key) {
                    let archived_inner =
                        archive_type_bounded(arena, inner, depth + 1, in_progress, visits)?;
                    return if archived_inner == inner {
                        Ok(ty)
                    } else {
                        arena.option_of(archived_inner)
                    };
                }
            }
            Ok(ty)
        }
        TypeExprKind::Synthesized(_) => {
            synthesize_archived_bounded(arena, ty, depth, in_progress, visits)
        }
        TypeExprKind::SliceOf(_)
        | TypeExprKind::RefOf { .. }
        | TypeExprKind::PendingSelf(_) => Ok(ty),
    }
}

/// Evaluates `Partial(T)`: constructs a struct with every field of `T` wrapped in `Option<F>`,
/// preserving field names, visibility, and docs.
pub fn synthesize_partial(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    synthesize_mapped_fields(arena, partial_fn_key(), target, StructRepr::Rust, |a, ty, al| {
        with alloc = al { a.option_of(ty) }
    })
}

/// Evaluates `Required(T)`: constructs a struct with every `Option<V>` field of `T` unwrapped
/// back to `V` (exact structural inverse of `Partial(T)`), preserving names, visibility, repr,
/// and docs.
pub fn synthesize_required(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    let repr = arena.struct_repr_of(target).unwrap_or(StructRepr::Rust);
    synthesize_mapped_fields(arena, required_fn_key(), target, repr, |a, ty, _| {
        Ok(a.unwrap_option_type(ty))
    })
}

/// Evaluates `Diff(T)`: constructs a structural diff struct with every field of `T` wrapped in
/// `Option<F>`, keyed distinctly from `Partial(T)` by [`diff_fn_key`].
pub fn synthesize_diff(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    synthesize_mapped_fields(arena, diff_fn_key(), target, StructRepr::Rust, |a, ty, al| {
        with alloc = al { a.option_of(ty) }
    })
}

/// Evaluates `SoaColumns(T)`: constructs a columnar struct-of-arrays layout with every field of
/// `T` wrapped in `Vec<F>` (matching `Type::vec_of(f.ty)`).
pub fn synthesize_soa_columns(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    synthesize_mapped_fields(arena, soa_columns_fn_key(), target, StructRepr::Rust, |a, ty, al| {
        with alloc = al { a.vec_of(ty) }
    })
}

/// Evaluates `KeyOf<T>`: synthesizes a compact 1-byte `#[repr(u8)]` unit enum with one variant
/// per reflected field of `T` plus compile-time field metadata (`field_name`, `field_index`,
/// `field_ty`, `field_ty_id`, `byte_offset`).
pub fn synthesize_key_of(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    let Some(repr) = arena.struct_repr_of(target) else {
        return Err(TypeSynthesisError::NotAStruct { ty: target });
    };

    // Snapshot field spans, types, keys, and deterministic byte offsets before mutating `arena`.
    let mut snapshot = LinearGuard::new(
        CapVec::<(TextSpan, ComptimeType, TypeKey, u32)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, TypeKey, u32)>| with alloc = alloc { v.free() },
    );
    {
        let Some(fields) = arena.fields_of(target) else {
            return Err(TypeSynthesisError::NotAStruct { ty: target });
        };
        if fields.len() > MAX_SYNTHESIZED_VARIANTS {
            return Err(TypeSynthesisError::TooManyVariants {
                count: fields.len(),
                max: MAX_SYNTHESIZED_VARIANTS,
            });
        }
        let mut offset = 0u32;
        let mut max_align = 1u32;
        let mut visits = 0;
        for f in fields {
            let (sz, raw_align) = arena.layout_of_bounded(f.ty, 0, &mut visits)?;
            let align = match repr {
                StructRepr::Packed => 1,
                StructRepr::Rust | StructRepr::C | StructRepr::Wire => raw_align.max(1),
            };
            max_align = max_align.max(align);
            offset = align_up_u32(offset, align)?;
            snapshot
                .try_push((f.name, f.ty, f.ty_key, offset))
                .map_err(|r| r.why)?;
            offset = offset.checked_add(sz).ok_or(TypeSynthesisError::LayoutOverflow)?;
        }
        // Even when every field fits, the trailing padding may not.
        align_up_u32(offset, max_align)?;
    }

    // Build enum display name (`KeyOf<StructName>` or `KeyOf<__synth_...>`).
    let mut enum_name_buf = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    enum_name_buf.try_extend_from_slice(b"KeyOf<")?;
    if let Some(src_name) = arena.source_struct_name_of(target) {
        enum_name_buf.try_extend_from_slice(src_name.as_bytes())?;
    } else {
        arena.format_type_name(target, &mut enum_name_buf)?;
    }
    enum_name_buf.try_extend_from_slice(b">")?;
    let enum_name = core::str::from_utf8(enum_name_buf.as_slice()).unwrap_or("KeyOf");

    // Materialize unique PascalCase variant names and raw field names in temporary buffers.
    let mut variant_bytes = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    let mut variant_ranges = [(0usize, 0usize); MAX_SYNTHESIZED_VARIANTS];
    let mut indices = [0usize; MAX_SYNTHESIZED_VARIANTS];
    let mut field_name_bytes = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    let mut field_name_ranges = LinearGuard::new(
        CapVec::<(usize, usize)>::new(),
        move |v: CapVec<(usize, usize)>| with alloc = alloc { v.free() },
    );

    for (i, &(name_span, _, _, _)) in snapshot.as_slice().iter().enumerate() {
        let raw_name = arena.str_at(name_span);
        let flo = field_name_bytes.len();
        field_name_bytes.try_extend_from_slice(raw_name.as_bytes())?;
        let fhi = field_name_bytes.len();
        field_name_ranges
            .try_push((flo, fhi))
            .map_err(|r| r.why)?;

        let vlo = variant_bytes.len();
        push_pascal_variant_name(raw_name, i, &mut variant_bytes)?;
        variant_ranges[i] = (vlo, variant_bytes.len());
        indices[i] = i;
    }

    // Folded names contain no underscores, so appending "_<index>" cannot
    // collide with any base name. Preserve the first spelling in source order.
    let mut suffix = [false; MAX_SYNTHESIZED_VARIANTS];
    {
        let name = |i: usize| {
            let (lo, hi) = variant_ranges[i];
            &variant_bytes.as_slice()[lo..hi]
        };
        let order = &mut indices[..snapshot.len()];
        order.sort_unstable_by_key(|&i| (name(i), i));
        for pair in order.windows(2) {
            if name(pair[0]) == name(pair[1]) {
                suffix[pair[1]] = true;
            }
        }
    }
    for (i, &(span, _, _, _)) in snapshot.as_slice().iter().enumerate() {
        if suffix[i] {
            let lo = variant_bytes.len();
            push_pascal_variant_name(arena.str_at(span), i, &mut variant_bytes)?;
            variant_bytes.try_extend_from_slice(b"_")?;
            push_u64_decimal(len64(i), &mut variant_bytes)?;
            variant_ranges[i] = (lo, variant_bytes.len());
        }
    }

    let mut variants = LinearGuard::new(
        CapVec::<EnumVariantDesc<'_>>::new(),
        move |v: CapVec<EnumVariantDesc<'_>>| with alloc = alloc { v.free() },
    );
    let mut meta = LinearGuard::new(
        CapVec::<(&str, u16, ComptimeType, TypeKey, u32)>::new(),
        move |v: CapVec<(&str, u16, ComptimeType, TypeKey, u32)>| with alloc = alloc { v.free() },
    );

    for (i, &(_, fty, fkey, foffset)) in snapshot.as_slice().iter().enumerate() {
        let disc = u16::try_from(i).map_err(|_| TypeSynthesisError::TooManyVariants {
            count: snapshot.len(),
            max: MAX_SYNTHESIZED_VARIANTS,
        })?;
        let (vlo, vhi) = variant_ranges[i];
        let vname = core::str::from_utf8(&variant_bytes.as_slice()[vlo..vhi]).unwrap_or("");
        let (flo, fhi) = field_name_ranges.as_slice()[i];
        let fname = core::str::from_utf8(&field_name_bytes.as_slice()[flo..fhi]).unwrap_or("");
        variants
            .try_push(EnumVariantDesc::unit(vname, disc))
            .map_err(|r| r.why)?;
        meta.try_push((fname, disc, fty, fkey, foffset))
            .map_err(|r| r.why)?;
    }

    // Rust forbids `#[repr(u8)]` on 0-variant enums (`E0084`), so empty structs use `EnumRepr::Rust`.
    let enum_repr = if variants.is_empty() { EnumRepr::Rust } else { EnumRepr::U8 };
    arena.enum_from_internal(
        key_of_fn_key(),
        &[target],
        EnumDesc::with_repr(enum_name, enum_repr, variants.as_slice()),
        Some(target),
        meta.as_slice(),
    )
}

/// Evaluates `Pick<T, keys>`: synthesizes a struct containing ONLY the named fields of `T` (in
/// `keys` order), preserving field types, visibility, repr, and docs, and refusing unknown or
/// duplicate keys.
pub fn synthesize_pick(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
    keys: &[&str],
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    if keys.len() > MAX_SYNTHESIZED_FIELDS {
        return Err(TypeSynthesisError::TooManyFields {
            count: keys.len(),
            max: MAX_SYNTHESIZED_FIELDS,
        });
    }
    validate_unique_keys(keys)?;

    let Some(repr) = arena.struct_repr_of(target) else {
        return Err(TypeSynthesisError::NotAStruct { ty: target });
    };

    let mut picked = LinearGuard::new(
        CapVec::<(TextSpan, ComptimeType, FieldVis, TextSpan)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, FieldVis, TextSpan)>| {
            with alloc = alloc { v.free() }
        },
    );
    {
        let Some(fields) = arena.fields_of(target) else {
            return Err(TypeSynthesisError::NotAStruct { ty: target });
        };
        let mut positions = [0usize; MAX_SYNTHESIZED_FIELDS];
        resolve_keys(arena, target, fields, keys, &mut positions)?;
        for &position in &positions[..keys.len()] {
            let found = &fields[position];
            picked
                .try_push((found.name, found.ty, found.vis, found.doc))
                .map_err(|r| r.why)?;
        }
    }

    synthesize_from_snapshot(arena, pick_fn_key(), target, repr, picked.as_slice())
}

/// Evaluates `Omit<T, keys>`: synthesizes a struct with the named fields of `T` removed
/// (preserving remaining declaration order, types, visibility, repr, and docs), and refusing
/// unknown or duplicate keys.
pub fn synthesize_omit(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
    keys: &[&str],
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    if keys.len() > MAX_SYNTHESIZED_FIELDS {
        return Err(TypeSynthesisError::TooManyFields {
            count: keys.len(),
            max: MAX_SYNTHESIZED_FIELDS,
        });
    }
    validate_unique_keys(keys)?;

    let Some(repr) = arena.struct_repr_of(target) else {
        return Err(TypeSynthesisError::NotAStruct { ty: target });
    };

    let mut kept = LinearGuard::new(
        CapVec::<(TextSpan, ComptimeType, FieldVis, TextSpan)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, FieldVis, TextSpan)>| {
            with alloc = alloc { v.free() }
        },
    );
    {
        let Some(fields) = arena.fields_of(target) else {
            return Err(TypeSynthesisError::NotAStruct { ty: target });
        };
        let mut positions = [0usize; MAX_SYNTHESIZED_FIELDS];
        let selected = resolve_keys(arena, target, fields, keys, &mut positions)?;
        for (i, f) in fields.iter().enumerate() {
            if !selected[i] {
                kept.try_push((f.name, f.ty, f.vis, f.doc))
                    .map_err(|r| r.why)?;
            }
        }
    }

    synthesize_from_snapshot(arena, omit_fn_key(), target, repr, kept.as_slice())
}

/// Shared helper materializing a snapshot of `(name_span, ty, vis, doc_span)` into a validated,
/// memoized synthesized struct preserving docs.
fn synthesize_from_snapshot(
    arena: &mut ComptimeTypeArena,
    comptime_fn_key: TypeKey,
    target: ComptimeType,
    repr: StructRepr,
    snapshot: &[(TextSpan, ComptimeType, FieldVis, TextSpan)],
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    let mut name_bytes = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    let mut name_ranges = LinearGuard::new(
        CapVec::<(usize, usize)>::new(),
        move |v: CapVec<(usize, usize)>| with alloc = alloc { v.free() },
    );
    let mut doc_bytes = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    let mut doc_ranges = LinearGuard::new(
        CapVec::<(usize, usize)>::new(),
        move |v: CapVec<(usize, usize)>| with alloc = alloc { v.free() },
    );
    for &(name_span, _, _, doc_span) in snapshot {
        let name = arena.str_at(name_span);
        let lo = name_bytes.len();
        name_bytes.try_extend_from_slice(name.as_bytes())?;
        let hi = name_bytes.len();
        name_ranges.try_push((lo, hi)).map_err(|r| r.why)?;

        let doc = arena.str_at(doc_span);
        let dlo = doc_bytes.len();
        doc_bytes.try_extend_from_slice(doc.as_bytes())?;
        let dhi = doc_bytes.len();
        doc_ranges.try_push((dlo, dhi)).map_err(|r| r.why)?;
    }

    let mut descs = LinearGuard::new(
        CapVec::<FieldDesc<'_>>::new(),
        move |v: CapVec<FieldDesc<'_>>| with alloc = alloc { v.free() },
    );
    let mut docs = LinearGuard::new(
        CapVec::<&str>::new(),
        move |v: CapVec<&str>| with alloc = alloc { v.free() },
    );
    for (i, &(_, ty, vis, _)) in snapshot.iter().enumerate() {
        let (lo, hi) = name_ranges.as_slice()[i];
        let name = core::str::from_utf8(&name_bytes.as_slice()[lo..hi]).unwrap_or("");
        let (dlo, dhi) = doc_ranges.as_slice()[i];
        let doc = core::str::from_utf8(&doc_bytes.as_slice()[dlo..dhi]).unwrap_or("");
        descs.try_push(FieldDesc { name, ty, vis }).map_err(|r| r.why)?;
        docs.try_push(doc).map_err(|r| r.why)?;
    }

    arena.struct_from_with_docs(
        comptime_fn_key,
        &[target],
        StructDesc { fields: descs.as_slice(), repr },
        docs.as_slice(),
    )
}

/// Generic helper evaluating a `comptime fn(T: Type) -> Type` that maps each field type of `T`
/// via `map_field_ty` into a new struct via `Type::struct_from` (preserving field docs).
pub fn synthesize_mapped_fields<F>(
    arena: &mut ComptimeTypeArena,
    comptime_fn_key: TypeKey,
    target: ComptimeType,
    repr: StructRepr,
    mut map_field_ty: F,
) -> Result<ComptimeType, TypeSynthesisError>
where
    F: FnMut(
        &mut ComptimeTypeArena,
        ComptimeType,
        Alloc<'_>,
    ) -> Result<ComptimeType, TypeSynthesisError>,
using alloc: Alloc<'_>
{
    // Copy source field metadata out first so `arena` can be mutated to intern transformed types.
    let mut src_fields = LinearGuard::new(
        CapVec::<(TextSpan, ComptimeType, FieldVis, TextSpan)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, FieldVis, TextSpan)>| {
            with alloc = alloc { v.free() }
        },
    );
    {
        let Some(fields) = arena.fields_of(target) else {
            return Err(TypeSynthesisError::NotAStruct { ty: target });
        };
        for f in fields {
            src_fields
                .try_push((f.name, f.ty, f.vis, f.doc))
                .map_err(|r| r.why)?;
        }
    }

    let mut mapped = LinearGuard::new(
        CapVec::<(TextSpan, ComptimeType, FieldVis, TextSpan)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, FieldVis, TextSpan)>| {
            with alloc = alloc { v.free() }
        },
    );
    for &(name_span, fty, vis, doc_span) in src_fields.as_slice() {
        let new_ty = map_field_ty(arena, fty, alloc)?;
        mapped
            .try_push((name_span, new_ty, vis, doc_span))
            .map_err(|r| r.why)?;
    }

    synthesize_from_snapshot(arena, comptime_fn_key, target, repr, mapped.as_slice())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn constructor_display_names_neither_break_cycles_nor_rewrite_unrelated_types() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let pending = arena.pending_self(SynthesizedStructKey([9; 32])).unwrap();
            let fake_box = arena.generic_app(TypeKey::of_named("app::Box"), "Box", &[pending]).unwrap();
            assert!(matches!(
                arena.struct_from(TypeKey::of_named("make"), &[],
                    StructDesc::rust(&[FieldDesc::pub_field("value", fake_box)])),
                Err(TypeSynthesisError::SelfEmbeddingCycle { .. })
            ));
            let custom = arena.named(TypeKey::of_named("app::String"), "String").unwrap();
            let wrapper = arena.register_source_struct(
                "Wrapper", TypeKey::of_named("app::Wrapper"), StructRepr::Rust,
                &[FieldDesc::pub_field("value", custom)],
            ).unwrap();
            let borrowed = Type::borrowed(&mut arena, wrapper, "'a").unwrap();
            let archived = Type::archived(&mut arena, wrapper).unwrap();
            assert_eq!(arena.field_type(borrowed, "value"), Ok(custom));
            assert_eq!(arena.field_type(archived, "value"), Ok(custom));
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn recursive_transforms_share_visit_budget_across_fields() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let byte = arena.prim(PrimType::U8).unwrap();
            let pair = arena.register_source_struct(
                "Pair", TypeKey::of_named("app::Pair"), StructRepr::Rust,
                &[FieldDesc::pub_field("left", byte), FieldDesc::pub_field("right", byte)],
            ).unwrap();
            let mut path = CapVec::<ComptimeType>::new();
            let limit = Err(TypeSynthesisError::VisitLimitExceeded { max_visits: MAX_CYCLE_VISITS });
            let mut visits = MAX_CYCLE_VISITS - 1;
            assert_eq!(synthesize_borrowed_bounded(
                &mut arena, pair, "'a", 0, &mut path, &mut visits,
            ), limit);
            visits = MAX_CYCLE_VISITS - 1;
            assert_eq!(synthesize_archived_bounded(
                &mut arena, pair, 0, &mut path, &mut visits,
            ), limit);
            assert!(path.as_slice().is_empty());
            path.free();
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn sorted_keys_preserve_first_error_and_requested_order() {
        assert!(matches!(
            validate_unique_keys(&["z", "a", "r#z", "a"]),
            Err(TypeSynthesisError::DuplicateFieldKey { first_index: 0, duplicate_index: 2, .. })
        ));
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let byte = arena.prim(PrimType::U8).unwrap();
            let pair = arena.register_source_struct(
                "Pair", TypeKey::of_named("app::Pair"), StructRepr::Rust,
                &[FieldDesc::pub_field("z", byte), FieldDesc::pub_field("a", byte)],
            ).unwrap();
            let picked = Type::pick(&mut arena, pair, &["r#a", "z"]).unwrap();
            let fields = arena.fields_of(picked).unwrap();
            assert_eq!(arena.str_at(fields[0].name), "a");
            assert_eq!(arena.str_at(fields[1].name), "z");
            arena.drop_with(alloc);
        }
    }

    #[test]
    fn partial_and_soa_columns_synthesize_and_cache_hit() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let u64_ty = arena.prim(PrimType::U64).unwrap();
            let f32_ty = arena.prim(PrimType::F32).unwrap();
            let bool_ty = arena.prim(PrimType::Bool).unwrap();
            let str_ty = arena.named(TypeKey::of_named("bstd::text::String"), "String").unwrap();

            let user_ty = arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::pub_field("name", str_ty),
                        FieldDesc::private_field("active", bool_ty),
                    ],
                )
                .unwrap();

            // First call: synthesizes Partial(User) -> cache miss.
            let patch_1 = synthesize_partial(&mut arena, user_ty).unwrap();
            assert_eq!(arena.cache_misses(), 1);
            assert_eq!(arena.cache_hits(), 0);

            // Second identical call: deterministic key -> cache hit (Rule 23).
            let patch_2 = synthesize_partial(&mut arena, user_ty).unwrap();
            assert_eq!(patch_1, patch_2);
            assert_eq!(arena.cache_misses(), 1);
            assert_eq!(arena.cache_hits(), 1);

            let entry = *arena.get_synthesized_by_ty(patch_1).expect("synthesized Partial(User)");
            let fields = arena.synthesized_fields(&entry);
            assert_eq!(fields.len(), 3);
            assert_eq!(arena.str_at(fields[0].name), "id");
            assert_eq!(fields[0].vis, FieldVis::Pub);
            assert_eq!(arena.kind_of(fields[0].ty), Some(TypeExprKind::OptionOf(u64_ty)));
            assert_eq!(arena.str_at(fields[1].name), "name");
            assert_eq!(arena.kind_of(fields[1].ty), Some(TypeExprKind::OptionOf(str_ty)));
            assert_eq!(arena.str_at(fields[2].name), "active");
            assert_eq!(fields[2].vis, FieldVis::Private);
            assert_eq!(arena.kind_of(fields[2].ty), Some(TypeExprKind::OptionOf(bool_ty)));

            // Diff(User) has distinct SynthesizedStructKey from Partial(User).
            let diff_ty = synthesize_diff(&mut arena, user_ty).unwrap();
            assert_ne!(diff_ty, patch_1);
            let diff_entry = arena.get_synthesized_by_ty(diff_ty).unwrap();
            assert_ne!(diff_entry.key, entry.key);

            // SoaColumns(Particle) synthesizes Vec<F> columnar fields cleanly.
            let particle_ty = arena
                .register_source_struct(
                    "Particle",
                    TypeKey::of_named("sim::Particle"),
                    StructRepr::C,
                    &[
                        FieldDesc::pub_field("x", f32_ty),
                        FieldDesc::pub_field("y", f32_ty),
                        FieldDesc::pub_field("alive", bool_ty),
                    ],
                )
                .unwrap();
            let soa_ty = synthesize_soa_columns(&mut arena, particle_ty).unwrap();
            let soa_entry = arena.get_synthesized_by_ty(soa_ty).unwrap();
            let soa_fields = arena.synthesized_fields(soa_entry);
            assert_eq!(soa_fields.len(), 3);
            assert_eq!(arena.str_at(soa_fields[0].name), "x");
            assert_eq!(arena.kind_of(soa_fields[0].ty), Some(TypeExprKind::VecOf(f32_ty)));
            assert_eq!(arena.str_at(soa_fields[2].name), "alive");
            assert_eq!(arena.kind_of(soa_fields[2].ty), Some(TypeExprKind::VecOf(bool_ty)));

            arena.drop_with(alloc);
        }
    }

    #[test]
    fn refuses_duplicate_fields_invalid_idents_and_self_embedding_cycles() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let u32_ty = arena.prim(PrimType::U32).unwrap();
            let fn_key = TypeKey::of_named("test::Make");

            // Duplicate field name refused with exact indices.
            let dup = arena.struct_from(
                fn_key,
                &[],
                StructDesc::rust(&[
                    FieldDesc::pub_field("alpha", u32_ty),
                    FieldDesc::pub_field("beta", u32_ty),
                    FieldDesc::pub_field("alpha", u32_ty),
                ]),
            );
            assert!(matches!(
                dup,
                Err(TypeSynthesisError::DuplicateField {
                    first_index: 0,
                    duplicate_index: 2,
                    ..
                })
            ));

            // Invalid identifiers refused cleanly (including non-XID superscript `x²`).
            for (bad, expected) in [
                ("", IdentError::Empty),
                ("_", IdentError::SingleUnderscore),
                ("123abc", IdentError::InvalidStart { ch: '1' }),
                ("foo-bar", IdentError::InvalidContinue { ch: '-', byte_offset: 3 }),
                ("x\u{00B2}", IdentError::InvalidContinue { ch: '\u{00B2}', byte_offset: 1 }),
                ("match", IdentError::ReservedKeyword),
                ("r#self", IdentError::ReservedKeyword),
            ] {
                let err = arena
                    .struct_from(fn_key, &[], StructDesc::rust(&[FieldDesc::pub_field(bad, u32_ty)]))
                    .unwrap_err();
                assert!(
                    matches!(err, TypeSynthesisError::InvalidFieldName { reason, .. } if reason == expected),
                    "expected {expected:?} for `{bad}`, got {err:?}"
                );
            }

            // Raw `r#foo` collides with plain `foo` as duplicate field.
            let raw_dup = arena.struct_from(
                fn_key,
                &[],
                StructDesc::rust(&[
                    FieldDesc::pub_field("foo", u32_ty),
                    FieldDesc::pub_field("r#foo", u32_ty),
                ]),
            );
            assert!(matches!(
                raw_dup,
                Err(TypeSynthesisError::DuplicateField { first_index: 0, duplicate_index: 1, .. })
            ));

            // Raw escaped keyword `r#type` and decomposed Unicode XID (`e\u{0301}`) are valid.
            let raw_ok = arena.struct_from(
                fn_key,
                &[],
                StructDesc::rust(&[
                    FieldDesc::pub_field("r#type", u32_ty),
                    FieldDesc::pub_field("e\u{0301}", u32_ty),
                ]),
            );
            assert!(raw_ok.is_ok());

            // Unhinted `struct_from` with `PendingSelf` is refused and never poisons the cache.
            let self_key = SynthesizedStructKey([0x42; 32]);
            let pending = arena.pending_self(self_key).unwrap();
            let unhinted_cycle = arena.struct_from(
                fn_key,
                &[],
                StructDesc::rust(&[FieldDesc::pub_field("next", pending)]),
            );
            assert!(matches!(
                unhinted_cycle,
                Err(TypeSynthesisError::SelfEmbeddingCycle { field_index: 0, .. })
            ));

            // Direct & Option-wrapped self-embedding cycles are refused.
            let opt_pending = arena.option_of(pending).unwrap();
            let cycle_direct = arena.struct_from_with_key_hint(
                fn_key,
                &[],
                StructDesc::rust(&[FieldDesc::pub_field("next", pending)]),
                Some(self_key),
            );
            assert!(matches!(
                cycle_direct,
                Err(TypeSynthesisError::SelfEmbeddingCycle { field_index: 0, .. })
            ));
            let cycle_opt = arena.struct_from_with_key_hint(
                fn_key,
                &[],
                StructDesc::rust(&[FieldDesc::pub_field("next", opt_pending)]),
                Some(self_key),
            );
            assert!(matches!(
                cycle_opt,
                Err(TypeSynthesisError::SelfEmbeddingCycle { field_index: 0, .. })
            ));

            // Heap-indirected Vec<Self> breaks the infinite-size cycle and succeeds.
            let vec_pending = arena.vec_of(pending).unwrap();
            let indirect_ok = arena.struct_from_with_key_hint(
                fn_key,
                &[],
                StructDesc::rust(&[FieldDesc::pub_field("children", vec_pending)]),
                Some(self_key),
            );
            assert!(indirect_ok.is_ok());

            arena.drop_with(alloc);
        }
    }

    #[test]
    fn keyof_field_type_pick_omit_required_and_typo_diagnostics() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let u64_ty = Type::prim(&mut arena, PrimType::U64).unwrap();
            let str_ty = Type::string(&mut arena).unwrap();
            let bool_ty = Type::prim(&mut arena, PrimType::Bool).unwrap();
            let opt_str_ty = Type::option_of(&mut arena, str_ty).unwrap();

            let user_ty = arena
                .register_source_struct_with_docs(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::C,
                    &[
                        DocumentedFieldDesc::pub_field("id", u64_ty, "Primary user ID"),
                        DocumentedFieldDesc::pub_field("email", str_ty, "Verified contact email"),
                        DocumentedFieldDesc::new(
                            "password",
                            str_ty,
                            FieldVis::Private,
                            "Salted Argon2 hash",
                        ),
                        DocumentedFieldDesc::pub_field("active", bool_ty, "Account active flag"),
                    ],
                )
                .unwrap();

            // 1. KeyOf<User>: 1-byte #[repr(u8)] enum with exact field metadata & cache hit.
            let key_of_1 = Type::key_of(&mut arena, user_ty).unwrap();
            assert_eq!(arena.cache_misses(), 1);
            assert_eq!(arena.cache_hits(), 0);
            let key_of_2 = Type::key_of(&mut arena, user_ty).unwrap();
            assert_eq!(key_of_1, key_of_2);
            assert_eq!(arena.cache_hits(), 1);

            let key_entry = arena.get_synthesized_enum_by_ty(key_of_1).expect("KeyOf<User>");
            assert_eq!(key_entry.repr, EnumRepr::U8);
            assert_eq!(key_entry.repr.byte_size(), 1);
            assert_eq!(arena.str_at(key_entry.name), "KeyOf<User>");
            let variants = arena.synthesized_enum_variants(key_entry);
            assert_eq!(variants.len(), 4);

            let id_meta = arena.key_of_field_meta(key_entry, 0).expect("id meta");
            assert_eq!(id_meta.variant_name, "Id");
            assert_eq!(id_meta.field_name, "id");
            assert_eq!(id_meta.field_index, 0);
            assert_eq!(id_meta.field_ty, u64_ty);
            assert_eq!(id_meta.field_ty_id, arena.key_of(u64_ty).unwrap().low_u128());
            assert_eq!(id_meta.byte_offset, 0);

            let email_meta = arena.find_key_of_field(key_of_1, "email").expect("email meta");
            assert_eq!(email_meta.variant_name, "Email");
            assert_eq!(email_meta.field_index, 1);
            assert_eq!(email_meta.field_ty, str_ty);
            assert_eq!(email_meta.byte_offset, 8);

            let active_meta = arena.find_key_of_field(key_of_1, "active").expect("active meta");
            assert_eq!(active_meta.variant_name, "Active");
            assert_eq!(active_meta.field_index, 3);
            assert_eq!(active_meta.field_ty, bool_ty);
            assert_eq!(active_meta.byte_offset, 56);

            // 2. FieldType<User, "email"> (T[K]) resolves exact field type & rejects typos.
            assert_eq!(Type::field_type(&arena, user_ty, "email").unwrap(), str_ty);
            assert_eq!(Type::field_type(&arena, user_ty, "id").unwrap(), u64_ty);
            let typo_err = Type::field_type(&arena, user_ty, "emial").unwrap_err();
            assert!(matches!(
                typo_err,
                TypeSynthesisError::UnknownFieldKey {
                    suggestion: Some(hint),
                    valid_keys,
                    ..
                } if hint.kept() == "email"
                    && valid_keys.kept().contains("id")
                    && valid_keys.kept().contains("email")
            ));

            // 3. Pick<User, ["id", "email"]> preserves types, visibility, docs, and hits cache.
            let picked_1 = Type::pick(&mut arena, user_ty, &["id", "email"]).unwrap();
            let hits_before_pick = arena.cache_hits();
            let picked_2 = Type::pick(&mut arena, user_ty, &["id", "email"]).unwrap();
            assert_eq!(picked_1, picked_2);
            assert_eq!(arena.cache_hits(), hits_before_pick + 1);
            let pick_fields = arena.fields_of(picked_1).unwrap();
            assert_eq!(pick_fields.len(), 2);
            assert_eq!(arena.str_at(pick_fields[0].name), "id");
            assert_eq!(pick_fields[0].ty, u64_ty);
            assert_eq!(arena.field_doc(&pick_fields[0]), "Primary user ID");
            assert_eq!(arena.str_at(pick_fields[1].name), "email");
            assert_eq!(pick_fields[1].ty, str_ty);
            assert_eq!(arena.field_doc(&pick_fields[1]), "Verified contact email");

            // Duplicate and unknown Pick keys refused cleanly.
            let dup_pick = Type::pick(&mut arena, user_ty, &["id", "id"]).unwrap_err();
            assert!(matches!(
                dup_pick,
                TypeSynthesisError::DuplicateFieldKey { first_index: 0, duplicate_index: 1, .. }
            ));
            let bad_pick = Type::pick(&mut arena, user_ty, &["emial"]).unwrap_err();
            assert!(matches!(
                bad_pick,
                TypeSynthesisError::UnknownFieldKey { suggestion: Some(hint), .. }
                    if hint.kept() == "email"
            ));

            // 4. Omit<User, ["password"]> removes password, preserves docs & order.
            let public_user = Type::omit(&mut arena, user_ty, &["password"]).unwrap();
            let pub_fields = arena.fields_of(public_user).unwrap();
            assert_eq!(pub_fields.len(), 3);
            assert_eq!(arena.str_at(pub_fields[0].name), "id");
            assert_eq!(arena.str_at(pub_fields[1].name), "email");
            assert_eq!(arena.str_at(pub_fields[2].name), "active");
            assert_eq!(arena.field_doc(&pub_fields[1]), "Verified contact email");
            assert!(Type::field_type(&arena, public_user, "password").is_err());

            // Unknown Omit key refused with suggestion.
            let bad_omit = Type::omit(&mut arena, user_ty, &["pasword"]).unwrap_err();
            assert!(matches!(
                bad_omit,
                TypeSynthesisError::UnknownFieldKey { suggestion: Some(hint), .. }
                    if hint.kept() == "password"
            ));

            // 5. Required<Partial<User>> == User (exact structural inverse, preserving docs).
            let partial_user = Type::partial(&mut arena, user_ty).unwrap();
            assert_eq!(Type::field_type(&arena, partial_user, "email").unwrap(), opt_str_ty);
            let required_user = Type::required(&mut arena, partial_user).unwrap();
            assert!(arena.structurally_equal_fields(required_user, user_ty));
            let req_fields = arena.fields_of(required_user).unwrap();
            assert_eq!(arena.field_doc(&req_fields[0]), "Primary user ID");
            assert_eq!(arena.field_doc(&req_fields[2]), "Salted Argon2 hash");

            // 6. Type::enum_from convenience helper + validation + memoization.
            let status_fn = TypeKey::of_named("test::MakeStatus");
            let status_1 = Type::enum_from(
                &mut arena,
                status_fn,
                &[],
                EnumDesc::repr_u8(
                    "Status",
                    &[
                        EnumVariantDesc::unit("Active", 0),
                        EnumVariantDesc::unit("Paused", 1),
                    ],
                ),
            )
            .unwrap();
            let hits_before_enum = arena.cache_hits();
            let status_2 = Type::enum_from(
                &mut arena,
                status_fn,
                &[],
                EnumDesc::repr_u8(
                    "Status",
                    &[
                        EnumVariantDesc::unit("Active", 0),
                        EnumVariantDesc::unit("Paused", 1),
                    ],
                ),
            )
            .unwrap();
            assert_eq!(status_1, status_2);
            assert_eq!(arena.cache_hits(), hits_before_enum + 1);

            let dup_variant = Type::enum_from(
                &mut arena,
                status_fn,
                &[],
                EnumDesc::repr_u8(
                    "BadStatus",
                    &[
                        EnumVariantDesc::unit("Same", 0),
                        EnumVariantDesc::unit("r#Same", 1),
                    ],
                ),
            )
            .unwrap_err();
            assert!(matches!(
                dup_variant,
                TypeSynthesisError::DuplicateVariant { first_index: 0, duplicate_index: 1, .. }
            ));

            // Colliding PascalCase fields (`fooBar` and `foo_bar`) disambiguate cleanly in KeyOf.
            let weird_ty = arena
                .register_source_struct(
                    "Weird",
                    TypeKey::of_named("app::Weird"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("fooBar", u64_ty),
                        FieldDesc::pub_field("foo_bar", bool_ty),
                    ],
                )
                .unwrap();
            let weird_keys = Type::key_of(&mut arena, weird_ty).unwrap();
            let weird_entry = arena.get_synthesized_enum_by_ty(weird_keys).unwrap();
            let weird_vars = arena.synthesized_enum_variants(weird_entry);
            assert_eq!(arena.str_at(weird_vars[0].name), "FooBar");
            assert_eq!(arena.str_at(weird_vars[1].name), "FooBar_1");

            // Duplicate discriminant and out-of-range #[repr(u8)] discriminant refused cleanly.
            let dup_disc = Type::enum_from(
                &mut arena,
                status_fn,
                &[],
                EnumDesc::repr_u8(
                    "DupDisc",
                    &[
                        EnumVariantDesc::unit("First", 0),
                        EnumVariantDesc::unit("Second", 0),
                    ],
                ),
            )
            .unwrap_err();
            assert!(matches!(
                dup_disc,
                TypeSynthesisError::DuplicateDiscriminant {
                    discriminant: 0,
                    first_index: 0,
                    duplicate_index: 1,
                }
            ));
            let oor_disc = Type::enum_from(
                &mut arena,
                status_fn,
                &[],
                EnumDesc::repr_u8("TooBig", &[EnumVariantDesc::unit("Big", 300)]),
            )
            .unwrap_err();
            assert!(matches!(
                oor_disc,
                TypeSynthesisError::DiscriminantOutOfRange {
                    variant_index: 0,
                    discriminant: 300,
                    repr: EnumRepr::U8,
                }
            ));

            // 0-field struct KeyOf uses EnumRepr::Rust (never invalid #[repr(u8)] on empty enum).
            let empty_ty = arena
                .register_source_struct("Empty", TypeKey::of_named("app::Empty"), StructRepr::Rust, &[])
                .unwrap();
            let empty_keys = Type::key_of(&mut arena, empty_ty).unwrap();
            let empty_entry = arena.get_synthesized_enum_by_ty(empty_keys).unwrap();
            assert_eq!(empty_entry.repr, EnumRepr::Rust);
            assert_eq!(arena.deterministic_layout_of(empty_keys), (0, 1));

            // Empty key produces no bogus suggestion; Type::string deduplicates handle.
            let empty_key_err = Type::field_type(&arena, user_ty, "").unwrap_err();
            assert!(matches!(
                empty_key_err,
                TypeSynthesisError::UnknownFieldKey { suggestion: None, .. }
            ));
            assert_eq!(Type::string(&mut arena).unwrap(), str_ty);

            // TypeSynthesisError fits within clippy::result_large_err's 128-byte ceiling.
            assert!(core::mem::size_of::<TypeSynthesisError>() <= 128);

            arena.drop_with(alloc);
        }
    }

    #[test]
    fn borrowed_borrowed_except_and_archived_synthesize_exact_field_types_and_refuse_bad_keys() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut arena = ComptimeTypeArena::new();
            let str_owned = Type::string(&mut arena).unwrap();
            let u16_ty = Type::prim(&mut arena, PrimType::U16).unwrap();
            let u32_ty = Type::prim(&mut arena, PrimType::U32).unwrap();
            let u64_ty = Type::prim(&mut arena, PrimType::U64).unwrap();
            let i32_ty = Type::prim(&mut arena, PrimType::I32).unwrap();
            let i64_ty = Type::prim(&mut arena, PrimType::I64).unwrap();
            let f32_ty = Type::prim(&mut arena, PrimType::F32).unwrap();
            let f64_ty = Type::prim(&mut arena, PrimType::F64).unwrap();
            let bool_ty = Type::prim(&mut arena, PrimType::Bool).unwrap();
            let vec_u32 = Type::vec_of(&mut arena, u32_ty).unwrap();
            let box_u64 = Type::box_of(&mut arena, u64_ty).unwrap();
            let opt_str = Type::option_of(&mut arena, str_owned).unwrap();

            let packet_ty = arena
                .register_source_struct(
                    "Packet",
                    TypeKey::of_named("net::Packet"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("host", str_owned),
                        FieldDesc::pub_field("path", str_owned),
                        FieldDesc::pub_field("ids", vec_u32),
                        FieldDesc::pub_field("payload", box_u64),
                        FieldDesc::pub_field("note", opt_str),
                        FieldDesc::pub_field("port", u16_ty),
                        FieldDesc::pub_field("delta", i32_ty),
                        FieldDesc::pub_field("ts", i64_ty),
                        FieldDesc::pub_field("rate", f32_ty),
                        FieldDesc::pub_field("weight", f64_ty),
                        FieldDesc::pub_field("tls", bool_ty),
                    ],
                )
                .unwrap();

            // Expected borrowed types.
            let prim_str = Type::prim(&mut arena, PrimType::Str).unwrap();
            let ref_str = Type::ref_of(&mut arena, false, prim_str).unwrap();
            let slice_u32 = Type::slice_of(&mut arena, u32_ty).unwrap();
            let ref_slice_u32 = Type::ref_of(&mut arena, false, slice_u32).unwrap();
            let ref_u64 = Type::ref_of(&mut arena, false, u64_ty).unwrap();
            let opt_ref_str = Type::option_of(&mut arena, ref_str).unwrap();

            // 1. `Borrowed<'a, Packet>` rewrites String -> &str, Vec<u32> -> &[u32], Box<u64> -> &u64,
            //    Option<String> -> Option<&str>, leaving Copy primitives untouched.
            let borrowed_ty = Type::borrowed(&mut arena, packet_ty, "'a").unwrap();
            let b_entry = *arena.get_synthesized_by_ty(borrowed_ty).unwrap();
            assert_eq!(b_entry.repr, StructRepr::Rust);
            let b_fields = arena.synthesized_fields(&b_entry);
            assert_eq!(b_fields.len(), 11);
            assert_eq!(b_fields[0].ty, ref_str);
            assert_eq!(b_fields[1].ty, ref_str);
            assert_eq!(b_fields[2].ty, ref_slice_u32);
            assert_eq!(b_fields[3].ty, ref_u64);
            assert_eq!(b_fields[4].ty, opt_ref_str);
            assert_eq!(b_fields[5].ty, u16_ty);
            assert_eq!(b_fields[6].ty, i32_ty);
            assert_eq!(b_fields[7].ty, i64_ty);
            assert_eq!(b_fields[8].ty, f32_ty);
            assert_eq!(b_fields[9].ty, f64_ty);
            assert_eq!(b_fields[10].ty, bool_ty);

            // Second identical call hits memoization cache; distinct lifetime `'b` produces distinct key.
            let hits_before = arena.cache_hits();
            let borrowed_again = Type::borrowed(&mut arena, packet_ty, "'a").unwrap();
            assert_eq!(borrowed_again, borrowed_ty);
            assert_eq!(arena.cache_hits(), hits_before + 1);
            let borrowed_b = Type::borrowed(&mut arena, packet_ty, "'b").unwrap();
            assert_ne!(borrowed_b, borrowed_ty);

            // Malformed lifetime rejected cleanly.
            let bad_lt = Type::borrowed(&mut arena, packet_ty, "no_tick").unwrap_err();
            assert!(matches!(bad_lt, TypeSynthesisError::InvalidLifetime { .. }));

            // 2. `BorrowedExcept<'a, Packet, ["host"]>` keeps `host: String` owned and borrows rest.
            let hybrid_ty = Type::borrowed_except(&mut arena, packet_ty, "'a", &["host"]).unwrap();
            let h_entry = *arena.get_synthesized_by_ty(hybrid_ty).unwrap();
            let h_fields = arena.synthesized_fields(&h_entry);
            assert_eq!(h_fields[0].ty, str_owned);
            assert_eq!(h_fields[1].ty, ref_str);
            assert_eq!(h_fields[2].ty, ref_slice_u32);
            assert_eq!(h_fields[3].ty, ref_u64);
            assert_eq!(h_fields[5].ty, u16_ty);

            // Unknown key with typo `"hots"` suggests `"host"`.
            let bad_key = Type::borrowed_except(&mut arena, packet_ty, "'a", &["hots"]).unwrap_err();
            assert!(matches!(
                bad_key,
                TypeSynthesisError::UnknownFieldKey { suggestion: Some(hint), .. }
                    if hint.kept() == "host"
            ));

            // 3. `Archived<Packet>` pins `#[repr(wire)]` and rewrites String -> RelStr,
            //    Vec<u32> -> RelSlice<LeU32>, Box<u64> -> RelPtr<LeU64>, numeric prims -> Le*.
            let archived_ty = Type::archived(&mut arena, packet_ty).unwrap();
            let a_entry = *arena.get_synthesized_by_ty(archived_ty).unwrap();
            assert_eq!(a_entry.repr, StructRepr::Wire);

            let rel_str = arena.named(TypeKey::of_named("bstd::archive::RelStr"), "RelStr").unwrap();
            let le_u16 = arena.named(TypeKey::of_named("bstd::archive::LeU16"), "LeU16").unwrap();
            let le_u32 = arena.named(TypeKey::of_named("bstd::archive::LeU32"), "LeU32").unwrap();
            let le_u64 = arena.named(TypeKey::of_named("bstd::archive::LeU64"), "LeU64").unwrap();
            let le_i32 = arena.named(TypeKey::of_named("bstd::archive::LeI32"), "LeI32").unwrap();
            let le_i64 = arena.named(TypeKey::of_named("bstd::archive::LeI64"), "LeI64").unwrap();
            let le_f32 = arena.named(TypeKey::of_named("bstd::archive::LeF32"), "LeF32").unwrap();
            let le_f64 = arena.named(TypeKey::of_named("bstd::archive::LeF64"), "LeF64").unwrap();
            let rel_slice_u32 = arena
                .generic_app(TypeKey::of_named("bstd::archive::RelSlice"), "RelSlice", &[le_u32])
                .unwrap();
            let rel_ptr_u64 = arena
                .generic_app(TypeKey::of_named("bstd::archive::RelPtr"), "RelPtr", &[le_u64])
                .unwrap();
            let opt_rel_str = Type::option_of(&mut arena, rel_str).unwrap();

            let a_fields = arena.synthesized_fields(&a_entry);
            assert_eq!(a_fields[0].ty, rel_str);
            assert_eq!(a_fields[1].ty, rel_str);
            assert_eq!(a_fields[2].ty, rel_slice_u32);
            assert_eq!(a_fields[3].ty, rel_ptr_u64);
            assert_eq!(a_fields[4].ty, opt_rel_str);
            assert_eq!(a_fields[5].ty, le_u16);
            assert_eq!(a_fields[6].ty, le_i32);
            assert_eq!(a_fields[7].ty, le_i64);
            assert_eq!(a_fields[8].ty, le_f32);
            assert_eq!(a_fields[9].ty, le_f64);
            assert_eq!(a_fields[10].ty, bool_ty);

            // 4. `Box<String>` in `Borrowed<'a, T>` collapses cleanly to `&str` (never `&&str`),
            //    and `Archived<T>` rejects pointer-width `usize` with `UnsupportedWirePrimitive`.
            let box_str = Type::box_of(&mut arena, str_owned).unwrap();
            let usize_ty = Type::prim(&mut arena, PrimType::Usize).unwrap();
            let box_struct = arena
                .register_source_struct(
                    "BoxedNote",
                    TypeKey::of_named("net::BoxedNote"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("msg", box_str)],
                )
                .unwrap();
            let borrowed_box = Type::borrowed(&mut arena, box_struct, "'a").unwrap();
            let bb_entry = *arena.get_synthesized_by_ty(borrowed_box).unwrap();
            assert_eq!(arena.synthesized_fields(&bb_entry)[0].ty, ref_str);

            let bad_wire = arena
                .register_source_struct(
                    "HostSized",
                    TypeKey::of_named("net::HostSized"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("count", usize_ty)],
                )
                .unwrap();
            assert!(matches!(
                Type::archived(&mut arena, bad_wire),
                Err(TypeSynthesisError::UnsupportedWirePrimitive { prim: PrimType::Usize })
            ));

            // 5. Recursive `Node { val: u32, next: Option<Box<Node>> }` archives cleanly via
            //    `Option<RelPtr<...>>` without hitting `DepthLimitExceeded`.
            let node_key = TypeKey::of_named("net::Node");
            let node_ref = arena.named(node_key, "Node").unwrap();
            let box_node = Type::box_of(&mut arena, node_ref).unwrap();
            let opt_box_node = Type::option_of(&mut arena, box_node).unwrap();
            let node_ty = arena
                .register_source_struct(
                    "Node",
                    node_key,
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("val", u32_ty),
                        FieldDesc::pub_field("next", opt_box_node),
                    ],
                )
                .unwrap();
            let archived_node = Type::archived(&mut arena, node_ty).expect("recursive Node");
            let an_entry = *arena.get_synthesized_by_ty(archived_node).unwrap();
            assert_eq!(an_entry.repr, StructRepr::Wire);
            assert_eq!(arena.synthesized_fields(&an_entry)[0].ty, le_u32);

            arena.drop_with(alloc);
        }
    }
}
