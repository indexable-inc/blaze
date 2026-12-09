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

use blaze_blake3::Hasher;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, TextHead};

/// Domain separator for [`SynthesizedStructKey`] derivation.
pub const SYNTHESIZED_STRUCT_DOMAIN: &str = "blaze.comptime.synthesized_struct.v1";

/// Domain separator for [`TypeKey`] structural type derivations.
pub const TYPE_KEY_DOMAIN: &str = "blaze.comptime.type_key.v1";

/// Maximum number of fields permitted in one synthesized struct (Rule 18).
pub const MAX_SYNTHESIZED_FIELDS: usize = 1024;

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
        h.update(&[0u8, prim as u8]);
        Self(h.finalize())
    }

    /// Deterministic key for a named item or comptime function path (e.g. `"crate::User"`,
    /// `"blaze::comptime::Partial"`).
    pub fn of_named(canonical_path: &str) -> Self {
        let mut h = Hasher::new_derive_key(TYPE_KEY_DOMAIN);
        h.update(&[1u8]);
        h.update(&(canonical_path.len() as u64).to_le_bytes());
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
        h.update(&(arg_keys.len() as u64).to_le_bytes());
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
        h.update(&(arg_type_keys.len() as u64).to_le_bytes());
        for arg in arg_type_keys {
            h.update(&arg.0);
        }
        h.update(&[repr as u8]);
        h.update(&(fields.len() as u64).to_le_bytes());
        for (name, vis, ty_key) in fields {
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
            h.update(&[vis as u8]);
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
    /// Target type passed to a reflection helper has no reflected struct fields.
    NotAStruct { ty: ComptimeType },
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
            Self::NotAStruct { ty } => {
                write!(f, "comptime type handle {} has no reflected struct fields", ty.0)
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
/// Every growing method takes `using alloc: Alloc<'_>`, and teardown runs deterministically via
/// [`DropWith<Alloc<'_>>`].
pub struct ComptimeTypeArena {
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
    /// Flat UTF-8 text pool addressed by [`TextSpan`].
    text: CapVec<u8>,
    /// Cache hit counter for `Type::struct_from` memoization (Rule 23: directly testable).
    cache_hits: u64,
    /// Cache miss counter for `Type::struct_from` memoization.
    cache_misses: u64,
}

impl ComptimeTypeArena {
    /// Creates an empty arena with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            ty_kinds: CapVec::new(),
            ty_keys: CapVec::new(),
            generic_args: CapVec::new(),
            fields: CapVec::new(),
            synth_arg_keys: CapVec::new(),
            source_structs: CapVec::new(),
            synthesized: CapVec::new(),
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
        let start = span.start as usize;
        let end = start.saturating_add(span.len as usize);
        match self.text.as_slice().get(start..end) {
            Some(bytes) => core::str::from_utf8(bytes).unwrap_or(""),
            None => "",
        }
    }

    /// Returns the kind of `ty`, if valid.
    #[inline]
    pub fn kind_of(&self, ty: ComptimeType) -> Option<TypeExprKind> {
        self.ty_kinds.as_slice().get(ty.0 as usize).copied()
    }

    /// Returns the deterministic [`TypeKey`] of `ty`, if valid.
    #[inline]
    pub fn key_of(&self, ty: ComptimeType) -> Option<TypeKey> {
        self.ty_keys.as_slice().get(ty.0 as usize).copied()
    }

    /// Returns the generic argument slice of a `TypeExprKind::GenericApp`.
    #[inline]
    pub fn generic_args_of(&self, start: u32, len: u32) -> &[ComptimeType] {
        let lo = start as usize;
        let hi = lo.saturating_add(len as usize);
        self.generic_args.as_slice().get(lo..hi).unwrap_or(&[])
    }

    /// Looks up a synthesized struct entry by its [`SynthesizedStructKey`].
    #[inline]
    pub fn get_synthesized(&self, key: SynthesizedStructKey) -> Option<&SynthesizedStructEntry> {
        self.synthesized.as_slice().iter().find(|entry| entry.key == key)
    }

    /// Looks up a synthesized struct entry by its [`ComptimeType`] handle.
    #[inline]
    pub fn get_synthesized_by_ty(&self, ty: ComptimeType) -> Option<&SynthesizedStructEntry> {
        match self.kind_of(ty)? {
            TypeExprKind::Synthesized(key) => self.get_synthesized(key),
            _ => None,
        }
    }

    /// Returns all synthesized struct entries in registration order.
    #[inline]
    pub fn synthesized_structs(&self) -> &[SynthesizedStructEntry] {
        self.synthesized.as_slice()
    }

    /// Returns the fields of a synthesized struct entry.
    #[inline]
    pub fn synthesized_fields(&self, entry: &SynthesizedStructEntry) -> &[SynthesizedField] {
        let lo = entry.fields_start as usize;
        let hi = lo.saturating_add(entry.fields_len as usize);
        self.fields.as_slice().get(lo..hi).unwrap_or(&[])
    }

    /// Returns the reflected fields (`T::FIELDS`) of either a registered source struct or a
    /// previously synthesized struct, enabling chained transforms like `Partial(SoaColumns(T))`.
    pub fn fields_of(&self, ty: ComptimeType) -> Option<&[SynthesizedField]> {
        if let Some(entry) = self.get_synthesized_by_ty(ty) {
            return Some(self.synthesized_fields(entry));
        }
        let src = self.source_structs.as_slice().iter().find(|s| s.ty == ty)?;
        let lo = src.fields_start as usize;
        let hi = lo.saturating_add(src.fields_len as usize);
        self.fields.as_slice().get(lo..hi)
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
        self.text.try_extend_from_slice(s.as_bytes())?;
        Ok(TextSpan { start, len })
    }

    /// Appends a type expression node and returns its handle.
    fn push_type(
        &mut self,
        kind: TypeExprKind,
        key: TypeKey,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        // Deduplicate by exact structural TypeKey & TypeExprKind when possible.
        for (i, (&k, &existing_kind)) in self
            .ty_keys
            .as_slice()
            .iter()
            .zip(self.ty_kinds.as_slice().iter())
            .enumerate()
        {
            if k == key && existing_kind == kind {
                if let Ok(idx) = u32::try_from(i) {
                    return Ok(ComptimeType(idx));
                }
            }
        }
        let id = u32::try_from(self.ty_kinds.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        self.ty_kinds.try_push(kind).map_err(|_| TypeSynthesisError::AllocFailed)?;
        if self.ty_keys.try_push(key).is_err() {
            let _ = self.ty_kinds.pop();
            return Err(TypeSynthesisError::AllocFailed);
        }
        Ok(ComptimeType(id))
    }

    /// Interns a primitive type (`u32`, `f32`, `bool`, `str`, ...).
    pub fn prim(&mut self, prim: PrimType) -> Result<ComptimeType, TypeSynthesisError>
    using alloc: Alloc<'_>
    {
        self.push_type(TypeExprKind::Primitive(prim), prim.type_key())
    }

    /// Interns a named type by canonical path (`"crate::User"`, `"bstd::text::String"`, ...).
    pub fn named(
        &mut self,
        key: TypeKey,
        name: &str,
    ) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
        let span = self.intern_str(name)?;
        self.push_type(TypeExprKind::Named { key, name: span }, key)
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
        let args_start =
            u32::try_from(self.generic_args.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        let args_len = u32::try_from(args.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
        self.generic_args.try_extend_from_slice(args)?;
        let ctor_span = self.intern_str(ctor_name)?;
        let key = TypeKey::of_generic(ctor_key, &arg_keys[..args.len()]);
        self.push_type(
            TypeExprKind::GenericApp { ctor_key, ctor_name: ctor_span, args_start, args_len },
            key,
        )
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
        validate_field_list(fields)?;
        // Validate every field handle before mutating arena columns so failed registrations
        // leave zero orphaned entries.
        for (i, f) in fields.iter().enumerate() {
            if self.key_of(f.ty).is_none() {
                return Err(TypeSynthesisError::UnknownTypeHandle { field_index: i, handle: f.ty });
            }
        }
        let saved_fields = self.fields.len();
        let saved_text = self.text.len();
        let saved_kinds = self.ty_kinds.len();
        let saved_keys = self.ty_keys.len();

        let commit = (|| -> Result<ComptimeType, TypeSynthesisError> {
            with alloc = alloc {
                let ty = self.named(key, name)?;
                let name_span = self.intern_str(name)?;
                let fields_start =
                    u32::try_from(self.fields.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                let fields_len =
                    u32::try_from(fields.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                for (i, f) in fields.iter().enumerate() {
                    let ty_key = self
                        .key_of(f.ty)
                        .ok_or(TypeSynthesisError::UnknownTypeHandle {
                            field_index: i,
                            handle: f.ty,
                        })?;
                    let f_name = self.intern_str(f.name)?;
                    self.fields
                        .try_push(SynthesizedField {
                            name: f_name,
                            ty: f.ty,
                            ty_key,
                            vis: f.vis,
                        })
                        .map_err(|_| TypeSynthesisError::AllocFailed)?;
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
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                Ok(ty)
            }
        })();
        if commit.is_err() {
            self.fields.truncate(saved_fields);
            self.text.truncate(saved_text);
            self.ty_kinds.truncate(saved_kinds);
            self.ty_keys.truncate(saved_keys);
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
        self.struct_from_with_key_hint(comptime_fn_key, arg_types, desc, None)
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
            arg_keys.try_push(k).map_err(|_| TypeSynthesisError::AllocFailed)?;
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
            field_keys.try_push(k).map_err(|_| TypeSynthesisError::AllocFailed)?;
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
        for (i, f) in desc.fields.iter().enumerate() {
            if self.check_value_embedding_cycle(
                f.ty,
                cycle_target,
                synth_key,
                self_key_hint.is_none(),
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
        let saved_keys = self.ty_keys.len();

        let commit = (|| -> Result<ComptimeType, TypeSynthesisError> {
            with alloc = alloc {
                let fields_start =
                    u32::try_from(self.fields.len()).map_err(|_| TypeSynthesisError::AllocFailed)?;
                let fields_len = u32::try_from(desc.fields.len())
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                for (f, &ty_key) in desc.fields.iter().zip(field_keys.as_slice().iter()) {
                    let name_span = self.intern_str(f.name)?;
                    self.fields
                        .try_push(SynthesizedField {
                            name: name_span,
                            ty: f.ty,
                            ty_key,
                            vis: f.vis,
                        })
                        .map_err(|_| TypeSynthesisError::AllocFailed)?;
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
                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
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
                self.ty_kinds.truncate(saved_kinds);
                self.ty_keys.truncate(saved_keys);
                Err(err)
            }
        }
    }

    /// Iterative by-value reachability check for recursive self-embedding cycles.
    ///
    /// Indirection (`RefOf`, `SliceOf`, `VecOf`) provides heap/pointer indirection and breaks
    /// infinite-size cycles; value containers (`OptionOf`, `ArrayOf` with `len > 0`, `GenericApp`,
    /// nested `Synthesized`, and registered reflected `Named` structs) propagate value containment.
    fn check_value_embedding_cycle(
        &self,
        root: ComptimeType,
        target_a: SynthesizedStructKey,
        target_b: SynthesizedStructKey,
        forbid_any_pending: bool,
    ) -> Result<bool, TypeSynthesisError> using alloc: Alloc<'_> {
        let mut stack = LinearGuard::new(
            CapVec::<(ComptimeType, usize)>::new(),
            move |v: CapVec<(ComptimeType, usize)>| with alloc = alloc { v.free() },
        );
        stack.try_push((root, 0)).map_err(|_| TypeSynthesisError::AllocFailed)?;
        let mut visits = 0usize;

        while let Some((cur, depth)) = stack.pop() {
            visits += 1;
            if depth >= MAX_CYCLE_DEPTH || visits > MAX_CYCLE_VISITS {
                return Err(TypeSynthesisError::DepthLimitExceeded { max_depth: MAX_CYCLE_DEPTH });
            }
            let Some(kind) = self.kind_of(cur) else {
                continue;
            };
            match kind {
                TypeExprKind::Primitive(_)
                | TypeExprKind::RefOf { .. }
                | TypeExprKind::SliceOf(_)
                | TypeExprKind::VecOf(_) => {}
                TypeExprKind::Named { key, .. } => {
                    if let Some(src) = self.source_structs.as_slice().iter().find(|s| s.key == key)
                    {
                        let lo = src.fields_start as usize;
                        let hi = lo.saturating_add(src.fields_len as usize);
                        if let Some(fields) = self.fields.as_slice().get(lo..hi) {
                            for f in fields {
                                stack
                                    .try_push((f.ty, depth + 1))
                                    .map_err(|_| TypeSynthesisError::AllocFailed)?;
                            }
                        }
                    }
                }
                TypeExprKind::PendingSelf(k) => {
                    if forbid_any_pending || k == target_a || k == target_b {
                        return Ok(true);
                    }
                }
                TypeExprKind::Synthesized(k) => {
                    if k == target_a || k == target_b {
                        return Ok(true);
                    }
                    if let Some(entry) = self.get_synthesized(k) {
                        for f in self.synthesized_fields(entry) {
                            stack
                                .try_push((f.ty, depth + 1))
                                .map_err(|_| TypeSynthesisError::AllocFailed)?;
                        }
                    }
                }
                TypeExprKind::OptionOf(inner) => {
                    stack
                        .try_push((inner, depth + 1))
                        .map_err(|_| TypeSynthesisError::AllocFailed)?;
                }
                TypeExprKind::ArrayOf { elem, len } => {
                    if len > 0 {
                        stack
                            .try_push((elem, depth + 1))
                            .map_err(|_| TypeSynthesisError::AllocFailed)?;
                    }
                }
                TypeExprKind::GenericApp { args_start, args_len, .. } => {
                    for &arg in self.generic_args_of(args_start, args_len) {
                        stack
                            .try_push((arg, depth + 1))
                            .map_err(|_| TypeSynthesisError::AllocFailed)?;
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
        self.format_type_name_bounded(ty, out, 0)
    }

    fn format_type_name_bounded(
        &self,
        ty: ComptimeType,
        out: &mut CapVec<u8>,
        depth: usize,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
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
                self.format_type_name_bounded(inner, out, depth + 1)?;
                out.try_extend_from_slice(b">")
            }
            TypeExprKind::SliceOf(inner) => {
                out.try_extend_from_slice(b"[")?;
                self.format_type_name_bounded(inner, out, depth + 1)?;
                out.try_extend_from_slice(b"]")
            }
            TypeExprKind::VecOf(inner) => {
                out.try_extend_from_slice(b"Vec<")?;
                self.format_type_name_bounded(inner, out, depth + 1)?;
                out.try_extend_from_slice(b">")
            }
            TypeExprKind::RefOf { mutable, inner } => {
                out.try_extend_from_slice(if mutable { b"&mut " } else { b"&" })?;
                self.format_type_name_bounded(inner, out, depth + 1)
            }
            TypeExprKind::ArrayOf { elem, len } => {
                out.try_extend_from_slice(b"[")?;
                self.format_type_name_bounded(elem, out, depth + 1)?;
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
                    self.format_type_name_bounded(arg, out, depth + 1)?;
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
    fn drop_with(self, alloc: Alloc<'_>) {
        self.ty_kinds.drop_with(alloc);
        self.ty_keys.drop_with(alloc);
        self.generic_args.drop_with(alloc);
        self.fields.drop_with(alloc);
        self.synth_arg_keys.drop_with(alloc);
        self.source_structs.drop_with(alloc);
        self.synthesized.drop_with(alloc);
        self.text.drop_with(alloc);
    }
}

/// Validates every field identifier and rejects duplicate field names in declaration order
/// (normalizing raw `r#` prefixes so `foo` and `r#foo` collide).
fn validate_field_list(fields: &[FieldDesc<'_>]) -> Result<(), TypeSynthesisError> {
    for (i, f) in fields.iter().enumerate() {
        if let Err(reason) = validate_ident(f.name) {
            return Err(TypeSynthesisError::InvalidFieldName {
                field_index: i,
                name: TextHead::of(f.name),
                reason,
            });
        }
        let norm = strip_raw_ident(f.name);
        for (prev_idx, prev) in fields[..i].iter().enumerate() {
            if strip_raw_ident(prev.name) == norm {
                return Err(TypeSynthesisError::DuplicateField {
                    name: TextHead::of(f.name),
                    first_index: prev_idx,
                    duplicate_index: i,
                });
            }
        }
    }
    Ok(())
}

/// Appends decimal ASCII digits of `n` to `out` without `core::fmt`.
fn push_u64_decimal(mut n: u64, out: &mut CapVec<u8>) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
{
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    if n == 0 {
        return out.try_extend_from_slice(b"0");
    }
    while n > 0 {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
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
        out.try_push(HEX[(b >> 4) as usize]).map_err(|r| r.why)?;
        out.try_push(HEX[(b & 0x0f) as usize]).map_err(|r| r.why)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Canonical built-in comptime struct constructors: Partial(T), Diff(T), SoaColumns(T)
// ---------------------------------------------------------------------------

/// Canonical comptime function key for `Partial(T)`.
pub fn partial_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Partial")
}

/// Canonical comptime function key for `Diff(T)`.
pub fn diff_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::Diff")
}

/// Canonical comptime function key for `SoaColumns(T)`.
pub fn soa_columns_fn_key() -> TypeKey {
    TypeKey::of_named("blaze::comptime::SoaColumns")
}

/// Evaluates `Partial(T)`: constructs a struct with every field of `T` wrapped in `Option<F>`,
/// preserving field names and visibility.
pub fn synthesize_partial(
    arena: &mut ComptimeTypeArena,
    target: ComptimeType,
) -> Result<ComptimeType, TypeSynthesisError> using alloc: Alloc<'_> {
    synthesize_mapped_fields(arena, partial_fn_key(), target, StructRepr::Rust, |a, ty, al| {
        with alloc = al { a.option_of(ty) }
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

/// Generic helper evaluating a `comptime fn(T: Type) -> Type` that maps each field type of `T`
/// via `map_field_ty` into a new struct via `Type::struct_from`.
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
        CapVec::<(TextSpan, ComptimeType, FieldVis)>::new(),
        move |v: CapVec<(TextSpan, ComptimeType, FieldVis)>| with alloc = alloc { v.free() },
    );
    {
        let Some(fields) = arena.fields_of(target) else {
            return Err(TypeSynthesisError::NotAStruct { ty: target });
        };
        for f in fields {
            src_fields
                .try_push((f.name, f.ty, f.vis))
                .map_err(|_| TypeSynthesisError::AllocFailed)?;
        }
    }

    let mut mapped_tys = LinearGuard::new(
        CapVec::<ComptimeType>::new(),
        move |v: CapVec<ComptimeType>| with alloc = alloc { v.free() },
    );
    for &(_, fty, _) in src_fields.as_slice() {
        let new_ty = map_field_ty(arena, fty, alloc)?;
        mapped_tys.try_push(new_ty).map_err(|_| TypeSynthesisError::AllocFailed)?;
    }

    // Copy field names into a temporary contiguous byte buffer so `FieldDesc` borrows cleanly
    // while `arena.struct_from` mutably borrows `arena`.
    let mut name_bytes = LinearGuard::new(
        CapVec::<u8>::new(),
        move |v: CapVec<u8>| with alloc = alloc { v.free() },
    );
    let mut name_ranges = LinearGuard::new(
        CapVec::<(usize, usize)>::new(),
        move |v: CapVec<(usize, usize)>| with alloc = alloc { v.free() },
    );
    for &(span, _, _) in src_fields.as_slice() {
        let name = arena.str_at(span);
        let lo = name_bytes.len();
        name_bytes.try_extend_from_slice(name.as_bytes())?;
        let hi = name_bytes.len();
        name_ranges.try_push((lo, hi)).map_err(|_| TypeSynthesisError::AllocFailed)?;
    }

    let mut descs = LinearGuard::new(
        CapVec::<FieldDesc<'_>>::new(),
        move |v: CapVec<FieldDesc<'_>>| with alloc = alloc { v.free() },
    );
    for (i, &(_, _, vis)) in src_fields.as_slice().iter().enumerate() {
        let (lo, hi) = name_ranges.as_slice()[i];
        let name = core::str::from_utf8(&name_bytes.as_slice()[lo..hi]).unwrap_or("");
        let ty = mapped_tys.as_slice()[i];
        descs.try_push(FieldDesc { name, ty, vis }).map_err(|_| TypeSynthesisError::AllocFailed)?;
    }

    arena.struct_from(
        comptime_fn_key,
        &[target],
        StructDesc { fields: descs.as_slice(), repr },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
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

            let entry = arena.get_synthesized_by_ty(patch_1).expect("synthesized Partial(User)");
            let fields = arena.synthesized_fields(entry);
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
}
