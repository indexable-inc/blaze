//! Comptime-friendly, self-describing state schema descriptors (`SchemaDesc`, `FieldDesc`,
//! `TypeDesc`, `EnumDesc`, `FieldId`, `PrimTy`) and the [`StateSchema`] trait.
//!
//! All schema hashes are deterministic BLAKE3 digests under
//! [`blaze_format_core::SCHEMA_DOMAIN`] (`"blaze v2 schema 1"`), using the exact same
//! length-framed part encoding at both compile time (`blaze_format_core::schema_of`) and
//! runtime (`blaze_ids::Hasher::part`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::ops::ControlFlow;

use blaze_data::{Cursor, Int, Kind, Map, Shape, Value};
use blaze_format_core::{Part, SCHEMA_DOMAIN, SchemaHash, schema_of};
use blaze_ids::Hasher;
use blaze_own::cap::{Box as CapBox, String as CapString, Vec as CapVec};
use blaze_own::{
    Alloc, AllocFailure, DropWith, Erased, FixedString, FixedVec, LinearGuard,
    String as OwnString, Vec as OwnVec, replace_linear,
};

use crate::{StateError, push_scratch, scratch};
use crate::diff::MAX_SCHEMA_WALK;

/// Domain used to derive stable [`FieldId`]s from field names when no explicit `@id(N)` is given
/// (single source of truth in `blaze_format_core::FIELD_ID_DOMAIN`).
pub use blaze_format_core::FIELD_ID_DOMAIN;

/// Stable per-field identity: derived deterministically from explicit `@id(N)` or
/// `BLAKE3(FIELD_ID_DOMAIN, field_name)[..4]`, never from struct memory layout offset.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FieldId(pub u32);

impl FieldId {
    /// Construct from an explicit numeric field id.
    #[inline]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Deterministically derive a [`FieldId`] from `name` at compile time using BLAKE3.
    #[inline]
    pub const fn const_from_name(name: &str) -> Self {
        let [a, b, c, d, ..] = schema_of(&[Part::Str(FIELD_ID_DOMAIN), Part::Str(name)]).0.0;
        Self(u32::from_le_bytes([a, b, c, d]))
    }

    /// Deterministically derive a [`FieldId`] from `name` (identical to [`Self::const_from_name`]).
    #[inline]
    pub fn from_name(name: &str) -> Self {
        Self::const_from_name(name)
    }
}

/// Scalar / primitive types supported in state schemas.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PrimTy {
    Bool,
    Char,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    F32,
    F64,
    Str,
    Bytes,
}

impl PrimTy {
    /// Canonical lowercase Rust spelling of this primitive type.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            PrimTy::Bool => "bool",
            PrimTy::Char => "char",
            PrimTy::U8 => "u8",
            PrimTy::U16 => "u16",
            PrimTy::U32 => "u32",
            PrimTy::U64 => "u64",
            PrimTy::U128 => "u128",
            PrimTy::Usize => "usize",
            PrimTy::I8 => "i8",
            PrimTy::I16 => "i16",
            PrimTy::I32 => "i32",
            PrimTy::I64 => "i64",
            PrimTy::I128 => "i128",
            PrimTy::Isize => "isize",
            PrimTy::F32 => "f32",
            PrimTy::F64 => "f64",
            PrimTy::Str => "str",
            PrimTy::Bytes => "bytes",
        }
    }

    /// Deterministic compile-time [`SchemaHash`] for this primitive type.
    #[inline]
    pub const fn type_hash(self) -> SchemaHash {
        schema_of(&[Part::Str("prim"), Part::Str(self.name())])
    }
}

impl fmt::Display for PrimTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A recursive edge owns its storage, including while malformed schemas are being
/// dismantled. Only drop takes the child out of the slot.
pub struct NestedType<A: Allocator> {
    child: Option<CapBox<TypeDesc<A>>>,
    alloc: A,
}

impl<A: Allocator> NestedType<A> {
    pub fn new(ty: TypeDesc<A>, alloc: A) -> Result<Self, StateError> {
        let erased = Erased::new(&alloc);
        let child = with alloc = erased.handle() { CapBox::try_new(ty) }
            .map_err(|r| StateError::Alloc(r.why))?;
        Ok(Self { child: Some(child), alloc })
    }

    pub fn get(&self) -> Result<&TypeDesc<A>, StateError> {
        self.child.as_deref().ok_or_else(|| StateError::invalid_phase("released schema edge"))
    }
}

impl<A: Allocator> Drop for NestedType<A> {
    fn drop(&mut self) {
        if let Some(ty) = self.child.as_deref_mut() {
            ty.clear_iteratively();
        }
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.child, None).drop_with(erased.handle());
    }
}

impl<A: Allocator> fmt::Debug for NestedType<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.get().map_err(|_| fmt::Error)?, f)
    }
}

/// Ordered, allocator-bound component definitions for an ECS world.
pub struct ComponentSchemas<A: Allocator> {
    entries: CapVec<SchemaDesc<A>>,
    alloc: A,
}

impl<A: Allocator> ComponentSchemas<A> {
    pub fn new(entries: impl IntoIterator<Item = SchemaDesc<A>>, alloc: A) -> Result<Self, StateError> {
        let mut result = Self { entries: CapVec::new(), alloc };
        let erased = Erased::new(&result.alloc);
        for entry in entries {
            push_scratch(erased.handle(), &mut result.entries, entry)?;
        }
        Ok(result)
    }

    pub fn as_slice(&self) -> &[SchemaDesc<A>] {
        self.entries.as_slice()
    }
}

impl<A: Allocator> Drop for ComponentSchemas<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.entries, CapVec::new()).drop_with(erased.handle());
    }
}

/// Recursive structural type descriptor for a field in a [`SchemaDesc`].
pub enum TypeDesc<A: Allocator> {
    Prim(PrimTy),
    Option(NestedType<A>),
    List(NestedType<A>),
    Map { key: PrimTy, value: NestedType<A> },
    Struct(SchemaDesc<A>),
    Enum(EnumDesc<A>),
    /// Opaque ECS world table schema (list of reflected component schemas).
    EcsWorld { components: ComponentSchemas<A> },
}

impl<A: Allocator> TypeDesc<A> {
    // Every non-leaf owns storage. Borrow its allocator for the traversal stack,
    // keeping equality and diagnostics available even when A cannot be cloned.
    fn walk_allocator(&self) -> ControlFlow<PrimTy, &A> {
        match self {
            Self::Prim(p) => ControlFlow::Break(*p),
            Self::Option(b) | Self::List(b) | Self::Map { value: b, .. } => ControlFlow::Continue(&b.alloc),
            Self::Struct(s) => ControlFlow::Continue(&s.alloc),
            Self::Enum(e) => ControlFlow::Continue(&e.alloc),
            Self::EcsWorld { components } => ControlFlow::Continue(&components.alloc),
        }
    }
}

impl<A: Allocator + Clone> TypeDesc<A> {
    // Build one level at a time. Only take references into a destination vector
    // after all its entries are in place, so the queued slots never move.
    fn clone_fields(fields: &[FieldDesc<A>], owner: &A) -> CapVec<FieldDesc<A>> {
        let erased = Erased::new(owner);
        let storage = erased.handle();
        let mut out = scratch(storage);
        for field in fields {
            with alloc = storage { out.push(field.clone_with_type(Self::Prim(PrimTy::Bool))) };
        }
        LinearGuard::dismiss(out)
    }

    fn clone_schema(s: &SchemaDesc<A>) -> SchemaDesc<A> {
        let alloc = s.alloc.clone();
        let erased = Erased::new(&alloc);
        let storage = erased.handle();
        let name = with alloc = storage { CapString::from_str(s.name.as_str()) };
        let name = LinearGuard::new(name, move |s| s.drop_with(storage));
        let fields = Self::clone_fields(s.fields.as_slice(), &alloc);
        SchemaDesc { name: LinearGuard::dismiss(name), version: s.version, fields, hash: s.hash, alloc }
    }

    fn clone_level<'s, 'd>(&'s self, dst: &'d mut Self, slots: &mut CloneSlots<'s, 'd, A>)
    using alloc: Alloc<'_> {
        let slot = |b: &NestedType<A>| {
            let owner = b.alloc.clone();
            let erased = Erased::new(&owner);
            let child = match &b.child {
                Some(_) => Some(with alloc = erased.handle() { CapBox::new(Self::Prim(PrimTy::Bool)) }),
                None => None,
            };
            NestedType { child, alloc: owner }
        };
        match self {
            Self::Prim(p) => *dst = Self::Prim(*p),
            Self::Option(b) => {
                *dst = Self::Option(slot(b));
                if let Self::Option(target) = dst {
                    if let (Some(src), Some(dst)) = (b.child.as_deref(), target.child.as_deref_mut()) {
                        slots.push((src, dst));
                    }
                }
            }
            Self::List(b) => {
                *dst = Self::List(slot(b));
                if let Self::List(target) = dst {
                    if let (Some(src), Some(dst)) = (b.child.as_deref(), target.child.as_deref_mut()) {
                        slots.push((src, dst));
                    }
                }
            }
            Self::Map { key, value } => {
                *dst = Self::Map { key: *key, value: slot(value) };
                if let Self::Map { value: target, .. } = dst {
                    if let (Some(src), Some(dst)) = (value.child.as_deref(), target.child.as_deref_mut()) {
                        slots.push((src, dst));
                    }
                }
            }
            Self::Struct(s) => {
                *dst = Self::Struct(Self::clone_schema(s));
                if let Self::Struct(target) = dst {
                    queue_fields(s.fields.as_slice(), target.fields.as_mut_slice(), slots);
                }
            }
            Self::Enum(e) => {
                let owner = e.alloc.clone();
                let erased = Erased::new(&owner);
                let storage = erased.handle();
                let mut variants = scratch(storage);
                for v in e.variants.as_slice() {
                    let variant_owner = v.alloc.clone();
                    let fields = Self::clone_fields(v.fields.as_slice(), &variant_owner);
                    let variant = v.clone_with_fields(fields, variant_owner);
                    with alloc = storage { variants.push(variant) };
                }
                let name = with alloc = storage { CapString::from_str(e.name.as_str()) };
                *dst = Self::Enum(EnumDesc {
                    name,
                    variants: LinearGuard::dismiss(variants),
                    alloc: owner,
                });
                if let Self::Enum(target) = dst {
                    for (x, y) in e.variants.as_slice().iter().zip(target.variants.as_mut_slice()) {
                        queue_fields(x.fields.as_slice(), y.fields.as_mut_slice(), slots);
                    }
                }
            }
            Self::EcsWorld { components } => {
                let owner = components.alloc.clone();
                let erased = Erased::new(&owner);
                let storage = erased.handle();
                let mut copied = scratch(storage);
                for c in components.as_slice() {
                    with alloc = storage { copied.push(Self::clone_schema(c)) };
                }
                let entries = LinearGuard::dismiss(copied);
                *dst = Self::EcsWorld { components: ComponentSchemas { entries, alloc: owner } };
                if let Self::EcsWorld { components: target } = dst {
                    for (x, y) in components.as_slice().iter().zip(target.entries.as_mut_slice()) {
                        queue_fields(x.fields.as_slice(), y.fields.as_mut_slice(), slots);
                    }
                }
            }
        }
    }
}

type CloneSlots<'s, 'd, A> = CapVec<(&'s TypeDesc<A>, &'d mut TypeDesc<A>)>;

fn queue_fields<'s, 'd, A: Allocator>(
    source: &'s [FieldDesc<A>],
    target: &'d mut [FieldDesc<A>],
    slots: &mut CloneSlots<'s, 'd, A>,
) using alloc: Alloc<'_> {
    for (a, b) in source.iter().zip(target) {
        slots.push((&a.ty, &mut b.ty));
    }
}

impl<A: Allocator + Clone> Clone for TypeDesc<A> {
    fn clone(&self) -> Self {
        let alloc = match self.walk_allocator() {
            ControlFlow::Break(p) => return Self::Prim(p),
            ControlFlow::Continue(alloc) => alloc,
        };
        let mut out = Self::Prim(PrimTy::Bool);
        let erased = Erased::new(alloc);
        let storage = erased.handle();
        with alloc = storage {
            let mut slots = scratch(storage);
            slots.push((self, &mut out));
            while let Some((src, dst)) = slots.pop() {
                src.clone_level(dst, &mut slots);
            }
        }
        out
    }
}

type TypePairs<'a, A> = CapVec<(&'a TypeDesc<A>, &'a TypeDesc<A>, usize)>;

fn compare_fields<'a, A: Allocator>(
    a: &'a [FieldDesc<A>],
    b: &'a [FieldDesc<A>],
    depth: usize,
    pairs: &mut TypePairs<'a, A>,
) -> bool using alloc: Alloc<'_> {
    if a.len() != b.len() {
        return false;
    }
    for (x, y) in a.iter().zip(b) {
        // A depth-only probe need not traverse default values.
        if !core::ptr::eq(x, y)
            && (x.id != y.id || x.name.as_str() != y.name.as_str()
                || x.default != y.default || x.renamed_from.as_deref() != y.renamed_from.as_deref())
        {
            return false;
        }
        pairs.push((&x.ty, &y.ty, depth));
    }
    true
}

fn compare_schema<'a, A: Allocator>(
    a: &'a SchemaDesc<A>,
    b: &'a SchemaDesc<A>,
    depth: usize,
    pairs: &mut TypePairs<'a, A>,
) -> bool using alloc: Alloc<'_> {
    a.name.as_str() == b.name.as_str() && a.version == b.version && a.hash == b.hash
        && compare_fields(a.fields.as_slice(), b.fields.as_slice(), depth, pairs)
}

impl<A: Allocator> TypeDesc<A> {
    fn equal_within(&self, other: &Self, limit: usize) -> bool {
        let alloc = match self.walk_allocator() {
            ControlFlow::Break(p) => return matches!(other, Self::Prim(q) if p == *q),
            ControlFlow::Continue(alloc) => alloc,
        };
        let erased = Erased::new(alloc);
        let storage = erased.handle();
        with alloc = storage {
            let mut pairs = scratch(storage);
            pairs.push((self, other, 0usize));
            while let Some((left, right, depth)) = pairs.pop() {
                if depth >= limit {
                    return false;
                }
                let next = depth + 1;
                let same = match (left, right) {
                    (Self::Prim(a), Self::Prim(b)) => a == b,
                    (Self::Option(a), Self::Option(b)) | (Self::List(a), Self::List(b)) => {
                        let (Ok(a), Ok(b)) = (a.get(), b.get()) else { return false };
                        pairs.push((a, b, next));
                        true
                    }
                    (Self::Map { key: ka, value: a }, Self::Map { key: kb, value: b }) => {
                        let (Ok(a), Ok(b)) = (a.get(), b.get()) else { return false };
                        pairs.push((a, b, next));
                        ka == kb
                    }
                    (Self::Struct(a), Self::Struct(b)) => compare_schema(a, b, next, &mut pairs),
                    (Self::Enum(a), Self::Enum(b)) => {
                        if a.name.as_str() != b.name.as_str() || a.variants.len() != b.variants.len() {
                            return false;
                        }
                        for (x, y) in a.variants.as_slice().iter().zip(b.variants.as_slice()) {
                            if x.name.as_str() != y.name.as_str() || x.discriminant != y.discriminant
                                || !compare_fields(x.fields.as_slice(), y.fields.as_slice(), next, &mut pairs)
                            {
                                return false;
                            }
                        }
                        true
                    }
                    (Self::EcsWorld { components: a }, Self::EcsWorld { components: b }) => {
                        let (a, b) = (a.as_slice(), b.as_slice());
                        if a.len() != b.len() {
                            return false;
                        }
                        for (x, y) in a.iter().zip(b) {
                            if !compare_schema(x, y, next, &mut pairs) {
                                return false;
                            }
                        }
                        true
                    }
                    (Self::Prim(_) | Self::Option(_) | Self::List(_) | Self::Map { .. }
                    | Self::Struct(_) | Self::Enum(_) | Self::EcsWorld { .. }, _) => false,
                };
                if !same {
                    return false;
                }
            }
            true
        }
    }
}

impl<A: Allocator> PartialEq for TypeDesc<A> {
    fn eq(&self, other: &Self) -> bool {
        self.equal_within(other, usize::MAX)
    }
}

impl<A: Allocator> Eq for TypeDesc<A> {}

impl<A: Allocator> fmt::Debug for TypeDesc<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Debug builders recurse through fields. Prove the entire remaining depth first.
        if !self.equal_within(self, 32) {
            return f.write_str("TypeDesc(…)");
        }
        match self {
            TypeDesc::Prim(p) => f.debug_tuple("Prim").field(p).finish(),
            TypeDesc::Option(inner) => f.debug_tuple("Option").field(inner).finish(),
            TypeDesc::List(inner) => f.debug_tuple("List").field(inner).finish(),
            TypeDesc::Map { key, value } => {
                f.debug_struct("Map").field("key", key).field("value", value).finish()
            }
            TypeDesc::Struct(s) => f.debug_tuple("Struct").field(s).finish(),
            TypeDesc::Enum(e) => f.debug_tuple("Enum").field(e).finish(),
            TypeDesc::EcsWorld { components } => {
                f.debug_struct("EcsWorld").field("components", &components.as_slice()).finish()
            }
        }
    }
}

/// One field inside a [`SchemaDesc`] or [`EnumVariantDesc`].
pub struct FieldDesc<A: Allocator> {
    pub id: FieldId,
    pub(crate) name: CapString,
    alloc: A,
    pub ty: TypeDesc<A>,
    /// Explicit default value for additive auto-migration (`None` = required field).
    pub default: Option<Value<A>>,
    /// Optional explicit rename hint (`renamed_from = "old_name"`) enabling auto-migration.
    pub(crate) renamed_from: Option<CapString>,
}

impl<A: Allocator> FieldDesc<A> {
    pub fn new(
        id: FieldId,
        name: &str,
        ty: TypeDesc<A>,
        default: Option<Value<A>>,
        renamed_from: Option<&str>,
        alloc: A,
    ) -> Result<Self, StateError> {
        validate_identifier(name)?;
        if let Some(old) = renamed_from {
            validate_identifier(old)?;
        }
        let erased = Erased::new(&alloc);
        let storage = erased.handle();
        let name = with alloc = storage { CapString::try_from_str(name) }?;
        let name = LinearGuard::new(name, move |s| s.drop_with(storage));
        let renamed_from = match renamed_from {
            Some(old) => Some(with alloc = storage { CapString::try_from_str(old) }?),
            None => None,
        };
        Ok(Self { id, name: LinearGuard::dismiss(name), ty, default, renamed_from, alloc })
    }

    pub fn name(&self) -> &str {
        self.name.as_str()
    }

    pub fn renamed_from(&self) -> Option<&str> {
        self.renamed_from.as_deref()
    }
}

impl<A: Allocator> Drop for FieldDesc<A> {
    fn drop(&mut self) {
        self.ty.clear_iteratively();
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.name, CapString::new()).drop_with(erased.handle());
        replace_linear(&mut self.renamed_from, None).drop_with(erased.handle());
    }
}

impl<A: Allocator + Clone> FieldDesc<A> {
    fn clone_with_type(&self, ty: TypeDesc<A>) -> Self {
        let default = self.default.clone();
        let owner = self.alloc.clone();
        let erased = Erased::new(&owner);
        let storage = erased.handle();
        let name = with alloc = storage { CapString::from_str(self.name.as_str()) };
        let name = LinearGuard::new(name, move |s| s.drop_with(storage));
        let renamed_from = match self.renamed_from() {
            Some(old) => Some(with alloc = storage { CapString::from_str(old) }),
            None => None,
        };
        Self { id: self.id, name: LinearGuard::dismiss(name), ty, default, renamed_from, alloc: owner }
    }
}

impl<A: Allocator + Clone> Clone for FieldDesc<A> {
    fn clone(&self) -> Self {
        self.clone_with_type(self.ty.clone())
    }
}

impl<A: Allocator> PartialEq for FieldDesc<A> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
            && self.name.as_str() == other.name.as_str()
            && self.ty == other.ty
            && self.default == other.default
            && self.renamed_from.as_deref() == other.renamed_from.as_deref()
    }
}

impl<A: Allocator> Eq for FieldDesc<A> {}

impl<A: Allocator> fmt::Debug for FieldDesc<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FieldDesc")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("ty", &self.ty)
            .field("default", &self.default)
            .field("renamed_from", &self.renamed_from)
            .finish()
    }
}

/// One variant inside an [`EnumDesc`].
pub struct EnumVariantDesc<A: Allocator> {
    pub(crate) name: CapString,
    alloc: A,
    pub discriminant: i64,
    /// Struct-like variant fields (empty for unit variants).
    pub(crate) fields: CapVec<FieldDesc<A>>,
}

impl<A: Allocator> EnumVariantDesc<A> {
    pub fn name(&self) -> &str {
        self.name.as_str()
    }

    pub fn fields(&self) -> &[FieldDesc<A>] {
        self.fields.as_slice()
    }

    pub fn new(
        name: &str,
        discriminant: i64,
        fields: impl IntoIterator<Item = FieldDesc<A>>,
        alloc: A,
    ) -> Result<Self, StateError> {
        validate_identifier(name)?;
        let mut result = Self {
            name: CapString::new(), discriminant, fields: CapVec::new(), alloc,
        };
        let erased = Erased::new(&result.alloc);
        let storage = erased.handle();
        with alloc = storage { result.name.try_push_str(name) }?;
        for item in fields {
            push_scratch(storage, &mut result.fields, item)?;
        }
        Ok(result)
    }
}

impl<A: Allocator> Drop for EnumVariantDesc<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.name, CapString::new()).drop_with(erased.handle());
        replace_linear(&mut self.fields, CapVec::new()).drop_with(erased.handle());
    }
}

impl<A: Allocator + Clone> EnumVariantDesc<A> {
    fn clone_with_fields(&self, fields: CapVec<FieldDesc<A>>, owner: A) -> Self {
        let erased = Erased::new(&owner);
        let storage = erased.handle();
        let fields = LinearGuard::new(fields, move |v| v.drop_with(storage));
        let name = with alloc = storage { CapString::from_str(self.name.as_str()) };
        Self { name, discriminant: self.discriminant, fields: LinearGuard::dismiss(fields), alloc: owner }
    }
}

impl<A: Allocator + Clone> Clone for EnumVariantDesc<A> {
    fn clone(&self) -> Self {
        let owner = self.alloc.clone();
        let erased = Erased::new(&owner);
        let fields = with alloc = erased.handle() { self.fields.clone_in() };
        self.clone_with_fields(fields, owner)
    }
}

impl<A: Allocator> PartialEq for EnumVariantDesc<A> {
    fn eq(&self, other: &Self) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.discriminant == other.discriminant
            && self.fields.as_slice() == other.fields.as_slice()
    }
}

impl<A: Allocator> Eq for EnumVariantDesc<A> {}

impl<A: Allocator> fmt::Debug for EnumVariantDesc<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EnumVariantDesc")
            .field("name", &self.name)
            .field("discriminant", &self.discriminant)
            .field("fields", &self.fields)
            .finish()
    }
}

/// Enum descriptor inside a [`TypeDesc::Enum`].
pub struct EnumDesc<A: Allocator> {
    pub(crate) name: CapString,
    alloc: A,
    pub(crate) variants: CapVec<EnumVariantDesc<A>>,
}

impl<A: Allocator> EnumDesc<A> {
    pub fn name(&self) -> &str {
        self.name.as_str()
    }

    pub fn variants(&self) -> &[EnumVariantDesc<A>] {
        self.variants.as_slice()
    }

    pub fn new(
        name: &str,
        variants: impl IntoIterator<Item = EnumVariantDesc<A>>,
        alloc: A,
    ) -> Result<Self, StateError> {
        validate_identifier(name)?;
        let mut result = Self {
            name: CapString::new(), variants: CapVec::new(), alloc,
        };
        let erased = Erased::new(&result.alloc);
        let storage = erased.handle();
        with alloc = storage { result.name.try_push_str(name) }?;
        for item in variants {
            push_scratch(storage, &mut result.variants, item)?;
        }
        Ok(result)
    }
}

impl<A: Allocator> Drop for EnumDesc<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.name, CapString::new()).drop_with(erased.handle());
        replace_linear(&mut self.variants, CapVec::new()).drop_with(erased.handle());
    }
}

impl<A: Allocator + Clone> Clone for EnumDesc<A> {
    fn clone(&self) -> Self {
        let owner = self.alloc.clone();
        let erased = Erased::new(&owner);
        let storage = erased.handle();
        let name = with alloc = storage { CapString::from_str(self.name.as_str()) };
        let name = LinearGuard::new(name, move |s| s.drop_with(storage));
        let variants = with alloc = storage { self.variants.clone_in() };
        Self { name: LinearGuard::dismiss(name), variants, alloc: owner }
    }
}

impl<A: Allocator> PartialEq for EnumDesc<A> {
    fn eq(&self, other: &Self) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.variants.as_slice() == other.variants.as_slice()
    }
}

impl<A: Allocator> Eq for EnumDesc<A> {}

impl<A: Allocator> fmt::Debug for EnumDesc<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EnumDesc")
            .field("name", &self.name)
            .field("variants", &self.variants)
            .finish()
    }
}

/// Complete, canonical, self-describing schema of a state root.
pub struct SchemaDesc<A: Allocator> {
    pub(crate) name: CapString,
    alloc: A,
    pub version: u32,
    pub(crate) fields: CapVec<FieldDesc<A>>,
    /// Deterministic BLAKE3 digest under [`blaze_format_core::SCHEMA_DOMAIN`].
    pub hash: SchemaHash,
}

impl<A: Allocator> SchemaDesc<A> {
    pub fn name(&self) -> &str {
        self.name.as_str()
    }

    pub fn fields(&self) -> &[FieldDesc<A>] {
        self.fields.as_slice()
    }
}

impl<A: Allocator> Drop for SchemaDesc<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.name, CapString::new()).drop_with(erased.handle());
        replace_linear(&mut self.fields, CapVec::new()).drop_with(erased.handle());
    }
}

impl<A: Allocator + Clone> Clone for SchemaDesc<A> {
    fn clone(&self) -> Self {
        let owner = self.alloc.clone();
        let erased = Erased::new(&owner);
        let storage = erased.handle();
        let name = with alloc = storage { CapString::from_str(self.name.as_str()) };
        let name = LinearGuard::new(name, move |s| s.drop_with(storage));
        let fields = with alloc = storage { self.fields.clone_in() };
        Self { name: LinearGuard::dismiss(name), version: self.version, hash: self.hash, fields, alloc: owner }
    }
}

impl<A: Allocator> PartialEq for SchemaDesc<A> {
    fn eq(&self, other: &Self) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.version == other.version
            && self.hash == other.hash
            && self.fields.as_slice() == other.fields.as_slice()
    }
}

impl<A: Allocator> Eq for SchemaDesc<A> {}

impl<A: Allocator> fmt::Debug for SchemaDesc<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SchemaDesc")
            .field("name", &self.name)
            .field("version", &self.version)
            .field("fields", &self.fields)
            .field("hash", &self.hash)
            .finish()
    }
}

// Rejected descriptors may be much deeper than the accepted schema limit. Reverse
// child links in place so error cleanup needs neither an allocation nor recursive
// drop glue. Keep TypeDesc movable by value for callers destructuring public variants.
impl<A: Allocator> TypeDesc<A> {
    fn last_child_for_cleanup(&mut self) -> Option<&mut Self> {
        match self {
            Self::Prim(_) => None,
            Self::Option(inner) | Self::List(inner) | Self::Map { value: inner, .. } => {
                inner.child.as_deref_mut()
            }
            Self::Struct(schema) => schema.fields.last_mut().map(|field| &mut field.ty),
            Self::Enum(desc) => {
                while desc.variants.as_slice().last().is_some_and(|v| v.fields.is_empty()) {
                    drop(desc.variants.pop());
                }
                Some(&mut desc.variants.last_mut()?.fields.last_mut()?.ty)
            }
            Self::EcsWorld { components } => {
                while components.as_slice().last().is_some_and(|c| c.fields.is_empty()) {
                    drop(components.entries.pop());
                }
                Some(&mut components.entries.last_mut()?.fields.last_mut()?.ty)
            }
        }
    }

    pub(crate) fn clear_iteratively(&mut self) {
        let mut parent = Self::Prim(PrimTy::Bool);
        loop {
            if let Some(child) = self.last_child_for_cleanup() {
                if child.last_child_for_cleanup().is_some() {
                    core::mem::swap(child, &mut parent);
                    core::mem::swap(self, &mut parent);
                    continue;
                }
            } else if let Some(slot) = parent.last_child_for_cleanup() {
                core::mem::swap(slot, self);
                core::mem::swap(self, &mut parent);
            } else {
                return;
            }
            match self {
                Self::Option(_) | Self::List(_) | Self::Map { .. } => {
                    *self = Self::Prim(PrimTy::Bool);
                }
                Self::Struct(schema) => drop(schema.fields.pop()),
                Self::Enum(desc) => {
                    if let Some(v) = desc.variants.last_mut() {
                        drop(v.fields.pop());
                    }
                }
                Self::EcsWorld { components } => {
                    if let Some(c) = components.entries.last_mut() {
                        drop(c.fields.pop());
                    }
                }
                Self::Prim(_) => return,
            }
        }
    }
}

impl<A: Allocator + Copy> SchemaDesc<A> {
    pub(crate) fn clear_iteratively(&mut self) {
        for field in self.fields.as_mut_slice() {
            field.ty.clear_iteratively();
        }
    }

    /// Construct a [`SchemaDesc`] and compute its canonical BLAKE3 [`SchemaHash`] iteratively
    /// under [`blaze_format_core::SCHEMA_DOMAIN`].
    pub fn new(
        name: &str,
        version: u32,
        fields: impl IntoIterator<Item = FieldDesc<A>>,
        alloc: A,
    ) -> Result<Self, StateError> {
        let erased = Erased::new(alloc);
        let storage = erased.handle();
        let mut out = scratch(storage);
        for field in fields {
            if out.len() >= MAX_SCHEMA_WALK {
                return Err(StateError::WalkLimitExceeded { limit: MAX_SCHEMA_WALK });
            }
            push_scratch(storage, &mut out, field)?;
        }
        let hash = compute_struct_schema_hash(name, version, out.as_slice(), alloc)?;
        let name = with alloc = storage { CapString::try_from_str(name) }?;
        Ok(Self { name, version, fields: LinearGuard::dismiss(out), hash, alloc })
    }

    pub(crate) fn verify_hash(&self, alloc: A) -> Result<(), StateError> {
        self.verify_hash_with_limit(alloc, MAX_SCHEMA_WALK)
    }

    pub(crate) fn verify_hash_with_limit(&self, alloc: A, limit: usize) -> Result<(), StateError> {
        let wanted = hash_struct_with_limit(
            self.name.as_str(), self.version, self.fields.as_slice(), alloc, limit.min(MAX_SCHEMA_WALK),
        )?;
        if self.hash != wanted {
            return Err(StateError::SchemaMismatch { found: self.hash, wanted });
        }
        Ok(())
    }

    /// Recompute this schema's deterministic [`SchemaHash`] from its fields and types.
    pub fn recompute_hash(&self, alloc: A) -> Result<SchemaHash, StateError> {
        compute_struct_schema_hash(
            self.name.as_str(),
            self.version,
            self.fields.as_slice(),
            alloc,
        )
    }

    /// Convert this [`SchemaDesc`] into a structured [`blaze_data::Value`] (iterative, bounded
    /// by [`MAX_SCHEMA_WALK`]) suitable for `blaze-tab` rendering or LLM migration prompts.
    pub fn to_value(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut steps = 0usize;
        schema_to_value_bounded(self, &mut steps, alloc)
    }

    /// Construct a [`SchemaDesc`] directly from reflected comptime field descriptors
    /// (e.g. yielded by `for const f in bstd::reflect::fields_of::<T>()`), eliminating manual
    /// field assembly while producing the exact same deterministic [`SchemaHash`].
    pub fn from_reflected_fields(
        name: &str,
        version: u32,
        fields: &[ReflectedSchemaField<A>],
        alloc: A,
    ) -> Result<Self, StateError>
    where
        A: Clone,
    {
        if fields.len() > MAX_SCHEMA_WALK {
            return Err(StateError::WalkLimitExceeded { limit: MAX_SCHEMA_WALK });
        }
        let mut steps = 0;
        let erased = Erased::new(alloc);
        let storage = erased.handle();
        let mut out = scratch(storage);
        with alloc = storage { out.try_reserve_exact(fields.len().min(64)) }?;
        for rf in fields {
            tick_walk(&mut steps)?;
            compute_type_hash(&rf.ty, &mut steps, alloc)?;
            let field = FieldDesc::new(
                rf.id.unwrap_or_else(|| FieldId::from_name(rf.name)),
                rf.name,
                rf.ty.clone(),
                rf.default.as_ref().map(|v| v.copy_in(alloc)),
                rf.renamed_from,
                alloc,
            )?;
            push_scratch(storage, &mut out, field)?;
        }
        let hash = compute_struct_schema_hash(name, version, out.as_slice(), alloc)?;
        let name = with alloc = storage { CapString::try_from_str(name) }?;
        Ok(Self { name, version, fields: LinearGuard::dismiss(out), hash, alloc })
    }
}

/// One reflected field input to [`SchemaDesc::from_reflected_fields`], bridging Blaze's
/// `for const f in fields_of::<T>()` comptime reflection directly to [`SchemaDesc`].
pub struct ReflectedSchemaField<A: Allocator> {
    pub name: &'static str,
    pub id: Option<FieldId>,
    pub ty: TypeDesc<A>,
    pub default: Option<Value<A>>,
    pub renamed_from: Option<&'static str>,
}

// Apply this to descriptor names and rename hints only. Text values are length-framed.
fn validate_identifier(name: &str) -> Result<(), StateError> {
    if name.contains('\0') {
        return Err(StateError::migration_failed(name, "NUL in schema identifier"));
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn schema_identifiers_exclude_nul_but_text_defaults_preserve_it() {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let invalid = "名\0suffix";
    assert!(matches!(
        compute_struct_schema_hash(invalid, 1, &[], alloc),
        Err(StateError::MigrationFailed { .. })
    ));
    assert!(matches!(
        EnumDesc::new(invalid, [], alloc),
        Err(StateError::MigrationFailed { .. })
    ));
    assert!(matches!(
        EnumVariantDesc::new(invalid, 0, [], alloc),
        Err(StateError::MigrationFailed { .. })
    ));
    for (name, old) in [(invalid, None), ("name", Some(invalid))] {
        assert!(matches!(
            FieldDesc::new(FieldId(1), name, TypeDesc::Prim(PrimTy::Str), None, old, alloc),
            Err(StateError::MigrationFailed { .. })
        ));
    }
    let field = FieldDesc::new(
        FieldId(1), "名", TypeDesc::Prim(PrimTy::Str),
        Some(Value::Text(OwnString::from_str_in(invalid, alloc))), None, alloc,
    ).expect("length-framed text default");
    assert!(matches!(&field.default, Some(Value::Text(text)) if text.as_str() == invalid));
}

// Migration resolves names as dotted paths with list and map selectors. Check both
// name and identity in scratch storage without changing declaration order in the hash.
fn validate_scope<'a, A: Allocator, K: Copy + Ord>(
    entries: impl ExactSizeIterator<Item = (&'a str, K)>,
    remaining: usize,
    alloc: A,
) -> Result<(), StateError> {
    if entries.len() > remaining {
        return Err(StateError::WalkLimitExceeded { limit: MAX_SCHEMA_WALK });
    }
    let erased = Erased::new(alloc);
    let storage = erased.handle();
    let mut keys = scratch(storage);
    with alloc = storage { keys.try_reserve_exact(entries.len().min(64)) }?;
    for (name, id) in entries {
        if name.is_empty() || name.contains('.') || matches!(name, "*" | "?") || name.ends_with("[*]") {
            return Err(StateError::migration_failed(name, "ambiguous schema path segment"));
        }
        push_scratch(storage, &mut keys, (name, id))?;
    }
    keys.sort_unstable_by_key(|key| key.0);
    for (a, b) in keys.iter().zip(keys.iter().skip(1)) {
        if a.0 == b.0 {
            return Err(StateError::migration_failed(a.0, "duplicate schema name"));
        }
    }
    keys.sort_unstable_by_key(|key| key.1);
    for (a, b) in keys.iter().zip(keys.iter().skip(1)) {
        if a.1 == b.1 {
            return Err(StateError::migration_failed(a.0, "duplicate field ID or discriminant"));
        }
    }
    Ok(())
}

/// Compute the canonical [`SchemaHash`] of a struct schema iteratively (zero recursion on deep
/// nesting, bounded by [`MAX_SCHEMA_WALK`]).
pub fn compute_struct_schema_hash<A: Allocator + Copy>(
    name: &str,
    version: u32,
    fields: &[FieldDesc<A>],
    alloc: A,
) -> Result<SchemaHash, StateError> {
    hash_struct_with_limit(name, version, fields, alloc, MAX_SCHEMA_WALK)
}

fn hash_struct_with_limit<A: Allocator + Copy>(
    name: &str,
    version: u32,
    fields: &[FieldDesc<A>],
    alloc: A,
    limit: usize,
) -> Result<SchemaHash, StateError> {
    validate_identifier(name)?;
    if fields.len() > limit {
        return Err(StateError::WalkLimitExceeded { limit });
    }
    validate_scope(fields.iter().map(|field| (field.name.as_str(), field.id)), limit, alloc)?;
    let mut hasher = Hasher::new(SCHEMA_DOMAIN);
    hasher.part(b"state_struct");
    hasher.part(name.as_bytes());
    hasher.part(&u64::from(version).to_le_bytes());

    let mut steps = MAX_SCHEMA_WALK - limit;
    for field in fields {
        let Ok(()) = tick_walk(&mut steps) else {
            return Err(StateError::WalkLimitExceeded { limit });
        };
        let ty_hash = compute_type_hash(&field.ty, &mut steps, alloc).map_err(|err| {
            if matches!(err, StateError::WalkLimitExceeded { limit: MAX_SCHEMA_WALK }) {
                StateError::WalkLimitExceeded { limit }
            } else {
                err
            }
        })?;
        hasher.part(field.name.as_bytes());
        hasher.part(&u64::from(field.id.0).to_le_bytes());
        hasher.part(&ty_hash.0.0);
    }

    Ok(SchemaHash(hasher.finish()))
}

enum HashTask<'a, A: Allocator> {
    Enter(&'a TypeDesc<A>),
    FinishOption,
    FinishList,
    FinishMap { key: PrimTy },
    EnterStruct(&'a SchemaDesc<A>),
    FinishStruct { schema: &'a SchemaDesc<A>, next: usize, hasher: Hasher },
    FinishStructField { name: &'a str, id: FieldId },
    FinishEnum { name: &'a str, variants: &'a [EnumVariantDesc<A>], v_idx: usize, f_idx: usize, hasher: Hasher },
    FinishEnumField { name: &'a str, id: FieldId },
    FinishEcsWorld { components: &'a [SchemaDesc<A>], next: usize, hasher: Hasher },
}

/// Iteratively compute the canonical [`SchemaHash`] of any [`TypeDesc`] under [`SCHEMA_DOMAIN`].
pub fn compute_type_hash<A: Allocator + Copy>(
    ty: &TypeDesc<A>,
    steps: &mut usize,
    alloc: A,
) -> Result<SchemaHash, StateError> {
    // Validated descriptors are later cloned, compared and dropped by ordinary traits.
    // Charge each open container once, independently of the total work budget.
    const MAX_DEPTH: usize = 64;
    let mut depth = 0usize;
    let erased = Erased::new(alloc);
    let storage = erased.handle();
    let mut stack = scratch(storage);
    let mut results = scratch(storage);
    push_scratch(storage, &mut stack, HashTask::Enter(ty))?;

    while let Some(task) = stack.pop() {
        tick_walk(steps)?;
        if matches!(
            &task,
            HashTask::Enter(TypeDesc::Option(_) | TypeDesc::List(_) | TypeDesc::Map { .. }
                | TypeDesc::Enum(_) | TypeDesc::EcsWorld { .. })
                | HashTask::EnterStruct(_)
        ) {
            if depth >= MAX_DEPTH {
                return Err(StateError::WalkLimitExceeded { limit: MAX_DEPTH });
            }
            depth += 1;
        }
        match task {
            HashTask::Enter(node) => match node {
                TypeDesc::Prim(p) => {
                    push_scratch(storage, &mut results, p.type_hash())?;
                }
                TypeDesc::Option(inner) => {
                    push_scratch(storage, &mut stack, HashTask::FinishOption)?;
                    push_scratch(storage, &mut stack, HashTask::Enter(inner.get()?))?;
                }
                TypeDesc::List(inner) => {
                    push_scratch(storage, &mut stack, HashTask::FinishList)?;
                    push_scratch(storage, &mut stack, HashTask::Enter(inner.get()?))?;
                }
                TypeDesc::Map { key, value } => {
                    push_scratch(storage, &mut stack, HashTask::FinishMap { key: *key })?;
                    push_scratch(storage, &mut stack, HashTask::Enter(value.get()?))?;
                }
                TypeDesc::Struct(s) => {
                    push_scratch(storage, &mut stack, HashTask::EnterStruct(s))?;
                }
                TypeDesc::Enum(e) => {
                    validate_scope(
                        e.variants.as_slice().iter().map(|v| (v.name.as_str(), v.discriminant)),
                        MAX_SCHEMA_WALK - *steps,
                        alloc,
                    )?;
                    let mut hasher = Hasher::new(SCHEMA_DOMAIN);
                    hasher.part(b"state_enum");
                    hasher.part(e.name.as_bytes());
                    push_scratch(storage, &mut stack, HashTask::FinishEnum {
                        name: e.name.as_str(),
                        variants: e.variants.as_slice(),
                        v_idx: 0,
                        f_idx: 0,
                        hasher,
                    })?;
                }
                TypeDesc::EcsWorld { components } => {
                    validate_scope(
                        components.as_slice().iter().enumerate().map(|(i, c)| (c.name.as_str(), i)),
                        MAX_SCHEMA_WALK - *steps,
                        alloc,
                    )?;
                    let mut hasher = Hasher::new(SCHEMA_DOMAIN);
                    hasher.part(b"ecs_world");
                    push_scratch(storage, &mut stack, HashTask::FinishEcsWorld {
                        components: components.as_slice(),
                        next: 0,
                        hasher,
                    })?;
                }
            },
            HashTask::FinishOption => {
                depth -= 1;
                let inner = results.pop().ok_or_else(|| StateError::invalid_phase("missing option inner hash"))?;
                let mut h = Hasher::new(SCHEMA_DOMAIN);
                h.part(b"option").part(&inner.0.0);
                push_scratch(storage, &mut results, SchemaHash(h.finish()))?;
            }
            HashTask::FinishList => {
                depth -= 1;
                let inner = results.pop().ok_or_else(|| StateError::invalid_phase("missing list inner hash"))?;
                let mut h = Hasher::new(SCHEMA_DOMAIN);
                h.part(b"list").part(&inner.0.0);
                push_scratch(storage, &mut results, SchemaHash(h.finish()))?;
            }
            HashTask::FinishMap { key } => {
                depth -= 1;
                let val = results.pop().ok_or_else(|| StateError::invalid_phase("missing map value hash"))?;
                let mut h = Hasher::new(SCHEMA_DOMAIN);
                h.part(b"map").part(&key.type_hash().0.0).part(&val.0.0);
                push_scratch(storage, &mut results, SchemaHash(h.finish()))?;
            }
            HashTask::EnterStruct(schema) => {
                validate_scope(
                    schema.fields.as_slice().iter().map(|field| (field.name.as_str(), field.id)),
                    MAX_SCHEMA_WALK - *steps,
                    alloc,
                )?;
                let mut hasher = Hasher::new(SCHEMA_DOMAIN);
                hasher.part(b"state_struct");
                hasher.part(schema.name.as_bytes());
                hasher.part(&u64::from(schema.version).to_le_bytes());
                push_scratch(storage, &mut stack, HashTask::FinishStruct { schema, next: 0, hasher })?;
            }
            HashTask::FinishStruct { schema, next, hasher } => {
                if let Some(field) = schema.fields.get(next) {
                    push_scratch(storage, &mut stack, HashTask::FinishStruct {
                        schema,
                        next: next + 1,
                        hasher,
                    })?;
                    push_scratch(storage, &mut stack, HashTask::FinishStructField {
                        name: field.name.as_str(),
                        id: field.id,
                    })?;
                    push_scratch(storage, &mut stack, HashTask::Enter(&field.ty))?;
                } else {
                    depth -= 1;
                    let wanted = SchemaHash(hasher.finish());
                    if schema.hash != wanted {
                        return Err(StateError::SchemaMismatch { found: schema.hash, wanted });
                    }
                    if let Some(HashTask::FinishEcsWorld { hasher, .. }) = stack.last_mut() {
                        hasher.part(&wanted.0.0);
                    } else {
                        push_scratch(storage, &mut results, wanted)?;
                    }
                }
            }
            HashTask::FinishStructField { name, id } => {
                let fhash = results.pop().ok_or_else(|| StateError::invalid_phase("missing field hash"))?;
                let Some(HashTask::FinishStruct { hasher, .. }) = stack.last_mut() else {
                    return Err(StateError::invalid_phase("missing parent struct hasher"));
                };
                hasher.part(name.as_bytes());
                hasher.part(&u64::from(id.0).to_le_bytes());
                hasher.part(&fhash.0.0);
            }
            HashTask::FinishEnum { name, variants, v_idx, f_idx, mut hasher } => {
                if let Some(variant) = variants.get(v_idx) {
                    if f_idx == 0 {
                        validate_scope(
                            variant.fields.as_slice().iter().map(|f| (f.name.as_str(), f.id)),
                            MAX_SCHEMA_WALK - *steps,
                            alloc,
                        )?;
                        hasher.part(b"variant");
                        hasher.part(variant.name.as_bytes());
                        hasher.part(&variant.discriminant.to_le_bytes());
                    }
                    if let Some(field) = variant.fields.get(f_idx) {
                        push_scratch(storage, &mut stack, HashTask::FinishEnum {
                            name,
                            variants,
                            v_idx,
                            f_idx: f_idx + 1,
                            hasher,
                        })?;
                        push_scratch(storage, &mut stack, HashTask::FinishEnumField {
                            name: field.name.as_str(),
                            id: field.id,
                        })?;
                        push_scratch(storage, &mut stack, HashTask::Enter(&field.ty))?;
                    } else {
                        push_scratch(storage, &mut stack, HashTask::FinishEnum {
                            name,
                            variants,
                            v_idx: v_idx + 1,
                            f_idx: 0,
                            hasher,
                        })?;
                    }
                } else {
                    depth -= 1;
                    push_scratch(storage, &mut results, SchemaHash(hasher.finish()))?;
                }
            }
            HashTask::FinishEnumField { name, id } => {
                let fhash = results.pop().ok_or_else(|| StateError::invalid_phase("missing enum field hash"))?;
                let Some(HashTask::FinishEnum { hasher, .. }) = stack.last_mut() else {
                    return Err(StateError::invalid_phase("missing parent enum hasher"));
                };
                hasher.part(name.as_bytes());
                hasher.part(&u64::from(id.0).to_le_bytes());
                hasher.part(&fhash.0.0);
            }
            HashTask::FinishEcsWorld { components, next, hasher } => {
                if let Some(comp) = components.get(next) {
                    push_scratch(storage, &mut stack, HashTask::FinishEcsWorld {
                        components,
                        next: next + 1,
                        hasher,
                    })?;
                    push_scratch(storage, &mut stack, HashTask::EnterStruct(comp))?;
                } else {
                    depth -= 1;
                    push_scratch(storage, &mut results, SchemaHash(hasher.finish()))?;
                }
            }
        }
    }

    results.pop().ok_or_else(|| StateError::invalid_phase("empty type hash stack"))
}

#[inline]
fn tick_walk(steps: &mut usize) -> Result<(), StateError> {
    if *steps >= MAX_SCHEMA_WALK {
        return Err(StateError::WalkLimitExceeded { limit: MAX_SCHEMA_WALK });
    }
    *steps += 1;
    Ok(())
}

/// Bounded structured rendering of a [`SchemaDesc`] as a [`Value`] (for `blaze-tab` prompts).
fn schema_to_value_bounded<A: Allocator + Copy>(
    schema: &SchemaDesc<A>,
    steps: &mut usize,
    alloc: A,
) -> Result<Value<A>, StateError> {
    tick_walk(steps)?;
    let mut root = Map::new_in(alloc);
    let _ = root.insert(
        OwnString::try_from_str_in("name", alloc)?,
        Value::Text(OwnString::try_from_str_in(schema.name.as_str(), alloc)?),
    );
    let _ = root.insert(
        OwnString::try_from_str_in("version", alloc)?,
        Value::Int(Int::from_u64(u64::from(schema.version))),
    );

    let mut hex_hash = OwnString::new_in(alloc);
    blaze_hex::encode_append(&schema.hash.0.0, &mut hex_hash);
    let _ = root.insert(
        OwnString::try_from_str_in("hash", alloc)?,
        Value::Text(hex_hash),
    );

    if schema.fields.len() > MAX_SCHEMA_WALK - *steps {
        return Err(StateError::WalkLimitExceeded { limit: MAX_SCHEMA_WALK });
    }
    let mut field_list = OwnVec::try_with_capacity_in(schema.fields.len().min(64), alloc)?;
    for f in schema.fields.as_slice() {
        let mut fm = Map::new_in(alloc);
        let _ = fm.insert(
            OwnString::try_from_str_in("id", alloc)?,
            Value::Int(Int::from_u64(u64::from(f.id.0))),
        );
        let _ = fm.insert(
            OwnString::try_from_str_in("name", alloc)?,
            Value::Text(OwnString::try_from_str_in(f.name.as_str(), alloc)?),
        );
        let mut ty_str = OwnString::new_in(alloc);
        format_type_desc_iterative(&f.ty, steps, |part| ty_str.try_push_str(part))?;
        let _ = fm.insert(OwnString::try_from_str_in("type", alloc)?, Value::Text(ty_str));
        if let Some(def) = &f.default {
            let _ = fm.insert(
                OwnString::try_from_str_in("default", alloc)?,
                def.copy_in(alloc),
            );
        }
        if let Some(ren) = &f.renamed_from {
            let _ = fm.insert(
                OwnString::try_from_str_in("renamed_from", alloc)?,
                Value::Text(OwnString::try_from_str_in(ren.as_str(), alloc)?),
            );
        }
        field_list.try_push(Value::Map(fm)).map_err(|r| StateError::Alloc(r.why))?;
    }
    let _ = root.insert(OwnString::try_from_str_in("fields", alloc)?, Value::List(field_list));
    Ok(Value::Map(root))
}

/// Format a type without recursion. Only unary wrappers need a closing delimiter
/// after their child, so one counter suffices regardless of the number of variants.
pub(crate) fn format_type_desc_iterative<A: Allocator + Copy>(
    ty: &TypeDesc<A>,
    steps: &mut usize,
    mut write: impl FnMut(&str) -> Result<(), AllocFailure>,
) -> Result<(), StateError> {
    let mut node = ty;
    let mut closers = 0usize;
    loop {
        tick_walk(steps)?;
        match node {
            TypeDesc::Prim(p) => {
                write(p.name())?;
                break;
            }
            TypeDesc::Option(inner) => {
                write("option<")?;
                node = inner.get()?;
            }
            TypeDesc::List(inner) => {
                write("list<")?;
                node = inner.get()?;
            }
            TypeDesc::Map { key, value } => {
                write("map<")?;
                write(key.name())?;
                write(",")?;
                node = value.get()?;
            }
            TypeDesc::Struct(s) => {
                write("struct:")?;
                write(s.name.as_str())?;
                break;
            }
            TypeDesc::Enum(e) => {
                write("enum:")?;
                write(e.name.as_str())?;
                write("(")?;
                for (idx, v) in e.variants.as_slice().iter().enumerate() {
                    if idx > 0 {
                        tick_walk(steps)?;
                        write("|")?;
                    }
                    tick_walk(steps)?;
                    write(v.name.as_str())?;
                }
                tick_walk(steps)?;
                write(")")?;
                break;
            }
            TypeDesc::EcsWorld { components } => {
                write("ecs_world[")?;
                for (idx, c) in components.as_slice().iter().enumerate() {
                    if idx > 0 {
                        tick_walk(steps)?;
                        write(",")?;
                    }
                    tick_walk(steps)?;
                    write(c.name.as_str())?;
                }
                tick_walk(steps)?;
                write("]")?;
                break;
            }
        }
        closers += 1;
    }
    for _ in 0..closers {
        tick_walk(steps)?;
        write(">")?;
    }
    Ok(())
}

/// Implemented by every explicit hot-reloadable state root.
pub trait StateSchema: Sized + 'static {
    /// Canonical compile-time structural [`SchemaHash`] under [`SCHEMA_DOMAIN`].
    const SCHEMA_HASH: SchemaHash;

    /// Build the full queryable/diffable [`SchemaDesc`] in `alloc`.
    fn schema_desc<A: Allocator + Copy>(alloc: A) -> Result<SchemaDesc<A>, StateError>;

    /// Serialize this state root into a format-neutral [`blaze_data::Value`].
    fn to_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError>;

    /// Strictly decode this state root from a [`blaze_data::Cursor`].
    fn from_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError>;

    /// Domain invariant check executed after every restore and migration before commit.
    fn check_invariants(&self) -> Result<(), StateError> {
        Ok(())
    }
}

/// Compile-time and runtime schema reflection for any field type usable in a state root.
pub trait StateFieldType {
    /// Deterministic compile-time [`SchemaHash`] for this field type.
    const TYPE_HASH: SchemaHash;

    /// Construct the corresponding [`TypeDesc`] in `alloc`.
    fn type_desc<A: Allocator + Copy>(alloc: A) -> Result<TypeDesc<A>, StateError>;
}

/// Value codec bridging Rust field types in a state root with [`blaze_data::Value`].
pub trait StateValueCodec: Sized {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError>;
    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError>;
}

/// Fixed-capacity inline byte buffer for `#![no_std]` state structs representing [`PrimTy::Bytes`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StateBytes<const N: usize> {
    pub bytes: FixedVec<u8, N>,
}

impl<const N: usize> StateBytes<N> {
    /// Empty inline byte buffer.
    #[inline]
    pub const fn new() -> Self {
        Self { bytes: FixedVec::new() }
    }

    /// Construct from a slice, returning an error if `src.len() > N`.
    pub fn try_from_slice(src: &[u8]) -> Result<Self, StateError> {
        let mut bytes = FixedVec::new();
        for &b in src {
            let Ok(_) = bytes.push(b) else {
                return Err(StateError::migration_failed("bytes", "byte slice exceeds fixed capacity"));
            };
        }
        Ok(Self { bytes })
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        self.bytes.as_slice()
    }
}

impl<const N: usize> Default for StateBytes<N> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> StateFieldType for StateBytes<N> {
    const TYPE_HASH: SchemaHash = PrimTy::Bytes.type_hash();

    fn type_desc<A: Allocator + Copy>(_alloc: A) -> Result<TypeDesc<A>, StateError> {
        Ok(TypeDesc::Prim(PrimTy::Bytes))
    }
}

impl<const N: usize> StateValueCodec for StateBytes<N> {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut out = OwnVec::new_in(alloc);
        out.try_extend_from_slice(self.bytes.as_slice())?;
        Ok(Value::Bytes(out))
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        let raw = cursor.bytes()?;
        Self::try_from_slice(raw)
    }
}

trait Primitive {
    const KIND: PrimTy;
}

impl<T: Primitive> StateFieldType for T {
    const TYPE_HASH: SchemaHash = T::KIND.type_hash();

    fn type_desc<A: Allocator + Copy>(_alloc: A) -> Result<TypeDesc<A>, StateError> {
        Ok(TypeDesc::Prim(T::KIND))
    }
}

impl Primitive for bool { const KIND: PrimTy = PrimTy::Bool; }
impl Primitive for char { const KIND: PrimTy = PrimTy::Char; }
impl Primitive for u8 { const KIND: PrimTy = PrimTy::U8; }
impl Primitive for u16 { const KIND: PrimTy = PrimTy::U16; }
impl Primitive for u32 { const KIND: PrimTy = PrimTy::U32; }
impl Primitive for u64 { const KIND: PrimTy = PrimTy::U64; }
impl Primitive for u128 { const KIND: PrimTy = PrimTy::U128; }
impl Primitive for usize { const KIND: PrimTy = PrimTy::Usize; }
impl Primitive for i8 { const KIND: PrimTy = PrimTy::I8; }
impl Primitive for i16 { const KIND: PrimTy = PrimTy::I16; }
impl Primitive for i32 { const KIND: PrimTy = PrimTy::I32; }
impl Primitive for i64 { const KIND: PrimTy = PrimTy::I64; }
impl Primitive for i128 { const KIND: PrimTy = PrimTy::I128; }
impl Primitive for isize { const KIND: PrimTy = PrimTy::Isize; }
impl Primitive for f32 { const KIND: PrimTy = PrimTy::F32; }
impl Primitive for f64 { const KIND: PrimTy = PrimTy::F64; }

impl StateValueCodec for bool {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for u8 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for u16 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for u32 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for u64 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for usize {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for i8 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for i16 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for i32 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for i64 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for f64 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(cursor: &Cursor<'_, '_, A>) -> Result<Self, StateError> {
        Ok(blaze_data::FromValue::from_value(cursor)?)
    }
}

impl StateValueCodec for isize {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        let n = cursor.value().as_int().ok_or_else(|| cursor.expected(Kind::Int))?;
        let Ok(value) = isize::try_from(n.as_i128()) else {
            return Err(StateError::from_shape(&cursor.error(Shape::OutOfRange { ty: "isize" })));
        };
        Ok(value)
    }
}

// Preserve the sign and high payload bits of NaNs, quieting signaling NaNs.
// For finite inputs, widening the candidate checks every discarded bit.
fn exact_f32(value: f64) -> Option<f32> {
    let bits = value.to_bits();
    let [a, b, c, d, e, ..] = bits.to_be_bytes();
    let top = u32::from_be_bytes([a, b, c, d]);
    let sign = top & 0x8000_0000;
    let exponent = (top >> 20) & 0x7ff;
    // The first word contains 20 fraction bits. Binary32 needs three more.
    let high = ((top & 0x000f_ffff) << 3) | u32::from(e >> 5);
    let magnitude = match exponent {
        0x7ff => {
            let quiet = if value.is_nan() { 1 << 22 } else { 0 };
            return Some(f32::from_bits(sign | 0x7f80_0000 | quiet | high));
        }
        // Normal binary32 exponents -126..=127, rebiasing from 1023 to 127.
        897..=1150 => ((exponent - 896) << 23) | high,
        // Subnormals are integer multiples of 2^-149, with no implicit bit.
        874..=896 => ((1u32 << 23) | high).checked_shr(897 - exponent)?,
        0 if value == 0.0 => 0,
        _ => return None,
    };
    let candidate = f32::from_bits(sign | magnitude);
    (f64::from(candidate).to_bits() == bits).then_some(candidate)
}

impl StateValueCodec for f32 {
    fn encode_state_value<A: Allocator + Copy>(&self, _alloc: A) -> Result<Value<A>, StateError> {
        Ok(Value::Float(f64::from(*self)))
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        let f = match cursor.value() {
            Value::Float(x) => *x,
            Value::Null
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Text(_)
            | Value::Bytes(_)
            | Value::List(_)
            | Value::Map(_) => return Err(cursor.expected(Kind::Float).into()),
        };
        exact_f32(f).ok_or_else(|| StateError::from_shape(&cursor.error(Shape::OutOfRange { ty: "f32" })))
    }
}

impl StateValueCodec for char {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(blaze_data::ToValue::to_value(self, alloc))
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        let text = cursor.text()?;
        let mut chars = text.chars();
        match (chars.next(), chars.next()) {
            (Some(c), None) => Ok(c),
            (None, _) | (Some(_), Some(_)) => Err(StateError::from_shape(
                &cursor.invalid("char", &"expected single UTF-8 scalar"),
            )),
        }
    }
}

impl StateValueCodec for u128 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        match u64::try_from(*self) {
            Ok(small) => Ok(Value::Int(Int::from_u64(small))),
            Err(_) => {
                let mut bytes = OwnVec::try_with_capacity_in(16, alloc)?;
                bytes.try_extend_from_slice(&self.to_le_bytes())?;
                Ok(Value::Bytes(bytes))
            }
        }
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        match cursor.value() {
            Value::Int(n) => n
                .as_u64()
                .map(u128::from)
                .ok_or_else(|| StateError::from_shape(&cursor.error(Shape::OutOfRange { ty: "u128" }))),
            Value::Bytes(raw) => {
                let Ok(arr): Result<[u8; 16], _> = raw.as_slice().try_into() else {
                    return Err(StateError::from_shape(
                        &cursor.invalid("u128", &"expected 16-byte LE integer"),
                    ));
                };
                Ok(u128::from_le_bytes(arr))
            }
            Value::Null
            | Value::Bool(_)
            | Value::Float(_)
            | Value::Text(_)
            | Value::List(_)
            | Value::Map(_) => Err(cursor.expected(Kind::Int).into()),
        }
    }
}

impl StateValueCodec for i128 {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        match i64::try_from(*self) {
            Ok(small) => Ok(Value::Int(Int::from_i64(small))),
            Err(_) => {
                let mut bytes = OwnVec::try_with_capacity_in(16, alloc)?;
                bytes.try_extend_from_slice(&self.to_le_bytes())?;
                Ok(Value::Bytes(bytes))
            }
        }
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        match cursor.value() {
            Value::Int(n) => Ok(n.as_i128()),
            Value::Bytes(raw) => {
                let Ok(arr): Result<[u8; 16], _> = raw.as_slice().try_into() else {
                    return Err(StateError::from_shape(
                        &cursor.invalid("i128", &"expected 16-byte LE integer"),
                    ));
                };
                Ok(i128::from_le_bytes(arr))
            }
            Value::Null
            | Value::Bool(_)
            | Value::Float(_)
            | Value::Text(_)
            | Value::List(_)
            | Value::Map(_) => Err(cursor.expected(Kind::Int).into()),
        }
    }
}

impl<const N: usize> StateFieldType for FixedString<N> {
    const TYPE_HASH: SchemaHash = PrimTy::Str.type_hash();

    fn type_desc<A: Allocator + Copy>(_alloc: A) -> Result<TypeDesc<A>, StateError> {
        Ok(TypeDesc::Prim(PrimTy::Str))
    }
}

impl<const N: usize> StateValueCodec for FixedString<N> {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        Ok(Value::Text(OwnString::try_from_str_in(self.as_str(), alloc)?))
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        let s = cursor.text()?;
        let mut out = FixedString::new();
        let Ok(()) = out.try_push_str(s) else {
            return Err(StateError::from_shape(
                &cursor.invalid("FixedString", &"string exceeds fixed capacity"),
            ));
        };
        Ok(out)
    }
}

impl<T: StateFieldType> StateFieldType for Option<T> {
    const TYPE_HASH: SchemaHash = schema_of(&[Part::Str("option"), Part::Schema(T::TYPE_HASH)]);

    fn type_desc<A: Allocator + Copy>(alloc: A) -> Result<TypeDesc<A>, StateError> {
        let inner = T::type_desc(alloc)?;
        let boxed = NestedType::new(inner, alloc)?;
        Ok(TypeDesc::Option(boxed))
    }
}

impl<T: StateValueCodec> StateValueCodec for Option<T> {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        match self {
            Some(v) => {
                let encoded = v.encode_state_value(alloc)?;
                if encoded.is_null() {
                    return Err(StateError::invariant("Some(null) would decode as None"));
                }
                Ok(encoded)
            }
            None => Ok(Value::Null),
        }
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        if cursor.is_null() {
            Ok(None)
        } else {
            T::decode_state_value(cursor).map(Some)
        }
    }
}

impl<T: StateFieldType, const N: usize> StateFieldType for FixedVec<T, N> {
    const TYPE_HASH: SchemaHash = schema_of(&[Part::Str("list"), Part::Schema(T::TYPE_HASH)]);

    fn type_desc<A: Allocator + Copy>(alloc: A) -> Result<TypeDesc<A>, StateError> {
        let inner = T::type_desc(alloc)?;
        let boxed = NestedType::new(inner, alloc)?;
        Ok(TypeDesc::List(boxed))
    }
}

impl<T: StateValueCodec, const N: usize> StateValueCodec for FixedVec<T, N> {
    fn encode_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
        let mut out = OwnVec::try_with_capacity_in(self.len().min(64), alloc)?;
        for item in self.as_slice() {
            let encoded = item.encode_state_value(alloc)?;
            out.try_push(encoded).map_err(|r| StateError::Alloc(r.why))?;
        }
        Ok(Value::List(out))
    }

    fn decode_state_value<A: Allocator + Copy>(
        cursor: &Cursor<'_, '_, A>,
    ) -> Result<Self, StateError> {
        let mut out = FixedVec::new();
        cursor.each(|item_cursor| -> Result<(), StateError> {
            let val = T::decode_state_value(&item_cursor)?;
            let Ok(_) = out.push(val) else {
                return Err(StateError::from_shape(
                    &item_cursor.invalid("FixedVec", &"list exceeds fixed capacity"),
                ));
            };
            Ok(())
        })?;
        Ok(out)
    }
}
