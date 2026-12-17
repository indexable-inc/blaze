//! Single home for deterministic compile-time field & type reflection metadata (`TypeTag`,
//! `FieldDesc`, `TypeReflect`, `ReflectType`).
//!
//! Shared across `bstd::reflect`, `bstd::ecs::reflect`, and zero-copy V1 -> V2 schema derivation
//! (`blaze-state`) so field offsets, sizes, alignments, and type tags have one canonical
//! representation (Rule 30).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{AllocFailure, String as OwnString, Vec as OwnVec};

use crate::{Int, Map, Value};

/// Deterministic canonical type tag emitted by Blaze comptime reflection (`inline for f in
/// fields_of::<T>()`) and stored in [`FieldDesc::type_tag`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TypeTag {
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
    Slice = 19,
    Array = 20,
    Tuple = 21,
    Struct = 22,
    Enum = 23,
    Union = 24,
    Record = 25,
    Ref = 26,
    Ptr = 27,
    Fn = 28,
    Never = 29,
    Opaque = 30,
}

/// Const byte-slice equality (zero indexing, `#![no_std]`).
#[inline]
const fn str_eq(a: &str, b: &str) -> bool {
    let mut ab = a.as_bytes();
    let mut bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    while let (Some((&a0, ar)), Some((&b0, br))) = (ab.split_first(), bb.split_first()) {
        if a0 != b0 {
            return false;
        }
        ab = ar;
        bb = br;
    }
    true
}

impl TypeTag {
    /// Canonical lowercase wire string for this type tag (matching `inline for f in fields_of::<T>()`).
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
            Self::Slice => "slice",
            Self::Array => "array",
            Self::Tuple => "tuple",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Union => "union",
            Self::Record => "record",
            Self::Ref => "ref",
            Self::Ptr => "ptr",
            Self::Fn => "fn",
            Self::Never => "never",
            Self::Opaque => "opaque",
        }
    }

    /// Parses a canonical tag string emitted by `inline for f in fields_of::<T>()` into a [`TypeTag`].
    pub const fn from_tag_str(s: &str) -> Self {
        if str_eq(s, "bool") {
            Self::Bool
        } else if str_eq(s, "i8") {
            Self::I8
        } else if str_eq(s, "i16") {
            Self::I16
        } else if str_eq(s, "i32") {
            Self::I32
        } else if str_eq(s, "i64") {
            Self::I64
        } else if str_eq(s, "i128") {
            Self::I128
        } else if str_eq(s, "isize") {
            Self::Isize
        } else if str_eq(s, "u8") {
            Self::U8
        } else if str_eq(s, "u16") {
            Self::U16
        } else if str_eq(s, "u32") {
            Self::U32
        } else if str_eq(s, "u64") {
            Self::U64
        } else if str_eq(s, "u128") {
            Self::U128
        } else if str_eq(s, "usize") {
            Self::Usize
        } else if str_eq(s, "f16") {
            Self::F16
        } else if str_eq(s, "f32") {
            Self::F32
        } else if str_eq(s, "f64") {
            Self::F64
        } else if str_eq(s, "f128") {
            Self::F128
        } else if str_eq(s, "char") {
            Self::Char
        } else if str_eq(s, "str") {
            Self::Str
        } else if str_eq(s, "slice") {
            Self::Slice
        } else if str_eq(s, "array") {
            Self::Array
        } else if str_eq(s, "tuple") {
            Self::Tuple
        } else if str_eq(s, "struct") {
            Self::Struct
        } else if str_eq(s, "enum") {
            Self::Enum
        } else if str_eq(s, "union") {
            Self::Union
        } else if str_eq(s, "record") {
            Self::Record
        } else if str_eq(s, "ref") {
            Self::Ref
        } else if str_eq(s, "ptr") {
            Self::Ptr
        } else if str_eq(s, "fn") {
            Self::Fn
        } else if str_eq(s, "never") {
            Self::Never
        } else {
            Self::Opaque
        }
    }

    /// Returns `true` iff this field is a `bool` (eligible for 1-bit SoA bit-packing).
    #[inline]
    pub const fn is_bool(self) -> bool {
        matches!(self, Self::Bool)
    }

    /// Returns `true` iff this tag names a scalar primitive type.
    #[inline]
    pub const fn is_primitive(self) -> bool {
        matches!(
            self,
            Self::Bool
                | Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
                | Self::I128
                | Self::Isize
                | Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
                | Self::U128
                | Self::Usize
                | Self::F16
                | Self::F32
                | Self::F64
                | Self::F128
                | Self::Char
                | Self::Str
        )
    }
}

/// Deterministic comptime descriptor for one field of a `#[blaze::reflect]` struct, tuple, or
/// structural record, yielded by `inline for f in fields_of::<T>() { ... }`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FieldDesc {
    /// Declared identifier of the field (`"0"`, `"1"`, ... for tuple structs and tuples).
    pub name: &'static str,
    /// Zero-based declaration index of the field.
    pub index: usize,
    /// Byte offset of the field from the start of `T` (identical to `core::mem::offset_of!`).
    pub offset: usize,
    /// Size of the field type in bytes (`core::mem::size_of::<F>()`).
    pub size: usize,
    /// Natural alignment of the field type in bytes (`core::mem::align_of::<F>()`).
    pub align: usize,
    /// Human-readable concrete type spelling of the field (e.g. `"f32"`, `"Vec<u32>"`).
    pub ty_name: &'static str,
    /// Canonical deterministic type tag of the field.
    pub type_tag: TypeTag,
}

impl FieldDesc {
    /// Constructs a [`FieldDesc`] from explicit layout and tag fields.
    #[inline]
    pub const fn new(
        name: &'static str,
        index: usize,
        offset: usize,
        size: usize,
        align: usize,
        ty_name: &'static str,
        type_tag: TypeTag,
    ) -> Self {
        Self { name, index, offset, size, align, ty_name, type_tag }
    }

    /// Constructs a [`FieldDesc`] directly from the raw fields yielded by
    /// `inline for f in fields_of::<T>()`.
    #[inline]
    pub const fn from_raw(
        name: &'static str,
        index: usize,
        offset: usize,
        size: usize,
        align: usize,
        ty_name: &'static str,
        type_tag_str: &'static str,
    ) -> Self {
        Self {
            name,
            index,
            offset,
            size,
            align,
            ty_name,
            type_tag: TypeTag::from_tag_str(type_tag_str),
        }
    }

    /// Constructs a [`FieldDesc`] for a concrete field type `F` using `size_of::<F>()` and
    /// `align_of::<F>()`.
    #[inline]
    pub const fn of<F>(
        name: &'static str,
        index: usize,
        offset: usize,
        ty_name: &'static str,
        type_tag: TypeTag,
    ) -> Self {
        Self {
            name,
            index,
            offset,
            size: core::mem::size_of::<F>(),
            align: core::mem::align_of::<F>(),
            ty_name,
            type_tag,
        }
    }
}

/// Deterministic comptime reflection metadata for a `#[blaze::reflect]` type.
///
/// Consumed directly by `inline for`, `bstd::ecs::reflect` (Flecs Explorer schemas), and
/// zero-copy V1 -> V2 schema derivation (`blaze-state` / `bstd::storage`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeReflect {
    /// Short type name (e.g. `"Transform2D"`).
    pub name: &'static str,
    /// Total byte size of the type (`core::mem::size_of::<T>()`).
    pub size: usize,
    /// Required byte alignment of the type (`core::mem::align_of::<T>()`).
    pub align: usize,
    /// Deterministic 128-bit structural schema hash (from `bstd::reflect::type_schema_hash_u128`
    /// or `0` when uncomputed).
    pub schema_hash: u128,
    /// Reflected fields in declaration order.
    pub fields: &'static [FieldDesc],
}

impl TypeReflect {
    /// Constructs a [`TypeReflect`] for concrete type `T` with its declared `fields`.
    #[inline]
    pub const fn of<T>(
        name: &'static str,
        schema_hash: u128,
        fields: &'static [FieldDesc],
    ) -> Self {
        Self {
            name,
            size: core::mem::size_of::<T>(),
            align: core::mem::align_of::<T>(),
            schema_hash,
            fields,
        }
    }

    /// Number of reflected fields.
    #[inline]
    pub const fn field_count(&self) -> usize {
        self.fields.len()
    }

    /// Looks up a field descriptor by exact name at compile time or runtime.
    pub const fn field_by_name(&self, name: &str) -> Option<FieldDesc> {
        let mut rest = self.fields;
        while let Some((&f, tail)) = rest.split_first() {
            if str_eq(f.name, name) {
                return Some(f);
            }
            rest = tail;
        }
        None
    }

    /// Sum of payload byte sizes across all fields (excluding padding).
    pub const fn total_field_bytes(&self) -> usize {
        let mut total = 0usize;
        let mut rest = self.fields;
        while let Some((&f, tail)) = rest.split_first() {
            total = total.saturating_add(f.size);
            rest = tail;
        }
        total
    }

    /// Encodes this [`TypeReflect`] as a format-neutral [`Value`] schema compatible with
    /// Flecs Explorer (`kind`, `name`, `size`, `align`, `fields: [{name, type, tag, index,
    /// offset, size, align}, ...]`).
    pub fn to_schema_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, AllocFailure> {
        let mut root = Map::new_in(alloc);
        drop(root.try_insert(
            OwnString::try_from_str_in("kind", alloc)?,
            Value::Text(OwnString::try_from_str_in("struct", alloc)?),
        )?);
        drop(root.try_insert(
            OwnString::try_from_str_in("name", alloc)?,
            Value::Text(OwnString::try_from_str_in(self.name, alloc)?),
        )?);
        drop(root.try_insert(
            OwnString::try_from_str_in("size", alloc)?,
            Value::Int(Int::from(blaze_own::blaze_int::Cast::<usize, u64>::widen(self.size))),
        )?);
        drop(root.try_insert(
            OwnString::try_from_str_in("align", alloc)?,
            Value::Int(Int::from(blaze_own::blaze_int::Cast::<usize, u64>::widen(self.align))),
        )?);
        let mut list = OwnVec::try_with_capacity_in(self.fields.len(), alloc)?;
        for &f in self.fields {
            let mut fobj = Map::new_in(alloc);
            drop(fobj.try_insert(
                OwnString::try_from_str_in("name", alloc)?,
                Value::Text(OwnString::try_from_str_in(f.name, alloc)?),
            )?);
            drop(fobj.try_insert(
                OwnString::try_from_str_in("type", alloc)?,
                Value::Text(OwnString::try_from_str_in(f.ty_name, alloc)?),
            )?);
            drop(fobj.try_insert(
                OwnString::try_from_str_in("tag", alloc)?,
                Value::Text(OwnString::try_from_str_in(f.type_tag.as_str(), alloc)?),
            )?);
            drop(fobj.try_insert(
                OwnString::try_from_str_in("index", alloc)?,
                Value::Int(Int::from(blaze_own::blaze_int::Cast::<usize, u64>::widen(f.index))),
            )?);
            drop(fobj.try_insert(
                OwnString::try_from_str_in("offset", alloc)?,
                Value::Int(Int::from(blaze_own::blaze_int::Cast::<usize, u64>::widen(f.offset))),
            )?);
            drop(fobj.try_insert(
                OwnString::try_from_str_in("size", alloc)?,
                Value::Int(Int::from(blaze_own::blaze_int::Cast::<usize, u64>::widen(f.size))),
            )?);
            drop(fobj.try_insert(
                OwnString::try_from_str_in("align", alloc)?,
                Value::Int(Int::from(blaze_own::blaze_int::Cast::<usize, u64>::widen(f.align))),
            )?);
            list.try_push(Value::Map(fobj)).map_err(|r| r.why)?;
        }
        drop(root.try_insert(OwnString::try_from_str_in("fields", alloc)?, Value::List(list))?);
        Ok(Value::Map(root))
    }
}

/// Trait implemented by types exposing static [`TypeReflect`] metadata (derived via
/// `#[blaze::reflect]` + `inline for` without proc macros).
pub trait ReflectType: 'static {
    /// Complete deterministic field & layout descriptor for `Self`.
    const TYPE_REFLECT: TypeReflect;
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{FieldDesc, ReflectType, TypeReflect, TypeTag};

    #[repr(C)]
    struct Particle {
        x: f32,
        y: f32,
        active: bool,
        id: u64,
    }

    impl ReflectType for Particle {
        const TYPE_REFLECT: TypeReflect = TypeReflect::of::<Self>(
            "Particle",
            0xABCD_1234,
            &[
                FieldDesc::of::<f32>("x", 0, core::mem::offset_of!(Self, x), "f32", TypeTag::F32),
                FieldDesc::of::<f32>("y", 1, core::mem::offset_of!(Self, y), "f32", TypeTag::F32),
                FieldDesc::of::<bool>(
                    "active",
                    2,
                    core::mem::offset_of!(Self, active),
                    "bool",
                    TypeTag::Bool,
                ),
                FieldDesc::of::<u64>(
                    "id",
                    3,
                    core::mem::offset_of!(Self, id),
                    "u64",
                    TypeTag::U64,
                ),
            ],
        );
    }

    #[test]
    fn schema_propagates_every_allocation_failure() {
        let events = blaze_own::testing::every_failure(&heap().alloc(), |alloc| {
            Particle::TYPE_REFLECT.to_schema_value(alloc).map(drop)
        })
        .expect("schema allocation failure must reach the caller");
        assert!(events > 0);
    }

    #[test]
    fn type_reflect_offsets_match_offset_of_and_emit_explorer_schema() {
        let h = heap();
        let a = h.alloc();
        let tr = &Particle::TYPE_REFLECT;

        assert_eq!(tr.name, "Particle");
        assert_eq!(tr.size, core::mem::size_of::<Particle>());
        assert_eq!(tr.align, core::mem::align_of::<Particle>());
        assert_eq!(tr.field_count(), 4);
        assert_eq!(tr.total_field_bytes(), 4 + 4 + 1 + 8);

        let fx = tr.field_by_name("x").expect("x");
        let fy = tr.field_by_name("y").expect("y");
        let fa = tr.field_by_name("active").expect("active");
        let fid = tr.field_by_name("id").expect("id");
        assert_eq!(fx.offset, core::mem::offset_of!(Particle, x));
        assert_eq!(fy.offset, core::mem::offset_of!(Particle, y));
        assert_eq!(fa.offset, core::mem::offset_of!(Particle, active));
        assert_eq!(fid.offset, core::mem::offset_of!(Particle, id));
        assert!(fa.type_tag.is_bool());
        assert!(TypeTag::from_tag_str("f32") == TypeTag::F32);
        assert!(TypeTag::from_tag_str("bool") == TypeTag::Bool);
        assert!(TypeTag::from_tag_str("u64") == TypeTag::U64);

        let schema = tr.to_schema_value(a).expect("schema");
        assert_eq!(schema.get("kind").and_then(|v| v.as_str()), Some("struct"));
        assert_eq!(schema.get("name").and_then(|v| v.as_str()), Some("Particle"));
        let fields = schema.get("fields").and_then(|v| v.as_list()).expect("fields");
        assert_eq!(fields.len(), 4);
        assert_eq!(
            fields.get(3).and_then(|f| f.get("offset")).and_then(|v| v.as_int()).and_then(|n| n.as_u64()),
            Some(u64::try_from(core::mem::offset_of!(Particle, id)).unwrap()),
        );
        assert_eq!(
            fields.get(2).and_then(|f| f.get("tag")).and_then(|v| v.as_str()),
            Some("bool"),
        );
    }
}
