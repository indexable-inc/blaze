//! Live `bstd::data`-backed ECS component reflection (`#![forbid(unsafe_code)]`, `#![no_std]`,
//! zero `<A: Allocator>`, zero `macro_rules!`).

use core::fmt::{self, Write as _};

use blaze_data::{Cursor, FromValue, Kind, Map, Shape, ShapeError, ToValue, Value};
use blaze_own::{Alloc, AllocFailure, FixedString, String as OwnString};

pub use blaze_data::reflect::{FieldDesc, ReflectType, TypeReflect, TypeTag};

#[cfg(blaze)]
pub use super::reflect_extended::{
    FieldsOf, fields_of, reflect_fields, reflect_struct_patch, reflect_struct_schema,
    reflect_struct_to_value,
};

use super::error::EcsError;
use super::guarded::f64_to_f32_no_cast;
use super::id::{ComponentId, Entity};

/// Typed error returned by live ECS reflection, inspection, and patching operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReflectError {
    /// Caller-provided allocator refused an allocation.
    Alloc(AllocFailure),
    /// Underlying ECS world error (table/row/archetype/lifecycle).
    Ecs(EcsError),
    /// Reflected value did not match the target component's expected shape or numeric range.
    Shape(Shape),
    /// Component was registered without reflection metadata.
    NotReflected(ComponentId),
    /// Target entity is null, out of bounds, or has a stale generation.
    EntityNotFound(Entity),
    /// No registered component matches the requested name.
    ComponentNotFound,
    /// Entity does not currently possess the target component.
    MissingComponent(ComponentId),
    /// Input bytes failed strict RFC 8259 JSON parsing.
    InvalidJson(blaze_json::Error),
    /// Floating-point value was NaN or infinite and cannot be represented in JSON or checked f32.
    NotFinite,
}

impl From<AllocFailure> for ReflectError {
    #[inline]
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl From<EcsError> for ReflectError {
    #[inline]
    fn from(err: EcsError) -> Self {
        match err {
            EcsError::DeadEntity(e) => Self::EntityNotFound(e),
            EcsError::MissingComponent(cid) => Self::MissingComponent(cid),
            EcsError::Alloc(a) => Self::Alloc(a),
            EcsError::ComponentAlreadyRegistered(_)
            | EcsError::UnknownComponent(_)
            | EcsError::ComponentTypeMismatch { .. }
            | EcsError::AliasedComponentAccess(_)
            | EcsError::ConflictingAccess { .. }
            | EcsError::HierarchyCycle { .. }
            | EcsError::InvalidWildcardUse
            | EcsError::DuplicateEntityName
            | EcsError::InvalidTable(_)
            | EcsError::RowOutOfBounds { .. }
            | EcsError::EntityCapacityExceeded
            | EcsError::ComponentCapacityExceeded
            | EcsError::SystemAccessConflict { .. }
            | EcsError::TraversalBoundExceeded { .. }
            | EcsError::OneOfViolation { .. }
            | EcsError::OnDeleteTargetPanic { .. }
            | EcsError::SlotNotFound { .. }
            | EcsError::ComponentNotToggleable(_)
            | EcsError::DeferDepthUnderflow
            | EcsError::InvalidSnapshot { .. } => Self::Ecs(err),
        }
    }
}

impl From<ShapeError<Alloc<'_>>> for ReflectError {
    #[inline]
    fn from(err: ShapeError<Alloc<'_>>) -> Self {
        Self::Shape(err.shape)
    }
}

impl From<blaze_json::Error> for ReflectError {
    #[inline]
    fn from(err: blaze_json::Error) -> Self {
        Self::InvalidJson(err)
    }
}

impl fmt::Display for ReflectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Alloc(err) => write!(f, "allocation failed: {err}"),
            Self::Ecs(err) => write!(f, "{err}"),
            Self::Shape(shape) => match shape {
                Shape::Expected { expected, found } => {
                    write!(f, "shape mismatch: expected {expected}, found {found}")
                }
                Shape::Missing => f.write_str("missing required field"),
                Shape::UnknownFields { count } => write!(f, "unknown field(s) ({count})"),
                Shape::UnknownVariant => f.write_str("unknown enum variant"),
                Shape::OutOfRange { ty } => write!(f, "value out of range for {ty}"),
                Shape::NoIndex { len } => write!(f, "index past end of list of length {len}"),
                Shape::Invalid { ty } => write!(f, "invalid value for {ty}"),
            },
            Self::NotReflected(cid) => write!(f, "component {cid:?} is not reflected"),
            Self::EntityNotFound(e) => write!(f, "entity not found: {e}"),
            Self::ComponentNotFound => f.write_str("component not found"),
            Self::MissingComponent(cid) => write!(f, "entity does not have component {cid:?}"),
            Self::InvalidJson(err) => write!(f, "invalid json: {err}"),
            Self::NotFinite => f.write_str("non-finite floating-point value"),
        }
    }
}

impl core::error::Error for ReflectError {}

/// Live runtime reflection interface for ECS components backed by `bstd::data::Value<Alloc<'a>>`.
pub trait ReflectComponent: 'static {
    /// Convert `&self` into a format-neutral [`Value`].
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a>;

    /// Decode `Self` from a [`Cursor`] (accepting JSON integers as floats for floating-point
    /// fields and checking all numeric ranges strictly).
    fn reflect_from_cursor<'a>(
        cursor: &Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, ShapeError<Alloc<'a>>>
    where
        Self: Sized;

    /// Describe this component's type and fields as a [`Value`].
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a>;

    /// Optional static [`TypeReflect`] metadata (field names, offsets, sizes, alignments, and
    /// canonical [`TypeTag`]s) for automatic Flecs Explorer inspection and zero-copy V1 -> V2
    /// schema derivation.
    #[inline]
    fn type_reflect() -> Option<&'static TypeReflect> {
        None
    }

    /// Construct a fresh value from a [`Value`] (used by `POST /api/entity`, component attach, and
    /// snapshot restore).
    fn from_patch_value<'a>(val: &Value<Alloc<'a>>) -> Result<Self, ReflectError>
    using alloc: Alloc<'a>
    where
        Self: Sized,
    {
        let cursor = Cursor::root(val, alloc);
        Self::reflect_from_cursor(&cursor).map_err(ReflectError::from)
    }

    /// Patch `self` in-place from a full or partial [`Value`].
    fn patch_value<'a>(&mut self, patch: &Value<Alloc<'a>>) -> Result<(), ReflectError>
    using alloc: Alloc<'a>
    where
        Self: Sized,
    {
        if let Value::Map(patch_map) = patch {
            let mut current = self.reflect_to_value()?;
            if let Value::Map(ref mut cur_map) = current {
                for (k, v) in patch_map.iter() {
                    let key_owned = OwnString::try_from_str_in(k, alloc)?;
                    let val_copy = v.copy_in(alloc);
                    let _ = cur_map.insert(key_owned, val_copy);
                }
                let updated = Self::from_patch_value(&current)?;
                *self = updated;
                return Ok(());
            }
        }
        let updated = Self::from_patch_value(patch)?;
        *self = updated;
        Ok(())
    }
}

/// Build a `{"kind": "primitive", "type": ty_name}` schema value.
pub(crate) fn primitive_schema<'a>(ty_name: &str) -> Result<Value<Alloc<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    let mut map = Map::new_in(alloc);
    let _ = map.insert(
        OwnString::try_from_str_in("kind", alloc)?,
        Value::Text(OwnString::try_from_str_in("primitive", alloc)?),
    );
    let _ = map.insert(
        OwnString::try_from_str_in("type", alloc)?,
        Value::Text(OwnString::try_from_str_in(ty_name, alloc)?),
    );
    Ok(Value::Map(map))
}

/// Convert a `blaze_data::Int` to `f32` without `as` casts.
fn int_to_f32_no_cast(n: blaze_data::Int) -> Option<f32> {
    let mut buf = FixedString::<64>::new();
    write!(buf, "{n}").ok()?;
    let parsed = buf.as_str().parse::<f32>().ok()?;
    if parsed.is_finite() { Some(parsed) } else { None }
}

/// Convert a `blaze_data::Int` to `f64` without `as` casts.
fn int_to_f64_no_cast(n: blaze_data::Int) -> Option<f64> {
    let mut buf = FixedString::<64>::new();
    write!(buf, "{n}").ok()?;
    let parsed = buf.as_str().parse::<f64>().ok()?;
    if parsed.is_finite() { Some(parsed) } else { None }
}

impl ReflectComponent for bool {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("bool")
    }
}

impl ReflectComponent for i8 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("i8")
    }
}

impl ReflectComponent for i16 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("i16")
    }
}

impl ReflectComponent for i32 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("i32")
    }
}

impl ReflectComponent for i64 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("i64")
    }
}

impl ReflectComponent for u8 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("u8")
    }
}

impl ReflectComponent for u16 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("u16")
    }
}

impl ReflectComponent for u32 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("u32")
    }
}

impl ReflectComponent for u64 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("u64")
    }
}

impl ReflectComponent for usize {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }
    #[inline]
    fn reflect_from_cursor<'a>(cursor: &Cursor<'_, '_, Alloc<'a>>) -> Result<Self, ShapeError<Alloc<'a>>> {
        <Self as FromValue<Alloc<'a>>>::from_value(cursor)
    }
    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("usize")
    }
}

impl ReflectComponent for isize {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }

    #[inline]
    fn reflect_from_cursor<'a>(
        cursor: &Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, ShapeError<Alloc<'a>>> {
        let n = cursor.value().as_int().ok_or_else(|| cursor.expected(Kind::Int))?;
        n.as_i64()
            .and_then(|v| isize::try_from(v).ok())
            .ok_or_else(|| cursor.error(Shape::OutOfRange { ty: "isize" }))
    }

    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("isize")
    }
}

impl ReflectComponent for f32 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }

    #[inline]
    fn reflect_from_cursor<'a>(
        cursor: &Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, ShapeError<Alloc<'a>>> {
        match cursor.value() {
            Value::Float(f) => f64_to_f32_no_cast(*f)
                .ok_or_else(|| cursor.error(Shape::OutOfRange { ty: "f32" })),
            Value::Int(n) => int_to_f32_no_cast(*n)
                .ok_or_else(|| cursor.error(Shape::OutOfRange { ty: "f32" })),
            Value::Null
            | Value::Bool(_)
            | Value::Text(_)
            | Value::Bytes(_)
            | Value::List(_)
            | Value::Map(_) => Err(cursor.expected(Kind::Float)),
        }
    }

    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("f32")
    }
}

impl ReflectComponent for f64 {
    #[inline]
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        Ok(ToValue::to_value(self, alloc))
    }

    #[inline]
    fn reflect_from_cursor<'a>(
        cursor: &Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, ShapeError<Alloc<'a>>> {
        match cursor.value() {
            Value::Float(f) => {
                if f.is_finite() {
                    Ok(*f)
                } else {
                    Err(cursor.error(Shape::OutOfRange { ty: "f64" }))
                }
            }
            Value::Int(n) => int_to_f64_no_cast(*n)
                .ok_or_else(|| cursor.error(Shape::OutOfRange { ty: "f64" })),
            Value::Null
            | Value::Bool(_)
            | Value::Text(_)
            | Value::Bytes(_)
            | Value::List(_)
            | Value::Map(_) => Err(cursor.expected(Kind::Float)),
        }
    }

    #[inline]
    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        primitive_schema("f64")
    }
}

impl<T: ReflectComponent> ReflectComponent for Option<T> {
    fn reflect_to_value<'a>(&self) -> Result<Value<Alloc<'a>>, ReflectError> using alloc: Alloc<'a> {
        match self {
            Some(v) => v.reflect_to_value(),
            None => Ok(Value::Null),
        }
    }

    fn reflect_from_cursor<'a>(
        cursor: &Cursor<'_, '_, Alloc<'a>>,
    ) -> Result<Self, ShapeError<Alloc<'a>>> {
        if cursor.is_null() {
            Ok(None)
        } else {
            T::reflect_from_cursor(cursor).map(Some)
        }
    }

    fn schema<'a>() -> Result<Value<Alloc<'a>>, AllocFailure> using alloc: Alloc<'a> {
        let mut map = Map::new_in(alloc);
        let _ = map.insert(
            OwnString::try_from_str_in("kind", alloc)?,
            Value::Text(OwnString::try_from_str_in("option", alloc)?),
        );
        let _ = map.insert(OwnString::try_from_str_in("inner", alloc)?, T::schema()?);
        Ok(Value::Map(map))
    }
}

/// Build a canonical struct schema:
/// `{"kind": "struct", "name": "<Name>", "fields": [{"name": "x", "type": "f32"}, ...]}`.
pub fn struct_schema<'a>(
    name: &str,
    fields: &[(&str, &str)],
) -> Result<Value<Alloc<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    let mut root = Map::new_in(alloc);
    let _ = root.insert(
        OwnString::try_from_str_in("kind", alloc)?,
        Value::Text(OwnString::try_from_str_in("struct", alloc)?),
    );
    let _ = root.insert(
        OwnString::try_from_str_in("name", alloc)?,
        Value::Text(OwnString::try_from_str_in(name, alloc)?),
    );
    let mut list = blaze_own::Vec::try_with_capacity_in(fields.len(), alloc)?;
    for &(fname, ftype) in fields {
        let mut fobj = Map::new_in(alloc);
        let _ = fobj.insert(
            OwnString::try_from_str_in("name", alloc)?,
            Value::Text(OwnString::try_from_str_in(fname, alloc)?),
        );
        let _ = fobj.insert(
            OwnString::try_from_str_in("type", alloc)?,
            Value::Text(OwnString::try_from_str_in(ftype, alloc)?),
        );
        list.try_push(Value::Map(fobj)).map_err(|r| r.why)?;
    }
    let _ = root.insert(OwnString::try_from_str_in("fields", alloc)?, Value::List(list));
    Ok(Value::Map(root))
}

/// Build a canonical struct schema [`Value`] directly from a deterministic [`TypeReflect`]
/// descriptor.
#[inline]
pub fn struct_schema_from_reflect<'a>(
    reflect: &TypeReflect,
) -> Result<Value<Alloc<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    reflect.to_schema_value(alloc)
}

/// Build a canonical single-field newtype struct schema:
/// `{"kind": "newtype", "name": "<Name>", "type": "<Inner>"}`.
pub fn newtype_schema<'a>(
    name: &str,
    inner_type: &str,
) -> Result<Value<Alloc<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    let mut root = Map::new_in(alloc);
    let _ = root.insert(
        OwnString::try_from_str_in("kind", alloc)?,
        Value::Text(OwnString::try_from_str_in("newtype", alloc)?),
    );
    let _ = root.insert(
        OwnString::try_from_str_in("name", alloc)?,
        Value::Text(OwnString::try_from_str_in(name, alloc)?),
    );
    let _ = root.insert(
        OwnString::try_from_str_in("type", alloc)?,
        Value::Text(OwnString::try_from_str_in(inner_type, alloc)?),
    );
    Ok(Value::Map(root))
}
