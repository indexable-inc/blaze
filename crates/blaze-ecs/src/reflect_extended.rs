//! Zero-proc-macro `inline for` ECS component reflection (`cfg(blaze)` only).
//!
//! Uses Blaze's single `inline for` comptime unrolling keyword (`inline for (name, field) in v`
//! and `inline for f in fields_of::<T>()`) so any `#[blaze::reflect]` struct reflects its fields,
//! offsets, sizes, alignments, type tags, values, patches, and Flecs Explorer schemas with zero
//! proc macros and zero hand-written per-struct boilerplate (Rule 56).

use core::alloc::Allocator;
use core::marker::PhantomData;

use blaze_data::{Int, Map, Value};
use blaze_own::{AllocFailure, String as OwnString, Vec as OwnVec};

use super::reflect::{FieldDesc, ReflectComponent, ReflectError};

/// Zero-sized compile-time field iterable marker for `inline for f in fields_of::<T>()`.
pub struct FieldsOf<T: ?Sized>(PhantomData<fn(T) -> T>);

impl<T: ?Sized> Clone for FieldsOf<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ?Sized> Copy for FieldsOf<T> {}

/// Returns the compile-time field iterable marker consumed by `inline for f in fields_of::<T>()`.
#[inline(always)]
pub const fn fields_of<T: ?Sized>() -> FieldsOf<T> {
    FieldsOf(PhantomData)
}

/// Collects deterministic [`FieldDesc`] metadata (`name`, `index`, `offset`, `size`, `align`,
/// `ty_name`, `type_tag`) for every field of `T` via `inline for f in fields_of::<T>()`.
pub fn reflect_fields_in<T: 'static, A: Allocator + Copy>(
    alloc: A,
) -> Result<OwnVec<FieldDesc, A>, AllocFailure> {
    let mut out = OwnVec::new_in(alloc);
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

/// Serializes any struct `T` whose fields implement [`ReflectComponent`] into a format-neutral
/// [`Value::Map`] via `inline for (name, field) in value` with zero proc macros.
pub fn reflect_struct_to_value<T, A: Allocator + Copy>(
    value: &T,
    alloc: A,
) -> Result<Value<A>, ReflectError>
where
    for<F in fields(T)> F: ReflectComponent,
{
    let mut map = Map::new_in(alloc);
    inline for (name, field) in value {
        let key = OwnString::try_from_str_in(name, alloc)?;
        let encoded = field.reflect_to_value(alloc)?;
        let _ = map.insert(key, encoded);
    }
    Ok(Value::Map(map))
}

/// Patches any struct `T` in place from a full or partial [`Value::Map`] via
/// `inline for (name, field) in dst` with zero proc macros.
pub fn reflect_struct_patch<T, A: Allocator + Copy>(
    dst: &mut T,
    patch: &Value<A>,
    alloc: A,
) -> Result<(), ReflectError>
where
    for<F in fields(T)> F: ReflectComponent,
{
    let Some(patch_map) = patch.as_map() else {
        return Err(ReflectError::Shape(blaze_data::Shape::Expected {
            expected: blaze_data::Kind::Map,
            found: patch.kind(),
        }));
    };
    inline for (name, field) in dst {
        if let Some(sub) = patch_map.get(name) {
            field.patch_value(sub, alloc)?;
        }
    }
    Ok(())
}

/// Builds a canonical Flecs Explorer & zero-copy storage schema [`Value`] directly from
/// `inline for f in fields_of::<T>()` (`name`, `type`, `tag`, `index`, `offset`, `size`, `align`).
pub fn reflect_struct_schema<T: 'static, A: Allocator + Copy>(
    name: &str,
    alloc: A,
) -> Result<Value<A>, AllocFailure> {
    let mut root = Map::new_in(alloc);
    let _ = root.insert(
        OwnString::try_from_str_in("kind", alloc)?,
        Value::Text(OwnString::try_from_str_in("struct", alloc)?),
    );
    let _ = root.insert(
        OwnString::try_from_str_in("name", alloc)?,
        Value::Text(OwnString::try_from_str_in(name, alloc)?),
    );
    let _ = root.insert(
        OwnString::try_from_str_in("size", alloc)?,
        Value::Int(Int::from(u64::try_from(core::mem::size_of::<T>()).unwrap_or(u64::MAX))),
    );
    let _ = root.insert(
        OwnString::try_from_str_in("align", alloc)?,
        Value::Int(Int::from(u64::try_from(core::mem::align_of::<T>()).unwrap_or(u64::MAX))),
    );
    let mut list = OwnVec::new_in(alloc);
    inline for f in fields_of::<T>() {
        let mut fobj = Map::new_in(alloc);
        let _ = fobj.insert(
            OwnString::try_from_str_in("name", alloc)?,
            Value::Text(OwnString::try_from_str_in(f.name, alloc)?),
        );
        let _ = fobj.insert(
            OwnString::try_from_str_in("type", alloc)?,
            Value::Text(OwnString::try_from_str_in(f.ty_name, alloc)?),
        );
        let _ = fobj.insert(
            OwnString::try_from_str_in("tag", alloc)?,
            Value::Text(OwnString::try_from_str_in(f.type_tag, alloc)?),
        );
        let _ = fobj.insert(
            OwnString::try_from_str_in("index", alloc)?,
            Value::Int(Int::from(u64::try_from(f.index).unwrap_or(u64::MAX))),
        );
        let _ = fobj.insert(
            OwnString::try_from_str_in("offset", alloc)?,
            Value::Int(Int::from(u64::try_from(f.offset).unwrap_or(u64::MAX))),
        );
        let _ = fobj.insert(
            OwnString::try_from_str_in("size", alloc)?,
            Value::Int(Int::from(u64::try_from(f.size).unwrap_or(u64::MAX))),
        );
        let _ = fobj.insert(
            OwnString::try_from_str_in("align", alloc)?,
            Value::Int(Int::from(u64::try_from(f.align).unwrap_or(u64::MAX))),
        );
        list.try_push(Value::Map(fobj)).map_err(|r| r.why)?;
    }
    let _ = root.insert(OwnString::try_from_str_in("fields", alloc)?, Value::List(list));
    Ok(Value::Map(root))
}
