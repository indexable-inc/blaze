//! Zero-proc-macro `inline for` ECS component reflection (`cfg(blaze)` only, zero `<A: Allocator>`).

use core::marker::PhantomData;

use blaze_data::{Int, Map, Value};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, String as OwnString, Vec as OwnVec};

use super::guarded::{dismiss, guard};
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
pub fn reflect_fields<T: 'static>() -> Result<CapVec<FieldDesc>, AllocFailure>
using alloc: Alloc<'_> {
    let mut out = guard(CapVec::<FieldDesc>::new(), alloc);
    inline for f in fields_of::<T>() {
        out.0
            .try_push(FieldDesc::from_raw(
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
    Ok(dismiss(out))
}

/// Serializes any struct `T` whose fields implement [`ReflectComponent`] into a format-neutral
/// [`Value::Map`] via `inline for (name, field) in value` with zero proc macros.
pub fn reflect_struct_to_value<'a, T>(value: &T) -> Result<Value<Alloc<'a>>, ReflectError>
using alloc: Alloc<'a>
where
    for<F in fields(T)> F: ReflectComponent,
{
    let mut map = Map::new_in(alloc);
    inline for (name, field) in value {
        let key = OwnString::try_from_str_in(name, alloc)?;
        let encoded = field.reflect_to_value()?;
        map.insert(key, encoded);
    }
    Ok(Value::Map(map))
}

/// Patches any struct `T` in place from a full or partial [`Value::Map`] via
/// `inline for (name, field) in dst` with zero proc macros.
pub fn reflect_struct_patch<'a, T>(dst: &mut T, patch: &Value<Alloc<'a>>) -> Result<(), ReflectError>
using alloc: Alloc<'a>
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
            field.patch_value(sub)?;
        }
    }
    Ok(())
}

/// Builds a canonical Flecs Explorer & zero-copy storage schema [`Value`] directly from
/// `inline for f in fields_of::<T>()`.
pub fn reflect_struct_schema<'a, T: 'static>(name: &str) -> Result<Value<Alloc<'a>>, AllocFailure>
using alloc: Alloc<'a> {
    let mut root = Map::new_in(alloc);
    root.insert(
        OwnString::try_from_str_in("kind", alloc)?,
        Value::Text(OwnString::try_from_str_in("struct", alloc)?),
    );
    root.insert(
        OwnString::try_from_str_in("name", alloc)?,
        Value::Text(OwnString::try_from_str_in(name, alloc)?),
    );
    root.insert(
        OwnString::try_from_str_in("size", alloc)?,
        Value::Int(Int::from(blaze_int::Cast::<usize, u64>::widen(core::mem::size_of::<T>()))),
    );
    root.insert(
        OwnString::try_from_str_in("align", alloc)?,
        Value::Int(Int::from(blaze_int::Cast::<usize, u64>::widen(core::mem::align_of::<T>()))),
    );
    let mut list = OwnVec::new_in(alloc);
    inline for f in fields_of::<T>() {
        let mut fobj = Map::new_in(alloc);
        fobj.insert(
            OwnString::try_from_str_in("name", alloc)?,
            Value::Text(OwnString::try_from_str_in(f.name, alloc)?),
        );
        fobj.insert(
            OwnString::try_from_str_in("type", alloc)?,
            Value::Text(OwnString::try_from_str_in(f.ty_name, alloc)?),
        );
        fobj.insert(
            OwnString::try_from_str_in("tag", alloc)?,
            Value::Text(OwnString::try_from_str_in(f.type_tag, alloc)?),
        );
        fobj.insert(
            OwnString::try_from_str_in("index", alloc)?,
            Value::Int(Int::from(blaze_int::Cast::<usize, u64>::widen(f.index))),
        );
        fobj.insert(
            OwnString::try_from_str_in("offset", alloc)?,
            Value::Int(Int::from(blaze_int::Cast::<usize, u64>::widen(f.offset))),
        );
        fobj.insert(
            OwnString::try_from_str_in("size", alloc)?,
            Value::Int(Int::from(blaze_int::Cast::<usize, u64>::widen(f.size))),
        );
        fobj.insert(
            OwnString::try_from_str_in("align", alloc)?,
            Value::Int(Int::from(blaze_int::Cast::<usize, u64>::widen(f.align))),
        );
        list.try_push(Value::Map(fobj)).map_err(|r| r.why)?;
    }
    root.insert(OwnString::try_from_str_in("fields", alloc)?, Value::List(list));
    Ok(Value::Map(root))
}
