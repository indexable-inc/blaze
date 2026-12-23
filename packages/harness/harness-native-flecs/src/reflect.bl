//! Pure-Rust component & variable reflection over `hyperion_layout::Recipe` and `blaze-ecs`.
//!
//! Replaces C Flecs `ecs_meta_*` / `ecs_ptr_to_json` / `ecs_entity_to_json` / `ecs_iter_to_json`
//! with deterministic recipe-driven JSON serialization, partial JSON patching, numeric timeline
//! member writes, and lightweight query-expression evaluation.
use crate::engine::{ResolvedId, WorldCore};
use crate::migrate::truncated_integer;
#[cfg(any(feature = "json", test))]
use crate::migrate::write_integer;
use crate::string::TextOutput;
use crate::system::Event;
use crate::WorldRef;
#[cfg(feature = "json")]
use crate::{ScriptString, engine::FilterTerm, migrate::write_tag};
#[cfg(any(feature = "json", test))]
use blaze_data::Value;
use blaze_ecs::Entity as EcsEntity;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
use blaze_text::{Put, Show, Shown, Writes};
use core::fmt;
use hyperion_layout::layout::{EnumKind, Form, Prim, Recipe};

/// Tag name marking components owned by the host (refused for external JSON writes until `.writable()`).
pub const HOST_OWNED: &str = "den.HostOwned";

/// Why [`WorldRef::set_numeric_member`] refused a timeline cue write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemberError {
    NulInName,
    NulInPath,
    NoComponent,
    NoData,
    NoMember,
    NotANumber,
}

/// Errors returned by reflection & JSON query/edit helpers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReflectError<'s> {
    Allocation(AllocFailure),
    Patch { component: &'static str, cause: blaze_ecs::EcsError },
    NulInQuery { expr: &'s str },
    Query { expr: &'s str },
    QueryRows { expr: &'s str },
    NoEntity { path: &'s str },
    Entity { path: &'s str },
    NulInValue { json: &'s str },
    HostOwned { path: &'s str, component: &'s str },
    NoComponent { component: &'s str },
    Tag { path: &'s str, component: &'s str },
    InvalidJson { component: &'s str, json: &'s str, cause: blaze_json::Error },
    DoesNotFit { component: &'s str, json: &'s str },
    Value { path: &'s str, component: &'s str },
}

impl Show for ReflectError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ReflectError::Allocation(cause) => {
                if fmt::write(&mut FmtPut(out), format_args!("{cause}")).is_err() {
                    out.str("JSON allocation failed");
                }
            }
            ReflectError::Patch { component, cause } => {
                out.str("patch ").str(component).str(": ");
                let _ = fmt::write(&mut FmtPut(out), format_args!("{cause}"));
            }
            ReflectError::NulInQuery { expr } => _ = out.str("query ").debug(expr).str(" holds a NUL byte"),
            ReflectError::Query { expr } => _ = out.str("invalid query expression ").debug(expr),
            ReflectError::QueryRows { expr } => _ = out.str("failed to serialize rows for query ").debug(expr),
            ReflectError::NoEntity { path } => _ = out.str("no entity at ").debug(path),
            ReflectError::Entity { path } => _ = out.str("failed to serialize entity ").debug(path),
            ReflectError::NulInValue { json } => _ = out.str("JSON value ").debug(json).str(" holds a NUL byte"),
            ReflectError::HostOwned { path, component } => {
                out.str(path).str(": component ").str(component).str(" is host-owned");
            }
            ReflectError::NoComponent { component } => _ = out.str("no component named ").debug(component),
            ReflectError::Tag { path, component } => {
                out.str(path).str(": ").str(component).str(" is a tag with no data");
            }
            ReflectError::InvalidJson { component, json, cause } => {
                out.str(component).str(" refused JSON value ").debug(json).str(": ");
                let _ = fmt::write(&mut FmtPut(out), format_args!("{cause}"));
            }
            ReflectError::DoesNotFit { component, json } => {
                out.str(component).str(" refused JSON value ").debug(json);
            }
            ReflectError::Value { path, component } => {
                out.str(path).str(": failed to serialize component ").str(component);
            }
        }
    }
}

impl fmt::Display for ReflectError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for ReflectError<'_> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Allocation(cause) = self {
            return Some(cause);
        }
        if let Self::Patch { cause, .. } = self {
            return Some(cause);
        }
        if let Self::InvalidJson { cause, .. } = self {
            return Some(cause);
        }
        None
    }
}

fn write_recipe_schema<P: Put + ?Sized>(recipe: &'static Recipe, out: &mut P) {
    match recipe {
        Recipe::Prim { kind, .. } => match kind {
            Prim::Bool => _ = out.str("[\"bool\"]"),
            Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64 => _ = out.str("[\"uint\"]"),
            Prim::Ptr => _ = out.str("null"),
            Prim::I8 | Prim::I16 | Prim::I32 | Prim::I64 => _ = out.str("[\"int\"]"),
            Prim::F32 | Prim::F64 => _ = out.str("[\"float\"]"),
            Prim::Str => _ = out.str("[\"string\"]"),
        },
        Recipe::Array { len, elem, .. } => {
            out.str("[\"array\",");
            write_recipe_schema(elem, out);
            out.str(",").int(*len).str("]");
        }
        Recipe::Struct { fields, .. } => {
            out.str("{");
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.str(",");
                }
                out.json_str(f.name).str(":");
                write_recipe_schema(f.ty, out);
            }
            out.str("}");
        }
        Recipe::Enum { kind, consts, .. } => match kind {
            EnumKind::Entity => _ = out.str("[\"entity\"]"),
            EnumKind::Enum => {
                out.str("[\"enum\"");
                for &(name, _) in *consts {
                    out.str(",").json_str(name);
                }
                out.str("]");
            }
        },
        Recipe::Opaque { form, .. } => match form {
            Form::Text { .. } => _ = out.str("[\"string\"]"),
            Form::Json { .. } => _ = out.str("[\"json\"]"),
            Form::List { elem, .. } => {
                out.str("[\"vector\",");
                write_recipe_schema(elem, out);
                out.str("]");
            }
            Form::Maybe { elem, .. } => {
                out.str("[\"option\",");
                write_recipe_schema(elem, out);
                out.str("]");
            }
            Form::Ref { elem, .. } => write_recipe_schema(elem, out),
            Form::OneOf { variants, .. } => {
                out.str("[\"oneof\",{");
                for (i, v) in variants.iter().enumerate() {
                    if i > 0 {
                        out.str(",");
                    }
                    out.json_str(v.name).str(":");
                    match v.data {
                        Some(d) => write_recipe_schema(d, out),
                        None => _ = out.str("null"),
                    }
                }
                out.str("}]");
            }
        },
    }
}

/// # Safety
/// `ptr` must stay shared and live throughout serialization, including sink
/// calls. A Layout proof must cover this value and all descendants.
// SAFETY: an opaque getter may return a view into its parent. The caller's
// borrow must cover recursive writes to the sink using that view.
#[cfg(feature = "json")]
unsafe fn write_recipe_value<P: Put + ?Sized>(recipe: &'static Recipe, ptr: *const u8, out: &mut P) {
    // SAFETY: the proof identifies initialized scalar bytes (never padding),
    // aligned strings and opaque getters, in-bounds field offsets, and array
    // strides. Getter results borrow from the live parent. Even for ZSTs,
    // adding zero preserves the parent or getter pointer's provenance.
    unsafe {
        match recipe {
            Recipe::Prim { kind, .. } => match kind {
                Prim::Bool => _ = out.str(if *ptr.cast::<bool>() { "true" } else { "false" }),
                Prim::U8 => _ = out.int(*ptr),
                Prim::U16 => _ = out.int(ptr.cast::<u16>().read_unaligned()),
                Prim::U32 => _ = out.int(ptr.cast::<u32>().read_unaligned()),
                Prim::Ptr => _ = out.str("null"),
                Prim::U64 => _ = out.int(ptr.cast::<u64>().read_unaligned()),
                Prim::I8 => _ = out.int(*ptr.cast::<i8>()),
                Prim::I16 => _ = out.int(ptr.cast::<i16>().read_unaligned()),
                Prim::I32 => _ = out.int(ptr.cast::<i32>().read_unaligned()),
                Prim::I64 => _ = out.int(ptr.cast::<i64>().read_unaligned()),
                Prim::F32 => {
                    let v = ptr.cast::<f32>().read_unaligned();
                    if v.is_finite() {
                        let _ = core::fmt::write(&mut FmtPut(out), format_args!("{v}"));
                    } else {
                        out.str("0");
                    }
                }
                Prim::F64 => {
                    let v = ptr.cast::<f64>().read_unaligned();
                    if v.is_finite() {
                        let _ = core::fmt::write(&mut FmtPut(out), format_args!("{v}"));
                    } else {
                        out.str("0");
                    }
                }
                Prim::Str => {
                    let s = &*ptr.cast::<ScriptString>();
                    out.json_str(s.as_str());
                }
            },
            Recipe::Array { len, elem, .. } => {
                let stride = elem.size();
                out.str("[");
                for i in 0..*len {
                    if i > 0 {
                        out.str(",");
                    }
                    match i.checked_mul(stride) {
                        Some(offset) => write_recipe_value(elem, ptr.add(offset), out),
                        None => _ = out.str("null"),
                    }
                }
                out.str("]");
            }
            Recipe::Struct { fields, .. } => {
                out.str("{");
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        out.str(",");
                    }
                    out.json_str(f.name).str(":");
                    write_recipe_value(f.ty, ptr.add(f.offset), out);
                }
                out.str("}");
            }
            Recipe::Enum { kind, consts, size, .. } => {
                // A single-variant enum can have no storage even when its
                // tag recipe says u64. Compare signed constants by their bits.
                let (raw, mask) = match *size {
                    0 => (0, 0),
                    1 => (i64::from(*ptr), i64::from(u8::MAX)),
                    2 => (i64::from(ptr.cast::<u16>().read_unaligned()), i64::from(u16::MAX)),
                    4 => (i64::from(ptr.cast::<u32>().read_unaligned()), i64::from(u32::MAX)),
                    8 => (ptr.cast::<i64>().read_unaligned(), -1),
                    _ => {
                        out.str("null");
                        return;
                    }
                };
                if *kind == EnumKind::Enum {
                    if let Some(&(name, _)) = consts.iter().find(|&&(_, v)| (v & mask) == raw) {
                        out.json_str(name);
                        return;
                    }
                }
                out.int(raw);
            }
            Recipe::Opaque { form, .. } => match form {
                Form::Text { get } => {
                    let mut wrote = false;
                    let _ = get(ptr, &mut |s| {
                        out.json_str(s);
                        wrote = true;
                        0
                    });
                    if !wrote {
                        out.str("\"\"");
                    }
                }
                Form::Json { get } => {
                    let mut wrote = false;
                    let _ = get(ptr, &mut |s| {
                        out.str(s);
                        wrote = true;
                        0
                    });
                    if !wrote {
                        out.str("null");
                    }
                }
                Form::List { elem, get } => {
                    let (base, len) = get(ptr);
                    let stride = elem.size();
                    out.str("[");
                    for i in 0..len {
                        if i > 0 {
                            out.str(",");
                        }
                        match (!base.is_null()).then(|| i.checked_mul(stride)).flatten() {
                            Some(offset) => write_recipe_value(elem, base.add(offset), out),
                            None => _ = out.str("null"),
                        }
                    }
                    out.str("]");
                }
                Form::Maybe { elem, get } => {
                    let p = get(ptr);
                    if p.is_null() {
                        out.str("null");
                    } else {
                        write_recipe_value(elem, p, out);
                    }
                }
                Form::Ref { elem, get } => {
                    let p = get(ptr);
                    if p.is_null() {
                        out.str("null");
                    } else {
                        write_recipe_value(elem, p, out);
                    }
                }
                Form::OneOf { variants, get } => {
                    let (idx, data_ptr) = get(ptr);
                    if let Some(v) = variants.get(idx) {
                        match (v.data, data_ptr.is_null()) {
                            (Some(d), false) => {
                                out.str("{").json_str(v.name).str(":");
                                write_recipe_value(d, data_ptr, out);
                                out.str("}");
                            }
                            (None, _) | (Some(_), true) => _ = out.json_str(v.name),
                        }
                    } else {
                        out.str("null");
                    }
                }
            },
        }
    }
}

struct FmtPut<'a, P: Put + ?Sized>(&'a mut P);

impl<P: Put + ?Sized> fmt::Write for FmtPut<'_, P> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.0.put_str(s);
        Ok(())
    }
}

#[cfg(any(feature = "json", test))]
fn patch_integer(kind: Prim, val: &Value<Alloc<'_>>, dst: Option<&mut [u8]>) -> bool {
    if let Value::Int(n) = val {
        return write_integer(kind, n.as_i128(), dst);
    }
    let Some(v) = val.as_f64() else { return false };
    let Some(n) = truncated_integer(v) else { return false };
    // A fraction fits only if both adjacent integers fit. Truncation bounds
    // the magnitude below 2^64, so both neighbors are representable in i128.
    if v.fract() != 0.0 {
        let other = if v.is_sign_negative() { n - 1 } else { n + 1 };
        if !write_integer(kind, other, None) {
            return false;
        }
    }
    write_integer(kind, n, dst)
}

/// Validate with no destination before applying the entire patch.
///
/// # Safety
/// A supplied destination must be exclusively borrowed for the entire call
/// and covered by a Layout proof matching `recipe`.
// SAFETY: validation with None checks only the input shape. For Some, the
// caller must supply initialized storage since replacing a string drops it.
#[cfg(feature = "json")]
unsafe fn patch_recipe_value(
    recipe: &'static Recipe,
    dst: Option<*mut u8>,
    val: &Value<Alloc<'_>>,
) -> bool {
    // SAFETY: proven fields and array elements lie within the destination.
    // Only valid scalar values and declared discriminants are written, and
    // assigning an aligned ScriptString drops the previous owner exactly once.
    unsafe {
        match recipe {
            Recipe::Prim { kind, .. } => match kind {
                Prim::Bool => match val.as_bool() {
                    Some(b) => {
                        if let Some(ptr) = dst {
                            *ptr.cast::<bool>() = b;
                        }
                        true
                    }
                    None => false,
                },
                Prim::U8 | Prim::U16 | Prim::U32 | Prim::U64
                | Prim::I8 | Prim::I16 | Prim::I32 | Prim::I64 => {
                    // The integer leaf has initialized bytes and no padding.
                    patch_integer(*kind, val, dst.map(|p| core::slice::from_raw_parts_mut(p, recipe.size())))
                }
                Prim::Ptr => false,
                Prim::F32 => val.as_f64().and_then(blaze_ecs::guarded::f64_to_f32_no_cast).is_some_and(|n| {
                    if let Some(ptr) = dst {
                        ptr.cast::<f32>().write_unaligned(n);
                    }
                    true
                }),
                Prim::F64 => val.as_f64().filter(|n| n.is_finite()).is_some_and(|n| {
                    if let Some(ptr) = dst {
                        ptr.cast::<f64>().write_unaligned(n);
                    }
                    true
                }),
                Prim::Str => val.as_str().is_some_and(|s| {
                    if let Some(ptr) = dst {
                        *ptr.cast::<ScriptString>() = ScriptString::from(s);
                    }
                    true
                }),
            },
            Recipe::Array { len, elem, .. } => {
                let Some(items) = val.as_list() else { return false };
                if items.len() > *len {
                    return false;
                }
                let stride = elem.size();
                for (i, item) in items.iter().enumerate() {
                    let Some(offset) = i.checked_mul(stride) else { return false };
                    if !patch_recipe_value(elem, dst.map(|p| p.add(offset)), item) {
                        return false;
                    }
                }
                true
            }
            Recipe::Struct { fields, .. } => {
                let Some(map) = val.as_map() else { return false };
                for (k, v) in map.iter() {
                    let Some(f) = fields.iter().find(|f| f.name == k) else {
                        return false;
                    };
                    if !patch_recipe_value(f.ty, dst.map(|p| p.add(f.offset)), v) {
                        return false;
                    }
                }
                true
            }
            Recipe::Enum { kind, consts, size, .. } => {
                let raw = if let Some(name) = val.as_str() {
                    let Some(&(_, v)) = consts.iter().find(|&&(n, _)| n == name) else {
                        return false;
                    };
                    v
                } else if let Some(n) = val.as_i64() {
                    if *kind == EnumKind::Enum && !consts.iter().any(|&(_, v)| v == n) {
                        return false;
                    }
                    n
                } else {
                    return false;
                };
                match (*size, dst) {
                    (0, _) | (1 | 2 | 4 | 8, None) => true,
                    (1 | 2 | 4 | 8, Some(ptr)) => write_tag(raw, core::slice::from_raw_parts_mut(ptr, *size)),
                    (_, None | Some(_)) => false,
                }
            }
            Recipe::Opaque { .. } => false,
        }
    }
}

#[cfg(feature = "json")]
pub(crate) type PatchJson = for<'s> fn(
    &mut blaze_ecs::World<'static>, EcsEntity, Alloc<'static>, &Value<Alloc<'_>>, &'s str, &mut TextOutput<'_>,
) -> Result<(), ReflectError<'s>>;

/// Prepare the entire response before publishing a component or stamping its change tick.
#[cfg(feature = "json")]
pub(crate) fn patch_json<'s, T: crate::ComponentId>(
    ecs: &mut blaze_ecs::World<'static>,
    entity: EcsEntity,
    alloc: Alloc<'static>,
    parsed: &Value<Alloc<'_>>,
    json: &'s str,
    out: &mut TextOutput<'_>,
) -> Result<(), ReflectError<'s>> {
    let refused = ReflectError::DoesNotFit { component: T::NAME, json };
    let patch_error = |cause| ReflectError::Patch { component: T::NAME, cause };
    let _proof = crate::__private::layout_proof::<T>().ok_or(refused)?;
    let mut next = match ecs.get::<T>(entity).map_err(patch_error)? {
        Some(value) => value.clone(),
        None if ecs.is_deferred() => return Err(refused),
        None => T::default(),
    };
    // SAFETY: the proof covers T::RECIPE. The local value is initialized,
    // exclusively held here and dropped on every failed patch or write.
    unsafe {
        if !patch_recipe_value(T::RECIPE, Some(core::ptr::from_mut(&mut next).cast()), parsed) {
            return Err(refused);
        }
        write_recipe_value(T::RECIPE, core::ptr::from_ref(&next).cast(), out);
    }
    out.as_str().map_err(ReflectError::Allocation)?;
    if let Some(value) = ecs.get_mut::<T>(entity).map_err(patch_error)? {
        *value = next;
    } else {
        with alloc = alloc { ecs.set(entity, next) }.map_err(patch_error)?;
    }
    Ok(())
}

/// Cues interpolate through fractions, saturating at the destination limits.
fn cue<T: TryFrom<i128>>(value: f32, min: T, max: T) -> T {
    let limit = if value.is_sign_negative() { min } else { max };
    match truncated_integer(f64::from(value)) {
        Some(n) => T::try_from(n).unwrap_or(limit),
        None => limit,
    }
}

/// Resolve the path before creating any missing component storage.
///
/// # Safety
/// A non-null pointer returned by `ensure` must be a live mutable value matching `recipe`.
// SAFETY: the path checks select a numeric leaf. Its offset is valid only
// for the allocation described by the caller's proven root recipe.
unsafe fn write_numeric_member(
    mut recipe: &'static Recipe,
    ensure: impl FnOnce() -> *mut u8,
    member_path: &str,
    value: f32,
) -> Result<(), MemberError> {
    let root_size = recipe.size();
    let mut offset = 0usize;
    for seg in member_path.split('.') {
        if seg.is_empty() {
            return Err(MemberError::NoMember);
        }
        let Recipe::Struct { fields, .. } = recipe else {
            return Err(MemberError::NoMember);
        };
        let Some(f) = fields.iter().find(|f| f.name == seg) else {
            return Err(MemberError::NoMember);
        };
        offset = offset.checked_add(f.offset).ok_or(MemberError::NoMember)?;
        recipe = f.ty;
    }
    let Recipe::Prim { kind, size, .. } = recipe else {
        return Err(MemberError::NotANumber);
    };
    let expected_size = match kind {
        Prim::U8 | Prim::I8 => 1,
        Prim::U16 | Prim::I16 => 2,
        Prim::U32 | Prim::I32 | Prim::F32 => 4,
        Prim::U64 | Prim::I64 | Prim::F64 => 8,
        Prim::Bool | Prim::Ptr | Prim::Str => return Err(MemberError::NotANumber),
    };
    if *size != expected_size || !offset.checked_add(expected_size).is_some_and(|end| end <= root_size) {
        return Err(MemberError::NoData);
    }
    let base = ensure();
    if base.is_null() {
        return Err(MemberError::NoData);
    }
    // SAFETY: each proven field lies in its parent. The checked sum reaches
    // the numeric leaf of the exclusive allocation returned by ensure.
    unsafe {
        let ptr = base.add(offset);
        match kind {
            Prim::F32 => ptr.cast::<f32>().write_unaligned(value),
            Prim::F64 => ptr.cast::<f64>().write_unaligned(f64::from(value)),
            Prim::U8 => *ptr = cue(value, u8::MIN, u8::MAX),
            Prim::U16 => ptr.cast::<u16>().write_unaligned(cue(value, u16::MIN, u16::MAX)),
            Prim::U32 => ptr.cast::<u32>().write_unaligned(cue(value, u32::MIN, u32::MAX)),
            Prim::U64 => ptr.cast::<u64>().write_unaligned(cue(value, u64::MIN, u64::MAX)),
            Prim::I8 => *ptr.cast::<i8>() = cue(value, i8::MIN, i8::MAX),
            Prim::I16 => ptr.cast::<i16>().write_unaligned(cue(value, i16::MIN, i16::MAX)),
            Prim::I32 => ptr.cast::<i32>().write_unaligned(cue(value, i32::MIN, i32::MAX)),
            Prim::I64 => ptr.cast::<i64>().write_unaligned(cue(value, i64::MIN, i64::MAX)),
            Prim::Bool | Prim::Ptr | Prim::Str => return Err(MemberError::NotANumber),
        }
        Ok(())
    }
}

#[cfg(any(feature = "json", test))]
fn split_query_terms(expr: &str) -> Option<Vec<&str>> {
    let mut terms = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, b) in expr.bytes().enumerate() {
        match b {
            b'(' => {
                if depth >= 1 {
                    return None;
                }
                depth += 1;
            }
            b')' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
            }
            b',' if depth == 0 => {
                let term = expr.get(start..i)?;
                let s = term.trim();
                if !s.is_empty() {
                    terms.push(s);
                }
                start = i.checked_add(1)?;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    let rest = expr.get(start..)?;
    let tail = rest.trim();
    if !tail.is_empty() {
        terms.push(tail);
    }
    Some(terms)
}

#[cfg(any(feature = "json", test))]
fn resolve_query_atom(core: &WorldCore, token: &str) -> Option<ResolvedId> {
    let t = token.trim();
    if t.is_empty() {
        return None;
    }
    if t == "*" {
        return Some(ResolvedId::Entity(core.ecs().wildcard()));
    }
    if let Some(&idx) = core.comps_by_name.get(t) {
        let c = core.comps.get(idx)?;
        return Some(ResolvedId::Component { cid: c.cid, entity: c.entity });
    }
    let ent = core.lookup_path(t)?;
    Some(core.resolve_entity_id(ent))
}

#[cfg(any(feature = "json", test))]
fn resolve_query_token(core: &WorldCore, token: &str) -> Option<ResolvedId> {
    let t = token.trim();
    if let Some(inner) = t.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        let (rel_s, tgt_s) = inner.split_once(',')?;
        let rel = resolve_query_atom(core, rel_s)?.as_entity()?;
        let tgt = resolve_query_atom(core, tgt_s)?.as_entity()?;
        return Some(ResolvedId::Pair(rel, tgt));
    }
    resolve_query_atom(core, t)
}

impl WorldRef<'_> {
    /// Set numeric member `member_path` (`"fade"`, `"w.value"`) of `component` on `entity` via recipe reflection.
    pub fn set_numeric_member(
        self,
        entity: u64,
        component: &str,
        member_path: &str,
        value: f32,
    ) -> Result<(), MemberError> {
        if !value.is_finite() {
            return Err(MemberError::NotANumber);
        }
        if component.as_bytes().contains(&0) {
            return Err(MemberError::NulInName);
        }
        if member_path.as_bytes().contains(&0) {
            return Err(MemberError::NulInPath);
        }
        let ent = EcsEntity::from_raw(entity);
        let (cid, comp_entity) = {
            let mut core_mut = self.core.borrow_mut();
            let Some(&idx) = core_mut.comps_by_name.get(component) else {
                return Err(MemberError::NoComponent);
            };
            let entry = core_mut.comps.get(idx).ok_or(MemberError::NoComponent)?;
            if entry.size == 0 || !entry.layout_proven || !core_mut.can_borrow(idx, true) {
                return Err(MemberError::NoData);
            }
            let recipe = entry.recipe;
            let ensure_fn = entry.ensure_mut_ptr;
            let cid = entry.cid;
            let comp_entity = entry.entity;
            let alloc = core_mut.alloc;
            let ensure = || {
                if !core_mut.is_alive(ent) {
                    return core::ptr::null_mut();
                }
                ensure_fn(core_mut.ecs_mut(), ent, alloc)
            };
            // SAFETY: the proven registration supplies both recipe and getter.
            // The core guard and component borrow check exclude other access.
            unsafe { write_numeric_member(recipe, ensure, member_path, value)? };
            (cid, comp_entity)
        };
        WorldCore::fire_observers(
            self.core,
            ent,
            Event::OnSet,
            ResolvedId::Component { cid, entity: comp_entity },
            None,
        );
        Ok(())
    }

    /// Write the world's component schema JSON (`{"components":{...},"host":[...]}`) into `out`.
    pub fn schema_json_into<P: Put + ?Sized>(self, out: &mut P, _alloc: Alloc<'_>) {
        // A caller-supplied Put can register components and reallocate the
        // registry. Keep only static metadata across calls into the sink.
        let mut entries: Vec<_> = self.core.borrow().comps.iter()
            .map(|c| (c.name, c.recipe, c.size, c.host_owned))
            .collect();
        entries.sort_unstable_by_key(|entry| entry.0);
        out.str("{\"components\":{");
        for (i, &(name, recipe, size, _)) in entries.iter().enumerate() {
            if i > 0 {
                out.str(",");
            }
            out.json_str(name).str(":");
            if size == 0 {
                out.str("null");
            } else {
                write_recipe_schema(recipe, out);
            }
        }
        out.str("},\"host\":[");
        let mut first = true;
        for &(name, _, _, host_owned) in &entries {
            if host_owned {
                if !first {
                    out.str(",");
                }
                first = false;
                out.json_str(name);
            }
        }
        out.str("]}");
    }

    /// [`schema_json_into`](Self::schema_json_into) returned as a string in `alloc`.
    #[must_use]
    pub fn schema_json_in(self, alloc: Alloc<'_>) -> Result<cap::String, AllocFailure> {
        let mut out = TextOutput::new(alloc);
        self.schema_json_into(&mut out, alloc);
        out.finish()
    }

    /// Whether component `name` is marked host-owned ([`HOST_OWNED`]).
    #[must_use]
    pub fn host_owned_in(self, name: &str, _alloc: Alloc<'_>) -> bool {
        let core = self.core.borrow();
        core.comps_by_name
            .get(name)
            .and_then(|&idx| core.comps.get(idx))
            .is_some_and(|entry| entry.host_owned)
    }

    /// Components whose metadata lacks a proof for reading or patching values.
    #[must_use]
    pub fn reflection_gaps_in(self) -> Result<cap::Vec<&'static str>, AllocFailure> using alloc: Alloc<'_> {
        let mut gaps = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        for entry in &self.core.borrow().comps {
            if entry.size != 0 && !entry.layout_proven {
                gaps.try_push(entry.name).map_err(|refused| refused.why)?;
            }
        }
        Ok(LinearGuard::dismiss(gaps))
    }

    /// Evaluate a comma-separated ECS query expression and serialize matching rows as JSON.
    #[cfg(feature = "json")]
    pub fn query_json_in<'s, 'a>(
        self,
        expr: &'s str,
        alloc: Alloc<'a>,
    ) -> Result<cap::String, ReflectError<'s>> {
        if expr.as_bytes().contains(&0) {
            return Err(ReflectError::NulInQuery { expr });
        }
        let core = self.core.borrow();
        let Some(raw_terms) = split_query_terms(expr) else {
            return Err(ReflectError::Query { expr });
        };
        if raw_terms.is_empty() {
            return Err(ReflectError::Query { expr });
        }
        let mut fetched = Vec::new();
        let mut filters = Vec::new();
        for term in raw_terms {
            if let Some(neg) = term.strip_prefix('!') {
                let id = resolve_query_token(&core, neg).ok_or(ReflectError::Query { expr })?;
                filters.push(FilterTerm::Without(id));
            } else if term.starts_with('?') {
                // Optional term: never filters out rows.
            } else {
                let id = resolve_query_token(&core, term).ok_or(ReflectError::Query { expr })?;
                if matches!(id, ResolvedId::Entity(t) if t == core.ecs().prefab()) {
                    filters.push(FilterTerm::With(id));
                } else {
                    fetched.push(id);
                }
            }
        }
        let entities = core.query_entities(&fetched, &filters);
        let mut out = TextOutput::new(alloc);
        out.str("{\"results\":[");
        for (i, &e) in entities.iter().enumerate() {
            if i > 0 {
                out.str(",");
            }
            out.str("{\"name\":");
            let name = core.entity_name(e);
            out.json_str(&name);
            if let Some(parent) = core.parent_of(e) {
                out.str(",\"parent\":");
                let mut pbuf = TextOutput::new(alloc);
                core.entity_path_into(parent, &mut pbuf);
                out.json_str(pbuf.as_str().map_err(ReflectError::Allocation)?);
            }
            out.str(",\"id\":").int(e.raw());
            out.str("}");
        }
        out.str("]}");
        out.finish().map_err(ReflectError::Allocation)
    }

    /// Serialize entity `path` (`hn.Theme.card`) and its owned + inherited components as JSON.
    #[cfg(feature = "json")]
    pub fn entity_json_in<'s, 'a>(
        self,
        path: &'s str,
        alloc: Alloc<'a>,
    ) -> Result<cap::String, ReflectError<'s>> {
        let core = self.core.borrow();
        let Some(e) = core.lookup_path(path) else {
            return Err(ReflectError::NoEntity { path });
        };
        let mut out = TextOutput::new(alloc);
        out.str("{\"name\":");
        let name = core.entity_name(e);
        out.json_str(&name);
        if let Some(parent) = core.parent_of(e) {
            out.str(",\"parent\":");
            let mut pbuf = TextOutput::new(alloc);
            core.entity_path_into(parent, &mut pbuf);
            out.json_str(pbuf.as_str().map_err(ReflectError::Allocation)?);
        }
        out.str(",\"components\":{");
        let mut first = true;
        for (idx, c) in core.comps.iter().enumerate() {
            if !core.can_borrow(idx, false) {
                return Err(ReflectError::Entity { path });
            }
            let ptr = (c.get_inherited_ptr)(core.ecs(), e, core.alloc);
            if ptr.is_null() {
                continue;
            }
            if !first {
                out.str(",");
            }
            first = false;
            out.json_str(c.name).str(":");
            if c.size == 0 {
                out.str("{}");
            } else if !c.layout_proven {
                return Err(ReflectError::Entity { path });
            } else {
                // SAFETY: c's typed getter and proven recipe agree. can_borrow
                // rules out active writers and the core guard prevents mutation.
                unsafe { write_recipe_value(c.recipe, ptr, &mut out) };
            }
        }
        out.str("}}");
        out.finish().map_err(ReflectError::Allocation)
    }

    /// Patch `component` on entity `path` from JSON and return its updated JSON representation.
    #[cfg(feature = "json")]
    pub fn set_json_in<'s, 'a>(
        self,
        path: &'s str,
        component: &'s str,
        json: &'s str,
        alloc: Alloc<'a>,
    ) -> Result<cap::String, ReflectError<'s>> {
        if json.as_bytes().contains(&0) {
            return Err(ReflectError::NulInValue { json });
        }
        if self.host_owned_in(component, alloc) {
            return Err(ReflectError::HostOwned { path, component });
        }
        let limits = blaze_json::Limits {
            duplicates: blaze_json::Duplicates::LastWins,
            ..blaze_json::Limits::SHIPPED
        };
        let parsed = blaze_json::read_in(json.as_bytes(), limits, alloc)
            .map_err(|cause| ReflectError::InvalidJson { component, json, cause })?;
        let (ent, cid, comp_entity, out) = {
            let mut core_mut = self.core.borrow_mut();
            let Some(ent) = core_mut.lookup_path(path) else {
                return Err(ReflectError::NoEntity { path });
            };
            let Some(&idx) = core_mut.comps_by_name.get(component) else {
                return Err(ReflectError::NoComponent { component });
            };
            let entry = core_mut.comps.get(idx).ok_or(ReflectError::NoComponent { component })?;
            if entry.size == 0 {
                return Err(ReflectError::Tag { path, component });
            }
            let patch = entry.patch_json;
            let cid = entry.cid;
            let comp_entity = entry.entity;
            if !entry.layout_proven || !core_mut.can_borrow(idx, true) {
                return Err(ReflectError::DoesNotFit { component, json });
            }
            let w_alloc = core_mut.alloc;
            let mut out = TextOutput::new(alloc);
            patch(core_mut.ecs_mut(), ent, w_alloc, &parsed, json, &mut out)?;
            (ent, cid, comp_entity, out)
        };
        WorldCore::fire_observers(
            self.core,
            ent,
            Event::OnSet,
            ResolvedId::Component { cid, entity: comp_entity },
            None,
        );
        out.finish().map_err(ReflectError::Allocation)
    }

    /// Type schema JSON of component `name`, if registered.
    #[cfg(feature = "json")]
    #[must_use]
    pub fn type_info_json_in<'a>(self, name: &str, alloc: Alloc<'a>) -> Option<Result<cap::String, AllocFailure>> {
        let core = self.core.borrow();
        let &idx = core.comps_by_name.get(name)?;
        let c = core.comps.get(idx)?;
        let mut out = TextOutput::new(alloc);
        if c.size == 0 {
            out.str("null");
        } else {
            write_recipe_schema(c.recipe, &mut out);
        }
        Some(out.finish())
    }

    /// Read scene variable `path` (`tone_term_ground`, `tone_accent`, etc.) as JSON in `alloc`.
    #[cfg(feature = "json")]
    #[must_use]
    pub fn var_json_in<'s>(self, path: &str, alloc: Alloc<'s>) -> Option<Result<cap::String, AllocFailure>> {
        let core = self.core.borrow();
        let entry = core.vars.get(path)?;
        if !entry.layout_proven {
            return None;
        }
        let ptr = (entry.ptr_fn)(entry.value.as_ref());
        if ptr.is_null() {
            return None;
        }
        let mut out = TextOutput::new(alloc);
        // SAFETY: the entry's typed downcast and proven recipe agree. The
        // shared guard keeps the variable in place throughout serialization.
        unsafe { write_recipe_value(entry.recipe, ptr, &mut out) };
        Some(out.finish())
    }

    /// Patch/set mutable scene variable `path` from JSON and notify all `on_var_changed` listeners.
    #[cfg(feature = "json")]
    pub fn set_mut_var(self, path: &str, json: &str) -> bool {
        if json.as_bytes().contains(&0) {
            return false;
        }
        let limits = blaze_json::Limits {
            duplicates: blaze_json::Duplicates::LastWins,
            ..blaze_json::Limits::SHIPPED
        };
        let alloc = self.core.borrow().alloc;
        let Ok(parsed) = blaze_json::read_in(json.as_bytes(), limits, alloc) else {
            return false;
        };
        let updated = {
            let mut core_mut = self.core.borrow_mut();
            let Some(entry) = core_mut.vars.get_mut(path) else {
                return false;
            };
            if !entry.mutable || !entry.layout_proven {
                return false;
            }
            // An in-progress typed Clone may still be reading this version.
            let Some(value) = std::rc::Rc::get_mut(&mut entry.value) else {
                return false;
            };
            let ptr = (entry.ptr_mut_fn)(value);
            if ptr.is_null() {
                return false;
            }
            // SAFETY: the successful typed downcast matches the proven
            // recipe, and the guard holds exclusive access until patched.
            unsafe {
                patch_recipe_value(entry.recipe, None, &parsed)
                    && patch_recipe_value(entry.recipe, Some(ptr), &parsed)
            }
        };
        if updated {
            WorldCore::notify_var_changed(self.core, path);
        }
        updated
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patches_check_bounds_before_truncation_while_cues_saturate() {
        let mut dst = [42];
        for (kind, value) in [(Prim::U8, -0.25), (Prim::U8, 255.25), (Prim::I8, -128.25), (Prim::I8, 127.25)] {
            let input = Value::<Alloc<'_>>::Float(value);
            assert!(!patch_integer(kind, &input, None));
            assert!(!patch_integer(kind, &input, Some(&mut dst)));
            assert_eq!(dst, [42]);
        }
        let input = Value::<Alloc<'_>>::Float(-127.75);
        assert!(patch_integer(Prim::I8, &input, None));
        assert!(patch_integer(Prim::I8, &input, Some(&mut dst)));
        assert_eq!(i8::from_ne_bytes(dst), -127);
        assert_eq!(cue(-129.0, i8::MIN, i8::MAX), i8::MIN);
        assert_eq!(cue(f32::MAX, u64::MIN, u64::MAX), u64::MAX);
        assert_eq!(cue(-1.0, u8::MIN, u8::MAX), 0);
    }

    #[test]
    fn query_parser_rejects_unbalanced_and_deeply_nested_pairs_without_recursion() {
        assert_eq!(split_query_terms("(ChildOf, Parent), Foo"), Some(vec!["(ChildOf, Parent)", "Foo"]));
        assert_eq!(split_query_terms("(ChildOf, Parent"), None);
        assert_eq!(split_query_terms("Foo, )Bar"), None);
        assert_eq!(split_query_terms("(*, (*, *))"), None);

        let world = crate::World::init_host();
        let core = world.world_ref().core.borrow();
        assert!(matches!(resolve_query_token(&core, "(*, *)"), Some(ResolvedId::Pair(_, _))));

        let mut deep = String::new();
        for _ in 0..20_000 {
            deep.push_str("(*,");
        }
        deep.push('*');
        for _ in 0..20_000 {
            deep.push(')');
        }
        assert_eq!(resolve_query_token(&core, &deep), None);
    }

    #[test]
    fn write_numeric_member_refuses_out_of_bounds_recipe_offset() {
        static F32_PRIM: Recipe = Recipe::Prim { name: "f32", kind: Prim::F32, size: 4, align: 4 };
        static OOB_FIELDS: [hyperion_layout::layout::Field; 1] = [
            hyperion_layout::layout::Field { name: "x", offset: 8, ty: &F32_PRIM },
        ];
        static OOB_STRUCT: Recipe = Recipe::Struct { fields: &OOB_FIELDS, size: 4, align: 4 };

        let mut called = false;
        // SAFETY: `ensure` returns null and is never reached because bounds validation rejects the recipe first.
        let result = unsafe {
            write_numeric_member(
                &OOB_STRUCT,
                || {
                    called = true;
                    core::ptr::null_mut()
                },
                "x",
                1.0,
            )
        };
        assert_eq!(result, Err(MemberError::NoData));
        assert!(!called);
    }
}
