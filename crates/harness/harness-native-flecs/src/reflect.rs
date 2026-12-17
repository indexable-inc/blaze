//! Pure-Rust component & variable reflection over `hyperion_layout::Recipe` and `blaze-ecs`.
//!
//! Replaces C Flecs `ecs_meta_*` / `ecs_ptr_to_json` / `ecs_entity_to_json` / `ecs_iter_to_json`
//! with deterministic recipe-driven JSON serialization, partial JSON patching, numeric timeline
//! member writes, and lightweight query-expression evaluation.
use crate::engine::{FilterTerm, ResolvedId, WorldCore};
use crate::system::Event;
use crate::{ScriptString, WorldRef};
use blaze_data::Value;
use blaze_ecs::Entity as EcsEntity;
use blaze_own::{Alloc, String as OwnString, Vec as OwnVec};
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
    NulInQuery { expr: &'s str },
    Query { expr: &'s str },
    QueryRows { expr: &'s str },
    NoEntity { path: &'s str },
    Entity { path: &'s str },
    NulInValue { json: &'s str },
    HostOwned { path: &'s str, component: &'s str },
    NoComponent { component: &'s str },
    Tag { path: &'s str, component: &'s str },
    DoesNotFit { component: &'s str, json: &'s str },
    Value { path: &'s str, component: &'s str },
}

impl Show for ReflectError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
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

impl core::error::Error for ReflectError<'_> {}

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
                    write_recipe_value(elem, ptr.add(i * stride), out);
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
                        if !base.is_null() {
                            write_recipe_value(elem, base.add(i * stride), out);
                        } else {
                            out.str("null");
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

/// Validate with no destination before applying the entire patch.
///
/// # Safety
/// A supplied destination must be exclusively borrowed for the entire call
/// and covered by a Layout proof matching `recipe`.
// SAFETY: validation with None checks only the input shape. For Some, the
// caller must supply initialized storage since replacing a string drops it.
unsafe fn patch_recipe_value<A: core::alloc::Allocator>(
    recipe: &'static Recipe,
    dst: Option<*mut u8>,
    val: &Value<A>,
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
                Prim::U8 => val
                    .as_f64()
                    .and_then(|n| if n >= 0.0 && n <= f64::from(u8::MAX) { Some(n as u8) } else { None })
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            *ptr = v;
                        }
                        true
                    }),
                Prim::U16 => val
                    .as_f64()
                    .and_then(|n| if n >= 0.0 && n <= f64::from(u16::MAX) { Some(n as u16) } else { None })
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            ptr.cast::<u16>().write_unaligned(v);
                        }
                        true
                    }),
                Prim::U32 => val
                    .as_f64()
                    .and_then(|n| if n >= 0.0 && n <= f64::from(u32::MAX) { Some(n as u32) } else { None })
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            ptr.cast::<u32>().write_unaligned(v);
                        }
                        true
                    }),
                Prim::Ptr => false,
                Prim::U64 => val
                    .as_u64()
                    .or_else(|| val.as_f64().and_then(|n| if n >= 0.0 { Some(n as u64) } else { None }))
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            ptr.cast::<u64>().write_unaligned(v);
                        }
                        true
                    }),
                Prim::I8 => val
                    .as_f64()
                    .and_then(|n| if n >= f64::from(i8::MIN) && n <= f64::from(i8::MAX) { Some(n as i8) } else { None })
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            *ptr.cast::<i8>() = v;
                        }
                        true
                    }),
                Prim::I16 => val
                    .as_f64()
                    .and_then(|n| if n >= f64::from(i16::MIN) && n <= f64::from(i16::MAX) { Some(n as i16) } else { None })
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            ptr.cast::<i16>().write_unaligned(v);
                        }
                        true
                    }),
                Prim::I32 => val
                    .as_f64()
                    .and_then(|n| if n >= f64::from(i32::MIN) && n <= f64::from(i32::MAX) { Some(n as i32) } else { None })
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            ptr.cast::<i32>().write_unaligned(v);
                        }
                        true
                    }),
                Prim::I64 => val
                    .as_i64()
                    .or_else(|| val.as_f64().map(|n| n as i64))
                    .is_some_and(|v| {
                        if let Some(ptr) = dst {
                            ptr.cast::<i64>().write_unaligned(v);
                        }
                        true
                    }),
                Prim::F32 => val.as_f64().map(|n| n as f32).filter(|n| n.is_finite()).is_some_and(|n| {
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
                    if !patch_recipe_value(elem, dst.map(|p| p.add(i * stride)), item) {
                        return false;
                    }
                }
                true
            }
            Recipe::Struct { fields, .. } => {
                let Some(map) = val.as_map() else { return false };
                for (k, v) in map.iter() {
                    let Some(f) = fields.iter().find(|f| f.name == k.as_str()) else {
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
                    (0, _) | (1 | 2 | 4 | 8, None) => {}
                    (1, Some(ptr)) => *ptr = raw as u8,
                    (2, Some(ptr)) => ptr.cast::<u16>().write_unaligned(raw as u16),
                    (4, Some(ptr)) => ptr.cast::<u32>().write_unaligned(raw as u32),
                    (8, Some(ptr)) => ptr.cast::<i64>().write_unaligned(raw),
                    (_, None | Some(_)) => return false,
                }
                true
            }
            Recipe::Opaque { .. } => false,
        }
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
    let Recipe::Prim { kind, .. } = recipe else {
        return Err(MemberError::NotANumber);
    };
    if matches!(kind, Prim::Bool | Prim::Ptr | Prim::Str) {
        return Err(MemberError::NotANumber);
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
            Prim::U8 => *ptr = value as u8,
            Prim::U16 => ptr.cast::<u16>().write_unaligned(value as u16),
            Prim::U32 => ptr.cast::<u32>().write_unaligned(value as u32),
            Prim::U64 => ptr.cast::<u64>().write_unaligned(value as u64),
            Prim::I8 => *ptr.cast::<i8>() = value as i8,
            Prim::I16 => ptr.cast::<i16>().write_unaligned(value as i16),
            Prim::I32 => ptr.cast::<i32>().write_unaligned(value as i32),
            Prim::I64 => ptr.cast::<i64>().write_unaligned(value as i64),
            Prim::Bool | Prim::Ptr | Prim::Str => return Err(MemberError::NotANumber),
        }
        Ok(())
    }
}

fn split_query_terms(expr: &str) -> Vec<&str> {
    let mut terms = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, b) in expr.bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                let s = expr[start..i].trim();
                if !s.is_empty() {
                    terms.push(s);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = expr[start..].trim();
    if !tail.is_empty() {
        terms.push(tail);
    }
    terms
}

fn resolve_query_token(core: &WorldCore, token: &str) -> Option<ResolvedId> {
    let t = token.trim();
    if t == "*" {
        return Some(ResolvedId::Entity(core.ecs().wildcard()));
    }
    if t.starts_with('(') && t.ends_with(')') {
        let inner = &t[1..t.len() - 1];
        let (rel_s, tgt_s) = inner.split_once(',')?;
        let rel = resolve_query_token(core, rel_s)?.as_entity()?;
        let tgt = resolve_query_token(core, tgt_s)?.as_entity()?;
        return Some(ResolvedId::Pair(rel, tgt));
    }
    if let Some(&idx) = core.comps_by_name.get(t) {
        let c = &core.comps[idx];
        return Some(ResolvedId::Component { cid: c.cid, entity: c.entity });
    }
    let ent = core.lookup_path(t)?;
    Some(core.resolve_entity_id(ent))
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
            let size = core_mut.comps[idx].size;
            if size == 0 || !core_mut.comps[idx].layout_proven || !core_mut.can_borrow(idx, true) {
                return Err(MemberError::NoData);
            }
            let recipe = core_mut.comps[idx].recipe;
            let ensure_fn = core_mut.comps[idx].ensure_mut_ptr;
            let cid = core_mut.comps[idx].cid;
            let comp_entity = core_mut.comps[idx].entity;
            let alloc = core_mut.alloc;
            let ensure = || ensure_fn(core_mut.ecs_mut(), ent, alloc);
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
    pub fn schema_json_in<'a>(self, alloc: Alloc<'a>) -> OwnString<Alloc<'a>> {
        let mut out = OwnString::new_in(alloc);
        self.schema_json_into(&mut out, alloc);
        out
    }

    /// Whether component `name` is marked host-owned ([`HOST_OWNED`]).
    #[must_use]
    pub fn host_owned_in(self, name: &str, _alloc: Alloc<'_>) -> bool {
        let core = self.core.borrow();
        core.comps_by_name
            .get(name)
            .is_some_and(|&idx| core.comps[idx].host_owned)
    }

    /// Components whose metadata lacks a proof for reading or patching values.
    #[must_use]
    pub fn reflection_gaps_in<'a>(self, alloc: Alloc<'a>) -> OwnVec<OwnString<Alloc<'a>>, Alloc<'a>> {
        let mut gaps = OwnVec::new_in(alloc);
        for entry in &self.core.borrow().comps {
            if entry.size != 0 && !entry.layout_proven {
                gaps.push(OwnString::from_str_in(entry.name, alloc));
            }
        }
        gaps
    }

    /// Evaluate a comma-separated ECS query expression and serialize matching rows as JSON.
    #[cfg(feature = "json")]
    pub fn query_json_in<'s, 'a>(
        self,
        expr: &'s str,
        alloc: Alloc<'a>,
    ) -> Result<OwnString<Alloc<'a>>, ReflectError<'s>> {
        if expr.as_bytes().contains(&0) {
            return Err(ReflectError::NulInQuery { expr });
        }
        let core = self.core.borrow();
        let raw_terms = split_query_terms(expr);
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
        let mut out = OwnString::new_in(alloc);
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
                let mut pbuf = OwnString::new_in(alloc);
                core.entity_path_into(parent, &mut pbuf);
                out.json_str(pbuf.as_str());
            }
            out.str(",\"id\":").int(e.raw());
            out.str("}");
        }
        out.str("]}");
        Ok(out)
    }

    /// Serialize entity `path` (`hn.Theme.card`) and its owned + inherited components as JSON.
    #[cfg(feature = "json")]
    pub fn entity_json_in<'s, 'a>(
        self,
        path: &'s str,
        alloc: Alloc<'a>,
    ) -> Result<OwnString<Alloc<'a>>, ReflectError<'s>> {
        let core = self.core.borrow();
        let Some(e) = core.lookup_path(path) else {
            return Err(ReflectError::NoEntity { path });
        };
        let mut out = OwnString::new_in(alloc);
        out.str("{\"name\":");
        let name = core.entity_name(e);
        out.json_str(&name);
        if let Some(parent) = core.parent_of(e) {
            out.str(",\"parent\":");
            let mut pbuf = OwnString::new_in(alloc);
            core.entity_path_into(parent, &mut pbuf);
            out.json_str(pbuf.as_str());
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
        Ok(out)
    }

    /// Patch `component` on entity `path` from JSON and return its updated JSON representation.
    #[cfg(feature = "json")]
    pub fn set_json_in<'s, 'a>(
        self,
        path: &'s str,
        component: &'s str,
        json: &'s str,
        alloc: Alloc<'a>,
    ) -> Result<OwnString<Alloc<'a>>, ReflectError<'s>> {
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
            .map_err(|_| ReflectError::DoesNotFit { component, json })?;
        let (ent, cid, comp_entity, out) = {
            let mut core_mut = self.core.borrow_mut();
            let Some(ent) = core_mut.lookup_path(path) else {
                return Err(ReflectError::NoEntity { path });
            };
            let Some(&idx) = core_mut.comps_by_name.get(component) else {
                return Err(ReflectError::NoComponent { component });
            };
            if core_mut.comps[idx].size == 0 {
                return Err(ReflectError::Tag { path, component });
            }
            let recipe = core_mut.comps[idx].recipe;
            let ensure_fn = core_mut.comps[idx].ensure_mut_ptr;
            let cid = core_mut.comps[idx].cid;
            let comp_entity = core_mut.comps[idx].entity;
            if !core_mut.comps[idx].layout_proven || !core_mut.can_borrow(idx, true) {
                return Err(ReflectError::DoesNotFit { component, json });
            }
            // SAFETY: validation has no destination and cannot write.
            if !unsafe { patch_recipe_value(recipe, None, &parsed) } {
                return Err(ReflectError::DoesNotFit { component, json });
            }
            let w_alloc = core_mut.alloc;
            let ptr = ensure_fn(core_mut.ecs_mut(), ent, w_alloc);
            if ptr.is_null() {
                return Err(ReflectError::DoesNotFit { component, json });
            }
            // SAFETY: the proven registration supplies both recipe and getter.
            // can_borrow and the exclusive guard rule out conflicting access.
            let ok = unsafe { patch_recipe_value(recipe, Some(ptr), &parsed) };
            if !ok {
                return Err(ReflectError::DoesNotFit { component, json });
            }
            let mut out = OwnString::new_in(alloc);
            // SAFETY: the same guard holds the valid patched value in place.
            unsafe { write_recipe_value(recipe, ptr, &mut out) };
            (ent, cid, comp_entity, out)
        };
        WorldCore::fire_observers(
            self.core,
            ent,
            Event::OnSet,
            ResolvedId::Component { cid, entity: comp_entity },
            None,
        );
        Ok(out)
    }

    /// Type schema JSON of component `name`, if registered.
    #[cfg(feature = "json")]
    #[must_use]
    pub fn type_info_json_in<'a>(self, name: &str, alloc: Alloc<'a>) -> Option<OwnString<Alloc<'a>>> {
        let core = self.core.borrow();
        let &idx = core.comps_by_name.get(name)?;
        let c = &core.comps[idx];
        let mut out = OwnString::new_in(alloc);
        if c.size == 0 {
            out.str("null");
        } else {
            write_recipe_schema(c.recipe, &mut out);
        }
        Some(out)
    }

    /// Read scene variable `path` (`tone_term_ground`, `tone_accent`, etc.) as JSON in `alloc`.
    #[cfg(feature = "json")]
    #[must_use]
    pub fn var_json_in<'s>(self, path: &str, alloc: Alloc<'s>) -> Option<OwnString<Alloc<'s>>> {
        let core = self.core.borrow();
        let entry = core.vars.get(path)?;
        if !entry.layout_proven {
            return None;
        }
        let ptr = (entry.ptr_fn)(entry.value.as_ref());
        if ptr.is_null() {
            return None;
        }
        let mut out = OwnString::new_in(alloc);
        // SAFETY: the entry's typed downcast and proven recipe agree. The
        // shared guard keeps the variable in place throughout serialization.
        unsafe { write_recipe_value(entry.recipe, ptr, &mut out) };
        Some(out)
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
