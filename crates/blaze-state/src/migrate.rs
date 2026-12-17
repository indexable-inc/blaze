//! Deterministic automatic CBOR-to-CBOR state migration ([`migrate_auto`]), compact `blaze-tab`
//! LLM migration prompt synthesis ([`build_migration_prompt_tab`]), and strict verification gate
//! ([`verify_synthesized_migration`]) enforcing V2 decoding, domain invariants, and byte-for-byte
//! CBOR determinism.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_cbor::Limits as CborLimits;
use blaze_data::{Int, Map, Value};
use blaze_ids::ContentId;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{String as OwnString, Vec as OwnVec};

use crate::StateError;
use crate::diff::{AutoOp, AutoPlan, BreakingDelta, MigrationPromptSpec, WideningCast};
use crate::plant::StatePlant;
use crate::root::{
    StateRoot, StateSnapshot, decode_snapshot_envelope, encode_snapshot_envelope,
    render_value_tab_pretty,
};
use crate::schema::{PrimTy, StateSchema, StateValueCodec, format_type_desc_iterative};

/// Output of [`migrate_auto`]: canonical V2 [`StateSnapshot`] plus migration telemetry.
pub struct MigratedSnapshot<A: Allocator> {
    pub snapshot: StateSnapshot<A>,
    pub applied_ops: usize,
    pub preserved_unknown_count: usize,
}

impl<A: Allocator + Clone> Clone for MigratedSnapshot<A> {
    fn clone(&self) -> Self {
        Self {
            snapshot: self.snapshot.clone(),
            applied_ops: self.applied_ops,
            preserved_unknown_count: self.preserved_unknown_count,
        }
    }
}

impl<A: Allocator> PartialEq for MigratedSnapshot<A> {
    fn eq(&self, other: &Self) -> bool {
        self.snapshot == other.snapshot
            && self.applied_ops == other.applied_ops
            && self.preserved_unknown_count == other.preserved_unknown_count
    }
}

impl<A: Allocator> Eq for MigratedSnapshot<A> {}

impl<A: Allocator> fmt::Debug for MigratedSnapshot<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MigratedSnapshot")
            .field("snapshot", &self.snapshot)
            .field("applied_ops", &self.applied_ops)
            .field("preserved_unknown_count", &self.preserved_unknown_count)
            .finish()
    }
}

/// Deterministic CBOR-to-CBOR automatic state migration over an [`AutoPlan`].
///
/// Verifies `v1_cbor`'s schema hash matches `plan.from_hash`, executes every [`AutoOp`]
/// iteratively, preserves dropped fields in `preserved_unknown` when requested, and emits a
/// canonical CBOR [`StateSnapshot`] stamped with `plan.to_hash`.
pub fn migrate_auto<A: Allocator + Copy>(
    v1_cbor: &[u8],
    plan: &AutoPlan<A>,
    limits: CborLimits,
    alloc: A,
) -> Result<MigratedSnapshot<A>, StateError> {
    migrate_auto_planted(v1_cbor, plan, limits, alloc, NoPlant)
}

/// [`migrate_auto`] with a planted-bug control seam (rule 43 `dst-not-review`).
pub fn migrate_auto_planted<A: Allocator + Copy>(
    v1_cbor: &[u8],
    plan: &AutoPlan<A>,
    limits: CborLimits,
    alloc: A,
    plant: impl Planted<StatePlant>,
) -> Result<MigratedSnapshot<A>, StateError> {
    let mut env = decode_snapshot_envelope(v1_cbor, None, limits, alloc)?;
    if env.schema_hash != plan.from_hash {
        return Err(StateError::SchemaMismatch {
            found: env.schema_hash,
            wanted: plan.from_hash,
        });
    }

    plan.verify(alloc)?;
    let mut applied_ops = 0usize;
    let mut preserved_unknown_count = 0usize;

    for op in plan.ops.as_slice() {
        apply_auto_op(
            &mut env.value,
            &mut env.preserved_unknown,
            op,
            &mut applied_ops,
            &mut preserved_unknown_count,
            plant,
            alloc,
        )?;
    }

    let snapshot = encode_snapshot_envelope(
        plan.to_hash,
        env.generation,
        env.committed,
        env.value,
        &env.preserved_unknown,
        limits,
        alloc,
    )?;

    Ok(MigratedSnapshot { snapshot, applied_ops, preserved_unknown_count })
}

fn apply_auto_op<A: Allocator + Copy>(
    root: &mut Value<A>,
    preserved_unknown: &mut Map<A>,
    op: &AutoOp<A>,
    applied_ops: &mut usize,
    preserved_unknown_count: &mut usize,
    plant: impl Planted<StatePlant>,
    alloc: A,
) -> Result<(), StateError> {
    match op {
        AutoOp::CopyField { path, src_name, dst_name } => {
            let map = navigate_map_mut(root, path.as_str())?;
            if src_name.as_str() == dst_name.as_str() {
                if !map.contains_key(src_name.as_str()) {
                    return Err(StateError::migration_failed(
                        path.as_str(),
                        "expected field missing during copy",
                    ));
                }
            } else {
                let Some(val) = map.remove(src_name.as_str()) else {
                    return Err(StateError::migration_failed(
                        path.as_str(),
                        "source field missing during copy",
                    ));
                };
                map.insert_new(OwnString::try_from_str_in(dst_name.as_str(), alloc)?, val)
                    .map_err(|_| StateError::migration_failed(dst_name.as_str(), "target occupied"))?;
            }
            *applied_ops += 1;
            Ok(())
        }
        AutoOp::RenameField { path, from, to, widen } => {
            let map = navigate_map_mut(root, path.as_str())?;
            let Some(mut val) = map.remove(from.as_str()) else {
                return Err(StateError::migration_failed(
                    from.as_str(),
                    "renamed_from source field missing in V1 snapshot",
                ));
            };
            if let Some(cast) = widen {
                apply_widening_cast(&mut val, *cast, to.as_str(), alloc)?;
            }
            map.insert_new(OwnString::try_from_str_in(to.as_str(), alloc)?, val)
                .map_err(|_| StateError::migration_failed(to.as_str(), "target occupied"))?;
            *applied_ops += 1;
            Ok(())
        }
        AutoOp::InsertDefault { path, name, value } => {
            let map = navigate_map_mut(root, path.as_str())?;
            map.insert_new(
                OwnString::try_from_str_in(name.as_str(), alloc)?,
                value.copy_in(alloc),
            )
            .map_err(|_| StateError::migration_failed(name.as_str(), "default target occupied"))?;
            *applied_ops += 1;
            Ok(())
        }
        AutoOp::DropField { path, name, preserve_in_unknown } => {
            let map = navigate_map_mut(root, path.as_str())?;
            let removed = map.remove(name.as_str()).ok_or_else(|| {
                StateError::migration_failed(name.as_str(), "missing field during drop")
            })?;
            if *preserve_in_unknown && !plant.has(StatePlant::SkipUnknownPreserve) {
                let dst_unknown = ensure_unknown_map_mut(preserved_unknown, path.as_str(), alloc)?;
                dst_unknown
                    .insert_new(OwnString::try_from_str_in(name.as_str(), alloc)?, removed)
                    .map_err(|_| StateError::migration_failed(name.as_str(), "archive slot occupied"))?;
                *preserved_unknown_count += 1;
            }
            *applied_ops += 1;
            Ok(())
        }
        AutoOp::WidenValue { path, cast } => {
            widen_at_path(root, path.as_str(), *cast, alloc)?;
            *applied_ops += 1;
            Ok(())
        }
        AutoOp::EnumPreserve { .. } => {
            // Additive variants leave the existing representation unchanged.
            *applied_ops += 1;
            Ok(())
        }
    }
}

fn navigate_value_mut<'a, A: Allocator>(
    root: &'a mut Value<A>,
    dotted_path: &str,
) -> Result<&'a mut Value<A>, StateError> {
    if dotted_path.is_empty() {
        return Ok(root);
    }
    let mut cur = root;
    for seg in dotted_path.split('.') {
        if seg.is_empty() {
            continue;
        }
        let Some(map) = cur.as_map_mut() else {
            return Err(StateError::migration_failed(dotted_path, "intermediate value is not a map"));
        };
        let Some(next) = map.get_mut(seg) else {
            return Err(StateError::migration_failed(dotted_path, "missing intermediate key"));
        };
        cur = next;
    }
    Ok(cur)
}

fn navigate_map_mut<'a, A: Allocator>(
    root: &'a mut Value<A>,
    dotted_path: &str,
) -> Result<&'a mut Map<A>, StateError> {
    let val = navigate_value_mut(root, dotted_path)?;
    val.as_map_mut()
        .ok_or_else(|| StateError::migration_failed(dotted_path, "target container is not a map"))
}

fn ensure_unknown_map_mut<'a, A: Allocator + Copy>(
    root: &'a mut Map<A>,
    dotted_path: &str,
    alloc: A,
) -> Result<&'a mut Map<A>, StateError> {
    if dotted_path.is_empty() {
        return Ok(root);
    }
    let mut cur = root;
    for seg in dotted_path.split('.') {
        if seg.is_empty() {
            continue;
        }
        if !cur.contains_key(seg) {
            let _ = cur.insert(
                OwnString::try_from_str_in(seg, alloc)?,
                Value::Map(Map::new_in(alloc)),
            );
        }
        let Some(Value::Map(next)) = cur.get_mut(seg) else {
            return Err(StateError::migration_failed(
                dotted_path,
                "unknown-field slot collided with non-map value",
            ));
        };
        cur = next;
    }
    Ok(cur)
}

fn widen_at_path<A: Allocator + Copy>(
    root: &mut Value<A>,
    path: &str,
    cast: WideningCast,
    alloc: A,
) -> Result<(), StateError> {
    // A path from a verified schema fits within this bound, including the root field.
    const MAX_SEGMENTS: usize = CborLimits::SHIPPED.most_depth;
    let mut segments: OwnVec<&str, A> = OwnVec::new_in(alloc);
    for raw in path.split('.') {
        if raw.is_empty() {
            continue;
        }
        let mut prefix = raw;
        while let Some(shorter) = prefix.strip_suffix("[*]") {
            prefix = shorter;
        }
        let selectors = (raw.len() - prefix.len()) / 3;
        if selectors + usize::from(!prefix.is_empty()) > MAX_SEGMENTS - segments.len() {
            return Err(StateError::WalkLimitExceeded { limit: MAX_SEGMENTS });
        }
        if !prefix.is_empty() {
            segments.try_push(prefix).map_err(|r| StateError::Alloc(r.why))?;
        }
        for _ in 0..selectors {
            segments.try_push("[*]").map_err(|r| StateError::Alloc(r.why))?;
        }
    }

    // Keep one continuation per wildcard instead of queuing all siblings.
    enum Work<'a, A: Allocator, I> {
        Node(&'a mut Value<A>),
        List(core::slice::IterMut<'a, Value<A>>),
        Map(I),
    }
    let mut work = OwnVec::new_in(alloc);
    work.try_push((Work::Node(root), 0usize)).map_err(|r| StateError::Alloc(r.why))?;

    while let Some((task, idx)) = work.pop() {
        let node: &mut Value<A> = match task {
            Work::Node(node) => node,
            Work::List(mut items) => {
                let Some(item) = items.next() else { continue };
                work.try_push((Work::List(items), idx)).map_err(|r| StateError::Alloc(r.why))?;
                item
            }
            Work::Map(mut entries) => {
                let Some((_, item)) = Iterator::next(&mut entries) else { continue };
                work.try_push((Work::Map(entries), idx)).map_err(|r| StateError::Alloc(r.why))?;
                item
            }
        };
        let Some(&seg) = segments.get(idx) else {
            apply_widening_cast(node, cast, path, alloc)?;
            continue;
        };
        if seg == "?" {
            if !node.is_null() {
                work.try_push((Work::Node(node), idx + 1)).map_err(|r| StateError::Alloc(r.why))?;
            }
        } else if seg == "[*]" {
            let Some(list) = node.as_list_mut() else {
                return Err(StateError::migration_failed(path, "expected list for [*] widening"));
            };
            work.try_push((Work::List(list.as_mut_slice().iter_mut()), idx + 1))
                .map_err(|r| StateError::Alloc(r.why))?;
        } else if seg == "*" {
            let Some(map) = node.as_map_mut() else {
                return Err(StateError::migration_failed(path, "expected map for .* widening"));
            };
            work.try_push((Work::Map(map.values_mut()), idx + 1))
                .map_err(|r| StateError::Alloc(r.why))?;
        } else {
            let Some(map) = node.as_map_mut() else {
                return Err(StateError::migration_failed(path, "expected map while navigating path"));
            };
            let Some(child) = map.get_mut(seg) else {
                return Err(StateError::migration_failed(path, "missing field for widening"));
            };
            work.try_push((Work::Node(child), idx + 1)).map_err(|r| StateError::Alloc(r.why))?;
        }
    }
    Ok(())
}

fn apply_widening_cast<A: Allocator + Copy>(
    val: &mut Value<A>,
    cast: WideningCast,
    path: &str,
    alloc: A,
) -> Result<(), StateError> {
    match cast {
        WideningCast::IntWiden { from, to }
        | WideningCast::WrapOptionIntWiden { from, to } => {
            validate_int_fits_prim(val, from, path)?;
            validate_int_fits_prim(val, to, path)?;
            // The signed 128-bit codec uses LE bytes outside the i64 range, even
            // for positive values that fit in a CBOR unsigned integer.
            if to == PrimTy::I128 {
                let cursor = blaze_data::Cursor::root(val, alloc);
                let widened = i128::decode_state_value(&cursor)?;
                *val = widened.encode_state_value(alloc)?;
            }
            Ok(())
        }
        WideningCast::FloatWiden | WideningCast::WrapOptionFloatWiden => {
            let cursor = blaze_data::Cursor::root(val, alloc);
            f32::decode_state_value(&cursor)?;
            Ok(())
        }
        WideningCast::WrapOption => {
            if val.is_null() {
                return Err(StateError::migration_failed(path, "null cannot represent Some(value)"));
            }
            Ok(())
        }
    }
}

fn validate_int_fits_prim<A: Allocator>(
    val: &Value<A>,
    target: PrimTy,
    path: &str,
) -> Result<(), StateError> {
    let Some(n) = val.as_int() else {
        if matches!(target, PrimTy::U128 | PrimTy::I128) && val.as_bytes().is_some_and(|b| b.len() == 16) {
            return Ok(());
        }
        return Err(StateError::migration_failed(path, "expected integer for numeric widening"));
    };
    let fits = match target {
        PrimTy::U8 => n.as_u64().is_some_and(|v| u8::try_from(v).is_ok()),
        PrimTy::U16 => n.as_u64().is_some_and(|v| u16::try_from(v).is_ok()),
        PrimTy::U32 => n.as_u64().is_some_and(|v| u32::try_from(v).is_ok()),
        PrimTy::U64 | PrimTy::U128 => n.as_u64().is_some(),
        PrimTy::Usize => n.as_u64().is_some_and(|v| usize::try_from(v).is_ok()),
        PrimTy::I8 => n.as_i64().is_some_and(|v| i8::try_from(v).is_ok()),
        PrimTy::I16 => n.as_i64().is_some_and(|v| i16::try_from(v).is_ok()),
        PrimTy::I32 => n.as_i64().is_some_and(|v| i32::try_from(v).is_ok()),
        PrimTy::I64 => n.as_i64().is_some(),
        PrimTy::I128 => true,
        PrimTy::Isize => n.as_i64().is_some_and(|v| isize::try_from(v).is_ok()),
        PrimTy::Bool
        | PrimTy::Char
        | PrimTy::F32
        | PrimTy::F64
        | PrimTy::Str
        | PrimTy::Bytes => false,
    };
    if fits {
        Ok(())
    } else {
        Err(StateError::migration_failed(path, "integer value out of target range"))
    }
}

/// Build a compact, token-efficient `blaze-tab` prompt payload containing old schema, new schema,
/// exact breaking diff table, and bounded sample rows from `live_sample` so an LLM can synthesize
/// `#[blaze::pure] fn migrate(old: V1) -> Result<V2, StateError>`.
pub fn build_migration_prompt_tab<A: Allocator + Copy>(
    spec: &MigrationPromptSpec<A>,
    live_sample: &Value<A>,
    max_sample_rows: usize,
    alloc: A,
) -> Result<OwnString<A>, StateError> {
    let mut doc = Map::new_in(alloc);

    let _ = doc.insert(
        OwnString::try_from_str_in("target_signature", alloc)?,
        Value::Text(OwnString::try_from_str_in(
            "#[blaze::pure] fn migrate(old: V1) -> Result<V2, StateError>",
            alloc,
        )?),
    );
    let _ = doc.insert(
        OwnString::try_from_str_in("auto_ops_count", alloc)?,
        Value::Int(Int::from_u64(u64::try_from(spec.auto_ops_count).unwrap_or(u64::MAX))),
    );
    let _ = doc.insert(
        OwnString::try_from_str_in("from_schema", alloc)?,
        spec.from_schema.to_value(alloc)?,
    );
    let _ = doc.insert(
        OwnString::try_from_str_in("to_schema", alloc)?,
        spec.to_schema.to_value(alloc)?,
    );

    let mut steps = 0usize;
    let mut breaking_rows = OwnVec::try_with_capacity_in(spec.breaking.len().min(64), alloc)?;
    for delta in spec.breaking.as_slice() {
        let mut row = Map::new_in(alloc);
        match delta {
            BreakingDelta::AddedRequiredFieldNoDefault { path, ty } => {
                let _ = row.insert(
                    OwnString::try_from_str_in("kind", alloc)?,
                    Value::Text(OwnString::try_from_str_in("added_required_no_default", alloc)?),
                );
                let _ = row.insert(
                    OwnString::try_from_str_in("path", alloc)?,
                    Value::Text(OwnString::try_from_str_in(path.as_str(), alloc)?),
                );
                let detail = format_type_desc_iterative(ty, &mut steps, alloc)?;
                let _ = row.insert(OwnString::try_from_str_in("detail", alloc)?, Value::Text(detail));
            }
            BreakingDelta::IncompatibleTypeChange { path, old_ty, new_ty } => {
                let _ = row.insert(
                    OwnString::try_from_str_in("kind", alloc)?,
                    Value::Text(OwnString::try_from_str_in("incompatible_type", alloc)?),
                );
                let _ = row.insert(
                    OwnString::try_from_str_in("path", alloc)?,
                    Value::Text(OwnString::try_from_str_in(path.as_str(), alloc)?),
                );
                let old_s = format_type_desc_iterative(old_ty, &mut steps, alloc)?;
                let new_s = format_type_desc_iterative(new_ty, &mut steps, alloc)?;
                let mut detail = OwnString::try_from_str_in(old_s.as_str(), alloc)?;
                detail.try_push_str(" -> ")?;
                detail.try_push_str(new_s.as_str())?;
                let _ = row.insert(OwnString::try_from_str_in("detail", alloc)?, Value::Text(detail));
            }
            BreakingDelta::NarrowingConversion { path, old_prim, new_prim } => {
                let _ = row.insert(
                    OwnString::try_from_str_in("kind", alloc)?,
                    Value::Text(OwnString::try_from_str_in("narrowing_conversion", alloc)?),
                );
                let _ = row.insert(
                    OwnString::try_from_str_in("path", alloc)?,
                    Value::Text(OwnString::try_from_str_in(path.as_str(), alloc)?),
                );
                let mut detail = OwnString::try_from_str_in(old_prim.name(), alloc)?;
                detail.try_push_str(" -> ")?;
                detail.try_push_str(new_prim.name())?;
                let _ = row.insert(OwnString::try_from_str_in("detail", alloc)?, Value::Text(detail));
            }
            BreakingDelta::RemovedEnumVariant { path, variant } => {
                let _ = row.insert(
                    OwnString::try_from_str_in("kind", alloc)?,
                    Value::Text(OwnString::try_from_str_in("removed_enum_variant", alloc)?),
                );
                let _ = row.insert(
                    OwnString::try_from_str_in("path", alloc)?,
                    Value::Text(OwnString::try_from_str_in(path.as_str(), alloc)?),
                );
                let _ = row.insert(
                    OwnString::try_from_str_in("detail", alloc)?,
                    Value::Text(OwnString::try_from_str_in(variant.as_str(), alloc)?),
                );
            }
            BreakingDelta::AmbiguousRenameOrSplit { path, removed, added } => {
                let _ = row.insert(
                    OwnString::try_from_str_in("kind", alloc)?,
                    Value::Text(OwnString::try_from_str_in("ambiguous_rename_or_split", alloc)?),
                );
                let _ = row.insert(
                    OwnString::try_from_str_in("path", alloc)?,
                    Value::Text(OwnString::try_from_str_in(path.as_str(), alloc)?),
                );
                let mut detail = OwnString::try_from_str_in("removed:[", alloc)?;
                for (i, r) in removed.as_slice().iter().enumerate() {
                    if i > 0 {
                        detail.try_push(',')?;
                    }
                    detail.try_push_str(r.as_str())?;
                }
                detail.try_push_str("] added:[")?;
                for (i, a) in added.as_slice().iter().enumerate() {
                    if i > 0 {
                        detail.try_push(',')?;
                    }
                    detail.try_push_str(a.as_str())?;
                }
                detail.try_push(']')?;
                let _ = row.insert(OwnString::try_from_str_in("detail", alloc)?, Value::Text(detail));
            }
        }
        breaking_rows
            .try_push(Value::Map(row))
            .map_err(|r| StateError::Alloc(r.why))?;
    }
    let _ = doc.insert(
        OwnString::try_from_str_in("breaking_deltas", alloc)?,
        Value::List(breaking_rows),
    );

    let sampled = truncate_sample_value(live_sample, max_sample_rows, alloc)?;
    let _ = doc.insert(OwnString::try_from_str_in("sample_state", alloc)?, sampled);

    render_value_tab_pretty(&Value::Map(doc), alloc)
}

enum SampleFrame<'a, A: Allocator> {
    List { src: &'a [Value<A>], next: usize, out: OwnVec<Value<A>, A>, limit: usize },
    Map { src: &'a Map<A>, next: usize, out: Map<A>, cur_key: Option<&'a str> },
}

/// Iteratively copy `value` while capping every list to at most `max_rows` items (zero recursion).
fn truncate_sample_value<A: Allocator + Copy>(
    value: &Value<A>,
    max_rows: usize,
    alloc: A,
) -> Result<Value<A>, StateError> {
    let mut stack: OwnVec<SampleFrame<'_, A>, A> = OwnVec::new_in(alloc);
    let mut pending: Option<&Value<A>> = Some(value);
    let mut finished: Option<Value<A>> = None;

    loop {
        if let Some(cur) = pending.take() {
            match cur {
                Value::Null => finished = Some(Value::Null),
                Value::Bool(b) => finished = Some(Value::Bool(*b)),
                Value::Int(n) => finished = Some(Value::Int(*n)),
                Value::Float(f) => finished = Some(Value::Float(*f)),
                Value::Text(s) => {
                    finished = Some(Value::Text(OwnString::try_from_str_in(s.as_str(), alloc)?));
                }
                Value::Bytes(b) => {
                    let mut copy = OwnVec::try_with_capacity_in(b.len(), alloc)?;
                    copy.try_extend_from_slice(b.as_slice())?;
                    finished = Some(Value::Bytes(copy));
                }
                Value::List(items) => {
                    let take = items.len().min(max_rows);
                    stack
                        .try_push(SampleFrame::List {
                            src: items.as_slice(),
                            next: 0,
                            out: OwnVec::try_with_capacity_in(take.min(64), alloc)?,
                            limit: take,
                        })
                        .map_err(|r| StateError::Alloc(r.why))?;
                }
                Value::Map(map) => {
                    stack
                        .try_push(SampleFrame::Map {
                            src: map,
                            next: 0,
                            out: Map::with_capacity_in(map.len().min(64), alloc),
                            cur_key: None,
                        })
                        .map_err(|r| StateError::Alloc(r.why))?;
                }
            }
        }

        if let Some(val) = finished.take() {
            let Some(top) = stack.last_mut() else {
                return Ok(val);
            };
            match top {
                SampleFrame::List { out, .. } => {
                    out.try_push(val).map_err(|r| StateError::Alloc(r.why))?;
                }
                SampleFrame::Map { out, cur_key, .. } => {
                    if let Some(k) = cur_key.take() {
                        let _ = out.insert(OwnString::try_from_str_in(k, alloc)?, val);
                    }
                }
            }
        }

        let Some(top) = stack.last_mut() else {
            return Ok(Value::Null);
        };
        match top {
            SampleFrame::List { src, next, limit, .. } => {
                if *next < *limit {
                    let item = src.get(*next).ok_or_else(|| {
                        StateError::invalid_phase("sample list limit exceeds its length")
                    })?;
                    *next += 1;
                    pending = Some(item);
                } else if let Some(SampleFrame::List { out, .. }) = stack.pop() {
                    finished = Some(Value::List(out));
                }
            }
            SampleFrame::Map { src, next, cur_key, .. } => {
                // Pretty TAB emits sorted keys. Copy in that order so each insertion
                // appends to the map index even for reverse-ordered source keys.
                if let Some((k, v)) = src.sorted_at(*next) {
                    *next += 1;
                    *cur_key = Some(k);
                    pending = Some(v);
                } else if let Some(SampleFrame::Map { out, .. }) = stack.pop() {
                    finished = Some(Value::Map(out));
                }
            }
        }
    }
}

/// Verified result of executing a synthesized `V1 -> V2` migration function.
pub struct VerifiedMigration<V2: StateSchema, A: Allocator> {
    pub state: V2,
    pub snapshot: StateSnapshot<A>,
    pub cbor_digest: ContentId,
}

impl<V2: StateSchema + fmt::Debug, A: Allocator> fmt::Debug for VerifiedMigration<V2, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedMigration")
            .field("state", &self.state)
            .field("snapshot", &self.snapshot)
            .field("cbor_digest", &self.cbor_digest)
            .finish()
    }
}

/// Strict verification gate executed on ANY synthesized `V1 -> V2` migration before live swap:
///
/// 1. Executes `migrate_fn` on a validated snapshot of live `V1` CBOR bytes (never mutates live `V1`).
/// 2. Strictly decodes the output as `V2` (verifying `V2::SCHEMA_HASH` and `V2::from_state_value`).
/// 3. Runs `V2::check_invariants()`.
/// 4. Executes a second independent invocation of `migrate_fn` and re-encodes `V2` twice as
///    canonical CBOR, refusing any non-determinism or non-canonical bytes with
///    [`StateError::NonDeterministicMigration`].
pub fn verify_synthesized_migration<V2: StateSchema, A: Allocator + Copy>(
    v1_cbor: &[u8],
    migrate_fn: impl FnMut(&[u8], A) -> Result<OwnVec<u8, A>, StateError>,
    limits: CborLimits,
    alloc: A,
) -> Result<VerifiedMigration<V2, A>, StateError> {
    verify_synthesized_migration_planted(v1_cbor, migrate_fn, limits, alloc, NoPlant)
}

/// [`verify_synthesized_migration`] with a planted-bug control seam (rule 43 `dst-not-review`).
pub fn verify_synthesized_migration_planted<V2: StateSchema, A: Allocator + Copy>(
    v1_cbor: &[u8],
    mut migrate_fn: impl FnMut(&[u8], A) -> Result<OwnVec<u8, A>, StateError>,
    limits: CborLimits,
    alloc: A,
    plant: impl Planted<StatePlant>,
) -> Result<VerifiedMigration<V2, A>, StateError> {
    // Validate the bounded input before invoking user code. Both runs borrow the
    // same immutable bytes, so a callback cannot mutate the source snapshot.
    let source = decode_snapshot_envelope(v1_cbor, None, limits, alloc)?;
    let out_run1 = migrate_fn(v1_cbor, alloc)?;
    if out_run1.len() > limits.most_bytes {
        return Err(StateError::SnapshotTooLarge {
            len: out_run1.len(),
            limit: limits.most_bytes,
        });
    }

    // Strict V2 decode + schema hash verification + V2::check_invariants().
    let root_v2 = StateRoot::<V2, A>::restore_cbor(out_run1.as_slice(), limits, alloc)?;
    if root_v2.generation() != source.generation || root_v2.committed() != source.committed {
        return Err(StateError::migration_failed("", "migration changed snapshot provenance"));
    }
    for (key, archived) in source.preserved_unknown.iter() {
        if root_v2.preserved_unknown().get(key) != Some(archived) {
            return Err(StateError::migration_failed(key, "migration lost archived state"));
        }
    }
    let snap1 = root_v2.snapshot_cbor(limits)?;

    if !plant.has(StatePlant::SkipCborDeterminismCheck) {
        // Second independent execution must match byte-for-byte.
        let out_run2 = migrate_fn(v1_cbor, alloc)?;
        if out_run1.as_slice() != out_run2.as_slice() {
            return Err(StateError::non_deterministic(
                "synthesized migration produced different bytes across two runs",
            ));
        }

        // Canonical CBOR double-encode must match both itself and the emitted migration output.
        let snap2 = root_v2.snapshot_cbor(limits)?;
        if snap1.cbor.as_slice() != snap2.cbor.as_slice()
            || out_run1.as_slice() != snap1.cbor.as_slice()
        {
            return Err(StateError::non_deterministic(
                "synthesized migration output is not canonical deterministic CBOR",
            ));
        }
    }

    let cbor_digest = snap1.digest;
    let state = root_v2.into_inner();
    Ok(VerifiedMigration { state, snapshot: snap1, cbor_digest })
}
