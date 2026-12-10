//! Full deterministic binary snapshot **save AND restore** for [`crate::World`].
//!
//! Round-trips:
//! - Live non-builtin entities (preserving exact entity names and `Prefab` tags),
//! - Singletons,
//! - Dense archetype components (with `changed_tick`, `CanToggle` enabled bits, and encoded payloads),
//! - `Sparse` components (with `changed_tick`, `CanToggle` enabled bits, and encoded payloads),
//! - Archetype & `DontFragment` sparse tags,
//! - Archetype & `DontFragment` sparse pairs (`ChildOf`, `IsA`, `SlotOf`, `OneOf`, `Union`, custom),
//! - Data-bearing `(Component, Target)` pairs,
//! - Non-fragmenting Flecs 4.2 `Parent` hierarchies (remapping entity IDs and recomputing
//!   `ParentDepth` and parent-children indices!),
//! - Component traits (`OnInstantiate`, `Sparse`, `CanToggle`).
//!
//! Zero `unsafe`, zero `<A: Allocator>`, zero ambient I/O.

use blaze_own::cap::{FlatMap as CapFlatMap, Vec as CapVec};
use blaze_own::{Alloc, DropWith};

use super::error::EcsError;
use super::guarded::{dismiss, guard};
use super::id::{
    Builtins, ComponentId, Entity, Id, OnInstantiate, Parent, u32_to_usize, usize_to_u32,
};
use super::world::World;

/// Binary snapshot format magic header (`BECS0001`).
pub const SNAPSHOT_MAGIC: &[u8; 8] = b"BECS0001";
const SNAPSHOT_VERSION: u32 = 1;

// Entity ref encoding: 0 = NULL, 1..=N = user entity index (1-based), 0x8000_0000 | idx = builtin
const BUILTIN_FLAG: u32 = 0x8000_0000;

fn builtin_list(b: Builtins) -> [Entity; 27] {
    [
        b.child_of,
        b.is_a,
        b.prefab,
        b.wildcard,
        b.any,
        b.exclusive,
        b.transitive,
        b.symmetric,
        b.on_delete_cascade,
        b.dont_fragment,
        b.ordered_children,
        b.traversable,
        b.acyclic,
        b.slot_of,
        b.sparse,
        b.can_toggle,
        b.one_of,
        b.union_rel,
        b.with_trait,
        b.on_delete_target,
        b.remove_policy,
        b.delete_policy,
        b.panic_policy,
        b.on_instantiate,
        b.inst_copy,
        b.inst_inherit,
        b.inst_dont_inherit,
    ]
}

fn encode_entity_ref(
    entity: Entity,
    builtins: &[Entity; 27],
    user_map: &CapFlatMap<Entity, u32>,
) -> u32 {
    if entity.is_null() {
        return 0;
    }
    for (i, &b) in builtins.iter().enumerate() {
        if b == entity {
            return BUILTIN_FLAG | usize_to_u32(i).unwrap_or(0);
        }
    }
    user_map.get(&entity).copied().unwrap_or(0)
}

fn decode_entity_ref(
    code: u32,
    builtins: &[Entity; 27],
    user_entities: &[Entity],
) -> Result<Entity, EcsError> {
    if code == 0 {
        return Ok(Entity::NULL);
    }
    if (code & BUILTIN_FLAG) != 0 {
        let idx = u32_to_usize(code & !BUILTIN_FLAG);
        return builtins
            .get(idx)
            .copied()
            .ok_or(EcsError::InvalidSnapshot { reason: "unknown builtin entity index" });
    }
    let idx = u32_to_usize(code.saturating_sub(1));
    user_entities
        .get(idx)
        .copied()
        .ok_or(EcsError::InvalidSnapshot { reason: "entity index out of bounds" })
}

struct BinWriter<'a> {
    out: &'a mut CapVec<u8>,
}

impl BinWriter<'_> {
    fn u8(&mut self, v: u8) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.out.try_push(v).map_err(|r| EcsError::Alloc(r.why))
    }

    fn u32(&mut self, v: u32) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.out.try_extend_from_slice(&v.to_le_bytes()).map_err(EcsError::Alloc)
    }

    fn u64(&mut self, v: u64) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.out.try_extend_from_slice(&v.to_le_bytes()).map_err(EcsError::Alloc)
    }

    fn bytes(&mut self, data: &[u8]) -> Result<(), EcsError> using alloc: Alloc<'_> {
        let len = usize_to_u32(data.len())
            .ok_or(EcsError::InvalidSnapshot { reason: "byte slice exceeds u32" })?;
        self.u32(len)?;
        self.out.try_extend_from_slice(data).map_err(EcsError::Alloc)
    }

    fn str(&mut self, s: &str) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.bytes(s.as_bytes())
    }
}

struct BinReader<'b> {
    buf: &'b [u8],
    pos: usize,
}

impl<'b> BinReader<'b> {
    fn new(buf: &'b [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'b [u8], EcsError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or(EcsError::InvalidSnapshot { reason: "snapshot offset overflow" })?;
        let slice = self
            .buf
            .get(self.pos..end)
            .ok_or(EcsError::InvalidSnapshot { reason: "unexpected EOF in snapshot" })?;
        self.pos = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, EcsError> {
        let b = self.take(1)?;
        b.first().copied().ok_or(EcsError::InvalidSnapshot { reason: "EOF reading u8" })
    }

    fn u32(&mut self) -> Result<u32, EcsError> {
        let b = self.take(4)?;
        let arr: [u8; 4] = b
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "EOF reading u32" })?;
        Ok(u32::from_le_bytes(arr))
    }

    fn u64(&mut self) -> Result<u64, EcsError> {
        let b = self.take(8)?;
        let arr: [u8; 8] = b
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "EOF reading u64" })?;
        Ok(u64::from_le_bytes(arr))
    }

    fn bytes(&mut self) -> Result<&'b [u8], EcsError> {
        let len = u32_to_usize(self.u32()?);
        self.take(len)
    }

    fn str(&mut self) -> Result<&'b str, EcsError> {
        let raw = self.bytes()?;
        core::str::from_utf8(raw)
            .map_err(|_| EcsError::InvalidSnapshot { reason: "invalid utf-8 in snapshot" })
    }
}

/// Serialize `world` into a deterministic self-contained binary snapshot.
pub(crate) fn save_world_snapshot(world: &World<'_>) -> Result<CapVec<u8>, EcsError>
using alloc: Alloc<'_> {
    let builtins = builtin_list(world.builtins());
    let mut user_entities = guard(CapVec::<Entity>::new(), alloc);
    let mut user_map = guard(CapFlatMap::<Entity, u32>::new(), alloc);

    for slot_idx in 0..world.slot_capacity() {
        let Some(slot_u32) = usize_to_u32(slot_idx) else { break };
        let Some(ent) = world.entity_by_slot(slot_u32) else { continue };
        if builtins.contains(&ent) {
            continue;
        }
        let code = usize_to_u32(user_entities.0.len().saturating_add(1))
            .ok_or(EcsError::EntityCapacityExceeded)?;
        user_entities.0.try_push(ent).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = user_map.0.try_insert(ent, code).map_err(|r| EcsError::Alloc(r.why))?;
    }

    let mut out = guard(CapVec::<u8>::new(), alloc);
    out.0.try_extend_from_slice(SNAPSHOT_MAGIC)?;
    {
        let mut w = BinWriter { out: &mut out.0 };
        w.u32(SNAPSHOT_VERSION)?;
        w.u64(world.tick())?;

        // Section 1: Component traits metadata (`name`, `on_instantiate`, `is_sparse`, `can_toggle`).
        let comps = world.components();
        let comp_count = usize_to_u32(comps.len()).ok_or(EcsError::ComponentCapacityExceeded)?;
        w.u32(comp_count)?;
        for meta in comps {
            w.str(meta.name())?;
            let inst_tag: u8 = match meta.on_instantiate {
                OnInstantiate::Copy => 0,
                OnInstantiate::Inherit => 1,
                OnInstantiate::DontInherit => 2,
            };
            w.u8(inst_tag)?;
            w.u8(u8::from(meta.is_sparse))?;
            w.u8(u8::from(meta.can_toggle))?;
        }

        // Section 2: User entities & optional names.
        let ent_count =
            usize_to_u32(user_entities.0.len()).ok_or(EcsError::EntityCapacityExceeded)?;
        w.u32(ent_count)?;
        for &ent in user_entities.0.as_slice() {
            match world.entity_name(ent) {
                Some(name) => {
                    w.u8(1)?;
                    w.str(name)?;
                }
                None => w.u8(0)?,
            }
        }

        // Section 3: Dense archetype components (excluding `Parent` & `ParentDepth`, saved in Section 7).
        let parent_cid = world.component_id::<Parent>();
        let depth_cid = world.component_id::<super::id::ParentDepth>();
        let mut payload = guard(CapVec::<u8>::new(), alloc);
        let mut dense_records = guard(CapVec::<(u32, ComponentId, u64, bool, usize, usize)>::new(), alloc);
        let mut dense_blob = guard(CapVec::<u8>::new(), alloc);

        for table in world.tables() {
            let ents = table.entities();
            for (row, &ent) in ents.iter().enumerate() {
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0);
                if ent_code == 0 {
                    continue;
                }
                for col_entry in table.columns.as_slice() {
                    if Some(col_entry.id) == parent_cid || Some(col_entry.id) == depth_cid {
                        continue;
                    }
                    payload.0.clear();
                    if col_entry.col.encode_row(table.id(), row, col_entry.id, &mut payload.0)? {
                        let start = dense_blob.0.len();
                        dense_blob.0.try_extend_from_slice(payload.0.as_slice())?;
                        let end = dense_blob.0.len();
                        dense_records
                            .0
                            .try_push((
                                ent_code,
                                col_entry.id,
                                col_entry.col.changed_tick(row),
                                col_entry.col.is_row_enabled(row),
                                start,
                                end,
                            ))
                            .map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }
        w.u32(usize_to_u32(dense_records.0.len()).ok_or(EcsError::EntityCapacityExceeded)?)?;
        for &(ent_code, cid, tick, enabled, start, end) in dense_records.0.as_slice() {
            let name = world.component_meta(cid).map_or("", |m| m.name());
            w.u32(ent_code)?;
            w.str(name)?;
            w.u64(tick)?;
            w.u8(u8::from(enabled))?;
            w.bytes(dense_blob.0.as_slice().get(start..end).unwrap_or(&[]))?;
        }

        // Section 4: Sparse components.
        let mut sparse_records =
            guard(CapVec::<(u32, ComponentId, u64, bool, usize, usize)>::new(), alloc);
        let mut sparse_blob = guard(CapVec::<u8>::new(), alloc);
        for (&cid, col) in world.sparse_component_entries() {
            for &ent in col.entities() {
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0);
                if ent_code == 0 {
                    continue;
                }
                payload.0.clear();
                if col.encode_entity(ent, cid, &mut payload.0)? {
                    let start = sparse_blob.0.len();
                    sparse_blob.0.try_extend_from_slice(payload.0.as_slice())?;
                    let end = sparse_blob.0.len();
                    sparse_records
                        .0
                        .try_push((
                            ent_code,
                            cid,
                            col.entity_changed_tick(ent),
                            col.is_entity_enabled(ent),
                            start,
                            end,
                        ))
                        .map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        w.u32(usize_to_u32(sparse_records.0.len()).ok_or(EcsError::EntityCapacityExceeded)?)?;
        for &(ent_code, cid, tick, enabled, start, end) in sparse_records.0.as_slice() {
            let name = world.component_meta(cid).map_or("", |m| m.name());
            w.u32(ent_code)?;
            w.str(name)?;
            w.u64(tick)?;
            w.u8(u8::from(enabled))?;
            w.bytes(sparse_blob.0.as_slice().get(start..end).unwrap_or(&[]))?;
        }

        // Section 5: Tags (archetype + sparse DontFragment tags).
        let mut tag_records = guard(CapVec::<(u32, u32)>::new(), alloc);
        for table in world.tables() {
            for &ent in table.entities() {
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0);
                if ent_code == 0 {
                    continue;
                }
                for &id in table.archetype() {
                    if let Id::Tag(tag) = id {
                        let tag_code = encode_entity_ref(tag, &builtins, &user_map.0);
                        if tag_code != 0 {
                            tag_records
                                .0
                                .try_push((ent_code, tag_code))
                                .map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                }
            }
        }
        for (&tag, set) in world.sparse_tag_entries() {
            let tag_code = encode_entity_ref(tag, &builtins, &user_map.0);
            if tag_code == 0 {
                continue;
            }
            for &ent in set.as_slice() {
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0);
                if ent_code != 0 {
                    tag_records
                        .0
                        .try_push((ent_code, tag_code))
                        .map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        w.u32(usize_to_u32(tag_records.0.len()).ok_or(EcsError::EntityCapacityExceeded)?)?;
        for &(e_code, t_code) in tag_records.0.as_slice() {
            w.u32(e_code)?;
            w.u32(t_code)?;
        }

        // Section 6: Pairs (archetype + sparse DontFragment pairs).
        let mut pair_records = guard(CapVec::<(u32, u32, u32)>::new(), alloc);
        for table in world.tables() {
            for &ent in table.entities() {
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0);
                if ent_code == 0 {
                    continue;
                }
                for &id in table.archetype() {
                    if let Id::Pair(rel, tgt) = id {
                        let r_code = encode_entity_ref(rel, &builtins, &user_map.0);
                        let t_code = encode_entity_ref(tgt, &builtins, &user_map.0);
                        if r_code != 0 && t_code != 0 {
                            pair_records
                                .0
                                .try_push((ent_code, r_code, t_code))
                                .map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                }
            }
        }
        for (&(ent, rel), targets) in world.sparse_pair_entries() {
            let ent_code = encode_entity_ref(ent, &builtins, &user_map.0);
            let r_code = encode_entity_ref(rel, &builtins, &user_map.0);
            if ent_code == 0 || r_code == 0 {
                continue;
            }
            for &tgt in targets.as_slice() {
                let t_code = encode_entity_ref(tgt, &builtins, &user_map.0);
                if t_code != 0 {
                    pair_records
                        .0
                        .try_push((ent_code, r_code, t_code))
                        .map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        // Sort `ChildOf` pairs first so `OneOf` target-parent constraints validate cleanly on restore!
        let child_of_code = encode_entity_ref(world.child_of(), &builtins, &user_map.0);
        pair_records
            .0
            .as_mut_slice()
            .sort_unstable_by_key(|&(e, r, t)| (r != child_of_code, r, e, t));
        w.u32(usize_to_u32(pair_records.0.len()).ok_or(EcsError::EntityCapacityExceeded)?)?;
        for &(e_code, r_code, t_code) in pair_records.0.as_slice() {
            w.u32(e_code)?;
            w.u32(r_code)?;
            w.u32(t_code)?;
        }

        // Section 7: Flecs 4.2 `Parent` hierarchy links (`(child, parent)` in depth-ascending order).
        let mut parent_links = guard(CapVec::<(u32, u32, u32)>::new(), alloc);
        for &ent in user_entities.0.as_slice() {
            if let Ok(Some(parent)) = world.parent_component_of(ent) {
                let c_code = encode_entity_ref(ent, &builtins, &user_map.0);
                let p_code = encode_entity_ref(parent, &builtins, &user_map.0);
                let depth = world.parent_depth_of(ent).unwrap_or(0);
                if c_code != 0 && p_code != 0 {
                    parent_links
                        .0
                        .try_push((depth, c_code, p_code))
                        .map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        parent_links.0.as_mut_slice().sort_unstable_by_key(|&(d, c, _)| (d, c));
        w.u32(usize_to_u32(parent_links.0.len()).ok_or(EcsError::EntityCapacityExceeded)?)?;
        for &(_, c_code, p_code) in parent_links.0.as_slice() {
            w.u32(c_code)?;
            w.u32(p_code)?;
        }

        // Section 8: Data-bearing `(Component, Target)` pairs.
        let mut dp_records =
            guard(CapVec::<(u32, ComponentId, u32, u64, bool, usize, usize)>::new(), alloc);
        let mut dp_blob = guard(CapVec::<u8>::new(), alloc);
        for (&(cid, tgt), col) in world.pair_data_entries() {
            let tgt_code = encode_entity_ref(tgt, &builtins, &user_map.0);
            if tgt_code == 0 {
                continue;
            }
            for &ent in col.entities() {
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0);
                if ent_code == 0 {
                    continue;
                }
                payload.0.clear();
                if col.encode_entity(ent, cid, &mut payload.0)? {
                    let start = dp_blob.0.len();
                    dp_blob.0.try_extend_from_slice(payload.0.as_slice())?;
                    let end = dp_blob.0.len();
                    dp_records
                        .0
                        .try_push((
                            ent_code,
                            cid,
                            tgt_code,
                            col.entity_changed_tick(ent),
                            col.is_entity_enabled(ent),
                            start,
                            end,
                        ))
                        .map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        w.u32(usize_to_u32(dp_records.0.len()).ok_or(EcsError::EntityCapacityExceeded)?)?;
        for &(e_code, cid, t_code, tick, enabled, start, end) in dp_records.0.as_slice() {
            let name = world.component_meta(cid).map_or("", |m| m.name());
            w.u32(e_code)?;
            w.str(name)?;
            w.u32(t_code)?;
            w.u64(tick)?;
            w.u8(u8::from(enabled))?;
            w.bytes(dp_blob.0.as_slice().get(start..end).unwrap_or(&[]))?;
        }
    }

    Ok(dismiss(out))
}

/// Restore snapshot bytes into `world` (which must already have the serialized component types
/// registered with codecs or reflection). Clears any existing non-builtin entities first.
pub(crate) fn restore_world_snapshot<'a>(
    world: &mut World<'a>,
    bytes: &[u8],
) -> Result<(), EcsError>
using alloc: Alloc<'a> {
    let mut r = BinReader::new(bytes);
    let magic = r.take(8)?;
    if magic != SNAPSHOT_MAGIC {
        return Err(EcsError::InvalidSnapshot { reason: "bad snapshot magic" });
    }
    let version = r.u32()?;
    if version != SNAPSHOT_VERSION {
        return Err(EcsError::InvalidSnapshot { reason: "unsupported snapshot version" });
    }
    let saved_tick = r.u64()?;

    // Despawn all existing user entities so restore starts from a clean slate while preserving
    // registered component metadata and codecs.
    let builtins = builtin_list(world.builtins());
    let mut existing = guard(CapVec::<Entity>::new(), alloc);
    for slot_idx in 0..world.slot_capacity() {
        let Some(slot_u32) = usize_to_u32(slot_idx) else { break };
        let Some(ent) = world.entity_by_slot(slot_u32) else { continue };
        if !builtins.contains(&ent) {
            existing.0.try_push(ent).map_err(|e| EcsError::Alloc(e.why))?;
        }
    }
    for &ent in existing.0.as_slice() {
        if world.is_alive(ent) {
            world.despawn(ent)?;
        }
    }

    // Section 1: Component traits metadata.
    let comp_count = u32_to_usize(r.u32()?);
    for _ in 0..comp_count {
        let name = r.str()?;
        let inst_tag = r.u8()?;
        let is_sparse = r.u8()? != 0;
        let can_toggle = r.u8()? != 0;
        let policy = match inst_tag {
            0 => OnInstantiate::Copy,
            1 => OnInstantiate::Inherit,
            2 => OnInstantiate::DontInherit,
            _ => return Err(EcsError::InvalidSnapshot { reason: "invalid OnInstantiate tag" }),
        };
        if let Some(cid) = world.component_id_by_name(name) {
            world.set_on_instantiate_by_id(cid, policy)?;
            if is_sparse {
                world.mark_component_sparse_by_id(cid)?;
            }
            if can_toggle {
                world.mark_component_toggleable_by_id(cid)?;
            }
        }
    }

    // Section 2: Spawn user entities with their names.
    let ent_count = u32_to_usize(r.u32()?);
    let mut user_entities = guard(CapVec::<Entity>::try_with_capacity(ent_count)?, alloc);
    for _ in 0..ent_count {
        let has_name = r.u8()? != 0;
        let ent = if has_name {
            let name = r.str()?;
            world.spawn_named(name)?
        } else {
            world.spawn()?
        };
        user_entities.0.try_push(ent).map_err(|e| EcsError::Alloc(e.why))?;
    }

    // Section 3: Dense archetype components.
    let dense_count = u32_to_usize(r.u32()?);
    for _ in 0..dense_count {
        let ent_code = r.u32()?;
        let comp_name = r.str()?;
        let tick = r.u64()?;
        let enabled = r.u8()? != 0;
        let payload = r.bytes()?;
        let ent = decode_entity_ref(ent_code, &builtins, user_entities.0.as_slice())?;
        let cid = world
            .component_id_by_name(comp_name)
            .ok_or(EcsError::InvalidSnapshot { reason: "unknown component in snapshot" })?;
        world.restore_dense_component_bytes(ent, cid, payload, tick, enabled)?;
    }

    // Section 4: Sparse components.
    let sparse_count = u32_to_usize(r.u32()?);
    for _ in 0..sparse_count {
        let ent_code = r.u32()?;
        let comp_name = r.str()?;
        let tick = r.u64()?;
        let enabled = r.u8()? != 0;
        let payload = r.bytes()?;
        let ent = decode_entity_ref(ent_code, &builtins, user_entities.0.as_slice())?;
        let cid = world
            .component_id_by_name(comp_name)
            .ok_or(EcsError::InvalidSnapshot { reason: "unknown sparse component in snapshot" })?;
        world.restore_sparse_component_bytes(ent, cid, payload, tick, enabled)?;
    }

    // Section 5: Tags.
    let tag_count = u32_to_usize(r.u32()?);
    for _ in 0..tag_count {
        let e_code = r.u32()?;
        let t_code = r.u32()?;
        let ent = decode_entity_ref(e_code, &builtins, user_entities.0.as_slice())?;
        let tag = decode_entity_ref(t_code, &builtins, user_entities.0.as_slice())?;
        world.add_tag(ent, tag)?;
    }

    // Section 6: Pairs.
    let pair_count = u32_to_usize(r.u32()?);
    for _ in 0..pair_count {
        let e_code = r.u32()?;
        let r_code = r.u32()?;
        let t_code = r.u32()?;
        let ent = decode_entity_ref(e_code, &builtins, user_entities.0.as_slice())?;
        let rel = decode_entity_ref(r_code, &builtins, user_entities.0.as_slice())?;
        let tgt = decode_entity_ref(t_code, &builtins, user_entities.0.as_slice())?;
        world.add_pair(ent, rel, tgt)?;
    }

    // Section 7: `Parent` hierarchy links (depth-ordered so depths compute cleanly).
    let parent_count = u32_to_usize(r.u32()?);
    for _ in 0..parent_count {
        let c_code = r.u32()?;
        let p_code = r.u32()?;
        let child = decode_entity_ref(c_code, &builtins, user_entities.0.as_slice())?;
        let parent = decode_entity_ref(p_code, &builtins, user_entities.0.as_slice())?;
        world.set_parent(child, parent)?;
    }

    // Section 8: Data-bearing `(Component, Target)` pairs.
    let dp_count = u32_to_usize(r.u32()?);
    for _ in 0..dp_count {
        let e_code = r.u32()?;
        let comp_name = r.str()?;
        let t_code = r.u32()?;
        let tick = r.u64()?;
        let enabled = r.u8()? != 0;
        let payload = r.bytes()?;
        let ent = decode_entity_ref(e_code, &builtins, user_entities.0.as_slice())?;
        let tgt = decode_entity_ref(t_code, &builtins, user_entities.0.as_slice())?;
        let cid = world
            .component_id_by_name(comp_name)
            .ok_or(EcsError::InvalidSnapshot { reason: "unknown pair component in snapshot" })?;
        world.restore_pair_data_bytes(ent, cid, tgt, payload, tick, enabled)?;
    }

    world.set_tick_raw(saved_tick);
    Ok(())
}
