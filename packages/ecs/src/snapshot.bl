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

use blaze_own::cap::{self, BTreeMap, BTreeSet};
use blaze_own::Alloc;

use super::column::scalar_bytes;
use super::error::EcsError;
use super::guarded::{dismiss, guard};
use super::id::{
    Builtins, ComponentId, Entity, Id, OnInstantiate, Parent, u32_to_usize, usize_to_u32,
};
use super::world::World;

/// Binary snapshot format magic header (`BECS0001`).
pub const SNAPSHOT_MAGIC: &[u8; 8] = b"BECS0001";
const SNAPSHOT_VERSION: u32 = 1;
const SCOPED_VERSION: u32 = 2;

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
    user_map: &BTreeMap<Entity, u32>,
) -> Result<u32, EcsError> {
    for (i, &b) in builtins.iter().enumerate() {
        if b == entity {
            return Ok(BUILTIN_FLAG | usize_to_u32(i).ok_or(EcsError::EntityCapacityExceeded)?);
        }
    }
    user_map.get(&entity).copied().ok_or(EcsError::InvalidSnapshot { reason: "unmapped entity reference" })
}

fn decode_entity_ref(
    code: u32,
    builtins: &[Entity; 27],
    user_entities: &[Entity],
) -> Result<Entity, EcsError> {
    if code == 0 {
        return Err(EcsError::InvalidSnapshot { reason: "null entity reference" });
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

// Entity reference, component, tick, enabled flag, and bounds in the section's payload blob.
type ComponentRecord = (u32, ComponentId, u64, bool, usize, usize);

struct BinWriter<'a> {
    out: &'a mut cap::Vec<u8>,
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

    fn count(&mut self, len: usize) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.u32(usize_to_u32(len).ok_or(EcsError::EntityCapacityExceeded)?)
    }

    fn components(
        &mut self,
        world: &World<'_>,
        records: &[ComponentRecord],
        blob: &[u8],
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        self.count(records.len())?;
        for &(ent_code, cid, tick, enabled, start, end) in records {
            self.u32(ent_code)?;
            self.str(world.component_meta(cid).ok_or(EcsError::UnknownComponent(cid))?.name())?;
            self.u64(tick)?;
            self.u8(u8::from(enabled))?;
            self.bytes(blob.get(start..end).ok_or(EcsError::InvalidSnapshot { reason: "payload range out of bounds" })?)?;
        }
        Ok(())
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
        let arr = scalar_bytes(self.take(4)?, "EOF reading u32")?;
        Ok(u32::from_le_bytes(arr))
    }

    fn u64(&mut self) -> Result<u64, EcsError> {
        let arr = scalar_bytes(self.take(8)?, "EOF reading u64")?;
        Ok(u64::from_le_bytes(arr))
    }

    fn flag(&mut self) -> Result<bool, EcsError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(EcsError::InvalidSnapshot { reason: "invalid boolean flag" }),
        }
    }

    fn bytes(&mut self) -> Result<&'b [u8], EcsError> {
        let len = u32_to_usize(self.u32()?);
        self.take(len)
    }

    fn str(&mut self) -> Result<&'b str, EcsError> {
        let raw = self.bytes()?;
        let Ok(text) = core::str::from_utf8(raw) else {
            return Err(EcsError::InvalidSnapshot { reason: "invalid utf-8 in snapshot" });
        };
        Ok(text)
    }
}

/// Serialize `world` into a deterministic self-contained binary snapshot.
pub(crate) fn save_world_snapshot(world: &World<'_>) -> Result<cap::Vec<u8>, EcsError>
using alloc: Alloc<'_> {
    let builtins = builtin_list(world.builtins());
    let mut user_entities = guard(cap::Vec::<Entity>::new(), alloc);
    let mut user_map = guard(BTreeMap::<Entity, u32>::new(), alloc);

    for slot_idx in 0..world.slot_capacity() {
        let slot_u32 = usize_to_u32(slot_idx).ok_or(EcsError::EntityCapacityExceeded)?;
        let Some(ent) = world.entity_by_slot(slot_u32) else { continue };
        if builtins.contains(&ent) || world.is_pair_relation(ent) {
            continue;
        }
        let code = usize_to_u32(user_entities.0.len())
            .and_then(|n| n.checked_add(1))
            .filter(|&n| n < BUILTIN_FLAG)
            .ok_or(EcsError::EntityCapacityExceeded)?;
        user_entities.0.try_push(ent).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = user_map.0.try_insert(ent, code).map_err(|r| EcsError::Alloc(r.why))?;
    }

    let mut out = guard(cap::Vec::<u8>::new(), alloc);
    out.0.try_extend_from_slice(SNAPSHOT_MAGIC)?;
    {
        let mut w = BinWriter { out: &mut out.0 };
        let scoped = world.one_of_scopes().any(|(rel, scope)| rel != scope);
        w.u32(if scoped { SCOPED_VERSION } else { SNAPSHOT_VERSION })?;
        w.u64(world.tick())?;

        // Section 1: Component traits metadata (`name`, `on_instantiate`, `is_sparse`, `can_toggle`).
        let comps = world.components();
        let comp_count = usize_to_u32(comps.len()).ok_or(EcsError::ComponentCapacityExceeded)?;
        w.u32(comp_count)?;
        for meta in comps {
            if world.component_id_by_name(meta.name()) != Some(meta.id) {
                return Err(EcsError::InvalidSnapshot { reason: "ambiguous component name" });
            }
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
        w.count(user_entities.0.len())?;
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
        let mut payload = guard(cap::Vec::<u8>::new(), alloc);
        let mut dense_records = guard(cap::Vec::<ComponentRecord>::new(), alloc);
        let mut dense_blob = guard(cap::Vec::<u8>::new(), alloc);

        for table in world.tables() {
            let ents = table.entities();
            for (row, &ent) in ents.iter().enumerate() {
                if world.is_pair_relation(ent) {
                    continue;
                }
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
                for col_entry in table.columns.as_slice() {
                    if Some(col_entry.id) == parent_cid || Some(col_entry.id) == depth_cid {
                        continue;
                    }
                    payload.0.clear();
                    if !col_entry.col.encode_row(table.id(), row, col_entry.id, &mut payload.0)? {
                        return Err(EcsError::InvalidSnapshot { reason: "component lacks a snapshot codec or reflection" });
                    }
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
        w.components(world, dense_records.0.as_slice(), dense_blob.0.as_slice())?;

        // Section 4: Sparse components.
        let mut sparse_records = guard(cap::Vec::<ComponentRecord>::new(), alloc);
        let mut sparse_blob = guard(cap::Vec::<u8>::new(), alloc);
        for (&cid, col) in world.sparse_component_entries() {
            // Section 7 remaps parent handles and reconstructs depths for both storage kinds.
            if Some(cid) == parent_cid || Some(cid) == depth_cid {
                continue;
            }
            for &ent in col.entities() {
                if world.is_pair_relation(ent) {
                    continue;
                }
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
                payload.0.clear();
                if !col.encode_entity(ent, cid, &mut payload.0)? {
                    return Err(EcsError::InvalidSnapshot { reason: "component lacks a snapshot codec or reflection" });
                }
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
        w.components(world, sparse_records.0.as_slice(), sparse_blob.0.as_slice())?;

        // Section 5: Tags (archetype + sparse DontFragment tags).
        let mut tag_records = guard(cap::Vec::<(u32, u32)>::new(), alloc);
        for table in world.tables() {
            for &ent in table.entities() {
                if world.is_pair_relation(ent) {
                    continue;
                }
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
                for &id in table.archetype() {
                    if let Id::Tag(tag) = id {
                        let tag_code = encode_entity_ref(tag, &builtins, &user_map.0)?;
                        tag_records
                            .0
                            .try_push((ent_code, tag_code))
                            .map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }
        for (&tag, set) in world.sparse_tag_entries() {
            let tag_code = encode_entity_ref(tag, &builtins, &user_map.0)?;
            for &ent in set.as_slice() {
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
                tag_records
                    .0
                    .try_push((ent_code, tag_code))
                    .map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        w.count(tag_records.0.len())?;
        for &(e_code, t_code) in tag_records.0.as_slice() {
            w.u32(e_code)?;
            w.u32(t_code)?;
        }

        // Section 6: Pairs (archetype + sparse DontFragment pairs).
        let mut pair_records = guard(cap::Vec::<(u32, u32, u32)>::new(), alloc);
        for table in world.tables() {
            for &ent in table.entities() {
                if world.is_pair_relation(ent) {
                    continue;
                }
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
                for &id in table.archetype() {
                    if let Id::Pair(rel, tgt) = id {
                        let r_code = encode_entity_ref(rel, &builtins, &user_map.0)?;
                        let t_code = encode_entity_ref(tgt, &builtins, &user_map.0)?;
                        pair_records
                            .0
                            .try_push((ent_code, r_code, t_code))
                            .map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }
        for (&(ent, rel), targets) in world.sparse_pair_entries() {
            // Section 8 rebuilds the synthetic relation and its sparse query index.
            if world.is_pair_relation(rel) {
                continue;
            }
            let ent_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
            let r_code = encode_entity_ref(rel, &builtins, &user_map.0)?;
            for &tgt in targets.as_slice() {
                let t_code = encode_entity_ref(tgt, &builtins, &user_map.0)?;
                pair_records
                    .0
                    .try_push((ent_code, r_code, t_code))
                    .map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        // Sort `ChildOf` pairs first so `OneOf` target-parent constraints validate cleanly on restore!
        let child_of_code = encode_entity_ref(world.child_of(), &builtins, &user_map.0)?;
        pair_records
            .0
            .as_mut_slice()
            .sort_unstable_by_key(|&(e, r, t)| (r != child_of_code, r, e, t));
        w.count(pair_records.0.len())?;
        for &(e_code, r_code, t_code) in pair_records.0.as_slice() {
            w.u32(e_code)?;
            w.u32(r_code)?;
            w.u32(t_code)?;
        }

        // Section 7: Flecs 4.2 `Parent` hierarchy links (`(child, parent)` in depth-ascending order).
        let mut parent_links = guard(cap::Vec::<(u32, u32, u32)>::new(), alloc);
        for &ent in builtins.iter().chain(user_entities.0.as_slice().iter()) {
            if let Some(parent) = world.parent_component_of(ent)? {
                let c_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
                let p_code = encode_entity_ref(parent, &builtins, &user_map.0)?;
                let depth = world.parent_depth_of(ent)?;
                parent_links
                    .0
                    .try_push((depth, c_code, p_code))
                    .map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        parent_links.0.as_mut_slice().sort_unstable_by_key(|&(d, c, _)| (d, c));
        w.count(parent_links.0.len())?;
        for &(_, c_code, p_code) in parent_links.0.as_slice() {
            w.u32(c_code)?;
            w.u32(p_code)?;
        }

        // Section 8: Data-bearing `(Component, Target)` pairs.
        let mut dp_records =
            guard(cap::Vec::<(u32, ComponentId, u32, u64, bool, usize, usize)>::new(), alloc);
        let mut dp_blob = guard(cap::Vec::<u8>::new(), alloc);
        for (&(cid, tgt), col) in world.pair_data_entries() {
            let tgt_code = encode_entity_ref(tgt, &builtins, &user_map.0)?;
            for &ent in col.entities() {
                if world.is_pair_relation(ent) {
                    continue;
                }
                let ent_code = encode_entity_ref(ent, &builtins, &user_map.0)?;
                payload.0.clear();
                if !col.encode_entity(ent, cid, &mut payload.0)? {
                    return Err(EcsError::InvalidSnapshot { reason: "component lacks a snapshot codec or reflection" });
                }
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
        w.count(dp_records.0.len())?;
        for &(e_code, cid, t_code, tick, enabled, start, end) in dp_records.0.as_slice() {
            let name = world.component_meta(cid).ok_or(EcsError::UnknownComponent(cid))?.name();
            w.u32(e_code)?;
            w.str(name)?;
            w.u32(t_code)?;
            w.u64(tick)?;
            w.u8(u8::from(enabled))?;
            w.bytes(dp_blob.0.as_slice().get(start..end).ok_or(EcsError::InvalidSnapshot { reason: "payload range out of bounds" })?)?;
        }
        if scoped {
            w.count(world.one_of_scopes().count())?;
            for (&rel, &scope) in world.one_of_scopes() {
                w.u32(encode_entity_ref(rel, &builtins, &user_map.0)?)?;
                w.u32(encode_entity_ref(scope, &builtins, &user_map.0)?)?;
            }
        }
    }

    Ok(dismiss(out))
}

/// Restore snapshot bytes into `world` (which must already have the serialized component types
/// registered with codecs or reflection). The caller owns the unpublished staging world.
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
    if version != SNAPSHOT_VERSION && version != SCOPED_VERSION {
        return Err(EcsError::InvalidSnapshot { reason: "unsupported snapshot version" });
    }
    let saved_tick = r.u64()?;
    if saved_tick == 0 || saved_tick == u64::MAX {
        return Err(EcsError::InvalidSnapshot { reason: "invalid world tick" });
    }
    let builtins = builtin_list(world.builtins());

    // Resolve names once. Metadata for types with no payload (including Parent and
    // ParentDepth) need not be registered in a fresh destination.
    for meta in world.components() {
        if world.component_id_by_name(meta.name()) != Some(meta.id) {
            return Err(EcsError::InvalidSnapshot { reason: "ambiguous component name" });
        }
    }
    let mut traits = guard(BTreeMap::new(), alloc);
    for _ in 0..r.u32()? {
        let name = r.str()?;
        let policy = match r.u8()? {
            0 => OnInstantiate::Copy,
            1 => OnInstantiate::Inherit,
            2 => OnInstantiate::DontInherit,
            _ => return Err(EcsError::InvalidSnapshot { reason: "invalid OnInstantiate tag" }),
        };
        let sparse = r.flag()?;
        let toggle = r.flag()?;
        let cid = world.component_id_by_name(name);
        if let Some(id) = cid {
            let meta = world.component_meta(id).ok_or(EcsError::UnknownComponent(id))?;
            if (meta.is_sparse && !sparse) || (meta.can_toggle && !toggle) {
                return Err(EcsError::InvalidSnapshot { reason: "incompatible component traits" });
            }
        }
        let old = traits.0.try_insert(name, (cid, policy, sparse, toggle))
            .map_err(|e| EcsError::Alloc(e.why))?;
        if old.is_some() {
            return Err(EcsError::InvalidSnapshot { reason: "duplicate component metadata" });
        }
    }

    // Each entity consumes at least a name flag. Never reserve from an unchecked count.
    let count = r.u32()?;
    if count >= BUILTIN_FLAG
        || bytes.get(r.pos..).is_none_or(|rest| u32_to_usize(count) > rest.len())
    {
        return Err(EcsError::InvalidSnapshot { reason: "invalid entity count" });
    }
    let mut names = guard(cap::Vec::new(), alloc);
    let mut unique_names = guard(BTreeSet::new(), alloc);
    for _ in 0..count {
        let name = if r.flag()? {
            let s = r.str()?;
            if !unique_names.0.try_insert(s).map_err(|e| EcsError::Alloc(e.why))?
                || world.entity_by_name(s).is_some_and(|e| builtins.contains(&e) || world.is_pair_relation(e))
            {
                return Err(EcsError::DuplicateEntityName);
            }
            Some(s)
        } else {
            None
        };
        names.0.try_push(name).map_err(|e| EcsError::Alloc(e.why))?;
    }
    drop(unique_names);

    // Borrow payloads until replay. Decode each exactly once in the staging world.
    let mut records = guard(cap::Vec::new(), alloc);
    let mut seen = guard(BTreeSet::new(), alloc);
    let mut parents = guard(BTreeSet::new(), alloc);
    let mut has_children = guard(BTreeSet::new(), alloc);
    let check = |code: u32, pattern_forbidden: bool| -> Result<u32, EcsError> {
        if code & BUILTIN_FLAG != 0 {
            let e = decode_entity_ref(code, &builtins, &[])?;
            if pattern_forbidden && (e == world.wildcard() || e == world.any()) {
                return Err(EcsError::InvalidWildcardUse);
            }
        } else if code == 0 || code > count {
            return Err(EcsError::InvalidSnapshot { reason: "invalid entity reference" });
        }
        Ok(code)
    };
    for section in 3..=8 {
        for _ in 0..r.u32()? {
            let e = check(r.u32()?, false)?;
            let record = match section {
                3 | 4 | 8 => {
                    let name = r.str()?;
                    let Some(&(Some(cid), _, sparse, toggle)) = traits.0.get(name) else {
                        return Err(EcsError::InvalidSnapshot { reason: "unknown snapshot component" });
                    };
                    let target = if section == 8 { Some(check(r.u32()?, true)?) } else { None };
                    if target.is_none() && (sparse != (section == 4)
                        || Some(cid) == world.component_id::<Parent>()
                        || Some(cid) == world.component_id::<super::id::ParentDepth>())
                    {
                        return Err(EcsError::InvalidSnapshot { reason: "wrong component section" });
                    }
                    if !seen.0.try_insert((e, cid, target)).map_err(|err| EcsError::Alloc(err.why))? {
                        return Err(EcsError::InvalidSnapshot { reason: "duplicate component record" });
                    }
                    let tick = r.u64()?;
                    if tick > saved_tick {
                        return Err(EcsError::InvalidSnapshot { reason: "component tick exceeds world tick" });
                    }
                    let enabled = r.flag()?;
                    if !enabled && !toggle {
                        return Err(EcsError::ComponentNotToggleable(cid));
                    }
                    let payload = r.bytes()?;
                    Record::Component(e, cid, sparse, target, tick, enabled, payload)
                }
                5 => Record::Tag(e, check(r.u32()?, true)?),
                6 => Record::Pair(e, check(r.u32()?, true)?, check(r.u32()?, true)?),
                7 => {
                    let p = check(r.u32()?, false)?;
                    // A parent must precede all its children in section 7. A node
                    // already seen as a parent cannot acquire a parent later.
                    if e == p || has_children.0.contains(&e)
                        || !parents.0.try_insert(e).map_err(|err| EcsError::Alloc(err.why))?
                    {
                        return Err(EcsError::InvalidSnapshot { reason: "invalid parent order or cycle" });
                    }
                    let _ = has_children.0.try_insert(p).map_err(|err| EcsError::Alloc(err.why))?;
                    Record::ParentLink(e, p)
                }
                _ => return Err(EcsError::InvalidSnapshot { reason: "invalid snapshot section" }),
            };
            records.0.try_push(record).map_err(|err| EcsError::Alloc(err.why))?;
        }
    }
    let mut scopes = guard(BTreeMap::new(), alloc);
    if version == SCOPED_VERSION {
        for _ in 0..r.u32()? {
            let rel = check(r.u32()?, true)?;
            let scope = check(r.u32()?, false)?;
            let old = scopes.0.try_insert(rel, scope).map_err(|e| EcsError::Alloc(e.why))?;
            if old.is_some() {
                return Err(EcsError::InvalidSnapshot { reason: "duplicate OneOf scope" });
            }
        }
    }
    if r.pos != bytes.len() {
        return Err(EcsError::InvalidSnapshot { reason: "trailing snapshot data" });
    }
    let mut user_entities = guard(cap::Vec::<Entity>::try_with_capacity(names.0.len())?, alloc);
    for (_, &(cid, policy, sparse, toggle)) in traits.0.iter() {
        if let Some(id) = cid {
            world.set_on_instantiate_by_id(id, policy)?;
            if sparse {
                world.mark_component_sparse_by_id(id)?;
            }
            if toggle {
                world.mark_component_toggleable_by_id(id)?;
            }
        }
    }
    for &name in names.0.as_slice() {
        let ent = match name {
            Some(s) => world.spawn_named(s)?,
            None => world.spawn()?,
        };
        user_entities.0.try_push(ent).map_err(|e| EcsError::Alloc(e.why))?;
    }
    let decode = |code| decode_entity_ref(code, &builtins, user_entities.0.as_slice());
    world.set_tick_raw(saved_tick);
    for record in records.0.as_slice() {
        if let Record::Component(e, cid, sparse, target, tick, enabled, payload) = *record {
            let ent = decode(e)?;
            if let Some(t) = target {
                world.restore_pair_data_bytes(ent, cid, decode(t)?, payload, tick, enabled)?;
            } else if sparse {
                world.restore_sparse_component_bytes(ent, cid, payload, tick, enabled)?;
            } else {
                world.restore_dense_component_bytes(ent, cid, payload, tick, enabled)?;
            }
        }
    }
    replay_relations(world, user_entities.0.as_slice(), records.0.as_slice(), &scopes.0)
}

enum Record<'b> {
    Component(u32, ComponentId, bool, Option<u32>, u64, bool, &'b [u8]),
    Tag(u32, u32),
    Pair(u32, u32, u32),
    ParentLink(u32, u32),
}

// Apply both parent
// encodings before OneOf targets, regardless of wire order.
fn replay_relations<'a>(
    dst: &mut World<'a>,
    users: &[Entity],
    records: &[Record<'_>],
    scopes: &BTreeMap<u32, u32>,
) -> Result<(), EcsError>
using alloc: Alloc<'a> {
    let ids = builtin_list(dst.builtins());
    let decode = |code| decode_entity_ref(code, &ids, users);
    for record in records {
        if let Record::Tag(e, tag) = *record {
            dst.add_tag(decode(e)?, decode(tag)?)?;
        }
    }
    for (&rel, &scope) in scopes.iter() {
        dst.set_one_of(decode(rel)?, decode(scope)?)?;
    }
    for record in records {
        if let Record::ParentLink(e, p) = *record {
            dst.set_parent(decode(e)?, decode(p)?)?;
        }
    }
    let mut exclusive = guard(BTreeSet::new(), alloc);
    for child_of in [true, false] {
        for record in records {
            if let Record::Pair(e, rel, t) = *record {
                let relation = decode(rel)?;
                if (relation == dst.child_of()) == child_of {
                    if (dst.has_tag(relation, dst.exclusive())? || dst.has_tag(relation, dst.union_rel())?)
                        && !exclusive.0.try_insert((e, rel)).map_err(|err| EcsError::Alloc(err.why))?
                    {
                        return Err(EcsError::InvalidSnapshot { reason: "duplicate exclusive relation" });
                    }
                    dst.add_pair(decode(e)?, relation, decode(t)?)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn snapshot_entity_count_cannot_include_header_bytes() -> Result<(), EcsError> {
    blaze_own::testing::with_arena(|arena| {
        with alloc = arena.alloc() {
            let mut world = crate::guarded::guard_in(World::new()?, alloc);
            // Version 1, tick 1, no traits, two entities but only one name flag.
            let bytes = b"BECS0001\x01\0\0\0\x01\0\0\0\0\0\0\0\0\0\0\0\x02\0\0\0\0";
            assert_eq!(
                restore_world_snapshot(&mut world.0, bytes),
                Err(EcsError::InvalidSnapshot { reason: "invalid entity count" })
            );
        }
        Ok(())
    })
}
