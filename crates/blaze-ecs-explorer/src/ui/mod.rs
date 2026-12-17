//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` Relational ECS Explorer
//! UI and WebGPU Scene Engine built directly on [`World`].
//!
//! Designed to run inside `wasm32-unknown-unknown` (`blaze-ecs-wasm`) with a minimal JS/WebGPU
//! host shim:
//! - Mirrors the remote ECS snapshot into a client-side relational [`World`] (`RemoteSlot`,
//!   `GraphNode`, `SpatialBody`, and real `ChildOf` / `IsA` pairs).
//! - Renders the entire compact, Phosphor-light-icon UI as HTML directly from Rust/WASM.
//! - Runs deterministic force-directed graph physics & live `Transform`/`Velocity` spatial
//!   projection in Rust/WASM, writing packed `f32` instance buffers directly for zero-copy
//!   WebGPU upload.

// Rendering stops at the first failed write. Keep the underlying allocation
// error available even where the WASM host requires an empty string on failure.
pub mod graph;
pub mod icons;

use core::fmt::Write as _;

use blaze_data::{Map, Value};
use blaze_ecs::guarded::{
    CapStringWriter, ReleaseIn, dismiss_in, f64_to_f32_no_cast, guard, guard_in, guard_vec_linear,
};
use blaze_ecs::{Builtins, EcsError, Entity, World};
use blaze_int::Int as _;
use blaze_json::Limits as JsonLimits;
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, DropWith, swap_linear};

use self::graph::{GraphBuffers, GraphMode, GraphNode, NodeEntry, RemoteSlot, SpatialBody};
use self::icons::{BLAZE_LOGO_SVG, Icon, schema_icon, write_icon};

/// Active top-level tab in the Explorer pane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewKind {
    Inspector,
    Graph,
    Archetypes,
    Query,
    Schemas,
}

impl ViewKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            ViewKind::Inspector => "inspector",
            ViewKind::Graph => "graph",
            ViewKind::Archetypes => "archetypes",
            ViewKind::Query => "query",
            ViewKind::Schemas => "schemas",
        }
    }

    fn from_str(s: &str) -> Option<Self> {
        match s {
            "inspector" => Some(ViewKind::Inspector),
            "graph" => Some(ViewKind::Graph),
            "archetypes" => Some(ViewKind::Archetypes),
            "query" => Some(ViewKind::Query),
            "schemas" => Some(ViewKind::Schemas),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MatchKind {
    Entity,
    Tag,
    Comp,
    Field,
}

#[derive(Clone, Copy)]
struct FindMatch {
    slot: u32,
    kind: MatchKind,
    comp_start: usize,
    comp_end: usize,
    field_start: usize,
    field_end: usize,
}

/// Failure of an Explorer text or HTML render.
#[derive(Clone, Copy, Debug)]
pub enum RenderError {
    Alloc(AllocFailure),
    Format(core::fmt::Error),
    Json(blaze_json::Unwritable),
}

impl From<AllocFailure> for RenderError {
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl From<core::fmt::Error> for RenderError {
    fn from(err: core::fmt::Error) -> Self {
        Self::Format(err)
    }
}

/// Complete client-side Relational ECS Explorer application state (zero stored allocator bytes).
#[blaze::linear]
pub struct ExplorerApp<'a> {
    /// Client-side relational ECS mirroring entities, `ChildOf`/`IsA` pairs, and WebGPU scene state.
    pub world: World<'a>,
    entries: CapVec<NodeEntry>,
    // Sorted (slot, snapshot row, generation). Keep generations separate from JS's lossy u64.
    snapshot_index: CapVec<(u32, usize, Option<u32>)>,
    entry_names: CapString,
    snapshot: Option<Value<Alloc<'a>>>,
    selected_slot: Option<u32>,
    active_view: ViewKind,
    graph_mode: GraphMode,
    hide_builtins: bool,
    light_theme: bool,
    collapsed_tree: CapVec<u32>,
    collapsed_comps: CapVec<CapString>,
    find_open: bool,
    find_query: CapString,
    find_matches: CapVec<FindMatch>,
    find_match_text: CapString,
    find_cur: Option<usize>,
    hovered_slot: Option<u32>,
    query_with: CapString,
    query_without: CapString,
    query_result: Option<Value<Alloc<'a>>>,
    /// Packed WebGPU buffers updated by [`Self::step_graph`].
    pub gpu: GraphBuffers,
    /// Error from the latest graph step, cleared on success.
    pub graph_error: Option<EcsError>,
    /// Error from the latest HTML or JSON render, cleared on success.
    pub render_error: Option<RenderError>,
    out_buf: CapString,
}

impl<'a> ExplorerApp<'a> {
    /// Construct a fresh Explorer app backed by `using alloc: Alloc<'a>` and a client [`World`].
    pub fn new() -> Result<Self, EcsError> using alloc: Alloc<'a> {
        let mut world = guard_in(World::new()?, alloc);
        let _ = world.0.register_copy::<RemoteSlot>()?;
        let _ = world.0.register_copy::<GraphNode>()?;
        let _ = world.0.register_copy::<SpatialBody>()?;
        Ok(Self {
            world: dismiss_in(world),
            entries: CapVec::new(),
            snapshot_index: CapVec::new(),
            entry_names: CapString::new(),
            snapshot: None,
            selected_slot: None,
            active_view: ViewKind::Inspector,
            graph_mode: GraphMode::Relational,
            hide_builtins: true,
            light_theme: false,
            collapsed_tree: CapVec::new(),
            collapsed_comps: CapVec::new(),
            find_open: false,
            find_query: CapString::new(),
            find_matches: CapVec::new(),
            find_match_text: CapString::new(),
            find_cur: None,
            hovered_slot: None,
            query_with: CapString::new(),
            query_without: CapString::new(),
            query_result: None,
            gpu: GraphBuffers::new(),
            graph_error: None,
            render_error: None,
            out_buf: CapString::new(),
        })
    }

    /// Free all Explorer buffers and its client-side [`World`] via `using alloc: Alloc<'a>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'a> {
        self.drop_with(alloc);
    }

    #[inline]
    fn match_comp(&self, m: &FindMatch) -> &str {
        self.find_match_text.as_str().get(m.comp_start..m.comp_end).unwrap_or("")
    }

    #[inline]
    fn match_field(&self, m: &FindMatch) -> &str {
        self.find_match_text.as_str().get(m.field_start..m.field_end).unwrap_or("")
    }

    /// Number of mirrored entities currently live in the client-side relational [`World`].
    pub fn mirrored_entity_count(&self) -> usize {
        self.entries.len()
    }

    /// Current active view.
    pub fn active_view(&self) -> ViewKind {
        self.active_view
    }

    /// Current selected server entity slot.
    pub fn selected_slot(&self) -> Option<u32> {
        self.selected_slot
    }

    /// Load a `/api/world` JSON snapshot into the client-side relational [`World`].
    pub fn load_world_json(&mut self, bytes: &[u8]) -> bool using alloc: Alloc<'a> {
        let Ok(val) = blaze_json::read_in(bytes, JsonLimits::SHIPPED, alloc) else {
            return false;
        };
        let Some(entities) = val.as_map().and_then(|m| m.get("entities")).and_then(Value::as_list)
        else { return false };
        let mut index = guard(CapVec::<(u32, usize, Option<u32>)>::new(), alloc);
        for (i, value) in entities.iter().enumerate() {
            let Some(row) = value.as_map() else { return false };
            let Some((slot, generation)) = snapshot_identity(row) else { return false };
            if index.0.try_push((slot, i, generation)).is_err() {
                return false;
            }
        }
        index.0.as_mut_slice().sort_unstable();
        for pair in index.0.as_slice().windows(2) {
            if let [a, b] = pair {
                if a.0 == b.0 {
                    return false;
                }
            }
        }
        // Resolve links against the complete snapshot before hiding builtins.
        for value in entities {
            for key in ["parents", "prefabs", "children"] {
                let Some(links) = value.get(key) else { continue };
                let Some(targets) = links.as_list() else { return false };
                // There is at most one exclusive ChildOf and one Parent component.
                if key == "parents" && targets.len() > 2 {
                    return false;
                }
                for target in targets {
                    let Some(slot) = val_u32(target) else { return false };
                    if index.0.as_slice().binary_search_by_key(&slot, |p| p.0).is_err() {
                        return false;
                    }
                }
            }
        }
        // The old snapshot and mirror remain live until the entire replacement succeeds.
        let previous = self.snapshot.replace(val);
        if self.sync_client_world().is_err() {
            self.snapshot = previous;
            return false;
        }
        // Compare both snapshots before releasing the old index. A recycled slot
        // must never silently become the next inspector edit or drag target.
        let same_entity = |slot: u32| {
            let old = self.snapshot_index.as_slice();
            let new = index.0.as_slice();
            let Some(previous) = lookup_sorted(old, slot, |p| p.0) else { return false };
            lookup_sorted(new, slot, |p| p.0).is_some_and(|current| previous.2 == current.2)
        };
        self.selected_slot = self.selected_slot.filter(|&slot| same_entity(slot));
        self.hovered_slot = self.hovered_slot.filter(|&slot| same_entity(slot));
        self.collapsed_tree.retain_mut(|slot| same_entity(*slot));
        let initial = self.snapshot_index.is_empty();
        swap_linear(&mut self.snapshot_index, &mut index.0);
        self.query_result = None;
        if initial || self.selected_slot.is_some() {
            self.ensure_selection();
        }
        self.refresh_open_find();
        true
    }

    /// Apply a JSON UI action from the thin JS host shim.
    pub fn apply_action_json(&mut self, bytes: &[u8]) -> bool using alloc: Alloc<'a> {
        let Ok(val) = blaze_json::read_in(bytes, JsonLimits::SHIPPED, alloc) else {
            return false;
        };
        let Some(map) = val.as_map() else { return false };
        let Some(op) = map_str(map, "op") else { return false };
        match op {
            "select" => {
                if let Some(slot) = map_u32(map, "slot") {
                    let Some(entity) = self.entity_map_by_slot(slot) else { return false };
                    if let Some(generation) = map.get("gen") {
                        let Some(expected) = val_u32(generation) else { return false };
                        if map_u32(entity, "gen") != Some(expected) {
                            return false;
                        }
                    }
                    self.selected_slot = Some(slot);
                    if map_bool(map, "openInspector").unwrap_or(false) {
                        self.active_view = ViewKind::Inspector;
                    }
                    self.expand_ancestors(slot);
                    true
                } else {
                    false
                }
            }
            "tab" => {
                if let Some(v) = map_str(map, "view").and_then(ViewKind::from_str) {
                    self.active_view = v;
                    true
                } else {
                    false
                }
            }
            "graph_mode" => match map_str(map, "mode") {
                Some("spatial") => {
                    self.graph_mode = GraphMode::Spatial;
                    true
                }
                Some("relational") => {
                    self.graph_mode = GraphMode::Relational;
                    true
                }
                Some(_) | None => false,
            },
            "toggle_tree" => {
                if let Some(slot) = map_u32(map, "slot") {
                    if let Some(pos) = self.collapsed_tree.as_slice().iter().position(|&s| s == slot) {
                        let _: u32 = self.collapsed_tree.remove_swap(pos);
                    } else if self.collapsed_tree.try_push(slot).is_err() {
                        return false;
                    }
                    true
                } else {
                    false
                }
            }
            "toggle_comp" => {
                if let Some(name) = map_str(map, "name") {
                    let want_open = map_bool(map, "open");
                    let pos = self.collapsed_comps.as_slice().iter().position(|s| s.as_str() == name);
                    match (want_open, pos) {
                        (Some(true), Some(i)) | (None, Some(i)) => {
                            self.collapsed_comps.remove_swap(i).free();
                        }
                        (Some(false), None) | (None, None) => {
                            let Ok(s) = CapString::try_from_str(name) else { return false };
                            if let Err(r) = self.collapsed_comps.try_push(s) {
                                r.value.free();
                                return false;
                            }
                        }
                        (Some(true), None) | (Some(false), Some(_)) => {}
                    }
                    true
                } else {
                    false
                }
            }
            "toggle_all_comps" => self.toggle_all_selected_comps().is_ok(),
            "builtins" => {
                self.hide_builtins = !self.hide_builtins;
                if self.sync_client_world().is_err() {
                    self.hide_builtins = !self.hide_builtins;
                    return false;
                }
                self.ensure_selection();
                self.refresh_open_find();
                true
            }
            "theme" => {
                if let Some(light) = map_bool(map, "light") {
                    self.light_theme = light;
                } else {
                    self.light_theme = !self.light_theme;
                }
                true
            }
            "find_open" => {
                self.find_open = self.recompute_find(true).is_ok();
                self.find_open
            }
            "find_close" => {
                self.find_open = false;
                self.find_cur = None;
                self.find_matches.clear();
                self.find_match_text.clear();
                true
            }
            "find_query" => {
                if let Some(q) = map_str(map, "q") {
                    let Ok(query) = CapString::try_from_str(q) else { return false };
                    let mut previous = guard(query, alloc);
                    swap_linear(&mut self.find_query, &mut previous.0);
                    if self.recompute_find(false).is_err() {
                        swap_linear(&mut self.find_query, &mut previous.0);
                        return false;
                    }
                    self.reveal_current_match();
                    true
                } else {
                    false
                }
            }
            "find_step" => {
                if !self.find_open { return false; }
                let delta = map.get("delta").and_then(Value::as_i64).unwrap_or(1);
                self.step_find(delta);
                true
            }
            "query_result" => {
                let Some(raw) = map_str(map, "raw") else { return false };
                let Ok(parsed) = blaze_json::read_in(raw.as_bytes(), JsonLimits::SHIPPED, alloc)
                else { return false };
                let Some(result) = parsed.as_map() else { return false };
                let Some(rows) = result.get("entities").and_then(Value::as_list) else { return false };
                let Ok(count) = u64::try_from(rows.len()) else { return false };
                if result.get("count").and_then(Value::as_u64) != Some(count)
                    || rows.iter().any(|row| !matches!(
                        row.as_map().and_then(snapshot_identity), Some((_, Some(_)))
                    ))
                {
                    return false;
                }
                // Keep the filters and their result together on a rejected action.
                let mut required = guard(CapString::new(), alloc);
                let mut excluded = guard(CapString::new(), alloc);
                if required.0.try_push_str(map_str(map, "with").unwrap_or(self.query_with.as_str())).is_err()
                    || excluded.0.try_push_str(map_str(map, "without").unwrap_or(self.query_without.as_str())).is_err()
                {
                    return false;
                }
                swap_linear(&mut self.query_with, &mut required.0);
                swap_linear(&mut self.query_without, &mut excluded.0);
                self.query_result = Some(parsed);
                true
            }
            "patch_result" => {
                // Use the server's exact JSON bytes, including any normalization or
                // 64-bit values which would be rounded by a JS parse/stringify cycle.
                let Some(raw) = map_str(map, "raw") else { return false };
                let Ok(mut result) = blaze_json::read_in(raw.as_bytes(), JsonLimits::SHIPPED, alloc)
                else { return false };
                let Value::Map(response) = &mut result else { return false };
                let Some((slot, Some(generation))) = snapshot_identity(response)
                else { return false };
                let index = self.snapshot_index.as_slice();
                let Some((_, row, current)) = lookup_sorted(index, slot, |p| p.0) else { return false };
                if current != Some(generation) { return false; }
                let spatial = extract_spatial(response);
                let Some(values) = response.get_mut("components") else { return false };
                if values.as_map().is_none() { return false; }
                let Some(Value::Map(snapshot)) = self.snapshot.as_mut() else { return false };
                let Some(Value::List(rows)) = snapshot.get_mut("entities") else { return false };
                let Some(Value::Map(target)) = rows.as_mut_slice().get_mut(row)
                else { return false };
                let Some(previous) = target.get_mut("components") else { return false };
                if let Some(entry) = self.entries.as_slice().iter().find(|e| e.slot == slot) {
                    let Ok(Some(body)) = self.world.get_mut::<SpatialBody>(entry.entity)
                    else { return false };
                    *body = spatial;
                }
                core::mem::swap(previous, values);
                self.query_result = None;
                self.refresh_open_find();
                true
            }
            "patch_local" => {
                let Some(slot) = map_u32(map, "slot") else { return false };
                let Some(entity) = self.entity_map_by_slot(slot) else { return false };
                if let Some(gen_value) = map.get("gen") {
                    let Some(expected) = val_u32(gen_value) else { return false };
                    if map_u32(entity, "gen") != Some(expected) {
                        return false;
                    }
                }
                let Some(comp) = map_str(map, "comp") else { return false };
                let Some(field) = map_str(map, "field") else { return false };
                let num = map_f64(map, "num");
                let flag = map_bool(map, "bool");
                self.patch_local_spatial(slot, comp, field, num, flag)
            }
            _ => false,
        }
    }

    fn patch_local_spatial(
        &mut self,
        slot: u32,
        comp: &str,
        field: &str,
        num: Option<f64>,
        flag: Option<bool>,
    ) -> bool {
        let Some(entry) = self.entries.as_slice().iter().find(|e| e.slot == slot) else {
            return false;
        };
        let Ok(Some(sb)) = self.world.get_mut::<SpatialBody>(entry.entity) else { return false };
        if comp == "Transform" && field == "active" && sb.has_transform {
            let Some(active) = flag else { return false };
            sb.active = active;
            return true;
        }
        let Some(f) = num.and_then(f64_to_f32_no_cast) else { return false };
        if !graph::valid_position(f) { return false; }
        match (comp, field) {
            ("Transform", "x") if sb.has_transform => sb.x = f,
            ("Transform", "y") if sb.has_transform => sb.y = f,
            ("Transform", "z") if sb.has_transform => sb.z = f,
            ("Velocity", "dx") if sb.has_velocity => sb.dx = f,
            ("Velocity", "dy") if sb.has_velocity => sb.dy = f,
            ("Velocity", "dz") if sb.has_velocity => sb.dz = f,
            _ => return false,
        }
        true
    }

    /// Sync the parsed remote JSON snapshot into our real client-side relational [`World`],
    /// preserving existing force-graph positions so live refreshes stay rock-steady.
    fn sync_client_world(&mut self) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let mut prev_pos = guard(CapVec::<((u32, Option<u32>), GraphNode)>::new(), alloc);
        for e in self.entries.as_slice() {
            if let Some(gb) = self.world.get::<GraphNode>(e.entity)? {
                if let Some((_, _, generation)) = lookup_sorted(self.snapshot_index.as_slice(), e.slot, |p| p.0) {
                    prev_pos.0.try_push(((e.slot, generation), *gb)).map_err(|r| r.why)?;
                }
            }
        }

        prev_pos.0.as_mut_slice().sort_unstable_by_key(|p| p.0);
        let mut new_world = guard_in(World::new()?, alloc);
        new_world.0.register_copy::<RemoteSlot>()?;
        new_world.0.register_copy::<GraphNode>()?;
        new_world.0.register_copy::<SpatialBody>()?;
        let mut new_entries = guard(CapVec::<NodeEntry>::new(), alloc);
        let mut new_entry_names = guard(CapString::new(), alloc);

        if let Some(ents) = self.snapshot_list("entities") {
            let mut vis_idx = 0usize;
            for ev in ents {
                let Some(em) = ev.as_map() else { continue };
                let Some(slot) = map_u32(em, "slot") else { continue };
                let name_str = map_str(em, "name").unwrap_or("");
                if self.hide_builtins && is_builtin(em) {
                    continue;
                }
                let is_prefab = map_bool(em, "is_prefab").unwrap_or(false);
                let comp_count_usize = em.get("components").and_then(Value::as_map).map_or(0, Map::len);
                let comp_count = comp_count_usize.min(65535).truncate_to::<u16>();

                let parent_slot = em
                    .get("parents")
                    .and_then(Value::as_list)
                    .and_then(|l| l.first())
                    .and_then(val_u32);
                let prefab_slot = em
                    .get("prefabs")
                    .and_then(Value::as_list)
                    .and_then(|l| l.first())
                    .and_then(val_u32);

                let ent = new_world.0.spawn()?;
                let identity = (slot, map_u32(em, "gen"));
                let (x, y, vx, vy, pinned) = lookup_sorted(prev_pos.0.as_slice(), identity, |p| p.0)
                    .map(|(_, g)| (g.x, g.y, g.vx, g.vy, g.pinned))
                    .unwrap_or_else(|| {
                        let (sx, sy) = graph::initial_spiral_pos(vis_idx);
                        (sx, sy, 0.0, 0.0, false)
                    });
                vis_idx += 1;

                let radius = if is_prefab {
                    9.5
                } else {
                    6.5 + f32::from(comp_count.min(6)) * 1.15
                };
                new_world.0.set_copy(ent, RemoteSlot(slot))?;
                new_world.0.set_copy(
                    ent,
                    GraphNode {
                        x,
                        y,
                        vx,
                        vy,
                        radius,
                        pinned,
                        is_prefab,
                        comp_count,
                    },
                )?;
                let spatial = extract_spatial(em);
                new_world.0.set_copy(ent, spatial)?;

                let name_start = new_entry_names.0.len();
                if name_str.is_empty() {
                    let mut nw = CapStringWriter::new(&mut new_entry_names.0, alloc);
                    let formatted = write!(nw, "entity_{}", slot);
                    nw.finish()?;
                    if formatted.is_err() {
                        return Err(EcsError::InvalidSnapshot { reason: "failed to format entity slot" });
                    }
                } else {
                    new_entry_names.0.try_push_str(name_str)?;
                }
                let name_end = new_entry_names.0.len();
                new_entries.0.try_push(NodeEntry {
                    entity: ent,
                    slot,
                    name_start,
                    name_end,
                    parent_slot,
                    prefab_slot,
                }).map_err(|r| r.why)?;
            }

            let mut visible = guard(CapVec::<(u32, Entity)>::new(), alloc);
            for entry in new_entries.0.as_slice() {
                visible.0.try_push((entry.slot, entry.entity)).map_err(|r| r.why)?;
            }
            visible.0.as_mut_slice().sort_unstable_by_key(|p| p.0);
            let child_of = new_world.0.builtins().child_of;
            let is_a = new_world.0.builtins().is_a;
            for ev in ents {
                let Some(row) = ev.as_map() else { continue };
                let Some(source) = map_u32(row, "slot") else { continue };
                let Some((_, entity)) = lookup_sorted(visible.0.as_slice(), source, |p| p.0) else { continue };
                for (key, rel) in [("parents", child_of), ("prefabs", is_a)] {
                    let Some(targets) = row.get(key).and_then(Value::as_list) else { continue };
                    for (k, slot) in targets.iter().filter_map(val_u32).enumerate() {
                        // A builtin target can be hidden from the client mirror.
                        if let Some((_, target)) = lookup_sorted(visible.0.as_slice(), slot, |p| p.0) {
                            if rel == child_of && k > 0 {
                                // A component-backed Parent follows the exclusive ChildOf pair.
                                new_world.0.set_parent(entity, target)?;
                            } else {
                                new_world.0.add_pair(entity, rel, target)?;
                            }
                        }
                    }
                }
            }
        }

        swap_linear(&mut self.world, &mut new_world.0);
        swap_linear(&mut self.entries, &mut new_entries.0);
        swap_linear(&mut self.entry_names, &mut new_entry_names.0);
        Ok(())
    }

    /// Advance client-side relational ECS physics & pack WebGPU buffers.
    pub fn step_graph(&mut self, dt: f32) using alloc: Alloc<'a> {
        let mut hit_slots = guard(CapVec::<u32>::new(), alloc);
        let mut cur_slot = None;
        if self.find_open {
            for m in self.find_matches.as_slice() {
                // Keep the last complete frame if the hit list cannot be built.
                if let Err(refused) = hit_slots.0.try_push(m.slot) {
                    self.graph_error = Some(EcsError::Alloc(refused.why));
                    return;
                }
            }
            cur_slot =
                self.find_cur.and_then(|i| self.find_matches.as_slice().get(i)).map(|m| m.slot);
        }
        hit_slots.0.as_mut_slice().sort_unstable();
        self.graph_error = graph::step_and_pack(
            &mut self.world,
            self.entries.as_slice(),
            self.entry_names.as_str(),
            self.graph_mode,
            dt,
            self.selected_slot,
            self.hovered_slot,
            hit_slots.0.as_slice(),
            cur_slot,
            self.light_theme,
            &mut self.gpu,
        ).err();
    }

    /// Legacy signed hit test. Misses and slots above i32::MAX return `-1`.
    pub fn pick_graph(&self, wx: f32, wy: f32, pad: f32) -> i32 {
        match self.pick_graph_slot(wx, wy, pad) {
            Some(s) => s.narrow::<i32>().unwrap_or(-1),
            None => -1,
        }
    }

    /// Full-width hit test, including slots above the signed legacy ABI range.
    pub fn pick_graph_slot(&self, wx: f32, wy: f32, pad: f32) -> Option<u32> {
        graph::pick_highlighted(
            &self.world, self.entries.as_slice(), self.graph_mode, wx, wy, pad,
            self.selected_slot, self.hovered_slot,
        )
    }

    /// Pin/move a node during pointer drag in the WebGPU graph.
    pub fn drag_graph(&mut self, slot: u32, wx: f32, wy: f32, active: bool) {
        if active && (self.graph_mode == GraphMode::Spatial
            || !graph::valid_position(wx) || !graph::valid_position(wy))
        {
            return;
        }
        if let Some(e) = self.entries.as_slice().iter().find(|x| x.slot == slot) {
            if let Ok(Some(gb)) = self.world.get_mut::<GraphNode>(e.entity) {
                gb.pinned = active;
                if active {
                    gb.x = wx;
                    gb.y = wy;
                    gb.vx = 0.0;
                    gb.vy = 0.0;
                }
            }
        }
    }

    /// Set currently hovered WebGPU graph node slot (`< 0` clears hover).
    pub fn hover_graph(&mut self, slot: i32) {
        self.hover_graph_slot(match u32::try_from(slot) {
            Ok(slot) => Some(slot),
            Err(_) => None,
        });
    }

    /// Hover a full-width remote slot, or clear the highlight.
    pub fn hover_graph_slot(&mut self, slot: Option<u32>) {
        self.hovered_slot = slot;
    }

    /// Return JSON `[cx, cy, span_w, span_h]` to fit all active WebGPU nodes cleanly.
    pub fn fit_graph_json(&mut self) -> &str using alloc: Alloc<'_> {
        let (cx, cy, w, h) =
            graph::fit_bounds(&self.world, self.entries.as_slice(), self.graph_mode);
        self.out_buf.clear();
        let mut ow = CapStringWriter::new(&mut self.out_buf, alloc);
        let formatted = write!(ow, "[{:.2},{:.2},{:.2},{:.2}]", cx, cy, w, h);
        self.render_error = ow.finish().map_err(RenderError::Alloc)
            .and_then(|()| formatted.map_err(RenderError::Format)).err();
        if self.render_error.is_some() {
            self.out_buf.clear();
        }
        self.out_buf.as_str()
    }

    /// Return JSON status for the `.page-find` bar and topbar counts.
    pub fn render_status_json(&mut self) -> &str using alloc: Alloc<'_> {
        let arch_cnt = self.snapshot_stat("archetypes");
        let comp_cnt = self.snapshot_stat("components");
        let ent_cnt = self.snapshot_stat("entities");
        let has_builtins = self.snapshot_list("entities").is_some_and(|es| {
            es.iter().any(|v| v.as_map().is_some_and(is_builtin))
        });
        let n = self.find_matches.len();
        let cur_idx = self.find_cur.map_or(0, |i| i + 1);
        let q_empty = self.find_query.as_str().trim().is_empty();
        self.out_buf.clear();
        let mut ow = CapStringWriter::new(&mut self.out_buf, alloc);
        let formatted = write!(
            ow,
            r#"{{"view":"{}","graphMode":"{}","selected":{},"entities":{},"archetypes":{},"components":{},"hasBuiltins":{},"showBuiltins":{},"findOpen":{},"findTotal":{},"findCur":{},"findNone":{}}}"#,
            self.active_view.as_str(),
            if self.graph_mode == GraphMode::Spatial { "spatial" } else { "relational" },
            self.selected_slot.map_or(-1i64, i64::from),
            ent_cnt,
            arch_cnt,
            comp_cnt,
            has_builtins,
            !self.hide_builtins,
            self.find_open,
            n,
            cur_idx,
            !q_empty && n == 0,
        );
        self.render_error = ow.finish().map_err(RenderError::Alloc)
            .and_then(|()| formatted.map_err(RenderError::Format)).err();
        if self.render_error.is_some() {
            self.out_buf.clear();
        }
        self.out_buf.as_str()
    }

    /// Render the complete compact left sidebar HTML (Hierarchy + Prefabs + icon-labeled footer).
    pub fn render_sidebar(&mut self) -> &str using alloc: Alloc<'_> {
        let mut out_buf = guard(CapString::new(), alloc);
        let mut out = CapStringWriter::new(&mut out_buf.0, alloc);
        let result = self.write_sidebar(&mut out);
        self.render_error = out.finish().map_err(RenderError::Alloc).and(result).err();
        if self.render_error.is_some() {
            return "";
        }
        swap_linear(&mut self.out_buf, &mut out_buf.0);
        self.out_buf.as_str()
    }

    fn write_sidebar(&self, out: &mut CapStringWriter<'_, '_>) -> Result<(), RenderError> using alloc: Alloc<'_> {
        out.write_str(r##"<div class="sidetop"><a class="brand" href="#" data-act="home" title="Blaze ECS Explorer">"##)?;
        out.write_str(BLAZE_LOGO_SVG)?;
        out.write_str(r#"<span>blaze</span><span class="sub">ecs</span></a><button class="iconbtn" id="btnSpawn" type="button" title="Spawn entity">"#)?;
        write_icon(out, Icon::Plus, 14, "")?;
        out.write_str(r#"</button></div>"#)?;

        out.write_str(r#"<button class="searchbtn" id="btnOpenFind" type="button">"#)?;
        write_icon(out, Icon::Search, 13, "")?;
        out.write_str(r#"<span>Find…</span><kbd>⌘F</kbd></button>"#)?;

        out.write_str(r#"<div class="scrollbox"><div class="navlist" id="navList"><div class="glide-hov" id="glideHov"></div>"#)?;

        let vis_count = self.entries.len();
        out.write_str(r#"<details class="sec" open><summary class="sechead">"#)?;
        write_icon(out, Icon::Caret, 11, " chev")?;
        write_icon(out, Icon::Tree, 12, " sec-ico")?;
        write!(out, r#"<span>Hierarchy</span><span class="cnt">{}</span></summary><div id="tree">"#, vis_count)?;

        self.write_hierarchy_tree(out)?;

        out.write_str(r#"</div></details>"#)?;

        let prefabs = self.snapshot_list("prefabs");
        let prefab_count = prefabs.map_or(0, |p| p.len());
        out.write_str(r#"<details class="sec" open><summary class="sechead">"#)?;
        write_icon(out, Icon::Caret, 11, " chev")?;
        write_icon(out, Icon::Diamond, 12, " sec-ico")?;
        write!(out, r#"<span>Prefabs</span><span class="cnt">{}</span></summary><div id="prefabs">"#, prefab_count)?;

        if let Some(prefabs) = prefabs {
            if prefabs.is_empty() {
                out.write_str(r#"<div class="empty-sm">None</div>"#)?;
            } else {
                for pv in prefabs {
                    let Some(pm) = pv.as_map() else { continue };
                    let Some(slot) = map_u32(pm, "slot") else { continue };
                    let is_sel = self.selected_slot == Some(slot);
                    write!(
                        out,
                        r#"<div class="row" data-slot="{}"{}>"#,
                        slot,
                        if is_sel { r#" aria-current="page""# } else { "" }
                    )?;
                    write_icon(out, Icon::Diamond, 12, " row-ico fire")?;
                    out.write_str(r#"<span class="label">"#)?;
                    write_entity_label_escaped(out, pm, slot)?;
                    write!(
                        out,
                        r#"</span><button class="inst" data-inst="{}" type="button" title="Instantiate from prefab">"#,
                        slot
                    )?;
                    write_icon(out, Icon::Plus, 11, "")?;
                    out.write_str(r#"</button></div>"#)?;
                }
            }
        }
        out.write_str(r#"</div></details></div></div>"#)?;

        let ent_cnt = self.snapshot_stat("entities");
        let arch_cnt = self.snapshot_stat("archetypes");
        write!(
            out,
            r#"<div class="foot"><div class="foot-stats" title="{} entities · {} archetype tables"><span class="fstat">"#,
            ent_cnt, arch_cnt
        )?;
        write_icon(out, Icon::Cube, 12, "")?;
        write!(out, r#"{}</span><span class="fstat">"#, ent_cnt)?;
        write_icon(out, Icon::Table, 12, "")?;
        write!(out, r#"{}</span></div><div class="foot-acts">"#, arch_cnt)?;
        out.write_str(r#"<button class="iconbtn sm" id="btnJson" type="button" title="Export world JSON">"#)?;
        write_icon(out, Icon::Braces, 13, "")?;
        out.write_str(r#"</button><button class="iconbtn sm" id="btnTab" type="button" title="Export world TAB">"#)?;
        write_icon(out, Icon::Rows, 13, "")?;
        out.write_str(r#"</button><button class="iconbtn sm" id="btnTheme" type="button" title="Toggle light / dark">"#)?;
        write_icon(out, Icon::Contrast, 13, "")?;
        out.write_str(r#"</button></div></div>"#)?;
        Ok(())
    }

    /// Iterative (zero-recursion) hierarchy tree renderer using an explicit stack.
    fn write_hierarchy_tree(&self, out: &mut CapStringWriter<'_, '_>) -> Result<(), RenderError> using alloc: Alloc<'_> {
        let Some(ents) = self.snapshot_list("entities") else {
            out.write_str(r#"<div class="empty-sm">Loading…</div>"#)?;
            return Ok(());
        };
        let mut vis_slots = guard(CapVec::<u32>::new(), alloc);
        for e in self.entries.as_slice() {
            vis_slots.0.try_push(e.slot).map_err(|r| r.why)?;
        }
        if vis_slots.0.is_empty() {
            out.write_str(r#"<div class="empty-sm">No entities</div>"#)?;
            return Ok(());
        }

        vis_slots.0.as_mut_slice().sort_unstable();
        let mut seen = guard(CapVec::<u32>::new(), alloc);
        seen.0.try_extend_from_slice(vis_slots.0.as_slice())?;
        // Per-visible-slot flags keep malformed cyclic child lists from revisiting a subtree.
        const VISITED: u32 = 1;
        const COLLAPSED: u32 = 2;
        const HIT: u32 = 4;
        seen.0.as_mut_slice().fill(0);
        for slot in self.collapsed_tree.as_slice() {
            if let Ok(i) = vis_slots.0.as_slice().binary_search(slot) {
                let Some(flags) = seen.0.as_mut_slice().get_mut(i) else { return Ok(()) };
                *flags |= COLLAPSED;
            }
        }
        if self.find_open {
            for m in self.find_matches.as_slice() {
                if let Ok(i) = vis_slots.0.as_slice().binary_search(&m.slot) {
                    let Some(flags) = seen.0.as_mut_slice().get_mut(i) else { return Ok(()) };
                    *flags |= HIT;
                }
            }
        }
        let mut stack = guard(CapVec::<(u32, bool)>::new(), alloc);
        let mut roots = guard(CapVec::<u32>::new(), alloc);
        for ev in ents {
            let Some(em) = ev.as_map() else { continue };
            let Some(slot) = map_u32(em, "slot") else { continue };
            if vis_slots.0.as_slice().binary_search(&slot).is_err() {
                continue;
            }
            let has_vis_parent = em
                .get("parents")
                .and_then(Value::as_list)
                .is_some_and(|ps| {
                    ps.iter()
                        .filter_map(val_u32)
                        .any(|p| vis_slots.0.as_slice().binary_search(&p).is_ok())
                });
            if !has_vis_parent {
                roots.0.try_push(slot).map_err(|r| r.why)?;
            }
        }
        for &rslot in roots.0.as_slice().iter().rev() {
            stack.0.try_push((rslot, false)).map_err(|r| r.why)?;
        }

        let cur_match_slot = if self.find_open {
            self.find_cur.and_then(|i| self.find_matches.as_slice().get(i)).map(|m| m.slot)
        } else {
            None
        };

        while let Some((slot, is_close)) = stack.0.pop() {
            if is_close {
                out.write_str("</div>")?;
                continue;
            }
            let Ok(i) = vis_slots.0.as_slice().binary_search(&slot) else { continue };
            let Some(flag) = seen.0.as_mut_slice().get_mut(i) else { continue };
            if *flag & VISITED != 0 {
                continue;
            }
            *flag |= VISITED;
            let Some(em) = self.entity_map_by_slot(slot) else { continue };
            let is_prefab = map_bool(em, "is_prefab").unwrap_or(false);
            let is_sel = self.selected_slot == Some(slot);
            let is_shut = *flag & COLLAPSED != 0;
            let is_hit = *flag & HIT != 0;
            let is_cur = cur_match_slot == Some(slot);

            let mut kids = guard(CapVec::<u32>::new(), alloc);
            if let Some(cl) = em.get("children").and_then(Value::as_list) {
                for cv in cl {
                    if let Some(cs) = val_u32(cv) {
                        if vis_slots.0.as_slice().binary_search(&cs).is_ok() {
                            kids.0.try_push(cs).map_err(|r| r.why)?;
                        }
                    }
                }
            }
            let has_kids = !kids.0.is_empty();

            out.write_str(r#"<div class="row"#)?;
            if is_hit {
                out.write_str(" find-hit")?;
            }
            if is_cur {
                out.write_str(" find-cur")?;
            }
            write!(
                out,
                r#"" data-slot="{}"{}>"#,
                slot,
                if is_sel { r#" aria-current="page""# } else { "" }
            )?;

            write!(
                out,
                r#"<span class="twisty{}" data-toggle="{}">"#,
                if !has_kids {
                    " leaf"
                } else if is_shut {
                    " shut"
                } else {
                    ""
                },
                slot
            )?;
            write_icon(out, Icon::Caret, 10, "")?;
            out.write_str("</span>")?;

            if is_prefab {
                write_icon(out, Icon::Diamond, 12, " row-ico fire")?;
            } else if has_kids {
                write_icon(out, Icon::Layers, 12, " row-ico")?;
            } else {
                write_icon(out, Icon::Cube, 12, " row-ico")?;
            }

            out.write_str(r#"<span class="label">"#)?;
            let name = map_str(em, "name").unwrap_or("");
            if name.is_empty() {
                let mut fb = blaze_own::FixedString::<32>::new();
                // The prefix and decimal u32 fit in 17 bytes.
                write!(fb, "entity_{}", slot)?;
                self.write_highlighted(out, fb.as_str(), is_cur)?;
            } else {
                self.write_highlighted(out, name, is_cur)?;
            }
            write!(out, r#"</span><span class="num">{}</span></div>"#, slot)?;

            if has_kids && !is_shut {
                out.write_str(r#"<div class="kids">"#)?;
                stack.0.try_push((slot, true)).map_err(|r| r.why)?;
                for &kslot in kids.0.as_slice().iter().rev() {
                    stack.0.try_push((kslot, false)).map_err(|r| r.why)?;
                }
            }
        }
        Ok(())
    }

    /// Render the active main view HTML (`Inspector` / `Graph` / `Archetypes` / `Query` / `Schemas`).
    pub fn render_main(&mut self) -> &str using alloc: Alloc<'_> {
        let mut out_buf = guard(CapString::new(), alloc);
        let mut out = CapStringWriter::new(&mut out_buf.0, alloc);
        let result = match self.active_view {
            ViewKind::Inspector => self.write_inspector(&mut out),
            ViewKind::Graph => self.write_graph_view(&mut out),
            ViewKind::Archetypes => self.write_archetypes(&mut out),
            ViewKind::Query => self.write_query(&mut out),
            ViewKind::Schemas => self.write_schemas(&mut out),
        };
        self.render_error = out.finish().map_err(RenderError::Alloc).and(result).err();
        if self.render_error.is_some() {
            return "";
        }
        swap_linear(&mut self.out_buf, &mut out_buf.0);
        self.out_buf.as_str()
    }

    fn write_inspector(&self, out: &mut CapStringWriter<'_, '_>) -> Result<(), RenderError> using alloc: Alloc<'_> {
        let Some(slot) = self.selected_slot else {
            out.write_str(r#"<div class="empty">Select an entity from the hierarchy to inspect and live-edit its components.</div>"#)?;
            return Ok(());
        };
        let Some(em) = self.entity_map_by_slot(slot) else {
            out.write_str(r#"<div class="empty">Select an entity from the hierarchy.</div>"#)?;
            return Ok(());
        };

        let generation = map_u32(em, "gen").unwrap_or(0);
        let table_id = map_u32(em, "table_id").unwrap_or(0);
        let is_prefab = map_bool(em, "is_prefab").unwrap_or(false);
        let cur_match = if self.find_open {
            self.find_cur.and_then(|i| self.find_matches.as_slice().get(i))
        } else {
            None
        };
        let is_ent_cur = cur_match.is_some_and(|m| m.slot == slot && m.kind == MatchKind::Entity);

        let mut chain = guard(CapVec::<u32>::new(), alloc);
        let mut walk = Some(slot);
        let mut depth_guard = 0usize;
        while let Some(ws) = walk {
            if depth_guard >= 16 {
                break;
            }
            depth_guard += 1;
            chain.0.try_push(ws).map_err(|r| r.why)?;
            walk = self
                .entity_map_by_slot(ws)
                .and_then(|m| m.get("parents"))
                .and_then(Value::as_list)
                .and_then(|l| l.first())
                .and_then(val_u32);
        }

        out.write_str(r#"<div class="ehead">"#)?;
        if chain.0.len() > 1 {
            out.write_str(r#"<div class="crumb">"#)?;
            let mut first_crumb = true;
            for &ps in chain.0.as_slice().iter().skip(1).rev() {
                if !first_crumb {
                    out.write_str(r#"<span class="sep">/</span>"#)?;
                }
                first_crumb = false;
                write!(out, r#"<a data-jump="{}">"#, ps)?;
                if let Some(pm) = self.entity_map_by_slot(ps) {
                    write_entity_label_escaped(out, pm, ps)?;
                } else {
                    write!(out, "{}", ps)?;
                }
                out.write_str("</a>")?;
            }
            out.write_str(r#"<span class="sep">/</span></div>"#)?;
        }

        out.write_str(r#"<div class="ehead-main"><div class="ehead-left">"#)?;
        if is_prefab {
            write_icon(out, Icon::Diamond, 17, " title-ico fire")?;
        } else {
            write_icon(out, Icon::Cube, 17, " title-ico")?;
        }
        out.write_str("<h1>")?;
        let name = map_str(em, "name").unwrap_or("");
        if name.is_empty() {
            let mut fb = blaze_own::FixedString::<32>::new();
            // The prefix and decimal u32 fit in 17 bytes.
            write!(fb, "entity_{}", slot)?;
            self.write_highlighted(out, fb.as_str(), is_ent_cur)?;
        } else {
            self.write_highlighted(out, name, is_ent_cur)?;
        }
        out.write_str("</h1>")?;

        write!(out, r#"<div class="stat-pills"><span class="spill" title="Entity slot {}">"#, slot)?;
        write_icon(out, Icon::Slot, 12, "")?;
        write!(out, r#"{}</span><span class="spill" title="Generation {}">"#, slot, generation)?;
        write_icon(out, Icon::Gen, 12, "")?;
        write!(out, r#"{}</span><span class="spill" title="Archetype table {}">"#, generation, table_id)?;
        write_icon(out, Icon::Table, 12, "")?;
        write!(out, r#"{}</span>"#, table_id)?;

        if is_prefab {
            out.write_str(r#"<span class="isa-chip" title="Prefab archetype">"#)?;
            write_icon(out, Icon::Diamond, 11, "")?;
            out.write_str("Prefab</span>")?;
        }
        if let Some(prefabs) = em.get("prefabs").and_then(Value::as_list) {
            for pv in prefabs {
                if let Some(ps) = val_u32(pv) {
                    write!(out, r#"<a class="isa-chip" data-jump="{}" title="Inherits prefab (IsA)">"#, ps)?;
                    write_icon(out, Icon::Link, 11, "")?;
                    if let Some(pm) = self.entity_map_by_slot(ps) {
                        write_entity_label_escaped(out, pm, ps)?;
                    } else {
                        write!(out, "{}", ps)?;
                    }
                    out.write_str("</a>")?;
                }
            }
        }
        out.write_str("</div></div>")?;

        out.write_str(r#"<div class="ehead-acts"><button class="iconbtn" data-open-graph="1" type="button" title="Focus in WebGPU Graph">"#)?;
        write_icon(out, Icon::Graph, 14, "")?;
        out.write_str("</button>")?;
        if !map_bool(em, "is_reserved").unwrap_or_else(|| is_builtin(em)) {
            out.write_str(r#"<button class="iconbtn danger" id="btnDeleteEnt" type="button" title="Delete entity">"#)?;
            write_icon(out, Icon::Trash, 14, "")?;
            out.write_str("</button>")?;
        }
        out.write_str("</div></div>")?;

        let cur_parent = em
            .get("parents")
            .and_then(Value::as_list)
            .and_then(|l| l.first())
            .and_then(val_u32);

        out.write_str(r#"<div class="props-bar"><div class="prop-group" title="Parent entity (ChildOf)">"#)?;
        write_icon(out, Icon::Parent, 13, " prop-ico")?;
        out.write_str(r#"<select class="flat-select" id="selParent" aria-label="Parent entity"><option value="">Root</option>"#)?;
        if let Some(ents) = self.snapshot_list("entities") {
            for ev in ents {
                let Some(om) = ev.as_map() else { continue };
                let Some(os) = map_u32(om, "slot") else { continue };
                if os == slot {
                    continue;
                }
                if self.hide_builtins && is_builtin(om) {
                    continue;
                }
                write!(
                    out,
                    r#"<option value="{}"{}>"#,
                    os,
                    if cur_parent == Some(os) { " selected" } else { "" }
                )?;
                write_entity_label_escaped(out, om, os)?;
                out.write_str("</option>")?;
            }
        }
        out.write_str(r#"</select></div><span class="prop-sep"></span><div class="prop-group" title="Entity tags">"#)?;
        write_icon(out, Icon::Tag, 13, " prop-ico")?;

        if let Some(tags) = em.get("tags").and_then(Value::as_list) {
            for tv in tags {
                if let Some(t) = tv.as_str() {
                    out.write_str(r#"<span class="tag">"#)?;
                    self.write_highlighted(out, t, false)?;
                    out.write_str(r#"<button data-rm-tag=""#)?;
                    write_html_escaped(out, t)?;
                    out.write_str(r#"" type="button" title="Remove tag">"#)?;
                    write_icon(out, Icon::Close, 10, "")?;
                    out.write_str("</button></span>")?;
                }
            }
        }
        out.write_str(r#"<input class="tag-add" id="inTag" placeholder="+ tag" aria-label="Add tag"></div></div></div>"#)?;

        let comps_map = em.get("components").and_then(Value::as_map);
        let comp_cnt = comps_map.map_or(0, Map::len);
        let all_shut = comp_cnt > 0
            && comps_map.is_some_and(|cm| {
                cm.iter()
                    .all(|(k, _)| self.collapsed_comps.as_slice().iter().any(|c| c.as_str() == k))
            });

        out.write_str(r#"<div class="comp-bar"><div class="comp-bar-l"><span class="comp-bar-title">"#)?;
        write_icon(out, Icon::Layers, 13, "")?;
        write!(out, r#"<span>Components</span><span class="mono cnt-pill">{}</span></span>"#, comp_cnt)?;
        if comp_cnt > 0 {
            write!(
                out,
                r#"<button class="iconbtn sm" id="btnToggleAllComps" type="button" title="{}">"#,
                if all_shut { "Expand all components" } else { "Collapse all components" }
            )?;
            write_icon(out, if all_shut { Icon::Unfold } else { Icon::Fold }, 13, "")?;
            out.write_str("</button>")?;
        }
        out.write_str(r#"</div><div class="comp-bar-r">"#)?;

        if let Some(all_comps) = self.snapshot_list("components") {
            let mut attachable_any = false;
            for cv in all_comps {
                let Some(cm) = cv.as_map() else { continue };
                if !map_bool(cm, "reflected").unwrap_or(false)
                    || map_bool(cm, "is_sparse") == Some(true)
                    || map_bool(cm, "ambiguous") == Some(true)
                {
                    continue;
                }
                let Some(cname) = map_str(cm, "name") else { continue };
                if comps_map.is_some_and(|m| m.get(cname).is_some()) {
                    continue;
                }
                if !attachable_any {
                    out.write_str(r#"<select class="flat-select framed" id="attachSel" aria-label="Attach component">"#)?;
                    attachable_any = true;
                }
                out.write_str(r#"<option value=""#)?;
                write_html_escaped(out, cname)?;
                out.write_str(r#"">"#)?;
                write_html_escaped(out, cname)?;
                out.write_str("</option>")?;
            }
            if attachable_any {
                out.write_str(r#"</select><button class="btn-subtle" id="btnAttach" type="button" title="Attach component">"#)?;
                write_icon(out, Icon::Plus, 12, "")?;
                out.write_str("<span>Attach</span></button>")?;
            }
        }
        out.write_str("</div></div>")?;

        if comp_cnt == 0 {
            out.write_str(r#"<div class="empty">No components attached.</div>"#)?;
            return Ok(());
        }
        out.write_str(r#"<div class="comp-grid">"#)?;
        if let Some(cm) = comps_map {
            for (cname, cval) in cm.iter() {
                let is_open = !self.collapsed_comps.as_slice().iter().any(|c| c.as_str() == cname);
                let is_comp_cur =
                    cur_match.is_some_and(|m| m.slot == slot && self.match_comp(m) == cname);
                let component = self.component_by_name(cname);
                let size_bytes = component.and_then(|m| map_u32(m, "size"));
                let schema = component.and_then(|m| m.get("schema")).and_then(Value::as_map);
                let c_ico = Self::component_shape_icon(schema, cval);

                out.write_str(r#"<details class="comp-card" data-cname=""#)?;
                write_html_escaped(out, cname)?;
                write!(out, r#""{}><summary>"#, if is_open { " open" } else { "" })?;
                write_icon(out, Icon::Caret, 11, " chev")?;
                write_icon(out, c_ico, 13, " comp-ico")?;
                out.write_str(r#"<span class="comp-name">"#)?;
                self.write_highlighted(
                    out,
                    cname,
                    is_comp_cur && cur_match.is_some_and(|m| m.kind == MatchKind::Comp),
                )?;
                out.write_str("</span>")?;
                if let Some(sz) = size_bytes {
                    write!(out, r#"<span class="comp-size" title="{} bytes">{}B</span>"#, sz, sz)?;
                }
                out.write_str(r#"<span class="comp-status" id="st_"#)?;
                write_html_escaped(out, cname)?;
                out.write_str(r#""></span><button class="comp-copy" data-copy-comp=""#)?;
                write_html_escaped(out, cname)?;
                out.write_str(r#"" type="button" title="Copy JSON">"#)?;
                write_icon(out, Icon::Copy, 12, "")?;
                out.write_str(r#"</button></summary><div class="comp-body">"#)?;

                let sparse = component.and_then(|m| map_bool(m, "is_sparse")) == Some(true);
                if component.and_then(|m| map_bool(m, "ambiguous")) == Some(true) {
                    out.write_str("Ambiguous component name · read only")?;
                    if let Some(records) = cval.as_list() {
                        for record in records {
                            let Some(id) = record.get("id").and_then(val_u32) else { continue };
                            let Some(value) = record.get("value") else { continue };
                            write!(out, "<div>Component {} · ", id)?;
                            let text = blaze_json::to_string_in(value, blaze_json::WriteOptions::COMPACT, alloc)
                                .map_err(|err| RenderError::Json(err.what))?;
                            write_html_escaped(out, text.as_str())?;
                            out.write_str("</div>")?;
                        }
                    }
                    out.write_str("</div></details>")?;
                    continue;
                }
                if sparse {
                    out.write_str("<fieldset disabled><legend>Sparse · read only</legend>")?;
                }
                self.write_component_fields(out, cname, cval, schema, cur_match, is_comp_cur)?;
                if sparse {
                    out.write_str("</fieldset>")?;
                }

                out.write_str("</div></details>")?;
            }
        }
        out.write_str("</div>")?;
        Ok(())
    }

    fn write_component_fields(
        &self,
        out: &mut CapStringWriter<'_, '_>,
        cname: &str,
        cval: &Value<Alloc<'a>>,
        schema: Option<&Map<Alloc<'a>>>,
        cur_match: Option<&FindMatch>,
        is_comp_cur: bool,
    ) -> Result<(), RenderError> using alloc: Alloc<'_> {
        if cval.as_str() == Some("<opaque>") {
            out.write_str(r#"<div class="well"><span class="well-k">value</span><span class="mono" style="margin-left:auto;font-size:11px;color:var(--ink-4)">opaque</span></div>"#)?;
            return Ok(());
        }

        let mut fields = guard(CapVec::<(&str, &str, Option<&Value<Alloc<'a>>>)>::new(), alloc);
        if let Some(sm) = schema {
            if map_str(sm, "kind") == Some("struct") {
                if let Some(flist) = sm.get("fields").and_then(Value::as_list) {
                    let val_map = cval.as_map();
                    for fv in flist {
                        if let Some(fm) = fv.as_map() {
                            let fname = map_str(fm, "name").unwrap_or("");
                            let ftype = map_str(fm, "type").unwrap_or("str");
                            let v = val_map.and_then(|vm| vm.get(fname));
                            fields.0.try_push((fname, ftype, v)).map_err(|r| r.why)?;
                        }
                    }
                }
            }
        }

        if fields.0.is_empty() {
            if let Some(vm) = cval.as_map() {
                for (fk, fv) in vm.iter() {
                    let ftype = match fv {
                        Value::Bool(_) => "bool",
                        Value::Int(_) => "i64",
                        Value::Float(_) => "f64",
                        Value::Null | Value::Text(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_) => "str",
                    };
                    fields.0.try_push((fk, ftype, Some(fv))).map_err(|r| r.why)?;
                }
            } else {
                let ftype = schema
                    .and_then(|m| map_str(m, "type"))
                    .unwrap_or("f64");
                let is_num = is_numeric_type(ftype);
                if let Value::Bool(value) = cval {
                    out.write_str(r#"<label class="well well-bool">value<input type="checkbox" data-comp=""#)?;
                    write_html_escaped(out, cname)?;
                    write!(out, r#"" data-direct="1" data-type="bool"{}></label>"#,
                        if *value { " checked" } else { "" })?;
                    return Ok(());
                }
                out.write_str(r#"<div class="well" title=""#)?;
                write_html_escaped(out, ftype)?;
                out.write_str(r#"">"#)?;
                out.write_str(r#"<span class="well-k"#)?;
                if is_num {
                    out.write_str(r#" scrub" data-scrub="1""#)?;
                } else {
                    out.write_str(r#"""#)?;
                }
                out.write_str(r#">value</span><input type=""#)?;
                out.write_str(if is_num { "number" } else { "text" })?;
                out.write_str(r#"" step="any" data-comp=""#)?;
                write_html_escaped(out, cname)?;
                out.write_str(r#"" data-direct="1" data-type=""#)?;
                write_html_escaped(out, ftype)?;
                out.write_str(r#"" value=""#)?;
                write_value_inline(out, cval)?;
                out.write_str(r#""></div>"#)?;
                return Ok(());
            }
        }

        let n = fields.0.len();
        let mut i = 0usize;
        let mut scalar_start = 0usize;
        let mut scalar_len = 0usize;

        while i < n {
            let mut run = 0usize;
            while run < 4 {
                let Some(f) = fields.0.as_slice().get(i + run) else { break };
                if is_numeric_type(f.1) && f.0.len() <= 4 {
                    run += 1;
                } else {
                    break;
                }
            }
            if run >= 2 {
                if scalar_len > 0 {
                    if let Some(sl) = fields.0.as_slice().get(scalar_start..scalar_start + scalar_len)
                    {
                        self.write_scalar_grid(out, cname, sl, cur_match, is_comp_cur)?;
                    }
                    scalar_len = 0;
                }
                write!(out, r#"<div class="vec-row n{}">"#, run)?;
                if let Some(vsl) = fields.0.as_slice().get(i..i + run) {
                    for f in vsl {
                        let is_fcur =
                            is_comp_cur && cur_match.is_some_and(|m| self.match_field(m) == f.0);
                        self.write_field_well(out, cname, f.0, f.1, f.2, is_fcur)?;
                    }
                }
                out.write_str("</div>")?;
                i += run;
                scalar_start = i;
            } else {
                if scalar_len == 0 {
                    scalar_start = i;
                }
                scalar_len += 1;
                i += 1;
            }
        }
        if scalar_len > 0 {
            if let Some(sl) = fields.0.as_slice().get(scalar_start..scalar_start + scalar_len) {
                self.write_scalar_grid(out, cname, sl, cur_match, is_comp_cur)?;
            }
        }
        Ok(())
    }

    fn write_scalar_grid(
        &self,
        out: &mut CapStringWriter<'_, '_>,
        cname: &str,
        slice: &[(&str, &str, Option<&Value<Alloc<'a>>>)],
        cur_match: Option<&FindMatch>,
        is_comp_cur: bool,
    ) -> Result<(), RenderError> {
        write!(out, r#"<div class="kv-grid{}">"#, if slice.len() == 1 { " n1" } else { "" })?;
        for &(fname, ftype, fval) in slice {
            let is_fcur = is_comp_cur && cur_match.is_some_and(|m| self.match_field(m) == fname);
            self.write_field_well(out, cname, fname, ftype, fval, is_fcur)?;
        }
        out.write_str("</div>")?;
        Ok(())
    }

    fn write_field_well(
        &self,
        out: &mut CapStringWriter<'_, '_>,
        cname: &str,
        fname: &str,
        ftype: &str,
        fval: Option<&Value<Alloc<'a>>>,
        is_cur: bool,
    ) -> Result<(), RenderError> {
        let is_bool = ftype == "bool" || matches!(fval, Some(Value::Bool(_)));
        let is_num = !is_bool && is_numeric_type(ftype);

        if is_bool {
            let checked = matches!(fval, Some(Value::Bool(true)));
            out.write_str(r#"<label class="well well-bool" title=""#)?;
            write_html_escaped(out, fname)?;
            out.write_str(r#": bool"><span class="well-k">"#)?;
            self.write_highlighted(out, fname, is_cur)?;
            out.write_str(r#"</span><span class="sw-wrap"><input type="checkbox" data-comp=""#)?;
            write_html_escaped(out, cname)?;
            out.write_str(r#"" data-field=""#)?;
            write_html_escaped(out, fname)?;
            write!(
                out,
                r#"" data-type="bool"{}><span class="sw-track"></span><span class="sw-val">{}</span></span></label>"#,
                if checked { " checked" } else { "" },
                if checked { "true" } else { "false" }
            )?;
            return Ok(());
        }

        let wide = if fname.len() > 11 { " well-wide" } else { "" };
        write!(out, r#"<div class="well{}" title=""#, wide)?;
        write_html_escaped(out, fname)?;
        out.write_str(": ")?;
        write_html_escaped(out, ftype)?;
        write!(
            out,
            r#"{}"><span class="well-k{}"{}>"#,
            if is_num { " — drag label to scrub" } else { "" },
            if is_num { " scrub" } else { "" },
            if is_num { r#" data-scrub="1""# } else { "" }
        )?;
        self.write_highlighted(out, fname, is_cur)?;
        out.write_str(r#"</span><input type=""#)?;
        out.write_str(if is_num { "number" } else { "text" })?;
        out.write_str(r#"" step="any" data-comp=""#)?;
        write_html_escaped(out, cname)?;
        out.write_str(r#"" data-field=""#)?;
        write_html_escaped(out, fname)?;
        out.write_str(r#"" data-type=""#)?;
        write_html_escaped(out, ftype)?;
        out.write_str(r#"" value=""#)?;
        if let Some(v) = fval {
            write_value_inline(out, v)?;
        }
        out.write_str(r#""></div>"#)?;
        Ok(())
    }

    fn write_graph_view(&self, out: &mut CapStringWriter<'_, '_>) -> Result<(), RenderError> {
        let is_spatial = self.graph_mode == GraphMode::Spatial;
        out.write_str(r#"<div class="gpu-stage" id="gpuStage">"#)?;
        out.write_str(r#"<canvas class="gpu-canvas" id="gpuCanvas"></canvas>"#)?;
        out.write_str(r#"<canvas class="gpu-labels" id="gpuLabels"></canvas>"#)?;

        out.write_str(r#"<div class="gpu-hud-tl"><div class="seg">"#)?;
        write!(
            out,
            r#"<button class="seg-btn{}" data-gmode="relational" type="button" title="Force-directed relational ECS graph (ChildOf &amp; IsA)">"#,
            if !is_spatial { " active" } else { "" }
        )?;
        write_icon(out, Icon::Graph, 12, "")?;
        out.write_str("<span>Relational</span></button>")?;
        write!(
            out,
            r#"<button class="seg-btn{}" data-gmode="spatial" type="button" title="Live Transform (x,y,z) &amp; Velocity vectors">"#,
            if is_spatial { " active" } else { "" }
        )?;
        write_icon(out, Icon::Compass, 12, "")?;
        out.write_str("<span>Spatial</span></button></div>")?;
        out.write_str(r#"<button class="gpu-pill" id="btnGpuFit" type="button" title="Fit view (F)">"#)?;
        write_icon(out, Icon::Fit, 12, "")?;
        out.write_str(r#"</button><span class="gpu-badge" id="gpuBackendBadge">WebGPU · WASM ECS</span></div>"#)?;

        if let Some(slot) = self.selected_slot {
            if let Some(em) = self.entity_map_by_slot(slot) {
                let comp_cnt = em.get("components").and_then(Value::as_map).map_or(0, Map::len);
                out.write_str(r#"<div class="gpu-hud-bl"><div class="gpu-sel-row">"#)?;
                write_icon(
                    out,
                    if map_bool(em, "is_prefab").unwrap_or(false) { Icon::Diamond } else { Icon::Cube },
                    13,
                    " fire",
                )?;
                out.write_str(r#"<span class="gpu-sel-name">"#)?;
                write_entity_label_escaped(out, em, slot)?;
                write!(out, r#"</span><span class="spill">"#)?;
                write_icon(out, Icon::Slot, 11, "")?;
                write!(out, r#"{}</span><span class="spill">"#, slot)?;
                write_icon(out, Icon::Layers, 11, "")?;
                write!(out, r#"{}</span>"#, comp_cnt)?;
                out.write_str(r#"<button class="btn-subtle" data-open-insp="1" type="button" title="Open in Inspector">"#)?;
                write_icon(out, Icon::Sliders, 11, "")?;
                out.write_str("<span>Inspect</span></button></div>")?;
                if let Some(entry) = self.entries.as_slice().iter().find(|e| e.slot == slot) {
                    if let Ok(Some(sb)) = self.world.get::<SpatialBody>(entry.entity) {
                        if sb.has_transform {
                            write!(
                                out,
                                r#"<div class="gpu-sel-coords mono">x {:.1} · y {:.1} · z {:.1}{}</div>"#,
                                sb.x,
                                sb.y,
                                sb.z,
                                if sb.has_velocity { " · vel" } else { "" }
                            )?;
                        }
                    }
                }
                out.write_str("</div>")?;
            }
        }

        out.write_str(r#"<div class="gpu-hud-br"><span>drag node · scroll zoom · F fit</span></div>"#)?;
        out.write_str(r#"<div class="gpu-err" id="gpuErr" hidden></div></div>"#)?;
        Ok(())
    }

    fn write_archetypes(&self, out: &mut CapStringWriter<'_, '_>) -> Result<(), RenderError> {
        let archs = self.snapshot_list("archetypes");
        let cnt = archs.map_or(0, |a| a.len());
        let ent_cnt = self.snapshot_stat("entities");
        out.write_str(r#"<div class="view-head"><div class="vh-l">"#)?;
        write_icon(out, Icon::Table, 16, " title-ico")?;
        out.write_str("<h1>Archetypes</h1></div><div class=\"stat-pills\">")?;
        write!(out, r#"<span class="spill" title="{} tables">"#, cnt)?;
        write_icon(out, Icon::Table, 12, "")?;
        write!(out, r#"{}</span><span class="spill" title="{} entities">"#, cnt, ent_cnt)?;
        write_icon(out, Icon::Cube, 12, "")?;
        write!(out, r#"{}</span></div></div>"#, ent_cnt)?;

        out.write_str(r#"<table class="etable"><thead><tr><th style="width:58px">"#)?;
        write_icon(out, Icon::Table, 11, " th-ico")?;
        out.write_str(r#"</th><th style="width:68px">"#)?;
        write_icon(out, Icon::Cube, 11, " th-ico")?;
        out.write_str(r#"</th><th style="width:76px">Edges</th><th>Signature</th></tr></thead><tbody>"#)?;
        if let Some(list) = archs {
            for av in list {
                let Some(am) = av.as_map() else { continue };
                let id = map_u32(am, "id").unwrap_or(0);
                let ec = map_u32(am, "entity_count").unwrap_or(0);
                let add_e = map_u32(am, "add_edges").unwrap_or(0);
                let rm_e = map_u32(am, "remove_edges").unwrap_or(0);
                write!(
                    out,
                    r#"<tr><td class="mono muted">{}</td><td class="mono strong">{}</td><td class="mono faint">+{}/-{}</td><td><div class="sig-list">"#,
                    id, ec, add_e, rm_e
                )?;
                if let Some(comps) = am.get("components").and_then(Value::as_list) {
                    if comps.is_empty() {
                        out.write_str(r#"<span class="mono faint">[]</span>"#)?;
                    } else {
                        for cv in comps {
                            if let Some(cs) = cv.as_str() {
                                let is_rel = cs.starts_with('(');
                                let clean = cs.strip_prefix('#').unwrap_or(cs);
                                write!(out, r#"<span class="sig-chip{}">"#, if is_rel { " rel" } else { "" })?;
                                write_html_escaped(out, clean)?;
                                out.write_str("</span>")?;
                            }
                        }
                    }
                }
                out.write_str("</div></td></tr>")?;
            }
        }
        out.write_str("</tbody></table>")?;
        Ok(())
    }

    fn write_query(&self, out: &mut CapStringWriter<'_, '_>) -> Result<(), RenderError> {
        out.write_str(r#"<div class="view-head"><div class="vh-l">"#)?;
        write_icon(out, Icon::Funnel, 16, " title-ico")?;
        out.write_str(r#"<h1>Query</h1></div></div><div class="qbar"><input class="qinput" id="qWith" placeholder="With: Transform, Health" value=""#)?;
        write_html_escaped(out, self.query_with.as_str())?;
        out.write_str(r#""><input class="qinput" id="qWithout" placeholder="Without: Docked" value=""#)?;
        write_html_escaped(out, self.query_without.as_str())?;
        out.write_str(r#""><button class="btn-primary" id="btnRunQ" type="button">Run</button></div>"#)?;

        if let Some(rm) = self.query_result.as_ref().and_then(Value::as_map) {
            let cnt = map_u32(rm, "count").unwrap_or(0);
            write!(out, r#"<div class="stat-pills" style="margin-bottom:8px"><span class="spill">"#)?;
            write_icon(out, Icon::Cube, 12, "")?;
            write!(out, r#"{} matching</span></div>"#, cnt)?;
            out.write_str(r#"<table class="etable"><thead><tr><th>Entity</th><th>Tags</th><th>Components</th></tr></thead><tbody>"#)?;
            if let Some(ents) = rm.get("entities").and_then(Value::as_list) {
                for ev in ents {
                    let Some(em) = ev.as_map() else { continue };
                    let Some(slot) = map_u32(em, "slot") else { continue };
                    write!(out, r#"<tr style="cursor:pointer" data-qslot="{}""#, slot)?;
                    if let Some(generation) = map_u32(em, "gen") {
                        write!(out, r#" data-qgen="{}""#, generation)?;
                    }
                    out.write_str(r#"><td class="strong">"#)?;
                    write_entity_label_escaped(out, em, slot)?;
                    write!(out, r#" <span class="mono faint">{}</span></td><td><div class="sig-list">"#, slot)?;
                    if let Some(tags) = em.get("tags").and_then(Value::as_list) {
                        for tv in tags {
                            if let Some(t) = tv.as_str() {
                                out.write_str(r#"<span class="sig-chip">"#)?;
                                write_html_escaped(out, t)?;
                                out.write_str("</span>")?;
                            }
                        }
                    }
                    out.write_str(r#"</div></td><td class="mono muted" style="font-size:11.5px">"#)?;
                    if let Some(cm) = em.get("components").and_then(Value::as_map) {
                        let mut first = true;
                        for (cn, _) in cm.iter() {
                            if !first {
                                out.write_str(", ")?;
                            }
                            first = false;
                            write_html_escaped(out, cn)?;
                        }
                    }
                    out.write_str("</td></tr>")?;
                }
            }
            out.write_str("</tbody></table>")?;
        } else {
            out.write_str(r#"<div class="empty">Filter entities by component or tag names (comma-separated).</div>"#)?;
        }
        Ok(())
    }

    fn write_schemas(&self, out: &mut CapStringWriter<'_, '_>) -> Result<(), RenderError> {
        let comps = self.snapshot_list("components");
        let cnt = comps.map_or(0, |c| c.len());
        out.write_str(r#"<div class="view-head"><div class="vh-l">"#)?;
        write_icon(out, Icon::Code, 16, " title-ico")?;
        write!(
            out,
            r#"<h1>Schemas</h1></div><span class="emeta">{} components · for&lt;F in fields(T)&gt;</span></div><div class="schema-grid">"#,
            cnt
        )?;
        if let Some(list) = comps {
            for cv in list {
                let Some(cm) = cv.as_map() else { continue };
                let cname = map_str(cm, "name").unwrap_or("Unknown");
                let cid = map_u32(cm, "id").unwrap_or(0);
                let sz = map_u32(cm, "size").unwrap_or(0);
                write!(
                    out,
                    r#"<pre class="schema-block"><span class="cm">// id {} · {}B{}</span>"#,
                    cid, sz, if map_bool(cm, "can_copy") == Some(true) { " · Copy" } else { "" }
                )?;
                out.write_char('\n')?;
                let sm = cm.get("schema").and_then(Value::as_map);
                out.write_str(r#"<span class="kw">struct</span> <span class="ty">"#)?;
                write_html_escaped(out, cname)?;
                if sm.and_then(|m| map_str(m, "kind")) == Some("struct") {
                    out.write_str("</span> {\n")?;
                    if let Some(fl) = sm.and_then(|m| m.get("fields")).and_then(Value::as_list) {
                        for fv in fl {
                            if let Some(fm) = fv.as_map() {
                                let fn_s = map_str(fm, "name").unwrap_or("");
                                let ft_s = map_str(fm, "type").unwrap_or("");
                                out.write_str(r#"    <span class="kw">pub</span> "#)?;
                                write_html_escaped(out, fn_s)?;
                                out.write_str(r#": <span class="ty">"#)?;
                                write_html_escaped(out, ft_s)?;
                                out.write_str("</span>,\n")?;
                            }
                        }
                    }
                    out.write_str("}</pre>")?;
                } else {
                    let kind = sm.and_then(|m| map_str(m, "type")).unwrap_or("opaque");
                    out.write_str(r#"</span>(<span class="ty">"#)?;
                    write_html_escaped(out, kind)?;
                    out.write_str("</span>);</pre>")?;
                }
            }
        }
        out.write_str("</div>")?;
        Ok(())
    }

    // Once the world update commits, close search on failure to avoid showing stale hits.
    fn refresh_open_find(&mut self) using alloc: Alloc<'_> {
        if self.find_open && self.recompute_find(true).is_err() {
            self.find_open = false;
            self.find_cur = None;
            self.find_matches.clear();
            self.find_match_text.clear();
        }
    }

    fn recompute_find(&mut self, keep_current: bool) -> Result<(), RenderError> using alloc: Alloc<'_> {
        let prev = if keep_current {
            self.find_cur
                .and_then(|i| self.find_matches.as_slice().get(i))
                .map(|m| (m.slot, m.kind))
        } else {
            None
        };
        let mut new_matches = guard(CapVec::<FindMatch>::new(), alloc);
        let mut new_match_text = guard(CapString::new(), alloc);
        let q = self.find_query.as_str().trim();
        if !q.is_empty() {
            if let Some(ents) = self.snapshot_list("entities") {
                for ev in ents {
                    let Some(em) = ev.as_map() else { continue };
                    let Some(slot) = map_u32(em, "slot") else { continue };
                    let name = map_str(em, "name").unwrap_or("");
                    if self.hide_builtins && is_builtin(em) {
                        continue;
                    }
                    if contains_icase(name, q) {
                        new_matches.0.try_push(FindMatch {
                            slot,
                            kind: MatchKind::Entity,
                            comp_start: 0,
                            comp_end: 0,
                            field_start: 0,
                            field_end: 0,
                        }).map_err(|r| r.why)?;
                    }
                    if let Some(tags) = em.get("tags").and_then(Value::as_list) {
                        for tv in tags {
                            if let Some(t) = tv.as_str() {
                                if contains_icase(t, q) {
                                    new_matches.0.try_push(FindMatch {
                                        slot,
                                        kind: MatchKind::Tag,
                                        comp_start: 0,
                                        comp_end: 0,
                                        field_start: 0,
                                        field_end: 0,
                                    }).map_err(|r| r.why)?;
                                }
                            }
                        }
                    }
                    if let Some(cm) = em.get("components").and_then(Value::as_map) {
                        for (cn, cv) in cm.iter() {
                            if contains_icase(cn, q) {
                                let comp_start = new_match_text.0.len();
                                new_match_text.0.try_push_str(cn)?;
                                let comp_end = new_match_text.0.len();
                                new_matches.0.try_push(FindMatch {
                                    slot,
                                    kind: MatchKind::Comp,
                                    comp_start,
                                    comp_end,
                                    field_start: 0,
                                    field_end: 0,
                                }).map_err(|r| r.why)?;
                            }
                            if let Some(vm) = cv.as_map() {
                                for (fk, fv) in vm.iter() {
                                    let mut val_str = guard(CapString::new(), alloc);
                                    {
                                        let mut vw = CapStringWriter::new(&mut val_str.0, alloc);
                                        let formatted = write_value_inline(&mut vw, fv);
                                        vw.finish()?;
                                        formatted?;
                                    }
                                    if contains_icase(fk, q)
                                        || contains_icase(val_str.0.as_str(), q)
                                    {
                                        let comp_start = new_match_text.0.len();
                                        new_match_text.0.try_push_str(cn)?;
                                        let comp_end = new_match_text.0.len();
                                        let field_start = new_match_text.0.len();
                                        new_match_text.0.try_push_str(fk)?;
                                        let field_end = new_match_text.0.len();
                                        new_matches.0.try_push(FindMatch {
                                            slot,
                                            kind: MatchKind::Field,
                                            comp_start,
                                            comp_end,
                                            field_start,
                                            field_end,
                                        }).map_err(|r| r.why)?;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        swap_linear(&mut self.find_matches, &mut new_matches.0);
        swap_linear(&mut self.find_match_text, &mut new_match_text.0);

        if self.find_matches.is_empty() {
            self.find_cur = None;
        } else if let Some((ps, pk)) = prev {
            self.find_cur = self
                .find_matches
                .as_slice()
                .iter()
                .position(|m| m.slot == ps && m.kind == pk)
                .or(Some(0));
        } else {
            self.find_cur = self
                .selected_slot
                .and_then(|ss| self.find_matches.as_slice().iter().position(|m| m.slot == ss))
                .or(Some(0));
        }
        Ok(())
    }

    fn step_find(&mut self, delta: i64) using alloc: Alloc<'_> {
        let n = self.find_matches.len();
        if n == 0 {
            return;
        }
        let cur = self.find_cur.unwrap_or(0);
        let next = if delta < 0 {
            if cur == 0 { n - 1 } else { cur - 1 }
        } else {
            (cur + 1) % n
        };
        self.find_cur = Some(next);
        self.reveal_current_match();
    }

    fn reveal_current_match(&mut self) using alloc: Alloc<'_> {
        let Some(idx) = self.find_cur else { return };
        let Some(&m) = self.find_matches.as_slice().get(idx) else { return };
        let slot = m.slot;
        let comp = self.match_comp(&m);
        let comp_pos = if comp.is_empty() {
            None
        } else {
            self.collapsed_comps.as_slice().iter().position(|c| c.as_str() == comp)
        };
        if let Some(p) = comp_pos {
            self.collapsed_comps.remove_swap(p).free();
        }
        self.expand_ancestors(slot);
        self.selected_slot = Some(slot);
        if self.active_view != ViewKind::Graph {
            self.active_view = ViewKind::Inspector;
        }
    }

    fn expand_ancestors(&mut self, slot: u32) {
        let mut cur = Some(slot);
        let mut depth_guard = 0usize;
        while let Some(s) = cur {
            if depth_guard >= 16 {
                break;
            }
            depth_guard += 1;
            let parent = self
                .entity_map_by_slot(s)
                .and_then(|m| m.get("parents"))
                .and_then(Value::as_list)
                .and_then(|l| l.first())
                .and_then(val_u32);
            if let Some(p) = parent {
                if let Some(pos) = self.collapsed_tree.as_slice().iter().position(|&c| c == p) {
                    let _: u32 = self.collapsed_tree.remove_swap(pos);
                }
            }
            cur = parent;
        }
    }

    fn toggle_all_selected_comps(&mut self) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let Some(slot) = self.selected_slot else { return Ok(()) };
        let mut names = guard_vec_linear(CapVec::<CapString>::new(), alloc);
        if let Some(cm) = self
            .entity_map_by_slot(slot)
            .and_then(|m| m.get("components"))
            .and_then(Value::as_map)
        {
            for (cn, _) in cm.iter() {
                let s = CapString::try_from_str(cn)?;
                if let Err(r) = names.0.try_push(s) {
                    r.value.free();
                    return Err(r.why);
                }
            }
        }
        if names.0.is_empty() {
            return Ok(());
        }
        let all_shut = names
            .0
            .as_slice()
            .iter()
            .all(|n| self.collapsed_comps.as_slice().iter().any(|c| c.as_str() == n.as_str()));
        if all_shut {
            for n in names.0.as_slice() {
                if let Some(p) =
                    self.collapsed_comps.as_slice().iter().position(|c| c.as_str() == n.as_str())
                {
                    self.collapsed_comps.remove_swap(p).free();
                }
            }
        } else {
            self.collapsed_comps.try_reserve(names.0.len())?;
            while let Some(s) = names.0.pop() {
                if self.collapsed_comps.as_slice().iter().any(|c| c.as_str() == s.as_str()) {
                    s.free();
                } else if let Err(r) = self.collapsed_comps.try_push(s) {
                    r.value.free();
                    return Err(r.why);
                }
            }
        }
        Ok(())
    }

    fn ensure_selection(&mut self) {
        if self.entries.as_slice().iter().any(|e| Some(e.slot) == self.selected_slot) {
            return;
        }
        self.selected_slot = None;
        if let Some(ents) = self.snapshot_list("entities") {
            for ev in ents {
                let Some(em) = ev.as_map() else { continue };
                let Some(slot) = map_u32(em, "slot") else { continue };
                if self.hide_builtins && is_builtin(em) {
                    continue;
                }
                if !map_bool(em, "is_prefab").unwrap_or(false)
                    && em.get("components").and_then(Value::as_map).is_some_and(|m| m.len() > 1)
                {
                    self.selected_slot = Some(slot);
                    return;
                }
            }
            if let Some(first) = self.entries.as_slice().first() {
                self.selected_slot = Some(first.slot);
            }
        }
    }

    fn write_highlighted(&self, out: &mut CapStringWriter<'_, '_>, text: &str, is_cur: bool) -> Result<(), RenderError> {
        let q = if self.find_open { self.find_query.as_str().trim() } else { "" };
        if q.is_empty() {
            write_html_escaped(out, text)?;
            return Ok(());
        }
        let tb = text.as_bytes();
        let qb = q.as_bytes();
        if qb.len() > tb.len() {
            write_html_escaped(out, text)?;
            return Ok(());
        }
        let mut pos = 0usize;
        while pos + qb.len() <= tb.len() {
            if matches_at_icase(tb, pos, qb) {
                if let Some(hit) = text.get(pos..pos + qb.len()) {
                    write!(out, r#"<mark class="fm{}">"#, if is_cur { " cur" } else { "" })?;
                    write_html_escaped(out, hit)?;
                    out.write_str("</mark>")?;
                    pos += qb.len();
                    continue;
                }
            }
            let ch_len = text.get(pos..).and_then(|s| s.chars().next()).map_or(1, char::len_utf8);
            if let Some(ch_s) = text.get(pos..pos + ch_len) {
                write_html_escaped(out, ch_s)?;
            }
            pos += ch_len;
        }
        if let Some(tail) = text.get(pos..) {
            if !tail.is_empty() {
                write_html_escaped(out, tail)?;
            }
        }
        Ok(())
    }

    fn snapshot_list(&self, key: &str) -> Option<&[Value<Alloc<'a>>]> {
        self.snapshot.as_ref()?.as_map()?.get(key)?.as_list()
    }

    fn snapshot_stat(&self, key: &str) -> u32 {
        self.snapshot
            .as_ref()
            .and_then(Value::as_map)
            .and_then(|m| m.get("stats"))
            .and_then(Value::as_map)
            .and_then(|s| map_u32(s, key))
            .unwrap_or(0)
    }

    fn entity_map_by_slot(&self, slot: u32) -> Option<&Map<Alloc<'a>>> {
        let (_, row, _) = lookup_sorted(self.snapshot_index.as_slice(), slot, |p| p.0)?;
        self.snapshot_list("entities")?.get(row)?.as_map()
    }

    fn component_by_name(&self, name: &str) -> Option<&Map<Alloc<'a>>> {
        self.snapshot_list("components")?
            .iter()
            .filter_map(|value| value.as_map())
            .find(|m| map_str(m, "name") == Some(name))
    }

    fn component_shape_icon(schema: Option<&Map<Alloc<'a>>>, cval: &Value<Alloc<'a>>) -> Icon {
        if cval.as_str() == Some("<opaque>") {
            return schema_icon(0, 0, 0, true);
        }
        let mut total = 0usize;
        let mut num = 0usize;
        let mut bools = 0usize;
        if let Some(fl) = schema.and_then(|m| m.get("fields")).and_then(Value::as_list) {
            for fv in fl {
                if let Some(fm) = fv.as_map() {
                    total += 1;
                    let ft = map_str(fm, "type").unwrap_or("");
                    if ft == "bool" {
                        bools += 1;
                    } else if is_numeric_type(ft) {
                        num += 1;
                    }
                }
            }
        } else if let Some(vm) = cval.as_map() {
            for (_, fv) in vm.iter() {
                total += 1;
                match fv {
                    Value::Bool(_) => bools += 1,
                    Value::Int(_) | Value::Float(_) => num += 1,
                    Value::Null | Value::Text(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_) => {}
                }
            }
        }
        schema_icon(total, num, bools, false)
    }
}

impl<'a, C: ReleaseIn<'a>> DropWith<C> for ExplorerApp<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self {
            world,
            entries,
            snapshot_index,
            entry_names,
            snapshot,
            collapsed_tree,
            collapsed_comps,
            find_query,
            find_matches,
            find_match_text,
            query_with,
            query_without,
            query_result,
            gpu,
            out_buf,
            ..
        } = self;
        world.drop_with(cx);
        cx.buffer(entries);
        cx.buffer(snapshot_index);
        cx.buffer(entry_names.into_bytes());
        drop(snapshot);
        cx.buffer(collapsed_tree);
        cx.drain(collapsed_comps, |text| cx.buffer(text.into_bytes()));
        cx.buffer(find_query.into_bytes());
        cx.buffer(find_matches);
        cx.buffer(find_match_text.into_bytes());
        cx.buffer(query_with.into_bytes());
        cx.buffer(query_without.into_bytes());
        drop(query_result);
        gpu.drop_with(cx);
        cx.buffer(out_buf.into_bytes());
    }
}

fn lookup_sorted<T: Copy, K: Ord>(rows: &[T], key: K, by: impl FnMut(&T) -> K) -> Option<T> {
    let Ok(i) = rows.binary_search_by_key(&key, by) else { return None };
    rows.get(i).copied()
}

fn extract_spatial<'a>(em: &Map<Alloc<'a>>) -> SpatialBody {
    fn coordinate(m: &Map<Alloc<'_>>, key: &str) -> f32 {
        if m.get(key).is_none() { return 0.0; }
        // Invalid coordinates must be skipped by packing, fitting and picking.
        map_f64(m, key).and_then(f64_to_f32_no_cast).unwrap_or(f32::NAN)
    }
    let mut sb = SpatialBody {
        x: 0.0,
        y: 0.0,
        z: 0.0,
        dx: 0.0,
        dy: 0.0,
        dz: 0.0,
        has_transform: false,
        has_velocity: false,
        active: true,
    };
    let Some(cm) = em.get("components").and_then(Value::as_map) else { return sb };
    if let Some(tm) = cm.get("Transform").and_then(Value::as_map) {
        sb.has_transform = true;
        sb.x = coordinate(tm, "x");
        sb.y = coordinate(tm, "y");
        sb.z = coordinate(tm, "z");
        sb.active = map_bool(tm, "active").unwrap_or(true);
    }
    if let Some(vm) = cm.get("Velocity").and_then(Value::as_map) {
        sb.has_velocity = true;
        sb.dx = coordinate(vm, "dx");
        sb.dy = coordinate(vm, "dy");
        sb.dz = coordinate(vm, "dz");
    }
    sb
}

fn is_numeric_type(t: &str) -> bool {
    matches!(
        t,
        "f32" | "f64" | "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64"
            | "usize" | "number"
    )
}

fn map_str<'m, 'a>(m: &'m Map<Alloc<'a>>, key: &str) -> Option<&'m str> {
    m.get(key)?.as_str()
}

fn map_bool<'a>(m: &Map<Alloc<'a>>, key: &str) -> Option<bool> {
    m.get(key)?.as_bool()
}

fn is_builtin(row: &Map<Alloc<'_>>) -> bool {
    map_bool(row, "is_builtin")
        .unwrap_or_else(|| map_str(row, "name").is_some_and(Builtins::is_builtin_name))
}

// Accept legacy slot-only rows, but never downgrade a malformed versioned row.
fn snapshot_identity(row: &Map<Alloc<'_>>) -> Option<(u32, Option<u32>)> {
    let slot = map_u32(row, "slot")?;
    let generation = match row.get("gen") {
        Some(value) => Some(val_u32(value).filter(|&g| g != 0)?),
        None => None,
    };
    if let Some(raw) = row.get("id") {
        if raw.as_u64()? != Entity::from_parts(slot, generation?).raw() {
            return None;
        }
    }
    Some((slot, generation))
}

fn map_u32<'a>(m: &Map<Alloc<'a>>, key: &str) -> Option<u32> {
    val_u32(m.get(key)?)
}

fn val_u32<'a>(v: &Value<Alloc<'a>>) -> Option<u32> {
    let Ok(slot) = u32::try_from(v.as_u64()?) else { return None };
    Some(slot)
}

fn map_f64<'a>(m: &Map<Alloc<'a>>, key: &str) -> Option<f64> {
    match m.get(key)? {
        Value::Float(f) => f.is_finite().then_some(*f),
        Value::Int(n) => {
            let mut buf = blaze_own::FixedString::<64>::new();
            if write!(buf, "{}", n).is_err() { return None; }
            let Ok(value) = buf.as_str().parse::<f64>() else { return None };
            value.is_finite().then_some(value)
        }
        Value::Bool(_) | Value::Null | Value::Text(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_) => None,
    }
}

fn write_entity_label_escaped<'a, W: core::fmt::Write>(
    out: &mut W,
    em: &Map<Alloc<'a>>,
    slot: u32,
) -> Result<(), RenderError> {
    let name = map_str(em, "name").unwrap_or("");
    if name.is_empty() {
        write!(out, "entity_{}", slot)?;
    } else {
        write_html_escaped(out, name)?;
    }
    Ok(())
}

fn write_value_inline<'a, W: core::fmt::Write>(out: &mut W, v: &Value<Alloc<'a>>) -> Result<(), RenderError> {
    match v {
        Value::Null => {}
        Value::Bool(b) => {
            out.write_str(if *b { "true" } else { "false" })?;
        }
        Value::Int(n) => {
            write!(out, "{}", n)?;
        }
        Value::Float(f) => {
            write!(out, "{}", f)?;
        }
        Value::Text(s) => write_html_escaped(out, s.as_str())?,
        Value::Bytes(_) | Value::List(_) | Value::Map(_) => {}
    }
    Ok(())
}

fn write_html_escaped<W: core::fmt::Write>(out: &mut W, s: &str) -> Result<(), RenderError> {
    for ch in s.chars() {
        match ch {
            '&' => {
                out.write_str("&amp;")?;
            }
            '<' => {
                out.write_str("&lt;")?;
            }
            '>' => {
                out.write_str("&gt;")?;
            }
            '"' => {
                out.write_str("&quot;")?;
            }
            c => {
                out.write_char(c)?;
            }
        }
    }
    Ok(())
}

fn matches_at_icase(hay: &[u8], pos: usize, needle: &[u8]) -> bool {
    let Some(sub) = hay.get(pos..pos + needle.len()) else { return false };
    sub.iter().zip(needle.iter()).all(|(a, b)| a.to_ascii_lowercase() == b.to_ascii_lowercase())
}

fn contains_icase(hay: &str, needle: &str) -> bool {
    let hb = hay.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() {
        return true;
    }
    if hb.len() < nb.len() {
        return false;
    }
    let mut i = 0usize;
    while i + nb.len() <= hb.len() {
        if matches_at_icase(hb, i, nb) {
            return true;
        }
        i += 1;
    }
    false
}
