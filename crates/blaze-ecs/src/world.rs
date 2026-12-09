//! Core Flecs 4.2 ECS [`World`] — zero `<A: Allocator>`, 100% `using alloc: Alloc<'_>`,
//! `#[blaze::linear]`, `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`.
//!
//! Includes full Flecs 4.2 primitive parity:
//! - Non-fragmenting `Parent` + `ParentDepth` hierarchy storage (1 table for 1,000+ nested nodes)
//! - Prefabs, `OnInstantiate::{Copy, Inherit, DontInherit}`, `SlotOf`, cached recursive
//!   [`TreeSpawner`], and Reactive Templates & Prefab Variants
//! - Explicit nested deferral (`defer_begin` / `defer_end` + linear [`DeferGuard`] + `Copy` deferral)
//! - `Sparse` out-of-table component storage & `CanToggle` per-table `BitCol` masks (0 moves!)
//! - Multi-term `Monitor` (`OnEnter`/`OnLeave`), data-bearing pairs (`set_pair`/`get_pair`),
//!   and relationship traits (`OneOf`, `Union`, `With`, `OnDeleteTarget::{Remove, Delete, Panic}`, `Any`)
//! - `group_by` / `order_by` queries & full deterministic binary `save_snapshot` / `restore_snapshot`

use core::any::TypeId;
use core::fmt::Write as _;

use blaze_data::{Int, Map, Value};
use blaze_own::cap::{
    FlatMap as CapFlatMap, FlatSet as CapFlatSet, String as CapString, Vec as CapVec,
};
use blaze_own::{
    ABox, Alloc, AllocFailure, Arena, Bump, DropWith, String as OwnString, Vec as OwnVec,
    swap_linear, take_option,
};

use super::column::{
    AnyColumn, AnySparseColumn, ComponentMeta, SnapshotCodec, downcast_sparse, downcast_sparse_mut,
    downcast_typed_mut, enable_codec_any, enable_codec_sparse_any, enable_copy_any,
    enable_copy_sparse_any, enable_reflect_any, enable_reflect_sparse_any, make_column_plain,
    make_sparse_plain, validate_reflected_value,
};
use super::defer::{
    DeferGuard, DeferQueue, DeferredOp, box_deferred_pair_set, box_deferred_set,
    box_deferred_set_copy,
};
use super::error::EcsError;
use super::fetch::{QueryFetch, TypedQuery};
use super::guarded::{
    CapStringWriter, bump_flatmap_linear_key, bump_flatmap_linear_val, dismiss, dismiss_in,
    drop_flatmap_linear_key, drop_flatmap_linear_val, guard, guard_flatmap_linear_key, guard_in,
    guard_vec_linear, insert_linear_key, insert_linear_val, push_linear, push_linear_in,
};
use super::id::{
    Builtins, ComponentId, Entity, Id, OnDeletePolicy, OnInstantiate, Parent, ParentDepth,
    TableId, u32_to_usize, usize_to_u32,
};
use super::observer::{
    DEFAULT_OBSERVER_CAP, Event, EventKind, Monitor, MonitorId, Observer, ObserverCallback,
    ObserverId,
};
use super::prefab::{
    ActiveTemplateBinding, TemplateBindingRule, TreeInstance, TreeNodeSpec, TreeSpawner,
    push_template_rule,
};
use super::query::{CachedQuery, GroupedEntities, QueryGroup, QuerySpec, QueryTerm};
use super::reflect::{ReflectComponent, ReflectError, TypeReflect};
use super::snapshot::{restore_world_snapshot, save_world_snapshot};
use super::table::{ArchetypeKey, Table, move_row_between_tables};
use super::typed::{
    Bundle, ChildOf, EntityMut, IsA, MAX_PREFAB_DEPTH, Prefab, PrefabInit, Relation,
    prefab_init_for, short_type_name,
};

#[blaze::linear]
struct EntitySlot {
    generation: u32,
    alive: bool,
    table_id: TableId,
    row: usize,
    name: Option<CapString>,
}

impl<'a> DropWith<Alloc<'a>> for EntitySlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for EntitySlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for EntitySlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

/// Internal options bundle for [`World::register_component_inner`] (eliminates argument sprawl).
struct ComponentRegisterOpts {
    schema_id: Option<u64>,
    on_instantiate: OnInstantiate,
    is_sparse: bool,
    can_toggle: bool,
    enable_copy_col: Option<fn(&mut dyn AnyColumn)>,
    enable_reflect_col: Option<fn(&mut dyn AnyColumn)>,
    enable_codec_col: Option<fn(&mut dyn AnyColumn)>,
    enable_copy_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    enable_reflect_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    enable_codec_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    can_copy: bool,
    reflected: bool,
    type_reflect: Option<&'static TypeReflect>,
    schema_fn: Option<for<'b> fn(Alloc<'b>) -> Result<Value<Alloc<'b>>, AllocFailure>>,
    validate_value_fn: Option<for<'b> fn(&Value<Alloc<'b>>, Alloc<'b>) -> Result<(), ReflectError>>,
}

impl ComponentRegisterOpts {
    const fn plain() -> Self {
        Self {
            schema_id: None,
            on_instantiate: OnInstantiate::Copy,
            is_sparse: false,
            can_toggle: false,
            enable_copy_col: None,
            enable_reflect_col: None,
            enable_codec_col: None,
            enable_copy_sparse: None,
            enable_reflect_sparse: None,
            enable_codec_sparse: None,
            can_copy: false,
            reflected: false,
            type_reflect: None,
            schema_fn: None,
            validate_value_fn: None,
        }
    }
}

#[blaze::linear]
struct SlotMeta {
    owner: Entity,
    name: CapString,
}

impl<'a> DropWith<Alloc<'a>> for SlotMeta {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for SlotMeta {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for SlotMeta {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

#[blaze::linear]
struct SlotKey {
    owner: Entity,
    name: CapString,
}

impl PartialEq for SlotKey {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.owner == other.owner && self.name.as_str() == other.name.as_str()
    }
}

impl Eq for SlotKey {}

impl PartialOrd for SlotKey {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SlotKey {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.owner.cmp(&other.owner).then_with(|| self.name.as_str().cmp(other.name.as_str()))
    }
}

impl<'a> DropWith<Alloc<'a>> for SlotKey {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for SlotKey {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for SlotKey {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

/// Complete Flecs 4.2 archetype Entity-Component-System world with zero `<A: Allocator>` generics
/// and zero stored allocator bytes on all containers (`using alloc: Alloc<'a>` + `DropWith`).
#[blaze::linear]
pub struct World<'a> {
    builtins: Builtins,
    slots: CapVec<EntitySlot>,
    free_slots: CapVec<u32>,
    names: CapFlatMap<CapString, Entity>,
    components: CapVec<ComponentMeta>,
    component_by_type: CapFlatMap<TypeId, ComponentId>,
    tag_by_type: CapFlatMap<TypeId, Entity>,
    relation_by_type: CapFlatMap<TypeId, Entity>,
    prefab_by_type: CapFlatMap<TypeId, Entity>,
    tables: CapVec<Table<'a>>,
    table_by_archetype: CapFlatMap<ArchetypeKey, TableId>,
    observers: CapVec<Observer<'a>>,
    monitors: CapVec<Monitor<'a>>,
    /// Monotonic world change tick (`1`-based) for O(Δ) `Changed<T>` tracking.
    tick: u64,
    /// Monotonic structure epoch bumped on prefab/slot mutations to invalidate cached `TreeSpawner`s.
    structure_epoch: u64,
    /// Cumulative archetype table moves (proves 0 moves for `Sparse`, `DontFragment`, `CanToggle`, `Union`).
    archetype_moves: u64,
    /// Maintained O(1) reverse index for `(ChildOf, parent)` in deterministic insertion order.
    children_index: CapFlatMap<Entity, CapVec<Entity>>,
    /// Maintained O(1) reverse index for Flecs 4.2 `Parent(parent)` children.
    parent_children_index: CapFlatMap<Entity, CapVec<Entity>>,
    /// Maintained O(1) reverse index for `(IsA, prefab)` dependents.
    isa_dependents: CapFlatMap<Entity, CapVec<Entity>>,
    /// Flecs 4.2 `DontFragment` sparse tag storage (`tag_entity -> set of entities`).
    sparse_tags: CapFlatMap<Entity, CapFlatSet<Entity>>,
    /// Flecs 4.2 `DontFragment` / `Union` sparse pair storage (`(entity, rel) -> targets`).
    sparse_pairs: CapFlatMap<(Entity, Entity), CapVec<Entity>>,
    /// Flecs 4.2 `Sparse` out-of-table component storage (`cid -> SparseColumn<T>`).
    sparse_components: CapFlatMap<ComponentId, ABox<'a, dyn AnySparseColumn + 'a>>,
    /// Flecs 4.2 data-bearing `(Component, Target)` pair storage.
    pair_data: CapFlatMap<(ComponentId, Entity), ABox<'a, dyn AnySparseColumn + 'a>>,
    /// Canonical relation entity backing each data-bearing pair component `ComponentId`.
    pair_rel_by_comp: CapFlatMap<ComponentId, Entity>,
    /// Flecs 4.2 `OneOf` target-parent scope per relation (`rel -> required_parent`).
    one_of_scope: CapFlatMap<Entity, Entity>,
    /// Flecs 4.2 `With` automatic attachment rules (`trigger_id -> required_ids`).
    with_rules: CapFlatMap<Id, CapVec<Id>>,
    /// Flecs 4.2 `OnDeleteTarget` policy per relation (`Remove`, `Delete`, `Panic`).
    on_delete_target_policy: CapFlatMap<Entity, OnDeletePolicy>,
    /// Flecs 4.2 prefab slot metadata (`prefab_child -> (slot_owner_prefab, slot_name)`).
    slot_meta: CapFlatMap<Entity, SlotMeta>,
    /// Resolved slot lookup (`(owner_prefab_or_instance, slot_name) -> child_entity`).
    resolved_slots: CapFlatMap<SlotKey, Entity>,
    /// Cached compiled `TreeSpawner`s keyed by `root_prefab`.
    tree_spawners: CapFlatMap<Entity, TreeSpawner>,
    /// Registered reactive template rules (`template_prefab`, `prop_cid`, `slot_name`, `applier`).
    template_rules: CapVec<TemplateBindingRule<'a>>,
    /// Active reactive template links per live instantiated root entity.
    active_template_bindings: CapFlatMap<Entity, CapVec<ActiveTemplateBinding>>,
    /// Flecs 4.2 explicit nested deferral command queue.
    defer: DeferQueue<'a>,
    live_count: usize,
    #[cfg(test)]
    plant_skip_swap_row_update: bool,
}

impl<'a> World<'a> {
    /// Create a new Flecs 4.2 ECS world with all built-in relation/trait entities.
    pub fn new() -> Result<Self, EcsError> using alloc: Alloc<'a> {
        let mut tables = guard_vec_linear(CapVec::<Table<'a>>::new(), alloc);
        let empty_table = Table::new(TableId(0), CapVec::new(), &[])?;
        push_linear_in(&mut tables.0, empty_table)?;

        let mut table_by_archetype =
            guard_flatmap_linear_key(CapFlatMap::<ArchetypeKey, TableId>::new(), alloc);
        let _ = insert_linear_key(&mut table_by_archetype.0, ArchetypeKey(CapVec::new()), TableId(0))?;

        let placeholder_builtins = Builtins {
            child_of: Entity::NULL,
            is_a: Entity::NULL,
            prefab: Entity::NULL,
            wildcard: Entity::NULL,
            any: Entity::NULL,
            exclusive: Entity::NULL,
            transitive: Entity::NULL,
            symmetric: Entity::NULL,
            on_delete_cascade: Entity::NULL,
            dont_fragment: Entity::NULL,
            ordered_children: Entity::NULL,
            traversable: Entity::NULL,
            acyclic: Entity::NULL,
            slot_of: Entity::NULL,
            sparse: Entity::NULL,
            can_toggle: Entity::NULL,
            one_of: Entity::NULL,
            union_rel: Entity::NULL,
            with_trait: Entity::NULL,
            on_delete_target: Entity::NULL,
            remove_policy: Entity::NULL,
            delete_policy: Entity::NULL,
            panic_policy: Entity::NULL,
            on_instantiate: Entity::NULL,
            inst_copy: Entity::NULL,
            inst_inherit: Entity::NULL,
            inst_dont_inherit: Entity::NULL,
        };

        let mut world = guard_in(
            Self {
                builtins: placeholder_builtins,
                slots: CapVec::new(),
                free_slots: CapVec::new(),
                names: CapFlatMap::new(),
                components: CapVec::new(),
                component_by_type: CapFlatMap::new(),
                tag_by_type: CapFlatMap::new(),
                relation_by_type: CapFlatMap::new(),
                prefab_by_type: CapFlatMap::new(),
                tables: dismiss_in(tables),
                table_by_archetype: dismiss_in(table_by_archetype),
                observers: CapVec::new(),
                monitors: CapVec::new(),
                tick: 1,
                structure_epoch: 1,
                archetype_moves: 0,
                children_index: CapFlatMap::new(),
                parent_children_index: CapFlatMap::new(),
                isa_dependents: CapFlatMap::new(),
                sparse_tags: CapFlatMap::new(),
                sparse_pairs: CapFlatMap::new(),
                sparse_components: CapFlatMap::new(),
                pair_data: CapFlatMap::new(),
                pair_rel_by_comp: CapFlatMap::new(),
                one_of_scope: CapFlatMap::new(),
                with_rules: CapFlatMap::new(),
                on_delete_target_policy: CapFlatMap::new(),
                slot_meta: CapFlatMap::new(),
                resolved_slots: CapFlatMap::new(),
                tree_spawners: CapFlatMap::new(),
                template_rules: CapVec::new(),
                active_template_bindings: CapFlatMap::new(),
                defer: DeferQueue::new(),
                live_count: 0,
                #[cfg(test)]
                plant_skip_swap_row_update: false,
            },
            alloc,
        );

        let w = &mut world.0;
        let child_of = w.spawn_named("ChildOf")?;
        let is_a = w.spawn_named("IsA")?;
        let prefab = w.spawn_named("Prefab")?;
        let wildcard = w.spawn_named("Wildcard")?;
        let any = w.spawn_named("Any")?;
        let exclusive = w.spawn_named("Exclusive")?;
        let transitive = w.spawn_named("Transitive")?;
        let symmetric = w.spawn_named("Symmetric")?;
        let on_delete_cascade = w.spawn_named("OnDeleteCascade")?;
        let dont_fragment = w.spawn_named("DontFragment")?;
        let ordered_children = w.spawn_named("OrderedChildren")?;
        let traversable = w.spawn_named("Traversable")?;
        let acyclic = w.spawn_named("Acyclic")?;
        let slot_of = w.spawn_named("SlotOf")?;
        let sparse = w.spawn_named("Sparse")?;
        let can_toggle = w.spawn_named("CanToggle")?;
        let one_of = w.spawn_named("OneOf")?;
        let union_rel = w.spawn_named("Union")?;
        let with_trait = w.spawn_named("With")?;
        let on_delete_target = w.spawn_named("OnDeleteTarget")?;
        let remove_policy = w.spawn_named("Remove")?;
        let delete_policy = w.spawn_named("Delete")?;
        let panic_policy = w.spawn_named("Panic")?;
        let on_instantiate = w.spawn_named("OnInstantiate")?;
        let inst_copy = w.spawn_named("Copy")?;
        let inst_inherit = w.spawn_named("Inherit")?;
        let inst_dont_inherit = w.spawn_named("DontInherit")?;

        w.builtins = Builtins {
            child_of,
            is_a,
            prefab,
            wildcard,
            any,
            exclusive,
            transitive,
            symmetric,
            on_delete_cascade,
            dont_fragment,
            ordered_children,
            traversable,
            acyclic,
            slot_of,
            sparse,
            can_toggle,
            one_of,
            union_rel,
            with_trait,
            on_delete_target,
            remove_policy,
            delete_policy,
            panic_policy,
            on_instantiate,
            inst_copy,
            inst_inherit,
            inst_dont_inherit,
        };

        // Built-in relation traits (Flecs 4.2).
        w.add_tag(child_of, exclusive)?;
        w.add_tag(child_of, on_delete_cascade)?;
        w.add_tag(child_of, traversable)?;
        w.add_tag(child_of, acyclic)?;
        w.set_on_delete_target(child_of, .Delete)?;

        w.add_tag(is_a, traversable)?;
        w.add_tag(is_a, acyclic)?;

        w.add_tag(on_delete_target, exclusive)?;
        w.add_tag(on_instantiate, exclusive)?;

        // Reset move counter after bootstrap so caller benchmarks measure strictly user work.
        w.archetype_moves = 0;

        Ok(dismiss_in(world))
    }

    #[cfg(test)]
    pub(crate) fn set_plant_skip_swap_row_update(&mut self, plant: bool) {
        self.plant_skip_swap_row_update = plant;
    }

    /// Free all world tables, components, indices, and metadata via `using alloc: Alloc<'a>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'a> {
        self.drop_with(alloc);
    }

    // -------------------------------------------------------------------------
    // Builtins & World Telemetry
    // -------------------------------------------------------------------------

    #[inline]
    pub fn builtins(&self) -> Builtins {
        self.builtins
    }

    #[inline]
    pub fn child_of(&self) -> Entity {
        self.builtins.child_of
    }

    #[inline]
    pub fn is_a(&self) -> Entity {
        self.builtins.is_a
    }

    #[inline]
    pub fn prefab(&self) -> Entity {
        self.builtins.prefab
    }

    #[inline]
    pub fn wildcard(&self) -> Entity {
        self.builtins.wildcard
    }

    /// Built-in Flecs 4.2 `Any` (`_`) sentinel.
    #[inline]
    pub fn any(&self) -> Entity {
        self.builtins.any
    }

    #[inline]
    pub fn exclusive(&self) -> Entity {
        self.builtins.exclusive
    }

    #[inline]
    pub fn transitive(&self) -> Entity {
        self.builtins.transitive
    }

    #[inline]
    pub fn symmetric(&self) -> Entity {
        self.builtins.symmetric
    }

    #[inline]
    pub fn on_delete_cascade(&self) -> Entity {
        self.builtins.on_delete_cascade
    }

    #[inline]
    pub fn dont_fragment(&self) -> Entity {
        self.builtins.dont_fragment
    }

    #[inline]
    pub fn ordered_children(&self) -> Entity {
        self.builtins.ordered_children
    }

    #[inline]
    pub fn traversable(&self) -> Entity {
        self.builtins.traversable
    }

    #[inline]
    pub fn acyclic(&self) -> Entity {
        self.builtins.acyclic
    }

    #[inline]
    pub fn slot_of(&self) -> Entity {
        self.builtins.slot_of
    }

    #[inline]
    pub fn sparse_trait(&self) -> Entity {
        self.builtins.sparse
    }

    #[inline]
    pub fn can_toggle_trait(&self) -> Entity {
        self.builtins.can_toggle
    }

    #[inline]
    pub fn one_of(&self) -> Entity {
        self.builtins.one_of
    }

    #[inline]
    pub fn union_rel(&self) -> Entity {
        self.builtins.union_rel
    }

    #[inline]
    pub fn with_trait(&self) -> Entity {
        self.builtins.with_trait
    }

    #[inline]
    pub fn on_delete_target(&self) -> Entity {
        self.builtins.on_delete_target
    }

    #[inline]
    pub fn live_count(&self) -> usize {
        self.live_count
    }

    #[inline]
    pub(crate) fn slot_capacity(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub fn tick(&self) -> u64 {
        self.tick
    }

    #[inline]
    pub(crate) fn set_tick_raw(&mut self, tick: u64) {
        self.tick = tick;
    }

    #[inline]
    pub fn advance_tick(&mut self) -> u64 {
        self.tick = self.tick.saturating_add(1);
        self.tick
    }

    /// Total number of archetype table row migrations performed since world creation.
    /// Causal metric proving 0 moves for `Sparse`, `CanToggle`, `DontFragment`, and `Union`.
    #[inline]
    pub fn archetype_moves(&self) -> u64 {
        self.archetype_moves
    }

    #[inline]
    pub fn component_count(&self) -> usize {
        self.components.len()
    }

    #[inline]
    pub fn table_count(&self) -> usize {
        self.tables.len()
    }

    #[inline]
    pub fn tables(&self) -> &[Table<'a>] {
        self.tables.as_slice()
    }

    #[inline]
    pub fn table(&self, tid: TableId) -> Result<&Table<'a>, EcsError> {
        self.tables.as_slice().get(u32_to_usize(tid.0)).ok_or(EcsError::InvalidTable(tid))
    }

    #[inline]
    pub fn table_mut(&mut self, tid: TableId) -> Result<&mut Table<'a>, EcsError> {
        self.tables.as_mut_slice().get_mut(u32_to_usize(tid.0)).ok_or(EcsError::InvalidTable(tid))
    }

    // -------------------------------------------------------------------------
    // Component Registration & Flecs 4.2 Component Traits
    // -------------------------------------------------------------------------

    #[inline]
    pub fn register<T: 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        self.register_component::<T>(short_type_name::<T>())
    }

    #[inline]
    pub fn register_copy<T: Copy + 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        self.register_copy_component::<T>(short_type_name::<T>())
    }

    /// Register a Flecs 4.2 `Sparse` out-of-table component (zero archetype moves!).
    pub fn register_sparse<T: 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let mut opts = ComponentRegisterOpts::plain();
        opts.is_sparse = true;
        self.register_component_inner::<T>(short_type_name::<T>(), opts)
    }

    /// Register a Flecs 4.2 `CanToggle` component (per-table `BitCol` enable/disable, 0 moves!).
    pub fn register_toggleable<T: 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let mut opts = ComponentRegisterOpts::plain();
        opts.can_toggle = true;
        self.register_component_inner::<T>(short_type_name::<T>(), opts)
    }

    /// Register a component with a deterministic [`SnapshotCodec`] for full binary round-trip.
    pub fn register_codec<T: SnapshotCodec>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(cid) = self.component_id::<T>() {
            if let Some(meta) = self.components.as_mut_slice().get_mut(u32_to_usize(cid.0)) {
                meta.enable_codec_col = Some(enable_codec_any::<T>);
                meta.enable_codec_sparse = Some(enable_codec_sparse_any::<T>);
            }
            for table in self.tables.as_mut_slice() {
                if let Some(idx) = table.column_index(cid) {
                    if let Some(entry) = table.columns.as_mut_slice().get_mut(idx) {
                        enable_codec_any::<T>(entry.col.as_mut());
                    }
                }
            }
            if let Some(col) = self.sparse_components.get_mut(&cid) {
                enable_codec_sparse_any::<T>(col.as_mut());
            }
            return Ok(cid);
        }
        let mut opts = ComponentRegisterOpts::plain();
        opts.enable_codec_col = Some(enable_codec_any::<T>);
        opts.enable_codec_sparse = Some(enable_codec_sparse_any::<T>);
        self.register_component_inner::<T>(short_type_name::<T>(), opts)
    }

    /// Register a `Copy + SnapshotCodec` component in one call.
    pub fn register_copy_codec<T: Copy + SnapshotCodec>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let cid = self.component_copy::<T>()?;
        let _ = self.register_codec::<T>()?;
        Ok(cid)
    }

    /// Mark an already-registered (or lazily registered) component as Flecs 4.2 `Sparse`.
    pub fn mark_component_sparse<T: 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let cid = self.component::<T>()?;
        self.mark_component_sparse_by_id(cid)?;
        Ok(cid)
    }

    pub(crate) fn mark_component_sparse_by_id(&mut self, cid: ComponentId) -> Result<(), EcsError> {
        let meta = self
            .components
            .as_mut_slice()
            .get_mut(u32_to_usize(cid.0))
            .ok_or(EcsError::UnknownComponent(cid))?;
        meta.is_sparse = true;
        Ok(())
    }

    /// Mark a component as Flecs 4.2 `CanToggle` (initializing enable bitmasks on existing tables).
    pub fn mark_component_toggleable<T: 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let cid = self.component::<T>()?;
        self.mark_component_toggleable_by_id(cid)?;
        Ok(cid)
    }

    pub(crate) fn mark_component_toggleable_by_id(
        &mut self,
        cid: ComponentId,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let meta = self
            .components
            .as_mut_slice()
            .get_mut(u32_to_usize(cid.0))
            .ok_or(EcsError::UnknownComponent(cid))?;
        meta.can_toggle = true;
        for table in self.tables.as_mut_slice() {
            if let Some(idx) = table.column_index(cid) {
                if let Some(entry) = table.columns.as_mut_slice().get_mut(idx) {
                    entry.col.enable_toggle()?;
                }
            }
        }
        if let Some(col) = self.sparse_components.get_mut(&cid) {
            col.enable_toggle()?;
        }
        Ok(())
    }

    /// Configure Flecs 4.2 `OnInstantiate` policy (`Copy`, `Inherit`, or `DontInherit`) for `T`.
    pub fn set_on_instantiate<T: 'static>(
        &mut self,
        policy: OnInstantiate,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let cid = self.component::<T>()?;
        self.set_on_instantiate_by_id(cid, policy)?;
        Ok(cid)
    }

    pub(crate) fn set_on_instantiate_by_id(
        &mut self,
        cid: ComponentId,
        policy: OnInstantiate,
    ) -> Result<(), EcsError> {
        let meta = self
            .components
            .as_mut_slice()
            .get_mut(u32_to_usize(cid.0))
            .ok_or(EcsError::UnknownComponent(cid))?;
        meta.on_instantiate = policy;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(())
    }

    /// Query the configured `OnInstantiate` policy for `cid`.
    #[inline]
    pub fn on_instantiate_of(&self, cid: ComponentId) -> Option<OnInstantiate> {
        self.component_meta(cid).map(|m| m.on_instantiate)
    }

    #[inline]
    pub fn register_reflected<T: ReflectComponent + 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        self.register_reflected_named::<T>(short_type_name::<T>())
    }

    pub fn register_reflected_named<T: ReflectComponent + 'static>(
        &mut self,
        name: &str,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        fn schema_bridge<'b, T: ReflectComponent>(
            alloc: Alloc<'b>,
        ) -> Result<Value<Alloc<'b>>, AllocFailure> {
            with alloc = alloc { T::schema() }
        }
        let mut opts = ComponentRegisterOpts::plain();
        opts.enable_reflect_col = Some(enable_reflect_any::<T>);
        opts.enable_reflect_sparse = Some(enable_reflect_sparse_any::<T>);
        opts.reflected = true;
        opts.type_reflect = T::type_reflect();
        opts.schema_fn = Some(schema_bridge::<T>);
        opts.validate_value_fn = Some(validate_reflected_value::<T>);
        self.register_component_inner::<T>(name, opts)
    }

    #[inline]
    pub fn register_reflected_copy<T: ReflectComponent + Copy + 'static>(
        &mut self,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        self.register_reflected_copy_named::<T>(short_type_name::<T>())
    }

    pub fn register_reflected_copy_named<T: ReflectComponent + Copy + 'static>(
        &mut self,
        name: &str,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        fn schema_bridge<'b, T: ReflectComponent>(
            alloc: Alloc<'b>,
        ) -> Result<Value<Alloc<'b>>, AllocFailure> {
            with alloc = alloc { T::schema() }
        }
        let mut opts = ComponentRegisterOpts::plain();
        opts.enable_copy_col = Some(enable_copy_any::<T>);
        opts.enable_reflect_col = Some(enable_reflect_any::<T>);
        opts.enable_copy_sparse = Some(enable_copy_sparse_any::<T>);
        opts.enable_reflect_sparse = Some(enable_reflect_sparse_any::<T>);
        opts.can_copy = true;
        opts.reflected = true;
        opts.type_reflect = T::type_reflect();
        opts.schema_fn = Some(schema_bridge::<T>);
        opts.validate_value_fn = Some(validate_reflected_value::<T>);
        self.register_component_inner::<T>(name, opts)
    }

    pub fn component<T: 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(cid) = self.component_id::<T>() {
            return Ok(cid);
        }
        self.register_component::<T>(short_type_name::<T>())
    }

    pub fn component_copy<T: Copy + 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(cid) = self.component_id::<T>() {
            let needs_upgrade = self
                .components
                .as_slice()
                .get(u32_to_usize(cid.0))
                .is_some_and(|meta| !meta.can_copy);
            if needs_upgrade {
                if let Some(meta) = self.components.as_mut_slice().get_mut(u32_to_usize(cid.0)) {
                    meta.enable_copy_col = Some(enable_copy_any::<T>);
                    meta.enable_copy_sparse = Some(enable_copy_sparse_any::<T>);
                    meta.can_copy = true;
                }
                for table in self.tables.as_mut_slice() {
                    if let Some(idx) = table.column_index(cid) {
                        if let Some(entry) = table.columns.as_mut_slice().get_mut(idx) {
                            let typed = downcast_typed_mut::<T>(entry.col.as_mut(), cid)?;
                            typed.enable_copy();
                        }
                    }
                }
                if let Some(col) = self.sparse_components.get_mut(&cid) {
                    enable_copy_sparse_any::<T>(col.as_mut());
                }
            }
            return Ok(cid);
        }
        self.register_copy_component::<T>(short_type_name::<T>())
    }

    pub fn component_reflected<T: ReflectComponent + 'static>(
        &mut self,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        fn schema_bridge<'b, T: ReflectComponent>(
            alloc: Alloc<'b>,
        ) -> Result<Value<Alloc<'b>>, AllocFailure> {
            with alloc = alloc { T::schema() }
        }
        if let Some(cid) = self.component_id::<T>() {
            let needs_upgrade = self
                .components
                .as_slice()
                .get(u32_to_usize(cid.0))
                .is_some_and(|meta| !meta.reflected);
            if needs_upgrade {
                if let Some(meta) = self.components.as_mut_slice().get_mut(u32_to_usize(cid.0)) {
                    meta.enable_reflect_col = Some(enable_reflect_any::<T>);
                    meta.enable_reflect_sparse = Some(enable_reflect_sparse_any::<T>);
                    meta.reflected = true;
                    meta.type_reflect = T::type_reflect();
                    meta.schema_fn = Some(schema_bridge::<T>);
                    meta.validate_value_fn = Some(validate_reflected_value::<T>);
                }
                for table in self.tables.as_mut_slice() {
                    if let Some(idx) = table.column_index(cid) {
                        if let Some(entry) = table.columns.as_mut_slice().get_mut(idx) {
                            let typed = downcast_typed_mut::<T>(entry.col.as_mut(), cid)?;
                            typed.enable_reflect();
                        }
                    }
                }
                if let Some(col) = self.sparse_components.get_mut(&cid) {
                    enable_reflect_sparse_any::<T>(col.as_mut());
                }
            }
            return Ok(cid);
        }
        self.register_reflected::<T>()
    }

    pub fn component_reflected_copy<T: ReflectComponent + Copy + 'static>(
        &mut self,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let cid = self.component_reflected::<T>()?;
        let _ = self.component_copy::<T>()?;
        Ok(cid)
    }

    pub fn register_component<T: 'static>(&mut self, name: &str) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        self.register_component_inner::<T>(name, ComponentRegisterOpts::plain())
    }

    pub fn register_component_with_schema<T: 'static>(
        &mut self,
        name: &str,
        schema_id: u64,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let mut opts = ComponentRegisterOpts::plain();
        opts.schema_id = Some(schema_id);
        self.register_component_inner::<T>(name, opts)
    }

    pub fn register_copy_component<T: Copy + 'static>(
        &mut self,
        name: &str,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let mut opts = ComponentRegisterOpts::plain();
        opts.enable_copy_col = Some(enable_copy_any::<T>);
        opts.enable_copy_sparse = Some(enable_copy_sparse_any::<T>);
        opts.can_copy = true;
        self.register_component_inner::<T>(name, opts)
    }

    pub fn register_copy_component_with_schema<T: Copy + 'static>(
        &mut self,
        name: &str,
        schema_id: u64,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let mut opts = ComponentRegisterOpts::plain();
        opts.schema_id = Some(schema_id);
        opts.enable_copy_col = Some(enable_copy_any::<T>);
        opts.enable_copy_sparse = Some(enable_copy_sparse_any::<T>);
        opts.can_copy = true;
        self.register_component_inner::<T>(name, opts)
    }

    fn register_component_inner<T: 'static>(
        &mut self,
        name: &str,
        opts: ComponentRegisterOpts,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let tid = TypeId::of::<T>();
        if let Some(&existing) = self.component_by_type.get(&tid) {
            return Err(EcsError::ComponentAlreadyRegistered(existing));
        }
        let raw_id = usize_to_u32(self.components.len()).ok_or(EcsError::ComponentCapacityExceeded)?;
        let cid = ComponentId(raw_id);
        let owned_name = guard(CapString::try_from_str(name)?, alloc);
        let meta = ComponentMeta {
            id: cid,
            name: dismiss(owned_name),
            type_id: tid,
            size: core::mem::size_of::<T>(),
            schema_id: opts.schema_id,
            on_instantiate: opts.on_instantiate,
            is_sparse: opts.is_sparse,
            can_toggle: opts.can_toggle,
            make_column: make_column_plain::<T>,
            make_sparse: make_sparse_plain::<T>,
            enable_copy_col: opts.enable_copy_col,
            enable_reflect_col: opts.enable_reflect_col,
            enable_codec_col: opts.enable_codec_col,
            enable_copy_sparse: opts.enable_copy_sparse,
            enable_reflect_sparse: opts.enable_reflect_sparse,
            enable_codec_sparse: opts.enable_codec_sparse,
            can_copy: opts.can_copy,
            reflected: opts.reflected,
            type_reflect: opts.type_reflect,
            schema_fn: opts.schema_fn,
            validate_value_fn: opts.validate_value_fn,
        };
        push_linear(&mut self.components, meta)?;
        let _ = self.component_by_type.try_insert(tid, cid).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(cid)
    }

    #[inline]
    pub fn component_type_reflect(&self, cid: ComponentId) -> Option<&'static TypeReflect> {
        self.component_meta(cid).and_then(|meta| meta.type_reflect)
    }

    #[inline]
    pub fn component_type_reflect_of<T: 'static>(&self) -> Option<&'static TypeReflect> {
        let cid = self.component_id::<T>()?;
        self.component_type_reflect(cid)
    }

    pub fn for_each_column<T: 'static, F: FnMut(&[T])>(&self, mut f: F) -> Result<(), EcsError> {
        let Some(cid) = self.component_id::<T>() else {
            return Ok(());
        };
        for table in self.tables.as_slice() {
            if table.is_empty() || table.column_index(cid).is_none() {
                continue;
            }
            let slice = table.column::<T>(cid)?;
            f(slice);
        }
        Ok(())
    }

    pub fn for_each_column_mut<T: 'static, F: FnMut(&mut [T])>(
        &mut self,
        mut f: F,
    ) -> Result<(), EcsError> {
        let Some(cid) = self.component_id::<T>() else {
            return Ok(());
        };
        for table in self.tables.as_mut_slice() {
            if table.is_empty() || table.column_index(cid).is_none() {
                continue;
            }
            let slice = table.column_mut::<T>(cid)?;
            f(slice);
        }
        Ok(())
    }

    #[inline]
    pub fn component_id<T: 'static>(&self) -> Option<ComponentId> {
        self.component_by_type.get(&TypeId::of::<T>()).copied()
    }

    pub fn component_id_by_name(&self, name: &str) -> Option<ComponentId> {
        for meta in self.components.as_slice() {
            if meta.name() == name {
                return Some(meta.id);
            }
        }
        None
    }

    #[inline]
    pub fn component_meta(&self, cid: ComponentId) -> Option<&ComponentMeta> {
        self.components.as_slice().get(u32_to_usize(cid.0))
    }

    #[inline]
    pub fn components(&self) -> &[ComponentMeta] {
        self.components.as_slice()
    }

    #[inline]
    pub fn entity_by_slot(&self, slot: u32) -> Option<Entity> {
        let entry = self.slots.as_slice().get(u32_to_usize(slot))?;
        if entry.alive { Some(Entity::from_parts(slot, entry.generation)) } else { None }
    }

    // -------------------------------------------------------------------------
    // Entity Lifecycle
    // -------------------------------------------------------------------------

    #[inline]
    pub fn is_alive(&self, entity: Entity) -> bool {
        if entity.is_null() {
            return false;
        }
        match self.slots.as_slice().get(u32_to_usize(entity.slot())) {
            Some(slot) => slot.alive && slot.generation == entity.generation(),
            None => false,
        }
    }

    #[inline]
    fn live_slot(&self, entity: Entity) -> Result<&EntitySlot, EcsError> {
        if entity.is_null() {
            return Err(EcsError::DeadEntity(entity));
        }
        let slot =
            self.slots.as_slice().get(u32_to_usize(entity.slot())).ok_or(EcsError::DeadEntity(entity))?;
        if slot.alive && slot.generation == entity.generation() {
            Ok(slot)
        } else {
            Err(EcsError::DeadEntity(entity))
        }
    }

    #[inline]
    pub fn entity_table(&self, entity: Entity) -> Result<(TableId, usize), EcsError> {
        let slot = self.live_slot(entity)?;
        Ok((slot.table_id, slot.row))
    }

    #[inline]
    pub fn entity_archetype(&self, entity: Entity) -> Result<&[Id], EcsError> {
        let slot = self.live_slot(entity)?;
        let table = self.table(slot.table_id)?;
        Ok(table.archetype())
    }

    /// Spawn a new anonymous entity into the empty archetype table (`TableId(0)`).
    pub fn spawn(&mut self) -> Result<Entity, EcsError> using alloc: Alloc<'_> {
        let empty_table =
            self.tables.as_mut_slice().get_mut(0).ok_or(EcsError::InvalidTable(TableId(0)))?;
        let row = empty_table.entities.len();
        let entity = if let Some(slot_idx) = self.free_slots.pop() {
            let slot = self
                .slots
                .as_mut_slice()
                .get_mut(u32_to_usize(slot_idx))
                .ok_or(EcsError::EntityCapacityExceeded)?;
            let entity = Entity::from_parts(slot_idx, slot.generation);
            empty_table.entities.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            slot.alive = true;
            slot.table_id = TableId(0);
            slot.row = row;
            if let Some(old_name) = take_option(&mut slot.name) {
                old_name.free();
            }
            entity
        } else {
            let slot_idx =
                usize_to_u32(self.slots.len()).ok_or(EcsError::EntityCapacityExceeded)?;
            let generation = 1u32;
            let entity = Entity::from_parts(slot_idx, generation);
            empty_table.entities.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            push_linear(
                &mut self.slots,
                EntitySlot {
                    generation,
                    alive: true,
                    table_id: TableId(0),
                    row,
                    name: None,
                },
            )?;
            entity
        };
        self.live_count = self.live_count.saturating_add(1);
        Ok(entity)
    }

    /// Spawn a new uniquely named entity.
    pub fn spawn_named(&mut self, name: &str) -> Result<Entity, EcsError> using alloc: Alloc<'_> {
        if self.names.get(name).is_some() {
            return Err(EcsError::DuplicateEntityName);
        }
        let key = guard(CapString::try_from_str(name)?, alloc);
        let stored = guard(CapString::try_from_str(name)?, alloc);
        let entity = self.spawn()?;
        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(entity.slot())) {
            if let Some(prev) = take_option(&mut slot.name) {
                prev.free();
            }
            slot.name = Some(dismiss(stored));
        }
        let _ = insert_linear_key(&mut self.names, dismiss(key), entity)?;
        Ok(entity)
    }

    #[inline]
    pub fn entity_by_name(&self, name: &str) -> Option<Entity> {
        self.names.get(name).copied()
    }

    #[inline]
    pub fn entity_name(&self, entity: Entity) -> Option<&str> {
        self.live_slot(entity).ok()?.name.as_ref().map(CapString::as_str)
    }

    pub fn set_name(&mut self, entity: Entity, name: &str) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let _ = self.live_slot(entity)?;
        if let Some(&owner) = self.names.get(name) {
            if owner == entity {
                return Ok(());
            }
            return Err(EcsError::DuplicateEntityName);
        }
        let key = guard(CapString::try_from_str(name)?, alloc);
        let stored = guard(CapString::try_from_str(name)?, alloc);
        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(entity.slot())) {
            if let Some(old_name) = take_option(&mut slot.name) {
                if let Some((old_key, _)) = self.names.remove_entry(old_name.as_str()) {
                    old_key.free();
                }
                old_name.free();
            }
            slot.name = Some(dismiss(stored));
        }
        let _ = insert_linear_key(&mut self.names, dismiss(key), entity)?;
        Ok(())
    }

    fn spawn_typed_entity(&mut self, short: &str, full: &str) -> Result<Entity, EcsError>
    using alloc: Alloc<'_> {
        if self.names.get(short).is_none() {
            self.spawn_named(short)
        } else if self.names.get(full).is_none() {
            self.spawn_named(full)
        } else {
            self.spawn()
        }
    }

    #[inline]
    pub fn spawn_ent(&mut self) -> Result<EntityMut<'_, 'a>, EcsError> using alloc: Alloc<'_> {
        let entity = self.spawn()?;
        Ok(EntityMut::new(self, entity))
    }

    pub fn spawn_bundle<B: Bundle>(&mut self, bundle: B) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        let entity = self.spawn()?;
        bundle.insert_into(self, entity)?;
        Ok(entity)
    }

    pub fn spawn_with<B: Bundle>(&mut self, bundle: B) -> Result<EntityMut<'_, 'a>, EcsError>
    using alloc: Alloc<'a> {
        let entity = self.spawn_bundle(bundle)?;
        Ok(EntityMut::new(self, entity))
    }

    pub fn spawn_of<P: Prefab>(&mut self) -> Result<EntityMut<'_, 'a>, EcsError>
    using alloc: Alloc<'a> {
        let prefab = self.prefab_entity::<P>()?;
        let inst = self.instantiate(prefab)?;
        Ok(EntityMut::new(self, inst))
    }

    #[inline]
    pub fn entity_mut(&mut self, entity: Entity) -> Result<EntityMut<'_, 'a>, EcsError> {
        let _ = self.live_slot(entity)?;
        Ok(EntityMut::new(self, entity))
    }

    /// Spawn a named prefab entity tagged with `world.prefab()`.
    pub fn spawn_prefab(&mut self, name: &str) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        let entity = self.spawn_named(name)?;
        self.add_tag(entity, self.builtins.prefab)?;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(entity)
    }

    // -------------------------------------------------------------------------
    // Flecs 4.2 Explicit Deferral (`defer_begin` / `defer_end` + `DeferGuard`)
    // -------------------------------------------------------------------------

    /// Whether structural mutations are currently deferred into the command queue.
    #[inline]
    pub fn is_deferred(&self) -> bool {
        self.defer.is_deferred()
    }

    /// Current nested deferral depth (`0` = immediate mode).
    #[inline]
    pub fn defer_depth(&self) -> u32 {
        self.defer.depth
    }

    /// Begin a deferred mutation scope (supports arbitrary nesting).
    #[inline]
    pub fn defer_begin(&mut self) {
        self.defer.depth = self.defer.depth.saturating_add(1);
    }

    /// Open a linear [`DeferGuard`] scope that statically enforces a matching `guard.end(world)`.
    #[inline]
    pub fn defer_guard(&mut self) -> DeferGuard {
        self.defer_begin();
        DeferGuard::new()
    }

    /// Execute `f(self)` inside a `defer_begin` / `defer_end` scope, flushing on exit.
    pub fn defer<F>(&mut self, f: F) -> Result<(), EcsError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut Self) -> Result<(), EcsError>,
    {
        self.defer_begin();
        let res = f(self);
        let flush_res = self.defer_end();
        res?;
        flush_res
    }

    /// End a deferred scope; flushes all queued commands deterministically in FIFO order when
    /// defer depth returns to `0`.
    pub fn defer_end(&mut self) -> Result<(), EcsError> using alloc: Alloc<'a> {
        if self.defer.depth == 0 {
            return Err(EcsError::DeferDepthUnderflow);
        }
        self.defer.depth -= 1;
        if self.defer.depth > 0 {
            return Ok(());
        }
        let mut batch = guard(CapVec::<DeferredOp<'a>>::new(), alloc);
        swap_linear(&mut batch.0, &mut self.defer.ops);
        for op in batch.0.as_mut_slice() {
            match op {
                .SetComponent { entity, payload } => {
                    if self.is_alive(*entity) {
                        payload.apply(self, *entity)?;
                    }
                }
                .SetPairData { entity, target, payload } => {
                    if self.is_alive(*entity) && self.is_alive(*target) {
                        payload.apply(self, *entity, *target)?;
                    }
                }
                .RemoveComponent { entity, cid } => {
                    if self.is_alive(*entity) {
                        let _ = self.remove_by_id_immediate(*entity, *cid)?;
                    }
                }
                .AddTag { entity, tag } => {
                    if self.is_alive(*entity) && self.is_alive(*tag) {
                        self.add_tag_immediate(*entity, *tag)?;
                    }
                }
                .RemoveTag { entity, tag } => {
                    if self.is_alive(*entity) {
                        let _ = self.remove_tag_immediate(*entity, *tag)?;
                    }
                }
                .AddPair { entity, rel, target } => {
                    if self.is_alive(*entity) && self.is_alive(*rel) && self.is_alive(*target) {
                        self.add_pair_immediate(*entity, *rel, *target)?;
                    }
                }
                .RemovePair { entity, rel, target } => {
                    if self.is_alive(*entity) {
                        let _ = self.remove_pair_immediate(*entity, *rel, *target)?;
                    }
                }
                .SetParent { child, parent } => {
                    if self.is_alive(*child) && self.is_alive(*parent) {
                        self.set_parent_immediate(*child, *parent)?;
                    }
                }
                .RemoveParent { child } => {
                    if self.is_alive(*child) {
                        let _ = self.remove_parent_immediate(*child)?;
                    }
                }
                .SetEnabled { entity, cid, enabled } => {
                    if self.is_alive(*entity) {
                        self.set_enabled_by_id_immediate(*entity, *cid, *enabled)?;
                    }
                }
                .Despawn { entity } => {
                    if self.is_alive(*entity) {
                        self.despawn_immediate(*entity)?;
                    }
                }
            }
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Flecs 4.2 Non-Fragmenting `Parent` Component Hierarchy Storage
    // -------------------------------------------------------------------------

    /// Attach `child` under `parent` using Flecs 4.2 non-fragmenting `Parent(parent)` component
    /// storage (+ automatic `ParentDepth` and O(1) children reverse index).
    ///
    /// 1,000+ nested entities under distinct parents share **one single archetype table**!
    pub fn set_parent(&mut self, child: Entity, parent: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(child)?;
        let _ = self.live_slot(parent)?;
        if self.defer.is_deferred() {
            return self.defer.push(.SetParent { child, parent });
        }
        self.set_parent_immediate(child, parent)
    }

    fn set_parent_immediate(&mut self, child: Entity, parent: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(child)?;
        let _ = self.live_slot(parent)?;
        if child == parent {
            return Err(EcsError::HierarchyCycle {
                entity: child,
                relation: self.builtins.child_of,
                target: parent,
            });
        }
        // Check for cycles iteratively walking `Parent` upwards from `parent`.
        let step_cap = self.slots.len().saturating_add(1);
        let mut cur = parent;
        let mut depth: u32 = 1;
        let mut steps = 0usize;
        while let Some(next_p) = self.parent_component_of(cur)? {
            steps += 1;
            if steps > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            if next_p == child {
                return Err(EcsError::HierarchyCycle {
                    entity: child,
                    relation: self.builtins.child_of,
                    target: parent,
                });
            }
            depth = depth.saturating_add(1);
            cur = next_p;
        }

        // Remove from previous parent's child list if reparenting.
        if let Some(old_parent) = self.parent_component_of(child)? {
            if old_parent == parent {
                return Ok(());
            }
            self.unlink_parent_child(old_parent, child);
        }

        // Store `Parent(parent)` and `ParentDepth(depth)` directly as copyable components!
        self.set_copy_immediate(child, Parent(parent))?;
        self.set_copy_immediate(child, ParentDepth(depth))?;
        self.link_parent_child(parent, child)?;
        self.update_parent_subtree_depths(child, depth)?;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(())
    }

    /// Detach Flecs 4.2 `Parent` component from `child`.
    pub fn remove_parent(&mut self, child: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(child)?;
        if self.defer.is_deferred() {
            self.defer.push(.RemoveParent { child })?;
            return Ok(true);
        }
        self.remove_parent_immediate(child)
    }

    fn remove_parent_immediate(&mut self, child: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let Some(old_parent) = self.parent_component_of(child)? else {
            return Ok(false);
        };
        self.unlink_parent_child(old_parent, child);
        let _ = self.remove::<Parent>(child)?;
        let _ = self.remove::<ParentDepth>(child)?;
        self.update_parent_subtree_depths(child, 0)?;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(true)
    }

    /// Return the Flecs 4.2 `Parent` component entity of `child`, if set.
    #[inline]
    pub fn parent_component_of(&self, child: Entity) -> Result<Option<Entity>, EcsError> {
        Ok(self.get::<Parent>(child)?.map(|p| p.0))
    }

    /// Return the Flecs 4.2 `ParentDepth` of `entity` (`0` for root entities without `Parent`).
    #[inline]
    pub fn parent_depth_of(&self, entity: Entity) -> Result<u32, EcsError> {
        Ok(self.get::<ParentDepth>(entity)?.map_or(0, |d| d.0))
    }

    /// Zero-allocation O(1) slice of children attached to `parent` via Flecs 4.2 `Parent` storage.
    #[inline]
    pub fn parent_children_slice(&self, parent: Entity) -> &[Entity] {
        self.parent_children_index.get(&parent).map_or(&[], CapVec::as_slice)
    }

    fn link_parent_child(&mut self, parent: Entity, child: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        if let Some(list) = self.parent_children_index.get_mut(&parent) {
            if !list.as_slice().contains(&child) {
                list.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
            }
            return Ok(());
        }
        let mut list = guard(CapVec::<Entity>::new(), alloc);
        list.0.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
        insert_linear_val(&mut self.parent_children_index, parent, dismiss(list))?;
        Ok(())
    }

    fn unlink_parent_child(&mut self, parent: Entity, child: Entity) {
        if let Some(list) = self.parent_children_index.get_mut(&parent) {
            if let Some(pos) = list.as_slice().iter().position(|&e| e == child) {
                let _ = list.remove_shift(pos);
            }
        }
    }

    fn update_parent_subtree_depths(
        &mut self,
        root: Entity,
        root_depth: u32,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        if self.parent_children_slice(root).is_empty() {
            return Ok(());
        }
        let mut queue = guard(CapVec::<(Entity, u32)>::new(), alloc);
        queue.0.try_push((root, root_depth)).map_err(|r| EcsError::Alloc(r.why))?;
        let mut head = 0usize;
        let step_cap = self.slots.len().saturating_add(1);
        while let Some(&(node, d)) = queue.0.as_slice().get(head) {
            head += 1;
            if head > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            let child_depth = d.saturating_add(1);
            let mut kids = guard(CapVec::<Entity>::new(), alloc);
            for &ch in self.parent_children_slice(node) {
                kids.0.try_push(ch).map_err(|r| EcsError::Alloc(r.why))?;
            }
            for &ch in kids.0.as_slice() {
                if self.is_alive(ch) {
                    self.set_copy_immediate(ch, ParentDepth(child_depth))?;
                    queue.0.try_push((ch, child_depth)).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Flecs 4.2 Prefabs, `SlotOf`, Cached `TreeSpawner` & Reactive Templates
    // -------------------------------------------------------------------------

    /// Mark `prefab_child` as a named Flecs 4.2 slot of `owner_prefab` (`(SlotOf, owner_prefab)`).
    pub fn add_slot(
        &mut self,
        prefab_child: Entity,
        owner_prefab: Entity,
        slot_name: &str,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(prefab_child)?;
        let _ = self.live_slot(owner_prefab)?;
        self.add_pair_immediate(prefab_child, self.builtins.slot_of, owner_prefab)?;
        let name_copy = guard(CapString::try_from_str(slot_name)?, alloc);
        let key_name = guard(CapString::try_from_str(slot_name)?, alloc);
        if let Some(old_meta) = self.slot_meta.remove(&prefab_child) {
            old_meta.drop_with(alloc);
        }
        insert_linear_val(
            &mut self.slot_meta,
            prefab_child,
            SlotMeta { owner: owner_prefab, name: dismiss(name_copy) },
        )?;
        let slot_key = SlotKey { owner: owner_prefab, name: dismiss(key_name) };
        let _ = insert_linear_key(&mut self.resolved_slots, slot_key, prefab_child)?;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(())
    }

    /// Look up the child entity bound to named slot `slot_name` on a prefab or instantiated tree
    /// root (`world.slot(instance_root, "body") -> Option<Entity>`).
    pub fn slot(&self, owner: Entity, slot_name: &str) -> Option<Entity> {
        for (k, &ent) in self.resolved_slots.iter() {
            if k.owner == owner && k.name.as_str() == slot_name {
                return if self.is_alive(ent) { Some(ent) } else { None };
            }
        }
        None
    }

    /// Register a Flecs 4.2 Reactive Template binding on `template_prefab`:
    /// whenever an instance of `template_prefab` (or a variant inheriting from it via `IsA`) is
    /// created OR its `Prop` component mutates, `compute(&prop)` is automatically evaluated and
    /// written to `Out` on the child bound to `slot_name` (or on the instance root if `slot_name`
    /// is empty).
    pub fn bind_template<Prop: 'static, Out: 'static, F: Fn(&Prop) -> Out + 'a>(
        &mut self,
        template_prefab: Entity,
        slot_name: &str,
        compute: F,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(template_prefab)?;
        let prop_cid = self.component::<Prop>()?;
        let _ = self.component::<Out>()?;
        push_template_rule(&mut self.template_rules, template_prefab, prop_cid, slot_name, compute)?;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(())
    }

    /// Compile (or return cached) recursive Flecs 4.2 [`TreeSpawner`] for `root_prefab`.
    pub fn compile_tree_spawner(&mut self, root_prefab: Entity) -> Result<&TreeSpawner, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(root_prefab)?;
        let cur_epoch = self.structure_epoch;
        let cache_hit = self
            .tree_spawners
            .get(&root_prefab)
            .is_some_and(|sp| sp.structure_epoch == cur_epoch);
        if cache_hit {
            if let Some(sp) = self.tree_spawners.get(&root_prefab) {
                return Ok(sp);
            }
        }
        let spawner = self.build_tree_spawner(root_prefab, cur_epoch)?;
        if let Some(old) = self.tree_spawners.remove(&root_prefab) {
            old.free();
        }
        insert_linear_val(&mut self.tree_spawners, root_prefab, spawner)?;
        self.tree_spawners.get(&root_prefab).ok_or(EcsError::DeadEntity(root_prefab))
    }

    fn build_tree_spawner(
        &self,
        root_prefab: Entity,
        structure_epoch: u64,
    ) -> Result<TreeSpawner, EcsError>
    using alloc: Alloc<'_> {
        // 1. Collect flattened BFS tree of `(prefab_node, parent_idx, use_parent_component)`
        //    including children inherited from `IsA` base prefabs (for Prefab Variants!).
        let step_cap = self.slots.len().saturating_add(1);
        let mut queue = guard(CapVec::<(Entity, Option<usize>, bool)>::new(), alloc);
        let mut node_by_ent = guard(CapFlatMap::<Entity, usize>::new(), alloc);
        let mut visited_nodes = guard(CapFlatSet::<Entity>::new(), alloc);

        queue.0.try_push((root_prefab, None, true)).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = visited_nodes.0.try_insert(root_prefab).map_err(|r| EcsError::Alloc(r.why))?;

        let mut head = 0usize;
        while let Some(&(cur_ent, _p_idx, _use_p)) = queue.0.as_slice().get(head) {
            let cur_idx = head;
            head += 1;
            if head > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            let _ = node_by_ent.0.try_insert(cur_ent, cur_idx).map_err(|r| EcsError::Alloc(r.why))?;

            // Collect children from `cur_ent` AND from any `IsA` ancestors (Prefab Variants!).
            let mut ancestors = guard(CapVec::<Entity>::new(), alloc);
            self.collect_isa_chain(cur_ent, &mut ancestors.0)?;
            for &anc in ancestors.0.as_slice() {
                for &ch in self.parent_children_slice(anc) {
                    if self.is_alive(ch) && !visited_nodes.0.contains(&ch) {
                        let _ = visited_nodes.0.try_insert(ch).map_err(|r| EcsError::Alloc(r.why))?;
                        queue.0.try_push((ch, Some(cur_idx), true)).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
                for &ch in self.children_slice(anc) {
                    if self.is_alive(ch) && !visited_nodes.0.contains(&ch) {
                        let _ = visited_nodes.0.try_insert(ch).map_err(|r| EcsError::Alloc(r.why))?;
                        queue.0.try_push((ch, Some(cur_idx), false)).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }

        let parent_cid = self.component_id::<Parent>();
        let depth_cid = self.component_id::<ParentDepth>();

        // 2. Compile each node's copyable components, tags, pairs, and slot info.
        let mut nodes = guard_vec_linear(CapVec::<TreeNodeSpec>::new(), alloc);
        for &(prefab_node, parent_idx, use_parent_component) in queue.0.as_slice() {
            let mut copy_components = guard(CapVec::<(ComponentId, Entity)>::new(), alloc);
            let mut seen_comps = guard(CapFlatSet::<ComponentId>::new(), alloc);
            let mut tags = guard(CapVec::<Entity>::new(), alloc);
            let mut pairs = guard(CapVec::<(Entity, Entity, Option<usize>)>::new(), alloc);

            let mut chain = guard(CapVec::<Entity>::new(), alloc);
            self.collect_isa_chain(prefab_node, &mut chain.0)?;
            for &anc in chain.0.as_slice() {
                let Ok(slot) = self.live_slot(anc) else { continue };
                let table = self.table(slot.table_id)?;
                for &id in table.archetype() {
                    match id {
                        Id::Component(cid) => {
                            if Some(cid) == parent_cid || Some(cid) == depth_cid {
                                continue;
                            }
                            if seen_comps.0.contains(&cid) {
                                continue;
                            }
                            let _ = seen_comps.0.try_insert(cid).map_err(|r| EcsError::Alloc(r.why))?;
                            if let Some(meta) = self.component_meta(cid) {
                                if meta.on_instantiate == OnInstantiate::Copy && meta.can_copy {
                                    copy_components
                                        .0
                                        .try_push((cid, anc))
                                        .map_err(|r| EcsError::Alloc(r.why))?;
                                }
                            }
                        }
                        Id::Tag(tag) => {
                            if tag != self.builtins.prefab && !tags.0.as_slice().contains(&tag) {
                                tags.0.try_push(tag).map_err(|r| EcsError::Alloc(r.why))?;
                            }
                        }
                        Id::Pair(rel, tgt) => {
                            if rel == self.builtins.child_of
                                || rel == self.builtins.is_a
                                || rel == self.builtins.slot_of
                            {
                                continue;
                            }
                            let internal_idx = node_by_ent.0.get(&tgt).copied();
                            if !pairs.0.as_slice().iter().any(|&(r, t, _)| r == rel && t == tgt) {
                                pairs
                                    .0
                                    .try_push((rel, tgt, internal_idx))
                                    .map_err(|r| EcsError::Alloc(r.why))?;
                            }
                        }
                    }
                }
            }

            let (slot_name, slot_owner_idx) = match self.slot_meta.get(&prefab_node) {
                Some(meta) => {
                    let s = guard(CapString::try_from_str(meta.name.as_str())?, alloc);
                    let owner_idx = node_by_ent.0.get(&meta.owner).copied().or(Some(0));
                    (Some(dismiss(s)), owner_idx)
                }
                None => (None, None),
            };

            let spec = TreeNodeSpec {
                prefab_node,
                parent_idx,
                use_parent_component,
                slot_name,
                slot_owner_idx,
                copy_components: dismiss(copy_components),
                tags: dismiss(tags),
                pairs: dismiss(pairs),
            };
            push_linear(&mut nodes.0, spec)?;
        }

        Ok(TreeSpawner { root_prefab, structure_epoch, nodes: dismiss_in(nodes) })
    }

    fn collect_isa_chain(&self, start: Entity, out: &mut CapVec<Entity>) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let step_cap = self.slots.len().saturating_add(1);
        let mut visited = guard(CapFlatSet::<Entity>::new(), alloc);
        out.try_push(start).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = visited.0.try_insert(start).map_err(|r| EcsError::Alloc(r.why))?;
        let mut head = 0usize;
        while let Some(&cur) = out.as_slice().get(head) {
            head += 1;
            if head > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            let Ok(slot) = self.live_slot(cur) else { continue };
            let table = self.table(slot.table_id)?;
            for &id in table.archetype() {
                if let Id::Pair(rel, tgt) = id {
                    if rel == self.builtins.is_a && !visited.0.contains(&tgt) {
                        let _ = visited.0.try_insert(tgt).map_err(|r| EcsError::Alloc(r.why))?;
                        out.try_push(tgt).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Instantiate an entire recursive Flecs 4.2 prefab tree in one fast pass using the cached
    /// [`TreeSpawner`], resolving all `SlotOf` slots, honoring `OnInstantiate::{Copy, Inherit,
    /// DontInherit}`, attaching `Parent` or `ChildOf` links, and evaluating & binding Reactive
    /// Templates!
    pub fn instantiate_tree(&mut self, root_prefab: Entity) -> Result<TreeInstance, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.compile_tree_spawner(root_prefab)?;
        let node_count = self.tree_spawners.get(&root_prefab).map_or(0, |s| s.nodes.len());
        let mut spawned = guard(CapVec::<Entity>::try_with_capacity(node_count)?, alloc);
        let mut slots_map =
            guard_flatmap_linear_key(CapFlatMap::<CapString, Entity>::new(), alloc);

        // 1. Spawn every node and instantiate its `OnInstantiate::Copy` components & `(IsA, prefab_node)`.
        for node_idx in 0..node_count {
            let prefab_node = match self.tree_spawners.get(&root_prefab).and_then(|s| s.nodes.as_slice().get(node_idx)) {
                Some(n) => n.prefab_node,
                None => return Err(EcsError::DeadEntity(root_prefab)),
            };
            let inst = self.instantiate_single(prefab_node)?;
            spawned.0.try_push(inst).map_err(|r| EcsError::Alloc(r.why))?;
        }

        let root_inst = spawned.0.as_slice().first().copied().ok_or(EcsError::DeadEntity(root_prefab))?;

        // 2. Wire hierarchy links (`Parent` or `ChildOf`), tags, pairs, and `SlotOf` bindings.
        for node_idx in 0..node_count {
            let inst = match spawned.0.as_slice().get(node_idx).copied() {
                Some(e) => e,
                None => continue,
            };
            let (parent_idx, use_parent_comp, slot_info, tags, pairs) = {
                let sp = self
                    .tree_spawners
                    .get(&root_prefab)
                    .ok_or(EcsError::DeadEntity(root_prefab))?;
                let n = sp.nodes.as_slice().get(node_idx).ok_or(EcsError::DeadEntity(root_prefab))?;
                let mut t_copy = guard(CapVec::<Entity>::new(), alloc);
                t_copy.0.try_extend_from_slice(n.tags.as_slice())?;
                let mut p_copy = guard(CapVec::<(Entity, Entity, Option<usize>)>::new(), alloc);
                p_copy.0.try_extend_from_slice(n.pairs.as_slice())?;
                let s_info = match n.slot_name.as_ref() {
                    Some(sn) => {
                        let s = guard(CapString::try_from_str(sn.as_str())?, alloc);
                        Some((dismiss(s), n.slot_owner_idx.unwrap_or(0)))
                    }
                    None => None,
                };
                (n.parent_idx, n.use_parent_component, s_info, dismiss(t_copy), dismiss(p_copy))
            };
            let tags = guard(tags, alloc);
            let pairs = guard(pairs, alloc);
            let (slot_name_opt, slot_owner_idx) = match slot_info {
                Some((sn, owner_idx)) => (Some(guard(sn, alloc)), owner_idx),
                None => (None, 0),
            };

            if let Some(p_idx) = parent_idx {
                if let Some(&parent_ent) = spawned.0.as_slice().get(p_idx) {
                    if use_parent_comp {
                        self.set_parent_immediate(inst, parent_ent)?;
                    } else {
                        self.add_pair_immediate(inst, self.builtins.child_of, parent_ent)?;
                    }
                }
            }
            for &tag in tags.0.as_slice() {
                if self.is_alive(tag) {
                    self.add_tag_immediate(inst, tag)?;
                }
            }
            for &(rel, tgt, internal_idx) in pairs.0.as_slice() {
                let resolved_tgt = match internal_idx {
                    Some(idx) => spawned.0.as_slice().get(idx).copied().unwrap_or(tgt),
                    None => tgt,
                };
                if self.is_alive(rel) && self.is_alive(resolved_tgt) {
                    self.add_pair_immediate(inst, rel, resolved_tgt)?;
                }
            }
            if let Some(slot_name) = slot_name_opt {
                let owner_ent = spawned.0.as_slice().get(slot_owner_idx).copied().unwrap_or(root_inst);
                self.add_pair_immediate(inst, self.builtins.slot_of, owner_ent)?;
                let key_name = guard(CapString::try_from_str(slot_name.0.as_str())?, alloc);
                let _ = insert_linear_key(
                    &mut self.resolved_slots,
                    SlotKey { owner: owner_ent, name: dismiss(key_name) },
                    inst,
                )?;
                if owner_ent == root_inst {
                    let map_name = guard(CapString::try_from_str(slot_name.0.as_str())?, alloc);
                    let _ = insert_linear_key(&mut slots_map.0, dismiss(map_name), inst)?;
                }
            }
        }

        // 3. Bind and evaluate Flecs 4.2 Reactive Template rules across `root_prefab`'s `IsA` chain.
        let mut isa_chain = guard(CapVec::<Entity>::new(), alloc);
        self.collect_isa_chain(root_prefab, &mut isa_chain.0)?;
        let mut bindings = guard(CapVec::<ActiveTemplateBinding>::new(), alloc);
        for (rule_idx, rule) in self.template_rules.as_slice().iter().enumerate() {
            if !isa_chain.0.as_slice().contains(&rule.template_prefab) {
                continue;
            }
            let target_ent = if rule.slot_name.is_empty() {
                root_inst
            } else {
                match slots_map.0.get(rule.slot_name.as_str()).copied() {
                    Some(e) => e,
                    None => continue,
                }
            };
            bindings
                .0
                .try_push(ActiveTemplateBinding {
                    rule_idx,
                    prop_cid: rule.prop_cid,
                    target_entity: target_ent,
                })
                .map_err(|r| EcsError::Alloc(r.why))?;
        }
        if !bindings.0.is_empty() {
            let mut to_run = guard(CapVec::<ActiveTemplateBinding>::new(), alloc);
            to_run.0.try_extend_from_slice(bindings.0.as_slice())?;
            match self.active_template_bindings.try_insert(root_inst, dismiss(bindings)) {
                Ok(Some(prev)) => prev.free(),
                Ok(None) => {}
                Err(r) => {
                    r.value.1.free();
                    return Err(EcsError::Alloc(r.why));
                }
            }
            for binding in to_run.0.as_slice() {
                self.run_template_binding(root_inst, *binding)?;
            }
        }

        Ok(TreeInstance {
            root: root_inst,
            entities: dismiss(spawned),
            slots: dismiss_in(slots_map),
        })
    }

    fn run_template_binding(
        &mut self,
        root: Entity,
        binding: ActiveTemplateBinding,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let applier = match self
            .template_rules
            .as_mut_slice()
            .get_mut(binding.rule_idx)
            .and_then(|r| r.applier.take())
        {
            Some(a) => a,
            None => return Ok(()),
        };
        let res = applier.apply(self, root, binding.target_entity);
        if let Some(rule) = self.template_rules.as_mut_slice().get_mut(binding.rule_idx) {
            rule.applier = Some(applier);
        }
        res
    }

    fn propagate_template_prop(
        &mut self,
        entity: Entity,
        prop_cid: ComponentId,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let Some(list) = self.active_template_bindings.get(&entity) else {
            return Ok(());
        };
        let mut to_run = guard(CapVec::<ActiveTemplateBinding>::new(), alloc);
        for &b in list.as_slice() {
            if b.prop_cid == prop_cid {
                to_run.0.try_push(b).map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        for &b in to_run.0.as_slice() {
            if self.is_alive(b.target_entity) {
                self.run_template_binding(entity, b)?;
            }
        }
        Ok(())
    }

    /// Instantiate a live entity from `prefab`: attaches `(IsA, prefab)` and copies all
    /// `OnInstantiate::Copy` components from `prefab` and its `IsA` ancestor chain (nearest
    /// ancestor wins). Honors `OnInstantiate::{Copy, Inherit, DontInherit}`!
    pub fn instantiate(&mut self, prefab: Entity) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        self.instantiate_single(prefab)
    }

    fn instantiate_single(&mut self, prefab: Entity) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(prefab)?;
        if prefab == self.builtins.wildcard || prefab == self.builtins.any {
            return Err(EcsError::InvalidWildcardUse);
        }

        let parent_cid = self.component_id::<Parent>();
        let depth_cid = self.component_id::<ParentDepth>();

        let step_cap = self.slots.len().saturating_add(1);
        let mut queue = guard(CapVec::<Entity>::new(), alloc);
        let mut visited = guard(CapFlatSet::<Entity>::new(), alloc);
        let mut seen_comps = guard(CapFlatSet::<ComponentId>::new(), alloc);
        let mut sources = guard(CapVec::<(ComponentId, TableId, usize)>::new(), alloc);
        let mut sparse_sources = guard(CapVec::<(ComponentId, Entity)>::new(), alloc);

        queue.0.try_push(prefab).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = visited.0.try_insert(prefab).map_err(|r| EcsError::Alloc(r.why))?;
        let mut head = 0usize;
        let mut steps = 0usize;
        while let Some(&cur) = queue.0.as_slice().get(head) {
            head += 1;
            steps += 1;
            if steps > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            let Ok(slot) = self.live_slot(cur) else { continue };
            let tid = slot.table_id;
            let row = slot.row;
            let table = self.table(tid)?;
            for &id in table.archetype() {
                if let Id::Component(cid) = id {
                    if Some(cid) == parent_cid || Some(cid) == depth_cid {
                        continue;
                    }
                    if !seen_comps.0.contains(&cid) {
                        let _ = seen_comps.0.try_insert(cid).map_err(|r| EcsError::Alloc(r.why))?;
                        let should_copy = self
                            .components
                            .as_slice()
                            .get(u32_to_usize(cid.0))
                            .is_some_and(|m| m.can_copy && m.on_instantiate == OnInstantiate::Copy);
                        if should_copy {
                            sources
                                .0
                                .try_push((cid, tid, row))
                                .map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                } else if let Id::Pair(rel, target) = id {
                    if rel == self.builtins.is_a && !visited.0.contains(&target) {
                        let _ = visited.0.try_insert(target).map_err(|r| EcsError::Alloc(r.why))?;
                        queue.0.try_push(target).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
            // Also check sparse `OnInstantiate::Copy` components on `cur`.
            for (&cid, col) in self.sparse_components.iter() {
                if !seen_comps.0.contains(&cid) && col.contains(cur) {
                    let _ = seen_comps.0.try_insert(cid).map_err(|r| EcsError::Alloc(r.why))?;
                    let should_copy = self
                        .components
                        .as_slice()
                        .get(u32_to_usize(cid.0))
                        .is_some_and(|m| m.can_copy && m.on_instantiate == OnInstantiate::Copy);
                    if should_copy {
                        sparse_sources.0.try_push((cid, cur)).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }

        sources.0.as_mut_slice().sort_unstable_by_key(|entry| entry.0);

        let inst = self.spawn()?;
        let is_a_pair = Id::Pair(self.builtins.is_a, prefab);
        let mut target_arch =
            guard(CapVec::<Id>::try_with_capacity(sources.0.len().saturating_add(1))?, alloc);
        for &(cid, _, _) in sources.0.as_slice() {
            target_arch.0.try_push(Id::Component(cid)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        target_arch.0.try_push(is_a_pair).map_err(|r| EcsError::Alloc(r.why))?;
        target_arch.0.as_mut_slice().sort_unstable();

        let dst_tid = self.find_or_create_table(dismiss(target_arch))?;

        let (inst_src_tid, inst_src_row) = self.entity_table(inst)?;
        let moved_in_empty = {
            let empty_tbl = self.table_mut(inst_src_tid)?;
            empty_tbl.swap_remove_drop_row(inst_src_row)?
        };
        if let Some(moved) = moved_in_empty {
            self.update_moved_row(moved, inst_src_row);
        }

        let dst_row = {
            let dst_tbl = self.table_mut(dst_tid)?;
            let row = dst_tbl.entities.len();
            dst_tbl.entities.try_push(inst).map_err(|r| EcsError::Alloc(r.why))?;
            row
        };

        for &(cid, src_tid, src_row) in sources.0.as_slice() {
            if src_tid == dst_tid {
                return Err(EcsError::HierarchyCycle {
                    entity: inst,
                    relation: self.builtins.is_a,
                    target: prefab,
                });
            }
            let src_idx = u32_to_usize(src_tid.0);
            let dst_idx = u32_to_usize(dst_tid.0);
            let slice = self.tables.as_mut_slice();
            let (src_tbl, dst_tbl) = if src_idx < dst_idx {
                let (left, right) =
                    slice.split_at_mut_checked(dst_idx).ok_or(EcsError::InvalidTable(dst_tid))?;
                let s = left.get(src_idx).ok_or(EcsError::InvalidTable(src_tid))?;
                let d = right.get_mut(0).ok_or(EcsError::InvalidTable(dst_tid))?;
                (s, d)
            } else {
                let (left, right) =
                    slice.split_at_mut_checked(src_idx).ok_or(EcsError::InvalidTable(src_tid))?;
                let d = left.get_mut(dst_idx).ok_or(EcsError::InvalidTable(dst_tid))?;
                let s = right.get(0).ok_or(EcsError::InvalidTable(src_tid))?;
                (s, d)
            };
            let s_col_idx = src_tbl.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
            let d_col_idx = dst_tbl.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
            let s_col = src_tbl.columns.as_slice().get(s_col_idx).ok_or(EcsError::MissingComponent(cid))?;
            let d_col = dst_tbl
                .columns
                .as_mut_slice()
                .get_mut(d_col_idx)
                .ok_or(EcsError::MissingComponent(cid))?;
            let _ = s_col.col.copy_row_to(src_tid, src_row, cid, d_col.col.as_mut())?;
        }

        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(inst.slot())) {
            slot.table_id = dst_tid;
            slot.row = dst_row;
        }
        self.index_pair_added(inst, self.builtins.is_a, prefab)?;

        for &(cid, src_ent) in sparse_sources.0.as_slice() {
            if let Some(col) = self.sparse_components.get_mut(&cid) {
                let _ = col.copy_entity_to(src_ent, inst)?;
            }
        }

        self.emit_event(.OnAdd, inst, is_a_pair)?;
        for &(cid, _, _) in sources.0.as_slice() {
            self.emit_event(.OnAdd, inst, Id::Component(cid))?;
            self.emit_event(.OnSet, inst, Id::Component(cid))?;
        }
        for &(cid, _) in sparse_sources.0.as_slice() {
            self.emit_event(.OnAdd, inst, Id::Component(cid))?;
            self.emit_event(.OnSet, inst, Id::Component(cid))?;
        }
        self.evaluate_monitors_for(inst)?;
        Ok(inst)
    }

    /// Despawn `entity` (respecting `OnDeleteTarget::{Remove, Delete, Panic}`, `OnDeleteCascade`,
    /// `Parent` hierarchy cascade, `Symmetric` cleanup, `OnRemove` observers, and `Monitor::OnLeave`).
    pub fn despawn(&mut self, entity: Entity) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            return self.defer.push(.Despawn { entity });
        }
        self.despawn_immediate(entity)
    }

    pub(crate) fn despawn_immediate(&mut self, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;

        // 1. Collect transitive cascade closure (`OnDeleteCascade` / `OnDeleteTarget(Delete)` / `Parent`).
        let mut to_despawn = guard(CapVec::<Entity>::new(), alloc);
        let mut scheduled = guard(CapFlatSet::<Entity>::new(), alloc);
        to_despawn.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = scheduled.0.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?;

        let mut head = 0usize;
        while let Some(&target) = to_despawn.0.as_slice().get(head) {
            head += 1;
            // Cascade Flecs 4.2 `Parent` children.
            for &ch in self.parent_children_slice(target) {
                if self.is_alive(ch) && !scheduled.0.contains(&ch) {
                    let _ = scheduled.0.try_insert(ch).map_err(|r| EcsError::Alloc(r.why))?;
                    to_despawn.0.try_push(ch).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
            // Cascade pair relations with `OnDeleteCascade` / `OnDeleteTarget(Delete)`.
            for table in self.tables.as_slice() {
                if table.is_empty() {
                    continue;
                }
                let mut cascades = false;
                for &id in table.archetype() {
                    if let Id::Pair(rel, pair_target) = id {
                        if pair_target == target && self.relation_deletes_holders(rel) {
                            cascades = true;
                            break;
                        }
                    }
                }
                if cascades {
                    for &child in table.entities() {
                        if !scheduled.0.contains(&child) {
                            let _ = scheduled.0.try_insert(child).map_err(|r| EcsError::Alloc(r.why))?;
                            to_despawn.0.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                }
            }
            // Also check sparse pairs with `OnDeleteTarget(Delete)`.
            for (&(holder, rel), targets) in self.sparse_pairs.iter() {
                if targets.as_slice().contains(&target) && self.relation_deletes_holders(rel) {
                    if self.is_alive(holder) && !scheduled.0.contains(&holder) {
                        let _ = scheduled.0.try_insert(holder).map_err(|r| EcsError::Alloc(r.why))?;
                        to_despawn.0.try_push(holder).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }

        // 2. Enforce `OnDeleteTarget(Panic)` BEFORE mutating any state!
        for table in self.tables.as_slice() {
            if table.is_empty() {
                continue;
            }
            for &id in table.archetype() {
                if let Id::Pair(rel, pair_target) = id {
                    if scheduled.0.contains(&pair_target)
                        && self.on_delete_target_of(rel) == OnDeletePolicy::Panic
                    {
                        for &holder in table.entities() {
                            if !scheduled.0.contains(&holder) {
                                return Err(EcsError::OnDeleteTargetPanic {
                                    target: pair_target,
                                    relation: rel,
                                    holder,
                                });
                            }
                        }
                    }
                }
            }
        }
        for (&(holder, rel), targets) in self.sparse_pairs.iter() {
            if scheduled.0.contains(&holder) {
                continue;
            }
            if self.on_delete_target_of(rel) == OnDeletePolicy::Panic {
                for &pair_target in targets.as_slice() {
                    if scheduled.0.contains(&pair_target) {
                        return Err(EcsError::OnDeleteTargetPanic {
                            target: pair_target,
                            relation: rel,
                            holder,
                        });
                    }
                }
            }
        }

        // 3. Collect dangling archetype pairs/tags referencing any entity in `scheduled` on survivors.
        let mut cleanup_ids = guard(CapVec::<(Entity, Id)>::new(), alloc);
        for table in self.tables.as_slice() {
            if table.is_empty() {
                continue;
            }
            for &id in table.archetype() {
                let references_dead = match id {
                    Id::Component(_) => false,
                    Id::Tag(t) => scheduled.0.contains(&t),
                    Id::Pair(r, t) => scheduled.0.contains(&r) || scheduled.0.contains(&t),
                };
                if references_dead {
                    for &holder in table.entities() {
                        if !scheduled.0.contains(&holder) {
                            cleanup_ids
                                .0
                                .try_push((holder, id))
                                .map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                }
            }
        }
        for &(holder, id) in cleanup_ids.0.as_slice() {
            if self.is_alive(holder) {
                let _ = self.remove_id_internal(holder, id)?;
            }
        }

        // 4. Destroy every entity in `to_despawn`.
        for &dead in to_despawn.0.as_slice() {
            if let Ok(Some(old_p)) = self.parent_component_of(dead) {
                self.unlink_parent_child(old_p, dead);
            }
            let Ok((tid, row)) = self.entity_table(dead) else { continue };
            let mut removed_ids = guard(CapVec::<Id>::new(), alloc);
            if let Ok(tbl) = self.table(tid) {
                for &id in tbl.archetype() {
                    removed_ids.0.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
            for &id in removed_ids.0.as_slice() {
                if let Id::Pair(rel, target) = id {
                    self.index_pair_removed(dead, rel, target);
                }
                self.emit_event(.OnRemove, dead, id)?;
            }
            if let Some(old_children) = self.children_index.remove(&dead) {
                old_children.free();
            }
            if let Some(old_pchildren) = self.parent_children_index.remove(&dead) {
                old_pchildren.free();
            }
            if let Some(old_isa) = self.isa_dependents.remove(&dead) {
                old_isa.free();
            }
            if let Some(old_spawner) = self.tree_spawners.remove(&dead) {
                old_spawner.free();
            }
            if let Some(old_meta) = self.slot_meta.remove(&dead) {
                old_meta.drop_with(alloc);
            }
            if let Some(old_bind) = self.active_template_bindings.remove(&dead) {
                old_bind.free();
            }
            let _ = self.one_of_scope.remove(&dead);
            let _ = self.on_delete_target_policy.remove(&dead);
            if let Some(old_wr) = self.with_rules.remove(&Id::Tag(dead)) {
                old_wr.free();
            }
            {
                let mut old_slots =
                    guard_flatmap_linear_key(CapFlatMap::<SlotKey, Entity>::new(), alloc);
                swap_linear(&mut old_slots.0, &mut self.resolved_slots);
                while let Some((k, v)) = old_slots.0.pop_last() {
                    if k.owner == dead || v == dead {
                        k.drop_with(alloc);
                    } else {
                        let _ = insert_linear_key(&mut self.resolved_slots, k, v)?;
                    }
                }
            }
            if let Some(old_tag_set) = self.sparse_tags.remove(&dead) {
                old_tag_set.free();
            }
            for (_, set) in self.sparse_tags.iter_mut() {
                let _ = set.remove(&dead);
            }
            let mut dead_keys = guard(CapVec::<(Entity, Entity)>::new(), alloc);
            for ((holder, rel), targets) in self.sparse_pairs.iter_mut() {
                let (h, r) = (*holder, *rel);
                if h == dead || r == dead {
                    dead_keys.0.try_push((h, r)).map_err(|err| EcsError::Alloc(err.why))?;
                } else {
                    let mut i = 0usize;
                    while i < targets.len() {
                        if targets.as_slice().get(i).copied() == Some(dead) {
                            let _ = targets.remove_swap(i);
                        } else {
                            i += 1;
                        }
                    }
                }
            }
            for &k in dead_keys.0.as_slice() {
                if let Some(v) = self.sparse_pairs.remove(&k) {
                    v.free();
                }
            }
            // Remove from sparse components and data-bearing pairs.
            for (_, col) in self.sparse_components.iter_mut() {
                let _ = col.remove_entity(dead);
            }
            let mut dead_pair_data_keys = guard(CapVec::<(ComponentId, Entity)>::new(), alloc);
            for (&(cid, tgt), col) in self.pair_data.iter_mut() {
                if tgt == dead {
                    dead_pair_data_keys
                        .0
                        .try_push((cid, tgt))
                        .map_err(|r| EcsError::Alloc(r.why))?;
                } else {
                    let _ = col.remove_entity(dead);
                }
            }
            for &k in dead_pair_data_keys.0.as_slice() {
                let _ = self.pair_data.remove(&k);
            }

            // Fire Monitor `OnLeave` for `dead` before slot dies.
            for mon in self.monitors.as_mut_slice() {
                mon.record_transition(dead, false)?;
            }

            let moved = {
                let tbl = self.table_mut(tid)?;
                tbl.swap_remove_drop_row(row)?
            };
            if let Some(moved_entity) = moved {
                self.update_moved_row(moved_entity, row);
            }

            let slot_idx = dead.slot();
            if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(slot_idx)) {
                if let Some(name) = take_option(&mut slot.name) {
                    if let Some((old_key, _)) = self.names.remove_entry(name.as_str()) {
                        old_key.free();
                    }
                    name.free();
                }
                slot.alive = false;
                let next_gen = slot.generation.wrapping_add(1);
                slot.generation = if next_gen == 0 { 1 } else { next_gen };
                slot.table_id = TableId(0);
                slot.row = 0;
            }
            self.free_slots.try_push(slot_idx).map_err(|r| EcsError::Alloc(r.why))?;
            self.live_count = self.live_count.saturating_sub(1);
        }

        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(())
    }

    #[inline]
    fn update_moved_row(&mut self, moved_entity: Entity, new_row: usize) {
        #[cfg(test)]
        if self.plant_skip_swap_row_update {
            return;
        }
        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(moved_entity.slot())) {
            slot.row = new_row;
        }
    }

    // -------------------------------------------------------------------------
    // Component Read / Write / Remove / CanToggle / Data-Bearing Pairs
    // -------------------------------------------------------------------------

    pub fn set<T: 'static>(&mut self, entity: Entity, value: T) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            let payload = box_deferred_set(value)?;
            return self.defer.push(.SetComponent { entity, payload });
        }
        self.set_immediate(entity, value)
    }

    pub(crate) fn set_immediate<T: 'static>(
        &mut self,
        entity: Entity,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let cid = self.component::<T>()?;
        self.set_by_id_immediate(entity, cid, value)
    }

    pub fn set_copy<T: Copy + 'static>(&mut self, entity: Entity, value: T) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            let payload = box_deferred_set_copy(value)?;
            return self.defer.push(.SetComponent { entity, payload });
        }
        self.set_copy_immediate(entity, value)
    }

    pub(crate) fn set_copy_immediate<T: Copy + 'static>(
        &mut self,
        entity: Entity,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let cid = self.component_copy::<T>()?;
        self.set_by_id_immediate(entity, cid, value)
    }

    pub fn set_reflected<T: ReflectComponent + 'static>(
        &mut self,
        entity: Entity,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let cid = self.component_reflected::<T>()?;
        self.set_by_id(entity, cid, value)
    }

    pub fn set_reflected_copy<T: ReflectComponent + Copy + 'static>(
        &mut self,
        entity: Entity,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let cid = self.component_reflected_copy::<T>()?;
        self.set_by_id(entity, cid, value)
    }

    pub fn set_if_changed<T: PartialEq + 'static>(
        &mut self,
        entity: Entity,
        value: T,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if let Some(existing) = self.get::<T>(entity)? {
            if *existing == value {
                return Ok(false);
            }
        }
        self.set(entity, value)?;
        Ok(true)
    }

    pub fn set_copy_if_changed<T: Copy + PartialEq + 'static>(
        &mut self,
        entity: Entity,
        value: T,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if let Some(existing) = self.get::<T>(entity)? {
            if *existing == value {
                return Ok(false);
            }
        }
        self.set_copy(entity, value)?;
        Ok(true)
    }

    pub fn set_by_id<T: 'static>(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            let payload = box_deferred_set(value)?;
            return self.defer.push(.SetComponent { entity, payload });
        }
        self.set_by_id_immediate(entity, cid, value)
    }

    fn set_by_id_immediate<T: 'static>(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let (src_tid, src_row) = self.entity_table(entity)?;
        let (type_id, is_sparse) = {
            let meta = self
                .components
                .as_slice()
                .get(u32_to_usize(cid.0))
                .ok_or(EcsError::UnknownComponent(cid))?;
            (meta.type_id, meta.is_sparse)
        };
        if type_id != TypeId::of::<T>() {
            return Err(EcsError::ComponentTypeMismatch { component: cid });
        }
        let tick = self.tick;
        let id = Id::Component(cid);

        // Flecs 4.2 `Sparse` out-of-table component path: ZERO archetype table moves!
        if is_sparse {
            if !self.sparse_components.contains_key(&cid) {
                let col = {
                    let meta = self
                        .components
                        .as_slice()
                        .get(u32_to_usize(cid.0))
                        .ok_or(EcsError::UnknownComponent(cid))?;
                    meta.create_sparse_column()?
                };
                let _ = self.sparse_components.try_insert(cid, col).map_err(|r| EcsError::Alloc(r.why))?;
            }
            let added = {
                let col = self
                    .sparse_components
                    .get_mut(&cid)
                    .ok_or(EcsError::UnknownComponent(cid))?;
                let typed = downcast_sparse_mut::<T>(col.as_mut(), cid)?;
                typed.set_full(entity, value, tick, true)?
            };
            if added {
                self.emit_event(.OnAdd, entity, id)?;
                self.apply_with_rules(entity, id)?;
            }
            self.emit_event(.OnSet, entity, id)?;
            self.evaluate_monitors_for(entity)?;
            self.propagate_template_prop(entity, cid)?;
            return Ok(());
        }

        let already_has = self.table(src_tid)?.has_id(id);
        if already_has {
            self.table_mut(src_tid)?.set_row_tick(cid, src_row, value, tick)?;
            self.emit_event(.OnSet, entity, id)?;
            self.propagate_template_prop(entity, cid)?;
            return Ok(());
        }

        let dst_tid = self.get_or_create_add_edge(src_tid, id)?;
        let (dst_row, moved_in_src) = self.move_entity_tables(src_tid, src_row, dst_tid)?;
        self.table_mut(dst_tid)?.push_component_tick(cid, value, tick)?;

        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(entity.slot())) {
            slot.table_id = dst_tid;
            slot.row = dst_row;
        }
        if let Some(moved) = moved_in_src {
            self.update_moved_row(moved, src_row);
        }

        self.emit_event(.OnAdd, entity, id)?;
        self.emit_event(.OnSet, entity, id)?;
        self.apply_with_rules(entity, id)?;
        self.evaluate_monitors_for(entity)?;
        self.propagate_template_prop(entity, cid)?;
        Ok(())
    }

    /// Flecs 4.2 `CanToggle`: enable component `T` on `entity` with **0 archetype moves**.
    pub fn enable<T: 'static>(&mut self, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let cid = self.component::<T>()?;
        if self.defer.is_deferred() {
            return self.defer.push(.SetEnabled { entity, cid, enabled: true });
        }
        self.set_enabled_by_id_immediate(entity, cid, true)
    }

    /// Flecs 4.2 `CanToggle`: disable component `T` on `entity` with **0 archetype moves** (value
    /// preserved; queries automatically skip disabled rows).
    pub fn disable<T: 'static>(&mut self, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let cid = self.component::<T>()?;
        if self.defer.is_deferred() {
            return self.defer.push(.SetEnabled { entity, cid, enabled: false });
        }
        self.set_enabled_by_id_immediate(entity, cid, false)
    }

    /// Flecs 4.2 `CanToggle`: check whether component `T` is currently enabled on `entity`.
    pub fn is_enabled<T: 'static>(&self, entity: Entity) -> Result<bool, EcsError> {
        let (tid, row) = self.entity_table(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(false);
        };
        if let Some(meta) = self.component_meta(cid) {
            if meta.is_sparse {
                return Ok(self
                    .sparse_components
                    .get(&cid)
                    .is_some_and(|col| col.is_entity_enabled(entity)));
            }
        }
        let table = self.table(tid)?;
        let Some(col_idx) = table.column_index(cid) else {
            return Ok(false);
        };
        Ok(table.columns.as_slice().get(col_idx).is_some_and(|e| e.col.is_row_enabled(row)))
    }

    fn set_enabled_by_id_immediate(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        enabled: bool,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let (tid, row) = self.entity_table(entity)?;
        let (is_sparse, can_toggle) = {
            let meta = self
                .components
                .as_slice()
                .get(u32_to_usize(cid.0))
                .ok_or(EcsError::UnknownComponent(cid))?;
            (meta.is_sparse, meta.can_toggle)
        };
        if !can_toggle {
            return Err(EcsError::ComponentNotToggleable(cid));
        }
        if is_sparse {
            let col = self.sparse_components.get_mut(&cid).ok_or(EcsError::MissingComponent(cid))?;
            col.set_entity_enabled(entity, cid, enabled)?;
        } else {
            let table = self.table_mut(tid)?;
            let col_idx = table.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
            let entry =
                table.columns.as_mut_slice().get_mut(col_idx).ok_or(EcsError::MissingComponent(cid))?;
            entry.col.set_row_enabled(tid, row, cid, enabled)?;
        }
        self.evaluate_monitors_for(entity)?;
        Ok(())
    }

    /// Flecs 4.2 Data-Bearing Pair: attach `(T, target)` with typed value `value` on `entity`
    /// (e.g., `world.set_pair::<Amount>(player, gold, Amount(100))`).
    pub fn set_pair<T: 'static>(
        &mut self,
        entity: Entity,
        target: Entity,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(target)?;
        if self.defer.is_deferred() {
            let payload = box_deferred_pair_set(value)?;
            return self.defer.push(.SetPairData { entity, target, payload });
        }
        self.set_pair_immediate(entity, target, value)
    }

    pub(crate) fn set_pair_immediate<T: 'static>(
        &mut self,
        entity: Entity,
        target: Entity,
        value: T,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(target)?;
        if target == self.builtins.wildcard || target == self.builtins.any {
            return Err(EcsError::InvalidWildcardUse);
        }
        let cid = self.component::<T>()?;
        let rel_ent = self.pair_relation_entity_for_comp(cid)?;
        let tick = self.tick;
        let key = (cid, target);
        if !self.pair_data.contains_key(&key) {
            let col = {
                let meta = self
                    .components
                    .as_slice()
                    .get(u32_to_usize(cid.0))
                    .ok_or(EcsError::UnknownComponent(cid))?;
                meta.create_sparse_column()?
            };
            let _ = self.pair_data.try_insert(key, col).map_err(|r| EcsError::Alloc(r.why))?;
        }
        let added = {
            let col = self.pair_data.get_mut(&key).ok_or(EcsError::UnknownComponent(cid))?;
            let typed = downcast_sparse_mut::<T>(col.as_mut(), cid)?;
            typed.set_full(entity, value, tick, true)?
        };
        // Also attach sparse `(rel_ent, target)` pair so relational queries see `(Amount, Gold)`.
        let _ = self.insert_sparse_pair(entity, rel_ent, target)?;
        if added {
            self.emit_event(.OnAdd, entity, Id::Pair(rel_ent, target))?;
        }
        self.emit_event(.OnSet, entity, Id::Pair(rel_ent, target))?;
        self.evaluate_monitors_for(entity)?;
        Ok(())
    }

    /// Borrow data-bearing pair `(T, target)` value on `entity`.
    pub fn get_pair<T: 'static>(
        &self,
        entity: Entity,
        target: Entity,
    ) -> Result<Option<&T>, EcsError> {
        let _ = self.live_slot(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(None);
        };
        let Some(col) = self.pair_data.get(&(cid, target)) else {
            return Ok(None);
        };
        let typed = downcast_sparse::<T>(col.as_ref(), cid)?;
        Ok(typed.get(entity))
    }

    /// Mutably borrow data-bearing pair `(T, target)` value on `entity`.
    pub fn get_pair_mut<T: 'static>(
        &mut self,
        entity: Entity,
        target: Entity,
    ) -> Result<Option<&mut T>, EcsError> {
        let _ = self.live_slot(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(None);
        };
        let Some(col) = self.pair_data.get_mut(&(cid, target)) else {
            return Ok(None);
        };
        let typed = downcast_sparse_mut::<T>(col.as_mut(), cid)?;
        Ok(typed.get_mut(entity))
    }

    /// Check whether `entity` has data-bearing pair `(T, target)`.
    pub fn has_pair_data<T: 'static>(
        &self,
        entity: Entity,
        target: Entity,
    ) -> Result<bool, EcsError> {
        let _ = self.live_slot(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(false);
        };
        Ok(self.pair_data.get(&(cid, target)).is_some_and(|col| col.contains(entity)))
    }

    /// Remove data-bearing pair `(T, target)` from `entity`.
    pub fn remove_pair_data<T: 'static>(
        &mut self,
        entity: Entity,
        target: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(false);
        };
        let removed = self
            .pair_data
            .get_mut(&(cid, target))
            .is_some_and(|col| col.remove_entity(entity));
        if removed {
            if let Some(&rel_ent) = self.pair_rel_by_comp.get(&cid) {
                let _ = self.remove_sparse_pair(entity, rel_ent, target);
                self.emit_event(.OnRemove, entity, Id::Pair(rel_ent, target))?;
            }
            self.evaluate_monitors_for(entity)?;
        }
        Ok(removed)
    }

    fn pair_relation_entity_for_comp(&mut self, cid: ComponentId) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        if let Some(&rel) = self.pair_rel_by_comp.get(&cid) {
            if self.is_alive(rel) {
                return Ok(rel);
            }
        }
        let ent = self.spawn()?;
        self.add_tag_immediate(ent, self.builtins.dont_fragment)?;
        let _ = self.pair_rel_by_comp.try_insert(cid, ent).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(ent)
    }

    pub fn changed_since<T: 'static>(
        &self,
        entity: Entity,
        since_tick: u64,
    ) -> Result<bool, EcsError> {
        let (tid, row) = self.entity_table(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(false);
        };
        if let Some(meta) = self.component_meta(cid) {
            if meta.is_sparse {
                return Ok(self
                    .sparse_components
                    .get(&cid)
                    .is_some_and(|col| col.entity_changed_tick(entity) > since_tick));
            }
        }
        let table = self.table(tid)?;
        Ok(table.row_changed_tick(cid, row) > since_tick)
    }

    pub fn each_changed<T: 'static>(
        &self,
        since_tick: u64,
        mut f: impl FnMut(Entity, &T),
    ) -> Result<(), EcsError> {
        let Some(cid) = self.component_id::<T>() else {
            return Ok(());
        };
        let id = Id::Component(cid);
        let prefab_tag = Id::Tag(self.builtins.prefab);
        for table in self.tables.as_slice() {
            if table.is_empty()
                || table.has_id(prefab_tag)
                || !table.has_id(id)
                || table.column_max_tick(cid) <= since_tick
            {
                continue;
            }
            let entities = table.entities();
            let (vals, ticks) = table.column_with_ticks::<T>(cid)?;
            for (idx, (&ent, val)) in entities.iter().zip(vals.iter()).enumerate() {
                if ticks.get(idx).copied().unwrap_or(0) > since_tick
                    && table.row_is_enabled_for_all(&[cid], idx)
                {
                    f(ent, val);
                }
            }
        }
        Ok(())
    }

    /// Borrow component `T` directly from `entity` (works for both dense and `Sparse` components).
    pub fn get<T: 'static>(&self, entity: Entity) -> Result<Option<&T>, EcsError> {
        let (tid, row) = self.entity_table(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(None);
        };
        if let Some(meta) = self.component_meta(cid) {
            if meta.is_sparse {
                let Some(col) = self.sparse_components.get(&cid) else {
                    return Ok(None);
                };
                let typed = downcast_sparse::<T>(col.as_ref(), cid)?;
                return Ok(typed.get(entity));
            }
        }
        let table = self.table(tid)?;
        if !table.has_id(Id::Component(cid)) {
            return Ok(None);
        }
        Ok(Some(table.get_row::<T>(cid, row)?))
    }

    /// Mutably borrow component `T` directly from `entity` and stamp its change tick.
    pub fn get_mut<T: 'static>(&mut self, entity: Entity) -> Result<Option<&mut T>, EcsError> {
        let (tid, row) = self.entity_table(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(None);
        };
        if let Some(meta) = self.component_meta(cid) {
            if meta.is_sparse {
                let Some(col) = self.sparse_components.get_mut(&cid) else {
                    return Ok(None);
                };
                let typed = downcast_sparse_mut::<T>(col.as_mut(), cid)?;
                return Ok(typed.get_mut(entity));
            }
        }
        let tick = self.tick;
        let table = self.table_mut(tid)?;
        if !table.has_id(Id::Component(cid)) {
            return Ok(None);
        }
        table.mark_row_changed(cid, row, tick);
        Ok(Some(table.get_row_mut::<T>(cid, row)?))
    }

    /// Borrow component `T` from `entity`, walking its `(IsA, prefab)` inheritance chain
    /// iteratively (nearest ancestor wins; respects `OnInstantiate::DontInherit`!).
    pub fn get_inherited<T: 'static>(&self, entity: Entity) -> Result<Option<&T>, EcsError>
    using alloc: Alloc<'_> {
        let _ = self.live_slot(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(None);
        };
        // Direct value on `entity` always wins regardless of `OnInstantiate`.
        if let Some(direct) = self.get::<T>(entity)? {
            return Ok(Some(direct));
        }
        // Respect Flecs 4.2 `OnInstantiate::DontInherit`: never inherit from prefab ancestors!
        if self
            .component_meta(cid)
            .is_some_and(|m| m.on_instantiate == OnInstantiate::DontInherit)
        {
            return Ok(None);
        }

        let step_cap = self.slots.len().saturating_add(1);
        let mut queue = guard(CapVec::<Entity>::new(), alloc);
        let mut visited = guard(CapFlatSet::<Entity>::new(), alloc);
        queue.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = visited.0.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?;

        let mut head = 0usize;
        let mut steps = 0usize;
        while let Some(&cur) = queue.0.as_slice().get(head) {
            head += 1;
            steps += 1;
            if steps > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            if cur != entity {
                if let Some(val) = self.get::<T>(cur)? {
                    return Ok(Some(val));
                }
            }
            let Ok(slot) = self.live_slot(cur) else { continue };
            let table = self.table(slot.table_id)?;
            for &id in table.archetype() {
                if let Id::Pair(rel, target) = id {
                    if rel == self.builtins.is_a && !visited.0.contains(&target) {
                        let _ = visited.0.try_insert(target).map_err(|r| EcsError::Alloc(r.why))?;
                        queue.0.try_push(target).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }
        Ok(None)
    }

    /// Check whether `entity` directly owns component `T` (dense or `Sparse`).
    pub fn has<T: 'static>(&self, entity: Entity) -> Result<bool, EcsError> {
        let (tid, _) = self.entity_table(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(false);
        };
        if self.component_meta(cid).is_some_and(|m| m.is_sparse) {
            return Ok(self
                .sparse_components
                .get(&cid)
                .is_some_and(|col| col.contains(entity)));
        }
        Ok(self.table(tid)?.has_id(Id::Component(cid)))
    }

    pub fn remove<T: 'static>(&mut self, entity: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let Some(cid) = self.component_id::<T>() else {
            return Ok(false);
        };
        self.remove_by_id(entity, cid)
    }

    pub fn remove_by_id(&mut self, entity: Entity, cid: ComponentId) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            self.defer.push(.RemoveComponent { entity, cid })?;
            return Ok(true);
        }
        self.remove_by_id_immediate(entity, cid)
    }

    fn remove_by_id_immediate(
        &mut self,
        entity: Entity,
        cid: ComponentId,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.component_meta(cid).is_some_and(|m| m.is_sparse) {
            let removed = self
                .sparse_components
                .get_mut(&cid)
                .is_some_and(|col| col.remove_entity(entity));
            if removed {
                self.emit_event(.OnRemove, entity, Id::Component(cid))?;
                self.evaluate_monitors_for(entity)?;
            }
            return Ok(removed);
        }
        let removed = self.remove_id_internal(entity, Id::Component(cid))?;
        if removed {
            self.evaluate_monitors_for(entity)?;
        }
        Ok(removed)
    }

    // -------------------------------------------------------------------------
    // Tags, Relations & Remaining Flecs 4.2 Traits (`OneOf`, `Union`, `With`, `OnDeleteTarget`)
    // -------------------------------------------------------------------------

    /// Configure Flecs 4.2 `OneOf` on `rel`: every target of `(rel, target)` must be a child of
    /// `scope` (via `ChildOf` or `Parent`). Pass `scope = rel` for the default `(OneOf)` shorthand.
    pub fn set_one_of(&mut self, rel: Entity, scope: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(rel)?;
        let _ = self.live_slot(scope)?;
        self.add_tag_immediate(rel, self.builtins.one_of)?;
        let _ = self.one_of_scope.try_insert(rel, scope).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(())
    }

    /// Mark `rel` as a Flecs 4.2 `Union` relation (mutually exclusive + non-fragmenting!).
    pub fn mark_union(&mut self, rel: Entity) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let _ = self.live_slot(rel)?;
        self.add_tag_immediate(rel, self.builtins.union_rel)?;
        self.add_tag_immediate(rel, self.builtins.exclusive)?;
        self.add_tag_immediate(rel, self.builtins.dont_fragment)?;
        Ok(())
    }

    /// Register a Flecs 4.2 `With` rule: whenever `trigger` is attached to an entity, `required`
    /// (a tag or pair) is automatically attached as well.
    pub fn add_with_trait(&mut self, trigger: Id, required: Id) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        if let Some(list) = self.with_rules.get_mut(&trigger) {
            if !list.as_slice().contains(&required) {
                list.try_push(required).map_err(|r| EcsError::Alloc(r.why))?;
            }
            return Ok(());
        }
        let mut list = guard(CapVec::<Id>::new(), alloc);
        list.0.try_push(required).map_err(|r| EcsError::Alloc(r.why))?;
        insert_linear_val(&mut self.with_rules, trigger, dismiss(list))?;
        Ok(())
    }

    /// Configure Flecs 4.2 `OnDeleteTarget` policy (`Remove`, `Delete`, or `Panic`) for `rel`.
    pub fn set_on_delete_target(
        &mut self,
        rel: Entity,
        policy: OnDeletePolicy,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(rel)?;
        let _ = self
            .on_delete_target_policy
            .try_insert(rel, policy)
            .map_err(|r| EcsError::Alloc(r.why))?;
        let policy_ent = match policy {
            .Remove => self.builtins.remove_policy,
            .Delete => self.builtins.delete_policy,
            .Panic => self.builtins.panic_policy,
        };
        if !policy_ent.is_null() && !self.builtins.on_delete_target.is_null() {
            self.add_pair_immediate(rel, self.builtins.on_delete_target, policy_ent)?;
        }
        Ok(())
    }

    /// Inspect the active `OnDeleteTarget` policy for `rel`.
    #[inline]
    pub fn on_delete_target_of(&self, rel: Entity) -> OnDeletePolicy {
        if let Some(&policy) = self.on_delete_target_policy.get(&rel) {
            return policy;
        }
        if self.entity_has_tag_raw(rel, self.builtins.on_delete_cascade) {
            .Delete
        } else {
            .Remove
        }
    }

    #[inline]
    fn relation_deletes_holders(&self, rel: Entity) -> bool {
        self.on_delete_target_of(rel) == OnDeletePolicy::Delete
    }

    fn apply_with_rules(&mut self, entity: Entity, trigger: Id) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let Some(initial) = self.with_rules.get(&trigger) else {
            return Ok(());
        };
        let mut queue = guard(CapVec::<Id>::new(), alloc);
        let mut visited = guard(CapFlatSet::<Id>::new(), alloc);
        let _ = visited.0.try_insert(trigger).map_err(|r| EcsError::Alloc(r.why))?;
        for &req in initial.as_slice() {
            if !visited.0.contains(&req) {
                let _ = visited.0.try_insert(req).map_err(|r| EcsError::Alloc(r.why))?;
                queue.0.try_push(req).map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        let mut head = 0usize;
        while let Some(&req) = queue.0.as_slice().get(head) {
            head += 1;
            if head > 64 {
                return Err(EcsError::TraversalBoundExceeded { limit: 64 });
            }
            match req {
                Id::Tag(tag) => {
                    if self.is_alive(tag) && !self.has_tag(entity, tag)? {
                        self.add_tag_immediate(entity, tag)?;
                    }
                }
                Id::Pair(rel, tgt) => {
                    if self.is_alive(rel) && self.is_alive(tgt) && !self.has_pair(entity, rel, tgt)? {
                        self.add_pair_immediate(entity, rel, tgt)?;
                    }
                }
                Id::Component(_) => {}
            }
            if let Some(more) = self.with_rules.get(&req) {
                for &next in more.as_slice() {
                    if !visited.0.contains(&next) {
                        let _ = visited.0.try_insert(next).map_err(|r| EcsError::Alloc(r.why))?;
                        queue.0.try_push(next).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }
        Ok(())
    }

    pub fn add_tag(&mut self, entity: Entity, tag: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(tag)?;
        if self.defer.is_deferred() {
            return self.defer.push(.AddTag { entity, tag });
        }
        self.add_tag_immediate(entity, tag)
    }

    fn add_tag_immediate(&mut self, entity: Entity, tag: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(tag)?;
        if tag == self.builtins.wildcard || tag == self.builtins.any {
            return Err(EcsError::InvalidWildcardUse);
        }
        if tag != self.builtins.dont_fragment
            && self.entity_has_tag_raw(tag, self.builtins.dont_fragment)
        {
            let inserted = if let Some(set) = self.sparse_tags.get_mut(&tag) {
                set.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?
            } else {
                let mut set = guard(CapFlatSet::<Entity>::new(), alloc);
                let ok = set.0.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?;
                insert_linear_val(&mut self.sparse_tags, tag, dismiss(set))?;
                ok
            };
            if inserted {
                self.emit_event(.OnAdd, entity, Id::Tag(tag))?;
                self.apply_with_rules(entity, Id::Tag(tag))?;
                self.evaluate_monitors_for(entity)?;
            }
            return Ok(());
        }
        if self.add_id_no_data(entity, Id::Tag(tag))? {
            self.apply_with_rules(entity, Id::Tag(tag))?;
            self.evaluate_monitors_for(entity)?;
        }
        Ok(())
    }

    pub fn remove_tag(&mut self, entity: Entity, tag: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            self.defer.push(.RemoveTag { entity, tag })?;
            return Ok(true);
        }
        self.remove_tag_immediate(entity, tag)
    }

    fn remove_tag_immediate(&mut self, entity: Entity, tag: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if tag != self.builtins.dont_fragment
            && self.entity_has_tag_raw(tag, self.builtins.dont_fragment)
        {
            let removed = self.sparse_tags.get_mut(&tag).is_some_and(|set| set.remove(&entity));
            if removed {
                self.emit_event(.OnRemove, entity, Id::Tag(tag))?;
                self.evaluate_monitors_for(entity)?;
            }
            return Ok(removed);
        }
        let removed = self.remove_id_internal(entity, Id::Tag(tag))?;
        if removed {
            self.evaluate_monitors_for(entity)?;
        }
        Ok(removed)
    }

    pub fn has_tag(&self, entity: Entity, tag: Entity) -> Result<bool, EcsError> {
        let (tid, _) = self.entity_table(entity)?;
        if self.table(tid)?.has_id(Id::Tag(tag)) {
            return Ok(true);
        }
        Ok(self.sparse_tags.get(&tag).is_some_and(|set| set.contains(&entity)))
    }

    #[inline]
    fn entity_has_tag_raw(&self, entity: Entity, tag: Entity) -> bool {
        if tag == Entity::NULL {
            return false;
        }
        if self
            .live_slot(entity)
            .ok()
            .and_then(|slot| self.table(slot.table_id).ok())
            .is_some_and(|tbl| tbl.has_id(Id::Tag(tag)))
        {
            return true;
        }
        self.sparse_tags.get(&tag).is_some_and(|set| set.contains(&entity))
    }

    pub fn add_pair(&mut self, entity: Entity, rel: Entity, target: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(rel)?;
        let _ = self.live_slot(target)?;
        if self.defer.is_deferred() {
            return self.defer.push(.AddPair { entity, rel, target });
        }
        self.add_pair_immediate(entity, rel, target)
    }

    fn add_pair_immediate(
        &mut self,
        entity: Entity,
        rel: Entity,
        target: Entity,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(rel)?;
        let _ = self.live_slot(target)?;
        if rel == self.builtins.wildcard
            || target == self.builtins.wildcard
            || rel == self.builtins.any
            || target == self.builtins.any
        {
            return Err(EcsError::InvalidWildcardUse);
        }

        // Flecs 4.2 `OneOf` target-parent enforcement.
        if self.entity_has_tag_raw(rel, self.builtins.one_of) {
            let expected_parent = self.one_of_scope.get(&rel).copied().unwrap_or(rel);
            let is_child_of = self.has_pair(target, self.builtins.child_of, expected_parent)?;
            let is_parent_comp = self.parent_component_of(target)? == Some(expected_parent);
            if !is_child_of && !is_parent_comp {
                return Err(EcsError::OneOfViolation {
                    entity,
                    relation: rel,
                    target,
                    expected_parent,
                });
            }
        }

        // Cycle rejection for `ChildOf`, `IsA`, `Acyclic`, and `Traversable`.
        let is_acyclic = rel == self.builtins.child_of
            || rel == self.builtins.is_a
            || self.entity_has_tag_raw(rel, self.builtins.acyclic)
            || self.entity_has_tag_raw(rel, self.builtins.traversable);
        if is_acyclic && (entity == target || self.can_reach_via_relation(target, rel, entity)?) {
            return Err(EcsError::HierarchyCycle { entity, relation: rel, target });
        }

        let is_union = self.entity_has_tag_raw(rel, self.builtins.union_rel);
        let is_exclusive = is_union || self.entity_has_tag_raw(rel, self.builtins.exclusive);
        let is_symmetric = self.entity_has_tag_raw(rel, self.builtins.symmetric);
        let is_sparse = is_union || self.entity_has_tag_raw(rel, self.builtins.dont_fragment);

        if is_sparse {
            if is_exclusive {
                let mut replaced = guard(CapVec::<Entity>::new(), alloc);
                if let Some(cur) = self.sparse_pairs.get(&(entity, rel)) {
                    if cur.as_slice() == [target] {
                        return Ok(());
                    }
                    for &old_t in cur.as_slice() {
                        replaced.0.try_push(old_t).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
                for &old_t in replaced.0.as_slice() {
                    let _ = self.remove_pair_immediate(entity, rel, old_t)?;
                }
            }
            if self.insert_sparse_pair(entity, rel, target)? {
                self.index_pair_added(entity, rel, target)?;
                self.emit_event(.OnAdd, entity, Id::Pair(rel, target))?;
                self.apply_with_rules(entity, Id::Pair(rel, target))?;
                self.evaluate_monitors_for(entity)?;
            }
            if is_symmetric && entity != target && self.insert_sparse_pair(target, rel, entity)? {
                self.index_pair_added(target, rel, entity)?;
                self.emit_event(.OnAdd, target, Id::Pair(rel, entity))?;
                self.evaluate_monitors_for(target)?;
            }
            return Ok(());
        }

        if is_exclusive {
            let mut old_targets = guard(CapVec::<Entity>::new(), alloc);
            let (tid, _) = self.entity_table(entity)?;
            let table = self.table(tid)?;
            for &id in table.archetype() {
                if let Id::Pair(r, existing_t) = id {
                    if r == rel {
                        if existing_t == target {
                            return Ok(());
                        }
                        old_targets.0.try_push(existing_t).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
            for &old_t in old_targets.0.as_slice() {
                let _ = self.remove_pair_immediate(entity, rel, old_t)?;
            }
        }

        if self.add_id_no_data(entity, Id::Pair(rel, target))? {
            if rel == self.builtins.child_of || rel == self.builtins.is_a {
                self.structure_epoch = self.structure_epoch.saturating_add(1);
            }
            self.apply_with_rules(entity, Id::Pair(rel, target))?;
            self.evaluate_monitors_for(entity)?;
        }

        if is_symmetric && entity != target {
            if self.add_id_no_data(target, Id::Pair(rel, entity))? {
                self.evaluate_monitors_for(target)?;
            }
        }

        Ok(())
    }

    fn insert_sparse_pair(
        &mut self,
        entity: Entity,
        rel: Entity,
        target: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        if let Some(list) = self.sparse_pairs.get_mut(&(entity, rel)) {
            if list.as_slice().contains(&target) {
                return Ok(false);
            }
            list.try_push(target).map_err(|r| EcsError::Alloc(r.why))?;
            return Ok(true);
        }
        let mut list = guard(CapVec::<Entity>::new(), alloc);
        list.0.try_push(target).map_err(|r| EcsError::Alloc(r.why))?;
        insert_linear_val(&mut self.sparse_pairs, (entity, rel), dismiss(list))?;
        Ok(true)
    }

    fn remove_sparse_pair(&mut self, entity: Entity, rel: Entity, target: Entity) -> bool {
        if let Some(list) = self.sparse_pairs.get_mut(&(entity, rel)) {
            if let Some(pos) = list.as_slice().iter().position(|&t| t == target) {
                let _ = list.remove_swap(pos);
                return true;
            }
        }
        false
    }

    pub fn remove_pair(
        &mut self,
        entity: Entity,
        rel: Entity,
        target: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            self.defer.push(.RemovePair { entity, rel, target })?;
            return Ok(true);
        }
        self.remove_pair_immediate(entity, rel, target)
    }

    fn remove_pair_immediate(
        &mut self,
        entity: Entity,
        rel: Entity,
        target: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let is_sparse = self.entity_has_tag_raw(rel, self.builtins.dont_fragment)
            || self.entity_has_tag_raw(rel, self.builtins.union_rel);
        if is_sparse {
            let removed = self.remove_sparse_pair(entity, rel, target);
            if removed {
                self.index_pair_removed(entity, rel, target);
                self.emit_event(.OnRemove, entity, Id::Pair(rel, target))?;
                self.evaluate_monitors_for(entity)?;
            }
            if self.entity_has_tag_raw(rel, self.builtins.symmetric)
                && entity != target
                && self.is_alive(target)
                && self.remove_sparse_pair(target, rel, entity)
            {
                self.index_pair_removed(target, rel, entity);
                self.emit_event(.OnRemove, target, Id::Pair(rel, entity))?;
                self.evaluate_monitors_for(target)?;
            }
            return Ok(removed);
        }
        let removed = self.remove_id_internal(entity, Id::Pair(rel, target))?;
        if removed {
            if rel == self.builtins.child_of || rel == self.builtins.is_a {
                self.structure_epoch = self.structure_epoch.saturating_add(1);
            }
            self.evaluate_monitors_for(entity)?;
        }
        if self.entity_has_tag_raw(rel, self.builtins.symmetric)
            && entity != target
            && self.is_alive(target)
        {
            if self.remove_id_internal(target, Id::Pair(rel, entity))? {
                self.evaluate_monitors_for(target)?;
            }
        }
        Ok(removed)
    }

    pub fn has_pair(&self, entity: Entity, rel: Entity, target: Entity) -> Result<bool, EcsError> {
        let (tid, _) = self.entity_table(entity)?;
        if self.table(tid)?.has_id(Id::Pair(rel, target)) {
            return Ok(true);
        }
        Ok(self
            .sparse_pairs
            .get(&(entity, rel))
            .is_some_and(|list| list.as_slice().contains(&target)))
    }

    pub fn has_transitive(
        &self,
        entity: Entity,
        rel: Entity,
        target: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(rel)?;
        let _ = self.live_slot(target)?;
        if self.has_pair(entity, rel, target)? {
            return Ok(true);
        }
        if !self.entity_has_tag_raw(rel, self.builtins.transitive) {
            return Ok(false);
        }
        self.can_reach_via_relation(entity, rel, target)
    }

    fn can_reach_via_relation(
        &self,
        start: Entity,
        rel: Entity,
        goal: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let step_cap = self.slots.len().saturating_add(1);
        let mut queue = guard(CapVec::<Entity>::new(), alloc);
        let mut visited = guard(CapFlatSet::<Entity>::new(), alloc);
        queue.0.try_push(start).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = visited.0.try_insert(start).map_err(|r| EcsError::Alloc(r.why))?;

        let mut head = 0usize;
        let mut steps = 0usize;
        while let Some(&cur) = queue.0.as_slice().get(head) {
            head += 1;
            steps += 1;
            if steps > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            let Ok(slot) = self.live_slot(cur) else { continue };
            let table = self.table(slot.table_id)?;
            for &id in table.archetype() {
                if let Id::Pair(r, next) = id {
                    if r == rel {
                        if next == goal {
                            return Ok(true);
                        }
                        if !visited.0.contains(&next) {
                            let _ = visited.0.try_insert(next).map_err(|r| EcsError::Alloc(r.why))?;
                            queue.0.try_push(next).map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                }
            }
            if let Some(sparse) = self.sparse_pairs.get(&(cur, rel)) {
                for &next in sparse.as_slice() {
                    if next == goal {
                        return Ok(true);
                    }
                    if !visited.0.contains(&next) {
                        let _ = visited.0.try_insert(next).map_err(|r| EcsError::Alloc(r.why))?;
                        queue.0.try_push(next).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
            }
        }
        Ok(false)
    }

    pub fn targets_of(&self, entity: Entity, rel: Entity) -> Result<CapVec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let (tid, _) = self.entity_table(entity)?;
        let table = self.table(tid)?;
        let mut out = guard(CapVec::<Entity>::new(), alloc);
        for &id in table.archetype() {
            if let Id::Pair(r, t) = id {
                if r == rel {
                    out.0.try_push(t).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        if let Some(sparse) = self.sparse_pairs.get(&(entity, rel)) {
            for &t in sparse.as_slice() {
                if !out.0.as_slice().contains(&t) {
                    out.0.try_push(t).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        Ok(dismiss(out))
    }

    pub fn set_child_order(&mut self, parent: Entity, ordered: &[Entity]) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(parent)?;
        self.add_tag(parent, self.builtins.ordered_children)?;
        let mut next = guard(CapVec::<Entity>::try_with_capacity(ordered.len())?, alloc);
        for &ch in ordered {
            if self.is_alive(ch)
                && self.parent_of(ch)? == Some(parent)
                && !next.0.as_slice().contains(&ch)
            {
                next.0.try_push(ch).map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        if let Some(existing) = self.children_index.get(&parent) {
            for &ch in existing.as_slice() {
                if !next.0.as_slice().contains(&ch) {
                    next.0.try_push(ch).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        if let Some(old) = self.children_index.remove(&parent) {
            old.free();
        }
        insert_linear_val(&mut self.children_index, parent, dismiss(next))?;
        Ok(())
    }

    pub fn mark_tag_dont_fragment<T: 'static>(&mut self) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        let tag = self.tag_entity::<T>()?;
        self.add_tag(tag, self.builtins.dont_fragment)?;
        Ok(tag)
    }

    pub fn traverse_up<R: Relation>(&mut self, entity: Entity) -> Result<CapVec<Entity>, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let rel = self.relation_entity::<R>()?;
        let step_cap = self.slots.len().saturating_add(1);
        let mut out = guard(CapVec::<Entity>::new(), alloc);
        let mut visited = guard(CapFlatSet::<Entity>::new(), alloc);
        let mut queue = guard(CapVec::<Entity>::new(), alloc);
        let _ = visited.0.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?;
        queue.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
        let mut head = 0usize;
        let mut steps = 0usize;
        while let Some(&cur) = queue.0.as_slice().get(head) {
            head += 1;
            steps += 1;
            if steps > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            let targets = guard(self.targets_of(cur, rel)?, alloc);
            for &t in targets.0.as_slice() {
                if !visited.0.contains(&t) {
                    let _ = visited.0.try_insert(t).map_err(|r| EcsError::Alloc(r.why))?;
                    out.0.try_push(t).map_err(|r| EcsError::Alloc(r.why))?;
                    queue.0.try_push(t).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        Ok(dismiss(out))
    }

    /// Return the parent of `child` (checks `(ChildOf, parent)` first, then Flecs 4.2 `Parent`).
    pub fn parent_of(&self, child: Entity) -> Result<Option<Entity>, EcsError> {
        let (tid, _) = self.entity_table(child)?;
        let table = self.table(tid)?;
        for &id in table.archetype() {
            if let Id::Pair(r, parent) = id {
                if r == self.builtins.child_of {
                    return Ok(Some(parent));
                }
            }
        }
        self.parent_component_of(child)
    }

    #[inline]
    pub fn children_slice(&self, parent: Entity) -> &[Entity] {
        self.children_index.get(&parent).map_or(&[], CapVec::as_slice)
    }

    #[inline]
    pub fn isa_dependents_slice(&self, prefab: Entity) -> &[Entity] {
        self.isa_dependents.get(&prefab).map_or(&[], CapVec::as_slice)
    }

    pub fn children_of(&self, parent: Entity) -> Result<CapVec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let _ = self.live_slot(parent)?;
        let slice = self.children_slice(parent);
        let p_slice = self.parent_children_slice(parent);
        let mut out =
            guard(CapVec::<Entity>::try_with_capacity(slice.len().saturating_add(p_slice.len()))?, alloc);
        for &child in slice {
            out.0.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
        }
        for &child in p_slice {
            if !out.0.as_slice().contains(&child) {
                out.0.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        out.0.as_mut_slice().sort_unstable();
        Ok(dismiss(out))
    }

    // -------------------------------------------------------------------------
    // Singletons, Typed Tags, Relations & Prefabs
    // -------------------------------------------------------------------------

    pub fn set_singleton<T: 'static>(&mut self, value: T) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        let ent = self.tag_entity::<T>()?;
        self.set(ent, value)?;
        Ok(ent)
    }

    #[inline]
    pub fn singleton<T: 'static>(&self) -> Result<Option<&T>, EcsError> {
        let ent = match self.tag_entity_id::<T>() {
            Some(e) => e,
            None => match self.entity_by_name(short_type_name::<T>()) {
                Some(e) => e,
                None => return Ok(None),
            },
        };
        self.get::<T>(ent)
    }

    #[inline]
    pub fn singleton_mut<T: 'static>(&mut self) -> Result<Option<&mut T>, EcsError> {
        let ent = match self.tag_entity_id::<T>() {
            Some(e) => e,
            None => match self.entity_by_name(short_type_name::<T>()) {
                Some(e) => e,
                None => return Ok(None),
            },
        };
        self.get_mut::<T>(ent)
    }

    #[inline]
    pub fn tag_entity_id<T: 'static>(&self) -> Option<Entity> {
        let ent = self.tag_by_type.get(&TypeId::of::<T>()).copied()?;
        if self.is_alive(ent) { Some(ent) } else { None }
    }

    pub fn tag_entity<T: 'static>(&mut self) -> Result<Entity, EcsError> using alloc: Alloc<'_> {
        let tid = TypeId::of::<T>();
        if let Some(&existing) = self.tag_by_type.get(&tid) {
            if self.is_alive(existing) {
                return Ok(existing);
            }
        }
        if let Some(named) = self.entity_by_name(short_type_name::<T>()) {
            let _ = self.tag_by_type.try_insert(tid, named).map_err(|r| EcsError::Alloc(r.why))?;
            return Ok(named);
        }
        let ent = self.spawn_typed_entity(short_type_name::<T>(), core::any::type_name::<T>())?;
        let _ = self.tag_by_type.try_insert(tid, ent).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(ent)
    }

    pub fn add_tag_typed<T: 'static>(&mut self, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let tag = self.tag_entity::<T>()?;
        self.add_tag(entity, tag)
    }

    pub fn has_tag_typed<T: 'static>(&self, entity: Entity) -> Result<bool, EcsError> {
        let _ = self.live_slot(entity)?;
        let Some(tag) = self.tag_entity_id::<T>() else {
            return Ok(false);
        };
        self.has_tag(entity, tag)
    }

    pub fn remove_tag_typed<T: 'static>(&mut self, entity: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let Some(tag) = self.tag_entity_id::<T>() else {
            return Ok(false);
        };
        self.remove_tag(entity, tag)
    }

    #[inline]
    pub fn relation_entity_id<R: Relation>(&self) -> Option<Entity> {
        let tid = TypeId::of::<R>();
        if tid == TypeId::of::<ChildOf>() {
            return Some(self.builtins.child_of);
        }
        if tid == TypeId::of::<IsA>() {
            return Some(self.builtins.is_a);
        }
        let ent = self.relation_by_type.get(&tid).copied()?;
        if self.is_alive(ent) { Some(ent) } else { None }
    }

    pub fn relation_entity<R: Relation>(&mut self) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        let tid = TypeId::of::<R>();
        if tid == TypeId::of::<ChildOf>() {
            return Ok(self.builtins.child_of);
        }
        if tid == TypeId::of::<IsA>() {
            return Ok(self.builtins.is_a);
        }
        if let Some(&existing) = self.relation_by_type.get(&tid) {
            if self.is_alive(existing) {
                return Ok(existing);
            }
        }
        let rel = self.spawn_typed_entity(short_type_name::<R>(), core::any::type_name::<R>())?;
        if R::EXCLUSIVE {
            self.add_tag_immediate(rel, self.builtins.exclusive)?;
        }
        if R::SYMMETRIC {
            self.add_tag_immediate(rel, self.builtins.symmetric)?;
        }
        if R::TRANSITIVE {
            self.add_tag_immediate(rel, self.builtins.transitive)?;
        }
        if R::ON_DELETE_CASCADE {
            self.add_tag_immediate(rel, self.builtins.on_delete_cascade)?;
            self.set_on_delete_target(rel, .Delete)?;
        } else if R::ON_DELETE_TARGET != OnDeletePolicy::Remove {
            self.set_on_delete_target(rel, R::ON_DELETE_TARGET)?;
        }
        if R::DONT_FRAGMENT {
            self.add_tag_immediate(rel, self.builtins.dont_fragment)?;
        }
        if R::TRAVERSABLE {
            self.add_tag_immediate(rel, self.builtins.traversable)?;
            self.add_tag_immediate(rel, self.builtins.acyclic)?;
        } else if R::ACYCLIC {
            self.add_tag_immediate(rel, self.builtins.acyclic)?;
        }
        if R::ONE_OF {
            self.set_one_of(rel, rel)?;
        }
        if R::UNION {
            self.mark_union(rel)?;
        }
        let _ = self.relation_by_type.try_insert(tid, rel).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(rel)
    }

    pub fn relate<R: Relation>(&mut self, entity: Entity, target: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(target)?;
        let rel = self.relation_entity::<R>()?;
        self.add_pair(entity, rel, target)
    }

    pub fn unrelate<R: Relation>(
        &mut self,
        entity: Entity,
        target: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let Some(rel) = self.relation_entity_id::<R>() else {
            return Ok(false);
        };
        self.remove_pair(entity, rel, target)
    }

    pub fn has_relation<R: Relation>(
        &self,
        entity: Entity,
        target: Entity,
    ) -> Result<bool, EcsError> {
        let _ = self.live_slot(entity)?;
        let Some(rel) = self.relation_entity_id::<R>() else {
            return Ok(false);
        };
        self.has_pair(entity, rel, target)
    }

    pub fn has_transitive_relation<R: Relation>(
        &self,
        entity: Entity,
        target: Entity,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(target)?;
        let Some(rel) = self.relation_entity_id::<R>() else {
            return Ok(false);
        };
        self.has_transitive(entity, rel, target)
    }

    #[inline]
    pub fn prefab_entity_id<P: Prefab>(&self) -> Option<Entity> {
        let ent = self.prefab_by_type.get(&TypeId::of::<P>()).copied()?;
        if self.is_alive(ent) { Some(ent) } else { None }
    }

    pub fn prefab_entity<P: Prefab>(&mut self) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        let leaf_tid = TypeId::of::<P>();
        if let Some(&existing) = self.prefab_by_type.get(&leaf_tid) {
            if self.is_alive(existing) {
                return Ok(existing);
            }
        }

        let mut chain = guard(CapVec::<PrefabInit>::new(), alloc);
        let mut cur = prefab_init_for::<P>();
        let mut prev_parent: Option<Entity> = None;

        loop {
            if chain.0.len() >= MAX_PREFAB_DEPTH {
                return Err(EcsError::TraversalBoundExceeded { limit: MAX_PREFAB_DEPTH });
            }
            let next_parent_fn = cur.parent;
            chain.0.try_push(cur).map_err(|r| EcsError::Alloc(r.why))?;
            let Some(parent_fn) = next_parent_fn else { break };
            let next = parent_fn();
            if let Some(&cached_parent) = self.prefab_by_type.get(&next.type_id) {
                if self.is_alive(cached_parent) {
                    prev_parent = Some(cached_parent);
                    break;
                }
            }
            cur = next;
        }

        let mut result = Entity::NULL;
        while let Some(step) = chain.0.pop() {
            let ent = self.spawn_typed_entity(step.short_name, step.full_name)?;
            self.add_tag_immediate(ent, self.builtins.prefab)?;
            if let Some(parent_ent) = prev_parent {
                self.add_pair_immediate(ent, self.builtins.is_a, parent_ent)?;
            }
            (step.insert)(self, ent, alloc)?;
            let _ = self
                .prefab_by_type
                .try_insert(step.type_id, ent)
                .map_err(|r| EcsError::Alloc(r.why))?;
            prev_parent = Some(ent);
            result = ent;
        }

        Ok(result)
    }

    // -------------------------------------------------------------------------
    // Typed Queries, Cached Queries, Cascade (`ChildOf` & `Parent`), `group_by`, `order_by`
    // -------------------------------------------------------------------------

    #[inline]
    pub fn query<Q: QueryFetch>(&mut self) -> TypedQuery<'_, 'a, Q> {
        TypedQuery::new(self)
    }

    pub fn each<Q: QueryFetch>(
        &mut self,
        mut f: impl for<'r> FnMut(Q::Item<'r>),
    ) -> Result<(), EcsError> {
        Q::check_conflicts(self)?;
        let Some(fetch_ids) = Q::lookup_ids(self) else {
            return Ok(());
        };
        let ids = fetch_ids.as_slice();
        let prefab_tag = self.builtins.prefab;
        for table in self.tables.as_mut_slice() {
            if table.is_empty() || table.has_id(Id::Tag(prefab_tag)) {
                continue;
            }
            if !table_has_all_components(table, ids) {
                continue;
            }
            Q::for_each_in_table(table, ids, &mut f)?;
        }
        Ok(())
    }

    pub fn each_chunk<Q: QueryFetch>(
        &mut self,
        mut f: impl for<'r> FnMut(Q::Chunk<'r>),
    ) -> Result<(), EcsError> {
        Q::check_conflicts(self)?;
        let Some(fetch_ids) = Q::lookup_ids(self) else {
            return Ok(());
        };
        let ids = fetch_ids.as_slice();
        let prefab_tag = self.builtins.prefab;
        for table in self.tables.as_mut_slice() {
            if table.is_empty() || table.has_id(Id::Tag(prefab_tag)) {
                continue;
            }
            if !table_has_all_components(table, ids) {
                continue;
            }
            Q::for_each_chunk_in_table(table, ids, &mut f)?;
        }
        Ok(())
    }

    pub fn each_with_entity<Q: QueryFetch>(
        &mut self,
        mut f: impl for<'r> FnMut(Entity, Q::Item<'r>),
    ) -> Result<(), EcsError> {
        Q::check_conflicts(self)?;
        let Some(fetch_ids) = Q::lookup_ids(self) else {
            return Ok(());
        };
        let ids = fetch_ids.as_slice();
        let prefab_tag = self.builtins.prefab;
        for table in self.tables.as_mut_slice() {
            if table.is_empty() || table.has_id(Id::Tag(prefab_tag)) {
                continue;
            }
            if !table_has_all_components(table, ids) {
                continue;
            }
            Q::for_each_with_entity_in_table(table, ids, &mut f)?;
        }
        Ok(())
    }

    fn is_dont_fragment_tag(&self, tag: Entity) -> bool {
        self.has_tag(tag, self.builtins.dont_fragment).unwrap_or(false)
    }

    fn is_sparse_rel(&self, rel: Entity) -> bool {
        self.entity_has_tag_raw(rel, self.builtins.dont_fragment)
            || self.entity_has_tag_raw(rel, self.builtins.union_rel)
    }

    #[inline]
    pub(crate) fn is_sparse_comp(&self, cid: ComponentId) -> bool {
        self.component_meta(cid).is_some_and(|m| m.is_sparse)
    }

    #[inline]
    pub(crate) fn has_sparse_comp(&self, entity: Entity, cid: ComponentId) -> bool {
        self.sparse_components
            .get(&cid)
            .is_some_and(|col| col.contains(entity) && col.is_entity_enabled(entity))
    }

    #[inline]
    pub(crate) fn sparse_comp_changed_tick(&self, entity: Entity, cid: ComponentId) -> u64 {
        self.sparse_components.get(&cid).map_or(0, |col| col.entity_changed_tick(entity))
    }

    fn spec_has_row_level_terms(&self, spec: &QuerySpec) -> bool {
        if spec.changed_filter().is_some() {
            return true;
        }
        for &term in spec.terms() {
            match term {
                .With(Id::Tag(t)) | .Without(Id::Tag(t)) => {
                    if self.is_dont_fragment_tag(t) {
                        return true;
                    }
                }
                .With(Id::Component(cid)) | .Without(Id::Component(cid)) => {
                    if self.is_sparse_comp(cid) {
                        return true;
                    }
                }
                .With(Id::Pair(r, _)) | .Without(Id::Pair(r, _)) => {
                    if r == self.builtins.wildcard
                        || r == self.builtins.any
                        || self.is_sparse_rel(r)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn table_matches_non_sparse(&self, table: &Table<'_>, spec: &QuerySpec) -> bool {
        if !spec.includes_prefabs() && table.has_id(Id::Tag(self.builtins.prefab)) {
            return false;
        }
        if let Some((cid, since)) = spec.changed_filter() {
            if !self.is_sparse_comp(cid) && table.column_max_tick(cid) <= since {
                return false;
            }
        }
        let wildcard = self.builtins.wildcard;
        let any = self.builtins.any;
        for &term in spec.terms() {
            match term {
                .With(Id::Tag(t)) | .Without(Id::Tag(t)) if self.is_dont_fragment_tag(t) => {}
                .With(Id::Component(cid)) | .Without(Id::Component(cid))
                    if self.is_sparse_comp(cid) => {}
                .With(Id::Pair(r, _)) | .Without(Id::Pair(r, _))
                    if r == wildcard || r == any || self.is_sparse_rel(r) => {}
                .With(pattern) => {
                    if !table.matches_id_pattern_with_any(pattern, wildcard, any) {
                        return false;
                    }
                }
                .Without(pattern) => {
                    if table.matches_id_pattern_with_any(pattern, wildcard, any) {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub(crate) fn entity_matches_id(&self, entity: Entity, pattern: Id) -> bool {
        let Ok(slot) = self.live_slot(entity) else {
            return false;
        };
        let Ok(table) = self.table(slot.table_id) else {
            return false;
        };
        let wildcard = self.builtins.wildcard;
        let any = self.builtins.any;
        match pattern {
            Id::Component(cid) => {
                if self.is_sparse_comp(cid) {
                    return self
                        .sparse_components
                        .get(&cid)
                        .is_some_and(|col| col.contains(entity) && col.is_entity_enabled(entity));
                }
                if !table.has_id(Id::Component(cid)) {
                    return false;
                }
                table.row_is_enabled_for_all(&[cid], slot.row)
            }
            Id::Tag(tag) => {
                if table.has_id(Id::Tag(tag)) {
                    return true;
                }
                self.sparse_tags.get(&tag).is_some_and(|s| s.contains(&entity))
            }
            Id::Pair(pr, pt) => {
                if table.matches_id_pattern_with_any(pattern, wildcard, any) {
                    return true;
                }
                if pr != wildcard && pr != any {
                    if let Some(list) = self.sparse_pairs.get(&(entity, pr)) {
                        for &t in list.as_slice() {
                            if pt == wildcard || pt == any || pt == t {
                                return true;
                            }
                        }
                    }
                } else {
                    for (&(holder, rel), list) in self.sparse_pairs.iter() {
                        if holder != entity {
                            continue;
                        }
                        for &t in list.as_slice() {
                            if Id::Pair(rel, t).matches_pattern_with_any(pattern, wildcard, any) {
                                return true;
                            }
                        }
                    }
                }
                false
            }
        }
    }

    fn entity_matches_row_filters(&self, entity: Entity, table: &Table<'_>, row: usize, spec: &QuerySpec) -> bool {
        if let Some((cid, since)) = spec.changed_filter() {
            let tick = if self.is_sparse_comp(cid) {
                self.sparse_components.get(&cid).map_or(0, |c| c.entity_changed_tick(entity))
            } else {
                table.row_changed_tick(cid, row)
            };
            if tick <= since {
                return false;
            }
        }
        for &term in spec.terms() {
            match term {
                .With(pat) => {
                    if !self.entity_matches_id(entity, pat) {
                        return false;
                    }
                }
                .Without(pat) => {
                    if self.entity_matches_id(entity, pat) {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn cascade_table_order(
        &self,
        ids: &[ComponentId],
        extra: &QuerySpec,
        rel: Entity,
    ) -> Result<CapVec<usize>, EcsError>
    using alloc: Alloc<'_> {
        let mut keyed = guard(CapVec::<(usize, usize)>::new(), alloc);
        for (ti, table) in self.tables.as_slice().iter().enumerate() {
            if table.is_empty() || !table_has_all_components(table, ids) {
                continue;
            }
            if !self.table_matches_non_sparse(table, extra) {
                continue;
            }
            let depth = match table.entities().first() {
                Some(&rep) => self.hierarchy_depth(rep, rel)?,
                None => 0,
            };
            keyed.0.try_push((depth, ti)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        keyed.0.as_mut_slice().sort_unstable();
        let mut out = guard(CapVec::<usize>::try_with_capacity(keyed.0.len())?, alloc);
        for &(_, ti) in keyed.0.as_slice() {
            out.0.try_push(ti).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(dismiss(out))
    }

    pub fn each_filtered<Q: QueryFetch>(
        &mut self,
        extra: &QuerySpec,
        mut f: impl for<'r> FnMut(Q::Item<'r>),
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        self.each_with_entity_filtered::<Q>(extra, |_, item| f(item))
    }

    pub fn each_chunk_filtered<Q: QueryFetch>(
        &mut self,
        extra: &QuerySpec,
        mut f: impl for<'r> FnMut(Q::Chunk<'r>),
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        Q::check_conflicts(self)?;
        let Some(fetch_ids) = Q::lookup_ids(self) else {
            return Ok(());
        };
        let ids = fetch_ids.as_slice();
        if let Some(rel) = extra.cascade_relation() {
            let order = guard(self.cascade_table_order(ids, extra, rel)?, alloc);
            for &ti in order.0.as_slice() {
                if let Some(table) = self.tables.as_mut_slice().get_mut(ti) {
                    Q::for_each_chunk_in_table(table, ids, &mut f)?;
                }
            }
            return Ok(());
        }
        let prefab_tag = self.builtins.prefab;
        let wildcard = self.builtins.wildcard;
        let any = self.builtins.any;
        for table in self.tables.as_mut_slice() {
            if table.is_empty() || !table_has_all_components(table, ids) {
                continue;
            }
            if !extra.matches_table(table, prefab_tag, wildcard, any) {
                continue;
            }
            Q::for_each_chunk_in_table(table, ids, &mut f)?;
        }
        Ok(())
    }

    pub fn each_with_entity_filtered<Q: QueryFetch>(
        &mut self,
        extra: &QuerySpec,
        mut f: impl for<'r> FnMut(Entity, Q::Item<'r>),
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        Q::check_conflicts(self)?;
        let Some(fetch_ids) = Q::lookup_ids(self) else {
            return Ok(());
        };
        let ids = fetch_ids.as_slice();
        let has_row_filters = self.spec_has_row_level_terms(extra);

        if let Some(rel) = extra.cascade_relation() {
            let order = guard(self.cascade_table_order(ids, extra, rel)?, alloc);
            if !has_row_filters {
                for &ti in order.0.as_slice() {
                    if let Some(table) = self.tables.as_mut_slice().get_mut(ti) {
                        Q::for_each_with_entity_in_table(table, ids, &mut f)?;
                    }
                }
                return Ok(());
            }
            let mut keep = guard(CapVec::<bool>::new(), alloc);
            for &ti in order.0.as_slice() {
                keep.0.clear();
                if let Some(table) = self.tables.as_slice().get(ti) {
                    for (row, &ent) in table.entities().iter().enumerate() {
                        let ok = self.entity_matches_row_filters(ent, table, row, extra);
                        keep.0.try_push(ok).map_err(|r| EcsError::Alloc(r.why))?;
                    }
                }
                if let Some(table) = self.tables.as_mut_slice().get_mut(ti) {
                    Q::for_each_with_row_in_table(table, ids, &mut |row, ent, item| {
                        if keep.0.as_slice().get(row).copied().unwrap_or(false) {
                            f(ent, item);
                        }
                    })?;
                }
            }
            return Ok(());
        }

        if !has_row_filters {
            let prefab_tag = self.builtins.prefab;
            let wildcard = self.builtins.wildcard;
            let any = self.builtins.any;
            for table in self.tables.as_mut_slice() {
                if table.is_empty() || !table_has_all_components(table, ids) {
                    continue;
                }
                if !extra.matches_table(table, prefab_tag, wildcard, any) {
                    continue;
                }
                Q::for_each_with_entity_in_table(table, ids, &mut f)?;
            }
            return Ok(());
        }

        let mut keep = guard(CapVec::<bool>::new(), alloc);
        let n_tables = self.tables.len();
        for ti in 0..n_tables {
            let matched = match self.tables.as_slice().get(ti) {
                Some(t) => {
                    !t.is_empty()
                        && table_has_all_components(t, ids)
                        && self.table_matches_non_sparse(t, extra)
                }
                None => false,
            };
            if !matched {
                continue;
            }
            keep.0.clear();
            let mut any_keep = false;
            if let Some(table) = self.tables.as_slice().get(ti) {
                for (row, &ent) in table.entities().iter().enumerate() {
                    let ok = self.entity_matches_row_filters(ent, table, row, extra);
                    if ok {
                        any_keep = true;
                    }
                    keep.0.try_push(ok).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
            if !any_keep {
                continue;
            }
            if let Some(table) = self.tables.as_mut_slice().get_mut(ti) {
                Q::for_each_with_row_in_table(table, ids, &mut |row, ent, item| {
                    if keep.0.as_slice().get(row).copied().unwrap_or(false) {
                        f(ent, item);
                    }
                })?;
            }
        }
        Ok(())
    }

    pub fn count_filtered<Q: QueryFetch>(&self, extra: &QuerySpec) -> Result<usize, EcsError> {
        Q::check_conflicts(self)?;
        let Some(fetch_ids) = Q::lookup_ids(self) else {
            return Ok(0);
        };
        let ids = fetch_ids.as_slice();
        let has_row_filters = self.spec_has_row_level_terms(extra);
        let mut total = 0usize;
        for table in self.tables.as_slice() {
            if table.is_empty() || !table_has_all_components(table, ids) {
                continue;
            }
            if !self.table_matches_non_sparse(table, extra) {
                continue;
            }
            if !has_row_filters {
                total = total.saturating_add(table.enabled_row_count(ids));
            } else {
                for (row, &ent) in table.entities().iter().enumerate() {
                    if table.row_is_enabled_for_all(ids, row)
                        && self.entity_matches_row_filters(ent, table, row, extra)
                    {
                        total = total.saturating_add(1);
                    }
                }
            }
        }
        Ok(total)
    }

    pub fn query_tables<'q>(&self, cached: &'q mut CachedQuery) -> Result<&'q [TableId], EcsError>
    using alloc: Alloc<'_> {
        let _ = cached.sync(
            self.tables.as_slice(),
            self.builtins.prefab,
            self.builtins.wildcard,
            self.builtins.any,
        )?;
        Ok(cached.matched_table_ids())
    }

    pub fn sync_query(&self, cached: &mut CachedQuery) -> Result<usize, EcsError>
    using alloc: Alloc<'_> {
        cached.sync(
            self.tables.as_slice(),
            self.builtins.prefab,
            self.builtins.wildcard,
            self.builtins.any,
        )
    }

    /// Evaluate `spec` and return all matched entities (honoring `Sparse`, `DontFragment`,
    /// `CanToggle`, and `changed_since`).
    pub fn query_entities(&self, spec: &QuerySpec) -> Result<CapVec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let mut out = guard(CapVec::<Entity>::new(), alloc);
        let mut req_cids = guard(CapVec::<ComponentId>::new(), alloc);
        for &term in spec.terms() {
            if let QueryTerm::With(Id::Component(cid)) = term {
                if !self.is_sparse_comp(cid) {
                    req_cids.0.try_push(cid).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        let has_row = self.spec_has_row_level_terms(spec);
        for table in self.tables.as_slice() {
            if table.is_empty() || !self.table_matches_non_sparse(table, spec) {
                continue;
            }
            for (row, &entity) in table.entities().iter().enumerate() {
                if !table.row_is_enabled_for_all(req_cids.0.as_slice(), row) {
                    continue;
                }
                if has_row && !self.entity_matches_row_filters(entity, table, row, spec) {
                    continue;
                }
                out.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        Ok(dismiss(out))
    }

    /// Evaluate `spec` and return matched entities sorted topologically parent-before-child
    /// (supports BOTH `ChildOf` pairs AND Flecs 4.2 `Parent` / `ParentDepth` storage!).
    pub fn query_cascade(&self, spec: &QuerySpec) -> Result<CapVec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        if spec.is_cascade_parent() {
            return self.query_parent_cascade(spec);
        }
        let rel = spec.cascade_relation().unwrap_or(self.builtins.child_of);
        let matched = guard(self.query_entities(spec)?, alloc);
        let mut keyed = guard(CapVec::<(usize, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        for &entity in matched.0.as_slice() {
            let depth = self.hierarchy_depth(entity, rel)?;
            keyed.0.try_push((depth, entity)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        keyed.0.as_mut_slice().sort_unstable_by_key(|&(depth, e)| (depth, e.raw()));
        let mut out = guard(CapVec::<Entity>::try_with_capacity(keyed.0.len())?, alloc);
        for &(_, e) in keyed.0.as_slice() {
            out.0.try_push(e).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(dismiss(out))
    }

    /// Evaluate `spec` and return matched entities sorted topologically by Flecs 4.2 `ParentDepth`.
    pub fn query_parent_cascade(&self, spec: &QuerySpec) -> Result<CapVec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let matched = guard(self.query_entities(spec)?, alloc);
        let mut keyed = guard(CapVec::<(u32, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        for &entity in matched.0.as_slice() {
            let depth = self.parent_depth_of(entity)?;
            keyed.0.try_push((depth, entity)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        keyed.0.as_mut_slice().sort_unstable_by_key(|&(depth, e)| (depth, e.raw()));
        let mut out = guard(CapVec::<Entity>::try_with_capacity(keyed.0.len())?, alloc);
        for &(_, e) in keyed.0.as_slice() {
            out.0.try_push(e).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(dismiss(out))
    }

    /// Flecs 4.2 `group_by`: partition matching entities into contiguous CSR groups keyed by
    /// relation target (`spec.group_by_relation()`) or Flecs 4.2 `Parent` entity.
    pub fn query_grouped(&self, spec: &QuerySpec) -> Result<GroupedEntities, EcsError>
    using alloc: Alloc<'_> {
        let matched = guard(self.query_entities(spec)?, alloc);
        let mut pairs = guard(CapVec::<(Entity, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        for &ent in matched.0.as_slice() {
            let group_key = if spec.is_group_by_parent() {
                self.parent_component_of(ent)?.unwrap_or(Entity::NULL)
            } else if let Some(rel) = spec.group_by_relation() {
                let targets = guard(self.targets_of(ent, rel)?, alloc);
                targets.0.as_slice().first().copied().unwrap_or(Entity::NULL)
            } else {
                Entity::NULL
            };
            pairs.0.try_push((group_key, ent)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        pairs.0.as_mut_slice().sort_unstable_by_key(|&(g, e)| (g.raw(), e.raw()));

        let mut groups = guard(CapVec::<QueryGroup>::new(), alloc);
        let mut entities = guard(CapVec::<Entity>::try_with_capacity(pairs.0.len())?, alloc);
        let slice = pairs.0.as_slice();
        let mut i = 0usize;
        while let Some(&(g_key, _)) = slice.get(i) {
            let start = entities.0.len();
            while let Some(&(cur_g, ent)) = slice.get(i) {
                if cur_g != g_key {
                    break;
                }
                entities.0.try_push(ent).map_err(|r| EcsError::Alloc(r.why))?;
                i += 1;
            }
            let end = entities.0.len();
            groups
                .0
                .try_push(QueryGroup { group_key: g_key, start, end })
                .map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(GroupedEntities { groups: dismiss(groups), entities: dismiss(entities) })
    }

    /// Flecs 4.2 `order_by`: sort all entities matching `spec` deterministically by `key_fn`
    /// (with `Entity::raw()` as deterministic tie-breaker).
    pub fn query_ordered_by<K: Ord, F: FnMut(&Self, Entity) -> K>(
        &self,
        spec: &QuerySpec,
        mut key_fn: F,
    ) -> Result<CapVec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let matched = guard(self.query_entities(spec)?, alloc);
        let mut keyed = guard(CapVec::<(K, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        for &ent in matched.0.as_slice() {
            let k = key_fn(self, ent);
            keyed.0.try_push((k, ent)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        keyed.0.as_mut_slice().sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.raw().cmp(&b.1.raw())));
        let mut out = guard(CapVec::<Entity>::try_with_capacity(keyed.0.len())?, alloc);
        for &(_, ent) in keyed.0.as_slice() {
            out.0.try_push(ent).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(dismiss(out))
    }

    fn hierarchy_depth(&self, entity: Entity, rel: Entity) -> Result<usize, EcsError> {
        let step_cap = self.slots.len().saturating_add(1);
        let mut cur = entity;
        let mut depth = 0usize;
        while depth < step_cap {
            let Ok(slot) = self.live_slot(cur) else { break };
            let table = self.table(slot.table_id)?;
            let mut next_parent = None;
            for &id in table.archetype() {
                if let Id::Pair(r, parent) = id {
                    if r == rel {
                        next_parent = Some(parent);
                        break;
                    }
                }
            }
            match next_parent {
                Some(p) if p != cur => {
                    cur = p;
                    depth += 1;
                }
                _ => break,
            }
        }
        if depth >= step_cap {
            return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
        }
        Ok(depth)
    }

    // -------------------------------------------------------------------------
    // Reactive Observers & Flecs 4.2 Multi-Term `Monitor`s
    // -------------------------------------------------------------------------

    pub fn observe(&mut self, kind: EventKind, filter: Id) -> Result<ObserverId, EcsError>
    using alloc: Alloc<'a> {
        self.observe_inner(kind, filter, DEFAULT_OBSERVER_CAP, None)
    }

    pub fn observe_with_cap(
        &mut self,
        kind: EventKind,
        filter: Id,
        max_events: usize,
    ) -> Result<ObserverId, EcsError>
    using alloc: Alloc<'a> {
        self.observe_inner(kind, filter, max_events, None)
    }

    pub fn observe_with_callback(
        &mut self,
        kind: EventKind,
        filter: Id,
        callback: ObserverCallback<'a>,
    ) -> Result<ObserverId, EcsError>
    using alloc: Alloc<'a> {
        self.observe_inner(kind, filter, DEFAULT_OBSERVER_CAP, Some(callback))
    }

    fn observe_inner(
        &mut self,
        kind: EventKind,
        filter: Id,
        max_events: usize,
        callback: Option<ObserverCallback<'a>>,
    ) -> Result<ObserverId, EcsError>
    using alloc: Alloc<'a> {
        let raw = usize_to_u32(self.observers.len()).ok_or(EcsError::EntityCapacityExceeded)?;
        let id = ObserverId(raw);
        let obs = Observer::new(kind, filter, max_events, callback);
        push_linear_in(&mut self.observers, obs)?;
        Ok(id)
    }

    #[inline]
    pub fn observer_events(&self, id: ObserverId) -> Option<&[Event]> {
        self.observers.as_slice().get(u32_to_usize(id.0)).map(|obs| obs.records.as_slice())
    }

    #[inline]
    pub fn observer_dropped_count(&self, id: ObserverId) -> Option<usize> {
        self.observers.as_slice().get(u32_to_usize(id.0)).map(|obs| obs.dropped_events)
    }

    #[inline]
    pub fn clear_observer_events(&mut self, id: ObserverId) {
        if let Some(obs) = self.observers.as_mut_slice().get_mut(u32_to_usize(id.0)) {
            obs.records.clear();
            obs.dropped_events = 0;
        }
    }

    /// Register a Flecs 4.2 multi-term `Monitor` observer firing [`EventKind::OnEnter`] when an
    /// entity begins matching all terms of `spec` and [`EventKind::OnLeave`] when it stops.
    pub fn monitor(&mut self, #[blaze::consumes] spec: QuerySpec) -> Result<MonitorId, EcsError>
    using alloc: Alloc<'a> {
        self.monitor_inner(spec, DEFAULT_OBSERVER_CAP, None)
    }

    /// Register a Flecs 4.2 multi-term `Monitor` with a synchronous callback.
    pub fn monitor_with_callback(
        &mut self,
        #[blaze::consumes] spec: QuerySpec,
        callback: ObserverCallback<'a>,
    ) -> Result<MonitorId, EcsError>
    using alloc: Alloc<'a> {
        self.monitor_inner(spec, DEFAULT_OBSERVER_CAP, Some(callback))
    }

    fn monitor_inner(
        &mut self,
        #[blaze::consumes] spec: QuerySpec,
        max_events: usize,
        callback: Option<ObserverCallback<'a>>,
    ) -> Result<MonitorId, EcsError>
    using alloc: Alloc<'a> {
        let spec = guard(spec, alloc);
        let raw = usize_to_u32(self.monitors.len()).ok_or(EcsError::EntityCapacityExceeded)?;
        let id = MonitorId(raw);
        let (terms, include_prefabs) = dismiss(spec).into_parts();
        let mut mon = guard_in(Monitor::new(terms, include_prefabs, max_events, callback), alloc);
        // Seed initial matched set for already-live matching entities without spurious OnEnter.
        let mut initial_matches = guard(CapVec::<Entity>::new(), alloc);
        for table in self.tables.as_slice() {
            if !include_prefabs && table.has_id(Id::Tag(self.builtins.prefab)) {
                continue;
            }
            for &ent in table.entities() {
                if self.entity_matches_terms(ent, mon.0.terms.as_slice(), include_prefabs) {
                    initial_matches.0.try_push(ent).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        for &ent in initial_matches.0.as_slice() {
            let _ = mon.0.matched.try_insert(ent).map_err(|r| EcsError::Alloc(r.why))?;
        }
        push_linear_in(&mut self.monitors, dismiss_in(mon))?;
        Ok(id)
    }

    #[inline]
    pub fn monitor_events(&self, id: MonitorId) -> Option<&[Event]> {
        self.monitors.as_slice().get(u32_to_usize(id.0)).map(|m| m.records.as_slice())
    }

    #[inline]
    pub fn clear_monitor_events(&mut self, id: MonitorId) {
        if let Some(m) = self.monitors.as_mut_slice().get_mut(u32_to_usize(id.0)) {
            m.records.clear();
            m.dropped_events = 0;
        }
    }

    fn entity_matches_terms(
        &self,
        entity: Entity,
        terms: &[QueryTerm],
        include_prefabs: bool,
    ) -> bool {
        if !self.is_alive(entity) {
            return false;
        }
        if !include_prefabs && self.entity_has_tag_raw(entity, self.builtins.prefab) {
            return false;
        }
        for &term in terms {
            match term {
                .With(pat) => {
                    if !self.entity_matches_id(entity, pat) {
                        return false;
                    }
                }
                .Without(pat) => {
                    if self.entity_matches_id(entity, pat) {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn evaluate_monitors_for(&mut self, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let count = self.monitors.len();
        if count == 0 {
            return Ok(());
        }
        let mut results = guard(CapVec::<bool>::try_with_capacity(count)?, alloc);
        for mon in self.monitors.as_slice() {
            let matches = self.entity_matches_terms(entity, mon.terms.as_slice(), mon.include_prefabs);
            results.0.try_push(matches).map_err(|r| EcsError::Alloc(r.why))?;
        }
        for (i, mon) in self.monitors.as_mut_slice().iter_mut().enumerate() {
            let now_matches = results.0.as_slice().get(i).copied().unwrap_or(false);
            mon.record_transition(entity, now_matches)?;
        }
        Ok(())
    }

    fn emit_event(&mut self, kind: EventKind, entity: Entity, id: Id) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let wildcard = self.builtins.wildcard;
        let any = self.builtins.any;
        let event = Event { kind, entity, id };
        for obs in self.observers.as_mut_slice() {
            obs.dispatch(event, wildcard, any)?;
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Internal Table Graph Transitions
    // -------------------------------------------------------------------------

    fn index_pair_added(
        &mut self,
        entity: Entity,
        rel: Entity,
        target: Entity,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        if rel == self.builtins.child_of {
            if let Some(list) = self.children_index.get_mut(&target) {
                if !list.as_slice().contains(&entity) {
                    list.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
                }
                return Ok(());
            }
            let mut list = guard(CapVec::<Entity>::new(), alloc);
            list.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            insert_linear_val(&mut self.children_index, target, dismiss(list))?;
        } else if rel == self.builtins.is_a {
            if let Some(list) = self.isa_dependents.get_mut(&target) {
                if !list.as_slice().contains(&entity) {
                    list.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
                }
                return Ok(());
            }
            let mut list = guard(CapVec::<Entity>::new(), alloc);
            list.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            insert_linear_val(&mut self.isa_dependents, target, dismiss(list))?;
        }
        Ok(())
    }

    fn index_pair_removed(&mut self, entity: Entity, rel: Entity, target: Entity) {
        if rel == self.builtins.child_of {
            if let Some(list) = self.children_index.get_mut(&target) {
                if let Some(pos) = list.as_slice().iter().position(|&e| e == entity) {
                    let _ = list.remove_shift(pos);
                }
            }
        } else if rel == self.builtins.is_a {
            if let Some(list) = self.isa_dependents.get_mut(&target) {
                if let Some(pos) = list.as_slice().iter().position(|&e| e == entity) {
                    let _ = list.remove_swap(pos);
                }
            }
        }
    }

    fn add_id_no_data(&mut self, entity: Entity, id: Id) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let (src_tid, src_row) = self.entity_table(entity)?;
        if self.table(src_tid)?.has_id(id) {
            return Ok(false);
        }
        let dst_tid = self.get_or_create_add_edge(src_tid, id)?;
        let (dst_row, moved_in_src) = self.move_entity_tables(src_tid, src_row, dst_tid)?;
        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(entity.slot())) {
            slot.table_id = dst_tid;
            slot.row = dst_row;
        }
        if let Some(moved) = moved_in_src {
            self.update_moved_row(moved, src_row);
        }
        if let Id::Pair(rel, target) = id {
            self.index_pair_added(entity, rel, target)?;
        }
        self.emit_event(.OnAdd, entity, id)?;
        Ok(true)
    }

    fn remove_id_internal(&mut self, entity: Entity, id: Id) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let (src_tid, src_row) = self.entity_table(entity)?;
        if !self.table(src_tid)?.has_id(id) {
            return Ok(false);
        }
        let dst_tid = self.get_or_create_remove_edge(src_tid, id)?;
        let (dst_row, moved_in_src) = self.move_entity_tables(src_tid, src_row, dst_tid)?;
        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(entity.slot())) {
            slot.table_id = dst_tid;
            slot.row = dst_row;
        }
        if let Some(moved) = moved_in_src {
            self.update_moved_row(moved, src_row);
        }
        if let Id::Pair(rel, target) = id {
            self.index_pair_removed(entity, rel, target);
        }
        self.emit_event(.OnRemove, entity, id)?;
        Ok(true)
    }

    fn get_or_create_add_edge(&mut self, src_tid: TableId, id: Id) -> Result<TableId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(&cached) = self.table(src_tid)?.add_edges.get(&id) {
            return Ok(cached);
        }
        let new_arch = {
            let src_arch = self.table(src_tid)?.archetype();
            let mut next = guard(CapVec::<Id>::try_with_capacity(src_arch.len().saturating_add(1))?, alloc);
            let mut inserted = false;
            for &existing in src_arch {
                if !inserted && id < existing {
                    next.0.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
                    inserted = true;
                }
                next.0.try_push(existing).map_err(|r| EcsError::Alloc(r.why))?;
            }
            if !inserted {
                next.0.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
            }
            dismiss(next)
        };
        let dst_tid = self.find_or_create_table(new_arch)?;
        let _ = self.table_mut(src_tid)?.add_edges.try_insert(id, dst_tid).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = self.table_mut(dst_tid)?.remove_edges.try_insert(id, src_tid).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(dst_tid)
    }

    fn get_or_create_remove_edge(&mut self, src_tid: TableId, id: Id) -> Result<TableId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(&cached) = self.table(src_tid)?.remove_edges.get(&id) {
            return Ok(cached);
        }
        let new_arch = {
            let src_arch = self.table(src_tid)?.archetype();
            let mut next = guard(CapVec::<Id>::try_with_capacity(src_arch.len())?, alloc);
            for &existing in src_arch {
                if existing != id {
                    next.0.try_push(existing).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
            dismiss(next)
        };
        let dst_tid = self.find_or_create_table(new_arch)?;
        let _ = self.table_mut(src_tid)?.remove_edges.try_insert(id, dst_tid).map_err(|r| EcsError::Alloc(r.why))?;
        let _ = self.table_mut(dst_tid)?.add_edges.try_insert(id, src_tid).map_err(|r| EcsError::Alloc(r.why))?;
        Ok(dst_tid)
    }

    fn find_or_create_table(
        &mut self,
        #[blaze::consumes] sorted_arch: CapVec<Id>,
    ) -> Result<TableId, EcsError>
    using alloc: Alloc<'a> {
        let arch = guard(sorted_arch, alloc);
        if let Some(&existing) = self.table_by_archetype.get(arch.0.as_slice()) {
            return Ok(existing);
        }
        let raw_tid = usize_to_u32(self.tables.len()).ok_or(EcsError::EntityCapacityExceeded)?;
        let tid = TableId(raw_tid);
        let key = guard(ArchetypeKey::from_slice(arch.0.as_slice())?, alloc);
        let table = Table::new(tid, dismiss(arch), self.components.as_slice())?;
        push_linear_in(&mut self.tables, table)?;
        let _ = insert_linear_key(&mut self.table_by_archetype, dismiss(key), tid)?;
        Ok(tid)
    }

    fn move_entity_tables(
        &mut self,
        src_tid: TableId,
        src_row: usize,
        dst_tid: TableId,
    ) -> Result<(usize, Option<Entity>), EcsError>
    using alloc: Alloc<'_> {
        if src_tid == dst_tid {
            return Err(EcsError::InvalidTable(dst_tid));
        }
        let src_idx = u32_to_usize(src_tid.0);
        let dst_idx = u32_to_usize(dst_tid.0);
        let slice = self.tables.as_mut_slice();
        let res = if src_idx < dst_idx {
            let (left, right) =
                slice.split_at_mut_checked(dst_idx).ok_or(EcsError::InvalidTable(dst_tid))?;
            let src = left.get_mut(src_idx).ok_or(EcsError::InvalidTable(src_tid))?;
            let dst = right.get_mut(0).ok_or(EcsError::InvalidTable(dst_tid))?;
            move_row_between_tables(src, src_row, dst)
        } else {
            let (left, right) =
                slice.split_at_mut_checked(src_idx).ok_or(EcsError::InvalidTable(src_tid))?;
            let dst = left.get_mut(dst_idx).ok_or(EcsError::InvalidTable(dst_tid))?;
            let src = right.get_mut(0).ok_or(EcsError::InvalidTable(src_tid))?;
            move_row_between_tables(src, src_row, dst)
        };
        if res.is_ok() {
            self.archetype_moves = self.archetype_moves.saturating_add(1);
        }
        res
    }

    // -------------------------------------------------------------------------
    // Full Deterministic Binary Snapshot Save & Restore
    // -------------------------------------------------------------------------

    /// Serialize this world into a deterministic self-contained binary snapshot.
    pub fn save_snapshot(&self) -> Result<CapVec<u8>, EcsError> using alloc: Alloc<'_> {
        save_world_snapshot(self)
    }

    /// Restore a binary snapshot previously produced by [`Self::save_snapshot`].
    pub fn restore_snapshot(&mut self, bytes: &[u8]) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        restore_world_snapshot(self, bytes)
    }

    pub(crate) fn sparse_component_entries(
        &self,
    ) -> impl Iterator<Item = (&ComponentId, &ABox<'a, dyn AnySparseColumn + 'a>)> {
        self.sparse_components.iter()
    }

    pub(crate) fn sparse_tag_entries(
        &self,
    ) -> impl Iterator<Item = (&Entity, &CapFlatSet<Entity>)> {
        self.sparse_tags.iter()
    }

    pub(crate) fn sparse_pair_entries(
        &self,
    ) -> impl Iterator<Item = (&(Entity, Entity), &CapVec<Entity>)> {
        self.sparse_pairs.iter()
    }

    pub(crate) fn pair_data_entries(
        &self,
    ) -> impl Iterator<Item = (&(ComponentId, Entity), &ABox<'a, dyn AnySparseColumn + 'a>)> {
        self.pair_data.iter()
    }

    pub(crate) fn restore_dense_component_bytes(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        payload: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let (src_tid, src_row) = self.entity_table(entity)?;
        let id = Id::Component(cid);
        let dst_tid = self.get_or_create_add_edge(src_tid, id)?;
        let (dst_row, moved_in_src) = self.move_entity_tables(src_tid, src_row, dst_tid)?;
        let decoded = {
            let table = self.table_mut(dst_tid)?;
            let col_idx = table.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
            let entry =
                table.columns.as_mut_slice().get_mut(col_idx).ok_or(EcsError::MissingComponent(cid))?;
            entry.col.push_decoded_row(cid, payload, tick, enabled)?
        };
        if !decoded {
            return Err(EcsError::InvalidSnapshot {
                reason: "component has no registered SnapshotCodec or ReflectComponent",
            });
        }
        if let Some(slot) = self.slots.as_mut_slice().get_mut(u32_to_usize(entity.slot())) {
            slot.table_id = dst_tid;
            slot.row = dst_row;
        }
        if let Some(moved) = moved_in_src {
            self.update_moved_row(moved, src_row);
        }
        Ok(())
    }

    pub(crate) fn restore_sparse_component_bytes(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        payload: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        if !self.sparse_components.contains_key(&cid) {
            let col = {
                let meta = self
                    .components
                    .as_slice()
                    .get(u32_to_usize(cid.0))
                    .ok_or(EcsError::UnknownComponent(cid))?;
                meta.create_sparse_column()?
            };
            let _ = self.sparse_components.try_insert(cid, col).map_err(|r| EcsError::Alloc(r.why))?;
        }
        let col = self.sparse_components.get_mut(&cid).ok_or(EcsError::UnknownComponent(cid))?;
        let decoded = col.decode_and_insert(entity, cid, payload, tick, enabled)?;
        if !decoded {
            return Err(EcsError::InvalidSnapshot {
                reason: "sparse component has no registered SnapshotCodec or ReflectComponent",
            });
        }
        Ok(())
    }

    pub(crate) fn restore_pair_data_bytes(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        target: Entity,
        payload: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let rel_ent = self.pair_relation_entity_for_comp(cid)?;
        let key = (cid, target);
        if !self.pair_data.contains_key(&key) {
            let col = {
                let meta = self
                    .components
                    .as_slice()
                    .get(u32_to_usize(cid.0))
                    .ok_or(EcsError::UnknownComponent(cid))?;
                meta.create_sparse_column()?
            };
            let _ = self.pair_data.try_insert(key, col).map_err(|r| EcsError::Alloc(r.why))?;
        }
        let col = self.pair_data.get_mut(&key).ok_or(EcsError::UnknownComponent(cid))?;
        let decoded = col.decode_and_insert(entity, cid, payload, tick, enabled)?;
        if !decoded {
            return Err(EcsError::InvalidSnapshot {
                reason: "pair component has no registered SnapshotCodec or ReflectComponent",
            });
        }
        let _ = self.insert_sparse_pair(entity, rel_ent, target)?;
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Live Reflection, Inspection, Patching & World Snapshots (`bstd::data::Value`)
    // -------------------------------------------------------------------------

    pub fn inspect_component_value<'b>(
        &self,
        entity: Entity,
        comp: ComponentId,
    ) -> Result<Option<Value<Alloc<'b>>>, ReflectError>
    using alloc: Alloc<'b> {
        let slot = self.live_slot(entity).map_err(|_| ReflectError::EntityNotFound(entity))?;
        let meta = self
            .component_meta(comp)
            .ok_or(ReflectError::Ecs(EcsError::UnknownComponent(comp)))?;
        let table = self.table(slot.table_id)?;
        if !table.has_id(Id::Component(comp)) {
            return Ok(None);
        }
        if !meta.reflected {
            return Err(ReflectError::NotReflected(comp));
        }
        table.row_to_value(comp, slot.row, alloc)
    }

    pub fn patch_component_value<'b>(
        &mut self,
        entity: Entity,
        comp: ComponentId,
        patch: &Value<Alloc<'b>>,
    ) -> Result<(), ReflectError>
    using alloc: Alloc<'b> {
        let slot = self.live_slot(entity).map_err(|_| ReflectError::EntityNotFound(entity))?;
        let tid = slot.table_id;
        let row = slot.row;
        let meta = self
            .component_meta(comp)
            .ok_or(ReflectError::Ecs(EcsError::UnknownComponent(comp)))?;
        if !meta.reflected {
            return Err(ReflectError::NotReflected(comp));
        }
        if !self.table(tid)?.has_id(Id::Component(comp)) {
            return Err(ReflectError::MissingComponent(comp));
        }
        self.table_mut(tid)?.patch_row_from_value(comp, row, patch, alloc)?;
        self.emit_event(.OnSet, entity, Id::Component(comp))?;
        Ok(())
    }

    pub fn patch_component_by_name<'b>(
        &mut self,
        entity: Entity,
        comp_name: &str,
        patch: &Value<Alloc<'b>>,
    ) -> Result<(), ReflectError>
    using alloc: Alloc<'b> {
        let _ = self.live_slot(entity).map_err(|_| ReflectError::EntityNotFound(entity))?;
        let cid = self.component_id_by_name(comp_name).ok_or(ReflectError::ComponentNotFound)?;
        self.patch_component_value(entity, cid, patch)
    }

    pub fn set_component_from_value(
        &mut self,
        entity: Entity,
        comp_name: &str,
        val: &Value<Alloc<'a>>,
    ) -> Result<(), ReflectError>
    using alloc: Alloc<'a> {
        let slot = self.live_slot(entity).map_err(|_| ReflectError::EntityNotFound(entity))?;
        let src_tid = slot.table_id;
        let src_row = slot.row;
        let cid = self.component_id_by_name(comp_name).ok_or(ReflectError::ComponentNotFound)?;
        let meta = self
            .component_meta(cid)
            .ok_or(ReflectError::Ecs(EcsError::UnknownComponent(cid)))?;
        if !meta.reflected {
            return Err(ReflectError::NotReflected(cid));
        }
        let id = Id::Component(cid);
        if self.table(src_tid)?.has_id(id) {
            self.table_mut(src_tid)?.patch_row_from_value(cid, src_row, val, alloc)?;
            self.emit_event(.OnSet, entity, id)?;
            return Ok(());
        }

        meta.validate_value(val, alloc)?;

        let dst_tid = self.get_or_create_add_edge(src_tid, id)?;
        let (dst_row, moved_in_src) = self.move_entity_tables(src_tid, src_row, dst_tid)?;
        self.table_mut(dst_tid)?.push_component_from_value(cid, val, alloc)?;

        if let Some(s) = self.slots.as_mut_slice().get_mut(u32_to_usize(entity.slot())) {
            s.table_id = dst_tid;
            s.row = dst_row;
        }
        if let Some(moved) = moved_in_src {
            self.update_moved_row(moved, src_row);
        }

        self.emit_event(.OnAdd, entity, id)?;
        self.emit_event(.OnSet, entity, id)?;
        self.evaluate_monitors_for(entity)?;
        Ok(())
    }

    pub fn entity_to_value<'b>(&self, entity: Entity) -> Result<Value<Alloc<'b>>, ReflectError>
    using alloc: Alloc<'b> {
        let slot = self.live_slot(entity).map_err(|_| ReflectError::EntityNotFound(entity))?;
        let table = self.table(slot.table_id)?;

        let mut root = Map::new_in(alloc);
        let _ = root.insert(
            OwnString::try_from_str_in("id", alloc)?,
            Value::Int(Int::from_u64(entity.raw())),
        );
        let _ = root.insert(
            OwnString::try_from_str_in("slot", alloc)?,
            Value::Int(Int::from_u64(u64::from(entity.slot()))),
        );
        let _ = root.insert(
            OwnString::try_from_str_in("gen", alloc)?,
            Value::Int(Int::from_u64(u64::from(entity.generation()))),
        );
        let _ = root.insert(
            OwnString::try_from_str_in("table_id", alloc)?,
            Value::Int(Int::from_u64(u64::from(slot.table_id.0))),
        );
        let name_val = match slot.name.as_ref() {
            Some(n) => Value::Text(OwnString::try_from_str_in(n.as_str(), alloc)?),
            None => Value::Null,
        };
        let _ = root.insert(OwnString::try_from_str_in("name", alloc)?, name_val);

        let is_prefab = table.has_id(Id::Tag(self.builtins.prefab));
        let _ = root.insert(
            OwnString::try_from_str_in("is_prefab", alloc)?,
            Value::Bool(is_prefab),
        );

        let mut parents = OwnVec::new_in(alloc);
        let mut prefabs = OwnVec::new_in(alloc);
        let mut tags = OwnVec::new_in(alloc);
        let mut relations = OwnVec::new_in(alloc);
        let mut comps = Map::new_in(alloc);

        for &id in table.archetype() {
            match id {
                Id::Component(cid) => {
                    let comp_name = match self.component_meta(cid) {
                        Some(m) => OwnString::try_from_str_in(m.name(), alloc)?,
                        None => {
                            let mut fallback = OwnString::new_in(alloc);
                            let _ = write!(fallback, "Comp#{}", cid.0);
                            fallback
                        }
                    };
                    let val = match table.row_to_value(cid, slot.row, alloc)? {
                        Some(v) => v,
                        None => Value::Text(OwnString::try_from_str_in("<opaque>", alloc)?),
                    };
                    let _ = comps.insert(comp_name, val);
                }
                Id::Tag(tag_ent) => {
                    let label = self.format_entity_label(tag_ent, alloc)?;
                    tags.try_push(Value::Text(label)).map_err(|r| ReflectError::Alloc(r.why))?;
                }
                Id::Pair(rel, target) => {
                    if rel == self.builtins.child_of {
                        parents
                            .try_push(Value::Int(Int::from_u64(u64::from(target.slot()))))
                            .map_err(|r| ReflectError::Alloc(r.why))?;
                    } else if rel == self.builtins.is_a {
                        prefabs
                            .try_push(Value::Int(Int::from_u64(u64::from(target.slot()))))
                            .map_err(|r| ReflectError::Alloc(r.why))?;
                    }
                    let mut rel_obj = Map::new_in(alloc);
                    let _ = rel_obj.insert(
                        OwnString::try_from_str_in("relation", alloc)?,
                        Value::Text(self.format_entity_label(rel, alloc)?),
                    );
                    let _ = rel_obj.insert(
                        OwnString::try_from_str_in("relation_slot", alloc)?,
                        Value::Int(Int::from_u64(u64::from(rel.slot()))),
                    );
                    let _ = rel_obj.insert(
                        OwnString::try_from_str_in("target", alloc)?,
                        Value::Text(self.format_entity_label(target, alloc)?),
                    );
                    let _ = rel_obj.insert(
                        OwnString::try_from_str_in("target_slot", alloc)?,
                        Value::Int(Int::from_u64(u64::from(target.slot()))),
                    );
                    relations
                        .try_push(Value::Map(rel_obj))
                        .map_err(|r| ReflectError::Alloc(r.why))?;
                }
            }
        }
        if let Ok(Some(p_ent)) = self.parent_component_of(entity) {
            parents
                .try_push(Value::Int(Int::from_u64(u64::from(p_ent.slot()))))
                .map_err(|r| ReflectError::Alloc(r.why))?;
        }

        let child_entities = guard(self.children_of(entity)?, alloc);
        let mut children = OwnVec::try_with_capacity_in(child_entities.0.len(), alloc)?;
        for &c in child_entities.0.as_slice() {
            children
                .try_push(Value::Int(Int::from_u64(u64::from(c.slot()))))
                .map_err(|r| ReflectError::Alloc(r.why))?;
        }

        let _ = root.insert(OwnString::try_from_str_in("parents", alloc)?, Value::List(parents));
        let _ = root.insert(OwnString::try_from_str_in("children", alloc)?, Value::List(children));
        let _ = root.insert(OwnString::try_from_str_in("prefabs", alloc)?, Value::List(prefabs));
        let _ = root.insert(OwnString::try_from_str_in("tags", alloc)?, Value::List(tags));
        let _ = root.insert(
            OwnString::try_from_str_in("relations", alloc)?,
            Value::List(relations),
        );
        let _ = root.insert(OwnString::try_from_str_in("components", alloc)?, Value::Map(comps));
        Ok(Value::Map(root))
    }

    pub fn world_to_value<'b>(&self) -> Result<Value<Alloc<'b>>, ReflectError>
    using alloc: Alloc<'b> {
        let mut entities = OwnVec::new_in(alloc);
        let mut prefabs = OwnVec::new_in(alloc);
        let mut prefab_count = 0usize;

        for (slot_idx, slot) in self.slots.as_slice().iter().enumerate() {
            if !slot.alive {
                continue;
            }
            let Some(raw_slot) = usize_to_u32(slot_idx) else { continue };
            let ent = Entity::from_parts(raw_slot, slot.generation);
            let ent_val = self.entity_to_value(ent)?;
            let is_prefab = self
                .table(slot.table_id)
                .is_ok_and(|t| t.has_id(Id::Tag(self.builtins.prefab)));
            if is_prefab {
                prefab_count = prefab_count.saturating_add(1);
                prefabs
                    .try_push(ent_val.copy_in(alloc))
                    .map_err(|r| ReflectError::Alloc(r.why))?;
            }
            entities.try_push(ent_val).map_err(|r| ReflectError::Alloc(r.why))?;
        }

        let mut stats = Map::new_in(alloc);
        let _ = stats.insert(
            OwnString::try_from_str_in("entities", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.live_count).unwrap_or(u64::MAX))),
        );
        let _ = stats.insert(
            OwnString::try_from_str_in("archetypes", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.tables.len()).unwrap_or(u64::MAX))),
        );
        let _ = stats.insert(
            OwnString::try_from_str_in("components", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.components.len()).unwrap_or(u64::MAX))),
        );
        let _ = stats.insert(
            OwnString::try_from_str_in("prefabs", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(prefab_count).unwrap_or(u64::MAX))),
        );
        let _ = stats.insert(
            OwnString::try_from_str_in("observers", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.observers.len()).unwrap_or(u64::MAX))),
        );

        let mut comps = OwnVec::try_with_capacity_in(self.components.len(), alloc)?;
        for meta in self.components.as_slice() {
            let mut cobj = Map::new_in(alloc);
            let _ = cobj.insert(
                OwnString::try_from_str_in("id", alloc)?,
                Value::Int(Int::from_u64(u64::from(meta.id.0))),
            );
            let _ = cobj.insert(
                OwnString::try_from_str_in("name", alloc)?,
                Value::Text(OwnString::try_from_str_in(meta.name(), alloc)?),
            );
            let _ = cobj.insert(
                OwnString::try_from_str_in("size", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(meta.size).unwrap_or(u64::MAX))),
            );
            let _ = cobj.insert(
                OwnString::try_from_str_in("can_copy", alloc)?,
                Value::Bool(meta.can_copy),
            );
            let _ = cobj.insert(
                OwnString::try_from_str_in("reflected", alloc)?,
                Value::Bool(meta.reflected),
            );
            let schema_val = match meta.schema()? {
                Some(s) => s,
                None => Value::Null,
            };
            let _ = cobj.insert(OwnString::try_from_str_in("schema", alloc)?, schema_val);
            comps.try_push(Value::Map(cobj)).map_err(|r| ReflectError::Alloc(r.why))?;
        }

        let mut archetypes = OwnVec::try_with_capacity_in(self.tables.len(), alloc)?;
        for table in self.tables.as_slice() {
            let mut aobj = Map::new_in(alloc);
            let _ = aobj.insert(
                OwnString::try_from_str_in("id", alloc)?,
                Value::Int(Int::from_u64(u64::from(table.id().0))),
            );
            let mut id_labels = OwnVec::try_with_capacity_in(table.archetype().len(), alloc)?;
            for &id in table.archetype() {
                let mut label = OwnString::new_in(alloc);
                self.write_id_label_fmt(&mut label, id);
                id_labels
                    .try_push(Value::Text(label))
                    .map_err(|r| ReflectError::Alloc(r.why))?;
            }
            let _ = aobj.insert(
                OwnString::try_from_str_in("components", alloc)?,
                Value::List(id_labels),
            );
            let _ = aobj.insert(
                OwnString::try_from_str_in("entity_count", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(table.len()).unwrap_or(u64::MAX))),
            );
            let _ = aobj.insert(
                OwnString::try_from_str_in("column_count", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(table.column_count()).unwrap_or(u64::MAX))),
            );
            let _ = aobj.insert(
                OwnString::try_from_str_in("add_edges", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(table.add_edge_count()).unwrap_or(u64::MAX))),
            );
            let _ = aobj.insert(
                OwnString::try_from_str_in("remove_edges", alloc)?,
                Value::Int(Int::from_u64(
                    u64::try_from(table.remove_edge_count()).unwrap_or(u64::MAX),
                )),
            );
            archetypes.try_push(Value::Map(aobj)).map_err(|r| ReflectError::Alloc(r.why))?;
        }

        let mut root = Map::new_in(alloc);
        let _ = root.insert(OwnString::try_from_str_in("stats", alloc)?, Value::Map(stats));
        let _ = root.insert(OwnString::try_from_str_in("components", alloc)?, Value::List(comps));
        let _ = root.insert(
            OwnString::try_from_str_in("archetypes", alloc)?,
            Value::List(archetypes),
        );
        let _ = root.insert(OwnString::try_from_str_in("entities", alloc)?, Value::List(entities));
        let _ = root.insert(OwnString::try_from_str_in("prefabs", alloc)?, Value::List(prefabs));
        Ok(Value::Map(root))
    }

    fn format_entity_label<'b>(
        &self,
        entity: Entity,
        alloc: Alloc<'b>,
    ) -> Result<OwnString<Alloc<'b>>, AllocFailure> {
        if let Some(name) = self.entity_name(entity) {
            OwnString::try_from_str_in(name, alloc)
        } else {
            let mut out = OwnString::new_in(alloc);
            let _ = write!(out, "{entity}");
            Ok(out)
        }
    }

    // -------------------------------------------------------------------------
    // Deterministic Tabular Snapshot & Structural Invariant Verification
    // -------------------------------------------------------------------------

    pub fn snapshot_tab(&self) -> Result<CapString, EcsError> using alloc: Alloc<'_> {
        let mut out = guard(CapString::new(), alloc);
        let mut total_pairs = 0usize;
        let mut total_tags = 0usize;
        for table in self.tables.as_slice() {
            if table.is_empty() {
                continue;
            }
            for &id in table.archetype() {
                match id {
                    Id::Component(_) => {}
                    Id::Tag(_) => total_tags = total_tags.saturating_add(table.len()),
                    Id::Pair(_, _) => total_pairs = total_pairs.saturating_add(table.len()),
                }
            }
        }

        {
            let mut w = CapStringWriter::new(&mut out.0, alloc);
            let _ = writeln!(
                w,
                "# blaze-ecs snapshot\nentities_live\t{}\ntables\t{}\ncomponents\t{}\nobservers\t{}\ntags_attached\t{}\npairs_attached\t{}",
                self.live_count,
                self.tables.len(),
                self.components.len(),
                self.observers.len(),
                total_tags,
                total_pairs,
            );
            let _ = writeln!(w, "\n## components\nid\tname\tschema_id\tcopyable");
            for meta in self.components.as_slice() {
                match meta.schema_id {
                    Some(sid) => {
                        let _ = writeln!(
                            w,
                            "{}\t{}\t0x{:016x}\t{}",
                            meta.id.0,
                            meta.name(),
                            sid,
                            meta.can_copy
                        );
                    }
                    None => {
                        let _ = writeln!(w, "{}\t{}\t-\t{}", meta.id.0, meta.name(), meta.can_copy);
                    }
                }
            }
            let _ = writeln!(
                w,
                "\n## archetypes\ntable\tentities\tcolumns\tadd_edges\tremove_edges\tarchetype"
            );
            for table in self.tables.as_slice() {
                let _ = write!(
                    w,
                    "{}\t{}\t{}\t{}\t{}\t[",
                    table.id().0,
                    table.len(),
                    table.column_count(),
                    table.add_edge_count(),
                    table.remove_edge_count(),
                );
                for (idx, &id) in table.archetype().iter().enumerate() {
                    if idx > 0 {
                        let _ = write!(w, ", ");
                    }
                    self.write_id_label_fmt(&mut w, id);
                }
                let _ = writeln!(w, "]");
            }
            w.finish()?;
        }
        Ok(dismiss(out))
    }

    fn write_id_label_fmt<W: core::fmt::Write>(&self, out: &mut W, id: Id) {
        match id {
            Id::Component(cid) => {
                if let Some(meta) = self.component_meta(cid) {
                    let _ = write!(out, "{}", meta.name());
                } else {
                    let _ = write!(out, "Comp#{}", cid.0);
                }
            }
            Id::Tag(e) => {
                if let Some(name) = self.entity_name(e) {
                    let _ = write!(out, "#{name}");
                } else {
                    let _ = write!(out, "#{e}");
                }
            }
            Id::Pair(rel, target) => {
                let _ = write!(out, "(");
                if let Some(name) = self.entity_name(rel) {
                    let _ = write!(out, "{name}");
                } else {
                    let _ = write!(out, "{rel}");
                }
                let _ = write!(out, ", ");
                if let Some(name) = self.entity_name(target) {
                    let _ = write!(out, "{name}");
                } else {
                    let _ = write!(out, "{target}");
                }
                let _ = write!(out, ")");
            }
        }
    }

    /// Check internal bijection and column-alignment invariants across all slots and tables.
    pub fn verify_invariants(&self) -> Result<(), EcsError> {
        let mut live_seen = 0usize;
        for (slot_idx, slot) in self.slots.as_slice().iter().enumerate() {
            if !slot.alive {
                continue;
            }
            live_seen += 1;
            let raw_slot = usize_to_u32(slot_idx).ok_or(EcsError::EntityCapacityExceeded)?;
            let expected = Entity::from_parts(raw_slot, slot.generation);
            let tbl = self.table(slot.table_id)?;
            let actual = tbl.entities().get(slot.row).copied().ok_or(EcsError::RowOutOfBounds {
                table: slot.table_id,
                row: slot.row,
                len: tbl.len(),
            })?;
            if actual != expected {
                return Err(EcsError::RowOutOfBounds {
                    table: slot.table_id,
                    row: slot.row,
                    len: tbl.len(),
                });
            }
        }
        if live_seen != self.live_count {
            return Err(EcsError::EntityCapacityExceeded);
        }

        let mut table_entities_total = 0usize;
        for table in self.tables.as_slice() {
            table_entities_total += table.len();
            let arch = table.archetype();
            for pair in arch.windows(2) {
                if let [a, b] = *pair {
                    if a >= b {
                        return Err(EcsError::InvalidTable(table.id()));
                    }
                }
            }
            for col in table.columns.as_slice() {
                if col.col.len() != table.len() {
                    return Err(EcsError::RowOutOfBounds {
                        table: table.id(),
                        row: col.col.len(),
                        len: table.len(),
                    });
                }
            }
            for (row, &entity) in table.entities().iter().enumerate() {
                let slot = self.live_slot(entity)?;
                if slot.table_id != table.id() || slot.row != row {
                    return Err(EcsError::RowOutOfBounds {
                        table: table.id(),
                        row,
                        len: table.len(),
                    });
                }
            }
        }
        if table_entities_total != self.live_count {
            return Err(EcsError::EntityCapacityExceeded);
        }
        Ok(())
    }
}

impl<'a> DropWith<Alloc<'a>> for World<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self {
            slots,
            free_slots,
            names,
            components,
            component_by_type,
            tag_by_type,
            relation_by_type,
            prefab_by_type,
            tables,
            table_by_archetype,
            observers,
            monitors,
            children_index,
            parent_children_index,
            isa_dependents,
            sparse_tags,
            sparse_pairs,
            sparse_components,
            pair_data,
            pair_rel_by_comp,
            one_of_scope,
            with_rules,
            on_delete_target_policy,
            slot_meta,
            resolved_slots,
            tree_spawners,
            template_rules,
            active_template_bindings,
            defer,
            ..
        } = self;
        defer.drop_with(cx);
        template_rules.drop_with_alloc_elems(cx);
        drop_flatmap_linear_val(active_template_bindings, cx);
        drop_flatmap_linear_val(tree_spawners, cx);
        drop_flatmap_linear_key(resolved_slots, cx);
        drop_flatmap_linear_val(slot_meta, cx);
        on_delete_target_policy.drop_with(cx);
        drop_flatmap_linear_val(with_rules, cx);
        one_of_scope.drop_with(cx);
        pair_rel_by_comp.drop_with(cx);
        pair_data.drop_with(cx);
        sparse_components.drop_with(cx);
        drop_flatmap_linear_val(sparse_pairs, cx);
        drop_flatmap_linear_val(sparse_tags, cx);
        drop_flatmap_linear_val(isa_dependents, cx);
        drop_flatmap_linear_val(parent_children_index, cx);
        drop_flatmap_linear_val(children_index, cx);
        monitors.drop_with_alloc_elems(cx);
        observers.drop_with_alloc_elems(cx);
        drop_flatmap_linear_key(table_by_archetype, cx);
        tables.drop_with_alloc_elems(cx);
        prefab_by_type.drop_with(cx);
        relation_by_type.drop_with(cx);
        tag_by_type.drop_with(cx);
        component_by_type.drop_with(cx);
        components.drop_with_alloc_elems(cx);
        drop_flatmap_linear_key(names, cx);
        free_slots.drop_with(cx);
        slots.drop_with_alloc_elems(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for World<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self {
            slots,
            free_slots,
            names,
            components,
            component_by_type,
            tag_by_type,
            relation_by_type,
            prefab_by_type,
            tables,
            table_by_archetype,
            observers,
            monitors,
            children_index,
            parent_children_index,
            isa_dependents,
            sparse_tags,
            sparse_pairs,
            sparse_components,
            pair_data,
            pair_rel_by_comp,
            one_of_scope,
            with_rules,
            on_delete_target_policy,
            slot_meta,
            resolved_slots,
            tree_spawners,
            template_rules,
            active_template_bindings,
            defer,
            ..
        } = self;
        defer.drop_with(cx);
        template_rules.drop_in_bump_each(cx);
        bump_flatmap_linear_val(active_template_bindings, cx);
        bump_flatmap_linear_val(tree_spawners, cx);
        bump_flatmap_linear_key(resolved_slots, cx);
        bump_flatmap_linear_val(slot_meta, cx);
        on_delete_target_policy.drop_with(cx);
        bump_flatmap_linear_val(with_rules, cx);
        one_of_scope.drop_with(cx);
        pair_rel_by_comp.drop_with(cx);
        pair_data.drop_with(cx);
        sparse_components.drop_with(cx);
        bump_flatmap_linear_val(sparse_pairs, cx);
        bump_flatmap_linear_val(sparse_tags, cx);
        bump_flatmap_linear_val(isa_dependents, cx);
        bump_flatmap_linear_val(parent_children_index, cx);
        bump_flatmap_linear_val(children_index, cx);
        monitors.drop_in_bump_each(cx);
        observers.drop_in_bump_each(cx);
        bump_flatmap_linear_key(table_by_archetype, cx);
        tables.drop_in_bump_each(cx);
        prefab_by_type.drop_with(cx);
        relation_by_type.drop_with(cx);
        tag_by_type.drop_with(cx);
        component_by_type.drop_with(cx);
        components.drop_in_bump_each(cx);
        bump_flatmap_linear_key(names, cx);
        free_slots.drop_with(cx);
        slots.drop_in_bump_each(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for World<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self {
            slots,
            free_slots,
            names,
            components,
            component_by_type,
            tag_by_type,
            relation_by_type,
            prefab_by_type,
            tables,
            table_by_archetype,
            observers,
            monitors,
            children_index,
            parent_children_index,
            isa_dependents,
            sparse_tags,
            sparse_pairs,
            sparse_components,
            pair_data,
            pair_rel_by_comp,
            one_of_scope,
            with_rules,
            on_delete_target_policy,
            slot_meta,
            resolved_slots,
            tree_spawners,
            template_rules,
            active_template_bindings,
            defer,
            ..
        } = self;
        defer.drop_with(cx);
        template_rules.drop_in_bump_each(cx);
        bump_flatmap_linear_val(active_template_bindings, cx);
        bump_flatmap_linear_val(tree_spawners, cx);
        bump_flatmap_linear_key(resolved_slots, cx);
        bump_flatmap_linear_val(slot_meta, cx);
        on_delete_target_policy.drop_with(cx);
        bump_flatmap_linear_val(with_rules, cx);
        one_of_scope.drop_with(cx);
        pair_rel_by_comp.drop_with(cx);
        pair_data.drop_with(cx);
        sparse_components.drop_with(cx);
        bump_flatmap_linear_val(sparse_pairs, cx);
        bump_flatmap_linear_val(sparse_tags, cx);
        bump_flatmap_linear_val(isa_dependents, cx);
        bump_flatmap_linear_val(parent_children_index, cx);
        bump_flatmap_linear_val(children_index, cx);
        monitors.drop_in_bump_each(cx);
        observers.drop_in_bump_each(cx);
        bump_flatmap_linear_key(table_by_archetype, cx);
        tables.drop_in_bump_each(cx);
        prefab_by_type.drop_with(cx);
        relation_by_type.drop_with(cx);
        tag_by_type.drop_with(cx);
        component_by_type.drop_with(cx);
        components.drop_in_bump_each(cx);
        bump_flatmap_linear_key(names, cx);
        free_slots.drop_with(cx);
        slots.drop_in_bump_each(cx);
    }
}

#[inline]
fn table_has_all_components(table: &Table<'_>, cids: &[ComponentId]) -> bool {
    for &cid in cids {
        if !table.has_id(Id::Component(cid)) {
            return false;
        }
    }
    true
}
