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
    self, FlatMap as CapFlatMap, FlatSet as CapFlatSet, String as CapString,
};
use blaze_own::{
    Alloc, AllocFailure, Box as OwnBox, DropWith, String as OwnString, Vec as OwnVec,
    replace_linear, swap_linear, take_option,
};

use super::column::{
    AnyColumn, AnySparseColumn, ComponentMeta, SnapshotCodec, TypedColumn, downcast_sparse,
    downcast_sparse_mut, downcast_typed_mut, enable_codec_any, enable_codec_sparse_any, enable_copy_any,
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
    CapStringWriter, dismiss, dismiss_in, flatmap_get_mut, flatmap_iter_mut,
    flatmap_pop_last, flatmap_remove_entry, get_two_mut, guard, guard_flatmap_linear_key, guard_in,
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

// Removing a storage trait does not migrate previously attached pairs.
// Keep the sparse bit in the same word as the live/pair discriminant.
#[derive(Clone, Copy)]
enum SlotState {
    Dead,
    Live { has_sparse_pairs: bool },
    Pair { component: ComponentId, has_sparse_pairs: bool },
}

impl SlotState {
    fn alive(self) -> bool {
        !matches!(self, Self::Dead)
    }

    fn pair_component(self) -> Option<ComponentId> {
        match self {
            Self::Dead | Self::Live { .. } => None,
            Self::Pair { component, .. } => Some(component),
        }
    }

    fn has_sparse_pairs(self) -> bool {
        match self {
            Self::Dead => false,
            Self::Live { has_sparse_pairs } | Self::Pair { has_sparse_pairs, .. } => has_sparse_pairs,
        }
    }
}

#[blaze::linear]
struct EntitySlot {
    name: Option<CapString>,
    row: usize,
    state: SlotState,
    generation: u32,
    table_id: TableId,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SlotState>() == 8);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<EntitySlot>() == 48);

impl<C: crate::guarded::Release> DropWith<C> for EntitySlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { name, .. } = self;
        if let Some(text) = name {
            cx.buffer(text.into_bytes());
        }
    }
}

/// Internal options bundle for [`World::register_component_inner`] (eliminates argument sprawl).
struct ComponentRegisterOpts {
    schema_id: Option<u64>,
    enable_copy_col: Option<fn(&mut dyn AnyColumn)>,
    enable_reflect_col: Option<fn(&mut dyn AnyColumn)>,
    enable_codec_col: Option<fn(&mut dyn AnyColumn)>,
    enable_copy_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    enable_reflect_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    enable_codec_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    type_reflect: Option<&'static TypeReflect>,
    schema_fn: Option<for<'b> fn(Alloc<'b>) -> Result<Value<Alloc<'b>>, AllocFailure>>,
    validate_value_fn: Option<for<'b> fn(&Value<Alloc<'b>>, Alloc<'b>) -> Result<(), ReflectError>>,
    is_sparse: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ComponentRegisterOpts>() == 96);

impl ComponentRegisterOpts {
    const fn plain() -> Self {
        Self {
            schema_id: None,
            is_sparse: false,
            enable_copy_col: None,
            enable_reflect_col: None,
            enable_codec_col: None,
            enable_copy_sparse: None,
            enable_reflect_sparse: None,
            enable_codec_sparse: None,
            type_reflect: None,
            schema_fn: None,
            validate_value_fn: None,
        }
    }

    fn reflected<T: ReflectComponent + 'static>() -> Self {
        let mut opts = Self::plain();
        opts.enable_reflect_col = Some(enable_reflect_any::<T>);
        opts.enable_reflect_sparse = Some(enable_reflect_sparse_any::<T>);
        opts.type_reflect = T::type_reflect();
        opts.schema_fn = Some(schema_bridge::<T>);
        opts.validate_value_fn = Some(validate_reflected_value::<T>);
        opts
    }

    fn with_copy<T: Copy + 'static>(mut self) -> Self {
        self.enable_copy_col = Some(|col| enable_copy_any::<T>(col));
        self.enable_copy_sparse = Some(|col| enable_copy_sparse_any::<T>(col));
        self
    }
}

fn schema_bridge<'b, T: ReflectComponent>(
    alloc: Alloc<'b>,
) -> Result<Value<Alloc<'b>>, AllocFailure> {
    with alloc = alloc { T::schema() }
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

impl<C: crate::guarded::Release> DropWith<C> for SlotKey {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { name, .. } = self;
        cx.buffer(name.into_bytes());
    }
}

/// Complete Flecs 4.2 archetype Entity-Component-System world with zero `<A: Allocator>` generics
/// and zero stored allocator bytes on all containers (`using alloc: Alloc<'a>` + `DropWith`).
#[blaze::linear]
pub struct World<'a> {
    builtins: Builtins,
    slots: cap::Vec<EntitySlot>,
    free_slots: cap::Vec<u32>,
    names: CapFlatMap<CapString, Entity>,
    components: cap::Vec<ComponentMeta>,
    component_by_type: blaze_own::cap::BTreeMap<TypeId, ComponentId>,
    components_by_name: cap::Vec<ComponentId>,
    tag_by_type: CapFlatMap<TypeId, Entity>,
    relation_by_type: CapFlatMap<TypeId, Entity>,
    prefab_by_type: CapFlatMap<TypeId, Entity>,
    tables: cap::Vec<Table<'a>>,
    /// A successful restore replaces the timeline used by cached change filters.
    pub(crate) restore_epoch: u64,
    table_by_archetype: CapFlatMap<ArchetypeKey, TableId>,
    observers: cap::Vec<Observer<'a>>,
    // Append-only registration order within each exact or wildcard filter.
    observer_by_filter: blaze_own::cap::BTreeMap<(EventKind, Id, ObserverId), ()>,
    monitors: cap::Vec<Monitor<'a>>,
    /// Monotonic world change tick (`1`-based) for O(Δ) `Changed<T>` tracking.
    tick: u64,
    /// Monotonic structure epoch bumped on prefab/slot mutations to invalidate cached `TreeSpawner`s.
    structure_epoch: u64,
    /// Cumulative archetype table moves (proves 0 moves for `Sparse`, `DontFragment`, `CanToggle`, `Union`).
    archetype_moves: u64,
    /// Maintained O(1) reverse index for `(ChildOf, parent)` in deterministic insertion order.
    children_index: CapFlatMap<Entity, cap::Vec<Entity>>,
    /// Maintained O(1) reverse index for Flecs 4.2 `Parent(parent)` children.
    parent_children_index: CapFlatMap<Entity, cap::Vec<Entity>>,
    /// Maintained O(1) reverse index for `(IsA, prefab)` dependents.
    isa_dependents: CapFlatMap<Entity, cap::Vec<Entity>>,
    /// Flecs 4.2 `DontFragment` sparse tag storage (`tag_entity -> set of entities`).
    sparse_tags: CapFlatMap<Entity, CapFlatSet<Entity>>,
    /// Flecs 4.2 `DontFragment` / `Union` sparse pair storage (`(entity, rel) -> targets`).
    sparse_pairs: CapFlatMap<(Entity, Entity), cap::Vec<Entity>>,
    /// Flecs 4.2 `Sparse` out-of-table component storage (`cid -> SparseColumn<T>`).
    sparse_components: CapFlatMap<ComponentId, OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>>>,
    /// Flecs 4.2 data-bearing `(Component, Target)` pair storage.
    pair_data: CapFlatMap<(ComponentId, Entity), OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>>>,
    /// Canonical relation entity backing each data-bearing pair component `ComponentId`.
    pair_rel_by_comp: CapFlatMap<ComponentId, Entity>,
    /// Flecs 4.2 `OneOf` target-parent scope per relation (`rel -> required_parent`).
    one_of_scope: CapFlatMap<Entity, Entity>,
    /// Flecs 4.2 `With` automatic attachment rules (`trigger_id -> required_ids`).
    with_rules: CapFlatMap<Id, cap::Vec<Id>>,

    /// Flecs 4.2 prefab slot metadata (`prefab_child -> (slot_owner_prefab, slot_name)`).
    slot_meta: CapFlatMap<Entity, SlotKey>,
    /// Resolved slot lookup (`(owner_prefab_or_instance, slot_name) -> child_entity`).
    resolved_slots: CapFlatMap<SlotKey, Entity>,
    /// Cached compiled `TreeSpawner`s keyed by `root_prefab`.
    tree_spawners: CapFlatMap<Entity, TreeSpawner>,
    /// Registered reactive template rules (`template_prefab`, `prop_cid`, `slot_name`, `applier`).
    template_rules: cap::Vec<TemplateBindingRule<'a>>,
    /// Active reactive template links per live instantiated root entity.
    active_template_bindings: CapFlatMap<Entity, cap::Vec<ActiveTemplateBinding>>,
    /// Flecs 4.2 explicit nested deferral command queue.
    defer: DeferQueue<'a>,
    live_count: usize,
    #[cfg(test)]
    plant_skip_swap_row_update: bool,
}

// Declaration order fixes the entity IDs assigned during bootstrap.
impl<'a> World<'a> {
    const EMPTY_BUILTINS: Builtins = Builtins {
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

    fn spawn_builtins(&mut self) -> Result<Builtins, EcsError> using alloc: Alloc<'_> {
        Ok(Builtins {
            child_of: self.spawn_named("ChildOf")?,
            is_a: self.spawn_named("IsA")?,
            prefab: self.spawn_named("Prefab")?,
            wildcard: self.spawn_named("Wildcard")?,
            any: self.spawn_named("Any")?,
            exclusive: self.spawn_named("Exclusive")?,
            transitive: self.spawn_named("Transitive")?,
            symmetric: self.spawn_named("Symmetric")?,
            on_delete_cascade: self.spawn_named("OnDeleteCascade")?,
            dont_fragment: self.spawn_named("DontFragment")?,
            ordered_children: self.spawn_named("OrderedChildren")?,
            traversable: self.spawn_named("Traversable")?,
            acyclic: self.spawn_named("Acyclic")?,
            slot_of: self.spawn_named("SlotOf")?,
            sparse: self.spawn_named("Sparse")?,
            can_toggle: self.spawn_named("CanToggle")?,
            one_of: self.spawn_named("OneOf")?,
            union_rel: self.spawn_named("Union")?,
            with_trait: self.spawn_named("With")?,
            on_delete_target: self.spawn_named("OnDeleteTarget")?,
            remove_policy: self.spawn_named("Remove")?,
            delete_policy: self.spawn_named("Delete")?,
            panic_policy: self.spawn_named("Panic")?,
            on_instantiate: self.spawn_named("OnInstantiate")?,
            inst_copy: self.spawn_named("Copy")?,
            inst_inherit: self.spawn_named("Inherit")?,
            inst_dont_inherit: self.spawn_named("DontInherit")?,
        })
    }

    /// Built-in `ChildOf` entity.
    #[inline]
    pub fn child_of(&self) -> Entity {
        self.builtins.child_of
    }

    /// Built-in `IsA` entity.
    #[inline]
    pub fn is_a(&self) -> Entity {
        self.builtins.is_a
    }

    /// Built-in `Prefab` entity.
    #[inline]
    pub fn prefab(&self) -> Entity {
        self.builtins.prefab
    }

    /// Built-in `Wildcard` entity.
    #[inline]
    pub fn wildcard(&self) -> Entity {
        self.builtins.wildcard
    }

    /// Built-in `Any` entity.
    #[inline]
    pub fn any(&self) -> Entity {
        self.builtins.any
    }

    /// Built-in `Exclusive` entity.
    #[inline]
    pub fn exclusive(&self) -> Entity {
        self.builtins.exclusive
    }

    /// Built-in `Transitive` entity.
    #[inline]
    pub fn transitive(&self) -> Entity {
        self.builtins.transitive
    }

    /// Built-in `Symmetric` entity.
    #[inline]
    pub fn symmetric(&self) -> Entity {
        self.builtins.symmetric
    }

    /// Built-in `OnDeleteCascade` entity.
    #[inline]
    pub fn on_delete_cascade(&self) -> Entity {
        self.builtins.on_delete_cascade
    }

    /// Built-in `DontFragment` entity.
    #[inline]
    pub fn dont_fragment(&self) -> Entity {
        self.builtins.dont_fragment
    }

    /// Built-in `OrderedChildren` entity.
    #[inline]
    pub fn ordered_children(&self) -> Entity {
        self.builtins.ordered_children
    }

    /// Built-in `Traversable` entity.
    #[inline]
    pub fn traversable(&self) -> Entity {
        self.builtins.traversable
    }

    /// Built-in `Acyclic` entity.
    #[inline]
    pub fn acyclic(&self) -> Entity {
        self.builtins.acyclic
    }

    /// Built-in `SlotOf` entity.
    #[inline]
    pub fn slot_of(&self) -> Entity {
        self.builtins.slot_of
    }

    /// Built-in `Sparse` entity.
    #[inline]
    pub fn sparse_trait(&self) -> Entity {
        self.builtins.sparse
    }

    /// Built-in `CanToggle` entity.
    #[inline]
    pub fn can_toggle_trait(&self) -> Entity {
        self.builtins.can_toggle
    }

    /// Built-in `OneOf` entity.
    #[inline]
    pub fn one_of(&self) -> Entity {
        self.builtins.one_of
    }

    /// Built-in `Union` entity.
    #[inline]
    pub fn union_rel(&self) -> Entity {
        self.builtins.union_rel
    }

    /// Built-in `With` entity.
    #[inline]
    pub fn with_trait(&self) -> Entity {
        self.builtins.with_trait
    }

    /// Built-in `OnDeleteTarget` entity.
    #[inline]
    pub fn on_delete_target(&self) -> Entity {
        self.builtins.on_delete_target
    }
}

impl<'a> World<'a> {
    /// Create a new Flecs 4.2 ECS world with all built-in relation/trait entities.
    pub fn new() -> Result<Self, EcsError> using alloc: Alloc<'a> {
        let mut tables = guard_vec_linear(cap::Vec::<Table<'a>>::new(), alloc);
        let empty_table = Table::new(TableId(0), cap::Vec::new(), &[])?;
        push_linear_in(&mut tables.0, empty_table)?;

        let mut table_by_archetype =
            guard_flatmap_linear_key(CapFlatMap::<ArchetypeKey, TableId>::new(), alloc);
        let _ = insert_linear_key(&mut table_by_archetype.0, ArchetypeKey(cap::Vec::new()), TableId(0))?;

        let mut world = guard_in(
            Self {
                builtins: Self::EMPTY_BUILTINS,
                slots: cap::Vec::new(),
                free_slots: cap::Vec::new(),
                names: CapFlatMap::new(),
                components: cap::Vec::new(),
                component_by_type: blaze_own::cap::BTreeMap::new(),
                components_by_name: cap::Vec::new(),
                tag_by_type: CapFlatMap::new(),
                relation_by_type: CapFlatMap::new(),
                prefab_by_type: CapFlatMap::new(),
                tables: dismiss_in(tables),
                table_by_archetype: dismiss_in(table_by_archetype),
                observers: cap::Vec::new(),
                observer_by_filter: blaze_own::cap::BTreeMap::new(),
                monitors: cap::Vec::new(),
                tick: 1,
                structure_epoch: 1,
                restore_epoch: 0,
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

                slot_meta: CapFlatMap::new(),
                resolved_slots: CapFlatMap::new(),
                tree_spawners: CapFlatMap::new(),
                template_rules: cap::Vec::new(),
                active_template_bindings: CapFlatMap::new(),
                defer: DeferQueue::new(),
                live_count: 0,
                #[cfg(test)]
                plant_skip_swap_row_update: false,
            },
            alloc,
        );

        let w = &mut world.0;
        let builtins = w.spawn_builtins()?;
        w.builtins = builtins;
        let Builtins {
            child_of, is_a, exclusive, on_delete_cascade, traversable, acyclic,
            on_delete_target, on_instantiate, ..
        } = builtins;

        // Built-in relation traits (Flecs 4.2).
        w.add_tag(child_of, exclusive)?;
        w.add_tag(child_of, on_delete_cascade)?;
        w.add_tag(child_of, traversable)?;
        w.add_tag(child_of, acyclic)?;
        w.set_on_delete_target(child_of, OnDeletePolicy::Delete)?;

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
        self.tables.get(u32_to_usize(tid.0)).ok_or(EcsError::InvalidTable(tid))
    }

    #[inline]
    pub fn table_mut(&mut self, tid: TableId) -> Result<&mut Table<'a>, EcsError> {
        self.tables.get_mut_at(u32_to_usize(tid.0)).ok_or(EcsError::InvalidTable(tid))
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
        self.mark_component_toggleable::<T>()
    }

    /// Register a component with a deterministic [`SnapshotCodec`] for full binary round-trip.
    pub fn register_codec<T: SnapshotCodec>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let dense: fn(&mut dyn AnyColumn) = |col| enable_codec_any::<T>(col);
        let sparse: fn(&mut dyn AnySparseColumn) = |col| enable_codec_sparse_any::<T>(col);
        if let Some(cid) = self.component_id::<T>() {
            if let Some(meta) = self.components.get_mut_at(u32_to_usize(cid.0)) {
                meta.enable_codec_col = Some(dense);
                meta.enable_codec_sparse = Some(sparse);
            }
            for table in self.tables.as_mut_slice() {
                if let Some(idx) = table.column_index(cid) {
                    if let Some(entry) = table.columns.get_mut_at(idx) {
                        dense(entry.col.as_mut());
                    }
                }
            }
            if let Some(col) = self.sparse_components.get_mut(&cid) {
                sparse(col.as_mut());
            }
            for (&(component, _), col) in self.pair_data.iter_mut() {
                if component == cid {
                    sparse(col.as_mut());
                }
            }
            return Ok(cid);
        }
        let mut opts = ComponentRegisterOpts::plain();
        opts.enable_codec_col = Some(dense);
        opts.enable_codec_sparse = Some(sparse);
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
            .get_mut_at(u32_to_usize(cid.0))
            .ok_or(EcsError::UnknownComponent(cid))?;
        // Switching storage while dense values exist would hide them from every sparse read.
        if !meta.is_sparse && self.tables.as_slice().iter().any(|table| {
            !table.is_empty() && table.has_id(Id::Component(cid))
        }) {
            return Err(EcsError::ComponentAlreadyRegistered(cid));
        }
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
            .get_mut_at(u32_to_usize(cid.0))
            .ok_or(EcsError::UnknownComponent(cid))?;
        if meta.can_toggle {
            return Ok(());
        }
        for table in self.tables.as_mut_slice() {
            if let Some(idx) = table.column_index(cid) {
                if let Some(entry) = table.columns.get_mut_at(idx) {
                    entry.col.enable_toggle()?;
                }
            }
        }
        if let Some(col) = self.sparse_components.get_mut(&cid) {
            col.enable_toggle()?;
        }
        for (&(component, _), col) in self.pair_data.iter_mut() {
            if component == cid {
                col.enable_toggle()?;
            }
        }
        meta.can_toggle = true;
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
            .get_mut_at(u32_to_usize(cid.0))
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
        self.register_component_inner::<T>(name, ComponentRegisterOpts::reflected::<T>())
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
        let opts = ComponentRegisterOpts::reflected::<T>().with_copy::<T>();
        self.register_component_inner::<T>(name, opts)
    }

    pub fn component<T: 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(cid) = self.component_id::<T>() {
            return Ok(cid);
        }
        self.register_component::<T>(short_type_name::<T>())
    }

    fn upgrade_columns<T: 'static>(
        &mut self,
        cid: ComponentId,
        mut dense: impl FnMut(&mut TypedColumn<T>),
        mut sparse: impl FnMut(&mut dyn AnySparseColumn),
    ) -> Result<(), EcsError> {
        for table in self.tables.as_mut_slice() {
            if let Some(idx) = table.column_index(cid) {
                if let Some(entry) = table.columns.get_mut_at(idx) {
                    dense(downcast_typed_mut::<T>(entry.col.as_mut(), cid)?);
                }
            }
        }
        if let Some(col) = self.sparse_components.get_mut(&cid) {
            sparse(col.as_mut());
        }
        for (&(component, _), col) in self.pair_data.iter_mut() {
            if component == cid {
                sparse(col.as_mut());
            }
        }
        Ok(())
    }

    pub fn component_copy<T: Copy + 'static>(&mut self) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(cid) = self.component_id::<T>() {
            let needs_upgrade = self.component_meta(cid).is_some_and(|meta| !meta.can_copy);
            if needs_upgrade {
                let dense: fn(&mut dyn AnyColumn) = |col| enable_copy_any::<T>(col);
                let sparse: fn(&mut dyn AnySparseColumn) = |col| enable_copy_sparse_any::<T>(col);
                if let Some(meta) = self.components.get_mut_at(u32_to_usize(cid.0)) {
                    meta.enable_copy_col = Some(dense);
                    meta.enable_copy_sparse = Some(sparse);
                    meta.can_copy = true;
                }
                self.upgrade_columns::<T>(
                    cid,
                    |col| col.enable_copy(),
                    |col| enable_copy_sparse_any::<T>(col),
                )?;
            }
            return Ok(cid);
        }
        self.register_copy_component::<T>(short_type_name::<T>())
    }

    pub fn component_reflected<T: ReflectComponent + 'static>(
        &mut self,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(cid) = self.component_id::<T>() {
            let needs_upgrade = self.component_meta(cid).is_some_and(|meta| !meta.reflected);
            if needs_upgrade {
                if let Some(meta) = self.components.get_mut_at(u32_to_usize(cid.0)) {
                    meta.enable_reflect_col = Some(enable_reflect_any::<T>);
                    meta.enable_reflect_sparse = Some(enable_reflect_sparse_any::<T>);
                    meta.reflected = true;
                    meta.type_reflect = T::type_reflect();
                    meta.schema_fn = Some(schema_bridge::<T>);
                    meta.validate_value_fn = Some(validate_reflected_value::<T>);
                }
                self.upgrade_columns::<T>(
                    cid,
                    |col| col.enable_reflect(),
                    |col| enable_reflect_sparse_any::<T>(col),
                )?;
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
        self.register_component_inner::<T>(name, ComponentRegisterOpts::plain().with_copy::<T>())
    }

    pub fn register_copy_component_with_schema<T: Copy + 'static>(
        &mut self,
        name: &str,
        schema_id: u64,
    ) -> Result<ComponentId, EcsError>
    using alloc: Alloc<'a> {
        let mut opts = ComponentRegisterOpts::plain().with_copy::<T>();
        opts.schema_id = Some(schema_id);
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
        // Insert after equal names so lookup retains the first registration.
        let mut missing = None;
        let by_name = self.components_by_name.as_slice().partition_point(|&cid| {
            match self.component_meta(cid) {
                Some(meta) => meta.name() <= name,
                None => {
                    missing = Some(cid);
                    false
                }
            }
        });
        if let Some(cid) = missing {
            return Err(EcsError::UnknownComponent(cid));
        }
        self.components_by_name.try_reserve(1)?;
        let raw_id = usize_to_u32(self.components.len()).ok_or(EcsError::ComponentCapacityExceeded)?;
        let cid = ComponentId(raw_id);
        let owned_name = guard(CapString::try_from_str(name)?, alloc);
        let meta = ComponentMeta {
            id: cid,
            name: dismiss(owned_name),
            type_id: tid,
            size: core::mem::size_of::<T>(),
            schema_id: opts.schema_id,
            on_instantiate: OnInstantiate::Copy,
            is_sparse: opts.is_sparse,
            can_toggle: false,
            make_column: make_column_plain::<T>,
            make_sparse: make_sparse_plain::<T>,
            enable_copy_col: opts.enable_copy_col,
            enable_reflect_col: opts.enable_reflect_col,
            enable_codec_col: opts.enable_codec_col,
            enable_copy_sparse: opts.enable_copy_sparse,
            enable_reflect_sparse: opts.enable_reflect_sparse,
            enable_codec_sparse: opts.enable_codec_sparse,
            can_copy: opts.enable_copy_col.is_some(),
            reflected: opts.enable_reflect_col.is_some(),
            type_reflect: opts.type_reflect,
            schema_fn: opts.schema_fn,
            validate_value_fn: opts.validate_value_fn,
        };
        push_linear(&mut self.components, meta)?;
        if let Err(refused) = self.component_by_type.try_insert(tid, cid) {
            if let Some(meta) = self.components.pop() {
                meta.drop_with(alloc);
            }
            return Err(EcsError::Alloc(refused.why));
        }
        self.components_by_name.try_insert_shift(by_name, cid).map_err(|r| EcsError::Alloc(r.why))?;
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
        self.component_id_for(TypeId::of::<T>())
    }

    pub(crate) fn component_id_for(&self, ty: TypeId) -> Option<ComponentId> {
        self.component_by_type.get(&ty).copied()
    }

    pub fn component_id_by_name(&self, name: &str) -> Option<ComponentId> {
        self.component_ids_by_name(name).first().copied()
    }

    /// All registrations sharing this display name, in registration order.
    /// Name-based editors need a unique match before selecting a schema or writing.
    pub fn component_ids_by_name(&self, name: &str) -> &[ComponentId] {
        let ids = self.components_by_name.as_slice();
        let start = ids.partition_point(|cid| {
            self.component_meta(*cid).is_some_and(|meta| meta.name() < name)
        });
        let end = ids.partition_point(|cid| {
            self.component_meta(*cid).is_some_and(|meta| meta.name() <= name)
        });
        ids.get(start..end).unwrap_or(&[])
    }

    #[inline]
    pub fn component_meta(&self, cid: ComponentId) -> Option<&ComponentMeta> {
        self.components.get(u32_to_usize(cid.0))
    }

    #[inline]
    pub fn components(&self) -> &[ComponentMeta] {
        self.components.as_slice()
    }

    #[inline]
    pub fn entity_by_slot(&self, slot: u32) -> Option<Entity> {
        let entry = self.slots.get(u32_to_usize(slot))?;
        if entry.state.alive() { Some(Entity::from_parts(slot, entry.generation)) } else { None }
    }

    // -------------------------------------------------------------------------
    // Entity Lifecycle
    // -------------------------------------------------------------------------

    #[inline]
    pub fn is_alive(&self, entity: Entity) -> bool {
        self.live_slot(entity).is_ok()
    }

    #[inline]
    fn live_slot(&self, entity: Entity) -> Result<&EntitySlot, EcsError> {
        if entity.is_null() {
            return Err(EcsError::DeadEntity(entity));
        }
        let slot =
            self.slots.get(u32_to_usize(entity.slot())).ok_or(EcsError::DeadEntity(entity))?;
        if slot.state.alive() && slot.generation == entity.generation() {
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
            self.tables.get_mut_at(0).ok_or(EcsError::InvalidTable(TableId(0)))?;
        empty_table.entities.try_reserve(1)?;
        let row = empty_table.entities.len();
        let entity = if let Some(slot_idx) = self.free_slots.pop() {
            let slot = self
                .slots
                .get_mut_at(u32_to_usize(slot_idx))
                .ok_or(EcsError::EntityCapacityExceeded)?;
            let entity = Entity::from_parts(slot_idx, slot.generation);
            empty_table.entities.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            slot.state = SlotState::Live { has_sparse_pairs: false };
            slot.table_id = TableId(0);
            slot.row = row;
            if let Some(old_name) = take_option(&mut slot.name) {
                old_name.free();
            }
            entity
        } else {
            let slot_idx =
                usize_to_u32(self.slots.len()).ok_or(EcsError::EntityCapacityExceeded)?;
            self.slots.try_reserve(1)?;
            let generation = 1u32;
            let entity = Entity::from_parts(slot_idx, generation);
            empty_table.entities.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            push_linear(
                &mut self.slots,
                EntitySlot {
                    generation,
                    state: SlotState::Live { has_sparse_pairs: false },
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
        if let Some(slot) = self.slots.get_mut_at(u32_to_usize(entity.slot())) {
            if let Some(prev) = replace_linear(&mut slot.name, Some(dismiss(stored))) {
                prev.free();
            }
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
        let Ok(slot) = self.live_slot(entity) else { return None };
        slot.name.as_ref().map(CapString::as_str)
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
        if let Some(slot) = self.slots.get_mut_at(u32_to_usize(entity.slot())) {
            if let Some(old_name) = replace_linear(&mut slot.name, Some(dismiss(stored))) {
                if let Some((old_key, _)) = flatmap_remove_entry(&mut self.names, old_name.as_str()) {
                    old_key.free();
                }
                old_name.free();
            }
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
        let mut batch = guard(cap::Vec::<DeferredOp<'a>>::new(), alloc);
        swap_linear(&mut batch.0, &mut self.defer.ops);
        for op in batch.0.as_mut_slice() {
            match op {
                DeferredOp::SetComponent { entity, payload } => {
                    if self.is_alive(*entity) {
                        payload.apply(self, *entity)?;
                    }
                }
                DeferredOp::SetPairData { entity, target, payload } => {
                    if self.is_alive(*entity) && self.is_alive(*target) {
                        payload.apply(self, *entity, *target)?;
                    }
                }
                DeferredOp::RemoveComponent { entity, cid } => {
                    if self.is_alive(*entity) {
                        let _ = self.remove_by_id_immediate(*entity, *cid)?;
                    }
                }
                DeferredOp::AddTag { entity, tag } => {
                    if self.is_alive(*entity) && self.is_alive(*tag) {
                        self.add_tag_immediate(*entity, *tag)?;
                    }
                }
                DeferredOp::RemoveTag { entity, tag } => {
                    if self.is_alive(*entity) {
                        let _ = self.remove_tag_immediate(*entity, *tag)?;
                    }
                }
                DeferredOp::AddPair { entity, rel, target } => {
                    if self.is_alive(*entity) && self.is_alive(*rel) && self.is_alive(*target) {
                        self.add_pair_immediate(*entity, *rel, *target)?;
                    }
                }
                DeferredOp::RemovePair { entity, rel, target } => {
                    if self.is_alive(*entity) {
                        let _ = self.remove_pair_immediate(*entity, *rel, *target)?;
                    }
                }
                DeferredOp::SetParent { child, parent } => {
                    if self.is_alive(*child) && self.is_alive(*parent) {
                        self.set_parent_immediate(*child, *parent)?;
                    }
                }
                DeferredOp::RemoveParent { child } => {
                    if self.is_alive(*child) {
                        let _ = self.remove_parent_immediate(*child)?;
                    }
                }
                DeferredOp::SetEnabled { entity, cid, enabled } => {
                    if self.is_alive(*entity) {
                        self.set_enabled_by_id_immediate(*entity, *cid, *enabled)?;
                    }
                }
                DeferredOp::Despawn { entity } => {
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
            return self.defer.push(DeferredOp::SetParent { child, parent });
        }
        self.set_parent_immediate(child, parent)
    }

    fn set_parent_immediate(&mut self, child: Entity, parent: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(child)?;
        let _ = self.live_slot(parent)?;
        if child == parent || self.can_reach_via_relation(parent, self.builtins.child_of, child)? {
            return Err(EcsError::HierarchyCycle {
                entity: child,
                relation: self.builtins.child_of,
                target: parent,
            });
        }
        let depth = self.parent_depth_of(parent)?.checked_add(1)
            .ok_or(EcsError::EntityCapacityExceeded)?;

        let old_parent = self.parent_component_of(child)?;
        if old_parent == Some(parent) {
            return Ok(());
        }
        let parent_cid = self.component_copy::<Parent>()?;
        // Reserve the incoming link before touching the old one. A notification
        // may fail after the component write, so reconcile with the stored value.
        self.link_parent_child(parent, child)?;
        let result = self.store_component(child, parent_cid, Parent(parent));
        if self.parent_component_of(child)? == Some(parent) {
            if let Some(old) = old_parent {
                self.unlink_parent_child(old, child);
            }
        } else {
            self.unlink_parent_child(parent, child);
        }
        result?;
        self.set_copy_immediate(child, ParentDepth(depth))?;
        self.update_parent_subtree_depths(child, depth)?;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(())
    }

    /// Detach Flecs 4.2 `Parent` component from `child`.
    pub fn remove_parent(&mut self, child: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(child)?;
        if self.defer.is_deferred() {
            self.defer.push(DeferredOp::RemoveParent { child })?;
            return Ok(true);
        }
        self.remove_parent_immediate(child)
    }

    fn remove_parent_immediate(&mut self, child: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let Some(old_parent) = self.parent_component_of(child)? else {
            return Ok(false);
        };
        if let Some(cid) = self.component_id::<Parent>() {
            let result = self.remove_stored_component(child, cid);
            if self.parent_component_of(child)?.is_none() {
                self.unlink_parent_child(old_parent, child);
            }
            result?;
        }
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
        self.parent_children_index.get(&parent).map_or(&[], cap::Vec::as_slice)
    }

    fn link_parent_child(&mut self, parent: Entity, child: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        if let Some(list) = flatmap_get_mut(&mut self.parent_children_index, &parent) {
            // The same-parent case already returned before the write.
            list.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
            return Ok(());
        }
        let mut list = guard(cap::Vec::<Entity>::new(), alloc);
        list.0.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
        insert_linear_val(&mut self.parent_children_index, parent, dismiss(list))?;
        Ok(())
    }

    fn unlink_parent_child(&mut self, parent: Entity, child: Entity) {
        if let Some(list) = flatmap_get_mut(&mut self.parent_children_index, &parent) {
            if let Some(pos) = list.as_slice().iter().position(|&e| e == child) {
                let _: Entity = list.remove_shift(pos);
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
        let mut queue = guard(cap::Vec::<(Entity, u32)>::new(), alloc);
        queue.0.try_push((root, root_depth)).map_err(|r| EcsError::Alloc(r.why))?;
        let mut head = 0usize;
        let step_cap = self.slots.len().saturating_add(1);
        while let Some(&(node, d)) = queue.0.as_slice().get(head) {
            head += 1;
            if head > step_cap {
                return Err(EcsError::TraversalBoundExceeded { limit: step_cap });
            }
            let start = queue.0.len();
            for &ch in self.parent_children_slice(node) {
                let depth = d.checked_add(1).ok_or(EcsError::EntityCapacityExceeded)?;
                queue.0.try_push((ch, depth)).map_err(|r| EcsError::Alloc(r.why))?;
            }
            for &(ch, depth) in queue.0.as_slice().iter().skip(start) {
                self.set_copy_immediate(ch, ParentDepth(depth))?;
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
        if let Some((_, old_meta)) = flatmap_remove_entry(&mut self.slot_meta, &prefab_child) {
            old_meta.drop_with(alloc);
        }
        insert_linear_val(
            &mut self.slot_meta,
            prefab_child,
            SlotKey { owner: owner_prefab, name: dismiss(name_copy) },
        )?;
        let slot_key = SlotKey { owner: owner_prefab, name: dismiss(key_name) };
        let _ = insert_linear_key(&mut self.resolved_slots, slot_key, prefab_child)?;
        self.structure_epoch = self.structure_epoch.saturating_add(1);
        Ok(())
    }

    /// Look up the child entity bound to named slot `slot_name` on a prefab or instantiated tree
    /// root (`world.slot(instance_root, "body") -> Option<Entity>`).
    pub fn slot(&self, owner: Entity, slot_name: &str) -> Option<Entity> {
        let entries = self.resolved_slots.as_slice();
        let index = match entries.binary_search_by(|(key, _)| {
            key.owner.cmp(&owner).then_with(|| key.name.as_str().cmp(slot_name))
        }) {
            Ok(index) => index,
            Err(_) => return None,
        };
        let ent = entries.get(index)?.1;
        self.is_alive(ent).then_some(ent)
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
        if let Some((_, old)) = flatmap_remove_entry(&mut self.tree_spawners, &root_prefab) {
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
        let mut queue = guard(cap::Vec::<(Entity, Option<usize>, bool)>::new(), alloc);
        let mut node_by_ent = guard(blaze_own::cap::BTreeMap::<Entity, usize>::new(), alloc);
        let mut visited_nodes = guard(blaze_own::cap::BTreeSet::<Entity>::new(), alloc);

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
            let mut ancestors = guard(cap::Vec::<Entity>::new(), alloc);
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
        let mut nodes = guard_vec_linear(cap::Vec::<TreeNodeSpec>::new(), alloc);
        for &(prefab_node, parent_idx, use_parent_component) in queue.0.as_slice() {
            let mut copy_components = guard(cap::Vec::<(ComponentId, Entity)>::new(), alloc);
            let mut seen_comps = guard(CapFlatSet::<ComponentId>::new(), alloc);
            let mut attached = guard(blaze_own::cap::BTreeSet::<Id>::new(), alloc);
            let mut tags = guard(cap::Vec::<Entity>::new(), alloc);
            let mut pairs = guard(cap::Vec::<(Entity, Entity, Option<usize>)>::new(), alloc);

            let mut chain = guard(cap::Vec::<Entity>::new(), alloc);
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
                            if tag != self.builtins.prefab && attached.0.try_insert(id).map_err(|r| EcsError::Alloc(r.why))? {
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
                            if attached.0.try_insert(id).map_err(|r| EcsError::Alloc(r.why))? {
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

    fn collect_isa_chain(&self, start: Entity, out: &mut cap::Vec<Entity>) -> Result<(), EcsError>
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
        let mut spawned = guard(cap::Vec::<Entity>::try_with_capacity(node_count)?, alloc);
        let mut slots_map =
            guard_flatmap_linear_key(CapFlatMap::<CapString, Entity>::new(), alloc);

        // 1. Spawn every node and instantiate its `OnInstantiate::Copy` components & `(IsA, prefab_node)`.
        for node_idx in 0..node_count {
            let prefab_node = match self.tree_spawners.get(&root_prefab).and_then(|s| s.nodes.get(node_idx)) {
                Some(n) => n.prefab_node,
                None => return Err(EcsError::DeadEntity(root_prefab)),
            };
            let inst = self.instantiate(prefab_node)?;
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
                let n = sp.nodes.get(node_idx).ok_or(EcsError::DeadEntity(root_prefab))?;
                let mut t_copy = guard(cap::Vec::<Entity>::new(), alloc);
                t_copy.0.try_extend_from_slice(n.tags.as_slice())?;
                let mut p_copy = guard(cap::Vec::<(Entity, Entity, Option<usize>)>::new(), alloc);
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
        let mut isa_chain = guard(cap::Vec::<Entity>::new(), alloc);
        self.collect_isa_chain(root_prefab, &mut isa_chain.0)?;
        isa_chain.0.as_mut_slice().sort_unstable();
        let mut bindings = guard(cap::Vec::<ActiveTemplateBinding>::new(), alloc);
        for (rule_idx, rule) in self.template_rules.as_slice().iter().enumerate() {
            if isa_chain.0.as_slice().binary_search(&rule.template_prefab).is_err() {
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
            let mut to_run = guard(cap::Vec::<ActiveTemplateBinding>::new(), alloc);
            to_run.0.try_extend_from_slice(bindings.0.as_slice())?;
            insert_linear_val(&mut self.active_template_bindings, root_inst, dismiss(bindings))?;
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
            .get_mut_at(binding.rule_idx)
            .and_then(|r| r.applier.take())
        {
            Some(a) => a,
            None => return Ok(()),
        };
        let res = applier.apply(self, root, binding.target_entity);
        if let Some(rule) = self.template_rules.get_mut_at(binding.rule_idx) {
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
        let mut to_run = guard(cap::Vec::<ActiveTemplateBinding>::new(), alloc);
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
        let _ = self.live_slot(prefab)?;
        if prefab == self.builtins.wildcard || prefab == self.builtins.any {
            return Err(EcsError::InvalidWildcardUse);
        }

        let parent_cid = self.component_id::<Parent>();
        let depth_cid = self.component_id::<ParentDepth>();

        let step_cap = self.slots.len().saturating_add(1);
        let mut queue = guard(cap::Vec::<Entity>::new(), alloc);
        let mut visited = guard(CapFlatSet::<Entity>::new(), alloc);
        let mut seen_comps = guard(CapFlatSet::<ComponentId>::new(), alloc);
        let mut sources = guard(cap::Vec::<(ComponentId, TableId, usize)>::new(), alloc);
        let mut sparse_sources = guard(cap::Vec::<(ComponentId, Entity)>::new(), alloc);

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
                if Some(cid) == parent_cid || Some(cid) == depth_cid {
                    continue;
                }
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

        let is_a_pair = Id::Pair(self.builtins.is_a, prefab);
        let mut target_arch =
            guard(cap::Vec::<Id>::try_with_capacity(sources.0.len().saturating_add(1))?, alloc);
        for &(cid, _, _) in sources.0.as_slice() {
            target_arch.0.try_push(Id::Component(cid)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        target_arch.0.try_push(is_a_pair).map_err(|r| EcsError::Alloc(r.why))?;
        target_arch.0.as_mut_slice().sort_unstable();

        let dst_tid = self.find_or_create_table(dismiss(target_arch))?;

        self.table_mut(dst_tid)?.reserve_row()?;
        self.free_slots.try_reserve(1)?;
        let inst = self.spawn()?;
        let (inst_src_tid, inst_src_row) = self.entity_table(inst)?;
        let dst_row = self.table(dst_tid)?.len();
        // Until publication, the anonymous slot can be returned without notifications.
        let copied = (|| -> Result<(), EcsError> {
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
                let (src_tbl, dst_tbl) = if src_idx < dst_idx {
                    get_two_mut(&mut self.tables, src_idx, dst_idx)
                        .ok_or(EcsError::InvalidTable(dst_tid))?
                } else {
                    let (dst, src) = get_two_mut(&mut self.tables, dst_idx, src_idx)
                        .ok_or(EcsError::InvalidTable(src_tid))?;
                    (src, dst)
                };
                let s_col_idx = src_tbl.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
                let d_col_idx = dst_tbl.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
                let s_col = src_tbl.columns.as_slice().get(s_col_idx).ok_or(EcsError::MissingComponent(cid))?;
                let d_col = dst_tbl
                    .columns
                    .get_mut_at(d_col_idx)
                    .ok_or(EcsError::MissingComponent(cid))?;
                let did_copy = with alloc = alloc {
                    s_col.col.copy_row_to(src_tid, src_row, cid, d_col.col.as_mut())?
                };
                if !did_copy {
                    return Err(EcsError::ComponentTypeMismatch { component: cid });
                }
            }
            for &(cid, src_ent) in sparse_sources.0.as_slice() {
                let col = self.sparse_components.get_mut(&cid).ok_or(EcsError::MissingComponent(cid))?;
                if !col.copy_entity_to(src_ent, inst)? {
                    return Err(EcsError::ComponentTypeMismatch { component: cid });
                }
            }
            self.index_pair_added(inst, self.builtins.is_a, prefab)
        })();
        if let Err(err) = copied {
            for entry in self.table_mut(dst_tid)?.columns.as_mut_slice() {
                if entry.col.len() > dst_row {
                    entry.col.swap_remove_drop(dst_tid, dst_row)?;
                }
            }
            for &(cid, _) in sparse_sources.0.as_slice() {
                let col = self.sparse_components.get_mut(&cid).ok_or(EcsError::MissingComponent(cid))?;
                let _: bool = col.remove_entity(inst);
            }
            let _ = self.table_mut(inst_src_tid)?.swap_remove_drop_row(inst_src_row)?;
            let slot = self.slots.get_mut_at(u32_to_usize(inst.slot())).ok_or(EcsError::DeadEntity(inst))?;
            slot.state = SlotState::Dead;
            self.free_slots.try_push(inst.slot()).map_err(|r| EcsError::Alloc(r.why))?;
            self.live_count -= 1;
            return Err(err);
        }
        let moved = self.table_mut(inst_src_tid)?.swap_remove_drop_row(inst_src_row)?;
        self.table_mut(dst_tid)?.entities.try_push(inst).map_err(|r| EcsError::Alloc(r.why))?;
        self.record_move(inst, inst_src_row, dst_tid, dst_row, moved);

        self.emit_event(EventKind::OnAdd, inst, is_a_pair)?;
        for &(cid, _, _) in sources.0.as_slice() {
            self.emit_event(EventKind::OnAdd, inst, Id::Component(cid))?;
            self.emit_event(EventKind::OnSet, inst, Id::Component(cid))?;
        }
        for &(cid, _) in sparse_sources.0.as_slice() {
            self.emit_event(EventKind::OnAdd, inst, Id::Component(cid))?;
            self.emit_event(EventKind::OnSet, inst, Id::Component(cid))?;
        }
        self.evaluate_monitors_for(inst)?;
        Ok(inst)
    }

    /// Despawn `entity` (respecting `OnDeleteTarget::{Remove, Delete, Panic}`, `OnDeleteCascade`,
    /// `Parent` hierarchy cascade, `Symmetric` cleanup, `OnRemove` observers, and `Monitor::OnLeave`).
    pub fn despawn(&mut self, entity: Entity) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            return self.defer.push(DeferredOp::Despawn { entity });
        }
        self.despawn_immediate(entity)
    }

    pub(crate) fn despawn_immediate(&mut self, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        self.despawn_batch(&[entity])
    }

    // Restore has a complete deletion set. Evaluate cascades and holder policies
    // once, including all roots before deciding which holders survive.
    pub(crate) fn despawn_batch(&mut self, roots: &[Entity]) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        if roots.is_empty() {
            return Ok(());
        }
        let mut to_despawn = guard(cap::Vec::<Entity>::try_with_capacity(roots.len())?, alloc);
        let mut scheduled = guard(blaze_own::cap::BTreeSet::<Entity>::new(), alloc);
        for &entity in roots {
            self.live_slot(entity)?;
            if scheduled.0.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))? {
                to_despawn.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            }
        }

        // Index incoming deletion edges once. Keep dense edges compressed by table
        // and preserve the previous table / sparse-holder order within a target.
        let mut dense = guard(cap::Vec::<(Entity, TableId)>::new(), alloc);
        let mut sparse = guard(cap::Vec::<(Entity, Entity)>::new(), alloc);
        for table in self.tables.as_slice() {
            if !table.is_empty() {
                for &id in table.archetype() {
                    if let Id::Pair(rel, target) = id {
                        if self.relation_deletes_holders(rel) {
                            dense.0.try_push((target, table.id())).map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                }
            }
        }
        for (&(holder, rel), targets) in self.sparse_pairs.iter() {
            if self.relation_deletes_holders(rel) && self.is_alive(holder) {
                for &target in targets.as_slice() {
                    sparse.0.try_push((target, holder)).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        dense.0.as_mut_slice().sort_unstable();
        sparse.0.as_mut_slice().sort_unstable();
        let mut expanded = guard(blaze_own::cap::BTreeSet::<TableId>::new(), alloc);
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
            let edges = dense.0.as_slice();
            let start = edges.partition_point(|edge| edge.0 < target);
            for &(key, tid) in edges.iter().skip(start) {
                if key != target {
                    break;
                }
                if expanded.0.try_insert(tid).map_err(|r| EcsError::Alloc(r.why))? {
                    for &child in self.table(tid)?.entities() {
                        if scheduled.0.try_insert(child).map_err(|r| EcsError::Alloc(r.why))? {
                            to_despawn.0.try_push(child).map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                }
            }
            let edges = sparse.0.as_slice();
            let start = edges.partition_point(|edge| edge.0 < target);
            for &(key, holder) in edges.iter().skip(start) {
                if key != target {
                    break;
                }
                if scheduled.0.try_insert(holder).map_err(|r| EcsError::Alloc(r.why))? {
                    to_despawn.0.try_push(holder).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }

        // Direct deletion and every cascade must preserve the handles owned
        // by the world itself, including the backing relations of pair data.
        // World::new fills the first slots with builtins before spawning users.
        for &reserved in to_despawn.0.as_slice() {
            if self.is_reserved(reserved) {
                return Err(EcsError::ReservedEntity(reserved));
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
        let references_dead = |id: Id| match id {
            Id::Component(_) => false,
            Id::Tag(t) => scheduled.0.contains(&t),
            Id::Pair(r, t) => scheduled.0.contains(&r) || scheduled.0.contains(&t),
        };
        let mut cleanup_ids = guard(cap::Vec::<(Entity, Id)>::new(), alloc);
        for table in self.tables.as_slice() {
            if table.is_empty() {
                continue;
            }
            for &id in table.archetype() {
                if references_dead(id) {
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
        self.free_slots.try_reserve(to_despawn.0.len())?;
        for &(holder, id) in cleanup_ids.0.as_slice() {
            let _ = self.remove_id_internal(holder, id)?;
        }

        // Finish fallible delivery before pruning shared indexes. Callbacks are
        // non-reentrant, so all rows remain addressable throughout this pass.
        let mut removed_ids = guard(cap::Vec::<Id>::new(), alloc);
        for &dead in to_despawn.0.as_slice() {
            removed_ids.0.clear();
            for &id in self.entity_archetype(dead)? {
                removed_ids.0.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
            }
            for &id in removed_ids.0.as_slice() {
                self.emit_event(EventKind::OnRemove, dead, id)?;
            }
            for mon in self.monitors.as_mut_slice() {
                mon.record_transition(dead, false)?;
            }
        }

        // Pop in descending order and reinsert in ascending order. This reuses
        // the map's capacity without shifting every surviving entry on insertion.
        if self.resolved_slots.iter().any(|(k, v)| {
            scheduled.0.contains(&k.owner) || scheduled.0.contains(v)
        }) {
            let count = self.resolved_slots.len();
            let mut keys = guard_vec_linear(cap::Vec::<SlotKey>::try_with_capacity(count)?, alloc);
            let mut values = guard(cap::Vec::<Entity>::try_with_capacity(count)?, alloc);
            while let Some((k, v)) = flatmap_pop_last(&mut self.resolved_slots) {
                if scheduled.0.contains(&k.owner) || scheduled.0.contains(&v) {
                    k.drop_with(alloc);
                } else {
                    push_linear(&mut keys.0, k)?;
                    values.0.try_push(v).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
            for &value in values.0.as_slice().iter().rev() {
                let key = keys.0.pop().ok_or(EcsError::SlotNotFound { prefab: value })?;
                let _ = insert_linear_key(&mut self.resolved_slots, key, value)?;
            }
        }

        // Remove both dense and sparse dependents, preserving sibling order.
        for index in [
            &mut self.children_index,
            &mut self.parent_children_index,
            &mut self.isa_dependents,
        ] {
            index.retain(|target, children| {
                let deleted = scheduled.0.contains(target);
                if !deleted {
                    children.retain_mut(|child| !scheduled.0.contains(&*child));
                }
                if deleted || children.is_empty() {
                    replace_linear(children, cap::Vec::new()).free();
                    return false;
                }
                true
            });
        }
        for (_, set) in flatmap_iter_mut(&mut self.sparse_tags) {
            set.retain(|e| !scheduled.0.contains(e));
        }
        self.sparse_pairs.retain(|&(holder, rel), targets| {
            targets.retain_mut(|target| !scheduled.0.contains(&*target));
            if scheduled.0.contains(&holder) || scheduled.0.contains(&rel) || targets.is_empty() {
                replace_linear(targets, cap::Vec::new()).free();
                return false;
            }
            true
        });
        self.one_of_scope.retain(|rel, scope| {
            !scheduled.0.contains(rel) && !scheduled.0.contains(&*scope)
        });
        // A dead intermediate pair must not forward a With rule to a live tag.
        self.with_rules.retain(|trigger, required| {
            required.retain_mut(|id| !references_dead(*id));
            if references_dead(*trigger) || required.is_empty() {
                replace_linear(required, cap::Vec::new()).free();
                return false;
            }
            true
        });
        self.pair_data.retain(|&(_, target), _| !scheduled.0.contains(&target));
        // Probe the smaller side of each intersection. Walk backwards so
        // swap-removing a row never skips an unvisited entity.
        for col in self.sparse_components.iter_mut().map(|(_, col)| col)
            .chain(self.pair_data.iter_mut().map(|(_, col)| col))
        {
            if col.len() < to_despawn.0.len() {
                for i in (0..col.len()).rev() {
                    let holder = *col.entities().get(i)
                        .ok_or(EcsError::TraversalBoundExceeded { limit: col.entities().len() })?;
                    if scheduled.0.contains(&holder) {
                        let _: bool = col.remove_entity(holder);
                    }
                }
            } else {
                for &dead in to_despawn.0.as_slice() {
                    let _: bool = col.remove_entity(dead);
                }
            }
        }

        // Read the location again after each swap-remove.
        for &dead in to_despawn.0.as_slice() {
            let (tid, row) = self.entity_table(dead)?;
            if let Some((_, old_spawner)) = flatmap_remove_entry(&mut self.tree_spawners, &dead) {
                old_spawner.free();
            }
            if let Some((_, old_meta)) = flatmap_remove_entry(&mut self.slot_meta, &dead) {
                old_meta.drop_with(alloc);
            }
            if let Some((_, old_bind)) =
                flatmap_remove_entry(&mut self.active_template_bindings, &dead)
            {
                old_bind.free();
            }

            if let Some((_, old_tag_set)) = flatmap_remove_entry(&mut self.sparse_tags, &dead) {
                old_tag_set.free();
            }

            let moved = {
                let tbl = self.table_mut(tid)?;
                tbl.swap_remove_drop_row(row)?
            };
            if let Some(moved_entity) = moved {
                self.update_moved_row(moved_entity, row);
            }

            let slot_idx = dead.slot();
            let slot = self.slots.get_mut_at(u32_to_usize(slot_idx)).ok_or(EcsError::DeadEntity(dead))?;
            if let Some(name) = take_option(&mut slot.name) {
                if let Some((old_key, _)) = flatmap_remove_entry(&mut self.names, name.as_str()) {
                    old_key.free();
                }
                name.free();
            }
            slot.state = SlotState::Dead;
            slot.table_id = TableId(0);
            slot.row = 0;
            // The final generation permanently retires this slot. Recycling it
            // would make an ancient handle valid again.
            if let Some(next) = slot.generation.checked_add(1) {
                slot.generation = next;
                self.free_slots.try_push(slot_idx).map_err(|r| EcsError::Alloc(r.why))?;
            }
            self.live_count -= 1;
        }

        self.structure_epoch = self.structure_epoch.saturating_add(1);
        // Positive and negative terms can change for surviving holders when a
        // tag, relation or target disappears from either storage kind.
        if !self.monitors.is_empty() {
            for table in 0..self.tables.len() {
                let tid = TableId(usize_to_u32(table).ok_or(EcsError::EntityCapacityExceeded)?);
                let mut row = 0;
                while let Some(&holder) = self.table(tid)?.entities().get(row) {
                    self.evaluate_monitors_for(holder)?;
                    row += 1;
                }
            }
        }
        Ok(())
    }

    #[inline]
    fn update_moved_row(&mut self, moved_entity: Entity, new_row: usize) {
        #[cfg(test)]
        if self.plant_skip_swap_row_update {
            return;
        }
        if let Some(slot) = self.slots.get_mut_at(u32_to_usize(moved_entity.slot())) {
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
            return self.defer.push(DeferredOp::SetComponent { entity, payload });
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
            return self.defer.push(DeferredOp::SetComponent { entity, payload });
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
        if self.get::<T>(entity)?.is_some_and(|existing| *existing == value) {
            return Ok(false);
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
        if self.get::<T>(entity)?.is_some_and(|existing| *existing == value) {
            return Ok(false);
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
            // DeferredWrite resolves by TypeId when replayed. Validate the caller's id now.
            let meta = self.component_meta(cid).ok_or(EcsError::UnknownComponent(cid))?;
            if meta.type_id != TypeId::of::<T>() {
                return Err(EcsError::ComponentTypeMismatch { component: cid });
            }
            let payload = box_deferred_set(value)?;
            return self.defer.push(DeferredOp::SetComponent { entity, payload });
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
        let erased: &dyn core::any::Any = &value;
        if let Some(parent) = erased.downcast_ref::<Parent>() {
            if self.component_id::<Parent>() != Some(cid) {
                return Err(EcsError::ComponentTypeMismatch { component: cid });
            }
            return self.set_parent_immediate(entity, parent.0);
        }
        self.store_component(entity, cid, value)
    }

    fn store_component<T: 'static>(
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
                self.emit_event(EventKind::OnAdd, entity, id)?;
                self.apply_with_rules(entity, id)?;
            }
            self.emit_event(EventKind::OnSet, entity, id)?;
            self.evaluate_monitors_for(entity)?;
            self.propagate_template_prop(entity, cid)?;
            return Ok(());
        }

        let already_has = self.table(src_tid)?.has_id(id);
        if already_has {
            self.table_mut(src_tid)?.set_row_tick(cid, src_row, value, tick)?;
            self.emit_event(EventKind::OnSet, entity, id)?;
            self.propagate_template_prop(entity, cid)?;
            return Ok(());
        }

        let dst_tid = self.get_or_create_add_edge(src_tid, id)?;
        let (dst_row, moved_in_src) = self.move_entity_tables(src_tid, src_row, dst_tid)?;
        self.table_mut(dst_tid)?.push_component_tick(cid, value, tick)?;

        self.record_move(entity, src_row, dst_tid, dst_row, moved_in_src);

        self.emit_event(EventKind::OnAdd, entity, id)?;
        self.emit_event(EventKind::OnSet, entity, id)?;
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
            return self.defer.push(DeferredOp::SetEnabled { entity, cid, enabled: true });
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
            return self.defer.push(DeferredOp::SetEnabled { entity, cid, enabled: false });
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
                table.columns.get_mut_at(col_idx).ok_or(EcsError::MissingComponent(cid))?;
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
            return self.defer.push(DeferredOp::SetPairData { entity, target, payload });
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
        if let Err(err) = self.insert_sparse_pair(entity, rel_ent, target) {
            if added {
                let col = self.pair_data.get_mut(&key).ok_or(EcsError::UnknownComponent(cid))?;
                col.remove_entity(entity);
            }
            return Err(err);
        }
        if added {
            self.emit_event(EventKind::OnAdd, entity, Id::Pair(rel_ent, target))?;
        }
        self.emit_event(EventKind::OnSet, entity, Id::Pair(rel_ent, target))?;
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
        Ok(typed.get_mut_at_tick(entity, self.tick))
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
                let _: bool = self.remove_sparse_pair(entity, rel_ent, target);
                self.emit_event(EventKind::OnRemove, entity, Id::Pair(rel_ent, target))?;
            }
            self.evaluate_monitors_for(entity)?;
        }
        Ok(removed)
    }

    pub(crate) fn is_pair_relation(&self, entity: Entity) -> bool {
        self.live_slot(entity).is_ok_and(|slot| slot.state.pair_component().is_some())
    }

    /// Live builtins and backing relations for data-bearing pairs belong to the world.
    pub fn is_reserved(&self, entity: Entity) -> bool {
        self.live_slot(entity).is_ok_and(|slot| {
            u32_to_usize(entity.slot()) < Builtins::NAMES.len() || slot.state.pair_component().is_some()
        })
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
        let slot = self.slots.get_mut_at(u32_to_usize(ent.slot())).ok_or(EcsError::DeadEntity(ent))?;
        slot.state = SlotState::Pair { component: cid, has_sparse_pairs: slot.state.has_sparse_pairs() };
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
        if self.is_sparse_comp(cid) {
            if let Some(col) = self.sparse_components.get(&cid) {
                let typed = downcast_sparse::<T>(col.as_ref(), cid)?;
                for &entity in col.entities() {
                    if col.entity_changed_tick(entity) > since_tick && col.is_entity_enabled(entity)
                        && !self.has_tag(entity, self.builtins.prefab)?
                    {
                        f(entity, typed.get(entity).ok_or(EcsError::MissingComponent(cid))?);
                    }
                }
            }
            return Ok(());
        }
        let id = Id::Component(cid);
        let prefab_tag = Id::Tag(self.builtins.prefab);
        let sparse_prefabs = self.sparse_tag_members(self.builtins.prefab);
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
                    && !sparse_prefabs.is_some_and(|set| set.contains(&ent))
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
        if self.is_sparse_comp(cid) {
            let Some(col) = self.sparse_components.get(&cid) else {
                return Ok(None);
            };
            let typed = downcast_sparse::<T>(col.as_ref(), cid)?;
            return Ok(typed.get(entity));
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
        if self.is_sparse_comp(cid) {
            let Some(col) = self.sparse_components.get_mut(&cid) else {
                return Ok(None);
            };
            let typed = downcast_sparse_mut::<T>(col.as_mut(), cid)?;
            return Ok(typed.get_mut_at_tick(entity, self.tick));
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
        let mut queue = guard(cap::Vec::<Entity>::new(), alloc);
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
            self.defer.push(DeferredOp::RemoveComponent { entity, cid })?;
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
        if self.component_id::<Parent>() == Some(cid) {
            return self.remove_parent_immediate(entity);
        }
        self.remove_stored_component(entity, cid)
    }

    fn remove_stored_component(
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
                self.emit_event(EventKind::OnRemove, entity, Id::Component(cid))?;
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
        for id in [trigger, required] {
            match id {
                Id::Tag(tag) => {
                    self.live_slot(tag)?;
                }
                Id::Pair(rel, target) => {
                    self.live_slot(rel)?;
                    self.live_slot(target)?;
                }
                Id::Component(cid) => {
                    self.component_meta(cid).ok_or(EcsError::UnknownComponent(cid))?;
                }
            }
        }
        if let Some(list) = flatmap_get_mut(&mut self.with_rules, &trigger) {
            if !list.as_slice().contains(&required) {
                list.try_push(required).map_err(|r| EcsError::Alloc(r.why))?;
            }
            return Ok(());
        }
        let mut list = guard(cap::Vec::<Id>::new(), alloc);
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

        let policy_ent = match policy {
            OnDeletePolicy::Remove => self.builtins.remove_policy,
            OnDeletePolicy::Delete => self.builtins.delete_policy,
            OnDeletePolicy::Panic => self.builtins.panic_policy,
        };
        if !policy_ent.is_null() && !self.builtins.on_delete_target.is_null() {
            self.add_pair_immediate(rel, self.builtins.on_delete_target, policy_ent)?;
        }
        Ok(())
    }

    /// Inspect the active `OnDeleteTarget` policy for `rel`.
    #[inline]
    pub fn on_delete_target_of(&self, rel: Entity) -> OnDeletePolicy {
        // The pair is authoritative, including after removal and snapshot restore.
        if let Ok(Some(policy)) = self.first_relation_target(rel, self.builtins.on_delete_target) {
            if policy == self.builtins.panic_policy {
                return OnDeletePolicy::Panic;
            }
            if policy == self.builtins.delete_policy {
                return OnDeletePolicy::Delete;
            }
            if policy == self.builtins.remove_policy {
                return OnDeletePolicy::Remove;
            }
        }
        if self.entity_has_tag_raw(rel, self.builtins.on_delete_cascade) {
            OnDeletePolicy::Delete
        } else {
            OnDeletePolicy::Remove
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
        let mut queue = guard(cap::Vec::<Id>::new(), alloc);
        let mut visited = guard(blaze_own::cap::BTreeSet::<Id>::new(), alloc);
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

            match req {
                Id::Tag(tag) => {
                    if self.is_alive(tag) && !self.has_tag(entity, tag)? {
                        self.attach_tag(entity, tag, false)?;
                    }
                }
                Id::Pair(rel, tgt) => {
                    if self.is_alive(rel) && self.is_alive(tgt) && !self.has_pair(entity, rel, tgt)? {
                        self.attach_pair(entity, rel, tgt, false)?;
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
            return self.defer.push(DeferredOp::AddTag { entity, tag });
        }
        self.add_tag_immediate(entity, tag)
    }

    fn add_tag_immediate(&mut self, entity: Entity, tag: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        self.attach_tag(entity, tag, true)
    }

    // The outer With worklist already owns transitive expansion for implied attachments.
    fn attach_tag(
        &mut self,
        entity: Entity, tag: Entity,
        expand_rules: bool,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(tag)?;
        if tag == self.builtins.wildcard || tag == self.builtins.any {
            return Err(EcsError::InvalidWildcardUse);
        }
        if self.has_tag(entity, tag)? {
            return Ok(());
        }
        if tag != self.builtins.dont_fragment
            && self.entity_has_tag_raw(tag, self.builtins.dont_fragment)
        {
            let inserted = if let Some(set) = flatmap_get_mut(&mut self.sparse_tags, &tag) {
                set.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?
            } else {
                let mut set = guard(CapFlatSet::<Entity>::new(), alloc);
                let ok = set.0.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?;
                insert_linear_val(&mut self.sparse_tags, tag, dismiss(set))?;
                ok
            };
            if inserted {
                self.emit_event(EventKind::OnAdd, entity, Id::Tag(tag))?;
                if expand_rules {
                    self.apply_with_rules(entity, Id::Tag(tag))?;
                }
                self.evaluate_monitors_for(entity)?;
            }
            return Ok(());
        }
        if self.add_id_no_data(entity, Id::Tag(tag))? {
            if expand_rules {
                self.apply_with_rules(entity, Id::Tag(tag))?;
            }
            self.evaluate_monitors_for(entity)?;
        }
        Ok(())
    }

    pub fn remove_tag(&mut self, entity: Entity, tag: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.defer.is_deferred() {
            self.defer.push(DeferredOp::RemoveTag { entity, tag })?;
            return Ok(true);
        }
        self.remove_tag_immediate(entity, tag)
    }

    fn remove_tag_immediate(&mut self, entity: Entity, tag: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        if self.sparse_tags.get(&tag).is_some_and(|set| set.contains(&entity)) {
            let removed = match flatmap_get_mut(&mut self.sparse_tags, &tag) {
                Some(set) => set.remove(&entity),
                None => false,
            };
            if removed {
                self.emit_event(EventKind::OnRemove, entity, Id::Tag(tag))?;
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
        self.entity_matches_id(entity, Id::Tag(tag))
    }

    pub fn add_pair(&mut self, entity: Entity, rel: Entity, target: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let _ = self.live_slot(rel)?;
        let _ = self.live_slot(target)?;
        if self.defer.is_deferred() {
            return self.defer.push(DeferredOp::AddPair { entity, rel, target });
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
        self.attach_pair(entity, rel, target, true)
    }

    // The outer With worklist already owns transitive expansion for implied attachments.
    fn attach_pair(
        &mut self,
        entity: Entity, rel: Entity, target: Entity,
        expand_rules: bool,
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

        if self.has_pair(entity, rel, target)? {
            return Ok(());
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
        let is_symmetric = self.entity_has_tag_raw(rel, self.builtins.symmetric);
        if is_acyclic && (is_symmetric || entity == target || self.can_reach_via_relation(target, rel, entity)?) {
            return Err(EcsError::HierarchyCycle { entity, relation: rel, target });
        }

        let is_union = self.entity_has_tag_raw(rel, self.builtins.union_rel);
        let is_exclusive = is_union || self.entity_has_tag_raw(rel, self.builtins.exclusive);
        let is_sparse = is_union || self.entity_has_tag_raw(rel, self.builtins.dont_fragment);

        // Apply exclusivity at both ends before inserting a symmetric edge.
        // Earlier targets may have been attached before a storage trait changed.
        if is_exclusive {
            let old = guard(self.targets_of(entity, rel)?, alloc);
            for &previous in old.0.as_slice() {
                self.remove_pair_immediate(entity, rel, previous)?;
            }
            if is_symmetric && entity != target {
                let reverse = guard(self.targets_of(target, rel)?, alloc);
                for &previous in reverse.0.as_slice() {
                    self.remove_pair_immediate(target, rel, previous)?;
                }
            }
        }
        if is_sparse {
            if self.insert_sparse_pair(entity, rel, target)? {
                if let Err(err) = self.index_pair_added(entity, rel, target) {
                    self.remove_sparse_pair(entity, rel, target);
                    return Err(err);
                }
                self.emit_event(EventKind::OnAdd, entity, Id::Pair(rel, target))?;
                if expand_rules {
                    self.apply_with_rules(entity, Id::Pair(rel, target))?;
                }
                self.evaluate_monitors_for(entity)?;
            }
            if is_symmetric && entity != target && self.insert_sparse_pair(target, rel, entity)? {
                self.emit_event(EventKind::OnAdd, target, Id::Pair(rel, entity))?;
                self.evaluate_monitors_for(target)?;
            }
            return Ok(());
        }

        if self.add_id_no_data(entity, Id::Pair(rel, target))? {
            if rel == self.builtins.child_of || rel == self.builtins.is_a {
                self.structure_epoch = self.structure_epoch.saturating_add(1);
            }
            if expand_rules {
                self.apply_with_rules(entity, Id::Pair(rel, target))?;
            }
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
        if let Some(list) = flatmap_get_mut(&mut self.sparse_pairs, &(entity, rel)) {
            if list.as_slice().contains(&target) {
                return Ok(false);
            }
            list.try_push(target).map_err(|r| EcsError::Alloc(r.why))?;
            return Ok(true);
        }
        let mut list = guard(cap::Vec::<Entity>::new(), alloc);
        list.0.try_push(target).map_err(|r| EcsError::Alloc(r.why))?;
        let slot = self.slots.get_mut_at(u32_to_usize(rel.slot())).ok_or(EcsError::DeadEntity(rel))?;
        let sparse = match &mut slot.state {
            SlotState::Dead => return Err(EcsError::DeadEntity(rel)),
            SlotState::Live { has_sparse_pairs } | SlotState::Pair { has_sparse_pairs, .. } => {
                has_sparse_pairs
            }
        };
        insert_linear_val(&mut self.sparse_pairs, (entity, rel), dismiss(list))?;
        *sparse = true;
        Ok(true)
    }

    fn remove_sparse_pair(&mut self, entity: Entity, rel: Entity, target: Entity) -> bool {
        if let Some(list) = flatmap_get_mut(&mut self.sparse_pairs, &(entity, rel)) {
            if let Some(pos) = list.as_slice().iter().position(|&t| t == target) {
                let _: Entity = list.remove_swap(pos);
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
            self.defer.push(DeferredOp::RemovePair { entity, rel, target })?;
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
        let is_sparse = self.sparse_pairs.get(&(entity, rel))
            .is_some_and(|list| list.as_slice().contains(&target));
        if is_sparse {
            let removed = self.remove_sparse_pair(entity, rel, target);
            if removed {
                if let Some(cid) = self.live_slot(rel)?.state.pair_component() {
                    if let Some(col) = self.pair_data.get_mut(&(cid, target)) {
                        col.remove_entity(entity);
                    }
                }
                self.index_pair_removed(entity, rel, target);
                self.emit_event(EventKind::OnRemove, entity, Id::Pair(rel, target))?;
                self.evaluate_monitors_for(entity)?;
            }
            if self.entity_has_tag_raw(rel, self.builtins.symmetric)
                && entity != target
                && self.is_alive(target)
                && self.remove_sparse_pair(target, rel, entity)
            {
                self.index_pair_removed(target, rel, entity);
                self.emit_event(EventKind::OnRemove, target, Id::Pair(rel, entity))?;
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
        // A leaf cannot be an ancestor. This keeps ordinary chain construction
        // independent of depth. Both hierarchy representations can close a cycle.
        if rel == self.builtins.child_of && self.children_slice(goal).is_empty()
            && self.parent_children_slice(goal).is_empty()
        {
            return Ok(false);
        }
        if rel == self.builtins.is_a && self.isa_dependents_slice(goal).is_empty() {
            return Ok(false);
        }
        let step_cap = self.slots.len().saturating_add(1);
        let mut queue = guard(cap::Vec::<Entity>::new(), alloc);
        let mut visited = guard(blaze_own::cap::BTreeSet::<Entity>::new(), alloc);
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
            let parent = if rel == self.builtins.child_of {
                self.parent_component_of(cur)?
            } else {
                None
            };
            for next in self.relation_targets(cur, rel)?.chain(parent) {
                if next == goal {
                    return Ok(true);
                }
                if visited.0.try_insert(next).map_err(|r| EcsError::Alloc(r.why))? {
                    queue.0.try_push(next).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        Ok(false)
    }

    fn relation_targets(
        &self,
        entity: Entity,
        rel: Entity,
    ) -> Result<impl Iterator<Item = Entity> + '_, EcsError> {
        let arch = self.entity_archetype(entity)?;
        let start = arch.partition_point(|&id| id < Id::Pair(rel, Entity::NULL));
        let pairs = arch.iter().skip(start).map_while(move |&id| match id {
            Id::Pair(r, t) if r == rel => Some(t),
            Id::Component(_) | Id::Tag(_) | Id::Pair(_, _) => None,
        });
        let sparse: &[Entity] = self.sparse_pairs.get(&(entity, rel)).map_or(&[], cap::Vec::as_slice);
        Ok(pairs.chain(sparse.iter().copied().filter(move |&target| {
            arch.binary_search(&Id::Pair(rel, target)).is_err()
        })))
    }

    pub fn targets_of(&self, entity: Entity, rel: Entity) -> Result<cap::Vec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let mut out = guard(cap::Vec::<Entity>::new(), alloc);
        for target in self.relation_targets(entity, rel)? {
            out.0.try_push(target).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(dismiss(out))
    }

    pub fn set_child_order(&mut self, parent: Entity, ordered: &[Entity]) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(parent)?;
        self.add_tag(parent, self.builtins.ordered_children)?;
        let mut next = guard(cap::Vec::<Entity>::try_with_capacity(ordered.len())?, alloc);
        let mut seen = guard(blaze_own::cap::BTreeSet::<Entity>::new(), alloc);
        for &ch in ordered {
            if self.is_alive(ch)
                && self.has_pair(ch, self.builtins.child_of, parent)?
                && seen.0.try_insert(ch).map_err(|r| EcsError::Alloc(r.why))?
            {
                next.0.try_push(ch).map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        if let Some(existing) = self.children_index.get(&parent) {
            for &ch in existing.as_slice() {
                if seen.0.try_insert(ch).map_err(|r| EcsError::Alloc(r.why))? {
                    next.0.try_push(ch).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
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

    pub fn traverse_up<R: Relation>(&mut self, entity: Entity) -> Result<cap::Vec<Entity>, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.live_slot(entity)?;
        let rel = self.relation_entity::<R>()?;
        let step_cap = self.slots.len().saturating_add(1);
        let mut out = guard(cap::Vec::<Entity>::new(), alloc);
        let mut visited = guard(CapFlatSet::<Entity>::new(), alloc);
        let mut queue = guard(cap::Vec::<Entity>::new(), alloc);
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
        match self.first_relation_target(child, self.builtins.child_of)? {
            Some(parent) => Ok(Some(parent)),
            None => self.parent_component_of(child),
        }
    }

    #[inline]
    pub fn children_slice(&self, parent: Entity) -> &[Entity] {
        self.children_index.get(&parent).map_or(&[], cap::Vec::as_slice)
    }

    #[inline]
    pub fn isa_dependents_slice(&self, prefab: Entity) -> &[Entity] {
        self.isa_dependents.get(&prefab).map_or(&[], cap::Vec::as_slice)
    }

    pub fn children_of(&self, parent: Entity) -> Result<cap::Vec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let _ = self.live_slot(parent)?;
        let slice = self.children_slice(parent);
        let p_slice = self.parent_children_slice(parent);
        let mut out =
            guard(cap::Vec::<Entity>::try_with_capacity(slice.len().saturating_add(p_slice.len()))?, alloc);
        out.0.try_extend_from_slice(slice)?;
        out.0.try_extend_from_slice(p_slice)?;
        out.0.as_mut_slice().sort_unstable();
        out.0.dedup();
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

    fn singleton_entity<T: 'static>(&self) -> Option<Entity> {
        self.tag_entity_id::<T>().or_else(|| self.entity_by_name(short_type_name::<T>()))
    }

    #[inline]
    pub fn singleton<T: 'static>(&self) -> Result<Option<&T>, EcsError> {
        let Some(ent) = self.singleton_entity::<T>() else { return Ok(None) };
        self.get::<T>(ent)
    }

    #[inline]
    pub fn singleton_mut<T: 'static>(&mut self) -> Result<Option<&mut T>, EcsError> {
        let Some(ent) = self.singleton_entity::<T>() else { return Ok(None) };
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
            self.set_on_delete_target(rel, OnDeletePolicy::Delete)?;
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

        let mut chain = guard(cap::Vec::<PrefabInit>::new(), alloc);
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

    fn each_query_table<Q: QueryFetch>(
        &mut self,
        mut visit: impl FnMut(&mut Table<'a>, &[ComponentId], core::ops::Range<usize>) -> Result<(), EcsError>,
    ) -> Result<(), EcsError> {
        Q::check_conflicts(self)?;
        let Some(fetch_ids) = Q::lookup_ids(self) else {
            return Ok(());
        };
        let ids = fetch_ids.as_slice();
        let prefab_tag = self.builtins.prefab;
        let sparse_prefabs = self.sparse_tags.get(&prefab_tag);
        for table in self.tables.as_mut_slice() {
            if table.is_empty() || table.has_id(Id::Tag(prefab_tag)) {
                continue;
            }
            if !table_has_all_components(table, ids) {
                continue;
            }
            let end = table.len();
            let mut start = 0;
            if let Some(set) = sparse_prefabs {
                for row in 0..end {
                    let entity = table.entities().get(row).ok_or(EcsError::RowOutOfBounds {
                        table: table.id(), row, len: table.len(),
                    })?;
                    if set.contains(entity) {
                        if start < row {
                            visit(table, ids, start..row)?;
                        }
                        start = row + 1;
                    }
                }
            }
            if start < end {
                visit(table, ids, start..end)?;
            }
        }
        Ok(())
    }

    pub fn each<Q: QueryFetch>(
        &mut self,
        mut f: impl for<'r> FnMut(Q::Item<'r>),
    ) -> Result<(), EcsError> {
        self.each_with_entity::<Q>(|_, item| f(item))
    }

    pub fn each_chunk<Q: QueryFetch>(
        &mut self,
        mut f: impl for<'r> FnMut(Q::Chunk<'r>),
    ) -> Result<(), EcsError> {
        self.each_query_table::<Q>(|table, ids, range| Q::for_each_chunk_in_table_range(table, ids, range, &mut f))
    }

    pub fn each_with_entity<Q: QueryFetch>(
        &mut self,
        mut f: impl for<'r> FnMut(Entity, Q::Item<'r>),
    ) -> Result<(), EcsError> {
        self.each_query_table::<Q>(|table, ids, range| {
            Q::for_each_with_row_in_table_range(table, ids, range, &mut |_, ent, item| f(ent, item))
        })
    }

    pub(crate) fn sparse_tag_members(&self, tag: Entity) -> Option<&CapFlatSet<Entity>> {
        self.sparse_tags.get(&tag)
    }

    pub(crate) fn is_sparse_rel(&self, rel: Entity) -> bool {
        self.live_slot(rel).is_ok_and(|slot| slot.state.has_sparse_pairs())
            || self.entity_has_tag_raw(rel, self.builtins.dont_fragment)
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

    fn is_row_term(&self, term: QueryTerm) -> bool {
        let id = match term {
            QueryTerm::With(id) | QueryTerm::Without(id) => id,
        };
        match id {
            Id::Tag(t) => self.sparse_tags.contains_key(&t),
            Id::Component(cid) => self.component_meta(cid).is_some_and(|m| m.is_sparse || m.can_toggle),
            Id::Pair(r, _) => {
                r == self.builtins.wildcard || r == self.builtins.any || self.is_sparse_rel(r)
            }
        }
    }

    fn spec_has_row_level_terms(&self, spec: &QuerySpec) -> bool {
        spec.changed_filter().is_some()
            || (!spec.includes_prefabs() && self.sparse_tags.contains_key(&self.builtins.prefab))
            || spec.terms().iter().any(|&term| self.is_row_term(term))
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
        spec.terms().iter().all(|&term| {
            self.is_row_term(term) || match term {
                QueryTerm::With(pat) => table.matches_id_pattern_with_any(pat, wildcard, any),
                QueryTerm::Without(pat) => !table.matches_id_pattern_with_any(pat, wildcard, any),
            }
        })
    }

    pub(crate) fn sparse_pairs_for(&self, entity: Entity) -> impl Iterator<Item = (Entity, Entity)> + '_ {
        let range = (entity, Entity::NULL)..=(entity, Entity::from_raw(u64::MAX));
        self.sparse_pairs.range(range).flat_map(|(&(_, rel), targets)| {
            targets.as_slice().iter().map(move |&target| (rel, target))
        })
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
                    return self.sparse_pairs_for(entity).any(|(rel, target)| {
                        Id::Pair(rel, target).matches_pattern_with_any(pattern, wildcard, any)
                    });
                }
                false
            }
        }
    }

    fn entity_matches_row_filters(&self, entity: Entity, table: &Table<'_>, row: usize, spec: &QuerySpec) -> bool {
        if !spec.includes_prefabs()
            && self.sparse_tags.get(&self.builtins.prefab).is_some_and(|s| s.contains(&entity))
        {
            return false;
        }
        if let Some((cid, since)) = spec.changed_filter() {
            let tick = if self.is_sparse_comp(cid) {
                self.sparse_comp_changed_tick(entity, cid)
            } else {
                table.row_changed_tick(cid, row)
            };
            if tick <= since {
                return false;
            }
        }
        self.matches_patterns(entity, spec.terms())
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
        self.each_filtered_table(ids, extra, |table, range| {
            Q::for_each_chunk_in_table_range(table, ids, range, &mut f)
        })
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
        self.each_filtered_table(ids, extra, |table, range| {
            Q::for_each_with_row_in_table_range(table, ids, range, &mut |_, ent, item| f(ent, item))
        })
    }

    // Rows and chunks share contiguous runs. Only cascades need a global ordering.
    fn each_filtered_table(
        &mut self,
        ids: &[ComponentId],
        extra: &QuerySpec,
        mut visit: impl FnMut(&mut Table<'a>, core::ops::Range<usize>) -> Result<(), EcsError>,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let row_filters = self.spec_has_row_level_terms(extra);
        let rel = extra.cascade_relation();
        let cascade = extra.is_cascade_parent() || rel.is_some();
        let mixed = extra.is_cascade_parent() || rel.is_some_and(|r| self.is_sparse_rel(r));
        let mut depths = guard(blaze_own::cap::BTreeMap::new(), alloc);
        let mut runs = guard(cap::Vec::<(usize, TableId, usize, usize)>::new(), alloc);
        for ti in 0..self.tables.len() {
            let tid = TableId(usize_to_u32(ti).ok_or(EcsError::EntityCapacityExceeded)?);
            let table = self.table(tid)?;
            if table.is_empty()
                || !table_has_all_components(table, ids)
                || !self.table_matches_non_sparse(table, extra)
            {
                continue;
            }
            let len = table.len();
            let mut start = 0usize;
            while start < len {
                let table = self.table(tid)?;
                let entity = *table.entities().get(start).ok_or(EcsError::RowOutOfBounds {
                    table: tid, row: start, len: table.len(),
                })?;
                if row_filters && !self.entity_matches_row_filters(entity, table, start, extra) {
                    start += 1;
                    continue;
                }
                let depth = if extra.is_cascade_parent() {
                    u32_to_usize(self.parent_depth_of(entity)?)
                } else if let Some(r) = rel {
                    self.hierarchy_depth(entity, r, &mut depths.0, self.slots.len())?
                } else {
                    0
                };
                // Parent components and sparse pairs can differ within one archetype.
                let mut end = start + 1;
                if !mixed {
                    if !row_filters {
                        end = len;
                    } else {
                        while let Some(&next) = table.entities().get(end) {
                            if !self.entity_matches_row_filters(next, table, end, extra) {
                                break;
                            }
                            end += 1;
                        }
                    }
                }
                if cascade {
                    let previous = runs.0.as_mut_slice().last_mut();
                    match previous {
                        Some(last) if last.0 == depth && last.1 == tid && last.3 == start => {
                            last.3 = end;
                        }
                        Some(_) | None => {
                            runs.0.try_push((depth, tid, start, end)).map_err(|r| EcsError::Alloc(r.why))?;
                        }
                    }
                } else {
                    visit(self.table_mut(tid)?, start..end)?;
                }
                start = end;
            }
        }
        runs.0.as_mut_slice().sort_unstable();
        for &(_, tid, start, end) in runs.0.as_slice() {
            visit(self.table_mut(tid)?, start..end)?;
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
    pub fn query_entities(&self, spec: &QuerySpec) -> Result<cap::Vec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let mut out = guard(cap::Vec::<Entity>::new(), alloc);
        let has_row = self.spec_has_row_level_terms(spec);
        for table in self.tables.as_slice() {
            if table.is_empty() || !self.table_matches_non_sparse(table, spec) {
                continue;
            }
            for (row, &entity) in table.entities().iter().enumerate() {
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
    pub fn query_cascade(&self, spec: &QuerySpec) -> Result<cap::Vec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        if spec.is_cascade_parent() {
            return self.query_parent_cascade(spec);
        }
        let rel = spec.cascade_relation().unwrap_or(self.builtins.child_of);
        let matched = guard(self.query_entities(spec)?, alloc);
        let mut keyed = guard(cap::Vec::<(usize, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        let mut depths = guard(blaze_own::cap::BTreeMap::new(), alloc);
        for &entity in matched.0.as_slice() {
            let depth = self.hierarchy_depth(entity, rel, &mut depths.0, self.slots.len())?;
            keyed.0.try_push((depth, entity)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        keyed.0.as_mut_slice().sort_unstable_by_key(|&(depth, e)| (depth, e.raw()));
        let mut out = guard(cap::Vec::<Entity>::try_with_capacity(keyed.0.len())?, alloc);
        for &(_, e) in keyed.0.as_slice() {
            out.0.try_push(e).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(dismiss(out))
    }

    /// Evaluate `spec` and return matched entities sorted topologically by Flecs 4.2 `ParentDepth`.
    pub fn query_parent_cascade(&self, spec: &QuerySpec) -> Result<cap::Vec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let matched = guard(self.query_entities(spec)?, alloc);
        let mut keyed = guard(cap::Vec::<(u32, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        for &entity in matched.0.as_slice() {
            let depth = self.parent_depth_of(entity)?;
            keyed.0.try_push((depth, entity)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        keyed.0.as_mut_slice().sort_unstable_by_key(|&(depth, e)| (depth, e.raw()));
        let mut out = guard(cap::Vec::<Entity>::try_with_capacity(keyed.0.len())?, alloc);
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
        let mut pairs = guard(cap::Vec::<(Entity, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        for &ent in matched.0.as_slice() {
            let group_key = if spec.is_group_by_parent() {
                self.parent_component_of(ent)?.unwrap_or(Entity::NULL)
            } else if let Some(rel) = spec.group_by_relation() {
                self.first_relation_target(ent, rel)?.unwrap_or(Entity::NULL)
            } else {
                Entity::NULL
            };
            pairs.0.try_push((group_key, ent)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        pairs.0.as_mut_slice().sort_unstable_by_key(|&(g, e)| (g.raw(), e.raw()));

        let mut groups = guard(cap::Vec::<QueryGroup>::new(), alloc);
        let mut entities = guard(cap::Vec::<Entity>::try_with_capacity(pairs.0.len())?, alloc);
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
    ) -> Result<cap::Vec<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let matched = guard(self.query_entities(spec)?, alloc);
        let mut keyed = guard(cap::Vec::<(K, Entity)>::try_with_capacity(matched.0.len())?, alloc);
        for &ent in matched.0.as_slice() {
            let k = key_fn(self, ent);
            keyed.0.try_push((k, ent)).map_err(|r| EcsError::Alloc(r.why))?;
        }
        keyed.0.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.raw().cmp(&b.1.raw())));
        let mut out = guard(cap::Vec::<Entity>::try_with_capacity(keyed.0.len())?, alloc);
        for &(_, ent) in keyed.0.as_slice() {
            out.0.try_push(ent).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(dismiss(out))
    }

    /// Same first target as `targets_of`, without materializing every target.
    pub(crate) fn first_relation_target(
        &self,
        entity: Entity,
        rel: Entity,
    ) -> Result<Option<Entity>, EcsError> {
        Ok(self.relation_targets(entity, rel)?.next())
    }

    /// Use one cache per immutable traversal of one relation. A pending entry is
    /// on the current chain. A completed entry shortcuts every later descent.
    pub(crate) fn hierarchy_depth(
        &self,
        entity: Entity,
        rel: Entity,
        depths: &mut blaze_own::cap::BTreeMap<Entity, Option<usize>>,
        limit: usize,
    ) -> Result<usize, EcsError>
    using alloc: Alloc<'_> {
        let exhausted = EcsError::TraversalBoundExceeded { limit };
        if let Some(Some(depth)) = depths.get(&entity) {
            return Ok(*depth);
        }
        // Resolve every parent before its dependent. Following only the first
        // target can schedule a child before a deeper parent in a diamond.
        let mut work = guard(cap::Vec::<(Entity, bool)>::new(), alloc);
        work.0.try_push((entity, false)).map_err(|r| EcsError::Alloc(r.why))?;
        let mut pending = 0usize;
        while let Some((cur, finish)) = work.0.pop() {
            if finish {
                let mut depth = 0usize;
                for parent in self.relation_targets(cur, rel)? {
                    let base = depths.get(&parent).copied().flatten().ok_or(exhausted)?;
                    depth = depth.max(base.checked_add(1).ok_or(exhausted)?);
                }
                if depth >= limit {
                    return Err(exhausted);
                }
                *depths.get_mut(&cur).ok_or(EcsError::DeadEntity(cur))? = Some(depth);
                pending -= 1;
            } else {
                match depths.get(&cur) {
                    Some(Some(_)) => continue,
                    Some(None) => return Err(EcsError::HierarchyCycle {
                        entity, relation: rel, target: cur,
                    }),
                    None => {}
                }
                if pending >= limit {
                    return Err(exhausted);
                }
                pending += 1;
                let _ = depths.try_insert(cur, None).map_err(|r| EcsError::Alloc(r.why))?;
                work.0.try_push((cur, true)).map_err(|r| EcsError::Alloc(r.why))?;
                for parent in self.relation_targets(cur, rel)? {
                    work.0.try_push((parent, false)).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        depths.get(&entity).copied().flatten().ok_or(exhausted)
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
        callback: impl FnMut(Event) + 'a,
    ) -> Result<ObserverId, EcsError>
    using alloc: Alloc<'a> {
        let boxed = OwnBox::try_new_in(callback, alloc).map_err(|r| EcsError::Alloc(r.why))?;
        let callback: ObserverCallback<'a> = boxed;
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
        // Both pair sentinels have identical event matching semantics.
        let normalize = |e| if e == self.builtins.any { self.builtins.wildcard } else { e };
        let key = match filter {
            Id::Pair(r, t) => Id::Pair(normalize(r), normalize(t)),
            Id::Component(_) | Id::Tag(_) => filter,
        };
        self.observers.try_reserve(1)?;
        let _ = self.observer_by_filter.try_insert((kind, key, id), ()).map_err(|r| EcsError::Alloc(r.why))?;
        let obs = Observer::new(kind, filter, max_events, callback);
        push_linear_in(&mut self.observers, obs)?;
        Ok(id)
    }

    #[inline]
    pub fn observer_events(&self, id: ObserverId) -> Option<&[Event]> {
        self.observers.get(u32_to_usize(id.0)).map(|obs| obs.records.as_slice())
    }

    #[inline]
    pub fn observer_dropped_count(&self, id: ObserverId) -> Option<usize> {
        self.observers.get(u32_to_usize(id.0)).map(|obs| obs.dropped_events)
    }

    #[inline]
    pub fn clear_observer_events(&mut self, id: ObserverId) {
        if let Some(obs) = self.observers.get_mut_at(u32_to_usize(id.0)) {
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
        callback: impl FnMut(Event) + 'a,
    ) -> Result<MonitorId, EcsError>
    using alloc: Alloc<'a> {
        let spec = guard(spec, alloc);
        let boxed = OwnBox::try_new_in(callback, alloc).map_err(|r| EcsError::Alloc(r.why))?;
        let callback: ObserverCallback<'a> = boxed;
        self.monitor_inner(dismiss(spec), DEFAULT_OBSERVER_CAP, Some(callback))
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
        for table in self.tables.as_slice() {
            if !include_prefabs && table.has_id(Id::Tag(self.builtins.prefab)) {
                continue;
            }
            for &ent in table.entities() {
                if self.entity_matches_terms(ent, mon.0.terms.as_slice(), include_prefabs) {
                    let _ = mon.0.matched.try_insert(ent).map_err(|r| EcsError::Alloc(r.why))?;
                }
            }
        }
        push_linear_in(&mut self.monitors, dismiss_in(mon))?;
        Ok(id)
    }

    #[inline]
    pub fn monitor_events(&self, id: MonitorId) -> Option<&[Event]> {
        self.monitors.get(u32_to_usize(id.0)).map(|m| m.records.as_slice())
    }

    #[inline]
    pub fn clear_monitor_events(&mut self, id: MonitorId) {
        if let Some(m) = self.monitors.get_mut_at(u32_to_usize(id.0)) {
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
        self.matches_patterns(entity, terms)
    }

    fn matches_patterns(&self, entity: Entity, terms: &[QueryTerm]) -> bool {
        terms.iter().all(|&term| match term {
            QueryTerm::With(pat) => self.entity_matches_id(entity, pat),
            QueryTerm::Without(pat) => !self.entity_matches_id(entity, pat),
        })
    }

    fn evaluate_monitors_for(&mut self, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        // Callbacks receive only Event; the monitor list cannot change during dispatch.
        let limit = self.monitors.len();
        for i in 0..limit {
            let mon = self.monitors.get(i).ok_or(EcsError::TraversalBoundExceeded { limit })?;
            let matches = self.entity_matches_terms(entity, mon.terms.as_slice(), mon.include_prefabs);
            self.monitors.get_mut_at(i).ok_or(EcsError::TraversalBoundExceeded { limit })?
                .record_transition(entity, matches)?;
        }
        Ok(())
    }

    fn emit_event(&mut self, kind: EventKind, entity: Entity, id: Id) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        if self.observers.is_empty() {
            return Ok(());
        }
        let wildcard = self.builtins.wildcard;
        let any = self.builtins.any;
        let event = Event { kind, entity, id };
        let index = &self.observer_by_filter;
        let keys = match id {
            Id::Component(_) | Id::Tag(_) => [Some(id), None, None, None],
            Id::Pair(r, t) => [
                Some(id), Some(Id::Pair(r, wildcard)),
                Some(Id::Pair(wildcard, t)), Some(Id::Pair(wildcard, wildcard)),
            ],
        };
        let mut streams = keys.map(|key| {
            key.map(|pat| {
                index.range((kind, pat, ObserverId(0))..=(kind, pat, ObserverId(u32::MAX)))
                    .map(|(&(_, _, oid), _)| oid)
                    .peekable()
            })
        });
        // Merge at most four sorted streams; callbacks retain global registration order.
        while let Some(next) = streams.iter_mut().flatten().filter_map(|ids| ids.peek().copied()).min() {
            for ids in streams.iter_mut().flatten() {
                if ids.peek() == Some(&next) {
                    let _ = ids.next();
                }
            }
            let obs = self.observers.get_mut_at(u32_to_usize(next.0))
                .ok_or(EcsError::EntityCapacityExceeded)?;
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
            if let Some(list) = flatmap_get_mut(&mut self.children_index, &target) {
                list.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
                return Ok(());
            }
            let mut list = guard(cap::Vec::<Entity>::new(), alloc);
            list.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            insert_linear_val(&mut self.children_index, target, dismiss(list))?;
        } else if rel == self.builtins.is_a {
            if let Some(list) = flatmap_get_mut(&mut self.isa_dependents, &target) {
                list.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
                return Ok(());
            }
            let mut list = guard(cap::Vec::<Entity>::new(), alloc);
            list.0.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
            insert_linear_val(&mut self.isa_dependents, target, dismiss(list))?;
        }
        Ok(())
    }

    fn index_pair_removed(&mut self, entity: Entity, rel: Entity, target: Entity) {
        if rel == self.builtins.child_of {
            if let Some(list) = flatmap_get_mut(&mut self.children_index, &target) {
                if let Some(pos) = list.as_slice().iter().position(|&e| e == entity) {
                    let _: Entity = list.remove_shift(pos);
                }
            }
        } else if rel == self.builtins.is_a {
            if let Some(list) = flatmap_get_mut(&mut self.isa_dependents, &target) {
                if let Some(pos) = list.as_slice().iter().position(|&e| e == entity) {
                    let _: Entity = list.remove_swap(pos);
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
        if let Id::Pair(rel, target) = id {
            self.index_pair_added(entity, rel, target)?;
        }
        let (dst_row, moved_in_src) = match self.move_entity_tables(src_tid, src_row, dst_tid) {
            Ok(moved) => moved,
            Err(err) => {
                if let Id::Pair(rel, target) = id {
                    self.index_pair_removed(entity, rel, target);
                }
                return Err(err);
            }
        };
        self.record_move(entity, src_row, dst_tid, dst_row, moved_in_src);
        self.emit_event(EventKind::OnAdd, entity, id)?;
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
        self.record_move(entity, src_row, dst_tid, dst_row, moved_in_src);
        if let Id::Pair(rel, target) = id {
            self.index_pair_removed(entity, rel, target);
        }
        self.emit_event(EventKind::OnRemove, entity, id)?;
        Ok(true)
    }

    fn get_or_create_add_edge(&mut self, src_tid: TableId, id: Id) -> Result<TableId, EcsError>
    using alloc: Alloc<'a> {
        if let Some(&cached) = self.table(src_tid)?.add_edges.get(&id) {
            return Ok(cached);
        }
        let new_arch = {
            let src_arch = self.table(src_tid)?.archetype();
            let mut next = guard(cap::Vec::<Id>::try_with_capacity(src_arch.len().saturating_add(1))?, alloc);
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
            let mut next = guard(cap::Vec::<Id>::try_with_capacity(src_arch.len())?, alloc);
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
        #[blaze::consumes] sorted_arch: cap::Vec<Id>,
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
        if let Err(err) = insert_linear_key(&mut self.table_by_archetype, dismiss(key), tid) {
            if let Some(table) = self.tables.pop() {
                table.drop_with(alloc);
            }
            return Err(err);
        }
        Ok(tid)
    }

    fn record_move(
        &mut self,
        entity: Entity,
        src_row: usize,
        dst_tid: TableId,
        dst_row: usize,
        moved_in_src: Option<Entity>,
    ) {
        if let Some(slot) = self.slots.get_mut_at(u32_to_usize(entity.slot())) {
            slot.table_id = dst_tid;
            slot.row = dst_row;
        }
        if let Some(moved) = moved_in_src {
            self.update_moved_row(moved, src_row);
        }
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
        let (src, dst) = if src_idx < dst_idx {
            get_two_mut(&mut self.tables, src_idx, dst_idx)
                .ok_or(EcsError::InvalidTable(dst_tid))?
        } else {
            let (dst, src) = get_two_mut(&mut self.tables, dst_idx, src_idx)
                .ok_or(EcsError::InvalidTable(src_tid))?;
            (src, dst)
        };
        let res = move_row_between_tables(src, src_row, dst);
        if res.is_ok() {
            self.archetype_moves = self.archetype_moves.saturating_add(1);
        }
        res
    }

    // -------------------------------------------------------------------------
    // Full Deterministic Binary Snapshot Save & Restore
    // -------------------------------------------------------------------------

    /// Serialize this world into a deterministic self-contained binary snapshot.
    pub fn save_snapshot(&self) -> Result<cap::Vec<u8>, EcsError> using alloc: Alloc<'_> {
        save_world_snapshot(self)
    }

    /// Restore a binary snapshot previously produced by [`Self::save_snapshot`].
    /// Errors leave the destination unchanged. Replay does not emit observer events.
    pub fn restore_snapshot(&mut self, bytes: &[u8]) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        if self.is_deferred() || !self.defer.ops.is_empty() {
            return Err(EcsError::InvalidSnapshot { reason: "cannot restore while deferred" });
        }
        let mut staged = guard_in(Self::new()?, alloc);
        let dst = &mut staged.0;
        dst.restore_epoch = self.restore_epoch.checked_add(1)
            .ok_or(EcsError::InvalidSnapshot { reason: "restore epoch exhausted" })?;
        // Copy the registry, including erased codec factories, without moving
        // any live values or sharing ownership of the component names.
        for meta in self.components.as_slice() {
            let name = CapString::try_from_str(meta.name())?;
            push_linear(&mut dst.components, ComponentMeta { name, ..*meta })?;
            let _ = dst.component_by_type.try_insert(meta.type_id, meta.id)
                .map_err(|r| EcsError::Alloc(r.why))?;
        }
        dst.components_by_name.try_extend_from_slice(self.components_by_name.as_slice())?;
        // Cached queries retain an append-only prefix of table IDs.
        for table in self.tables.as_slice().iter().skip(dst.tables.len()) {
            let ArchetypeKey(ids) = ArchetypeKey::from_slice(table.archetype())?;
            dst.find_or_create_table(ids)?;
        }
        // Retire old handles just as despawn would. Keep synthetic relation
        // handles stable for existing pair filters.
        for slot in self.slots.as_slice().iter().skip(dst.slots.len()) {
            let index = usize_to_u32(dst.slots.len()).ok_or(EcsError::EntityCapacityExceeded)?;
            let pair_component = slot.state.pair_component();
            let generation = if slot.state.alive() && pair_component.is_none() {
                slot.generation.saturating_add(1)
            } else {
                slot.generation
            };
            push_linear(&mut dst.slots, EntitySlot {
                generation, state: SlotState::Dead,
                table_id: TableId(0), row: 0, name: None,
            })?;
            if slot.generation != u32::MAX || pair_component.is_some() {
                dst.free_slots.try_push(index).map_err(|r| EcsError::Alloc(r.why))?;
            }
            if let Some(cid) = pair_component {
                dst.pair_relation_entity_for_comp(cid)?;
            }
        }
        dst.free_slots.as_mut_slice().reverse();
        dst.structure_epoch = self.structure_epoch.saturating_add(1);
        restore_world_snapshot(dst, bytes)?;

        // Keep rules for surviving handles without applying them retroactively.
        let survives = |world: &Self, id: Id| match id {
            Id::Component(cid) => world.component_meta(cid).is_some(),
            Id::Tag(tag) => world.is_alive(tag),
            Id::Pair(rel, target) => world.is_alive(rel) && world.is_alive(target),
        };
        for (&trigger, required) in self.with_rules.iter() {
            if survives(dst, trigger) {
                for &id in required.as_slice() {
                    if survives(dst, id) {
                        dst.add_with_trait(trigger, id)?;
                    }
                }
            }
        }

        // Seed monitor membership before committing. Callbacks and queued
        // events stay with the destination and never observe partial replay.
        for mon in self.monitors.as_slice() {
            let mut spec = guard(QuerySpec::new(), alloc);
            spec.0.terms.try_extend_from_slice(mon.terms.as_slice())?;
            spec.0.include_prefabs = mon.include_prefabs;
            dst.monitor(dismiss(spec))?;
        }
        for (old, new) in self.monitors.as_mut_slice().iter_mut().zip(dst.monitors.as_mut_slice()) {
            swap_linear(&mut old.matched, &mut new.matched);
        }
        swap_linear(&mut self.monitors, &mut dst.monitors);
        swap_linear(&mut self.observers, &mut dst.observers);
        swap_linear(&mut self.observer_by_filter, &mut dst.observer_by_filter);
        swap_linear(&mut self.template_rules, &mut dst.template_rules);
        swap_linear(self, dst);
        Ok(())
    }

    pub(crate) fn one_of_scopes(&self) -> impl Iterator<Item = (&Entity, &Entity)> {
        self.one_of_scope.iter()
    }

    pub(crate) fn sparse_component_entries(
        &self,
    ) -> impl Iterator<Item = (&ComponentId, &OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>>)> {
        self.sparse_components.iter()
    }

    pub(crate) fn sparse_tag_entries(
        &self,
    ) -> impl Iterator<Item = (&Entity, &CapFlatSet<Entity>)> {
        self.sparse_tags.iter()
    }

    pub(crate) fn sparse_pair_entries(
        &self,
    ) -> impl Iterator<Item = (&(Entity, Entity), &cap::Vec<Entity>)> {
        self.sparse_pairs.iter()
    }

    pub(crate) fn pair_data_entries(
        &self,
    ) -> impl Iterator<Item = (&(ComponentId, Entity), &OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>>)> {
        self.pair_data.iter()
    }

    // A decoder may fail even after schema validation. Stage just the new column first.
    fn commit_staged_component(
        &mut self,
        entity: Entity,
        src_tid: TableId,
        src_row: usize,
        dst_tid: TableId,
        cid: ComponentId,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        match self.move_entity_tables(src_tid, src_row, dst_tid) {
            Ok((dst_row, moved)) => {
                self.record_move(entity, src_row, dst_tid, dst_row, moved);
                Ok(())
            }
            Err(err) => {
                let dst = self.table_mut(dst_tid)?;
                let row = dst.entities.len();
                let idx = dst.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
                let entry = dst.columns.get_mut_at(idx).ok_or(EcsError::MissingComponent(cid))?;
                entry.col.swap_remove_drop(dst_tid, row)?;
                Err(err)
            }
        }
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
        if self.table(src_tid)?.has_id(id) || self.is_sparse_comp(cid) {
            return Err(EcsError::InvalidSnapshot { reason: "duplicate or misplaced dense component" });
        }
        let dst_tid = self.get_or_create_add_edge(src_tid, id)?;
        let decoded = {
            let table = self.table_mut(dst_tid)?;
            let col_idx = table.column_index(cid).ok_or(EcsError::MissingComponent(cid))?;
            let entry =
                table.columns.get_mut_at(col_idx).ok_or(EcsError::MissingComponent(cid))?;
            entry.col.push_decoded_row(cid, payload, tick, enabled)?
        };
        if !decoded {
            return Err(EcsError::InvalidSnapshot {
                reason: "component has no registered SnapshotCodec or ReflectComponent",
            });
        }
        self.commit_staged_component(entity, src_tid, src_row, dst_tid, cid)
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
        if let Err(err) = self.insert_sparse_pair(entity, rel_ent, target) {
            let col = self.pair_data.get_mut(&key).ok_or(EcsError::UnknownComponent(cid))?;
            col.remove_entity(entity);
            return Err(err);
        }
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
        let slot = self.live_slot(entity)?;
        let meta = self
            .component_meta(comp)
            .ok_or(ReflectError::Ecs(EcsError::UnknownComponent(comp)))?;
        if meta.is_sparse {
            let Some(col) = self.sparse_components.get(&comp).filter(|col| col.contains(entity)) else {
                return Ok(None);
            };
            if !meta.reflected {
                return Err(ReflectError::NotReflected(comp));
            }
            return col.entity_to_value(entity, alloc);
        }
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
        let slot = self.live_slot(entity)?;
        let tid = slot.table_id;
        let row = slot.row;
        let meta = self
            .component_meta(comp)
            .ok_or(ReflectError::Ecs(EcsError::UnknownComponent(comp)))?;
        if !meta.reflected || meta.is_sparse {
            return Err(ReflectError::NotReflected(comp));
        }
        if !self.table(tid)?.has_id(Id::Component(comp)) {
            return Err(ReflectError::MissingComponent(comp));
        }
        let tick = self.tick;
        let table = self.table_mut(tid)?;
        table.patch_row_from_value(comp, row, patch, alloc)?;
        table.mark_row_changed(comp, row, tick);
        self.emit_event(EventKind::OnSet, entity, Id::Component(comp))?;
        Ok(())
    }

    fn unique_component_for_write(&self, name: &str) -> Result<ComponentId, ReflectError> {
        match self.component_ids_by_name(name) {
            [] => Err(ReflectError::ComponentNotFound),
            [cid] => Ok(*cid),
            [_, _, ..] => Err(ReflectError::Shape(blaze_data::Shape::Invalid {
                ty: "ambiguous component name",
            })),
        }
    }

    pub fn patch_component_by_name<'b>(
        &mut self,
        entity: Entity,
        comp_name: &str,
        patch: &Value<Alloc<'b>>,
    ) -> Result<(), ReflectError>
    using alloc: Alloc<'b> {
        self.live_slot(entity)?;
        let cid = self.unique_component_for_write(comp_name)?;
        self.patch_component_value(entity, cid, patch)
    }

    pub fn set_component_from_value(
        &mut self,
        entity: Entity,
        comp_name: &str,
        val: &Value<Alloc<'a>>,
    ) -> Result<(), ReflectError>
    using alloc: Alloc<'a> {
        let slot = self.live_slot(entity)?;
        let src_tid = slot.table_id;
        let src_row = slot.row;
        let cid = self.unique_component_for_write(comp_name)?;
        let meta = self
            .component_meta(cid)
            .ok_or(ReflectError::Ecs(EcsError::UnknownComponent(cid)))?;
        if !meta.reflected || meta.is_sparse {
            return Err(ReflectError::NotReflected(cid));
        }
        let tick = self.tick;
        let id = Id::Component(cid);
        if self.table(src_tid)?.has_id(id) {
            self.table_mut(src_tid)?.patch_row_from_value(cid, src_row, val, alloc)?;
            self.table_mut(src_tid)?.mark_row_changed(cid, src_row, tick);
            self.emit_event(EventKind::OnSet, entity, id)?;
            return Ok(());
        }

        meta.validate_value(val, alloc)?;

        let dst_tid = self.get_or_create_add_edge(src_tid, id)?;
        let dst_row = self.table(dst_tid)?.len();
        self.table_mut(dst_tid)?.push_component_from_value(cid, val, alloc)?;

        self.table_mut(dst_tid)?.mark_row_changed(cid, dst_row, tick);
        self.commit_staged_component(entity, src_tid, src_row, dst_tid, cid)?;

        self.emit_event(EventKind::OnAdd, entity, id)?;
        self.emit_event(EventKind::OnSet, entity, id)?;
        self.evaluate_monitors_for(entity)?;
        Ok(())
    }

    /// Inspect a live entity. Unique component names map to their values directly.
    /// Ambiguous names map to a list of `{id, value}` records so no value is overwritten.
    pub fn entity_to_value<'b>(&self, entity: Entity) -> Result<Value<Alloc<'b>>, ReflectError>
    using alloc: Alloc<'b> {
        let components = self.sparse_component_entries().filter_map(|(&cid, col)| {
            col.contains(entity).then_some(Id::Component(cid))
        });
        let tags = self.sparse_tag_entries().filter_map(|(&tag, set)| {
            set.contains(&entity).then_some(Id::Tag(tag))
        });
        self.entity_value_with_sparse_ids(entity, components.chain(tags))
    }

    /// Inspect a batch in input order, including disabled components just like
    /// [`Self::entity_to_value`]. Query filters determine membership before inspection.
    /// Stop on the first failed inspection or visit. Earlier visits remain visible.
    pub fn for_each_entity_value<'b>(
        &self,
        entities: &[Entity],
        mut visit: impl FnMut(Value<Alloc<'b>>) -> Result<(), ReflectError>,
    ) -> Result<(), ReflectError>
    using alloc: Alloc<'b> {
        // Sparse columns and tags are indexed by type. For large snapshots,
        // group their memberships once instead of probing every type for every row.
        let mut memberships = guard(cap::Vec::<(Entity, Id)>::new(), alloc);
        let columns = self.sparse_components.len().saturating_add(self.sparse_tags.len());
        let rows = self.sparse_component_entries().map(|(_, col)| col.len())
            .chain(self.sparse_tag_entries().map(|(_, set)| set.len()))
            .fold(0usize, usize::saturating_add);
        if rows >= entities.len().saturating_mul(columns) {
            for &entity in entities {
                visit(self.entity_to_value(entity)?)?;
            }
            return Ok(());
        }
        memberships.0.try_reserve(rows)?;
        for (&cid, col) in self.sparse_component_entries() {
            for &entity in col.entities() {
                memberships.0.try_push((entity, Id::Component(cid))).map_err(|r| r.why)?;
            }
        }
        for (&tag, set) in self.sparse_tag_entries() {
            for &entity in set.as_slice() {
                memberships.0.try_push((entity, Id::Tag(tag))).map_err(|r| r.why)?;
            }
        }
        memberships.0.as_mut_slice().sort_unstable();
        let entries = memberships.0.as_slice();
        for &entity in entities {
            let start = entries.partition_point(|&(owner, _)| owner < entity);
            let ids = entries.iter().skip(start).take_while(|entry| entry.0 == entity)
                .map(|&(_, id)| id);
            visit(self.entity_value_with_sparse_ids(entity, ids)?)?;
        }
        Ok(())
    }

    fn entity_value_with_sparse_ids<'b>(
        &self,
        entity: Entity,
        sparse_ids: impl Iterator<Item = Id>,
    ) -> Result<Value<Alloc<'b>>, ReflectError>
    using alloc: Alloc<'b> {
        let slot = self.live_slot(entity)?;
        let table = self.table(slot.table_id)?;

        let mut root = Map::new_in(alloc);
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("id", alloc)?,
            Value::Int(Int::from_u64(entity.raw())),
        );
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("slot", alloc)?,
            Value::Int(Int::from_u64(u64::from(entity.slot()))),
        );
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("gen", alloc)?,
            Value::Int(Int::from_u64(u64::from(entity.generation()))),
        );
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("table_id", alloc)?,
            Value::Int(Int::from_u64(u64::from(slot.table_id.0))),
        );
        let name_val = match slot.name.as_ref() {
            Some(n) => Value::Text(OwnString::try_from_str_in(n.as_str(), alloc)?),
            None => Value::Null,
        };
        let _: Option<_> = root.insert(OwnString::try_from_str_in("name", alloc)?, name_val);
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("is_builtin", alloc)?,
            Value::Bool(u32_to_usize(entity.slot()) < Builtins::NAMES.len()),
        );
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("is_reserved", alloc)?,
            Value::Bool(self.is_reserved(entity)),
        );

        let is_prefab = self.has_tag(entity, self.builtins.prefab)?;
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("is_prefab", alloc)?,
            Value::Bool(is_prefab),
        );

        let mut parents = OwnVec::new_in(alloc);
        let mut prefabs = OwnVec::new_in(alloc);
        let mut tags = OwnVec::new_in(alloc);
        let mut relations = OwnVec::new_in(alloc);
        let mut comps = Map::new_in(alloc);

        let pairs = self.sparse_pairs_for(entity).map(|(rel, target)| Id::Pair(rel, target));
        for id in table.archetype().iter().copied().chain(sparse_ids).chain(pairs) {
            match id {
                Id::Component(cid) => {
                    let meta = self.component_meta(cid).ok_or(EcsError::UnknownComponent(cid))?;
                    let comp_name = OwnString::try_from_str_in(meta.name(), alloc)?;
                    let reflected = if meta.is_sparse {
                        let col = self.sparse_components.get(&cid)
                            .ok_or(ReflectError::MissingComponent(cid))?;
                        col.entity_to_value(entity, alloc)?
                    } else {
                        table.row_to_value(cid, slot.row, alloc)?
                    };
                    let val = match reflected {
                        Some(v) => v,
                        None => Value::Text(OwnString::try_from_str_in("<opaque>", alloc)?),
                    };
                    if self.component_ids_by_name(meta.name()).len() == 1 {
                        let _: Option<_> = comps.insert(comp_name, val);
                    } else {
                        let mut record = Map::new_in(alloc);
                        let _: Option<_> = record.insert(
                            OwnString::try_from_str_in("id", alloc)?,
                            Value::Int(Int::from_u64(u64::from(cid.0))),
                        );
                        let _: Option<_> = record.insert(OwnString::try_from_str_in("value", alloc)?, val);
                        if comps.get(meta.name()).is_none() {
                            let _: Option<_> = comps.insert(comp_name, Value::List(OwnVec::new_in(alloc)));
                        }
                        let Some(Value::List(records)) = comps.get_mut(meta.name()) else {
                            return Err(ReflectError::MissingComponent(cid));
                        };
                        records.try_push(Value::Map(record)).map_err(|r| r.why)?;
                    }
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
                    let _: Option<_> = rel_obj.insert(
                        OwnString::try_from_str_in("relation", alloc)?,
                        Value::Text(self.format_entity_label(rel, alloc)?),
                    );
                    let _: Option<_> = rel_obj.insert(
                        OwnString::try_from_str_in("relation_slot", alloc)?,
                        Value::Int(Int::from_u64(u64::from(rel.slot()))),
                    );
                    let _: Option<_> = rel_obj.insert(
                        OwnString::try_from_str_in("target", alloc)?,
                        Value::Text(self.format_entity_label(target, alloc)?),
                    );
                    let _: Option<_> = rel_obj.insert(
                        OwnString::try_from_str_in("target_slot", alloc)?,
                        Value::Int(Int::from_u64(u64::from(target.slot()))),
                    );
                    relations
                        .try_push(Value::Map(rel_obj))
                        .map_err(|r| ReflectError::Alloc(r.why))?;
                }
            }
        }
        if let Some(p_ent) = self.parent_component_of(entity)? {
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

        let _: Option<_> = root.insert(OwnString::try_from_str_in("parents", alloc)?, Value::List(parents));
        let _: Option<_> = root.insert(OwnString::try_from_str_in("children", alloc)?, Value::List(children));
        let _: Option<_> = root.insert(OwnString::try_from_str_in("prefabs", alloc)?, Value::List(prefabs));
        let _: Option<_> = root.insert(OwnString::try_from_str_in("tags", alloc)?, Value::List(tags));
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("relations", alloc)?,
            Value::List(relations),
        );
        let _: Option<_> = root.insert(OwnString::try_from_str_in("components", alloc)?, Value::Map(comps));
        Ok(Value::Map(root))
    }

    pub fn world_to_value<'b>(&self) -> Result<Value<Alloc<'b>>, ReflectError>
    using alloc: Alloc<'b> {
        let mut live = guard(cap::Vec::<Entity>::try_with_capacity(self.live_count)?, alloc);
        let mut prefabs = OwnVec::new_in(alloc);

        for (slot_idx, slot) in self.slots.as_slice().iter().enumerate() {
            if !slot.state.alive() {
                continue;
            }
            let raw_slot = usize_to_u32(slot_idx).ok_or(EcsError::EntityCapacityExceeded)?;
            let ent = Entity::from_parts(raw_slot, slot.generation);
            live.0.try_push(ent).map_err(|r| r.why)?;
        }
        let mut entities = OwnVec::try_with_capacity_in(live.0.len(), alloc)?;
        self.for_each_entity_value(live.0.as_slice(), |ent_val| {
            if ent_val.get("is_prefab").and_then(|v| v.as_bool()) == Some(true) {
                prefabs
                    .try_push(ent_val.copy_in(alloc))
                    .map_err(|r| ReflectError::Alloc(r.why))?;
            }
            entities.try_push(ent_val).map_err(|r| ReflectError::Alloc(r.why))
        })?;

        let mut stats = Map::new_in(alloc);
        let _: Option<_> = stats.insert(
            OwnString::try_from_str_in("entities", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.live_count).unwrap_or(u64::MAX))),
        );
        let _: Option<_> = stats.insert(
            OwnString::try_from_str_in("archetypes", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.tables.len()).unwrap_or(u64::MAX))),
        );
        let _: Option<_> = stats.insert(
            OwnString::try_from_str_in("components", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.components.len()).unwrap_or(u64::MAX))),
        );
        let _: Option<_> = stats.insert(
            OwnString::try_from_str_in("prefabs", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(prefabs.len()).unwrap_or(u64::MAX))),
        );
        let _: Option<_> = stats.insert(
            OwnString::try_from_str_in("observers", alloc)?,
            Value::Int(Int::from_u64(u64::try_from(self.observers.len()).unwrap_or(u64::MAX))),
        );

        let mut comps = OwnVec::try_with_capacity_in(self.components.len(), alloc)?;
        for meta in self.components.as_slice() {
            let mut cobj = Map::new_in(alloc);
            let _: Option<_> = cobj.insert(
                OwnString::try_from_str_in("id", alloc)?,
                Value::Int(Int::from_u64(u64::from(meta.id.0))),
            );
            let _: Option<_> = cobj.insert(
                OwnString::try_from_str_in("name", alloc)?,
                Value::Text(OwnString::try_from_str_in(meta.name(), alloc)?),
            );
            let _: Option<_> = cobj.insert(
                OwnString::try_from_str_in("size", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(meta.size).unwrap_or(u64::MAX))),
            );
            let _: Option<_> = cobj.insert(
                OwnString::try_from_str_in("can_copy", alloc)?,
                Value::Bool(meta.can_copy),
            );
            let _: Option<_> = cobj.insert(
                OwnString::try_from_str_in("reflected", alloc)?,
                Value::Bool(meta.reflected),
            );
            let _: Option<_> = cobj.insert(
                OwnString::try_from_str_in("is_sparse", alloc)?,
                Value::Bool(meta.is_sparse),
            );
            let _: Option<_> = cobj.insert(
                OwnString::try_from_str_in("ambiguous", alloc)?,
                Value::Bool(self.component_ids_by_name(meta.name()).len() > 1),
            );
            let schema_val = match meta.schema()? {
                Some(s) => s,
                None => Value::Null,
            };
            let _: Option<_> = cobj.insert(OwnString::try_from_str_in("schema", alloc)?, schema_val);
            comps.try_push(Value::Map(cobj)).map_err(|r| ReflectError::Alloc(r.why))?;
        }

        let mut archetypes = OwnVec::try_with_capacity_in(self.tables.len(), alloc)?;
        let mut label = guard(CapString::new(), alloc);
        for table in self.tables.as_slice() {
            let mut aobj = Map::new_in(alloc);
            let _: Option<_> = aobj.insert(
                OwnString::try_from_str_in("id", alloc)?,
                Value::Int(Int::from_u64(u64::from(table.id().0))),
            );
            let mut id_labels = OwnVec::try_with_capacity_in(table.archetype().len(), alloc)?;
            for &id in table.archetype() {
                label.0.clear();
                let mut writer = CapStringWriter::new(&mut label.0, alloc);
                let formatted = self.write_id_label_fmt(&mut writer, id);
                writer.finish()?;
                if let Err(core::fmt::Error) = formatted {
                    return Err(EcsError::InvalidSnapshot { reason: "component label formatting failed" }.into());
                }
                id_labels
                    .try_push(Value::Text(OwnString::try_from_str_in(label.0.as_str(), alloc)?))
                    .map_err(|r| ReflectError::Alloc(r.why))?;
            }
            let _: Option<_> = aobj.insert(
                OwnString::try_from_str_in("components", alloc)?,
                Value::List(id_labels),
            );
            let _: Option<_> = aobj.insert(
                OwnString::try_from_str_in("entity_count", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(table.len()).unwrap_or(u64::MAX))),
            );
            let _: Option<_> = aobj.insert(
                OwnString::try_from_str_in("column_count", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(table.column_count()).unwrap_or(u64::MAX))),
            );
            let _: Option<_> = aobj.insert(
                OwnString::try_from_str_in("add_edges", alloc)?,
                Value::Int(Int::from_u64(u64::try_from(table.add_edge_count()).unwrap_or(u64::MAX))),
            );
            let _: Option<_> = aobj.insert(
                OwnString::try_from_str_in("remove_edges", alloc)?,
                Value::Int(Int::from_u64(
                    u64::try_from(table.remove_edge_count()).unwrap_or(u64::MAX),
                )),
            );
            archetypes.try_push(Value::Map(aobj)).map_err(|r| ReflectError::Alloc(r.why))?;
        }

        let mut root = Map::new_in(alloc);
        let _: Option<_> = root.insert(OwnString::try_from_str_in("stats", alloc)?, Value::Map(stats));
        let _: Option<_> = root.insert(OwnString::try_from_str_in("components", alloc)?, Value::List(comps));
        let _: Option<_> = root.insert(
            OwnString::try_from_str_in("archetypes", alloc)?,
            Value::List(archetypes),
        );
        let _: Option<_> = root.insert(OwnString::try_from_str_in("entities", alloc)?, Value::List(entities));
        let _: Option<_> = root.insert(OwnString::try_from_str_in("prefabs", alloc)?, Value::List(prefabs));
        Ok(Value::Map(root))
    }

    fn format_entity_label<'b>(
        &self,
        entity: Entity,
        alloc: Alloc<'b>,
    ) -> Result<OwnString<Alloc<'b>>, EcsError> {
        if let Some(name) = self.entity_name(entity) {
            OwnString::try_from_str_in(name, alloc).map_err(EcsError::Alloc)
        } else {
            let mut out = guard(CapString::new(), alloc);
            let mut writer = CapStringWriter::new(&mut out.0, alloc);
            let formatted = write!(writer, "{entity}");
            writer.finish()?;
            if let Err(core::fmt::Error) = formatted {
                return Err(EcsError::InvalidSnapshot { reason: "entity label formatting failed" });
            }
            OwnString::try_from_str_in(out.0.as_str(), alloc).map_err(EcsError::Alloc)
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
            // The writer retains the first allocation failure for finish() below.
            let mut w = CapStringWriter::new(&mut out.0, alloc);
            let formatted = (|| -> core::fmt::Result {
                writeln!(
                    w,
                    "# blaze-ecs snapshot\nentities_live\t{}\ntables\t{}\ncomponents\t{}\nobservers\t{}\ntags_attached\t{}\npairs_attached\t{}",
                    self.live_count,
                    self.tables.len(),
                    self.components.len(),
                    self.observers.len(),
                    total_tags,
                    total_pairs,
                )?;
                writeln!(w, "\n## components\nid\tname\tschema_id\tcopyable")?;
                for meta in self.components.as_slice() {
                    match meta.schema_id {
                        Some(sid) => {
                            writeln!(
                                w,
                                "{}\t{}\t0x{:016x}\t{}",
                                meta.id.0,
                                meta.name(),
                                sid,
                                meta.can_copy
                            )?;
                        }
                        None => {
                            writeln!(w, "{}\t{}\t-\t{}", meta.id.0, meta.name(), meta.can_copy)?;
                        }
                    }
                }
                writeln!(
                    w,
                    "\n## archetypes\ntable\tentities\tcolumns\tadd_edges\tremove_edges\tarchetype"
                )?;
                for table in self.tables.as_slice() {
                    write!(
                        w,
                        "{}\t{}\t{}\t{}\t{}\t[",
                        table.id().0,
                        table.len(),
                        table.column_count(),
                        table.add_edge_count(),
                        table.remove_edge_count(),
                    )?;
                    for (idx, &id) in table.archetype().iter().enumerate() {
                        if idx > 0 {
                            write!(w, ", ")?;
                        }
                        self.write_id_label_fmt(&mut w, id)?;
                    }
                    writeln!(w, "]")?;
                }
                Ok(())
            })();
            w.finish()?;
            if let Err(core::fmt::Error) = formatted {
                return Err(EcsError::InvalidSnapshot { reason: "tabular snapshot formatting failed" });
            }
        }
        Ok(dismiss(out))
    }

    // Both callers check the writer's retained allocation failure before publishing.
    fn write_id_label_fmt(&self, out: &mut CapStringWriter<'_, '_>, id: Id) -> core::fmt::Result {
        match id {
            Id::Component(cid) => {
                if let Some(meta) = self.component_meta(cid) {
                    write!(out, "{}", meta.name())?;
                } else {
                    write!(out, "Comp#{}", cid.0)?;
                }
            }
            Id::Tag(e) => {
                if let Some(name) = self.entity_name(e) {
                    write!(out, "#{name}")?;
                } else {
                    write!(out, "#{e}")?;
                }
            }
            Id::Pair(rel, target) => {
                write!(out, "(")?;
                if let Some(name) = self.entity_name(rel) {
                    write!(out, "{name}")?;
                } else {
                    write!(out, "{rel}")?;
                }
                write!(out, ", ")?;
                if let Some(name) = self.entity_name(target) {
                    write!(out, "{name}")?;
                } else {
                    write!(out, "{target}")?;
                }
                write!(out, ")")?;
            }
        }
        Ok(())
    }

    /// Check internal bijection and column-alignment invariants across all slots and tables.
    pub fn verify_invariants(&self) -> Result<(), EcsError> {
        let mut live_seen = 0usize;
        for (slot_idx, slot) in self.slots.as_slice().iter().enumerate() {
            if !slot.state.alive() {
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

impl<'a, C: crate::guarded::ReleaseIn<'a>> DropWith<C> for World<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self {
            defer,
            template_rules,
            active_template_bindings,
            tree_spawners,
            resolved_slots,
            slot_meta,

            with_rules,
            one_of_scope,
            pair_rel_by_comp,
            pair_data,
            sparse_components,
            sparse_pairs,
            sparse_tags,
            isa_dependents,
            parent_children_index,
            children_index,
            monitors,
            observers,
            observer_by_filter,
            table_by_archetype,
            tables,
            prefab_by_type,
            relation_by_type,
            tag_by_type,
            component_by_type,
            components_by_name,
            components,
            names,
            free_slots,
            slots,
            ..
        } = self;
        defer.drop_with(cx);
        cx.elements(template_rules);
        cx.drain(active_template_bindings.into_vec(), |(_, values)| cx.buffer(values));
        cx.values(tree_spawners);
        cx.keys(resolved_slots);
        cx.values(slot_meta);

        cx.drain(with_rules.into_vec(), |(_, values)| cx.buffer(values));
        cx.buffer(one_of_scope.into_vec());
        cx.buffer(pair_rel_by_comp.into_vec());
        cx.buffer(pair_data.into_vec());
        cx.buffer(sparse_components.into_vec());
        cx.drain(sparse_pairs.into_vec(), |(_, values)| cx.buffer(values));
        cx.drain(sparse_tags.into_vec(), |(_, values)| cx.buffer(values.into_vec()));
        cx.drain(isa_dependents.into_vec(), |(_, values)| cx.buffer(values));
        cx.drain(parent_children_index.into_vec(), |(_, values)| cx.buffer(values));
        cx.drain(children_index.into_vec(), |(_, values)| cx.buffer(values));
        cx.elements(monitors);
        cx.elements(observers);
        cx.tree(observer_by_filter);
        cx.keys(table_by_archetype);
        cx.elements(tables);
        cx.buffer(prefab_by_type.into_vec());
        cx.buffer(relation_by_type.into_vec());
        cx.buffer(tag_by_type.into_vec());
        cx.tree(component_by_type);
        cx.buffer(components_by_name);
        cx.elements(components);
        cx.drain(names.into_vec(), |(key, _)| cx.buffer(key.into_bytes()));
        cx.buffer(free_slots);
        cx.elements(slots);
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
