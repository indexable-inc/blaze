//! Zero-string, zero-macro, zero-`<A: Allocator>` typed Flecs 4.2 ergonomic layer:
//! - [`short_type_name`]: zero-allocation type-name shortening respecting generic nesting.
//! - [`Relation`], [`ChildOf`], [`IsA`]: typed relation markers with Flecs 4.2 trait-const flags
//!   (`EXCLUSIVE`, `SYMMETRIC`, `TRANSITIVE`, `ON_DELETE_CASCADE`, `ON_DELETE_TARGET`,
//!   `DONT_FRAGMENT`, `TRAVERSABLE`, `ACYCLIC`, `ONE_OF`, `UNION`).
//! - [`Bundle`] and [`CopyBundle`]: explicit tuple component bundles (0..=8 components, zero macros).
//! - [`Prefab`], [`PrefabParent`], [`NoParent`]: typed prefab hierarchies resolved iteratively.
//! - [`EntityMut`]: fluent chainable entity handle.
//! - [`SceneBuilder`]: typed zero-macro declarative scene builder replacing legacy `ecs_scene!`.

use core::any::TypeId;

use blaze_own::Alloc;

use super::error::EcsError;
use super::id::{Entity, OnDeletePolicy, OnInstantiate};
use super::world::World;

/// Bounded maximum typed prefab inheritance depth (`bounded-progress`).
pub(crate) const MAX_PREFAB_DEPTH: usize = 64;

/// Return the short Rust type name for `T` with leading module path segments stripped while
/// preserving generic argument lists cleanly.
#[inline]
pub fn short_type_name<T: 'static>() -> &'static str {
    short_type_name_str(core::any::type_name::<T>())
}

/// Strip leading module prefixes from a `core::any::type_name` string while respecting nested
/// `<...>`, `(...)`, and `[...]` brackets.
pub(crate) fn short_type_name_str(full: &str) -> &str {
    let bytes = full.as_bytes();
    let mut depth: usize = 0;
    let mut last_sep_end: usize = 0;
    let mut i: usize = 0;
    while let Some(&b) = bytes.get(i) {
        match b {
            b'<' | b'(' | b'[' => {
                depth = depth.saturating_add(1);
                i = i.saturating_add(1);
            }
            b'>' | b')' | b']' => {
                depth = depth.saturating_sub(1);
                i = i.saturating_add(1);
            }
            b':' if depth == 0 && bytes.get(i.saturating_add(1)) == Some(&b':') => {
                i = i.saturating_add(2);
                last_sep_end = i;
            }
            _ => {
                i = i.saturating_add(1);
            }
        }
    }
    full.get(last_sep_end..).unwrap_or(full)
}

// -----------------------------------------------------------------------------
// Typed Relations (Full Flecs 4.2 Trait Coverage)
// -----------------------------------------------------------------------------

/// Typed Flecs 4.2 relation marker.
pub trait Relation: 'static {
    /// At most one target per entity; adding a new target replaces the previous one.
    const EXCLUSIVE: bool = false;
    /// Adding/removing `(R, target)` on `entity` mirrors `(R, entity)` on `target`.
    const SYMMETRIC: bool = false;
    /// Enables multi-hop `world.has_transitive_relation::<R>(entity, target)` queries.
    const TRANSITIVE: bool = false;
    /// Despawning `target` cascades despawn to all entities holding `(R, target)`.
    const ON_DELETE_CASCADE: bool = false;
    /// Flecs 4.2 `OnDeleteTarget` policy (`Remove`, `Delete`, or `Panic`).
    const ON_DELETE_TARGET: OnDeletePolicy = OnDeletePolicy::Remove;
    /// Flecs 4.2: store pairs sparsely without fragmenting archetype tables.
    const DONT_FRAGMENT: bool = false;
    /// Flecs 4.2: marks this relation valid for `traverse_up` queries (implies `ACYCLIC`).
    const TRAVERSABLE: bool = false;
    /// Flecs 4.2: rejects hierarchy cycles on `relate`.
    const ACYCLIC: bool = false;
    /// Flecs 4.2: target must be a child of this relation entity (`OneOf`).
    const ONE_OF: bool = false;
    /// Flecs 4.2: mutually exclusive non-fragmenting enum-like union relation (`Union`).
    const UNION: bool = false;
}

/// Built-in typed marker for the Flecs `ChildOf` hierarchy relation.
pub struct ChildOf;

impl Relation for ChildOf {
    const EXCLUSIVE: bool = true;
    const ON_DELETE_CASCADE: bool = true;
    const ON_DELETE_TARGET: OnDeletePolicy = OnDeletePolicy::Delete;
    const TRAVERSABLE: bool = true;
    const ACYCLIC: bool = true;
}

/// Built-in typed marker for the Flecs `IsA` prefab inheritance relation.
pub struct IsA;

impl Relation for IsA {
    const TRAVERSABLE: bool = true;
    const ACYCLIC: bool = true;
}

// -----------------------------------------------------------------------------
// Typed Component Bundles (0..=8 explicit tuple impls, zero macro_rules!)
// -----------------------------------------------------------------------------

/// Tuple of components that can be inserted into an entity in one call.
pub trait Bundle {
    /// Insert every component in `self` onto `entity`, lazily registering unknown types.
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a>;
}

/// Tuple of `Copy` components registered as copyable so prefab instantiation duplicates them
/// automatically.
pub trait CopyBundle {
    /// Insert every `Copy` component in `self` onto `entity` via [`World::set_copy`].
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a>;
}

impl Bundle for () {
    #[inline]
    fn insert_into<'a>(self, _world: &mut World<'a>, _entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = alloc;
        Ok(())
    }
}

impl CopyBundle for () {
    #[inline]
    fn insert_copy_into<'a>(self, _world: &mut World<'a>, _entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let _ = alloc;
        Ok(())
    }
}

impl<T0: 'static> Bundle for (T0,) {
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)
    }
}

impl<T0: Copy + 'static> CopyBundle for (T0,) {
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)
    }
}

impl<T0: 'static, T1: 'static> Bundle for (T0, T1) {
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)?;
        world.set(entity, self.1)
    }
}

impl<T0: Copy + 'static, T1: Copy + 'static> CopyBundle for (T0, T1) {
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)?;
        world.set_copy(entity, self.1)
    }
}

impl<T0: 'static, T1: 'static, T2: 'static> Bundle for (T0, T1, T2) {
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)?;
        world.set(entity, self.1)?;
        world.set(entity, self.2)
    }
}

impl<T0: Copy + 'static, T1: Copy + 'static, T2: Copy + 'static> CopyBundle for (T0, T1, T2) {
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)?;
        world.set_copy(entity, self.1)?;
        world.set_copy(entity, self.2)
    }
}

impl<T0: 'static, T1: 'static, T2: 'static, T3: 'static> Bundle for (T0, T1, T2, T3) {
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)?;
        world.set(entity, self.1)?;
        world.set(entity, self.2)?;
        world.set(entity, self.3)
    }
}

impl<T0: Copy + 'static, T1: Copy + 'static, T2: Copy + 'static, T3: Copy + 'static> CopyBundle
    for (T0, T1, T2, T3)
{
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)?;
        world.set_copy(entity, self.1)?;
        world.set_copy(entity, self.2)?;
        world.set_copy(entity, self.3)
    }
}

impl<T0: 'static, T1: 'static, T2: 'static, T3: 'static, T4: 'static> Bundle
    for (T0, T1, T2, T3, T4)
{
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)?;
        world.set(entity, self.1)?;
        world.set(entity, self.2)?;
        world.set(entity, self.3)?;
        world.set(entity, self.4)
    }
}

impl<
    T0: Copy + 'static,
    T1: Copy + 'static,
    T2: Copy + 'static,
    T3: Copy + 'static,
    T4: Copy + 'static,
> CopyBundle for (T0, T1, T2, T3, T4)
{
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)?;
        world.set_copy(entity, self.1)?;
        world.set_copy(entity, self.2)?;
        world.set_copy(entity, self.3)?;
        world.set_copy(entity, self.4)
    }
}

impl<T0: 'static, T1: 'static, T2: 'static, T3: 'static, T4: 'static, T5: 'static> Bundle
    for (T0, T1, T2, T3, T4, T5)
{
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)?;
        world.set(entity, self.1)?;
        world.set(entity, self.2)?;
        world.set(entity, self.3)?;
        world.set(entity, self.4)?;
        world.set(entity, self.5)
    }
}

impl<
    T0: Copy + 'static,
    T1: Copy + 'static,
    T2: Copy + 'static,
    T3: Copy + 'static,
    T4: Copy + 'static,
    T5: Copy + 'static,
> CopyBundle for (T0, T1, T2, T3, T4, T5)
{
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)?;
        world.set_copy(entity, self.1)?;
        world.set_copy(entity, self.2)?;
        world.set_copy(entity, self.3)?;
        world.set_copy(entity, self.4)?;
        world.set_copy(entity, self.5)
    }
}

impl<T0: 'static, T1: 'static, T2: 'static, T3: 'static, T4: 'static, T5: 'static, T6: 'static>
    Bundle for (T0, T1, T2, T3, T4, T5, T6)
{
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)?;
        world.set(entity, self.1)?;
        world.set(entity, self.2)?;
        world.set(entity, self.3)?;
        world.set(entity, self.4)?;
        world.set(entity, self.5)?;
        world.set(entity, self.6)
    }
}

impl<
    T0: Copy + 'static,
    T1: Copy + 'static,
    T2: Copy + 'static,
    T3: Copy + 'static,
    T4: Copy + 'static,
    T5: Copy + 'static,
    T6: Copy + 'static,
> CopyBundle for (T0, T1, T2, T3, T4, T5, T6)
{
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)?;
        world.set_copy(entity, self.1)?;
        world.set_copy(entity, self.2)?;
        world.set_copy(entity, self.3)?;
        world.set_copy(entity, self.4)?;
        world.set_copy(entity, self.5)?;
        world.set_copy(entity, self.6)
    }
}

impl<
    T0: 'static,
    T1: 'static,
    T2: 'static,
    T3: 'static,
    T4: 'static,
    T5: 'static,
    T6: 'static,
    T7: 'static,
> Bundle for (T0, T1, T2, T3, T4, T5, T6, T7)
{
    fn insert_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set(entity, self.0)?;
        world.set(entity, self.1)?;
        world.set(entity, self.2)?;
        world.set(entity, self.3)?;
        world.set(entity, self.4)?;
        world.set(entity, self.5)?;
        world.set(entity, self.6)?;
        world.set(entity, self.7)
    }
}

impl<
    T0: Copy + 'static,
    T1: Copy + 'static,
    T2: Copy + 'static,
    T3: Copy + 'static,
    T4: Copy + 'static,
    T5: Copy + 'static,
    T6: Copy + 'static,
    T7: Copy + 'static,
> CopyBundle for (T0, T1, T2, T3, T4, T5, T6, T7)
{
    fn insert_copy_into<'a>(self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        world.set_copy(entity, self.0)?;
        world.set_copy(entity, self.1)?;
        world.set_copy(entity, self.2)?;
        world.set_copy(entity, self.3)?;
        world.set_copy(entity, self.4)?;
        world.set_copy(entity, self.5)?;
        world.set_copy(entity, self.6)?;
        world.set_copy(entity, self.7)
    }
}

// -----------------------------------------------------------------------------
// Typed Prefabs (zero-recursion iterative descriptor chain)
// -----------------------------------------------------------------------------

/// Root marker for a [`Prefab`] with no parent prefab.
pub struct NoParent;

/// Iterative initialization descriptor for one link in a typed [`Prefab`] inheritance chain.
pub struct PrefabInit {
    pub(crate) type_id: TypeId,
    pub(crate) short_name: &'static str,
    pub(crate) full_name: &'static str,
    pub(crate) insert: for<'w> fn(&mut World<'w>, Entity, Alloc<'w>) -> Result<(), EcsError>,
    pub(crate) parent: Option<fn() -> PrefabInit>,
}

/// Marker trait for valid [`Prefab::Parent`] types (`NoParent`, `()`, or another [`Prefab`]).
pub trait PrefabParent: 'static {
    /// Return a function pointer producing the parent's [`PrefabInit`], or `None` at the root.
    fn parent_init() -> Option<fn() -> PrefabInit>;
}

impl PrefabParent for NoParent {
    #[inline]
    fn parent_init() -> Option<fn() -> PrefabInit> {
        None
    }
}

impl PrefabParent for () {
    #[inline]
    fn parent_init() -> Option<fn() -> PrefabInit> {
        None
    }
}

/// Typed Flecs 4.2 prefab definition with optional `IsA` inheritance and copyable default
/// components.
pub trait Prefab: 'static {
    /// Parent prefab in the `IsA` hierarchy (`NoParent` or `()` for a root prefab).
    type Parent: PrefabParent;
    /// Tuple of `Copy` components attached to this prefab (auto-registered as copyable).
    type Components: CopyBundle;

    /// Construct the default component values owned directly by this prefab.
    fn components() -> Self::Components;
}

impl<P: Prefab> PrefabParent for P {
    #[inline]
    fn parent_init() -> Option<fn() -> PrefabInit> {
        Some(prefab_init_for::<P>)
    }
}

fn insert_prefab_components<'w, P: Prefab>(
    world: &mut World<'w>,
    entity: Entity,
    alloc: Alloc<'w>,
) -> Result<(), EcsError> {
    with alloc = alloc { P::components().insert_copy_into(world, entity) }
}

/// Build the non-recursive [`PrefabInit`] descriptor for prefab `P`.
#[inline]
pub(crate) fn prefab_init_for<P: Prefab>() -> PrefabInit {
    PrefabInit {
        type_id: TypeId::of::<P>(),
        short_name: short_type_name::<P>(),
        full_name: core::any::type_name::<P>(),
        insert: insert_prefab_components::<P>,
        parent: P::Parent::parent_init(),
    }
}

// -----------------------------------------------------------------------------
// Fluent EntityMut<'w, 'a>
// -----------------------------------------------------------------------------

/// Fluent mutable handle to a live [`Entity`] inside a [`World`].
pub struct EntityMut<'w, 'a> {
    world: &'w mut World<'a>,
    entity: Entity,
}

impl<'w, 'a> EntityMut<'w, 'a> {
    #[inline]
    pub(crate) fn new(world: &'w mut World<'a>, entity: Entity) -> Self {
        Self { world, entity }
    }

    /// Extract the underlying generational [`Entity`] handle.
    #[inline]
    pub fn id(&self) -> Entity {
        self.entity
    }

    /// Borrow the owning [`World`] mutably for nested child/relation builders.
    #[inline]
    pub fn world_mut(&mut self) -> &mut World<'a> {
        self.world
    }

    /// Mark this entity with Flecs 4.2 `OrderedChildren`.
    #[inline]
    pub fn ordered_children(self) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        let tag = self.world.ordered_children();
        self.world.add_tag(self.entity, tag)?;
        Ok(self)
    }

    /// Scoped child builder invoking `f(world, self.id())`.
    #[inline]
    pub fn with_children<F>(self, f: F) -> Result<Self, EcsError>
    where
        F: FnOnce(&mut World<'a>, Entity) -> Result<(), EcsError>,
    {
        f(self.world, self.entity)?;
        Ok(self)
    }

    /// Set component `T`.
    #[inline]
    pub fn with<T: 'static>(self, value: T) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        self.world.set(self.entity, value)?;
        Ok(self)
    }

    /// Set `Copy` component `T`, lazily registering `T` as copyable.
    #[inline]
    pub fn with_copy<T: Copy + 'static>(self, value: T) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        self.world.set_copy(self.entity, value)?;
        Ok(self)
    }

    /// Insert every component in `bundle` onto this entity.
    #[inline]
    pub fn with_bundle<B: Bundle>(self, bundle: B) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        bundle.insert_into(self.world, self.entity)?;
        Ok(self)
    }

    /// Insert every `Copy` component in `bundle` onto this entity via [`World::set_copy`].
    #[inline]
    pub fn with_copy_bundle<B: CopyBundle>(self, bundle: B) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        bundle.insert_copy_into(self.world, self.entity)?;
        Ok(self)
    }

    /// Attach typed marker tag `T`.
    #[inline]
    pub fn tag<T: 'static>(self) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        self.world.add_tag_typed::<T>(self.entity)?;
        Ok(self)
    }

    /// Remove typed marker tag `T`.
    #[inline]
    pub fn untag<T: 'static>(self) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        let _ = self.world.remove_tag_typed::<T>(self.entity)?;
        Ok(self)
    }

    /// Attach `(ChildOf, parent)` pair.
    #[inline]
    pub fn child_of(self, parent: Entity) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        let rel = self.world.child_of();
        self.world.add_pair(self.entity, rel, parent)?;
        Ok(self)
    }

    /// Attach Flecs 4.2 non-fragmenting `Parent(parent)` hierarchy component (zero table
    /// fragmentation!).
    #[inline]
    pub fn parent(self, parent: Entity) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        self.world.set_parent(self.entity, parent)?;
        Ok(self)
    }

    /// Mark this prefab child as a named Flecs 4.2 slot of `owner_prefab` (`(SlotOf, owner_prefab)`).
    #[inline]
    pub fn slot_of(self, owner_prefab: Entity, slot_name: &str) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        self.world.add_slot(self.entity, owner_prefab, slot_name)?;
        Ok(self)
    }

    /// Attach `(IsA, prefab)` inheritance link.
    #[inline]
    pub fn is_a(self, prefab: Entity) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        let rel = self.world.is_a();
        self.world.add_pair(self.entity, rel, prefab)?;
        Ok(self)
    }

    /// Attach typed relation pair `(R, target)`.
    #[inline]
    pub fn relate<R: Relation>(self, target: Entity) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        self.world.relate::<R>(self.entity, target)?;
        Ok(self)
    }

    /// Remove typed relation pair `(R, target)`.
    #[inline]
    pub fn unrelate<R: Relation>(self, target: Entity) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let _ = self.world.unrelate::<R>(self.entity, target)?;
        Ok(self)
    }

    /// Attach a data-bearing pair `(T, target)` with value `value`.
    #[inline]
    pub fn set_pair<T: 'static>(self, target: Entity, value: T) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        self.world.set_pair(self.entity, target, value)?;
        Ok(self)
    }

    /// Enable toggleable component `T` on this entity (zero archetype move).
    #[inline]
    pub fn enable<T: 'static>(self) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        self.world.enable::<T>(self.entity)?;
        Ok(self)
    }

    /// Disable toggleable component `T` on this entity (zero archetype move).
    #[inline]
    pub fn disable<T: 'static>(self) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        self.world.disable::<T>(self.entity)?;
        Ok(self)
    }

    /// Configure `OnInstantiate` policy for component `T`.
    #[inline]
    pub fn on_instantiate<T: 'static>(self, policy: OnInstantiate) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        self.world.set_on_instantiate::<T>(policy)?;
        Ok(self)
    }

    /// Assign or replace the unique name of this entity.
    #[inline]
    pub fn named(self, name: &str) -> Result<Self, EcsError> using alloc: Alloc<'a> {
        self.world.set_name(self.entity, name)?;
        Ok(self)
    }

    /// Borrow component `T` directly from this entity.
    #[inline]
    pub fn get<T: 'static>(&self) -> Result<Option<&T>, EcsError> {
        self.world.get::<T>(self.entity)
    }

    /// Mutably borrow component `T` directly from this entity.
    #[inline]
    pub fn get_mut<T: 'static>(&mut self) -> Result<Option<&mut T>, EcsError> {
        self.world.get_mut::<T>(self.entity)
    }

    /// Check whether this entity directly owns component `T`.
    #[inline]
    pub fn has<T: 'static>(&self) -> Result<bool, EcsError> {
        self.world.has::<T>(self.entity)
    }

    /// Check whether this entity has typed tag `T`.
    #[inline]
    pub fn has_tag<T: 'static>(&self) -> Result<bool, EcsError> {
        self.world.has_tag_typed::<T>(self.entity)
    }

    /// Check whether this entity has typed relation pair `(R, target)`.
    #[inline]
    pub fn has_relation<R: Relation>(&self, target: Entity) -> Result<bool, EcsError> {
        self.world.has_relation::<R>(self.entity, target)
    }
}

// -----------------------------------------------------------------------------
// Typed Zero-Macro SceneBuilder (replaces legacy `ecs_scene!` macro_rules!)
// -----------------------------------------------------------------------------

/// Declarative, zero-macro Flecs 4.2 scene builder over [`World`].
pub struct SceneBuilder<'w, 'a> {
    world: &'w mut World<'a>,
    parent: Option<Entity>,
    use_parent_component: bool,
}

impl<'w, 'a> SceneBuilder<'w, 'a> {
    /// Open a root scene builder over `world` (defaulting to Flecs 4.2 `Parent` storage for
    /// prefab trees and `ChildOf` for named scene scopes).
    #[inline]
    pub fn new(world: &'w mut World<'a>) -> Self {
        Self { world, parent: None, use_parent_component: false }
    }

    /// Open a scene builder defaulting nested children to non-fragmenting Flecs 4.2 `Parent`
    /// storage.
    #[inline]
    pub fn with_parent_storage(world: &'w mut World<'a>) -> Self {
        Self { world, parent: None, use_parent_component: true }
    }

    /// Set a world singleton component `T`.
    #[inline]
    pub fn singleton<T: 'static>(&mut self, value: T) -> Result<Entity, EcsError>
    using alloc: Alloc<'a> {
        self.world.set_singleton(value)
    }

    /// Spawn a named prefab entity and configure it inside `f`.
    pub fn prefab<F>(&mut self, name: &str, f: F) -> Result<Entity, EcsError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut SceneBuilder<'_, 'a>, Entity) -> Result<(), EcsError>,
    {
        let e = self.world.spawn_prefab(name)?;
        self.attach_parent(e)?;
        let mut child_scene = SceneBuilder {
            world: self.world,
            parent: Some(e),
            use_parent_component: true,
        };
        f(&mut child_scene, e)?;
        Ok(e)
    }

    /// Spawn a named entity (optionally attached under the current scene parent) and configure it.
    pub fn entity<F>(&mut self, name: &str, f: F) -> Result<Entity, EcsError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut SceneBuilder<'_, 'a>, Entity) -> Result<(), EcsError>,
    {
        let e = self.world.spawn_named(name)?;
        self.attach_parent(e)?;
        let mut child_scene = SceneBuilder {
            world: self.world,
            parent: Some(e),
            use_parent_component: self.use_parent_component,
        };
        f(&mut child_scene, e)?;
        Ok(e)
    }

    /// Instantiate `prefab`, assign `name`, attach to the current parent, and configure overrides.
    pub fn instantiate<F>(&mut self, prefab: Entity, name: &str, f: F) -> Result<Entity, EcsError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut SceneBuilder<'_, 'a>, Entity) -> Result<(), EcsError>,
    {
        let e = self.world.instantiate(prefab)?;
        self.world.set_name(e, name)?;
        self.attach_parent(e)?;
        let mut child_scene = SceneBuilder {
            world: self.world,
            parent: Some(e),
            use_parent_component: self.use_parent_component,
        };
        f(&mut child_scene, e)?;
        Ok(e)
    }

    /// Spawn a prefab child slot under the current parent and mark it `(SlotOf, owner)`.
    pub fn slot<F>(&mut self, owner: Entity, slot_name: &str, f: F) -> Result<Entity, EcsError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut SceneBuilder<'_, 'a>, Entity) -> Result<(), EcsError>,
    {
        let e = self.world.spawn()?;
        let pf_tag = self.world.prefab();
        self.world.add_tag(e, pf_tag)?;
        self.attach_parent(e)?;
        self.world.add_slot(e, owner, slot_name)?;
        let mut child_scene = SceneBuilder {
            world: self.world,
            parent: Some(e),
            use_parent_component: self.use_parent_component,
        };
        f(&mut child_scene, e)?;
        Ok(e)
    }

    /// Borrow the underlying [`World`] directly for arbitrary component/relation operations.
    #[inline]
    pub fn world_mut(&mut self) -> &mut World<'a> {
        self.world
    }

    fn attach_parent(&mut self, child: Entity) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let Some(parent) = self.parent else {
            return Ok(());
        };
        if self.use_parent_component {
            self.world.set_parent(child, parent)
        } else {
            let ord = self.world.ordered_children();
            self.world.add_tag(parent, ord)?;
            self.world.relate::<ChildOf>(child, parent)
        }
    }
}
