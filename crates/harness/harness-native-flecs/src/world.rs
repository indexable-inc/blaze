//! [`World`] (owning host world backed by `blaze-ecs`) and [`WorldRef`] (lightweight `Copy` handle).
use crate::engine::{ResolvedId, WorldCore};
use crate::flecs::{self, FlecsTrait, TraitKind};
use crate::query::{QueryBuilder, QueryTuple};
use crate::script::{PropDef, TemplateApplyFn};
use crate::system::{ObserverBuilder, SystemBuilder};
use crate::{Access, ComponentId, Entity, EntityView, Get, IntoId, Query, VarValue, host};
use blaze_ecs::{Entity as EcsEntity, OnInstantiate};
use blaze_own::{Alloc, Heap};
use core::marker::PhantomData;
use core::ptr::NonNull;

/// A borrowed handle into a [`World`].
#[derive(Clone, Copy)]
pub struct WorldRef<'a> {
    pub(crate) core: NonNull<WorldCore>,
    _world: PhantomData<&'a WorldCore>,
}

impl<'a> WorldRef<'a> {
    pub(crate) fn from_non_null(core: NonNull<WorldCore>) -> Self {
        Self { core, _world: PhantomData }
    }

    /// Number of live entities in the underlying `blaze-ecs` world.
    #[must_use]
    pub fn alive_count(self) -> usize {
        // SAFETY: `self.core` is live for `'a`.
        unsafe { self.core.as_ref() }.ecs().live_count()
    }

    /// Reconstruct a [`WorldRef`] from an opaque pointer handed across the module ABI.
    ///
    /// # Safety
    /// `p` must be a live pointer returned by [`World::as_ptr`] or [`WorldRef::as_ptr`] for `'a`.
    #[must_use]
    pub unsafe fn from_ptr(p: *mut core::ffi::c_void) -> Self {
        let core = NonNull::new(p.cast::<WorldCore>()).expect("WorldRef::from_ptr: null pointer");
        Self::from_non_null(core)
    }

    /// Opaque pointer to the underlying `WorldCore` (for module ABI glue).
    #[must_use]
    pub fn as_ptr(self) -> *mut core::ffi::c_void {
        self.core.as_ptr().cast()
    }

    /// Spawn a new unnamed entity.
    #[must_use]
    pub fn entity(self) -> EntityView<'a> {
        // SAFETY: single-threaded world access.
        let id = unsafe { &mut *self.core.as_ptr() }.spawn_entity();
        EntityView::new(self.core, id)
    }

    /// Fetch or create the entity at hierarchical `path` (`a::b::c` or `a.b.c`), creating missing parents.
    #[must_use]
    pub fn entity_named(self, path: &str) -> EntityView<'a> {
        assert!(!path.as_bytes().contains(&0), "an entity path without NUL");
        // SAFETY: single-threaded world access.
        let id = unsafe { &mut *self.core.as_ptr() }.ensure_named_path(path);
        EntityView::new(self.core, id)
    }

    /// Create or fetch a prefab at `path` (`ui::Button`), adding `Prefab` and `OrderedChildren`.
    #[must_use]
    pub fn prefab(self, path: &str) -> EntityView<'a> {
        let e = self.entity_named(path);
        e.add(flecs::Prefab::ID);
        e.add(flecs::OrderedChildren::ID);
        e
    }

    /// Create or fetch a module scope at `path` (`ui::inline`), adding `Module` and `OrderedChildren`.
    #[must_use]
    pub fn module(self, path: &str) -> EntityView<'a> {
        let e = self.entity_named(path);
        e.add(flecs::Module::ID);
        e.add(flecs::OrderedChildren::ID);
        e
    }

    /// Register a native reactive template at `path`.
    pub fn define_template(
        self,
        path: &str,
        props: &'static [PropDef],
        apply: TemplateApplyFn,
    ) -> EntityView<'a> {
        assert!(!path.as_bytes().contains(&0), "a template path without NUL");
        // SAFETY: single-threaded world access.
        let id = unsafe { &mut *self.core.as_ptr() }.define_template(path, props, apply);
        EntityView::new(self.core, id)
    }

    /// Define an immutable scene variable (`const` / `export const`).
    pub fn define_const<T: VarValue>(self, name: &str, value: T) {
        // SAFETY: single-threaded world access.
        unsafe { &mut *self.core.as_ptr() }.define_var(name, value, false);
    }

    /// Define a mutable scene variable (`export mut`, editable live via [`Self::set_var`] / [`Self::set_mut_var`]).
    pub fn define_mut_var<T: VarValue>(self, name: &str, value: T) {
        // SAFETY: single-threaded world access.
        unsafe { &mut *self.core.as_ptr() }.define_var(name, value, true);
    }

    /// Read a typed scene variable, panicking with its name if absent or wrong type.
    #[must_use]
    pub fn var<T: VarValue>(self, name: &str) -> T {
        self.try_var::<T>(name)
            .unwrap_or_else(|| panic!("scene variable `{name}` ({}) is not defined", core::any::type_name::<T>()))
    }

    /// Read a typed scene variable if defined with type `T`.
    #[must_use]
    pub fn try_var<T: VarValue>(self, name: &str) -> Option<T> {
        // SAFETY: `self.core` is live for `'a`.
        unsafe { self.core.as_ref() }.try_get_var::<T>(name)
    }

    /// Update a mutable scene variable and notify registered [`Self::on_var_changed`] listeners.
    pub fn set_var<T: VarValue>(self, name: &str, value: T) -> bool {
        let updated = {
            // SAFETY: single-threaded world access.
            let core_mut = unsafe { &mut *self.core.as_ptr() };
            let Some(entry) = core_mut.vars.get_mut(name) else {
                return false;
            };
            if !entry.mutable {
                return false;
            }
            if let Some(slot) = entry.value.downcast_mut::<T>() {
                *slot = value;
                true
            } else {
                false
            }
        };
        if updated {
            WorldCore::notify_var_changed(self.core, name);
        }
        updated
    }

    /// Subscribe to live updates of mutable variable `name`.
    pub fn on_var_changed(self, name: &str, f: impl FnMut(WorldRef<'_>) + 'static) {
        // SAFETY: single-threaded world access.
        unsafe { &mut *self.core.as_ptr() }
            .var_listeners
            .entry(name.to_owned())
            .or_default()
            .push(Box::new(f));
    }

    #[must_use]
    pub fn entity_from_id<I: Into<Entity>>(self, id: I) -> EntityView<'a> {
        EntityView::new(self.core, EcsEntity::from_raw(id.into().0))
    }

    /// Look up entity at `path` (`a::b::c` or `a.b.c`), returning `None` when absent.
    #[must_use]
    pub fn try_lookup(self, path: &str) -> Option<EntityView<'a>> {
        if path.as_bytes().contains(&0) {
            return None;
        }
        // SAFETY: `self.core` is live for `'a`.
        unsafe { self.core.as_ref() }
            .lookup_path(path)
            .map(|id| EntityView::new(self.core, id))
    }

    /// Look up entity at `path`, returning a null entity view when absent.
    #[must_use]
    pub fn lookup(self, path: &str) -> EntityView<'a> {
        self.try_lookup(path)
            .unwrap_or(EntityView::new(self.core, EcsEntity::NULL))
    }

    /// Register component `T` (idempotent).
    pub fn component<T: ComponentId>(self) -> ComponentView<'a> {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let idx = core_mut.register_comp::<T>();
        let entity = core_mut.comps[idx].entity;
        ComponentView { core: self.core, comp_idx: idx, entity, _world: PhantomData }
    }

    /// [`component`](Self::component) verifying its world name matches `T::NAME`.
    pub fn component_named<T: ComponentId>(self, name: &str) -> ComponentView<'a> {
        assert_eq!(name, T::NAME, "a component's world name is its type's name");
        self.component::<T>()
    }

    /// Component entity id for `T` (`Entity(0)` when not registered).
    #[must_use]
    pub fn component_id<T: ComponentId>(self) -> Entity {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        core_mut
            .resolve_comp::<T>()
            .map_or(Entity(0), |idx| Entity(core_mut.comps[idx].entity.raw()))
    }

    /// Set singleton component `v` (stored on `T`'s own component entity).
    pub fn set<T: ComponentId>(self, v: T) {
        let c = self.component_id::<T>();
        if c.0 != 0 {
            EntityView::new(self.core, EcsEntity::from_raw(c.0)).set(v);
        }
    }

    /// Build a query over `Q`.
    #[must_use]
    pub fn new_query<Q: QueryTuple>(self) -> Query<'a, Q> {
        self.query::<Q>().build()
    }

    #[must_use]
    pub fn query<Q: QueryTuple>(self) -> QueryBuilder<'a, Q> {
        QueryBuilder::new(self.core)
    }

    #[must_use]
    pub fn system_named<Q: QueryTuple + 'static>(self, name: &str) -> SystemBuilder<'a, Q> {
        SystemBuilder::new(self.core, name)
    }

    #[must_use]
    pub fn observer_named<Q: QueryTuple + 'static>(self, name: &str) -> ObserverBuilder<'a, Q> {
        ObserverBuilder::new(self.core, name)
    }

    /// Run all scheduled systems once in phase order with timestep `dt`.
    pub fn progress_time(self, dt: f32) -> bool {
        let more = WorldCore::progress_time(self.core, dt.max(f32::MIN_POSITIVE));
        host::rethrow();
        more
    }

    /// Run a single system entity once with timestep `dt`.
    pub fn run_system(self, system: Entity, dt: f32) {
        if system.0 == 0 {
            return;
        }
        WorldCore::run_system(self.core, EcsEntity::from_raw(system.0), dt);
        host::rethrow();
    }

    /// Serve a Blaze ECS Explorer HTTP request directly against the underlying `blaze_ecs::World`.
    pub fn handle_explorer_http<'b>(
        self,
        raw_http: &[u8],
        alloc: Alloc<'b>,
    ) -> Result<blaze_own::Vec<u8, Alloc<'b>>, blaze_own::AllocFailure> {
        // SAFETY: single-threaded world access; `self.core` is backed by `UnsafeCell`.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let w_alloc = core_mut.alloc;
        let cap = with alloc = w_alloc {
            blaze_ecs::handle_http_request(core_mut.ecs_mut(), raw_http)?
        };
        let mut out = blaze_own::Vec::with_capacity_in(cap.len(), alloc);
        out.extend_from_slice(cap.as_slice());
        with alloc = w_alloc {
            cap.free();
        }
        Ok(out)
    }
}

/// A registered component handle for declaring Flecs 4.2 relationship and instantiation traits.
pub struct ComponentView<'a> {
    core: NonNull<WorldCore>,
    comp_idx: usize,
    entity: EcsEntity,
    _world: PhantomData<&'a WorldCore>,
}

impl ComponentView<'_> {
    /// Declare trait `F` on this component/relationship.
    pub fn add_trait<F: FlecsTrait>(self) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let b = core_mut.ecs().builtins();
        let alloc = core_mut.alloc;
        match F::TRAIT {
            TraitKind::Exclusive => with alloc = alloc {
                let _ = core_mut.ecs_mut().add_tag(self.entity, b.exclusive);
            },
            TraitKind::Symmetric => with alloc = alloc {
                let _ = core_mut.ecs_mut().add_tag(self.entity, b.symmetric);
            },
            TraitKind::Transitive => with alloc = alloc {
                let _ = core_mut.ecs_mut().add_tag(self.entity, b.transitive);
            },
            TraitKind::Acyclic => with alloc = alloc {
                let _ = core_mut.ecs_mut().add_tag(self.entity, b.acyclic);
            },
            TraitKind::Traversable => with alloc = alloc {
                let _ = core_mut.ecs_mut().add_tag(self.entity, b.traversable);
            },
            TraitKind::Sparse => {
                let mark = core_mut.comps[self.comp_idx].mark_sparse;
                mark(core_mut.ecs_mut(), alloc);
                with alloc = alloc {
                    let _ = core_mut.ecs_mut().add_tag(self.entity, b.sparse);
                }
            }
            TraitKind::DontFragment => with alloc = alloc {
                let _ = core_mut.ecs_mut().add_tag(self.entity, b.dont_fragment);
            },
            TraitKind::CanToggle => {
                let mark = core_mut.comps[self.comp_idx].mark_toggleable;
                mark(core_mut.ecs_mut(), alloc);
                with alloc = alloc {
                    let _ = core_mut.ecs_mut().add_tag(self.entity, b.can_toggle);
                }
            }
            TraitKind::Inherit => {
                core_mut.comps[self.comp_idx].on_instantiate = OnInstantiate::Inherit;
                let set_inst = core_mut.comps[self.comp_idx].set_on_instantiate;
                set_inst(core_mut.ecs_mut(), OnInstantiate::Inherit, alloc);
            }
            TraitKind::DontInherit => {
                core_mut.comps[self.comp_idx].on_instantiate = OnInstantiate::DontInherit;
                let set_inst = core_mut.comps[self.comp_idx].set_on_instantiate;
                set_inst(core_mut.ecs_mut(), OnInstantiate::DontInherit, alloc);
            }
            TraitKind::Copy => {
                core_mut.comps[self.comp_idx].on_instantiate = OnInstantiate::Copy;
                let set_inst = core_mut.comps[self.comp_idx].set_on_instantiate;
                set_inst(core_mut.ecs_mut(), OnInstantiate::Copy, alloc);
            }
            TraitKind::Reflexive
            | TraitKind::PairIsTag
            | TraitKind::Relationship
            | TraitKind::Target
            | TraitKind::Trait
            | TraitKind::Final
            | TraitKind::Singleton
            | TraitKind::Inheritable => {}
        }
        self
    }

    /// `(With, id)`: adding this component automatically attaches `id`.
    pub fn with(self, id: impl IntoId) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let req = id.into_id(core_mut);
        if req != ResolvedId::Null {
            let cid = core_mut.comps[self.comp_idx].cid;
            let trigger = ResolvedId::Component { cid, entity: self.entity };
            core_mut.with_rules.entry(trigger).or_default().push(req);
        }
        self
    }

    /// `(OneOf, parent)`: targets of this relationship must be children of `parent`.
    pub fn one_of(self, parent: impl IntoId) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        if let Some(scope) = parent.into_id(core_mut).as_entity() {
            let alloc = core_mut.alloc;
            with alloc = alloc {
                let _ = core_mut.ecs_mut().set_one_of(self.entity, scope);
            }
        }
        self
    }

    /// Make this component a child of `parent` while keeping its bare name resolvable as an alias.
    pub fn child_of_aliased(self, parent: impl IntoId) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let p = parent
            .into_id(core_mut)
            .as_entity()
            .expect("child_of_aliased a parent that is not alive");
        assert!(core_mut.is_alive(p), "child_of_aliased a parent that is not alive");
        let name = core_mut.comps[self.comp_idx].name;
        let _ = core_mut.reparent(self.entity, p);
        core_mut.aliases.insert(name.to_owned(), self.entity);
        self
    }

    /// Register this component's bare name as a root-level alias.
    pub fn aliased(self) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let name = core_mut.comps[self.comp_idx].name;
        core_mut.aliases.insert(name.to_owned(), self.entity);
        self
    }

    /// `OneOf` self: targets of this relationship must be children of this component entity.
    pub fn one_of_self(self) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let alloc = core_mut.alloc;
        with alloc = alloc {
            let _ = core_mut.ecs_mut().set_one_of(self.entity, self.entity);
        }
        self
    }

    /// `(OnDelete, action)` cleanup policy.
    pub fn on_delete(self, _action: flecs::Cleanup) -> Self {
        self
    }

    /// `(OnDeleteTarget, action)` cleanup policy when a relationship target is deleted.
    pub fn on_delete_target(self, action: flecs::Cleanup) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let policy = WorldCore::apply_cleanup(action);
        let alloc = core_mut.alloc;
        with alloc = alloc {
            let _ = core_mut.ecs_mut().set_on_delete_target(self.entity, policy);
        }
        self
    }

    /// Allow external/agent world edits to write this component (clears [`crate::HOST_OWNED`]).
    pub fn writable(self) -> Self {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        core_mut.comps[self.comp_idx].host_owned = false;
        let host_tag = core_mut.host_owned_tag;
        let alloc = core_mut.alloc;
        with alloc = alloc {
            let _ = core_mut.ecs_mut().remove_tag(self.entity, host_tag);
        }
        self
    }

    #[must_use]
    pub fn id(&self) -> Entity {
        Entity(self.entity.raw())
    }
}

/// The owning host ECS world backed by `blaze_ecs::World<'static>`.
pub struct World {
    core: Box<core::cell::UnsafeCell<WorldCore>>,
}

impl World {
    /// Construct a new host ECS world over `blaze-ecs` using the process heap capability.
    #[must_use]
    pub fn init_host() -> Self {
        Self::init_host_in(Heap::process().alloc())
    }

    /// Construct a new host ECS world over `blaze-ecs` using an explicit `Alloc<'static>`.
    #[must_use]
    pub fn init_host_in(alloc: Alloc<'static>) -> Self {
        host::mark_host();
        Self { core: WorldCore::new(alloc) }
    }

    #[must_use]
    pub fn world_ref(&self) -> WorldRef<'_> {
        let ptr = NonNull::new(self.core.get()).expect("UnsafeCell::get is non-null");
        WorldRef::from_non_null(ptr)
    }
}

macro_rules! forward {
    ($($(#[$m:meta])* fn $name:ident $(<$($g:ident $(: $b:path)?),*>)? ($($a:ident: $t:ty),*) $(-> $r:ty)?;)*) => {
        impl World {
            $(
                $(#[$m])*
                pub fn $name $(<$($g $(: $b)?),*>)? (&self, $($a: $t),*) $(-> $r)? {
                    self.world_ref().$name $(::<$($g),*>)? ($($a),*)
                }
            )*
        }
    };
}

forward! {
    #[must_use] fn as_ptr() -> *mut core::ffi::c_void;
    #[must_use] fn entity() -> EntityView<'_>;
    #[must_use] fn entity_named(path: &str) -> EntityView<'_>;
    #[must_use] fn prefab(path: &str) -> EntityView<'_>;
    #[must_use] fn module(path: &str) -> EntityView<'_>;
    fn define_template(path: &str, props: &'static [PropDef], apply: TemplateApplyFn) -> EntityView<'_>;
    fn define_const<T: VarValue>(name: &str, value: T);
    fn define_mut_var<T: VarValue>(name: &str, value: T);
    #[must_use] fn var<T: VarValue>(name: &str) -> T;
    #[must_use] fn try_var<T: VarValue>(name: &str) -> Option<T>;
    fn set_var<T: VarValue>(name: &str, value: T) -> bool;
    #[must_use] fn entity_from_id<I: Into<Entity>>(id: I) -> EntityView<'_>;
    #[must_use] fn try_lookup(path: &str) -> Option<EntityView<'_>>;
    #[must_use] fn lookup(path: &str) -> EntityView<'_>;
    fn component<T: ComponentId>() -> ComponentView<'_>;
    fn component_named<T: ComponentId>(name: &str) -> ComponentView<'_>;
    #[must_use] fn component_id<T: ComponentId>() -> Entity;
    fn set<T: ComponentId>(v: T);
    #[must_use] fn new_query<Q: QueryTuple>() -> Query<'_, Q>;
    #[must_use] fn query<Q: QueryTuple>() -> QueryBuilder<'_, Q>;
    fn progress_time(dt: f32) -> bool;
    fn run_system(system: Entity, dt: f32);
}

impl World {
    pub fn on_var_changed(&self, name: &str, f: impl FnMut(WorldRef<'_>) + 'static) {
        self.world_ref().on_var_changed(name, f);
    }

    #[must_use]
    pub fn system_named<Q: QueryTuple + 'static>(&self, name: &str) -> SystemBuilder<'_, Q> {
        self.world_ref().system_named::<Q>(name)
    }

    #[must_use]
    pub fn observer_named<Q: QueryTuple + 'static>(&self, name: &str) -> ObserverBuilder<'_, Q> {
        self.world_ref().observer_named::<Q>(name)
    }
}

/// Singletons: stored on their component's own entity.
impl<R> Get<R> for WorldRef<'_> {
    fn try_get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> Option<R> {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let ent = Q::resolved(core_mut).as_entity()?;
        EntityView::new(self.core, ent).try_get::<Q>(f)
    }

    fn get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> R {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let ent = Q::resolved(core_mut)
            .as_entity()
            .unwrap_or(EcsEntity::NULL);
        EntityView::new(self.core, ent).get::<Q>(f)
    }
}

impl<R> Get<R> for &World {
    fn try_get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> Option<R> {
        self.world_ref().try_get::<Q>(f)
    }

    fn get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> R {
        self.world_ref().get::<Q>(f)
    }
}
