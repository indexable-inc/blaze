//! [`World`] (owning host world backed by `blaze-ecs`) and [`WorldRef`] (lightweight `Copy` handle).
use crate::checked::record_error;
use crate::engine::{ResolvedId, WorldCore, fatal_error};
use crate::flecs::{self, TraitKind};
use crate::query::{QueryBuilder, QueryTuple};
use crate::script::{PropDef, TemplateApplyFn};
use crate::system::{ObserverBuilder, SystemBuilder};
use crate::{Access, ComponentId, Entity, EntityView, Get, IntoId, Query, VarValue, host};
use blaze_ecs::{Entity as EcsEntity, OnInstantiate};
use blaze_own::{Alloc, AllocFailure, DropWith, Heap, cap};
use core::cell::RefCell;
use std::rc::Rc;

/// A borrowed handle into a [`World`].
#[derive(Clone, Copy)]
pub struct WorldRef<'a> {
    pub(crate) core: &'a RefCell<WorldCore>,
}

impl<'a> WorldRef<'a> {
    pub(crate) fn from_cell(core: &'a RefCell<WorldCore>) -> Self {
        Self { core }
    }

    /// Number of live entities in the underlying `blaze-ecs` world.
    #[must_use]
    pub fn alive_count(self) -> usize {
        self.core.borrow().ecs().live_count()
    }

    /// Reconstruct a [`WorldRef`] from an opaque pointer handed across the module ABI.
    ///
    /// # Safety
    /// `p` must be the unchanged pointer from [`World::as_ptr`] or [`WorldRef::as_ptr`]
    /// with the same runtime layout. Its owner must stay live and shared for `'a`.
    /// Only the owning thread may use the pointer or the returned handle.
    // SAFETY: null and alignment checks cannot establish that the erased
    // pointer names the host's RefCell or bound the returned lifetime.
    #[must_use]
    pub unsafe fn from_ptr(p: *mut core::ffi::c_void) -> Self {
        let cell = p.cast::<RefCell<WorldCore>>();
        if cell.is_null() || !cell.is_aligned() {
            fatal_error("WorldRef::from_ptr: invalid pointer");
        }
        // SAFETY: the caller guarantees the original shared cell's provenance,
        // lifetime and thread affinity. RefCell arbitrates all interior borrows.
        Self::from_cell(unsafe { &*cell })
    }

    /// Opaque borrowed pointer for module ABI glue. Return only through [`Self::from_ptr`].
    #[must_use]
    pub fn as_ptr(self) -> *mut core::ffi::c_void {
        core::ptr::from_ref(self.core).cast_mut().cast()
    }

    /// Spawn a new unnamed entity.
    #[must_use]
    pub fn entity(self) -> EntityView<'a> {
        let id = self.core.borrow_mut().spawn_entity();
        EntityView::new(self.core, id)
    }

    /// Fetch or create the entity at hierarchical `path` (`a::b::c` or `a.b.c`), creating missing parents.
    #[must_use]
    pub fn entity_named(self, path: &str) -> EntityView<'a> {
        if path.as_bytes().contains(&0) {
            record_error(-1, "entity path contains NUL");
            return EntityView::new(self.core, EcsEntity::NULL);
        }
        let id = self.core.borrow_mut().ensure_named_path(path);
        EntityView::new(self.core, id)
    }

    /// Create or fetch a prefab at `path` (`ui::Button`), adding `Prefab` and `OrderedChildren`.
    #[must_use]
    pub fn prefab(self, path: &str) -> EntityView<'a> {
        let e = self.entity_named(path);
        if e.id.is_null() {
            return e;
        }
        e.add(flecs::Prefab::ID);
        e.add(flecs::OrderedChildren::ID);
        e
    }

    /// Create or fetch a module scope at `path` (`ui::inline`), adding `Module` and `OrderedChildren`.
    #[must_use]
    pub fn module(self, path: &str) -> EntityView<'a> {
        let e = self.entity_named(path);
        if e.id.is_null() {
            return e;
        }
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
        if path.as_bytes().contains(&0) {
            record_error(-1, "template path contains NUL");
            return EntityView::new(self.core, EcsEntity::NULL);
        }
        let id = self.core.borrow_mut().define_template(path, props, apply);
        EntityView::new(self.core, id)
    }

    /// Define an immutable scene variable (`const` / `export const`).
    pub fn define_const<T: VarValue>(self, name: &str, value: T) {
        let previous = self.core.borrow_mut().define_var(name, value, false);
        drop(previous);
    }

    /// Define a mutable scene variable (`export mut`, editable live via [`Self::set_var`] / [`Self::set_mut_var`]).
    pub fn define_mut_var<T: VarValue>(self, name: &str, value: T) {
        let previous = self.core.borrow_mut().define_var(name, value, true);
        drop(previous);
    }

    /// Read a required scene variable. Use [`Self::try_var`] for recoverable lookups.
    /// A missing or mistyped required variable terminates the host with a diagnostic.
    #[must_use]
    pub fn var<T: VarValue>(self, name: &str) -> T {
        match self.try_var::<T>(name) {
            Some(value) => value,
            None => fatal_error(&format!("scene variable `{name}` ({}) is not defined", core::any::type_name::<T>())),
        }
    }

    /// Read a typed scene variable if defined with type `T`.
    #[must_use]
    pub fn try_var<T: VarValue>(self, name: &str) -> Option<T> {
        // Pin this version across Clone, even if it replaces its own variable.
        let value = Rc::clone(&self.core.borrow().vars.get(name)?.value);
        value.downcast_ref::<T>().cloned()
    }

    /// Update a mutable scene variable and notify registered [`Self::on_var_changed`] listeners.
    pub fn set_var<T: VarValue>(self, name: &str, value: T) -> bool {
        let previous = {
            let mut core_mut = self.core.borrow_mut();
            let Some(entry) = core_mut.vars.get_mut(name) else {
                return false;
            };
            if !entry.mutable || !entry.value.is::<T>() {
                return false;
            }
            core::mem::replace(&mut entry.value, Rc::new(value))
        };
        // The old value's destructor may itself use a world handle.
        drop(previous);
        WorldCore::notify_var_changed(self.core, name);
        true
    }

    /// Subscribe to live updates of mutable variable `name`.
    pub fn on_var_changed(self, name: &str, f: impl FnMut(WorldRef<'_>) + 'static) {
        self.core.borrow_mut()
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
        self.core.borrow()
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
        let mut core_mut = self.core.borrow_mut();
        let comp_idx = core_mut.register_comp::<T>();
        let entity = comp_idx.and_then(|idx| core_mut.comps.get(idx)).map_or(EcsEntity::NULL, |c| c.entity);
        ComponentView { core: self.core, comp_idx, entity }
    }

    /// [`component`](Self::component) verifying its world name matches `T::NAME`.
    pub fn component_named<T: ComponentId>(self, name: &str) -> ComponentView<'a> {
        if name != T::NAME {
            record_error(-1, &format!("component name {name} does not match {}", T::NAME));
            return ComponentView { core: self.core, comp_idx: None, entity: EcsEntity::NULL };
        }
        self.component::<T>()
    }

    /// Component entity id for `T` (`Entity(0)` when not registered).
    #[must_use]
    pub fn component_id<T: ComponentId>(self) -> Entity {
        let mut core_mut = self.core.borrow_mut();
        core_mut
            .resolve_comp::<T>()
            .and_then(|idx| core_mut.comps.get(idx))
            .map_or(Entity(0), |c| Entity(c.entity.raw()))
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
        !host::module_failed() && more
    }

    /// Run a single system entity once with timestep `dt`.
    pub fn run_system(self, system: Entity, dt: f32) {
        if system.0 == 0 {
            return;
        }
        WorldCore::run_system(self.core, EcsEntity::from_raw(system.0), dt);
        host::module_failed();
    }

    /// Serve a Blaze ECS Explorer HTTP request directly against the underlying `blaze_ecs::World`.
    pub fn handle_explorer_http(
        self,
        raw_http: &[u8],
    ) -> Result<cap::Vec<u8>, AllocFailure> using alloc: Alloc<'_> {
        if let Err(reject) = validate_explorer_http(raw_http) {
            return explorer_reject_response(reject);
        }
        let (w_alloc, cap, retired) = {
            let Ok(mut world) = self.core.try_borrow_mut() else {
                record_error(-1, "Explorer called while world is borrowed");
                return explorer_http_error(409, "Conflict", "world is currently borrowed");
            };
            // The generic Explorer can access any component outside the typed borrow tracker.
            if !world.active_borrows.is_empty() {
                record_error(-1, "Explorer called during a component borrow");
                return explorer_http_error(409, "Conflict", "component borrow is active");
            }
            if world.ecs().is_deferred() {
                record_error(-1, "Explorer called during a deferred scope");
                return explorer_http_error(409, "Conflict", "deferred scope is active");
            }
            let live_before = world.ecs().live_count();
            let w_alloc = world.alloc;
            let response = with alloc = w_alloc {
                blaze_ecs_explorer::handle_http_request(world.ecs_mut(), raw_http)
            };
            let retired = if world.ecs().live_count() < live_before {
                world.reap_dead_metadata()
            } else {
                (Vec::new(), Vec::new())
            };
            let cap = match response {
                Ok(cap) => cap,
                Err(error) => {
                    drop(world);
                    drop(retired);
                    return Err(error);
                }
            };
            (w_alloc, cap, retired)
        };
        drop(retired);
        let copied = cap::Vec::try_from_slice(cap.as_slice());
        cap.drop_with(w_alloc);
        copied
    }
}

/// A registered component handle for declaring Flecs 4.2 relationship and instantiation traits.
pub struct ComponentView<'a> {
    core: &'a RefCell<WorldCore>,
    comp_idx: Option<usize>,
    entity: EcsEntity,
}

impl ComponentView<'_> {
    /// Declare a trait on this component/relationship.
    pub fn add_trait(self, kind: TraitKind) -> Self {
        let mut core_mut = self.core.borrow_mut();
        let Some(idx) = self.comp_idx else { return self };
        let Some(component) = core_mut.comps.get(idx) else { return self };
        let b = core_mut.ecs().builtins();
        let alloc = core_mut.alloc;
        let tag = match kind {
            TraitKind::Exclusive => b.exclusive,
            TraitKind::Symmetric => b.symmetric,
            TraitKind::Transitive => b.transitive,
            TraitKind::Acyclic => b.acyclic,
            TraitKind::Traversable => b.traversable,
            TraitKind::DontFragment => b.dont_fragment,
            TraitKind::Sparse => {
                let mark = component.mark_sparse;
                if let Err(error) = mark(core_mut.ecs_mut(), alloc) {
                    record_error(-1, &format!("register sparse component: {error}"));
                    return self;
                }
                b.sparse
            }
            TraitKind::CanToggle => {
                let mark = component.mark_toggleable;
                if let Err(error) = mark(core_mut.ecs_mut(), alloc) {
                    record_error(-1, &format!("register toggleable component: {error}"));
                    return self;
                }
                b.can_toggle
            }
            TraitKind::Inherit | TraitKind::DontInherit | TraitKind::Copy => {
                let policy = if matches!(kind, TraitKind::Inherit) {
                    OnInstantiate::Inherit
                } else if matches!(kind, TraitKind::DontInherit) {
                    OnInstantiate::DontInherit
                } else {
                    OnInstantiate::Copy
                };
                let set_inst = component.set_on_instantiate;
                match set_inst(core_mut.ecs_mut(), policy, alloc) {
                    Ok(_) => {
                        if let Some(component) = core_mut.comps.get_mut(idx) {
                            component.on_instantiate = policy;
                        }
                    }
                    Err(error) => record_error(-1, &format!("register OnInstantiate policy: {error}")),
                }
                return self;
            }
            TraitKind::Reflexive
            | TraitKind::PairIsTag
            | TraitKind::Relationship
            | TraitKind::Target
            | TraitKind::Trait
            | TraitKind::Final
            | TraitKind::Singleton
            | TraitKind::Inheritable => return self,
        };
        with alloc = alloc {
            if let Err(error) = core_mut.ecs_mut().add_tag(self.entity, tag) {
                record_error(-1, &format!("register component trait: {error}"));
            }
        }
        self
    }

    /// `(With, id)`: adding this component automatically attaches `id`.
    pub fn with(self, id: impl IntoId) -> Self {
        let Some(idx) = self.comp_idx else { return self };
        let mut core_mut = self.core.borrow_mut();
        let req = id.into_id(&mut core_mut);
        if req != ResolvedId::Null {
            let Some(component) = core_mut.comps.get(idx) else { return self };
            let cid = component.cid;
            let trigger = ResolvedId::Component { cid, entity: self.entity };
            let required = core_mut.with_rules.entry(trigger).or_default();
            if !required.contains(&req) {
                required.push(req);
            }
        }
        self
    }

    /// `(OneOf, parent)`: targets of this relationship must be children of `parent`.
    pub fn one_of(self, parent: impl IntoId) -> Self {
        if self.comp_idx.is_none() {
            return self;
        }
        let mut core_mut = self.core.borrow_mut();
        if let Some(scope) = parent.into_id(&mut core_mut).as_entity() {
            let alloc = core_mut.alloc;
            with alloc = alloc {
                if let Err(error) = core_mut.ecs_mut().set_one_of(self.entity, scope) {
                    record_error(-1, &format!("register OneOf scope: {error}"));
                }
            }
        } else {
            record_error(-1, "OneOf scope is not an entity");
        }
        self
    }

    /// Make this component a child of `parent` while keeping its bare name resolvable as an alias.
    pub fn child_of_aliased(self, parent: impl IntoId) -> Self {
        let Some(idx) = self.comp_idx else { return self };
        let mut core_mut = self.core.borrow_mut();
        let Some(p) = parent.into_id(&mut core_mut).as_entity().filter(|&p| core_mut.is_alive(p)) else {
            record_error(-1, "child_of_aliased requires a live parent");
            return self;
        };
        let Some(component) = core_mut.comps.get(idx) else { return self };
        let name = component.name;
        if let Err(error) = core_mut.reparent(self.entity, p) {
            record_error(-1, &format!("reparent aliased component: {error}"));
            return self;
        }
        core_mut.aliases.insert(name.to_owned(), self.entity);
        self
    }

    /// Register this component's bare name as a root-level alias.
    pub fn aliased(self) -> Self {
        let Some(idx) = self.comp_idx else { return self };
        let mut core_mut = self.core.borrow_mut();
        let Some(component) = core_mut.comps.get(idx) else { return self };
        let name = component.name;
        core_mut.aliases.insert(name.to_owned(), self.entity);
        self
    }

    /// `OneOf` self: targets of this relationship must be children of this component entity.
    pub fn one_of_self(self) -> Self {
        let scope = self.id();
        self.one_of(scope)
    }

    /// `(OnDelete, action)` cleanup policy.
    pub fn on_delete(self, _action: flecs::Cleanup) -> Self {
        self
    }

    /// `(OnDeleteTarget, action)` cleanup policy when a relationship target is deleted.
    pub fn on_delete_target(self, action: flecs::Cleanup) -> Self {
        if self.comp_idx.is_none() {
            return self;
        }
        let mut core_mut = self.core.borrow_mut();
        let policy = WorldCore::apply_cleanup(action);
        let alloc = core_mut.alloc;
        with alloc = alloc {
            if let Err(error) = core_mut.ecs_mut().set_on_delete_target(self.entity, policy) {
                record_error(-1, &format!("register OnDeleteTarget policy: {error}"));
            }
        }
        self
    }

    /// Allow external/agent world edits to write this component (clears [`crate::HOST_OWNED`]).
    pub fn writable(self) -> Self {
        let Some(idx) = self.comp_idx else { return self };
        let mut core_mut = self.core.borrow_mut();
        let host_tag = core_mut.host_owned_tag;
        let alloc = core_mut.alloc;
        with alloc = alloc {
            if let Err(error) = core_mut.ecs_mut().remove_tag(self.entity, host_tag) {
                record_error(-1, &format!("remove HostOwned tag: {error}"));
                return self;
            }
        }
        if let Some(component) = core_mut.comps.get_mut(idx) {
            component.host_owned = false;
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
    core: Box<RefCell<WorldCore>>,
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
        match Self::try_init_host_in(alloc) {
            Ok(world) => world,
            Err(error) => fatal_error(&format!("ECS initialization failed: {error}")),
        }
    }

    /// Try to initialize a host world, reporting ECS construction failures.
    pub fn try_init_host_in(alloc: Alloc<'static>) -> Result<Self, crate::FlecsError> {
        let core = WorldCore::try_new(alloc)?;
        host::mark_host();
        Ok(Self { core })
    }

    #[must_use]
    pub fn world_ref(&self) -> WorldRef<'_> {
        WorldRef::from_cell(&self.core)
    }

    #[must_use]
    pub fn as_ptr(&self) -> *mut core::ffi::c_void {
        self.world_ref().as_ptr()
    }

    #[must_use]
    pub fn entity(&self) -> EntityView<'_> {
        self.world_ref().entity()
    }

    #[must_use]
    pub fn entity_named(&self, path: &str) -> EntityView<'_> {
        self.world_ref().entity_named(path)
    }

    #[must_use]
    pub fn prefab(&self, path: &str) -> EntityView<'_> {
        self.world_ref().prefab(path)
    }

    #[must_use]
    pub fn module(&self, path: &str) -> EntityView<'_> {
        self.world_ref().module(path)
    }

    pub fn define_template(&self, path: &str, props: &'static [PropDef], apply: TemplateApplyFn) -> EntityView<'_> {
        self.world_ref().define_template(path, props, apply)
    }

    pub fn define_const<T: VarValue>(&self, name: &str, value: T) {
        self.world_ref().define_const::<T>(name, value)
    }

    pub fn define_mut_var<T: VarValue>(&self, name: &str, value: T) {
        self.world_ref().define_mut_var::<T>(name, value)
    }

    #[must_use]
    pub fn var<T: VarValue>(&self, name: &str) -> T {
        self.world_ref().var::<T>(name)
    }

    #[must_use]
    pub fn try_var<T: VarValue>(&self, name: &str) -> Option<T> {
        self.world_ref().try_var::<T>(name)
    }

    pub fn set_var<T: VarValue>(&self, name: &str, value: T) -> bool {
        self.world_ref().set_var::<T>(name, value)
    }

    #[must_use]
    pub fn entity_from_id<I: Into<Entity>>(&self, id: I) -> EntityView<'_> {
        self.world_ref().entity_from_id::<I>(id)
    }

    #[must_use]
    pub fn try_lookup(&self, path: &str) -> Option<EntityView<'_>> {
        self.world_ref().try_lookup(path)
    }

    #[must_use]
    pub fn lookup(&self, path: &str) -> EntityView<'_> {
        self.world_ref().lookup(path)
    }

    pub fn component<T: ComponentId>(&self) -> ComponentView<'_> {
        self.world_ref().component::<T>()
    }

    pub fn component_named<T: ComponentId>(&self, name: &str) -> ComponentView<'_> {
        self.world_ref().component_named::<T>(name)
    }

    #[must_use]
    pub fn component_id<T: ComponentId>(&self) -> Entity {
        self.world_ref().component_id::<T>()
    }

    pub fn set<T: ComponentId>(&self, v: T) {
        self.world_ref().set::<T>(v)
    }

    #[must_use]
    pub fn new_query<Q: QueryTuple>(&self) -> Query<'_, Q> {
        self.world_ref().new_query::<Q>()
    }

    #[must_use]
    pub fn query<Q: QueryTuple>(&self) -> QueryBuilder<'_, Q> {
        self.world_ref().query::<Q>()
    }

    pub fn progress_time(&self, dt: f32) -> bool {
        self.world_ref().progress_time(dt)
    }

    pub fn run_system(&self, system: Entity, dt: f32) {
        self.world_ref().run_system(system, dt)
    }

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
        let ent = Q::resolved(&mut self.core.borrow_mut()).as_entity()?;
        EntityView::new(self.core, ent).try_get::<Q>(f)
    }

    fn get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> R {
        let ent = Q::resolved(&mut self.core.borrow_mut())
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

const MAX_EXPLORER_HEADER_BYTES: usize = 16 * 1024;
const MAX_EXPLORER_HEADERS: usize = 64;
const MAX_EXPLORER_TARGET_BYTES: usize = 2048;
const MAX_EXPLORER_QUERY_BYTES: usize = 1024;
const MAX_EXPLORER_QUERY_TERMS: usize = 64;
const MAX_EXPLORER_BODY_BYTES: usize = 256 * 1024;
const MAX_EXPLORER_REQUEST_BYTES: usize = MAX_EXPLORER_HEADER_BYTES + 4 + MAX_EXPLORER_BODY_BYTES;
const MAX_EXPLORER_JSON_DEPTH: usize = 32;

enum ExplorerReject {
    BadRequest(&'static str),
    PayloadTooLarge(&'static str),
    UriTooLong(&'static str),
    HeadersTooLarge(&'static str),
}

fn explorer_http_error(
    status: u16,
    reason: &'static str,
    message: &'static str,
) -> Result<cap::Vec<u8>, AllocFailure> using alloc: Alloc<'_> {
    let body = format!("{{\"error\":\"{message}\"}}");
    let response = format!(
        "HTTP/1.1 {status} {reason}\r\n\
         Content-Type: application/json\r\n\
         Content-Length: {}\r\n\
         Connection: close\r\n\
         \r\n\
         {body}",
        body.len(),
    );
    cap::Vec::try_from_slice(response.as_bytes())
}

fn explorer_reject_response(reject: ExplorerReject) -> Result<cap::Vec<u8>, AllocFailure> using alloc: Alloc<'_> {
    match reject {
        ExplorerReject::BadRequest(msg) => explorer_http_error(400, "Bad Request", msg),
        ExplorerReject::PayloadTooLarge(msg) => explorer_http_error(413, "Payload Too Large", msg),
        ExplorerReject::UriTooLong(msg) => explorer_http_error(414, "URI Too Long", msg),
        ExplorerReject::HeadersTooLarge(msg) => explorer_http_error(431, "Request Header Fields Too Large", msg),
    }
}

fn is_http_tchar(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_' | b'`' | b'|' | b'~'
        )
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn find_explorer_header_end(raw: &[u8]) -> Result<(usize, usize), ExplorerReject> {
    if raw.is_empty() {
        return Err(ExplorerReject::BadRequest("empty HTTP request"));
    }
    let scan_limit = raw.len().min(MAX_EXPLORER_HEADER_BYTES.saturating_add(1));
    let mut i = 0usize;
    while i < scan_limit {
        if raw.get(i..i.saturating_add(4)) == Some(b"\r\n\r\n") {
            return Ok((i, i.saturating_add(4)));
        }
        if raw.get(i..i.saturating_add(2)) == Some(b"\n\n") {
            return Ok((i, i.saturating_add(2)));
        }
        i = i.saturating_add(1);
    }
    if raw.len() > MAX_EXPLORER_HEADER_BYTES {
        let prefix = raw.get(..MAX_EXPLORER_HEADER_BYTES).unwrap_or(raw);
        let first_line_end = prefix.iter().position(|&b| b == b'\n').unwrap_or(prefix.len());
        if first_line_end > MAX_EXPLORER_TARGET_BYTES.saturating_add(32) {
            if let Some(sp) = prefix.get(..17).and_then(|head| head.iter().position(|&b| b == b' ')) {
                if sp > 0 && prefix.get(..sp).is_some_and(|m| m.iter().all(u8::is_ascii_uppercase)) {
                    return Err(ExplorerReject::UriTooLong("request target too long"));
                }
            }
        }
        return Err(ExplorerReject::HeadersTooLarge("HTTP header section exceeds limit"));
    }
    Err(ExplorerReject::BadRequest("incomplete HTTP header section"))
}

fn validate_percent_encoded(
    input: &str,
    reject_slashes: bool,
    reject_dot_segments: bool,
) -> Result<(), ExplorerReject> {
    let bytes = input.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while let Some(&b) = bytes.get(i) {
        if b == b'%' {
            let (Some(&h), Some(&l)) = (bytes.get(i.saturating_add(1)), bytes.get(i.saturating_add(2))) else {
                return Err(ExplorerReject::BadRequest("truncated percent escape in target"));
            };
            let (Some(hi), Some(lo)) = (hex_nibble(h), hex_nibble(l)) else {
                return Err(ExplorerReject::BadRequest("invalid hex in percent escape"));
            };
            let byte = (hi << 4) | lo;
            if byte < 0x20 || byte == 0x7f {
                return Err(ExplorerReject::BadRequest("control character in percent escape"));
            }
            if reject_slashes && (byte == b'/' || byte == b'\\') {
                return Err(ExplorerReject::BadRequest("path separator in percent escape"));
            }
            decoded.push(byte);
            i = i.saturating_add(3);
        } else {
            decoded.push(b);
            i = i.saturating_add(1);
        }
    }
    let Ok(text) = core::str::from_utf8(&decoded) else {
        return Err(ExplorerReject::BadRequest("invalid UTF-8 in percent-encoded target"));
    };
    if reject_dot_segments && (text == "." || text == "..") {
        return Err(ExplorerReject::BadRequest("path traversal segment in target"));
    }
    Ok(())
}

fn json_value_contains_nul(value: &blaze_data::Value<Alloc<'_>>) -> bool {
    match value {
        blaze_data::Value::Text(s) => s.as_str().as_bytes().contains(&0),
        blaze_data::Value::Bytes(b) => b.as_slice().contains(&0),
        blaze_data::Value::List(items) => items.iter().any(json_value_contains_nul),
        blaze_data::Value::Map(map) => map
            .iter()
            .any(|(k, v)| k.as_bytes().contains(&0) || json_value_contains_nul(v)),
        blaze_data::Value::Null
        | blaze_data::Value::Bool(_)
        | blaze_data::Value::Int(_)
        | blaze_data::Value::Float(_) => false,
    }
}

fn validate_explorer_http(raw: &[u8]) -> Result<(), ExplorerReject> using alloc: Alloc<'_> {
    let (header_end, body_start) = find_explorer_header_end(raw)?;
    let header_bytes = raw
        .get(..header_end)
        .ok_or(ExplorerReject::BadRequest("malformed HTTP header bounds"))?;

    for (idx, &b) in header_bytes.iter().enumerate() {
        if b == 0 {
            return Err(ExplorerReject::BadRequest("NUL byte in HTTP headers"));
        }
        if b == b'\r' {
            if header_bytes.get(idx.saturating_add(1)) != Some(&b'\n') {
                return Err(ExplorerReject::BadRequest("bare CR in HTTP headers"));
            }
        } else if (b < 0x20 && b != b'\n' && b != b'\t') || b == 0x7f {
            return Err(ExplorerReject::BadRequest("control character in HTTP headers"));
        }
    }

    let Ok(header_str) = core::str::from_utf8(header_bytes) else {
        return Err(ExplorerReject::BadRequest("non-UTF-8 HTTP headers"));
    };

    let mut lines = header_str.split('\n');
    let Some(raw_req_line) = lines.next() else {
        return Err(ExplorerReject::BadRequest("missing HTTP request line"));
    };
    let req_line = raw_req_line.strip_suffix('\r').unwrap_or(raw_req_line);
    if req_line.as_bytes().contains(&b'\t') {
        return Err(ExplorerReject::BadRequest("tab in HTTP request line"));
    }

    let mut parts = req_line.split(' ');
    let (Some(method), Some(target), Some(version)) = (parts.next(), parts.next(), parts.next()) else {
        return Err(ExplorerReject::BadRequest("malformed HTTP request line"));
    };
    if parts.next().is_some() || method.is_empty() || target.is_empty() || version.is_empty() {
        return Err(ExplorerReject::BadRequest("malformed HTTP request line"));
    }
    if method.len() > 16 || !method.bytes().all(|b| b.is_ascii_uppercase()) {
        return Err(ExplorerReject::BadRequest("invalid HTTP method"));
    }
    if version != "HTTP/1.1" && version != "HTTP/1.0" {
        return Err(ExplorerReject::BadRequest("unsupported HTTP version"));
    }
    if target.len() > MAX_EXPLORER_TARGET_BYTES {
        return Err(ExplorerReject::UriTooLong("request target too long"));
    }
    if !target.starts_with('/') || target.starts_with("//") {
        return Err(ExplorerReject::BadRequest("invalid request target"));
    }
    if !target.bytes().all(|b| (0x21..=0x7e).contains(&b) && b != b'#' && b != b'\\') {
        return Err(ExplorerReject::BadRequest("invalid character in request target"));
    }

    let (route_path, query_opt) = match target.split_once('?') {
        Some((p, q)) => (p, Some(q)),
        None => (target, None),
    };
    if route_path != "/" {
        let rest = route_path.strip_prefix('/').unwrap_or("");
        for seg in rest.split('/') {
            if seg.is_empty() || seg == "." || seg == ".." {
                return Err(ExplorerReject::BadRequest("invalid path segment"));
            }
            validate_percent_encoded(seg, true, true)?;
        }
    }
    if let Some(query) = query_opt {
        if query.len() > MAX_EXPLORER_QUERY_BYTES {
            return Err(ExplorerReject::UriTooLong("query string too long"));
        }
        validate_percent_encoded(query, false, false)?;
        let mut param_count = 0usize;
        let mut filter_terms = 0usize;
        for pair in query.split('&') {
            if pair.is_empty() {
                continue;
            }
            param_count = param_count.saturating_add(1);
            if param_count > MAX_EXPLORER_QUERY_TERMS {
                return Err(ExplorerReject::BadRequest("too many query parameters"));
            }
            if let Some((k, v)) = pair.split_once('=') {
                if k == "with" || k == "without" {
                    for term in v.split(',') {
                        if !term.is_empty() {
                            filter_terms = filter_terms.saturating_add(1);
                            if filter_terms > MAX_EXPLORER_QUERY_TERMS {
                                return Err(ExplorerReject::BadRequest("too many query filter terms"));
                            }
                        }
                    }
                }
            }
        }
    }

    let mut header_count = 0usize;
    let mut content_length: Option<usize> = None;
    for raw_line in lines {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line.is_empty() {
            return Err(ExplorerReject::BadRequest("empty HTTP header line"));
        }
        header_count = header_count.saturating_add(1);
        if header_count > MAX_EXPLORER_HEADERS {
            return Err(ExplorerReject::HeadersTooLarge("too many HTTP headers"));
        }
        let Some((name, val)) = line.split_once(':') else {
            return Err(ExplorerReject::BadRequest("malformed HTTP header"));
        };
        if name.is_empty() || !name.bytes().all(is_http_tchar) {
            return Err(ExplorerReject::BadRequest("invalid HTTP header name"));
        }
        if name.eq_ignore_ascii_case("transfer-encoding") {
            return Err(ExplorerReject::BadRequest("Transfer-Encoding is not supported"));
        }
        if name.eq_ignore_ascii_case("content-length") {
            if content_length.is_some() {
                return Err(ExplorerReject::BadRequest("duplicate Content-Length header"));
            }
            let digits = val.trim_matches(|c| c == ' ' || c == '\t');
            if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                return Err(ExplorerReject::BadRequest("invalid Content-Length header"));
            }
            let Ok(len) = digits.parse::<usize>() else {
                return Err(ExplorerReject::PayloadTooLarge("Content-Length overflow"));
            };
            if len > MAX_EXPLORER_BODY_BYTES {
                return Err(ExplorerReject::PayloadTooLarge("Content-Length exceeds limit"));
            }
            content_length = Some(len);
        }
    }

    let actual_body = raw.get(body_start..).unwrap_or(&[]);
    if actual_body.len() > MAX_EXPLORER_BODY_BYTES || raw.len() > MAX_EXPLORER_REQUEST_BYTES {
        return Err(ExplorerReject::PayloadTooLarge("HTTP payload exceeds limit"));
    }
    if let Some(cl) = content_length {
        if body_start.checked_add(cl).is_none() {
            return Err(ExplorerReject::PayloadTooLarge("Content-Length overflow"));
        }
        if cl != actual_body.len() {
            return Err(ExplorerReject::BadRequest("Content-Length does not match body length"));
        }
    }

    if matches!(method, "POST" | "PUT" | "PATCH") {
        if actual_body.contains(&0) {
            return Err(ExplorerReject::BadRequest("request body contains NUL"));
        }
        let Ok(body_str) = core::str::from_utf8(actual_body) else {
            return Err(ExplorerReject::BadRequest("request body is not valid UTF-8"));
        };
        let trimmed = body_str.trim();
        if trimmed.is_empty() {
            if matches!(method, "PUT" | "PATCH") {
                return Err(ExplorerReject::BadRequest("PUT and PATCH require a JSON body"));
            }
        } else {
            let limits = blaze_json::Limits {
                most_bytes: MAX_EXPLORER_BODY_BYTES,
                most_depth: MAX_EXPLORER_JSON_DEPTH,
                most_number_len: 100,
                duplicates: blaze_json::Duplicates::Refuse,
            };
            let Ok(parsed) = blaze_json::read_in(trimmed.as_bytes(), limits, alloc) else {
                return Err(ExplorerReject::BadRequest("invalid JSON body"));
            };
            if json_value_contains_nul(&parsed) {
                return Err(ExplorerReject::BadRequest("JSON body contains NUL"));
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::DeferScope;

    fn run_explorer(world: &World, req: &[u8]) -> String {
        let alloc = blaze_own::testing::heap().alloc();
        let response = with alloc = alloc {
            world.world_ref().handle_explorer_http(req)
        };
        match response {
            Ok(bytes) => {
                let text = String::from_utf8_lossy(bytes.as_slice()).into_owned();
                bytes.drop_with(alloc);
                text
            }
            Err(_) => String::new(),
        }
    }

    #[test]
    fn explorer_http_accepts_valid_requests_and_rejects_oversized_limits() {
        let world = World::init_host();

        let ok = run_explorer(&world, b"GET /api/world HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(ok.starts_with("HTTP/1.1 200 OK\r\n"));

        let created = run_explorer(
            &world,
            b"POST /api/entity HTTP/1.1\r\nContent-Length: 16\r\n\r\n{\"name\":\"Probe\"}",
        );
        assert!(created.starts_with("HTTP/1.1 201 Created\r\n"));

        // 414 URI Too Long (target and query bounds).
        let long_target = format!("GET /{} HTTP/1.1\r\n\r\n", "a".repeat(MAX_EXPLORER_TARGET_BYTES + 1));
        let res_414_target = run_explorer(&world, long_target.as_bytes());
        assert!(res_414_target.starts_with("HTTP/1.1 414 URI Too Long\r\n"));

        let long_query = format!(
            "GET /api/query?with={} HTTP/1.1\r\n\r\n",
            "a".repeat(MAX_EXPLORER_QUERY_BYTES + 1)
        );
        let res_414_query = run_explorer(&world, long_query.as_bytes());
        assert!(res_414_query.starts_with("HTTP/1.1 414 URI Too Long\r\n"));

        // 431 Request Header Fields Too Large (header count and header section byte cap).
        let mut many_headers = String::from("GET /api/world HTTP/1.1\r\n");
        for i in 0..=MAX_EXPLORER_HEADERS {
            many_headers.push_str(&format!("X-H-{i}: v\r\n"));
        }
        many_headers.push_str("\r\n");
        let res_431_count = run_explorer(&world, many_headers.as_bytes());
        assert!(res_431_count.starts_with("HTTP/1.1 431 Request Header Fields Too Large\r\n"));

        let huge_header = format!(
            "GET /api/world HTTP/1.1\r\nX-Pad: {}\r\n\r\n",
            "a".repeat(MAX_EXPLORER_HEADER_BYTES + 16)
        );
        let res_431_bytes = run_explorer(&world, huge_header.as_bytes());
        assert!(res_431_bytes.starts_with("HTTP/1.1 431 Request Header Fields Too Large\r\n"));

        // 413 Payload Too Large (body cap and Content-Length overflow).
        let cl_overflow = b"POST /api/entity HTTP/1.1\r\nContent-Length: 99999999999999999999999999999\r\n\r\n";
        let res_413_overflow = run_explorer(&world, cl_overflow);
        assert!(res_413_overflow.starts_with("HTTP/1.1 413 Payload Too Large\r\n"));

        let big_body = " ".repeat(MAX_EXPLORER_BODY_BYTES + 1);
        let huge_payload = format!(
            "POST /api/entity HTTP/1.1\r\nContent-Length: {}\r\n\r\n{big_body}",
            big_body.len()
        );
        let res_413_body = run_explorer(&world, huge_payload.as_bytes());
        assert!(res_413_body.starts_with("HTTP/1.1 413 Payload Too Large\r\n"));
    }

    #[test]
    fn explorer_http_rejects_smuggling_traversal_control_chars_and_bad_json() {
        let world = World::init_host();
        let bad_requests: &[&[u8]] = &[
            b"",
            b"GET /api/world HTTP/1.1\r\n",
            b"GET\t/api/world HTTP/1.1\r\n\r\n",
            b"get /api/world HTTP/1.1\r\n\r\n",
            b"GET /api/world HTTP/1.9\r\n\r\n",
            b"GET http://evil/api/world HTTP/1.1\r\n\r\n",
            b"GET //api/world HTTP/1.1\r\n\r\n",
            b"GET /api/../world HTTP/1.1\r\n\r\n",
            b"GET /api/%2e%2e/world HTTP/1.1\r\n\r\n",
            b"GET /api/entity/1/tag/a%2fb HTTP/1.1\r\n\r\n",
            b"GET /api/entity/1/tag/bad%00tag HTTP/1.1\r\n\r\n",
            b"GET /api/world HTTP/1.1\r\nX-Null: a\x00b\r\n\r\n",
            b"GET /api/world HTTP/1.1\r\nX-Bare: a\rb\r\n\r\n",
            b"GET /api/world HTTP/1.1\r\nContent-Length : 0\r\n\r\n",
            b"GET /api/world HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n",
            b"POST /api/entity HTTP/1.1\r\nContent-Length: 2\r\n\r\n{\"name\":\"extra\"}",
            b"POST /api/entity HTTP/1.1\r\nContent-Length: 10\r\n\r\n{}",
            b"POST /api/entity HTTP/1.1\r\nContent-Length: 2\r\n\r\n\xff\xfe",
            b"POST /api/entity HTTP/1.1\r\nContent-Length: 5\r\n\r\n{bad}",
            b"POST /api/entity HTTP/1.1\r\nContent-Length: 18\r\n\r\n{\"name\":\"a\\u0000\"}",
            b"PUT /api/entity/1/component/Pos HTTP/1.1\r\nContent-Length: 0\r\n\r\n",
            b"PATCH /api/entity/1/component/Pos HTTP/1.1\r\nContent-Length: 13\r\n\r\n{\"x\":1,\"x\":2}",
        ];
        for &req in bad_requests {
            let resp = run_explorer(&world, req);
            assert!(resp.starts_with("HTTP/1.1 400 Bad Request\r\n"));
        }

        let dup_resp = run_explorer(
            &world,
            b"PATCH /api/entity/1/component/Pos HTTP/1.1\r\nContent-Length: 13\r\n\r\n{\"x\":1,\"x\":2}",
        );
        assert!(dup_resp.contains("invalid JSON body"));

        let nul_json_resp = run_explorer(
            &world,
            b"POST /api/entity HTTP/1.1\r\nContent-Length: 18\r\n\r\n{\"name\":\"a\\u0000\"}",
        );
        assert!(nul_json_resp.contains("JSON body contains NUL"));
    }

    #[test]
    fn explorer_http_returns_409_during_borrow_or_defer_and_reaps_deleted_entities() {
        let world = World::init_host();

        // Active RefCell borrow returns 409 Conflict instead of panicking.
        {
            let _borrowed = world.world_ref().core.borrow();
            let resp = run_explorer(&world, b"GET /api/world HTTP/1.1\r\n\r\n");
            assert!(resp.starts_with("HTTP/1.1 409 Conflict\r\n"));
        }

        // Active deferred scope returns 409 Conflict even with zero active component borrows.
        {
            let _defer = DeferScope::enter(world.world_ref().core);
            let resp = run_explorer(&world, b"GET /api/world HTTP/1.1\r\n\r\n");
            assert!(resp.starts_with("HTTP/1.1 409 Conflict\r\n"));
        }

        // DELETE via Explorer reaps harness shadow metadata (names/systems/observers).
        let target = world.entity_named("ExplorerTarget");
        let slot = EcsEntity::from_raw(target.id().0).slot();
        let req = format!("DELETE /api/entity/{slot} HTTP/1.1\r\n\r\n");
        let resp = run_explorer(&world, req.as_bytes());
        assert!(resp.starts_with("HTTP/1.1 200 OK\r\n"));
        assert!(world.try_lookup("ExplorerTarget").is_none());
        assert!(!world.world_ref().core.borrow().names.contains_key(&EcsEntity::from_raw(target.id().0)));
    }
}
