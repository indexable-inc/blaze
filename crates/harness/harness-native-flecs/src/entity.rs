//! Entities: [`Entity`] (generational `u64` id) and [`EntityView`] (a lightweight borrowed view in a world).
use crate::checked::record_error;
use crate::engine::{ResolvedId, WorldCore};
use crate::script::{Prop, SetPropsError};
use crate::{Access, ComponentId, Get, IntoId, WorldRef};
use blaze_ecs::Entity as EcsEntity;
use core::cell::RefCell;

/// A generational entity id (bit-identical to `blaze_ecs::Entity::raw()`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Entity(pub u64);

impl core::ops::Deref for Entity {
    type Target = u64;
    fn deref(&self) -> &u64 {
        &self.0
    }
}

impl From<u64> for Entity {
    fn from(id: u64) -> Self {
        Self(id)
    }
}

impl From<Entity> for u64 {
    fn from(e: Entity) -> Self {
        e.0
    }
}

impl From<EcsEntity> for Entity {
    fn from(e: EcsEntity) -> Self {
        Self(e.raw())
    }
}

impl From<Entity> for EcsEntity {
    fn from(e: Entity) -> Self {
        EcsEntity::from_raw(e.0)
    }
}

impl PartialEq<u64> for Entity {
    fn eq(&self, other: &u64) -> bool {
        self.0 == *other
    }
}

impl IntoId for Entity {
    fn into_id(self, core: &mut WorldCore) -> ResolvedId {
        core.resolve_entity_id(EcsEntity::from_raw(self.0))
    }
}

/// A borrowed entity handle in a world (`Copy`; valid for `'a`).
#[derive(Clone, Copy)]
pub struct EntityView<'a> {
    pub(crate) core: &'a RefCell<WorldCore>,
    pub(crate) id: EcsEntity,
}

impl core::fmt::Debug for EntityView<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "EntityView({})", self.id.raw())
    }
}

/// An entity's full dotted path ([`EntityView::path`]), formatted lazily via [`blaze_text::Show`].
#[derive(Clone, Copy)]
pub struct EntityPath<'a>(pub EntityView<'a>);

impl blaze_text::Show for EntityPath<'_> {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        self.0.path_into(out);
    }
}

impl core::fmt::Display for EntityPath<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl IntoId for EntityView<'_> {
    fn into_id(self, core: &mut WorldCore) -> ResolvedId {
        core.resolve_entity_id(self.id)
    }
}

impl<'a> EntityView<'a> {
    pub(crate) fn new(core: &'a RefCell<WorldCore>, id: EcsEntity) -> Self {
        Self { core, id }
    }

    #[must_use]
    pub fn id(self) -> Entity {
        Entity(self.id.raw())
    }

    #[must_use]
    pub fn world(self) -> WorldRef<'a> {
        WorldRef::from_cell(self.core)
    }

    /// Alive in its world (`0` never is).
    #[must_use]
    pub fn is_alive(self) -> bool {
        self.core.borrow().is_alive(self.id)
    }

    fn writable(self, what: &str) -> bool {
        if self.is_alive() {
            return true;
        }
        record_error(-1, &format!("{what} on entity {} that is not alive", self.id.raw()));
        false
    }

    /// Set component `v` (added if missing) on this entity.
    pub fn set<T: ComponentId>(self, v: T) -> Self {
        if !self.writable("set") {
            return self;
        }
        WorldCore::set_component(self.core, self.id, v);
        self
    }

    /// Set a data-bearing pair `(T, target)` with value `v` on this entity.
    pub fn set_pair<T: ComponentId>(self, target: impl IntoId, v: T) -> Self {
        if !self.writable("set_pair") {
            return self;
        }
        let target_ent = target.into_id(&mut self.core.borrow_mut()).as_entity();
        if let Some(t) = target_ent {
            WorldCore::set_component_pair(self.core, self.id, t, v);
        }
        self
    }

    /// Add a tag, component (default value), or pair.
    pub fn add(self, id: impl IntoId) -> Self {
        if !self.writable("add") {
            return self;
        }
        let resolved = id.into_id(&mut self.core.borrow_mut());
        WorldCore::add_id(self.core, self.id, resolved);
        self
    }

    /// [`add`](Self::add) returning any ECS constraint error recorded while running.
    pub fn try_add(self, id: impl IntoId) -> Result<Self, crate::FlecsError> {
        crate::checked(|| self.add(id))
    }

    /// Remove a tag, component, or pair.
    pub fn remove(self, id: impl IntoId) -> Self {
        if !self.writable("remove") {
            return self;
        }
        let resolved = id.into_id(&mut self.core.borrow_mut());
        WorldCore::remove_id(self.core, self.id, resolved);
        self
    }

    /// Whether this entity has `id` (directly or inherited via `IsA`).
    #[must_use]
    pub fn has(self, id: impl IntoId) -> bool {
        if !self.is_alive() {
            return false;
        }
        let resolved = id.into_id(&mut self.core.borrow_mut());
        self.core.borrow().has_id(self.id, resolved)
    }

    /// Whether this entity directly owns `id` (not inherited from a prefab).
    #[must_use]
    pub fn owns(self, id: impl IntoId) -> bool {
        if !self.is_alive() {
            return false;
        }
        let resolved = id.into_id(&mut self.core.borrow_mut());
        self.core.borrow().owns_id(self.id, resolved)
    }

    /// Whether this entity is a registered native reactive template.
    #[must_use]
    pub fn is_template(self) -> bool {
        self.core.borrow().is_template(self.id)
    }

    /// Apply props of native `template` on this entity (instantiating on first call, updating on later calls).
    pub fn set_props<'p>(self, template: Entity, props: &'p [(&'p str, Prop<'p>)]) -> Result<(), SetPropsError<'p>> {
        if !self.writable("set_props") {
            return Err(SetPropsError::Refused {
                props,
                refused: if props.len() >= 64 { u64::MAX } else { (1u64 << props.len()) - 1 },
                more: props.len() > 64,
            });
        }
        WorldCore::set_props(self.core, self.id, EcsEntity::from_raw(template.0), props)
    }

    /// Create or fetch a named child under this entity. If `self` is a `Prefab`, the child inherits `Prefab`;
    /// always adds `OrderedChildren`.
    #[must_use]
    pub fn child(self, name: &str) -> EntityView<'a> {
        if !self.writable("child") {
            return self;
        }
        if name.as_bytes().contains(&0) {
            record_error(-1, "child name contains NUL");
            return EntityView::new(self.core, EcsEntity::NULL);
        }
        let is_prefab = self.has(crate::flecs::Prefab::ID);
        if let Some(existing) = self.lookup_child(name) {
            return existing;
        }
        let e = self.world().entity();
        if e.id.is_null() {
            return e;
        }
        e.child_of(self);
        e.set_name(name);
        e.add(crate::flecs::OrderedChildren::ID);
        if is_prefab {
            e.add(crate::flecs::Prefab::ID);
        }
        e
    }

    /// Create an unnamed child under this entity. If `self` is a `Prefab`, the child inherits `Prefab`;
    /// always adds `OrderedChildren`.
    #[must_use]
    pub fn anon_child(self) -> EntityView<'a> {
        if !self.writable("anon_child") {
            return self;
        }
        let is_prefab = self.has(crate::flecs::Prefab::ID);
        let e = self.world().entity();
        if e.id.is_null() {
            return e;
        }
        e.child_of(self);
        e.add(crate::flecs::OrderedChildren::ID);
        if is_prefab {
            e.add(crate::flecs::Prefab::ID);
        }
        e
    }

    /// A clone of component `Q` (`&T`), if the entity has it.
    #[must_use]
    pub fn try_cloned<Q: Access>(self) -> Option<Q::C>
    where
        Q::C: Clone,
    {
        self.try_get::<Q>(|value| (*value).clone())
    }

    /// A clone of data-bearing pair `(T, target)`, if the entity has it (owned or inherited).
    #[must_use]
    pub fn try_cloned_pair<T: ComponentId>(self, target: impl IntoId) -> Option<T> {
        if !self.is_alive() || size_of::<T>() == 0 {
            return None;
        }
        let target_ent = target.into_id(&mut self.core.borrow_mut()).as_entity()?;
        let scope = crate::query::DeferScope::enter(self.core)?;
        let ptr = {
            let mut world = self.core.borrow_mut();
            let ptr = core::ptr::from_ref(world.get_component_pair::<T>(self.id, target_ent)?);
            world.active_borrows.push((core::any::TypeId::of::<T>(), false));
            ptr
        };
        // SAFETY: ECS defers pair replacement and despawn. The reservation
        // also delays direct pair-data removal and excludes Explorer writes.
        let result = unsafe { (&*ptr).clone() };
        scope.finish();
        Some(result)
    }

    /// Iterate direct children in deterministic order (snapshotted so `f` may mutate the world).
    pub fn each_child(self, mut f: impl FnMut(EntityView<'a>)) {
        if !self.is_alive() {
            return;
        }
        let children = self.core.borrow().children_of(self.id);
        for c in children {
            f(EntityView::new(self.core, c));
        }
    }

    /// Attach `(ChildOf, parent)`.
    pub fn child_of(self, parent: impl IntoId) -> Self {
        if !self.writable("child_of") {
            return self;
        }
        let p = parent.into_id(&mut self.core.borrow_mut()).as_entity();
        let Some(p) = p.filter(|&p| self.core.borrow().is_alive(p)) else {
            record_error(-1, "child_of requires a live parent");
            return self;
        };
        let child_of = self.core.borrow().ecs().child_of();
        WorldCore::add_id(self.core, self.id, ResolvedId::Pair(child_of, p));
        self
    }

    /// Inherit from `prefab` (`(IsA, prefab)`), instantiating its `Copy` components, pairs, and named parts.
    pub fn is_a(self, prefab: impl IntoId) -> Self {
        if !self.writable("is_a") {
            return self;
        }
        let p = prefab.into_id(&mut self.core.borrow_mut()).as_entity();
        let Some(p) = p.filter(|&p| self.core.borrow().is_alive(p)) else {
            record_error(-1, "is_a requires a live prefab");
            return self;
        };
        let is_a = self.core.borrow().ecs().is_a();
        WorldCore::add_id(self.core, self.id, ResolvedId::Pair(is_a, p));
        self
    }

    #[must_use]
    pub fn parent(self) -> Option<EntityView<'a>> {
        self.core.borrow()
            .parent_of(self.id)
            .map(|p| EntityView::new(self.core, p))
    }

    /// The `index`th target of relationship `rel` on this entity.
    #[must_use]
    pub fn target(self, rel: impl IntoId, index: i32) -> Option<EntityView<'a>> {
        let Ok(index) = usize::try_from(index) else { return None };
        if !self.is_alive() {
            return None;
        }
        let rel_ent = rel.into_id(&mut self.core.borrow_mut()).as_entity()?;
        let targets = self.core.borrow().targets_of(self.id, rel_ent);
        targets
            .get(index)
            .copied()
            .map(|t| EntityView::new(self.core, t))
    }

    /// Visit every target of relationship `rel` on this entity.
    pub fn each_target(self, rel: impl IntoId, mut f: impl FnMut(EntityView<'a>)) {
        if !self.is_alive() {
            return;
        }
        let Some(r) = rel.into_id(&mut self.core.borrow_mut()).as_entity() else { return };
        let targets = self.core.borrow().targets_of(self.id, r);
        for t in targets {
            f(EntityView::new(self.core, t));
        }
    }

    /// Local entity name, empty when unnamed.
    #[must_use]
    pub fn name(self) -> String {
        self.core.borrow().entity_name(self.id)
    }

    /// Full dotted entity path from root (`a.b.c` or `#id`).
    #[must_use]
    pub fn path(self) -> EntityPath<'a> {
        EntityPath(self)
    }

    /// Write full dotted path into `out`.
    pub fn path_into<P: blaze_text::Put + ?Sized>(self, out: &mut P) {
        // Snapshot the path while the world is borrowed. A caller's
        // Put implementation can rename or delete entities while writing.
        let core = self.core.borrow();
        let alloc = core.alloc;
        let path = with alloc = alloc {
            blaze_text::frame_text_in(|out| {
                core.entity_path_into(self.id, out);
                out
            })
        };
        let path = blaze_own::LinearGuard::new(path, |s| blaze_own::DropWith::drop_with(s, alloc));
        drop(core);
        out.put_str(path.as_str());
    }

    /// Set the local name of this entity (scoped to its parent).
    pub fn set_name(self, name: &str) -> Self {
        if !self.writable("set_name") {
            return self;
        }
        if name.as_bytes().contains(&0) {
            record_error(-1, "entity name contains NUL");
            return self;
        }
        self.core.borrow_mut().set_entity_name(self.id, name);
        self
    }

    /// Direct child named `name`, if present and alive.
    #[must_use]
    pub fn lookup_child(self, name: &str) -> Option<EntityView<'a>> {
        self.core.borrow()
            .lookup_child(self.id, name)
            .map(|c| EntityView::new(self.core, c))
    }

    /// Reorder children of an `OrderedChildren` parent.
    pub fn set_child_order(self, order: &[u64]) -> bool {
        self.core.borrow_mut().set_child_order(self.id, order)
    }

    /// Delete this entity and its descendants.
    pub fn destruct(self) {
        WorldCore::despawn(self.core, self.id);
    }
}

impl<R> Get<R> for EntityView<'_> {
    fn try_get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> Option<R> {
        if !self.is_alive() {
            return None;
        }
        crate::query::with_row::<Q, R>(self.core, self.id, f)
    }

    fn get<Q: Access>(self, f: impl FnOnce(Q::Out<'_>) -> R) -> R {
        let id = self.id.raw();
        match self.try_get::<Q>(f) {
            Some(result) => result,
            None => crate::engine::fatal_error(&format!("entity {id} cannot borrow {}", core::any::type_name::<Q::C>())),
        }
    }
}
