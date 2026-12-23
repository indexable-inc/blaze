//! Phased systems and synchronous observers over `blaze-ecs`.
//!
//! Put a dependent system in a later phase. Declaring reads or writes does not order systems.
//! If an observer misses an event, check deferred deletion and the outer flush.
use crate::engine::{FilterTerm, ObserverEntry, ObserverRunner, PendingObserver, ResolvedId, SystemEntry, WorldCore};
use crate::query::{Builder, QueryTuple, with_row};
use crate::{EntityView, IntoId, WorldRef};
use blaze_ecs::Entity as EcsEntity;
use core::cell::RefCell;
use std::rc::Rc;

/// Row iterator passed to a system or observer `each_iter` closure.
pub struct TableIter<'a, 'i> {
    core: &'a RefCell<WorldCore>,
    entities: &'i [EcsEntity],
    dt: f32,
    event: u64,
    pair_target: Option<EcsEntity>,
}

impl<'a> TableIter<'a, '_> {
    #[must_use]
    pub fn entity(&self, row: usize) -> EntityView<'a> {
        EntityView::new(self.core, self.entities.get(row).copied().unwrap_or(EcsEntity::NULL))
    }

    #[must_use]
    pub fn world(&self) -> WorldRef<'a> {
        WorldRef::from_cell(self.core)
    }

    #[must_use]
    pub fn delta_time(&self) -> f32 {
        self.dt
    }

    #[must_use]
    pub fn count(&self) -> usize {
        self.entities.len()
    }

    /// In an observer, the event id that fired it (compare with [`Event::id`]).
    #[must_use]
    pub fn event(&self) -> u64 {
        self.event
    }

    /// In an observer matching a pair term, the target entity of the firing pair.
    #[must_use]
    pub fn pair_target(&self, _index: i8) -> Option<EntityView<'a>> {
        self.pair_target.map(|t| EntityView::new(self.core, t))
    }
}

/// What fires an observer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// A component, tag, or pair was added.
    OnAdd,
    /// A component's value was set.
    OnSet,
    /// A component, tag, or pair was removed.
    OnRemove,
}

impl Event {
    #[must_use]
    pub fn id(self) -> u64 {
        match self {
            Event::OnAdd => 1,
            Event::OnSet => 2,
            Event::OnRemove => 3,
        }
    }
}

/// Pipeline execution phase inside [`WorldRef::progress_time`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Default phase: model, input handlers, and view updates.
    Update,
    /// Layout pass.
    Layout,
    /// Post-layout hit testing and matched geometry.
    AfterLayout,
    /// Pointer resolution.
    Resolve,
    /// Draw pass, last.
    Draw,
}

pub struct SystemOptions {
    name: String,
    manual: bool,
    phase: Phase,
}

pub type SystemBuilder<'a, Q> = Builder<'a, Q, SystemOptions>;

impl<'a, Q: QueryTuple + 'static> SystemBuilder<'a, Q> {
    pub(crate) fn new(core: &'a RefCell<WorldCore>, name: &str) -> Self {
        Self::with_mode(core, SystemOptions {
            name: name.to_owned(),
            manual: false,
            phase: Phase::Update,
        })
    }

    /// Run in `phase` instead of [`Phase::Update`].
    #[must_use]
    pub fn phase(mut self, phase: Phase) -> Self {
        self.mode.phase = phase;
        self
    }

    /// Exclude from `progress_time`; run explicitly via [`WorldRef::run_system`].
    #[must_use]
    pub fn manual(mut self) -> Self {
        self.mode.manual = true;
        self
    }

    /// Declare that this system writes `id` on entities outside its query (scheduler hint).
    #[must_use]
    pub fn writes(self, _id: impl IntoId) -> Self {
        self
    }

    /// Declare that this system reads `id` from entities outside its query (scheduler hint).
    #[must_use]
    pub fn reads(self, _id: impl IntoId) -> Self {
        self
    }

    /// Run `f` for every matched entity. Failed registration records a
    /// checked error and returns the null entity ID.
    pub fn each_entity(self, mut f: impl FnMut(EntityView<'_>, Q::Out<'_>) + 'static) -> u64 {
        self.each_iter(move |it, row, v| f(it.entity(row), v))
    }

    /// Run `f` for every matched row, with its [`TableIter`]. Failed
    /// registration records a checked error and returns the null entity ID.
    pub fn each_iter(self, mut f: impl FnMut(&TableIter<'_, '_>, usize, Q::Out<'_>) + 'static) -> u64 {
        if self.mode.name.as_bytes().contains(&0) {
            crate::checked::record_error(-1, "system name contains NUL");
            return EcsEntity::NULL.raw();
        }
        let mut core_mut = self.core.borrow_mut();
        let fetched = match crate::checked(|| Q::terms(&mut core_mut)) {
            Ok(Some(t)) if !self.filters.missing => t,
            Err(error) => {
                crate::checked::record_error(error.code, &format!("system {}: {error}", self.mode.name));
                return EcsEntity::NULL.raw();
            }
            Ok(_) => {
                crate::checked::record_error(-1, &format!("system {}: unregistered query component", self.mode.name));
                return EcsEntity::NULL.raw();
            }
        };
        let filters = self.filters.terms;
        let sys_ent = core_mut.ensure_named_path(&self.mode.name);
        if sys_ent.is_null() {
            return sys_ent.raw();
        }
        let runner: Box<dyn FnMut(&RefCell<WorldCore>, f32)> = Box::new(move |core, dt| {
            let entities = core.borrow().query_entities(&fetched, &filters);
            if entities.is_empty() {
                return;
            }
            let view = TableIter {
                core,
                entities: &entities,
                dt,
                event: 0,
                pair_target: None,
            };
            for (row, &e) in entities.iter().enumerate() {
                if !core.borrow().is_alive(e) {
                    continue;
                }
                let _ = with_row::<Q, _>(core, e, |value| f(&view, row, value));
            }
        });
        let previous = core_mut.systems.iter().position(|s| s.entity == sys_ent)
            .map(|i| core_mut.systems.remove(i));
        core_mut.systems.push(SystemEntry {
            entity: sys_ent,
            phase: self.mode.phase,
            manual: self.mode.manual,
            runner: Rc::new(RefCell::new(runner)),
        });
        drop(core_mut);
        drop(previous);
        sys_ent.raw()
    }
}

pub struct ObserverOptions {
    name: String,
    events: Vec<Event>,
    yield_existing: bool,
}

pub type ObserverBuilder<'a, Q> = Builder<'a, Q, ObserverOptions>;

impl<'a, Q: QueryTuple + 'static> ObserverBuilder<'a, Q> {
    pub(crate) fn new(core: &'a RefCell<WorldCore>, name: &str) -> Self {
        Self::with_mode(core, ObserverOptions {
            name: name.to_owned(),
            events: Vec::new(),
            yield_existing: false,
        })
    }

    /// Match `id` without firing when `id` changes.
    #[must_use]
    pub fn filter(mut self, id: impl IntoId) -> Self {
        let resolved = id.into_id(&mut self.core.borrow_mut());
        if resolved == ResolvedId::Null {
            self.filters.missing = true;
        } else {
            self.filters.terms.push(FilterTerm::Filter(resolved));
        }
        self
    }

    #[must_use]
    pub fn on(mut self, event: Event) -> Self {
        self.mode.events.push(event);
        self
    }

    #[must_use]
    pub fn on_add(self) -> Self {
        self.on(Event::OnAdd)
    }

    #[must_use]
    pub fn on_set(self) -> Self {
        self.on(Event::OnSet)
    }

    #[must_use]
    pub fn on_remove(self) -> Self {
        self.on(Event::OnRemove)
    }

    #[must_use]
    pub fn yield_existing(mut self) -> Self {
        self.mode.yield_existing = true;
        self
    }

    /// Register the observer, returning the null entity ID and recording
    /// a checked error if its query is invalid.
    pub fn each_entity(self, mut f: impl FnMut(EntityView<'_>, Q::Out<'_>) + 'static) -> u64 {
        self.each_iter(move |it, row, v| f(it.entity(row), v))
    }

    /// As [`Self::each_entity`], with table and row information.
    pub fn each_iter(self, f: impl FnMut(&TableIter<'_, '_>, usize, Q::Out<'_>) + 'static) -> u64 {
        if self.mode.name.as_bytes().contains(&0) {
            crate::checked::record_error(-1, "observer name contains NUL");
            return EcsEntity::NULL.raw();
        }
        let mut core_mut = self.core.borrow_mut();
        let fetched = match crate::checked(|| Q::terms(&mut core_mut)) {
            Ok(Some(t)) if !self.filters.missing => t,
            Err(error) => {
                crate::checked::record_error(error.code, &format!("observer {}: {error}", self.mode.name));
                return EcsEntity::NULL.raw();
            }
            Ok(_) => {
                crate::checked::record_error(-1, &format!("observer {}: unregistered query component", self.mode.name));
                return EcsEntity::NULL.raw();
            }
        };
        let filters = self.filters.terms;
        if fetched.is_empty() && filters.is_empty() {
            crate::checked::record_error(-1, &format!("observer {}: no terms", self.mode.name));
            return EcsEntity::NULL.raw();
        }
        let mut trigger_ids: Vec<ResolvedId> = fetched.clone();
        for &ft in &filters {
            if let FilterTerm::With(id) = ft {
                trigger_ids.push(id);
            }
        }
        let obs_ent = core_mut.ensure_named_path(&self.mode.name);
        if obs_ent.is_null() {
            return obs_ent.raw();
        }
        let events = if self.mode.events.is_empty() {
            vec![Event::OnSet]
        } else {
            self.mode.events
        };
        let yield_existing = self.mode.yield_existing;
        let existing = yield_existing.then(|| core_mut.query_entities(&fetched, &filters));
        let first_event = events.first().copied().unwrap_or(Event::OnSet);

        let callback = RefCell::new(f);
        let runner: Rc<ObserverRunner> = Rc::new(move |core, delivery| {
            let entity = delivery.entity;
            let core_check = core.borrow();
            if !core_check.is_alive(entity)
                || !fetched.iter().all(|&id| core_check.has_id(entity, id))
                || !filters.iter().all(|&ft| core_check.matches_filter(entity, ft))
            {
                return;
            }
            let conflict = Q::conflicts(&core_check);
            drop(core_check);
            if conflict {
                delivery.enqueue(core);
                return;
            }
            let Ok(mut f) = callback.try_borrow_mut() else {
                if Q::BORROWS_STORAGE {
                    delivery.enqueue(core);
                } else {
                    crate::checked::record_error(-1, "recursive observer without a storage reservation");
                }
                return;
            };
            let entities = [entity];
            let view = TableIter {
                core,
                entities: &entities,
                dt: 0.0,
                event: delivery.event.id(),
                pair_target: delivery.target,
            };
            // Release FnMut before with_row drains conflicting deliveries.
            let _ = with_row::<Q, _>(core, entity, move |value| f(&view, 0, value));
        });

        let previous = core_mut.observers.iter().position(|o| o.entity == obs_ent)
            .map(|i| core_mut.observers.remove(i));
        let registered = Rc::downgrade(&runner);
        core_mut.observers.push(ObserverEntry {
            entity: obs_ent,
            events,
            trigger_ids,
            runner,
        });

        drop(core_mut);
        drop(previous);
        if let Some(existing) = existing {
            for e in existing {
                PendingObserver::deliver(self.core, registered.clone(), e, first_event, None);
            }
        }

        obs_ent.raw()
    }
}

#[cfg(test)]
mod tests {
    use super::Rc;
    use crate::query::DeferScope;
    use crate::{ComponentId, Get, World};
    use std::rc::Weak;

    #[derive(Default)]
    struct Probe(Weak<World>, u32);

    impl Clone for Probe {
        fn clone(&self) -> Self {
            if let Some(world) = self.0.upgrade() {
                world.define_const("cloned", self.1);
            }
            Self(self.0.clone(), self.1)
        }
    }

    impl hyperion_layout::layout::Layout for Probe {
        const RECIPE: &'static hyperion_layout::layout::Recipe =
            &hyperion_layout::layout::Recipe::Struct {
                fields: &[], size: size_of::<Self>(), align: align_of::<Self>(),
            };
    }

    impl hyperion_api_layouts::ApiComponent for Probe {
        const NAME: &'static str = "Probe";
        const API_CRATE: &'static str = "harness-native-flecs";
    }

    #[test]
    fn removal_observer_reads_before_flush_including_recursive_removals() {
        let world = World::init_host();
        let _ = world.component::<Probe>();
        let a = world.entity().set(Probe::default());
        let b = world.entity().set(Probe(Weak::new(), 1));
        let c = world.entity().set(Probe(Weak::new(), 2)).id();
        let seen = Rc::new(core::cell::Cell::new(0));
        let count = Rc::clone(&seen);
        world.observer_named::<&Probe>("Watch").on_remove().each_entity(move |e, value| {
            count.set(count.get() + value.1);
            if value.1 == 1 {
                e.world().entity_from_id(c).remove(Probe::id());
            }
        });
        a.get::<&mut Probe>(|_| { b.remove(Probe::id()); });
        assert_eq!(seen.get(), 3);
        assert!(!b.has(Probe::id()));
    }

    #[test]
    fn clone_and_capture_drop_can_write_to_the_world() {
        let world = Rc::new(World::init_host());
        let _ = world.component::<Probe>();
        world.define_const("source", Probe(Rc::downgrade(&world), 1));
        let _ = world.var::<Probe>("source");
        assert_eq!(world.var::<u32>("cloned"), 1);
        let target = world.entity();
        let row = world.entity().set_pair(target, Probe(Rc::downgrade(&world), 2));
        assert!(row.try_cloned_pair::<Probe>(target).is_some());
        assert_eq!(world.var::<u32>("cloned"), 2);

        struct Capture(Weak<World>);
        impl Drop for Capture {
            fn drop(&mut self) {
                if let Some(world) = self.0.upgrade() {
                    world.define_const("dropped", true);
                }
            }
        }
        let capture = Capture(Rc::downgrade(&world));
        world.system_named::<()>("Replace").each_entity(move |_, ()| { let _ = &capture; });
        world.system_named::<()>("Replace").each_entity(|_, ()| {});
        assert!(world.var::<bool>("dropped"));
    }

    #[test]
    fn replacement_observer_starts_with_the_next_event() {
        let world = World::init_host();
        let trigger = world.entity().id();
        let seen = world.entity().id();
        let mut replace = true;
        world.observer_named::<()>("First").with(trigger).on_add().each_entity(move |e, ()| {
            if replace {
                replace = false;
                e.world().observer_named::<()>("Second").with(trigger).on_add().each_entity(move |row, ()| {
                    row.add(seen);
                });
            }
        });
        let stale = Rc::new(core::cell::Cell::new(false));
        let dispatched = Rc::clone(&stale);
        world.observer_named::<()>("Second").with(trigger).on_add().each_entity(move |_, ()| {
            dispatched.set(true);
        });

        assert!(!world.entity().add(trigger).has(seen));
        assert!(world.entity().add(trigger).has(seen));
        assert!(!stale.get(), "dispatched to the replaced observer");
    }

    #[test]
    fn deferred_parent_delete_releases_observer_at_outer_flush() {
        let world = World::init_host();
        let parent = world.entity_named("Panel");
        let capture = Rc::new(());
        let held = Rc::downgrade(&capture);
        world.observer_named::<()>("Panel.Watch").with(parent).on_add().each_entity(move |_, ()| {
            assert_eq!(Rc::strong_count(&capture), 1);
        });
        {
            let _outer = DeferScope::enter(world.world_ref().core);
            {
                let _inner = DeferScope::enter(world.world_ref().core);
                parent.destruct();
            }
            assert!(world.try_lookup("Panel.Watch").is_some());
            assert!(held.upgrade().is_some());
        }
        assert!(world.try_lookup("Panel.Watch").is_none());
        assert!(held.upgrade().is_none());
    }

    #[derive(Clone, Default)]
    struct CyclicPeer {
        _value: u32,
    }

    impl hyperion_layout::layout::Layout for CyclicPeer {
        const RECIPE: &'static hyperion_layout::layout::Recipe =
            &hyperion_layout::layout::Recipe::Struct {
                fields: &[], size: size_of::<Self>(), align: align_of::<Self>(),
            };
    }

    impl hyperion_api_layouts::ApiComponent for CyclicPeer {
        const NAME: &'static str = "CyclicPeer";
        const API_CRATE: &'static str = "harness-native-flecs";
    }

    #[test]
    fn nul_system_and_observer_names_and_separator_only_paths_are_rejected() {
        let world = World::init_host();
        let tag = world.entity().id();

        let sys_res = crate::checked(|| world.system_named::<()>("bad\0sys").each_entity(|_, ()| {}));
        assert!(sys_res.is_err());

        let obs_res = crate::checked(|| {
            world.observer_named::<()>("bad\0obs").with(tag).on_add().each_entity(|_, ()| {})
        });
        assert!(obs_res.is_err());

        for sep_path in [".", "..", "...", "::", "::::", "a\0b"] {
            assert!(world.try_lookup(sep_path).is_none());
        }
        let root = world.entity_named("Root");
        assert!(root.lookup_child("bad\0child").is_none());
    }

    #[test]
    fn cyclic_with_rules_in_deferred_scope_do_not_recurse_unboundedly() {
        let world = World::init_host();
        world.component::<Probe>().with(CyclicPeer::id());
        world.component::<CyclicPeer>().with(Probe::id());

        let entity = world.entity();
        {
            let _scope = DeferScope::enter(world.world_ref().core);
            entity.add(Probe::id());
        }
        assert!(entity.has(Probe::id()));
        assert!(entity.has(CyclicPeer::id()));
    }
}
