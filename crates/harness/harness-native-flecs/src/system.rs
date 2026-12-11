//! Phased systems and synchronous observers over `blaze-ecs`.
use crate::engine::{FilterTerm, ObserverEntry, ResolvedId, SystemEntry, WorldCore};
use crate::query::{DeferScope, Filters, QueryTuple, filter_methods};
use crate::{EntityView, IntoId, WorldRef};
use blaze_ecs::Entity as EcsEntity;
use core::marker::PhantomData;
use core::ptr::NonNull;

/// Row iterator passed to a system or observer `each_iter` closure.
pub struct TableIter<'a, 'i> {
    core: NonNull<WorldCore>,
    entities: &'i [EcsEntity],
    dt: f32,
    event: u64,
    pair_target: Option<EcsEntity>,
    _world: PhantomData<&'a WorldCore>,
}

impl<'a> TableIter<'a, '_> {
    #[must_use]
    pub fn entity(&self, row: usize) -> EntityView<'a> {
        EntityView::new(self.core, self.entities[row])
    }

    #[must_use]
    pub fn world(&self) -> WorldRef<'a> {
        WorldRef::from_non_null(self.core)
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

pub struct SystemBuilder<'a, Q> {
    core: NonNull<WorldCore>,
    name: String,
    manual: bool,
    phase: Phase,
    filters: Filters,
    _q: crate::Marker<'a, Q>,
}

impl<'a, Q: QueryTuple + 'static> SystemBuilder<'a, Q> {
    pub(crate) fn new(core: NonNull<WorldCore>, name: &str) -> Self {
        Self {
            core,
            name: name.to_owned(),
            manual: false,
            phase: Phase::Update,
            filters: Filters::default(),
            _q: PhantomData,
        }
    }

    filter_methods!();

    /// Run in `phase` instead of [`Phase::Update`].
    #[must_use]
    pub fn phase(mut self, phase: Phase) -> Self {
        self.phase = phase;
        self
    }

    /// Exclude from `progress_time`; run explicitly via [`WorldRef::run_system`].
    #[must_use]
    pub fn manual(mut self) -> Self {
        self.manual = true;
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

    /// Run `f` for every matched entity.
    pub fn each_entity(self, mut f: impl FnMut(EntityView<'_>, Q::Out<'_>) + 'static) -> u64 {
        self.each_iter(move |it, row, v| f(it.entity(row), v))
    }

    /// Run `f` for every matched row, with its [`TableIter`].
    pub fn each_iter(self, mut f: impl FnMut(&TableIter<'_, '_>, usize, Q::Out<'_>) + 'static) -> u64 {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let fetched = match Q::terms(core_mut) {
            Some(t) if !self.filters.missing => t,
            _ => panic!("system {}: a component of its query is not registered", self.name),
        };
        let filters = self.filters.terms;
        let sys_ent = core_mut.ensure_named_path(&self.name);
        let runner = Box::new(move |ptr: NonNull<WorldCore>, dt: f32| {
            // SAFETY: single-threaded world access.
            let entities = unsafe { ptr.as_ref() }.query_entities(&fetched, &filters);
            if entities.is_empty() {
                return;
            }
            let view = TableIter {
                core: ptr,
                entities: &entities,
                dt,
                event: 0,
                pair_target: None,
                _world: PhantomData,
            };
            for (row, &e) in entities.iter().enumerate() {
                // SAFETY: single-threaded world access.
                let core_row = unsafe { &mut *ptr.as_ptr() };
                if !core_row.is_alive(e) {
                    continue;
                }
                let _defer = Q::BORROWS_STORAGE.then(|| DeferScope::enter(ptr));
                // SAFETY: when `Q::BORROWS_STORAGE`, deferral prevents any table move while borrows live.
                let val = unsafe { Q::fetch(core_row, e) };
                if let Some(val) = val {
                    f(&view, row, val);
                }
            }
        });
        core_mut.systems.retain(|s| s.entity != sys_ent);
        core_mut.systems.push(SystemEntry {
            entity: sys_ent,
            phase: self.phase,
            manual: self.manual,
            runner,
        });
        sys_ent.raw()
    }
}

pub struct ObserverBuilder<'a, Q> {
    core: NonNull<WorldCore>,
    name: String,
    events: Vec<Event>,
    yield_existing: bool,
    filters: Filters,
    _q: crate::Marker<'a, Q>,
}

impl<'a, Q: QueryTuple + 'static> ObserverBuilder<'a, Q> {
    pub(crate) fn new(core: NonNull<WorldCore>, name: &str) -> Self {
        Self {
            core,
            name: name.to_owned(),
            events: Vec::new(),
            yield_existing: false,
            filters: Filters::default(),
            _q: PhantomData,
        }
    }

    filter_methods!();

    /// Match `id` without firing when `id` changes.
    #[must_use]
    pub fn filter(mut self, id: impl IntoId) -> Self {
        // SAFETY: single-threaded world access.
        let resolved = id.into_id(unsafe { &mut *self.core.as_ptr() });
        if resolved == ResolvedId::Null {
            self.filters.missing = true;
        } else {
            self.filters.terms.push(FilterTerm::Filter(resolved));
        }
        self
    }

    #[must_use]
    pub fn on(mut self, event: Event) -> Self {
        self.events.push(event);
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
        self.yield_existing = true;
        self
    }

    pub fn each_entity(self, mut f: impl FnMut(EntityView<'_>, Q::Out<'_>) + 'static) -> u64 {
        self.each_iter(move |it, row, v| f(it.entity(row), v))
    }

    pub fn each_iter(self, mut f: impl FnMut(&TableIter<'_, '_>, usize, Q::Out<'_>) + 'static) -> u64 {
        // SAFETY: single-threaded world access.
        let core_mut = unsafe { &mut *self.core.as_ptr() };
        let fetched = match Q::terms(core_mut) {
            Some(t) if !self.filters.missing => t,
            _ => panic!("observer {}: a component of its query is not registered", self.name),
        };
        let filters = self.filters.terms;
        assert!(
            !fetched.is_empty() || !filters.is_empty(),
            "observer {}: no terms",
            self.name
        );
        let mut trigger_ids: Vec<ResolvedId> = fetched.clone();
        for &ft in &filters {
            if let FilterTerm::With(id) = ft {
                trigger_ids.push(id);
            }
        }
        let obs_ent = core_mut.ensure_named_path(&self.name);
        let events = if self.events.is_empty() {
            vec![Event::OnSet]
        } else {
            self.events
        };
        let yield_existing = self.yield_existing;
        let fetched_yield = fetched.clone();
        let filters_yield = filters.clone();
        let first_event = events[0];

        let runner = Box::new(move |ptr: NonNull<WorldCore>, entity: EcsEntity, ev: Event, pair_target: Option<EcsEntity>| {
            // SAFETY: single-threaded world access.
            let core_check = unsafe { ptr.as_ref() };
            if !core_check.is_alive(entity) {
                return;
            }
            if !fetched.iter().all(|&id| core_check.has_id(entity, id))
                || !filters.iter().all(|&ft| core_check.matches_filter(entity, ft))
            {
                return;
            }
            let entities = [entity];
            let view = TableIter {
                core: ptr,
                entities: &entities,
                dt: 0.0,
                event: ev.id(),
                pair_target,
                _world: PhantomData,
            };
            // SAFETY: single-threaded world access.
            let core_row = unsafe { &mut *ptr.as_ptr() };
            let _defer = Q::BORROWS_STORAGE.then(|| DeferScope::enter(ptr));
            // SAFETY: deferral prevents structural table moves while borrows live.
            let val = unsafe { Q::fetch(core_row, entity) };
            if let Some(val) = val {
                f(&view, 0, val);
            }
        });

        core_mut.observers.retain(|o| o.entity != obs_ent);
        core_mut.observers.push(ObserverEntry {
            entity: obs_ent,
            events,
            trigger_ids,
            runner,
        });

        if yield_existing {
            let existing = unsafe { self.core.as_ref() }.query_entities(&fetched_yield, &filters_yield);
            for e in existing {
                let mut r = {
                    let cm = unsafe { &mut *self.core.as_ptr() };
                    let Some(pos) = cm.observers.iter().position(|o| o.entity == obs_ent) else {
                        break;
                    };
                    let ph: Box<dyn FnMut(NonNull<WorldCore>, EcsEntity, Event, Option<EcsEntity>)> =
                        Box::new(|_, _, _, _| {});
                    core::mem::replace(&mut cm.observers[pos].runner, ph)
                };
                r(self.core, e, first_event, None);
                let cm = unsafe { &mut *self.core.as_ptr() };
                if let Some(pos) = cm.observers.iter().position(|o| o.entity == obs_ent) {
                    cm.observers[pos].runner = r;
                }
            }
        }

        obs_ent.raw()
    }
}
