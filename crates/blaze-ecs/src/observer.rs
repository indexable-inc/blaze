//! Reactive Flecs 4.2 observers (`OnAdd`, `OnSet`, `OnRemove`) and multi-term `Monitor`
//! observers (`OnEnter`, `OnLeave`) supporting exact IDs, wildcard `*`, and `Any` (`_`) pairs.

use core::fmt;

use blaze_own::cap::{FlatSet as CapFlatSet, Vec as CapVec};
use blaze_own::{ABox, Alloc, Arena, Bump, DropWith};

use super::error::EcsError;
use super::id::{Entity, Id};
use super::query::QueryTerm;

/// Default per-observer bounded event buffer capacity (`bounded-progress`).
pub const DEFAULT_OBSERVER_CAP: usize = 4096;

/// Lifecycle event kind observed by an [`Observer`] or [`Monitor`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EventKind {
    /// Fired when a component, tag, or pair is newly added to an entity.
    OnAdd,
    /// Fired when a component's value is written (both initial `set` and in-place updates).
    OnSet,
    /// Fired when a component, tag, or pair is removed from an entity (or on `despawn`).
    OnRemove,
    /// Flecs 4.2 Monitor event: entity transitioned from non-matching to matching all monitor terms.
    OnEnter,
    /// Flecs 4.2 Monitor event: entity transitioned from matching all monitor terms to non-matching.
    OnLeave,
}

/// One reactive lifecycle notification emitted by a `World`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Event {
    pub kind: EventKind,
    pub entity: Entity,
    pub id: Id,
}

/// Typed observer handle returned by `World::observe*`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct ObserverId(pub u32);

impl fmt::Debug for ObserverId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Observer#{}", self.0)
    }
}

/// Typed multi-term Flecs 4.2 monitor handle returned by `World::monitor*`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct MonitorId(pub u32);

impl fmt::Debug for MonitorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Monitor#{}", self.0)
    }
}

/// Non-reentrant observer callback invoked synchronously with the matching [`Event`].
pub type ObserverCallback<'a> = ABox<'a, dyn FnMut(Event) + 'a>;

/// Registered observer matching a specific `(EventKind, Id)` pattern (with wildcard/`Any` pair support).
#[blaze::linear]
pub(crate) struct Observer<'a> {
    pub(crate) kind: EventKind,
    pub(crate) filter: Id,
    pub(crate) max_events: usize,
    pub(crate) dropped_events: usize,
    pub(crate) records: CapVec<Event>,
    pub(crate) callback: Option<ObserverCallback<'a>>,
}

impl<'a> Observer<'a> {
    #[inline]
    pub(crate) const fn new(
        kind: EventKind,
        filter: Id,
        max_events: usize,
        callback: Option<ObserverCallback<'a>>,
    ) -> Self {
        Self {
            kind,
            filter,
            max_events,
            dropped_events: 0,
            records: CapVec::new(),
            callback,
        }
    }

    pub(crate) fn dispatch(
        &mut self,
        event: Event,
        wildcard: Entity,
        any: Entity,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        if self.kind != event.kind
            || !event.id.matches_pattern_with_any(self.filter, wildcard, any)
        {
            return Ok(());
        }
        if self.records.len() < self.max_events {
            self.records.try_push(event).map_err(|r| EcsError::Alloc(r.why))?;
        } else {
            self.dropped_events = self.dropped_events.saturating_add(1);
        }
        if let Some(cb) = self.callback.as_mut() {
            cb(event);
        }
        Ok(())
    }
}

impl<'a> DropWith<Alloc<'a>> for Observer<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { records, callback, .. } = self;
        drop(callback);
        records.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for Observer<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { records, callback, .. } = self;
        drop(callback);
        records.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for Observer<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { records, callback, .. } = self;
        drop(callback);
        records.drop_with(cx);
    }
}

/// Flecs 4.2 multi-term `Monitor` observer firing [`EventKind::OnEnter`] when an entity begins
/// matching all terms and [`EventKind::OnLeave`] when it stops matching.
#[blaze::linear]
pub(crate) struct Monitor<'a> {
    pub(crate) terms: CapVec<QueryTerm>,
    pub(crate) include_prefabs: bool,
    pub(crate) matched: CapFlatSet<Entity>,
    pub(crate) max_events: usize,
    pub(crate) dropped_events: usize,
    pub(crate) records: CapVec<Event>,
    pub(crate) callback: Option<ObserverCallback<'a>>,
}

impl<'a> Monitor<'a> {
    #[inline]
    pub(crate) const fn new(
        #[blaze::consumes] terms: CapVec<QueryTerm>,
        include_prefabs: bool,
        max_events: usize,
        callback: Option<ObserverCallback<'a>>,
    ) -> Self {
        Self {
            terms,
            include_prefabs,
            matched: CapFlatSet::new(),
            max_events,
            dropped_events: 0,
            records: CapVec::new(),
            callback,
        }
    }

    pub(crate) fn record_transition(
        &mut self,
        entity: Entity,
        now_matches: bool,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let was_matching = self.matched.contains(&entity);
        if !was_matching && now_matches {
            let _ = self.matched.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?;
            self.emit(Event { kind: EventKind::OnEnter, entity, id: Id::Tag(entity) })?;
        } else if was_matching && !now_matches {
            let _ = self.matched.remove(&entity);
            self.emit(Event { kind: EventKind::OnLeave, entity, id: Id::Tag(entity) })?;
        }
        Ok(())
    }

    fn emit(&mut self, event: Event) -> Result<(), EcsError> using alloc: Alloc<'_> {
        if self.records.len() < self.max_events {
            self.records.try_push(event).map_err(|r| EcsError::Alloc(r.why))?;
        } else {
            self.dropped_events = self.dropped_events.saturating_add(1);
        }
        if let Some(cb) = self.callback.as_mut() {
            cb(event);
        }
        Ok(())
    }
}

impl<'a> DropWith<Alloc<'a>> for Monitor<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { terms, matched, records, callback, .. } = self;
        drop(callback);
        terms.drop_with(cx);
        matched.drop_with(cx);
        records.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for Monitor<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { terms, matched, records, callback, .. } = self;
        drop(callback);
        terms.drop_with(cx);
        matched.drop_with(cx);
        records.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for Monitor<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { terms, matched, records, callback, .. } = self;
        drop(callback);
        terms.drop_with(cx);
        matched.drop_with(cx);
        records.drop_with(cx);
    }
}
