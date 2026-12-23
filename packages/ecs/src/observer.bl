//! Reactive Flecs 4.2 observers (`OnAdd`, `OnSet`, `OnRemove`) and multi-term `Monitor`
//! observers (`OnEnter`, `OnLeave`) supporting exact IDs, wildcard `*`, and `Any` (`_`) pairs.

use core::fmt;

use blaze_own::cap::{self, BTreeSet};
use blaze_own::{Alloc, Box as OwnBox, DropWith};

use super::error::EcsError;
use super::id::{Entity, Id};
use super::query::QueryTerm;

/// Default per-observer bounded event buffer capacity (`bounded-progress`).
pub const DEFAULT_OBSERVER_CAP: usize = 4096;

/// Lifecycle event kind observed by an [observer](ObserverId) or [monitor](MonitorId).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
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
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Debug))]
pub struct Event {
    pub kind: EventKind,
    pub entity: Entity,
    pub id: Id,
}

/// Typed observer handle returned by `World::observe*`.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct ObserverId(pub u32);

impl fmt::Debug for ObserverId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Observer#{}", self.0)
    }
}

/// Typed multi-term Flecs 4.2 monitor handle returned by `World::monitor*`.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct MonitorId(pub u32);

impl fmt::Debug for MonitorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Monitor#{}", self.0)
    }
}

/// Non-reentrant observer callback invoked synchronously with the matching [`Event`].
pub(crate) type ObserverCallback<'a> = OwnBox<dyn FnMut(Event) + 'a, Alloc<'a>>;

// Full buffers still deliver callbacks. Allocation failures abort delivery.
fn deliver(
    records: &mut cap::Vec<Event>,
    max_events: usize,
    dropped: &mut usize,
    callback: &mut Option<ObserverCallback<'_>>,
    event: Event,
) -> Result<(), EcsError> using alloc: Alloc<'_> {
    if records.len() < max_events {
        records.try_push(event).map_err(|r| EcsError::Alloc(r.why))?;
    } else {
        *dropped = dropped.saturating_add(1);
    }
    if let Some(cb) = callback.as_mut() {
        cb(event);
    }
    Ok(())
}

/// Registered observer matching a specific `(EventKind, Id)` pattern (with wildcard/`Any` pair support).
#[blaze::linear]
pub(crate) struct Observer<'a> {
    pub(crate) kind: EventKind,
    pub(crate) filter: Id,
    pub(crate) max_events: usize,
    pub(crate) dropped_events: usize,
    pub(crate) records: cap::Vec<Event>,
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
            records: cap::Vec::new(),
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
        deliver(
            &mut self.records,
            self.max_events,
            &mut self.dropped_events,
            &mut self.callback,
            event,
        )
    }
}

impl<'a, C: crate::guarded::ReleaseIn<'a>> DropWith<C> for Observer<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { callback, records, .. } = self;
        drop(callback);
        cx.buffer(records);
    }
}

/// Flecs 4.2 multi-term `Monitor` observer firing [`EventKind::OnEnter`] when an entity begins
/// matching all terms and [`EventKind::OnLeave`] when it stops matching.
#[blaze::linear]
pub(crate) struct Monitor<'a> {
    pub(crate) terms: cap::Vec<QueryTerm>,
    pub(crate) include_prefabs: bool,
    pub(crate) matched: BTreeSet<Entity>,
    pub(crate) max_events: usize,
    pub(crate) dropped_events: usize,
    pub(crate) records: cap::Vec<Event>,
    pub(crate) callback: Option<ObserverCallback<'a>>,
}

impl<'a> Monitor<'a> {
    #[inline]
    pub(crate) const fn new(
        #[blaze::consumes] terms: cap::Vec<QueryTerm>,
        include_prefabs: bool,
        max_events: usize,
        callback: Option<ObserverCallback<'a>>,
    ) -> Self {
        Self {
            terms,
            include_prefabs,
            matched: BTreeSet::new(),
            max_events,
            dropped_events: 0,
            records: cap::Vec::new(),
            callback,
        }
    }

    pub(crate) fn record_transition(
        &mut self,
        entity: Entity,
        now_matches: bool,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        if self.matched.contains(&entity) == now_matches {
            return Ok(());
        }
        // A failed allocation must leave membership unchanged for retries.
        if self.records.len() < self.max_events {
            self.records.try_reserve(1)?;
        }
        let kind = if now_matches {
            let _ = self.matched.try_insert(entity).map_err(|r| EcsError::Alloc(r.why))?;
            EventKind::OnEnter
        } else {
            let _: bool = self.matched.remove(&entity);
            EventKind::OnLeave
        };
        deliver(
            &mut self.records,
            self.max_events,
            &mut self.dropped_events,
            &mut self.callback,
            Event { kind, entity, id: Id::Tag(entity) },
        )
    }
}

impl<'a, C: crate::guarded::ReleaseIn<'a>> DropWith<C> for Monitor<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { callback, terms, matched, records, .. } = self;
        drop(callback);
        cx.buffer(terms);
        cx.set(matched);
        cx.buffer(records);
    }
}
