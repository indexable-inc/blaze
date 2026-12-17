//! Typed queries over `blaze-ecs` archetypes: `&T`, `&mut T`, tuples up to 4, or `()`, plus filter terms.
use crate::engine::{FilterTerm, ResolvedId, WorldCore};
use crate::{Access, EntityView};
use blaze_ecs::Entity as EcsEntity;
use core::cell::RefCell;
use core::marker::PhantomData;

/// One query term (re-exported for API compatibility).
#[derive(Clone, Copy, Debug)]
pub struct Term(pub FilterTerm);

/// The terms of a typed query and how one matched row is borrowed.
pub trait QueryTuple: sealed::Tuple {
    type Out<'x>;
    /// Whether any fetched term needs stable storage or deferred destruction.
    const BORROWS_STORAGE: bool;
    /// Whether a live reservation would block this observer's row.
    fn conflicts(core: &WorldCore) -> bool;
    /// Resolved ids for all fetched terms, or `None` if a component is missing.
    fn terms(core: &mut WorldCore) -> Option<Vec<ResolvedId>>;
    /// Fetch borrows for `entity`, returning `None` if any term is absent.
    ///
    /// # Safety
    /// Resolve tuple terms first. For storage-backed terms the caller must hold a
    /// defer scope and retain all borrow reservations through the last use of
    /// the row. No storage-backed reference may survive the world or a
    /// structural change.
    // SAFETY: 'x can outlast the temporary borrow of core. Only the caller
    // knows when the row's reservations will be released.
    unsafe fn fetch<'x>(core: &mut WorldCore, entity: EcsEntity) -> Option<Self::Out<'x>>;
}

// Only the implementations here may determine whether fetch needs deferral.
mod sealed {
    pub trait Tuple {}
}

impl<A: Access> sealed::Tuple for A {}
impl<A: Access> QueryTuple for A {
    type Out<'x> = A::Out<'x>;
    const BORROWS_STORAGE: bool = needs_reservation::<A::C>();
    fn conflicts(core: &WorldCore) -> bool {
        !core.can_borrow_type(core::any::TypeId::of::<A::C>(), A::MUT)
    }
    fn terms(core: &mut WorldCore) -> Option<Vec<ResolvedId>> {
        let id = A::resolved(core);
        (id != ResolvedId::Null).then(|| vec![id])
    }
    // SAFETY: deferral also protects Drop on zero-sized components, whose
    // resources may be needed by the callback even without backing bytes.
    unsafe fn fetch<'x>(core: &mut WorldCore, entity: EcsEntity) -> Option<A::Out<'x>> {
        let p = borrow_component::<A>(core, entity)?;
        // SAFETY: the typed lookup supplies a valid ZST or reserves the
        // slot, which the caller keeps stable and reserved through 'x.
        Some(unsafe { A::out(p) })
    }
}

impl sealed::Tuple for () {}
impl QueryTuple for () {
    type Out<'x> = ();
    const BORROWS_STORAGE: bool = false;
    fn conflicts(_: &WorldCore) -> bool {
        false
    }
    fn terms(_: &mut WorldCore) -> Option<Vec<ResolvedId>> {
        Some(Vec::new())
    }
    // SAFETY: the trait requires unsafe fetch, but unit borrows no storage.
    unsafe fn fetch<'x>(_: &mut WorldCore, _: EcsEntity) -> Option<Self::Out<'x>> {
        Some(())
    }
}

macro_rules! tuple {
    ($($a:ident),+) => {
        impl<$($a: Access),+> sealed::Tuple for ($($a,)+) {}
        impl<$($a: Access),+> QueryTuple for ($($a,)+) {
            type Out<'x> = ($($a::Out<'x>,)+);
            const BORROWS_STORAGE: bool = $(needs_reservation::<$a::C>())||+;
            fn conflicts(core: &WorldCore) -> bool {
                $(<$a as QueryTuple>::conflicts(core))||+
            }
            fn terms(core: &mut WorldCore) -> Option<Vec<ResolvedId>> {
                let mut v = Vec::new();
                let mut seen: Vec<(core::any::TypeId, bool)> = Vec::new();
                $(
                    let tid = core::any::TypeId::of::<$a::C>();
                    if seen.iter().any(|&(other, other_mut)| other == tid && ($a::MUT || other_mut)) {
                        crate::checked::record_error(-1, &format!(
                            "query tuple has conflicting borrows of {}", core::any::type_name::<$a::C>()
                        ));
                        return None;
                    }
                    seen.push((tid, $a::MUT));
                    let id = $a::resolved(core);
                    if id == ResolvedId::Null {
                        return None;
                    }
                    v.push(id);
                )+
                Some(v)
            }
            // SAFETY: each lookup sees earlier reservations, which belong to
            // the caller's defer scope even if a later term is absent.
            unsafe fn fetch<'x>(core: &mut WorldCore, entity: EcsEntity) -> Option<Self::Out<'x>> {
                Some(($({
                    let p = borrow_component::<$a>(core, entity)?;
                    // SAFETY: terms rejects conflicting repeats. Lookup supplies
                    // a valid ZST or reserves a typed slot deferred through 'x.
                    unsafe { $a::out(p) }
                },)+))
            }
        }
    };
}

tuple!(A, B);
tuple!(A, B, C);
tuple!(A, B, C, D);

/// Filter terms collected on a query, system, or observer builder.
#[derive(Default, Clone)]
pub(crate) struct Filters {
    pub(crate) terms: Vec<FilterTerm>,
    pub(crate) missing: bool,
}

impl Filters {
    pub(crate) fn must(&mut self, id: ResolvedId) {
        if id == ResolvedId::Null {
            self.missing = true;
        } else {
            self.terms.push(FilterTerm::With(id));
        }
    }

    pub(crate) fn must_not(&mut self, id: ResolvedId) {
        if id != ResolvedId::Null {
            self.terms.push(FilterTerm::Without(id));
        }
    }

    pub(crate) fn must_up(&mut self, id: ResolvedId, rel: ResolvedId) {
        if id == ResolvedId::Null || rel == ResolvedId::Null {
            self.missing = true;
        } else {
            self.terms.push(FilterTerm::WithUp { id, rel });
        }
    }

    pub(crate) fn must_not_up(&mut self, id: ResolvedId, rel: ResolvedId) {
        if id != ResolvedId::Null && rel != ResolvedId::Null {
            self.terms.push(FilterTerm::WithoutUp { id, rel });
        }
    }
}

macro_rules! filter_methods {
    () => {
        /// Match only entities that have `id` (tag, component, or pair).
        #[must_use]
        pub fn with(mut self, id: impl $crate::IntoId) -> Self {
            let resolved = id.into_id(&mut self.core.borrow_mut());
            self.filters.must(resolved);
            self
        }

        /// Match only entities that do not have `id`.
        #[must_use]
        pub fn without(mut self, id: impl $crate::IntoId) -> Self {
            let resolved = id.into_id(&mut self.core.borrow_mut());
            self.filters.must_not(resolved);
            self
        }

        /// Match only entities whose `rel` ancestor chain has `id`.
        #[must_use]
        pub fn with_up(mut self, id: impl $crate::IntoId, rel: impl $crate::IntoId) -> Self {
            let core_mut = &mut *self.core.borrow_mut();
            let (id, rel) = (id.into_id(core_mut), rel.into_id(core_mut));
            self.filters.must_up(id, rel);
            self
        }

        /// Match only entities whose `rel` ancestor chain does not have `id`.
        #[must_use]
        pub fn without_up(mut self, id: impl $crate::IntoId, rel: impl $crate::IntoId) -> Self {
            let core_mut = &mut *self.core.borrow_mut();
            let (id, rel) = (id.into_id(core_mut), rel.into_id(core_mut));
            self.filters.must_not_up(id, rel);
            self
        }
    };
}
pub(crate) use filter_methods;

pub struct QueryBuilder<'a, Q> {
    core: &'a RefCell<WorldCore>,
    name: Option<String>,
    filters: Filters,
    _q: crate::Marker<'a, Q>,
}

impl<'a, Q: QueryTuple> QueryBuilder<'a, Q> {
    pub(crate) fn new(core: &'a RefCell<WorldCore>) -> Self {
        Self { core, name: None, filters: Filters::default(), _q: PhantomData }
    }

    filter_methods!();

    /// Name this query (retained for diagnostics).
    #[must_use]
    pub fn named(mut self, name: &str) -> Self {
        self.name = Some(name.to_owned());
        self
    }

    #[must_use]
    pub fn build(self) -> Query<'a, Q> {
        let fetched = if self.filters.missing {
            None
        } else {
            Q::terms(&mut self.core.borrow_mut())
        };
        Query {
            core: self.core,
            fetched,
            filters: self.filters.terms,
            _q: PhantomData,
        }
    }
}

/// A typed query evaluated against `blaze-ecs` archetype tables.
pub struct Query<'a, Q> {
    core: &'a RefCell<WorldCore>,
    fetched: Option<Vec<ResolvedId>>,
    filters: Vec<FilterTerm>,
    _q: crate::Marker<'a, Q>,
}

// A zero-sized guard may release an external resource in Drop. Keep it alive
// through the callback even though its column has no backing bytes.
const fn needs_reservation<T>() -> bool {
    size_of::<T>() != 0 || core::mem::needs_drop::<T>()
}

/// Reserve a component for the current defer scope after Access checks conflicts.
fn borrow_component<A: Access>(core: &mut WorldCore, entity: EcsEntity) -> Option<*mut A::C> {
    let ptr = A::ptr(core, entity)?;
    if needs_reservation::<A::C>() {
        let tid = core::any::TypeId::of::<A::C>();
        // ECS access may materialize a slice spanning the entire column.
        core.active_borrows.push((tid, A::MUT));
    }
    Some(ptr)
}

/// Release this callback's borrows before flushing deferred operations, even on unwind.
pub(crate) struct DeferScope<'a> {
    core: &'a RefCell<WorldCore>,
    saved_borrows: usize,
    flushed: bool,
}

impl<'a> DeferScope<'a> {
    pub(crate) fn enter(core: &'a RefCell<WorldCore>) -> Option<Self> {
        let mut world = core.borrow_mut();
        // defer_begin saturates. An unmatched end could flush an outer row.
        if world.ecs().defer_depth() == u32::MAX {
            crate::checked::record_error(-1, "query defer depth exhausted");
            return None;
        }
        world.ecs_mut().defer_begin();
        let saved_borrows = world.active_borrows.len();
        Some(Self { core, saved_borrows, flushed: false })
    }

    fn flush_defer(&mut self) {
        if self.flushed {
            return;
        }
        self.flushed = true;
        let mut core_end = self.core.borrow_mut();
        core_end.active_borrows.truncate(self.saved_borrows);
        let alloc = core_end.alloc;
        if core_end.ecs().defer_depth() == 1 {
            for (remove, entity, target) in core::mem::take(&mut core_end.pending_pair_removals) {
                remove(core_end.ecs_mut(), entity, target, alloc);
            }
        }
        with alloc = alloc {
            if let Err(error) = core_end.ecs_mut().defer_end() {
                crate::checked::record_error(-1, &format!("defer_end failed: {error}"));
            }
        }
        // Even on error, earlier operations in the batch may have committed.
        let retired = core_end.reap_despawned(None);
        drop(core_end);
        drop(retired);
    }

    // Drain at the outer boundary: OnRemove runs before defer_end destroys removed rows;
    // OnAdd/OnSet run after defer_end commits queued writes so observers read updated values.
    pub(crate) fn finish(mut self) {
        {
            let mut world = self.core.borrow_mut();
            world.active_borrows.truncate(self.saved_borrows);
            if world.ecs().defer_depth() != 1 {
                return;
            }
        }
        let mut post_commit = std::collections::VecDeque::new();
        loop {
            let next = {
                let mut world = self.core.borrow_mut();
                let mut found = None;
                while let Some(delivery) = world.pending_observers.pop_front() {
                    match delivery.event {
                        crate::system::Event::OnRemove => {
                            found = Some(delivery);
                            break;
                        }
                        crate::system::Event::OnAdd | crate::system::Event::OnSet => {
                            post_commit.push_back(delivery);
                        }
                    }
                }
                found
            };
            let Some(delivery) = next else { break };
            delivery.run(self.core);
        }
        self.flush_defer();
        loop {
            let next = match post_commit.pop_front() {
                Some(delivery) => Some(delivery),
                None => self.core.borrow_mut().pending_observers.pop_front(),
            };
            let Some(delivery) = next else { break };
            delivery.run(self.core);
        }
    }
}

impl Drop for DeferScope<'_> {
    fn drop(&mut self) {
        if !self.flushed {
            {
                let mut core_end = self.core.borrow_mut();
                if core_end.ecs().defer_depth() == 1 {
                    // Unwinding skips finish(), so discard callbacks for this batch.
                    core_end.pending_observers.clear();
                }
            }
            self.flush_defer();
        }
    }
}

/// Visit a single component or a row of a resolved query.
pub(crate) fn with_row<Q: QueryTuple, R>(
    core: &RefCell<WorldCore>, entity: EcsEntity, f: impl FnOnce(Q::Out<'_>) -> R,
) -> Option<R> {
    let defer = if Q::BORROWS_STORAGE {
        Some(DeferScope::enter(core)?)
    } else {
        None
    };
    // SAFETY: builders resolved tuple terms. Single accesses resolve on lookup.
    // Sealed implementations reserve storage through the callback, even on unwind. The
    // higher-ranked callback cannot retain the row beyond that scope.
    let row = unsafe { Q::fetch(&mut core.borrow_mut(), entity) };
    let result = row.map(f);
    if let Some(scope) = defer {
        scope.finish();
    }
    result
}

impl<'a, Q: QueryTuple> Query<'a, Q> {
    pub fn each(&self, mut f: impl FnMut(Q::Out<'_>)) {
        self.each_entity(|_, v| f(v));
    }

    pub fn each_entity(&self, mut f: impl FnMut(EntityView<'a>, Q::Out<'_>)) {
        let Some(fetched) = &self.fetched else { return };
        let entities = self.core.borrow().query_entities(fetched, &self.filters);
        for e in entities {
            if !self.core.borrow().is_alive(e) {
                continue;
            }
            let _ = with_row::<Q, _>(self.core, e, |value| f(EntityView::new(self.core, e), value));
        }
    }

    #[must_use]
    pub fn count(&self) -> usize {
        let Some(fetched) = &self.fetched else { return 0 };
        self.core.borrow()
            .query_entities(fetched, &self.filters)
            .len()
    }
}
