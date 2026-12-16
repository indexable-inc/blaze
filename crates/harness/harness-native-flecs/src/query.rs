//! Typed queries over `blaze-ecs` archetypes: `&T`, `&mut T`, tuples up to 4, or `()`, plus filter terms.
use crate::engine::{FilterTerm, ResolvedId, WorldCore};
use crate::{Access, EntityView};
use blaze_ecs::Entity as EcsEntity;
use core::marker::PhantomData;
use core::ptr::NonNull;

/// One query term (re-exported for API compatibility).
#[derive(Clone, Copy, Debug)]
pub struct Term(pub FilterTerm);

/// The terms of a typed query and how one matched row is borrowed.
pub trait QueryTuple {
    type Out<'x>;
    /// Whether any fetched term holds a non-ZST borrow into table storage.
    const BORROWS_STORAGE: bool;
    /// Resolved ids for all fetched terms, or `None` if a component is missing.
    fn terms(core: &mut WorldCore) -> Option<Vec<ResolvedId>>;
    /// Fetch borrows for `entity`, returning `None` if any term is absent.
    ///
    /// # Safety
    /// Returned borrows must end before any structural table mutation on `core`.
    unsafe fn fetch<'x>(core: &mut WorldCore, entity: EcsEntity) -> Option<Self::Out<'x>>;
}

impl<A: Access> QueryTuple for A {
    type Out<'x> = A::Out<'x>;
    const BORROWS_STORAGE: bool = size_of::<A::C>() > 0;
    fn terms(core: &mut WorldCore) -> Option<Vec<ResolvedId>> {
        let id = A::resolved(core);
        (id != ResolvedId::Null).then(|| vec![id])
    }
    unsafe fn fetch<'x>(core: &mut WorldCore, entity: EcsEntity) -> Option<A::Out<'x>> {
        let p = borrow_component::<A>(core, entity)?;
        // SAFETY: caller ensures borrows end before table mutation.
        Some(unsafe { A::out(p) })
    }
}

impl QueryTuple for () {
    type Out<'x> = ();
    const BORROWS_STORAGE: bool = false;
    fn terms(_: &mut WorldCore) -> Option<Vec<ResolvedId>> {
        Some(Vec::new())
    }
    unsafe fn fetch<'x>(_: &mut WorldCore, _: EcsEntity) -> Option<Self::Out<'x>> {
        Some(())
    }
}

macro_rules! tuple {
    ($($a:ident),+) => {
        impl<$($a: Access),+> QueryTuple for ($($a,)+) {
            type Out<'x> = ($($a::Out<'x>,)+);
            const BORROWS_STORAGE: bool = $(size_of::<$a::C>() > 0)||+;
            fn terms(core: &mut WorldCore) -> Option<Vec<ResolvedId>> {
                let mut v = Vec::new();
                let mut seen: Vec<(core::any::TypeId, bool)> = Vec::new();
                $(
                    let tid = core::any::TypeId::of::<$a::C>();
                    assert!(
                        !seen.iter().any(|&(other, other_mut)| other == tid && ($a::MUT || other_mut)),
                        "query tuple has conflicting borrows of {}",
                        core::any::type_name::<$a::C>()
                    );
                    seen.push((tid, $a::MUT));
                    let id = $a::resolved(core);
                    if id == ResolvedId::Null {
                        return None;
                    }
                    v.push(id);
                )+
                Some(v)
            }
            unsafe fn fetch<'x>(core: &mut WorldCore, entity: EcsEntity) -> Option<Self::Out<'x>> {
                // SAFETY: distinct components do not alias; caller ensures borrows end before table mutation.
                Some(($({
                    let p = borrow_component::<$a>(core, entity)?;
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
            // SAFETY: single-threaded world access.
            let resolved = id.into_id(unsafe { &mut *self.core.as_ptr() });
            self.filters.must(resolved);
            self
        }

        /// Match only entities that do not have `id`.
        #[must_use]
        pub fn without(mut self, id: impl $crate::IntoId) -> Self {
            // SAFETY: single-threaded world access.
            let resolved = id.into_id(unsafe { &mut *self.core.as_ptr() });
            self.filters.must_not(resolved);
            self
        }

        /// Match only entities whose `rel` ancestor chain has `id`.
        #[must_use]
        pub fn with_up(mut self, id: impl $crate::IntoId, rel: impl $crate::IntoId) -> Self {
            // SAFETY: single-threaded world access.
            let core_mut = unsafe { &mut *self.core.as_ptr() };
            let (id, rel) = (id.into_id(core_mut), rel.into_id(core_mut));
            self.filters.must_up(id, rel);
            self
        }

        /// Match only entities whose `rel` ancestor chain does not have `id`.
        #[must_use]
        pub fn without_up(mut self, id: impl $crate::IntoId, rel: impl $crate::IntoId) -> Self {
            // SAFETY: single-threaded world access.
            let core_mut = unsafe { &mut *self.core.as_ptr() };
            let (id, rel) = (id.into_id(core_mut), rel.into_id(core_mut));
            self.filters.must_not_up(id, rel);
            self
        }
    };
}
pub(crate) use filter_methods;

pub struct QueryBuilder<'a, Q> {
    core: NonNull<WorldCore>,
    name: Option<String>,
    filters: Filters,
    _q: crate::Marker<'a, Q>,
}

impl<'a, Q: QueryTuple> QueryBuilder<'a, Q> {
    pub(crate) fn new(core: NonNull<WorldCore>) -> Self {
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
            // SAFETY: single-threaded world access.
            Q::terms(unsafe { &mut *self.core.as_ptr() })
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
    core: NonNull<WorldCore>,
    fetched: Option<Vec<ResolvedId>>,
    filters: Vec<FilterTerm>,
    _q: crate::Marker<'a, Q>,
}

/// Reserve a component for the current defer scope after Access checks conflicts.
pub(crate) fn borrow_component<A: Access>(core: &mut WorldCore, entity: EcsEntity) -> Option<*mut A::C> {
    let ptr = A::ptr(core, entity)?;
    if size_of::<A::C>() != 0 {
        let tid = core::any::TypeId::of::<A::C>();
        let key = core.borrow_key(*core.comps_by_type.get(&tid)?, entity);
        core.active_borrows.push((tid, key, A::MUT));
    }
    Some(ptr)
}

/// Release this callback's borrows before flushing deferred operations, even on unwind.
pub(crate) struct DeferScope(NonNull<WorldCore>, usize);

impl DeferScope {
    pub(crate) fn enter(core: NonNull<WorldCore>) -> Self {
        // SAFETY: single-threaded world access backed by `UnsafeCell`.
        let world = unsafe { &mut *core.as_ptr() };
        world.ecs_mut().defer_begin();
        Self(core, world.active_borrows.len())
    }
}

impl Drop for DeferScope {
    fn drop(&mut self) {
        // SAFETY: single-threaded world access backed by `UnsafeCell`.
        let core_end = unsafe { &mut *self.0.as_ptr() };
        core_end.active_borrows.truncate(self.1);
        let alloc = core_end.alloc;
        with alloc = alloc {
            if let Err(error) = core_end.ecs_mut().defer_end() {
                crate::checked::record_error(-1, &format!("defer_end failed: {error}"));
            }
        }
        // Even on error, earlier operations in the batch may have committed.
        core_end.reap_despawned(None);
    }
}

impl<'a, Q: QueryTuple> Query<'a, Q> {
    pub fn each(&self, mut f: impl FnMut(Q::Out<'_>)) {
        self.each_entity(|_, v| f(v));
    }

    pub fn each_entity(&self, mut f: impl FnMut(EntityView<'a>, Q::Out<'_>)) {
        let Some(fetched) = &self.fetched else { return };
        // SAFETY: `self.core` is live for `'a`.
        let entities = unsafe { self.core.as_ref() }.query_entities(fetched, &self.filters);
        for e in entities {
            // SAFETY: single-threaded world access.
            if !unsafe { self.core.as_ref() }.is_alive(e) {
                continue;
            }
            let _defer = Q::BORROWS_STORAGE.then(|| DeferScope::enter(self.core));
            // SAFETY: when `Q::BORROWS_STORAGE`, deferral prevents any table move while borrows live.
            let fetched_val = unsafe { Q::fetch(&mut *self.core.as_ptr(), e) };
            if let Some(val) = fetched_val {
                f(EntityView::new(self.core, e), val);
            }
        }
    }

    #[must_use]
    pub fn count(&self) -> usize {
        let Some(fetched) = &self.fetched else { return 0 };
        // SAFETY: `self.core` is live for `'a`.
        unsafe { self.core.as_ref() }
            .query_entities(fetched, &self.filters)
            .len()
    }
}
