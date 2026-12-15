//! `bstd::ecs`: zero-dependency, `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`
//! Blaze 2040 (`edition = "blaze-2026.11"`, zero stored allocators, `using alloc: Alloc<'_>`)
//! Flecs 4.2-equivalent archetype Entity-Component-System library.
//!
//! - [`id`]: 64-bit generational [`Entity`] handles, typed [`ComponentId`] / [`TableId`],
//!   unified Flecs 4.2 [`Id`]s (components, tags, `(relation, target)` pairs), non-fragmenting
//!   [`Parent`] / [`ParentDepth`] hierarchy components, [`OnInstantiate`] / [`OnDeletePolicy`],
//!   and deterministic [`Builtins`].
//! - [`column`]: 100% safe contiguous SoA [`AnyColumn`] / [`TypedColumn`] storage, Flecs 4.2
//!   `Sparse` [`AnySparseColumn`] / [`SparseColumn`] out-of-table storage, `CanToggle` bit-mask
//!   enable/disable, and deterministic [`SnapshotCodec`] serialization.
//! - [`table`]: Archetype SoA [`Table`]s with Flecs-style cached `add_edges` / `remove_edges`,
//!   `CanToggle` row masks, and safe disjoint column borrowing (`columns_2_mut`,
//!   `columns_1_mut_1_ref`).
//! - [`query`]: Declarative [`QuerySpec`] (`cascade`, `cascade_parent`, `group_by`,
//!   `group_by_parent`, `changed_since`, exact & wildcard pairs, prefab filtering) and
//!   incrementally synced [`CachedQuery`].
//! - [`query_dsl`]: Flecs 4.2 compile-time query DSL (`parse_ecs_query`,
//!   `synthesize_ecs_query_row`, `plan_ecs_query`, `compile_ecs_query`, `changed(...)`,
//!   `group_by(...)`, `order_by(...)`, and incrementally cached [`CachedDslQuery`]).
//! - [`defer`]: Explicit nested deferral (`defer_begin` / `defer_end` + linear [`DeferGuard`] +
//!   Flecs 4.2 `Copy` deferral command queue).
//! - [`prefab`]: Complete Flecs 4.2 prefabs (`OnInstantiate::{Copy, Inherit, DontInherit}`),
//!   named [`SlotOf`](Builtins::slot_of) prefab slots, cached recursive [`TreeSpawner`] /
//!   [`TreeInstance`], and Reactive Templates & Prefab Variants.
//! - [`observer`]: Reactive [`EventKind`] (`OnAdd`, `OnSet`, `OnRemove`, `OnEnter`, `OnLeave`)
//!   single-term [`Observer`]s and multi-term [`Monitor`]s with bounded zero-recursion dispatch.
//! - [`pipeline`]: Canonical Flecs 4.2 [`Phase`]s and deterministic conflict-free parallel
//!   [`Pipeline`] batch scheduling (with automatic typed [`Pipeline::add_query`] access sets).
//! - [`snapshot`]: Deterministic binary world snapshots via [`World::save_snapshot`]
//!   and [`World::restore_snapshot`].
//! - [`typed`]: Zero-string [`short_type_name`], typed [`Relation`] / [`Bundle`] / [`Prefab`]
//!   hierarchies, fluent [`EntityMut`], and zero-macro [`SceneBuilder`].
//! - [`fetch`]: 1-line typed [`QueryFetch`] (`&T`, `&mut T`, 2..=4 tuples, automatically skipping
//!   `CanToggle`-disabled rows) and chainable [`TypedQuery`] filters.
//! - [`world`]: Core [`World`] API unifying all Flecs 4.2 primitives over zero-stored-allocator
//!   `using alloc: Alloc<'a>` storage.
//! - [`reflect`]: Live `bstd::data`-backed component reflection ([`ReflectComponent`],
//!   [`ReflectError`], [`TypeReflect`], [`FieldDesc`], [`TypeTag`], and `inline for` reflection).
//! - [`explorer`]: Pure sans-IO Flecs Explorer HTTP/JSON/TAB API ([`handle_request`],
//!   [`handle_http_request`], [`ExplorerResponse`]) and embedded Web UI ([`EXPLORER_HTML`]).

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

// List fields in teardown order. Only Alloc frees backing storage for nested
// containers. Bump and Arena still have to consume their linear elements.
macro_rules! drop_fields {
    ([$lt:lifetime $($bounds:tt)*] $ty:ty { $($fields:tt)* }) => {
        drop_fields!(@impl Alloc [$lt $($bounds)*] $ty { $($fields)* });
        drop_fields!(@impl Bump [$lt $($bounds)*] $ty { $($fields)* });
        drop_fields!(@impl Arena [$lt $($bounds)*] $ty { $($fields)* });
    };
    (@impl $cx:ident [$lt:lifetime $($bounds:tt)*] $ty:ty {
        $($([$index:tt])? $field:ident $(: $kind:ident)?),+ $(,)?
    }) => {
        impl<$lt $($bounds)*> DropWith<$cx<$lt>> for $ty {
            #[inline]
            #[blaze::consumes]
            fn drop_with(self, cx: $cx<$lt>) {
                let Self { $($($index:)? $field,)+ .. } = self;
                $(drop_fields!(@field $cx cx $field $($kind)?);)+
            }
        }
    };
    (@field $cx:ident $ctx:ident $f:ident) => { $f.drop_with($ctx) };
    (@field $cx:ident $ctx:ident $f:ident plain) => { drop($f) };
    (@field Alloc $ctx:ident $f:ident elements) => { $f.drop_with_alloc_elems($ctx) };
    (@field $cx:ident $ctx:ident $f:ident elements) => { $f.drop_in_bump_each($ctx) };
    (@field Alloc $ctx:ident $f:ident keys) => { drop_flatmap_linear_key($f, $ctx) };
    (@field $cx:ident $ctx:ident $f:ident keys) => { bump_flatmap_linear_key($f, $ctx) };
    (@field Alloc $ctx:ident $f:ident values) => { drop_flatmap_linear_val($f, $ctx) };
    (@field $cx:ident $ctx:ident $f:ident values) => { bump_flatmap_linear_val($f, $ctx) };
}

// The explicit free method uses the same field order as allocator teardown.
macro_rules! free_with_alloc {
    ($lt:lifetime, $doc:literal) => {
        #[doc = $doc]
        #[inline]
        #[blaze::consumes]
        pub fn free(self) using alloc: Alloc<$lt> {
            self.drop_with(alloc);
        }
    };
}

pub mod column;
pub mod defer;
pub mod error;
pub mod explorer;
pub mod fetch;
pub(crate) mod guarded;
pub mod id;
pub mod observer;
pub mod pipeline;
pub mod prefab;
pub mod query;
pub mod query_dsl;
pub mod reactive;
pub mod reflect;
#[cfg(blaze)]
pub mod reflect_extended;
pub mod snapshot;
pub mod table;
pub mod typed;
pub mod ui;
pub mod world;

#[cfg(test)]
mod tests;

pub use column::{
    AnyColumn, AnySparseColumn, BinaryCodec, ComponentMeta, SnapshotCodec, SparseColumn,
    TypedColumn,
};
pub use defer::DeferGuard;
pub use error::EcsError;
pub use explorer::{
    EXPLORER_HTML, ExplorerResponse, handle_http_request, handle_request, handle_request_with_wasm,
};
pub use fetch::{FetchIds, QueryFetch, TypedQuery};
pub use id::{
    Builtins, ComponentId, Entity, Id, OnDeletePolicy, OnInstantiate, Parent, ParentDepth, TableId,
};
pub use observer::{
    DEFAULT_OBSERVER_CAP, Event, EventKind, MonitorId, ObserverCallback, ObserverId,
};
pub use pipeline::{Batch, Batches, Phase, PhaseSchedule, Pipeline, SystemDesc, SystemFn};
pub use prefab::{TreeInstance, TreeSpawner};
pub use query::{CachedQuery, GroupedEntities, QueryGroup, QuerySpec, QueryTerm};
pub use query_dsl::{
    CachedDslQuery, CompiledEcsQuery, CompiledStep, CostTier, DslRow, DslSpan, EcsItemKind,
    EcsQueryAst, EcsQueryClause, EcsQueryError, EcsQueryPlan, EcsQueryTerm, EcsSchema, PairElem,
    PlanStep, SynthesizedEcsQueryRow, TermAccess, TermOper, TermPred, TermSubject, TermTraversal,
    compile_ecs_query, compile_ecs_query_with_row, ecs_entity_type_key, ecs_query_row_fn_key,
    format_ecs_row_type, parse_ecs_query, plan_ecs_query, synthesize_ecs_query_row,
    validate_ecs_query,
};
pub use reactive::{
    EffectId, IncrementalCount, IncrementalFilter, Memo, NodeId, ReactiveGraph, ReadCx, Signal,
};
pub use reflect::{FieldDesc, ReflectComponent, ReflectError, ReflectType, TypeReflect, TypeTag};
pub use snapshot::SNAPSHOT_MAGIC;
pub use table::Table;
pub use typed::{
    Bundle, ChildOf, CopyBundle, EntityMut, IsA, NoParent, Prefab, PrefabInit, PrefabParent,
    Relation, SceneBuilder, short_type_name,
};
pub use world::World;
