//! Flecs 4.2 Explicit Deferral (`defer_begin` / `defer_end` + linear [`DeferGuard`] + `Copy`
//! deferral command queue).
//!
//! Queues structural mutations (`set`, `set_copy`, `set_pair`, `remove`, `add_tag`, `remove_tag`,
//! `add_pair`, `remove_pair`, `set_parent`, `remove_parent`, `enable`, `disable`, `despawn`)
//! safely during active query iteration without invalidating table slices, and flushes all queued
//! operations deterministically in FIFO order when defer depth returns to `0`.

use blaze_own::cap::Vec as CapVec;
use blaze_own::{ABox, Alloc, Arena, Box as OwnBox, Bump, DropWith};

use super::error::EcsError;
use super::id::{ComponentId, Entity};
use super::world::World;

/// Type-erased deferred component write (`set<T>` / `set_copy<T>`) applied on `defer_end`.
pub(crate) trait AnyDeferredSet<'a> {
    fn apply(&mut self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a>;
}

struct TypedDeferredSet<T: 'static> {
    value: Option<T>,
    copyable: bool,
    copy_apply: Option<for<'w> fn(&mut World<'w>, Entity, T, Alloc<'w>) -> Result<(), EcsError>>,
}

impl<'a, T: 'static> AnyDeferredSet<'a> for TypedDeferredSet<T> {
    fn apply(&mut self, world: &mut World<'a>, entity: Entity) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let Some(val) = self.value.take() else {
            return Ok(());
        };
        if self.copyable {
            if let Some(f) = self.copy_apply {
                return f(world, entity, val, alloc);
            }
        }
        world.set_immediate(entity, val)
    }
}

pub(crate) fn box_deferred_set<'a, T: 'static>(
    value: T,
) -> Result<ABox<'a, dyn AnyDeferredSet<'a> + 'a>, EcsError>
using alloc: Alloc<'a> {
    let boxed: ABox<'a, TypedDeferredSet<T>> = OwnBox::try_new_in(
        TypedDeferredSet { value: Some(value), copyable: false, copy_apply: None },
        alloc,
    )
    .map_err(|r| EcsError::Alloc(r.why))?;
    let dyn_box: ABox<'a, dyn AnyDeferredSet<'a> + 'a> = boxed;
    Ok(dyn_box)
}

pub(crate) fn box_deferred_set_copy<'a, T: Copy + 'static>(
    value: T,
) -> Result<ABox<'a, dyn AnyDeferredSet<'a> + 'a>, EcsError>
using alloc: Alloc<'a> {
    fn apply_copy<'w, T: Copy + 'static>(
        world: &mut World<'w>,
        entity: Entity,
        value: T,
        alloc: Alloc<'w>,
    ) -> Result<(), EcsError> {
        with alloc = alloc { world.set_copy_immediate(entity, value) }
    }
    let boxed: ABox<'a, TypedDeferredSet<T>> = OwnBox::try_new_in(
        TypedDeferredSet {
            value: Some(value),
            copyable: true,
            copy_apply: Some(apply_copy::<T>),
        },
        alloc,
    )
    .map_err(|r| EcsError::Alloc(r.why))?;
    let dyn_box: ABox<'a, dyn AnyDeferredSet<'a> + 'a> = boxed;
    Ok(dyn_box)
}

/// Type-erased deferred data-bearing pair write (`set_pair<T>`).
pub(crate) trait AnyDeferredPairSet<'a> {
    fn apply(
        &mut self,
        world: &mut World<'a>,
        entity: Entity,
        target: Entity,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a>;
}

struct TypedDeferredPairSet<T: 'static> {
    value: Option<T>,
}

impl<'a, T: 'static> AnyDeferredPairSet<'a> for TypedDeferredPairSet<T> {
    fn apply(
        &mut self,
        world: &mut World<'a>,
        entity: Entity,
        target: Entity,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a> {
        let Some(val) = self.value.take() else {
            return Ok(());
        };
        world.set_pair_immediate(entity, target, val)
    }
}

pub(crate) fn box_deferred_pair_set<'a, T: 'static>(
    value: T,
) -> Result<ABox<'a, dyn AnyDeferredPairSet<'a> + 'a>, EcsError>
using alloc: Alloc<'a> {
    let boxed: ABox<'a, TypedDeferredPairSet<T>> =
        OwnBox::try_new_in(TypedDeferredPairSet { value: Some(value) }, alloc)
            .map_err(|r| EcsError::Alloc(r.why))?;
    let dyn_box: ABox<'a, dyn AnyDeferredPairSet<'a> + 'a> = boxed;
    Ok(dyn_box)
}

/// One queued structural command executed when defer depth returns to `0`.
pub(crate) enum DeferredOp<'a> {
    SetComponent { entity: Entity, payload: ABox<'a, dyn AnyDeferredSet<'a> + 'a> },
    SetPairData { entity: Entity, target: Entity, payload: ABox<'a, dyn AnyDeferredPairSet<'a> + 'a> },
    RemoveComponent { entity: Entity, cid: ComponentId },
    AddTag { entity: Entity, tag: Entity },
    RemoveTag { entity: Entity, tag: Entity },
    AddPair { entity: Entity, rel: Entity, target: Entity },
    RemovePair { entity: Entity, rel: Entity, target: Entity },
    SetParent { child: Entity, parent: Entity },
    RemoveParent { child: Entity },
    SetEnabled { entity: Entity, cid: ComponentId, enabled: bool },
    Despawn { entity: Entity },
}

/// Nested FIFO command queue supporting Flecs 4.2 `defer_begin` / `defer_end` semantics.
#[blaze::linear]
pub(crate) struct DeferQueue<'a> {
    pub(crate) depth: u32,
    pub(crate) ops: CapVec<DeferredOp<'a>>,
}

impl<'a> DeferQueue<'a> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self { depth: 0, ops: CapVec::new() }
    }

    #[inline]
    pub(crate) fn is_deferred(&self) -> bool {
        self.depth > 0
    }

    #[inline]
    pub(crate) fn push(&mut self, op: DeferredOp<'a>) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        self.ops.try_push(op).map_err(|r| EcsError::Alloc(r.why))
    }
}

impl<'a> DropWith<Alloc<'a>> for DeferQueue<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { ops, .. } = self;
        ops.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for DeferQueue<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { ops, .. } = self;
        ops.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for DeferQueue<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { ops, .. } = self;
        ops.drop_with(cx);
    }
}

/// Linear RAII proof token returned by [`World::defer_guard`], enforcing that every opened
/// deferred block is paired with an explicit [`DeferGuard::end`] flush.
#[blaze::linear]
#[must_use]
pub struct DeferGuard {
    _private: (),
}

impl DeferGuard {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self { _private: () }
    }

    /// Close the deferred scope and flush queued operations when defer depth reaches `0`.
    #[inline]
    #[blaze::consumes]
    pub fn end<'a>(self, world: &mut World<'a>) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let Self { _private: () } = self;
        world.defer_end()
    }
}
