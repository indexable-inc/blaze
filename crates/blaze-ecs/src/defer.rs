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

// The erased payload's vtable chooses the setter. A copy write can only be
// constructed for T: Copy, and taking the value makes every write one-shot.
macro_rules! deferred_write {
    ($payload:ident, $boxed:ident, $op:ident, [$($bounds:tt)+], $setter:ident($($arg:ident),+)) => {
        struct $payload<T>(Option<T>);

        impl<'a, T: $($bounds)+> $op<'a> for $payload<T> {
            fn apply(
                &mut self,
                world: &mut World<'a>,
                $($arg: Entity,)+
            ) -> Result<(), EcsError>
            using alloc: Alloc<'a> {
                let Some(value) = self.0.take() else {
                    return Ok(());
                };
                world.$setter($($arg,)+ value)
            }
        }

        pub(crate) fn $boxed<'a, T: $($bounds)+>(
            value: T,
        ) -> Result<ABox<'a, dyn $op<'a> + 'a>, EcsError>
        using alloc: Alloc<'a> {
            let boxed: ABox<'a, $payload<T>> =
                OwnBox::try_new_in($payload(Some(value)), alloc).map_err(|r| EcsError::Alloc(r.why))?;
            let erased: ABox<'a, dyn $op<'a> + 'a> = boxed;
            Ok(erased)
        }
    };
}

deferred_write!(TypedDeferredSet, box_deferred_set, AnyDeferredSet, ['static], set_immediate(entity));
deferred_write!(
    TypedDeferredSetCopy, box_deferred_set_copy, AnyDeferredSet, [Copy + 'static],
    set_copy_immediate(entity)
);
deferred_write!(
    TypedDeferredPairSet, box_deferred_pair_set, AnyDeferredPairSet, ['static],
    set_pair_immediate(entity, target)
);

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

drop_fields!(['a] DeferQueue<'a> { ops });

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
