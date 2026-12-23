//! Typed lossless errors for `blaze-ecs` (`errors-name-the-thing`).

use core::fmt;

use blaze_own::AllocFailure;

use super::id::{ComponentId, Entity, Id, TableId};

/// Typed error returned by `blaze-ecs` operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EcsError {
    /// Referenced an entity that is null, out of bounds, or has a stale generation.
    DeadEntity(Entity),
    /// Built-in or internal relation entity required by the world.
    ReservedEntity(Entity),
    /// Attempted to register a Rust type that was already registered under a component ID.
    ComponentAlreadyRegistered(ComponentId),
    /// Referenced a component ID not registered in this world.
    UnknownComponent(ComponentId),
    /// Rust type `T` does not match the registered type of the component column.
    ComponentTypeMismatch { component: ComponentId },
    /// Expected a component on a table or entity that does not possess it.
    MissingComponent(ComponentId),
    /// Requested simultaneous mutable or conflicting borrows of the same component column.
    AliasedComponentAccess(ComponentId),
    /// Query requested conflicting access to the same ID (e.g. `(&mut T, &T)` or `(&mut T, &mut T)`).
    ConflictingAccess { id: Id },
    /// Adding `(relation, target)` or `Parent(target)` to `entity` would introduce a cycle.
    HierarchyCycle { entity: Entity, relation: Entity, target: Entity },
    /// Used the `Wildcard` or `Any` sentinel where a concrete entity or relation was required.
    InvalidWildcardUse,
    /// Entity name was already bound to another live entity.
    DuplicateEntityName,
    /// Table ID was out of bounds.
    InvalidTable(TableId),
    /// Row index was out of bounds for its table.
    RowOutOfBounds { table: TableId, row: usize, len: usize },
    /// Entity capacity (`u32::MAX`) exceeded.
    EntityCapacityExceeded,
    /// Component registry capacity (`u32::MAX`) exceeded.
    ComponentCapacityExceeded,
    /// System declared conflicting access to the same ID (e.g., duplicate write or read+write).
    SystemAccessConflict { system: &'static str, id: Id },
    /// Graph traversal exceeded the world's bounded step cap.
    TraversalBoundExceeded { limit: usize },
    /// Adding `(relation, target)` violated the relation's `OneOf` target-parent constraint.
    OneOfViolation { entity: Entity, relation: Entity, target: Entity, expected_parent: Entity },
    /// Deleting `target` was refused by an `OnDeleteTarget(Panic)` policy on `relation`.
    OnDeleteTargetPanic { target: Entity, relation: Entity, holder: Entity },
    /// Requested prefab slot was not found on the prefab or instance.
    SlotNotFound { prefab: Entity },
    /// Component is not marked `CanToggle` and cannot be enabled/disabled in place.
    ComponentNotToggleable(ComponentId),
    /// Called `defer_end` when defer depth was already 0.
    DeferDepthUnderflow,
    /// Snapshot binary bytes were malformed, truncated, or incompatible.
    InvalidSnapshot { reason: &'static str },
    /// Caller-provided allocator refused an allocation.
    Alloc(AllocFailure),
}

impl From<AllocFailure> for EcsError {
    #[inline]
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl fmt::Display for EcsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::DeadEntity(e) => write!(f, "dead or stale entity {e}"),
            Self::ReservedEntity(e) => write!(f, "cannot despawn reserved entity {e}"),
            Self::ComponentAlreadyRegistered(cid) => {
                write!(f, "component type already registered as {cid:?}")
            }
            Self::UnknownComponent(cid) => write!(f, "unknown component {cid:?}"),
            Self::ComponentTypeMismatch { component } => {
                write!(f, "component type mismatch for {component:?}")
            }
            Self::MissingComponent(cid) => write!(f, "missing component {cid:?}"),
            Self::AliasedComponentAccess(cid) => {
                write!(f, "aliased mutable access requested for component {cid:?}")
            }
            Self::ConflictingAccess { id } => {
                write!(f, "conflicting query access requested for {id:?}")
            }
            Self::HierarchyCycle { entity, relation, target } => {
                write!(f, "hierarchy cycle adding ({relation}, {target}) to {entity}")
            }
            Self::InvalidWildcardUse => {
                write!(f, "wildcard or any entity may only appear in query or observer patterns")
            }
            Self::DuplicateEntityName => write!(f, "entity name is already in use"),
            Self::InvalidTable(tid) => write!(f, "invalid table {tid:?}"),
            Self::RowOutOfBounds { table, row, len } => {
                write!(f, "row {row} out of bounds for {table:?} of length {len}")
            }
            Self::EntityCapacityExceeded => write!(f, "entity slot capacity exceeded"),
            Self::ComponentCapacityExceeded => write!(f, "component registry capacity exceeded"),
            Self::SystemAccessConflict { system, id } => {
                write!(f, "system '{system}' declared conflicting access to {id:?}")
            }
            Self::TraversalBoundExceeded { limit } => {
                write!(f, "graph traversal exceeded bound {limit}")
            }
            Self::OneOfViolation { entity, relation, target, expected_parent } => write!(
                f,
                "OneOf violation adding ({relation}, {target}) to {entity}: target must be child of {expected_parent}"
            ),
            Self::OnDeleteTargetPanic { target, relation, holder } => write!(
                f,
                "OnDeleteTarget(Panic) refused despawn of {target}: {holder} still holds ({relation}, {target})"
            ),
            Self::SlotNotFound { prefab } => {
                write!(f, "requested prefab slot was not found for {prefab}")
            }
            Self::ComponentNotToggleable(cid) => {
                write!(f, "component {cid:?} is not marked CanToggle")
            }
            Self::DeferDepthUnderflow => write!(f, "defer_end called with defer depth 0"),
            Self::InvalidSnapshot { reason } => write!(f, "invalid world snapshot: {reason}"),
            Self::Alloc(err) => write!(f, "allocation failed: {err}"),
        }
    }
}

impl core::error::Error for EcsError {}
