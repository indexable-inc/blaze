//! Generational entities, typed component/table IDs, unified Flecs 4.2 `Id`s, non-fragmenting
//! `Parent` / `ParentDepth` hierarchy components, `OnInstantiate` / `OnDeletePolicy` enums, and
//! deterministic [`Builtins`].

use core::fmt;

/// Lossless `u32 -> usize` index conversion (saturates to `usize::MAX` on 16-bit targets).
#[inline]
pub(crate) fn u32_to_usize(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

/// Lossless `usize -> u32` index conversion (`None` if `v > u32::MAX`).
#[inline]
pub(crate) fn usize_to_u32(v: usize) -> Option<u32> {
    u32::try_from(v).ok()
}

/// 64-bit generational entity handle packing `(slot: u32, generation: u32)`.
///
/// Live entities always have `generation >= 1`, so [`Entity::NULL`] (`0`) is never a valid live
/// entity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Entity(u64);

impl Entity {
    /// Sentinel null entity (slot 0, generation 0).
    pub const NULL: Self = Self(0);

    /// Construct an entity handle from its 32-bit slot index and 32-bit generation.
    #[inline]
    pub const fn from_parts(slot: u32, generation: u32) -> Self {
        let [s0, s1, s2, s3] = slot.to_le_bytes();
        let [g0, g1, g2, g3] = generation.to_le_bytes();
        Self(u64::from_le_bytes([s0, s1, s2, s3, g0, g1, g2, g3]))
    }

    /// Reconstruct from a raw 64-bit value.
    #[inline]
    pub const fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    /// Raw packed 64-bit representation.
    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }

    /// 32-bit slot index (low 32 bits).
    #[inline]
    pub const fn slot(self) -> u32 {
        let [s0, s1, s2, s3, _, _, _, _] = self.0.to_le_bytes();
        u32::from_le_bytes([s0, s1, s2, s3])
    }

    /// 32-bit generation counter (high 32 bits).
    #[inline]
    pub const fn generation(self) -> u32 {
        let [_, _, _, _, g0, g1, g2, g3] = self.0.to_le_bytes();
        u32::from_le_bytes([g0, g1, g2, g3])
    }

    /// Whether this entity handle is [`Entity::NULL`].
    #[inline]
    pub const fn is_null(self) -> bool {
        self.0 == 0
    }
}

impl fmt::Debug for Entity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Entity({}v{})", self.slot(), self.generation())
    }
}

impl fmt::Display for Entity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "e{}v{}", self.slot(), self.generation())
    }
}

/// Flecs 4.2 non-fragmenting hierarchy component (`Parent(parent_entity)`).
///
/// Unlike `(ChildOf, parent)` pairs which create one archetype table per parent entity, storing
/// [`Parent`] as a component keeps 1,000+ nested UI/scene entities in a **single shared archetype
/// table** while [`World::set_parent`] maintains an O(1) parent-children reverse index and
/// [`ParentDepth`] for topological cascade traversal.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash, Debug))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct Parent(pub Entity);

/// Automatic hierarchy depth maintained alongside [`Parent`] (`0` for roots, `parent.depth + 1`
/// for children), enabling deterministic parent-before-child cascade traversal without table
/// fragmentation.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash, Debug))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct ParentDepth(pub u32);

/// Flecs 4.2 `OnInstantiate` policy controlling how a prefab component reaches instances.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OnInstantiate {
    /// Default Flecs 4.2 policy: copy component value onto each instance (formerly `Override`).
    Copy,
    /// Share component value on the prefab via `(IsA, prefab)`; instances read dynamically via
    /// `get_inherited` without duplicating storage.
    Inherit,
    /// Do not copy or inherit this component onto instances.
    DontInherit,
}

/// Flecs 4.2 `OnDeleteTarget` cleanup policy when a relation's target entity is despawned.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OnDeletePolicy {
    /// Remove the `(rel, target)` pair from all holding entities (default).
    Remove,
    /// Cascade despawn to all entities holding `(rel, target)` (equivalent to `OnDeleteCascade`).
    Delete,
    /// Refuse despawning `target` with [`crate::EcsError::OnDeleteTargetPanic`] while any entity
    /// holds `(rel, target)`.
    Panic,
}

/// Typed component registry identifier.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct ComponentId(pub u32);

impl fmt::Debug for ComponentId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Comp#{}", self.0)
    }
}

/// Typed archetype table identifier (`TableId(0)` is always the empty archetype).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord)]
#[repr(transparent)]
pub struct TableId(pub u32);

impl fmt::Debug for TableId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Table#{}", self.0)
    }
}

/// Unified Flecs-style archetype ID: a data-bearing component, a zero-sized tag entity, or a
/// typed `(relation, target)` pair.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Id {
    /// Data-bearing component registered in the world.
    Component(ComponentId),
    /// Zero-sized tag entity attached to an entity.
    Tag(Entity),
    /// Directed `(relation, target)` pair attached to an entity.
    Pair(Entity, Entity),
}

impl Id {
    /// Wrap a [`ComponentId`] as an [`Id`].
    #[inline]
    pub const fn component(cid: ComponentId) -> Self {
        Self::Component(cid)
    }

    /// Wrap a tag [`Entity`] as an [`Id`].
    #[inline]
    pub const fn tag(entity: Entity) -> Self {
        Self::Tag(entity)
    }

    /// Construct a `(relation, target)` pair [`Id`].
    #[inline]
    pub const fn pair(relation: Entity, target: Entity) -> Self {
        Self::Pair(relation, target)
    }

    /// Extract the inner [`ComponentId`] if this is a component ID.
    #[inline]
    pub const fn as_component(self) -> Option<ComponentId> {
        match self {
            Self::Component(cid) => Some(cid),
            Self::Tag(_) | Self::Pair(_, _) => None,
        }
    }

    /// Extract `(relation, target)` if this is a pair ID.
    #[inline]
    pub const fn as_pair(self) -> Option<(Entity, Entity)> {
        match self {
            Self::Pair(r, t) => Some((r, t)),
            Self::Component(_) | Self::Tag(_) => None,
        }
    }

    /// Return whether concrete ID `self` matches `pattern`, treating `wildcard` (`*`) or `any`
    /// (`_`) as matching any relation or target position in an [`Id::Pair`].
    #[inline]
    pub fn matches_pattern_with_any(self, pattern: Self, wildcard: Entity, any: Entity) -> bool {
        if self == pattern {
            return true;
        }
        match (self, pattern) {
            (Self::Pair(r, t), Self::Pair(pr, pt)) => {
                let rel_ok = pr == wildcard || pr == any || pr == r;
                let tgt_ok = pt == wildcard || pt == any || pt == t;
                rel_ok && tgt_ok
            }
            (Self::Component(_), _) | (Self::Tag(_), _) | (Self::Pair(_, _), Self::Component(_) | Self::Tag(_)) => false,
        }
    }

    /// Return whether concrete ID `self` matches `pattern`, treating `wildcard` as matching any
    /// relation or target position in an [`Id::Pair`].
    #[inline]
    pub fn matches_pattern(self, pattern: Self, wildcard: Entity) -> bool {
        self.matches_pattern_with_any(pattern, wildcard, wildcard)
    }
}

/// Deterministic built-in Flecs 4.2 relation and trait entities created on `World::new`.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Debug))]
pub struct Builtins {
    /// Exclusive parent-child hierarchy relation (`Exclusive`, `Traversable`, `Acyclic`, `OnDeleteTarget(Delete)`).
    pub child_of: Entity,
    /// Prefab inheritance relation (`(IsA, prefab)` with `Traversable`, `Acyclic`).
    pub is_a: Entity,
    /// Tag marking an entity as a prefab (excluded from default queries).
    pub prefab: Entity,
    /// Wildcard sentinel `*` for queries and observers (`(Rel, *)`, `(*, Target)`).
    pub wildcard: Entity,
    /// Flecs 4.2 `Any` (`_`) sentinel matching at most once per entity for queries/observers.
    pub any: Entity,
    /// Relation trait: an entity may have at most one target for this relation.
    pub exclusive: Entity,
    /// Relation trait: `(a, rel, b)` and `(b, rel, c)` imply `has_transitive(a, rel, c)`.
    pub transitive: Entity,
    /// Relation trait: adding/removing `(rel, b)` on `a` mirrors `(rel, a)` on `b`.
    pub symmetric: Entity,
    /// Relation trait: despawning `target` cascades despawn to all entities with `(rel, target)`.
    pub on_delete_cascade: Entity,
    /// Flecs 4.2 storage trait: store tag or relation pairs sparsely without moving archetypes.
    pub dont_fragment: Entity,
    /// Flecs 4.2 hierarchy trait: preserve explicit/creation child order on a parent entity.
    pub ordered_children: Entity,
    /// Flecs 4.2 relation trait: allows hierarchical up/down traversal (implies `Acyclic`).
    pub traversable: Entity,
    /// Flecs 4.2 relation trait: rejects cycles on `add_pair`.
    pub acyclic: Entity,
    /// Flecs 4.2 prefab slot relation `(SlotOf, owner_prefab)`.
    pub slot_of: Entity,
    /// Flecs 4.2 out-of-table component storage trait (`Sparse`).
    pub sparse: Entity,
    /// Flecs 4.2 per-table `BitCol` enable/disable trait (`CanToggle`).
    pub can_toggle: Entity,
    /// Flecs 4.2 relation constraint: targets must be children of the relation (or `(OneOf, scope)`).
    pub one_of: Entity,
    /// Flecs 4.2 union relation trait: non-fragmenting exclusive enum-like relation.
    pub union_rel: Entity,
    /// Flecs 4.2 `With` trait: adding A automatically attaches B.
    pub with_trait: Entity,
    /// Flecs 4.2 `OnDeleteTarget` cleanup relation paired with `Remove`/`Delete`/`Panic`.
    pub on_delete_target: Entity,
    /// Policy target `Remove` for `OnDeleteTarget`.
    pub remove_policy: Entity,
    /// Policy target `Delete` for `OnDeleteTarget`.
    pub delete_policy: Entity,
    /// Policy target `Panic` for `OnDeleteTarget`.
    pub panic_policy: Entity,
    /// Flecs 4.2 `OnInstantiate` relation paired with `Copy`/`Inherit`/`DontInherit`.
    pub on_instantiate: Entity,
    /// Policy target `Copy` for `OnInstantiate`.
    pub inst_copy: Entity,
    /// Policy target `Inherit` for `OnInstantiate`.
    pub inst_inherit: Entity,
    /// Policy target `DontInherit` for `OnInstantiate`.
    pub inst_dont_inherit: Entity,
}

impl Builtins {
    /// Canonical names of the built-in relation/trait entities created by `World::new`.
    pub const NAMES: &'static [&'static str] = &[
        "ChildOf",
        "IsA",
        "Prefab",
        "Wildcard",
        "Any",
        "Exclusive",
        "Symmetric",
        "Transitive",
        "OnDeleteCascade",
        "DontFragment",
        "OrderedChildren",
        "Traversable",
        "Acyclic",
        "SlotOf",
        "Sparse",
        "CanToggle",
        "OneOf",
        "Union",
        "With",
        "OnDeleteTarget",
        "Remove",
        "Delete",
        "Panic",
        "OnInstantiate",
        "Copy",
        "Inherit",
        "DontInherit",
    ];

    /// Whether `name` matches one of the built-in ECS entities.
    #[inline]
    pub fn is_builtin_name(name: &str) -> bool {
        Self::NAMES.iter().any(|&b| b == name)
    }
}
