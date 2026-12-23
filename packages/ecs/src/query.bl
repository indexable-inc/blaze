//! Declarative Flecs 4.2 queries, incremental [`CachedQuery`], wildcard & `Any` pair matching,
//! `Parent` & `ChildOf` cascade ordering, `group_by` partitioning, and change-detection filters.

use blaze_own::cap;
use blaze_own::{Alloc, DropWith};

use super::error::EcsError;
use super::id::{ComponentId, Entity, Id, TableId};
use super::table::Table;

/// Single filter term in a [`QuerySpec`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QueryTerm {
    /// Entity/table must contain an ID matching this pattern (exact, `*`, or `_` pair).
    With(Id),
    /// Entity/table must NOT contain any ID matching this pattern (exact, `*`, or `_` pair).
    Without(Id),
}

/// Declarative Flecs 4.2 query specification over components, tags, exact/wildcard/`Any` pairs,
/// prefab filtering, `ChildOf`/`Parent` cascade ordering, `group_by` relation partitioning, and
/// `changed_since` filtering. Zero stored allocator bytes.
#[blaze::linear]
pub struct QuerySpec {
    pub(crate) terms: cap::Vec<QueryTerm>,
    pub(crate) cascade_rel: Option<Entity>,
    pub(crate) cascade_parent: bool,
    pub(crate) group_by_rel: Option<Entity>,
    pub(crate) group_by_parent: bool,
    pub(crate) changed_since: Option<(ComponentId, u64)>,
    pub(crate) include_prefabs: bool,
}

impl QuerySpec {
    /// Create an empty query specification (excludes `Prefab` entities by default).
    #[inline]
    pub const fn new() -> Self {
        Self {
            terms: cap::Vec::new(),
            cascade_rel: None,
            cascade_parent: false,
            group_by_rel: None,
            group_by_parent: false,
            changed_since: None,
            include_prefabs: false,
        }
    }

    /// Require entities matching `id` (component, tag, exact pair, wildcard pair, or `Any` pair).
    pub fn with(#[blaze::consumes] self, id: Id) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.push_term(QueryTerm::With(id))
    }

    /// Exclude entities matching `id`.
    pub fn without(#[blaze::consumes] self, id: Id) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.push_term(QueryTerm::Without(id))
    }

    fn push_term(#[blaze::consumes] mut self, term: QueryTerm) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        if let Err(r) = self.terms.try_push(term) {
            self.free();
            return Err(EcsError::Alloc(r.why));
        }
        Ok(self)
    }

    /// Require data-bearing component `cid`.
    #[inline]
    pub fn with_component(#[blaze::consumes] self, cid: ComponentId) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.with(Id::Component(cid))
    }

    /// Exclude data-bearing component `cid`.
    #[inline]
    pub fn without_component(#[blaze::consumes] self, cid: ComponentId) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.without(Id::Component(cid))
    }

    /// Require tag `tag`.
    #[inline]
    pub fn with_tag(#[blaze::consumes] self, tag: Entity) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.with(Id::Tag(tag))
    }

    /// Exclude tag `tag`.
    #[inline]
    pub fn without_tag(#[blaze::consumes] self, tag: Entity) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.without(Id::Tag(tag))
    }

    /// Require pair `(relation, target)` — either side may be `world.wildcard()` or `world.any()`.
    #[inline]
    pub fn with_pair(
        #[blaze::consumes] self,
        relation: Entity,
        target: Entity,
    ) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.with(Id::Pair(relation, target))
    }

    /// Exclude pair `(relation, target)`.
    #[inline]
    pub fn without_pair(
        #[blaze::consumes] self,
        relation: Entity,
        target: Entity,
    ) -> Result<Self, EcsError>
    using alloc: Alloc<'_> {
        self.without(Id::Pair(relation, target))
    }

    /// Enable topological parent-before-child cascade traversal over pair relation `relation`
    /// (typically `world.child_of()`).
    #[inline]
    pub fn cascade(#[blaze::consumes] mut self, relation: Entity) -> Self {
        self.cascade_rel = Some(relation);
        self
    }

    /// Enable topological parent-before-child cascade traversal over Flecs 4.2 [`crate::Parent`]
    /// component storage (ordered by [`crate::ParentDepth`]).
    #[inline]
    pub fn cascade_parent(#[blaze::consumes] mut self) -> Self {
        self.cascade_parent = true;
        self
    }

    /// Partition query results by the target of relation `relation` (`group_by(Rel)`).
    #[inline]
    pub fn group_by(#[blaze::consumes] mut self, relation: Entity) -> Self {
        self.group_by_rel = Some(relation);
        self
    }

    /// Partition query results by Flecs 4.2 [`crate::Parent`] entity.
    #[inline]
    pub fn group_by_parent(#[blaze::consumes] mut self) -> Self {
        self.group_by_parent = true;
        self
    }

    /// Filter to rows whose component `cid` changed strictly after `since_tick`.
    #[inline]
    pub fn changed_since(#[blaze::consumes] mut self, cid: ComponentId, since_tick: u64) -> Self {
        self.changed_since = Some((cid, since_tick));
        self
    }

    /// Control whether `Prefab`-tagged entities are included (defaults to `false`).
    #[inline]
    pub fn include_prefabs(#[blaze::consumes] mut self, include: bool) -> Self {
        self.include_prefabs = include;
        self
    }

    /// Configured filter terms.
    #[inline]
    pub fn terms(&self) -> &[QueryTerm] {
        self.terms.as_slice()
    }

    /// Configured cascade relation, if any.
    #[inline]
    pub fn cascade_relation(&self) -> Option<Entity> {
        self.cascade_rel
    }

    /// Whether Flecs 4.2 `Parent` cascade ordering is enabled.
    #[inline]
    pub fn is_cascade_parent(&self) -> bool {
        self.cascade_parent
    }

    /// Configured `group_by` relation, if any.
    #[inline]
    pub fn group_by_relation(&self) -> Option<Entity> {
        self.group_by_rel
    }

    /// Whether `group_by_parent` is enabled.
    #[inline]
    pub fn is_group_by_parent(&self) -> bool {
        self.group_by_parent
    }

    /// Configured `(ComponentId, since_tick)` change-detection filter, if any.
    #[inline]
    pub fn changed_filter(&self) -> Option<(ComponentId, u64)> {
        self.changed_since
    }

    /// Whether prefab entities are included.
    #[inline]
    pub fn includes_prefabs(&self) -> bool {
        self.include_prefabs
    }

    /// Evaluate whether `table` matches this specification's archetype terms.
    pub fn matches_table(
        &self,
        table: &Table<'_>,
        prefab_tag: Entity,
        wildcard: Entity,
        any: Entity,
    ) -> bool {
        if !self.include_prefabs && table.has_id(Id::Tag(prefab_tag)) {
            return false;
        }
        self.terms().iter().all(|&term| {
            let (pattern, required) = match term {
                QueryTerm::With(pattern) => (pattern, true),
                QueryTerm::Without(pattern) => (pattern, false),
            };
            table.matches_id_pattern_with_any(pattern, wildcard, any) == required
        })
    }

    /// Consume and extract the inner terms vector (for constructing a `Monitor`).
    #[inline]
    #[blaze::consumes]
    pub(crate) fn into_parts(self) -> (cap::Vec<QueryTerm>, bool) {
        let Self { terms, include_prefabs, .. } = self;
        (terms, include_prefabs)
    }

    /// Free the backing term buffer via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: crate::guarded::Release> DropWith<C> for QuerySpec {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { terms, .. } = self;
        cx.buffer(terms);
    }
}

/// Incrementally cached archetype query for a single world (zero stored allocator bytes).
#[blaze::linear]
pub struct CachedQuery {
    spec: QuerySpec,
    matched_tables: cap::Vec<TableId>,
    last_table_count: usize,
}

impl CachedQuery {
    /// Construct a new cached query wrapping `spec`.
    #[inline]
    pub const fn new(#[blaze::consumes] spec: QuerySpec) -> Self {
        Self { spec, matched_tables: cap::Vec::new(), last_table_count: 0 }
    }

    /// Access the underlying query specification.
    #[inline]
    pub fn spec(&self) -> &QuerySpec {
        &self.spec
    }

    /// Cached matched table IDs from the most recent sync.
    #[inline]
    pub fn matched_table_ids(&self) -> &[TableId] {
        self.matched_tables.as_slice()
    }

    /// Number of world tables already inspected by this cached query.
    #[inline]
    pub fn synced_table_count(&self) -> usize {
        self.last_table_count
    }

    /// Incrementally match any tables added since the last sync. Returns the number of newly
    /// scanned tables.
    pub(crate) fn sync(
        &mut self,
        tables: &[Table<'_>],
        prefab_tag: Entity,
        wildcard: Entity,
        any: Entity,
    ) -> Result<usize, EcsError>
    using alloc: Alloc<'_> {
        if self.last_table_count > tables.len() {
            self.matched_tables.clear();
            self.last_table_count = 0;
        }
        let scanned = tables.iter().skip(self.last_table_count).len();
        for i in self.last_table_count..tables.len() {
            let table = &tables[i];
            let inspected = i + 1;
            if self.spec.matches_table(table, prefab_tag, wildcard, any) {
                self.matched_tables.try_push(table.id()).map_err(|r| EcsError::Alloc(r.why))?;
            }
            // Commit each inspected table so retries cannot append duplicate matches.
            self.last_table_count = inspected;
        }
        Ok(scanned)
    }

    /// Free backing buffers via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: crate::guarded::Release> DropWith<C> for CachedQuery {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { spec, matched_tables, .. } = self;
        spec.drop_with(cx);
        cx.buffer(matched_tables);
    }
}

/// One deterministic group partition emitted by Flecs 4.2 `group_by` queries.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Debug))]
pub struct QueryGroup {
    /// Group key entity (`Entity::NULL` for entities without a target for the `group_by` relation).
    pub group_key: Entity,
    /// Start index into [`GroupedEntities::entities`].
    pub start: usize,
    /// End index (exclusive) into [`GroupedEntities::entities`].
    pub end: usize,
}

/// CSR-packed `group_by` query result (zero nested `Vec<Vec<T>>`, zero stored allocator bytes).
#[blaze::linear]
pub struct GroupedEntities {
    pub groups: cap::Vec<QueryGroup>,
    pub entities: cap::Vec<Entity>,
}

impl GroupedEntities {
    /// Borrow the slice of entities belonging to `group`.
    #[inline]
    pub fn group_entities(&self, group: &QueryGroup) -> &[Entity] {
        self.entities.as_slice().get(group.start..group.end).unwrap_or(&[])
    }

    /// Free all backing buffers via `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: crate::guarded::Release> DropWith<C> for GroupedEntities {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { groups, entities, .. } = self;
        cx.buffer(groups);
        cx.buffer(entities);
    }
}
