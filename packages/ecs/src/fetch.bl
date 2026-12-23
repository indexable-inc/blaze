//! Zero-boilerplate, 100% safe typed Flecs 4.2 query fetching (`QueryFetch`) and chainable
//! filtered query builder (`TypedQuery`) — zero `<A: Allocator>`, automatic `CanToggle` disabled
//! row skipping, `Parent` cascade, `changed_since`, and `group_by` support.

use core::any::TypeId;
use core::marker::PhantomData;
use core::ops::Range;

use blaze_own::cap::{self, BitCol as CapBitCol};
use blaze_own::Alloc;

use super::column::{downcast_slice_and_enabled, downcast_slice_mut_and_enabled};
use super::error::EcsError;
use super::guarded::{dismiss, guard};
use super::id::{ComponentId, Entity, Id};
use super::query::{CachedQuery, QuerySpec, QueryTerm};
use super::table::{
    Table, column_index_in, pick_ref_around_1, pick_ref_around_2, split_1mut, split_2mut,
    split_3mut,
};
use super::typed::Relation;
use super::world::World;

#[inline]
fn bit_enabled(bits: Option<&CapBitCol>, row: usize) -> bool {
    match bits {
        Some(b) => b.get(row).unwrap_or(false),
        None => true,
    }
}

/// Stack-allocated fixed buffer of resolved [`ComponentId`]s for a [`QueryFetch`] (zero heap
/// allocation on the query hot path).
#[derive(Clone, Copy)]
pub struct FetchIds {
    ids: [ComponentId; 4],
    len: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<FetchIds>() == 20);

impl FetchIds {
    #[inline]
    pub(crate) fn from_1(c0: ComponentId) -> Self {
        Self { ids: [c0, c0, c0, c0], len: 1 }
    }

    #[inline]
    pub(crate) fn from_2(c0: ComponentId, c1: ComponentId) -> Self {
        Self { ids: [c0, c1, c0, c0], len: 2 }
    }

    #[inline]
    pub(crate) fn from_3(c0: ComponentId, c1: ComponentId, c2: ComponentId) -> Self {
        Self { ids: [c0, c1, c2, c0], len: 3 }
    }

    #[inline]
    pub(crate) fn from_4(
        c0: ComponentId,
        c1: ComponentId,
        c2: ComponentId,
        c3: ComponentId,
    ) -> Self {
        Self { ids: [c0, c1, c2, c3], len: 4 }
    }

    /// Slice of resolved component IDs in query tuple order.
    #[inline]
    pub fn as_slice(&self) -> &[ComponentId] {
        self.ids.get(..usize::from(self.len)).unwrap_or(&[])
    }
}

fn push_unique_id(vec: &mut cap::Vec<Id>, id: Id) -> Result<(), EcsError> using alloc: Alloc<'_> {
    if !vec.as_slice().contains(&id) {
        vec.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
    }
    Ok(())
}

fn add_spec_unique<const N: usize>(
    #[blaze::consumes] spec: QuerySpec,
    cids: &[ComponentId; N],
) -> Result<QuerySpec, EcsError> using alloc: Alloc<'_> {
    const { assert!(N <= 4); }
    let mut out = spec;
    for (i, &cid) in cids.iter().enumerate() {
        let seen_before = cids.get(..i).is_some_and(|prefix| prefix.contains(&cid));
        if !seen_before {
            out = out.with_component(cid)?;
        }
    }
    Ok(out)
}

/// Typed Flecs 4.2 query fetch specification implemented for single references (`&T`, `&mut T`)
/// and 2-, 3-, and 4-component tuples.
///
/// Automatically skips rows disabled via Flecs 4.2 `CanToggle`.
pub trait QueryFetch {
    /// Per-entity borrowed item yielded by [`World::each`] and [`World::each_with_entity`].
    type Item<'a>;
    /// Per-table contiguous SoA slice tuple yielded by [`World::each_chunk`].
    type Chunk<'a>;

    /// Register all component types in `Self` with `world`, validate disjointness, and append
    /// their [`Id`]s to `reads` and `writes` for automatic [`super::pipeline::Pipeline`] batching.
    fn register_access<'a>(
        world: &mut World<'a>,
        reads: &mut cap::Vec<Id>,
        writes: &mut cap::Vec<Id>,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'a>;

    /// Build a [`QuerySpec`] requiring all components in `Self`.
    fn build_spec<'a>(world: &mut World<'a>) -> Result<QuerySpec, EcsError> using alloc: Alloc<'a>;

    /// Validate that `Self` contains no conflicting mutable aliases without mutating `world`.
    fn check_conflicts(world: &World<'_>) -> Result<(), EcsError>;

    /// Look up already-registered [`ComponentId`]s for `Self` without mutating `world`.
    fn lookup_ids(world: &World<'_>) -> Option<FetchIds>;

    /// Invoke `f` for every enabled entity row in `table`.
    fn for_each_in_table<F: FnMut(Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        f: &mut F,
    ) -> Result<(), EcsError> {
        Self::for_each_with_row_in_table(table, ids, &mut |_, _, item| f(item))
    }

    /// Invoke `f` once per contiguous run of enabled rows.
    fn for_each_chunk_in_table<F: FnMut(Self::Chunk<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        f: &mut F,
    ) -> Result<(), EcsError> {
        let end = table.len();
        Self::for_each_chunk_in_table_range(table, ids, 0..end, f)
    }

    /// Visit only rows in the specified table range, preserving absolute row indices.
    fn for_each_chunk_in_table_range<F: FnMut(Self::Chunk<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError>;

    /// Invoke `f` with `(row_index, Entity, Self::Item<'_>)` for every enabled entity row in `table`.
    fn for_each_with_row_in_table<F: FnMut(usize, Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        f: &mut F,
    ) -> Result<(), EcsError> {
        let end = table.len();
        Self::for_each_with_row_in_table_range(table, ids, 0..end, f)
    }

    /// Visit only rows in the specified table range, preserving absolute row indices.
    fn for_each_with_row_in_table_range<F: FnMut(usize, Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError>;

    /// Invoke `f` with `(Entity, Self::Item<'_>)` for every enabled entity row in `table`.
    #[inline]
    fn for_each_with_entity_in_table<F: FnMut(Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        f: &mut F,
    ) -> Result<(), EcsError> {
        Self::for_each_with_row_in_table(table, ids, &mut |_row, ent, item| f(ent, item))
    }
}

// Each reference determines both access mode and the corresponding view.
pub trait FetchSlot {
    type Component: 'static;
    type Value<'r>;
    type Slice<'r>: IntoIterator<Item = Self::Value<'r>>;
    const WRITE: bool;

    fn view<'r, 's: 'r>(slice: &'r mut Self::Slice<'s>, range: Range<usize>) -> Option<Self::Slice<'r>>;
}

impl<T: 'static> FetchSlot for &T {
    type Component = T;
    type Value<'r> = &'r T;
    type Slice<'r> = &'r [T];
    const WRITE: bool = false;

    fn view<'r, 's: 'r>(slice: &'r mut Self::Slice<'s>, range: Range<usize>) -> Option<Self::Slice<'r>> {
        slice.get(range)
    }
}

impl<'r, T: 'static> Split<'r, &'r [T], 1> for &T {
    fn split(
        table: &'r mut Table<'_>,
        [cid]: [ComponentId; 1],
    ) -> Result<Columns<'r, &'r [T], 1>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i = column_index_in(cols, cid).ok_or(EcsError::MissingComponent(cid))?;
        let entry = cols.get(i).ok_or(EcsError::MissingComponent(cid))?;
        let (slice, mask) = downcast_slice_and_enabled::<T>(entry.col.as_ref(), cid)?;
        Ok((entities, slice, [mask]))
    }
}

impl<T: 'static> FetchSlot for &mut T {
    type Component = T;
    type Value<'r> = &'r mut T;
    type Slice<'r> = &'r mut [T];
    const WRITE: bool = true;

    fn view<'r, 's: 'r>(slice: &'r mut Self::Slice<'s>, range: Range<usize>) -> Option<Self::Slice<'r>> {
        slice.get_mut(range)
    }
}

impl<'r, T: 'static> Split<'r, &'r mut [T], 1> for &mut T {
    fn split(
        table: &'r mut Table<'_>,
        [cid]: [ComponentId; 1],
    ) -> Result<Columns<'r, &'r mut [T], 1>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i = column_index_in(cols, cid).ok_or(EcsError::MissingComponent(cid))?;
        let entry = cols.get_mut(i).ok_or(EcsError::MissingComponent(cid))?;
        let (slice, mask) = downcast_slice_mut_and_enabled::<T>(entry.col.as_mut(), cid)?;
        Ok((entities, slice, [mask]))
    }
}

// QueryFetch only exists for shapes with a safe split. Both chunk and row
// traversal share the split, so the same alias checks apply to both views.
type Columns<'r, S, const N: usize> = (&'r [Entity], S, [Option<&'r CapBitCol>; N]);

trait Split<'r, S, const N: usize> {
    fn split(
        table: &'r mut Table<'_>,
        ids: [ComponentId; N],
    ) -> Result<Columns<'r, S, N>, EcsError>;
}

fn visit_runs<const N: usize>(
    len: usize,
    range: Range<usize>,
    masks: [Option<&CapBitCol>; N],
    mut visit: impl FnMut(Range<usize>) -> Result<(), EcsError>,
    table: super::id::TableId,
) -> Result<(), EcsError> {
    if range.start > range.end || range.end > len {
        return Err(EcsError::RowOutOfBounds { table, row: range.start.max(range.end), len });
    }
    if range.is_empty() {
        return Ok(());
    }
    if masks.iter().all(Option::is_none) {
        return visit(range);
    }
    let mut start = range.start;
    let mut rows = range;
    while let Some(row) = rows.next() {
        if !masks.iter().all(|mask| bit_enabled(*mask, row)) {
            if start < row {
                visit(start..row)?;
            }
            start = rows.start;
        }
    }
    if start < rows.end {
        visit(start..rows.end)?;
    }
    Ok(())
}

fn register_ids<const N: usize>(
    access: &[(ComponentId, bool); N],
    reads: &mut cap::Vec<Id>,
    writes: &mut cap::Vec<Id>,
) -> Result<(), EcsError> using alloc: Alloc<'_> {
    check_ids(access)?;
    for &(cid, write) in access {
        if write {
            push_unique_id(writes, Id::Component(cid))?;
        } else {
            push_unique_id(reads, Id::Component(cid))?;
        }
    }
    Ok(())
}

fn checked_ids<const N: usize>(
    ids: &[ComponentId],
    writes: [bool; N],
) -> Result<[ComponentId; N], EcsError> {
    let mut input = ids.iter().copied();
    let mut access = writes.map(|write| (ComponentId(u32::MAX), write));
    for (id, _) in &mut access {
        *id = input.next().ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))?;
    }
    check_ids(&access)?;
    Ok(access.map(|(id, _)| id))
}

// Read aliases are legal. Report the first conflicting write in tuple order,
// both before registration (TypeId) and after registration (ComponentId).
#[inline]
fn conflicting_write<T: Copy + Eq, const N: usize>(access: &[(T, bool); N]) -> Option<T> {
    // FetchIds holds at most four columns, so there are at most twelve comparisons.
    const { assert!(N <= 4); }
    for (i, &(id, write)) in access.iter().enumerate() {
        if write && access.iter().enumerate().any(|(j, &(other, _))| i != j && id == other) {
            return Some(id);
        }
    }
    None
}

#[inline]
fn check_ids<const N: usize>(access: &[(ComponentId, bool); N]) -> Result<(), EcsError> {
    match conflicting_write(access) {
        Some(cid) => Err(EcsError::ConflictingAccess { id: Id::Component(cid) }),
        None => Ok(()),
    }
}

#[inline]
fn check_types<const N: usize>(
    world: &World<'_>,
    access: &[(TypeId, bool); N],
) -> Result<(), EcsError> {
    if let Some(id) = conflicting_write(access) {
        let cid = world.component_id_for(id).unwrap_or(ComponentId(u32::MAX));
        return Err(EcsError::ConflictingAccess { id: Id::Component(cid) });
    }
    Ok(())
}

impl<A: FetchSlot> QueryFetch for A
where
    for<'r> Self: Split<'r, A::Slice<'r>, 1>,
{
    type Item<'r> = A::Value<'r>;
    type Chunk<'r> = A::Slice<'r>;

    fn register_access<'a>(
        world: &mut World<'a>,
        reads: &mut cap::Vec<Id>,
        writes: &mut cap::Vec<Id>,
    ) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let access = [(world.component::<A::Component>()?, A::WRITE)];
        register_ids(&access, reads, writes)
    }

    fn build_spec<'a>(world: &mut World<'a>) -> Result<QuerySpec, EcsError> using alloc: Alloc<'a> {
        let access = [(world.component::<A::Component>()?, A::WRITE)];
        check_ids(&access)?;
        add_spec_unique(QuerySpec::new(), &access.map(|(id, _)| id))
    }

    fn check_conflicts(world: &World<'_>) -> Result<(), EcsError> {
        let access = [(TypeId::of::<A::Component>(), A::WRITE)];
        check_types(world, &access)
    }

    fn lookup_ids(world: &World<'_>) -> Option<FetchIds> {
        Some(FetchIds::from_1(world.component_id::<A::Component>()?))
    }

    fn for_each_chunk_in_table_range<F: FnMut(Self::Chunk<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        let cids = checked_ids(ids, [A::WRITE])?;
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = A::view(&mut slices, run.clone()).ok_or(err)?;
            f(values);
            Ok(())
        }, tid)
    }

    fn for_each_with_row_in_table_range<F: FnMut(usize, Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        let cids = checked_ids(ids, [A::WRITE])?;
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = A::view(&mut slices, run.clone()).ok_or(err)?;
            let rows = values.into_iter();
            let selected = entities.get(run.clone()).ok_or(err)?;
            for (row, (&entity, v0)) in run.zip(selected.iter().zip(rows)) {
                f(row, entity, v0);
            }
            Ok(())
        }, tid)
    }
}

impl<A: FetchSlot, B: FetchSlot> QueryFetch for (A, B)
where
    for<'r> Self: Split<'r, (A::Slice<'r>, B::Slice<'r>), 2>,
{
    type Item<'r> = (A::Value<'r>, B::Value<'r>);
    type Chunk<'r> = (A::Slice<'r>, B::Slice<'r>);

    fn register_access<'a>(
        world: &mut World<'a>,
        reads: &mut cap::Vec<Id>,
        writes: &mut cap::Vec<Id>,
    ) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let access = [
            (world.component::<A::Component>()?, A::WRITE),
            (world.component::<B::Component>()?, B::WRITE),
        ];
        register_ids(&access, reads, writes)
    }

    fn build_spec<'a>(world: &mut World<'a>) -> Result<QuerySpec, EcsError> using alloc: Alloc<'a> {
        let access = [
            (world.component::<A::Component>()?, A::WRITE),
            (world.component::<B::Component>()?, B::WRITE),
        ];
        check_ids(&access)?;
        add_spec_unique(QuerySpec::new(), &access.map(|(id, _)| id))
    }

    fn check_conflicts(world: &World<'_>) -> Result<(), EcsError> {
        let access = [
            (TypeId::of::<A::Component>(), A::WRITE),
            (TypeId::of::<B::Component>(), B::WRITE),
        ];
        check_types(world, &access)
    }

    fn lookup_ids(world: &World<'_>) -> Option<FetchIds> {
        Some(FetchIds::from_2(
            world.component_id::<A::Component>()?,
            world.component_id::<B::Component>()?,
        ))
    }

    fn for_each_chunk_in_table_range<F: FnMut(Self::Chunk<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        // Direct two-column chunk access has Table's distinct alias error.
        let &[first, second, ..] = ids else {
            return Err(EcsError::MissingComponent(ComponentId(u32::MAX)));
        };
        if (A::WRITE || B::WRITE) && first == second {
            return Err(EcsError::AliasedComponentAccess(first));
        }
        let cids = [first, second];
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = (
                A::view(&mut slices.0, run.clone()).ok_or(err)?,
                B::view(&mut slices.1, run.clone()).ok_or(err)?,
            );
            f(values);
            Ok(())
        }, tid)
    }

    fn for_each_with_row_in_table_range<F: FnMut(usize, Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        let cids = checked_ids(ids, [A::WRITE, B::WRITE])?;
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = (
                A::view(&mut slices.0, run.clone()).ok_or(err)?,
                B::view(&mut slices.1, run.clone()).ok_or(err)?,
            );
            let rows = values.0.into_iter().zip(values.1);
            let selected = entities.get(run.clone()).ok_or(err)?;
            for (row, (&entity, (v0, v1))) in run.zip(selected.iter().zip(rows)) {
                f(row, entity, (v0, v1));
            }
            Ok(())
        }, tid)
    }
}

impl<A: FetchSlot, B: FetchSlot, C: FetchSlot> QueryFetch for (A, B, C)
where
    for<'r> Self: Split<'r, (A::Slice<'r>, B::Slice<'r>, C::Slice<'r>), 3>,
{
    type Item<'r> = (A::Value<'r>, B::Value<'r>, C::Value<'r>);
    type Chunk<'r> = (A::Slice<'r>, B::Slice<'r>, C::Slice<'r>);

    fn register_access<'a>(
        world: &mut World<'a>,
        reads: &mut cap::Vec<Id>,
        writes: &mut cap::Vec<Id>,
    ) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let access = [
            (world.component::<A::Component>()?, A::WRITE),
            (world.component::<B::Component>()?, B::WRITE),
            (world.component::<C::Component>()?, C::WRITE),
        ];
        register_ids(&access, reads, writes)
    }

    fn build_spec<'a>(world: &mut World<'a>) -> Result<QuerySpec, EcsError> using alloc: Alloc<'a> {
        let access = [
            (world.component::<A::Component>()?, A::WRITE),
            (world.component::<B::Component>()?, B::WRITE),
            (world.component::<C::Component>()?, C::WRITE),
        ];
        check_ids(&access)?;
        add_spec_unique(QuerySpec::new(), &access.map(|(id, _)| id))
    }

    fn check_conflicts(world: &World<'_>) -> Result<(), EcsError> {
        let access = [
            (TypeId::of::<A::Component>(), A::WRITE),
            (TypeId::of::<B::Component>(), B::WRITE),
            (TypeId::of::<C::Component>(), C::WRITE),
        ];
        check_types(world, &access)
    }

    fn lookup_ids(world: &World<'_>) -> Option<FetchIds> {
        Some(FetchIds::from_3(
            world.component_id::<A::Component>()?,
            world.component_id::<B::Component>()?,
            world.component_id::<C::Component>()?,
        ))
    }

    fn for_each_chunk_in_table_range<F: FnMut(Self::Chunk<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        let cids = checked_ids(ids, [A::WRITE, B::WRITE, C::WRITE])?;
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = (
                A::view(&mut slices.0, run.clone()).ok_or(err)?,
                B::view(&mut slices.1, run.clone()).ok_or(err)?,
                C::view(&mut slices.2, run.clone()).ok_or(err)?,
            );
            f(values);
            Ok(())
        }, tid)
    }

    fn for_each_with_row_in_table_range<F: FnMut(usize, Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        let cids = checked_ids(ids, [A::WRITE, B::WRITE, C::WRITE])?;
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = (
                A::view(&mut slices.0, run.clone()).ok_or(err)?,
                B::view(&mut slices.1, run.clone()).ok_or(err)?,
                C::view(&mut slices.2, run.clone()).ok_or(err)?,
            );
            let rows = values.0.into_iter().zip(values.1).zip(values.2);
            let selected = entities.get(run.clone()).ok_or(err)?;
            for (row, (&entity, ((v0, v1), v2))) in run.zip(selected.iter().zip(rows)) {
                f(row, entity, (v0, v1, v2));
            }
            Ok(())
        }, tid)
    }
}

impl<A: FetchSlot, B: FetchSlot, C: FetchSlot, D: FetchSlot> QueryFetch for (A, B, C, D)
where
    for<'r> Self: Split<'r, (A::Slice<'r>, B::Slice<'r>, C::Slice<'r>, D::Slice<'r>), 4>,
{
    type Item<'r> = (A::Value<'r>, B::Value<'r>, C::Value<'r>, D::Value<'r>);
    type Chunk<'r> = (A::Slice<'r>, B::Slice<'r>, C::Slice<'r>, D::Slice<'r>);

    fn register_access<'a>(
        world: &mut World<'a>,
        reads: &mut cap::Vec<Id>,
        writes: &mut cap::Vec<Id>,
    ) -> Result<(), EcsError> using alloc: Alloc<'a> {
        let access = [
            (world.component::<A::Component>()?, A::WRITE),
            (world.component::<B::Component>()?, B::WRITE),
            (world.component::<C::Component>()?, C::WRITE),
            (world.component::<D::Component>()?, D::WRITE),
        ];
        register_ids(&access, reads, writes)
    }

    fn build_spec<'a>(world: &mut World<'a>) -> Result<QuerySpec, EcsError> using alloc: Alloc<'a> {
        let access = [
            (world.component::<A::Component>()?, A::WRITE),
            (world.component::<B::Component>()?, B::WRITE),
            (world.component::<C::Component>()?, C::WRITE),
            (world.component::<D::Component>()?, D::WRITE),
        ];
        check_ids(&access)?;
        add_spec_unique(QuerySpec::new(), &access.map(|(id, _)| id))
    }

    fn check_conflicts(world: &World<'_>) -> Result<(), EcsError> {
        let access = [
            (TypeId::of::<A::Component>(), A::WRITE),
            (TypeId::of::<B::Component>(), B::WRITE),
            (TypeId::of::<C::Component>(), C::WRITE),
            (TypeId::of::<D::Component>(), D::WRITE),
        ];
        check_types(world, &access)
    }

    fn lookup_ids(world: &World<'_>) -> Option<FetchIds> {
        Some(FetchIds::from_4(
            world.component_id::<A::Component>()?,
            world.component_id::<B::Component>()?,
            world.component_id::<C::Component>()?,
            world.component_id::<D::Component>()?,
        ))
    }

    fn for_each_chunk_in_table_range<F: FnMut(Self::Chunk<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        let cids = checked_ids(ids, [A::WRITE, B::WRITE, C::WRITE, D::WRITE])?;
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = (
                A::view(&mut slices.0, run.clone()).ok_or(err)?,
                B::view(&mut slices.1, run.clone()).ok_or(err)?,
                C::view(&mut slices.2, run.clone()).ok_or(err)?,
                D::view(&mut slices.3, run.clone()).ok_or(err)?,
            );
            f(values);
            Ok(())
        }, tid)
    }

    fn for_each_with_row_in_table_range<F: FnMut(usize, Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        range: Range<usize>,
        f: &mut F,
    ) -> Result<(), EcsError> {
        let cids = checked_ids(ids, [A::WRITE, B::WRITE, C::WRITE, D::WRITE])?;
        let tid = table.id();
        let (entities, mut slices, masks) = Self::split(table, cids)?;
        visit_runs(entities.len(), range, masks, |run| {
            let err = EcsError::InvalidTable(tid);
            let values = (
                A::view(&mut slices.0, run.clone()).ok_or(err)?,
                B::view(&mut slices.1, run.clone()).ok_or(err)?,
                C::view(&mut slices.2, run.clone()).ok_or(err)?,
                D::view(&mut slices.3, run.clone()).ok_or(err)?,
            );
            let rows = values.0.into_iter().zip(values.1).zip(values.2).zip(values.3);
            let selected = entities.get(run.clone()).ok_or(err)?;
            for (row, (&entity, (((v0, v1), v2), v3))) in run.zip(selected.iter().zip(rows)) {
                f(row, entity, (v0, v1, v2, v3));
            }
            Ok(())
        }, tid)
    }
}

impl<'r, T0: 'static, T1: 'static> Split<'r, (&'r [T0], &'r [T1]), 2>
    for (&T0, &T1)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1]: [ComponentId; 2],
    ) -> Result<Columns<'r, (&'r [T0], &'r [T1]), 2>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let e0 = cols.get(i0).ok_or(EcsError::MissingComponent(c0))?;
        let e1 = cols.get(i1).ok_or(EcsError::MissingComponent(c1))?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        Ok((entities, (s0, s1), [b0, b1]))
    }
}

impl<'r, T0: 'static, T1: 'static> Split<'r, (&'r mut [T0], &'r [T1]), 2>
    for (&mut T0, &T1)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1]: [ComponentId; 2],
    ) -> Result<Columns<'r, (&'r mut [T0], &'r [T1]), 2>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let (before, e0, after) = split_1mut(cols, i0, c0)?;
        let e1 = pick_ref_around_1(before, i0, after, i1, c1)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        Ok((entities, (s0, s1), [b0, b1]))
    }
}

impl<'r, T0: 'static, T1: 'static> Split<'r, (&'r [T0], &'r mut [T1]), 2>
    for (&T0, &mut T1)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1]: [ComponentId; 2],
    ) -> Result<Columns<'r, (&'r [T0], &'r mut [T1]), 2>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let (before, e1, after) = split_1mut(cols, i1, c1)?;
        let e0 = pick_ref_around_1(before, i1, after, i0, c0)?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        Ok((entities, (s0, s1), [b0, b1]))
    }
}

impl<'r, T0: 'static, T1: 'static> Split<'r, (&'r mut [T0], &'r mut [T1]), 2>
    for (&mut T0, &mut T1)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1]: [ComponentId; 2],
    ) -> Result<Columns<'r, (&'r mut [T0], &'r mut [T1]), 2>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let (_, e0, _, e1, _, _, _) = split_2mut(cols, i0, c0, i1, c1)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        Ok((entities, (s0, s1), [b0, b1]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static> Split<'r, (&'r [T0], &'r [T1], &'r [T2]), 3>
    for (&T0, &T1, &T2)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2]: [ComponentId; 3],
    ) -> Result<Columns<'r, (&'r [T0], &'r [T1], &'r [T2]), 3>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let e0 = cols.get(i0).ok_or(EcsError::MissingComponent(c0))?;
        let e1 = cols.get(i1).ok_or(EcsError::MissingComponent(c1))?;
        let e2 = cols.get(i2).ok_or(EcsError::MissingComponent(c2))?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        Ok((entities, (s0, s1, s2), [b0, b1, b2]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static> Split<'r, (&'r mut [T0], &'r [T1], &'r [T2]), 3>
    for (&mut T0, &T1, &T2)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2]: [ComponentId; 3],
    ) -> Result<Columns<'r, (&'r mut [T0], &'r [T1], &'r [T2]), 3>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let (before, e0, after) = split_1mut(cols, i0, c0)?;
        let e1 = pick_ref_around_1(before, i0, after, i1, c1)?;
        let e2 = pick_ref_around_1(before, i0, after, i2, c2)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        Ok((entities, (s0, s1, s2), [b0, b1, b2]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static> Split<'r, (&'r [T0], &'r mut [T1], &'r [T2]), 3>
    for (&T0, &mut T1, &T2)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2]: [ComponentId; 3],
    ) -> Result<Columns<'r, (&'r [T0], &'r mut [T1], &'r [T2]), 3>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let (before, e1, after) = split_1mut(cols, i1, c1)?;
        let e0 = pick_ref_around_1(before, i1, after, i0, c0)?;
        let e2 = pick_ref_around_1(before, i1, after, i2, c2)?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        Ok((entities, (s0, s1, s2), [b0, b1, b2]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static> Split<'r, (&'r [T0], &'r [T1], &'r mut [T2]), 3>
    for (&T0, &T1, &mut T2)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2]: [ComponentId; 3],
    ) -> Result<Columns<'r, (&'r [T0], &'r [T1], &'r mut [T2]), 3>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let (before, e2, after) = split_1mut(cols, i2, c2)?;
        let e0 = pick_ref_around_1(before, i2, after, i0, c0)?;
        let e1 = pick_ref_around_1(before, i2, after, i1, c1)?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_mut_and_enabled::<T2>(e2.col.as_mut(), c2)?;
        Ok((entities, (s0, s1, s2), [b0, b1, b2]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static> Split<'r, (&'r mut [T0], &'r mut [T1], &'r [T2]), 3>
    for (&mut T0, &mut T1, &T2)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2]: [ComponentId; 3],
    ) -> Result<Columns<'r, (&'r mut [T0], &'r mut [T1], &'r [T2]), 3>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let (seg0, e0, seg1, e1, seg2, lo, hi) = split_2mut(cols, i0, c0, i1, c1)?;
        let e2 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, i2, c2)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        Ok((entities, (s0, s1, s2), [b0, b1, b2]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static> Split<'r, (&'r mut [T0], &'r mut [T1], &'r mut [T2]), 3>
    for (&mut T0, &mut T1, &mut T2)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2]: [ComponentId; 3],
    ) -> Result<Columns<'r, (&'r mut [T0], &'r mut [T1], &'r mut [T2]), 3>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let (e0, e1, e2) = split_3mut(cols, i0, c0, i1, c1, i2, c2)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_mut_and_enabled::<T2>(e2.col.as_mut(), c2)?;
        Ok((entities, (s0, s1, s2), [b0, b1, b2]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static, T3: 'static> Split<'r, (&'r [T0], &'r [T1], &'r [T2], &'r [T3]), 4>
    for (&T0, &T1, &T2, &T3)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2, c3]: [ComponentId; 4],
    ) -> Result<Columns<'r, (&'r [T0], &'r [T1], &'r [T2], &'r [T3]), 4>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let i3 = column_index_in(cols, c3).ok_or(EcsError::MissingComponent(c3))?;
        let e0 = cols.get(i0).ok_or(EcsError::MissingComponent(c0))?;
        let e1 = cols.get(i1).ok_or(EcsError::MissingComponent(c1))?;
        let e2 = cols.get(i2).ok_or(EcsError::MissingComponent(c2))?;
        let e3 = cols.get(i3).ok_or(EcsError::MissingComponent(c3))?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        let (s3, b3) = downcast_slice_and_enabled::<T3>(e3.col.as_ref(), c3)?;
        Ok((entities, (s0, s1, s2, s3), [b0, b1, b2, b3]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static, T3: 'static> Split<'r, (&'r mut [T0], &'r [T1], &'r [T2], &'r [T3]), 4>
    for (&mut T0, &T1, &T2, &T3)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2, c3]: [ComponentId; 4],
    ) -> Result<Columns<'r, (&'r mut [T0], &'r [T1], &'r [T2], &'r [T3]), 4>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let i3 = column_index_in(cols, c3).ok_or(EcsError::MissingComponent(c3))?;
        let (before, e0, after) = split_1mut(cols, i0, c0)?;
        let e1 = pick_ref_around_1(before, i0, after, i1, c1)?;
        let e2 = pick_ref_around_1(before, i0, after, i2, c2)?;
        let e3 = pick_ref_around_1(before, i0, after, i3, c3)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        let (s3, b3) = downcast_slice_and_enabled::<T3>(e3.col.as_ref(), c3)?;
        Ok((entities, (s0, s1, s2, s3), [b0, b1, b2, b3]))
    }
}

impl<'r, T0: 'static, T1: 'static, T2: 'static, T3: 'static> Split<'r, (&'r mut [T0], &'r mut [T1], &'r [T2], &'r [T3]), 4>
    for (&mut T0, &mut T1, &T2, &T3)
{
    fn split(
        table: &'r mut Table<'_>,
        [c0, c1, c2, c3]: [ComponentId; 4],
    ) -> Result<Columns<'r, (&'r mut [T0], &'r mut [T1], &'r [T2], &'r [T3]), 4>, EcsError> {
        let (entities, cols) = table.entities_and_columns_mut();
        let i0 = column_index_in(cols, c0).ok_or(EcsError::MissingComponent(c0))?;
        let i1 = column_index_in(cols, c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = column_index_in(cols, c2).ok_or(EcsError::MissingComponent(c2))?;
        let i3 = column_index_in(cols, c3).ok_or(EcsError::MissingComponent(c3))?;
        let (seg0, e0, seg1, e1, seg2, lo, hi) = split_2mut(cols, i0, c0, i1, c1)?;
        let e2 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, i2, c2)?;
        let e3 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, i3, c3)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        let (s3, b3) = downcast_slice_and_enabled::<T3>(e3.col.as_ref(), c3)?;
        Ok((entities, (s0, s1, s2, s3), [b0, b1, b2, b3]))
    }
}

// -----------------------------------------------------------------------------
// Fluent Linear TypedQuery<'w, 'a, Q> Builder
// -----------------------------------------------------------------------------

/// Chainable filtered typed query builder created by [`World::query`].
#[blaze::linear]
pub struct TypedQuery<'w, 'a, Q: QueryFetch> {
    world: &'w mut World<'a>,
    spec: QuerySpec,
    _marker: PhantomData<fn() -> Q>,
}

impl<'w, 'a, Q: QueryFetch> TypedQuery<'w, 'a, Q> {
    #[inline]
    pub(crate) fn new(world: &'w mut World<'a>) -> Self {
        Self { world, spec: QuerySpec::new(), _marker: PhantomData }
    }

    /// Exclude entities carrying component or typed tag `T`.
    pub fn without<T: 'static>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        self.without_component::<T>()?.without_tag::<T>()
    }

    /// Exclude entities carrying component `T`.
    pub fn without_component<T: 'static>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, mut spec, _marker } = self;
        if let Some(cid) = world.component_id::<T>() {
            spec = spec.without_component(cid)?;
        }
        Ok(Self { world, spec, _marker })
    }

    /// Exclude entities carrying typed tag `T`.
    pub fn without_tag<T: 'static>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, mut spec, _marker } = self;
        if let Some(tag) = world.tag_entity_id::<T>() {
            spec = spec.without_tag(tag)?;
        }
        Ok(Self { world, spec, _marker })
    }

    /// Require entities carrying component `T` without fetching its data.
    pub fn with_component<T: 'static>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let cid = world.component::<T>()?;
        let spec = dismiss(spec).with_component(cid)?;
        Ok(Self { world, spec, _marker })
    }

    /// Require entities carrying typed tag `T`.
    pub fn with_tag<T: 'static>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let tag = world.tag_entity::<T>()?;
        let spec = dismiss(spec).with_tag(tag)?;
        Ok(Self { world, spec, _marker })
    }

    /// Require entities carrying typed relation pair `(R, target)`.
    pub fn with_relation<R: Relation>(
        #[blaze::consumes] self,
        target: Entity,
    ) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let rel = world.relation_entity::<R>()?;
        let spec = dismiss(spec).with_pair(rel, target)?;
        Ok(Self { world, spec, _marker })
    }

    /// Exclude entities carrying typed relation pair `(R, target)`.
    pub fn without_relation<R: Relation>(
        #[blaze::consumes] self,
        target: Entity,
    ) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, mut spec, _marker } = self;
        if let Some(rel) = world.relation_entity_id::<R>() {
            spec = spec.without_pair(rel, target)?;
        }
        Ok(Self { world, spec, _marker })
    }

    /// Require entities carrying any target for typed relation `(R, *)`.
    pub fn with_any_relation<R: Relation>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let rel = world.relation_entity::<R>()?;
        let wc = world.wildcard();
        let spec = dismiss(spec).with_pair(rel, wc)?;
        Ok(Self { world, spec, _marker })
    }

    /// Exclude entities carrying any target for typed relation `(R, *)`.
    pub fn without_any_relation<R: Relation>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, mut spec, _marker } = self;
        if let Some(rel) = world.relation_entity_id::<R>() {
            let wc = world.wildcard();
            spec = spec.without_pair(rel, wc)?;
        }
        Ok(Self { world, spec, _marker })
    }

    /// Enable topological parent-before-child cascade ordering over pair relation `R` (`ChildOf`).
    pub fn cascade<R: Relation>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let rel = world.relation_entity::<R>()?;
        let spec = dismiss(spec).cascade(rel);
        Ok(Self { world, spec, _marker })
    }

    /// Enable topological parent-before-child cascade ordering over Flecs 4.2 `Parent` storage.
    #[inline]
    pub fn cascade_parent(#[blaze::consumes] self) -> Self {
        let Self { world, spec, _marker } = self;
        Self { world, spec: spec.cascade_parent(), _marker }
    }

    /// Filter to rows whose component `T` changed strictly after `since_tick`.
    pub fn changed_since<T: 'static>(
        #[blaze::consumes] self,
        since_tick: u64,
    ) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let cid = world.component::<T>()?;
        let spec = dismiss(spec).changed_since(cid, since_tick);
        Ok(Self { world, spec, _marker })
    }

    /// Partition results by target of relation `R`.
    pub fn group_by<R: Relation>(#[blaze::consumes] self) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let rel = world.relation_entity::<R>()?;
        let spec = dismiss(spec).group_by(rel);
        Ok(Self { world, spec, _marker })
    }

    /// Include `Prefab`-tagged entities in results (excluded by default).
    #[inline]
    pub fn include_prefabs(#[blaze::consumes] self) -> Self {
        let Self { world, spec, _marker } = self;
        Self { world, spec: spec.include_prefabs(true), _marker }
    }

    /// Freeze this typed query into an incrementally-synced [`CachedQuery`].
    pub fn build_cached(#[blaze::consumes] self) -> Result<CachedQuery, EcsError>
    using alloc: Alloc<'a> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let mut full = guard(Q::build_spec(world)?, alloc);
        for &term in spec.0.terms() {
            let cur = super::guarded::dismiss(full);
            let next = match term {
                QueryTerm::With(id) => cur.with(id)?,
                QueryTerm::Without(id) => cur.without(id)?,
            };
            full = guard(next, alloc);
        }
        let mut built = dismiss(full);
        if let Some(rel) = spec.0.cascade_relation() {
            built = built.cascade(rel);
        }
        if spec.0.is_cascade_parent() {
            built = built.cascade_parent();
        }
        if let Some(rel) = spec.0.group_by_relation() {
            built = built.group_by(rel);
        }
        if spec.0.is_group_by_parent() {
            built = built.group_by_parent();
        }
        if let Some((cid, since)) = spec.0.changed_filter() {
            built = built.changed_since(cid, since);
        }
        if spec.0.includes_prefabs() {
            built = built.include_prefabs(true);
        }
        Ok(CachedQuery::new(built))
    }

    /// Iterate all matching enabled entities yielding `Q::Item<'_>`.
    #[inline]
    pub fn each(#[blaze::consumes] self, f: impl for<'r> FnMut(Q::Item<'r>)) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        world.each_filtered::<Q>(&spec.0, f)
    }

    /// Iterate all matching non-empty archetype tables yielding contiguous SoA `Q::Chunk<'_>`.
    #[inline]
    pub fn each_chunk(
        #[blaze::consumes] self,
        f: impl for<'r> FnMut(Q::Chunk<'r>),
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        world.each_chunk_filtered::<Q>(&spec.0, f)
    }

    /// Iterate all matching enabled entities yielding `(Entity, Q::Item<'_>)`.
    #[inline]
    pub fn each_with_entity(
        #[blaze::consumes] self,
        f: impl for<'r> FnMut(Entity, Q::Item<'r>),
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        world.each_with_entity_filtered::<Q>(&spec.0, f)
    }

    /// Count matching live enabled entities.
    #[inline]
    pub fn count(#[blaze::consumes] self) -> Result<usize, EcsError> using alloc: Alloc<'_> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        world.count_filtered::<Q>(&spec.0)
    }

    /// Return the first matching [`Entity`] for this query, if any.
    pub fn first_entity(#[blaze::consumes] self) -> Result<Option<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let Self { world, spec, _marker } = self;
        let spec = guard(spec, alloc);
        let mut found: Option<Entity> = None;
        world.each_with_entity_filtered::<Q>(&spec.0, |ent, _| {
            if found.is_none() {
                found = Some(ent);
            }
        })?;
        Ok(found)
    }

    /// Explicitly discard this query builder without executing it.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { spec, .. } = self;
        spec.free();
    }
}

#[cfg(test)]
#[test]
fn masked_runs_resume_after_adjacent_disabled_rows() -> Result<(), EcsError> {
    blaze_own::testing::with_arena(|arena| {
        with alloc = arena.alloc() {
            let mut bits = guard(CapBitCol::try_from_elem(true, 8)?, alloc);
            bits.0.set(2, false);
            bits.0.set(3, false);
            bits.0.set(5, false);
            let mut expected = [1..2, 4..5, 6..7].into_iter();
            visit_runs(8, 1..7, [Some(&bits.0)], |run| {
                assert_eq!(expected.next(), Some(run));
                Ok(())
            }, crate::id::TableId(0))?;
            assert_eq!(expected.next(), None);
        }
        Ok(())
    })
}
