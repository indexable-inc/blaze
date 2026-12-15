//! Zero-boilerplate, 100% safe typed Flecs 4.2 query fetching (`QueryFetch`) and chainable
//! filtered query builder (`TypedQuery`) — zero `<A: Allocator>`, automatic `CanToggle` disabled
//! row skipping, `Parent` cascade, `changed_since`, and `group_by` support.

use core::any::TypeId;
use core::marker::PhantomData;

use blaze_own::cap::{BitCol as CapBitCol, Vec as CapVec};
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
    len: usize,
}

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
        self.ids.get(..self.len).unwrap_or(&[])
    }
}

#[inline]
fn conflict_for_type<T: 'static>(world: &World<'_>) -> EcsError {
    let cid = world.component_id::<T>().unwrap_or(ComponentId(u32::MAX));
    EcsError::ConflictingAccess { id: Id::Component(cid) }
}

#[inline]
fn id_at(ids: &[ComponentId], idx: usize) -> Result<ComponentId, EcsError> {
    ids.get(idx).copied().ok_or(EcsError::MissingComponent(ComponentId(u32::MAX)))
}

fn push_unique_id(vec: &mut CapVec<Id>, id: Id) -> Result<(), EcsError> using alloc: Alloc<'_> {
    if !vec.as_slice().contains(&id) {
        vec.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
    }
    Ok(())
}

fn add_spec_unique(#[blaze::consumes] spec: QuerySpec, cids: &[ComponentId]) -> Result<QuerySpec, EcsError>
using alloc: Alloc<'_> {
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
        reads: &mut CapVec<Id>,
        writes: &mut CapVec<Id>,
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
    ) -> Result<(), EcsError>;

    /// Invoke `f` once with the contiguous SoA column slice(s) of `table` (skipped if empty).
    fn for_each_chunk_in_table<F: FnMut(Self::Chunk<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
        f: &mut F,
    ) -> Result<(), EcsError>;

    /// Invoke `f` with `(row_index, Entity, Self::Item<'_>)` for every enabled entity row in `table`.
    fn for_each_with_row_in_table<F: FnMut(usize, Entity, Self::Item<'_>)>(
        table: &mut Table<'_>,
        ids: &[ComponentId],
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

// -----------------------------------------------------------------------------
// 1-component impls: &T, &mut T
// -----------------------------------------------------------------------------

macro_rules! is_write {
    (mut) => { true };
    () => { false };
}

macro_rules! single_fetch {
    ([$($qual:ident)?], $column:ident, $get:ident, $borrow:ident, $downcast:ident) => {
        impl<'q, T: 'static> QueryFetch for &'q $($qual)? T {
            type Item<'a> = &'a $($qual)? T;
            type Chunk<'a> = &'a $($qual)? [T];

            fn register_access<'a>(
                world: &mut World<'a>,
                reads: &mut CapVec<Id>,
                writes: &mut CapVec<Id>,
            ) -> Result<(), EcsError>
            using alloc: Alloc<'a> {
                let id = Id::Component(world.component::<T>()?);
                if is_write!($($qual)?) {
                    push_unique_id(writes, id)
                } else {
                    push_unique_id(reads, id)
                }
            }

            fn build_spec<'a>(world: &mut World<'a>) -> Result<QuerySpec, EcsError>
            using alloc: Alloc<'a> {
                let cid = world.component::<T>()?;
                QuerySpec::new().with_component(cid)
            }

            #[inline]
            fn check_conflicts(_world: &World<'_>) -> Result<(), EcsError> {
                Ok(())
            }

            #[inline]
            fn lookup_ids(world: &World<'_>) -> Option<FetchIds> {
                Some(FetchIds::from_1(world.component_id::<T>()?))
            }

            fn for_each_in_table<F: FnMut(Self::Item<'_>)>(
                table: &mut Table<'_>,
                ids: &[ComponentId],
                f: &mut F,
            ) -> Result<(), EcsError> {
                let cid = id_at(ids, 0)?;
                let (_, cols) = table.entities_and_columns_mut();
                let i = column_index_in(cols, cid).ok_or(EcsError::MissingComponent(cid))?;
                let entry = cols.$get(i).ok_or(EcsError::MissingComponent(cid))?;
                let (slice, mask) = $downcast::<T>(entry.col.$borrow(), cid)?;
                if mask.is_none() {
                    for value in slice {
                        f(value);
                    }
                } else {
                    for (row, value) in slice.into_iter().enumerate() {
                        if bit_enabled(mask, row) {
                            f(value);
                        }
                    }
                }
                Ok(())
            }

            fn for_each_chunk_in_table<F: FnMut(Self::Chunk<'_>)>(
                table: &mut Table<'_>,
                ids: &[ComponentId],
                f: &mut F,
            ) -> Result<(), EcsError> {
                let slice = table.$column::<T>(id_at(ids, 0)?)?;
                if !slice.is_empty() {
                    f(slice);
                }
                Ok(())
            }

            fn for_each_with_row_in_table<F: FnMut(usize, Entity, Self::Item<'_>)>(
                table: &mut Table<'_>,
                ids: &[ComponentId],
                f: &mut F,
            ) -> Result<(), EcsError> {
                let cid = id_at(ids, 0)?;
                let (entities, cols) = table.entities_and_columns_mut();
                let i = column_index_in(cols, cid).ok_or(EcsError::MissingComponent(cid))?;
                let entry = cols.$get(i).ok_or(EcsError::MissingComponent(cid))?;
                let (slice, mask) = $downcast::<T>(entry.col.$borrow(), cid)?;
                let rows = entities.iter().zip(slice).enumerate();
                if mask.is_none() {
                    for (row, (&entity, value)) in rows {
                        f(row, entity, value);
                    }
                } else {
                    for (row, (&entity, value)) in rows {
                        if bit_enabled(mask, row) {
                            f(row, entity, value);
                        }
                    }
                }
                Ok(())
            }
        }
    };
}

single_fetch!([], column, get, as_ref, downcast_slice_and_enabled);
single_fetch!([mut], column_mut, get_mut, as_mut, downcast_slice_mut_and_enabled);

// Read aliases are legal. Report the first conflicting write in tuple order,
// both before registration (TypeId) and after registration (ComponentId).
#[inline]
fn conflicting_write<T: Copy + Eq>(access: &[(T, bool)]) -> Option<T> {
    for (i, &(id, write)) in access.iter().enumerate() {
        if write && access.iter().enumerate().any(|(j, &(other, _))| i != j && id == other) {
            return Some(id);
        }
    }
    None
}

#[inline]
fn check_ids(access: &[(ComponentId, bool)]) -> Result<(), EcsError> {
    match conflicting_write(access) {
        Some(cid) => Err(EcsError::ConflictingAccess { id: Id::Component(cid) }),
        None => Ok(()),
    }
}

// Keep the column splits explicit: they establish disjoint mutable borrows.
// The qualifier on each reference drives both access registration and the
// associated item/chunk types. The chunk method can require a different order.
macro_rules! tuple_fetch {
    (
        $from:ident, $(($lt:lifetime, $ty:ident, [$($qual:ident)?], $cid:ident, $index:tt, $i:ident)),+;
        chunk |$table:ident, $ids:ident| $chunk:block
        rows |$entities:ident, $cols:ident, $visit:ident| $rows:block
    ) => {
        impl<$($lt,)+ $($ty: 'static),+> QueryFetch for ($(&$lt $($qual)? $ty),+) {
            type Item<'a> = ($(&'a $($qual)? $ty),+);
            type Chunk<'a> = ($(&'a $($qual)? [$ty]),+);

            fn register_access<'a>(
                world: &mut World<'a>,
                reads: &mut CapVec<Id>,
                writes: &mut CapVec<Id>,
            ) -> Result<(), EcsError>
            using alloc: Alloc<'a> {
                $(let $cid = world.component::<$ty>()?;)+
                check_ids(&[$(($cid, is_write!($($qual)?))),+])?;
                $(
                    if is_write!($($qual)?) {
                        push_unique_id(writes, Id::Component($cid))?;
                    } else {
                        push_unique_id(reads, Id::Component($cid))?;
                    }
                )+
                Ok(())
            }

            fn build_spec<'a>(world: &mut World<'a>) -> Result<QuerySpec, EcsError>
            using alloc: Alloc<'a> {
                $(let $cid = world.component::<$ty>()?;)+
                check_ids(&[$(($cid, is_write!($($qual)?))),+])?;
                add_spec_unique(QuerySpec::new(), &[$($cid),+])
            }

            #[inline]
            fn check_conflicts(world: &World<'_>) -> Result<(), EcsError> {
                let access = [$( (TypeId::of::<$ty>(), is_write!($($qual)?)) ),+];
                if let Some(id) = conflicting_write(&access) {
                    $(
                        if id == TypeId::of::<$ty>() {
                            return Err(conflict_for_type::<$ty>(world));
                        }
                    )+
                }
                Ok(())
            }

            #[inline]
            fn lookup_ids(world: &World<'_>) -> Option<FetchIds> {
                Some(FetchIds::$from($(world.component_id::<$ty>()?),+))
            }

            fn for_each_in_table<F: FnMut(Self::Item<'_>)>(
                table: &mut Table<'_>,
                ids: &[ComponentId],
                f: &mut F,
            ) -> Result<(), EcsError> {
                Self::for_each_with_row_in_table(table, ids, &mut |_, _, item| f(item))
            }

            fn for_each_chunk_in_table<F: FnMut(Self::Chunk<'_>)>(
                $table: &mut Table<'_>,
                $ids: &[ComponentId],
                f: &mut F,
            ) -> Result<(), EcsError> {
                let chunk = $chunk;
                if !chunk.0.is_empty() {
                    f(chunk);
                }
                Ok(())
            }

            fn for_each_with_row_in_table<F: FnMut(usize, Entity, Self::Item<'_>)>(
                table: &mut Table<'_>,
                ids: &[ComponentId],
                $visit: &mut F,
            ) -> Result<(), EcsError> {
                $(let $cid = id_at(ids, $index)?;)+
                check_ids(&[$(($cid, is_write!($($qual)?))),+])?;
                let ($entities, $cols) = table.entities_and_columns_mut();
                $(let $i = column_index_in($cols, $cid).ok_or(EcsError::MissingComponent($cid))?;)+
                $rows;
                Ok(())
            }
        }
    };
}

macro_rules! visit_rows {
    ($entities:ident, $visit:ident, $pattern:pat,
     ($first:ident, $mask:ident, $v0:ident), $(($slice:ident, $bits:ident, $value:ident)),+) => {
        let rows = $entities.iter().zip($first.into_iter()$(.zip($slice))+);
        if $mask.is_none() $(&& $bits.is_none())+ {
            for (row, (&entity, $pattern)) in rows.enumerate() {
                $visit(row, entity, ($v0, $($value),+));
            }
        } else {
            for (row, (&entity, $pattern)) in rows.enumerate() {
                if bit_enabled($mask, row) $(&& bit_enabled($bits, row))+ {
                    $visit(row, entity, ($v0, $($value),+));
                }
            }
        }
    };
}

tuple_fetch! {
    from_2,
    ('q0, T0, [], c0, 0, i0),
    ('q1, T1, [], c1, 1, i1);
    chunk |table, ids| {
        table.columns_2_ref::<T0, T1>(id_at(ids, 0)?, id_at(ids, 1)?)?
    }
    rows |entities, cols, f| {
        let e0 = cols.get(i0).ok_or(EcsError::MissingComponent(c0))?;
        let e1 = cols.get(i1).ok_or(EcsError::MissingComponent(c1))?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        visit_rows!(entities, f, (v0, v1),
            (s0, b0, v0), (s1, b1, v1));
    }
}

tuple_fetch! {
    from_2,
    ('q0, T0, [mut], c0, 0, i0),
    ('q1, T1, [], c1, 1, i1);
    chunk |table, ids| {
        table.columns_1_mut_1_ref::<T0, T1>(id_at(ids, 0)?, id_at(ids, 1)?)?
    }
    rows |entities, cols, f| {
        let (before, e0, after) = split_1mut(cols, i0, c0)?;
        let e1 = pick_ref_around_1(before, i0, after, i1, c1)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        visit_rows!(entities, f, (v0, v1),
            (s0, b0, v0), (s1, b1, v1));
    }
}

tuple_fetch! {
    from_2,
    ('q0, T0, [], c0, 0, i0),
    ('q1, T1, [mut], c1, 1, i1);
    chunk |table, ids| {
        let (s1, s0) = table.columns_1_mut_1_ref::<T1, T0>(id_at(ids, 1)?, id_at(ids, 0)?)?;
        (s0, s1)
    }
    rows |entities, cols, f| {
        let (before, e1, after) = split_1mut(cols, i1, c1)?;
        let e0 = pick_ref_around_1(before, i1, after, i0, c0)?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        visit_rows!(entities, f, (v0, v1),
            (s0, b0, v0), (s1, b1, v1));
    }
}

tuple_fetch! {
    from_2,
    ('q0, T0, [mut], c0, 0, i0),
    ('q1, T1, [mut], c1, 1, i1);
    chunk |table, ids| {
        table.columns_2_mut::<T0, T1>(id_at(ids, 0)?, id_at(ids, 1)?)?
    }
    rows |entities, cols, f| {
        let (_, e0, _, e1, _, _, _) = split_2mut(cols, i0, c0, i1, c1)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        visit_rows!(entities, f, (v0, v1),
            (s0, b0, v0), (s1, b1, v1));
    }
}

tuple_fetch! {
    from_3,
    ('q0, T0, [], c0, 0, i0),
    ('q1, T1, [], c1, 1, i1),
    ('q2, T2, [], c2, 2, i2);
    chunk |table, ids| {
        table.columns_3_ref::<T0, T1, T2>(id_at(ids, 0)?, id_at(ids, 1)?, id_at(ids, 2)?)?
    }
    rows |entities, cols, f| {
        let e0 = cols.get(i0).ok_or(EcsError::MissingComponent(c0))?;
        let e1 = cols.get(i1).ok_or(EcsError::MissingComponent(c1))?;
        let e2 = cols.get(i2).ok_or(EcsError::MissingComponent(c2))?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        visit_rows!(entities, f, ((v0, v1), v2),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2));
    }
}

tuple_fetch! {
    from_3,
    ('q0, T0, [mut], c0, 0, i0),
    ('q1, T1, [], c1, 1, i1),
    ('q2, T2, [], c2, 2, i2);
    chunk |table, ids| {
        table.columns_3_1mut_2ref::<T0, T1, T2>(id_at(ids, 0)?, id_at(ids, 1)?, id_at(ids, 2)?)?
    }
    rows |entities, cols, f| {
        let (before, e0, after) = split_1mut(cols, i0, c0)?;
        let e1 = pick_ref_around_1(before, i0, after, i1, c1)?;
        let e2 = pick_ref_around_1(before, i0, after, i2, c2)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        visit_rows!(entities, f, ((v0, v1), v2),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2));
    }
}

tuple_fetch! {
    from_3,
    ('q0, T0, [], c0, 0, i0),
    ('q1, T1, [mut], c1, 1, i1),
    ('q2, T2, [], c2, 2, i2);
    chunk |table, ids| {
        let (s1, s0, s2) =
            table.columns_3_1mut_2ref::<T1, T0, T2>(id_at(ids, 1)?, id_at(ids, 0)?, id_at(ids, 2)?)?;
        (s0, s1, s2)
    }
    rows |entities, cols, f| {
        let (before, e1, after) = split_1mut(cols, i1, c1)?;
        let e0 = pick_ref_around_1(before, i1, after, i0, c0)?;
        let e2 = pick_ref_around_1(before, i1, after, i2, c2)?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        visit_rows!(entities, f, ((v0, v1), v2),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2));
    }
}

tuple_fetch! {
    from_3,
    ('q0, T0, [], c0, 0, i0),
    ('q1, T1, [], c1, 1, i1),
    ('q2, T2, [mut], c2, 2, i2);
    chunk |table, ids| {
        let (s2, s0, s1) =
            table.columns_3_1mut_2ref::<T2, T0, T1>(id_at(ids, 2)?, id_at(ids, 0)?, id_at(ids, 1)?)?;
        (s0, s1, s2)
    }
    rows |entities, cols, f| {
        let (before, e2, after) = split_1mut(cols, i2, c2)?;
        let e0 = pick_ref_around_1(before, i2, after, i0, c0)?;
        let e1 = pick_ref_around_1(before, i2, after, i1, c1)?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_mut_and_enabled::<T2>(e2.col.as_mut(), c2)?;
        visit_rows!(entities, f, ((v0, v1), v2),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2));
    }
}

tuple_fetch! {
    from_3,
    ('q0, T0, [mut], c0, 0, i0),
    ('q1, T1, [mut], c1, 1, i1),
    ('q2, T2, [], c2, 2, i2);
    chunk |table, ids| {
        table.columns_3_2mut_1ref::<T0, T1, T2>(id_at(ids, 0)?, id_at(ids, 1)?, id_at(ids, 2)?)?
    }
    rows |entities, cols, f| {
        let (seg0, e0, seg1, e1, seg2, lo, hi) = split_2mut(cols, i0, c0, i1, c1)?;
        let e2 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, i2, c2)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        visit_rows!(entities, f, ((v0, v1), v2),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2));
    }
}

tuple_fetch! {
    from_3,
    ('q0, T0, [mut], c0, 0, i0),
    ('q1, T1, [mut], c1, 1, i1),
    ('q2, T2, [mut], c2, 2, i2);
    chunk |table, ids| {
        table.columns_3_mut::<T0, T1, T2>(id_at(ids, 0)?, id_at(ids, 1)?, id_at(ids, 2)?)?
    }
    rows |entities, cols, f| {
        let (e0, e1, e2) = split_3mut(cols, i0, c0, i1, c1, i2, c2)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_mut_and_enabled::<T2>(e2.col.as_mut(), c2)?;
        visit_rows!(entities, f, ((v0, v1), v2),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2));
    }
}

tuple_fetch! {
    from_4,
    ('q0, T0, [], c0, 0, i0),
    ('q1, T1, [], c1, 1, i1),
    ('q2, T2, [], c2, 2, i2),
    ('q3, T3, [], c3, 3, i3);
    chunk |table, ids| {
        table.columns_4_ref::<T0, T1, T2, T3>(
            id_at(ids, 0)?,
            id_at(ids, 1)?,
            id_at(ids, 2)?,
            id_at(ids, 3)?,
        )?
    }
    rows |entities, cols, f| {
        let e0 = cols.get(i0).ok_or(EcsError::MissingComponent(c0))?;
        let e1 = cols.get(i1).ok_or(EcsError::MissingComponent(c1))?;
        let e2 = cols.get(i2).ok_or(EcsError::MissingComponent(c2))?;
        let e3 = cols.get(i3).ok_or(EcsError::MissingComponent(c3))?;
        let (s0, b0) = downcast_slice_and_enabled::<T0>(e0.col.as_ref(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        let (s3, b3) = downcast_slice_and_enabled::<T3>(e3.col.as_ref(), c3)?;
        visit_rows!(entities, f, (((v0, v1), v2), v3),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2), (s3, b3, v3));
    }
}

tuple_fetch! {
    from_4,
    ('q0, T0, [mut], c0, 0, i0),
    ('q1, T1, [], c1, 1, i1),
    ('q2, T2, [], c2, 2, i2),
    ('q3, T3, [], c3, 3, i3);
    chunk |table, ids| {
        table.columns_4_1mut_3ref::<T0, T1, T2, T3>(
            id_at(ids, 0)?,
            id_at(ids, 1)?,
            id_at(ids, 2)?,
            id_at(ids, 3)?,
        )?
    }
    rows |entities, cols, f| {
        let (before, e0, after) = split_1mut(cols, i0, c0)?;
        let e1 = pick_ref_around_1(before, i0, after, i1, c1)?;
        let e2 = pick_ref_around_1(before, i0, after, i2, c2)?;
        let e3 = pick_ref_around_1(before, i0, after, i3, c3)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_and_enabled::<T1>(e1.col.as_ref(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        let (s3, b3) = downcast_slice_and_enabled::<T3>(e3.col.as_ref(), c3)?;
        visit_rows!(entities, f, (((v0, v1), v2), v3),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2), (s3, b3, v3));
    }
}

tuple_fetch! {
    from_4,
    ('q0, T0, [mut], c0, 0, i0),
    ('q1, T1, [mut], c1, 1, i1),
    ('q2, T2, [], c2, 2, i2),
    ('q3, T3, [], c3, 3, i3);
    chunk |table, ids| {
        table.columns_4_2mut_2ref::<T0, T1, T2, T3>(
            id_at(ids, 0)?,
            id_at(ids, 1)?,
            id_at(ids, 2)?,
            id_at(ids, 3)?,
        )?
    }
    rows |entities, cols, f| {
        let (seg0, e0, seg1, e1, seg2, lo, hi) = split_2mut(cols, i0, c0, i1, c1)?;
        let e2 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, i2, c2)?;
        let e3 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, i3, c3)?;
        let (s0, b0) = downcast_slice_mut_and_enabled::<T0>(e0.col.as_mut(), c0)?;
        let (s1, b1) = downcast_slice_mut_and_enabled::<T1>(e1.col.as_mut(), c1)?;
        let (s2, b2) = downcast_slice_and_enabled::<T2>(e2.col.as_ref(), c2)?;
        let (s3, b3) = downcast_slice_and_enabled::<T3>(e3.col.as_ref(), c3)?;
        visit_rows!(entities, f, (((v0, v1), v2), v3),
            (s0, b0, v0), (s1, b1, v1), (s2, b2, v2), (s3, b3, v3));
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
        let Self { world, spec, .. } = self;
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
        let Self { world, spec, .. } = self;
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
        let Self { world, spec, .. } = self;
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
        let Self { world, spec, .. } = self;
        let spec = guard(spec, alloc);
        world.each_with_entity_filtered::<Q>(&spec.0, f)
    }

    /// Count matching live enabled entities.
    #[inline]
    pub fn count(#[blaze::consumes] self) -> Result<usize, EcsError> using alloc: Alloc<'_> {
        let Self { world, spec, .. } = self;
        let spec = guard(spec, alloc);
        world.count_filtered::<Q>(&spec.0)
    }

    /// Return the first matching [`Entity`] for this query, if any.
    pub fn first_entity(#[blaze::consumes] self) -> Result<Option<Entity>, EcsError>
    using alloc: Alloc<'_> {
        let Self { world, spec, .. } = self;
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
