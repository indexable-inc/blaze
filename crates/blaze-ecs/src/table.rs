//! Archetype SoA tables and Flecs-style table-graph transition edges (`#![forbid(unsafe_code)]`,
//! zero `<A: Allocator>`, `using alloc: Alloc<'_>`).
//!
//! Each [`Table`] stores all entities sharing an identical sorted canonical archetype (`&[Id]`)
//! along with parallel dense [`AnyColumn`] storage for each data-bearing component, per-column
//! Flecs 4.2 `CanToggle` bitmasks, and cached `add_edges` / `remove_edges` for O(log degree) steady-state
//! archetype transitions.

use core::borrow::Borrow;
use core::cmp::Ordering;

use blaze_data::Value;
use blaze_own::cap::{self, BTreeMap};
use blaze_own::{Alloc, Box as OwnBox, DropWith};

use super::column::{
    AnyColumn, ComponentMeta, downcast_slice, downcast_slice_mut, downcast_typed,
    downcast_typed_mut,
};
use super::error::EcsError;
use super::guarded::{dismiss, guard};
use super::id::{ComponentId, Entity, Id, TableId, u32_to_usize};
use super::reflect::ReflectError;

/// Canonical sorted archetype key usable for zero-allocation `&[Id]` lookups in [`BTreeMap`].
#[blaze::linear]
pub(crate) struct ArchetypeKey(pub(crate) cap::Vec<Id>);

impl ArchetypeKey {
    pub(crate) fn from_slice(ids: &[Id]) -> Result<Self, EcsError> using alloc: Alloc<'_> {
        let mut v = guard(cap::Vec::try_with_capacity(ids.len())?, alloc);
        for &id in ids {
            v.0.try_push(id).map_err(|r| EcsError::Alloc(r.why))?;
        }
        Ok(Self(dismiss(v)))
    }
}

impl<C: crate::guarded::Release> DropWith<C> for ArchetypeKey {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self(ids) = self;
        cx.buffer(ids);
    }
}

impl PartialEq for ArchetypeKey {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0.as_slice() == other.0.as_slice()
    }
}

impl Eq for ArchetypeKey {}

impl PartialOrd for ArchetypeKey {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ArchetypeKey {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.as_slice().cmp(other.0.as_slice())
    }
}

impl Borrow<[Id]> for ArchetypeKey {
    #[inline]
    fn borrow(&self) -> &[Id] {
        self.0.as_slice()
    }
}

/// One column entry inside a [`Table`], paired with its [`ComponentId`].
pub(crate) struct TableColumn<'a> {
    pub(crate) id: ComponentId,
    pub(crate) col: OwnBox<dyn AnyColumn + 'a, Alloc<'a>>,
}

/// Dense SoA archetype table holding all entities with a specific sorted set of [`Id`]s.
#[blaze::linear]
pub struct Table<'a> {
    pub(crate) id: TableId,
    pub(crate) archetype: cap::Vec<Id>,
    pub(crate) entities: cap::Vec<Entity>,
    pub(crate) columns: cap::Vec<TableColumn<'a>>,
    pub(crate) add_edges: BTreeMap<Id, TableId>,
    pub(crate) remove_edges: BTreeMap<Id, TableId>,
}

impl<'a> Table<'a> {
    /// Construct a new empty table for the sorted canonical `archetype`.
    pub(crate) fn new(
        id: TableId,
        #[blaze::consumes] archetype: cap::Vec<Id>,
        components: &[ComponentMeta],
    ) -> Result<Self, EcsError>
    using alloc: Alloc<'a> {
        let arch = guard(archetype, alloc);
        if arch.0.as_slice().windows(2).any(|pair| matches!(pair, [a, b] if a >= b)) {
            return Err(EcsError::InvalidTable(id));
        }
        let mut columns = guard(cap::Vec::<TableColumn<'a>>::new(), alloc);
        for &entry in arch.0.as_slice() {
            if let Id::Component(cid) = entry {
                let meta = components
                    .get(u32_to_usize(cid.0))
                    .ok_or(EcsError::UnknownComponent(cid))?;
                let col = meta.create_column()?;
                columns
                    .0
                    .try_push(TableColumn { id: cid, col })
                    .map_err(|r| EcsError::Alloc(r.why))?;
            }
        }
        Ok(Self {
            id,
            archetype: dismiss(arch),
            entities: cap::Vec::new(),
            columns: dismiss(columns),
            add_edges: BTreeMap::new(),
            remove_edges: BTreeMap::new(),
        })
    }

    /// Table identifier.
    #[inline]
    pub fn id(&self) -> TableId {
        self.id
    }

    /// Sorted canonical archetype slice of all components, tags, and pairs in this table.
    #[inline]
    pub fn archetype(&self) -> &[Id] {
        self.archetype.as_slice()
    }

    /// Dense slice of entities currently stored in this table (aligned 1:1 with every column).
    #[inline]
    pub fn entities(&self) -> &[Entity] {
        self.entities.as_slice()
    }

    /// Number of entities in this table.
    #[inline]
    pub fn len(&self) -> usize {
        self.entities.len()
    }

    /// Whether this table currently stores zero entities.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entities.is_empty()
    }

    /// Number of data-bearing component columns in this table.
    #[inline]
    pub fn column_count(&self) -> usize {
        self.columns.len()
    }

    /// Number of cached add-transition edges out of this table.
    #[inline]
    pub fn add_edge_count(&self) -> usize {
        self.add_edges.len()
    }

    /// Number of cached remove-transition edges out of this table.
    #[inline]
    pub fn remove_edge_count(&self) -> usize {
        self.remove_edges.len()
    }

    /// O(log K) exact membership check for an [`Id`] in this table's sorted archetype.
    #[inline]
    pub fn has_id(&self, id: Id) -> bool {
        self.archetype.as_slice().binary_search(&id).is_ok()
    }

    /// Check whether this table's archetype contains any ID matching `pattern` (supporting
    /// `wildcard` (`*`) and `any` (`_`) in either position of an [`Id::Pair`]).
    #[inline]
    pub fn matches_id_pattern_with_any(&self, pattern: Id, wildcard: Entity, any: Entity) -> bool {
        match pattern {
            Id::Pair(pr, pt) if pt == wildcard || pt == any => {
                // Pairs sort after tags and components, then by relation and target.
                if pr == wildcard || pr == any {
                    return matches!(self.archetype().last(), Some(Id::Pair(_, _)));
                }
                self.archetype().binary_search_by(|entry| match entry {
                    Id::Component(_) | Id::Tag(_) => Ordering::Less,
                    Id::Pair(rel, _) => rel.cmp(&pr),
                }).is_ok()
            }
            Id::Pair(pr, _) if pr == wildcard || pr == any => {
                self.archetype
                    .as_slice()
                    .iter()
                    .any(|&id| id.matches_pattern_with_any(pattern, wildcard, any))
            }
            Id::Component(_) | Id::Tag(_) | Id::Pair(_, _) => self.has_id(pattern),
        }
    }

    /// Check whether this table's archetype contains any ID matching `pattern`.
    #[inline]
    pub fn matches_id_pattern(&self, pattern: Id, wildcard: Entity) -> bool {
        self.matches_id_pattern_with_any(pattern, wildcard, wildcard)
    }

    /// Binary search for the column slot of `cid`.
    #[inline]
    pub(crate) fn column_index(&self, cid: ComponentId) -> Option<usize> {
        column_index_in(self.columns.as_slice(), cid)
    }

    /// Simultaneously borrow the immutable entity slice and mutable column slice of this table.
    #[inline]
    pub(crate) fn entities_and_columns_mut(&mut self) -> (&[Entity], &mut [TableColumn<'a>]) {
        (self.entities.as_slice(), self.columns.as_mut_slice())
    }

    /// Check whether `row` has component `cid` enabled (for Flecs 4.2 `CanToggle`).
    #[inline]
    pub fn row_is_enabled(&self, cid: ComponentId, row: usize) -> bool {
        row < self.len() && self.entry(cid).is_some_and(|e| e.col.is_row_enabled(row))
    }

    /// Check whether all queried components are enabled at this row.
    #[inline]
    pub fn row_is_enabled_for_all(&self, cids: &[ComponentId], row: usize) -> bool {
        row < self.len() && cids.iter().all(|&cid| self.row_is_enabled(cid, row))
    }

    /// Check whether any queried column has a disabled row.
    #[inline]
    pub fn has_any_disabled_in(&self, cids: &[ComponentId]) -> bool {
        cids.iter().any(|&cid| {
            self.entry(cid)
                .and_then(|entry| entry.col.enabled_bits())
                .is_some_and(|bits| bits.count_ones() < self.len())
        })
    }

    /// Count rows in this table where all components in `cids` are enabled.
    #[inline]
    pub fn enabled_row_count(&self, cids: &[ComponentId]) -> usize {
        if cids.iter().any(|&cid| self.entry(cid).is_none()) {
            return 0;
        }
        if !self.has_any_disabled_in(cids) {
            return self.entities.len();
        }
        (0..self.len()).filter(|&row| self.row_is_enabled_for_all(cids, row)).count()
    }

    #[inline]
    fn entry(&self, cid: ComponentId) -> Option<&TableColumn<'a>> {
        self.columns.as_slice().get(self.column_index(cid)?)
    }

    #[inline]
    fn entry_mut(&mut self, cid: ComponentId) -> Option<&mut TableColumn<'a>> {
        let idx = self.column_index(cid)?;
        self.columns.get_mut_at(idx)
    }

    /// Contiguous read-only slice for component `cid`.
    pub fn column<T: 'static>(&self, cid: ComponentId) -> Result<&[T], EcsError> {
        let entry = self.entry(cid).ok_or(EcsError::MissingComponent(cid))?;
        downcast_slice::<T>(entry.col.as_ref(), cid)
    }

    /// Contiguous mutable slice for component `cid`.
    pub fn column_mut<T: 'static>(&mut self, cid: ComponentId) -> Result<&mut [T], EcsError> {
        let entry = self.entry_mut(cid).ok_or(EcsError::MissingComponent(cid))?;
        downcast_slice_mut::<T>(entry.col.as_mut(), cid)
    }

    /// Safe disjoint mutable borrows of two distinct component columns with zero `unsafe`.
    pub fn columns_2_mut<T1: 'static, T2: 'static>(
        &mut self,
        c1: ComponentId,
        c2: ComponentId,
    ) -> Result<(&mut [T1], &mut [T2]), EcsError> {
        if c1 == c2 {
            return Err(EcsError::AliasedComponentAccess(c1));
        }
        let i1 = self.column_index(c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = self.column_index(c2).ok_or(EcsError::MissingComponent(c2))?;
        let (_, e1, _, e2, _, _, _) = split_2mut(self.columns.as_mut_slice(), i1, c1, i2, c2)?;
        Ok((
            downcast_slice_mut::<T1>(e1.col.as_mut(), c1)?,
            downcast_slice_mut::<T2>(e2.col.as_mut(), c2)?,
        ))
    }

    /// Safe disjoint borrow of one mutable component column and one shared component column.
    pub fn columns_1_mut_1_ref<W: 'static, R: 'static>(
        &mut self,
        cw: ComponentId,
        cr: ComponentId,
    ) -> Result<(&mut [W], &[R]), EcsError> {
        if cw == cr {
            return Err(EcsError::AliasedComponentAccess(cw));
        }
        let iw = self.column_index(cw).ok_or(EcsError::MissingComponent(cw))?;
        let ir = self.column_index(cr).ok_or(EcsError::MissingComponent(cr))?;
        let (before, ew, after) = split_1mut(self.columns.as_mut_slice(), iw, cw)?;
        let er = pick_ref_around_1(before, iw, after, ir, cr)?;
        Ok((
            downcast_slice_mut::<W>(ew.col.as_mut(), cw)?,
            downcast_slice::<R>(er.col.as_ref(), cr)?,
        ))
    }

    /// Shared borrows of two component columns.
    pub fn columns_2_ref<T1: 'static, T2: 'static>(
        &self,
        c1: ComponentId,
        c2: ComponentId,
    ) -> Result<(&[T1], &[T2]), EcsError> {
        Ok((self.column::<T1>(c1)?, self.column::<T2>(c2)?))
    }

    /// Shared borrows of three component columns.
    pub fn columns_3_ref<T1: 'static, T2: 'static, T3: 'static>(
        &self,
        c1: ComponentId,
        c2: ComponentId,
        c3: ComponentId,
    ) -> Result<(&[T1], &[T2], &[T3]), EcsError> {
        Ok((self.column::<T1>(c1)?, self.column::<T2>(c2)?, self.column::<T3>(c3)?))
    }

    /// Safe disjoint borrow of one mutable column and two shared columns.
    pub fn columns_3_1mut_2ref<W: 'static, R1: 'static, R2: 'static>(
        &mut self,
        cw: ComponentId,
        cr1: ComponentId,
        cr2: ComponentId,
    ) -> Result<(&mut [W], &[R1], &[R2]), EcsError> {
        if cw == cr1 || cw == cr2 {
            return Err(EcsError::ConflictingAccess { id: Id::Component(cw) });
        }
        let iw = self.column_index(cw).ok_or(EcsError::MissingComponent(cw))?;
        let ir1 = self.column_index(cr1).ok_or(EcsError::MissingComponent(cr1))?;
        let ir2 = self.column_index(cr2).ok_or(EcsError::MissingComponent(cr2))?;
        let (before, ew, after) = split_1mut(self.columns.as_mut_slice(), iw, cw)?;
        let er1 = pick_ref_around_1(before, iw, after, ir1, cr1)?;
        let er2 = pick_ref_around_1(before, iw, after, ir2, cr2)?;
        Ok((
            downcast_slice_mut::<W>(ew.col.as_mut(), cw)?,
            downcast_slice::<R1>(er1.col.as_ref(), cr1)?,
            downcast_slice::<R2>(er2.col.as_ref(), cr2)?,
        ))
    }

    /// Safe disjoint borrow of two mutable columns and one shared column.
    pub fn columns_3_2mut_1ref<W1: 'static, W2: 'static, R: 'static>(
        &mut self,
        cw1: ComponentId,
        cw2: ComponentId,
        cr: ComponentId,
    ) -> Result<(&mut [W1], &mut [W2], &[R]), EcsError> {
        if cw1 == cw2 || cw1 == cr {
            return Err(EcsError::ConflictingAccess { id: Id::Component(cw1) });
        }
        if cw2 == cr {
            return Err(EcsError::ConflictingAccess { id: Id::Component(cw2) });
        }
        let iw1 = self.column_index(cw1).ok_or(EcsError::MissingComponent(cw1))?;
        let iw2 = self.column_index(cw2).ok_or(EcsError::MissingComponent(cw2))?;
        let ir = self.column_index(cr).ok_or(EcsError::MissingComponent(cr))?;
        let (seg0, ew1, seg1, ew2, seg2, lo, hi) =
            split_2mut(self.columns.as_mut_slice(), iw1, cw1, iw2, cw2)?;
        let er = pick_ref_around_2(seg0, lo, seg1, hi, seg2, ir, cr)?;
        Ok((
            downcast_slice_mut::<W1>(ew1.col.as_mut(), cw1)?,
            downcast_slice_mut::<W2>(ew2.col.as_mut(), cw2)?,
            downcast_slice::<R>(er.col.as_ref(), cr)?,
        ))
    }

    /// Safe disjoint mutable borrows of three distinct component columns.
    pub fn columns_3_mut<W1: 'static, W2: 'static, W3: 'static>(
        &mut self,
        c1: ComponentId,
        c2: ComponentId,
        c3: ComponentId,
    ) -> Result<(&mut [W1], &mut [W2], &mut [W3]), EcsError> {
        if c1 == c2 || c1 == c3 {
            return Err(EcsError::ConflictingAccess { id: Id::Component(c1) });
        }
        if c2 == c3 {
            return Err(EcsError::ConflictingAccess { id: Id::Component(c2) });
        }
        let i1 = self.column_index(c1).ok_or(EcsError::MissingComponent(c1))?;
        let i2 = self.column_index(c2).ok_or(EcsError::MissingComponent(c2))?;
        let i3 = self.column_index(c3).ok_or(EcsError::MissingComponent(c3))?;
        let (e1, e2, e3) = split_3mut(self.columns.as_mut_slice(), i1, c1, i2, c2, i3, c3)?;
        Ok((
            downcast_slice_mut::<W1>(e1.col.as_mut(), c1)?,
            downcast_slice_mut::<W2>(e2.col.as_mut(), c2)?,
            downcast_slice_mut::<W3>(e3.col.as_mut(), c3)?,
        ))
    }

    /// Shared borrows of four component columns.
    pub fn columns_4_ref<T1: 'static, T2: 'static, T3: 'static, T4: 'static>(
        &self,
        c1: ComponentId,
        c2: ComponentId,
        c3: ComponentId,
        c4: ComponentId,
    ) -> Result<(&[T1], &[T2], &[T3], &[T4]), EcsError> {
        Ok((
            self.column::<T1>(c1)?,
            self.column::<T2>(c2)?,
            self.column::<T3>(c3)?,
            self.column::<T4>(c4)?,
        ))
    }

    /// Safe disjoint borrow of one mutable column and three shared columns.
    pub fn columns_4_1mut_3ref<W: 'static, R1: 'static, R2: 'static, R3: 'static>(
        &mut self,
        cw: ComponentId,
        cr1: ComponentId,
        cr2: ComponentId,
        cr3: ComponentId,
    ) -> Result<(&mut [W], &[R1], &[R2], &[R3]), EcsError> {
        if cw == cr1 || cw == cr2 || cw == cr3 {
            return Err(EcsError::ConflictingAccess { id: Id::Component(cw) });
        }
        let iw = self.column_index(cw).ok_or(EcsError::MissingComponent(cw))?;
        let ir1 = self.column_index(cr1).ok_or(EcsError::MissingComponent(cr1))?;
        let ir2 = self.column_index(cr2).ok_or(EcsError::MissingComponent(cr2))?;
        let ir3 = self.column_index(cr3).ok_or(EcsError::MissingComponent(cr3))?;
        let (before, ew, after) = split_1mut(self.columns.as_mut_slice(), iw, cw)?;
        let er1 = pick_ref_around_1(before, iw, after, ir1, cr1)?;
        let er2 = pick_ref_around_1(before, iw, after, ir2, cr2)?;
        let er3 = pick_ref_around_1(before, iw, after, ir3, cr3)?;
        Ok((
            downcast_slice_mut::<W>(ew.col.as_mut(), cw)?,
            downcast_slice::<R1>(er1.col.as_ref(), cr1)?,
            downcast_slice::<R2>(er2.col.as_ref(), cr2)?,
            downcast_slice::<R3>(er3.col.as_ref(), cr3)?,
        ))
    }

    /// Safe disjoint borrow of two mutable columns and two shared columns.
    pub fn columns_4_2mut_2ref<W1: 'static, W2: 'static, R1: 'static, R2: 'static>(
        &mut self,
        cw1: ComponentId,
        cw2: ComponentId,
        cr1: ComponentId,
        cr2: ComponentId,
    ) -> Result<(&mut [W1], &mut [W2], &[R1], &[R2]), EcsError> {
        if cw1 == cw2 || cw1 == cr1 || cw1 == cr2 {
            return Err(EcsError::ConflictingAccess { id: Id::Component(cw1) });
        }
        if cw2 == cr1 || cw2 == cr2 {
            return Err(EcsError::ConflictingAccess { id: Id::Component(cw2) });
        }
        let iw1 = self.column_index(cw1).ok_or(EcsError::MissingComponent(cw1))?;
        let iw2 = self.column_index(cw2).ok_or(EcsError::MissingComponent(cw2))?;
        let ir1 = self.column_index(cr1).ok_or(EcsError::MissingComponent(cr1))?;
        let ir2 = self.column_index(cr2).ok_or(EcsError::MissingComponent(cr2))?;
        let (seg0, ew1, seg1, ew2, seg2, lo, hi) =
            split_2mut(self.columns.as_mut_slice(), iw1, cw1, iw2, cw2)?;
        let er1 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, ir1, cr1)?;
        let er2 = pick_ref_around_2(seg0, lo, seg1, hi, seg2, ir2, cr2)?;
        Ok((
            downcast_slice_mut::<W1>(ew1.col.as_mut(), cw1)?,
            downcast_slice_mut::<W2>(ew2.col.as_mut(), cw2)?,
            downcast_slice::<R1>(er1.col.as_ref(), cr1)?,
            downcast_slice::<R2>(er2.col.as_ref(), cr2)?,
        ))
    }

    /// Read a single entity's component value at `row`.
    pub(crate) fn get_row<T: 'static>(&self, cid: ComponentId, row: usize) -> Result<&T, EcsError> {
        let entry = self.entry(cid).ok_or(EcsError::MissingComponent(cid))?;
        let typed = downcast_typed::<T>(entry.col.as_ref(), cid)?;
        typed.get(row).ok_or(EcsError::RowOutOfBounds { table: self.id, row, len: self.len() })
    }

    /// Mutably access a single entity's component value at `row`.
    pub(crate) fn get_row_mut<T: 'static>(
        &mut self,
        cid: ComponentId,
        row: usize,
    ) -> Result<&mut T, EcsError> {
        let tid = self.id;
        let len = self.len();
        let entry = self.entry_mut(cid).ok_or(EcsError::MissingComponent(cid))?;
        let typed = downcast_typed_mut::<T>(entry.col.as_mut(), cid)?;
        typed.get_mut(row).ok_or(EcsError::RowOutOfBounds { table: tid, row, len })
    }

    /// Overwrite an existing component value at `row` in-place and stamp `tick`.
    pub(crate) fn set_row_tick<T: 'static>(
        &mut self,
        cid: ComponentId,
        row: usize,
        value: T,
        tick: u64,
    ) -> Result<(), EcsError> {
        let tid = self.id;
        let entry = self.entry_mut(cid).ok_or(EcsError::MissingComponent(cid))?;
        let typed = downcast_typed_mut::<T>(entry.col.as_mut(), cid)?;
        typed.set_tick(tid, row, value, tick)
    }

    /// Push a new value into component column `cid` stamped with `tick`.
    pub(crate) fn push_component_tick<T: 'static>(
        &mut self,
        cid: ComponentId,
        value: T,
        tick: u64,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let entry = self.entry_mut(cid).ok_or(EcsError::MissingComponent(cid))?;
        let typed = downcast_typed_mut::<T>(entry.col.as_mut(), cid)?;
        typed.push_tick(value, tick)
    }

    /// Highest change tick stored in component column `cid` (`0` if absent or untouched).
    #[inline]
    pub fn column_max_tick(&self, cid: ComponentId) -> u64 {
        self.entry(cid).map_or(0, |e| e.col.max_tick())
    }

    /// Change tick of `(cid, row)` (`0` if absent or untouched).
    #[inline]
    pub fn row_changed_tick(&self, cid: ComponentId, row: usize) -> u64 {
        self.entry(cid).map_or(0, |e| e.col.changed_tick(row))
    }

    /// Stamp `(cid, row)` with `tick`.
    #[inline]
    pub(crate) fn mark_row_changed(&mut self, cid: ComponentId, row: usize, tick: u64) {
        if let Some(entry) = self.entry_mut(cid) {
            entry.col.set_changed_tick(row, tick);
        }
    }

    /// Contiguous read-only slice and aligned `changed_ticks` slice for component `cid`.
    pub fn column_with_ticks<T: 'static>(
        &self,
        cid: ComponentId,
    ) -> Result<(&[T], &[u64]), EcsError> {
        let entry = self.entry(cid).ok_or(EcsError::MissingComponent(cid))?;
        let typed = downcast_typed::<T>(entry.col.as_ref(), cid)?;
        Ok((typed.as_slice(), typed.changed_ticks()))
    }

    /// Reflect the component value at `(cid, row)` into a [`Value`], returning `Ok(None)` if opaque.
    pub(crate) fn row_to_value<'b>(
        &self,
        cid: ComponentId,
        row: usize,
        alloc: Alloc<'b>,
    ) -> Result<Option<Value<Alloc<'b>>>, ReflectError> {
        let entry = self.entry(cid).ok_or(ReflectError::MissingComponent(cid))?;
        entry.col.row_to_value(self.id, row, cid, alloc)
    }

    /// Patch the component value at `(cid, row)` in-place from `patch`.
    pub(crate) fn patch_row_from_value<'b>(
        &mut self,
        cid: ComponentId,
        row: usize,
        patch: &Value<Alloc<'b>>,
        alloc: Alloc<'b>,
    ) -> Result<(), ReflectError> {
        let tid = self.id;
        let entry = self.entry_mut(cid).ok_or(ReflectError::MissingComponent(cid))?;
        entry.col.patch_row_from_value(tid, row, cid, patch, alloc)
    }

    /// Decode a reflected value from `val` and push it into component column `cid`.
    pub(crate) fn push_component_from_value<'b>(
        &mut self,
        cid: ComponentId,
        val: &Value<Alloc<'b>>,
        alloc: Alloc<'b>,
    ) -> Result<(), ReflectError> {
        let entry = self.entry_mut(cid).ok_or(ReflectError::MissingComponent(cid))?;
        entry.col.push_from_value(cid, val, alloc)
    }

    /// A decoded destination-only component may already have been staged at the new row.
    pub(crate) fn reserve_row(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.entities.try_reserve(1)?;
        let row = self.len();
        for entry in self.columns.as_mut_slice() {
            if entry.col.len() == row {
                entry.col.reserve_row()?;
            }
        }
        Ok(())
    }

    /// Swap-remove `row` from `self.entities` and drop every column value at `row`.
    /// Returns `Some(moved_entity)` if a trailing entity was swapped into `row`.
    pub(crate) fn swap_remove_drop_row(&mut self, row: usize) -> Result<Option<Entity>, EcsError> {
        let len = self.entities.len();
        if row >= len {
            return Err(EcsError::RowOutOfBounds { table: self.id, row, len });
        }
        let tid = self.id;
        for entry in self.columns.as_mut_slice() {
            entry.col.swap_remove_drop(tid, row)?;
        }
        let _: Entity = self.entities.remove_swap(row);
        Ok(self.entities.as_slice().get(row).copied())
    }
}

impl<'a, C: crate::guarded::ReleaseIn<'a>> DropWith<C> for Table<'a> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { columns, entities, archetype, add_edges, remove_edges, .. } = self;
        cx.buffer(columns);
        cx.buffer(entities);
        cx.buffer(archetype);
        cx.tree(add_edges);
        cx.tree(remove_edges);
    }
}

/// Move all shared columns of `row` from `src` to `dst`, dropping any columns unique to `src`,
/// and swap-removing the entity from `src` into `dst`.
pub(crate) fn move_row_between_tables<'a>(
    src: &mut Table<'a>,
    src_row: usize,
    dst: &mut Table<'a>,
) -> Result<(usize, Option<Entity>), EcsError>
using alloc: Alloc<'_> {
    let src_len = src.entities.len();
    let entity = *src.entities.as_slice().get(src_row).ok_or(EcsError::RowOutOfBounds {
        table: src.id,
        row: src_row,
        len: src_len,
    })?;
    dst.reserve_row()?;
    let src_tid = src.id;
    let src_cols = src.columns.as_mut_slice();
    let dst_cols = dst.columns.as_mut_slice();
    let mut si = 0usize;
    let mut di = 0usize;
    while let Some(sc) = src_cols.get_mut(si) {
        while let Some(dc) = dst_cols.get(di) {
            if dc.id < sc.id {
                di += 1;
            } else {
                break;
            }
        }
        if let Some(dc) = dst_cols.get_mut(di) {
            if dc.id == sc.id {
                sc.col.move_row_to(src_tid, src_row, sc.id, dc.col.as_mut())?;
                si += 1;
                di += 1;
                continue;
            }
        }
        sc.col.swap_remove_drop(src_tid, src_row)?;
        si += 1;
    }
    let _: Entity = src.entities.remove_swap(src_row);
    let moved_in_src = src.entities.as_slice().get(src_row).copied();
    let dst_row = dst.entities.len();
    dst.entities.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
    Ok((dst_row, moved_in_src))
}

/// Binary search for `cid` inside a sorted [`TableColumn`] slice.
#[inline]
pub(crate) fn column_index_in(cols: &[TableColumn<'_>], cid: ComponentId) -> Option<usize> {
    cols.binary_search_by_key(&cid, |entry| entry.id).ok()
}

/// Split `cols` around a single mutable column at `iw` into `(before, &mut col_w, after)`.
pub(crate) fn split_1mut<'t, 'a>(
    cols: &'t mut [TableColumn<'a>],
    iw: usize,
    cw: ComponentId,
) -> Result<(&'t [TableColumn<'a>], &'t mut TableColumn<'a>, &'t [TableColumn<'a>]), EcsError> {
    let (before, col, after) = split_column(cols, iw, cw)?;
    Ok((before, col, after))
}

#[inline]
fn split_column<'t, 'a>(
    cols: &'t mut [TableColumn<'a>],
    idx: usize,
    cid: ComponentId,
) -> Result<(&'t [TableColumn<'a>], &'t mut TableColumn<'a>, &'t mut [TableColumn<'a>]), EcsError> {
    if idx >= cols.len() {
        return Err(EcsError::MissingComponent(cid));
    }
    let (before, tail) = cols.split_at_mut(idx);
    let (col, after) = tail.split_first_mut().ok_or(EcsError::MissingComponent(cid))?;
    Ok((before, col, after))
}

/// Pick an immutable column at `ir` from the `before`/`after` halves produced by [`split_1mut`].
pub(crate) fn pick_ref_around_1<'t, 'a>(
    before: &'t [TableColumn<'a>],
    iw: usize,
    after: &'t [TableColumn<'a>],
    ir: usize,
    cr: ComponentId,
) -> Result<&'t TableColumn<'a>, EcsError> {
    if ir < iw {
        before.get(ir).ok_or(EcsError::MissingComponent(cr))
    } else if ir > iw {
        let rel = ir.checked_sub(iw.saturating_add(1)).ok_or(EcsError::MissingComponent(cr))?;
        after.get(rel).ok_or(EcsError::MissingComponent(cr))
    } else {
        Err(EcsError::ConflictingAccess { id: Id::Component(cr) })
    }
}

/// Split `cols` around two distinct mutable columns at `i1` and `i2`.
pub(crate) fn split_2mut<'t, 'a>(
    cols: &'t mut [TableColumn<'a>],
    i1: usize,
    c1: ComponentId,
    i2: usize,
    c2: ComponentId,
) -> Result<
    (
        &'t [TableColumn<'a>],
        &'t mut TableColumn<'a>,
        &'t [TableColumn<'a>],
        &'t mut TableColumn<'a>,
        &'t [TableColumn<'a>],
        usize,
        usize,
    ),
    EcsError,
> {
    if i1 == i2 {
        return Err(EcsError::ConflictingAccess { id: Id::Component(c1) });
    }
    let (lo, low_id, hi, high_id) = if i1 < i2 { (i1, c1, i2, c2) } else { (i2, c2, i1, c1) };
    let (seg0, low, rest) = split_column(cols, lo, low_id)?;
    let rel = hi.checked_sub(lo.saturating_add(1))
        .ok_or(EcsError::ConflictingAccess { id: Id::Component(high_id) })?;
    let (seg1, high, seg2) = split_1mut(rest, rel, high_id)?;
    let (first, second) = if i1 < i2 { (low, high) } else { (high, low) };
    Ok((seg0, first, seg1, second, seg2, lo, hi))
}

/// Pick an immutable column at `ir` from the three segments produced by [`split_2mut`].
pub(crate) fn pick_ref_around_2<'t, 'a>(
    seg0: &'t [TableColumn<'a>],
    lo: usize,
    seg1: &'t [TableColumn<'a>],
    hi: usize,
    seg2: &'t [TableColumn<'a>],
    ir: usize,
    cr: ComponentId,
) -> Result<&'t TableColumn<'a>, EcsError> {
    if ir < lo {
        seg0.get(ir).ok_or(EcsError::MissingComponent(cr))
    } else if ir == lo || ir == hi {
        Err(EcsError::ConflictingAccess { id: Id::Component(cr) })
    } else if ir < hi {
        let rel = ir.checked_sub(lo.saturating_add(1)).ok_or(EcsError::MissingComponent(cr))?;
        seg1.get(rel).ok_or(EcsError::MissingComponent(cr))
    } else {
        let rel = ir.checked_sub(hi.saturating_add(1)).ok_or(EcsError::MissingComponent(cr))?;
        seg2.get(rel).ok_or(EcsError::MissingComponent(cr))
    }
}

/// Split `cols` into three distinct mutable columns in `(c0, c1, c2)` order.
pub(crate) fn split_3mut<'t, 'a>(
    cols: &'t mut [TableColumn<'a>],
    i0: usize,
    c0: ComponentId,
    i1: usize,
    c1: ComponentId,
    i2: usize,
    c2: ComponentId,
) -> Result<(&'t mut TableColumn<'a>, &'t mut TableColumn<'a>, &'t mut TableColumn<'a>), EcsError> {
    let mut order = [(i0, 0usize, c0), (i1, 1usize, c1), (i2, 2usize, c2)];
    order.sort_unstable_by_key(|&(idx, _, _)| idx);
    let mut out0: Option<&'t mut TableColumn<'a>> = None;
    let mut out1: Option<&'t mut TableColumn<'a>> = None;
    let mut out2: Option<&'t mut TableColumn<'a>> = None;
    let mut rest = cols;
    let mut base = 0usize;
    for (idx, slot, cid) in order {
        let rel = idx
            .checked_sub(base)
            .ok_or(EcsError::ConflictingAccess { id: Id::Component(cid) })?;
        let (_, col, after) = split_column(rest, rel, cid)?;
        match slot {
            0 => out0 = Some(col),
            1 => out1 = Some(col),
            _ => out2 = Some(col),
        }
        rest = after;
        base = idx.saturating_add(1);
    }
    Ok((
        out0.ok_or(EcsError::MissingComponent(c0))?,
        out1.ok_or(EcsError::MissingComponent(c1))?,
        out2.ok_or(EcsError::MissingComponent(c2))?,
    ))
}
