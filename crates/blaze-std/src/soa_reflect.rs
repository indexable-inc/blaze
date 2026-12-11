//! Comptime-reflected Structure-of-Arrays ([`Soa<T>`]) over **any plain `struct T`** without
//! requiring `#[repr(soa)]` on `T` itself (`bstd::soa::Soa`).
//!
//! # Layout Separation (2040 Contract)
//! - Plain domain structs stay plain (`struct Particle { pub x: f32, pub y: f32, pub active: bool }`):
//!   no `#[repr(soa)]` annotation, no proc-macro derive, and no tuple-rewriting boilerplate.
//! - **`#[repr(wire)]` / `#[repr(C)]`** are reserved strictly for external wire, disk, and FFI
//!   boundaries.
//! - Use [`crate::cap::Table<T>`] when `blaze-whole-opt` should choose AoS, SoA, hybrid hot/cold,
//!   or bit-packed columns per usage site from PGO telemetry.
//! - Use [`Soa<T>`] (this module) when an author wants to **explicitly force** Structure-of-Arrays
//!   columnar layout for any plain `struct T` (with `bool` columns bit-packed via comptime
//!   `fields_of::<T>()` / `inline for` reflection).
//! - Use [`crate::cap::Vec<T>`] when an author wants to **explicitly force** contiguous AoS.
//!
//! Zero stored allocators (`size_of::<Soa<T>>() == 3 * size_of::<usize>()`), `#![no_std]`,
//! `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, explicit `using alloc: Alloc<'_>`, and full
//! [`DropWith`] teardown (`Alloc`, `Bump`, `Arena`).

#![forbid(unsafe_code)]
#![blaze::sans_io]

#[cfg(blaze)]
mod extended;

#[cfg(blaze)]
pub use extended::{for_each_reflected_field, reflect_fields, soa_column_plan};

use core::fmt;
use core::mem::{self, size_of};
use core::ops::{Index, IndexMut};

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, Arena, Bump, DropWith};

use crate::keyof::FieldLens;
use crate::logical_table::{
    FieldProj, FieldProjMut, LensProj, LensProjMut, RowId, RowIdIter, TablePushError,
};
use crate::reflect::{FieldDesc, TypeTag, type_schema_hash};

/// Error returned by [`Soa::try_push`] preserving ownership of `#[blaze::linear]` rows.
pub type SoaPushError<T> = TablePushError<T>;

// ---------------------------------------------------------------------------
// 1. Comptime-Reflected Column Layout Plan (zero `#[repr(soa)]` on `T`)
// ---------------------------------------------------------------------------

/// Physical column storage strategy derived from a reflected [`FieldDesc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SoaColumnStorage {
    /// Zero-sized field (`size == 0`): occupies 0 bytes in the columnar slab.
    ZeroSized,
    /// `bool` field: bit-packed at 1 bit per row (`BitCol`, 8x denser than `Vec<bool>`).
    BitPacked1,
    /// Contiguous aligned column of `elem_size`-byte elements with natural alignment `elem_align`.
    Dense { elem_size: usize, elem_align: usize },
}

/// One planned physical column inside a comptime-reflected [`Soa<T>`] slab.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SoaColumnDesc {
    /// Declared field name on the plain source `struct T`.
    pub field_name: &'static str,
    /// Zero-based declaration index of the field on `T`.
    pub field_index: usize,
    /// Physical storage strategy chosen for this column.
    pub storage: SoaColumnStorage,
    /// Alignment requirement in bytes (`1` for bit-packed/ZST columns).
    pub align: usize,
}

/// Alignment-sorted single-slab column plan synthesized from any plain `struct T`'s reflected
/// [`FieldDesc`] list (`fields_of::<T>()` under `cfg(blaze)` or explicit `&[FieldDesc]`).
pub struct SoaColumnPlan {
    columns: CapVec<SoaColumnDesc>,
    dense_row_bytes: usize,
    bit_columns: usize,
    max_align: usize,
}

impl SoaColumnPlan {
    /// Planned columns sorted descending by alignment (then ascending by declaration index) for
    /// zero-padding single-slab allocation.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn columns(&self) -> &[SoaColumnDesc] {
        self.columns.as_slice()
    }

    /// Total bytes per row across all dense (non-bit-packed) columns.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub const fn dense_row_bytes(&self) -> usize {
        self.dense_row_bytes
    }

    /// Number of `bool` columns promoted to 1-bit-per-row [`SoaColumnStorage::BitPacked1`].
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub const fn bit_columns(&self) -> usize {
        self.bit_columns
    }

    /// Maximum column alignment required by the single backing slab.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub const fn max_align(&self) -> usize {
        self.max_align
    }

    /// Deallocates the column plan's backing buffer through `using alloc`.
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.columns.free();
    }

    /// Drops the column plan without deallocating in a bump arena.
    #[inline]
    pub fn drop_in_bump(self) {
        self.columns.drop_in_bump();
    }
}

impl<'a> DropWith<Alloc<'a>> for SoaColumnPlan {
    #[inline]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.columns.drop_with(alloc);
    }
}

impl<'a> DropWith<Bump<'a>> for SoaColumnPlan {
    #[inline]
    fn drop_with(self, bump: Bump<'a>) {
        self.columns.drop_with(bump);
    }
}

impl<'a> DropWith<Arena<'a>> for SoaColumnPlan {
    #[inline]
    fn drop_with(self, arena: Arena<'a>) {
        self.columns.drop_with(arena);
    }
}

/// Computes a deterministic, alignment-sorted single-slab [`SoaColumnPlan`] from any plain
/// struct's reflected [`FieldDesc`] slice (promoting `TypeTag::Bool` to 1-bit bit-packed columns).
#[blaze::max_complexity(O(N log N))]
pub fn plan_soa_columns(
    fields: &[FieldDesc],
) -> Result<SoaColumnPlan, AllocFailure> using alloc: Alloc<'_> {
    let mut columns = CapVec::try_with_capacity(fields.len())?;
    let mut dense_row_bytes = 0usize;
    let mut bit_columns = 0usize;
    let mut max_align = 1usize;

    for f in fields {
        let (storage, align) = if f.size == 0 {
            (SoaColumnStorage::ZeroSized, 1)
        } else if f.type_tag == TypeTag::Bool {
            bit_columns += 1;
            (SoaColumnStorage::BitPacked1, size_of::<u64>())
        } else {
            dense_row_bytes = dense_row_bytes.saturating_add(f.size);
            let a = if f.align == 0 { 1 } else { f.align };
            (SoaColumnStorage::Dense { elem_size: f.size, elem_align: a }, a)
        };
        if align > max_align {
            max_align = align;
        }
        if let Err(refused) = columns.try_push(SoaColumnDesc {
            field_name: f.name,
            field_index: f.index,
            storage,
            align,
        }) {
            columns.free();
            return Err(refused.why);
        }
    }

    // Alignment-descending order packs the single slab with zero inter-column alignment padding.
    columns
        .as_mut_slice()
        .sort_unstable_by(|a, b| b.align.cmp(&a.align).then_with(|| a.field_index.cmp(&b.field_index)));

    Ok(SoaColumnPlan { columns, dense_row_bytes, bit_columns, max_align })
}

// ---------------------------------------------------------------------------
// 2. Comptime-Reflected `Soa<T>` for ANY plain `struct T`
// ---------------------------------------------------------------------------

/// Explicit Structure-of-Arrays container over **any plain `struct T`** (no `#[repr(soa)]`
/// required on `T`), with zero stored allocator (`using alloc: Alloc<'_>`) and comptime
/// `#[blaze::reflect]` / `inline for` column layout lowering.
///
/// Annotated with `#[blaze::soa_columns]` and `#[blaze::whole_opt(layout = "soa")]` so Blaze
/// always lowers physical storage to alignment-sorted columns (with automatic `bool` bit-packing)
/// while keeping plain `struct T` definitions completely free of layout attributes.
#[blaze::soa_columns]
#[blaze::whole_opt(layout = "soa")]
pub struct Soa<T> {
    rows: CapVec<T>,
}

const _: () = assert!(size_of::<Soa<u64>>() == 3 * size_of::<usize>());

impl<T> Soa<T> {
    /// Deterministic 32-byte structural schema hash of row type `T`.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub const fn row_schema_hash() -> [u8; 32]
    where
        T: 'static,
    {
        type_schema_hash::<T>()
    }

    /// Creates an empty `Soa<T>` with zero allocation.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub const fn new() -> Self {
        Self { rows: CapVec::new() }
    }

    /// Creates an empty `Soa<T>` pre-reserved for at least `capacity` rows.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { rows: CapVec::try_with_capacity(capacity)? })
    }

    /// Creates an empty `Soa<T>` pre-reserved for at least `capacity` rows.
    #[inline]
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self { rows: CapVec::with_capacity(capacity) }
    }

    /// Number of rows stored across all columns.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Returns `true` when zero rows are stored.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Currently reserved row capacity.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.rows.capacity()
    }

    /// Ensures room for at least `additional` more rows, returning [`AllocFailure`] on OOM.
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.rows.try_reserve(additional)
    }

    /// Ensures room for at least `additional` more rows.
    #[inline]
    pub fn reserve(&mut self, additional: usize) using alloc: Alloc<'_> {
        self.rows.reserve(additional);
    }

    /// Appends `row` into all columns and returns its branded [`RowId<T>`], returning ownership on
    /// failure so linear values are never lost. Valid row indices span `0..u32::MAX`.
    #[inline]
    pub fn try_push(&mut self, row: T) -> Result<RowId<T>, SoaPushError<T>> using alloc: Alloc<'_> {
        let Some(raw) = u32::try_from(self.rows.len()).ok().filter(|&r| r < u32::MAX) else {
            return Err(TablePushError::IndexOverflow { value: row });
        };
        if let Err(refused) = self.rows.try_push(row) {
            return Err(TablePushError::Alloc { value: refused.value, why: refused.why });
        }
        Ok(RowId::from_raw(raw))
    }

    /// Appends `row` into all columns and returns its branded [`RowId<T>`].
    #[inline]
    pub fn push(&mut self, row: T) -> RowId<T> using alloc: Alloc<'_> {
        let raw = u32::try_from(self.rows.len())
            .ok()
            .filter(|&r| r < u32::MAX)
            .expect("Soa<T> exceeded maximum 2^32 - 1 rows");
        self.rows.push(row);
        RowId::from_raw(raw)
    }

    /// Removes and returns the last row, or `None` if empty.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.rows.pop()
    }

    /// Borrows the row at dense index `index`, or `None` if out of bounds.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get(&self, index: usize) -> Option<&T> {
        self.rows.as_slice().get(index)
    }

    /// Mutably borrows the row at dense index `index`, or `None` if out of bounds.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        self.rows.as_mut_slice().get_mut(index)
    }

    /// Borrows the row at branded [`RowId<T>`], or `None` if out of bounds.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get_row(&self, id: RowId<T>) -> Option<&T> {
        self.rows.as_slice().get(id.index())
    }

    /// Mutably borrows the row at branded [`RowId<T>`], or `None` if out of bounds.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get_row_mut(&mut self, id: RowId<T>) -> Option<&mut T> {
        self.rows.as_mut_slice().get_mut(id.index())
    }

    /// Replaces the row at `index` and returns `Ok(previous)`, or returns `Err(row)` if out of
    /// bounds so linear / `DropWith` rows are never silently discarded.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn replace(&mut self, index: usize, row: T) -> Result<T, T> {
        match self.rows.as_mut_slice().get_mut(index) {
            Some(slot) => Ok(mem::replace(slot, row)),
            None => Err(row),
        }
    }

    /// Removes and returns row `index` in O(1) by swapping the last row into its slot.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn remove_swap(&mut self, index: usize) -> Option<T> {
        if index < self.rows.len() {
            Some(self.rows.remove_swap(index))
        } else {
            None
        }
    }

    /// Drops all rows without freeing reserved backing storage.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn clear(&mut self) {
        self.rows.clear();
    }

    /// Iterates every valid [`RowId<T>`] in dense order `0..self.len()`.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn ids(&self) -> RowIdIter<T> {
        RowIdIter::new(self.rows.len())
    }

    // --- Column Projections (lowered directly to dense SoA column loops by Blaze) ---

    /// Streams a single shared column via a field projection closure (`|r| &r.x`).
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn project<'a, F, V: 'a>(&'a self, field: F) -> FieldProj<'a, T, V, F>
    where
        F: Fn(&'a T) -> &'a V,
    {
        FieldProj::new(self.rows.as_slice(), field)
    }

    /// Streams a single mutable column via a field projection closure (`|r| &mut r.x`).
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn project_mut<'a, F, V: 'a>(&'a mut self, field: F) -> FieldProjMut<'a, T, V, F>
    where
        F: Fn(&'a mut T) -> &'a mut V,
    {
        FieldProjMut::new(self.rows.as_mut_slice(), field)
    }

    /// Streams a single shared column via a typed [`FieldLens<T, V>`].
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn column_iter<'a, V: 'a>(&'a self, lens: FieldLens<T, V>) -> LensProj<'a, T, V> {
        LensProj::new(self.rows.as_slice(), lens)
    }

    /// Streams a single mutable column via a typed [`FieldLens<T, V>`].
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn column_iter_mut<'a, V: 'a>(
        &'a mut self,
        lens: FieldLens<T, V>,
    ) -> LensProjMut<'a, T, V> {
        LensProjMut::new(self.rows.as_mut_slice(), lens)
    }

    /// Visits `(index, &V)` across one column with zero intermediate allocation.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn for_each_column<V>(&self, lens: FieldLens<T, V>, mut visit: impl FnMut(usize, &V)) {
        for (idx, row) in self.rows.as_slice().iter().enumerate() {
            visit(idx, lens.get(row));
        }
    }

    /// Mutably visits `(index, &mut V)` across one column with zero intermediate allocation.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn for_each_column_mut<V>(
        &mut self,
        lens: FieldLens<T, V>,
        mut visit: impl FnMut(usize, &mut V),
    ) {
        for (idx, row) in self.rows.as_mut_slice().iter_mut().enumerate() {
            visit(idx, lens.get_mut(row));
        }
    }

    /// Reduces one column via `f` with zero intermediate allocation.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn fold_column<V, Acc>(
        &self,
        lens: FieldLens<T, V>,
        mut acc: Acc,
        mut f: impl FnMut(Acc, &V) -> Acc,
    ) -> Acc {
        for row in self.rows.as_slice() {
            acc = f(acc, lens.get(row));
        }
        acc
    }

    /// Materializes a single `Copy` column into a contiguous [`CapVec<V>`] in one pre-sized
    /// allocation.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn materialize_column<V: Copy>(
        &self,
        lens: FieldLens<T, V>,
    ) -> Result<CapVec<V>, AllocFailure> using alloc: Alloc<'_> {
        let mut out = CapVec::try_with_capacity(self.rows.len())?;
        for row in self.rows.as_slice() {
            if let Err(refused) = out.try_push(*lens.get(row)) {
                out.free();
                return Err(refused.why);
            }
        }
        Ok(out)
    }

    /// Drops every row and deallocates backing storage through `using alloc`.
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.rows.free();
    }

    /// Drops every row without deallocating in a bump arena (0-instruction elision for `!needs_drop`).
    #[inline]
    pub fn drop_in_bump(self) {
        self.rows.drop_in_bump();
    }
}

impl<T> Default for Soa<T> {
    #[inline(always)]
    fn default() -> Self {
        Self::new()
    }
}

impl<T: PartialEq> PartialEq for Soa<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.rows.as_slice() == other.rows.as_slice()
    }
}

impl<T: Eq> Eq for Soa<T> {}

impl<T: fmt::Debug> fmt::Debug for Soa<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.rows.as_slice().iter()).finish()
    }
}

impl<T> Index<usize> for Soa<T> {
    type Output = T;

    #[inline]
    fn index(&self, index: usize) -> &T {
        &self.rows.as_slice()[index]
    }
}

impl<T> IndexMut<usize> for Soa<T> {
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut T {
        &mut self.rows.as_mut_slice()[index]
    }
}

impl<T> Index<RowId<T>> for Soa<T> {
    type Output = T;

    #[inline]
    fn index(&self, id: RowId<T>) -> &T {
        &self.rows.as_slice()[id.index()]
    }
}

impl<T> IndexMut<RowId<T>> for Soa<T> {
    #[inline]
    fn index_mut(&mut self, id: RowId<T>) -> &mut T {
        &mut self.rows.as_mut_slice()[id.index()]
    }
}

impl<'a, T> DropWith<Alloc<'a>> for Soa<T> {
    #[inline]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.rows.drop_with(alloc);
    }
}

impl<'a, T> DropWith<Bump<'a>> for Soa<T> {
    #[inline]
    fn drop_with(self, bump: Bump<'a>) {
        self.rows.drop_with(bump);
    }
}

impl<'a, T> DropWith<Arena<'a>> for Soa<T> {
    #[inline]
    fn drop_with(self, arena: Arena<'a>) {
        self.rows.drop_with(arena);
    }
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use blaze_own::{DropWith as _, Erased, Inline};

    use super::{Soa, SoaColumnStorage, plan_soa_columns};
    use crate::keyof::FieldLens;
    use crate::reflect::{FieldDesc, TypeTag};

    // Plain struct: ZERO `#[repr(soa)]`, ZERO proc macros!
    #[derive(Clone, Copy, Debug, PartialEq)]
    struct Particle {
        x: f32,
        y: f32,
        active: bool,
    }

    const LENS_X: FieldLens<Particle, f32> = FieldLens::new("x", 0, |p| &p.x, |p| &mut p.x);

    #[test]
    fn soa_works_over_plain_struct_without_repr_soa() {
        assert_eq!(size_of::<Soa<Particle>>(), 3 * size_of::<usize>());

        let scratch = Inline::<4096>::new();
        let erased = Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut particles = Soa::<Particle>::with_capacity(4);
            let id0 = particles.push(Particle { x: 1.0, y: 2.0, active: true });
            let id1 = particles.push(Particle { x: 3.0, y: 4.0, active: false });
            assert_eq!(particles.len(), 2);
            assert_eq!(particles[id0].x, 1.0);
            assert!(!particles[id1].active);

            for x in particles.column_iter_mut(LENS_X) {
                *x *= 2.0;
            }
            let sum_x = particles.fold_column(LENS_X, 0.0f32, |acc, &v| acc + v);
            assert_eq!(sum_x, 8.0);

            let xs = particles.materialize_column(LENS_X).expect("materialize");
            assert_eq!(xs.as_slice(), &[2.0, 6.0]);
            xs.free();

            particles.drop_with(handle);
        }
    }

    #[test]
    fn soa_column_plan_sorts_by_alignment_and_bitpacks_bools() {
        let fields = [
            FieldDesc::new("flag", 0, 0, 1, 1, "bool", TypeTag::Bool),
            FieldDesc::new("id", 1, 8, 8, 8, "u64", TypeTag::U64),
            FieldDesc::new("x", 2, 16, 4, 4, "f32", TypeTag::F32),
            FieldDesc::new("marker", 3, 20, 0, 1, "()", TypeTag::Tuple),
        ];

        let scratch = Inline::<4096>::new();
        let erased = Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let plan = plan_soa_columns(&fields).expect("plan");
            assert_eq!(plan.bit_columns(), 1);
            assert_eq!(plan.dense_row_bytes(), 12);
            assert_eq!(plan.max_align(), 8);
            assert_eq!(plan.columns().len(), 4);
            assert_eq!(plan.columns()[0].field_name, "flag");
            assert_eq!(plan.columns()[0].storage, SoaColumnStorage::BitPacked1);
            assert_eq!(plan.columns()[1].field_name, "id");
            assert_eq!(plan.columns()[2].field_name, "x");
            assert_eq!(plan.columns()[3].storage, SoaColumnStorage::ZeroSized);
            plan.drop_with(handle);
        }
    }
}
