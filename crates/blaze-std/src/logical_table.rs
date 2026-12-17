//! Layout-free logical [`Table<T>`] and branded [`RowId<T>`] (`bstd::cap::Table` / `bstd::table::Table`).
//!
//! # Why `Table<T>` Exists Beside `Vec<T>` and `Soa<T>`
//! Blaze cleanly separates **logical data structure** from **physical memory layout**:
//!
//! | type | layout contract | reach for it when |
//! |---|---|---|
//! | [`Table<T>`] | **layout-free** (`#[blaze::layout_free]`): `blaze-whole-opt` may materialize each site as AoS, SoA, hybrid hot/cold split, or bit-packed columns from PGO telemetry | default for in-memory entity/record collections that index by [`RowId<T>`] and scan rows or projected fields |
//! | [`crate::soa::Soa<T>`] | **forced SoA** (`#[blaze::soa_columns]`): comptime-reflected columnar storage for any plain `struct T` without requiring `#[repr(soa)]` on `T` | explicit SIMD/GPU/cache-line columnar hot loops |
//! | [`crate::cap::Vec<T>`] | **forced AoS**: guaranteed contiguous `&[T]` / `&mut [T]` slice | FFI, wire/disk buffers (`#[repr(wire)]` / `#[repr(C)]`), or APIs requiring `&[T]` |
//!
//! Because [`Table<T>`] intentionally omits a raw `&[T]` slice escape hatch and accesses fields
//! through [`RowId<T>`], [`FieldLens<T, V>`], and closure projections (`project`, `project_mut`,
//! `for_each_field`, `fold_field`), `blaze-whole-opt` has full semantic freedom to choose:
//! - [`TableLayoutChoice::AoS`] when rows are small or accessed whole,
//! - [`TableLayoutChoice::Soa`] when hot loops stream a narrow subset of columns,
//! - [`TableLayoutChoice::HybridHotCold`] when PGO telemetry shows skewed hot vs cold field traffic,
//! - [`TableLayoutChoice::BitPacked`] when fields have narrow bit widths (`bool`, small tags/ranges).
//!
//! Zero stored allocators (`size_of::<Table<T>>() == 3 * size_of::<usize>()`), `#![no_std]`,
//! `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, explicit `using alloc: Alloc<'_>`, and full
//! [`DropWith`] teardown (`Alloc`, `Bump`, `Arena`).

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::mem::{self, size_of};
use core::ops::{Index, IndexMut};

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, Arena, Bump, DropWith};
use blaze_text::{Put, Show, Writes as _};

use crate::keyof::FieldLens;
use crate::reflect::type_schema_hash;

// ---------------------------------------------------------------------------
// 1. Branded 4-byte `RowId<T>`
// ---------------------------------------------------------------------------

/// Branded 4-byte row handle indexing exclusively into a [`Table<T>`].
///
/// Remains `Copy`, `Eq`, `Ord`, `Hash`, and `Debug` regardless of whether `T` implements those
/// traits, and statically prevents indexing a `Table<U>` with a `RowId<T>`.
#[blaze::handle]
#[repr(transparent)]
pub struct RowId<T> {
    raw: u32,
    _row: PhantomData<fn() -> T>,
}

const _: () = assert!(size_of::<RowId<()>>() == 4);
const _: () = assert!(size_of::<RowId<[u64; 8]>>() == 4);

impl<T> RowId<T> {
    /// Constructs a [`RowId<T>`] from its dense zero-based `u32` row index.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self { raw, _row: PhantomData }
    }

    /// Returns the dense zero-based `u32` row index.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.raw
    }

    /// Returns the row index widened to `usize`.
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub fn index(self) -> usize {
        usize::try_from(self.raw).unwrap_or(usize::MAX)
    }
}

impl<T> Clone for RowId<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for RowId<T> {}

impl<T> PartialEq for RowId<T> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.raw == other.raw
    }
}

impl<T> Eq for RowId<T> {}

impl<T> PartialOrd for RowId<T> {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for RowId<T> {
    #[inline(always)]
    fn cmp(&self, other: &Self) -> Ordering {
        self.raw.cmp(&other.raw)
    }
}

impl<T> Hash for RowId<T> {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.raw.hash(state);
    }
}

impl<T> fmt::Debug for RowId<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("RowId").field(&self.raw).finish()
    }
}

impl<T> Show for RowId<T> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("row#").int(self.raw);
    }
}

// ---------------------------------------------------------------------------
// 2. Whole-Program PGO Layout Selection Contract (`blaze-whole-opt`)
// ---------------------------------------------------------------------------

/// Physical memory layout strategy selectable per [`Table<T>`] usage site by `blaze-whole-opt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TableLayoutChoice {
    /// Contiguous Array-of-Structures: optimal when rows are small or accessed as whole values.
    AoS = 0,
    /// Full Structure-of-Arrays: one dense column per field for cache-dense/SIMD column scans.
    Soa = 1,
    /// Hybrid hot/cold split: packs hot fields into a dense AoS/SoA hot slab and isolates cold
    /// fields into a separate cold slab.
    HybridHotCold = 2,
    /// Bit-packed columnar storage: packs `bool` and narrow-width integer/enum fields tightly at
    /// sub-byte granularity.
    BitPacked = 3,
}

/// Per-field PGO telemetry sample consumed by [`choose_layout_from_pgo`] and `blaze-whole-opt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableFieldProfile {
    /// Zero-based declaration index of the field on `T`.
    pub field_index: u16,
    /// Natural byte size of the field (`size_of::<F>()`).
    pub byte_size: u16,
    /// Effective bit width of the field (`1` for `bool`, pattern-type width when refined, else
    /// `byte_size * 8`).
    pub bit_width: u16,
    /// Observed dynamic reads per tick/epoch at this `Table<T>` usage site.
    pub reads_per_tick: u64,
    /// Observed dynamic writes per tick/epoch at this `Table<T>` usage site.
    pub writes_per_tick: u64,
}

impl TableFieldProfile {
    /// Total dynamic field touches (`reads_per_tick + writes_per_tick`, saturating).
    #[blaze::max_complexity(O(1))]
    #[inline(always)]
    #[must_use]
    pub const fn traffic(self) -> u64 {
        self.reads_per_tick.saturating_add(self.writes_per_tick)
    }
}

/// Deterministic sans-IO PGO layout selector mirroring `blaze-whole-opt`'s per-site cost model.
///
/// - Small tables (`row_count < 32` or `<= 1` field) default to [`TableLayoutChoice::AoS`].
/// - Tables whose every field is sub-byte (`bit_width <= 4`) or dense `bool`/tag flags select
///   [`TableLayoutChoice::BitPacked`].
/// - Tables with skewed field traffic where at least one cold field sits below 5% of the hottest
///   field's traffic and a subset of hot fields carries `>= 80%` of total traffic select
///   [`TableLayoutChoice::HybridHotCold`] (when multiple hot fields co-travel) or
///   [`TableLayoutChoice::Soa`] (when a single column dominates).
#[blaze::max_complexity(O(N))]
#[must_use]
pub const fn choose_layout_from_pgo(
    fields: &[TableFieldProfile],
    row_count: usize,
) -> TableLayoutChoice {
    if fields.len() <= 1 || row_count < 32 {
        return TableLayoutChoice::AoS;
    }

    let mut max_traffic = 0u64;
    let mut all_sub_byte = true;
    let mut i = 0usize;
    while i < fields.len() {
        let f = fields[i];
        let t = f.traffic();
        if t > max_traffic {
            max_traffic = t;
        }
        if f.bit_width == 0 || f.bit_width > 4 {
            all_sub_byte = false;
        }
        i += 1;
    }

    if all_sub_byte {
        return TableLayoutChoice::BitPacked;
    }
    if max_traffic == 0 {
        return TableLayoutChoice::AoS;
    }

    let max_t = crate::int::Cast::<u64, u128>::widen(max_traffic);
    let mut hot_count = 0usize;
    let mut cold_count = 0usize;
    let mut hot_traffic = 0u128;
    let mut total_u128 = 0u128;
    let mut j = 0usize;
    while j < fields.len() {
        let t = crate::int::Cast::<u64, u128>::widen(fields[j].traffic());
        total_u128 += t;
        if t > 0 && t * 5 >= max_t {
            hot_count += 1;
            hot_traffic += t;
        } else if t * 20 <= max_t {
            cold_count += 1;
        }
        j += 1;
    }

    let hot_dominates = hot_traffic * 5 >= total_u128 * 4;
    if hot_dominates && cold_count > 0 {
        if hot_count == 1 {
            TableLayoutChoice::Soa
        } else {
            TableLayoutChoice::HybridHotCold
        }
    } else if hot_count < fields.len() {
        TableLayoutChoice::Soa
    } else {
        TableLayoutChoice::AoS
    }
}

// ---------------------------------------------------------------------------
// 3. Push Error (preserves linear `T` on failure)
// ---------------------------------------------------------------------------

/// Fallible push failure for [`Table::try_push`], returning ownership of `value` so `#[blaze::linear]`
/// rows are never silently dropped.
#[derive(Debug, PartialEq, Eq)]
pub enum TablePushError<T> {
    /// Underlying allocator refused growth.
    Alloc { value: T, why: AllocFailure },
    /// Table already holds `u32::MAX` rows and cannot mint another [`RowId<T>`].
    IndexOverflow { value: T },
}

impl<T> TablePushError<T> {
    /// Recovers ownership of the rejected row value.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn into_value(self) -> T {
        match self {
            TablePushError::Alloc { value, .. } | TablePushError::IndexOverflow { value } => value,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Logical `Table<T>` (0 stored allocator, layout-free for `blaze-whole-opt`)
// ---------------------------------------------------------------------------

/// Layout-free logical table of rows `T` with zero stored allocator (`using alloc: Alloc<'_>`),
/// branded [`RowId<T>`] indexing, and uniform row/field-projection accessors.
///
/// Annotated with `#[blaze::layout_free]` and `#[blaze::whole_opt]` so `blaze-whole-opt` is free
/// to materialize each monomorphized site as AoS, SoA, hybrid hot/cold split, or bit-packed
/// columns from PGO telemetry.
#[blaze::layout_free]
#[blaze::whole_opt(layout = "aos|soa|hybrid_hot_cold|bit_packed")]
pub struct Table<T> {
    rows: CapVec<T>,
}

const _: () = assert!(size_of::<Table<u64>>() == 3 * size_of::<usize>());

// Table and Soa carry different layout contracts, but share the same logical
// row storage. Keep their layout annotations and distinct index APIs local.
macro_rules! row_storage {
    ($container:ident) => {
        impl<T> $container<T> {
            /// Deterministic 32-byte structural schema hash of row type `T` for PGO layout keying.
            #[blaze::max_complexity(O(1))]
            #[inline(always)]
            #[must_use]
            pub const fn row_schema_hash() -> [u8; 32]
            where
                T: 'static,
            {
                type_schema_hash::<T>()
            }

            /// Creates an empty container with zero allocation.
            #[blaze::max_complexity(O(1))]
            #[inline(always)]
            #[must_use]
            pub const fn new() -> Self {
                Self { rows: CapVec::new() }
            }

            /// Number of rows currently stored in this container.
            #[blaze::max_complexity(O(1))]
            #[inline(always)]
            #[must_use]
            pub fn len(&self) -> usize {
                self.rows.len()
            }

            /// Returns `true` when this container contains zero rows.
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

            /// Projects a single shared field column across all rows via a closure (`|r| &r.field`).
            ///
            /// `blaze-whole-opt` recognizes field-only projections to promote this column into a dense SoA
            /// or hot slab stream.
            #[blaze::max_complexity(O(1))]
            #[inline]
            pub fn project<'a, F, V: 'a>(&'a self, field: F) -> FieldProj<'a, T, V, F>
            where
                F: Fn(&'a T) -> &'a V,
            {
                FieldProj::new(self.rows.as_slice(), field)
            }

            /// Projects a single mutable field column across all rows via a closure (`|r| &mut r.field`).
            #[blaze::max_complexity(O(1))]
            #[inline]
            pub fn project_mut<'a, F, V: 'a>(&'a mut self, field: F) -> FieldProjMut<'a, T, V, F>
            where
                F: Fn(&'a mut T) -> &'a mut V,
            {
                FieldProjMut::new(self.rows.as_mut_slice(), field)
            }

            /// Drops every row without deallocating backing storage (0-instruction elision for bump arenas
            /// when `!needs_drop::<T>()`).
            #[inline]
            pub fn drop_in_bump(self) {
                self.rows.drop_in_bump();
            }
        }

        impl<T> Default for $container<T> {
            #[inline(always)]
            fn default() -> Self {
                Self::new()
            }
        }

        impl<T: PartialEq> PartialEq for $container<T> {
            #[inline]
            fn eq(&self, other: &Self) -> bool {
                self.rows.as_slice() == other.rows.as_slice()
            }
        }

        impl<T: Eq> Eq for $container<T> {}

        impl<T: fmt::Debug> fmt::Debug for $container<T> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_list().entries(self.rows.as_slice().iter()).finish()
            }
        }

        impl<T> Index<RowId<T>> for $container<T> {
            type Output = T;

            #[inline]
            fn index(&self, id: RowId<T>) -> &T {
                &self.rows.as_slice()[id.index()]
            }
        }

        impl<T> IndexMut<RowId<T>> for $container<T> {
            #[inline]
            fn index_mut(&mut self, id: RowId<T>) -> &mut T {
                &mut self.rows.as_mut_slice()[id.index()]
            }
        }

        impl<'a, T> DropWith<Alloc<'a>> for $container<T> {
            #[inline]
            fn drop_with(self, alloc: Alloc<'a>) {
                self.rows.drop_with(alloc);
            }
        }

        impl<'a, T> DropWith<Bump<'a>> for $container<T> {
            #[inline]
            fn drop_with(self, bump: Bump<'a>) {
                self.rows.drop_with(bump);
            }
        }

        impl<'a, T> DropWith<Arena<'a>> for $container<T> {
            #[inline]
            fn drop_with(self, arena: Arena<'a>) {
                self.rows.drop_with(arena);
            }
        }
    };
}

pub(crate) use row_storage;

row_storage!(Table);

#[inline]
pub(crate) fn try_push_row<T>(
    rows: &mut CapVec<T>,
    row: T,
) -> Result<RowId<T>, TablePushError<T>> using alloc: Alloc<'_> {
    let Some(raw) = u32::try_from(rows.len()).ok().filter(|&r| r < u32::MAX) else {
        return Err(TablePushError::IndexOverflow { value: row });
    };
    if let Err(refused) = rows.try_push(row) {
        return Err(TablePushError::Alloc { value: refused.value, why: refused.why });
    }
    Ok(RowId::from_raw(raw))
}

#[inline]
pub(crate) fn copy_column<T, V: Copy>(
    rows: &[T],
    lens: FieldLens<T, V>,
) -> Result<CapVec<V>, AllocFailure> using alloc: Alloc<'_> {
    let mut out = CapVec::try_with_capacity(rows.len())?;
    for row in rows {
        if let Err(refused) = out.try_push(*lens.get(row)) {
            out.free();
            return Err(refused.why);
        }
    }
    Ok(out)
}

impl<T> Table<T> {
    /// Compile-time witness that `blaze-whole-opt` may choose any physical layout for this table.
    pub const LAYOUT_FREE: bool = true;

    /// Creates an empty table with pre-reserved room for at least `capacity` rows.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        Ok(Self { rows: CapVec::try_with_capacity(capacity)? })
    }

    /// Creates an empty table with pre-reserved room for at least `capacity` rows.
    #[inline]
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'_> {
        Self { rows: CapVec::with_capacity(capacity) }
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

    /// Appends `row` and returns its branded [`RowId<T>`], returning ownership on failure.
    /// Valid row indices span `0..u32::MAX` so [`Table::ids`] covers every pushed row exactly.
    #[inline]
    pub fn try_push(&mut self, row: T) -> Result<RowId<T>, TablePushError<T>> using alloc: Alloc<'_> {
        try_push_row(&mut self.rows, row)
    }

    /// Appends `row` and returns its branded [`RowId<T>`].
    #[inline]
    pub fn push(&mut self, row: T) -> RowId<T> using alloc: Alloc<'_> {
        let raw = u32::try_from(self.rows.len())
            .ok()
            .filter(|&r| r < u32::MAX)
            .expect("Table<T> exceeded maximum 2^32 - 1 rows");
        self.rows.push(row);
        RowId::from_raw(raw)
    }

    /// Borrows the logical row at `id`, or `None` if out of bounds.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get(&self, id: RowId<T>) -> Option<&T> {
        self.rows.as_slice().get(id.index())
    }

    /// Mutably borrows the logical row at `id`, or `None` if out of bounds.
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get_mut(&mut self, id: RowId<T>) -> Option<&mut T> {
        self.rows.as_mut_slice().get_mut(id.index())
    }

    /// Replaces the row at `id` and returns `Ok(previous)`, or returns `Err(row)` if `id` is out
    /// of bounds so linear / `DropWith` values are never silently discarded.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn replace(&mut self, id: RowId<T>, row: T) -> Result<T, T> {
        match self.rows.as_mut_slice().get_mut(id.index()) {
            Some(slot) => Ok(mem::replace(slot, row)),
            None => Err(row),
        }
    }

    /// Removes and returns the last row, or `None` if empty.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.rows.pop()
    }

    /// Removes and returns the row at `id` in O(1) by swapping the last row into its slot, or
    /// `None` if `id` is out of bounds.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn remove_swap(&mut self, id: RowId<T>) -> Option<T> {
        let idx = id.index();
        if idx < self.rows.len() {
            Some(self.rows.remove_swap(idx))
        } else {
            None
        }
    }

    /// Iterates logical shared row references without pinning physical storage to AoS.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn rows(&self) -> TableRows<'_, T> {
        TableRows { iter: self.rows.as_slice().iter() }
    }

    /// Iterates logical mutable row references without pinning physical storage to AoS.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn rows_mut(&mut self) -> TableRowsMut<'_, T> {
        TableRowsMut { iter: self.rows.as_mut_slice().iter_mut() }
    }

    /// Iterates `(RowId<T>, &T)` pairs across all rows.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn entries(&self) -> TableEntries<'_, T> {
        TableEntries { next: 0, iter: self.rows.as_slice().iter() }
    }

    /// Iterates `(RowId<T>, &mut T)` pairs across all rows.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn entries_mut(&mut self) -> TableEntriesMut<'_, T> {
        TableEntriesMut { next: 0, iter: self.rows.as_mut_slice().iter_mut() }
    }

    // --- Uniform Field-Projection API (columnar / hot-cold hook for `blaze-whole-opt`) ---

    /// Reads one projected field of row `id` via [`FieldLens<T, V>`].
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get_field<V>(&self, id: RowId<T>, lens: FieldLens<T, V>) -> Option<&V> {
        self.get(id).map(|row| lens.get(row))
    }

    /// Mutably accesses one projected field of row `id` via [`FieldLens<T, V>`].
    #[blaze::max_complexity(O(1))]
    #[inline]
    #[must_use]
    pub fn get_field_mut<V>(&mut self, id: RowId<T>, lens: FieldLens<T, V>) -> Option<&mut V> {
        self.get_mut(id).map(|row| lens.get_mut(row))
    }

    /// Projects a typed [`FieldLens<T, V>`] across all rows as a shared column iterator.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn project_lens<'a, V: 'a>(&'a self, lens: FieldLens<T, V>) -> LensProj<'a, T, V> {
        LensProj { iter: self.rows.as_slice().iter(), lens }
    }

    /// Projects a typed [`FieldLens<T, V>`] across all rows as a mutable column iterator.
    #[blaze::max_complexity(O(1))]
    #[inline]
    pub fn project_lens_mut<'a, V: 'a>(
        &'a mut self,
        lens: FieldLens<T, V>,
    ) -> LensProjMut<'a, T, V> {
        LensProjMut { iter: self.rows.as_mut_slice().iter_mut(), lens }
    }

    /// Visits `(RowId<T>, &V)` for every row along the single column named by `lens`.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn for_each_field<V>(&self, lens: FieldLens<T, V>, mut visit: impl FnMut(RowId<T>, &V)) {
        let mut idx = 0u32;
        for row in self.rows.as_slice() {
            visit(RowId::from_raw(idx), lens.get(row));
            idx = idx.saturating_add(1);
        }
    }

    /// Mutably visits `(RowId<T>, &mut V)` for every row along the single column named by `lens`.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn for_each_field_mut<V>(
        &mut self,
        lens: FieldLens<T, V>,
        mut visit: impl FnMut(RowId<T>, &mut V),
    ) {
        let mut idx = 0u32;
        for row in self.rows.as_mut_slice() {
            visit(RowId::from_raw(idx), lens.get_mut(row));
            idx = idx.saturating_add(1);
        }
    }

    /// Reduces a single projected column via `f` with zero intermediate allocation.
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn fold_field<V, Acc>(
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

    /// Materializes a single `Copy` field column into a contiguous [`CapVec<V>`] (pre-sized in one
    /// allocation, zero bump doubling).
    #[blaze::max_complexity(O(N))]
    #[inline]
    pub fn materialize_field<V: Copy>(
        &self,
        lens: FieldLens<T, V>,
    ) -> Result<CapVec<V>, AllocFailure> using alloc: Alloc<'_> {
        copy_column(self.rows.as_slice(), lens)
    }

    /// Drops every row and deallocates the table's backing storage through `using alloc`.
    #[inline]
    pub fn free(self) using alloc: Alloc<'_> {
        self.rows.free();
    }
}

// ---------------------------------------------------------------------------
// 5. Iterators & Column Projections
// ---------------------------------------------------------------------------

/// Dense iterator yielding [`RowId<T>`] handles `0..len`.
pub struct RowIdIter<T> {
    next: u32,
    end: u32,
    _row: PhantomData<fn() -> T>,
}

impl<T> RowIdIter<T> {
    #[inline]
    pub(crate) fn new(len: usize) -> Self {
        let end = u32::try_from(len).unwrap_or(u32::MAX);
        Self { next: 0, end, _row: PhantomData }
    }
}

impl<T> Iterator for RowIdIter<T> {
    type Item = RowId<T>;

    #[inline]
    fn next(&mut self) -> Option<RowId<T>> {
        if self.next < self.end {
            let id = RowId::from_raw(self.next);
            self.next += 1;
            Some(id)
        } else {
            None
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = usize::try_from(self.end.saturating_sub(self.next)).unwrap_or(usize::MAX);
        (rem, Some(rem))
    }
}

impl<T> ExactSizeIterator for RowIdIter<T> {}
impl<T> FusedIterator for RowIdIter<T> {}

/// Logical shared-row iterator over [`Table<T>`].
pub struct TableRows<'a, T> {
    iter: core::slice::Iter<'a, T>,
}

/// Logical mutable-row iterator over [`Table<T>`].
pub struct TableRowsMut<'a, T> {
    iter: core::slice::IterMut<'a, T>,
}

/// Logical `(RowId<T>, &T)` iterator over [`Table<T>`].
pub struct TableEntries<'a, T> {
    next: u32,
    iter: core::slice::Iter<'a, T>,
}

/// Logical `(RowId<T>, &mut T)` iterator over [`Table<T>`].
pub struct TableEntriesMut<'a, T> {
    next: u32,
    iter: core::slice::IterMut<'a, T>,
}

/// Closure-driven shared column projection over [`Table<T>`].
pub struct FieldProj<'a, T, V, F> {
    iter: core::slice::Iter<'a, T>,
    field: F,
    _val: PhantomData<fn() -> &'a V>,
}

/// Closure-driven mutable column projection over [`Table<T>`].
pub struct FieldProjMut<'a, T, V, F> {
    iter: core::slice::IterMut<'a, T>,
    field: F,
    _val: PhantomData<fn() -> &'a mut V>,
}

/// Typed [`FieldLens<T, V>`] shared column projection over [`Table<T>`].
pub struct LensProj<'a, T, V> {
    iter: core::slice::Iter<'a, T>,
    lens: FieldLens<T, V>,
}

/// Typed [`FieldLens<T, V>`] mutable column projection over [`Table<T>`].
pub struct LensProjMut<'a, T, V> {
    iter: core::slice::IterMut<'a, T>,
    lens: FieldLens<T, V>,
}

// The shared and exclusive iterators differ only in the reference kind,
// slice iteration method, and lens accessor.
macro_rules! table_iterators {
    (
        $rows:ident, $entries:ident, $field:ident, $lens:ident,
        $iter:ident, $get:ident $(, $m:ident)?
    ) => {
        impl<'a, T> Iterator for $rows<'a, T> {
            type Item = &'a $($m)? T;

            #[inline]
            fn next(&mut self) -> Option<&'a $($m)? T> {
                self.iter.next()
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.iter.size_hint()
            }
        }

        impl<T> ExactSizeIterator for $rows<'_, T> {}
        impl<T> FusedIterator for $rows<'_, T> {}

        impl<'a, T> Iterator for $entries<'a, T> {
            type Item = (RowId<T>, &'a $($m)? T);

            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                let row = self.iter.next()?;
                let id = RowId::from_raw(self.next);
                self.next = self.next.saturating_add(1);
                Some((id, row))
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.iter.size_hint()
            }
        }

        impl<T> ExactSizeIterator for $entries<'_, T> {}
        impl<T> FusedIterator for $entries<'_, T> {}

        impl<'a, T, V, F> $field<'a, T, V, F> {
            #[inline]
            pub(crate) fn new(slice: &'a $($m)? [T], field: F) -> Self {
                Self { iter: slice.$iter(), field, _val: PhantomData }
            }
        }

        impl<'a, T, V: 'a, F> Iterator for $field<'a, T, V, F>
        where
            F: Fn(&'a $($m)? T) -> &'a $($m)? V,
        {
            type Item = &'a $($m)? V;

            #[inline]
            fn next(&mut self) -> Option<&'a $($m)? V> {
                self.iter.next().map(|row| (self.field)(row))
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.iter.size_hint()
            }
        }

        impl<'a, T, V: 'a, F> ExactSizeIterator for $field<'a, T, V, F> where F: Fn(&'a $($m)? T) -> &'a $($m)? V {}
        impl<'a, T, V: 'a, F> FusedIterator for $field<'a, T, V, F> where F: Fn(&'a $($m)? T) -> &'a $($m)? V {}

        impl<'a, T, V> $lens<'a, T, V> {
            #[inline]
            pub(crate) fn new(slice: &'a $($m)? [T], lens: FieldLens<T, V>) -> Self {
                Self { iter: slice.$iter(), lens }
            }
        }

        impl<'a, T, V: 'a> Iterator for $lens<'a, T, V> {
            type Item = &'a $($m)? V;

            #[inline]
            fn next(&mut self) -> Option<&'a $($m)? V> {
                self.iter.next().map(|row| self.lens.$get(row))
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.iter.size_hint()
            }
        }

        impl<'a, T, V: 'a> ExactSizeIterator for $lens<'a, T, V> {}
        impl<'a, T, V: 'a> FusedIterator for $lens<'a, T, V> {}
    };
}

table_iterators!(TableRows, TableEntries, FieldProj, LensProj, iter, get);
table_iterators!(TableRowsMut, TableEntriesMut, FieldProjMut, LensProjMut, iter_mut, get_mut, mut);

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use blaze_own::{DropWith as _, Erased, Inline};

    use super::{
        RowId, Table, TableFieldProfile, TableLayoutChoice, choose_layout_from_pgo,
    };
    use crate::keyof::FieldLens;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Entity {
        hp: i32,
        x: i32,
        y: i32,
        team: u8,
    }

    const LENS_HP: FieldLens<Entity, i32> = FieldLens::new("hp", 0, |e| &e.hp, |e| &mut e.hp);
    const LENS_X: FieldLens<Entity, i32> = FieldLens::new("x", 1, |e| &e.x, |e| &mut e.x);

    #[test]
    fn table_branded_row_ids_and_field_projections_round_trip() {
        assert_eq!(size_of::<RowId<Entity>>(), 4);
        assert_eq!(size_of::<Table<Entity>>(), 3 * size_of::<usize>());
        assert!(Table::<Entity>::LAYOUT_FREE);

        let scratch = Inline::<4096>::new();
        let erased = Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut tbl = Table::<Entity>::with_capacity(4);
            let a = tbl.push(Entity { hp: 100, x: 1, y: 2, team: 0 });
            let b = tbl.push(Entity { hp: 80, x: 5, y: 6, team: 1 });
            assert_eq!(tbl.len(), 2);
            assert_eq!(tbl[a].hp, 100);
            assert_eq!(tbl.get_field(b, LENS_X), Some(&5));

            for hp in tbl.project_lens_mut(LENS_HP) {
                *hp += 10;
            }
            let total_hp = tbl.fold_field(LENS_HP, 0i32, |acc, &v| acc + v);
            assert_eq!(total_hp, 200);
            let proj_sum: i32 = tbl.project(|e| &e.hp).copied().sum();
            assert_eq!(proj_sum, 200);

            let xs = tbl.materialize_field(LENS_X).expect("materialize");
            assert_eq!(xs.as_slice(), &[1, 5]);
            xs.free();

            let removed = tbl.remove_swap(a).expect("swap remove");
            assert_eq!(removed.hp, 110);
            assert_eq!(tbl.len(), 1);
            assert_eq!(tbl[a].x, 5);
            tbl.drop_with(handle);
        }
    }

    #[test]
    fn pgo_layout_selector_picks_aos_soa_hybrid_and_bitpacked() {
        let small = [
            TableFieldProfile { field_index: 0, byte_size: 4, bit_width: 32, reads_per_tick: 10, writes_per_tick: 0 },
            TableFieldProfile { field_index: 1, byte_size: 4, bit_width: 32, reads_per_tick: 10, writes_per_tick: 0 },
        ];
        assert_eq!(choose_layout_from_pgo(&small, 8), TableLayoutChoice::AoS);

        let flags = [
            TableFieldProfile { field_index: 0, byte_size: 1, bit_width: 1, reads_per_tick: 500, writes_per_tick: 50 },
            TableFieldProfile { field_index: 1, byte_size: 1, bit_width: 2, reads_per_tick: 500, writes_per_tick: 50 },
        ];
        assert_eq!(choose_layout_from_pgo(&flags, 256), TableLayoutChoice::BitPacked);

        let one_hot_col = [
            TableFieldProfile { field_index: 0, byte_size: 4, bit_width: 32, reads_per_tick: 10_000, writes_per_tick: 0 },
            TableFieldProfile { field_index: 1, byte_size: 64, bit_width: 512, reads_per_tick: 5, writes_per_tick: 0 },
        ];
        assert_eq!(choose_layout_from_pgo(&one_hot_col, 1024), TableLayoutChoice::Soa);

        let hot_pair_with_cold = [
            TableFieldProfile { field_index: 0, byte_size: 4, bit_width: 32, reads_per_tick: 5_000, writes_per_tick: 500 },
            TableFieldProfile { field_index: 1, byte_size: 4, bit_width: 32, reads_per_tick: 5_000, writes_per_tick: 500 },
            TableFieldProfile { field_index: 2, byte_size: 128, bit_width: 1024, reads_per_tick: 1, writes_per_tick: 0 },
        ];
        assert_eq!(choose_layout_from_pgo(&hot_pair_with_cold, 1024), TableLayoutChoice::HybridHotCold);
    }
}
