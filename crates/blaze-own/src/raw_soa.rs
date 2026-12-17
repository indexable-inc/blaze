//! Single-slab SoA storage shared by [`crate::cap::Soa`] and the arena owner [`FrameSoa`].
//! Both use the alignment-sorted column layout in [`crate::soa`].

#[cfg(target_pointer_width = "64")]
use core::mem::size_of;
use core::{
    alloc::{Allocator, Layout},
    any::type_name,
    fmt,
    marker::PhantomData,
    mem::DropGuard,
    ptr::{self, NonNull},
    slice,
};

use crate::{
    brand::{Brand, BrandedAlloc, BrandedBump, DropWith},
    error::{AllocFailure, fail_in},
    soa::{
        CloneColumns, Cols, ColumnAt, Columns, DebugColumns, Iter, col_start_in, dangling_for,
        growth_capacity, layout_for, scratch_layout, shift, starts_in,
    },
    vec::{Refused, out_of_bounds},
    Alloc, Erased, LinearGuard, cap::CompactVec,
};

/// Panic-safe compaction guard for [`RawSoa::retain_with_flags`].
struct CompactRaw<'a, C: Columns> {
    len: &'a mut u32,
    cols: Cols,
    read: u32,
    write: u32,
    total: u32,
    _rows: PhantomData<C>,
}

impl<C: Columns> CompactRaw<'_, C> {
    fn finish(c: CompactRaw<'_, C>) {
        let unseen = c.total - c.read;
        if unseen > 0 && c.read != c.write {
            // SAFETY: rows `read..total` hold values; `write..` below them are empty.
            unsafe { shift::<C>(c.cols, c.read as usize, c.write as usize, unseen as usize) };
        }
        *c.len = c.write + unseen;
    }
}

/// Shared 16-byte single-slab SoA storage (`base`, `len: u32`, `cap: u32`).
/// Owners implement teardown. The ownership marker preserves drop checking of the rows.
///
/// # Invariants
///
/// - When `C::ROW_SIZE == 0`: `cap == u32::MAX`, `base == dangling_for::<C>()`, and nothing is
///   allocated.
/// - When `C::ROW_SIZE != 0 && cap == 0`: `len == 0`, `base == dangling_for::<C>()`, and nothing
///   is allocated.
/// - Otherwise `base` is a live block allocated for `layout_for::<C>(cap as usize)` by the
///   matching branded allocator/arena, column `field` starts at
///   `col_start_in::<C>(base, cap as usize, field)`, `len <= cap`, and rows `0..len` of every
///   column hold initialized values.
pub(crate) struct RawSoa<C: Columns> {
    base: NonNull<u8>,
    pub(crate) len: u32,
    pub(crate) cap: u32,
    _owns: PhantomData<C>,
}

impl<C: Columns> RawSoa<C> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            base: dangling_for::<C>(),
            len: 0,
            cap: if C::ROW_SIZE == 0 { u32::MAX } else { 0 },
            _owns: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.len as usize
    }

    #[inline(always)]
    pub(crate) fn capacity(&self) -> usize {
        self.cap as usize
    }

    #[inline(always)]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub(crate) fn cols(&self) -> Cols {
        starts_in::<C>(self.base, self.cap as usize)
    }

    #[inline(always)]
    fn col_start(&self, field: usize) -> *mut u8 {
        col_start_in::<C>(self.base, self.cap as usize, field)
    }

    #[inline(always)]
    fn raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        (self.base, self.len as usize, self.cap as usize)
    }

    #[inline(always)]
    pub(crate) fn needs_to_grow(&self, additional: usize) -> bool {
        additional > (self.cap - self.len) as usize
    }

    #[inline]
    fn current_layout(&self) -> Option<Layout> {
        if C::ROW_SIZE == 0 || self.cap == 0 {
            return None;
        }
        layout_for::<C>(self.cap as usize)
    }

    pub(crate) fn checked_len(len: usize) -> Result<u32, AllocFailure> {
        u32::try_from(len).map_err(|_| AllocFailure::CapacityOverflow {
            what: type_name::<C>(), len: 0, additional: len,
        })
    }

    fn plan_grow(&self, additional: usize, exact: bool) -> Result<(u32, Layout), AllocFailure> {
        let what = type_name::<C>();
        let len = self.len as usize;
        let overflow = AllocFailure::CapacityOverflow { what, len, additional };
        let needed = len.checked_add(additional).ok_or(overflow)?;
        if needed > u32::MAX as usize {
            return Err(overflow);
        }
        debug_assert!(C::ROW_SIZE != 0 && needed > self.cap as usize);
        let target = if exact {
            needed
        } else {
            growth_capacity::<C>(self.capacity(), needed).min(u32::MAX as usize)
        };
        let layout = layout_for::<C>(target).ok_or(overflow)?;
        let cap_u32 = u32::try_from(target).map_err(|_| overflow)?;
        Ok((cap_u32, layout))
    }

    /// Copies all `self.len` live rows of every column into `new_base` (sized for `new_cap`).
    ///
    /// # Safety
    ///
    /// `new_cap >= self.len()`. For nonzero-sized rows, `new_base` points to an empty,
    /// non-overlapping slab of `layout_for::<C>(new_cap)`. For ZSTs no bytes are copied.
    /// The caller must retire the old rows without dropping them unless all columns
    /// can be trivially cloned.
    #[inline]
    unsafe fn copy_columns_to(&self, new_base: NonNull<u8>, new_cap: usize) {
        let len = self.len as usize;
        if len == 0 {
            return;
        }
        for (field, info) in C::FIELDS.iter().enumerate() {
            if info.size == 0 {
                continue;
            }
            // SAFETY: old column holds `len` values of `info.size` bytes; new slab has room for
            // `new_cap >= len` in a disjoint allocation.
            unsafe {
                ptr::copy_nonoverlapping(
                    self.col_start(field),
                    col_start_in::<C>(new_base, new_cap, field),
                    info.size * len,
                );
            }
        }
    }

    /// # Safety
    /// The old slab (if any) belongs to `alloc`. The replacement must hold the
    /// live rows at capacity `new_cap`, or be dangling when both len and cap are zero.
    unsafe fn install_slab<A: Allocator>(&mut self, alloc: &A, new_base: NonNull<u8>, new_cap: u32) {
        // Publish the live slab first. If deallocation unwinds, the owner must
        // never expose a pointer to the retired rows.
        let old_base = self.base;
        let old_layout = self.current_layout();
        self.base = new_base;
        self.cap = new_cap;
        if let Some(old_layout) = old_layout {
            // SAFETY: caller guarantees `old_base` belongs to `alloc` with this layout.
            unsafe { alloc.deallocate(old_base, old_layout) };
        }
    }

    /// Replaces a heap slab, leaving the old slab untouched on allocation failure.
    ///
    /// # Safety
    /// The old slab (if any) belongs to `alloc`, `new_cap >= self.len`, and `new_layout` is
    /// the nonzero layout for `new_cap` rows of `C`.
    unsafe fn replace_slab<A: Allocator>(
        &mut self,
        alloc: &A,
        new_cap: u32,
        new_layout: Layout,
    ) -> Result<(), AllocFailure> {
        let block = alloc
            .allocate(new_layout)
            .map_err(|_| AllocFailure::Refused { what: type_name::<C>(), layout: new_layout })?;
        let new_base = block.cast::<u8>();
        // SAFETY: `new_base` is a fresh slab for `new_cap >= self.len()`.
        unsafe { self.copy_columns_to(new_base, new_cap as usize) };
        // SAFETY: all rows are in the replacement and the caller supplies the old allocator.
        unsafe { self.install_slab(alloc, new_base, new_cap) };
        Ok(())
    }

    /// Grows the single slab in `alloc` to fit at least `self.len() + additional` rows.
    ///
    /// # Safety
    /// If `self.current_layout()` is `Some(old)`, `self.base` was allocated in `alloc` with `old`.
    #[cold]
    #[inline(never)]
    pub(crate) unsafe fn try_grow_in<A: Allocator>(
        &mut self,
        alloc: &A,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        let (new_cap, new_layout) = self.plan_grow(additional, exact)?;
        // SAFETY: plan_grow sized the slab for all rows. The caller supplies its allocator.
        unsafe { self.replace_slab(alloc, new_cap, new_layout) }
    }

    /// Shrinks the single slab in `alloc` to `max(min_cap, self.len())`.
    ///
    /// # Safety
    /// If `self.current_layout()` is `Some(old)`, `self.base` was allocated in `alloc` with `old`.
    pub(crate) unsafe fn try_shrink_to_in<A: Allocator>(
        &mut self,
        alloc: &A,
        min_cap: usize,
    ) -> Result<(), AllocFailure> {
        let target = min_cap.max(self.len());
        if C::ROW_SIZE == 0 || target >= self.capacity() {
            return Ok(());
        }
        if target == 0 {
            // SAFETY: `self.len() == 0` and caller guarantees the old slab belongs to `alloc`.
            unsafe { self.install_slab(alloc, dangling_for::<C>(), 0) };
            return Ok(());
        }
        // `target < self.capacity()`, so it fits in u32 and in the current slab.
        let target_u32 = Self::checked_len(target)?;
        let new_layout = layout_for::<C>(target).ok_or(AllocFailure::CapacityOverflow {
            what: type_name::<C>(), len: self.len(), additional: target - self.len(),
        })?;
        // SAFETY: target is nonzero and at least len. The caller supplies the slab's allocator.
        unsafe { self.replace_slab(alloc, target_u32, new_layout) }
    }

    /// # Safety
    ///
    /// `self.len < self.cap`, so row `self.len` of every column is in bounds and empty.
    #[inline]
    pub(crate) unsafe fn push_unchecked(&mut self, row: C) {
        let len = self.len as usize;
        debug_assert!(self.len < self.cap);
        // SAFETY: caller guarantees `len < cap`.
        unsafe { row.write(self.cols(), len) };
        self.len += 1;
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<C> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        // SAFETY: row `self.len` held initialized values no longer counted by `self.len`.
        Some(unsafe { C::read(self.cols(), self.len as usize) })
    }

    #[inline]
    pub(crate) fn get(&self, row: usize) -> Option<C::Ref<'_>> {
        if row >= self.len as usize {
            return None;
        }
        // SAFETY: `row < self.len` holds initialized values; `&self` prevents mutation.
        Some(unsafe { C::get(self.cols(), row) })
    }

    #[inline]
    pub(crate) fn get_mut(&mut self, row: usize) -> Option<C::Mut<'_>> {
        if row >= self.len as usize {
            return None;
        }
        // SAFETY: `row < self.len` holds initialized values; `&mut self` ensures exclusive access.
        Some(unsafe { C::get_mut(self.cols(), row) })
    }

    #[track_caller]
    pub(crate) fn replace(&mut self, row: usize, new: C) -> C {
        if row >= self.len as usize {
            out_of_bounds("Soa::replace", row, self.len as usize);
        }
        let cols = self.cols();
        // SAFETY: `row < self.len` holds initialized values; read out then immediately written.
        unsafe {
            let old = C::read(cols, row);
            new.write(cols, row);
            old
        }
    }

    #[track_caller]
    pub(crate) fn set(&mut self, row: usize, new: C) {
        drop(self.replace(row, new));
    }

    #[track_caller]
    pub(crate) fn remove_swap(&mut self, row: usize) -> C {
        let len = self.len as usize;
        if row >= len {
            out_of_bounds("Soa::remove_swap", row, len);
        }
        let last = len - 1;
        let cols = self.cols();
        // SAFETY: `row` and `last` hold values; `row` is read out, `last` moves into `row` if
        // distinct, and `self.len` drops by one.
        unsafe {
            let taken = C::read(cols, row);
            if row != last {
                C::read(cols, last).write(cols, row);
            }
            self.len -= 1;
            taken
        }
    }

    #[track_caller]
    pub(crate) fn remove_shift(&mut self, row: usize) -> C {
        let len = self.len as usize;
        if row >= len {
            out_of_bounds("Soa::remove_shift", row, len);
        }
        let cols = self.cols();
        // SAFETY: `row < len` holds values read out once; rows `row + 1..len` shift down by one.
        unsafe {
            let taken = C::read(cols, row);
            shift::<C>(cols, row + 1, row, len - row - 1);
            self.len -= 1;
            taken
        }
    }

    /// Inserts `new` at `row`, shifting `row..len` up by one.
    ///
    /// # Safety
    ///
    /// `row <= self.len()` and `self.len() < self.capacity()`.
    pub(crate) unsafe fn insert_shift_unchecked(&mut self, row: usize, new: C) {
        let len = self.len as usize;
        debug_assert!(row <= len && len < self.cap as usize);
        let cols = self.cols();
        // SAFETY: `len < cap`: rows `row..len` move to `row + 1..len + 1` in bounds, then `row`
        // is written.
        unsafe {
            shift::<C>(cols, row, row + 1, len - row);
            new.write(cols, row);
        }
        self.len += 1;
    }

    pub(crate) fn truncate(&mut self, new_len: usize) {
        let Ok(shorter) = u32::try_from(new_len) else { return };
        let old = self.len as usize;
        if shorter >= self.len {
            return;
        }
        // Update length first so a panicking drop leaves only the kept prefix counted.
        self.len = shorter;
        // SAFETY: rows `new_len..old` held values no longer counted by `self.len`.
        unsafe { C::drop_rows(self.cols(), new_len, old) };
    }

    #[inline]
    pub(crate) fn column<const I: usize>(&self) -> &[<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        // SAFETY: column `I` holds `len` aligned values of `ColumnAt<I>::T`; `&self` forbids writes.
        unsafe {
            slice::from_raw_parts(
                self.col_start(I).cast::<<C as ColumnAt<I>>::T>(),
                self.len as usize,
            )
        }
    }

    #[inline]
    pub(crate) fn column_mut<const I: usize>(&mut self) -> &mut [<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        // SAFETY: as `column`, with exclusive `&mut self` access.
        unsafe {
            slice::from_raw_parts_mut(
                self.col_start(I).cast::<<C as ColumnAt<I>>::T>(),
                self.len as usize,
            )
        }
    }

    #[inline]
    pub(crate) fn columns(&self) -> C::Slices<'_> {
        // SAFETY: rows `0..len` hold values; `&self` forbids writes.
        unsafe { C::slices(self.cols(), self.len as usize) }
    }

    #[inline]
    pub(crate) fn columns_mut(&mut self) -> C::SlicesMut<'_> {
        // SAFETY: rows `0..len` hold values; every non-ZST column is disjoint in the single slab.
        unsafe { C::slices_mut(self.cols(), self.len as usize) }
    }

    #[inline]
    pub(crate) fn iter(&self) -> Iter<'_, C> {
        Iter { cols: self.cols(), at: 0, end: self.len as usize, _rows: PhantomData }
    }

    fn retain_with_flags(&mut self, kept: &[bool]) {
        let len = self.len as usize;
        debug_assert_eq!(kept.len(), len);
        if kept.iter().all(|&k| k) {
            return;
        }
        let cols = self.cols();
        let total = self.len;
        self.len = 0;
        let compact = CompactRaw::<C> {
            len: &mut self.len,
            cols,
            read: 0,
            write: 0,
            total,
            _rows: PhantomData,
        };
        let mut at = DropGuard::new(compact, CompactRaw::finish);
        for (read, &keep_row) in kept.iter().take(len).enumerate() {
            at.read += 1;
            if !keep_row {
                // SAFETY: row `read` holds initialized values no longer counted, dropped once.
                drop(unsafe { C::read(cols, read) });
                continue;
            }
            let write = at.write as usize;
            if read != write {
                // SAFETY: row `read` holds initialized values; row `write < read` was emptied.
                unsafe { shift::<C>(cols, read, write, 1) };
            }
            at.write += 1;
        }
    }

    /// Clones `src`'s rows into `self`, which must be empty with `capacity >= src.len()`.
    ///
    /// # Safety
    ///
    /// `self.is_empty()` and `self.capacity() >= src.len()`.
    pub(crate) unsafe fn clone_rows_from(&mut self, src: &RawSoa<C>)
    where
        C: CloneColumns,
    {
        let len = src.len as usize;
        if len == 0 {
            return;
        }
        if C::trivial() {
            // SAFETY: the empty destination fits every row, with disjoint storage for
            // non-ZSTs. All fields are TrivialClone, so the original rows stay live.
            unsafe { src.copy_columns_to(self.base, self.capacity()) };
            self.len = src.len;
        } else {
            for row in src.iter() {
                let cloned = C::clone_row(row);
                // SAFETY: `self.len < src.len <= self.cap`.
                unsafe { self.push_unchecked(cloned) };
            }
        }
    }

    /// Drops all live elements and resets `len` to 0 without deallocating the slab.
    ///
    /// # Safety
    ///
    /// Every row in `0..self.len` holds initialized values owned by `self`.
    pub(crate) unsafe fn drop_elements(&mut self) {
        self.truncate(0);
    }

    /// Drops all live rows and deallocates the single slab in `alloc` (panic-safe via `DropGuard`).
    ///
    /// # Safety
    ///
    /// If `self.current_layout()` is `Some(layout)`, `self.base` is a live block allocated by
    /// `alloc` for `layout`, freed at most once.
    pub(crate) unsafe fn free_in<A: Allocator>(mut self, alloc: &A) {
        let base = self.base;
        let len = self.len as usize;
        let cols = self.cols();
        let layout = self.current_layout();
        self.len = 0;
        self.cap = if C::ROW_SIZE == 0 { u32::MAX } else { 0 };
        self.base = dangling_for::<C>();

        let _dealloc = DropGuard::new(layout, |layout| {
            if let Some(layout) = layout {
                // SAFETY: caller guarantees `base` was allocated by `alloc` with `layout`.
                unsafe { alloc.deallocate(base, layout) };
            }
        });

        if len > 0 {
            // SAFETY: rows `0..len` hold initialized values owned by `self`, dropped once.
            unsafe { C::drop_rows(cols, 0, len) };
        }
    }
}

impl<C: Columns> crate::cap::Soa<C> {
    #[inline]
    pub(crate) fn raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        self.raw.raw_parts()
    }

    /// Fills the new range one column at a time. A failed reservation leaves the rows intact.
    pub fn try_resize(&mut self, new_len: usize, row: C) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    where
        C: Copy,
    {
        let cur = self.len();
        if new_len <= cur {
            self.truncate(new_len);
            return Ok(());
        }
        self.try_reserve(new_len - cur)?;
        let count = RawSoa::<C>::checked_len(new_len)?;
        // SAFETY: reserve ensured capacity for new_len rows. Copy columns cannot drop or panic.
        unsafe { C::fill(row, self.raw.cols(), cur, new_len) };
        self.raw.len = count;
        Ok(())
    }

    #[track_caller]
    pub fn resize(&mut self, new_len: usize, row: C)
    using alloc: Alloc<'_>
    where
        C: Copy,
    {
        if let Err(error) = self.try_resize(new_len, row) {
            fail_in(error, &alloc);
        }
    }

    /// Keeps the rows `keep(self, row)` says yes to, in order.
    ///
    /// Evaluates `keep` for every row before mutating (a panic in `keep` leaves `self` unchanged).
    /// Scratch flags are allocated from `alloc` and freed before returning.
    pub fn retain(
        #[blaze::consumes] &mut self,
        mut keep: impl FnMut(&Self, usize) -> bool,
    ) using alloc: Alloc<'_> {
        let len = self.raw.len();
        if len == 0 {
            return;
        }
        let mut kept = LinearGuard::new(CompactVec::with_capacity(len), |v| v.drop_with(alloc));
        for row in 0..len {
            kept.push(keep(self, row));
        }
        self.raw.retain_with_flags(kept.as_slice());
    }

    /// Sorts the rows by `key(self, row)`, stable, permuting every column once through a temporary
    /// scratch buffer allocated from `alloc` and freed before returning.
    pub fn sort_by_key<K: Ord>(
        #[blaze::consumes] &mut self,
        mut key: impl FnMut(&Self, usize) -> K,
    ) using alloc: Alloc<'_> {
        let len = self.raw.len();
        if len < 2 || C::ROW_SIZE == 0 {
            return;
        }
        let raw_alloc = &alloc;
        let mut keyed = LinearGuard::new(CompactVec::with_capacity(len), |v| v.drop_with(alloc));
        for row in 0..len {
            keyed.push((key(self, row), row));
        }
        keyed.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        let mut order = LinearGuard::new(CompactVec::with_capacity(len), |v| v.drop_with(alloc));
        for &(_, row) in keyed.as_slice() {
            order.push(row);
        }
        drop(keyed);
        let layout = scratch_layout::<C>(len);
        let Ok(scratch) = raw_alloc.allocate(layout) else {
            fail_in(AllocFailure::Refused { what: type_name::<C>(), layout }, raw_alloc);
        };
        let scratch = scratch.cast::<u8>();
        let _free = DropGuard::new(scratch, move |scratch| {
            // SAFETY: `scratch` was allocated from `raw_alloc` with `layout`, freed once.
            unsafe { raw_alloc.deallocate(scratch, layout) };
        });
        // SAFETY: `order` is a permutation of `0..len`, rows `0..len` hold initialized values,
        // and `scratch` is sized and aligned for `C::MOST_SIZE * len` bytes.
        unsafe { C::permute(self.raw.cols(), order.as_slice(), scratch.as_ptr()) };
    }

    /// Tears down every live row using `f(row)` in reverse order while keeping the single
    /// slab allocated for reuse (for rows containing nested linear/unmanaged fields).
    ///
    /// Panic-safe: if `f` unwinds on one row, all earlier unconsumed rows are still passed to `f`.
    pub fn clear_with(
        #[blaze::consumes] &mut self,
        f: impl FnMut(C),
    ) {
        let cols = self.raw.cols();
        let len = self.raw.len();
        self.raw.len = 0;
        let mut guard = DropGuard::new((len, f), |(mut remaining, mut f)| {
            while remaining > 0 {
                remaining -= 1;
                // SAFETY: before decrement, `remaining` counted the unread prefix.
                // Its new value indexes the last initialized row of that prefix.
                let row = unsafe { C::read(cols, remaining) };
                f(row);
            }
        });
        while guard.0 > 0 {
            guard.0 -= 1;
            // SAFETY: `guard.0` was decremented from an initialized row index `< len`.
            let row = unsafe { C::read(cols, guard.0) };
            (guard.1)(row);
        }
        DropGuard::dismiss(guard);
    }
}

impl<C: DebugColumns> fmt::Debug for crate::cap::Soa<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        for row in self.iter() {
            C::debug_row(row, &mut list);
        }
        list.finish()
    }
}

/// Branded, single-allocation bump/frame-arena struct-of-arrays vector (**16 bytes**, zero stored
/// allocator).
///
/// Allocates its single alignment-sorted slab from `&Arena<'a>` (`&BrandedBump<'a, A>`), never
/// calling `deallocate`, `grow`, or `shrink` on the arena. Dropping a `FrameSoa` drops live column
/// elements only (completely elided at compile time for `Copy` / non-`Drop` columns).
pub struct FrameSoa<'a, C: Columns> {
    raw: RawSoa<C>,
    _brand: PhantomData<Brand<'a>>,
}

// SAFETY: uniquely owns its initialized rows `C` and holds no allocator reference.
unsafe impl<C: Columns + Send> Send for FrameSoa<'_, C> {}
// SAFETY: `&FrameSoa` exposes only shared column references.
unsafe impl<C: Columns + Sync> Sync for FrameSoa<'_, C> {}

impl<'a, C: Columns> FrameSoa<'a, C> {
    /// Creates an empty table with zero allocations (needs no allocator handle).
    #[inline]
    pub const fn new() -> Self {
        Self { raw: RawSoa::new(), _brand: PhantomData }
    }

    #[inline(always)]
    pub(crate) fn raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        self.raw.raw_parts()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.raw.capacity()
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn pop(&mut self) -> Option<C> {
        self.raw.pop()
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn get(&self, row: usize) -> Option<C::Ref<'_>> {
        self.raw.get(row)
    }

    #[blaze::cost(O(1))]
    #[inline]
    pub fn get_mut(&mut self, row: usize) -> Option<C::Mut<'_>> {
        self.raw.get_mut(row)
    }

    #[track_caller]
    pub fn replace(&mut self, row: usize, new: C) -> C {
        self.raw.replace(row, new)
    }

    #[track_caller]
    pub fn set(&mut self, row: usize, new: C) {
        self.raw.set(row, new);
    }

    #[track_caller]
    pub fn remove_swap(&mut self, row: usize) -> C {
        self.raw.remove_swap(row)
    }

    #[track_caller]
    pub fn remove_shift(&mut self, row: usize) -> C {
        self.raw.remove_shift(row)
    }

    pub fn truncate(&mut self, len: usize) {
        self.raw.truncate(len);
    }

    pub fn clear(&mut self) {
        self.raw.truncate(0);
    }

    #[inline]
    pub fn column<const I: usize>(&self) -> &[<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        self.raw.column::<I>()
    }

    #[inline]
    pub fn column_mut<const I: usize>(
        &mut self,
    ) -> &mut [<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        self.raw.column_mut::<I>()
    }

    #[inline]
    pub fn columns(&self) -> C::Slices<'_> {
        self.raw.columns()
    }

    #[inline]
    pub fn columns_mut(&mut self) -> C::SlicesMut<'_> {
        self.raw.columns_mut()
    }

    #[inline]
    pub fn iter(&self) -> Iter<'_, C> {
        self.raw.iter()
    }
}

impl<C: DebugColumns> fmt::Debug for FrameSoa<'_, C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        for row in self.iter() {
            C::debug_row(row, &mut list);
        }
        list.finish()
    }
}

impl<'a, C: Columns> FrameSoa<'a, C> {
    /// Creates an empty table with room for at least `capacity` rows; panics with
    /// [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'a, A>, capacity: usize) -> Self {
        match Self::try_with_capacity_in(arena, capacity) {
            Ok(soa) => soa,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Creates a table holding `len` copies of `row`, filling one contiguous
    /// column at a time.
    pub fn try_from_elem_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        row: C,
        len: usize,
    ) -> Result<Self, AllocFailure>
    where
        C: Copy,
    {
        let mut soa = Self::try_with_capacity_in(arena, len)?;
        if len != 0 {
            let count = RawSoa::<C>::checked_len(len)?;
            let cols = soa.raw.cols();
            // SAFETY: `try_with_capacity_in(len)` ensured `cap >= len`; rows `0..len` are empty
            // and `C: Copy` has no drop glue and cannot panic.
            unsafe { C::fill(row, cols, 0, len) };
            soa.raw.len = count;
        }
        Ok(soa)
    }

    /// [`Self::try_from_elem_in`], panicking with [`AllocFailure`] on overflow or OOM.
    #[track_caller]
    pub fn from_elem_in<A: Allocator>(arena: &BrandedBump<'a, A>, row: C, len: usize) -> Self
    where
        C: Copy,
    {
        match Self::try_from_elem_in(arena, row, len) {
            Ok(soa) => soa,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Reserves room for at least `additional` more rows (amortized doubling).
    #[inline]
    pub fn try_reserve<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        self.try_grow_cold(arena, additional, false)
    }

    /// [`Self::try_reserve`], panicking with [`AllocFailure`] on overflow or OOM.
    #[inline]
    #[track_caller]
    pub fn reserve<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        additional: usize,
    ) {
        if let Err(failure) = self.try_reserve(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    /// Reserves room for at least `additional` more rows without exponential over-allocation.
    #[inline]
    pub fn try_reserve_exact<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        additional: usize,
    ) -> Result<(), AllocFailure> {
        if !self.raw.needs_to_grow(additional) {
            return Ok(());
        }
        self.try_grow_cold(arena, additional, true)
    }

    /// Appends `row`, returning `Err(Refused { value, why })` if growing fails.
    #[blaze::cost(amortized O(1))]
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        row: C,
    ) -> Result<(), Refused<C>> {
        if self.raw.len == self.raw.cap {
            if let Err(why) = self.try_grow_cold(arena, 1, false) {
                return Err(Refused { value: row, why });
            }
        }
        // SAFETY: `self.raw.len < self.raw.cap`.
        unsafe { self.raw.push_unchecked(row) };
        Ok(())
    }

    /// Appends `row`; panics with [`AllocFailure`] on overflow or OOM.
    #[blaze::cost(amortized O(1))]
    #[inline]
    #[track_caller]
    pub fn push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        row: C,
    ) {
        if self.raw.len == self.raw.cap {
            if let Err(failure) = self.try_grow_cold(arena, 1, false) {
                fail_in(failure, arena.inner());
            }
        }
        // SAFETY: `self.raw.len < self.raw.cap`.
        unsafe { self.raw.push_unchecked(row) };
    }

    /// Inserts `new` at `row`, shifting subsequent rows back by one (`O(len - row)` per column).
    #[track_caller]
    pub fn try_insert_shift<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        row: usize,
        new: C,
    ) -> Result<(), Refused<C>> {
        if row > self.raw.len() {
            out_of_bounds("FrameSoa::insert_shift", row, self.raw.len());
        }
        if self.raw.len == self.raw.cap {
            if let Err(why) = self.try_grow_cold(arena, 1, false) {
                return Err(Refused { value: new, why });
            }
        }
        // SAFETY: `row <= len < cap`.
        unsafe { self.raw.insert_shift_unchecked(row, new) };
        Ok(())
    }

    /// [`Self::try_insert_shift`], panicking with [`AllocFailure`] on overflow or OOM.
    #[track_caller]
    pub fn insert_shift<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        row: usize,
        new: C,
    ) {
        if let Err(refused) = self.try_insert_shift(arena, row, new) {
            fail_in(refused.why, arena.inner());
        }
    }

    /// Resizes `self` to `new_len` rows, filling new rows with `row` or truncating excess rows.
    pub fn try_resize<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        new_len: usize,
        row: C,
    ) -> Result<(), AllocFailure>
    where
        C: Copy,
    {
        let cur = self.raw.len();
        if new_len <= cur {
            self.raw.truncate(new_len);
            return Ok(());
        }
        self.try_reserve(arena, new_len - cur)?;
        let count = RawSoa::<C>::checked_len(new_len)?;
        let cols = self.raw.cols();
        // SAFETY: `try_reserve` ensured `cap >= new_len`; `C: Copy` has no drop glue.
        unsafe { C::fill(row, cols, cur, new_len) };
        self.raw.len = count;
        Ok(())
    }

    /// [`Self::try_resize`], panicking with [`AllocFailure`] on overflow or OOM.
    #[track_caller]
    pub fn resize<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        new_len: usize,
        row: C,
    ) where
        C: Copy,
    {
        if let Err(failure) = self.try_resize(arena, new_len, row) {
            fail_in(failure, arena.inner());
        }
    }
}

impl<'a, C: Columns> FrameSoa<'a, C> {
    /// Creates an empty `FrameSoa` with room for at least `capacity` rows in `arena`.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        capacity: usize,
    ) -> Result<Self, AllocFailure> {
        let mut soa = Self::new();
        soa.try_reserve_exact(arena, capacity)?;
        Ok(soa)
    }

    #[cold]
    #[inline(never)]
    fn try_grow_cold<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        let (new_cap, new_layout) = self.raw.plan_grow(additional, exact)?;
        // Never call `deallocate`, `grow`, or `shrink` on the bump arena; allocate a fresh slab
        // and copy every column to its new alignment-sorted offset.
        let block = arena
            .inner()
            .allocate(new_layout)
            .map_err(|_| AllocFailure::Refused { what: type_name::<C>(), layout: new_layout })?;
        let new_base = block.cast::<u8>();
        // SAFETY: `new_base` is a fresh non-overlapping slab for `new_cap >= self.raw.len()`.
        unsafe { self.raw.copy_columns_to(new_base, new_cap as usize) };
        self.raw.base = new_base;
        self.raw.cap = new_cap;
        Ok(())
    }

    /// Keeps the rows `keep(self, row)` says yes to, in order.
    ///
    /// Evaluates `keep` for every row before mutating (a panic in `keep` leaves `self` unchanged).
    pub fn retain<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        mut keep: impl FnMut(&Self, usize) -> bool,
    ) {
        let len = self.raw.len();
        if len == 0 {
            return;
        }
        let erased = Erased::new(arena.inner());
        with alloc = erased.handle() {
            let mut kept = LinearGuard::new(CompactVec::with_capacity(len), |v| v.drop_in_bump());
            for row in 0..len {
                kept.push(keep(self, row));
            }
            self.raw.retain_with_flags(kept.as_slice());
        }
    }

    /// Sorts the rows by `key(self, row)`, stable, permuting every column once through a temporary
    /// bump-allocated scratch buffer in `arena`.
    pub fn sort_by_key<K: Ord, A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        mut key: impl FnMut(&Self, usize) -> K,
    ) {
        let len = self.raw.len();
        if len < 2 || C::ROW_SIZE == 0 {
            return;
        }
        let erased = Erased::new(arena.inner());
        with alloc = erased.handle() {
            let mut keyed = LinearGuard::new(CompactVec::with_capacity(len), |v| v.drop_in_bump());
            for row in 0..len {
                keyed.push((key(self, row), row));
            }
            keyed.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
            let mut order = LinearGuard::new(CompactVec::with_capacity(len), |v| v.drop_in_bump());
            for &(_, row) in keyed.as_slice() {
                order.push(row);
            }
            drop(keyed);
            let layout = scratch_layout::<C>(len);
            let Ok(scratch) = arena.inner().allocate(layout) else {
                fail_in(AllocFailure::Refused { what: type_name::<C>(), layout }, arena.inner());
            };
            // SAFETY: `order` is a permutation of `0..len`, rows `0..len` hold initialized values,
            // and `scratch` is sized and aligned for `C::MOST_SIZE * len` bytes.
            unsafe { C::permute(self.raw.cols(), order.as_slice(), scratch.cast::<u8>().as_ptr()) };
        }
    }

    /// Explicitly drops all live column elements and resets `len` to `0`, keeping the bump slab.
    ///
    /// Elided at compile time for `Copy` / non-`Drop` columns; also invoked automatically by
    /// `Drop`.
    #[inline]
    pub fn drop_elements(&mut self) {
        // SAFETY: rows `0..self.raw.len` hold initialized values owned by `self`.
        unsafe { self.raw.drop_elements() };
    }
}

impl<C: Columns> Default for FrameSoa<'_, C> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

// SAFETY: `RawSoa::_owns: PhantomData<C>` preserves dropck's transitive ownership
// checks for fields with drop glue. Drop only runs that glue and never inspects
// borrowed data itself. The arena lifetime `'a` must remain live throughout Drop.
unsafe impl<'a, #[may_dangle] C: Columns> Drop for FrameSoa<'a, C> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: rows `0..self.raw.len` hold initialized values in the live arena `'a`.
        unsafe { self.raw.drop_elements() };
    }
}

/// Hidden adapter tying `C: Copy` to `crate::cap::Soa<C>` for `soa! { unmanaged ... }`.
#[doc(hidden)]
pub trait CapCopyRows<'id, C: Columns>: Sized {
    fn from_elem_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, row: C, len: usize) -> Self;
    fn try_from_elem_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        row: C,
        len: usize,
    ) -> Result<Self, AllocFailure>;
    fn resize<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        new_len: usize,
        row: C,
    );
    fn try_resize<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        new_len: usize,
        row: C,
    ) -> Result<(), AllocFailure>;
}

impl<'id, C: Columns + Copy> CapCopyRows<'id, C> for crate::cap::Soa<C> {
    #[track_caller]
    #[inline]
    fn from_elem_in<A: Allocator>(alloc: &BrandedAlloc<'id, A>, row: C, len: usize) -> Self {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { Self::from_elem(row, len) }
    }

    #[inline]
    fn try_from_elem_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        row: C,
        len: usize,
    ) -> Result<Self, AllocFailure> {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { Self::try_from_elem(row, len) }
    }

    #[track_caller]
    #[inline]
    fn resize<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        new_len: usize,
        row: C,
    ) {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { self.resize(new_len, row); }
    }

    #[inline]
    fn try_resize<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        new_len: usize,
        row: C,
    ) -> Result<(), AllocFailure> {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { self.try_resize(new_len, row) }
    }
}

/// Hidden adapter tying `C: Copy` to `FrameSoa<'a, C>` for `soa! { frame ... }`.
#[doc(hidden)]
pub trait FrameCopyRows<'a, C: Columns>: Sized {
    fn from_elem_in<A: Allocator>(arena: &BrandedBump<'a, A>, row: C, len: usize) -> Self;
    fn try_from_elem_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        row: C,
        len: usize,
    ) -> Result<Self, AllocFailure>;
    fn resize<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, new_len: usize, row: C);
    fn try_resize<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        new_len: usize,
        row: C,
    ) -> Result<(), AllocFailure>;
}

impl<'a, C: Columns + Copy> FrameCopyRows<'a, C> for FrameSoa<'a, C> {
    #[track_caller]
    #[inline]
    fn from_elem_in<A: Allocator>(arena: &BrandedBump<'a, A>, row: C, len: usize) -> Self {
        FrameSoa::from_elem_in(arena, row, len)
    }

    #[inline]
    fn try_from_elem_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        row: C,
        len: usize,
    ) -> Result<Self, AllocFailure> {
        FrameSoa::try_from_elem_in(arena, row, len)
    }

    #[track_caller]
    #[inline]
    fn resize<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, new_len: usize, row: C) {
        FrameSoa::resize(self, arena, new_len, row);
    }

    #[inline]
    fn try_resize<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        new_len: usize,
        row: C,
    ) -> Result<(), AllocFailure> {
        FrameSoa::try_resize(self, arena, new_len, row)
    }
}

// Compile-time hardware-floor layout proofs (64-bit targets).
#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<FrameSoa<'_, (u32, u64)>>() == 16);
    assert!(size_of::<Option<FrameSoa<'_, (u32, u64)>>>() == 16);
};
