//! Single-slab storage for [`crate::cap::Soa`] using the alignment-sorted layout in [`crate::soa`](mod@crate::soa).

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
    blaze_int::idx,
    brand::{BrandedAlloc, DropWith},
    error::{AllocFailure, fail_in},
    soa::{
        CloneColumns, Cols, ColumnAt, Columns, DebugColumns, Iter, col_start_in, dangling_for,
        growth_capacity, layout_for, scratch_layout, shift, starts_in,
    },
    vec::out_of_bounds,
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
            // SAFETY: write..read is empty and read..total is live. The destination
            // ends at write + unseen <= total and shift permits overlap.
            unsafe { shift::<C>(c.cols, idx(c.read), idx(c.write), idx(unseen)) };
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
///   allocated. The first `len` rows still own their ZSTs, including any drop glue.
/// - When `C::ROW_SIZE != 0 && cap == 0`: `len == 0`, `base == dangling_for::<C>()`, and nothing
///   is allocated.
/// - Otherwise `base` is a live block allocated for `layout_for::<C>(idx(cap))` by the
///   matching allocator/arena, column `field` starts at
///   `col_start_in::<C>(base, idx(cap), field)`, `len <= cap`, and rows `0..len` of every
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
        idx(self.len)
    }

    #[inline(always)]
    pub(crate) fn capacity(&self) -> usize {
        idx(self.cap)
    }

    #[inline(always)]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub(crate) fn cols(&self) -> Cols {
        starts_in::<C>(self.base, self.capacity())
    }

    #[inline(always)]
    fn col_start(&self, field: usize) -> *mut u8 {
        col_start_in::<C>(self.base, self.capacity(), field)
    }

    #[inline(always)]
    fn raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        (self.base, self.len(), self.capacity())
    }

    #[inline(always)]
    pub(crate) fn needs_to_grow(&self, additional: usize) -> bool {
        additional > idx(self.cap - self.len)
    }

    #[inline]
    fn current_layout(&self) -> Option<Layout> {
        if C::ROW_SIZE == 0 || self.cap == 0 {
            return None;
        }
        layout_for::<C>(self.capacity())
    }

    pub(crate) fn checked_len(len: usize) -> Result<u32, AllocFailure> {
        u32::try_from(len).map_err(|_| AllocFailure::CapacityOverflow {
            what: type_name::<C>(), len: 0, additional: len,
        })
    }

    /// Called only after `needs_to_grow`. For all-ZST rows the request then exceeds
    /// u32::MAX and must return overflow before constructing an allocation layout.
    fn plan_grow(&self, additional: usize, exact: bool) -> Result<(u32, Layout), AllocFailure> {
        let what = type_name::<C>();
        let len = self.len();
        let overflow = AllocFailure::CapacityOverflow { what, len, additional };
        let needed = len.checked_add(additional).ok_or(overflow)?;
        if needed > idx(u32::MAX) {
            return Err(overflow);
        }
        debug_assert!(C::ROW_SIZE != 0 && needed > self.capacity());
        let target = if exact {
            needed
        } else {
            growth_capacity::<C>(self.capacity(), needed).min(idx(u32::MAX))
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
        let len = self.len();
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
        unsafe { self.copy_columns_to(new_base, idx(new_cap)) };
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
        // A satisfied request includes every representable all-ZST length.
        if !self.needs_to_grow(additional) {
            return Ok(());
        }
        let (new_cap, new_layout) = self.plan_grow(additional, exact)?;
        // SAFETY: the request exceeded capacity, so a successful plan has nonzero
        // row size and fits all live rows. The caller supplies the slab's allocator.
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
        let len = self.len();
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
        Some(unsafe { C::read(self.cols(), self.len()) })
    }

    #[inline]
    pub(crate) fn get(&self, row: usize) -> Option<C::Ref<'_>> {
        if row >= self.len() {
            return None;
        }
        // SAFETY: `row < self.len` holds initialized values; `&self` prevents mutation.
        Some(unsafe { C::get(self.cols(), row) })
    }

    #[inline]
    pub(crate) fn get_mut(&mut self, row: usize) -> Option<C::Mut<'_>> {
        if row >= self.len() {
            return None;
        }
        // SAFETY: `row < self.len` holds initialized values; `&mut self` ensures exclusive access.
        Some(unsafe { C::get_mut(self.cols(), row) })
    }

    #[track_caller]
    pub(crate) fn replace(&mut self, row: usize, new: C) -> C {
        if row >= self.len() {
            out_of_bounds("Soa::replace", row, self.len());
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
        let len = self.len();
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
        let len = self.len();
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
        let len = self.len();
        debug_assert!(row <= len && len < self.capacity());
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
        let old = self.len();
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
                self.len(),
            )
        }
    }

    #[inline]
    pub(crate) fn column_mut<const I: usize>(&mut self) -> &mut [<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        // SAFETY: the sealed tuple maps I to this aligned field, with exactly len
        // initialized elements. &mut self excludes all other access to the column.
        unsafe {
            slice::from_raw_parts_mut(
                self.col_start(I).cast::<<C as ColumnAt<I>>::T>(),
                self.len(),
            )
        }
    }

    #[inline]
    pub(crate) fn columns(&self) -> C::Slices<'_> {
        // SAFETY: rows `0..len` hold values; `&self` forbids writes.
        unsafe { C::slices(self.cols(), self.len()) }
    }

    #[inline]
    pub(crate) fn columns_mut(&mut self) -> C::SlicesMut<'_> {
        // SAFETY: &mut self grants exclusive access to initialized rows 0..len.
        // Non-ZST column ranges are disjoint and aligned ZST slices cover no bytes.
        unsafe { C::slices_mut(self.cols(), self.len()) }
    }

    #[inline]
    pub(crate) fn iter(&self) -> Iter<'_, C> {
        Iter { cols: self.cols(), at: 0, end: self.len(), _rows: PhantomData }
    }

    fn retain_with_flags(&mut self, kept: &[bool]) {
        let len = self.len();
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
            let write = idx(at.write);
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
        let len = src.len();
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
        let len = self.len();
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
            // SAFETY: the old count included this last initialized row. Decrementing
            // before the read excludes it from the guard if the callback unwinds.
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
