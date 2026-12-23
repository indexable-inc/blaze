//! Single-slab storage for [`crate::cap::Soa`] using the alignment-sorted layout in [`crate::soa`](mod@crate::soa).

use core::{
    alloc::Allocator,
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
        BIT_PACK_WORD_BITS, CloneColumns, Cols, ColumnAt, Columns, DebugColumns, Field, FieldKind,
        Iter, bit_words_for, checked_row_size, col_offset_wrapping, dangling_slab,
        growth_capacity_fields, scratch_layout, shift, shift_columns, slab_layout, starts_in,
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

/// Allocator-free storage for one column per field, with a u32 row count and capacity.
/// The owner supplies the same declaration-ordered field layouts on every operation,
/// maintains the initialized prefix, and drops its values before freeing the slab.
/// Dense fields describe their type's size and power-of-two alignment, with
/// size a multiple of alignment. Packed columns store one bit per logical row
/// in initialized u64 words, starting at the least significant bit.
/// The slab stores neither layouts nor destructors. Its owner must explicitly
/// retire the rows and release the slab with the original layouts. The typed
/// [`crate::cap::Soa`] owner provides [`DropWith`] for this purpose.
/// Zero-capacity and all-ZST slabs never allocate.
#[must_use]
pub struct SoaSlab {
    base: NonNull<u8>,
    len: u32,
    cap: u32,
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(core::mem::size_of::<SoaSlab>() == 2 * core::mem::size_of::<usize>());
    assert!(core::mem::size_of::<Option<SoaSlab>>() == 2 * core::mem::size_of::<usize>());
};

impl SoaSlab {
    /// All-ZST rows have the full representable capacity from the start.
    pub const fn new(fields: &[Field]) -> Self {
        Self {
            base: dangling_slab(fields),
            len: 0,
            cap: if matches!(checked_row_size(fields), Some(0)) { u32::MAX } else { 0 },
        }
    }

    #[inline(always)]
    pub const fn len(&self) -> usize {
        idx(self.len)
    }

    #[inline(always)]
    pub const fn capacity(&self) -> usize {
        idx(self.cap)
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub const fn base(&self) -> NonNull<u8> {
        self.base
    }

    #[inline(always)]
    pub const fn needs_to_grow(&self, additional: usize) -> bool {
        additional > idx(self.cap - self.len)
    }

    /// # Safety
    /// `len <= capacity()`. Every field of rows `0..len` must be initialized.
    /// The owner is responsible for any values removed from the prefix.
    #[inline]
    pub unsafe fn set_len(&mut self, len: usize) {
        match u32::try_from(len) {
            Ok(count) if count <= self.cap => self.len = count,
            Ok(_) | Err(_) => out_of_bounds("SoaSlab::set_len", len, self.capacity()),
        }
    }

    #[inline]
    fn field_info(fields: &[Field], field: usize, what: &'static str) -> Field {
        let Some(info) = fields.get(field) else {
            out_of_bounds(what, field, fields.len());
        };
        *info
    }

    /// The column start, or an aligned sentinel for an empty allocation or ZST.
    /// Only the original field list and a valid index identify usable storage.
    #[inline]
    pub fn col_ptr(&self, fields: &[Field], field: usize) -> *mut u8 {
        let info = Self::field_info(fields, field, "SoaSlab::col_ptr");
        if self.cap == 0 || info.is_zst() {
            return dangling_slab(fields).as_ptr();
        }
        // Safe even when given unrelated metadata. Dereferencing requires the real layout.
        self.base.as_ptr().wrapping_add(col_offset_wrapping(fields, self.capacity(), field))
    }

    /// # Safety
    /// Supply the original valid fields and a dense column with `T`'s size and alignment,
    /// even for a ZST or empty slice. Its first `len()` values must be initialized
    /// as `T` and shared for the duration of the borrow.
    #[inline]
    pub unsafe fn col_slice<T>(&self, fields: &[Field], field: usize) -> &[T] {
        let info = Self::field_info(fields, field, "SoaSlab::col_slice");
        assert!(
            !info.is_bit_packed(),
            "SoaSlab::col_slice called on bit-packed column; use col_bit_words"
        );
        // SAFETY: the caller establishes type, initialized prefix and shared access.
        unsafe { slice::from_raw_parts(self.col_ptr(fields, field).cast::<T>(), self.len()) }
    }

    /// # Safety
    /// Supply the original valid fields and a dense column with `T`'s size and alignment,
    /// even for a ZST or empty slice. Its first `len()` values must be initialized
    /// as `T` and exclusively borrowed for the duration of the slice.
    #[inline]
    pub unsafe fn col_slice_mut<T>(&mut self, fields: &[Field], field: usize) -> &mut [T] {
        let info = Self::field_info(fields, field, "SoaSlab::col_slice_mut");
        assert!(
            !info.is_bit_packed(),
            "SoaSlab::col_slice_mut called on bit-packed column; use col_bit_words_mut"
        );
        // SAFETY: the caller establishes type, initialized prefix and exclusive access.
        unsafe { slice::from_raw_parts_mut(self.col_ptr(fields, field).cast::<T>(), self.len()) }
    }

    /// Words covering the live rows, including any slack bits in the last word.
    ///
    /// # Safety
    /// Supply the original fields and shared access to all live words.
    #[inline]
    pub unsafe fn col_bit_words(&self, fields: &[Field], field: usize) -> &[u64] {
        let info = Self::field_info(fields, field, "SoaSlab::col_bit_words");
        assert!(
            info.is_bit_packed() && info.is_valid(),
            "SoaSlab::col_bit_words requires a valid bit-packed column"
        );
        if self.is_empty() {
            return &[];
        }
        let ptr = self.col_ptr(fields, field).cast::<u64>();
        // SAFETY: allocation initializes every packed word, and len fits capacity.
        unsafe { slice::from_raw_parts(ptr, bit_words_for(self.len())) }
    }

    /// Mutable words covering the live rows, including any slack bits in the last word.
    ///
    /// # Safety
    /// Supply the original fields and exclusive access to all live words.
    #[inline]
    pub unsafe fn col_bit_words_mut(&mut self, fields: &[Field], field: usize) -> &mut [u64] {
        let info = Self::field_info(fields, field, "SoaSlab::col_bit_words_mut");
        assert!(
            info.is_bit_packed() && info.is_valid(),
            "SoaSlab::col_bit_words_mut requires a valid bit-packed column"
        );
        if self.is_empty() {
            return &mut [];
        }
        let ptr = self.col_ptr(fields, field).cast::<u64>();
        // SAFETY: all words are initialized, in bounds and exclusively borrowed.
        unsafe { slice::from_raw_parts_mut(ptr, bit_words_for(self.len())) }
    }

    /// Moves overlapping ranges in every column without changing the length.
    ///
    /// # Safety
    /// Supply the original fields. Both ranges must fit in capacity, with initialized
    /// source rows and exclusive access. Retire overwritten values and treat source
    /// rows outside the destination as moved out. Restore the prefix before reading it.
    pub unsafe fn shift_all(&mut self, fields: &[Field], src: usize, dst: usize, count: usize) {
        // SAFETY: caller guarantees valid ranges within each column.
        unsafe { shift_columns(fields, |i| self.col_ptr(fields, i), src, dst, count) };
    }

    /// # Safety
    /// Both slabs use `fields`. The destination is empty, disjoint and holds at least
    /// `self.len()` rows. Retire the source unless every field is trivially cloneable.
    unsafe fn copy_columns_to(&self, fields: &[Field], dst: &mut Self) {
        for (field, info) in fields.iter().enumerate() {
            match info.kind {
                FieldKind::Dense => {
                    if info.size != 0 && !self.is_empty() {
                        // SAFETY: both checked layouts fit len rows in disjoint storage.
                        unsafe {
                            ptr::copy_nonoverlapping(
                                self.col_ptr(fields, field),
                                dst.col_ptr(fields, field),
                                info.size * self.len(),
                            );
                        }
                    }
                }
                FieldKind::BitPacked1 => {
                    let live_words = bit_words_for(self.len());
                    let dst_words = dst.col_ptr(fields, field).cast::<u64>();
                    let dst_cap_words = bit_words_for(dst.capacity());
                    // SAFETY: the source words are initialized, the disjoint destination
                    // fits them and the remaining words lie within its checked layout.
                    unsafe {
                        if live_words != 0 {
                            ptr::copy_nonoverlapping(
                                self.col_ptr(fields, field).cast::<u64>(),
                                dst_words,
                                live_words,
                            );
                            let tail = self.len() % BIT_PACK_WORD_BITS;
                            if tail != 0 {
                                let mask = (1u64 << tail) - 1;
                                let last = dst_words.add(live_words - 1);
                                last.write(last.read() & mask);
                            }
                        }
                        if dst_cap_words > live_words {
                            ptr::write_bytes(
                                dst_words.add(live_words),
                                0,
                                dst_cap_words - live_words,
                            );
                        }
                    }
                }
            }
        }
        dst.len = self.len;
    }

    /// # Safety
    /// Supply the original allocator and fields, exclusive access to all initialized
    /// rows and a target at least as large as the length, for a non-ZST row.
    unsafe fn resize_in<A: Allocator>(
        &mut self,
        alloc: &A,
        fields: &[Field],
        target: usize,
        what: &'static str,
        overflow: AllocFailure,
    ) -> Result<(), AllocFailure> {
        let mut next = Self::new(fields);
        if target != 0 {
            let cap = u32::try_from(target).map_err(|_| overflow)?;
            let layout = slab_layout(fields, target).ok_or(overflow)?;
            let block = alloc.allocate(layout).map_err(|_| AllocFailure::Refused { what, layout })?;
            next.base = block.cast::<u8>();
            next.cap = cap;
            // SAFETY: the new allocation is disjoint and holds at least len rows.
            unsafe { self.copy_columns_to(fields, &mut next) };
        }
        // Publish before deallocation in case it unwinds. The old rows have moved.
        let old = core::mem::replace(self, next);
        // SAFETY: caller supplied the original allocator and layout. No live values remain.
        unsafe { old.free_slab_in(alloc, fields) };
        Ok(())
    }

    /// # Safety
    /// Same requirements as `try_grow_in`.
    unsafe fn grow_named<A: Allocator>(
        &mut self,
        alloc: &A,
        fields: &[Field],
        additional: usize,
        exact: bool,
        what: &'static str,
    ) -> Result<(), AllocFailure> {
        if !self.needs_to_grow(additional) {
            return Ok(());
        }
        let len = self.len();
        let overflow = AllocFailure::CapacityOverflow { what, len, additional };
        let needed = len.checked_add(additional).ok_or(overflow)?;
        if needed > idx(u32::MAX) {
            return Err(overflow);
        }
        // All-ZST rows already have u32::MAX capacity.
        let target = if exact {
            needed
        } else {
            growth_capacity_fields(fields, self.capacity(), needed)
                .ok_or(overflow)?
                .min(idx(u32::MAX))
        };
        // SAFETY: target exceeds capacity and the caller supplies the slab's allocator and fields.
        unsafe { self.resize_in(alloc, fields, target, what, overflow) }
    }

    /// Reserves additional rows. Failure leaves the slab unchanged.
    ///
    /// # Safety
    /// Use the original field layouts and allocator. All counted rows must be initialized
    /// and movable, with no outstanding references or other live values in the allocation.
    pub unsafe fn try_grow_in<A: Allocator>(
        &mut self,
        alloc: &A,
        fields: &[Field],
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        // SAFETY: forwarded unchanged from the caller.
        unsafe { self.grow_named(alloc, fields, additional, exact, type_name::<Self>()) }
    }

    /// # Safety
    /// As for `try_grow_in`, with the original allocator supplied by the capability.
    pub unsafe fn try_grow(
        &mut self,
        fields: &[Field],
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        // SAFETY: the caller guarantees that this capability owns the slab.
        unsafe { self.try_grow_in(&alloc, fields, additional, exact) }
    }

    /// # Safety
    /// Same requirements as `try_shrink_to_in`.
    unsafe fn shrink_named<A: Allocator>(
        &mut self,
        alloc: &A,
        fields: &[Field],
        min_cap: usize,
        what: &'static str,
    ) -> Result<(), AllocFailure> {
        let len = self.len();
        let target = min_cap.max(len);
        if target >= self.capacity() || matches!(checked_row_size(fields), Some(0)) {
            return Ok(());
        }
        let overflow = AllocFailure::CapacityOverflow { what, len, additional: target - len };
        // SAFETY: target holds all live rows and the caller supplies matching metadata.
        unsafe { self.resize_in(alloc, fields, target, what, overflow) }
    }

    /// Shrinks to at least `max(min_cap, len())`. Failure leaves the slab unchanged.
    ///
    /// # Safety
    /// Use the original field layouts and allocator. All counted rows must be initialized
    /// and movable, with no outstanding references or other live values in the allocation.
    pub unsafe fn try_shrink_to_in<A: Allocator>(
        &mut self,
        alloc: &A,
        fields: &[Field],
        min_cap: usize,
    ) -> Result<(), AllocFailure> {
        // SAFETY: forwarded unchanged from the caller.
        unsafe { self.shrink_named(alloc, fields, min_cap, type_name::<Self>()) }
    }

    /// # Safety
    /// As for `try_shrink_to_in`, with the original allocator supplied by the capability.
    pub unsafe fn try_shrink_to(
        &mut self,
        fields: &[Field],
        min_cap: usize,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        // SAFETY: the caller guarantees that this capability owns the slab.
        unsafe { self.try_shrink_to_in(&alloc, fields, min_cap) }
    }

    /// Releases only the allocation, without running field destructors.
    ///
    /// # Safety
    /// Use the original allocator and layouts. All values must already have been
    /// dropped or moved out, and no references into the slab may remain.
    pub unsafe fn free_slab_in<A: Allocator>(self, alloc: &A, fields: &[Field]) {
        if let Some(layout) = slab_layout(fields, self.capacity()) {
            // SAFETY: matching metadata reconstructs the exact live allocation.
            unsafe { alloc.deallocate(self.base, layout) };
        }
    }

    /// # Safety
    /// As for `free_slab_in`, with the original allocator supplied by the capability.
    pub unsafe fn free_slab(self, fields: &[Field]) using alloc: Alloc<'_> {
        // SAFETY: caller retired all values and guarantees allocator identity.
        unsafe { self.free_slab_in(&alloc, fields) };
    }
}

/// Typed owner of the initialized prefix. The marker preserves drop checking of the rows.
pub(crate) struct RawSoa<C: Columns> {
    pub(crate) slab: SoaSlab,
    _owns: PhantomData<C>,
}

impl<C: Columns> RawSoa<C> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self { slab: SoaSlab::new(C::FIELDS), _owns: PhantomData }
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.slab.len()
    }

    #[inline(always)]
    pub(crate) fn capacity(&self) -> usize {
        self.slab.capacity()
    }

    #[inline(always)]
    pub(crate) fn is_empty(&self) -> bool {
        self.slab.is_empty()
    }

    #[inline(always)]
    pub(crate) fn cols(&self) -> Cols {
        starts_in::<C>(self.slab.base(), self.capacity())
    }

    #[inline(always)]
    fn raw_parts(&self) -> (NonNull<u8>, usize, usize) {
        (self.slab.base(), self.len(), self.capacity())
    }

    #[inline(always)]
    pub(crate) fn needs_to_grow(&self, additional: usize) -> bool {
        self.slab.needs_to_grow(additional)
    }

    /// # Safety
    /// Any live allocation belongs to `alloc` and has no outstanding borrows.
    #[cold]
    #[inline(never)]
    pub(crate) unsafe fn try_grow_in<A: Allocator>(
        &mut self,
        alloc: &A,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        // SAFETY: C fixes the field layouts and the owner maintains the initialized prefix.
        unsafe { self.slab.grow_named(alloc, C::FIELDS, additional, exact, type_name::<C>()) }
    }

    /// # Safety
    /// Any live allocation belongs to `alloc` and has no outstanding borrows.
    pub(crate) unsafe fn try_shrink_to_in<A: Allocator>(
        &mut self,
        alloc: &A,
        min_cap: usize,
    ) -> Result<(), AllocFailure> {
        // SAFETY: C fixes the field layouts and the owner maintains the initialized prefix.
        unsafe { self.slab.shrink_named(alloc, C::FIELDS, min_cap, type_name::<C>()) }
    }

    /// # Safety
    ///
    /// `self.slab.len < self.slab.cap`, so row `self.slab.len` of every column is in bounds and empty.
    #[inline]
    pub(crate) unsafe fn push_unchecked(&mut self, row: C) {
        let len = self.len();
        debug_assert!(self.slab.len < self.slab.cap);
        // SAFETY: caller guarantees `len < cap`.
        unsafe { row.write(self.cols(), len) };
        self.slab.len += 1;
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<C> {
        if self.slab.len == 0 {
            return None;
        }
        self.slab.len -= 1;
        // SAFETY: row `self.slab.len` held initialized values no longer counted by `self.slab.len`.
        Some(unsafe { C::read(self.cols(), self.len()) })
    }

    #[inline]
    pub(crate) fn get(&self, row: usize) -> Option<C::Ref<'_>> {
        if row >= self.len() {
            return None;
        }
        // SAFETY: `row < self.slab.len` holds initialized values; `&self` prevents mutation.
        Some(unsafe { C::get(self.cols(), row) })
    }

    #[inline]
    pub(crate) fn get_mut(&mut self, row: usize) -> Option<C::Mut<'_>> {
        if row >= self.len() {
            return None;
        }
        // SAFETY: `row < self.slab.len` holds initialized values; `&mut self` ensures exclusive access.
        Some(unsafe { C::get_mut(self.cols(), row) })
    }

    #[track_caller]
    pub(crate) fn replace(&mut self, row: usize, new: C) -> C {
        if row >= self.len() {
            out_of_bounds("Soa::replace", row, self.len());
        }
        let cols = self.cols();
        // SAFETY: `row < self.slab.len` holds initialized values; read out then immediately written.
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
        // distinct, and `self.slab.len` drops by one.
        unsafe {
            let taken = C::read(cols, row);
            if row != last {
                C::read(cols, last).write(cols, row);
            }
            self.slab.len -= 1;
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
            self.slab.len -= 1;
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
        self.slab.len += 1;
    }

    pub(crate) fn truncate(&mut self, new_len: usize) {
        let Ok(shorter) = u32::try_from(new_len) else { return };
        let old = self.len();
        if shorter >= self.slab.len {
            return;
        }
        // Update length first so a panicking drop leaves only the kept prefix counted.
        self.slab.len = shorter;
        // SAFETY: rows `new_len..old` held values no longer counted by `self.slab.len`.
        unsafe { C::drop_rows(self.cols(), new_len, old) };
    }

    #[inline]
    pub(crate) fn column<const I: usize>(&self) -> &[<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        // SAFETY: column `I` holds `len` aligned values of `ColumnAt<I>::T`; `&self` forbids writes.
        unsafe { self.slab.col_slice(C::FIELDS, I) }
    }

    #[inline]
    pub(crate) fn column_mut<const I: usize>(&mut self) -> &mut [<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        // SAFETY: the sealed tuple maps I to this aligned field, with exactly len
        // initialized elements. &mut self excludes all other access to the column.
        unsafe { self.slab.col_slice_mut(C::FIELDS, I) }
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
        let total = self.slab.len;
        self.slab.len = 0;
        let compact = CompactRaw::<C> {
            len: &mut self.slab.len,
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
            unsafe { src.slab.copy_columns_to(C::FIELDS, &mut self.slab) };
        } else {
            for row in src.iter() {
                let cloned = C::clone_row(row);
                // SAFETY: `self.slab.len < src.len <= self.slab.cap`.
                unsafe { self.push_unchecked(cloned) };
            }
        }
    }

    /// Drops all live elements and resets `len` to 0 without deallocating the slab.
    ///
    /// # Safety
    ///
    /// Every row in `0..self.slab.len` holds initialized values owned by `self`.
    pub(crate) unsafe fn drop_elements(&mut self) {
        self.truncate(0);
    }

    /// Drops all live rows and deallocates the single slab in `alloc` (panic-safe via `DropGuard`).
    ///
    /// # Safety
    ///
    /// Any live allocation belongs to `alloc` and has no outstanding borrows.
    pub(crate) unsafe fn free_in<A: Allocator>(self, alloc: &A) {
        let len = self.len();
        let cols = self.cols();
        let _dealloc = DropGuard::new(self.slab, |slab| {
            // SAFETY: the caller supplies the matching allocator. The rows are retired
            // before the guard runs, including when a destructor unwinds.
            unsafe { slab.free_slab_in(alloc, C::FIELDS) };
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
        // SAFETY: reserve ensured capacity for new_len rows. Copy columns cannot drop or panic.
        unsafe {
            C::fill(row, self.raw.cols(), cur, new_len);
            self.raw.slab.set_len(new_len);
        }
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
        self.raw.slab.len = 0;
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

/// Keep the macro's formatting bound generic over the allocator brand. A concrete
/// `Soa<(...)>: Debug` bound would reject the entire expansion for opaque fields.
#[doc(hidden)]
pub trait CapDebugRows<'id> {
    fn fmt_rows(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
}

impl<'id, C: DebugColumns> CapDebugRows<'id> for crate::cap::Soa<C> {
    fn fmt_rows(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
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
