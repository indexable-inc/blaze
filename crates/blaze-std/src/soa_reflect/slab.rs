//! The slab counts logical rows. Each dense column has one slot per row,
//! and each packed column has one initialized word per group of up to 64 rows.
//! Only the live prefix owns values, including zero-sized fields.

use core::mem::{DropGuard, ManuallyDrop, MaybeUninit, needs_drop};
use core::{ptr, slice};

use blaze_int::idx;

use super::{
    Alloc, AllocFailure, Arena, Bump, DropWith, PhantomData, RowId, RowIdIter, SOA_BIT_BLOCK,
    Soa, SoaBitCol, SoaBitColMut, SoaBitField, SoaColumnStorage, SoaField, SoaPushError,
    SoaSchema, SoaSlab, read_bit, type_schema_hash, write_bit,
};

/// A struct whose fields may move independently into columns.
///
/// # Safety
/// List every initialized field of Self exactly once in LAYOUT, in
/// declaration order, with its real name, offset_of!, size_of, align_of,
/// and TypeId::of for its exact static type. Use TypeTag::Bool for every
/// bool and only bool. These facts must hold across subtype coercions.
///
/// Exposing every field publicly, moving it separately, replacing it
/// with any value of its type and reconstructing and dropping the row
/// from those fields alone must be sound. This excludes hidden cross-field
/// invariants, unions and unlisted discriminants. If Self is Send or Sync,
/// its fields must independently permit the corresponding access.
// SAFETY: implementors supply the type and ownership facts unavailable to SoaLayout.
pub unsafe trait SoaRow: Sized + 'static {
    const LAYOUT: SoaSchema;
}

// SAFETY: sole ownership of the live fields moves with T. No allocator
// handle moves. As for blaze_own::cap, the slab must stay live and growth
// and release must use its original allocator on a permitted thread.
unsafe impl<T: SoaRow + Send> Send for Soa<T> {}
// SAFETY: shared access exposes only shared fields of Sync rows, shared
// u64 words or copies. Mutation and relocation require exclusive access.
unsafe impl<T: SoaRow + Sync> Sync for Soa<T> {}

impl<T: SoaRow> Default for Soa<T> {
    fn default() -> Self { Self::new() }
}

impl<T: SoaRow> Soa<T> {
    pub const fn new() -> Self {
        Self { slab: SoaSlab::new(T::LAYOUT.slab_fields()), _row: PhantomData }
    }

    pub const fn row_schema_hash() -> [u8; 32] { type_schema_hash::<T>() }

    pub const fn len(&self) -> usize { self.slab.len() }

    pub const fn is_empty(&self) -> bool { self.slab.is_empty() }

    pub const fn capacity(&self) -> usize { self.slab.capacity() }

    /// Actual allocation size including unused capacity and partial bit words.
    pub fn slab_bytes(&self) -> usize {
        // Every allocated slab has a checked layout. Empty and all-ZST
        // allocations have no layout and occupy zero bytes.
        blaze_own::soa::slab_layout(T::LAYOUT.slab_fields(), self.capacity())
            .map_or(0, |layout| layout.size())
    }

    pub fn ids(&self) -> RowIdIter<T> { RowIdIter::new(self.len()) }

    pub fn try_with_capacity(capacity: usize) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut rows = Self::new();
        if let Err(err) = rows.grow(capacity, true) {
            rows.free();
            return Err(err);
        }
        Ok(rows)
    }

    /// Use the same live allocator for every growth and release.
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        self.grow(additional, false)
    }

    fn grow(&mut self, additional: usize, exact: bool) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        // SAFETY: alloc owns the slab, the schema is unchanged and exclusive
        // access permits moving every live row.
        unsafe { self.slab.try_grow(T::LAYOUT.slab_fields(), additional, exact) }
    }

    pub fn try_push(&mut self, row: T) -> Result<RowId<T>, SoaPushError<T>> using alloc: Alloc<'_> {
        let len = self.slab.len();
        let Ok(raw_id) = u32::try_from(len) else {
            return Err(SoaPushError::IndexOverflow { value: row });
        };
        let Some(next) = raw_id.checked_add(1) else {
            return Err(SoaPushError::IndexOverflow { value: row });
        };
        if self.slab.needs_to_grow(1) {
            if let Err(why) = self.try_reserve(1) {
                return Err(SoaPushError::Alloc { value: row, why });
            }
        }
        if T::LAYOUT.has_bit_columns() && len % SOA_BIT_BLOCK == 0 {
            let block = len / SOA_BIT_BLOCK;
            for f in T::LAYOUT.fields() {
                if f.storage() == SoaColumnStorage::BitPacked1 {
                    // SAFETY: no live bits share this reserved word. Clear
                    // retired bits before reusing a previously occupied word.
                    unsafe { self.column(f.index).cast::<u64>().add(block).write(0) };
                }
            }
        }
        // SAFETY: the new slot is vacant and all covering words initialized.
        // Publish the longer prefix only after every field has moved.
        unsafe {
            self.scatter(len, row);
            self.slab.set_len(idx(next));
        }
        Ok(RowId::from_raw(raw_id))
    }

    fn column(&self, index: usize) -> *mut u8 {
        self.slab.col_ptr(T::LAYOUT.slab_fields(), index)
    }

    // SAFETY: index must be a vacant exclusive slot in capacity, with
    // every bit word initialized before the read-modify-write.
    unsafe fn scatter(&mut self, index: usize, row: T) {
        let mut value = ManuallyDrop::new(row);
        let src = ptr::from_mut(&mut value).cast::<u8>();
        for f in T::LAYOUT.fields() {
            let col = self.column(f.index);
            // SAFETY: SoaRow proves exact, disjoint source fields. The
            // reserved slot is separate from value and each size product
            // fits its column. ManuallyDrop transfers ownership even for ZSTs.
            unsafe {
                let field = src.add(f.src_offset);
                match f.storage() {
                    SoaColumnStorage::ZeroSized => {}
                    SoaColumnStorage::BitPacked1 => {
                        let word = &mut *col.cast::<u64>().add(index / SOA_BIT_BLOCK);
                        write_bit(word, index, field.cast::<bool>().read());
                    }
                    SoaColumnStorage::Dense { elem_size, .. } => {
                        ptr::copy_nonoverlapping(field, col.add(index * elem_size), elem_size);
                    }
                }
            }
        }
    }

    // SAFETY: index must hold an initialized row (possibly just retired).
    // Unless T is Copy, the caller must treat its slots as moved out.
    unsafe fn gather(&self, index: usize) -> T {
        let mut row = MaybeUninit::<T>::uninit();
        let dst = row.as_mut_ptr().cast::<u8>();
        for f in T::LAYOUT.fields() {
            let col = self.column(f.index);
            // SAFETY: the initialized row lies within each column. SoaRow
            // proves that each destination is in bounds, disjoint and has
            // the type stored here. Byte copies preserve padding.
            unsafe {
                let field = dst.add(f.src_offset);
                match f.storage() {
                    SoaColumnStorage::ZeroSized => {}
                    SoaColumnStorage::BitPacked1 => {
                        let word = col.cast::<u64>().add(index / SOA_BIT_BLOCK).read();
                        field.cast::<bool>().write(read_bit(word, index));
                    }
                    SoaColumnStorage::Dense { elem_size, .. } => {
                        ptr::copy_nonoverlapping(col.add(index * elem_size), field, elem_size);
                    }
                }
            }
        }
        // SAFETY: every field is present once. Live ZSTs need no writes
        // and SoaRow guarantees the fields alone form a valid T.
        unsafe { row.assume_init() }
    }

    pub fn get_copy(&self, index: usize) -> Option<T>
    where
        T: Copy,
    {
        if index >= self.len() { return None; }
        // SAFETY: the slot is live and Copy permits retaining its contents.
        Some(unsafe { self.gather(index) })
    }

    pub fn get_row_copy(&self, id: RowId<T>) -> Option<T>
    where
        T: Copy,
    {
        self.get_copy(id.index())
    }

    pub fn replace(&mut self, index: usize, row: T) -> Result<T, T> {
        if index >= self.len() { return Err(row); }
        // SAFETY: move the live row out, then immediately refill the same
        // exclusive slot. Neither operation calls user code or allocates.
        unsafe {
            let old = self.gather(index);
            self.scatter(index, row);
            Ok(old)
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        let last = self.len().checked_sub(1)?;
        // SAFETY: last is strictly shorter and the retired slot is still
        // initialized and exclusively ours until moved into the result.
        unsafe {
            self.slab.set_len(last);
            Some(self.gather(last))
        }
    }

    pub fn remove_swap(&mut self, index: usize) -> Option<T> {
        if index >= self.len() { return None; }
        let tail = self.pop()?;
        if index == self.len() {
            Some(tail)
        } else {
            // SAFETY: index precedes the retired tail, so it remains live.
            // The tail is moved into the newly vacant slot.
            unsafe {
                let old = self.gather(index);
                self.scatter(index, tail);
                Some(old)
            }
        }
    }

    pub fn remove_swap_row(&mut self, id: RowId<T>) -> Option<T> {
        self.remove_swap(id.index())
    }

    pub fn truncate(&mut self, new_len: usize) {
        let end = self.len();
        if new_len >= end { return; }
        // SAFETY: the suffix needs no drop glue or is drained below, even
        // during unwinding. No other operation can access the slab first.
        unsafe { self.slab.set_len(new_len) };
        if !needs_drop::<T>() { return; }

        // Advance before each destructor so the guard resumes at the next
        // live row if a destructor unwinds.
        let mut cursor = DropGuard::new(end, |remaining| {
            for index in (new_len..remaining).rev() {
                // SAFETY: the guard owns exactly the untouched retired rows.
                drop(unsafe { self.gather(index) });
            }
        });
        while *cursor > new_len {
            *cursor -= 1;
            // SAFETY: this row was just removed from the guard's range.
            drop(unsafe { self.gather(*cursor) });
        }
    }

    pub fn clear(&mut self) { self.truncate(0); }

    #[blaze::consumes]
    fn free_empty_slab(self, alloc: &Alloc<'_>) {
        let Self { slab, .. } = self;
        // SAFETY: all live rows have already been dropped and alloc owns this slab layout.
        unsafe { slab.free_slab_in(alloc, T::LAYOUT.slab_fields()) };
    }

    /// Return storage to the original allocator even on destructor unwind.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let mut rows = blaze_own::LinearGuard::new(self, |owner| owner.free_empty_slab(&alloc));
        rows.clear();
    }

    /// Drop the rows and let the enclosing region reclaim the slab.
    #[blaze::consumes]
    pub fn drop_in_bump(mut self) {
        self.clear();
        let Self { slab, _row } = self;
        drop(slab);
    }

    pub fn col_slice<V: 'static>(&self, field: SoaField<T, V>) -> &[V] {
        // SAFETY: the witness proves V, alignment and dense or ZST storage.
        // The slab's live prefix contains exactly len initialized values.
        unsafe { self.slab.col_slice::<V>(T::LAYOUT.slab_fields(), field.index) }
    }

    pub fn col_slice_mut<V: 'static>(&mut self, field: SoaField<T, V>) -> &mut [V] {
        // SAFETY: as for col_slice, the witness proves the live prefix of
        // exactly V. Exclusive ownership prevents any concurrent borrow.
        unsafe { self.slab.col_slice_mut::<V>(T::LAYOUT.slab_fields(), field.index) }
    }

    pub fn disjoint_col_slices_mut<V1: 'static, V2: 'static>(
        &mut self,
        first: SoaField<T, V1>,
        second: SoaField<T, V2>,
    ) -> Option<(&mut [V1], &mut [V2])> {
        if first.index == second.index { return None; }
        let a = self.column(first.index).cast::<V1>();
        let b = self.column(second.index).cast::<V2>();
        let len = self.len();
        // SAFETY: each witness establishes its aligned, initialized prefix.
        // Distinct columns have disjoint byte ranges, including zero-byte
        // ranges, and the exclusive borrow covers both returned slices.
        unsafe { Some((slice::from_raw_parts_mut(a, len), slice::from_raw_parts_mut(b, len))) }
    }

    pub fn bit_col(&self, field: SoaBitField<T>) -> SoaBitCol<'_> {
        // SAFETY: the witness identifies a packed column and every word
        // covering a live row is initialized and shared for this borrow.
        let words = unsafe { self.slab.col_bit_words(T::LAYOUT.slab_fields(), field.index) };
        SoaBitCol { words, len: self.len() }
    }

    /// Fold the selected field in row order where the packed flag is true.
    /// Borrows values directly, skipping empty words without gathering rows.
    pub fn fold_where<'a, V: 'static, A>(
        &'a self,
        flag: SoaBitField<T>,
        field: SoaField<T, V>,
        mut acc: A,
        mut fold: impl FnMut(A, &'a V) -> A,
    ) -> A {
        let values = self.col_slice(field);
        for (block, &word) in values.chunks(SOA_BIT_BLOCK).zip(self.bit_col(flag).words()) {
            if word == u64::MAX {
                acc = block.iter().fold(acc, &mut fold);
                continue;
            }
            let mut bits = word;
            // Zero yields index 64. A shorter final block also excludes stale tail bits.
            while let Some(value) = block.get(idx(bits.trailing_zeros())) {
                acc = fold(acc, value);
                bits &= bits - 1;
            }
        }
        acc
    }

    pub fn bit_col_mut(&mut self, field: SoaBitField<T>) -> SoaBitColMut<'_> {
        let len = self.len();
        // SAFETY: the witness proves packed storage, initialized for all
        // live rows. The slab is exclusively borrowed for this view.
        let words = unsafe { self.slab.col_bit_words_mut(T::LAYOUT.slab_fields(), field.index) };
        SoaBitColMut { words, len }
    }

    pub fn try_col_slice<V: 'static>(&self, name: &str) -> Option<&[V]> {
        Some(self.col_slice(SoaField::by_name(name)?))
    }

    pub fn try_col_slice_mut<V: 'static>(&mut self, name: &str) -> Option<&mut [V]> {
        Some(self.col_slice_mut(SoaField::by_name(name)?))
    }

    pub fn try_bit_col(&self, name: &str) -> Option<SoaBitCol<'_>> {
        Some(self.bit_col(SoaBitField::by_name(name)?))
    }

    pub fn try_bit_col_mut(&mut self, name: &str) -> Option<SoaBitColMut<'_>> {
        Some(self.bit_col_mut(SoaBitField::by_name(name)?))
    }
}

impl<'a, T: SoaRow> DropWith<Alloc<'a>> for Soa<T> {
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl<'a, T: SoaRow> DropWith<Bump<'a>> for Soa<T> {
    #[blaze::consumes]
    fn drop_with(self, _cx: Bump<'a>) { self.drop_in_bump(); }
}

impl<'a, T: SoaRow> DropWith<Arena<'a>> for Soa<T> {
    #[blaze::consumes]
    fn drop_with(self, _cx: Arena<'a>) { self.drop_in_bump(); }
}
