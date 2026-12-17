//! [`AppendVec<T>`]: a column one writer appends to while any number of threads read it with
//! no lock (docs/plan/design/end-state.md D179: no lock and no shared write on any read
//! path). The writer writes the value in place and publishes the new length with one release
//! store; a reader loads the length with acquire and indexes from a base that never moves.
//!
//! Unlike [`Column`](crate::Column), whose pushers claim indices at once and publish each value
//! by its own ready bit, the length here is the whole truth, so [`AppendVec::as_slice`] is the
//! published prefix in one load: for tables a scan reads whole (directory tables, path lists).
//!
//! Cost per append: the value's store and one release store of the length, plus, for an
//! [`AppendVec::append`] on its own, an uncontended swap and store of the writer flag; a
//! [`Writer`] takes the flag once for all its appends, and its bulk appends publish many values
//! with one store. A commit system call per quarter of growth. Per read: one acquire load and a
//! bounds compare.

use core::{
    fmt,
    marker::PhantomData,
    mem, slice,
    sync::atomic::{AtomicBool, AtomicU32, Ordering},
};

use crate::{MemError, Region, Tag, error::fail};

/// 128-byte cache-line padded atomic wrapper preventing false sharing between lock-free reader
/// loads of `len` and writer swaps of `writing` (rule 86).
#[repr(align(128))]
struct Padded<T>(T);

pub struct AppendVec<T> {
    region: Region,
    /// Elements published: every one below it is written and never written again.
    len: Padded<AtomicU32>,
    /// Set while an append runs, so a second writer at once stops instead of racing.
    writing: Padded<AtomicBool>,
    max: usize,
    // Invariant in T: a shared borrow can insert values retained by the original owner.
    _owns: PhantomData<(T, fn(T))>,
}

// SAFETY: an element is written once, by the one writer (`writing`), before the release store
// of a length that covers it, and read only below a length loaded with acquire; `T: Sync` lets
// every thread read it, `T: Send` lets the thread that drops the column drop it.
unsafe impl<T: Send + Sync> Sync for AppendVec<T> {}

impl<T> AppendVec<T> {
    const SIZE: usize = {
        assert!(mem::size_of::<T>() != 0, "an AppendVec of a zero-sized type holds nothing");
        assert!(mem::align_of::<T>() <= 4096, "an AppendVec's values align to at most a page");
        mem::size_of::<T>()
    };

    /// A column of at most `max` values (at most `u32::MAX`) for `tag`, committing none.
    pub fn new(max: usize, tag: Tag) -> Result<AppendVec<T>, MemError> {
        let max = max.min(crate::index(u32::MAX));
        AppendVec::over(Region::reserve(AppendVec::<T>::bytes(max, tag)?, tag)?, max)
    }

    /// As [`AppendVec::new`], on huge pages where the kernel offers them.
    pub fn new_huge(max: usize, tag: Tag) -> Result<AppendVec<T>, MemError> {
        let max = max.min(crate::index(u32::MAX));
        AppendVec::over(Region::reserve_huge(AppendVec::<T>::bytes(max, tag)?, tag)?, max)
    }

    fn bytes(max: usize, tag: Tag) -> Result<usize, MemError> {
        max.checked_mul(Self::SIZE).ok_or(MemError::TooLarge {
            tag,
            what: "a column's length",
            wanted: max,
        })
    }

    fn over(region: Region, max: usize) -> Result<AppendVec<T>, MemError> {
        Ok(AppendVec {
            region,
            len: Padded(AtomicU32::new(0)),
            writing: Padded(AtomicBool::new(false)),
            max,
            _owns: PhantomData,
        })
    }

    pub fn tag(&self) -> Tag {
        self.region.tag()
    }

    pub fn max_len(&self) -> usize {
        self.max
    }

    /// Elements published.
    #[inline]
    pub fn len(&self) -> u32 {
        self.len.0.load(Ordering::Acquire)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The column's one writer until it is dropped: appends through it take no atomic
    /// read-modify-write, only the value's store and the length's release store. Stops when
    /// another writer or append is running.
    #[track_caller]
    pub fn writer(&self) -> Writer<'_, T> {
        assert!(
            !self.writing.0.swap(true, Ordering::Acquire),
            "two threads appended to one AppendVec at once; its appends must be serialized"
        );
        Writer { column: self }
    }

    /// Appends `value` and returns its index, readable by every thread from now on. One writer
    /// at a time: the caller serializes its appends (its own lock or a single owner); a second
    /// append while one runs stops. Many appends in a row are cheaper through
    /// [`AppendVec::writer`].
    #[track_caller]
    pub fn try_append(&self, value: T) -> Result<u32, MemError> {
        self.writer().try_append(value)
    }

    /// Appends every value of `values` with one publish and returns the first one's index.
    #[track_caller]
    pub fn try_extend_from_slice(&self, values: &[T]) -> Result<u32, MemError>
    where
        T: Copy,
    {
        self.writer().try_extend_from_slice(values)
    }

    /// As [`AppendVec::try_extend_from_slice`]; stops when the reservation is used up or memory
    /// cannot be had.
    #[track_caller]
    pub fn extend_from_slice(&self, values: &[T]) -> u32
    where
        T: Copy,
    {
        match self.try_extend_from_slice(values) {
            Ok(first) => first,
            Err(error) => fail(&error),
        }
    }

    /// Appends `value` and returns its index; stops when the reservation is used up or memory
    /// cannot be had.
    #[inline]
    #[track_caller]
    pub fn append(&self, value: T) -> u32 {
        match self.try_append(value) {
            Ok(index) => index,
            Err(error) => fail(&error),
        }
    }

    /// The published elements.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        let len = crate::index(self.len());
        // SAFETY: the first `len` slots were written before the release store of `len` this
        // load synchronized with, are never written again through `&self`, and stay committed
        // for the column's life. Region bounds the reservation by isize::MAX and supplies
        // a non-null page-aligned base even for an empty prefix.
        unsafe { slice::from_raw_parts(self.region.base().as_ptr().cast::<T>(), len) }
    }

    /// The element at `index`, once published.
    #[inline]
    pub fn get(&self, index: u32) -> Option<&T> {
        self.as_slice().get(crate::index(index))
    }

    pub fn iter(&self) -> slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    /// The elements, to change in place: `&mut self` says no reader is left.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        let len = crate::index(*self.len.0.get_mut());
        // SAFETY: as for `as_slice`, and `&mut self` makes the borrow unique.
        unsafe { slice::from_raw_parts_mut(self.region.base().as_ptr().cast::<T>(), len) }
    }
}

/// The one writer of an [`AppendVec`], from [`AppendVec::writer`] until dropped. It holds the
/// column's writer flag, so its appends need no atomic read-modify-write each.
pub struct Writer<'a, T> {
    column: &'a AppendVec<T>,
}

impl<T> Writer<'_, T> {
    /// Room for `count` more values past the published length, committed: its start and end.
    fn room(&self, count: usize) -> Result<(u32, u32), MemError> {
        let column = self.column;
        // Only the writer changes `len`, and the flag's acquire ordered this after the last
        // writer's store.
        let start = column.len.0.load(Ordering::Relaxed);
        let len = crate::index(start);
        let end = len.checked_add(count).filter(|&end| end <= column.max).ok_or_else(|| {
            MemError::Exhausted {
                tag: column.tag(),
                reserved: column.max * AppendVec::<T>::SIZE,
                wanted: len.saturating_add(count).saturating_mul(AppendVec::<T>::SIZE),
            }
        })?;
        let published = u32::try_from(end).map_err(|_overflow| MemError::TooLarge {
            tag: column.tag(),
            what: "a column's length",
            wanted: end,
        })?;
        column.region.ensure(end * AppendVec::<T>::SIZE)?;
        Ok((start, published))
    }

    /// Slot `index` of a room [`Writer::room`] gave.
    ///
    /// INVARIANT (no wrapped offset): every caller's `index` is in `[len, end]` of a room
    /// `room` gave, and `room` bounds `end <= max`, so `index <= max`; `max * SIZE` was checked
    /// not to overflow (`AppendVec::bytes`), so `index * SIZE` does not wrap, and `Region::at`
    /// holds it inside the reservation.
    fn slot(&self, index: u32) -> *mut T {
        let index = crate::index(index);
        debug_assert!(index <= self.column.max);
        self.column.region.at(index * AppendVec::<T>::SIZE).cast::<T>().as_ptr()
    }

    fn publish(&self, len: u32) {
        // Release: the values' bytes are seen by a reader that sees the length.
        self.column.len.0.store(len, Ordering::Release);
    }

    /// Appends `value` and returns its index, readable by every thread from now on.
    #[inline]
    pub fn try_append(&mut self, value: T) -> Result<u32, MemError> {
        let (len, end) = self.room(1)?;
        // SAFETY: the slot is committed (`room`), aligned (a page-aligned base plus a multiple
        // of `size_of::<T>()`), past the published length so no reader reaches it, and written
        // by this writer alone (the column's flag).
        unsafe { self.slot(len).write(value) };
        self.publish(end);
        Ok(len)
    }

    /// Appends `value` and returns its index; stops when the reservation is used up or memory
    /// cannot be had.
    #[inline]
    #[track_caller]
    pub fn append(&mut self, value: T) -> u32 {
        match self.try_append(value) {
            Ok(index) => index,
            Err(error) => fail(&error),
        }
    }

    /// Appends every value of `values` with one copy and one publish; the first one's index.
    pub fn try_extend_from_slice(&mut self, values: &[T]) -> Result<u32, MemError>
    where
        T: Copy,
    {
        let (len, end) = self.room(values.len())?;
        // SAFETY: `[len, len + values.len())` is committed (`room`), aligned, past the published
        // length and this writer's alone, so it overlaps neither `values` (a live borrow, so not
        // unpublished room) nor anything a reader reaches.
        unsafe { core::ptr::copy_nonoverlapping(values.as_ptr(), self.slot(len), values.len()) };
        self.publish(end);
        Ok(len)
    }

    /// As [`Writer::try_extend_from_slice`]; stops when the reservation is used up or memory
    /// cannot be had.
    #[track_caller]
    pub fn extend_from_slice(&mut self, values: &[T]) -> u32
    where
        T: Copy,
    {
        match self.try_extend_from_slice(values) {
            Ok(first) => first,
            Err(error) => fail(&error),
        }
    }

    /// Appends `make(0)`, `make(1)`, ... `make(count - 1)` with one publish; the first one's
    /// index. If `make` unwinds, the unpublished prefix is dropped.
    pub fn try_extend_with(
        &mut self,
        count: usize,
        mut make: impl FnMut(usize) -> T,
    ) -> Result<u32, MemError> {
        let (len, end) = self.room(count)?;
        let first = self.slot(len);
        let mut initialized = crate::sync::DropGuard::new(0usize, |n| {
            // SAFETY: only this writer can reach these unpublished, initialized slots.
            unsafe { core::ptr::slice_from_raw_parts_mut(first, n).drop_in_place() };
        });
        for at in 0..count {
            // SAFETY: as in `try_append`, for each slot of the room `room` committed.
            unsafe { first.add(at).write(make(at)) };
            *initialized += 1;
        }
        crate::sync::DropGuard::dismiss(initialized);
        self.publish(end);
        Ok(len)
    }

    /// As [`Writer::try_extend_with`]; stops when the reservation is used up or memory cannot
    /// be had.
    #[track_caller]
    pub fn extend_with(&mut self, count: usize, make: impl FnMut(usize) -> T) -> u32 {
        match self.try_extend_with(count, make) {
            Ok(first) => first,
            Err(error) => fail(&error),
        }
    }
}

impl<T> Drop for Writer<'_, T> {
    fn drop(&mut self) {
        self.column.writing.0.store(false, Ordering::Release);
    }
}

impl<T> Drop for AppendVec<T> {
    fn drop(&mut self) {
        if mem::needs_drop::<T>() {
            let values: *mut [T] = self.as_mut_slice();
            // SAFETY: the published elements are initialized, owned by the column and dropped
            // once: it is going away.
            unsafe { values.drop_in_place() };
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for AppendVec<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}
