//! Single-owner storage for slabs, frame tables and retired pool slots.
//! Growth commits pages in place. Only the initialized prefix owns values.

use core::{
    marker::PhantomData,
    mem,
    ops::{Deref, DerefMut},
    ptr, slice,
};

use crate::{MemError, Region, Tag, error::fail};

/// The logical limit excludes padding from page rounding.
pub(crate) struct RegionColumn<T> {
    region: Region,
    len: usize,
    /// Elements committed: pushing below this touches no system call.
    capacity: usize,
    max_len: usize,
    // Propagate T's ownership, Send and Sync requirements alongside Region's.
    _owns: PhantomData<T>,
}

impl<T> RegionColumn<T> {
    const SIZE: usize = {
        assert!(mem::size_of::<T>() != 0, "a RegionColumn of a zero-sized type holds nothing");
        assert!(
            mem::align_of::<T>() <= 4096,
            "a RegionColumn's base is page-aligned, so its elements align to at most a page"
        );
        mem::size_of::<T>()
    };

    /// Reserves room for `max_len` elements, committing none.
    pub(crate) fn new(max_len: usize, tag: Tag) -> Result<RegionColumn<T>, MemError> {
        let bytes = max_len.checked_mul(Self::SIZE).ok_or(MemError::TooLarge {
            tag,
            what: "a column's length",
            wanted: max_len,
        })?;
        let region = Region::reserve(bytes, tag)?;
        Ok(Self { region, len: 0, capacity: 0, max_len, _owns: PhantomData })
    }

    /// The most elements it can ever hold.
    pub(crate) fn max_len(&self) -> usize {
        self.max_len
    }

    /// Elements it holds room for without committing more.
    pub(crate) fn capacity(&self) -> usize {
        self.capacity
    }

    pub(crate) fn tag(&self) -> Tag {
        self.region.tag()
    }

    fn ptr(&self) -> *mut T {
        self.region.base().as_ptr().cast::<T>()
    }

    /// Makes room for `additional` more elements.
    pub(crate) fn reserve(&mut self, additional: usize) -> Result<(), MemError> {
        let want = self.len.checked_add(additional).ok_or(MemError::TooLarge {
            tag: self.tag(),
            what: "a column's length",
            wanted: additional,
        })?;
        if want <= self.capacity {
            return Ok(());
        }
        self.grow(want)
    }

    #[cold]
    fn grow(&mut self, want: usize) -> Result<(), MemError> {
        if want > self.max_len {
            return Err(MemError::Exhausted {
                tag: self.tag(),
                reserved: self.max_len * Self::SIZE,
                wanted: want.saturating_mul(Self::SIZE),
            });
        }
        self.region.ensure(want * Self::SIZE)?;
        self.capacity = (self.region.committed() / Self::SIZE).min(self.max_len);
        Ok(())
    }

    /// Appends `value` and returns its index.
    #[inline]
    pub(crate) fn try_push(&mut self, value: T) -> Result<usize, MemError> {
        if self.len == self.capacity {
            self.grow(self.len + 1)?;
        }
        let index = self.len;
        // SAFETY: index < capacity puts this exclusive spare slot inside the committed
        // prefix. The page-aligned base and T-sized stride preserve T's alignment.
        unsafe { self.ptr().wrapping_add(index).write(value) };
        self.len = index + 1;
        Ok(index)
    }

    /// Appends `value`. Stops with the error when the column's
    /// reservation is used up or memory cannot be had.
    #[inline]
    #[track_caller]
    pub(crate) fn push(&mut self, value: T) {
        match self.try_push(value) {
            Ok(_) => (),
            Err(error) => fail(&error),
        }
    }

    /// Drops the elements from `len` on.
    pub(crate) fn truncate(&mut self, len: usize) {
        if len >= self.len {
            return;
        }
        let tail = ptr::slice_from_raw_parts_mut(self.ptr().wrapping_add(len), self.len - len);
        self.len = len;
        // SAFETY: tail covers only aligned, initialized slots in the committed prefix.
        // It is exclusively ours and already excluded from len, even if a drop unwinds.
        unsafe { ptr::drop_in_place(tail) };
    }

    pub(crate) fn clear(&mut self) {
        self.truncate(0);
    }

    pub(crate) fn as_slice(&self) -> &[T] {
        // SAFETY: Region reserves one non-null, page-aligned range of at most isize::MAX
        // bytes even when empty. Its first len slots are committed, initialized and
        // shared only for this borrow. SIZE limits T's alignment to a page.
        unsafe { slice::from_raw_parts(self.ptr(), self.len) }
    }

    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: the same initialized, aligned prefix as as_slice, with exclusive
        // access to its storage for the lifetime of this mutable borrow.
        unsafe { slice::from_raw_parts_mut(self.ptr(), self.len) }
    }
}

impl<T: Copy> RegionColumn<T> {
    pub(crate) fn try_extend_from_slice(&mut self, values: &[T]) -> Result<(), MemError> {
        if values.is_empty() {
            return Ok(());
        }
        self.reserve(values.len())?;
        let dst = self.ptr().wrapping_add(self.len);
        // SAFETY: reserve committed enough aligned spare slots. Exclusive ownership
        // of that tail excludes overlap with the live source slice. T: Copy permits
        // duplicating its elements without transferring ownership.
        unsafe { ptr::copy_nonoverlapping(values.as_ptr(), dst, values.len()) };
        self.len += values.len();
        Ok(())
    }
}

impl<T> Drop for RegionColumn<T> {
    fn drop(&mut self) {
        if mem::needs_drop::<T>() {
            self.clear();
        }
    }
}

impl<T> Deref for RegionColumn<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> DerefMut for RegionColumn<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}
