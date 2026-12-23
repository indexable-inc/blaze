//! One fixed address per I/O column. Only the committed prefix grows, even while
//! the kernel holds pointers into earlier entries.

use core::{
    alloc::{AllocError, Allocator, Layout},
    ptr::NonNull,
    sync::atomic::{AtomicBool, Ordering},
};

use blaze_mem::{MemError, Region, Tag as MemTag};
use blaze_own::{AllocFailure, DropWith, Erased, cap, replace_linear};

pub(crate) struct RegionAlloc {
    region: Region,
    // The OS rounds reservations up. Those extra bytes are never vector capacity.
    max_bytes: usize,
    claimed: AtomicBool,
}

impl RegionAlloc {
    pub(crate) fn for_array<T>(max_len: usize, tag: MemTag) -> Result<Self, MemError> {
        // Zero-sized elements would bypass the byte limit and all allocator calls.
        assert!(core::mem::size_of::<T>() != 0, "a region column of a zero-sized type holds nothing");
        let layout = Layout::array::<T>(max_len).map_err(|_| MemError::TooLarge {
            tag,
            what: "I/O column length",
            wanted: max_len,
        })?;
        Self::new(layout.size(), tag)
    }

    fn new(max_bytes: usize, tag: MemTag) -> Result<Self, MemError> {
        Ok(Self {
            region: Region::reserve(max_bytes, tag)?,
            max_bytes,
            claimed: AtomicBool::new(false),
        })
    }

    fn commit(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.align() > blaze_mem::page_size()
            || layout.size() > self.max_bytes
            || layout.size() > self.region.reserved()
        {
            return Err(AllocError);
        }
        self.region.ensure(layout.size()).map_err(|_| AllocError)?;
        Ok(NonNull::slice_from_raw_parts(self.region.base(), layout.size()))
    }

    pub(crate) fn reserve<T>(&self, column: &mut cap::Vec<T>, additional: usize) -> Result<(), AllocFailure> {
        if additional <= column.capacity() - column.len() {
            return Ok(());
        }
        let erased = Erased::new(self);
        with alloc = erased.handle() {
            // The allocator checks the logical byte limit on both requests. Doubling
            // may exceed it even when the exact number of elements still fits.
            match column.try_reserve(additional) {
                Ok(()) => Ok(()),
                Err(_) => column.try_reserve_exact(additional),
            }
        }
    }

    pub(crate) fn push<T>(&self, column: &mut cap::Vec<T>, value: T) -> Result<(), AllocFailure> {
        self.reserve(column, 1)?;
        let erased = Erased::new(self);
        with alloc = erased.handle() {
            column.try_push(value).map_err(|refused| refused.why)
        }
    }

    /// Infallible like the slab insertion that already assigned this slot.
    pub(crate) fn push_or_fail<T>(&self, column: &mut cap::Vec<T>, value: T) {
        let erased = Erased::new(self);
        with alloc = erased.handle() {
            if column.try_reserve(1).is_err() {
                column.reserve_exact(1);
            }
            column.push(value);
        }
    }

    pub(crate) fn extend(&self, column: &mut cap::Vec<u8>, bytes: &[u8]) -> Result<(), AllocFailure> {
        self.reserve(column, bytes.len())?;
        let erased = Erased::new(self);
        with alloc = erased.handle() {
            column.try_extend_from_slice(bytes)
        }
    }

    pub(crate) fn release<T>(&self, column: &mut cap::Vec<T>) {
        let erased = Erased::new(self);
        replace_linear(column, cap::Vec::new()).drop_with(erased.handle());
    }
}

// SAFETY: only one allocation can claim the mapping. Region outlives the column,
// the base is page-aligned, and every resize keeps that base and its old prefix.
unsafe impl Allocator for RegionAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return if layout.align() <= blaze_mem::page_size() {
                Ok(NonNull::slice_from_raw_parts(self.region.base(), 0))
            } else {
                Err(AllocError)
            };
        }
        // Claim after a successful commit so a refused doubling can retry exactly.
        // Region permits concurrent ensures; the bit only arbitrates ownership.
        let block = self.commit(layout)?;
        if self.claimed.swap(true, Ordering::Relaxed) {
            return Err(AllocError);
        }
        Ok(block)
    }

    unsafe fn grow(&self, ptr: NonNull<u8>, _old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if ptr != self.region.base() {
            return Err(AllocError);
        }
        self.commit(new)
    }

    unsafe fn grow_zeroed(
        &self, ptr: NonNull<u8>, old: Layout, new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller supplies the same live allocation and valid growth layouts.
        let block = unsafe { self.grow(ptr, old, new)? };
        // SAFETY: grow committed this tail. It may contain bytes from before a shrink.
        unsafe { block.cast::<u8>().as_ptr().add(old.size()).write_bytes(0, new.size() - old.size()) };
        Ok(block)
    }

    unsafe fn shrink(&self, ptr: NonNull<u8>, _old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if ptr != self.region.base()
            || new.size() > self.region.committed()
            || new.align() > blaze_mem::page_size()
        {
            return Err(AllocError);
        }
        Ok(NonNull::slice_from_raw_parts(ptr, new.size()))
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() > 0 && ptr == self.region.base() {
            self.claimed.store(false, Ordering::Relaxed);
        }
        // Region unmaps the reservation when the owner drops.
    }
}
