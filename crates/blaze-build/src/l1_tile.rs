//! A worker keeps one aligned slab and lends it to one function at a time.
//! Reset only after the function's scratch borrowers have finished.

use core::alloc::{AllocError, Allocator, Layout};
use core::cell::{Cell, RefCell};
use core::ptr::NonNull;

use blaze_own::cap::Vec;
use blaze_own::{BumpAlloc, Erased, Headed, Header};

use crate::Global;

const L1_TILE_BYTES: usize = 128 * 1024;
const L1_TILE_ALIGN: usize = 128;

/// Moving this owner (including when the spill list grows) leaves its bytes in place.
struct Slab {
    base: NonNull<u8>,
    layout: Layout,
    used: Cell<usize>,
}

impl Slab {
    fn new(size: usize, align: usize) -> Result<Self, AllocError> {
        if size == 0 {
            return Err(AllocError);
        }
        let layout = Layout::from_size_align(size, align).map_err(|_| AllocError)?;
        Ok(Self { base: Global.allocate(layout)?.cast(), layout, used: Cell::new(0) })
    }

    #[inline]
    fn take(&self, layout: Layout) -> Option<NonNull<[u8]>> {
        let base = self.base.as_ptr().addr();
        let cursor = base.checked_add(self.used.get())?;
        let mask = layout.align() - 1;
        let start = (cursor.checked_add(mask)? & !mask).checked_sub(base)?;
        let end = start.checked_add(layout.size())?;
        if end > self.layout.size() {
            return None;
        }
        // Offset the original pointer within the checked range, preserving provenance
        // without borrowing a slice spanning previously granted blocks.
        let ptr = NonNull::new(self.base.as_ptr().wrapping_add(start))?;
        self.used.set(end);
        Some(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }
}

impl Drop for Slab {
    #[expect(unsafe_code, reason = "return the owned slab to its original allocator")]
    fn drop(&mut self) {
        if self.layout.size() == 0 {
            return;
        }
        // SAFETY: the sole owner releases the original allocation with its exact layout.
        // A published slab drops only on exclusive reset or arena destruction.
        unsafe { Global.deallocate(self.base, self.layout) };
    }
}

/// Worker-local bump allocator. Neither its cursor nor its blocks cross worker threads.
#[repr(C)]
pub struct L1TileArena {
    header: Header,
    primary: Slab,
    overflow: RefCell<Vec<Slab>>,
}

impl Default for L1TileArena {
    fn default() -> Self {
        let heap = Erased::new(Global);
        Self {
            header: Header::of::<Self>(),
            // Default cannot return AllocError. A zero-sized slab owns no memory
            // and propagates that failure on each nonempty allocation.
            primary: Slab::new(L1_TILE_BYTES, L1_TILE_ALIGN).unwrap_or_else(|AllocError| Slab {
                base: NonNull::dangling(),
                layout: Layout::new::<()>(),
                used: Cell::new(0),
            }),
            overflow: with alloc = heap.handle() { RefCell::new(Vec::new()) },
        }
    }
}

impl L1TileArena {
    pub fn new() -> Self {
        Self::default()
    }

    #[cold]
    fn spill(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let mut slabs = self.overflow.try_borrow_mut().map_err(|_| AllocError)?;
        if let Some(block) = slabs.as_slice().last().and_then(|slab| slab.take(layout)) {
            return Ok(block);
        }
        let slab = Slab::new(
            layout.size().max(L1_TILE_BYTES),
            layout.align().max(L1_TILE_ALIGN),
        )?;
        let block = slab.take(layout).ok_or(AllocError)?;
        // Metadata must live outside the arena it describes, even across resets.
        let heap = Erased::new(Global);
        with alloc = heap.handle() {
            slabs.try_push(slab).map_err(|_| AllocError)?;
        }
        Ok(block)
    }

    #[inline]
    pub fn reset(&mut self) {
        self.primary.used.set(0);
        let heap = Erased::new(Global);
        with alloc = heap.handle() {
            self.overflow.get_mut().clear();
        }
    }
}

impl Drop for L1TileArena {
    fn drop(&mut self) {
        let heap = Erased::new(Global);
        with alloc = heap.handle() {
            self.overflow.get_mut().clear_and_free();
        }
    }
}

// SAFETY: repr(C), with Header::of::<Self>() permanently at offset zero.
#[expect(unsafe_code, reason = "certify the allocator header at offset zero")]
unsafe impl Headed for L1TileArena {}

// SAFETY: slabs own all handed-out blocks until reset or drop, both exclusive.
#[expect(unsafe_code, reason = "certify the lifetime of bump allocations")]
unsafe impl BumpAlloc for L1TileArena {}

// SAFETY: each slab grants only disjoint, aligned ranges and stays at a stable address.
// Individual frees do nothing. Default grow and shrink allocate a fresh range and copy.
#[expect(unsafe_code, reason = "implement the slab allocator contract")]
unsafe impl Allocator for L1TileArena {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Global.allocate(layout);
        }
        if self.primary.layout.size() == 0 {
            return Err(AllocError);
        }
        match self.primary.take(layout) {
            Some(block) => Ok(block),
            None => self.spill(layout),
        }
    }

    #[expect(unsafe_code, reason = "Allocator requires a deallocation method")]
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

#[cfg(test)]
mod tests {
    use super::{Allocator, L1TileArena, L1_TILE_ALIGN, L1_TILE_BYTES, Layout};
    use blaze_own::Bump;

    #[test]
    fn reset_reuses_the_entire_primary() {
        let mut tile = L1TileArena::new();
        let base = tile.primary.base;
        assert_eq!(base.as_ptr().addr() % L1_TILE_ALIGN, 0);
        let Ok(full) = Layout::from_size_align(L1_TILE_BYTES, L1_TILE_ALIGN) else {
            panic!("invalid primary tile layout");
        };
        for _ in 0..1024 {
            let Ok(block) = tile.allocate(full) else { panic!("primary tile allocation failed") };
            assert_eq!(block.cast::<u8>(), base);
            assert!(tile.overflow.borrow().is_empty());
            tile.reset();
        }
    }

    #[test]
    fn reset_releases_spills_and_keeps_the_primary() {
        let mut tile = L1TileArena::new();
        let words = Bump::of(&tile).alloc_slice_copy(&[7u64, 13]);
        let Ok(big) = Layout::from_size_align(L1_TILE_BYTES + 1, 4096) else { panic!("invalid spill layout") };
        let Ok(first) = tile.allocate_zeroed(big) else { panic!("first spill allocation failed") };
        assert_eq!(first.cast::<u8>().as_ptr().addr() % 4096, 0);
        // SAFETY: allocate_zeroed granted this whole block, initialized and exclusive.
        // Keep it borrowed through metadata growth, ending the borrow before reset.
        #[expect(unsafe_code, reason = "borrow the exclusive initialized allocation before arena reset")]
        let bytes = unsafe { &mut *first.as_ptr() };
        assert!(bytes.iter().all(|&byte| byte == 0));
        bytes[0] = 1;
        bytes[L1_TILE_BYTES] = 2;
        for _ in 0..16 {
            if let Err(err) = tile.allocate_zeroed(big) {
                panic!("spill allocation failed: {err:?}");
            }
        }
        assert_eq!((bytes[0], bytes[L1_TILE_BYTES]), (1, 2));
        assert_eq!(words, &[7, 13]);
        assert_eq!(tile.overflow.borrow().len(), 17);
        tile.reset();
        assert!(tile.overflow.borrow().is_empty());
        assert_eq!(tile.primary.used.get(), 0);
    }

    #[test]
    fn zero_size_preserves_alignment_without_consuming_a_slab() {
        let tile = L1TileArena::new();
        let Ok(empty) = Layout::from_size_align(0, 4096) else { panic!("invalid zero-size layout") };
        let Ok(block) = tile.allocate(empty) else { panic!("zero-size allocation failed") };
        assert_eq!(block.len(), 0);
        assert_eq!(block.cast::<u8>().as_ptr().addr() % 4096, 0);
        assert_eq!(tile.primary.used.get(), 0);
        assert!(tile.overflow.borrow().is_empty());
    }
}
