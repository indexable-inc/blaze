//! Chunked bump allocation over the process heap.

use crate::host::Global;
use core::{
    alloc::{AllocError, Allocator, Layout},
    fmt,
    ptr::NonNull,
};

/// How a [`HeapArena`] takes its memory.
#[derive(Clone, Copy, Debug)]
pub struct HeapArenaOpts {
    /// Preferred bytes of the first chunk. Later chunks double up to the growth limit.
    /// Any individual request can take a larger chunk.
    pub chunk: usize = 16 << 10,
}

/// Number of chunks tracked inline. With default sizes these cover nearly 768 MiB.
pub const HEAP_ARENA_CHUNKS: usize = 16;

/// Bound the unused capacity charged against the process commit limit on each refill.
/// Doubling without a limit asks the OS for another 16 GiB as soon as 16 GiB is full.
const MAX_GROWTH: usize = 256 << 20;

/// The alignment of every chunk, so a request aligned up to it costs no more than its padding.
const CHUNK_ALIGN: usize = 16;

fn preferred_chunk(first: usize, last: usize, need: usize) -> usize {
    let growth = if last == 0 { first } else { last.saturating_mul(2).min(MAX_GROWTH) };
    growth.max(need)
}

/// A bump arena backed by the process heap: chunks handed out by a cursor, never freed
/// one block at a time; [`HeapArena::reset`] (through `&mut`) frees all but the first, and
/// dropping it frees all. Its arena (`arena.arena()`) grows its newest block in place
/// ([`ExtendTop`](crate::ExtendTop)), as blaze-mem's `Frame` does, and tracks bytes handed out
/// ([`HeapArena::used`]) and reserved ([`HeapArena::held`]).
///
/// Invariants: `chunks` followed by `overflow` hold `count` live chunks, each a block of the
/// process heap made with the layout recorded beside it. `floor..end` is the current chunk's bytes,
/// `cursor` in it with that chunk's provenance; bytes `floor..cursor` are handed out, the rest
/// free. With no chunk, `cursor` is null and `floor == end == 0`.
#[repr(C)]
pub struct HeapArena {
    /// First: the handles' table, made by `Header::of::<HeapArena>()` in `with_opts`, never written
    /// after.
    header: crate::Header,
    chunks: [core::cell::Cell<(*mut u8, usize)>; HEAP_ARENA_CHUNKS],
    overflow: core::cell::RefCell<crate::Vec<(*mut u8, usize), Global>>,
    count: core::cell::Cell<usize>,
    cursor: core::cell::Cell<*mut u8>,
    floor: core::cell::Cell<usize>,
    end: core::cell::Cell<usize>,
    /// Bytes handed out in chunks before the current one (each up to where it stopped).
    before: core::cell::Cell<usize>,
    held: core::cell::Cell<usize>,
    first: usize,
}

impl HeapArena {
    /// An empty arena with the default initial chunk size.
    pub fn new() -> Self {
        Self::with_opts(HeapArenaOpts { .. })
    }

    /// An empty arena with a custom initial chunk size.
    pub fn with_chunk(chunk: usize) -> Self {
        Self::with_opts(HeapArenaOpts { chunk })
    }

    /// An empty arena with the given options.
    pub fn with_opts(opts: HeapArenaOpts) -> Self {
        HeapArena {
            header: crate::Header::of::<HeapArena>(),
            chunks: [const { core::cell::Cell::new((core::ptr::null_mut(), 0)) }; HEAP_ARENA_CHUNKS],
            overflow: core::cell::RefCell::new(crate::Vec::new_in(Global)),
            count: core::cell::Cell::new(0),
            cursor: core::cell::Cell::new(core::ptr::null_mut()),
            floor: core::cell::Cell::new(0),
            end: core::cell::Cell::new(0),
            before: core::cell::Cell::new(0),
            held: core::cell::Cell::new(0),
            first: opts.chunk.max(CHUNK_ALIGN),
        }
    }

    /// The allocator handle for this arena.
    #[inline]
    pub fn alloc(&self) -> crate::Alloc<'_> {
        crate::Alloc::of(self)
    }

    /// The bump handle for this arena.
    #[inline]
    pub fn bump(&self) -> crate::Bump<'_> {
        crate::Bump::of(self)
    }

    /// The arena handle, with in-place growth for the newest block.
    #[inline]
    pub fn arena(&self) -> crate::Arena<'_> {
        crate::Arena::of_frame(self)
    }

    /// Bytes handed out since it was made or last reset, alignment padding included: what the
    /// containers over it took.
    pub fn used(&self) -> usize {
        self.before.get() + (self.cursor.get() as usize - self.floor.get())
    }

    /// Bytes of the chunks it holds.
    pub fn held(&self) -> usize {
        self.held.get()
    }

    /// Takes everything back: every chunk but the first freed, the first's bytes free again.
    /// `&mut self` shows no block is live.
    pub fn reset(&mut self) {
        let count = self.count.get();
        self.release_from(1);
        self.count.set(count.min(1));
        self.before.set(0);
        if count == 0 {
            return;
        }
        let [first, ..] = &self.chunks;
        let (base, size) = first.get();
        self.held.set(size);
        self.cursor.set(base);
        self.floor.set(base as usize);
        self.end.set(base as usize + size);
    }

    /// Free overflow chunks first, then all but the retained inline prefix.
    fn release_from(&mut self, keep: usize) {
        while let Some((base, size)) = self.overflow.get_mut().pop() {
            self.free_chunk(base, size);
        }
        for chunk in self.chunks.iter().take(self.count.get()).skip(keep) {
            let (base, size) = chunk.replace((core::ptr::null_mut(), 0));
            self.free_chunk(base, size);
        }
    }

    fn free_chunk(&self, base: *mut u8, size: usize) {
        // SAFETY: the chunk was allocated from the process heap with this layout (`chunk_for`),
        // and no block of it is live: the caller holds `&mut self` (or is the drop).
        unsafe {
            let layout = Layout::from_size_align_unchecked(size, CHUNK_ALIGN);
            Global.deallocate(NonNull::new_unchecked(base), layout);
        }
        self.held.set(self.held.get() - size);
    }

    /// A fresh chunk with room for `layout`, made current. Reserve space to track it first
    /// so a failed allocation leaves all existing chunks in place.
    #[cold]
    fn chunk_for(&self, layout: Layout) -> Result<(), AllocError> {
        let count = self.count.get();
        let slot = self.chunks.get(count);
        if slot.is_none() {
            self.overflow.borrow_mut().try_reserve(1).map_err(|_| AllocError)?;
        }
        let last = self.end.get() - self.floor.get();
        // The base is already CHUNK_ALIGN-aligned, even for an over-aligned request.
        let padding = layout.align().saturating_sub(CHUNK_ALIGN);
        let need = layout.size().checked_add(padding).ok_or(AllocError)?;
        let take = |bytes: usize| -> Result<(*mut u8, usize), AllocError> {
            let size = crate::raw::checked_align_up(bytes, CHUNK_ALIGN).ok_or(AllocError)?;
            let chunk_layout = Layout::from_size_align(size, CHUNK_ALIGN).map_err(|_| AllocError)?;
            let base = Global.allocate(chunk_layout)?.cast::<u8>().as_ptr();
            Ok((base, size))
        };
        let preferred = preferred_chunk(self.first, last, need);
        let (base, size) = match take(preferred) {
            Err(_) if preferred > need => take(need)?,
            result => result?,
        };
        if let Some(slot) = slot {
            slot.set((base, size));
        } else {
            self.overflow.borrow_mut().push((base, size));
        }
        self.count.set(count + 1);
        self.held.set(self.held.get() + size);
        self.before.set(self.used());
        self.cursor.set(base);
        self.floor.set(base as usize);
        self.end.set(base as usize + size);
        Ok(())
    }
}

impl Default for HeapArena {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for HeapArena {
    fn drop(&mut self) {
        self.release_from(0);
    }
}

impl fmt::Debug for HeapArena {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HeapArena").field("used", &self.used()).field("held", &self.held()).finish()
    }
}

// SAFETY: a block is a range of the current chunk at or past the cursor, handed out once, the
// cursor moved past it; chunks are disjoint heap blocks, freed only through `&mut self`
// (`reset`) or by the drop. `deallocate` gives nothing back; the default `grow` and `shrink`
// take a fresh block and copy.
unsafe impl Allocator for HeapArena {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            // A zero-sized block is any aligned non-null address.
            let ptr = core::ptr::without_provenance_mut::<u8>(layout.align());
            // SAFETY: an alignment is never zero.
            return Ok(NonNull::slice_from_raw_parts(unsafe { NonNull::new_unchecked(ptr) }, 0));
        }
        let fits = |cursor: *mut u8| {
            let at = crate::raw::checked_align_up(cursor as usize, layout.align())?;
            let end = at.checked_add(layout.size())?;
            (end <= self.end.get() && !cursor.is_null()).then_some(at)
        };
        let at = match fits(self.cursor.get()) {
            Some(at) => at,
            None => {
                self.chunk_for(layout)?;
                fits(self.cursor.get()).ok_or(AllocError)?
            }
        };
        let cursor = self.cursor.get();
        let start = cursor.wrapping_add(at - cursor as usize);
        self.cursor.set(start.wrapping_add(layout.size()));
        // SAFETY: `at` is in the current chunk (`floor <= cursor <= at < end <= chunk end`), so
        // not null.
        let ptr = unsafe { NonNull::new_unchecked(start) };
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

// SAFETY: this repr(C) type starts with its own header, initialized in with_opts
// and left unchanged for the life of the arena.
unsafe impl crate::Headed for HeapArena {}

// SAFETY: what `&HeapArena` hands out stays live and in place for the borrow: nothing through a
// shared borrow frees, rewinds or reuses a block (`deallocate` does nothing; the in-place
// growth below takes only free bytes past the cursor); `reset` takes `&mut self`, and the drop
// ownership. No lifetime in the type.
unsafe impl crate::BumpAlloc for HeapArena {}

// Sound under `min_specialization`: a concrete type with no lifetime.
impl crate::ExtendTop for HeapArena {
    /// # Safety
    /// As required by `ExtendTop`, exclusively own a live, nonempty bump block for the borrow.
    /// Keep its alignment and request at least its current size.
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> crate::Extension {
        let (addr, cursor) = (ptr.as_ptr() as usize, self.cursor.get());
        // The newest block ends at the cursor, inside the current chunk; any other block,
        // this arena's or another's, does not (blocks never overlap).
        let newest = old.size() > 0
            && addr >= self.floor.get()
            && addr.checked_add(old.size()) == Some(cursor as usize)
            && addr % new.align() == 0;
        let Some(_) = addr.checked_add(new.size()).filter(|&end| newest && end <= self.end.get()) else {
            return Ok(None);
        };
        // The old block ends at the cursor. Derive its start from the chunk's
        // pointer so the block's provenance also covers the new bytes.
        let start = cursor.wrapping_sub(old.size());
        self.cursor.set(start.wrapping_add(new.size()));
        // SAFETY: `addr >= floor`, inside the current chunk, so not null.
        let block = unsafe { NonNull::new_unchecked(start) };
        Ok(Some(NonNull::slice_from_raw_parts(block, new.size())))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn growth_is_bounded_even_after_an_oversized_request() {
        assert_eq!(preferred_chunk(1024, 0, 16), 1024);
        assert_eq!(preferred_chunk(1024, 1024, 16), 2048);
        assert_eq!(preferred_chunk(1024, MAX_GROWTH, 16), MAX_GROWTH);
        let large = MAX_GROWTH + 1;
        assert_eq!(preferred_chunk(1024, MAX_GROWTH, large), large);
        assert_eq!(preferred_chunk(1024, large, 16), MAX_GROWTH);
    }

    #[test]
    fn invalid_preferred_size_still_allows_the_aligned_request() {
        let arena = HeapArena::with_chunk(usize::MAX);
        let layout = Layout::from_size_align(33, 128).unwrap();
        let block = arena.allocate(layout).unwrap();
        assert!(block.cast::<u8>().addr().get().is_multiple_of(128));
        assert!(arena.used() <= arena.held());
        assert_eq!(arena.held(), 160);
    }

    #[test]
    fn more_chunks_than_inline_slots_can_be_reset_and_reused() {
        let mut arena = HeapArena::with_chunk(CHUNK_ALIGN);
        for _ in 0..2 {
            for i in 0..HEAP_ARENA_CHUNKS + 2 {
                let layout = Layout::from_size_align(CHUNK_ALIGN << i, CHUNK_ALIGN).unwrap();
                arena.allocate(layout).unwrap();
            }
            assert_eq!(arena.overflow.borrow().len(), 2);
            assert_eq!(arena.used(), arena.held());
            arena.reset();
            assert!(arena.overflow.borrow().is_empty());
            assert_eq!((arena.used(), arena.held()), (0, CHUNK_ALIGN));
        }
    }
}
