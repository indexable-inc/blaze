//! The request arena (docs/plan/design/memory.md, "a request"): memory for everything one
//! edit, build or test run makes and drops together, freed at once when the request ends.
//!
//! An [`Arena`] is shared by the request's tasks on every worker. It holds 2 MB chunks from the
//! process's cache ([`chunks`](crate::chunks)) and hands them out in 64 KB blocks; each task
//! allocates through an [`ArenaLocal`] of its own, a bump pointer in its current block, so the
//! arena's shared word is written once per 64 KB, not once per allocation. Values live as long
//! as the arena (`&'a`), however short the `ArenaLocal` that made them. An allocation bigger
//! than a block takes blocks of its own; one bigger than a chunk gets a region of its own.
//!
//! Dropping or resetting the arena gives its chunks back to the cache, still committed, so the
//! next request starts warm: no system call and no global allocation in the warm loop.
//!
//! Cost: a small allocation is a bump in the local block (about 2 ns); a block refill is one
//! compare-and-swap on the arena; a chunk refill is one pop from the cache.

use core::alloc::{AllocError, Allocator, Layout};
use core::{
    cell::Cell,
    mem::MaybeUninit,
    ptr::{self, NonNull},
    slice, str,
    sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering},
};

use blaze_own::{DropWith, Headed, Header, LinearGuard, cap};

use crate::{
    MemError, Region, Tag,
    chunks::{self, CHUNK, Chunk},
    error::fail,
    stack::{Links, NONE, Stack},
    tag,
};

/// Bulk copy even for a slice of arbitrarily many zero-sized elements.
#[inline]
pub(crate) fn copy_into_slots<'a, T: Copy>(slots: &'a mut [MaybeUninit<T>], values: &[T]) -> &'a mut [T] {
    assert_eq!(slots.len(), values.len());
    let dst = slots.as_mut_ptr().cast::<T>();
    // SAFETY: the exclusive destination cannot overlap the source. MaybeUninit<T>
    // has T's layout and the copy initializes every slot before we expose it.
    unsafe {
        ptr::copy_nonoverlapping(values.as_ptr(), dst, values.len());
        slice::from_raw_parts_mut(dst, values.len())
    }
}

/// Keep the grant paired with the vector, including if iteration unwinds.
pub(crate) fn collect_in<'a, T>(
    arena: blaze_own::Arena<'a>,
    items: impl IntoIterator<Item = T>,
) -> LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a> {
    let items = items.into_iter();
    with alloc = arena.alloc() {
        let values = cap::Vec::<T>::with_capacity(items.size_hint().0);
        // Returning the top block rewinds the frame even when iteration unwinds.
        // DropWith<Arena> only drops elements and would retain every temporary buffer.
        let mut out = LinearGuard::new(values, move |values| values.drop_with(arena.alloc()));
        out.extend_from_iter(items);
        out
    }
}

/// The unit an [`ArenaLocal`] takes from its arena.
pub const BLOCK: usize = 64 << 10;

const BLOCKS: u32 = blaze_own::blaze_int::Cast::<usize, u32>::narrow_or_stop(CHUNK / BLOCK);

/// An allocation of at most this goes in the local block; a bigger one takes blocks of its
/// own, so a block's unused tail is at most this.
const SMALL: usize = BLOCK / 8;

/// `current`'s empty state: no chunk.
const NO_CHUNK: u64 = pack(NONE, BLOCKS);

const fn pack(chunk: u32, next_block: u32) -> u64 {
    let [a, b, c, d] = next_block.to_le_bytes();
    let [e, f, g, h] = chunk.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

fn unpack(cursor: u64) -> (u32, u32) {
    let [a, b, c, d, e, f, g, h] = cursor.to_le_bytes();
    (u32::from_le_bytes([e, f, g, h]), u32::from_le_bytes([a, b, c, d]))
}

/// The chunks' own link table, so an arena chains the chunks it holds without memory of its
/// own.
struct ChunkLinks;

impl Links for ChunkLinks {
    fn link(&self, index: u32) -> &crate::sync::atomic::AtomicU32 {
        chunks::link(index)
    }
}

/// A region of one allocation bigger than a chunk, its header at its start.
struct Large {
    next: *mut Large,
    region: Region,
}

/// 128-byte cache-line padded wrapper isolating hot shared `Arena` atomics across cores (rule 86).
#[repr(align(128))]
struct Padded<T>(T);

/// Memory for one request, shared by its tasks. Allocate through [`Arena::local`].
pub struct Arena {
    tag: Tag,
    /// The chunk blocks are handed out of and its next block, packed.
    current: Padded<AtomicU64>,
    /// Every chunk the arena holds, linked through the chunks' link table.
    held: Stack,
    /// Regions of allocations bigger than a chunk.
    large: AtomicPtr<Large>,
    held_bytes: AtomicUsize,
    allocated: Padded<AtomicUsize>,
}

impl Arena {
    /// An empty arena for `tag`: no memory, no system call until its first allocation.
    pub const fn new(tag: Tag) -> Arena {
        Arena {
            tag,
            current: Padded(AtomicU64::new(NO_CHUNK)),
            held: Stack::new(),
            large: AtomicPtr::new(ptr::null_mut()),
            held_bytes: AtomicUsize::new(0),
            allocated: Padded(AtomicUsize::new(0)),
        }
    }

    pub fn tag(&self) -> Tag {
        self.tag
    }

    /// A bump allocator into this arena, for one task or worker.
    pub fn local(&self) -> ArenaLocal<'_> {
        ArenaLocal {
            header: Header::of::<ArenaLocal<'_>>(),
            arena: self,
            block: Cell::new(ptr::null_mut()),
            used: Cell::new(0),
        }
    }

    /// Bytes of chunks and regions it holds.
    pub fn held(&self) -> usize {
        self.held_bytes.load(Ordering::Relaxed)
    }

    /// Bytes its locals took in blocks and large regions.
    pub fn allocated(&self) -> usize {
        self.allocated.0.load(Ordering::Relaxed)
    }

    /// `n` contiguous blocks (`n <= BLOCKS`): from the current chunk if it has room, else
    /// from a chunk taken for them, which becomes current only when it leaves more free blocks
    /// than the existing current chunk (so a large multi-block or full-chunk take never evicts a
    /// mostly-empty current chunk and abandons up to 1.94 MiB of unused blocks).
    fn blocks(&self, n: u32) -> Result<NonNull<u8>, MemError> {
        debug_assert!((1..=BLOCKS).contains(&n));
        if n == BLOCKS {
            let fresh = chunks::take(self.tag)?;
            self.held.push(fresh.index(), &ChunkLinks);
            self.held_bytes.fetch_add(CHUNK, Ordering::Relaxed);
            self.taken(CHUNK);
            return Ok(fresh.ptr());
        }
        let mut current = self.current.0.load(Ordering::Acquire);
        loop {
            let (chunk, next) = unpack(current);
            if chunk != NONE && next + n <= BLOCKS {
                match self.current.0.compare_exchange_weak(
                    current,
                    pack(chunk, next + n),
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => {
                        self.taken(crate::index(n) * BLOCK);
                        let base = Chunk::from_index(chunk).ptr();
                        return Ok(offset(base, crate::index(next) * BLOCK));
                    }
                    Err(now) => {
                        current = now;
                        continue;
                    }
                }
            }
            let fresh = chunks::take(self.tag)?;
            // Re-read `current` after `chunks::take` so concurrent refills are accounted for:
            // if `current` still holds at least as many free blocks (`BLOCKS - latest_next`) as
            // `fresh` would leave (`BLOCKS - n`), keep `current` intact for smaller refills instead
            // of overwriting it and stranding its unused tail.
            let latest = self.current.0.load(Ordering::Acquire);
            let (latest_chunk, latest_next) = unpack(latest);
            if latest_chunk != NONE && latest_next + n <= BLOCKS {
                chunks::give(fresh, self.tag);
                current = latest;
                continue;
            }
            if latest_chunk != NONE && n >= latest_next {
                self.held.push(fresh.index(), &ChunkLinks);
                self.held_bytes.fetch_add(CHUNK, Ordering::Relaxed);
                self.taken(crate::index(n) * BLOCK);
                return Ok(fresh.ptr());
            }
            match self.current.0.compare_exchange(
                latest,
                pack(fresh.index(), n),
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    self.held.push(fresh.index(), &ChunkLinks);
                    self.held_bytes.fetch_add(CHUNK, Ordering::Relaxed);
                    self.taken(crate::index(n) * BLOCK);
                    return Ok(fresh.ptr());
                }
                Err(now) => {
                    // Another local installed a chunk first: use its room, give this one back.
                    chunks::give(fresh, self.tag);
                    current = now;
                }
            }
        }
    }

    fn taken(&self, bytes: usize) {
        self.allocated.0.fetch_add(bytes, Ordering::Relaxed);
        tag::allocated(self.tag, bytes);
    }

    /// A region of its own for an allocation bigger than a chunk.
    #[cold]
    fn large(&self, layout: Layout) -> Result<NonNull<u8>, MemError> {
        if layout.align() > crate::os::RESERVE_ALIGN {
            return Err(MemError::TooLarge {
                tag: self.tag,
                what: "an arena allocation's alignment",
                wanted: layout.align(),
            });
        }
        let header = Layout::new::<Large>();
        let start = crate::align::checked_align_up(header.size(), layout.align().max(header.align()))
            .ok_or(MemError::TooLarge {
                tag: self.tag,
                what: "an aligned arena header",
                wanted: layout.align(),
            })?;
        let bytes = start.checked_add(layout.size()).ok_or(MemError::TooLarge {
            tag: self.tag,
            what: "an arena allocation",
            wanted: layout.size(),
        })?;
        let region = Region::reserve_huge(bytes, self.tag)?;
        region.ensure(bytes)?;
        let base = region.base();
        let node = base.cast::<Large>();
        let reserved = region.reserved();
        // SAFETY: the region is fresh, committed for `bytes >= size_of::<Large>()` and
        // page-aligned, so its start holds a `Large`; nothing else knows of it yet.
        unsafe { node.as_ptr().write(Large { next: ptr::null_mut(), region }) };
        let mut head = self.large.load(Ordering::Relaxed);
        loop {
            // SAFETY: `node` is ours until the swap below publishes it.
            unsafe { (*node.as_ptr()).next = head };
            match self.large.compare_exchange_weak(
                head,
                node.as_ptr(),
                Ordering::Release,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(now) => head = now,
            }
        }
        self.held_bytes.fetch_add(reserved, Ordering::Relaxed);
        self.taken(layout.size());
        Ok(offset(base, start))
    }

    /// Frees everything: its chunks go back to the cache, its large regions to the kernel.
    pub fn reset(&mut self) {
        // Detach the bump cursor before returning any chunk. Even if cleanup unwinds,
        // a later local must never allocate from a chunk the cache can already reuse.
        *self.current.0.get_mut() = NO_CHUNK;
        // `&mut self`: no local takes a chunk meanwhile, so the held list is walked with plain
        // loads and given back up to `GIVE_RUN` chunks per compare-and-swap.
        let mut run = [NONE; chunks::GIVE_RUN];
        let mut next = self.held.take_all();
        while next != NONE {
            let mut len = 0;
            for slot in &mut run {
                *slot = next;
                len += 1;
                next = ChunkLinks.link(next).load(Ordering::Relaxed);
                if next == NONE {
                    break;
                }
            }
            // Each iteration filled exactly one slot of this run.
            let (filled, _) = run.split_at(len);
            chunks::give_all(filled, self.tag);
        }
        let mut node = *self.large.get_mut();
        *self.large.get_mut() = ptr::null_mut();
        while !node.is_null() {
            // SAFETY: each aligned, initialized Large was linked once. Exclusive reset
            // detached the list, so we can move the header out before unmapping its storage.
            let header = unsafe { node.read() };
            node = header.next;
            drop(header.region);
        }
        *self.held_bytes.get_mut() = 0;
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        self.reset();
    }
}

impl core::fmt::Debug for Arena {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Arena")
            .field("tag", &self.tag)
            .field("held", &self.held())
            .field("allocated", &self.allocated())
            .finish()
    }
}

/// Preserve the allocation's provenance. Callers establish the byte range before access.
#[inline]
pub(crate) fn offset(base: NonNull<u8>, by: usize) -> NonNull<u8> {
    NonNull::new(base.as_ptr().wrapping_add(by)).unwrap_or_else(|| crate::sync::abort())
}

/// One task's bump allocator into an [`Arena`]. What it allocates lives as long as the arena.
/// Not `Sync`; it may move to another thread with its task.
///
/// `#[repr(C)]` with its [`Header`] first, so a handle to it is its address ([`Headed`]):
/// [`ArenaLocal::as_arena`].
#[blaze::bump_alloc]
#[repr(C)]
pub struct ArenaLocal<'a> {
    /// The handles' table, made by `Header::of::<ArenaLocal>()` in [`Arena::local`], the one
    /// place a local is made, and never written after.
    header: Header,
    arena: &'a Arena,
    /// The block it bumps in (null: none yet) and the bytes of it used.
    block: Cell<*mut u8>,
    used: Cell<usize>,
}

// SAFETY: the block it bumps in is its own (handed out once by the arena), and the arena is
// `Sync`; moving the local moves that ownership.
unsafe impl Send for ArenaLocal<'_> {}

impl<'a> ArenaLocal<'a> {
    /// The [`Arena`] it allocates from (not a `blaze_own::Arena`: that is
    /// [`ArenaLocal::as_arena`]).
    pub fn arena(&self) -> &'a Arena {
        self.arena
    }

    /// The local as a `blaze_own::Arena`. Its allocation handle supplies `using alloc`
    /// while the local is borrowed. The blocks themselves live as long as the arena.
    #[inline]
    pub fn as_arena(&self) -> blaze_own::Arena<'_> {
        blaze_own::Arena::of_frame(self)
    }

    /// Takes `layout`'s bytes, aligned, for as long as the arena lives.
    #[inline]
    pub fn try_alloc_layout(&self, layout: Layout) -> Result<NonNull<u8>, MemError> {
        if layout.size() == 0 {
            return NonNull::new(ptr::without_provenance_mut(layout.align())).ok_or(MemError::TooLarge {
                tag: self.arena.tag,
                what: "an arena allocation's alignment",
                wanted: layout.align(),
            });
        }
        if let Some(block) = NonNull::new(self.block.get()) {
            let used = self.used.get();
            let base = block.as_ptr().addr();
            let from = base.checked_add(used)
                .and_then(|at| crate::align::checked_align_up(at, layout.align()))
                .and_then(|at| at.checked_sub(base));
            if let Some(from) = from {
                if let Some(end) = from.checked_add(layout.size()).filter(|&end| end <= BLOCK) {
                    self.used.set(end);
                    return Ok(offset(block, from));
                }
            }
        }
        self.refill(layout)
    }

    #[cold]
    fn refill(&self, layout: Layout) -> Result<NonNull<u8>, MemError> {
        if layout.size() > SMALL || layout.align() > SMALL {
            return self.alone(layout);
        }
        let block = self.arena.blocks(1)?;
        // Blocks are aligned to `BLOCK`, so any alignment up to `SMALL` holds at their start.
        self.block.set(block.as_ptr());
        self.used.set(layout.size());
        Ok(block)
    }

    /// Blocks (or a region) of its own for an allocation too big for the local block.
    fn alone(&self, layout: Layout) -> Result<NonNull<u8>, MemError> {
        if layout.align() <= BLOCK && layout.size() <= CHUNK {
            let blocks = crate::align::units_for(layout.size(), BLOCK).max(1);
            let n = u32::try_from(blocks).map_err(|_overflow| MemError::TooLarge {
                tag: self.arena.tag,
                what: "an arena block count",
                wanted: blocks,
            })?;
            return self.arena.blocks(n);
        }
        self.arena.large(layout)
    }

    #[inline]
    #[track_caller]
    pub fn alloc_layout(&self, layout: Layout) -> NonNull<u8> {
        match self.try_alloc_layout(layout) {
            Ok(ptr) => ptr,
            Err(error) => fail(&error),
        }
    }

    /// Places `value` in the arena. Its destructor never runs: the arena forgets it at reset.
    #[inline]
    #[track_caller]
    pub fn alloc<T>(&self, value: T) -> &'a mut T {
        let [slot] = self.alloc_uninit_slice::<T>(1) else {
            fail(&MemError::Exhausted {
                tag: self.arena.tag,
                reserved: 0,
                wanted: core::mem::size_of::<T>(),
            })
        };
        slot.write(value)
    }

    #[inline]
    #[track_caller]
    pub fn alloc_uninit_slice<T>(&self, len: usize) -> &'a mut [MaybeUninit<T>] {
        let layout = match Layout::array::<T>(len) {
            Ok(layout) => layout,
            Err(_) => fail(&MemError::TooLarge {
                tag: self.arena.tag,
                what: "an arena slice",
                wanted: len,
            }),
        };
        let ptr = self.alloc_layout(layout).cast::<MaybeUninit<T>>();
        // SAFETY: Layout::array bounds the exclusive storage by isize::MAX. Even for
        // zero bytes the pointer is non-null and aligned. Reset is excluded for 'a.
        unsafe { slice::from_raw_parts_mut(ptr.as_ptr(), len) }
    }

    #[inline]
    #[track_caller]
    pub fn alloc_slice_copy<T: Copy>(&self, values: &[T]) -> &'a mut [T] {
        copy_into_slots(self.alloc_uninit_slice(values.len()), values)
    }

    #[inline]
    #[track_caller]
    pub fn alloc_slice_fill_with<T>(
        &self,
        len: usize,
        mut f: impl FnMut(usize) -> T,
    ) -> &'a mut [T] {
        let slots = self.alloc_uninit_slice::<T>(len);
        for (i, slot) in slots.iter_mut().enumerate() {
            slot.write(f(i));
        }
        // SAFETY: every slot was written. MaybeUninit<T> has T's layout, and
        // the allocation remains exclusively borrowed for the returned slice.
        unsafe { slice::from_raw_parts_mut(slots.as_mut_ptr().cast::<T>(), len) }
    }

    #[inline]
    #[track_caller]
    pub fn alloc_str(&self, text: &str) -> &'a mut str {
        let bytes = self.alloc_slice_copy(text.as_bytes());
        // SAFETY: a copy of a `str`'s bytes, so UTF-8.
        unsafe { str::from_utf8_unchecked_mut(bytes) }
    }

    /// Collects directly in this arena and freezes the initialized elements for its lifetime.
    pub fn keep<T>(&self, items: impl IntoIterator<Item = T>) -> &'a mut [T] {
        let values = collect_in(self.as_arena(), items);
        let (ptr, len, _) = LinearGuard::dismiss(values).into_raw_parts();
        // SAFETY: construction here fixes the allocation to this local's arena, which lives
        // for 'a. Consuming the vector transfers exclusive access to its initialized prefix.
        unsafe { slice::from_raw_parts_mut(ptr.as_ptr(), len) }
    }

    /// Whether `[ptr, ptr + size)` is in the local block and ends where its free part begins.
    #[inline]
    fn is_top(&self, ptr: NonNull<u8>, size: usize) -> bool {
        let block = self.block.get().addr();
        let at = ptr.as_ptr().addr();
        size != 0
            && block != 0
            && at >= block
            && (block + self.used.get()).checked_sub(size) == Some(at)
    }

    /// The offset of `ptr`, the top allocation, in the local block.
    fn offset_in_block(&self, ptr: NonNull<u8>) -> usize {
        ptr.as_ptr().addr() - self.block.get().addr()
    }
}

// SAFETY: only the owner can release or resize a live allocation. The parent Arena
// reclaims even forgotten blocks in bulk, and reset/drop require ending its borrow.
unsafe impl blaze_own::BumpAlloc for ArenaLocal<'_> {}

// SAFETY: `#[repr(C)]` with `header: Header::of::<ArenaLocal>()` its first field, made in
// `Arena::local` (the only constructor) and never written after: the field is private, and no
// method replaces it. For every `'a`, as `BumpAlloc`'s impl is.
unsafe impl Headed for ArenaLocal<'_> {}

impl<'a> blaze_own::Provide<'a, blaze_own::Alloc<'a>> for ArenaLocal<'_> {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Alloc<'a> {
        blaze_own::Alloc::of(self)
    }
}

impl<'a> blaze_own::Provide<'a, blaze_own::Bump<'a>> for ArenaLocal<'_> {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Bump<'a> {
        blaze_own::Bump::of(self)
    }
}

impl<'a> blaze_own::Provide<'a, blaze_own::Arena<'a>> for ArenaLocal<'_> {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Arena<'a> {
        self.as_arena()
    }
}

// Sound under `min_specialization`: a concrete type, its lifetime standing once. `grow`'s
// in-place branch without its move: only the block that ends where the local block's free part
// begins (`is_top`), so a block of the arena's other locals, of another arena or frame, or an
// earlier block of this local is `Ok(None)`.
impl blaze_own::ExtendTop for ArenaLocal<'_> {
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> blaze_own::Extension {
        // `is_top` holds only with a block (it checks the block is not null).
        let Some(block) = NonNull::new(self.block.get()) else {
            return Ok(None);
        };
        if old.size() == 0 || !self.is_top(ptr, old.size()) || ptr.as_ptr().align_offset(new.align()) != 0 {
            return Ok(None);
        }
        let from = self.offset_in_block(ptr);
        if new.size() > BLOCK - from {
            return Ok(None);
        }
        self.used.set(from + new.size());
        // The local block's pointer, so the block's provenance covers its new bytes.
        Ok(Some(NonNull::slice_from_raw_parts(offset(block, from), new.size())))
    }
}

impl blaze_own::ExtendTop for &ArenaLocal<'_> {
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> blaze_own::Extension {
        // SAFETY: the same owned nonempty block and equal-alignment growth request
        // are forwarded unchanged to the borrowed local.
        unsafe { blaze_own::ExtendTop::extend_top(*self, ptr, old, new) }
    }
}

// SAFETY: blocks come from the local's own block or from blocks and regions the arena hands
// out once each, disjoint and committed. Each stays valid until the arena resets or drops, both
// of which take `&mut Arena` or ownership, impossible while this local (which borrows the arena
// for `'a`) is alive. `deallocate` and `shrink` move only this local's cursor, and only over the
// top block. No allocator operation runs a destructor on the stored bytes.
unsafe impl Allocator for ArenaLocal<'_> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let ptr = self.try_alloc_layout(layout).map_err(crate::error::alloc_error)?;
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if self.is_top(ptr, layout.size()) {
            self.used.set(self.offset_in_block(ptr));
        }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old.size() != 0 && old.align() == new.align() {
            // SAFETY: grow owns this live allocation and cannot reduce its size. Use the
            // block's provenance for the new tail, even if ptr came from a narrower borrow.
            if let Some(block) = unsafe { blaze_own::ExtendTop::extend_top(self, ptr, old, new) }? {
                return Ok(block);
            }
        }
        let to = self.try_alloc_layout(new).map_err(crate::error::alloc_error)?;
        // SAFETY: the caller says `ptr` is a live block of `old.size()` bytes; `to` is fresh
        // and at least as big, so they do not overlap.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), to.as_ptr(), old.size()) };
        Ok(NonNull::slice_from_raw_parts(to, new.size()))
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's guarantees for `grow_zeroed` are those of `grow`.
        let block = unsafe { self.grow(ptr, old, new) }?;
        let tail = block.cast::<u8>().as_ptr().wrapping_add(old.size());
        // SAFETY: `[old.size(), new.size())` is inside the block; chunks are reused, so the
        // bytes are zeroed here rather than assumed.
        unsafe { ptr::write_bytes(tail, 0, new.size() - old.size()) };
        Ok(block)
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if ptr.as_ptr().align_offset(new.align()) != 0 {
            let to = self.try_alloc_layout(new).map_err(crate::error::alloc_error)?;
            // SAFETY: `ptr` is a live block of at least `new.size()` bytes, `to` a fresh one.
            unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), to.as_ptr(), new.size()) };
            return Ok(NonNull::slice_from_raw_parts(to, new.size()));
        }
        if self.is_top(ptr, old.size()) {
            self.used.set(self.offset_in_block(ptr) + new.size());
        }
        Ok(NonNull::slice_from_raw_parts(ptr, new.size()))
    }
}
