//! Hybrid chunk-reclaiming bump allocator ([`ChunkBump`]) over [`crate::chunks`].
//!
//! Carves 64 KiB aligned sub-chunks ([`SUB_CHUNK`]) from 2 MiB chunks taken via [`chunks::take`].
//! Every sub-chunk starts with a 64-byte cache-line-aligned [`SubChunkHeader`] recovered on
//! `deallocate` in **one bitmask instruction** (`addr & !(SUB_CHUNK - 1)`) — **zero
//! per-object headers**:
//!
//! - **Fast bump `allocate`**: aligns cursor in the active sub-chunk, increments `live`, and
//!   returns a pointer with full sub-chunk provenance. Oversized layouts (`size > MAX_BUMP_SIZE`
//!   or `align > MAX_BUMP_ALIGN`) route cleanly to [`Kept`].
//! - **In-place growth (`ExtendTop`)**: when the newest allocation in the active sub-chunk grows
//!   and fits before `SUB_CHUNK`, extends the bump cursor in place with zero copy.
//! - **Immediate reclamation on `deallocate`**: decrements the sub-chunk's `live` count and
//!   rewinds the active sub-chunk's top cursor on LIFO frees. Whenever a sealed sub-chunk's `live`
//!   reaches `0` (or the active sub-chunk empties an entire 2 MiB chunk), the sub-chunk is
//!   reclaimed immediately; once all 32 sub-chunks of a 2 MiB chunk are free, the 2 MiB chunk is
//!   returned immediately to [`chunks::give`].
//! - **Zero external metadata allocations**: each 2 MiB chunk stores its 64-byte [`ChunkMeta`]
//!   intrusively at bytes `64..128` of sub-chunk 0 (leaving sub-chunk 0's payload floor at `128`
//!   and sub-chunks `1..31` at `64`).

use core::{
    alloc::{AllocError, Allocator, Layout},
    cell::Cell,
    fmt,
    marker::PhantomData,
    mem::{align_of, size_of},
    ptr::{self, NonNull},
};

use blaze_own::{Alloc, ExtendTop, Extension, Headed, Header};

use crate::{
    Tag,
    align::checked_align_up,
    blocks::Kept,
    chunks::{self, CHUNK, Chunk},
};

/// Size and alignment of one bump sub-chunk: 64 KiB (`32` per 2 MiB [`chunks::CHUNK`]).
pub const SUB_CHUNK: usize = 64 << 10;

/// Number of 64 KiB sub-chunks inside one 2 MiB [`chunks::CHUNK`].
pub const SUB_CHUNKS_PER_CHUNK: usize = CHUNK / SUB_CHUNK;

/// Size of the cache-line-aligned [`SubChunkHeader`] at offset `0` of every sub-chunk.
const SUB_HEADER_SIZE: usize = 64;

/// Size of the cache-line-aligned [`ChunkMeta`] placed at offset `64` of sub-chunk 0.
const CHUNK_META_SIZE: usize = 64;

/// Maximum byte size routed to bump sub-chunks (32 KiB); larger blocks route to [`Kept`].
pub const MAX_BUMP_SIZE: usize = SUB_CHUNK / 2;

/// Maximum alignment routed to bump sub-chunks (4 KiB); stricter alignments route to [`Kept`].
pub const MAX_BUMP_ALIGN: usize = 4096;

/// Debug sentinel written into every initialized [`SubChunkHeader`].
const SUB_MAGIC: u32 = 0xB04D_50BC;

const _: () = {
    assert!(SUB_CHUNK.is_power_of_two());
    assert!(crate::os::RESERVE_ALIGN % SUB_CHUNK == 0);
    assert!(CHUNK % SUB_CHUNK == 0);
    assert!(SUB_CHUNKS_PER_CHUNK == 32);
    assert!(size_of::<SubChunkHeader>() == SUB_HEADER_SIZE);
    assert!(align_of::<SubChunkHeader>() == SUB_HEADER_SIZE);
    assert!(size_of::<ChunkMeta>() == CHUNK_META_SIZE);
    assert!(align_of::<ChunkMeta>() == CHUNK_META_SIZE);
    // Any non-oversized allocation is guaranteed to fit inside a fresh sub-chunk (even sub-chunk 0).
    assert!(MAX_BUMP_ALIGN + MAX_BUMP_SIZE <= SUB_CHUNK);
};

#[inline(always)]
const fn is_oversized(layout: Layout) -> bool {
    layout.size() > MAX_BUMP_SIZE || layout.align() > MAX_BUMP_ALIGN
}

#[inline(always)]
fn dangling_for(layout: Layout) -> Result<NonNull<u8>, AllocError> {
    NonNull::new(ptr::without_provenance_mut(layout.align())).ok_or(AllocError)
}

/// Header offsets are bounded by SUB_CHUNK, including the one-past-end cursor.
#[inline]
fn sub_offset(offset: usize) -> u32 {
    let Ok(offset) = u32::try_from(offset) else { crate::sync::abort() };
    offset
}

/// Intrusive 64-byte header at offset `0` of each 64 KiB sub-chunk.
///
/// Recovered from any sub-chunk allocation address via `addr & !(SUB_CHUNK - 1)`.
#[repr(C, align(64))]
struct SubChunkHeader {
    /// Owning 2 MiB chunk metadata at `chunk_base + 64`.
    chunk: NonNull<ChunkMeta>,
    /// Number of live allocations in this sub-chunk.
    live: Cell<u32>,
    /// Current bump cursor byte offset within `[floor..=SUB_CHUNK]`.
    cursor: Cell<u32>,
    /// First usable payload byte offset (`128` for sub-chunk 0, `64` for sub-chunks `1..31`).
    floor: u32,
    /// Index `0..32` of this sub-chunk within its parent 2 MiB chunk.
    sub_idx: u8,
    /// `true` once this sub-chunk is no longer `ChunkBump::active`.
    sealed: Cell<bool>,
    _pad: [u8; 2],
    /// Debug sentinel (`SUB_MAGIC`) verified on every `deallocate`.
    magic: u32,
    _pad2: [u8; 36],
}

/// Intrusive 64-byte metadata for one 2 MiB [`Chunk`], stored at bytes `64..128` of sub-chunk 0.
///
/// Because a 2 MiB chunk is never returned to [`chunks::give`] until all 32 sub-chunks are free
/// (`free_mask == u32::MAX`), this metadata stays live for the entire lifetime of every sub-chunk
/// carved from the chunk.
#[repr(C, align(64))]
struct ChunkMeta {
    /// Base pointer of the 2 MiB chunk with full 2 MiB provenance (`chunks::Chunk::ptr`).
    chunk_base: NonNull<u8>,
    /// Doubly-linked list of all 2 MiB chunks owned by the [`ChunkBump`].
    all_prev: Cell<Option<NonNull<ChunkMeta>>>,
    all_next: Cell<Option<NonNull<ChunkMeta>>>,
    /// Doubly-linked list of 2 MiB chunks with `free_mask != 0`.
    avail_prev: Cell<Option<NonNull<ChunkMeta>>>,
    avail_next: Cell<Option<NonNull<ChunkMeta>>>,
    /// Packed [`chunks::Chunk`] index returned to [`chunks::give`] when all 32 sub-chunks empty.
    chunk_index: u32,
    /// Bit `i` is `1` iff sub-chunk `i` (`0..32`) is free and available for activation.
    ///
    /// Invariant: this `ChunkMeta` is linked into `ChunkBump::avail_chunks` iff `free_mask != 0`.
    free_mask: Cell<u32>,
    _pad: [u32; 4],
}

/// Hybrid chunk-reclaiming bump allocator over 2 MiB [`crate::chunks`] and 64 KiB sub-chunks.
///
/// `#[repr(C)]` with [`Header`] first so [`Alloc::of`] hands out a one-word erased handle
/// ([`Headed`]). Single-threaded (`!Sync`) for zero-atomic bump allocation and O(1) bitmask
/// deallocation; `Send` because all owned chunks and metadata move with it.
///
/// Return allocations through `Allocator::deallocate`. Dropping the bump releases its chunks,
/// but oversized blocks belong to `Kept` and require an individual deallocation.
#[repr(C)]
pub struct ChunkBump {
    /// First field so `ChunkBump` satisfies [`Headed`] invariant 1.
    header: Header,
    /// Currently active 64 KiB sub-chunk receiving bump allocations.
    active: Cell<Option<NonNull<SubChunkHeader>>>,
    /// Head of intrusive doubly-linked list of all owned 2 MiB chunks.
    all_chunks: Cell<Option<NonNull<ChunkMeta>>>,
    /// Head of intrusive doubly-linked list of owned 2 MiB chunks with `free_mask != 0`.
    avail_chunks: Cell<Option<NonNull<ChunkMeta>>>,
    /// Count of 2 MiB chunks currently held from [`chunks::take`].
    chunk_count: Cell<usize>,
    /// Total live non-zero-sized allocations (sub-chunk + oversized).
    live_allocs: Cell<usize>,
    /// Live sub-chunk requests plus the full class sizes of live oversized blocks.
    live_bytes: Cell<usize>,
    /// Subsystem tag passed to [`chunks::take`]/[`chunks::give`] and oversized [`Kept`].
    tag: Tag,
    /// Opt out of `Sync` (interior mutability via `Cell`); `Send` is implemented explicitly.
    _not_sync: PhantomData<*mut ()>,
}

// SAFETY: `ChunkBump` uniquely owns all 2 MiB chunks in `all_chunks` and stores no thread-local
// references; `chunks::give` accepts a chunk on any thread. Not `Sync`, so no concurrent access.
unsafe impl Send for ChunkBump {}

impl ChunkBump {
    /// Creates an empty `ChunkBump` tagged with `tag`. Allocates zero chunks until the first
    /// non-zero, non-oversized allocation.
    #[inline]
    pub fn new(tag: Tag) -> ChunkBump {
        ChunkBump {
            header: Header::of::<ChunkBump>(),
            active: Cell::new(None),
            all_chunks: Cell::new(None),
            avail_chunks: Cell::new(None),
            chunk_count: Cell::new(0),
            live_allocs: Cell::new(0),
            live_bytes: Cell::new(0),
            tag,
            _not_sync: PhantomData,
        }
    }

    /// One-word erased [`Alloc`] handle borrowing this `ChunkBump`.
    #[inline]
    pub fn alloc(&self) -> Alloc<'_> {
        Alloc::of(self)
    }

    /// Subsystem memory tag of this allocator.
    #[inline]
    pub const fn tag(&self) -> Tag {
        self.tag
    }

    /// Number of 2 MiB chunks currently held from [`crate::chunks`].
    #[inline]
    pub fn chunks_held(&self) -> usize {
        self.chunk_count.get()
    }

    /// Number of live non-zero-sized allocations (sub-chunk + oversized).
    #[inline]
    pub fn live_allocs(&self) -> usize {
        self.live_allocs.get()
    }

    /// Live bytes, counting requested sizes for sub-chunk allocations and the full
    /// returned class size for oversized allocations, including spare capacity.
    #[inline]
    pub fn live_bytes(&self) -> usize {
        self.live_bytes.get()
    }

    #[inline]
    fn replace_oversized_bytes(&self, old: Layout, new_len: usize) {
        // Any fitting old layout selects the same class, even if its size differs
        // from the original request.
        // A live Kept block always has a class. Losing it after a resize cannot be undone.
        let held = Kept::held(old).unwrap_or_else(|_| crate::sync::abort());
        self.live_bytes.set(self.live_bytes.get() - held + new_len);
    }

    #[inline]
    fn link_all(&self, meta_ptr: NonNull<ChunkMeta>) {
        let head = self.all_chunks.get();
        // SAFETY: `meta_ptr` is an initialized `ChunkMeta` exclusively owned by `self`.
        let meta = unsafe { meta_ptr.as_ref() };
        meta.all_prev.set(None);
        meta.all_next.set(head);
        if let Some(h) = head {
            // SAFETY: every node in `all_chunks` is a live `ChunkMeta` owned by `self`.
            unsafe { h.as_ref() }.all_prev.set(Some(meta_ptr));
        }
        self.all_chunks.set(Some(meta_ptr));
    }

    #[inline]
    fn unlink_all(&self, meta_ptr: NonNull<ChunkMeta>) {
        // SAFETY: `meta_ptr` is a live `ChunkMeta` currently linked in `all_chunks`.
        let meta = unsafe { meta_ptr.as_ref() };
        let prev = meta.all_prev.replace(None);
        let next = meta.all_next.replace(None);
        match prev {
            // SAFETY: `prev` is a live predecessor in `all_chunks`.
            Some(p) => unsafe { p.as_ref() }.all_next.set(next),
            None => self.all_chunks.set(next),
        }
        if let Some(n) = next {
            // SAFETY: `next` is a live successor in `all_chunks`.
            unsafe { n.as_ref() }.all_prev.set(prev);
        }
    }

    #[inline]
    fn link_avail(&self, meta_ptr: NonNull<ChunkMeta>) {
        let head = self.avail_chunks.get();
        // SAFETY: `meta_ptr` is an initialized `ChunkMeta` exclusively owned by `self`.
        let meta = unsafe { meta_ptr.as_ref() };
        meta.avail_prev.set(None);
        meta.avail_next.set(head);
        if let Some(h) = head {
            // SAFETY: every node in `avail_chunks` is a live `ChunkMeta` owned by `self`.
            unsafe { h.as_ref() }.avail_prev.set(Some(meta_ptr));
        }
        self.avail_chunks.set(Some(meta_ptr));
    }

    #[inline]
    fn unlink_avail(&self, meta_ptr: NonNull<ChunkMeta>) {
        // SAFETY: `meta_ptr` is a live `ChunkMeta` currently linked in `avail_chunks`.
        let meta = unsafe { meta_ptr.as_ref() };
        let prev = meta.avail_prev.replace(None);
        let next = meta.avail_next.replace(None);
        match prev {
            // SAFETY: `prev` is a live predecessor in `avail_chunks`.
            Some(p) => unsafe { p.as_ref() }.avail_next.set(next),
            None => self.avail_chunks.set(next),
        }
        if let Some(n) = next {
            // SAFETY: `next` is a live successor in `avail_chunks`.
            unsafe { n.as_ref() }.avail_prev.set(prev);
        }
    }

    /// Takes a fresh 2 MiB chunk from [`chunks::take`], initializes its intrusive [`ChunkMeta`]
    /// at `chunk_base + 64`, and links it into `all_chunks` and `avail_chunks`.
    #[cold]
    fn take_new_chunk(&self) -> Result<NonNull<ChunkMeta>, AllocError> {
        let chunk = chunks::take(self.tag).map_err(crate::error::alloc_error)?;
        let chunk_base = chunk.ptr();
        let chunk_index = chunk.index();
        debug_assert!(chunk_base.as_ptr().addr() % SUB_CHUNK == 0);
        // A caller may return a pointer reborrowed from just the payload. Expose the
        // mapping's provenance for header_from_ptr before handing out any payloads.
        let _ = chunk_base.as_ptr().expose_provenance();

        // `chunk_base` is a 64 KiB-aligned, 2 MiB-committed block owned by `self`;
        // bytes `64..128` are 64-byte aligned and reserved exclusively for `ChunkMeta`.
        let meta_ptr: NonNull<ChunkMeta> = crate::arena::offset(chunk_base, SUB_HEADER_SIZE).cast();
        // SAFETY: `meta_ptr` is valid, 64-byte aligned, and unaliased.
        unsafe {
            meta_ptr.as_ptr().write(ChunkMeta {
                chunk_base,
                all_prev: Cell::new(None),
                all_next: Cell::new(None),
                avail_prev: Cell::new(None),
                avail_next: Cell::new(None),
                chunk_index,
                free_mask: Cell::new(u32::MAX),
                _pad: [0; 4],
            });
        }
        self.link_all(meta_ptr);
        self.link_avail(meta_ptr);
        self.chunk_count.set(self.chunk_count.get() + 1);
        Ok(meta_ptr)
    }

    /// Prepares one free 64 KiB sub-chunk, taking a new 2 MiB chunk if needed.
    #[cold]
    fn prepare_sub_chunk(&self) -> Result<NonNull<SubChunkHeader>, AllocError> {
        let meta_ptr = match self.avail_chunks.get() {
            Some(meta) => meta,
            None => self.take_new_chunk()?,
        };
        // SAFETY: `meta_ptr` is a live `ChunkMeta` owned by `self` with `free_mask != 0`.
        let meta = unsafe { meta_ptr.as_ref() };
        let mask = meta.free_mask.get();
        debug_assert!(mask != 0, "avail_chunks node must have at least one free sub-chunk");
        let sub_idx = crate::index(mask.trailing_zeros());
        debug_assert!(sub_idx < SUB_CHUNKS_PER_CHUNK);

        let new_mask = mask & !(1u32 << sub_idx);
        meta.free_mask.set(new_mask);
        if new_mask == 0 {
            self.unlink_avail(meta_ptr);
        }

        let floor = if sub_idx == 0 {
            sub_offset(SUB_HEADER_SIZE + CHUNK_META_SIZE)
        } else {
            sub_offset(SUB_HEADER_SIZE)
        };

        // `sub_idx < 32`, so `sub_idx * SUB_CHUNK < CHUNK`; `chunk_base` is 64 KiB aligned
        // so `sub_ptr` is 64 KiB aligned and within the 2 MiB committed chunk.
        let sub_ptr: NonNull<SubChunkHeader> =
            crate::arena::offset(meta.chunk_base, sub_idx * SUB_CHUNK).cast();
        // SAFETY: sub-chunk `sub_idx` was free (bit was set in `free_mask`), so no live pointer
        // aliases its header; writing `SubChunkHeader` initializes bytes `0..64` of the sub-chunk.
        unsafe {
            sub_ptr.as_ptr().write(SubChunkHeader {
                chunk: meta_ptr,
                live: Cell::new(0),
                cursor: Cell::new(floor),
                floor,
                sub_idx: u8::try_from(sub_idx).unwrap_or_else(|_| crate::sync::abort()),
                sealed: Cell::new(false),
                _pad: [0; 2],
                magic: SUB_MAGIC,
                _pad2: [0; 36],
            });
        }
        Ok(sub_ptr)
    }

    /// Reclaims an empty sub-chunk (`live == 0`, no longer active). If all 32 sub-chunks of its
    /// parent 2 MiB chunk are now free, returns the 2 MiB chunk immediately to [`chunks::give`].
    fn reclaim_sub_chunk(&self, sub_ptr: NonNull<SubChunkHeader>) {
        #[cfg(all(test, not(blaze_check)))]
        if tests::plant_skip_reclaim() {
            return;
        }

        let (meta_ptr, sub_idx) = {
            // SAFETY: the detached header stays live until its bit is set below.
            let sub = unsafe { sub_ptr.as_ref() };
            debug_assert_eq!(sub.magic, SUB_MAGIC);
            debug_assert_eq!(sub.live.get(), 0);
            (sub.chunk, usize::from(sub.sub_idx))
        };
        debug_assert!(sub_idx < SUB_CHUNKS_PER_CHUNK);

        // SAFETY: `meta_ptr` stays live until all 32 sub-chunks of its chunk are reclaimed.
        let meta = unsafe { meta_ptr.as_ref() };
        let old_mask = meta.free_mask.get();
        let bit = 1u32 << sub_idx;
        debug_assert!(old_mask & bit == 0, "ChunkBump double reclaim of sub-chunk {sub_idx}");
        let mut new_mask = old_mask | bit;
        // If `self.active` is an empty (`live == 0`) sibling sub-chunk of this same 2 MiB chunk
        // and reclaiming `sub_idx` leaves all other 31 sub-chunks free, release `self.active` too
        // so the whole 2 MiB chunk returns immediately to `chunks::give`.
        if new_mask != u32::MAX {
            if let Some(active_ptr) = self.active.get() {
                // SAFETY: `active_ptr` is `self`'s live active `SubChunkHeader`.
                let active = unsafe { active_ptr.as_ref() };
                if active.chunk == meta_ptr
                    && active.live.get() == 0
                    && (new_mask | (1u32 << active.sub_idx)) == u32::MAX
                {
                    self.active.set(None);
                    new_mask = u32::MAX;
                }
            }
        }
        meta.free_mask.set(new_mask);

        if new_mask == u32::MAX {
            // All 32 sub-chunks are free: return the entire 2 MiB chunk immediately.
            if old_mask != 0 {
                self.unlink_avail(meta_ptr);
            }
            self.unlink_all(meta_ptr);
            let chunk_index = meta.chunk_index;
            self.chunk_count.set(self.chunk_count.get() - 1);
            chunks::give(Chunk::from_index(chunk_index), self.tag);
        } else if old_mask == 0 {
            // Transitioned from 0 -> 1 free sub-chunks: rejoin `avail_chunks`.
            self.link_avail(meta_ptr);
        }
    }

    /// Fast-path bump allocation inside a single sub-chunk. Returns `None` if `layout` does not
    /// fit in the remaining bytes of `sub_ptr`.
    #[inline(always)]
    fn try_bump_in(&self, sub_ptr: NonNull<SubChunkHeader>, layout: Layout) -> Option<NonNull<[u8]>> {
        // SAFETY: `sub_ptr` is an active or freshly prepared header exclusively owned by `self`.
        let sub = unsafe { sub_ptr.as_ref() };
        let cur = crate::index(sub.cursor.get());
        let start = checked_align_up(cur, layout.align())?;
        let end = start.checked_add(layout.size())?;
        if end > SUB_CHUNK {
            return None;
        }
        sub.cursor.set(sub_offset(end));
        sub.live.set(sub.live.get() + 1);
        self.live_allocs.set(self.live_allocs.get() + 1);
        self.live_bytes.set(self.live_bytes.get() + layout.size());

        // `start >= sub.floor`, `end <= SUB_CHUNK`, and `sub_ptr` carries provenance
        // over the entire 2 MiB chunk (derived from `meta.chunk_base`); the sub-chunk base is
        // 64 KiB aligned and `layout.align() <= 4096`, so `sub_ptr + start` is aligned to
        // `layout.align()` and disjoint from all other live allocations.
        let ptr = crate::arena::offset(sub_ptr.cast::<u8>(), start);
        Some(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    /// Recovers the 64 KiB-aligned [`SubChunkHeader`] from any sub-chunk allocation pointer in
    /// one bitmask instruction (`addr & !(SUB_CHUNK - 1)`).
    ///
    /// This computes an address only. Dereferencing it requires a live, nonempty
    /// sub-chunk allocation, which pins the mapping exposed in `take_new_chunk`.
    #[inline(always)]
    fn header_from_ptr(ptr: NonNull<u8>) -> (NonNull<SubChunkHeader>, usize) {
        let addr = ptr.as_ptr().addr();
        let sub_addr = addr & !(SUB_CHUNK - 1);
        // Recover the provenance exposed in take_new_chunk, not the caller's
        // potentially narrower payload provenance. The live block pins the chunk.
        let raw = ptr::with_exposed_provenance_mut::<SubChunkHeader>(sub_addr);
        let sub_ptr = NonNull::new(raw).unwrap_or_else(|| crate::sync::abort());
        (sub_ptr, addr - sub_addr)
    }

    /// Test-only helper: verifies that a non-oversized `[ptr, ptr + size)` lies strictly inside
    /// an active or live sealed sub-chunk's `[floor, cursor)` range owned by `self`.
    #[cfg(all(test, not(blaze_check)))]
    fn holds_sub_alloc(&self, ptr: NonNull<u8>, size: usize) -> bool {
        let addr = ptr.as_ptr().addr();
        let Some(end) = addr.checked_add(size) else {
            return false;
        };
        let mut cur = self.all_chunks.get();
        while let Some(meta_ptr) = cur {
            // SAFETY: every node in `all_chunks` is a live `ChunkMeta` owned by `self`.
            let meta = unsafe { meta_ptr.as_ref() };
            let base = meta.chunk_base.as_ptr().addr();
            if size != 0 && addr >= base && end <= base + CHUNK {
                let sub_idx = (addr - base) / SUB_CHUNK;
                if meta.free_mask.get() & (1u32 << sub_idx) != 0 {
                    return false;
                }
                let sub_base = base + sub_idx * SUB_CHUNK;
                // The nonempty range fits this chunk, so its index is below 32.
                let sub_ptr: NonNull<SubChunkHeader> =
                    crate::arena::offset(meta.chunk_base, sub_idx * SUB_CHUNK).cast();
                // SAFETY: the clear bit identifies an initialized, aligned header.
                let sub = unsafe { sub_ptr.as_ref() };
                if sub.magic != SUB_MAGIC || sub.live.get() == 0 {
                    return false;
                }
                let lo = sub_base + crate::index(sub.floor);
                let hi = sub_base + crate::index(sub.cursor.get());
                return addr >= lo && end <= hi;
            }
            cur = meta.all_next.get();
        }
        false
    }
}

impl Drop for ChunkBump {
    fn drop(&mut self) {
        self.active.set(None);
        self.avail_chunks.set(None);
        let mut cur = self.all_chunks.replace(None);
        while let Some(meta_ptr) = cur {
            let (next, chunk_index) = {
                // SAFETY: this node is still owned. Copy both fields before giving it back.
                let meta = unsafe { meta_ptr.as_ref() };
                (meta.all_next.get(), meta.chunk_index)
            };
            chunks::give(Chunk::from_index(chunk_index), self.tag);
            cur = next;
        }
        self.chunk_count.set(0);
    }
}

impl fmt::Debug for ChunkBump {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChunkBump")
            .field("tag", &self.tag)
            .field("chunks_held", &self.chunks_held())
            .field("live_allocs", &self.live_allocs())
            .field("live_bytes", &self.live_bytes())
            .finish()
    }
}

// SAFETY: non-oversized allocations come from disjoint ranges of committed 64 KiB sub-chunks
// aligned to 64 KiB, oversized allocations delegate to `Kept`, and ZSTs return aligned dangling
// pointers. Bump blocks return exactly the requested length. Any fitting layout for
// a Kept block retains its alignment and at least the requested size, so it stays oversized.
unsafe impl Allocator for ChunkBump {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(NonNull::slice_from_raw_parts(dangling_for(layout)?, 0));
        }
        if is_oversized(layout) {
            let block = Kept(self.tag).allocate(layout)?;
            self.live_allocs.set(self.live_allocs.get() + 1);
            self.live_bytes.set(self.live_bytes.get() + block.len());
            return Ok(block);
        }

        if let Some(sub_ptr) = self.active.get() {
            if let Some(block) = self.try_bump_in(sub_ptr, layout) {
                return Ok(block);
            }
        }

        // A failed refill leaves the old tail available for a smaller request or a LIFO free.
        let sub_ptr = self.prepare_sub_chunk()?;
        // The compile-time size and alignment bounds guarantee a fresh sub-chunk fits.
        let block = self.try_bump_in(sub_ptr, layout).unwrap_or_else(|| crate::sync::abort());
        if let Some(old) = self.active.replace(Some(sub_ptr)) {
            // SAFETY: replace detached the live active header after any reentrant refill.
            let sub = unsafe { old.as_ref() };
            sub.sealed.set(true);
            if sub.live.get() == 0 {
                self.reclaim_sub_chunk(old);
            }
        }
        Ok(block)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(NonNull::slice_from_raw_parts(dangling_for(layout)?, 0));
        }
        if is_oversized(layout) {
            let block = Kept(self.tag).allocate_zeroed(layout)?;
            self.live_allocs.set(self.live_allocs.get() + 1);
            self.live_bytes.set(self.live_bytes.get() + block.len());
            return Ok(block);
        }
        let block = self.allocate(layout)?;
        // SAFETY: `block` is a freshly allocated, unaliased range of `layout.size()` bytes.
        unsafe { block.cast::<u8>().as_ptr().write_bytes(0, layout.size()) };
        Ok(block)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        if is_oversized(layout) {
            self.live_allocs.set(self.live_allocs.get() - 1);
            self.replace_oversized_bytes(layout, 0);
            // SAFETY: caller upholds `Allocator::deallocate`'s contract; oversized layouts are
            // always allocated through `Kept(self.tag)`.
            unsafe { Kept(self.tag).deallocate(ptr, layout) };
            return;
        }

        let (sub_ptr, ptr_off) = Self::header_from_ptr(ptr);
        // SAFETY: the caller's live bump block pins this aligned header in the exposed
        // mapping. No access through `sub` follows reclamation on either path.
        let sub = unsafe { sub_ptr.as_ref() };
        debug_assert_eq!(sub.magic, SUB_MAGIC, "ChunkBump::deallocate: invalid sub-chunk header");
        let prev_live = sub.live.get();
        debug_assert!(prev_live > 0, "ChunkBump::deallocate: double free");
        let new_live = prev_live - 1;
        // A moving resize still has the old pointer in the caller until it returns.
        // Once retirement starts, unwinding through chunk publication would revive it.
        let retiring = crate::sync::DropGuard::new((), |()| crate::sync::abort());
        sub.live.set(new_live);

        self.live_allocs.set(self.live_allocs.get() - 1);
        self.live_bytes.set(self.live_bytes.get().saturating_sub(layout.size()));

        if new_live == 0 {
            if sub.sealed.get() {
                // Sealed sub-chunk reached zero live allocations: reclaim immediately.
                self.reclaim_sub_chunk(sub_ptr);
            } else {
                // Active sub-chunk reached zero live allocations: if all 31 sibling sub-chunks
                // in its 2 MiB chunk are already free, release the entire 2 MiB chunk immediately;
                // otherwise rewind cursor to `floor` for O(1) reuse.
                // SAFETY: the active sub-chunk pins its parent's initialized metadata.
                let free = unsafe { sub.chunk.as_ref() }.free_mask.get();
                let chunk_would_empty = (free | (1u32 << sub.sub_idx)) == u32::MAX;
                if chunk_would_empty {
                    self.active.set(None);
                    self.reclaim_sub_chunk(sub_ptr);
                } else {
                    sub.cursor.set(sub.floor);
                }
            }
        } else if !sub.sealed.get() && ptr_off + layout.size() == crate::index(sub.cursor.get()) {
            // LIFO deallocation of the newest block in the active sub-chunk: rewind bump cursor.
            sub.cursor.set(sub_offset(ptr_off));
        }
        crate::sync::DropGuard::dismiss(retiring);
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        debug_assert!(new.size() >= old.size());
        if old.size() == 0 {
            return self.allocate(new);
        }
        if is_oversized(old) && is_oversized(new) {
            // SAFETY: caller upholds `Allocator::grow`'s contract; both layouts are oversized.
            let block = unsafe { Kept(self.tag).grow(ptr, old, new) }?;
            self.replace_oversized_bytes(old, block.len());
            return Ok(block);
        }
        if !is_oversized(old) && !is_oversized(new) && old.align() == new.align() {
            // SAFETY: the live block grows with unchanged alignment as ExtendTop requires.
            if let Some(block) = unsafe { ExtendTop::extend_top(self, ptr, old, new) }? {
                return Ok(block);
            }
        }
        let block = self.allocate(new)?;
        // SAFETY: `ptr` holds `old.size()` readable bytes, `block` is a fresh disjoint block of
        // at least `new.size() >= old.size()` bytes.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), old.size()) };
        // SAFETY: `ptr` was allocated with `old` and is no longer used after returning `Ok`.
        unsafe { self.deallocate(ptr, old) };
        Ok(block)
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        debug_assert!(new.size() >= old.size());
        if old.size() == 0 {
            return self.allocate_zeroed(new);
        }
        if is_oversized(old) && is_oversized(new) {
            // SAFETY: caller upholds `Allocator::grow_zeroed`'s contract; both layouts are oversized.
            let block = unsafe { Kept(self.tag).grow_zeroed(ptr, old, new) }?;
            self.replace_oversized_bytes(old, block.len());
            return Ok(block);
        }
        // SAFETY: caller upholds `Allocator::grow_zeroed`'s contract for `ptr`, `old`, and `new`.
        let block = unsafe { self.grow(ptr, old, new) }?;
        let extra = block.len().saturating_sub(old.size());
        if extra > 0 {
            // SAFETY: the caller owns the full returned block, including any class slack.
            unsafe { block.cast::<u8>().as_ptr().add(old.size()).write_bytes(0, extra) };
        }
        Ok(block)
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        debug_assert!(new.size() <= old.size());
        if new.size() == 0 {
            let dangling = dangling_for(new)?;
            // SAFETY: caller hands back `ptr` of `old` to be replaced by a zero-size block.
            unsafe { self.deallocate(ptr, old) };
            return Ok(NonNull::slice_from_raw_parts(dangling, 0));
        }
        if is_oversized(old) && is_oversized(new) {
            // SAFETY: caller upholds `Allocator::shrink`'s contract; both layouts are oversized.
            let block = unsafe { Kept(self.tag).shrink(ptr, old, new) }?;
            self.replace_oversized_bytes(old, block.len());
            return Ok(block);
        }
        if !is_oversized(old) && !is_oversized(new) && ptr.as_ptr().addr() % new.align() == 0 {
            let (sub_ptr, ptr_off) = Self::header_from_ptr(ptr);
            // SAFETY: the caller's live bump block pins its aligned header in the exposed mapping.
            let sub = unsafe { sub_ptr.as_ref() };
            debug_assert_eq!(sub.magic, SUB_MAGIC);
            if !sub.sealed.get() && ptr_off + old.size() == crate::index(sub.cursor.get()) {
                sub.cursor.set(sub_offset(ptr_off + new.size()));
            }
            self.live_bytes.set(self.live_bytes.get().saturating_sub(old.size() - new.size()));
            return Ok(NonNull::slice_from_raw_parts(ptr, new.size()));
        }
        let block = self.allocate(new)?;
        // SAFETY: `ptr` holds at least `new.size()` bytes; `block` is fresh and disjoint.
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), new.size()) };
        // SAFETY: `ptr` was allocated with `old` and is replaced by `block`.
        unsafe { self.deallocate(ptr, old) };
        Ok(block)
    }
}

// SAFETY: `ChunkBump` is `#[repr(C)]` with private first field `header: Header::of::<Self>()`,
// never mutated after construction; every `Alloc` borrows `&self`, keeping it pinned.
unsafe impl Headed for ChunkBump {}

impl<'a> blaze_own::Provide<'a, blaze_own::Alloc<'a>> for ChunkBump {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Alloc<'a> {
        blaze_own::Alloc::of(self)
    }
}

// Sound under `min_specialization`: concrete type `ChunkBump` (see `blaze_own::spec`).
// Decides purely on addresses against `self.active` without dereferencing `ptr`, so a block from
// another allocator or a sealed sub-chunk safely returns `Ok(None)`.
impl ExtendTop for ChunkBump {
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        if old.size() == 0 || is_oversized(old) || is_oversized(new) {
            return Ok(None);
        }
        let Some(sub_ptr) = self.active.get() else {
            return Ok(None);
        };
        let sub_addr = sub_ptr.as_ptr().addr();
        let ptr_addr = ptr.as_ptr().addr();
        // SAFETY: `sub_ptr` is `self`'s live active `SubChunkHeader`.
        let sub = unsafe { sub_ptr.as_ref() };
        let floor_addr = sub_addr + crate::index(sub.floor);
        if ptr_addr < floor_addr || ptr_addr >= sub_addr + SUB_CHUNK {
            return Ok(None);
        }
        let ptr_off = ptr_addr - sub_addr;
        if ptr_off + old.size() != crate::index(sub.cursor.get()) || ptr_addr % new.align() != 0 {
            return Ok(None);
        }
        let Some(new_end) = ptr_off.checked_add(new.size()) else {
            return Ok(None);
        };
        if new_end > SUB_CHUNK {
            return Ok(None);
        }
        sub.cursor.set(sub_offset(new_end));
        self.live_bytes.set(self.live_bytes.get() + (new.size() - old.size()));
        // Re-derive from `sub_ptr` so the returned slice has full sub-chunk provenance.
        // `ptr_off >= sub.floor` and `new_end <= SUB_CHUNK`.
        let at = crate::arena::offset(sub_ptr.cast::<u8>(), ptr_off);
        Ok(Some(NonNull::slice_from_raw_parts(at, new.size())))
    }
}

impl ExtendTop for &ChunkBump {
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        // SAFETY: same live, exclusive block and same-alignment growth as the caller supplied.
        unsafe { ExtendTop::extend_top(*self, ptr, old, new) }
    }
}

#[cfg(all(test, not(blaze_check)))]
mod tests {
    use core::{
        alloc::{Allocator, Layout},
        cell::Cell,
        mem::MaybeUninit,
        ptr::NonNull,
        slice,
    };
    use std::{format, string::String, vec::Vec};

    use blaze_own::ExtendTop;
    use blaze_sim::{Broke, Config, Tape};

    use super::*;

    std::thread_local! {
        static SKIP_RECLAIM: Cell<bool> = const { Cell::new(false) };
    }

    pub(super) fn plant_skip_reclaim() -> bool {
        SKIP_RECLAIM.with(Cell::get)
    }

    #[derive(Clone, Copy, Debug)]
    enum Plant {
        Clean,
        /// `ChunkBump::reclaim_sub_chunk` skips reclaiming emptied sub-chunks, leaking 2 MiB
        /// chunks even after every allocation is freed.
        SkipReclaim,
    }

    struct PlantGuard(bool);

    impl Drop for PlantGuard {
        fn drop(&mut self) {
            SKIP_RECLAIM.with(|p| p.set(self.0));
        }
    }

    struct LiveBlock {
        ptr: NonNull<u8>,
        layout: Layout,
        model: Vec<u8>,
    }

    fn oracle(msg: String) -> Broke {
        Broke::Oracle(msg)
    }

    fn pattern_byte(seed: u64, i: usize) -> u8 {
        seed.to_le_bytes()[0].wrapping_mul(31) ^ i.to_le_bytes()[0].wrapping_mul(17) ^ 0x5A
    }

    fn draw_layout(tape: &Tape) -> Layout {
        let align = 1usize << tape.below(13, "align_pow2"); // 1..=4096
        let size = match tape.below(10, "size_bucket") {
            0 => 0,                                                       // ZST
            1..=5 => 1 + tape.index(1024, "small_size"),         // 1..=1024 B
            6..=8 => 1025 + tape.index(MAX_BUMP_SIZE - 1024, "med_size"), // up to 32 KiB
            _ => MAX_BUMP_SIZE + 1 + tape.index(64 << 10, "oversized"),   // > 32 KiB
        };
        Layout::from_size_align(size, align).expect("valid drawn layout")
    }

    fn check_disjoint_and_placed(bump: &ChunkBump, live: &[LiveBlock]) -> Result<(), Broke> {
        let mut expected_allocs = 0usize;
        let mut expected_bytes = 0usize;
        let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(live.len());

        for blk in live {
            if blk.ptr.as_ptr().addr() % blk.layout.align() != 0 {
                return Err(oracle(format!(
                    "block {:?} misaligned for {:?}",
                    blk.ptr, blk.layout
                )));
            }
            if blk.layout.size() > 0 {
                expected_allocs += 1;
                let len = if is_oversized(blk.layout) {
                    Kept::held(blk.layout).expect("live oversized block has a class")
                } else {
                    blk.layout.size()
                };
                expected_bytes += len;
                if !is_oversized(blk.layout) && !bump.holds_sub_alloc(blk.ptr, blk.layout.size()) {
                    return Err(oracle(format!(
                        "sub-chunk block {:?} ({:?}) outside live sub-chunk bounds",
                        blk.ptr, blk.layout
                    )));
                }
                let start = blk.ptr.as_ptr().addr();
                let end = start + len;
                ranges.push((start, end));
            }
        }

        if bump.live_allocs() != expected_allocs {
            return Err(oracle(format!(
                "live_allocs mismatch: bump={} model={}",
                bump.live_allocs(),
                expected_allocs
            )));
        }
        if bump.live_bytes() != expected_bytes {
            return Err(oracle(format!(
                "live_bytes mismatch: bump={} model={}",
                bump.live_bytes(),
                expected_bytes
            )));
        }

        ranges.sort_unstable();
        for pair in ranges.windows(2) {
            if pair[0].1 > pair[1].0 {
                return Err(oracle(format!(
                    "overlapping live blocks: {:?} and {:?}",
                    pair[0], pair[1]
                )));
            }
        }
        Ok(())
    }

    fn verify_contents(blk: &LiveBlock) -> Result<(), Broke> {
        if blk.model.is_empty() {
            return Ok(());
        }
        // SAFETY: the model covers only the initialized prefix of this live, unmodified block.
        let bytes = unsafe { slice::from_raw_parts(blk.ptr.as_ptr(), blk.model.len()) };
        if bytes != blk.model.as_slice() {
            return Err(oracle(format!(
                "byte corruption (UAF/overlap) in block {:?} ({:?})",
                blk.ptr, blk.layout
            )));
        }
        Ok(())
    }

    fn run_sim(tape: &Tape, plant: Plant) -> Result<(), Broke> {
        let prev = SKIP_RECLAIM.with(|p| p.replace(matches!(plant, Plant::SkipReclaim)));
        let _guard = PlantGuard(prev);

        let bump = ChunkBump::new(Tag::Other);
        let mut live: Vec<LiveBlock> = Vec::new();
        let steps = 20 + tape.index(180, "steps");

        let res = (|| -> Result<(), Broke> {
            for step in 0..steps {
                let op = tape.below(6, "op");
                match op {
                    0..=2 => {
                        // Allocate (regular or zeroed).
                        let layout = draw_layout(tape);
                        let zeroed = tape.coin("zeroed");
                        let block = if zeroed {
                            bump.allocate_zeroed(layout)
                        } else {
                            bump.allocate(layout)
                        }
                        .map_err(|err| oracle(format!("{err:?}: unexpected OOM on {layout:?}")))?;
                        let ptr = block.cast::<u8>();
                        let seed = crate::tag::as_u64(step) ^ crate::tag::as_u64(live.len()).wrapping_mul(13);
                        let model = Vec::with_capacity(layout.size());
                        live.push(LiveBlock { ptr, layout, model });
                        if layout.size() > 0 {
                            if zeroed {
                                // SAFETY: `block` is freshly allocated and zeroed for `layout.size()`.
                                let slice = unsafe {
                                    slice::from_raw_parts(ptr.as_ptr(), layout.size())
                                };
                                if slice.iter().any(|&b| b != 0) {
                                    return Err(oracle(format!(
                                        "allocate_zeroed returned non-zero bytes for {layout:?}"
                                    )));
                                }
                            }
                            let model = &mut live.last_mut().expect("just pushed").model;
                            // SAFETY: this fresh exclusive block may still be uninitialized.
                            let dst = unsafe {
                                slice::from_raw_parts_mut(
                                    ptr.cast::<MaybeUninit<u8>>().as_ptr(),
                                    layout.size(),
                                )
                            };
                            for (i, slot) in dst.iter_mut().enumerate() {
                                let b = pattern_byte(seed, i);
                                slot.write(b);
                                model.push(b);
                            }
                        }
                    }
                    3 if !live.is_empty() => {
                        // Deallocate random live block (also exercises LIFO when idx == len - 1).
                        let idx = if tape.coin("lifo") {
                            live.len() - 1
                        } else {
                            tape.index(live.len(), "free_idx")
                        };
                        verify_contents(&live[idx])?;
                        let blk = live.swap_remove(idx);
                        // SAFETY: `blk.ptr` was allocated by `bump` with `blk.layout`.
                        unsafe { bump.deallocate(blk.ptr, blk.layout) };
                    }
                    4 if !live.is_empty() => {
                        // Grow a live block (exercises ExtendTop, sub-chunk move, and oversized transition).
                        let idx = tape.index(live.len(), "grow_idx");
                        verify_contents(&live[idx])?;
                        let old = live[idx].layout;
                        let delta = 1 + tape.index(4096, "grow_delta");
                        let new = Layout::from_size_align(old.size() + delta, old.align())
                            .expect("valid grown layout");
                        let zeroed = tape.coin("grow_zeroed");
                        // SAFETY: this live block fits `old`, and the positive delta grows it.
                        let grown = unsafe {
                            if zeroed {
                                bump.grow_zeroed(live[idx].ptr, old, new)
                            } else {
                                bump.grow(live[idx].ptr, old, new)
                            }
                        }
                        .map_err(|err| oracle(format!("{err:?}: unexpected grow OOM {old:?} -> {new:?}")))?;
                        // Cleanup must own the replacement before any fallible checks.
                        let blk = &mut live[idx];
                        blk.ptr = grown.cast();
                        blk.layout = new;
                        if zeroed {
                            blk.model.resize(new.size(), 0);
                        }
                        verify_contents(blk)?;
                        blk.model.truncate(old.size());
                        let seed = crate::tag::as_u64(step).wrapping_add(0x9E37);
                        // SAFETY: growth grants exclusive access to this entire suffix,
                        // which may be uninitialized for ordinary grow.
                        let tail = unsafe {
                            slice::from_raw_parts_mut(
                                blk.ptr.cast::<MaybeUninit<u8>>().as_ptr().add(old.size()),
                                delta,
                            )
                        };
                        for (i, slot) in tail.iter_mut().enumerate() {
                            let b = pattern_byte(seed, old.size() + i);
                            slot.write(b);
                            blk.model.push(b);
                        }
                    }
                    5 if !live.is_empty() => {
                        // Shrink a live block.
                        let idx = tape.index(live.len(), "shrink_idx");
                        verify_contents(&live[idx])?;
                        let old = live[idx].layout;
                        let new_size = if old.size() == 0 {
                            0
                        } else {
                            tape.index(old.size() + 1, "shrink_size")
                        };
                        let new = Layout::from_size_align(new_size, old.align())
                            .expect("valid shrunk layout");
                        // SAFETY: the block fits `old` and the draw never increases its size.
                        let shrunk = unsafe { bump.shrink(live[idx].ptr, old, new) }
                            .map_err(|err| oracle(format!("{err:?}: unexpected shrink OOM {old:?} -> {new:?}")))?;
                        let new_ptr = shrunk.cast::<u8>();
                        live[idx].model.truncate(new_size);
                        live[idx].ptr = new_ptr;
                        live[idx].layout = new;
                        verify_contents(&live[idx])?;
                    }
                    _ => {}
                }
                check_disjoint_and_placed(&bump, &live)?;
            }

            // Drain all remaining live blocks in randomized order, checking every byte before free.
            while !live.is_empty() {
                let idx = tape.index(live.len(), "drain_idx");
                verify_contents(&live[idx])?;
                let blk = live.swap_remove(idx);
                // SAFETY: `blk.ptr` was allocated by `bump` with `blk.layout`.
                unsafe { bump.deallocate(blk.ptr, blk.layout) };
            }

            // Immediate reclamation invariant: once every allocation is freed, zero 2 MiB chunks
            // remain held and live counts are strictly zero.
            if bump.live_allocs() != 0 || bump.live_bytes() != 0 {
                return Err(oracle(format!(
                    "non-zero live accounting after draining all allocations: allocs={} bytes={}",
                    bump.live_allocs(),
                    bump.live_bytes()
                )));
            }
            if bump.chunks_held() != 0 {
                return Err(oracle(format!(
                    "chunks_held={} after all allocations freed (expected immediate reclaim to 0)",
                    bump.chunks_held()
                )));
            }
            Ok(())
        })();

        // Ensure no oversized `Kept` blocks leak even if the oracle returned early (control tests).
        for blk in live.drain(..) {
            // SAFETY: each remaining block was allocated by `bump` with `blk.layout`.
            unsafe { bump.deallocate(blk.ptr, blk.layout) };
        }
        res
    }

    /// The invariant: under randomized alloc/dealloc/grow/shrink sequences across ZST, small,
    /// medium, and oversized layouts, `ChunkBump` preserves every live byte with zero overlap,
    /// zero UAF, zero leaks, and immediate 2 MiB chunk reclamation when drained.
    #[test]
    fn chunk_bump_dst_zero_leaks_zero_uaf_and_immediate_reclaim() {
        blaze_sim::check(Config::cases(200), |tape| run_sim(tape, Plant::Clean));
    }

    /// Control test (Rule 53): planting a skipped sub-chunk reclaim is immediately caught by the
    /// DST oracle's `chunks_held == 0` check.
    #[test]
    fn the_oracle_catches_skipped_sub_chunk_reclaim() {
        blaze_sim::control(
            Config::cases(100),
            Plant::Clean,
            Plant::SkipReclaim,
            "chunks_held=",
            run_sim,
        );
    }

    #[test]
    fn grow_zeroed_into_oversized_clears_reused_class_tail() {
        let bump = ChunkBump::new(Tag::Other);
        let old = Layout::from_size_align(32, 8).unwrap();
        let new = Layout::from_size_align((384 << 10) + 1, 8).unwrap();
        let kept = Kept(bump.tag());
        // The warm stack is process-wide. Retry if a parallel test took our block.
        for _ in 0..64 {
            let ptr = bump.allocate(old).unwrap().cast::<u8>();
            let dirty = kept.allocate(new).unwrap();
            let dirty_addr = dirty.cast::<u8>();
            // SAFETY: we own both blocks, return the dirty one once, then grow the
            // live bump allocation to a larger layout.
            let grown = unsafe {
                ptr.write_bytes(0xaa, old.size());
                dirty.cast::<u8>().write_bytes(0xbb, dirty.len());
                kept.deallocate(dirty.cast(), new);
                bump.grow_zeroed(ptr, old, new).unwrap()
            };
            assert!(grown.len() > new.size());
            assert_eq!(bump.live_bytes(), grown.len());
            let reused = grown.cast::<u8>() == dirty_addr;
            // SAFETY: the original bytes and the entire zeroed tail are initialized.
            let bytes = unsafe { grown.as_ref() };
            assert!(bytes[..old.size()].iter().all(|&byte| byte == 0xaa));
            assert!(bytes[old.size()..].iter().all(|&byte| byte == 0));
            // SAFETY: the grown block is live for `new` and no longer borrowed.
            unsafe { bump.deallocate(grown.cast(), new) };
            if reused {
                return;
            }
        }
        panic!("could not exercise reuse of the dirty oversized block");
    }

    #[test]
    fn oversized_deallocation_accepts_the_full_returned_length() {
        let bump = ChunkBump::new(Tag::Other);
        let old = Layout::from_size_align(MAX_BUMP_SIZE + 1, 8).unwrap();
        let block = bump.allocate(old).unwrap();
        assert!(block.len() > old.size());
        assert_eq!(bump.live_bytes(), block.len());
        let fits = Layout::from_size_align(block.len(), old.align()).unwrap();
        // SAFETY: the layout has the original alignment and fits the full live block.
        unsafe { bump.deallocate(block.cast(), fits) };
        assert_eq!(bump.live_allocs(), 0);
        assert_eq!(bump.live_bytes(), 0);
    }

    /// Multi-chunk wave reclamation + `ExtendTop` in-place growth verification.
    #[test]
    fn chunk_bump_multi_chunk_immediate_reclaim_and_extend_top() {
        let bump = ChunkBump::new(Tag::Other);

        // 1. `ExtendTop` grows the newest allocation in place without moving its address.
        let l1 = Layout::from_size_align(64, 8).unwrap();
        let l2 = Layout::from_size_align(256, 8).unwrap();
        let b1 = bump.allocate(l1).unwrap();
        let p1 = b1.cast::<u8>();
        // SAFETY: `p1` is live and exclusive for `l1`. All extensions grow at alignment 8.
        let ext = unsafe { ExtendTop::extend_top(&bump, p1, l1, l2) }.unwrap();
        let grown = ext.expect("top allocation must extend in place");
        assert_eq!(grown.cast::<u8>(), p1);
        let p1 = grown.cast::<u8>();
        assert_eq!(bump.live_allocs(), 1);
        assert_eq!(bump.live_bytes(), 256);

        // Once another block follows `p1`, `ExtendTop` on `p1` returns `Ok(None)`.
        let b2 = bump.allocate(l1).unwrap();
        let p2 = b2.cast::<u8>();
        let l3 = Layout::from_size_align(512, 8).unwrap();
        // SAFETY: the first extension returned this exclusive block for `l2`.
        assert!(unsafe { ExtendTop::extend_top(&bump, p1, l2, l3) }.unwrap().is_none());

        // Freeing `p2` (LIFO) rewinds top cursor so `p1` is top again and extends in place!
        // SAFETY: `p2` was allocated with `l1`.
        unsafe { bump.deallocate(p2, l1) };
        // SAFETY: the declined extension left `p1` exclusive and live for `l2`.
        let ext2 = unsafe { ExtendTop::extend_top(&bump, p1, l2, l3) }.unwrap();
        let grown = ext2.expect("p1 is top again after LIFO free").cast::<u8>();
        assert_eq!(grown, p1);
        // SAFETY: the second extension returned this live block for `l3`.
        unsafe { bump.deallocate(grown, l3) };
        assert_eq!(bump.chunks_held(), 0);

        // 2. Pin one small block in chunk 0, then allocate > 4 MiB across 3+ 2 MiB chunks
        //    (using 16 KiB blocks so each fills 1/4 of a 64 KiB sub-chunk), then free the burst
        //    and verify `chunks_held` drops immediately back to 1 (and 0 after freeing the pin).
        let pin_layout = Layout::from_size_align(64, 8).unwrap();
        let pin = bump.allocate(pin_layout).unwrap().cast::<u8>();
        assert_eq!(bump.chunks_held(), 1);

        let wave_layout = Layout::from_size_align(16 << 10, 16).unwrap();
        let mut wave: Vec<NonNull<u8>> = Vec::new();
        for i in 0..320usize {
            let p = bump.allocate(wave_layout).unwrap().cast::<u8>();
            // SAFETY: `p` is freshly allocated for `wave_layout`.
            unsafe { p.as_ptr().write_bytes(i.to_le_bytes()[0], 64) };
            wave.push(p);
        }
        assert!(bump.chunks_held() >= 3, "expected >= 3 chunks, got {}", bump.chunks_held());

        for p in wave.drain(..) {
            // SAFETY: `p` was allocated with `wave_layout`.
            unsafe { bump.deallocate(p, wave_layout) };
        }
        assert_eq!(
            bump.chunks_held(),
            1,
            "all chunks except the pinned chunk 0 must be reclaimed immediately"
        );

        // SAFETY: `pin` was allocated with `pin_layout`.
        unsafe { bump.deallocate(pin, pin_layout) };
        assert_eq!(bump.chunks_held(), 0);
        assert_eq!(bump.live_allocs(), 0);
        assert_eq!(bump.live_bytes(), 0);
    }
}
