//! The frame allocator: a bump pointer over a chain of blocks, one frame per task, reset when
//! the task that used it ends (docs/plan/design/memory.md, "a task").
//!
//! [`task`] gives the closure a frame of its own, empty, and frees it when the closure returns
//! (or unwinds); a task inside a task gets another frame, so an inner end never frees what the
//! outer task holds, at any depth. Within a task, [`Frame::scope`] and [`Marker`]s roll back to
//! a point. A frame implements [`Allocator`], so `Vec<T, &Frame>`, `Box<T, &Frame>` and the
//! rest allocate from it.
//!
//! A frame's memory is a chain of blocks, each with a header at its start: 2 MB chunks from
//! the process's cache ([`chunks`]), and for an allocation over half a chunk a span, a region
//! of its own reserved far past it, so the top allocation grows in place there however big it
//! gets. A task's frame is a header on [`task`]'s stack. An inner task's starts in the rest of
//! its enclosing task's chunk, which the enclosing frame leaves alone until the inner task
//! ends (it takes another block if it allocates meanwhile), so deep nesting of small tasks
//! shares one chunk. Past that its chunks come from the thread's shelf ([`SHELF`] chunks, no
//! atomic), then the process's cache, and go back the same way; its
//! spans come from and go back to the thread's shelf of spans, each with its first chunk's
//! worth of pages committed and the rest given back to the kernel ([`WARM`]). So nested
//! tasks to any depth make no global allocation once warm, and no system call while each
//! span stays within what the shelf kept of it. A frame made with
//! [`Frame::new`] keeps its blocks across [`Frame::reset`].
//!
//! Resetting is a few stores: nothing is freed piecemeal, no destructor of a value placed with
//! [`Frame::alloc`] runs (collections in a frame drop their elements as usual); [`Frame::trim`]
//! and [`trim_spare`] give pages back after a burst.
//!
//! Nothing limits a frame but its reserve ([`FRAME_RESERVE`]) and the kernel: a chunk or a
//! span's pages the kernel refuses are a typed [`MemError`], never a wait, a cancel or a retry.
//!
//! Chunks are placed on the calling thread's NUMA node ([`chunks::set_thread_node`]), and so
//! are spans.
//!
//! [`measure`] says the most the calling thread's frames held at once while a closure ran, a
//! nested task's on top of its enclosing task's, counted at task and measure boundaries only.
//!
//! Cost: an allocation is an align, an add, a compare against the block's end and one store
//! of the cursor (no atomic, no shared line, and no peak: that is folded in where the cursor
//! moves back); about 2 ns. Freeing or growing the most recent
//! allocation happens in place, so a `Vec<T, &Frame>` pushed in a loop never copies while
//! nothing else is allocated after it and it stays in its block (in a span, always).

use core::alloc::{AllocError, Allocator, Layout};
use core::{
    cell::Cell,
    mem::{self, ManuallyDrop, MaybeUninit},
    num::NonZeroUsize,
    panic::Location,
    ptr::{self, NonNull},
    slice, str,
    sync::atomic::{AtomicU32, AtomicU64, Ordering},
};

use blaze_own::alloc_ref::{Describe, ExtendTop, Extension, Full, Parent, Who};
use blaze_own::{Arena, Headed, Header};

use crate::{
    MemError, Region, Tag,
    align::checked_align_up,
    chunks::{self, CHUNK, Chunk},
    error::fail,
    tag,
};

pub mod grow;
pub mod table;

#[cfg(test)]
mod shelf_tests;

pub use grow::{Abandoned, abandoned_on_thread};
pub use table::{FrameTable, TableRefused};

/// The most one frame holds unless made with [`Frame::with_reserve`]: unbounded on 64-bit targets
/// so the kernel's actual memory limit is the one ceiling (never an arbitrary 4 GiB soft cap),
/// while callers needing an explicit budget still pass it to [`Frame::with_reserve`] / [`Frame::child`].
#[cfg(target_pointer_width = "64")]
pub const FRAME_RESERVE: usize = usize::MAX;

/// The most one frame holds on a 32-bit target: 16 MB. There (wasm32) a reservation is memory
/// taken whole, and the whole address space is 4 GB.
#[cfg(not(target_pointer_width = "64"))]
pub const FRAME_RESERVE: usize = 16 << 20;

/// Chunks a thread keeps warm for its next tasks: 10 MB.
pub const SHELF: usize = 5;

/// Spans a thread keeps warm, each with its first [`SPAN_WARM`] bytes committed.
const SPANS: usize = SHELF;

/// What a span keeps committed on a thread's shelf: a chunk's worth, so the next task whose
/// first big allocation fits it takes no page from the kernel. The pages past it go back as the
/// task that grew the span ends: a span grows in place however big its task's top allocation
/// gets, and a shelf that kept every page of it held a task's whole peak, on each thread, for
/// as long as the thread lived, charged to no task (an hour after a build the daemon still held
/// 5.8 GiB of frames, #1726).
const SPAN_WARM: usize = CHUNK;

/// The most frame memory a thread keeps warm between tasks ([`spare_bytes`]): [`SHELF`] chunks
/// and [`SPANS`] spans of [`SPAN_WARM`] bytes each. What a task's frame leaves behind is never
/// more.
pub const WARM: usize = SHELF * CHUNK + SPANS * SPAN_WARM;

/// The frame memory all of a machine's threads keep warm between tasks, at most: 512 MiB total
/// (the hard ceiling across up to 64 workers at 8 MiB each; [`ShelfSize::for_threads`] targets
/// [`SHELF_TARGET`] so 16–18 core Macs keep 8 MiB per active worker rather than 32 MiB, while
/// parked workers cool to 0 via [`cool_before_park`]).
pub const WARM_ALL: usize = 512 << 20;

/// Target total warm shelf budget divided across workers by [`ShelfSize::for_threads`]: 8 shelves
/// at [`ShelfSize::MOST`] (160 MiB), scaling down to 2 chunks + 2 spans (8 MiB) by 16 workers.
const SHELF_TARGET: usize = 8 * WARM;

/// Total span-pool committed-byte cap in units of [`SPAN_WARM`]: 48 (96 MiB ceiling across all
/// [`SPAN_POOL_SHARDS`] shards including cold granules even on 64 KiB Linux pages), while active
/// warm spans are globally capped at [`SPAN_POOL_WARM_CAP`] (32 × 2 MiB = 64 MiB) so all workers
/// on 18–32+ core hosts keep warm spans without cold-tier churn while still reusing virtual
/// reservations cold without `munmap`/`mmap_lock` storms. Chunks have the per-worker magazines and
/// process cache behind them already ([`chunks::WARM_KEEP`]); a span past this goes to the kernel.
pub const SPAN_POOL: usize = 48;

/// How many blocks one thread's shelf keeps warm, from the machine it is on (rule 75: the pool
/// that starts the thread hands it in, [`size_shelf`]; one code path, sized by the machine).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShelfSize {
    /// Chunks, at most [`SHELF`].
    pub chunks: usize,
    /// Spans of [`SPAN_WARM`] committed, at most [`SPANS`].
    pub spans: usize,
}

impl ShelfSize {
    /// Today's on every thread that is handed no size: [`WARM`].
    pub const MOST: ShelfSize = ShelfSize { chunks: SHELF, spans: SPANS };

    /// A thread's part of [`SHELF_TARGET`] on a machine of `threads` workers, as chunks and spans
    /// half each: [`ShelfSize::MOST`] up to 8 threads, scaling down to 2 chunks + 2 spans (8 MiB)
    /// per worker from 14+ threads onward (staying well within [`WARM_ALL`] up to 64 threads).
    pub const fn for_threads(threads: usize) -> ShelfSize {
        let threads = if threads == 0 { 1 } else { threads };
        let blocks = SHELF_TARGET / threads / CHUNK;
        let half = blocks / 2;
        let half = if half < 2 {
            2
        } else if half > SHELF {
            SHELF
        } else {
            half
        };
        ShelfSize { chunks: half, spans: half }
    }

    /// The most a shelf of this size keeps committed, saturating at `usize::MAX`.
    pub const fn bytes(self) -> usize {
        self.chunks.saturating_mul(CHUNK).saturating_add(self.spans.saturating_mul(SPAN_WARM))
    }
}

/// An allocation bigger than this goes in a span rather than a chunk.
const SPAN_AT: usize = CHUNK / 2;

/// The largest alignment a frame gives.
const MAX_ALIGN: usize = 1 << 30;

/// Where an empty frame's cursor and end sit: not null, in no block.
const EMPTY: usize = 4096;

/// The least rest of a chunk an enclosing task's frame lends an inner task's.
const LEND_AT: usize = 4096;

/// 128-byte cache-line padded atomic wrapper isolating hot process-wide `frame` globals across
/// cores so `SPARE_TRIMS`, `SPAN_POOL_WARM_LIVE`, `IDS`, and `SPAN_SHARD_NEXT` never false-share
/// (rule 86).
#[repr(align(128))]
struct Padded<T>(T);

static IDS: Padded<AtomicU64> = Padded(AtomicU64::new(0));

// A frame can reuse both the backing address and the marker sequence of an older frame.
// Reserve disjoint IDs even after 2^32 tasks. Relaxed suffices for uniqueness.
fn reserve_frame_ids(count: u64) -> u64 {
    let mut start = IDS.0.load(Ordering::Relaxed);
    loop {
        let Some(end) = start.checked_add(count) else {
            panic!("frame IDs exhausted");
        };
        match IDS.0.compare_exchange_weak(start, end, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return start,
            Err(actual) => start = actual,
        }
    }
}

/// A block's header, at its first byte; its data follows.
#[repr(C, align(64))]
struct Block {
    prev: *mut Block,
    next: *mut Block,
    /// The bytes the frame used in the blocks before this one, when it became current.
    before: usize,
    /// One past the last byte it can hold: the chunk's end, or its span's reservation's.
    end: usize,
    /// The chunk it is, or `stack::NONE` for a span.
    chunk: u32,
    /// The span's region, which this header is in; none for a chunk.
    span: Option<ManuallyDrop<Region>>,
}

const HEADER: usize = mem::size_of::<Block>();

const _: () = assert!(HEADER % 64 == 0 && HEADER <= 256);

// Every `*mut Block` a frame or a shelf holds points at a header written when the block was
// taken, at the start of memory committed for it and owned by that holder alone, until the
// holder gives the block up (`release`, `Shelf::give_span`'s drop). The helpers below rely on
// that.

/// The header of a held block.
fn header<'a>(block: *mut Block) -> &'a Block {
    // SAFETY: by the invariant above `block` is a live header of the caller's; the reference
    // ends within the caller, before the block is given up.
    unsafe { &*block }
}

/// The header of a held block, to change.
fn header_mut<'a>(block: *mut Block) -> &'a mut Block {
    // SAFETY: the holder has exclusive access to the initialized, aligned header
    // until the last use of this borrow. It excludes the disjoint payload after HEADER.
    unsafe { &mut *block }
}

/// The block's first byte of data, with the block's provenance.
fn data(block: *mut Block) -> *mut u8 {
    block.cast::<u8>().wrapping_add(HEADER)
}

/// A bump allocator over a chain of blocks. Not `Sync`: a frame is its task's.
///
/// `#[repr(C)]` with its [`Header`] first, so a handle to it is its address ([`Headed`]):
/// [`Frame::arena`], `Alloc::of(&frame)`, with no `Erased` around it.
#[blaze::bump_alloc]
#[repr(C)]
pub struct Frame {
    /// The handles' table, made by `Header::of::<Frame>()` in `Frame::empty`, the one place a
    /// frame is made, and never written after.
    header: Header,
    /// The next free byte, in the current block (or `EMPTY`).
    cursor: Cell<*mut u8>,
    /// The bump's end in the current block: its end, a span's committed end, or the limit's.
    end: Cell<usize>,
    /// The current block's first byte of data; `usize::MAX` with none.
    floor: Cell<usize>,
    /// `used() == cursor + bias`, wrapping.
    bias: Cell<usize>,
    /// The most `used()` was since the last reset.
    peak: Cell<usize>,
    /// Blocks `grow` moved since the last reset, and the bytes it copied moving them.
    copies: Cell<u64>,
    copied: Cell<u64>,
    /// Blocks `grow` or `shrink` moved since the last reset, and the bytes they left behind
    /// in the bump ([`grow::Abandoned`]).
    abandons: Cell<u64>,
    abandoned: Cell<u64>,
    first: Cell<*mut Block>,
    current: Cell<*mut Block>,
    /// Last block of the doubly-linked block chain (`first ..= tail`), so [`Frame::trim`] pops
    /// excess blocks from the tail in O(1) without walking the entire list.
    tail: Cell<*mut Block>,
    /// Total spans currently linked into this frame (`first ..= tail`).
    total_spans: Cell<usize>,
    /// Spans strictly ahead of `current` (in `(current ..= tail]`), so [`Frame::make_room`] skips
    /// scanning trailing chunks in O(1) whenever no spare span sits ahead.
    spans_ahead: Cell<usize>,
    /// Bytes of the blocks it holds: whole chunks, spans' committed pages.
    held: Cell<usize>,
    /// The most bytes it hands out, its children's shares included ([`Frame::bound`]).
    limit: usize,
    /// Bytes of `limit` granted to live children ([`Frame::child`], [`Frame::shared_child`]),
    /// given back when each drops: the frame's own use stays within `limit - granted`, so its
    /// use and its children's bounds never sum past `limit`.
    granted: Cell<usize>,
    /// Its name (its tag's, or the one its `ChildOpts` gave) and, for a child, its parent's
    /// name and bound: what its [`Full`] names.
    name: &'static str,
    parent: Option<Parent>,
    /// The subsystem of the task using it, for [`tag::task_ended`].
    tag: Cell<Tag>,
    id: u64,
    /// A task's frame: its blocks come from and go back to its thread's shelves.
    task: bool,
    /// The rest of the current block is lent to an inner task's frame: `end` stops at the
    /// cursor of the lend until that task ends or this frame moves to another block.
    lent: Cell<bool>,
    /// The bytes an outer task's frame lent this one, `start..end`; empty when none.
    window: (usize, usize),
    /// The use before the last allocation the frame refused and the bytes it wanted, until the
    /// caller takes it ([`Frame::take_refusal`]) or a reset.
    exhaustion: Cell<Option<(usize, usize)>>,
    /// [`sealed`] of `id` while the frame is alive, [`UNSEALED`] once dropped: what [`task`]
    /// checks of the frame a thread says encloses it before using it.
    seal: Cell<u64>,
    /// Where the frame was made, for allocation failures and seal diagnostics.
    opened_at: &'static Location<'static>,
    /// The thread whose task stack the task's end put back (its [`STACK`]'s address), 0 until it
    /// ends: whether a dropped frame a thread still names was ended on that thread or another.
    ended_on: Cell<usize>,
    /// The original address for zero-offset marks, even if the frame moves or trims.
    origin: Cell<usize>,
    reset_epoch: u64,
    mark_seq: Cell<u64>,
    /// Active cuts increase strictly in both offset and sequence number.
    cuts: [Cell<Cut>; CUT_HISTORY],
    cuts_len: Cell<usize>,
}

/// The high half of a live frame's seal, the low 32 bits of its id in the low half.
const SEAL: u64 = 0x5ea1_f4a3 << 32;
/// A dropped frame's seal.
const UNSEALED: u64 = 0xdead_f4a3_dead_f4a3;

fn sealed(id: u64) -> u64 {
    SEAL | (id & u64::from(u32::MAX))
}

// SAFETY: a frame owns its blocks, and every value in them is borrowed from it. A frame handed
// out by value (`Frame::new`) takes and gives its blocks through the process's chunk cache and
// its own regions, which any thread may; a task's frame, the only kind that uses a thread's
// shelves, is never moved: `task` keeps it on its own stack and lends only `&Frame`, which is
// not `Send` since `Frame` is not `Sync`.
unsafe impl Send for Frame {}

/// A point in a frame to roll back to with [`Frame::reset_to`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Marker {
    frame: u64,
    base: usize,
    used: usize,
    reset_epoch: u64,
    seq: u64,
}

const CUT_HISTORY: usize = 16;

/// The exclusive borrow prevents a reset past this cursor, even when the
/// conservative public marker history compacts during the scope.
pub(crate) struct MarkerGuard<'f> {
    pub(crate) frame: &'f mut Frame,
    used: usize,
}

impl Drop for MarkerGuard<'_> {
    fn drop(&mut self) {
        let back = self.frame.roll_back(self.used);
        debug_assert!(back, "a scope's own mark is a point of its frame");
    }
}

#[derive(Clone, Copy)]
struct Cut {
    used: usize,
    seq: u64,
}

/// RAII guard that resets a reusable [`Frame`] and trims excess committed bytes down to
/// `keep_committed` on drop (including unwinds).
///
/// Created by [`Frame::reset_guard`]. Dereferences to [`Frame`] so callers can allocate from the
/// frame while holding the guard, with the borrow checker guaranteeing no frame allocation
/// outlives the reset on drop.
#[must_use = "dropping a ResetGuard immediately resets the frame"]
pub struct ResetGuard<'f> {
    frame: &'f mut Frame,
    keep_committed: usize,
}

impl ResetGuard<'_> {
    /// The underlying frame for allocations within this guarded cycle.
    #[inline]
    pub fn frame(&self) -> &Frame {
        self.frame
    }

    /// Committed-byte watermark kept after [`Frame::reset`] on drop.
    #[inline]
    pub const fn keep_committed(&self) -> usize {
        self.keep_committed
    }
}

impl core::ops::Deref for ResetGuard<'_> {
    type Target = Frame;

    #[inline]
    fn deref(&self) -> &Frame {
        self.frame
    }
}

impl core::fmt::Debug for ResetGuard<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ResetGuard")
            .field("frame", &*self.frame)
            .field("keep_committed", &self.keep_committed)
            .finish()
    }
}

impl Drop for ResetGuard<'_> {
    fn drop(&mut self) {
        self.frame.reset();
        if self.frame.committed() > self.keep_committed {
            self.frame.trim(self.keep_committed);
        }
    }
}

impl Frame {
    /// A frame for tasks of `tag`, of at most [`FRAME_RESERVE`]: no memory until it is used.
    ///
    /// A ROOT constructor (docs/plan/design/bounds-have-parents.md), as
        /// [`Frame::with_reserve`] is.
    #[track_caller]
    pub fn new(tag: Tag) -> Result<Frame, MemError> {
        Frame::with_reserve(FRAME_RESERVE, tag)
    }

    /// A frame of at most `bytes`, which takes blocks as it is used.
    ///
    /// A ROOT constructor: its bound is a parent of none, so it is for the scheduler's task
    /// frames, a stage with no task above it, and tests. Memory a task's work needs beside its
    /// frame is a share of that frame ([`Frame::child`]), so the two never sum past the task's
    /// bound. The `freestanding-bound` lint reports a call elsewhere.
    #[track_caller]
    pub fn with_reserve(bytes: usize, tag: Tag) -> Result<Frame, MemError> {
        Ok(Frame::empty(bytes, tag, reserve_frame_ids(1), false))
    }

    /// A child of `parent` of `bytes`, which `parent` has granted it ([`Frame::grant`]):
    /// named `name`, made at the caller's place.
    #[track_caller]
    pub(crate) fn child_of(bytes: usize, tag: Tag, name: &'static str, parent: Parent) -> Frame {
        let mut frame = Frame::empty(bytes, tag, reserve_frame_ids(1), false);
        frame.name = name;
        frame.parent = Some(parent);
        frame
    }

    /// The most it hands out now: its limit less what its live children were granted.
    #[inline]
    pub fn bound(&self) -> usize {
        self.limit - self.granted.get()
    }

    /// Who it is, for a [`Full`] or a child's [`Parent`].
    pub fn who(&self) -> Who {
        Who { name: self.name, at: self.opened_at, parent: self.parent }
    }

    /// The frame as an arena. Its allocation handle supplies `using alloc`, and values
    /// placed with `Arena::put` borrow the frame, preventing a reset during that borrow.
    #[inline]
    pub fn arena(&self) -> Arena<'_> {
        Arena::of_frame(self)
    }

    /// Takes `bytes` of its bound for a child: refused, naming this frame, when that is more
    /// than it has neither used nor granted. The frame's bump end is pulled in at once, so not
    /// a byte past the new bound is handed out.
    pub(crate) fn grant(&self, bytes: usize) -> Result<(), MemError> {
        let free = self.bound().saturating_sub(self.used());
        if bytes > free {
            return Err(self.exhausted(bytes));
        }
        self.granted.set(self.granted.get() + bytes);
        self.end.set(self.end.get().min(self.bound_end()));
        Ok(())
    }

    /// A nested task can already bump in its parent's window before it owns a block.
    /// Grants must constrain that window just like a block of the task's own.
    fn bound_end(&self) -> usize {
        let current = self.current.get();
        if !current.is_null() {
            self.usable_end(current, header(current).before)
        } else if self.window.1 != 0 {
            self.window.1.min(self.window.0.saturating_add(self.bound()))
        } else {
            EMPTY
        }
    }

    /// A child's grant of `bytes` back, at its drop.
    pub(crate) fn give_back(&self, bytes: usize) {
        let granted = self.granted.get();
        assert!(bytes <= granted, "blaze-mem: a child gave back {bytes} bytes of a frame that granted {granted}");
        self.granted.set(granted - bytes);
        // The bump end grows back to the larger bound in the current block, so its tail is not
        // left for a new chunk; not while the block's tail is lent to an inner task (its
        // `take_back` restores the end then, to the bound of that moment).
        if !self.lent.get() {
            self.end.set(self.bound_end());
        }
    }

    #[track_caller]
    fn empty(limit: usize, tag: Tag, id: u64, task: bool) -> Frame {
        Frame {
            header: Header::of::<Frame>(),
            cursor: Cell::new(ptr::without_provenance_mut(EMPTY)),
            end: Cell::new(EMPTY),
            floor: Cell::new(usize::MAX),
            bias: Cell::new(0usize.wrapping_sub(EMPTY)),
            peak: Cell::new(0),
            copies: Cell::new(0),
            copied: Cell::new(0),
            abandons: Cell::new(0),
            abandoned: Cell::new(0),
            first: Cell::new(ptr::null_mut()),
            current: Cell::new(ptr::null_mut()),
            tail: Cell::new(ptr::null_mut()),
            total_spans: Cell::new(0),
            spans_ahead: Cell::new(0),
            held: Cell::new(0),
            limit,
            granted: Cell::new(0),
            name: tag.name(),
            parent: None,
            tag: Cell::new(tag),
            id,
            task,
            lent: Cell::new(false),
            window: (0, 0),
            exhaustion: Cell::new(None),
            seal: Cell::new(sealed(id)),
            opened_at: Location::caller(),
            ended_on: Cell::new(0),
            origin: Cell::new(0),
            reset_epoch: 0,
            mark_seq: Cell::new(0),
            cuts: core::array::from_fn(|_| Cell::new(Cut { used: 0, seq: 0 })),
            cuts_len: Cell::new(0),
        }
    }

    /// A task's frame that starts in the rest of the current chunk of `outer`, the enclosing
    /// task's, when enough is left; else empty. `outer` stops short of the rest until
    /// [`Frame::take_back`].
    #[track_caller]
    fn inner(outer: &Frame, tag: Tag, id: u64) -> (Frame, Option<usize>) {
        let mut frame = Frame::empty(FRAME_RESERVE, tag, id, true);
        let current = outer.current.get();
        let in_span = !current.is_null() && header(current).span.is_some();
        if outer.lent.get() || outer.floor.get() == usize::MAX || in_span {
            return (frame, None);
        }
        let cursor = outer.cursor.get();
        let Some(start) = checked_align_up(cursor.addr(), 64) else {
            return (frame, None);
        };
        let end = outer.end.get();
        if end.saturating_sub(start) < LEND_AT {
            return (frame, None);
        }
        outer.end.set(cursor.addr());
        outer.lent.set(true);
        frame.cursor.set(cursor.with_addr(start));
        frame.end.set(end);
        frame.floor.set(start);
        frame.bias.set(0usize.wrapping_sub(start));
        frame.window = (start, end);
        (frame, Some(end))
    }

    /// The rest of the current block back from the inner task's frame [`Frame::inner`] lent it
    /// to, `end` being where the bump stopped before; nothing when the frame moved on since.
    fn take_back(&self, end: usize) {
        if self.lent.replace(false) {
            // A child granted meanwhile pulled the bound in: the end comes back no further.
            self.end.set(end.min(self.bound_end()));
        }
    }

    pub fn tag(&self) -> Tag {
        self.tag.get()
    }

    /// Bytes in use since the last reset (alignment padding included).
    #[inline]
    pub fn used(&self) -> usize {
        self.cursor.get().addr().wrapping_add(self.bias.get())
    }

    /// The most bytes in use at once since the last reset.
    pub fn peak(&self) -> usize {
        self.peak.get().max(self.used())
    }

    /// What growing blocks that were not the last copied since the last reset.
    pub fn copied(&self) -> tag::Copied {
        tag::Copied { copies: self.copies.get(), bytes: self.copied.get() }
    }

    /// Folds the bytes in use into `peak`, before the cursor moves back. An allocation never
    /// writes `peak`: `used()` only rises between the points that lower it (freeing or
    /// shrinking the top allocation, a rollback, a reset), each of which folds first, so the
    /// most it reached since the last fold is what it is when the next one runs.
    #[inline]
    fn fold_peak(&self) {
        let used = self.used();
        if used > self.peak.get() {
            self.peak.set(used);
        }
    }

    /// Bytes of the blocks it holds (whole chunks, spans' committed pages), in use or not.
    pub fn committed(&self) -> usize {
        self.held.get()
    }

    /// The most it and its children hand out together: [`FRAME_RESERVE`], what
    /// [`Frame::with_reserve`] was given, or a child's share. Its own part now is
    /// [`Frame::bound`].
    pub fn reserved(&self) -> usize {
        self.limit
    }

    /// Whether `ptr` points into one of this frame's blocks.
    pub fn contains(&self, ptr: *const u8) -> bool {
        let at = ptr.addr();
        if (self.window.0..self.window.1).contains(&at) {
            return true;
        }
        let mut block = self.first.get();
        while !block.is_null() {
            let head = header(block);
            if (data(block).addr()..head.end).contains(&at) {
                return true;
            }
            block = head.next;
        }
        false
    }

    /// Takes `layout`'s bytes, aligned; `MemError` when the frame's limit is reached or the
    /// kernel refuses the memory.
    #[inline]
    pub fn try_alloc_layout(&self, layout: Layout) -> Result<NonNull<u8>, MemError> {
        if layout.size() == 0 {
            // No storage or alignment padding is needed, even in a frame with no budget.
            return NonNull::new(ptr::without_provenance_mut(layout.align())).ok_or(MemError::TooLarge {
                tag: self.tag(),
                what: "a frame allocation's alignment",
                wanted: layout.align(),
            });
        }
        let cursor = self.cursor.get();
        if let Some(at) = checked_align_up(cursor.addr(), layout.align()) {
            if let Some(end) = at.checked_add(layout.size()).filter(|&end| end <= self.end.get()) {
                self.cursor.set(cursor.with_addr(end));
                // SAFETY: `at` is in `[cursor, end)`, within the current block's committed bytes.
                return Ok(unsafe { NonNull::new_unchecked(cursor.with_addr(at)) });
            }
        }
        self.alloc_cold(layout)
    }

    #[cold]
    #[inline(never)]
    fn alloc_cold(&self, layout: Layout) -> Result<NonNull<u8>, MemError> {
        self.make_room(layout)?;
        let cursor = self.cursor.get();
        let Some(at) = checked_align_up(cursor.addr(), layout.align()) else {
            return Err(self.exhausted(layout.size()));
        };
        let Some(end) = at.checked_add(layout.size()) else {
            return Err(self.exhausted(layout.size()));
        };
        if end > self.end.get() {
            return Err(self.exhausted(end.saturating_sub(cursor.addr())));
        }
        self.cursor.set(cursor.with_addr(end));
        self.peak.set(self.peak.get().max(end.wrapping_add(self.bias.get())));
        // SAFETY: as in `try_alloc_layout`: `at` is within the block `make_room` made current.
        Ok(unsafe { NonNull::new_unchecked(cursor.with_addr(at)) })
    }

    fn exhausted(&self, more: usize) -> MemError {
        self.exhaustion.set(Some((self.used(), more)));
        MemError::Exhausted {
            tag: self.tag.get(),
            reserved: self.bound(),
            wanted: self.used().saturating_add(more),
        }
    }

    /// The account of its last refusal for want of room, if one was since the last reset or
    /// take: who it is, its bound, its use and what was wanted ([`Describe::refusal`] reads it
    /// without taking it).
    pub fn take_refusal(&self) -> Option<Full> {
        self.exhaustion.take().map(|(used, wanted)| self.full(used, wanted))
    }

    fn full(&self, used: usize, wanted: usize) -> Full {
        Full { who: self.who(), bound: self.bound(), used, wanted }
    }

    /// Makes the current block one `layout` fits in at the cursor: the current span grown, a
    /// block ahead (kept from before a rollback or reset), or a new one.
    fn make_room(&self, layout: Layout) -> Result<(), MemError> {
        let (size, align) = (layout.size(), layout.align());
        if align > MAX_ALIGN {
            return Err(MemError::TooLarge {
                tag: self.tag.get(),
                what: "a frame allocation's alignment",
                wanted: align,
            });
        }
        let remaining = self.bound().saturating_sub(self.used());
        if size > remaining {
            return Err(self.exhausted(size));
        }
        let want_span = size > SPAN_AT || !chunk_fits(layout);
        let current = self.current.get();
        if !current.is_null() {
            if header(current).span.is_some() {
                let end = checked_align_up(self.cursor.get().addr(), align)
                    .and_then(|at| at.checked_add(size));
                if let Some(end) = end.filter(|&end| end <= header(current).end) {
                    let more = end - self.cursor.get().addr();
                    if more > remaining {
                        return Err(self.exhausted(more));
                    }
                    return self.commit_span(current, end);
                }
            }
            if want_span {
                // O(1) bypass when no spare spans sit ahead of `current`, preventing quadratic
                // O(K * C) rescans across trailing chunks on repeated large allocations.
                let mut rem_spans = self.spans_ahead.get();
                let mut ahead = header(current).next;
                while rem_spans > 0 && !ahead.is_null() {
                    let is_span = header(ahead).span.is_some();
                    if is_span {
                        rem_spans -= 1;
                        if fits(ahead, layout) {
                            return self.reuse_spare(ahead, layout);
                        }
                    }
                    ahead = header(ahead).next;
                }
            } else {
                let mut ahead = header(current).next;
                while !ahead.is_null() {
                    if fits(ahead, layout) {
                        return self.reuse_spare(ahead, layout);
                    }
                    ahead = header(ahead).next;
                }
            }
        }
        let block = if want_span {
            self.new_span(layout)?
        } else {
            self.new_chunk()?
        };
        let pending = crate::sync::DropGuard::new(block, |block| self.release(block, false));
        self.reach(block, layout)?;
        let block = crate::sync::DropGuard::dismiss(pending);
        self.link_after_current(block);
        self.enter(block);
        Ok(())
    }

    /// Keep the candidate detached until commitment succeeds. A syscall callback can
    /// allocate from this frame, so check the remaining budget again before linking.
    fn reach(&self, block: *mut Block, layout: Layout) -> Result<(), MemError> {
        let start = data(block).addr();
        let end = checked_align_up(start, layout.align())
            .and_then(|at| at.checked_add(layout.size()))
            .filter(|&end| end <= header(block).end)
            .ok_or_else(|| self.exhausted(layout.size()))?;
        let more = end - start;
        if more > self.bound().saturating_sub(self.used()) {
            return Err(self.exhausted(more));
        }
        if let Some(region) = header(block).span.as_deref() {
            let before = region.committed();
            let account = crate::sync::DropGuard::new((), |()| {
                self.held.set(self.held.get() - before + region.committed());
            });
            region.ensure(end - block.addr())?;
            drop(account);
            if more > self.bound().saturating_sub(self.used()) {
                return Err(self.exhausted(more));
            }
        }
        Ok(())
    }

    /// Move the region out of the live header before the syscall meter can
    /// reenter this frame. A nested allocation may advance to another block.
    fn change_span<R>(&self, block: *mut Block, change: impl FnOnce(&mut Region) -> R) -> R {
        struct Restore<'f> {
            frame: &'f Frame,
            block: *mut Block,
            span: Option<ManuallyDrop<Region>>,
            before: usize,
        }
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                let after = self.span.as_deref().map_or(0, Region::committed);
                header_mut(self.block).span = self.span.take();
                let frame = self.frame;
                frame.held.set(frame.held.get() - self.before + after);
                if frame.current.get() == self.block {
                    frame.lent.set(false);
                    frame.end.set(frame.bound_end());
                }
            }
        }
        debug_assert_eq!(self.current.get(), block);
        debug_assert!(!self.lent.get());
        let span = header_mut(block).span.take();
        let before = span.as_deref().map_or(0, Region::committed);
        let mut guard = Restore { frame: self, block, span, before };
        // A missing owner means this span is already lent or its header is corrupt.
        let Some(region) = guard.span.as_deref_mut() else { crate::sync::abort() };
        self.end.set(self.cursor.get().addr());
        self.lent.set(true);
        change(region)
    }

    /// Commits the current span `block` up to address `end` and moves the bump's end there.
    fn commit_span(&self, block: *mut Block, end: usize) -> Result<(), MemError> {
        self.change_span(block, |region| region.ensure(end - region.base().as_ptr().addr()))
    }

    /// Where the bump of `block` must stop: its end (a span's committed end), or the limit's.
    fn usable_end(&self, block: *mut Block, before: usize) -> usize {
        let head = header(block);
        let end = match head.span.as_deref() {
            Some(region) => region.base().as_ptr().addr() + region.committed(),
            None => head.end,
        };
        end.min(data(block).addr().saturating_add(self.bound().saturating_sub(before)))
    }

    /// Makes `block` current at its start, after what the frame used so far.
    fn enter(&self, block: *mut Block) {
        self.place(block, self.used(), data(block));
    }

    /// Makes `block` current with its cursor at `at`, `before` bytes used before it.
    fn place(&self, block: *mut Block, before: usize, at: *mut u8) {
        header_mut(block).before = before;
        let start = data(block).addr();
        self.current.set(block);
        self.cursor.set(at);
        self.floor.set(start);
        self.bias.set(before.wrapping_sub(start));
        self.end.set(self.usable_end(block, before));
        self.lent.set(false);
    }

    fn link_after_current(&self, block: *mut Block) {
        let current = self.current.get();
        let head = header_mut(block);
        if current.is_null() {
            head.prev = ptr::null_mut();
            let first = self.first.get();
            head.next = first;
            if !first.is_null() {
                header_mut(first).prev = block;
            } else {
                self.tail.set(block);
            }
            self.first.set(block);
            return;
        }
        let next = header(current).next;
        head.prev = current;
        head.next = next;
        if !next.is_null() {
            header_mut(next).prev = block;
        } else {
            self.tail.set(block);
        }
        header_mut(current).next = block;
    }

    /// Temporarily detach the spare so a nested allocation cannot use it too.
    fn reuse_spare(&self, block: *mut Block, layout: Layout) -> Result<(), MemError> {
        let span = usize::from(header(block).span.is_some());
        self.spans_ahead.set(self.spans_ahead.get() - span);
        let prev = header(block).prev;
        let next = header(block).next;
        debug_assert!(!prev.is_null(), "a block ahead of current has a predecessor");
        header_mut(prev).next = next;
        if !next.is_null() {
            header_mut(next).prev = prev;
        } else {
            self.tail.set(prev);
        }
        let pending = crate::sync::DropGuard::new(block, |block| {
            self.link_after_current(block);
            self.spans_ahead.set(self.spans_ahead.get() + span);
        });
        self.reach(block, layout)?;
        let block = crate::sync::DropGuard::dismiss(pending);
        self.link_after_current(block);
        self.enter(block);
        Ok(())
    }

    fn new_chunk(&self) -> Result<*mut Block, MemError> {
        let chunk = match self.task {
            true => match SHELF_OF.try_with(Shelf::take_chunk) {
                Ok(Some(chunk)) => chunk,
                Ok(None) | Err(_) => chunks::take(Tag::Frames)?,
            },
            false => chunks::take(Tag::Frames)?,
        };
        let base = chunk.ptr();
        let block = base.cast::<Block>().as_ptr();
        // SAFETY: the chunk is ours alone, committed, `CHUNK` bytes and aligned to
        // `os::RESERVE_ALIGN`, so its start holds a header; what it held before is dead.
        unsafe {
            block.write(Block {
                prev: ptr::null_mut(),
                next: ptr::null_mut(),
                before: 0,
                end: base.as_ptr().addr() + CHUNK,
                chunk: chunk.index(),
                span: None,
            })
        };
        self.held.set(self.held.get() + CHUNK);
        Ok(block)
    }

    /// A span for `layout`: a warm one of the thread's (or the process's span pool) that is big
    /// enough, or a new region reserved far past it, on the thread's node; its pages for `layout`
    /// committed.
    fn new_span(&self, layout: Layout) -> Result<*mut Block, MemError> {
        let tag = self.tag.get();
        let need = HEADER
            .checked_add(layout.align())
            .and_then(|it| it.checked_add(layout.size()))
            .ok_or(MemError::TooLarge { tag, what: "a frame allocation", wanted: layout.size() })?;
        let pooled = if self.task {
            match SHELF_OF.try_with(|shelf| shelf.take_span(need)) {
                Ok(span) => span,
                Err(_destroyed) => None, // No cached span is available during TLS teardown.
            }
        } else {
            take_pooled_span(need)
        };
        if let Some(block) = pooled {
            let head = header_mut(block);
            let committed = head.span.as_deref().map_or(0, Region::committed);
            head.prev = ptr::null_mut();
            head.next = ptr::null_mut();
            self.held.set(self.held.get() + committed);
            self.total_spans.set(self.total_spans.get() + 1);
            return Ok(block);
        }
        let reserve = span_reserve(need);
        let region = match chunks::thread_node() {
            Some(node) => Region::reserve_huge_on(reserve, node, Tag::Frames)?,
            None => Region::reserve_huge(reserve, Tag::Frames)?,
        };
        region.ensure(need)?;
        let base = region.base();
        let end = base.as_ptr().addr() + region.reserved();
        let committed = region.committed();
        let block = base.cast::<Block>().as_ptr();
        // SAFETY: the region is fresh, committed for `need >= HEADER` bytes and aligned to a
        // page, so its start holds a header; nothing else knows of it.
        unsafe {
            block.write(Block {
                prev: ptr::null_mut(),
                next: ptr::null_mut(),
                before: 0,
                end,
                chunk: crate::stack::NONE,
                span: Some(ManuallyDrop::new(region)),
            })
        };
        self.held.set(self.held.get() + committed);
        self.total_spans.set(self.total_spans.get() + 1);
        Ok(block)
    }

    /// Gives up `block`, which is out of the chain: a chunk back to the thread's shelf or the
    /// cache, a span back to the thread's shelf of spans or to the kernel. With `cold`, its pages
    /// go to the kernel.
    fn release(&self, block: *mut Block, cold: bool) {
        let head = header_mut(block);
        if head.span.is_none() {
            self.held.set(self.held.get() - CHUNK);
            let index = head.chunk;
            let given = self.task
                && SHELF_OF
                    .try_with(|shelf| shelf.give_chunk(Chunk::from_index(index), cold))
                    .is_ok();
            if !given {
                match cold {
                    true => chunks::give_cold(Chunk::from_index(index), Tag::Frames),
                    false => chunks::give(Chunk::from_index(index), Tag::Frames),
                }
            }
            return;
        }
        let committed = head.span.as_deref().map_or(0, Region::committed);
        self.held.set(self.held.get() - committed);
        self.total_spans.set(self.total_spans.get() - 1);
        if cold {
            pool_cold_or_drop_span(block);
            return;
        }
        if self.task && SHELF_OF.try_with(|shelf| shelf.give_span(block)).is_ok() {
            return;
        }
        pool_or_drop_span(block);
    }

    /// Stops with the error when memory cannot be had.
    #[inline]
    #[track_caller]
    pub fn alloc_layout(&self, layout: Layout) -> NonNull<u8> {
        match self.try_alloc_layout(layout) {
            Ok(ptr) => ptr,
            Err(error) => fail(&error),
        }
    }

    /// Places `value` in the frame. Its destructor never runs: the frame forgets it at reset.
    #[inline]
    #[track_caller]
    #[expect(clippy::mut_from_ref, reason = "each call hands out fresh, disjoint memory")]
    pub fn alloc<T>(&self, value: T) -> &mut T {
        let [slot] = self.alloc_uninit_slice::<T>(1) else { crate::sync::abort() };
        slot.write(value)
    }

    /// Copies `values` into the frame.
    #[inline]
    #[track_caller]
    #[expect(clippy::mut_from_ref, reason = "each call hands out fresh, disjoint memory")]
    pub fn alloc_slice_copy<T: Copy>(&self, values: &[T]) -> &mut [T] {
        crate::arena::copy_into_slots(self.alloc_uninit_slice(values.len()), values)
    }

    /// `len` values made by `f(0)`, `f(1)`, ... in the frame. If `f` panics, the values made
    /// so far are forgotten with the frame, as every frame value is.
    #[inline]
    #[track_caller]
    #[expect(clippy::mut_from_ref, reason = "each call hands out fresh, disjoint memory")]
    pub fn alloc_slice_fill_with<T>(&self, len: usize, mut f: impl FnMut(usize) -> T) -> &mut [T] {
        let slots = self.alloc_uninit_slice::<T>(len);
        for (i, slot) in slots.iter_mut().enumerate() {
            slot.write(f(i));
        }
        // SAFETY: every slot was written. MaybeUninit<T> has T's layout, and
        // the allocation remains exclusively borrowed for the returned slice.
        unsafe { slice::from_raw_parts_mut(slots.as_mut_ptr().cast::<T>(), len) }
    }

    /// The items of `iter`, which says its length, in the frame.
    #[inline]
    #[track_caller]
    #[expect(clippy::mut_from_ref, reason = "each call hands out fresh, disjoint memory")]
    pub fn alloc_slice_from_iter<T, I>(&self, iter: I) -> &mut [T]
    where
        I: IntoIterator<Item = T>,
        I::IntoIter: ExactSizeIterator,
    {
        let mut iter = iter.into_iter();
        let len = iter.len();
        let slots = self.alloc_uninit_slice::<T>(len);
        let mut filled = 0;
        for slot in slots.iter_mut() {
            match iter.next() {
                Some(value) => {
                    slot.write(value);
                    filled += 1;
                }
                None => break,
            }
        }
        // SAFETY: only the initialized prefix of these exclusive slots is exposed.
        // MaybeUninit<T> and T have the same size and alignment.
        unsafe { slice::from_raw_parts_mut(slots.as_mut_ptr().cast::<T>(), filled) }
    }

    /// Room for `len` values of `T`, uninitialized.
    #[inline]
    #[track_caller]
    #[expect(clippy::mut_from_ref, reason = "each call hands out fresh, disjoint memory")]
    pub fn alloc_uninit_slice<T>(&self, len: usize) -> &mut [MaybeUninit<T>] {
        let layout = match Layout::array::<T>(len) {
            Ok(layout) => layout,
            Err(_) => {
                fail(&MemError::TooLarge { tag: self.tag(), what: "a frame slice", wanted: len })
            }
        };
        let ptr = self.alloc_layout(layout).cast::<MaybeUninit<T>>();
        // SAFETY: Layout::array bounds the byte size by isize::MAX. The frame gives one
        // fresh span (aligned non-null sentinel for zero bytes) until an exclusive reset.
        // MaybeUninit permits unwritten elements.
        unsafe { slice::from_raw_parts_mut(ptr.as_ptr(), len) }
    }

    /// Copies `text` into the frame.
    #[inline]
    #[track_caller]
    #[expect(clippy::mut_from_ref, reason = "each call hands out fresh, disjoint memory")]
    pub fn alloc_str(&self, text: &str) -> &mut str {
        let bytes = self.alloc_slice_copy(text.as_bytes());
        // SAFETY: the bytes are a copy of a `str`'s, so UTF-8.
        unsafe { str::from_utf8_unchecked_mut(bytes) }
    }

    /// The point to roll back to. Panics if the marker sequence is exhausted,
    /// since reusing a sequence could validate a stale marker.
    pub fn mark(&self) -> Marker {
        let previous = self.mark_seq.get();
        assert_ne!(previous, u64::MAX, "frame marker sequence exhausted");
        let seq = previous + 1;
        self.mark_seq.set(seq);
        let used = self.used();
        // At offset zero the frame may have no backing yet, or lose it to trim.
        if used == 0 && self.origin.get() == 0 {
            self.origin.set(ptr::from_ref(self).addr());
        }
        Marker { frame: self.id, base: self.mark_base(used), used, reset_epoch: self.reset_epoch, seq }
    }

    fn mark_base(&self, used: usize) -> usize {
        if used == 0 {
            self.origin.get()
        } else if self.window.1 != 0 {
            self.window.0
        } else {
            self.first.get().addr()
        }
    }

    /// Frees everything allocated since `marker` was taken; the blocks taken since stay the
    /// frame's, for what comes next. A full reset invalidates every marker. Moving the
    /// cursor back invalidates deeper markers even after reuse. More than 16 independent
    /// cuts can conservatively invalidate older markers between the two shallowest cuts.
    #[track_caller]
    pub fn reset_to(&mut self, marker: Marker) {
        assert_eq!(marker.frame, self.id, "a marker of another frame");
        assert_eq!(marker.base, self.mark_base(marker.used), "a marker of another frame");
        let valid = marker.reset_epoch == self.reset_epoch
            && marker.seq <= self.mark_seq.get()
            && self.cuts.get(..self.cuts_len.get()).is_some_and(|cuts| {
                cuts.iter().all(|slot| {
                    let cut = slot.get();
                    marker.used <= cut.used || marker.seq > cut.seq
                })
            });
        assert!(
            valid && self.roll_back(marker.used),
            "a marker taken after a point the frame was already rolled back past"
        );
    }

    /// A cut invalidates all markers already issued strictly above its target.
    fn record_cut(&self, used: usize) {
        let seq = self.mark_seq.get();
        if seq == 0 || used >= self.used() {
            return;
        }
        let mut len = self.cuts_len.get();
        let Some(active) = self.cuts.get(..len) else { crate::sync::abort() };
        for slot in active.iter().rev() {
            let last = slot.get();
            if last.used < used {
                if last.seq == seq {
                    return;
                }
                break;
            }
            // The newer, shallower cut covers every marker the old cut rejected.
            len -= 1;
        }
        if len == CUT_HISTORY {
            // Extend the oldest cut through the second cut's sequence, never
            // forgetting an invalidation. Ordinary nested rollbacks only pop.
            let [first, second, ..] = &self.cuts;
            first.set(Cut { used: first.get().used, seq: second.get().seq });
            len -= 1;
            for (dst, src) in self.cuts.iter().skip(1).zip(self.cuts.iter().skip(2)) {
                dst.set(src.get());
            }
        }
        let Some(slot) = self.cuts.get(len) else { crate::sync::abort() };
        slot.set(Cut { used, seq });
        self.cuts_len.set(len + 1);
    }

    /// Block addresses need not increase. Walk backwards in logical byte offsets,
    /// preferring the end of the preceding block at an exact boundary.
    fn roll_back(&mut self, used: usize) -> bool {
        if used > self.used() {
            return false;
        }
        self.record_cut(used);
        self.fold_peak();
        if used == 0 {
            self.rewind();
            return true;
        }
        let at = used.wrapping_sub(self.bias.get());
        let cursor = self.cursor.get();
        if self.floor.get() < at && at <= cursor.addr() {
            self.cursor.set(cursor.with_addr(at));
            return true;
        }
        let mut rolled_spans = 0;
        let mut block = self.current.get();
        while !block.is_null() {
            let head = header(block);
            if head.before < used {
                self.spans_ahead.set(self.spans_ahead.get() + rolled_spans);
                self.place(block, head.before, data(block).wrapping_add(used - head.before));
                return true;
            }
            rolled_spans += usize::from(head.span.is_some());
            block = head.prev;
        }
        false
    }

    /// The cursor back at the first block's start (or the empty frame's), the blocks kept.
    fn rewind(&self) {
        let first = self.first.get();
        if first.is_null() {
            self.cursor.set(ptr::without_provenance_mut(EMPTY));
            self.end.set(EMPTY);
            self.floor.set(usize::MAX);
            self.bias.set(0usize.wrapping_sub(EMPTY));
            self.spans_ahead.set(0);
            return;
        }
        let first_is_span = usize::from(header(first).span.is_some());
        self.spans_ahead.set(self.total_spans.get() - first_is_span);
        self.place(first, 0, data(first));
    }

    /// Frees everything, keeping its blocks for the next task. Counts the task's peak to its
    /// tag ([`tag::task_ended`]). Panics if the reset epoch is exhausted,
    /// since reusing an epoch could validate a stale marker.
    pub fn reset(&mut self) {
        assert_ne!(self.reset_epoch, u64::MAX, "frame reset epoch exhausted");
        self.reset_epoch += 1;
        self.cuts_len.set(0);
        let tag = self.tag.get();
        tag::task_ended(tag, self.peak(), self.copied());
        grow::report(tag, self.abandoned());
        self.rewind();
        self.peak.set(0);
        self.copies.set(0);
        self.copied.set(0);
        self.abandons.set(0);
        self.abandoned.set(0);
        self.exhaustion.set(None);
    }

    /// Returns an RAII [`ResetGuard`] that borrows this frame for one allocation cycle and, on
    /// drop (including unwinds), calls [`Frame::reset`] and trims committed bytes down to
    /// `keep_committed` whenever [`Frame::committed`] exceeds `keep_committed`.
    #[inline]
    pub fn reset_guard(&mut self, keep_committed: usize) -> ResetGuard<'_> {
        ResetGuard { frame: self, keep_committed }
    }

    /// Runs `f` with this frame, then resets it and trims committed bytes down to `keep_committed`
    /// whenever [`Frame::committed`] exceeds `keep_committed` (on both normal return and unwind).
    /// What `f` returns cannot borrow the frame.
    #[inline]
    pub fn with_reset<R>(&mut self, keep_committed: usize, f: impl FnOnce(&Frame) -> R) -> R {
        let guard = self.reset_guard(keep_committed);
        f(&guard)
    }

    pub(crate) fn marker_guard(&mut self) -> MarkerGuard<'_> {
        MarkerGuard { used: self.used(), frame: self }
    }

    /// Runs `f` with this frame and frees what it allocated once it returns. What `f` returns
    /// cannot borrow the frame, so nothing it allocated outlives the rollback.
    pub fn scope<R>(&mut self, f: impl FnOnce(&Frame) -> R) -> R {
        let back = self.marker_guard();
        f(&*back.frame)
    }

    /// Releases the blocks ahead of the cursor and discards the current span's pages past it,
    /// until the frame holds at most `keep` bytes (or what is in use, if more).
    ///
    /// Excess chunks return **warm** (`cold = false`) to this worker's per-worker chunk magazine
    /// and the process's warm chunk cache so hot-loop `ResetGuard` / `with_reset` trims never
    /// issue per-chunk `madvise` syscalls; global resident RAM stays bounded by the chunk space's
    /// warm high-water mark (which purges excess in coalesced batches).
    pub fn trim(&mut self, keep: usize) {
        let current = self.current.get();
        let mut last = self.tail.get();
        while !last.is_null() && last != current && self.held.get() > keep {
            let prev = header(last).prev;
            let was_span = header(last).span.is_some();
            match prev.is_null() {
                true => {
                    self.first.set(ptr::null_mut());
                    self.tail.set(ptr::null_mut());
                }
                false => {
                    header_mut(prev).next = ptr::null_mut();
                    self.tail.set(prev);
                }
            }
            if was_span {
                self.spans_ahead.set(self.spans_ahead.get() - 1);
            }
            self.release(last, false);
            last = prev;
        }
        if current.is_null() || self.held.get() <= keep {
            return;
        }
        // When the frame is completely empty (`used() == 0`), `current == first` and nothing in it
        // is live: release `current` warm too on `trim(0)`, resetting the frame to empty so its
        // chunk returns to the per-worker magazine without a hot-loop purge syscall.
        if keep == 0
            && self.used() == 0
            && !self.lent.get()
            && current == self.first.get()
            && header(current).next.is_null()
        {
            self.first.set(ptr::null_mut());
            self.current.set(ptr::null_mut());
            self.tail.set(ptr::null_mut());
            self.spans_ahead.set(0);
            self.cursor.set(ptr::without_provenance_mut(EMPTY));
            self.end.set(EMPTY);
            self.floor.set(usize::MAX);
            self.bias.set(0usize.wrapping_sub(EMPTY));
            self.release(current, false);
            return;
        }
        self.trim_tail();
    }

    /// Discards pages strictly past the cursor in the current span. No allocation
    /// can be live there because Frame is !Sync and lent blocks are excluded.
    pub fn trim_tail(&self) {
        let current = self.current.get();
        if current.is_null() || self.lent.get() {
            return;
        }
        if header(current).span.is_some() {
            let in_use = self.cursor.get().addr() - current.addr();
            if let Err(_refused) = self.change_span(current, |region| region.discard_after(in_use.max(HEADER))) {
                // Live allocations pin the span. change_span accounts for the actual
                // committed prefix even when the kernel discards only part of the tail.
            }
        }
    }

    /// Whether `[ptr, ptr + size)` ends at the cursor, in the current block: the most recent
    /// allocation.
    #[inline]
    fn is_top(&self, ptr: NonNull<u8>, size: usize) -> bool {
        let addr = ptr.as_ptr().addr();
        self.cursor.get().addr().checked_sub(size) == Some(addr) && addr >= self.floor.get()
    }

    /// Grows the top allocation, ending at the cursor, to end at `end`, in place: within the
    /// bump's end, or in the current span by committing more. Whether it could.
    fn grow_top(&self, end: usize) -> Result<bool, MemError> {
        // The block's end is exact: past the bump's end (a chunk's end, a span's committed end,
        // the limit's) the block grows only by committing its span further, else it moves.
        // `grow::ignores_end` is a test's planted bug, false in every other build.
        if end > self.end.get() && !grow::ignores_end() {
            let current = self.current.get();
            if current.is_null() || header(current).span.is_none() || end > header(current).end {
                return Ok(false);
            }
            if self.used().saturating_add(end - self.cursor.get().addr()) > self.bound() {
                return Ok(false);
            }
            let cursor = self.cursor.get();
            self.commit_span(current, end)?;
            if self.cursor.get() != cursor || end > self.end.get() {
                return Ok(false);
            }
        }
        self.cursor.set(self.cursor.get().with_addr(end));
        self.peak.set(self.peak.get().max(end.wrapping_add(self.bias.get())));
        Ok(true)
    }
}

/// Whether a fresh chunk holds `layout` after its header.
fn chunk_fits(layout: Layout) -> bool {
    layout.align() <= CHUNK
        && checked_align_up(HEADER, layout.align())
            .and_then(|at| at.checked_add(layout.size()))
            .is_some_and(|end| end <= CHUNK)
}

/// Whether the block `block` holds `layout` at its start.
fn fits(block: *mut Block, layout: Layout) -> bool {
    checked_align_up(data(block).addr(), layout.align())
        .and_then(|at| at.checked_add(layout.size()))
        .is_some_and(|end| end <= header(block).end)
}

/// The address space a span for `need` bytes reserves: room to grow in place to four times
/// the next power of two, at least 64 MB.
#[cfg(target_pointer_width = "64")]
fn span_reserve(need: usize) -> usize {
    need.checked_next_power_of_two().map_or(need, |it| it.saturating_mul(4)).max(64 << 20)
}

/// On a 32-bit target a reservation is memory taken whole: a span is what it holds.
#[cfg(not(target_pointer_width = "64"))]
fn span_reserve(need: usize) -> usize {
    need
}

/// Gives a span's region back to the kernel, its header with it.
fn drop_span(block: *mut Block) {
    let head = header_mut(block);
    // The header is inside the region: nothing reads it once the region goes.
    let Some(region) = head.span.take() else { crate::sync::abort() };
    drop(ManuallyDrop::into_inner(region));
}

impl Drop for Frame {
    fn drop(&mut self) {
        let mut block = self.first.get();
        self.first.set(ptr::null_mut());
        self.current.set(ptr::null_mut());
        self.tail.set(ptr::null_mut());
        self.spans_ahead.set(0);
        while !block.is_null() {
            let next = header(block).next;
            self.release(block, false);
            block = next;
        }
        self.seal.set(UNSEALED);
    }
}

// SAFETY: only the owning allocation's unsafe resize/free calls can retire live bytes
// through &Frame. Reset requires exclusivity, and scope and task borrows cannot escape.
// Forgotten blocks are reclaimed in bulk.
unsafe impl blaze_own::BumpAlloc for Frame {}

// SAFETY: `#[repr(C)]` with `header: Header::of::<Frame>()` its first field, made in
// `Frame::empty` (every constructor goes through it) and never written after: the field is
// private, and no method replaces it. `Allocator`'s entries take `&Frame`, as a handle does.
unsafe impl Headed for Frame {}

impl<'a> blaze_own::Provide<'a, blaze_own::Alloc<'a>> for Frame {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Alloc<'a> {
        blaze_own::Alloc::of(self)
    }
}

impl<'a> blaze_own::Provide<'a, blaze_own::Bump<'a>> for Frame {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Bump<'a> {
        blaze_own::Bump::of(self)
    }
}

impl<'a> blaze_own::Provide<'a, Arena<'a>> for Frame {
    #[inline(always)]
    fn provide(&'a self) -> Arena<'a> {
        self.arena()
    }
}

// SAFETY: blocks are disjoint ranges of the frame's chunks and spans, handed out once each and
// committed before they are returned. A block stays valid until it is deallocated or the frame
// is reset, rolled back or dropped, each of which takes `&mut Frame` (or ownership), which no
// live `&Frame` an allocation borrows allows; growing commits a span further, never moving it.
// `deallocate` and `shrink` only move the cursor back over the top block, never touching another.
unsafe impl Allocator for Frame {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let ptr = self.try_alloc_layout(layout).map_err(crate::error::alloc_error)?;
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if self.is_top(ptr, layout.size()) {
            self.record_cut(self.used() - layout.size());
            self.fold_peak();
            self.cursor.set(self.cursor.get().with_addr(ptr.as_ptr().addr()));
        }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old.size() != 0 && self.is_top(ptr, old.size()) && ptr.as_ptr().align_offset(new.align()) == 0 {
            let address = ptr.as_ptr().addr();
            if let Some(end) = address.checked_add(new.size()) {
                if self.grow_top(end).map_err(crate::error::alloc_error)? {
                    // Use the block's provenance, as in `extend_top`: the caller's pointer
                    // may only cover the old allocation.
                    let at = NonNull::new(self.cursor.get().with_addr(address)).ok_or(AllocError)?;
                    return Ok(NonNull::slice_from_raw_parts(at, new.size()));
                }
            }
        }
        let to = self.try_alloc_layout(new).map_err(crate::error::alloc_error)?;
        if old.size() != 0 {
            // SAFETY: the caller says `ptr` is a live block of `old.size()` bytes; `to` is a fresh
            // block of at least as many, so the two do not overlap.
            unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), to.as_ptr(), old.size()) };
            self.copies.set(self.copies.get().saturating_add(1));
            self.copied.set(self.copied.get().saturating_add(tag::as_u64(old.size())));
            // The old block stays taken until a reset: counted, so a profile shows it.
            self.left_behind(old.size());
        }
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
        // SAFETY: the block holds `new.size()` bytes, so `[old.size(), new.size())` is inside
        // it; memory reused after a reset may hold old bytes, hence the explicit zeroing.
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
            // SAFETY: `ptr` is a live block of at least `new.size()` bytes and `to` a fresh one.
            unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), to.as_ptr(), new.size()) };
            self.left_behind(old.size());
            return Ok(NonNull::slice_from_raw_parts(to, new.size()));
        }
        if self.is_top(ptr, old.size()) {
            self.record_cut(self.used() - (old.size() - new.size()));
            self.fold_peak();
            self.cursor.set(self.cursor.get().with_addr(ptr.as_ptr().addr() + new.size()));
        }
        Ok(NonNull::slice_from_raw_parts(ptr, new.size()))
    }
}

impl core::fmt::Debug for Frame {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Frame")
            .field("tag", &self.tag.get())
            .field("used", &self.used())
            .field("peak", &self.peak())
            .field("committed", &self.committed())
            .field("reserved", &self.limit)
            .field("bound", &self.bound())
            .field("name", &self.name)
            .finish()
    }
}

// Sound under `min_specialization`: a concrete type (blaze-own spec.rs's notes).
impl Describe for Frame {
    /// Its last refusal for want of room, kept until [`Frame::take_refusal`] or a reset.
    fn refusal(&self) -> Option<Full> {
        self.exhaustion.get().map(|(used, wanted)| self.full(used, wanted))
    }

    /// Its name, where it was made and its parent ([`Frame::who`]).
    fn who(&self) -> Option<Who> {
        Some(Frame::who(self))
    }
}

/// `&Frame` is how a frame is an allocator (`Vec<T, &Frame>`, `Erased::new(&frame)`).
impl Describe for &Frame {
    fn refusal(&self) -> Option<Full> {
        Describe::refusal(*self)
    }

    fn who(&self) -> Option<Who> {
        Describe::who(*self)
    }
}

// Sound under `min_specialization`: a concrete type (blaze-own spec.rs's notes). `grow`'s
// in-place branch, without its move: the block must end at the cursor, in the current block
// (`is_top`), so a block of another frame or arena, an earlier block of this one, and the
// outer frame's blocks while it is lent (its bump end is the lend's cursor, and an inner
// frame's floor is past every outer block) are all `Ok(None)`.
impl ExtendTop for Frame {
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        if old.size() == 0 || !self.is_top(ptr, old.size()) || ptr.as_ptr().align_offset(new.align()) != 0 {
            return Ok(None);
        }
        let address = ptr.as_ptr().addr();
        let Some(end) = address.checked_add(new.size()) else {
            return Ok(None);
        };
        // A span the kernel would not commit further is a refusal, not a cue to move.
        if !self.grow_top(end).map_err(crate::error::alloc_error)? {
            return Ok(None);
        }
        // The cursor's pointer, so the block's provenance is the current block's, covering the
        // new bytes; `ptr`'s may be narrower (an arena nested in this frame's newest block).
        let at = NonNull::new(self.cursor.get().with_addr(address)).ok_or(AllocError)?;
        Ok(Some(NonNull::slice_from_raw_parts(at, new.size())))
    }
}

impl ExtendTop for &Frame {
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        // SAFETY: forwarding preserves the same live, exclusive bump allocation,
        // equal alignment and nondecreasing size required by ExtendTop.
        unsafe { ExtendTop::extend_top(*self, ptr, old, new) }
    }
}

/// A thread's memory for its tasks' frames between tasks: chunks, and spans with their pages
/// committed. Given back to the process when the thread ends.
struct Shelf {
    chunks: [Cell<u32>; SHELF],
    len: Cell<usize>,
    /// Spans, linked through their headers' `next`.
    spans: Cell<*mut Block>,
    span_count: Cell<usize>,
    /// What it keeps at most ([`size_shelf`]): [`ShelfSize::MOST`] until its thread is sized.
    most_chunks: Cell<usize>,
    most_spans: Cell<usize>,
}

/// Number of cache-line-padded shards backing [`SPANS_POOLED`] (power of two): 128 shards give
/// 1 shard per core on 128-core Graviton 5 / EPYC hosts, eliminating mutex and `mmap_lock`
/// contention on concurrent non-task `Frame::with_reserve` releases.
const SPAN_POOL_SHARDS: usize = 128;
/// Warm slots per shard.
const SPAN_POOL_WARM_PER_SHARD: usize = 2;
/// Global cap on warm spans held across all shards: 32 × 2 MiB = 64 MiB dirty max, so all
/// active workers on 18–32+ core hosts reuse warm spans without cold-tier thrashing, while excess
/// spans move straight to the cold tier (discarded down to one granule) to preserve virtual
/// reservations without `mmap`/`munmap` churn.
const SPAN_POOL_WARM_CAP: u32 = 32;
/// Cold slots per shard: 4 × 128 = 512 cold spans (discarded down to one granule, 32 MiB max even
/// on 64 KiB granules), reusing virtual reservations without `mmap`/`munmap` churn.
const SPAN_POOL_COLD_PER_SHARD: usize = 4;
/// Total committed-byte ceiling across all shards (`SPAN_POOL * SPAN_WARM` = 96 MiB).
const SPAN_POOL_BUDGET: usize = SPAN_POOL * SPAN_WARM;
/// Committed-byte budget per shard (2 warm spans + 4 cold granules even on 64 KiB pages).
const SPAN_POOL_SHARD_BUDGET: usize =
    SPAN_POOL_WARM_PER_SHARD * SPAN_WARM + SPAN_POOL_COLD_PER_SHARD * (64 << 10);
/// 64-bit bitmap words covering [`SPAN_POOL_SHARDS`].
const SPAN_POOL_MASK_WORDS: usize = SPAN_POOL_SHARDS / 64;

const _: () = assert!(SPAN_POOL_SHARDS == 128 && SPAN_POOL_SHARDS.is_power_of_two());
const _: () = assert!(crate::index(SPAN_POOL_WARM_CAP) * SPAN_WARM <= SPAN_POOL_BUDGET);
const _: () = assert!(
    crate::index(SPAN_POOL_WARM_CAP) * SPAN_WARM
        + SPAN_POOL_SHARDS * SPAN_POOL_COLD_PER_SHARD * (64 << 10)
        <= SPAN_POOL_BUDGET
);
const _: () = assert!(SPAN_POOL_SHARD_BUDGET >= SPAN_WARM);
const _: () = assert!(SPAN_POOL_MASK_WORDS * 64 == SPAN_POOL_SHARDS);

/// Global count of warm spans currently held across all shards of [`SPANS_POOLED`], bounded by
/// [`SPAN_POOL_WARM_CAP`] (128-byte padded to prevent false sharing with `SPARE_TRIMS`/`IDS`).
static SPAN_POOL_WARM_LIVE: Padded<AtomicU32> = Padded(AtomicU32::new(0));

#[inline]
fn try_acquire_warm_span() -> bool {
    SPAN_POOL_WARM_LIVE
        .0
        .fetch_update(Ordering::AcqRel, Ordering::Relaxed, |cur| {
            (cur < SPAN_POOL_WARM_CAP).then_some(cur + 1)
        })
        .is_ok()
}

#[inline]
fn release_warm_spans(count: usize) {
    let n = u32::try_from(count).unwrap_or(u32::MAX);
    if n > 0 {
        SPAN_POOL_WARM_LIVE.0.fetch_sub(n, Ordering::Release);
    }
}

/// Pooled spans in one shard of [`SPANS_POOLED`]: up to [`SPAN_POOL_WARM_PER_SHARD`] warm spans
/// (each down to [`SPAN_WARM`]) plus up to [`SPAN_POOL_COLD_PER_SHARD`] cold spans (each down to
/// [`HEADER`], one granule), keeping committed bytes within [`SPAN_POOL_SHARD_BUDGET`].
struct SpanPool {
    warm: [*mut Block; SPAN_POOL_WARM_PER_SHARD],
    warm_len: usize,
    cold: [*mut Block; SPAN_POOL_COLD_PER_SHARD],
    cold_len: usize,
}

// SAFETY: the shard mutex transfers exclusive ownership of each detached span and
// its Send region. The atomic mask is only a hint and never authorizes a dereference.
unsafe impl Send for SpanPool {}

impl SpanPool {
    const fn empty() -> SpanPool {
        SpanPool {
            warm: [ptr::null_mut(); SPAN_POOL_WARM_PER_SHARD],
            warm_len: 0,
            cold: [ptr::null_mut(); SPAN_POOL_COLD_PER_SHARD],
            cold_len: 0,
        }
    }

    fn committed_bytes(&self) -> usize {
        let warm: usize = self
            .warm
            .iter()
            .take(self.warm_len)
            .map(|&span| header(span).span.as_deref().map_or(0, Region::committed))
            .sum();
        let cold: usize = self
            .cold
            .iter()
            .take(self.cold_len)
            .map(|&span| header(span).span.as_deref().map_or(0, Region::committed))
            .sum();
        warm + cold
    }

    /// Best-fit index in `slots` (first `len` elements) whose reservation holds `need` bytes
    /// (where `need` already includes `HEADER`).
    fn best_fit(slots: &[*mut Block], len: usize, need: usize) -> Option<usize> {
        let mut best: Option<(usize, usize)> = None;
        for (i, &span) in slots.iter().take(len).enumerate() {
            let cap = header(span).end - span.addr();
            if cap >= need && !best.is_some_and(|(_, best_cap)| cap >= best_cap) {
                best = Some((i, cap));
            }
        }
        best.map(|(i, _)| i)
    }

    /// Removes and returns the element at `at` from `slots[..*len]` via swap-remove.
    fn take_at(slots: &mut [*mut Block], len: &mut usize, at: usize) -> Option<*mut Block> {
        let last = len.checked_sub(1)?;
        let span = *slots.get(at)?;
        let tail = *slots.get(last)?;
        if let Some(slot) = slots.get_mut(at) {
            *slot = tail;
        }
        if let Some(slot) = slots.get_mut(last) {
            *slot = ptr::null_mut();
        }
        *len = last;
        Some(span)
    }

    fn take_matching(&mut self, need: usize) -> Option<(*mut Block, bool)> {
        if let Some(at) = SpanPool::best_fit(&self.warm, self.warm_len, need) {
            let mut len = self.warm_len;
            let span = SpanPool::take_at(&mut self.warm, &mut len, at);
            self.warm_len = len;
            return span.map(|s| (s, true));
        }
        if let Some(at) = SpanPool::best_fit(&self.cold, self.cold_len, need) {
            let mut len = self.cold_len;
            let span = SpanPool::take_at(&mut self.cold, &mut len, at);
            self.cold_len = len;
            return span.map(|s| (s, false));
        }
        None
    }
}

use std::sync::{Mutex, MutexGuard, PoisonError};

/// 128-byte cache-line padded span pool shard (rule 86: prevents cross-core false sharing).
#[repr(C, align(128))]
struct SpanPoolShard(Mutex<SpanPool>);

const _: () = assert!(mem::align_of::<SpanPoolShard>() == 128);

impl SpanPoolShard {
    const fn new() -> SpanPoolShard {
        SpanPoolShard(Mutex::new(SpanPool::empty()))
    }
}

/// The process's sharded [`SpanPool`]. `std` mutexes (as os.rs's and region.rs's): blaze-mem is
/// below blaze-core's named locks, and each shard is 128-byte padded and indexed by thread id.
static SPANS_POOLED: [SpanPoolShard; SPAN_POOL_SHARDS] =
    [const { SpanPoolShard::new() }; SPAN_POOL_SHARDS];

/// 128-byte cache-padded word of the non-empty shard bitmap for [`SPANS_POOLED`].
#[repr(align(128))]
struct SpanPoolMaskWord(AtomicU64);

/// Bit `i` is set while shard `i` holds at least one warm or cold span (updated only under shard
/// `i`'s mutex, so no set/clear race is possible). Lets [`take_pooled_span`] skip empty shards in
/// two atomic loads instead of issuing 128 `try_lock` RMWs on cold span allocation.
static SPAN_POOL_NONEMPTY: [SpanPoolMaskWord; SPAN_POOL_MASK_WORDS] =
    [const { SpanPoolMaskWord(AtomicU64::new(0)) }; SPAN_POOL_MASK_WORDS];

#[inline]
fn set_span_shard_nonempty(idx: usize, nonempty: bool) {
    let idx = idx & (SPAN_POOL_SHARDS - 1);
    let bit = 1u64 << (idx % 64);
    if let Some(word) = SPAN_POOL_NONEMPTY.get(idx / 64) {
        if nonempty {
            word.0.fetch_or(bit, Ordering::Release);
        } else {
            word.0.fetch_and(!bit, Ordering::Release);
        }
    }
}

#[inline]
fn span_shard_has_any(idx: usize) -> bool {
    let idx = idx & (SPAN_POOL_SHARDS - 1);
    let bit = 1u64 << (idx % 64);
    SPAN_POOL_NONEMPTY.get(idx / 64).is_some_and(|word| (word.0.load(Ordering::Acquire) & bit) != 0)
}

/// Monotonic counter assigning threads round-robin to [`SPANS_POOLED`] shards so 128 workers
/// distribute evenly (1 worker/shard) without hash collisions.
static SPAN_SHARD_NEXT: Padded<AtomicU32> = Padded(AtomicU32::new(0));

thread_local! {
    /// This thread's home shard in [`SPANS_POOLED`] (`usize::MAX` until first use; no destructor).
    static SPAN_SHARD: Cell<usize> = const { Cell::new(usize::MAX) };
}

#[inline]
pub(crate) fn thread_span_shard() -> usize {
    SPAN_SHARD
        .try_with(|cell| {
            let cur = cell.get();
            if cur < SPAN_POOL_SHARDS {
                return cur;
            }
            let assigned =
                usize::try_from(SPAN_SHARD_NEXT.0.fetch_add(1, Ordering::Relaxed)).unwrap_or(0)
                    & (SPAN_POOL_SHARDS - 1);
            cell.set(assigned);
            assigned
        })
        .unwrap_or_else(|_| {
            // During thread teardown: deterministic stack-address hash, zero allocation.
            #[cfg(target_pointer_width = "64")]
            const MUL: usize = 0x9e37_79b9_7f4a_7c15;
            #[cfg(not(target_pointer_width = "64"))]
            const MUL: usize = 0x9e37_79b9;
            let anchor = 0u8;
            let mixed = ptr::from_ref(&anchor).addr().wrapping_mul(MUL);
            (mixed >> 16) & (SPAN_POOL_SHARDS - 1)
        })
}

fn span_pool_shard(idx: usize) -> MutexGuard<'static, SpanPool> {
    let Some(shard) = SPANS_POOLED.get(idx & (SPAN_POOL_SHARDS - 1)) else { crate::sync::abort() };
    // A panic while it was held left a consistent pool: each push and pop is one store each.
    shard.0.lock().unwrap_or_else(PoisonError::into_inner)
}

/// `span`, which no shelf kept, to the calling thread's shard of the process's pool with its pages
/// past [`SPAN_WARM`] given back (or cooled to [`HEADER`] in the cold tier when warm is full or
/// [`SPAN_POOL_WARM_CAP`] is reached), or to the kernel when both tiers or the shard byte budget
/// are full.
fn pool_or_drop_span(span: *mut Block) {
    let home = thread_span_shard();
    if try_acquire_warm_span() {
        // Discard past `SPAN_WARM` outside the pool lock without `MAP_FIXED` so threads never
        // serialize on syscalls or `mmap_lock`.
        if let Some(region) = header_mut(span).span.as_deref_mut() {
            if region.committed() > SPAN_WARM && region.discard_after(SPAN_WARM).is_err() {
                // A refused discard must not leave an oversized span in the cache.
                release_warm_spans(1);
                drop_span(span);
                return;
            }
        }
        let committed = header(span).span.as_deref().map_or(0, Region::committed);
        {
            let mut pool = span_pool_shard(home);
            let len = pool.warm_len;
            if len < SPAN_POOL_WARM_PER_SHARD
                && pool.committed_bytes() + committed <= SPAN_POOL_SHARD_BUDGET
            {
                if let Some(slot) = pool.warm.get_mut(len) {
                    *slot = span;
                    pool.warm_len = len + 1;
                    set_span_shard_nonempty(home, true);
                    return;
                }
            }
        }
        release_warm_spans(1);
    }
    pool_cold_or_drop_span_in(home, span);
}

/// Discards `span` down to its header granule (`HEADER`) without `MAP_FIXED` and keeps its
/// virtual reservation in the cold tier of the calling thread's shard in [`SPANS_POOLED`], or
/// releases it to the kernel if the cold tier or shard budget is full.
fn pool_cold_or_drop_span(span: *mut Block) {
    pool_cold_or_drop_span_in(thread_span_shard(), span);
}

fn pool_cold_or_drop_span_in(shard: usize, span: *mut Block) {
    if let Some(region) = header_mut(span).span.as_deref_mut() {
        if region.discard_after(HEADER).is_err() {
            drop_span(span);
            return;
        }
    }
    let committed = header(span).span.as_deref().map_or(0, Region::committed);
    let mut pool = span_pool_shard(shard);
    let len = pool.cold_len;
    if len < SPAN_POOL_COLD_PER_SHARD
        && pool.committed_bytes() + committed <= SPAN_POOL_SHARD_BUDGET
    {
        if let Some(slot) = pool.cold.get_mut(len) {
            *slot = span;
            pool.cold_len = len + 1;
            set_span_shard_nonempty(shard, true);
            return;
        }
    }
    drop(pool);
    drop_span(span);
}

/// A pooled span whose reservation holds `need` bytes, out of the calling thread's shard first
/// (preferring warm, then cold, best-fit by reservation capacity), then non-blocking steal across
/// non-empty sibling shards via [`SPAN_POOL_NONEMPTY`] + `try_lock` so asymmetric producer/consumer
/// threads reuse reservations without scanning empty shards or serializing on locks.
fn take_pooled_span(need: usize) -> Option<*mut Block> {
    let home = thread_span_shard();
    if span_shard_has_any(home) {
        let mut pool = span_pool_shard(home);
        let taken = pool.take_matching(need);
        if pool.warm_len == 0 && pool.cold_len == 0 {
            set_span_shard_nonempty(home, false);
        }
        if let Some((span, was_warm)) = taken {
            if was_warm {
                release_warm_spans(1);
            }
            return Some(span);
        }
    }
    let start_word = home / 64;
    for wstep in 0..SPAN_POOL_MASK_WORDS {
        let word_idx = (start_word + wstep) % SPAN_POOL_MASK_WORDS;
        let mut bits = SPAN_POOL_NONEMPTY
            .get(word_idx)
            .map_or(0, |word| word.0.load(Ordering::Acquire));
        while bits != 0 {
            let bit = usize::try_from(bits.trailing_zeros()).unwrap_or(0);
            bits &= bits - 1;
            let idx = word_idx * 64 + bit;
            if idx == home {
                continue;
            }
            let Some(shard) = SPANS_POOLED.get(idx) else { continue };
            let Ok(mut pool) = shard.0.try_lock() else { continue };
            let taken = pool.take_matching(need);
            if pool.warm_len == 0 && pool.cold_len == 0 {
                set_span_shard_nonempty(idx, false);
            }
            if let Some((span, was_warm)) = taken {
                if was_warm {
                    release_warm_spans(1);
                }
                return Some(span);
            }
        }
    }
    None
}

/// The bytes the process's sharded pool of spans keeps committed.
pub fn pooled_span_bytes() -> usize {
    let mut total = 0usize;
    for i in 0..SPAN_POOL_SHARDS {
        total = total.saturating_add(span_pool_shard(i).committed_bytes());
    }
    total
}

/// The bytes one shard of the sharded span pool keeps committed.
#[cfg(test)]
pub(crate) fn pooled_span_bytes_shard(shard: usize) -> usize {
    span_pool_shard(shard).committed_bytes()
}

/// Moves every warm pooled span in `shard` to the cold tier (discarded down to one granule)
/// without unmapping its virtual reservation: sheds resident RAM for one worker's shard in a
/// single uncontended lock (or zero locks when empty via [`SPAN_POOL_NONEMPTY`]).
pub fn cool_span_pool_shard(shard: usize) {
    let idx = shard & (SPAN_POOL_SHARDS - 1);
    if !span_shard_has_any(idx) {
        return;
    }
    let (warm, warm_len) = {
        let mut pool = span_pool_shard(idx);
        let len = pool.warm_len;
        pool.warm_len = 0;
        let spans = pool.warm;
        for slot in pool.warm.iter_mut().take(len) {
            *slot = ptr::null_mut();
        }
        if pool.cold_len == 0 {
            set_span_shard_nonempty(idx, false);
        }
        (spans, len)
    };
    release_warm_spans(warm_len);
    for &span in warm.iter().take(warm_len) {
        pool_cold_or_drop_span_in(idx, span);
    }
}

/// Moves every warm pooled span across all shards to the cold tier (discarded down to one
/// granule) without unmapping its virtual reservation: sheds resident RAM between phases without
/// `munmap` churn.
pub fn cool_span_pool() {
    for i in 0..SPAN_POOL_SHARDS {
        cool_span_pool_shard(i);
    }
}

/// Gives every pooled span in `shard` back to the kernel in a single uncontended lock (or zero
/// locks when empty).
pub fn trim_span_pool_shard(shard: usize) {
    let idx = shard & (SPAN_POOL_SHARDS - 1);
    if !span_shard_has_any(idx) {
        return;
    }
    let (warm, warm_len, cold, cold_len) = {
        let mut pool = span_pool_shard(idx);
        let wlen = pool.warm_len;
        let clen = pool.cold_len;
        pool.warm_len = 0;
        pool.cold_len = 0;
        let warm = pool.warm;
        let cold = pool.cold;
        for slot in pool.warm.iter_mut().take(wlen) {
            *slot = ptr::null_mut();
        }
        for slot in pool.cold.iter_mut().take(clen) {
            *slot = ptr::null_mut();
        }
        set_span_shard_nonempty(idx, false);
        (warm, wlen, cold, clen)
    };
    release_warm_spans(warm_len);
    for &span in warm.iter().take(warm_len) {
        drop_span(span);
    }
    for &span in cold.iter().take(cold_len) {
        drop_span(span);
    }
}

/// Gives every pooled span across all shards to the kernel: with [`trim_spare`], after a burst.
pub fn trim_span_pool() {
    for i in 0..SPAN_POOL_SHARDS {
        trim_span_pool_shard(i);
    }
}

/// Sizes the calling thread's shelf for the machine: what a pool's worker does as it starts,
/// with the size its pool was handed ([`ShelfSize::for_threads`] of the pool's workers). What
/// the shelf keeps past the size goes to the process's pools now.
pub fn size_shelf(size: ShelfSize) {
    if let Err(_destroyed) = SHELF_OF.try_with(|shelf| shelf.resize(size)) {
        // TLS teardown has already released the shelf.
    }
}

impl Shelf {
    /// Keeps at most `size` from now on; what it keeps past it goes to the process's pools.
    fn resize(&self, size: ShelfSize) {
        self.most_chunks.set(size.chunks.min(SHELF));
        self.most_spans.set(size.spans.min(SPANS));
        while self.len.get() > self.most_chunks.get() {
            let len = self.len.get() - 1;
            self.len.set(len);
            // Past the new most, so to the process's cache warm (`give_chunk`'s other arm).
            if let Some(slot) = self.chunks.get(len) {
                self.give_chunk(Chunk::from_index(slot.get()), false);
            }
        }
        while self.span_count.get() > self.most_spans.get() {
            let span = self.spans.get();
            self.spans.set(header(span).next);
            self.span_count.set(self.span_count.get() - 1);
            pool_or_drop_span(span);
        }
    }

    /// The shelf's top chunk, if it keeps any.
    fn take_chunk(&self) -> Option<Chunk> {
        let len = self.len.get();
        if len == 0 {
            return None;
        }
        self.len.set(len - 1);
        self.chunks.get(len - 1).map(|slot| Chunk::from_index(slot.get()))
    }

    /// Keeps a chunk a task's frame gave up, or gives it to the cache when the shelf is full
    /// (to the kernel's pages with `cold`).
    fn give_chunk(&self, chunk: Chunk, cold: bool) {
        let len = self.len.get();
        if len < self.most_chunks.get() && !cold {
            if let Some(slot) = self.chunks.get(len) {
                slot.set(chunk.index());
                self.len.set(len + 1);
                return;
            }
        }
        match cold {
            true => chunks::give_cold(chunk, Tag::Frames),
            false => chunks::give(chunk, Tag::Frames),
        }
    }

    /// A warm span whose reservation holds `need` bytes, out of the shelf, else out of the
    /// process's pool.
    fn take_span(&self, need: usize) -> Option<*mut Block> {
        let mut prev: *mut Block = ptr::null_mut();
        let mut span = self.spans.get();
        while !span.is_null() {
            let head = header(span);
            if head.end - span.addr() >= need {
                match prev.is_null() {
                    true => self.spans.set(head.next),
                    false => header_mut(prev).next = head.next,
                }
                self.span_count.set(self.span_count.get() - 1);
                return Some(span);
            }
            prev = span;
            span = head.next;
        }
        take_pooled_span(need)
    }

    /// Keeps a span a task's frame gave up, its pages past [`SPAN_WARM`] discarded without
    /// `MAP_FIXED`, or gives it to the process's pool when the shelf is full (whole to the kernel
    /// when that is full too).
    fn give_span(&self, span: *mut Block) {
        if self.span_count.get() >= self.most_spans.get() {
            pool_or_drop_span(span);
            return;
        }
        let head = header_mut(span);
        if let Some(region) = head.span.as_deref_mut() {
            if region.discard_after(SPAN_WARM).is_err() {
                drop_span(span);
                return;
            }
        }
        self.store_span(span);
    }

    fn store_span(&self, span: *mut Block) {
        // A meter callback may have filled or resized the shelf during discard.
        if self.span_count.get() >= self.most_spans.get() {
            pool_or_drop_span(span);
            return;
        }
        let head = header_mut(span);
        head.prev = ptr::null_mut();
        head.next = self.spans.get();
        self.spans.set(span);
        self.span_count.set(self.span_count.get() + 1);
    }

    /// Keeps at most `keep` bytes: the chunks past it go to the cache cold in one coalesced
    /// batch, the spans past it go to the kernel, and the last span kept is discarded down to
    /// what is left of `keep` without `MAP_FIXED`.
    fn trim(&self, keep: usize) {
        let keep_chunks = (keep / CHUNK).min(SHELF);
        let mut excess = [0u32; SHELF];
        let mut excess_len = 0usize;
        while self.len.get() > keep_chunks {
            let len = self.len.get() - 1;
            self.len.set(len);
            if let (Some(dst), Some(src)) = (excess.get_mut(excess_len), self.chunks.get(len)) {
                *dst = src.get();
                excess_len += 1;
            }
        }
        if excess_len > 0 {
            if let Some(slice) = excess.get(..excess_len) {
                chunks::give_cold_all(slice, Tag::Frames);
            }
        }
        let mut left = keep - keep_chunks * CHUNK;
        // Detach the entire suffix before any discard or unmap. A callback
        // can take or replace even the preceding span through the live shelf.
        struct Detached(*mut Block);
        impl Drop for Detached {
            fn drop(&mut self) {
                while !self.0.is_null() {
                    let span = self.0;
                    self.0 = header(span).next;
                    drop_span(span);
                }
            }
        }
        let mut prev: *mut Block = ptr::null_mut();
        let mut span = self.spans.get();
        let mut kept = 0;
        while !span.is_null() {
            let head = header(span);
            let committed = head.span.as_deref().map_or(0, Region::committed);
            if left < committed {
                break;
            }
            left -= committed;
            kept += 1;
            prev = span;
            span = head.next;
        }
        if span.is_null() {
            return;
        }
        let mut detached = Detached(span);
        if prev.is_null() {
            self.spans.set(ptr::null_mut());
        } else {
            header_mut(prev).next = ptr::null_mut();
        }
        self.span_count.set(kept);
        if left >= HEADER {
            if let Some(region) = header_mut(span).span.as_deref_mut() {
                if region.discard_after(left).is_err() {
                    // Detached still owns this span and will unmap the whole suffix.
                    return;
                }
            }
            detached.0 = header(span).next;
            self.store_span(span);
        }
    }

    /// Gives all chunks on this shelf to the chunk cache cold in one coalesced batch and moves
    /// all spans to the process's cold span pool (discarded down to one granule) without `munmap`.
    fn cool(&self) {
        let mut excess = [0u32; SHELF];
        let mut excess_len = 0usize;
        while let Some(len) = self.len.get().checked_sub(1) {
            self.len.set(len);
            if let (Some(dst), Some(slot)) = (excess.get_mut(excess_len), self.chunks.get(len)) {
                *dst = slot.get();
                excess_len += 1;
            }
        }
        if excess_len > 0 {
            if let Some(slice) = excess.get(..excess_len) {
                chunks::give_cold_all(slice, Tag::Frames);
            }
        }
        let mut span = self.spans.get();
        self.spans.set(ptr::null_mut());
        self.span_count.set(0);
        while !span.is_null() {
            let next = header(span).next;
            pool_cold_or_drop_span(span);
            span = next;
        }
    }

    fn count(&self) -> usize {
        self.len.get() + self.span_count.get()
    }

    /// The bytes its blocks keep committed: its chunks whole, and each span's committed part.
    fn bytes(&self) -> usize {
        let mut bytes = self.len.get() * CHUNK;
        let mut span = self.spans.get();
        while !span.is_null() {
            let head = header(span);
            bytes += head.span.as_deref().map_or(0, Region::committed);
            span = head.next;
        }
        bytes
    }
}

impl Drop for Shelf {
    fn drop(&mut self) {
        let len = self.len.get();
        if len > 0 {
            let mut buf = [0u32; SHELF];
            for (dst, slot) in buf.iter_mut().zip(&self.chunks).take(len) {
                *dst = slot.get();
            }
            self.len.set(0);
            if let Some(slice) = buf.get(..len) {
                chunks::give_all(slice, Tag::Frames);
            }
        }
        let mut span = self.spans.get();
        self.spans.set(ptr::null_mut());
        while !span.is_null() {
            let next = header(span).next;
            drop_span(span);
            span = next;
        }
    }
}

/// The thread's tasks: the innermost one's frame, what the frames enclosing it used when it
/// began, and the most the thread's frames held at once since the innermost [`measure`] began.
struct Stack {
    current: Cell<*const Frame>,
    below: Cell<usize>,
    peak: Cell<usize>,
    /// Frame ids handed out to this thread's tasks, `next..end`.
    ids: Cell<(u64, u64)>,
    /// What the thread's global allocations outside any task count to, while [`heap_of`] runs.
    heap: Cell<Option<Tag>>,
}

// D171: this shelf is per-worker state held by the thread, the form the workers' cells
// (bstd's `workers`) replace. It moves when its callers can reach a worker cell: the shelf
// becomes a `Shelf` value in the worker's own fields, `task` and `heap_of` take `&Shelf`
// handed by their driver (`cx.on_worker(|w| frame::task_on(w.shelf(), tag, ..))`), and this
// `thread_local!` is deleted with the last caller. The global allocator's hook (`heap_of`'s
// tag, read inside `GlobalAlloc`) is the one exception: an allocator has no context, so its
// named thread-local stays (C3).
thread_local! {
    static SHELF_OF: Shelf = const {
        Shelf {
            chunks: [const { Cell::new(0) }; SHELF],
            len: Cell::new(0),
            spans: Cell::new(ptr::null_mut()),
            span_count: Cell::new(0),
            most_chunks: Cell::new(SHELF),
            most_spans: Cell::new(SPANS),
        }
    };
    static STACK: Stack = const {
        Stack {
            current: Cell::new(ptr::null()),
            below: Cell::new(0),
            peak: Cell::new(0),
            ids: Cell::new((0, 0)),
            heap: Cell::new(None),
        }
    };
}

/// An id for a task's frame: from a block of 1024 the thread takes at once, so a task does not
/// write a shared line for one.
fn task_id(stack: &Stack) -> u64 {
    let (next, end) = stack.ids.get();
    if next != end {
        stack.ids.set((next + 1, end));
        return next;
    }
    let start = reserve_frame_ids(1024);
    stack.ids.set((start + 1, start + 1024));
    start
}

/// The innermost task's frame of the calling thread, if it is in one.
///
/// # Safety
///
/// The reference is used only while the task that made it current is running, on this
/// thread: within a call made from inside its closure.
#[inline(never)]
unsafe fn innermost<'a>() -> Option<&'a Frame> {
    let frame = STACK.try_with(|stack| stack.current.get()).unwrap_or(ptr::null());
    // SAFETY: `task` points `current` at the frame its `Back` borrows on `task`'s own stack (never
    // moved while its closure runs) and points it back at the outer task's before that frame
    // is dropped. The caller uses it only within that closure, deeper on the same thread's
    // stack, so the frame is alive meanwhile, and no reset happens: a reset takes `&mut Frame`,
    // which nothing has while `task` lends `&Frame`.
    unsafe { frame.as_ref() }
}

/// Reject a malformed enclosing address without reading through it.
#[cold]
#[inline(never)]
fn refuse_unmapped(outer: *const Frame, starting: u64) -> ! {
    panic!(
        "blaze-mem: task {starting} starts inside the frame at {outer:p}, which this thread's \
         stack names as the enclosing task's, and no frame can be there: it is {}; a task frame \
         was carried wrong across a job's switch, or a number was stored as a frame. Task \
         {starting} starts at:\n{}",
        if outer.addr() < LOWEST {
            "below the lowest address mapped"
        } else {
            "not aligned as a frame is"
        },
        std::backtrace::Backtrace::force_capture()
    )
}

/// No address below this is mapped: Linux's default `vm.mmap_min_addr`, and far below macOS's
/// zero page.
const LOWEST: usize = 1 << 16;

#[cold]
#[inline(never)]
fn refuse_outer(outer: &Frame, starting: u64) -> ! {
    let seal = outer.seal.get();
    let owner = outer.id;
    let why = if seal == UNSEALED { "dropped" } else { "not a frame, or overwritten" };
    // A seal is diagnostic only. Read owner metadata exclusively from a live borrow.
    let owned = if seal == UNSEALED {
        let opened_at = outer.opened_at;
        let ended_on = outer.ended_on.get();
        let here = STACK.try_with(|stack| ptr::from_ref(stack).addr()).unwrap_or(0);
        let ended = match ended_on {
            0 => "ended by no task's end",
            on if on == here => "ended on this thread",
            _ => "ended on another thread",
        };
        DroppedOwner(Some((owner, opened_at, ended)))
    } else {
        DroppedOwner(None)
    };
    panic!(
        "blaze-mem: task {starting} starts inside the frame at {outer:p}, which this thread's \
         stack names as the enclosing task's, and it is {why}: its seal is {seal:#x}, where a \
         live frame of its owner, task {owner}, has {:#x}; a task frame was carried wrong \
         across a job's switch.{owned} The frame's address is {}. Task {starting} starts at:\n{}",
        sealed(owner),
        whereabouts(outer),
        std::backtrace::Backtrace::force_capture()
    )
}

/// Details of a live frame whose seal indicates a premature task end.
struct DroppedOwner(Option<(u64, &'static Location<'static>, &'static str)>);

impl core::fmt::Display for DroppedOwner {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.0 {
            Some((owner, opened_at, ended)) => write!(f, " Task {owner} was opened at {opened_at} and {ended}."),
            None => Ok(()),
        }
    }
}

/// Where a frame lies against the stack pointer of the thread that asked ([`whereabouts`]),
/// written into a panic's message with nothing allocated.
struct Whereabouts {
    by: usize,
    side: &'static str,
    sp: usize,
}

impl core::fmt::Display for Whereabouts {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let Whereabouts { by, side, sp } = self;
        write!(f, "{by:#x} bytes {side} this thread's stack pointer {sp:#x}")
    }
}

/// Where `at` lies against the calling thread's stack pointer: the frame of a call still under
/// way on this stack is above it, by less than the stack's size; one below it is of a call
/// that returned, and one far either way is on another stack (another fiber's, a segment
/// `stdx::ensure_sufficient_stack` grew) or not on a stack.
#[inline(never)]
fn whereabouts(at: *const Frame) -> Whereabouts {
    let here = 0u8;
    let sp = ptr::from_ref(&here).addr();
    let (by, side) = match at.addr().checked_sub(sp) {
        Some(above) => (above, "above"),
        None => (sp - at.addr(), "below"),
    };
    Whereabouts { by, side, sp }
}

/// Report a bad seal at the switch. Only the task lifetime protocol can establish
/// liveness. A mapped stack or matching seal alone never justifies a dereference.
#[inline(never)]
fn check_carried(frame: &Frame, switch: &'static str) {
    let seal = frame.seal.get();
    if seal == sealed(frame.id) {
        return;
    }
    let why = if seal == UNSEALED { "dropped" } else { "not a frame, or overwritten" };
    panic!(
        "blaze-mem: a job {switch} carrying the frame at {frame:p} as its innermost task's, and it \
         is {why}; the frame's address is {}. The switch is at:\n{}",
        whereabouts(frame),
        std::backtrace::Backtrace::force_capture()
    )
}

/// Reject implausible addresses before the first dereference.
#[inline]
fn check_outer_address(outer: *const Frame, starting: u64) {
    let address = outer.addr();
    if !outer.is_null() && (address < LOWEST || address % mem::align_of::<Frame>() != 0) {
        refuse_unmapped(outer, starting);
    }
}

/// Runs a task of `tag` with a frame of its own, empty, and frees it when `f` returns or
/// unwinds. A task inside a task, at any depth, gets another frame, so the inner end frees only
/// the inner task's memory. What `f` returns cannot borrow the frame.
///
/// Once the thread's shelves are warm a task makes no system call and no global allocation:
/// its frame is a header here, and its blocks come from and go back to the shelves (or the
/// process's chunk cache).
#[track_caller]
pub fn task<R>(tag: Tag, f: impl FnOnce(&Frame) -> R) -> R {
    // Keep the frame outside the guard. Drop's exclusive borrow of Back must not
    // invalidate the shared frame pointer still installed in TLS.
    struct Back<'f> {
        frame: &'f Frame,
        outer: Option<&'f Frame>,
        /// What the enclosing frames used when this task began, and the outer one's part.
        below: usize,
        outer_below: usize,
        outer_used: usize,
        /// Where the outer frame's bump stopped before it lent this one the rest of its chunk.
        lent: Option<usize>,
    }
    impl Drop for Back<'_> {
        fn drop(&mut self) {
            let outer = self.outer;
            let outer_now = outer.map_or(0, Frame::used);
            // Nothing of this task's is used past here: what `f` returned cannot borrow its
            // frame, so the lent bytes are the outer frame's again.
            if let (Some(outer), Some(end)) = (outer, self.lent) {
                outer.take_back(end);
            }
            // What the outer frame grew by while this task ran, counted on top of this one's
            // peak: the two may not have been at once, so this errs high.
            let grew = outer_now.saturating_sub(self.outer_used);
            // Telemetry must never unwind before end_task restores the live TLS pointer.
            let held = self.below.saturating_add(self.frame.peak()).saturating_add(grew);
            end_task(self.frame, outer.map_or(ptr::null(), |frame| ptr::from_ref(frame)), self.outer_below, held);
            let tag = self.frame.tag();
            tag::task_ended(tag, self.frame.peak(), self.frame.copied());
            grow::report(tag, self.frame.abandoned());
            // Dropping the frame, after this, gives its blocks to the thread's shelves.
        }
    }
    let (outer, outer_below, id) = begin_task();
    check_outer_address(outer, id);
    // SAFETY: TLS is null or points to the enclosing task's unmoved stack frame.
    // Its guard outlives this call, including unwind, and permits only shared access.
    let outer_frame = unsafe { outer.as_ref() };
    if let Some(parent) = outer_frame {
        if parent.seal.get() != sealed(parent.id) {
            refuse_outer(parent, id);
        }
    }
    let outer_used = outer_frame.map_or(0, Frame::used);
    let below = outer_below.saturating_add(outer_used);
    let (frame, lent) = match outer_frame {
        Some(outer) => Frame::inner(outer, tag, id),
        None => (Frame::empty(FRAME_RESERVE, tag, id, true), None),
    };
    let _back = Back { frame: &frame, outer: outer_frame, below, outer_below, outer_used, lent };
    enter_task(&frame, below);
    f(&frame)
}

// A job can resume on another thread after any wait inside a task, so every access to `STACK`
// is a call of its own that ends before any wait: inlined into a task's caller, the
// thread-local's address could be kept from before the wait.

/// The thread's innermost frame, what the frames enclosing it use, and a new task's id.
#[inline(never)]
fn begin_task() -> (*const Frame, usize, u64) {
    STACK
        .try_with(|stack| (stack.current.get(), stack.below.get(), task_id(stack)))
        .unwrap_or_else(|_| (ptr::null(), 0, reserve_frame_ids(1)))
}

#[inline(never)]
fn enter_task(frame: &Frame, below: usize) {
    if let Err(_destroyed) = STACK.try_with(|stack| {
        stack.current.set(frame);
        stack.below.set(below);
    }) {
        // During TLS teardown begin_task assigned a standalone id without an enclosing stack.
    }
}

/// `frame`'s task ended on this thread: `outer` is innermost again, and the thread's peak is
/// at least `held`.
#[inline(never)]
fn end_task(frame: &Frame, outer: *const Frame, outer_below: usize, held: usize) {
    if let Err(_destroyed) = STACK.try_with(|stack| {
        frame.ended_on.set(ptr::from_ref(stack).addr());
        stack.current.set(outer);
        stack.below.set(outer_below);
        if held > stack.peak.get() {
            stack.peak.set(held);
        }
    }) {
        // A thread being torn down has no stack left to restore.
    }
}

/// Runs `f` with the frame of the innermost [`task`] the calling thread is in: for code a task
/// reaches through calls that don't pass its frame (a query's body, run by the db's executor).
/// Stops, naming the caller, when it is in none: code that allocates for a task runs in one
/// (no-fallback). What `f` returns cannot borrow the frame.
#[track_caller]
pub fn current<R>(f: impl FnOnce(&Frame) -> R) -> R {
    // SAFETY: the frame is used only within `f`, called here, inside the task's closure.
    let frame = unsafe { innermost() };
    let Some(frame) = frame else { panic!("frame::current outside any frame::task") };
    f(frame)
}

/// The calling thread's innermost task frame, taken off it for a job that switches out (a
/// fiber's, which may resume on another thread): the thread is in no task after, until
/// [`put_current`] puts back what this took, on the thread the job resumes on. With
/// [`take_below`] and [`take_peak`], the rest of the job's task state.
#[inline(never)]
pub fn take_current() -> Option<NonZeroUsize> {
    let taken = STACK.try_with(|stack| stack.current.replace(ptr::null())).unwrap_or(ptr::null());
    // SAFETY: as in innermost, the current task owns the unmoved frame for this call.
    let frame = unsafe { taken.as_ref() }?;
    check_carried(frame, "switched out");
    NonZeroUsize::new(taken.expose_provenance())
}

/// Puts back what [`take_current`] took, on a thread in no task.
///
/// # Safety
///
/// `taken` must be the live frame pointer returned by [`take_current`] for the resuming
/// task and must not have been put back since then. The task's stack frame must remain
/// alive at its original address while installed. A cross-thread handoff must
/// synchronize with suspension and exclude all concurrent access to the task.
///
/// # Panics
///
/// Where the thread is in a task: another job's frame would be lost.
#[inline(never)]
pub unsafe fn put_current(taken: NonZeroUsize) {
    let frame = ptr::with_exposed_provenance::<Frame>(taken.get());
    // SAFETY: the caller returns the exact exposed pointer from take_current, keeping
    // its task's stack alive and exclusively scheduled throughout this installation.
    check_carried(unsafe { &*frame }, "switched in");
    STACK.with(|stack| {
        assert!(
            stack.current.get().is_null(),
            "a job's frame put back on a thread inside another task"
        );
        // Used only as `innermost` says: by the job that owns the frame, which runs on this
        // thread from now on.
        stack.current.set(frame);
    });
}

/// What the frames enclosing the switching job's task used ([`take_current`]).
#[inline(never)]
pub fn take_below() -> Option<NonZeroUsize> {
    NonZeroUsize::new(STACK.try_with(|stack| stack.below.replace(0)).unwrap_or(0))
}

#[inline(never)]
pub fn put_below(taken: NonZeroUsize) {
    STACK.with(|stack| stack.below.set(taken.get()));
}

/// The most the switching job's frames held since its innermost [`measure`] began
/// ([`take_current`]): in the job's own terms (what its enclosing frames used and its frames'
/// peaks), so it means the same on the thread that resumes it, where the thread's own is
/// another job's.
#[inline(never)]
pub fn take_peak() -> Option<NonZeroUsize> {
    NonZeroUsize::new(STACK.try_with(|stack| stack.peak.replace(0)).unwrap_or(0))
}

#[inline(never)]
pub fn put_peak(taken: NonZeroUsize) {
    STACK.with(|stack| stack.peak.set(taken.get()));
}

/// The tag of the [`task`] the calling thread runs; outside any, the tag [`heap_of`] names,
/// else `None`: what the global allocator charges an allocation to
/// (`blaze_graph::arena::Counting`). Allocates nothing, takes no lock and never panics, so an
/// allocator may call it, on a thread being torn down too.
#[inline(never)]
pub fn running_tag() -> Option<Tag> {
    // `innermost`'s read, inline: the allocator asks on every allocation, and a call more is a
    // tenth of its cost. This function is the call that keeps the read from moving across a
    // job's switch of threads.
    STACK
        .try_with(|stack| {
            let frame = stack.current.get();
            // SAFETY: as `innermost`'s: the frame is alive while the calling thread is in its
            // task, and only its tag is read, here.
            unsafe { frame.as_ref() }.map(Frame::tag).or(stack.heap.get())
        })
        .unwrap_or(None)
}

/// Runs `f` with the global heap the calling thread allocates outside any [`task`] counted to
/// `tag` ([`running_tag`]): for a thread's own work that opens no frame (the daemon's loop), so
/// its allocations are named, not counted outside any task. It opens no frame: [`in_task`] stays
/// false, so what decides by the running task (a kept value's tag, `blocks::Kept::here`; a
/// tree's budget) decides as outside one, and a task `f` runs counts to its own tag.
pub fn heap_of<R>(tag: Tag, f: impl FnOnce() -> R) -> R {
    struct Restore(Option<Tag>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Err(_destroyed) = STACK.try_with(|stack| stack.heap.set(self.0)) {
                // During TLS destruction the stack is already gone and needs no restoration.
            }
        }
    }
    let _restore = Restore(STACK.try_with(|stack| stack.heap.replace(Some(tag))).unwrap_or(None));
    f()
}

/// Whether the calling thread is in a [`task`], so [`current`] has a frame to give.
#[inline(never)]
pub fn in_task() -> bool {
    STACK.try_with(|stack| !stack.current.get().is_null()).unwrap_or(false)
}

/// Runs `f` and says the most bytes the calling thread's task frames held at once while it ran,
/// above what they held when it began: a nested task's on top of its enclosing tasks'. Measures
/// nest, an inner one's peak part of the outer one's. Frames made with [`Frame::new`] are not
/// counted.
///
/// It is counted when a task ends and when a measure ends, never per allocation, and allocates
/// nothing. An enclosing frame that grows while an inner task runs counts its growth on top of
/// the inner task's peak, so the measure errs high, never low.
pub fn measure<R>(f: impl FnOnce() -> R) -> (R, usize) {
    struct Restore<'f> {
        frame: Option<&'f Frame>,
        below: usize,
        frame_peak: usize,
        thread_peak: usize,
    }
    impl Restore<'_> {
        /// The most held since the measure began, as the thread stands now.
        fn top(&self) -> usize {
            let inner = self.frame.map_or(0, |frame| self.below.saturating_add(frame.peak()));
            thread_peak().max(inner)
        }
    }
    impl Drop for Restore<'_> {
        // On a panic too: the outer measure and the frame's own peak still see what `f` held.
        fn drop(&mut self) {
            let top = self.top();
            if let Some(frame) = self.frame {
                frame.peak.set(frame.peak().max(self.frame_peak));
            }
            set_thread_peak(top.max(self.thread_peak));
        }
    }
    // SAFETY: the frame is used only in this call, made inside its task's closure; the tasks `f`
    // runs end before it returns, so it is the innermost again when `Restore` reads it.
    let frame = unsafe { innermost() };
    let below = STACK.try_with(|stack| stack.below.get()).unwrap_or(0);
    let base = below.saturating_add(frame.map_or(0, Frame::used));
    let frame_peak = frame.map_or(0, |frame| {
        let peak = frame.peak();
        frame.peak.set(frame.used());
        peak
    });
    let thread_peak = STACK.try_with(|stack| stack.peak.replace(base)).unwrap_or(0);
    let restore = Restore { frame, below, frame_peak, thread_peak };
    let result = f();
    let top = restore.top();
    drop(restore);
    (result, top.saturating_sub(base))
}

#[inline(never)]
fn thread_peak() -> usize {
    STACK.try_with(|stack| stack.peak.get()).unwrap_or(0)
}

#[inline(never)]
fn set_thread_peak(peak: usize) {
    if let Err(_destroyed) = STACK.try_with(|stack| stack.peak.set(peak)) {
        // No thread peak survives TLS teardown.
    }
}

/// Blocks of frame memory (chunks and spans) the calling thread keeps warm for its next tasks.
pub fn spare_frames() -> usize {
    SHELF_OF.try_with(Shelf::count).unwrap_or(0)
}

/// Bytes of frame memory the calling thread keeps warm for its next tasks, committed and
/// charged to no task: at most [`WARM`].
pub fn spare_bytes() -> usize {
    SHELF_OF.try_with(Shelf::bytes).unwrap_or(0)
}

/// Trims the frame memory the calling thread keeps warm to `keep` bytes, the rest given back
/// to the kernel: what a worker does when it goes idle after a burst.
pub fn trim_spare(keep: usize) {
    if let Err(_destroyed) = SHELF_OF.try_with(|shelf| shelf.trim(keep)) {
        // TLS teardown already released the cached blocks.
    }
}

/// Gives back pages of the calling thread's warm frame memory without unmapping spans: chunks go
/// cold to the chunk cache and spans move to the cold span pool (decommitted to one granule).
pub fn cool_spare() {
    if let Err(_destroyed) = SHELF_OF.try_with(Shelf::cool) {
        // TLS teardown already released the cached blocks.
    }
}

/// Settles any pending process-wide trim/cool request ([`settle_spare`]) and then cools this
/// thread's remaining warm shelf chunks, spans, and home span shard right before an OS park
/// syscall so parked workers never hold dirty shelves across phases even if [`ask_spare_cool`]
/// arrives after the worker has already parked.
///
/// Fast path when the shelf and home shard are already empty: zero syscalls and zero locks.
pub fn cool_before_park() {
    let _ = settle_spare();
    cool_spare();
    chunks::drain_thread_magazine_warm();
    cool_span_pool_shard(thread_span_shard());
}

/// Packed trim/cool generation counter: high 32 bits count hard trims ([`ask_spare_trim`]) and
/// low 32 bits count non-unmapping cools ([`ask_spare_cool`]). Isolated on its own 128-byte cache
/// line so worker idle polls in [`settle_spare`] never false-share with span-pool counters.
static SPARE_TRIMS: Padded<AtomicU64> = Padded(AtomicU64::new(0));

thread_local! {
    /// The last packed trim/cool generation this thread answered ([`settle_spare`]). `const`,
    /// with no destructor.
    static SPARE_TRIMMED: Cell<u64> = const { Cell::new(0) };
}

/// Asks every thread to give its warm frame memory ([`WARM`] at most, a thread) back to the
/// kernel: each does as it next goes idle ([`settle_spare`]). What a daemon with nothing to do
/// asks, since the shelves are charged to no task and an idle daemon's next task can wait for
/// the page faults. It wakes nobody and waits for nobody.
pub fn ask_spare_trim() {
    SPARE_TRIMS.0.fetch_add(1u64 << 32, Ordering::Release);
}

/// Asks every thread to shed resident pages of its warm frame memory between phases without
/// unmapping span reservations ([`cool_spare`] + [`cool_span_pool_shard`]).
pub fn ask_spare_cool() {
    // Wrapping increment of the low 32-bit cool counter without carrying into the high 32 bits.
    // The closure always returns Some, so fetch_update retries contention until it succeeds.
    let updated = SPARE_TRIMS.0.fetch_update(Ordering::Release, Ordering::Relaxed, |cur| {
        let hi = cur & !0xFFFF_FFFFu64;
        let lo = (cur & 0xFFFF_FFFFu64).wrapping_add(1) & 0xFFFF_FFFFu64;
        Some(hi | lo)
    });
    debug_assert!(updated.is_ok(), "the cool counter update always requests a write");
}

/// Gives the calling thread's warm frame memory back if [`ask_spare_trim`] or [`ask_spare_cool`]
/// was called since it last did; one load and a thread-local compare otherwise. Cools/trims ONLY
/// this worker's own span shard (`thread_span_shard()`) instead of scanning all 128 shards
/// (`16,384` locks -> `1` uncontended lock per worker). Whether it trimmed or cooled.
pub fn settle_spare() -> bool {
    let asked = SPARE_TRIMS.0.load(Ordering::Acquire);
    let prev = match SPARE_TRIMMED.try_with(|done| done.replace(asked)) {
        Ok(prev) => prev,
        Err(_) => return false,
    };
    if prev == asked {
        return false;
    }
    let home = thread_span_shard();
    if (prev >> 32) != (asked >> 32) {
        trim_spare(0);
        chunks::drain_thread_magazine_cold();
        trim_span_pool_shard(home);
    } else {
        cool_spare();
        chunks::drain_thread_magazine_warm();
        cool_span_pool_shard(home);
    }
    true
}

/// The items of `items` in a vector in `frame`, its room the iterator's lower bound to start:
/// `bumpalo`'s `Vec::from_iter_in`.
#[inline]
pub fn collect<'f, T: 'f>(
    frame: &'f Frame,
    items: impl IntoIterator<Item = T> + 'f,
) -> impl core::ops::Deref<Target = blaze_own::cap::Vec<T>> + 'f {
    crate::arena::collect_in(frame.arena(), items)
}

/// A copy of `path` in `frame`, to push onto or pop (unix only, [`crate::text`]).
#[cfg(unix)]
#[inline]
pub fn path<'f>(
    frame: &'f Frame,
    path: impl AsRef<std::path::Path>,
) -> crate::text::PathBuf<&'f Frame> {
    crate::text::PathBuf::from_path_in(path, frame)
}

/// A copy of `text` in `frame`, to grow (unix only, [`crate::text`]).
#[cfg(unix)]
#[inline]
pub fn os_string<'f>(
    frame: &'f Frame,
    text: impl AsRef<std::ffi::OsStr>,
) -> crate::text::OsString<&'f Frame> {
    crate::text::OsString::from_os_str_in(text, frame)
}

// Base and offset, two full counters and the frame id (including alignment padding).
const _: () = assert!(mem::size_of::<Marker>() <= 2 * mem::size_of::<usize>() + 3 * mem::size_of::<u64>());

#[cfg(test)]
mod tests {
    use std::panic;

    use super::{
        Abandoned, CHUNK, Describe, FRAME_RESERVE, Frame, HEADER, LOWEST, Layout, Ordering,
        SPAN_POOL, SPAN_POOL_NONEMPTY, SPAN_POOL_SHARDS, SPAN_WARM, STACK, ShelfSize, Tag,
        UNSEALED, check_outer_address, cool_span_pool, header, in_task, pooled_span_bytes,
        ptr, put_current, tag, take_current, task, trim_span_pool,
    };
    use crate::{ok, some};

    #[test]
    #[should_panic(expected = "a marker of another frame")]
    fn marker_rejects_reused_address_after_low_id_wrap() {
        let earlier = Frame::empty(FRAME_RESERVE, Tag::Other, 7, false);
        let stale = earlier.mark();
        let mut later = Frame::empty(FRAME_RESERVE, Tag::Other, (1u64 << 32) + 7, false);
        // Model a recycled stack address and the same sequence in a new frame.
        later.origin.set(stale.base);
        let current = later.mark();
        assert_eq!(current.base, stale.base);
        assert_eq!(current.seq, stale.seq);
        later.reset_to(stale);
    }

    /// What `task` panics with when this thread's stack names `stale` as the enclosing frame.
    fn started_inside(stale: &Frame) -> String {
        let before = STACK.with(|stack| stack.current.replace(stale));
        let got = panic::catch_unwind(|| task(Tag::Other, |_| ()));
        STACK.with(|stack| stack.current.set(before));
        let payload = got.expect_err("a task inside a frame that is not live panics");
        some(payload.downcast_ref::<String>().cloned())
    }

    #[test]
    fn a_task_inside_an_unsealed_frame_panics_naming_the_frame_its_owner_and_the_task() {
        // Simulate the dropped seal without installing a dangling pointer in TLS.
        let frame = Frame::empty(FRAME_RESERVE, Tag::Other, 7, true);
        frame.seal.set(UNSEALED);
        let stale = &frame;
        let text = started_inside(stale);
        assert!(text.contains(&format!("inside the frame at {stale:p}")), "{text}");
        assert!(text.contains("it is dropped: its seal is 0xdeadf4a3deadf4a3"), "{text}");
        assert!(text.contains("its owner, task 7,"), "{text}");
        assert!(text.contains("blaze-mem: task "), "{text}");
        assert!(text.contains("Task 7 was opened at ") && text.contains("frame.rs:"), "{text}");
        assert!(text.contains("and ended by no task's end."), "{text}");
    }

    #[test]
    fn a_task_inside_a_frame_with_a_corrupt_seal_panics_naming_it() {
        let frame = Frame::empty(FRAME_RESERVE, Tag::Other, 7, true);
        frame.seal.set(0);
        let text = started_inside(&frame);
        assert!(text.contains("it is not a frame, or overwritten: its seal is 0x0"), "{text}");
    }

    #[test]
    fn a_task_inside_a_small_number_taken_for_a_frame_panics_before_reading_it() {
        // Never put invalid pointers in TLS, even briefly. Panic hooks can call running_tag.
        let rejected = |at: *const Frame| {
            let addr = at.addr();
            let payload = panic::catch_unwind(|| check_outer_address(ptr::without_provenance(addr), 7))
                .expect_err("invalid frame address");
            some(payload.downcast_ref::<String>().cloned())
        };
        for at in [0x8usize, 0x40, LOWEST - 1] {
            let text = rejected(ptr::without_provenance(at));
            assert!(text.contains("is below the lowest address mapped"), "{text}");
        }
        let junk = [0u64; 64];
        let skewed = junk.as_ptr().cast::<u8>().wrapping_add(1).cast::<Frame>();
        assert!(rejected(skewed).contains("is not aligned as a frame is"));
    }

    #[test]
    fn a_dropped_frame_seal_carried_across_a_switch_fails_at_the_switch() {
        task(Tag::Other, |frame| {
            let taken = some(take_current());
            // Simulate the seal written by Drop while keeping the frame alive.
            let seal = frame.seal.replace(UNSEALED);
            // SAFETY: this task just took its own live frame and resumes here only once.
            let got = panic::catch_unwind(|| unsafe { put_current(taken) });
            frame.seal.set(seal);
            let payload = got.expect_err("a dropped frame seal must be rejected");
            let text = some(payload.downcast_ref::<String>().cloned());
            assert!(
                text.contains(&format!("a job switched in carrying the frame at {frame:p}")),
                "{text}"
            );
            assert!(text.contains("it is dropped; the frame's address is "), "{text}");
            assert!(!in_task(), "the refused frame is not made current");
        });
    }

    #[test]
    fn a_live_frame_carried_across_a_switch_is_current_again() {
        task(Tag::Other, |frame| {
            let at: *const Frame = frame;
            let taken = some(take_current());
            assert!(!in_task());
            // SAFETY: this task just took its own live frame and resumes here only once.
            unsafe { put_current(taken) };
            assert_eq!(STACK.with(|stack| stack.current.get()), at);
        });
    }

    #[test]
    fn a_task_inside_a_live_task_starts_in_its_frame() {
        let inner = task(Tag::Other, |outer| {
            let at: *const Frame = outer;
            task(Tag::Other, |_| STACK.with(|stack| stack.current.get()) != at)
        });
        assert!(inner, "the inner task's frame is current inside it");
    }

    #[test]
    fn an_exhaustion_is_taken_once_and_reset_clears_it() {
        let mut frame = ok(Frame::with_reserve(64, Tag::Other));
        let fitting = ok(Layout::from_size_align(32, 1));
        let too_large = ok(Layout::from_size_align(40, 1));
        assert!(frame.try_alloc_layout(fitting).is_ok());
        assert_eq!(frame.take_refusal(), None, "a fitting allocation leaves no exhaustion");

        let used = frame.used();
        assert!(frame.try_alloc_layout(too_large).is_err(), "the frame refuses past its reserve");
        assert_eq!(frame.used(), used, "a refused allocation does not advance the frame");
        let seen = some(Describe::refusal(&frame));
        let full = some(frame.take_refusal());
        assert_eq!(seen, full, "reading the account does not take it");
        assert_eq!((full.used, full.wanted, full.bound), (used, 40, 64), "its use, what it wanted, its bound");
        assert_eq!((full.who.name, full.who.parent), (Tag::Other.name(), None), "a root named by its tag");
        assert_eq!(frame.take_refusal(), None, "taking exhaustion clears it");

        assert!(frame.try_alloc_layout(too_large).is_err(), "a second allocation is refused");
        frame.reset();
        assert_eq!(frame.take_refusal(), None, "reset clears an unconsumed exhaustion");
        assert!(frame.try_alloc_layout(fitting).is_ok());
        assert_eq!(frame.take_refusal(), None, "a fitting allocation after reset leaves none");
    }

    #[test]
    fn sharded_span_pool_handles_concurrent_non_task_frames_within_budget() {
        trim_span_pool();
        let handles: Vec<_> = (0..16)
            .map(|tid| {
                std::thread::spawn(move || {
                    for round in 0..4u8 {
                        let frame = ok(Frame::with_reserve(16 << 20, Tag::Other));
                        let slice = frame.alloc_slice_fill_with(3 << 20, |i| {
                            u8::try_from((i.wrapping_add(tid).wrapping_add(usize::from(round))) & 0xff).unwrap_or(0)
                        });
                        assert_eq!(slice.len(), 3 << 20);
                    }
                })
            })
            .collect();
        for h in handles {
            ok(h.join());
        }
        let pooled = pooled_span_bytes();
        assert!(pooled > 0, "concurrent non-task frames populate sharded span pool");
        assert!(
            pooled <= SPAN_POOL * SPAN_WARM,
            "sharded span pool committed {pooled} bytes, past budget {}",
            SPAN_POOL * SPAN_WARM
        );
        cool_span_pool();
        let cooled = pooled_span_bytes();
        assert!(cooled > 0 && cooled < pooled, "cool_span_pool reduced {pooled} -> {cooled}");
        trim_span_pool();
        assert_eq!(pooled_span_bytes(), 0, "trim_span_pool emptied all shards");
        assert!(
            SPAN_POOL_NONEMPTY.iter().all(|w| w.0.load(Ordering::Acquire) == 0),
            "trim_span_pool cleared all non-empty bitmap bits"
        );
    }

    #[test]
    fn shelf_size_128_cores_keeps_at_least_two_warm_chunks_and_spans() {
        assert_eq!(SPAN_POOL_SHARDS, 128);
        let wide = ShelfSize::for_threads(128);
        assert!(wide.chunks >= 2 && wide.spans >= 2, "128 cores got {wide:?}");
        assert_eq!(wide, ShelfSize { chunks: 2, spans: 2 });
        let huge = ShelfSize::for_threads(256);
        assert!(huge.chunks >= 2 && huge.spans >= 2, "256 cores got {huge:?}");
    }

    #[test]
    fn span_change_reconciles_after_reentry_and_unwind() {
        let mut frame = ok(Frame::new(Tag::Other));
        let _ = frame.alloc_uninit_slice::<u8>(3 << 20);
        frame.reset();
        let span = frame.current.get();
        let unwound = panic::catch_unwind(panic::AssertUnwindSafe(|| {
            frame.change_span(span, |region| {
                ok(region.discard_after(HEADER));
                frame.alloc(1u8);
                panic!("meter unwound after reentering the frame");
            });
        }));
        assert!(unwound.is_err());
        assert_ne!(frame.current.get(), span);
        let remaining = some(header(span).span.as_deref()).committed();
        assert_eq!(frame.committed(), remaining + CHUNK);
        assert_eq!(frame.end.get(), frame.bound_end());
        frame.reset();
        frame.trim(0);
        assert_eq!(frame.committed(), 0);
    }

    #[test]
    fn reset_guard_and_with_reset_trim_and_survive_unwind() {
        let Ok(mut frame) = Frame::with_reserve(16 << 20, Tag::Other) else {
            panic!("failed to reserve test frame");
        };

        // Keeping one warm chunk avoids trimming when committed <= keep_committed.
        let sum = frame.with_reset(CHUNK, |f| {
            let vals = f.alloc_slice_copy(&[10u64, 20, 30]);
            assert!(f.used() > 0);
            vals.iter().sum::<u64>()
        });
        assert_eq!(sum, 60);
        assert_eq!(frame.used(), 0);
        assert_eq!(frame.committed(), CHUNK);

        // Bursting past keep_committed trims back down on drop of ResetGuard.
        {
            let guard = frame.reset_guard(CHUNK);
            assert_eq!(guard.keep_committed(), CHUNK);
            let big = guard.alloc_slice_fill_with(3 << 20, |i| u8::try_from(i & 0xff).unwrap_or(0));
            assert_eq!(big.len(), 3 << 20);
            assert!(guard.committed() > CHUNK);
        }
        assert_eq!(frame.used(), 0);
        assert!(
            frame.committed() <= CHUNK,
            "expected committed <= {CHUNK}, got {}",
            frame.committed()
        );

        // Unwinding inside `with_reset` still resets and trims down to 0.
        let unwound = panic::catch_unwind(panic::AssertUnwindSafe(|| {
            frame.with_reset(0, |f| {
                let _ = f.alloc_slice_fill_with(3 << 20, |_| 0x5au8);
                assert!(f.used() > 0);
                panic!("simulated failure inside with_reset");
            });
        }));
        assert!(unwound.is_err());
        assert_eq!(frame.used(), 0);
        assert_eq!(frame.committed(), 0);
    }

    /// A frame, a shared bump and an arena's local each give a working arena (`frame.arena()`,
    /// `shared.arena()`, `local.as_arena()`): an arena container grows in it, the bytes come
    /// from that allocator, and its handle says who it is.
    #[test]
    fn a_frame_shared_bump_and_local_give_working_arenas() {
        use blaze_own::{DropWith, cap};

        let frame = ok(Frame::new(Tag::Other));
        let arena = frame.arena();
        with alloc = arena.alloc() {
            let mut v = cap::Vec::<u64>::new();
            let pushed = v.try_extend_from_iter(0..64);
            let ordered = v.iter().copied().eq(0..64);
            v.drop_with(arena);
            ok(pushed);
            assert!(ordered, "what was pushed, in order");
            assert!(frame.used() >= 64 * 8, "the arena allocates from the frame");
        };
        let text = arena.put_str("in the frame");
        assert_eq!(&*text, "in the frame");
        let who = some(Describe::who(&arena.alloc()));
        assert_eq!(who.name, Frame::who(&frame).name);
        assert_eq!(who.at, Frame::who(&frame).at, "where it was made");

        let shared = ok(crate::SharedBump::new(1 << 20, Tag::Other));
        let shared_arena = shared.arena();
        with alloc = shared_arena.alloc() {
            let mut s = cap::String::new();
            let appended = s.try_push_str("shared");
            let matches = s.as_str() == "shared";
            s.drop_with(shared_arena);
            ok(appended);
            assert!(matches);
        };
        assert!(Describe::who(&shared_arena.alloc()).is_some(), "and says who it is");

        let pool = crate::Arena::new(Tag::Other);
        let local = pool.local();
        let placed = local.as_arena().put_slice(&[1u32, 2, 3]);
        assert_eq!(&placed[..], &[1u32, 2, 3][..]);
    }

    #[test]
    fn make_room_splices_reused_span_ahead_and_preserves_tail_and_rollback() {
        let mut frame = ok(Frame::with_reserve(256 << 20, Tag::Other));
        // Cycle 1: 3 chunks followed by 1 span (4 blocks total).
        for _ in 0..3 {
            let s = frame.alloc_slice_fill_with(1 << 20, |_| 0x11u8);
            assert_eq!(s.len(), 1 << 20);
        }
        let s1 = frame.alloc_slice_fill_with(3 << 20, |_| 0x22u8);
        assert_eq!(s1.len(), 3 << 20);
        assert_eq!(frame.total_spans.get(), 1);
        assert_eq!(frame.spans_ahead.get(), 0);

        // Reset: cursor rewinds to chunk 0; the 1 span sits strictly ahead of current.
        frame.reset();
        assert_eq!(frame.spans_ahead.get(), 1);

        // Cycle 2: take a small alloc in chunk 0, then request a 3 MiB span; the span must be
        // reused and spliced right after chunk 0 (before chunks 1 and 2) so rollback never sees
        // stale skipped chunks.
        let marker = frame.mark();
        let head = frame.alloc_slice_copy(&[1u64, 2, 3, 4]);
        assert_eq!(head, &[1, 2, 3, 4]);
        let after_head = frame.mark();
        let big = frame.alloc_slice_fill_with(3 << 20, |i| i.to_le_bytes()[0]);
        assert_eq!(big[(3 << 20) - 1], u8::MAX);
        assert_eq!(frame.total_spans.get(), 1, "reused existing span without allocating another");
        assert_eq!(frame.spans_ahead.get(), 0);

        // Roll back past the span to `after_head`: span returns to `spans_ahead`.
        frame.reset_to(after_head);
        assert_eq!(frame.spans_ahead.get(), 1);
        frame.reset_to(marker);
        assert_eq!(frame.used(), 0);

        // Trim down to 1 chunk from `tail` in O(released): releases the 2 trailing chunks and span.
        frame.trim(CHUNK);
        assert_eq!(frame.total_spans.get(), 0);
        assert_eq!(frame.spans_ahead.get(), 0);
        assert_eq!(frame.committed(), CHUNK);
        assert_eq!(frame.first.get(), frame.tail.get());
    }

    #[test]
    fn abandoned_telemetry_flows_to_tag_counters_and_flags_high_waste() {
        let before = tag::snapshot().get(Tag::Fuzz);
        let mut frame = ok(Frame::with_reserve(64 << 20, Tag::Fuzz));
        use blaze_own::{DropWith, cap};

        let arena = frame.arena();
        with alloc = arena.alloc() {
            let mut a = cap::Vec::<u64>::new();
            let mut b = cap::Vec::<u64>::new();
            for i in 0..40_000u64 {
                let pushed = match a.try_push(i) {
                    Ok(()) => b.try_push(!i),
                    Err(refused) => Err(refused),
                };
                if let Err(refused) = pushed {
                    b.drop_with(arena);
                    a.drop_with(arena);
                    panic!("interleaved growth failed: {:?}", refused.why);
                }
            }
            b.drop_with(arena);
            a.drop_with(arena);
        };
        let abandoned = frame.abandoned();
        assert!(abandoned.bytes >= Abandoned::HIGH_WASTE_MIN_BYTES, "{abandoned}");
        assert!(frame.waste_bps() >= Abandoned::HIGH_WASTE_BPS, "bps={}", frame.waste_bps());
        assert!(frame.has_high_waste());
        frame.reset();
        let after = tag::snapshot().get(Tag::Fuzz);
        assert!(after.grow_abandons - before.grow_abandons >= abandoned.growths);
        assert!(after.grow_abandoned - before.grow_abandoned >= abandoned.bytes);
    }
}
