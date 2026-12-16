//! The root heap: the one allocator a program's entry, or a test, MAKES at its top from the
//! operating system's pages and hands down (decision D102, rule 75 "nothing ambient";
//! docs/plan/design/end-state.md D173: the world's region, one blaze_mem region made by rt at
//! entry from the page source). Every [`Alloc`] and [`SharedAlloc`] it gives is borrowed from it
//! ([`Root::alloc`], [`Root::shared`]), so nothing allocates without having been handed one, and
//! nothing it made outlives it: dropping the root gives every page back to the kernel.
//!
//! It lives here, not in blaze-own: blaze-own is `core` alone and has no page source; the root's
//! pages are one [`Region`], counted to the tag its maker names like every other region's.
//!
//! # How it allocates
//!
//! Two half-reservations of [`RootOpts::reserve`] bytes, committed on demand (the regions'
//! geometric commits) and presented as one deterministic logical offset space (`[0, reserved/2)` for
//! small/medium blocks `<= 16 KiB`, `[reserved/2, reserved)` for large page-aligned extents
//! `> 16 KiB` or `align > 16 KiB`):
//!
//! - **Small/medium (`<= 16 KiB`, classes `0..36`):** size classes from 16 to 128 bytes by 16,
//!   then four classes to each doubling up to 16 KiB. Classes `<= 4 KiB` (`0..28`) are cached in
//!   128 cache-line-isolated per-shard magazines (eliminating global free-list lock and `carved`
//!   CAS contention across 18–128 cores). Any alignment gap skipped during a carve is decomposed
//!   into naturally aligned power-of-two blocks and pushed onto their free lists (zero alignment
//!   holes).
//! - **Large (`> 16 KiB` or `align > 16 KiB`, page-aligned):** coalescing, splitting, purgeable
//!   extent allocator backed by an out-of-band extent table (an AVL tree by offset plus 56
//!   segregated warm/cold size bins with `u64` non-empty bitmasks). Allocations split larger free
//!   extents on demand (preferring warm over purged); `deallocate` coalesces adjacent same-state
//!   extents and uncarves trailing warm extents; `grow` extends in place into trailing free
//!   extents or the reservation tail (killing `Vec` doubling orphan chains); `shrink` releases
//!   trailing pages in place. When freed warm large bytes pass the warm budget (`64 MiB`), excess
//!   warm extents (`>= 256 KiB`) are detached and purged in sorted batches via
//!   [`Region::purge_batch`] outside the spinlock and tracked via [`crate::tag::purged_add`] /
//!   [`crate::tag::purged_sub`].
//!
//! A free list or heap lock is a word taken by compare-and-swap; what it guards is bounded
//! pointer/tree work, never a kernel syscall, so a waiter spins, then yields, and a lock held
//! through [`YIELDS`] yields stops the process naming what stuck (rule 18). The lock is the
//! root's own word: no `std` lock, whose macOS form boxes its mutex in the global heap.
//!
//! # Determinism
//!
//! Offsets within the root ([`Root::offset_of`]) are a function of the sequence of calls on one
//! thread: free lists and size bins are deterministic, the AVL tree is keyed by offset, and both
//! reservations' bases are aligned to at least [`MAX_ALIGN`], so alignment does not depend on
//! where the kernel put them. Threads that allocate at once get offsets in the order they won the
//! end or a lock: a value keyed by an address must not be (rule 25).
//!
//! # Counting
//!
//! [`Root::used`]: blocks and bytes live (the layouts' sizes), takes in all, bytes carved and
//! committed. In a debug build (every test) a root dropped with a block still live panics naming
//! the count: a leak is a test's failure.

use core::alloc::{AllocError, Allocator, Layout};
use core::{
    cell::UnsafeCell,
    fmt, hint,
    ops::Range,
    ptr::{self, NonNull},
    sync::atomic::{AtomicBool, AtomicI32, AtomicIsize, AtomicU8, AtomicUsize, Ordering},
};
use blaze_own::alloc_ref::{Describe, Full, Who};
use blaze_own::{
    Alloc, Headed, Header, SharedAlloc,
    blaze_int::{Int, idx},
};

use crate::{MemError, OsError, Region, Tag};

/// The smallest block, and the unit of the small classes.
pub const GRAIN: usize = 16;

/// The small classes: [`GRAIN`] to [`SMALL_MAX`] by [`GRAIN`].
const SMALL_CLASSES: usize = SMALL_MAX / GRAIN;
const SMALL_MAX: usize = 128;
const SMALL_SHIFT: u32 = SMALL_MAX.trailing_zeros();

/// Classes to each doubling above [`SMALL_MAX`].
const STEPS: usize = 4;

/// The doubling of the largest class's base: its size is twice this power of two (128 TiB on a
/// 64-bit target, 1 GiB on a 32-bit one).
const TOP_SHIFT: u32 = if usize::BITS >= 64 { 46 } else { 29 };

/// How many size classes a root has.
pub const CLASSES: usize = SMALL_CLASSES + STEPS * (TOP_SHIFT - SMALL_SHIFT + 1) as usize;

/// The largest block a root gives.
pub const LARGEST: usize = class_size(CLASSES - 1);

/// The largest alignment a root gives: a block asking for more is refused. A reservation's base
/// is aligned to at least this on every system (a region's granule is 64 KiB).
pub const MAX_ALIGN: usize = 64 << 10;

/// A list's lock is spun on this many times before each yield.
const SPINS: u32 = 64;

/// The yields a lock may be waited through before the wait is a bug (rule 18): at a microsecond
/// or more each, seconds, against a section of four memory operations.
pub const YIELDS: u32 = 1 << 22;

const _: () = assert!(SMALL_MAX.is_power_of_two() && SMALL_MAX % GRAIN == 0);
const _: () = assert!(GRAIN >= size_of::<usize>() && GRAIN.is_power_of_two());
const _: () = assert!(class_size(SMALL_CLASSES) == SMALL_MAX + SMALL_MAX / STEPS);
const _: () = assert!(LARGEST == 2 << TOP_SHIFT);

/// The size of class `index`.
pub const fn class_size(index: usize) -> usize {
    if index < SMALL_CLASSES {
        return GRAIN * (index + 1);
    }
    let doubling = (index - SMALL_CLASSES) / STEPS;
    let step = (index - SMALL_CLASSES) % STEPS + 1;
    let base = SMALL_MAX << doubling;
    base + step * (base / STEPS)
}

/// The alignment every block of class `index` has: the largest power of two dividing its size,
/// at most [`MAX_ALIGN`].
pub const fn class_align(index: usize) -> usize {
    let size = class_size(index);
    let align = size & size.wrapping_neg();
    if align > MAX_ALIGN { MAX_ALIGN } else { align }
}

/// The smallest class of at least `size` bytes; `None` past [`LARGEST`]. A size of 0 is the
/// smallest class's.
pub const fn class_of(size: usize) -> Option<usize> {
    if size <= SMALL_MAX {
        return Some(if size == 0 { 0 } else { (size - 1) / GRAIN });
    }
    if size > LARGEST {
        return None;
    }
    // `base < size <= 2 * base`, `base` a power of two at least `SMALL_MAX`.
    let shift = usize::BITS - 1 - (size - 1).leading_zeros();
    let base = 1usize << shift;
    let step = (size - base).div_ceil(base / STEPS);
    Some(SMALL_CLASSES + STEPS * (shift - SMALL_SHIFT) as usize + (step - 1))
}

/// Why a root refused a take (kept as [`Root::refused_why`] says).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refused {
    /// The reservation has no room for `wanted` more bytes.
    Exhausted { wanted: usize },
    /// The kernel refused to commit the pages up to `bytes` (`errno` 0 when it gave none).
    Commit { bytes: usize, errno: i32 },
    /// A block of `wanted` bytes is past [`LARGEST`].
    TooLarge { wanted: usize },
    /// An alignment past [`MAX_ALIGN`].
    Align { wanted: usize },
}

impl Refused {
    const NONE: u8 = 0;
    const EXHAUSTED: u8 = 1;
    const COMMIT: u8 = 2;
    const TOO_LARGE: u8 = 3;
    const ALIGN: u8 = 4;

    fn of_mem(error: &MemError, wanted: usize) -> Refused {
        match error {
            MemError::Exhausted { .. } => Refused::Exhausted { wanted },
            MemError::TooLarge { .. } => Refused::TooLarge { wanted },
            MemError::Commit { bytes, os, .. } => Refused::Commit { bytes: *bytes, errno: os.code() },
            MemError::Reserve { os, .. } | MemError::Evict { os, .. } => {
                Refused::Commit { bytes: wanted, errno: os.code() }
            }
        }
    }

    /// The error it is, for a root reserving `reserved` bytes for `tag`.
    fn error(self, tag: Tag, reserved: usize) -> MemError {
        match self {
            Refused::Exhausted { wanted } => MemError::Exhausted { tag, reserved, wanted },
            Refused::Commit { bytes, errno } => MemError::Commit { tag, bytes, os: OsError::Kept { code: errno } },
            Refused::TooLarge { wanted } => MemError::TooLarge { tag, what: "a block of a root (its largest class)", wanted },
            Refused::Align { wanted } => MemError::TooLarge { tag, what: "a block's alignment in a root (at most 64 KiB)", wanted },
        }
    }
}

/// Small/medium ceiling: classes `0..SMALL_MEDIUM_CLASSES` (`16 B ..= 16 KiB`) live in the lower
/// half reservation; everything strictly larger (or needing alignment `> 16 KiB`) goes to the
/// coalescing, splitting, purgeable large-extent allocator in the upper half.
const SMALL_MEDIUM_MAX: usize = 16 << 10;
const SMALL_MEDIUM_CLASSES: usize = 36;

/// Where a layout is served: small/medium segregated class (`<= 16 KiB`) or large page-aligned
/// extent (`> 16 KiB` or `align > 16 KiB`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LayoutRoute {
    Small(usize),
    Large { size: usize, align: usize },
}

/// The class a block of `layout` is in.
fn class_for(layout: Layout) -> Result<usize, Refused> {
    if layout.align() > MAX_ALIGN {
        return Err(Refused::Align { wanted: layout.align() });
    }
    let mut class = class_of(layout.size()).ok_or(Refused::TooLarge { wanted: layout.size() })?;
    // Bounded: at most `CLASSES` steps; a class whose size is a multiple of the alignment comes
    // within a doubling of the size, and `MAX_ALIGN` divides every class from 64 KiB on.
    while class_align(class) < layout.align() {
        class += 1;
        if class == CLASSES {
            return Err(Refused::TooLarge { wanted: layout.size() });
        }
    }
    Ok(class)
}

/// Routes `layout` to either a small/medium size class (`<= 16 KiB`) or a page-aligned large
/// extent (`> 16 KiB` or `align > 16 KiB`).
#[inline]
fn route_layout(layout: Layout) -> Result<LayoutRoute, Refused> {
    if layout.align() > MAX_ALIGN {
        return Err(Refused::Align { wanted: layout.align() });
    }
    if layout.size() > LARGEST {
        return Err(Refused::TooLarge { wanted: layout.size() });
    }
    if layout.size() <= SMALL_MEDIUM_MAX && layout.align() <= SMALL_MEDIUM_MAX {
        let class = class_for(layout)?;
        debug_assert!(class < SMALL_MEDIUM_CLASSES);
        return Ok(LayoutRoute::Small(class));
    }
    let page = crate::page_size();
    let align = layout.align().max(page);
    debug_assert!(align <= MAX_ALIGN && align.is_power_of_two());
    let size = crate::align::checked_align_up(layout.size().max(1), page)
        .ok_or(Refused::TooLarge { wanted: layout.size() })?;
    Ok(LayoutRoute::Large { size, align })
}

/// What a root makes itself from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootOpts {
    /// The address space it reserves, rounded up to whole granules: its most, never moved or
    /// grown. Reserving commits nothing; pages are committed as blocks are carved.
    pub reserve: usize,
    /// The tag its pages count to (`tag::snapshot`, the profile's memory rows).
    pub tag: Tag,
    /// What a block still live when the root drops is: a choice its maker states (no default).
    pub live_at_drop: LiveAtDrop,
}

/// What a block still live at a root's drop is ([`RootOpts::live_at_drop`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveAtDrop {
    /// A leak: in a debug build the drop panics naming the count. For code that gives back
    /// every block it takes.
    Refused,
    /// The root's to free: code that keeps values for the root's whole life by design
    /// (`Vec::leak`, `Box::leak` into the handed allocator: how a value is made to live as long
    /// as its arena) leaves them, and the drop unmaps them with everything else. A test of such
    /// code that wants a bound reads [`Root::used`]. (The first three test files ported to a
    /// root, 2026-11-17, were of such code: the names resolution and a crate's environment.)
    Freed,
}

impl RootOpts {
    /// A test's root: 16 GiB of address space (nothing of it committed until used), counted to
    /// [`Tag::Other`], a block live at its drop a leak. Made at the test's top:
    /// `let root = Root::new(RootOpts::TEST)?;`.
    #[cfg(target_pointer_width = "64")]
    pub const TEST: RootOpts = RootOpts { reserve: 16 << 30, tag: Tag::Other, live_at_drop: LiveAtDrop::Refused };

    /// A test's root on a 32-bit target, where a reservation is memory taken whole: 256 MiB.
    #[cfg(not(target_pointer_width = "64"))]
    pub const TEST: RootOpts = RootOpts { reserve: 256 << 20, tag: Tag::Other, live_at_drop: LiveAtDrop::Refused };

    /// [`RootOpts::TEST`] for code that keeps values to its arena's end ([`LiveAtDrop::Freed`]).
    pub const TEST_ARENA: RootOpts = RootOpts { live_at_drop: LiveAtDrop::Freed, ..RootOpts::TEST };
}

/// What a root holds now ([`Root::used`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootUsed {
    /// Blocks given out and not given back.
    pub live_blocks: usize,
    /// Their bytes, as their layouts say (not rounded to their classes).
    pub live_bytes: usize,
    /// Takes in all, a growth or shrink that moved its block among them: "this call allocated
    /// nothing" is this unchanged across it.
    pub allocations: usize,
    /// Bytes of the reservation carved into blocks (live or free) and padding.
    pub carved: usize,
    /// Bytes committed.
    pub committed: usize,
    /// Bytes reserved.
    pub reserved: usize,
}

/// Cache-line padded wrapper (128 bytes for ARM64/x86-64 spatial prefetcher pairs, rule 86)
/// so hot atomics and spinlocks never false-share across cores on 128-core machines.
#[repr(align(128))]
struct Padded<T>(T);

/// Number of 128-byte cache-padded per-thread shards owned inside each [`Root`]: 1 shard per core
/// on 128-core Graviton 5 / EPYC hosts, eliminating global spinlock, `carved` CAS, and counter
/// contention with zero TLS destructor races or dangling pointers on `Root::drop`.
const SHARDS: usize = 128;

/// Small size classes (`16 B ..= 4 KiB`, classes `0..28`) cached in each shard's local magazine,
/// covering `Done.reads` `Vec`s and mid-sized allocations with zero global free-list contention.
const LOCAL_CLASSES: usize = 28;

/// Per-shard, per-class block count at which [`local_flush`] blocks are spliced back to the
/// shared class list in one lock acquisition. Scales down with block size so 128 shards never pin
/// excessive idle 2–4 KiB blocks.
const fn local_high_water(class: usize) -> u8 {
    let size = class_size(class);
    if size <= 256 {
        64
    } else if size <= 1024 {
        32
    } else {
        16
    }
}

/// Blocks moved from a full shard magazine to the shared class list in one O(1) splice.
const fn local_flush(class: usize) -> u8 {
    local_high_water(class) / 2
}

/// Blocks carved or refilled per batch in multi-threaded mode for small class `class` (~8 KiB
/// per batch, bounded to `4..=local_flush(class)` so a refill never triggers an immediate spill).
const fn batch_size(class: usize) -> usize {
    let size = class_size(class);
    let n = 8192 / size;
    let max = local_flush(class) as usize;
    if n < 4 {
        4
    } else if n > max {
        max
    } else {
        n
    }
}

#[inline]
fn thread_shard() -> usize {
    crate::frame::thread_span_shard() & (SHARDS - 1)
}

/// Identifies which spinlock timed out in [`stuck`].
#[derive(Clone, Copy)]
enum LockKind {
    Class(usize),
    Large,
}

/// Bounded spinlock shared by [`List`], [`Shard`], and [`LargeHeap`]: guards bounded in-memory
/// operations, never blocks, and stops naming what stuck past [`YIELDS`] yields (rules 12, 18, 30).
#[expect(
    clippy::disallowed_methods,
    reason = "the root heap is below blaze_graph and its spin-then-park helper; the section it guards is bounded in-memory pointer/tree work, and the spin is bounded by YIELDS, past which it stops naming the lock (rules 12 and 18)"
)]
fn acquire_spin(held: &AtomicBool, kind: LockKind, tag: Tag) -> SpinGuard<'_> {
    let mut yields = 0u32;
    loop {
        // Acquire: what the last holder wrote under this lock is seen here.
        if held.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_ok() {
            return SpinGuard { held };
        }
        let mut spins = 0u32;
        while held.load(Ordering::Relaxed) {
            if spins < SPINS {
                spins += 1;
                hint::spin_loop();
                continue;
            }
            yields += 1;
            if yields > YIELDS {
                stuck(kind, tag);
            }
            blaze_own::spin::Yield::yield_now(&crate::sync::OsYield);
        }
    }
}

/// A held spinlock guard, given back when dropped.
struct SpinGuard<'l> {
    held: &'l AtomicBool,
}

impl Drop for SpinGuard<'_> {
    fn drop(&mut self) {
        // Release: what this holder wrote is seen by the next.
        self.held.store(false, Ordering::Release);
    }
}

/// One class's shared free blocks, padded to its own 128-byte cache line so concurrent refill/flush
/// across adjacent size classes never false-share spinlocks or free-list heads.
#[repr(align(128))]
struct List {
    /// Its lock (see the module).
    held: AtomicBool,
    /// The offset of the top free block plus one; 0 when there is none. Written only with
    /// `held`; read without it only as a hint that the list is empty.
    top: AtomicUsize,
}

impl List {
    const EMPTY: List = List { held: AtomicBool::new(false), top: AtomicUsize::new(0) };

    fn lock(&self, class: usize, tag: Tag) -> SpinGuard<'_> {
        acquire_spin(&self.held, LockKind::Class(class), tag)
    }
}

/// One thread-slot shard owned inside [`Root`], aligned to 128 bytes (384 bytes on 64-bit = three
/// cache-line pairs) so each core on a 128-core machine allocates, frees, and accounts small
/// blocks (`16 B ..= 4 KiB`) on its own private cache lines with zero cross-core contention.
#[repr(align(128))]
struct Shard {
    /// Signed net block delta (`+1` on allocate, `-1` on deallocate); summed across shards for
    /// exact [`RootUsed::live_blocks`] and leak detection even across cross-thread frees.
    live_blocks: AtomicIsize,
    /// Signed net byte delta; summed across shards for exact [`RootUsed::live_bytes`].
    live_bytes: AtomicIsize,
    /// Cumulative allocations on this shard; summed across shards for [`RootUsed::allocations`].
    allocations: AtomicUsize,
    /// Uncontended per-shard spinlock protecting `counts` and `heads` (only contended if >128
    /// threads share a shard or another shard steals on exhaustion).
    held: AtomicBool,
    /// Cached block count per small class (`0..LOCAL_CLASSES`).
    counts: [AtomicU8; LOCAL_CLASSES],
    /// Intrusive LIFO free-list head (`offset + 1`, or `0` if empty) per small class.
    heads: [AtomicUsize; LOCAL_CLASSES],
}

impl Shard {
    const EMPTY: Shard = Shard {
        live_blocks: AtomicIsize::new(0),
        live_bytes: AtomicIsize::new(0),
        allocations: AtomicUsize::new(0),
        held: AtomicBool::new(false),
        counts: [const { AtomicU8::new(0) }; LOCAL_CLASSES],
        heads: [const { AtomicUsize::new(0) }; LOCAL_CLASSES],
    };

    fn lock(&self, class: usize, tag: Tag) -> SpinGuard<'_> {
        acquire_spin(&self.held, LockKind::Class(class), tag)
    }
}

#[cold]
#[inline(never)]
fn stuck(kind: LockKind, tag: Tag) -> ! {
    match kind {
        LockKind::Class(class) => panic!(
            "blaze_mem::Root ({tag}): the free list of its {}-byte class stayed locked through {YIELDS} yields; its \
             holder stopped inside a bounded critical section, which cannot block: a bug (rule 18)",
            class_size(class)
        ),
        LockKind::Large => panic!(
            "blaze_mem::Root ({tag}): the large-extent heap stayed locked through {YIELDS} yields; its holder stopped \
             inside a bounded critical section, which cannot block: a bug (rule 18)"
        ),
    }
}

/// Sentinel index for absent nodes in [`LargeState`]'s AVL tree and segregated size bins.
const NONE_NODE: u32 = u32::MAX;

/// Base shift (`4 KiB`) for large-extent size bins (2 sub-bins per power of two).
const BIN_BASE_SHIFT: u32 = 12;

/// Number of segregated size bins (`4 KiB` up to `1 TiB+`), fitting inside a `u64` bitmask.
const LARGE_BINS: usize = 56;

/// Minimum freed large extent size eligible for OS purging (`256 KiB`).
const LARGE_PURGE_MIN: usize = 256 << 10;

/// First bin whose every extent has length `>= LARGE_PURGE_MIN` (`bin 12 = [256 KiB, 384 KiB)`).
const PURGE_MIN_BIN: usize = 12;

/// Bitmask covering all size bins with `len >= LARGE_PURGE_MIN`.
const PURGE_BIN_MASK: u64 = ((1u64 << LARGE_BINS) - 1) & (!0u64 << PURGE_MIN_BIN);

/// Warm freed large extent bytes above which excess `>= 256 KiB` extents are purged back to the OS.
const LARGE_WARM_BUDGET: usize = 64 << 20;

/// Target warm freed large extent bytes after a purge sweep (hysteresis prevents thrashing).
const LARGE_WARM_TARGET: usize = 32 << 20;

/// Backoff increment when remaining warm extents are all `< LARGE_PURGE_MIN` or purge is refused.
const LARGE_WARM_STEP: usize = 16 << 20;

/// Maximum extents detached and purged in one [`Region::purge_batch`] call (stack-allocated).
const PURGE_BATCH_MAX: usize = 64;

/// Maximum purge batches per trigger (rule 18 bounded work: up to `1024` extents per sweep).
const MAX_PURGE_ROUNDS: usize = 16;

/// Address space reserved lazily for the out-of-band [`ExtentNode`] table (holds >1.6M free
/// extents on 64-bit; committed only in 64 KiB granules as needed).
#[cfg(target_pointer_width = "64")]
const META_RESERVE: usize = 64 << 20;
#[cfg(not(target_pointer_width = "64"))]
const META_RESERVE: usize = 1 << 20;

/// Slots added per metadata table growth (~40 KiB, well inside one 64 KiB commit granule).
const META_GROW_SLOTS: usize = 1024;

/// Maps a page-aligned extent length `len` to its segregated size bin in `0..LARGE_BINS`.
const fn large_bin_of(len: usize) -> usize {
    if len < (1usize << BIN_BASE_SHIFT) {
        return 0;
    }
    let msb = usize::BITS - 1 - len.leading_zeros();
    let group = (msb - BIN_BASE_SHIFT) as usize;
    let sub = (len >> (msb - 1)) & 1;
    let bin = group * 2 + sub;
    if bin >= LARGE_BINS { LARGE_BINS - 1 } else { bin }
}

/// Minimum extent length of any extent stored in `bin`.
const fn large_bin_min_size(bin: usize) -> usize {
    let shift = BIN_BASE_SHIFT as usize + (bin / 2);
    if shift >= usize::BITS as usize {
        return usize::MAX;
    }
    let base = 1usize << shift;
    if bin & 1 == 0 { base } else { base + (base / 2) }
}

/// Out-of-band descriptor for one free large extent `[start, start + len)` inside `large_region`.
/// Stored in [`LargeState::meta`] (never inside user pages, so purged pages are never touched).
#[repr(C)]
#[derive(Clone, Copy)]
struct ExtentNode {
    /// Byte offset inside `large_region` (page-aligned).
    start: usize,
    /// Byte length (multiple of host page size).
    len: usize,
    /// AVL tree parent/children indices (`NONE_NODE` if absent).
    parent: u32,
    left: u32,
    right: u32,
    /// Segregated size-bin doubly-linked list links (`bin_next` also serves as node-freelist link).
    bin_prev: u32,
    bin_next: u32,
    /// AVL subtree height (`1` for leaf, `0` when detached).
    height: u8,
    /// Bin index in `0..LARGE_BINS`.
    bin: u8,
    /// `0` = warm (resident), `1` = purged (pages returned via `purge_batch`, counted in `tag::purged`).
    purged: u8,
    /// `1` = active free extent in tree + bin, `0` = free descriptor slot or detached for purge.
    in_use: u8,
}

impl ExtentNode {
    const EMPTY: ExtentNode = ExtentNode {
        start: 0,
        len: 0,
        parent: NONE_NODE,
        left: NONE_NODE,
        right: NONE_NODE,
        bin_prev: NONE_NODE,
        bin_next: NONE_NODE,
        height: 0,
        bin: 0,
        purged: 0,
        in_use: 0,
    };
}

/// Mutable state of the large-extent allocator, serialized by [`LargeHeap::held`].
struct LargeState {
    /// High-water carved byte offset inside `large_region`.
    carved: usize,
    /// Root of the AVL tree keyed by `ExtentNode::start`.
    avl_root: u32,
    /// Total initialized `ExtentNode` slots in `meta`.
    node_cap: u32,
    /// Head of the free `ExtentNode` slot singly-linked list (`NONE_NODE` if empty).
    node_free_head: u32,
    /// Exact count of slots currently on `node_free_head` (invariant: `free_nodes >= live_blocks`).
    free_nodes: u32,
    /// Count of active free extents in the AVL tree and bins.
    free_extents: u32,
    /// Count of live large blocks currently handed out (excluding `Root::leak`).
    live_blocks: u32,
    /// Bitmask of non-empty warm size bins.
    warm_mask: u64,
    /// Bitmask of non-empty cold (purged) size bins.
    cold_mask: u64,
    /// Total bytes of warm free extents.
    warm_free_bytes: usize,
    /// Total bytes of purged (cold) free extents.
    cold_free_bytes: usize,
    /// Next `warm_free_bytes` threshold that triggers a purge sweep.
    next_purge_at: usize,
    /// Doubly-linked list heads per warm size bin.
    warm_heads: [u32; LARGE_BINS],
    /// Doubly-linked list heads per cold (purged) size bin.
    cold_heads: [u32; LARGE_BINS],
    /// Cached base pointer of [`LargeHeap::meta`] once reserved, avoiding bounds checks on every
    /// AVL/bin lookup while keeping `Region::reserve`/`ensure` syscalls outside `LargeHeap::held`.
    meta_base: Option<NonNull<ExtentNode>>,
}

impl LargeState {
    const fn empty() -> LargeState {
        LargeState {
            carved: 0,
            avl_root: NONE_NODE,
            node_cap: 0,
            node_free_head: NONE_NODE,
            free_nodes: 0,
            free_extents: 0,
            live_blocks: 0,
            warm_mask: 0,
            cold_mask: 0,
            warm_free_bytes: 0,
            cold_free_bytes: 0,
            next_purge_at: LARGE_WARM_BUDGET,
            warm_heads: [NONE_NODE; LARGE_BINS],
            cold_heads: [NONE_NODE; LARGE_BINS],
            meta_base: None,
        }
    }

    fn reset_fields(&mut self) {
        self.carved = 0;
        self.avl_root = NONE_NODE;
        self.node_cap = 0;
        self.node_free_head = NONE_NODE;
        self.free_nodes = 0;
        self.free_extents = 0;
        self.live_blocks = 0;
        self.warm_mask = 0;
        self.cold_mask = 0;
        self.warm_free_bytes = 0;
        self.cold_free_bytes = 0;
        self.next_purge_at = LARGE_WARM_BUDGET;
        self.warm_heads = [NONE_NODE; LARGE_BINS];
        self.cold_heads = [NONE_NODE; LARGE_BINS];
        self.meta_base = None;
    }

    #[inline]
    fn has_node_capacity(&self, extra: u32) -> bool {
        self.free_nodes >= self.live_blocks.saturating_add(extra)
    }

    #[inline]
    fn node_ptr(&self, idx: u32) -> *mut ExtentNode {
        debug_assert!(idx < self.node_cap);
        let base = self.meta_base.expect("meta region initialized before any extent node exists");
        // SAFETY: `idx < self.node_cap` was initialized in `Root::grow_large_nodes` within
        // `LargeHeap::meta`'s committed prefix.
        unsafe { base.as_ptr().add(idx as usize) }
    }

    #[inline]
    fn node(&self, idx: u32) -> ExtentNode {
        // SAFETY: `idx < self.node_cap` was initialized in `ensure_node_capacity`, lies inside
        // `meta.committed()`, and `&self` holds `LargeHeap::held` exclusively.
        unsafe { self.node_ptr(idx).read() }
    }

    #[inline]
    fn write_node(&mut self, idx: u32, val: ExtentNode) {
        // SAFETY: as in `node`, with `&mut self` guaranteeing exclusive access.
        unsafe { self.node_ptr(idx).write(val) }
    }

    #[inline]
    fn alloc_node(&mut self) -> u32 {
        let idx = self.node_free_head;
        assert!(idx != NONE_NODE && self.free_nodes > 0, "node capacity invariant violated");
        let next = self.node(idx).bin_next;
        self.node_free_head = next;
        self.free_nodes -= 1;
        idx
    }

    #[inline]
    fn free_node(&mut self, idx: u32) {
        let mut slot = ExtentNode::EMPTY;
        slot.bin_next = self.node_free_head;
        self.write_node(idx, slot);
        self.node_free_head = idx;
        self.free_nodes += 1;
    }

    #[inline]
    fn height_of(&self, idx: u32) -> u8 {
        if idx == NONE_NODE { 0 } else { self.node(idx).height }
    }

    #[inline]
    fn update_height(&mut self, idx: u32) {
        let mut n = self.node(idx);
        let hl = self.height_of(n.left);
        let hr = self.height_of(n.right);
        n.height = 1 + if hl >= hr { hl } else { hr };
        self.write_node(idx, n);
    }

    #[inline]
    fn balance_factor(&self, idx: u32) -> i32 {
        let n = self.node(idx);
        i32::from(self.height_of(n.left)) - i32::from(self.height_of(n.right))
    }

    #[inline]
    fn replace_child(&mut self, parent: u32, old: u32, new: u32) {
        if parent == NONE_NODE {
            self.avl_root = new;
        } else {
            let mut p = self.node(parent);
            if p.left == old {
                p.left = new;
            } else {
                debug_assert!(p.right == old);
                p.right = new;
            }
            self.write_node(parent, p);
        }
    }

    fn rotate_left(&mut self, x: u32) -> u32 {
        let mut xn = self.node(x);
        let y = xn.right;
        debug_assert!(y != NONE_NODE);
        let mut yn = self.node(y);
        let b = yn.left;
        let p = xn.parent;

        xn.right = b;
        xn.parent = y;
        yn.left = x;
        yn.parent = p;
        self.write_node(x, xn);
        self.write_node(y, yn);
        if b != NONE_NODE {
            let mut bn = self.node(b);
            bn.parent = x;
            self.write_node(b, bn);
        }
        self.replace_child(p, x, y);
        self.update_height(x);
        self.update_height(y);
        y
    }

    fn rotate_right(&mut self, y: u32) -> u32 {
        let mut yn = self.node(y);
        let x = yn.left;
        debug_assert!(x != NONE_NODE);
        let mut xn = self.node(x);
        let b = xn.right;
        let p = yn.parent;

        yn.left = b;
        yn.parent = x;
        xn.right = y;
        xn.parent = p;
        self.write_node(y, yn);
        self.write_node(x, xn);
        if b != NONE_NODE {
            let mut bn = self.node(b);
            bn.parent = y;
            self.write_node(b, bn);
        }
        self.replace_child(p, y, x);
        self.update_height(y);
        self.update_height(x);
        x
    }

    fn rebalance_up(&mut self, mut cur: u32) {
        while cur != NONE_NODE {
            self.update_height(cur);
            let bf = self.balance_factor(cur);
            if bf > 1 {
                let left = self.node(cur).left;
                if self.balance_factor(left) < 0 {
                    self.rotate_left(left);
                }
                cur = self.rotate_right(cur);
            } else if bf < -1 {
                let right = self.node(cur).right;
                if self.balance_factor(right) > 0 {
                    self.rotate_right(right);
                }
                cur = self.rotate_left(cur);
            }
            cur = self.node(cur).parent;
        }
    }

    fn avl_insert(&mut self, idx: u32) {
        let mut ins = self.node(idx);
        let start = ins.start;
        let len = ins.len;
        ins.parent = NONE_NODE;
        ins.left = NONE_NODE;
        ins.right = NONE_NODE;
        ins.height = 1;
        if self.avl_root == NONE_NODE {
            self.write_node(idx, ins);
            self.avl_root = idx;
            return;
        }
        let mut cur = self.avl_root;
        loop {
            let mut cn = self.node(cur);
            debug_assert!(start != cn.start, "duplicate large extent start {start}");
            if start < cn.start {
                debug_assert!(start + len <= cn.start, "overlapping large extents");
                if cn.left == NONE_NODE {
                    cn.left = idx;
                    ins.parent = cur;
                    self.write_node(cur, cn);
                    self.write_node(idx, ins);
                    break;
                }
                cur = cn.left;
            } else {
                debug_assert!(cn.start + cn.len <= start, "overlapping large extents");
                if cn.right == NONE_NODE {
                    cn.right = idx;
                    ins.parent = cur;
                    self.write_node(cur, cn);
                    self.write_node(idx, ins);
                    break;
                }
                cur = cn.right;
            }
        }
        self.rebalance_up(cur);
    }

    /// Removes `z` from the AVL tree by structural relinking (preserving every other node's index).
    fn avl_remove(&mut self, z: u32) {
        let zn = self.node(z);
        let rebal_start = if zn.left == NONE_NODE || zn.right == NONE_NODE {
            let child = if zn.left != NONE_NODE { zn.left } else { zn.right };
            let p = zn.parent;
            self.replace_child(p, z, child);
            if child != NONE_NODE {
                let mut cn = self.node(child);
                cn.parent = p;
                self.write_node(child, cn);
            }
            p
        } else {
            let mut y = zn.right;
            while self.node(y).left != NONE_NODE {
                y = self.node(y).left;
            }
            let mut yn = self.node(y);
            let y_parent = yn.parent;
            let y_right = yn.right;
            if y_parent == z {
                self.replace_child(zn.parent, z, y);
                yn.parent = zn.parent;
                yn.left = zn.left;
                self.write_node(y, yn);
                let mut zl = self.node(zn.left);
                zl.parent = y;
                self.write_node(zn.left, zl);
                y
            } else {
                let mut yp = self.node(y_parent);
                debug_assert!(yp.left == y);
                yp.left = y_right;
                self.write_node(y_parent, yp);
                if y_right != NONE_NODE {
                    let mut yr = self.node(y_right);
                    yr.parent = y_parent;
                    self.write_node(y_right, yr);
                }
                self.replace_child(zn.parent, z, y);
                yn.parent = zn.parent;
                yn.left = zn.left;
                yn.right = zn.right;
                self.write_node(y, yn);
                let mut zl = self.node(zn.left);
                zl.parent = y;
                self.write_node(zn.left, zl);
                let mut zr = self.node(zn.right);
                zr.parent = y;
                self.write_node(zn.right, zr);
                y_parent
            }
        };
        let mut cleared = self.node(z);
        cleared.parent = NONE_NODE;
        cleared.left = NONE_NODE;
        cleared.right = NONE_NODE;
        cleared.height = 0;
        self.write_node(z, cleared);
        self.rebalance_up(rebal_start);
    }

    fn avl_find_by_start(&self, addr: usize) -> Option<u32> {
        let mut cur = self.avl_root;
        while cur != NONE_NODE {
            let n = self.node(cur);
            if addr == n.start {
                return Some(cur);
            }
            if addr < n.start {
                cur = n.left;
            } else {
                cur = n.right;
            }
        }
        None
    }

    fn avl_find_by_end(&self, addr: usize) -> Option<u32> {
        let mut cur = self.avl_root;
        let mut pred = NONE_NODE;
        while cur != NONE_NODE {
            let n = self.node(cur);
            if n.start < addr {
                pred = cur;
                cur = n.right;
            } else {
                cur = n.left;
            }
        }
        if pred != NONE_NODE {
            let n = self.node(pred);
            if n.start + n.len == addr {
                return Some(pred);
            }
        }
        None
    }

    fn bin_insert(&mut self, idx: u32) {
        let mut n = self.node(idx);
        let bin = large_bin_of(n.len);
        n.bin = bin.narrow_or_stop::<u8>();
        let old_head = if n.purged == 0 {
            let h = self.warm_heads.get_mut(bin).map_or(NONE_NODE, |slot| core::mem::replace(slot, idx));
            self.warm_mask |= 1u64 << bin;
            self.warm_free_bytes += n.len;
            h
        } else {
            let h = self.cold_heads.get_mut(bin).map_or(NONE_NODE, |slot| core::mem::replace(slot, idx));
            self.cold_mask |= 1u64 << bin;
            self.cold_free_bytes += n.len;
            h
        };
        n.bin_prev = NONE_NODE;
        n.bin_next = old_head;
        self.write_node(idx, n);
        if old_head != NONE_NODE {
            let mut oh = self.node(old_head);
            oh.bin_prev = idx;
            self.write_node(old_head, oh);
        }
    }

    fn bin_remove(&mut self, idx: u32) {
        let mut n = self.node(idx);
        let bin = usize::from(n.bin);
        let prev = n.bin_prev;
        let next = n.bin_next;
        let purged = n.purged;
        let len = n.len;
        n.bin_prev = NONE_NODE;
        n.bin_next = NONE_NODE;
        self.write_node(idx, n);
        if prev != NONE_NODE {
            let mut p = self.node(prev);
            p.bin_next = next;
            self.write_node(prev, p);
        } else if purged == 0 {
            if let Some(slot) = self.warm_heads.get_mut(bin) {
                *slot = next;
            }
            if next == NONE_NODE {
                self.warm_mask &= !(1u64 << bin);
            }
        } else {
            if let Some(slot) = self.cold_heads.get_mut(bin) {
                *slot = next;
            }
            if next == NONE_NODE {
                self.cold_mask &= !(1u64 << bin);
            }
        }
        if next != NONE_NODE {
            let mut nx = self.node(next);
            nx.bin_prev = prev;
            self.write_node(next, nx);
        }
        if purged == 0 {
            self.warm_free_bytes -= len;
        } else {
            self.cold_free_bytes -= len;
        }
    }

    /// Inserts a fresh non-overlapping free extent `[start, start + len)` without coalescing.
    fn insert_extent(&mut self, start: usize, len: usize, purged: u8) {
        debug_assert!(len > 0);
        let idx = self.alloc_node();
        self.write_node(
            idx,
            ExtentNode {
                start,
                len,
                parent: NONE_NODE,
                left: NONE_NODE,
                right: NONE_NODE,
                bin_prev: NONE_NODE,
                bin_next: NONE_NODE,
                height: 1,
                bin: 0,
                purged,
                in_use: 1,
            },
        );
        self.avl_insert(idx);
        self.bin_insert(idx);
        self.free_extents += 1;
    }

    /// Detaches an active free extent from both the AVL tree and its size bin; the caller either
    /// returns `idx` via `free_node` or retains `idx` while purging or reusing outside the lock.
    fn detach_extent(&mut self, idx: u32) -> ExtentNode {
        let mut n = self.node(idx);
        debug_assert!(n.in_use == 1);
        self.avl_remove(idx);
        self.bin_remove(idx);
        n.in_use = 0;
        self.write_node(idx, n);
        self.free_extents -= 1;
        n
    }

    /// Inserts `[start, start + len)` with state `purged`, coalescing with any adjacent same-state
    /// neighbors and uncarving the reservation tail when a warm extent ends at `self.carved`.
    fn insert_coalesced(&mut self, mut start: usize, mut len: usize, purged: u8, carved_atomic: &AtomicUsize) {
        if let Some(left_idx) = self.avl_find_by_end(start) {
            let left = self.node(left_idx);
            if left.purged == purged {
                self.detach_extent(left_idx);
                self.free_node(left_idx);
                start = left.start;
                len += left.len;
            }
        }
        if let Some(right_idx) = self.avl_find_by_start(start + len) {
            let right = self.node(right_idx);
            if right.purged == purged {
                self.detach_extent(right_idx);
                self.free_node(right_idx);
                len += right.len;
            }
        }
        if purged == 0 && start + len == self.carved {
            self.carved = start;
            carved_atomic.store(start, Ordering::Release);
            return;
        }
        self.insert_extent(start, len, purged);
    }

    /// Reuse failed. Each piece can require its own slot if another thread carved past us.
    fn rollback_grow_in_place(
        &mut self,
        retained: &[u32],
        purged: (usize, usize),
        warm: Option<(usize, usize)>,
        carved_added: Option<(usize, usize)>,
        carved_atomic: &AtomicUsize,
    ) {
        debug_assert_eq!(retained.len(), 1 + usize::from(warm.is_some()) + usize::from(carved_added.is_some()));
        for &idx in retained {
            self.free_node(idx);
        }
        self.insert_coalesced(purged.0, purged.1, 1, carved_atomic);
        if let Some((start, len)) = warm {
            self.insert_coalesced(start, len, 0, carved_atomic);
        }
        if let Some((start, len)) = carved_added {
            self.insert_coalesced(start, len, 0, carved_atomic);
        }
    }

    /// Best-fit search across either warm (`purged == 0`) or cold (`purged == 1`) segregated bins.
    /// Bounded to at most 32 nodes per bin on the fast path; `full_scan` scans unboundedly before
    /// reporting `Exhausted`.
    fn find_best_fit(&self, size: usize, align: usize, purged: u8, full_scan: bool) -> Option<(u32, usize)> {
        let min_bin = large_bin_of(size);
        let (heads, mask) = if purged == 0 { (&self.warm_heads, self.warm_mask) } else { (&self.cold_heads, self.cold_mask) };
        let mut m = mask & (!0u64 << min_bin);
        let scan_limit = if full_scan { usize::MAX } else { 32 };
        while m != 0 {
            let b = idx(m.trailing_zeros());
            let Some(&head) = heads.get(b) else {
                m &= m - 1;
                continue;
            };
            let mut cur = head;
            let mut best_idx = NONE_NODE;
            let mut best_aligned = 0usize;
            let mut best_len = usize::MAX;
            let mut scanned = 0usize;
            while cur != NONE_NODE && scanned < scan_limit {
                let n = self.node(cur);
                if let Some(aligned) = crate::align::checked_align_up(n.start, align) {
                    if n.len < best_len && aligned.checked_add(size).is_some_and(|end| end <= n.start + n.len) {
                        best_idx = cur;
                        best_aligned = aligned;
                        best_len = n.len;
                        if n.len == size && aligned == n.start {
                            break;
                        }
                    }
                }
                cur = n.bin_next;
                scanned += 1;
            }
            if best_idx != NONE_NODE {
                return Some((best_idx, best_aligned));
            }
            m &= m - 1;
        }
        None
    }

    /// Detaches up to `PURGE_BATCH_MAX` largest warm extents (`>= LARGE_PURGE_MIN`) until
    /// `warm_free_bytes <= LARGE_WARM_TARGET`, keeping their descriptor indices reserved while
    /// `purge_batch` runs outside the spinlock.
    fn detach_warm_for_purge(&mut self, out: &mut [(u32, usize, usize); PURGE_BATCH_MAX]) -> usize {
        let mut count = 0usize;
        while count < PURGE_BATCH_MAX && self.warm_free_bytes > LARGE_WARM_TARGET {
            let eligible = self.warm_mask & PURGE_BIN_MASK;
            if eligible == 0 {
                break;
            }
            let bin = idx(63 - eligible.leading_zeros());
            let Some(&node_idx) = self.warm_heads.get(bin) else {
                break;
            };
            debug_assert!(node_idx != NONE_NODE);
            let n = self.detach_extent(node_idx);
            debug_assert!(n.len >= LARGE_PURGE_MIN && n.purged == 0);
            if let Some(slot) = out.get_mut(count) {
                *slot = (node_idx, n.start, n.len);
            }
            count += 1;
        }
        count
    }
}

/// Coalescing, splitting, purgeable large-extent heap (`> 16 KiB`), cache-line isolated inside [`Root`].
struct LargeHeap {
    held: AtomicBool,
    /// Mirror of `state.carved` for lock-free [`Root::used`].
    carved: AtomicUsize,
    /// Exact bytes currently marked purged in `crate::tag::purged_add`/`purged_sub`.
    purged_bytes: AtomicUsize,
    /// Mirror of `meta.committed()` for lock-free [`Root::used`].
    meta_committed: AtomicUsize,
    /// Lazily reserved out-of-band metadata region holding `ExtentNode` descriptors, initialized
    /// and committed outside `self.held` so no kernel syscall ever runs under the spinlock.
    meta: crate::sync::Once<Region>,
    state: UnsafeCell<LargeState>,
}

// SAFETY: all accesses to `LargeHeap::state` are serialized by `self.held` (or `&mut self`).
unsafe impl Send for LargeHeap {}
// SAFETY: as for `Send`: `&LargeHeap` synchronizes every state mutation through `self.held`.
unsafe impl Sync for LargeHeap {}

impl LargeHeap {
    const fn empty() -> LargeHeap {
        LargeHeap {
            held: AtomicBool::new(false),
            carved: AtomicUsize::new(0),
            purged_bytes: AtomicUsize::new(0),
            meta_committed: AtomicUsize::new(0),
            meta: crate::sync::once("blaze-mem root: large extent metadata"),
            state: UnsafeCell::new(LargeState::empty()),
        }
    }

    fn lock(&self, tag: Tag) -> SpinGuard<'_> {
        acquire_spin(&self.held, LockKind::Large, tag)
    }
}

/// Cold error-reporting slots for [`Root::refused_why`], grouped on their own 128-byte cache line
/// so cold refusal state never shares a line with hot allocation atomics or free lists.
struct RefusalSlots {
    kind: AtomicU8,
    wanted: AtomicUsize,
    errno: AtomicI32,
}

/// The root heap (see the module): made once at a program's or a test's top, handed down as
/// `&Root`, [`Alloc`] or [`SharedAlloc`].
///
/// `#[repr(C)]` with its [`Header`] first, so a handle is its address ([`Headed`]).
/// Per-thread-slot [`Shard`] magazines, [`carved`], [`large`], cold [`refusal`], and every
/// per-class [`List`] spinlock are isolated onto distinct 128-byte cache lines (rule 86) to
/// eliminate cross-core false sharing on 128-core ARM64/x86-64 machines.
#[repr(C)]
pub struct Root {
    /// First: the handle's table (blaze-own's invariant 1).
    header: Header,
    /// Lower half reservation: small/medium segregated slabs (`<= 16 KiB`), logical offsets
    /// `[0, region.reserved())`.
    region: Region,
    /// Upper half reservation: large coalescing/purgeable extents (`> 16 KiB` or `align > 16 KiB`),
    /// logical offsets `[region.reserved(), region.reserved() + large_region.reserved())`.
    large_region: Region,
    /// The maker's choice for blocks live at the drop ([`RootOpts::live_at_drop`]).
    live_at_drop: LiveAtDrop,
    /// Its name, where it was made and, for a child (`Frame::shared_child`), the parent its
    /// reservation is a share of: what its [`Full`] names. Written once, at construction.
    who: Who,
    /// First shard to allocate from this root (`usize::MAX` until claimed); when a second shard
    /// uses the root, `shared_mode` flips to `true` and enables multi-block batch carving.
    owner_shard: AtomicUsize,
    shared_mode: AtomicBool,
    /// The end of the carved small/medium part (hot CAS on carve/uncarve).
    carved: Padded<AtomicUsize>,
    /// The last refusal, for [`Root::refused_why`]: its kind ([`Refused`]'s codes), the size it
    /// named and the kernel's error number. Written by the refusing thread, read whole only by
    /// the caller it refused (another thread's refusal at once may mix the fields).
    refusal: Padded<RefusalSlots>,
    /// Coalescing, splitting, purgeable large-extent allocator (`> 16 KiB`).
    large: Padded<LargeHeap>,
    lists: [List; SMALL_MEDIUM_CLASSES],
    shards: [Shard; SHARDS],
}

const _: () = assert!(core::mem::offset_of!(Root, header) == 0);
const _: () = assert!(align_of::<List>() == 128);
const _: () = assert!(align_of::<Shard>() == 128);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Shard>() == 384);
#[cfg(not(target_pointer_width = "64"))]
const _: () = assert!(size_of::<Shard>() == 256);
const _: () = assert!(align_of::<Root>() == 128);
const _: () = assert!(core::mem::offset_of!(Root, carved) % 128 == 0);
const _: () = assert!(core::mem::offset_of!(Root, refusal) % 128 == 0);
const _: () = assert!(core::mem::offset_of!(Root, large) % 128 == 0);
const _: () = assert!(core::mem::offset_of!(Root, lists) % 128 == 0);
const _: () = assert!(core::mem::offset_of!(Root, shards) % 128 == 0);
const _: () = assert!(size_of::<Root>() <= 64 << 10);
const _: () = assert!(SHARDS.is_power_of_two() && LOCAL_CLASSES <= SMALL_MEDIUM_CLASSES);
const _: () = assert!(SMALL_MEDIUM_CLASSES <= CLASSES);
const _: () = assert!(class_size(LOCAL_CLASSES - 1) == 4096);
const _: () = assert!(class_size(LOCAL_CLASSES) == 5120);
const _: () = assert!(class_size(SMALL_MEDIUM_CLASSES - 1) == SMALL_MEDIUM_MAX);
const _: () = assert!(class_align(SMALL_MEDIUM_CLASSES - 1) == SMALL_MEDIUM_MAX);
const _: () = assert!(LARGE_BINS <= 64);
const _: () = assert!(large_bin_of(LARGE_PURGE_MIN) == PURGE_MIN_BIN);
const _: () = assert!(large_bin_min_size(PURGE_MIN_BIN) == LARGE_PURGE_MIN);
const _: () = assert!(size_of::<ExtentNode>() % align_of::<ExtentNode>() == 0);
const _: () = {
    let mut c = 0;
    while c < LOCAL_CLASSES {
        assert!(local_flush(c) < local_high_water(c));
        assert!(batch_size(c) <= local_flush(c) as usize);
        c += 1;
    }
};

impl Root {
    /// A root reserving `opts.reserve` bytes of address space for `opts.tag` (split across its
    /// small/medium lower half and coalescing large-extent upper half), committing nothing until
    /// its first block. Errs when the kernel refuses the reservation.
    ///
    /// A ROOT constructor (docs/plan/design/bounds-have-parents.md): its bound is a parent of
        /// none, so it is for a program's entry, a stage with no task above it, and tests; anything
    /// inside a task takes a share of the task's frame instead (`Frame::shared_child`). The
    /// `freestanding-bound` lint reports it elsewhere.
    #[track_caller]
    pub fn new(opts: RootOpts) -> Result<Root, MemError> {
        let who = Who { name: opts.tag.name(), at: core::panic::Location::caller(), parent: None };
        Root::new_as(opts, who)
    }

    /// A root that is `who`: a child's, whose reservation its parent granted.
    pub(crate) fn new_as(opts: RootOpts, who: Who) -> Result<Root, MemError> {
        let granule = crate::page_size().max(64 << 10);
        let total_req = crate::align::checked_align_up(opts.reserve.max(1), granule).ok_or(MemError::TooLarge {
            tag: opts.tag,
            what: "a root reservation",
            wanted: opts.reserve,
        })?;
        let (small_req, large_req) = if total_req >= 2 * granule {
            let half = crate::align::align_down(total_req / 2, granule).max(granule);
            (half, total_req - half)
        } else {
            (granule, granule)
        };
        let region = Region::reserve(small_req, opts.tag)?;
        let large_region = Region::reserve(large_req, opts.tag)?;
        assert!(
            crate::align::is_aligned(region.base().addr().get(), MAX_ALIGN),
            "blaze_mem::Root ({}): the kernel's small reservation at {:p} is not aligned to {MAX_ALIGN} bytes, which \
             every region's granule is: offsets would not be aligned as addresses",
            opts.tag,
            region.base()
        );
        assert!(
            crate::align::is_aligned(large_region.base().addr().get(), MAX_ALIGN),
            "blaze_mem::Root ({}): the kernel's large reservation at {:p} is not aligned to {MAX_ALIGN} bytes, which \
             every region's granule is: offsets would not be aligned as addresses",
            opts.tag,
            large_region.base()
        );
        Ok(Root {
            header: Header::of::<Root>(),
            region,
            large_region,
            live_at_drop: opts.live_at_drop,
            who,
            owner_shard: AtomicUsize::new(usize::MAX),
            shared_mode: AtomicBool::new(false),
            carved: Padded(AtomicUsize::new(0)),
            refusal: Padded(RefusalSlots {
                kind: AtomicU8::new(Refused::NONE),
                wanted: AtomicUsize::new(0),
                errno: AtomicI32::new(0),
            }),
            large: Padded(LargeHeap::empty()),
            lists: [const { List::EMPTY }; SMALL_MEDIUM_CLASSES],
            shards: [const { Shard::EMPTY }; SHARDS],
        })
    }

    /// The handle every function takes, borrowed from the root.
    #[inline]
    pub fn alloc(&self) -> Alloc<'_> {
        Alloc::of(self)
    }

    /// The handle that may cross threads, borrowed from the root (it is `Sync`).
    #[inline]
    pub fn shared(&self) -> SharedAlloc<'_> {
        SharedAlloc::of(self)
    }

    /// Total reserved virtual address space across the small/medium lower half and large upper half.
    #[inline]
    fn total_reserved(&self) -> usize {
        self.region.reserved() + self.large_region.reserved()
    }

    /// Bytes of committed large extents currently purged back to the OS (`MADV_FREE_REUSABLE` /
    /// `MADV_DONTNEED`) and excluded from resident footprint via `crate::tag::purged_add`.
    pub fn purged(&self) -> usize {
        self.large.0.purged_bytes.load(Ordering::Acquire)
    }

    /// The root made the process's for good, at an address that never changes: for an entry
    /// point that still demands `Alloc<'static>` or `SharedAlloc<'static>` (the list in the
    /// lane's report; each is to take a lifetime instead). Its value is moved into its own
    /// first carved block, and its pages are never given back: deliberately, as the name says,
    /// and counted by the heap ratchet's `leak` column (scripts/src/bin/ambient/heap.rs) so it
    /// can be driven to zero. Written `Root::leak(root)`, never as a method, so the ratchet reads
    /// every call. Errs when the reservation cannot hold the root itself.
    pub fn leak(mut this: Root) -> Result<&'static Root, MemError> {
        let tag = this.region.tag();
        let total_reserved = this.total_reserved();
        let page = crate::page_size();
        let size = crate::align::checked_align_up(size_of::<Root>(), page)
            .ok_or_else(|| Refused::TooLarge { wanted: size_of::<Root>() }.error(tag, total_reserved))?;
        if size > this.large_region.reserved() {
            return Err(Refused::Exhausted { wanted: size }.error(tag, total_reserved));
        }
        this.large_region.ensure(size)?;
        *this.large.0.carved.get_mut() = size;
        this.large.0.state.get_mut().carved = size;
        let place = this.large_region.at(0).cast::<Root>();
        // SAFETY: `[0, size)` was just carved and committed at the start of `large_region`, which
        // is aligned to at least `MAX_ALIGN >= align_of::<Root>()`, is at least `size_of::<Root>()`
        // bytes long, and is reached by no other code (`state.carved = size`, not on any free list).
        // `this` is moved into it whole.
        unsafe { place.write(this) };
        // SAFETY: the place holds the root just written. Nothing can take it out or drop it (the
        // one path to it is this shared reference), so the regions it owns, whose pages hold it,
        // are never released: the reference is valid for the rest of the process, and the value
        // never moves, as a handle's allocator must not (blaze-own's invariant 3).
        Ok(unsafe { place.as_ref() })
    }

    /// What it holds now.
    pub fn used(&self) -> RootUsed {
        let mut live_blocks: isize = 0;
        let mut live_bytes: isize = 0;
        let mut allocations: usize = 0;
        for shard in &self.shards {
            live_blocks = live_blocks.wrapping_add(shard.live_blocks.load(Ordering::Acquire));
            live_bytes = live_bytes.wrapping_add(shard.live_bytes.load(Ordering::Acquire));
            allocations = allocations.wrapping_add(shard.allocations.load(Ordering::Acquire));
        }
        RootUsed {
            live_blocks: usize::try_from(live_blocks).unwrap_or(0),
            live_bytes: usize::try_from(live_bytes).unwrap_or(0),
            allocations,
            carved: self.carved.0.load(Ordering::Acquire) + self.large.0.carved.load(Ordering::Acquire),
            committed: self.region.committed()
                + self.large_region.committed()
                + self.large.0.meta_committed.load(Ordering::Acquire),
            reserved: self.total_reserved(),
        }
    }

    /// The tag its pages count to.
    pub fn tag(&self) -> Tag {
        self.region.tag()
    }

    /// Checks [`LiveAtDrop::Refused`] when the root ends or resets.
    fn check_live_at_end(&mut self, doing: &str) {
        let mut live: isize = 0;
        let mut bytes: isize = 0;
        for shard in self.shards.iter_mut() {
            live = live.wrapping_add(*shard.live_blocks.get_mut());
            bytes = bytes.wrapping_add(*shard.live_bytes.get_mut());
        }
        // A test's (debug) build: a block still live is a leak, the test's failure. Not while a
        // panic unwinds, which leaves blocks live by design and would abort on a second panic.
        if cfg!(debug_assertions) && self.live_at_drop == LiveAtDrop::Refused && live != 0 && !std::thread::panicking() {
            panic!(
                "blaze_mem::Root ({}, {} bytes reserved) {doing} with {live} blocks ({bytes} bytes) still live: their \
                 owners leaked them (`mem::forget`, `Vec::leak`, `Box::leak`, a cycle of counted pointers)",
                self.region.tag(),
                self.total_reserved()
            );
        }
    }

    /// Resets the root for reuse, returning every committed page to the kernel via
    /// [`Region::discard_after`] (zero `MAP_FIXED`, zero re-`mprotect`) while keeping the virtual
    /// reservations mapped across phases.
    ///
    /// Taking `&mut self` guarantees no [`Alloc`] or [`SharedAlloc`] handle borrowed from this
    /// root is alive. In debug builds with [`LiveAtDrop::Refused`], panics if any block was
    /// leaked, matching [`Drop`]. Returns the committed bytes given back.
    pub fn reset(&mut self) -> usize {
        self.check_live_at_end("reset");
        let small_committed = self.region.committed();
        let large_committed = self.large_region.committed();
        let meta_committed = self.large.0.meta.get().map_or(0, Region::committed);
        let committed = small_committed + large_committed + meta_committed;

        let purged = *self.large.0.purged_bytes.get_mut();
        if purged != 0 {
            *self.large.0.purged_bytes.get_mut() = 0;
            crate::tag::purged_sub(purged);
        }

        *self.owner_shard.get_mut() = usize::MAX;
        *self.shared_mode.get_mut() = false;
        *self.carved.0.get_mut() = 0;
        *self.refusal.0.kind.get_mut() = Refused::NONE;
        *self.refusal.0.wanted.get_mut() = 0;
        *self.refusal.0.errno.get_mut() = 0;
        *self.large.0.held.get_mut() = false;
        *self.large.0.carved.get_mut() = 0;
        *self.large.0.meta_committed.get_mut() = 0;
        self.large.0.state.get_mut().reset_fields();
        for list in self.lists.iter_mut() {
            *list.held.get_mut() = false;
            *list.top.get_mut() = 0;
        }
        for shard in self.shards.iter_mut() {
            *shard.live_blocks.get_mut() = 0;
            *shard.live_bytes.get_mut() = 0;
            *shard.allocations.get_mut() = 0;
            *shard.held.get_mut() = false;
            for count in shard.counts.iter_mut() {
                *count.get_mut() = 0;
            }
            for head in shard.heads.iter_mut() {
                *head.get_mut() = 0;
            }
        }
        if small_committed != 0 {
            // A refused discard leaves the pages committed: memory held, nothing broken.
            let _ = self.region.discard_after(0);
        }
        if large_committed != 0 {
            let _ = self.large_region.discard_after(0);
        }
        if let Some(mut meta) = core::mem::replace(
            &mut self.large.0.meta,
            crate::sync::once("blaze-mem root: large extent metadata"),
        )
        .into_inner()
        {
            if meta.committed() != 0 {
                let _ = meta.discard_after(0);
            }
            *self.large.0.meta_committed.get_mut() = meta.committed();
            let _ = crate::sync::once_value(
                self.large.0.meta.get_or_try_init(|| Ok::<Region, core::convert::Infallible>(meta)),
            );
        }
        committed
    }

    /// Why its last take was refused ([`MemError::Exhausted`] naming the reservation, a commit
    /// the kernel refused, a size or alignment past what a root gives); `None` if none was.
    /// The allocator's error, `AllocError`, carries nothing, so this is where it is named.
    /// Its exhaustion, with who the root is and what it held, is [`Describe::refusal`]'s
    /// [`Full`], the one way every allocator says it is full; this is the kind of any refusal.
    pub fn refused_why(&self) -> Option<MemError> {
        // Acquire on `kind` synchronizes with `refuse`'s Release store written after `wanted` and
        // `errno`, so reading `kind` first guarantees non-stale `wanted` and `errno` on weak
        // memory models (ARM64).
        let kind = self.refusal.0.kind.load(Ordering::Acquire);
        if kind == Refused::NONE {
            return None;
        }
        let wanted = self.refusal.0.wanted.load(Ordering::Relaxed);
        let why = match kind {
            Refused::EXHAUSTED => Refused::Exhausted { wanted },
            Refused::COMMIT => {
                Refused::Commit { bytes: wanted, errno: self.refusal.0.errno.load(Ordering::Relaxed) }
            }
            Refused::TOO_LARGE => Refused::TooLarge { wanted },
            Refused::ALIGN => Refused::Align { wanted },
            _ => return None,
        };
        Some(why.error(self.region.tag(), self.total_reserved()))
    }

    /// Where `ptr` is within the root's logical address space (`[0, reserved/2)` for small/medium
    /// blocks, `[reserved/2, reserved)` for large extents), if it is in it: the same on every run
    /// of the same calls on one thread (see the module).
    pub fn offset_of(&self, ptr: NonNull<u8>) -> Option<usize> {
        let small_at = ptr.addr().get().wrapping_sub(self.region.base().addr().get());
        if small_at < self.region.reserved() {
            return Some(small_at);
        }
        let large_at = ptr.addr().get().wrapping_sub(self.large_region.base().addr().get());
        if large_at < self.large_region.reserved() {
            return Some(self.region.reserved() + large_at);
        }
        None
    }

    /// Keeps `why` for [`Root::refused_why`]; the allocator's error.
    #[cold]
    fn refuse(&self, why: Refused) -> AllocError {
        let (kind, wanted, errno) = match why {
            Refused::Exhausted { wanted } => (Refused::EXHAUSTED, wanted, 0),
            Refused::Commit { bytes, errno } => (Refused::COMMIT, bytes, errno),
            Refused::TooLarge { wanted } => (Refused::TOO_LARGE, wanted, 0),
            Refused::Align { wanted } => (Refused::ALIGN, wanted, 0),
        };
        self.refusal.0.wanted.store(wanted, Ordering::Relaxed);
        self.refusal.0.errno.store(errno, Ordering::Relaxed);
        // Release: publishes `wanted` and `errno` written above to `refused_why`'s Acquire load.
        self.refusal.0.kind.store(kind, Ordering::Release);
        AllocError
    }

    /// Offset of a small/medium block inside `self.region`; panics if given to the wrong allocator.
    #[track_caller]
    fn small_block_at(&self, ptr: NonNull<u8>) -> usize {
        let at = ptr.addr().get().wrapping_sub(self.region.base().addr().get());
        if at < self.region.reserved() {
            return at;
        }
        panic!(
            "blaze_mem::Root ({}): {ptr:p} is not in its small/medium reservation of {} bytes at {:p}: a block given \
             to the wrong allocator or with the wrong layout",
            self.region.tag(),
            self.region.reserved(),
            self.region.base()
        );
    }

    /// Offset of a large extent inside `self.large_region`; panics if given to the wrong allocator.
    #[track_caller]
    fn large_block_at(&self, ptr: NonNull<u8>) -> usize {
        let at = ptr.addr().get().wrapping_sub(self.large_region.base().addr().get());
        if at < self.large_region.reserved() {
            return at;
        }
        panic!(
            "blaze_mem::Root ({}): {ptr:p} is not in its large reservation of {} bytes at {:p}: a block given to the \
             wrong allocator or with the wrong layout",
            self.region.tag(),
            self.large_region.reserved(),
            self.large_region.base()
        );
    }

    /// Route of a block this root gave with `layout` (which `route_layout` accepted then).
    #[track_caller]
    fn route_of_block(&self, layout: Layout) -> LayoutRoute {
        match route_layout(layout) {
            Ok(route) => route,
            Err(why) => panic!(
                "blaze_mem::Root ({}): a block of {} bytes aligned to {} given back, a layout it never grants ({why:?}): \
                 a block given to the wrong allocator",
                self.region.tag(),
                layout.size(),
                layout.align()
            ),
        }
    }

    #[inline]
    fn shard(&self, idx: usize) -> &Shard {
        self.shards.get(idx & (SHARDS - 1)).unwrap_or(&self.shards[0])
    }

    /// Tracks whether more than one thread shard has accessed this root; switches small-class
    /// carving from exact 1-block mode to batch carving once shared across threads.
    #[inline]
    fn is_shared(&self, shard_idx: usize) -> bool {
        if self.shared_mode.load(Ordering::Relaxed) {
            return true;
        }
        let owner = self.owner_shard.load(Ordering::Relaxed);
        if owner == shard_idx {
            return false;
        }
        if owner == usize::MAX
            && self
                .owner_shard
                .compare_exchange(usize::MAX, shard_idx, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
        {
            return false;
        }
        self.shared_mode.store(true, Ordering::Relaxed);
        true
    }

    /// The next block of small/medium `class` from the lower reservation's end.
    fn carve(&self, class: usize) -> Result<usize, Refused> {
        self.carve_batch(class, 1).map(|(start, _)| start)
    }

    /// Decomposes an alignment gap `[cur, end)` (both `GRAIN`-aligned, `end - cur < 16 KiB`)
    /// skipped by [`carve_batch`] into naturally aligned power-of-two blocks and pushes each onto
    /// its shared free list so zero bytes are permanently lost as alignment holes.
    fn recycle_gap(&self, mut cur: usize, end: usize) {
        debug_assert!(cur % GRAIN == 0 && end % GRAIN == 0 && cur < end);
        while cur < end {
            let rem = end - cur;
            let cur_align = cur & cur.wrapping_neg();
            let max_pow2 = 1usize << (usize::BITS - 1 - rem.leading_zeros());
            let mut block_size = cur_align.min(max_pow2);
            if block_size > SMALL_MEDIUM_MAX {
                block_size = SMALL_MEDIUM_MAX;
            }
            debug_assert!(block_size >= GRAIN && block_size.is_power_of_two());
            if let Some(class) = class_of(block_size) {
                debug_assert!(class < SMALL_MEDIUM_CLASSES);
                debug_assert!(class_size(class) == block_size && class_align(class) == block_size);
                self.push(class, cur);
            }
            cur += block_size;
        }
    }

    /// Carves up to `want` contiguous blocks of small/medium `class` in one `carved` CAS + one
    /// `ensure`, recycling any skipped alignment gap into smaller power-of-two free lists.
    fn carve_batch(&self, class: usize, want: usize) -> Result<(usize, usize), Refused> {
        debug_assert!(class < SMALL_MEDIUM_CLASSES);
        let (size, align) = (class_size(class), class_align(class));
        let reserved = self.region.reserved();
        // Acquire: a block uncarved by another thread was given back after its last use there.
        let mut from = self.carved.0.load(Ordering::Acquire);
        // Lock-free: each turn that fails saw another thread move the end.
        loop {
            let start = crate::align::checked_align_up(from, align).ok_or(Refused::Exhausted { wanted: size })?;
            let avail = reserved.checked_sub(start).ok_or(Refused::Exhausted { wanted: size })?;
            let fit = avail / size;
            if fit == 0 {
                return Err(Refused::Exhausted { wanted: size });
            }
            let count = want.min(fit).max(1);
            let end = start + count * size;
            // Committed before the end is published, so every block is backed once it is anyone's.
            self.region.ensure(end).map_err(|error| Refused::of_mem(&error, end))?;
            match self.carved.0.compare_exchange_weak(from, end, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => {
                    if start > from {
                        self.recycle_gap(from, start);
                    }
                    return Ok((start, count));
                }
                Err(now) => from = now,
            }
        }
    }

    /// The top free block of small/medium `class`, now the caller's.
    fn pop(&self, class: usize) -> Option<usize> {
        let list = self.lists.get(class)?;
        if list.top.load(Ordering::Relaxed) == 0 {
            return None;
        }
        let _held = list.lock(class, self.region.tag());
        let top = list.top.load(Ordering::Relaxed);
        let at = top.checked_sub(1)?;
        let link = self.region.at(at).cast::<usize>();
        // SAFETY: `at` is a free block of this class (only `push` puts it on the list): carved,
        // so committed and inside the reservation, at least `GRAIN` bytes and aligned to `GRAIN`
        // (so to `usize`); its first word was written by `push` under this list's lock, which is
        // held here (so that write happened before), and no owner reaches a free block.
        let next = unsafe { link.read() };
        list.top.store(next, Ordering::Relaxed);
        Some(at)
    }

    /// Pops up to `max` blocks from the shared `class` list in one lock acquisition: returns
    /// `(first_at, rest_head_top, rest_tail_at, rest_count)`.
    fn pop_batch(&self, class: usize, max: usize) -> Option<(usize, usize, usize, u8)> {
        let list = self.lists.get(class)?;
        if list.top.load(Ordering::Relaxed) == 0 {
            return None;
        }
        let _held = list.lock(class, self.region.tag());
        let first_top = list.top.load(Ordering::Relaxed);
        let first_at = first_top.checked_sub(1)?;
        // SAFETY: `first_at` is on this class's free list under `list.lock`.
        let mut next_top = unsafe { self.region.at(first_at).cast::<usize>().read() };
        if max <= 1 || next_top == 0 {
            list.top.store(next_top, Ordering::Relaxed);
            return Some((first_at, 0, 0, 0));
        }
        let rest_head_top = next_top;
        let mut rest_tail_at = 0usize;
        let mut rest_count = 0u8;
        let flush = local_flush(class);
        let rest_limit = u8::try_from(max - 1).unwrap_or(flush).min(flush);
        while rest_count < rest_limit && next_top != 0 {
            let Some(at) = next_top.checked_sub(1) else { break };
            // SAFETY: `at` is a free block on this class's list under `list.lock`.
            next_top = unsafe { self.region.at(at).cast::<usize>().read() };
            rest_tail_at = at;
            rest_count += 1;
        }
        list.top.store(next_top, Ordering::Relaxed);
        if rest_count > 0 {
            // SAFETY: `rest_tail_at` was just detached from `list` and belongs to this caller.
            unsafe { self.region.at(rest_tail_at).cast::<usize>().write(0) };
        }
        Some((first_at, rest_head_top, rest_tail_at, rest_count))
    }

    /// Puts the block at `at` (of small/medium `class`, its owner done with it) on the class's list.
    fn push(&self, class: usize, at: usize) {
        let Some(list) = self.lists.get(class) else { return };
        let _held = list.lock(class, self.region.tag());
        let next = list.top.load(Ordering::Relaxed);
        let link = self.region.at(at).cast::<usize>();
        // SAFETY: the block is this root's, of this class (carved: committed, inside the
        // reservation, at least `GRAIN` bytes, aligned to `GRAIN`); its owner gave it back, so
        // nothing else reaches it; the list's lock is held, so no `pop` reads it meanwhile.
        unsafe { link.write(next) };
        list.top.store(at + 1, Ordering::Relaxed);
    }

    /// Splices an intrusive chain `[head_top ..= tail_at]` onto the shared `class` list in O(1).
    fn push_chain(&self, class: usize, head_top: usize, tail_at: usize) {
        let Some(list) = self.lists.get(class) else { return };
        let _held = list.lock(class, self.region.tag());
        let old_top = list.top.load(Ordering::Relaxed);
        // SAFETY: `tail_at` is the last block of a detached free chain of `class` owned by this
        // thread; under `list.lock` no reader reaches it until `list.top` publishes `head_top`.
        unsafe { self.region.at(tail_at).cast::<usize>().write(old_top) };
        list.top.store(head_top, Ordering::Relaxed);
    }

    /// Pops one free block of small `class` from `shard`'s local magazine.
    #[inline]
    fn pop_local(&self, shard: &Shard, class: usize) -> Option<usize> {
        let head_slot = shard.heads.get(class)?;
        if head_slot.load(Ordering::Relaxed) == 0 {
            return None;
        }
        let count_slot = shard.counts.get(class)?;
        let _held = shard.lock(class, self.region.tag());
        let top = head_slot.load(Ordering::Relaxed);
        let at = top.checked_sub(1)?;
        // SAFETY: `at` is a free block of `class` in `shard`'s magazine, protected by `shard.lock`.
        let next = unsafe { self.region.at(at).cast::<usize>().read() };
        head_slot.store(next, Ordering::Relaxed);
        count_slot.store(count_slot.load(Ordering::Relaxed).saturating_sub(1), Ordering::Relaxed);
        Some(at)
    }

    /// Prepends a detached chain `[head_top ..= tail_at]` of `count` blocks onto `shard`'s local
    /// magazine for small `class`.
    fn splice_local(&self, shard: &Shard, class: usize, head_top: usize, tail_at: usize, count: u8) {
        let (Some(head_slot), Some(count_slot)) = (shard.heads.get(class), shard.counts.get(class)) else {
            return;
        };
        let _held = shard.lock(class, self.region.tag());
        let old_head = head_slot.load(Ordering::Relaxed);
        // SAFETY: `tail_at` is the tail of a newly carved or detached free chain owned by this
        // thread; joining it to `old_head` under `shard.lock` publishes it safely.
        unsafe { self.region.at(tail_at).cast::<usize>().write(old_head) };
        head_slot.store(head_top, Ordering::Relaxed);
        count_slot.store(count_slot.load(Ordering::Relaxed).saturating_add(count), Ordering::Relaxed);
    }

    /// Pushes `at` onto `shard`'s local magazine for small `class`, spilling [`local_flush`] older
    /// blocks to the shared list in one O(1) splice when the magazine reaches [`local_high_water`].
    fn push_local(&self, shard: &Shard, class: usize, at: usize) {
        let (Some(head_slot), Some(count_slot)) = (shard.heads.get(class), shard.counts.get(class)) else {
            self.push(class, at);
            return;
        };
        let high_water = local_high_water(class);
        let flush = local_flush(class);
        let spill = {
            let _held = shard.lock(class, self.region.tag());
            let next = head_slot.load(Ordering::Relaxed);
            // SAFETY: `at` is a returned block of `class`, written under `shard.lock`.
            unsafe { self.region.at(at).cast::<usize>().write(next) };
            head_slot.store(at + 1, Ordering::Relaxed);
            let count = count_slot.load(Ordering::Relaxed).saturating_add(1);
            if count >= high_water {
                // Keep `at` (hottest in L1) at the magazine head and detach `flush` older blocks
                // immediately behind it for a single batch push to the shared list.
                let flush_head_top = next;
                let mut cur_top = next;
                let mut flush_tail_at = 0usize;
                let mut flushed = 0u8;
                while flushed < flush && cur_top != 0 {
                    let Some(node_at) = cur_top.checked_sub(1) else { break };
                    // SAFETY: `node_at` is a free block on this shard's list under `shard.lock`.
                    cur_top = unsafe { self.region.at(node_at).cast::<usize>().read() };
                    flush_tail_at = node_at;
                    flushed += 1;
                }
                if flushed > 0 {
                    // SAFETY: `at` is still held under `shard.lock`.
                    unsafe { self.region.at(at).cast::<usize>().write(cur_top) };
                    count_slot.store(count - flushed, Ordering::Relaxed);
                    Some((flush_head_top, flush_tail_at))
                } else {
                    count_slot.store(count, Ordering::Relaxed);
                    None
                }
            } else {
                count_slot.store(count, Ordering::Relaxed);
                None
            }
        };
        if let Some((flush_head_top, flush_tail_at)) = spill {
            self.push_chain(class, flush_head_top, flush_tail_at);
        }
    }

    /// Cold exhaustion fallback: reclaims one cached block of small `class` from sibling shards
    /// before reporting `Exhausted`.
    #[cold]
    fn steal_from_other_shards(&self, home: usize, class: usize) -> Option<usize> {
        for step in 1..SHARDS {
            let idx = (home + step) & (SHARDS - 1);
            let Some(other) = self.shards.get(idx) else { continue };
            if let Some(at) = self.pop_local(other, class) {
                return Some(at);
            }
        }
        None
    }

    /// Allocates one block of small `class` (`< LOCAL_CLASSES`) via `shard`'s local magazine,
    /// batch-refilling from the shared list or batch-carving from `carved` on a miss.
    fn alloc_small(&self, shard_idx: usize, shard: &Shard, class: usize, shared: bool) -> Result<usize, Refused> {
        if let Some(at) = self.pop_local(shard, class) {
            return Ok(at);
        }
        let want = if shared { batch_size(class) } else { 1 };
        if let Some((first_at, rest_head, rest_tail, rest_count)) = self.pop_batch(class, want) {
            if rest_count > 0 {
                self.splice_local(shard, class, rest_head, rest_tail, rest_count);
            }
            return Ok(first_at);
        }
        match self.carve_batch(class, want) {
            Ok((start, count)) => {
                if count > 1 {
                    let size = class_size(class);
                    let extra = count - 1;
                    // Link freshly carved blocks `1..count` into a chain outside any lock.
                    for i in 1..count {
                        let block_at = start + i * size;
                        let next_top = if i + 1 < count { start + (i + 1) * size + 1 } else { 0 };
                        // SAFETY: `[start, start + count * size)` was just carved and committed
                        // for this thread alone; `size >= GRAIN >= align_of::<usize>()`.
                        unsafe { self.region.at(block_at).cast::<usize>().write(next_top) };
                    }
                    let head_top = start + size + 1;
                    let tail_at = start + extra * size;
                    let extra_u8 = u8::try_from(extra).unwrap_or(u8::MAX);
                    self.splice_local(shard, class, head_top, tail_at, extra_u8);
                }
                Ok(start)
            }
            Err(why @ Refused::Exhausted { .. }) => {
                if let Some(at) = self.steal_from_other_shards(shard_idx, class) {
                    Ok(at)
                } else {
                    Err(why)
                }
            }
            Err(why) => Err(why),
        }
    }

    /// Grows [`LargeHeap`]'s out-of-band `ExtentNode` pool so `free_nodes >= live_blocks + extra`,
    /// running `Region::reserve` and `Region::ensure` strictly **outside** `LargeHeap::held` so no
    /// kernel syscall ever executes while holding the spinlock.
    #[cold]
    fn grow_large_nodes(&self, extra: u32) -> Result<(), Refused> {
        let tag = self.region.tag();
        let meta = crate::sync::once_value(
            self.large.0.meta.get_or_try_init(|| Region::reserve(META_RESERVE, tag)),
        )
        .map_err(|e| Refused::of_mem(&e, META_RESERVE))?;

        loop {
            let (new_cap, want_bytes) = {
                let _held = self.large.0.lock(tag);
                // SAFETY: `self.large.0.held` is held exclusively.
                let state = unsafe { &*self.large.0.state.get() };
                if state.has_node_capacity(extra) {
                    return Ok(());
                }
                let need_free = state.live_blocks.saturating_add(extra);
                let add_needed = (need_free - state.free_nodes) as usize;
                let old_cap = state.node_cap as usize;
                let grow = add_needed.max(META_GROW_SLOTS);
                let new_cap_usize =
                    old_cap.checked_add(grow).ok_or(Refused::Exhausted { wanted: usize::MAX })?;
                let new_cap = u32::try_from(new_cap_usize)
                    .ok()
                    .filter(|&c| c < NONE_NODE)
                    .ok_or(Refused::Exhausted { wanted: new_cap_usize })?;
                let want_bytes = new_cap_usize
                    .checked_mul(size_of::<ExtentNode>())
                    .ok_or(Refused::Exhausted { wanted: usize::MAX })?;
                if want_bytes > meta.reserved() {
                    return Err(Refused::Exhausted { wanted: want_bytes });
                }
                (new_cap, want_bytes)
            };

            meta.ensure(want_bytes).map_err(|e| Refused::of_mem(&e, want_bytes))?;
            self.large.0.meta_committed.fetch_max(meta.committed(), Ordering::Release);

            let _held = self.large.0.lock(tag);
            // SAFETY: `self.large.0.held` is held exclusively.
            let state = unsafe { &mut *self.large.0.state.get() };
            if state.meta_base.is_none() {
                state.meta_base = Some(meta.base().cast::<ExtentNode>());
            }
            if state.node_cap < new_cap {
                // Push newly committed slots `[node_cap .. new_cap)` in reverse order so lowest
                // indices are popped first (deterministic).
                let mut head = state.node_free_head;
                let mut idx = new_cap;
                while idx > state.node_cap {
                    idx -= 1;
                    let mut slot = ExtentNode::EMPTY;
                    slot.bin_next = head;
                    let off = (idx as usize) * size_of::<ExtentNode>();
                    // SAFETY: `off + size_of::<ExtentNode>() <= want_bytes <= meta.committed()`,
                    // `meta.base()` is 64 KiB aligned and `size_of::<ExtentNode>()` is a multiple
                    // of `align_of::<ExtentNode>()`, and `self.large.0.held` is held exclusively.
                    unsafe { meta.at(off).cast::<ExtentNode>().write(slot) };
                    head = idx;
                }
                let added = new_cap - state.node_cap;
                state.node_cap = new_cap;
                state.node_free_head = head;
                state.free_nodes += added;
            }
            if state.has_node_capacity(extra) {
                return Ok(());
            }
        }
    }

    /// Allocates one page-aligned large extent of `size` bytes aligned to `align` from
    /// `self.large_region`: splits a warm free extent, else reuses/splits a purged free extent,
    /// else carves from `large.carved` (recycling any alignment gap into the warm free tree).
    fn large_alloc(&self, size: usize, align: usize) -> Result<usize, Refused> {
        let tag = self.region.tag();
        loop {
            let mut need_ensure_end = 0usize;
            let mut need_nodes = false;
            let mut cold_take: Option<usize> = None;

            {
                let _held = self.large.0.lock(tag);
                // SAFETY: `self.large.0.held` is held exclusively.
                let state = unsafe { &mut *self.large.0.state.get() };
                // Maintain `free_nodes >= live_blocks` after `live_blocks += 1` + up to 2 split fragments.
                if !state.has_node_capacity(3) {
                    need_nodes = true;
                } else if let Some((idx, aligned)) = state.find_best_fit(size, align, 0, false) {
                    // 1. Prefer warm free extents (already resident, zero OS calls).
                    let n = state.detach_extent(idx);
                    state.free_node(idx);
                    let end = aligned + size;
                    if aligned > n.start {
                        state.insert_extent(n.start, aligned - n.start, 0);
                    }
                    if end < n.start + n.len {
                        state.insert_extent(end, (n.start + n.len) - end, 0);
                    }
                    state.live_blocks += 1;
                    if state.warm_free_bytes <= LARGE_WARM_TARGET {
                        state.next_purge_at = LARGE_WARM_BUDGET;
                    }
                    return Ok(aligned);
                } else if let Some((idx, aligned)) = state.find_best_fit(size, align, 1, false) {
                    // 2. Else reuse a purged (cold) free extent (`Region::reuse` runs outside the lock).
                    let n = state.detach_extent(idx);
                    state.free_node(idx);
                    let end = aligned + size;
                    if aligned > n.start {
                        state.insert_extent(n.start, aligned - n.start, 1);
                    }
                    if end < n.start + n.len {
                        state.insert_extent(end, (n.start + n.len) - end, 1);
                    }
                    state.live_blocks += 1;
                    cold_take = Some(aligned);
                } else {
                    // 3. Carve from `state.carved` in `large_region`.
                    let from = state.carved;
                    let aligned_opt = crate::align::checked_align_up(from, align);
                    let end_opt = aligned_opt.and_then(|a| a.checked_add(size));
                    match (aligned_opt, end_opt) {
                        (Some(aligned), Some(end)) if end <= self.large_region.reserved() => {
                            if end <= self.large_region.committed() {
                                state.carved = end;
                                self.large.0.carved.store(end, Ordering::Release);
                                if aligned > from {
                                    state.insert_coalesced(from, aligned - from, 0, &self.large.0.carved);
                                }
                                state.live_blocks += 1;
                                return Ok(aligned);
                            }
                            need_ensure_end = end;
                        }
                        (Some(_), Some(_)) | (Some(_), None) | (None, _) => {
                            // Cold exhaustion fallback: unbounded scan of bins in case a fitting
                            // extent sat past the 32-entry fast-path cap.
                            if let Some((idx, aligned)) = state.find_best_fit(size, align, 0, true) {
                                let n = state.detach_extent(idx);
                                state.free_node(idx);
                                let end = aligned + size;
                                if aligned > n.start {
                                    state.insert_extent(n.start, aligned - n.start, 0);
                                }
                                if end < n.start + n.len {
                                    state.insert_extent(end, (n.start + n.len) - end, 0);
                                }
                                state.live_blocks += 1;
                                return Ok(aligned);
                            }
                            if let Some((idx, aligned)) = state.find_best_fit(size, align, 1, true) {
                                let n = state.detach_extent(idx);
                                state.free_node(idx);
                                let end = aligned + size;
                                if aligned > n.start {
                                    state.insert_extent(n.start, aligned - n.start, 1);
                                }
                                if end < n.start + n.len {
                                    state.insert_extent(end, (n.start + n.len) - end, 1);
                                }
                                state.live_blocks += 1;
                                cold_take = Some(aligned);
                            } else {
                                return Err(Refused::Exhausted { wanted: size });
                            }
                        }
                    }
                }
            }

            if need_nodes {
                self.grow_large_nodes(3)?;
                continue;
            }

            if let Some(aligned) = cold_take {
                if let Err(err) = self.large_region.reuse(aligned, size) {
                    let _held = self.large.0.lock(tag);
                    // SAFETY: `self.large.0.held` is held exclusively.
                    let state = unsafe { &mut *self.large.0.state.get() };
                    state.live_blocks -= 1;
                    state.insert_coalesced(aligned, size, 1, &self.large.0.carved);
                    return Err(Refused::of_mem(&err, size));
                }
                self.large.0.purged_bytes.fetch_sub(size, Ordering::Relaxed);
                crate::tag::purged_sub(size);
                return Ok(aligned);
            }

            if need_ensure_end != 0 {
                self.large_region
                    .ensure(need_ensure_end)
                    .map_err(|error| Refused::of_mem(&error, need_ensure_end))?;
            }
        }
    }

    /// Returns large extent `[at, at + size)` to `self.large`, coalescing with adjacent warm
    /// neighbors, uncarving if it ends `large.carved`, and purging excess `>= 256 KiB` warm
    /// extents once warm free bytes exceed [`LARGE_WARM_BUDGET`].
    fn large_dealloc(&self, at: usize, size: usize) {
        let tag = self.region.tag();
        let should_purge = {
            let _held = self.large.0.lock(tag);
            // SAFETY: `self.large.0.held` is held exclusively.
            let state = unsafe { &mut *self.large.0.state.get() };
            debug_assert!(state.live_blocks > 0);
            state.live_blocks -= 1;
            state.insert_coalesced(at, size, 0, &self.large.0.carved);
            state.warm_free_bytes >= state.next_purge_at && (state.warm_mask & PURGE_BIN_MASK) != 0
        };
        if should_purge {
            self.purge_large_warm();
        }
    }

    /// Detaches excess warm large extents (`>= 256 KiB`) in sorted batches, purges them outside
    /// the spinlock via [`Region::purge_batch`], updates [`crate::tag::purged_add`], and
    /// re-inserts them into the cold bins (coalescing with any adjacent purged extents).
    #[cold]
    fn purge_large_warm(&self) {
        let tag = self.region.tag();
        let mut batch: [(u32, usize, usize); PURGE_BATCH_MAX] = [(NONE_NODE, 0, 0); PURGE_BATCH_MAX];
        let mut ranges: [Range<usize>; PURGE_BATCH_MAX] = core::array::from_fn(|_| 0..0);
        let mut purged_flags: [bool; PURGE_BATCH_MAX] = [false; PURGE_BATCH_MAX];

        for round in 0..MAX_PURGE_ROUNDS {
            let count = {
                let _held = self.large.0.lock(tag);
                // SAFETY: `self.large.0.held` is held exclusively.
                let state = unsafe { &mut *self.large.0.state.get() };
                if state.warm_free_bytes <= LARGE_WARM_TARGET {
                    state.next_purge_at = LARGE_WARM_BUDGET;
                    return;
                }
                let n = state.detach_warm_for_purge(&mut batch);
                if n == 0 {
                    state.next_purge_at = state.warm_free_bytes.saturating_add(LARGE_WARM_STEP);
                    return;
                }
                n
            };

            // Sort by start offset so `Region::purge_batch`'s sorted prefix return maps 1-to-1
            // back to `active_batch`.
            let (active_batch, _) = batch.split_at_mut(count);
            active_batch.sort_unstable_by_key(|&(_, start, _)| start);
            let (active_ranges, _) = ranges.split_at_mut(count);
            for (dst, &(_, start, len)) in active_ranges.iter_mut().zip(active_batch.iter()) {
                *dst = start..(start + len);
            }

            // SAFETY: every range in `active_ranges` is page-aligned, strictly within
            // `large_region.committed()`, and detached from `LargeState` so no thread references
            // or can allocate it until re-inserted; any future allocation calls `Region::reuse`.
            let given = unsafe { self.large_region.purge_batch(active_ranges) };

            let mut rem = given;
            let mut marked_purged = 0usize;
            let (active_flags, _) = purged_flags.split_at_mut(count);
            for (flag, &(_, start, len)) in active_flags.iter_mut().zip(active_batch.iter()) {
                if rem >= len {
                    *flag = true;
                    marked_purged += len;
                    rem -= len;
                } else {
                    if rem > 0 {
                        // Defensive: if a target ever partially purges a single range, re-activate
                        // the prefix so this extent stays 100% warm with exact purged accounting.
                        let _ = self.large_region.reuse(start, rem);
                        rem = 0;
                    }
                    *flag = false;
                }
            }

            let done = {
                let _held = self.large.0.lock(tag);
                // SAFETY: `self.large.0.held` is held exclusively.
                let state = unsafe { &mut *self.large.0.state.get() };
                if marked_purged != 0 {
                    self.large.0.purged_bytes.fetch_add(marked_purged, Ordering::Relaxed);
                    crate::tag::purged_add(marked_purged);
                }
                for (&(node_idx, start, len), &purged) in active_batch.iter().zip(active_flags.iter()) {
                    // Return the retained descriptor slot before `insert_coalesced` so `free_nodes`
                    // stays `>= live_blocks`.
                    state.free_node(node_idx);
                    let flag = u8::from(purged);
                    state.insert_coalesced(start, len, flag, &self.large.0.carved);
                }
                if marked_purged == 0 {
                    state.next_purge_at = state.warm_free_bytes.saturating_add(LARGE_WARM_STEP);
                    true
                } else if state.warm_free_bytes <= LARGE_WARM_TARGET {
                    state.next_purge_at = LARGE_WARM_BUDGET;
                    true
                } else if round + 1 == MAX_PURGE_ROUNDS {
                    state.next_purge_at = state.warm_free_bytes.saturating_add(LARGE_WARM_STEP);
                    true
                } else {
                    false
                }
            };
            if done {
                return;
            }
        }
    }

    /// Shrinks a live large extent `[at, at + old_size)` in place to `new_size` (`< old_size`),
    /// releasing `[at + new_size, at + old_size)` back to the coalescing/purgeable heap.
    fn large_shrink_in_place(&self, at: usize, old_size: usize, new_size: usize) -> Result<(), Refused> {
        let tag = self.region.tag();
        let excess_start = at + new_size;
        let excess_len = old_size - new_size;
        loop {
            let mut need_nodes = false;
            let should_purge = {
                let _held = self.large.0.lock(tag);
                // SAFETY: `self.large.0.held` is held exclusively.
                let state = unsafe { &mut *self.large.0.state.get() };
                // `live_blocks` stays unchanged while splitting the tail needs at most 1 descriptor.
                if !state.has_node_capacity(1) {
                    need_nodes = true;
                    false
                } else {
                    state.insert_coalesced(excess_start, excess_len, 0, &self.large.0.carved);
                    state.warm_free_bytes >= state.next_purge_at && (state.warm_mask & PURGE_BIN_MASK) != 0
                }
            };
            if need_nodes {
                self.grow_large_nodes(1)?;
                continue;
            }
            if should_purge {
                self.purge_large_warm();
            }
            return Ok(());
        }
    }

    /// Attempts to extend a live large extent `[at, at + old_size)` in place to `new_size`
    /// (`> old_size`) by advancing `large.carved` or consuming adjacent trailing free neighbor(s).
    /// Returns `Ok(true)` if extended in place, `Ok(false)` if the caller must move.
    fn large_try_grow_in_place(&self, at: usize, old_size: usize, new_size: usize) -> Result<bool, Refused> {
        let tag = self.region.tag();
        let old_end = at + old_size;
        let extra = new_size - old_size;
        let Some(new_end) = at.checked_add(new_size) else { return Ok(false) };

        loop {
            let mut need_ensure_end = 0usize;
            let mut need_nodes = false;
            // At most one purged piece (since two adjacent same-state extents always coalesce)
            // and at most one warm piece (recorded for exact rollback if `reuse` ever fails).
            let mut purged_piece: Option<(usize, usize)> = None;
            let mut warm_piece: Option<(usize, usize)> = None;
            let mut carved_added: Option<(usize, usize)> = None;
            let mut retained_nodes: [u32; 3] = [NONE_NODE; 3];
            let mut retained_count: usize = 0;
            let mut extended = false;

            {
                let _held = self.large.0.lock(tag);
                // SAFETY: `self.large.0.held` is held exclusively.
                let state = unsafe { &mut *self.large.0.state.get() };
                // Detached neighbors supply their own rollback slots. At most one extra slot
                // is needed for either a split remainder or the newly carved piece.
                if !state.has_node_capacity(2) {
                    need_nodes = true;
                } else if old_end == state.carved {
                    // Block sits directly at the reservation tail.
                    if new_end > self.large_region.reserved() {
                        return Ok(false);
                    }
                    if new_end <= self.large_region.committed() {
                        state.carved = new_end;
                        self.large.0.carved.store(new_end, Ordering::Release);
                        extended = true;
                    } else {
                        need_ensure_end = new_end;
                    }
                } else if let Some(n1_idx) = state.avl_find_by_start(old_end) {
                    let n1 = state.node(n1_idx);
                    if n1.len >= extra {
                        // Single trailing free neighbor covers the entire growth.
                        state.detach_extent(n1_idx);
                        if n1.purged != 0 {
                            retained_nodes[0] = n1_idx;
                            retained_count = 1;
                            purged_piece = Some((old_end, extra));
                        } else {
                            state.free_node(n1_idx);
                        }
                        if n1.len > extra {
                            state.insert_extent(new_end, n1.len - extra, n1.purged);
                        }
                        extended = true;
                    } else if n1.start + n1.len == state.carved {
                        // Trailing free neighbor reaches `state.carved`: consume it + carve remainder.
                        if new_end > self.large_region.reserved() {
                            return Ok(false);
                        }
                        if new_end <= self.large_region.committed() {
                            let prev_carved = state.carved;
                            state.detach_extent(n1_idx);
                            state.carved = new_end;
                            self.large.0.carved.store(new_end, Ordering::Release);
                            if n1.purged != 0 {
                                retained_nodes[0] = n1_idx;
                                retained_count = 1;
                                purged_piece = Some((n1.start, n1.len));
                                carved_added = Some((prev_carved, new_end - prev_carved));
                            } else {
                                state.free_node(n1_idx);
                            }
                            extended = true;
                        } else {
                            need_ensure_end = new_end;
                        }
                    } else if let Some(n2_idx) = state.avl_find_by_start(n1.start + n1.len) {
                        let n2 = state.node(n2_idx);
                        debug_assert!(n1.purged != n2.purged, "same-state adjacent extents must have coalesced");
                        let combined = n1.len + n2.len;
                        if combined >= extra {
                            let take2 = extra - n1.len;
                            state.detach_extent(n1_idx);
                            state.detach_extent(n2_idx);
                            retained_nodes[0] = n1_idx;
                            retained_nodes[1] = n2_idx;
                            retained_count = 2;
                            if n2.len > take2 {
                                state.insert_extent(n2.start + take2, n2.len - take2, n2.purged);
                            }
                            if n1.purged != 0 {
                                purged_piece = Some((n1.start, n1.len));
                                warm_piece = Some((n2.start, take2));
                            } else {
                                warm_piece = Some((n1.start, n1.len));
                                purged_piece = Some((n2.start, take2));
                            }
                            extended = true;
                        } else if n2.start + n2.len == state.carved && new_end <= self.large_region.reserved() {
                            if new_end <= self.large_region.committed() {
                                let prev_carved = state.carved;
                                state.detach_extent(n1_idx);
                                state.detach_extent(n2_idx);
                                retained_nodes[0] = n1_idx;
                                retained_nodes[1] = n2_idx;
                                retained_count = 2;
                                state.carved = new_end;
                                self.large.0.carved.store(new_end, Ordering::Release);
                                if n1.purged != 0 {
                                    purged_piece = Some((n1.start, n1.len));
                                    warm_piece = Some((n2.start, n2.len));
                                } else {
                                    warm_piece = Some((n1.start, n1.len));
                                    purged_piece = Some((n2.start, n2.len));
                                }
                                carved_added = Some((prev_carved, new_end - prev_carved));
                                extended = true;
                            } else {
                                need_ensure_end = new_end;
                            }
                        }
                    }
                }
                if carved_added.is_some() {
                    retained_nodes[retained_count] = state.alloc_node();
                    retained_count += 1;
                }
            }

            if need_nodes {
                self.grow_large_nodes(2)?;
                continue;
            }

            if need_ensure_end != 0 {
                if self.large_region.ensure(need_ensure_end).is_err() {
                    // Not refused here: the move path allocates and records any refusal.
                    return Ok(false);
                }
                continue;
            }

            if !extended {
                return Ok(false);
            }

            if let Some((p_start, p_len)) = purged_piece {
                let result = self.large_region.reuse(p_start, p_len);
                let _held = self.large.0.lock(tag);
                // SAFETY: `self.large.0.held` is held exclusively.
                let state = unsafe { &mut *self.large.0.state.get() };
                let retained = &retained_nodes[..retained_count];
                if let Err(err) = result {
                    state.rollback_grow_in_place(
                        retained, (p_start, p_len), warm_piece, carved_added, &self.large.0.carved,
                    );
                    return Err(Refused::of_mem(&err, p_len));
                }
                for &idx in retained {
                    state.free_node(idx);
                }
                self.large.0.purged_bytes.fetch_sub(p_len, Ordering::Relaxed);
                crate::tag::purged_sub(p_len);
            }
            return Ok(true);
        }
    }

    /// Moves the carved part's end from the end of the block at `at` (`old` bytes long) to
    /// `new` bytes after `at`, if that block ends it and the reservation has the room: the block
    /// resized in place. `false` when it is not the last block or there is no room.
    fn resize_last(&self, at: usize, old: usize, new: usize) -> bool {
        let (old_end, Some(new_end)) = (at + old, at.checked_add(new)) else { return false };
        if new_end > self.region.reserved() || self.carved.0.load(Ordering::Acquire) != old_end {
            return false;
        }
        if self.region.ensure(new_end).is_err() {
            // Not refused here: the move that follows takes its own block, and names a refusal.
            return false;
        }
        self.carved.0.compare_exchange(old_end, new_end, Ordering::AcqRel, Ordering::Relaxed).is_ok()
    }

    #[inline]
    fn adjust_live_bytes(&self, old_size: usize, new_size: usize) {
        let shard = self.shard(thread_shard());
        if new_size >= old_size {
            shard
                .live_bytes
                .fetch_add(isize::try_from(new_size - old_size).unwrap_or(0), Ordering::Relaxed);
        } else {
            shard
                .live_bytes
                .fetch_sub(isize::try_from(old_size - new_size).unwrap_or(0), Ordering::Relaxed);
        }
    }

    /// [`Allocator::grow`] and [`Allocator::shrink`]: in place when the small class stays or ends
    /// `carved`, or when a large extent keeps its size, shrinks its tail, or extends into a
    /// trailing free neighbor / reservation tail; else moved, its first `kept` bytes copied.
    ///
    /// # Safety
    ///
    /// The caller's contract for `grow` or `shrink`.
    unsafe fn resize(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let from_route = self.route_of_block(old);
        let to_route = route_layout(new).map_err(|why| self.refuse(why))?;

        match (from_route, to_route) {
            (LayoutRoute::Small(from), LayoutRoute::Small(to)) => {
                let at = self.small_block_at(ptr);
                let stays = to == from
                    || (crate::align::is_aligned(at, class_align(to))
                        && self.resize_last(at, class_size(from), class_size(to)));
                if stays {
                    self.adjust_live_bytes(old.size(), new.size());
                    return Ok(NonNull::slice_from_raw_parts(ptr, new.size()));
                }
            }
            (
                LayoutRoute::Large { size: old_size, .. },
                LayoutRoute::Large { size: new_size, align: new_align },
            ) => {
                let at = self.large_block_at(ptr);
                if crate::align::is_aligned(at, new_align) {
                    if new_size == old_size {
                        self.adjust_live_bytes(old.size(), new.size());
                        return Ok(NonNull::slice_from_raw_parts(ptr, new.size()));
                    }
                    if new_size < old_size {
                        self.large_shrink_in_place(at, old_size, new_size).map_err(|why| self.refuse(why))?;
                        self.adjust_live_bytes(old.size(), new.size());
                        return Ok(NonNull::slice_from_raw_parts(ptr, new.size()));
                    }
                    if self
                        .large_try_grow_in_place(at, old_size, new_size)
                        .map_err(|why| self.refuse(why))?
                    {
                        self.adjust_live_bytes(old.size(), new.size());
                        return Ok(NonNull::slice_from_raw_parts(ptr, new.size()));
                    }
                }
            }
            (LayoutRoute::Small(_), LayoutRoute::Large { .. })
            | (LayoutRoute::Large { .. }, LayoutRoute::Small(_)) => {}
        }

        let moved = self.allocate(new)?;
        let kept = old.size().min(new.size());
        // SAFETY: `ptr` is live for `old.size()` bytes (the caller's contract) and `moved` was
        // just given for `new.size()`; `kept` is at most both, and the blocks are distinct (one
        // live, one just taken).
        unsafe { ptr::copy_nonoverlapping(ptr.as_ptr(), moved.cast::<u8>().as_ptr(), kept) };
        // SAFETY: `ptr` is a live block of this root made with `old` (the caller's contract),
        // its bytes now copied, and no longer used.
        unsafe { self.deallocate(ptr, old) };
        Ok(moved)
    }

    /// Test-only invariant oracle verifying the AVL tree, segregated warm/cold bins, non-overlap,
    /// coalescing of same-state neighbors, node freelist balance, and exact byte conservation.
    #[cfg(test)]
    pub(crate) fn verify_large_invariants(&self) {
        let _held = self.large.0.lock(self.region.tag());
        // SAFETY: `self.large.0.held` is held exclusively.
        let state = unsafe { &*self.large.0.state.get() };

        // 1. Walk AVL tree in-order: verify parent pointers, heights, AVL balance, strict
        //    non-overlap, coalescing of same-state neighbors, and sum warm/cold bytes.
        fn walk(
            state: &LargeState,
            idx: u32,
            expected_parent: u32,
            prev: &mut Option<(usize, usize, u8)>,
            count: &mut u32,
            warm_bytes: &mut usize,
            cold_bytes: &mut usize,
        ) -> u8 {
            if idx == NONE_NODE {
                return 0;
            }
            let n = state.node(idx);
            assert_eq!(n.in_use, 1, "active AVL node {idx} must have in_use=1");
            assert_eq!(n.parent, expected_parent, "AVL node {idx} parent mismatch");
            assert!(n.len > 0 && n.start + n.len <= state.carved, "extent out of carved bounds");
            let hl = walk(state, n.left, idx, prev, count, warm_bytes, cold_bytes);
            if let Some((p_start, p_len, p_purged)) = *prev {
                assert!(
                    p_start + p_len <= n.start,
                    "overlapping extents [{p_start}..{}) and [{}..{})",
                    p_start + p_len,
                    n.start,
                    n.start + n.len
                );
                if p_start + p_len == n.start {
                    assert_ne!(
                        p_purged, n.purged,
                        "adjacent same-state extents [{p_start}..{}) and [{}..{}) failed to coalesce",
                        p_start + p_len,
                        n.start,
                        n.start + n.len
                    );
                }
            }
            *prev = Some((n.start, n.len, n.purged));
            *count += 1;
            if n.purged == 0 {
                *warm_bytes += n.len;
            } else {
                *cold_bytes += n.len;
            }
            let hr = walk(state, n.right, idx, prev, count, warm_bytes, cold_bytes);
            let bf = i32::from(hl) - i32::from(hr);
            assert!((-1..=1).contains(&bf), "AVL node {idx} unbalanced: bf={bf}");
            let h = 1 + hl.max(hr);
            assert_eq!(n.height, h, "AVL node {idx} height mismatch");
            h
        }

        let mut prev = None;
        let mut avl_count = 0u32;
        let mut avl_warm = 0usize;
        let mut avl_cold = 0usize;
        walk(state, state.avl_root, NONE_NODE, &mut prev, &mut avl_count, &mut avl_warm, &mut avl_cold);
        assert_eq!(avl_count, state.free_extents, "AVL node count mismatch");
        assert_eq!(avl_warm, state.warm_free_bytes, "warm_free_bytes mismatch");
        assert_eq!(avl_cold, state.cold_free_bytes, "cold_free_bytes mismatch");
        assert_eq!(
            avl_cold,
            self.large.0.purged_bytes.load(Ordering::Acquire),
            "purged_bytes atomic mismatch"
        );
        assert_eq!(state.carved, self.large.0.carved.load(Ordering::Acquire), "large carved mirror mismatch");

        // 2. Verify warm & cold size-bin doubly-linked lists and bitmasks match the AVL tree.
        let mut bin_count = 0u32;
        let mut bin_warm = 0usize;
        let mut bin_cold = 0usize;
        for b in 0..LARGE_BINS {
            let w_head = state.warm_heads[b];
            assert_eq!((state.warm_mask >> b) & 1 == 1, w_head != NONE_NODE, "warm_mask bit {b}");
            let mut cur = w_head;
            let mut prev_idx = NONE_NODE;
            while cur != NONE_NODE {
                let n = state.node(cur);
                assert_eq!(n.in_use, 1);
                assert_eq!(n.purged, 0);
                assert_eq!(n.bin as usize, b);
                assert_eq!(large_bin_of(n.len), b);
                assert_eq!(n.bin_prev, prev_idx);
                bin_warm += n.len;
                bin_count += 1;
                prev_idx = cur;
                cur = n.bin_next;
            }

            let c_head = state.cold_heads[b];
            assert_eq!((state.cold_mask >> b) & 1 == 1, c_head != NONE_NODE, "cold_mask bit {b}");
            let mut cur = c_head;
            let mut prev_idx = NONE_NODE;
            while cur != NONE_NODE {
                let n = state.node(cur);
                assert_eq!(n.in_use, 1);
                assert_eq!(n.purged, 1);
                assert_eq!(n.bin as usize, b);
                assert_eq!(large_bin_of(n.len), b);
                assert_eq!(n.bin_prev, prev_idx);
                bin_cold += n.len;
                bin_count += 1;
                prev_idx = cur;
                cur = n.bin_next;
            }
        }
        assert_eq!(bin_count, state.free_extents, "bin node count mismatch");
        assert_eq!(bin_warm, state.warm_free_bytes, "bin warm bytes mismatch");
        assert_eq!(bin_cold, state.cold_free_bytes, "bin cold bytes mismatch");

        // 3. Verify descriptor freelist conservation: `free_extents + free_nodes == node_cap`
        //    and `free_nodes >= live_blocks`.
        assert!(state.free_nodes >= state.live_blocks, "free_nodes < live_blocks invariant violated");
        assert_eq!(
            state.free_extents + state.free_nodes,
            state.node_cap,
            "descriptor conservation violated"
        );
    }

    /// Test-only snapshot of large-heap telemetry: `(carved, warm_free_bytes, cold_free_bytes, free_extents)`.
    #[cfg(test)]
    pub(crate) fn large_stats(&self) -> (usize, usize, usize, u32) {
        let _held = self.large.0.lock(self.region.tag());
        // SAFETY: `self.large.0.held` is held exclusively.
        let state = unsafe { &*self.large.0.state.get() };
        (state.carved, state.warm_free_bytes, state.cold_free_bytes, state.free_extents)
    }
}

// SAFETY: a block given is either `[at, at + class_size)` in `self.region` (small/medium) or
// `[at, at + page_rounded_size)` in `self.large_region` (large). Carves are disjoint (CAS on
// `self.carved` or serialized under `LargeHeap::held`), free blocks live on one list/tree once,
// purged large extents are detached before `purge_batch` and re-activated with `Region::reuse`
// before hand-out, and every returned pointer is committed and aligned to `layout.align()` (up to
// `MAX_ALIGN`). Every deallocate/resize routes by `layout` back to the exact allocator that
// produced it. Both reservations stay mapped until the root drops, which no handle outlives.
unsafe impl Allocator for Root {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let route = route_layout(layout).map_err(|why| self.refuse(why))?;
        let shard_idx = thread_shard();
        let shard = self.shard(shard_idx);
        let shared = self.is_shared(shard_idx);
        let ptr = match route {
            LayoutRoute::Small(class) => {
                let at = if class < LOCAL_CLASSES {
                    self.alloc_small(shard_idx, shard, class, shared).map_err(|why| self.refuse(why))?
                } else {
                    match self.pop(class) {
                        Some(at) => at,
                        None => self.carve(class).map_err(|why| self.refuse(why))?,
                    }
                };
                self.region.at(at)
            }
            LayoutRoute::Large { size, align } => {
                let at = self.large_alloc(size, align).map_err(|why| self.refuse(why))?;
                self.large_region.at(at)
            }
        };
        shard.live_blocks.fetch_add(1, Ordering::Relaxed);
        shard.live_bytes.fetch_add(isize::try_from(layout.size()).unwrap_or(0), Ordering::Relaxed);
        shard.allocations.fetch_add(1, Ordering::Relaxed);
        Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        let route = self.route_of_block(layout);
        let shard_idx = thread_shard();
        let shard = self.shard(shard_idx);
        match route {
            LayoutRoute::Small(class) => {
                let at = self.small_block_at(ptr);
                shard.live_blocks.fetch_sub(1, Ordering::Relaxed);
                shard.live_bytes.fetch_sub(isize::try_from(layout.size()).unwrap_or(0), Ordering::Relaxed);
                let shared = self.is_shared(shard_idx);
                // Uncarve the last block when single-threaded (preserves exact stack-like uncarving
                // and in-place Vec growth) or for medium classes (`> 4 KiB`); in multi-threaded
                // small-class mode skip the global `carved` CAS and return to the shard magazine.
                if !shared || class >= LOCAL_CLASSES {
                    let end = at + class_size(class);
                    if self.carved.0.compare_exchange(end, at, Ordering::AcqRel, Ordering::Relaxed).is_ok() {
                        return;
                    }
                }
                if class < LOCAL_CLASSES {
                    self.push_local(shard, class, at);
                } else {
                    self.push(class, at);
                }
            }
            LayoutRoute::Large { size, .. } => {
                let at = self.large_block_at(ptr);
                shard.live_blocks.fetch_sub(1, Ordering::Relaxed);
                shard.live_bytes.fetch_sub(isize::try_from(layout.size()).unwrap_or(0), Ordering::Relaxed);
                self.large_dealloc(at, size);
            }
        }
    }

    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract for `grow`, passed on.
        unsafe { self.resize(ptr, old, new) }
    }

    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract for `shrink`, passed on.
        unsafe { self.resize(ptr, old, new) }
    }
}

// SAFETY: `#[repr(C)]` with the header its first field, made by `Header::of::<Root>()` in
// `Root::new`, the only constructor, and never written after (the field is private).
unsafe impl Headed for Root {}

impl<'a> blaze_own::Provide<'a, blaze_own::Alloc<'a>> for Root {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Alloc<'a> {
        blaze_own::Alloc::of(self)
    }
}

impl<'a> blaze_own::Provide<'a, blaze_own::SharedAlloc<'a>> for Root {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::SharedAlloc<'a> {
        blaze_own::SharedAlloc::of(self)
    }
}

// Sound under `min_specialization`: a concrete type (blaze-own spec.rs's notes).
impl Describe for Root {
    /// Its last refusal for want of room: its bound the reservation, its use the carved bytes.
    /// A commit the kernel refused or a size past its classes is no exhaustion: `None` here,
    /// named by [`Root::refused_why`].
    fn refusal(&self) -> Option<Full> {
        if self.refusal.0.kind.load(Ordering::Acquire) != Refused::EXHAUSTED {
            return None;
        }
        let wanted = self.refusal.0.wanted.load(Ordering::Relaxed);
        let used =
            self.carved.0.load(Ordering::Acquire) + self.large.0.carved.load(Ordering::Acquire);
        Some(Full { who: self.who, bound: self.total_reserved(), used, wanted })
    }

    /// Its name, where it was made and its parent.
    fn who(&self) -> Option<Who> {
        Some(self.who)
    }
}

impl Describe for &Root {
    fn refusal(&self) -> Option<Full> {
        Describe::refusal(*self)
    }

    fn who(&self) -> Option<Who> {
        Describe::who(*self)
    }
}

impl Drop for Root {
    fn drop(&mut self) {
        self.check_live_at_end("dropped");
        let purged = *self.large.0.purged_bytes.get_mut();
        if purged != 0 {
            *self.large.0.purged_bytes.get_mut() = 0;
            crate::tag::purged_sub(purged);
        }
        // The regions (`region`, `large_region`, and `large.meta`), dropped after this, give every
        // page back to the kernel.
    }
}

impl fmt::Debug for Root {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Root").field("tag", &self.region.tag()).field("used", &self.used()).finish()
    }
}

/// Thread-safe bump-style arena backed by a [`Root`] with [`LiveAtDrop::Freed`].
/// Heap-allocate in a [`blaze_own::Box`] before calling [`blaze_own::Bump::of`] so its
/// [`Header`] stays at a fixed address and never occupies a worker stack.
#[blaze::bump_alloc]
#[repr(C)]
pub struct SharedBump {
    header: Header,
    root: Root,
}

impl SharedBump {
    /// A ROOT constructor, as [`Root::new`]'s: inside a task, take a share of its frame
    /// instead (`Frame::shared_child`), so the arena's bound is a part of the task's.
    #[track_caller]
    pub fn new(reserve: usize, tag: Tag) -> Result<Self, MemError> {
        let root = Root::new(RootOpts { reserve, tag, live_at_drop: LiveAtDrop::Freed })?;
        Ok(Self { header: Header::of::<SharedBump>(), root })
    }

    /// An arena that is `who`, reserving the `reserve` bytes its parent granted it.
    pub(crate) fn new_as(reserve: usize, tag: Tag, who: Who) -> Result<Self, MemError> {
        let root = Root::new_as(RootOpts { reserve, tag, live_at_drop: LiveAtDrop::Freed }, who)?;
        Ok(Self { header: Header::of::<SharedBump>(), root })
    }

    /// The kind of its last refusal ([`Root::refused_why`]); `None` if none was. Its
    /// exhaustion with who it is: [`Describe::refusal`].
    pub fn refused_why(&self) -> Option<MemError> {
        self.root.refused_why()
    }

    /// The arena as one, for blaze-own's arena containers: what they hold lives while it is
    /// borrowed (its root frees in bulk at its drop).
    #[inline]
    pub fn arena(&self) -> blaze_own::Arena<'_> {
        blaze_own::Arena::of_frame(self)
    }
}

// Sound under `min_specialization`: a concrete type.
impl Describe for SharedBump {
    fn refusal(&self) -> Option<Full> {
        Describe::refusal(&self.root)
    }

    /// Its root's: the name, place and parent it was made with.
    fn who(&self) -> Option<Who> {
        Describe::who(&self.root)
    }
}

impl Describe for &SharedBump {
    fn refusal(&self) -> Option<Full> {
        Describe::refusal(*self)
    }

    fn who(&self) -> Option<Who> {
        Describe::who(*self)
    }
}

// SAFETY: every method delegates directly to `Root`'s `Allocator` implementation.
unsafe impl Allocator for SharedBump {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.root.allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.root.allocate_zeroed(layout)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: caller's contract, forwarded to `self.root`.
        unsafe { self.root.deallocate(ptr, layout) }
    }

    #[inline]
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: caller's contract, forwarded to `self.root`.
        unsafe { self.root.grow(ptr, old, new) }
    }

    #[inline]
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: caller's contract, forwarded to `self.root`.
        unsafe { self.root.grow_zeroed(ptr, old, new) }
    }

    #[inline]
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: caller's contract, forwarded to `self.root`.
        unsafe { self.root.shrink(ptr, old, new) }
    }
}

// SAFETY: `#[repr(C)]` with `header: Header::of::<SharedBump>()` as its first field, immutable
// after construction.
unsafe impl Headed for SharedBump {}

impl<'a> blaze_own::Provide<'a, blaze_own::Alloc<'a>> for SharedBump {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Alloc<'a> {
        blaze_own::Alloc::of(self)
    }
}

impl<'a> blaze_own::Provide<'a, blaze_own::Bump<'a>> for SharedBump {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Bump<'a> {
        blaze_own::Bump::of(self)
    }
}

impl<'a> blaze_own::Provide<'a, blaze_own::Arena<'a>> for SharedBump {
    #[inline(always)]
    fn provide(&'a self) -> blaze_own::Arena<'a> {
        self.arena()
    }
}

// SAFETY: `self.root` is created with `LiveAtDrop::Freed`, so every frozen bump allocation is
// reclaimed in bulk when `SharedBump` drops.
unsafe impl blaze_own::BumpAlloc for SharedBump {}

#[cfg(all(test, not(blaze_check)))]
mod tests {
    use super::*;

    #[test]
    fn grow_rollback_keeps_three_slots_across_concurrent_carve() {
        const UNIT: usize = 64 << 10;
        let mut nodes = [ExtentNode::EMPTY; 5];
        let mut state = LargeState::empty();
        state.meta_base = NonNull::new(nodes.as_mut_ptr());
        state.node_cap = u32::try_from(nodes.len()).expect("small metadata array");
        for idx in 0..state.node_cap {
            state.free_node(idx);
        }
        state.live_blocks = 1;
        state.carved = 3 * UNIT;
        state.insert_extent(UNIT, UNIT, 0);
        state.insert_extent(2 * UNIT, UNIT, 1);
        assert!(state.has_node_capacity(2));

        let first = state.avl_find_by_start(UNIT).expect("warm neighbor");
        let second = state.avl_find_by_start(2 * UNIT).expect("purged neighbor");
        let warm = state.detach_extent(first);
        let cold = state.detach_extent(second);
        let retained = [first, second, state.alloc_node()];
        let new_end = 4 * UNIT;
        state.carved = new_end;

        // Another allocation consumes the last spare slot's capacity while reuse is unlocked.
        state.carved += UNIT;
        state.live_blocks += 1;
        assert_eq!(state.free_nodes, state.live_blocks);
        assert!(state.carved > new_end);
        let carved = AtomicUsize::new(state.carved);
        state.rollback_grow_in_place(
            &retained,
            (cold.start, cold.len),
            Some((warm.start, warm.len)),
            Some((3 * UNIT, UNIT)),
            &carved,
        );
        assert_eq!(state.free_nodes, state.live_blocks);
        assert_eq!(state.free_extents + state.free_nodes, state.node_cap);
        assert_eq!(state.free_extents, 3);
        assert_eq!((state.warm_free_bytes, state.cold_free_bytes), (2 * UNIT, UNIT));
        assert_eq!((state.carved, carved.load(Ordering::Acquire)), (5 * UNIT, 5 * UNIT));
        for (start, flag) in [(UNIT, 0), (2 * UNIT, 1), (3 * UNIT, 0)] {
            let node = state.node(state.avl_find_by_start(start).expect("restored piece"));
            assert_eq!((node.len, node.purged), (UNIT, flag));
        }
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn grow_releases_all_slots_after_reusing_purged_neighbor() {
        let root = Root::new(RootOpts {
            reserve: 4 * LARGE_WARM_BUDGET,
            tag: Tag::Other,
            live_at_drop: LiveAtDrop::Refused,
        })
        .expect("root");
        let unit = 64 << 10;
        let at = root.large_alloc(unit, unit).expect("live block");
        let warm = root.large_alloc(unit, unit).expect("warm neighbor");
        let cold = root.large_alloc(LARGE_WARM_BUDGET, unit).expect("purgeable neighbor");
        let pin = root.large_alloc(unit, unit).expect("pin");
        root.large_dealloc(cold, LARGE_WARM_BUDGET);
        assert_eq!(root.purged(), LARGE_WARM_BUDGET);
        root.large_dealloc(warm, unit);
        root.large_dealloc(pin, unit);
        root.verify_large_invariants();

        // Consume both neighbors and carve the former pin, retaining all three slots.
        let new_size = 3 * unit + LARGE_WARM_BUDGET;
        assert_eq!(root.large_try_grow_in_place(at, unit, new_size), Ok(true));
        assert_eq!(root.large_stats(), (new_size, 0, 0, 0));
        root.verify_large_invariants();
        root.large_dealloc(at, new_size);
        root.verify_large_invariants();
    }
}

#[cfg(test)]
mod magazine_tests {
    use core::alloc::{Allocator, Layout};
    use std::{sync::mpsc, thread};

    use super::{LiveAtDrop, Root, RootOpts, SHARDS, Shard, Tag};

    #[test]
    fn root_sharded_magazines_multithread_alloc_cross_free_and_drop() {
        assert_eq!(SHARDS, 128);
        assert_eq!(align_of::<Shard>(), 128);
        assert!(size_of::<Root>() <= 64 << 10);

        let root = Root::new(RootOpts::TEST).expect("test root");
        let shared = root.shared();
        const WORKERS: usize = 16;
        const ITERS: usize = 256;

        // 1. Concurrent small-class churn triggering batch carve, magazine flush (>=64), and refill.
        thread::scope(|scope| {
            for tid in 0..WORKERS {
                scope.spawn(move || {
                    let mut held: blaze_own::Vec<(core::ptr::NonNull<u8>, Layout, u8), _> =
                        blaze_own::Vec::with_capacity_in(96, shared);
                    for round in 0..5usize {
                        let sz = [16usize, 64, 256, 512, 1024, 2048, 4096][(tid + round) % 7];
                        let layout = Layout::from_size_align(sz, 16).expect("layout");
                        for i in 0..96usize {
                            let ptr = shared.allocate(layout).expect("alloc").cast::<u8>();
                            let fill = u8::try_from((tid.wrapping_add(i).wrapping_add(round)) & 0xff).unwrap_or(0);
                            // SAFETY: `ptr` is uniquely owned and `sz` bytes long.
                            unsafe { core::ptr::write_bytes(ptr.as_ptr(), fill, sz) };
                            held.push((ptr, layout, fill));
                        }
                        for (ptr, layout, fill) in held.drain(..) {
                            // SAFETY: `ptr` is still live with `layout.size()` initialized bytes.
                            let bytes = unsafe { core::slice::from_raw_parts(ptr.as_ptr(), layout.size()) };
                            assert!(bytes.iter().all(|&b| b == fill), "data integrity on thread {tid}");
                            // SAFETY: `ptr` was allocated from `shared` with `layout`.
                            unsafe { shared.deallocate(ptr, layout) };
                        }
                    }
                    // Also churn short-lived allocations.
                    let small = Layout::from_size_align(48, 16).expect("layout");
                    for _ in 0..ITERS {
                        let ptr = shared.allocate(small).expect("alloc").cast::<u8>();
                        // SAFETY: allocated above with `small`.
                        unsafe { shared.deallocate(ptr, small) };
                    }
                });
            }
        });

        let mid = root.used();
        assert_eq!((mid.live_blocks, mid.live_bytes), (0, 0), "after churn: {mid:?}");
        assert!(mid.allocations >= WORKERS * (5 * 96 + ITERS));

        // 2. Cross-thread alloc -> free verifies signed per-shard deltas sum to exact zero.
        let (tx, rx) = mpsc::channel::<(usize, Layout)>();
        thread::scope(|scope| {
            let producer = scope.spawn(move || {
                let layout = Layout::from_size_align(64, 16).expect("layout");
                for i in 0..200u8 {
                    let ptr = shared.allocate(layout).expect("alloc").cast::<u8>();
                    // SAFETY: live 64-byte block owned by producer until sent.
                    unsafe { core::ptr::write_bytes(ptr.as_ptr(), i, 64) };
                    tx.send((ptr.addr().get(), layout)).expect("send");
                }
            });
            let consumer = scope.spawn(move || {
                for (expected, (addr, layout)) in rx.into_iter().enumerate() {
                    let ptr = core::ptr::NonNull::new(core::ptr::with_exposed_provenance_mut::<u8>(addr))
                        .expect("non-null");
                    let byte = u8::try_from(expected & 0xff).unwrap_or(0);
                    // SAFETY: received unique ownership from producer.
                    let slice = unsafe { core::slice::from_raw_parts(ptr.as_ptr(), layout.size()) };
                    assert!(slice.iter().all(|&b| b == byte));
                    // SAFETY: allocated from `shared` with `layout`.
                    unsafe { shared.deallocate(ptr, layout) };
                }
            });
            producer.join().expect("producer");
            consumer.join().expect("consumer");
        });

        let end = root.used();
        assert_eq!((end.live_blocks, end.live_bytes), (0, 0), "after cross-thread free: {end:?}");
        drop(root);

        // 3. Dropping a second Root while threads are still alive succeeds with zero TLS races.
        let root2 = Root::new(RootOpts {
            reserve: 2 << 20,
            tag: Tag::Other,
            live_at_drop: LiveAtDrop::Refused,
        })
        .expect("root2");
        let l = Layout::from_size_align(64, 16).expect("layout");
        let p = root2.alloc().allocate(l).expect("alloc").cast::<u8>();
        // SAFETY: live block from `root2`.
        unsafe { root2.alloc().deallocate(p, l) };
        drop(root2);
    }
}
