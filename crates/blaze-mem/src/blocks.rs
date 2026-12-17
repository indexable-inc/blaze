//! Blocks in size classes, without the global allocator: for tables made and dropped whole
//! that grow by a new table twice the last (a solver cache's chunks, shards and probe tables:
//! [`take`], [`Slice`]), and for values that outlive every request and die one by one (a
//! parsed tree, a file's bytes, a token tree kept as a query's result: [`Kept`], the allocator
//! of their lifetime).
//!
//! A size class reserves its own region the first time a block of it is taken
//! ([`CLASS_BYTES`] of address space, nothing committed) and carves it in order; a block given
//! back goes on its class's stack and is the next one taken there, already backed by
//! pages. Pages go back to the kernel under a bound while the reservation stays mapped
//! ([`Region::purge`], [`Region::reuse`]):
//!
//! - A block of at least [`AT_ONCE`] gives its pages back as it is given, onto the class's
//!   cold stack.
//! - A smaller block stays warm, pages and all, until the class's warm bytes pass [`KEEP`].
//!   Then the giver trims: it takes warm blocks off in steps of [`TRIM_STEP`], down to half of
//!   [`KEEP`] or [`TRIM_FUEL`] steps, sorts them all, gives back every page that runs of
//!   adjacent blocks cover whole (batched through [`Region::purge_batch`]), and moves those
//!   blocks to the cold stack; blocks that cover no whole page stay warm, and the next trim
//!   waits for another half [`KEEP`] of frees.
//! - A take pops a warm block first, then a cold one (made the process's again first: macOS
//!   counts its pages back, Windows commits them), then carves.
//!
//! What each class holds, has given back and keeps shows in [`snapshot`]; the counts a block
//! moves between are gathered per thread ([`GATHER`]), in the thread-local that gathers its
//! tags' counts (`tag::Gathered`), and folded into the class's at a step, so a kept value's
//! warm take or give writes no shared line but the stack's and its tag's live bytes, and
//! reaches its thread-local once.
//!
//! The classes are 64 B and up, [`STEPS`] to each doubling (64, 80, 96, 112, 128, 160, ...:
//! a block wastes at most a fifth of itself, about a tenth on average, where power-of-two
//! classes waste up to half and about 30% on average), one class of each power of two among
//! them. On a 32-bit target (wasm32), where a reservation is memory taken whole, the classes
//! are the powers of two alone, so fewer of them are made.
//!
//! A block is aligned to the largest power of two that divides its class's size, up to a page:
//! a class's region is page-aligned and its blocks are multiples of the size apart. A take
//! asking for more alignment than a class has gets the next class that has it (a power of two
//! has all it asks for, up to a page). A newly carved block is zero, as the kernel makes fresh
//! pages; a recycled one holds what its last owner left, and is cleared only for a caller that
//! asks ([`Fill::Zeroed`]).
//!
//! Warm takes serialize pops per stack. A warm give pushes with a compare-and-swap.
//! Carving commits the block and its link before claiming the index by compare-and-swap.

use core::{fmt, marker::PhantomData, mem, ops::Deref, ptr::NonNull};
// The classes and a class's scratch region are made once for the process (a class is a
// process-wide reservation, the allocator's own definition): blaze-own's spinning once-cell,
// as `sync::Once`.
use crate::sync::{Once, once, once_value};

// The class's counts are `core`'s atomics even under `cfg(blaze_check)`, as tag's lines are:
// process-wide counters every test shares, which a model execution would reset.
use core::sync::atomic::{AtomicBool, AtomicI64, AtomicU64};


use crate::{
    MemError, Region, Tag,
    stack::{LinkTable, Links, NONE, Stack},
    sync::atomic::{AtomicU32, Ordering},
    tag,
};

/// The address space a size class reserves: 16 GB, free on a 64-bit machine even for every
/// class at once (about 1.8 TB of the 128 TB user space; only the classes used are made).
#[cfg(target_pointer_width = "64")]
pub const CLASS_BYTES: usize = 16 << 30;

/// On a 32-bit target (wasm32) a reservation is memory taken whole, so a class reserves 8 MB,
/// and only the classes used are made.
#[cfg(not(target_pointer_width = "64"))]
pub const CLASS_BYTES: usize = 8 << 20;

/// Classes to each doubling of size, as a power of two: four on a 64-bit target.
#[cfg(target_pointer_width = "64")]
const STEP_BITS: u32 = 2;

/// On a 32-bit target, where each class made costs its reservation whole, the powers of two
/// alone.
#[cfg(not(target_pointer_width = "64"))]
const STEP_BITS: u32 = 0;

/// Classes to each doubling of size.
pub const STEPS: usize = 1 << STEP_BITS;

/// The smallest block: a cache line.
pub const SMALLEST: usize = 64;

/// The largest block: a class of one.
pub const LARGEST: usize = CLASS_BYTES;

/// The largest alignment a block has for certain: the smallest page of the machines blaze
/// targets.
pub const MAX_ALIGN: usize = 4096;

/// Blocks at least this large give their pages back as they are given: 4 MiB or more, keeping
/// small warm per-class caches of 2–4 blocks for `256 KiB..2 MiB` buffers instead of firing
/// `madvise` on every drop and `MADV_FREE_REUSE` / page faults on every re-alloc.
pub const AT_ONCE: usize = 4 << 20;

/// The warm bytes a class of smaller blocks keeps, pages and all, before a giver trims it
/// down to half of this: 4 MiB a class, keeping 2–4 warm blocks for `1 MiB..2 MiB` classes
/// without mid-wave slab thrash while bounding idle dirty blocks.
pub const KEEP: usize = 1 << KEEP_SHIFT;
const KEEP_SHIFT: u32 = 22;
const KEEP_SIGNED: i64 = 1 << KEEP_SHIFT;

/// The net bytes a thread gives or takes of one class before it adds them to the class's
/// counts: a class's count is short of the truth by at most this per thread.
pub const GATHER: usize = 64 << 10;

/// Blocks one step of a trim takes off the warm stack in one batch.
pub const TRIM_STEP: usize = 512;

/// The steps of one trim at most: its bound (`bounded-progress`), 32,768 blocks, whose
/// indices it sorts together in the class's scratch ([`TRIM_MOST`]).
pub const TRIM_FUEL: usize = 64;

/// The blocks one trim takes at most.
pub const TRIM_MOST: usize = TRIM_STEP * TRIM_FUEL;

/// The most purgeable contiguous runs [`Class::trim_to`] flushes in one [`Region::purge_batch`]
/// call: 256 runs per batch (one `process_madvise` syscall and TLB shootdown on Linux).
const PURGE_BATCH: usize = 256;

const MIN_SHIFT: u32 = SMALLEST.trailing_zeros();
const MAX_SHIFT: u32 = LARGEST.trailing_zeros();
const CLASSES: usize = crate::index(MAX_SHIFT - MIN_SHIFT) * STEPS + 1;

const _: () = assert!(SMALLEST.is_power_of_two() && LARGEST.is_power_of_two());
const _: () = assert!(MIN_SHIFT >= STEP_BITS);
const _: () = assert!((CLASS_BYTES >> MIN_SHIFT) < crate::index(crate::stack::NONE));

/// The size of class `index`: `STEPS + step` times `2^(shift - STEP_BITS)` for the class's
/// doubling `shift` and its step within it.
const fn class_size(index: usize) -> usize {
    let shift = crate::index(MIN_SHIFT) + index / STEPS;
    let step = index % STEPS;
    (STEPS + step) << (shift - crate::index(STEP_BITS))
}

/// The alignment every block of class `index` has: the largest power of two dividing its size,
/// at most a page ([`MAX_ALIGN`]).
const fn class_align(index: usize) -> usize {
    let size = class_size(index);
    let align = size & size.wrapping_neg();
    if align > MAX_ALIGN { MAX_ALIGN } else { align }
}

/// What a taken block holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fill {
    /// Whatever it holds: a caller that writes every byte it reads.
    Any,
    /// Zeros.
    Zeroed,
}

/// 128-byte cache-line padded wrapper isolating hot `Class` atomics across cores (rule 86).
#[repr(align(128))]
struct Padded<T>(T);

struct Class {
    size: usize,
    /// The tag its committed bytes count to while no owner holds them: its free blocks, warm
    /// and cold, and what its region committed past its last carved block ([`Tag::Chunks`]; a
    /// test's own class, a tag of the test's). A block taken moves from it to its owner's tag,
    /// at the carve or at the class's fold of its free counts ([`Class::fold`]), so a block's
    /// bytes count once: to its owner while it lives, to this after.
    free: Tag,
    region: Region,
    links: LinkTable,
    max: u32,
    /// Its place among a thread's gathered counts ([`tag::Gathered`]): its index in [`CLASS`].
    /// `None` for a class made outside it (a test's own), which counts straight to its lines.
    slot: Option<usize>,
    /// The blocks a thread gathers before it folds them in: [`GATHER`] bytes, at least one.
    gather: u32,
    /// Whether a block given gives its pages back at once ([`AT_ONCE`]).
    at_once: bool,
    carved: Padded<AtomicU32>,
    /// Blocks given back with their pages: committed, holding what their owners left.
    warm: Stack,
    /// Blocks given back whose whole pages went to the kernel ([`Region::purge`]), taken after
    /// the warm ones, each made the process's again first ([`Region::reuse`]).
    cold: Stack,
    counts: Counts,
    /// Where the one thread trimming ([`Counts::trimming`]) sorts the indices of the blocks it
    /// took: [`TRIM_MOST`] of them, reserved and committed lazily on the class's first trim
    /// (128 KiB of address space; zero mmaps for classes that never trim).
    scratch: Once<Region>,
}

/// A class's counts, in bytes; warm and cold are folded in from threads ([`GATHER`]), so each
/// may lag, or read below zero while one thread's gives wait to be folded and another's takes
/// are in. Padded to 128 bytes so counter folds never false-share with `cold: Stack` or `scratch`.
#[repr(align(128))]
struct Counts {
    warm: AtomicI64,
    cold: AtomicI64,
    /// Bytes of pages given back to the kernel, in all.
    given_back: AtomicU64,
    /// Trims done, in all.
    trims: AtomicU64,
    /// The warm bytes past which a giver trims: [`KEEP`], or half of it past what the last trim
    /// left when that is more (the blocks it could not give back): [`trim_at`].
    trim_at: AtomicI64,
    /// Held by the one thread trimming.
    trimming: AtomicBool,
}

/// RAII guard clearing [`Counts::trimming`] on exit or unwind so a panic inside [`Class::trim_to`]
/// can never permanently wedge trimming for a size class.
struct TrimGuard<'a>(&'a AtomicBool);

impl Drop for TrimGuard<'_> {
    #[inline]
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

impl Counts {
    const fn new() -> Counts {
        Counts {
            warm: AtomicI64::new(0),
            cold: AtomicI64::new(0),
            given_back: AtomicU64::new(0),
            trims: AtomicU64::new(0),
            trim_at: AtomicI64::new(KEEP_SIGNED),
            trimming: AtomicBool::new(false),
        }
    }
}

/// The warm bytes past which a class trims when `left` are warm after a trim: [`KEEP`], or
/// half of it past `left`, so warm blocks a trim could not give back (they cover no whole
/// page) are walked again only after that much more is freed.
fn trim_at(left: i64) -> i64 {
    (left + KEEP_SIGNED / 2).max(KEEP_SIGNED)
}

/// Which free stack a count is of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Free {
    Warm,
    Cold,
}

/// Folds the thread's gathered counts of every class in ([`tag::Gathered`]), trimming none:
/// at a [`snapshot`] and when the thread ends.
pub(crate) fn fold_thread(gathered: &tag::Gathered) {
    for ((warm, cold), slot) in gathered.warm.iter().zip(&gathered.cold).zip(&CLASS) {
        let (warm, cold) = (warm.replace(0), cold.replace(0));
        if warm == 0 && cold == 0 {
            continue;
        }
        if let Some(class) = slot.get() {
            class.fold(Free::Warm, warm, false);
            class.fold(Free::Cold, cold, false);
        }
    }
}

/// What one trim did ([`Class::trim`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Trimmed {
    /// Bytes of pages given back to the kernel.
    given_back: usize,
    /// Another thread was trimming the class, so this one did nothing.
    busy: bool,
}

/// Each class once made. A class whose reservation was refused is not kept: that call returns
/// the refusal (a typed [`MemError`]) and the next call of the class asks the kernel anew.
static CLASS: [Once<Class>; CLASSES] = [const { once("blaze-mem blocks: a size class") }; CLASSES];

/// Total bytes of cold (purged) free blocks cached across all size classes, on its own cache line
/// so cold trims never false-share with hot counters. Signed because one thread's cold takes may
/// fold before another thread's cold gives; [`cold_bytes`] clamps at 0.
#[repr(align(128))]
struct ColdBytes(AtomicI64);

static COLD_BYTES: ColdBytes = ColdBytes(AtomicI64::new(0));

impl Drop for Class {
    fn drop(&mut self) {
        let cold = *self.counts.cold.get_mut();
        if cold != 0 {
            COLD_BYTES.0.fetch_sub(cold, Ordering::Relaxed);
        }
    }
}

impl Class {
    /// A class of `size`-byte blocks over `space` bytes of address space, at `slot` of
    /// [`CLASS`] (`None` for one of its own), its committed bytes held by no owner counted to
    /// `free`.
    fn new(size: usize, space: usize, slot: Option<usize>, free: Tag) -> Result<Class, MemError> {
        let count = |bytes: usize, what: &'static str| {
            let wanted = (bytes / size).max(1);
            u32::try_from(wanted).map_err(|_overflow| MemError::TooLarge { tag: free, what, wanted })
        };
        let max = count(space, "a block class's slot count")?;
        Ok(Class {
            size,
            free,
            region: Region::reserve(crate::index(max) * size, free)?,
            links: LinkTable::new(max, free)?,
            max,
            slot,
            gather: count(GATHER, "a block class's gather count")?,
            at_once: size >= AT_ONCE,
            carved: Padded(AtomicU32::new(0)),
            warm: Stack::new(),
            cold: Stack::new(),
            counts: Counts::new(),
            scratch: once("blaze-mem blocks: a class's trim scratch"),
        })
    }

    fn size(&self) -> usize {
        self.size
    }

    fn take(&'static self, fill: Fill, tag: Tag) -> Result<Owned, MemError> {
        let (at, warm) = self.take_raw(fill)?;
        if warm {
            self.gather(Free::Warm, -1);
        }
        tag::add(tag, self.size());
        tag::allocated(tag, self.size());
        Ok(Owned { at, class: self, tag })
    }

    /// A block of the class, counted to no tag: the caller counts it, and when it came off the
    /// warm stack (`true`), counts it off the class's warm blocks ([`Class::gather`]) too, in
    /// the one thread-local access it makes for the tag.
    #[inline]
    fn take_raw(&self, fill: Fill) -> Result<(NonNull<u8>, bool), MemError> {
        let Some(index) = self.warm.pop(&self.links) else {
            return self.take_cold(fill).map(|at| (at, false));
        };
        let at = self.region.at(crate::index(index) * self.size);
        if fill == Fill::Zeroed {
            // SAFETY: a block on the free stack was carved, so it is committed, and the pop
            // just now made it this caller's alone: no `Owned` names it.
            unsafe { at.as_ptr().write_bytes(0, self.size()) };
        }
        Ok((at, true))
    }

    /// A cold block made the process's again, else a block carved.
    #[inline(never)]
    fn take_cold(&self, fill: Fill) -> Result<NonNull<u8>, MemError> {
        let Some(index) = self.cold.pop(&self.links) else { return self.carve() };
        let offset = crate::index(index) * self.size;
        if let Err(error) = self.region.reuse(offset, self.size) {
            self.cold.push(index, &self.links);
            return Err(error);
        }
        self.gather(Free::Cold, -1);
        let at = self.region.at(offset);
        if fill == Fill::Zeroed {
            // SAFETY: the cold pop acquired this entire carved block exclusively, and
            // reuse recommitted every page it spans. Writing requires no prior contents.
            unsafe { at.as_ptr().write_bytes(0, self.size()) };
        }
        Ok(at)
    }

    /// A block never handed out, committed, so zero.
    fn carve(&self) -> Result<NonNull<u8>, MemError> {
        // SAFETY: this is the sole cursor for the class. Class::new reserves max links
        // and max * size bytes, bounded by space or one nonzero block, whichever is larger.
        let (index, _) = unsafe {
            crate::pool::carve_committed(&self.carved.0, 1, self.max, &self.region, self.size, &self.links)
        }?;
        // Committed (counted to `free` by the region), now its taker's: the taker counts it.
        tag::sub(self.free, self.size);
        Ok(self.region.at(crate::index(index) * self.size))
    }

    /// Gives the block at `at` back: onto the warm stack (`true`: the caller counts it there,
    /// [`Class::gather`]), or, for a class that gives back at once, its pages to the kernel and
    /// it onto the cold stack, counted.
    #[inline]
    fn give(&self, at: NonNull<u8>) -> bool {
        // Never publish a truncated or foreign index to the free stack.
        let Some(offset) = at.as_ptr().addr().checked_sub(self.region.base().as_ptr().addr()) else {
            crate::sync::abort();
        };
        let Ok(index) = u32::try_from(offset / self.size) else { crate::sync::abort() };
        if index >= self.max || offset % self.size != 0 {
            crate::sync::abort();
        }
        if self.at_once {
            return self.give_cold(index, offset);
        }
        self.warm.push(index, &self.links);
        true
    }

    /// Gives a large block's pages back and puts it on the cold stack; if the kernel gave nothing
    /// back (e.g. a target with no purge), leaves it warm (`true`) so unpurged resident pages are
    /// never counted cold.
    #[inline(never)]
    fn give_cold(&self, index: u32, offset: usize) -> bool {
        // SAFETY: the giver gives the block up, so nothing reads it before writing it, and it
        // is touched again only by a take, which pops it off the cold stack and `reuse`s it
        // first; its pages are its own (`purge` rounds inward), no neighbor's.
        let given = unsafe { self.region.purge(offset, self.size) };
        if given == 0 {
            self.warm.push(index, &self.links);
            return true;
        }
        self.counts.given_back.fetch_add(tag::as_u64(given), Ordering::Relaxed);
        self.cold.push(index, &self.links);
        self.gather(Free::Cold, 1);
        false
    }

    /// Counts `blocks` more (or fewer) on the `free` stack: on the thread until they reach the
    /// class's `gather`, then on the class's line.
    fn gather(&self, free: Free, blocks: i32) {
        let full =
            tag::gathered(|gathered| self.gather_in(gathered, free, blocks)).unwrap_or(blocks);
        if full != 0 {
            self.fold(free, full, true);
        }
    }

    /// Counts `blocks` more (or fewer) on the `free` stack in the thread's `gathered` counts:
    /// what to fold into the class's line now ([`Class::fold`]), 0 while gathered. A class
    /// made outside [`CLASS`] (a test's own) gathers nothing.
    #[inline]
    fn gather_in(&self, gathered: &tag::Gathered, free: Free, blocks: i32) -> i32 {
        let Some(slot) = self.slot else { return blocks };
        let counts = match free {
            Free::Warm => &gathered.warm,
            Free::Cold => &gathered.cold,
        };
        let Some(cell) = counts.get(slot) else { crate::sync::abort() };
        let now = cell.get() + blocks;
        if now.unsigned_abs() < self.gather {
            cell.set(now);
            return 0;
        }
        cell.set(0);
        now
    }

    /// Adds `blocks` to the class's count of the `free` stack, and their bytes to its free tag
    /// ([`Class::free`]: given, they are held by no owner; taken, by their taker, who counted
    /// them); past [`Counts::trim_at`] warm bytes, and when `may_trim`, trims. A trim moves
    /// blocks from warm to cold, held by no owner either way, so the free tag stays.
    ///
    /// Threads fold their gathered blocks up to [`GATHER`] a class late, so the free tag may
    /// read low (a block given on one thread, not folded yet, taken on another, folded) by that
    /// much a thread a class; its reads clamp at 0 ([`tag::snapshot`]).
    #[cold]
    #[inline(never)]
    fn fold(&self, free: Free, blocks: i32, may_trim: bool) {
        if blocks == 0 {
            return;
        }
        let Ok(size) = i64::try_from(self.size) else { crate::sync::abort() };
        let bytes = i64::from(blocks) * size;
        // A fold fits the class reservation. Never turn a credit into a debit
        // on a failed conversion.
        let Ok(magnitude) = usize::try_from(bytes.unsigned_abs()) else { crate::sync::abort() };
        if bytes < 0 {
            tag::sub(self.free, magnitude);
        } else {
            tag::add(self.free, magnitude);
        }
        match free {
            Free::Cold => {
                self.counts.cold.fetch_add(bytes, Ordering::Relaxed);
                COLD_BYTES.0.fetch_add(bytes, Ordering::Relaxed);
            }
            Free::Warm => {
                let now = self.counts.warm.fetch_add(bytes, Ordering::Relaxed) + bytes;
                if bytes < 0 {
                    // Takes drew the warm blocks down: the next trim comes sooner.
                    self.counts.trim_at.fetch_min(trim_at(now), Ordering::Relaxed);
                } else if may_trim && now > self.counts.trim_at.load(Ordering::Relaxed) {
                    let trimmed = self.trim();
                    if !trimmed.busy {
                        self.counts.trims.fetch_add(1, Ordering::Relaxed);
                        self.counts
                            .given_back
                            .fetch_add(tag::as_u64(trimmed.given_back), Ordering::Relaxed);
                    }
                }
            }
        }
    }

    /// Gives back the pages of warm blocks, down to half of [`KEEP`] warm bytes: takes blocks
    /// off the warm stack (the latest given, which are often neighbors: a tree's blocks die
    /// together) in steps of [`TRIM_STEP`], at most [`TRIM_FUEL`] of them, sorts them all,
    /// gives back every page that runs of adjacent ones cover whole, and moves those blocks to
    /// the cold stack. Blocks of a run that covers no whole page go back warm, and the next
    /// trim waits for half of [`KEEP`] past what is left ([`trim_at`]), so blocks that cannot
    /// go cost a trim once per half [`KEEP`] of frees. One thread trims a class at a time;
    /// takes meanwhile carve.
    #[cold]
    #[inline(never)]
    fn trim(&self) -> Trimmed {
        self.trim_to(KEEP_SIGNED / 2)
    }

    #[cold]
    #[inline(never)]
    fn trim_to(&self, goal: i64) -> Trimmed {
        if self.counts.trimming.swap(true, Ordering::Acquire) {
            return Trimmed { busy: true, ..Trimmed::default() };
        }
        let _guard = TrimGuard(&self.counts.trimming);
        let scratch = match self.scratch.get() {
            Some(scratch) => scratch,
            None => {
                let bytes = TRIM_MOST * mem::size_of::<u32>();
                let region = match Region::reserve(bytes, self.free)
                    .and_then(|region| region.ensure(bytes).map(|()| region))
                {
                    Ok(region) => region,
                    Err(_) => {
                        let left = self.counts.warm.load(Ordering::Relaxed);
                        self.counts.trim_at.store(trim_at(left), Ordering::Relaxed);
                        return Trimmed { busy: true, ..Trimmed::default() };
                    }
                };
                // Only the thread holding `trimming` initializes `scratch`, so no other maker
                // is waited on.
                match once_value(self.scratch.get_or_try_init(|| Ok::<Region, core::convert::Infallible>(region))) {
                    Ok(scratch) => scratch,
                    Err(never) => match never {},
                }
            }
        };
        // SAFETY: the page-aligned region starts zeroed and holds TRIM_MOST committed u32s.
        // Only the trimmer touches them, between acquiring the flag and TrimGuard's release.
        let held = unsafe {
            core::slice::from_raw_parts_mut(scratch.base().cast::<u32>().as_ptr(), TRIM_MOST)
        };
        let mut taken = 0;
        let mut warm = self.counts.warm.load(Ordering::Relaxed);
        while taken < TRIM_MOST && warm > goal {
            let mut step = TRIM_STEP.min(TRIM_MOST - taken);
            if goal > 0 {
                let need = crate::align::units_for(usize::try_from(warm - goal).unwrap_or(0), self.size);
                step = step.min(need);
            }
            let Some(dst) = held.get_mut(taken..taken + step) else {
                break;
            };
            let popped = self.warm.pop_some(&self.links, dst);
            if popped == 0 {
                break;
            }
            taken += popped;
            let Ok(bytes) = i64::try_from(popped * self.size) else { crate::sync::abort() };
            warm -= bytes;
        }
        let Some(held) = held.get_mut(..taken) else { crate::sync::abort() };
        held.sort_unstable();
        let mut trimmed = Trimmed::default();
        // Cold blocks are packed to the front of `held` as each batch is flushed.
        let mut cold = 0;
        // The blocks that stay warm, chained through their links: (top, bottom).
        let mut stays: Option<(u32, u32)> = None;
        let page = crate::os::page_size();
        let committed = self.region.committed();
        let mut ranges: [core::ops::Range<usize>; PURGE_BATCH] = core::array::from_fn(|_| 0..0);
        let mut spans: [(u32, u32); PURGE_BATCH] = [(0, 0); PURGE_BATCH];
        let mut batch_len = 0usize;

        let chain_warm = |blocks: &[u32], stays: &mut Option<(u32, u32)>| {
            for &block in blocks {
                match stays {
                    Some((top, _)) => {
                        self.links.link(block).store(*top, Ordering::Relaxed);
                        *top = block;
                    }
                    None => {
                        self.links.link(block).store(NONE, Ordering::Relaxed);
                        *stays = Some((block, block));
                    }
                }
            }
        };

        let flush_batch = |batch_len: &mut usize,
                           ranges: &[core::ops::Range<usize>; PURGE_BATCH],
                           spans: &[(u32, u32); PURGE_BATCH],
                           held: &mut [u32],
                           cold: &mut usize,
                           stays: &mut Option<(u32, u32)>,
                           trimmed: &mut Trimmed| {
            let count = *batch_len;
            if count == 0 {
                return;
            }
            *batch_len = 0;
            let Some((batch_ranges, batch_spans)) = ranges.get(..count).zip(spans.get(..count)) else {
                crate::sync::abort()
            };
            // SAFETY: every block of every run in `batch_ranges` came off the warm stack in
            // this trim, so it is this thread's alone and holds nothing anyone reads; it is
            // touched again only through a take off a stack, which `reuse`s a cold block first.
            // Each range was rounded inward to whole pages inside its run and clamped to
            // `committed`, so no neighbor's page is touched.
            let given = unsafe { self.region.purge_batch(batch_ranges) };
            trimmed.given_back += given;
            let mut rem = given;
            for (range, &(s, e)) in batch_ranges.iter().zip(batch_spans.iter()) {
                let (r_start, r_end) = (crate::index(s), crate::index(e));
                let r_bytes = range.len();
                if rem > 0 {
                    rem = rem.saturating_sub(r_bytes);
                    held.copy_within(r_start..r_end, *cold);
                    *cold += r_end - r_start;
                } else if let Some(slice) = held.get(r_start..r_end) {
                    chain_warm(slice, stays);
                }
            }
        };

        let mut run = 0;
        for at in 1..=taken {
            if at < taken
                && held
                    .get(at)
                    .zip(held.get(at - 1))
                    .is_some_and(|(&cur, &prev)| cur == prev + 1)
            {
                continue;
            }
            let Some(&first) = held.get(run) else {
                break;
            };
            let len = at - run;
            let from = crate::index(first) * self.size;
            let to = from.saturating_add(len * self.size);
            let purgeable = crate::align::checked_align_up(from, page).and_then(|start| {
                let end = crate::align::align_down(to, page).min(committed);
                (end > start).then_some(start..end)
            });
            if let Some(range) = purgeable {
                if let (Some(r_slot), Some(s_slot)) =
                    (ranges.get_mut(batch_len), spans.get_mut(batch_len))
                {
                    *r_slot = range;
                    let (Ok(start), Ok(end)) = (u32::try_from(run), u32::try_from(at)) else {
                        crate::sync::abort()
                    };
                    *s_slot = (start, end);
                    batch_len += 1;
                }
                if batch_len == PURGE_BATCH {
                    flush_batch(
                        &mut batch_len,
                        &ranges,
                        &spans,
                        held,
                        &mut cold,
                        &mut stays,
                        &mut trimmed,
                    );
                }
            } else if let Some(slice) = held.get(run..at) {
                chain_warm(slice, &mut stays);
            }
            run = at;
        }
        flush_batch(
            &mut batch_len,
            &ranges,
            &spans,
            held,
            &mut cold,
            &mut stays,
            &mut trimmed,
        );
        let Ok(bytes) = i64::try_from(cold * self.size) else { crate::sync::abort() };
        if let Some(cold_slice) = held.get(..cold) {
            self.cold.push_all(cold_slice, &self.links);
        }
        if bytes != 0 {
            self.counts.cold.fetch_add(bytes, Ordering::Relaxed);
            COLD_BYTES.0.fetch_add(bytes, Ordering::Relaxed);
            self.counts.warm.fetch_sub(bytes, Ordering::Relaxed);
        }
        if let Some((top, bottom)) = stays {
            self.warm.push_chain(top, bottom, &self.links);
        }
        let left = self.counts.warm.load(Ordering::Relaxed);
        self.counts.trim_at.store(trim_at(left), Ordering::Relaxed);
        trimmed
    }

    /// Its counts now, the calling thread's gathered ones folded in by the caller.
    fn counters(&self) -> ClassCounters {
        let bytes = |count: &AtomicI64| count.load(Ordering::Relaxed).max(0).unsigned_abs();
        ClassCounters {
            size: tag::as_u64(self.size),
            carved: u64::from(self.carved.0.load(Ordering::Relaxed).min(self.max)) * tag::as_u64(self.size),
            warm: bytes(&self.counts.warm),
            cold: bytes(&self.counts.cold),
            committed: tag::as_u64(self.region.committed()),
            given_back: self.counts.given_back.load(Ordering::Relaxed),
            trims: self.counts.trims.load(Ordering::Relaxed),
        }
    }

    #[cfg(test)]
    fn carved(&self) -> u32 {
        self.carved.0.load(Ordering::Relaxed).min(self.max)
    }
}

/// One size class's blocks at one moment, in bytes ([`snapshot`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ClassCounters {
    /// Its blocks' size; 0 for a class not made.
    pub size: u64,
    /// Blocks carved so far: held, or given back to the class.
    pub carved: u64,
    /// Blocks given back whose pages the class keeps.
    pub warm: u64,
    /// Blocks given back whose whole pages went to the kernel.
    pub cold: u64,
    /// What its region commits: on Linux a page is backed only once touched, so of this the
    /// carved bytes, less the pages given back, are what the class can hold resident.
    pub committed: u64,
    /// Pages given back to the kernel, in all.
    pub given_back: u64,
    /// Trims of its warm blocks, in all.
    pub trims: u64,
}

impl ClassCounters {
    /// Blocks held by their owners: carved, less those given back to the class.
    pub fn live(&self) -> u64 {
        self.carved.saturating_sub(self.free())
    }

    /// Blocks given back to the class, warm and cold.
    pub fn free(&self) -> u64 {
        self.warm.saturating_add(self.cold)
    }

    fn add(&mut self, other: &ClassCounters) {
        self.carved = self.carved.saturating_add(other.carved);
        self.warm = self.warm.saturating_add(other.warm);
        self.cold = self.cold.saturating_add(other.cold);
        self.committed = self.committed.saturating_add(other.committed);
        self.given_back = self.given_back.saturating_add(other.given_back);
        self.trims = self.trims.saturating_add(other.trims);
    }
}

/// The classes there are; [`Snapshot::classes`] has one entry each.
pub const CLASS_COUNT: usize = CLASSES;

/// Every class's counts, smallest first ([`snapshot`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Snapshot {
    pub classes: [ClassCounters; CLASSES],
}

impl Snapshot {
    /// The classes made so far, smallest first.
    pub fn made(&self) -> impl Iterator<Item = &ClassCounters> {
        self.classes.iter().filter(|class| class.size != 0)
    }

    /// Every class's counts summed (its `size` 0).
    pub fn total(&self) -> ClassCounters {
        let mut total = ClassCounters::default();
        for class in self.made() {
            total.add(class);
        }
        total
    }
}

impl Default for Snapshot {
    fn default() -> Snapshot {
        Snapshot { classes: [ClassCounters::default(); CLASSES] }
    }
}

/// Every class's counts now. Another thread's gathered counts reach them up to [`GATHER`] a
/// class late; the calling thread's are folded in first.
pub fn snapshot() -> Snapshot {
    let _ = tag::gathered(fold_thread);
    let mut snapshot = Snapshot::default();
    for (counters, class) in snapshot.classes.iter_mut().zip(&CLASS) {
        if let Some(class) = class.get() {
            *counters = class.counters();
        }
    }
    snapshot
}

/// Total bytes of cold (purged) free blocks cached across all size classes: committed and counted
/// to [`Tag::Chunks`], but their pages were given back to the kernel, so not resident. Folds the
/// calling thread's gathered counts first.
pub fn cold_bytes() -> usize {
    let _ = tag::gathered(fold_thread);
    let raw = COLD_BYTES.0.load(Ordering::Relaxed);
    if raw <= 0 { 0 } else { usize::try_from(raw).unwrap_or(usize::MAX) }
}

/// Gives back whole pages held by warm free blocks across every initialized size class (for
/// phase boundaries after a burst, alongside [`crate::chunks::trim`]). Returns bytes given back.
pub fn trim_all() -> usize {
    let _ = tag::gathered(fold_thread);
    let mut given = 0usize;
    for class in &CLASS {
        if let Some(class) = class.get() {
            if class.counts.warm.load(Ordering::Relaxed) > 0 {
                let trimmed = class.trim_to(0);
                if !trimmed.busy {
                    class.counts.trims.fetch_add(1, Ordering::Relaxed);
                    class.counts.given_back.fetch_add(tag::as_u64(trimmed.given_back), Ordering::Relaxed);
                    given += trimmed.given_back;
                }
            }
        }
    }
    given
}

/// The class of the smallest block that holds `bytes` aligned to `align`.
fn class_of(bytes: usize, align: usize, tag: Tag) -> Result<usize, MemError> {
    if !align.is_power_of_two() || align > MAX_ALIGN {
        return Err(MemError::TooLarge { tag, what: "a block's alignment", wanted: align });
    }
    let size = bytes.max(align).max(SMALLEST);
    if size > LARGEST {
        return Err(MemError::TooLarge { tag, what: "a block", wanted: bytes });
    }
    // The doubling `size` falls in, and the step within it that holds it: steps of
    // `2^(shift - STEP_BITS)` from `2^shift`.
    let shift = usize::BITS - 1 - size.leading_zeros();
    let unit = 1usize << (shift - STEP_BITS);
    let step = crate::align::units_for(size, unit) - STEPS;
    let mut index = crate::index(shift - MIN_SHIFT) * STEPS + step;
    // A class of a size `align` does not divide: the next one that is aligned, at most the
    // next power of two (whose blocks are aligned to `size.next_power_of_two() >= align`).
    while class_align(index) < align {
        index += 1;
    }
    debug_assert!(class_size(index) >= size && index < CLASSES);
    Ok(index)
}

fn class(index: usize) -> Result<&'static Class, MemError> {
    let slot = CLASS.get(index).ok_or(MemError::TooLarge {
        tag: Tag::Chunks,
        what: "a block class index",
        wanted: index,
    })?;
    once_value(slot.get_or_try_init(|| Class::new(class_size(index), CLASS_BYTES, Some(index), Tag::Chunks)))
}

/// A block of at least `bytes`, aligned to `align` (a power of two up to [`MAX_ALIGN`]),
/// counted to `tag` while it lives.
pub fn take(bytes: usize, align: usize, fill: Fill, tag: Tag) -> Result<Owned, MemError> {
    class(class_of(bytes, align, tag)?)?.take(fill, tag)
}

/// A block of its own, given back to its class when dropped.
pub struct Owned {
    at: NonNull<u8>,
    class: &'static Class,
    tag: Tag,
}

// SAFETY: an `Owned` is the one name of its bytes (a block is on its class's free stack or in
// exactly one `Owned`, never both), and its class is shared through atomics and a synchronized
// stack, so it may move to and be read from any thread.
unsafe impl Send for Owned {}
// SAFETY: shared access exposes immutable metadata and a raw pointer, never safe byte access.
unsafe impl Sync for Owned {}

impl Owned {
    /// The first byte, aligned to the alignment it was taken with.
    pub fn as_ptr(&self) -> NonNull<u8> {
        self.at
    }

    /// Its bytes: the size of its class, at least what was asked.
    pub fn len(&self) -> usize {
        self.class.size()
    }

    pub fn is_empty(&self) -> bool {
        false
    }

    pub fn tag(&self) -> Tag {
        self.tag
    }
}

impl Drop for Owned {
    fn drop(&mut self) {
        tag::sub(self.tag, self.class.size());
        if self.class.give(self.at) {
            self.class.gather(Free::Warm, 1);
        }
    }
}

impl fmt::Debug for Owned {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Owned").field("at", &self.at).field("len", &self.len()).finish()
    }
}

/// `Box<[T]>` in a block: `len` values made once, dropped with it, its block given back.
pub struct Slice<T> {
    block: Owned,
    len: usize,
    _owns: PhantomData<T>,
}

impl<T> Slice<T> {
    /// `len` values, the one at `at` made by `make(at)`, counted to `tag`.
    pub fn new_with(
        len: usize,
        tag: Tag,
        mut make: impl FnMut(usize) -> T,
    ) -> Result<Slice<T>, MemError> {
        let bytes = len.checked_mul(mem::size_of::<T>()).ok_or(MemError::TooLarge {
            tag,
            what: "a block's values",
            wanted: len,
        })?;
        let block = take(bytes, mem::align_of::<T>(), Fill::Any, tag)?;
        let first = block.as_ptr().cast::<T>();
        let mut slice = Slice { block, len: 0, _owns: PhantomData };
        for at in 0..len {
            let value = make(at);
            // SAFETY: the block holds `len` values of `T` aligned (taken with `T`'s size times
            // `len` and its alignment), `at < len`, and the place is not yet a value: `len`
            // counts the values made so far, so a panic in `make` drops those alone.
            unsafe { first.as_ptr().wrapping_add(at).write(value) };
            slice.len = at + 1;
        }
        Ok(slice)
    }

    fn first(&self) -> NonNull<T> {
        self.block.as_ptr().cast::<T>()
    }
}

impl<T> Deref for Slice<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        // SAFETY: new_with initialized this prefix in one nonnull, T-aligned block.
        // Its byte size is bounded by LARGEST (< isize::MAX), even for ZSTs.
        // The shared borrow keeps the block alive and prevents a concurrent drop.
        unsafe { core::slice::from_raw_parts(self.first().as_ptr(), self.len) }
    }
}

impl<T> Drop for Slice<T> {
    fn drop(&mut self) {
        // SAFETY: new_with counts only initialized elements, including during unwind.
        // We exclusively own that aligned prefix and the block outlives slice drop glue.
        unsafe {
            core::ptr::slice_from_raw_parts_mut(self.first().as_ptr(), self.len).drop_in_place()
        };
    }
}

impl<T: fmt::Debug> fmt::Debug for Slice<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// The allocator of values that outlive every request and die one by one, each when its owner
/// drops it (docs/plan/design/memory.md, "the image"): a parsed tree kept as a query's
/// result, a file's bytes in the VFS, a token tree a query returns. Each allocation is a block
/// of the smallest class that holds it, counted to the tag it names while it lives, so what
/// these values hold shows by subsystem and their churn never fragments the global heap,
/// which keeps only what is named on its own (`// alloc:`).
///
/// `Vec<T, Kept>`, `Box<T, Kept>`, `Arc<T, Kept>`: the allocator is a tag's byte, copied with
/// the value. A block is freed with the layout it was asked for (or any the allocator contract
/// lets a caller name for it), which picks the same class, so a block needs no header.
///
/// Counting: the tag's live bytes rise as each value is made, as a [`Region`]'s do as it
/// commits; frees and the allocation rate gather per thread ([`tag`]), as values are often
/// dropped on another thread from the one that made them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Kept(pub Tag);

impl Kept {
    pub fn tag(self) -> Tag {
        self.0
    }

    /// The allocator of a kept value made now: counted to the tag of the task running on the
    /// thread ([`crate::frame::task`]), or to `outside` when none is, so what a query's results
    /// hold shows as its subsystem's bytes.
    pub fn here(outside: Tag) -> Kept {
        match crate::frame::in_task() {
            true => Kept(crate::frame::current(|frame| frame.tag())),
            false => Kept(outside),
        }
    }

    /// The bytes a value of `layout` holds, which its tag counts: its class's size, 0 for a
    /// zero size; an error for a layout no class holds.
    pub fn held(layout: core::alloc::Layout) -> Result<usize, MemError> {
        match layout.size() {
            0 => Ok(0),
            _ => Ok(class_size(class_of(layout.size(), layout.align(), Tag::Other)?)),
        }
    }

    /// The class of a block asked for with `layout`, which a non-zero size has.
    fn class(self, layout: core::alloc::Layout) -> Result<&'static Class, MemError> {
        class(class_of(layout.size(), layout.align(), self.0)?)
    }
}

// SAFETY: take_raw hands out one block, returned once by `deallocate`, `grow`
// or `shrink`, to the class its layout picks, which is the class it came from: `class_of` is
// monotone in size at the same alignment. Every fitting layout between the request and
// the returned class size therefore selects that same smallest aligned class.
// Blocks of one class are disjoint and live as long as the process (a class is never
// unreserved), so a block stays valid until given back, and any `Kept` (a copy) may give back
// what another took. Zero-size layouts are a dangling, aligned pointer, never given back.
unsafe impl core::alloc::Allocator for Kept {
    fn allocate(
        &self,
        layout: core::alloc::Layout,
    ) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        self.made(layout, Fill::Any)
    }

    fn allocate_zeroed(
        &self,
        layout: core::alloc::Layout,
    ) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        self.made(layout, Fill::Zeroed)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: core::alloc::Layout) {
        if layout.size() == 0 {
            return;
        }
        // Only an initialized class can have issued a live block.
        let Ok(class) = self.class(layout) else { crate::sync::abort() };
        // A resize caller still holds the old pointer until success. Once give can purge
        // or publish it, a panic (e.g. a stalled trim) must never unwind to that caller.
        let retiring = crate::sync::DropGuard::new((), |()| crate::sync::abort());
        let warm = i32::from(class.give(ptr));
        let size = class.size();
        // The tag's freed bytes and the class's warm blocks, gathered in one thread-local
        // access; a thread being torn down has nothing gathered left: straight to the lines.
        let (freed, fold) = tag::gathered(|gathered| {
            (gathered.freed(self.0, size), class.gather_in(gathered, Free::Warm, warm))
        })
        .unwrap_or((size, warm));
        // A tag's line is never less than its live values hold: a value's bytes come off it
        // once they are freed, here or at the thread's fold.
        tag::sub(self.0, freed);
        if fold != 0 {
            class.fold(Free::Warm, fold, true);
        }
        crate::sync::DropGuard::dismiss(retiring);
    }

    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old: core::alloc::Layout,
        new: core::alloc::Layout,
    ) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        // SAFETY: grow transfers the live block fitting old, with new no smaller.
        unsafe { self.moved(ptr, old, new, Fill::Any) }
    }

    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old: core::alloc::Layout,
        new: core::alloc::Layout,
    ) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        // SAFETY: grow_zeroed transfers the live block fitting old, with new no smaller.
        unsafe { self.moved(ptr, old, new, Fill::Zeroed) }
    }

    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old: core::alloc::Layout,
        new: core::alloc::Layout,
    ) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        // SAFETY: shrink transfers the live block fitting old, with new no larger.
        unsafe { self.moved(ptr, old, new, Fill::Any) }
    }
}

// SAFETY: a copy is the same tag's byte, and any `Kept` gives back to the class a layout picks
// whatever its tag (the `Allocator` impl's comment): a block taken through one copy may be
// given back through another, moving or dropping one invalidates nothing, and cloning cannot
// unwind.
unsafe impl core::alloc::AllocatorClone for Kept {}

impl Kept {
    fn made(
        self,
        layout: core::alloc::Layout,
        fill: Fill,
    ) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        if layout.size() == 0 {
            // A dangling pointer aligned to `layout`: the contract's zero-size block.
            let at = NonNull::new(core::ptr::without_provenance_mut(layout.align())).ok_or(core::alloc::AllocError)?;
            return Ok(NonNull::slice_from_raw_parts(at, 0));
        }
        let class = self.class(layout).map_err(crate::error::alloc_error)?;
        let (at, warm) = class.take_raw(fill).map_err(crate::error::alloc_error)?;
        let (size, warm) = (class.size(), -i32::from(warm));
        tag::add(self.0, size);
        // The tag's allocated bytes and the class's warm blocks, gathered in one thread-local
        // access, so a kept value's allocation writes no shared line but the tag's live bytes.
        let bytes = tag::as_u64(size);
        let (allocated, fold) = tag::gathered(|gathered| {
            (gathered.allocated(self.0, bytes), class.gather_in(gathered, Free::Warm, warm))
        })
        .unwrap_or((bytes, warm));
        tag::add_allocated(self.0, allocated);
        if fold != 0 {
            class.fold(Free::Warm, fold, true);
        }
        Ok(NonNull::slice_from_raw_parts(at, class.size()))
    }

    /// The block of `old` at `ptr` resized to `new`: in place when `new` picks its class, else
    /// a block of `new`'s class with the bytes both hold copied, `ptr`'s given back.
    ///
    /// # Safety
    ///
    /// `ptr` is a block this allocator handed out for `old` (the `Allocator` contract's
    /// "currently allocated" and "fits"), not used again by the caller after this returns `Ok`.
    unsafe fn moved(
        self,
        ptr: NonNull<u8>,
        old: core::alloc::Layout,
        new: core::alloc::Layout,
        fill: Fill,
    ) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        if old.size() != 0 && new.size() != 0 {
            let from = self.class(old).map_err(crate::error::alloc_error)?;
            let to = self.class(new).map_err(crate::error::alloc_error)?;
            if core::ptr::eq(from, to) {
                let size = from.size();
                // Recover the full class block even when the caller reborrowed only
                // the bytes of its old layout.
                let offset = ptr.as_ptr().addr() - from.region.base().as_ptr().addr();
                let block = from.region.at(offset);
                if fill == Fill::Zeroed && size > old.size() {
                    // SAFETY: both layouts select this live block. Its region pointer covers
                    // the full class, and the caller transferred exclusive access to the tail.
                    unsafe { block.as_ptr().add(old.size()).write_bytes(0, size - old.size()) };
                }
                return Ok(NonNull::slice_from_raw_parts(block, size));
            }
        }
        let made = self.made(new, fill)?;
        // SAFETY: `ptr` holds `old.size()` bytes (the caller's contract) and the new block at
        // least `new.size()`, in another block (this one is the caller's until given back
        // below), so the ranges do not overlap.
        unsafe {
            core::ptr::copy_nonoverlapping(
                ptr.as_ptr(),
                made.cast::<u8>().as_ptr(),
                old.size().min(new.size()),
            )
        };
        // SAFETY: old still fits ptr, the copy is complete, and the caller relinquishes
        // the old block on success. Deallocation cannot unwind after retiring the block.
        unsafe { core::alloc::Allocator::deallocate(&self, ptr, old) };
        Ok(made)
    }
}

#[cfg(all(test, not(blaze_check)))]
mod tests;

#[cfg(all(test, not(blaze_check)))]
#[test]
fn kept_grow_zeroed_clears_the_entire_class_tail() {
    use core::alloc::{Allocator, Layout};

    let kept = Kept(Tag::Other);
    let old = Layout::from_size_align(17, 8).unwrap();
    for size in [31, old.size()] {
        let new = Layout::from_size_align(size, old.align()).unwrap();
        let block = kept.allocate(old).unwrap();
        let ptr = block.cast::<u8>();
        // SAFETY: we own the full block, and both requests fit the smallest class.
        let grown = unsafe {
            ptr.write_bytes(0xaa, block.len());
            kept.grow_zeroed(ptr, old, new).unwrap()
        };
        assert_eq!(grown.cast::<u8>(), ptr);
        assert!(grown.len() > new.size());
        // SAFETY: the prefix was initialized above and grow_zeroed initializes the rest.
        let bytes = unsafe { grown.as_ref() };
        assert!(bytes[..old.size()].iter().all(|&byte| byte == 0xaa));
        assert!(bytes[old.size()..].iter().all(|&byte| byte == 0));
        // SAFETY: the grown block is live for `new` and no longer borrowed.
        unsafe { kept.deallocate(grown.cast(), new) };
    }
}

#[cfg(all(test, not(blaze_check)))]
mod vm_perf_tests {
    use super::*;

    /// Owned handle to a block in a stack-local [`Class`] (no `Box::leak`), mirroring [`Owned`]'s
    /// take/give/fold path so tests leave zero leaked reservations or stale [`COLD_BYTES`].
    struct LocalOwned<'a> {
        at: NonNull<u8>,
        class: &'a Class,
    }

    impl<'a> LocalOwned<'a> {
        fn take(class: &'a Class, fill: Fill) -> Self {
            let (at, warm) = class.take_raw(fill).expect("a block");
            if warm {
                class.fold(Free::Warm, -1, true);
            }
            LocalOwned { at, class }
        }

        fn as_ptr(&self) -> NonNull<u8> {
            self.at
        }

        fn len(&self) -> usize {
            self.class.size()
        }

        fn fill(&mut self, byte: u8) {
            // SAFETY: this exclusive borrow rules out live bytes() views of the committed block.
            unsafe { self.at.write_bytes(byte, self.len()) };
        }

        fn bytes(&self) -> &[u8] {
            // SAFETY: these private classes only store bytes. Each read follows a full fill
            // or a zeroed take, and the borrow excludes fill and return to the class.
            unsafe { core::slice::from_raw_parts(self.at.as_ptr(), self.len()) }
        }
    }

    impl Drop for LocalOwned<'_> {
        fn drop(&mut self) {
            if self.class.give(self.at) {
                self.class.fold(Free::Warm, 1, true);
            }
        }
    }

    /// Blocks in `256 KiB..=2 MiB` stay warm up to [`KEEP`] (4 MiB) with zero purges across
    /// repeated drop/re-alloc cycles, and once freed past [`KEEP`], trimming retains half of
    /// [`KEEP`] (2 MiB) warm instead of emptying the warm stack.
    #[test]
    fn warm_reuse_of_256k_to_2m_blocks_has_zero_purges() {
        assert_eq!(AT_ONCE, 4 << 20);
        assert_eq!(KEEP, 4 << 20);

        for size in [256 << 10, 512 << 10, 1 << 20, 2 << 20] {
            let class = Class::new(size, 16 << 20, None, Tag::Chunks).expect("a test class");
            let keep_blocks = KEEP / size;
            assert!(keep_blocks >= 2, "class {size} should keep at least 2 warm blocks");

            // Repeated take/fill/drop cycles within KEEP must stay 100% warm with 0 purges.
            for round in 0..6u8 {
                let marker = round.wrapping_add(0x41);
                let mut blocks: Vec<LocalOwned<'_>> =
                    (0..keep_blocks).map(|_| LocalOwned::take(&class, Fill::Any)).collect();
                if round > 0 {
                    let prev = (round - 1).wrapping_add(0x41);
                    for block in &blocks {
                        assert_eq!(
                            block.bytes()[0],
                            prev,
                            "warm {size}-byte block kept its resident bytes (no purge)"
                        );
                        assert_eq!(block.bytes()[size - 1], prev);
                    }
                }
                for block in &mut blocks {
                    block.fill(marker);
                }
                assert_eq!(class.carved(), u32::try_from(keep_blocks).unwrap(), "reused without carving");
                drop(blocks);

                let counters = class.counters();
                assert_eq!(
                    (counters.warm, counters.cold, counters.given_back, counters.trims),
                    (tag::as_u64(keep_blocks * size), 0, 0, 0),
                    "class {size}, round {round}: must stay warm with zero purges: {counters:?}"
                );
            }

            // Dropping one more block past KEEP trims excess to cold while keeping KEEP/2 warm.
            let mut over: Vec<LocalOwned<'_>> =
                (0..keep_blocks + 1).map(|_| LocalOwned::take(&class, Fill::Any)).collect();
            for block in &mut over {
                block.fill(0x99);
            }
            drop(over);
            let trimmed = class.counters();
            assert_eq!(trimmed.trims, 1, "class {size} trimmed once past KEEP: {trimmed:?}");
            assert_eq!(
                trimmed.warm,
                tag::as_u64(KEEP / 2),
                "class {size} kept KEEP/2 warm after trim: {trimmed:?}"
            );
            assert!(trimmed.cold > 0 && trimmed.given_back > 0, "class {size} purged excess");

            // Re-taking all blocks drains both warm and cold without carving more.
            let again: Vec<LocalOwned<'_>> =
                (0..keep_blocks + 1).map(|_| LocalOwned::take(&class, Fill::Zeroed)).collect();
            assert_eq!(class.carved(), u32::try_from(keep_blocks + 1).unwrap());
            let after = class.counters();
            assert_eq!((after.warm, after.cold), (0, 0), "{after:?}");
            drop(again);
        }
    }

    /// [`Class::trim_to`] batches purgeable contiguous runs through [`Region::purge_batch`] across
    /// multiple [`PURGE_BATCH`] chunks without touching neighboring live pages, and leaves runs
    /// covering no whole page on the warm stack.
    #[test]
    fn batched_trim_to_flushes_across_batch_boundary_and_preserves_unpurgeable_runs() {
        let page = crate::os::page_size();

        // Part A: PURGE_BATCH + 64 disjoint 1-page runs -> flushes across two batches (256 + 64).
        {
            let disjoint = PURGE_BATCH + 64;
            let total = disjoint * 2;
            let class =
                Class::new(page, (total + 4) * page, None, Tag::Chunks).expect("a page class");
            let mut live: Vec<(usize, LocalOwned<'_>)> = Vec::with_capacity(total);
            for i in 0..total {
                let mut block = LocalOwned::take(&class, Fill::Any);
                block.fill(u8::try_from((i % 251) + 1).unwrap());
                live.push((i, block));
            }
            // Hold off automatic trim while setting up all 320 disjoint runs (5 MiB > KEEP on
            // 16 KiB pages), so one explicit `trim_to(0)` call exercises both batches (256 + 64).
            class.counts.trim_at.store(i64::MAX, Ordering::Relaxed);
            let (even, odd): (Vec<_>, Vec<_>) = live.into_iter().partition(|(i, _)| i % 2 == 0);
            drop(even);

            let trimmed = class.trim_to(0);
            assert!(!trimmed.busy);
            assert_eq!(
                trimmed.given_back,
                disjoint * page,
                "every disjoint run across both batches was purged"
            );
            let counters = class.counters();
            assert_eq!(
                (counters.warm, counters.cold),
                (0, tag::as_u64(disjoint * page)),
                "{counters:?}"
            );
            for (i, block) in &odd {
                let want = u8::try_from((i % 251) + 1).unwrap();
                assert!(
                    block.bytes().iter().all(|&b| b == want),
                    "live neighbor block {i} stayed intact"
                );
            }

            let retaken: Vec<LocalOwned<'_>> =
                (0..disjoint).map(|_| LocalOwned::take(&class, Fill::Zeroed)).collect();
            assert_eq!(class.carved(), u32::try_from(total).unwrap(), "every cold block recycled");
            assert_eq!(class.counters().cold, 0);
            for block in &retaken {
                assert!(block.bytes().iter().all(|&b| b == 0), "zeroed on retake");
            }
            for (i, block) in &odd {
                let want = u8::try_from((i % 251) + 1).unwrap();
                assert!(block.bytes().iter().all(|&b| b == want));
            }
            drop(retaken);
            drop(odd);
        }

        // Part B: mixed purgeable and unpurgeable runs in a single trim_to call.
        {
            let size = 64;
            let per_page = page / size;
            let total = 6 * per_page;
            let class = Class::new(size, (total + per_page) * size, None, Tag::Chunks)
                .expect("a 64B class");
            let blocks: Vec<LocalOwned<'_>> = (0..total)
                .map(|i| {
                    let mut block = LocalOwned::take(&class, Fill::Any);
                    block.fill(u8::try_from((i % 251) + 1).unwrap());
                    block
                })
                .collect();

            let mut kept_live: Vec<(usize, LocalOwned<'_>)> = Vec::new();
            let mut freed_count = 0usize;
            for (i, block) in blocks.into_iter().enumerate() {
                let pg = i / per_page;
                let off = i % per_page;
                let free = match pg {
                    0 | 2 | 4 => true,      // 3 whole pages -> purgeable runs
                    1 => off % 2 == 1,      // alternating blocks -> no whole page -> stays warm
                    3 => off == 0,          // single block -> no whole page -> stays warm
                    _ => false,             // page 5 stays live
                };
                if free {
                    freed_count += 1;
                    drop(block);
                } else {
                    kept_live.push((i, block));
                }
            }

            let trimmed = class.trim_to(0);
            assert!(!trimmed.busy);
            assert_eq!(trimmed.given_back, 3 * page, "exactly the 3 whole pages were purged");
            let stay_blocks = per_page / 2 + 1;
            let counters = class.counters();
            assert_eq!(
                (counters.cold, counters.warm),
                (tag::as_u64(3 * page), tag::as_u64(stay_blocks * size)),
                "{counters:?}"
            );
            for (i, block) in &kept_live {
                let want = u8::try_from((i % 251) + 1).unwrap();
                assert!(block.bytes().iter().all(|&b| b == want), "kept block {i} untouched");
            }

            let retaken: Vec<LocalOwned<'_>> =
                (0..freed_count).map(|_| LocalOwned::take(&class, Fill::Any)).collect();
            assert_eq!(class.carved(), u32::try_from(total).unwrap(), "no block lost or duplicated");
            let after = class.counters();
            assert_eq!((after.warm, after.cold), (0, 0), "{after:?}");
            let mut addrs: Vec<usize> = retaken
                .iter()
                .map(|b| b.as_ptr().as_ptr().addr())
                .chain(kept_live.iter().map(|(_, b)| b.as_ptr().as_ptr().addr()))
                .collect();
            addrs.sort_unstable();
            addrs.dedup();
            assert_eq!(addrs.len(), total, "every block address distinct");
            drop(retaken);
            drop(kept_live);
        }
    }

    /// [`cold_bytes`] and [`tag::Snapshot::purged`] account for both `>= AT_ONCE` cold blocks and
    /// trimmed smaller-class cold blocks, and clean up when blocks are retaken or a class drops.
    #[test]
    fn cold_bytes_and_snapshot_purged_account_for_cold_blocks() {
        // Large (>= AT_ONCE) blocks purge immediately on drop into cold_bytes and Snapshot::purged.
        {
            let class = Class::new(AT_ONCE, 4 * AT_ONCE, None, Tag::Chunks).expect("4 MiB class");
            let mut a = LocalOwned::take(&class, Fill::Any);
            let mut b = LocalOwned::take(&class, Fill::Any);
            a.fill(0xAA);
            b.fill(0xBB);
            drop(a);
            drop(b);

            assert_eq!(class.counters().cold, tag::as_u64(2 * AT_ONCE));
            assert!(
                cold_bytes() >= 2 * AT_ONCE,
                "cold_bytes {} must include 2 * AT_ONCE ({})",
                cold_bytes(),
                2 * AT_ONCE
            );
            let snap = crate::tag::snapshot();
            assert!(
                snap.purged >= tag::as_u64(2 * AT_ONCE),
                "Snapshot::purged {} must include cold block bytes ({})",
                snap.purged,
                2 * AT_ONCE
            );
            assert_eq!(snap.resident_committed(), snap.committed.saturating_sub(snap.purged));

            let again = LocalOwned::take(&class, Fill::Zeroed);
            assert_eq!(class.counters().cold, tag::as_u64(AT_ONCE));
            assert!(cold_bytes() >= AT_ONCE);
            drop(again);
            assert_eq!(class.counters().cold, tag::as_u64(2 * AT_ONCE));
            // Dropping `class` subtracts its remaining cold bytes from `COLD_BYTES`.
        }

        // Trimmed smaller-class blocks also contribute to cold_bytes and Snapshot::purged.
        {
            let size = 256 << 10;
            let class = Class::new(size, 4 << 20, None, Tag::Chunks).expect("256 KiB class");
            let mut blocks: Vec<LocalOwned<'_>> =
                (0..4).map(|_| LocalOwned::take(&class, Fill::Any)).collect();
            for block in &mut blocks {
                block.fill(0xCC);
            }
            drop(blocks);
            assert_eq!(class.counters().cold, 0, "warm before trim");

            let trimmed = class.trim_to(0);
            assert_eq!(trimmed.given_back, 4 * size);
            assert_eq!(class.counters().cold, tag::as_u64(4 * size));
            assert!(cold_bytes() >= 4 * size);
            assert!(crate::tag::snapshot().purged >= tag::as_u64(4 * size));

            let retaken: Vec<LocalOwned<'_>> =
                (0..4).map(|_| LocalOwned::take(&class, Fill::Any)).collect();
            assert_eq!(class.counters().cold, 0);
            drop(retaken);
        }
    }
}
