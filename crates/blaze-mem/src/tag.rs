//! Counters per subsystem (docs/plan/design/memory.md "Budgets and visibility").
//!
//! Every allocator carries a [`Tag`]. Per tag this keeps the bytes it holds now (`live`), the
//! most it held (`high_water`) and the bytes it handed out in all (`allocated`, whose rate is
//! the allocation rate: [`Rate`]). Memory admission (`blaze_graph::admission`, lane core) reads
//! [`snapshot`] and [`over_budget`]; the agent API exposes the snapshot.
//!
//! Counters move at coarse grain only, never per allocation: a region's commit, a chunk taken
//! or given back, a pool's batch of 64, a frame's task ending. Each tag's counters sit on their
//! own 128-byte line, so subsystems never write each other's.
//!
//! Besides what it holds, each tag counts the address space its regions reserve and how many
//! regions it has ([`Counters::reserved`], [`Counters::regions`]), counted by the tag a region
//! was reserved for: a target without virtual memory takes a reservation whole, so the
//! reserved sum is the memory such a target needs before anything is committed.
//!
//! And each tag counts what it holds in the global heap ([`Counters::heap`]): the bytes its
//! tasks allocated through the global allocator and nobody freed yet, wherever they went (a
//! query's memo, a cache), so the global heap is named by subsystem too. The daemon's
//! allocator (`blaze_graph::arena::Counting`) keeps each tag's blocks apart, so a free is
//! taken off the tag that made the block, on whatever thread and in whatever task it happens;
//! what is allocated outside any task is [`Snapshot::heap_outside`]. It folds its counts in
//! per thread ([`heap_moved`]), as the other counters are.
//!
//! And each tag counts its global-heap churn ([`Counters::heap_allocated`],
//! [`Counters::heap_freed`]): the bytes of its blocks allocated and freed in all, never netted
//! ([`heap_churned`]). Churn far past what a tag holds is scratch that belongs on a frame: the
//! pages it leaves behind are what the allocator keeps.

use core::{cell::Cell, fmt};
// The global allocator's and the daemon's hooks (`heap_committed_by`, `heap_pages_by`,
// `resident_by`) are set once for the process: blaze-own's spinning once-cell, as `sync::Once`.
use crate::sync::{Once, once, set_once};

// `core`'s even under `cfg(blaze_check)`: the counters are process-wide statics every test
// shares, and a model execution restarts a checker atomic from its initial value and writes
// its own newest value back, which would drop the bytes of regions alive outside the model.
use core::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};

/// The subsystem memory is held for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Tag {
    Parse,
    Nameres,
    Expand,
    Infer,
    Mir,
    Codegen,
    Link,
    Store,
    Vfs,
    Usercode,
    /// Lints and diagnostics passes.
    Diagnostics,
    /// The query database's memo tables and runs.
    Query,
    /// The plane's tasks and requests, and the daemon's loop that runs them: its start and
    /// each of its turns.
    Plane,
    /// The core's I/O operations, timers and watch slots.
    Io,
    /// Interned names, paths and types.
    Intern,
    /// Workers' frames: memory a task borrows and gives back when it ends.
    Frames,
    /// Committed memory no owner holds: chunks cached for arenas, and `blocks`' free blocks
    /// (warm and cold) and what its classes committed past their carved ones. A chunk or block
    /// taken counts to its taker instead, never to both.
    Chunks,
    Api,
    /// The fuzzer's corpus and its jobs.
    Fuzz,
    /// The flight recorder's rings and the profile history's reads and flushes.
    Profile,
    Other,
    /// The trait solver's caches of solved goals: hir-ty's `tls_cache` tables and the blocks of
    /// each `GlobalCache` (rustc_type_ir).
    Solver,
    /// The store's buffer pool: its pages loaded or being
    /// loaded, counted as each run is made the process's ([`crate::Region::reuse`]) and given
    /// back ([`crate::Region::evict`]). [`Tag::Store`] keeps the store's tables and segments.
    Pool,
}

impl Tag {
    pub const COUNT: usize = 23;

    pub const ALL: [Tag; Tag::COUNT] = [
        Tag::Parse,
        Tag::Nameres,
        Tag::Expand,
        Tag::Infer,
        Tag::Mir,
        Tag::Codegen,
        Tag::Link,
        Tag::Store,
        Tag::Vfs,
        Tag::Usercode,
        Tag::Diagnostics,
        Tag::Query,
        Tag::Plane,
        Tag::Io,
        Tag::Intern,
        Tag::Frames,
        Tag::Chunks,
        Tag::Api,
        Tag::Fuzz,
        Tag::Profile,
        Tag::Other,
        Tag::Solver,
        Tag::Pool,
    ];

    pub const fn index(self) -> usize {
        match self {
            Tag::Parse => 0,
            Tag::Nameres => 1,
            Tag::Expand => 2,
            Tag::Infer => 3,
            Tag::Mir => 4,
            Tag::Codegen => 5,
            Tag::Link => 6,
            Tag::Store => 7,
            Tag::Vfs => 8,
            Tag::Usercode => 9,
            Tag::Diagnostics => 10,
            Tag::Query => 11,
            Tag::Plane => 12,
            Tag::Io => 13,
            Tag::Intern => 14,
            Tag::Frames => 15,
            Tag::Chunks => 16,
            Tag::Api => 17,
            Tag::Fuzz => 18,
            Tag::Profile => 19,
            Tag::Other => 20,
            Tag::Solver => 21,
            Tag::Pool => 22,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Tag::Parse => "parse",
            Tag::Nameres => "nameres",
            Tag::Expand => "expand",
            Tag::Infer => "infer",
            Tag::Mir => "mir",
            Tag::Codegen => "codegen",
            Tag::Link => "link",
            Tag::Store => "store",
            Tag::Vfs => "vfs",
            Tag::Usercode => "usercode",
            Tag::Diagnostics => "diagnostics",
            Tag::Query => "query",
            Tag::Plane => "plane",
            Tag::Io => "io",
            Tag::Intern => "intern",
            Tag::Frames => "frames",
            Tag::Chunks => "chunks",
            Tag::Api => "api",
            Tag::Fuzz => "fuzz",
            Tag::Profile => "profile",
            Tag::Other => "other",
            Tag::Solver => "solver",
            Tag::Pool => "pool",
        }
    }

    /// The tag of a name [`Tag::name`] gives; `None` for any other.
    pub fn from_name(name: &str) -> Option<Tag> {
        Tag::ALL.into_iter().find(|tag| tag.name() == name)
    }
}

// The meter counts frames by a tag's index: every tag has its cell (blaze-meter `TAGS`).
const _: () = assert!(Tag::COUNT <= blaze_meter::TAGS, "raise blaze-meter's TAGS");

const _: () = {
    let mut i = 0;
    let mut tags: &[Tag] = &Tag::ALL;
    while let [tag, rest @ ..] = tags {
        assert!(tag.index() == i, "Tag::ALL is in discriminant order");
        i += 1;
        tags = rest;
    }
};

impl fmt::Display for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[repr(align(128))]
struct Line {
    live: AtomicU64,
    high_water: AtomicU64,
    allocated: AtomicU64,
    /// The most one task of this tag took from its frame.
    task_peak: AtomicU64,
    /// What its tasks' frames copied to grow a block ([`Copied`]).
    grow_copies: AtomicU64,
    grow_copied: AtomicU64,
    /// What its tasks' frames abandoned in place on non-top `grow` / re-aligning `shrink`
    /// ([`crate::frame::Abandoned`]).
    grow_abandons: AtomicU64,
    grow_abandoned: AtomicU64,
    budget: AtomicU64,
    /// Address space its live regions reserve, and the most they reserved.
    reserved: AtomicU64,
    reserved_high_water: AtomicU64,
    /// Its live regions.
    regions: AtomicU64,
    /// What it holds in the global heap now, and at most ([`heap_moved`]). Signed: a block
    /// freed on one thread may be folded in before another thread folds in its allocation.
    heap: AtomicI64,
    heap_high_water: AtomicU64,
    /// Its blocks' bytes allocated, and freed, in the global heap in all ([`heap_churned`]).
    heap_allocated: AtomicU64,
    heap_freed: AtomicU64,
}

impl Line {
    const fn new() -> Line {
        Line {
            live: AtomicU64::new(0),
            high_water: AtomicU64::new(0),
            allocated: AtomicU64::new(0),
            task_peak: AtomicU64::new(0),
            grow_copies: AtomicU64::new(0),
            grow_copied: AtomicU64::new(0),
            grow_abandons: AtomicU64::new(0),
            grow_abandoned: AtomicU64::new(0),
            budget: AtomicU64::new(u64::MAX),
            reserved: AtomicU64::new(0),
            reserved_high_water: AtomicU64::new(0),
            regions: AtomicU64::new(0),
            heap: AtomicI64::new(0),
            heap_high_water: AtomicU64::new(0),
            heap_allocated: AtomicU64::new(0),
            heap_freed: AtomicU64::new(0),
        }
    }
}

static LINES: [Line; Tag::COUNT] = [const { Line::new() }; Tag::COUNT];

#[repr(align(128))]
struct Committed {
    now: AtomicU64,
    high_water: AtomicU64,
}

/// Bytes committed in every region, whatever holds them.
static COMMITTED: Committed = Committed { now: AtomicU64::new(0), high_water: AtomicU64::new(0) };

/// Address space every live region reserves, and the most it reserved: [`Committed`]'s shape,
/// on a line of its own, since reserving is rarer than committing.
static RESERVED: Committed = Committed { now: AtomicU64::new(0), high_water: AtomicU64::new(0) };

/// Of [`RESERVED`], what base-page regions reserve, now and at most: on Linux each is advised
/// `MADV_NOHUGEPAGE`, opted out of transparent huge pages whatever the host setting.
static BASE_PAGES: Committed = Committed { now: AtomicU64::new(0), high_water: AtomicU64::new(0) };

/// Committed bytes purged outside [`crate::chunks`] and [`crate::blocks`] (for example,
/// [`crate::Root`]'s purged large extents), tracked via [`purged_add`] and [`purged_sub`].
/// Signed so cross-thread reuse/purge ordering never wraps below zero; [`snapshot`] clamps at 0.
#[repr(align(128))]
struct Purged {
    now: AtomicI64,
}

static PURGED: Purged = Purged { now: AtomicI64::new(0) };

/// What the global heap holds of blocks allocated outside any task, now and at most: a [`Line`]'s
/// `heap` and `heap_high_water` for the one holder that is no tag.
#[repr(align(128))]
struct Outside {
    now: AtomicI64,
    high_water: AtomicU64,
    allocated: AtomicU64,
    freed: AtomicU64,
}

static HEAP_OUTSIDE: Outside = Outside {
    now: AtomicI64::new(0),
    high_water: AtomicU64::new(0),
    allocated: AtomicU64::new(0),
    freed: AtomicU64::new(0),
};

/// Whether the global allocator keeps blocks by tag ([`heap_by_tag`]): set once, by the
/// allocator, when it first does.
static HEAP_BY_TAG: AtomicBool = AtomicBool::new(false);

/// The global allocator keeps each tag's blocks apart, so [`Counters::heap`] is what each tag
/// holds; until this is called every block counts to [`Snapshot::heap_outside`].
pub fn heap_by_tag() {
    HEAP_BY_TAG.store(true, Ordering::Relaxed);
}

/// What the global allocator has committed from the system, its live blocks and the pages it
/// keeps free together: set once, by an allocator that can say ([`heap_committed_by`]).
static HEAP_COMMITTED: Once<fn() -> u64> = once("blaze-mem tag: the global allocator's committed bytes");

/// The global allocator says how many bytes it has committed with `committed` (mimalloc's
/// `mi_process_info`), so a [`snapshot`] can set what its live blocks hold against what it keeps
/// ([`Snapshot::heap_committed`]): a free returns a block to the allocator, which may keep its
/// pages. The first call wins; it allocates nothing and takes no lock, so an allocator may call it
/// as it makes its first heap.
pub fn heap_committed_by(committed: fn() -> u64) {
    set_once(&HEAP_COMMITTED, committed);
}

/// What the global allocator's pages hold for one tag's heap, read from the allocator's own
/// page headers ([`heap_pages`]): the gap between `committed` and `used` is memory freed and
/// kept, by whom. `empty` and `sparse` say what kind of gap: whole free pages the allocator
/// has not given back, or pages a few live blocks pin.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct HeapPages {
    /// The allocator's pages (mimalloc's: 64 KiB, 512 KiB or 4 MiB, each of one block size).
    pub pages: u64,
    /// The bytes of the blocks its pages have ever handed out or made ready (a page's capacity
    /// times its block size): what the pages hold resident, at most.
    pub committed: u64,
    /// The bytes of its live blocks, each at its size class's size.
    pub used: u64,
    /// Of `committed`, what pages with no live block hold.
    pub empty: u64,
    /// Of `committed`, what pages under a quarter in use hold, `empty` ones aside.
    pub sparse: u64,
}

/// The global allocator's walk of its pages, by tag then the pages of no tag: set once
/// ([`heap_pages_by`]).
static HEAP_PAGES: Once<fn(&mut [HeapPages; Tag::COUNT + 1])> = once("blaze-mem tag: the global allocator's page walk");

/// The global allocator says what its pages hold, heap by heap, with `walk`: it fills one
/// [`HeapPages`] a tag and a last one for the pages of no tag. The first call wins.
pub fn heap_pages_by(walk: fn(&mut [HeapPages; Tag::COUNT + 1])) {
    set_once(&HEAP_PAGES, walk);
}

/// What the global allocator's pages hold now, a tag's heap each and last the heap of no tag;
/// `None` where the allocator does not say (std's). A diagnostic read while other threads
/// allocate: each number is one page header's at some moment, so the sums are near, not exact.
pub fn heap_pages() -> Option<[HeapPages; Tag::COUNT + 1]> {
    let walk = HEAP_PAGES.get()?;
    let mut pages = [HeapPages::default(); Tag::COUNT + 1];
    walk(&mut pages);
    Some(pages)
}

/// The process's footprint as the system counts it, where the daemon says how to read it
/// ([`resident_by`]): what a limit on the process is held to and its watchdog reads.
static RESIDENT: Once<fn() -> Option<u64>> = once("blaze-mem tag: the footprint reader");

/// The process's footprint is read with `read` (macOS's physical footprint, Linux's resident
/// set): what [`resident`] says. The first call wins.
pub fn resident_by(read: fn() -> Option<u64>) {
    set_once(&RESIDENT, read);
}

/// The process's footprint now, as the system counts it ([`resident_by`]); `None` where nothing
/// says how, or the system did not answer. One system call; not for an allocator's path.
pub fn resident() -> Option<u64> {
    RESIDENT.get().and_then(|read| read())
}

/// What the global heap holds of `holder`'s blocks (`None`: made outside any task) moved by
/// `bytes`: what a thread of the global allocator gathered and folds in. Takes no lock and
/// allocates nothing, as an allocator's callee must.
#[inline]
pub fn heap_moved(holder: Option<Tag>, bytes: i64) {
    let (now, high_water) = match holder {
        Some(tag) => {
            let line = line(tag);
            (&line.heap, &line.heap_high_water)
        }
        None => (&HEAP_OUTSIDE.now, &HEAP_OUTSIDE.high_water),
    };
    let held = now.fetch_add(bytes, Ordering::Relaxed).wrapping_add(bytes);
    if bytes > 0 {
        raise(high_water, u64::try_from(held).unwrap_or(0));
    }
}

/// `holder`'s blocks (`None`: made outside any task) had `allocated` bytes allocated and
/// `freed` bytes freed in the global heap, in all: what a thread of the global allocator
/// gathered and folds in. Takes no lock and allocates nothing, as an allocator's callee must.
#[inline]
pub fn heap_churned(holder: Option<Tag>, allocated: u64, freed: u64) {
    let (into, out) = match holder {
        Some(tag) => {
            let line = line(tag);
            (&line.heap_allocated, &line.heap_freed)
        }
        None => (&HEAP_OUTSIDE.allocated, &HEAP_OUTSIDE.freed),
    };
    if allocated != 0 {
        into.fetch_add(allocated, Ordering::Relaxed);
    }
    if freed != 0 {
        out.fetch_add(freed, Ordering::Relaxed);
    }
}

fn line(tag: Tag) -> &'static Line {
    LINES.get(tag.index()).unwrap_or_else(|| crate::sync::abort())
}

#[inline]
pub(crate) const fn as_u64(bytes: usize) -> u64 {
    #[cfg(target_pointer_width = "64")]
    { u64::from_le_bytes(bytes.to_le_bytes()) }
    #[cfg(target_pointer_width = "32")]
    {
        let [a, b, c, d] = bytes.to_le_bytes();
        u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
}

/// `tag` holds `bytes` more.
pub fn add(tag: Tag, bytes: usize) {
    if bytes == 0 {
        return;
    }
    let line = line(tag);
    let now = line.live.fetch_add(as_u64(bytes), Ordering::Relaxed).wrapping_add(as_u64(bytes));
    raise(&line.high_water, live_of(now));
}

/// A line's live bytes as read: one that runs below zero for a while, as [`Tag::Chunks`] may by
/// what threads have not folded yet (`blocks::Class::fold`), reads 0, never a wrapped count.
#[inline]
fn live_of(raw: u64) -> u64 {
    if i64::try_from(raw).is_ok() { raw } else { 0 }
}

/// `high_water.fetch_max(now)`, with the read-modify-write only when `now` passes what it
/// holds: the mark never falls, so a load that sees it at or past `now` is the same answer, and
/// in steady state it costs a load of a line the caller's add just made its own.
#[inline]
fn raise(high_water: &AtomicU64, now: u64) {
    if now > high_water.load(Ordering::Relaxed) {
        high_water.fetch_max(now, Ordering::Relaxed);
    }
}

/// `tag` holds `bytes` fewer.
pub fn sub(tag: Tag, bytes: usize) {
    if bytes != 0 {
        line(tag).live.fetch_sub(as_u64(bytes), Ordering::Relaxed);
    }
}

/// `bytes` held by `from` are now held by `to` (a cached chunk taken by an arena, say).
pub fn transfer(from: Tag, to: Tag, bytes: usize) {
    if from != to {
        sub(from, bytes);
        add(to, bytes);
    }
}

/// `tag` handed out `bytes` more (the source of its allocation rate).
pub fn allocated(tag: Tag, bytes: usize) {
    if bytes != 0 {
        line(tag).allocated.fetch_add(as_u64(bytes), Ordering::Relaxed);
    }
}

/// A task's bytes a thread adds to a tag's `allocated` before folding them into the tag's line.
const FOLD_AT: u64 = 1 << 20;

/// What the thread counted and has not added to the shared lines yet, in one thread-local so
/// a kept value's take or give reaches all of it at once: each tag's `allocated` bytes (its
/// tasks' and its kept values', folded in at [`FOLD_AT`]), each tag's freed bytes (taken off
/// its line at [`FREES_FOLD_AT`]), and the net blocks given to each of `blocks`' classes' warm
/// and cold stacks (folded into the class's counts at its `GATHER`). All of it is folded at a
/// [`snapshot`] the thread takes (the classes' at `blocks::snapshot`) and when the thread
/// ends.
pub(crate) struct Gathered {
    allocated: [Cell<u64>; Tag::COUNT],
    freed: [Cell<usize>; Tag::COUNT],
    /// By class: blocks given to its warm stack less those taken off it.
    pub(crate) warm: [Cell<i32>; crate::blocks::CLASS_COUNT],
    /// By class: blocks given to its cold stack less those taken off it.
    pub(crate) cold: [Cell<i32>; crate::blocks::CLASS_COUNT],
}

impl Gathered {
    fn fold_tags(&self) {
        for (tag, (allocated, freed)) in
            Tag::ALL.into_iter().zip(self.allocated.iter().zip(&self.freed))
        {
            let bytes = allocated.replace(0);
            if bytes != 0 {
                line(tag).allocated.fetch_add(bytes, Ordering::Relaxed);
            }
            sub(tag, freed.replace(0));
        }
    }

    /// `bytes` more handed out to `tag`: what to add to its line now (0 while gathered).
    #[inline]
    pub(crate) fn allocated(&self, tag: Tag, bytes: u64) -> u64 {
        let gathered = self.allocated.get(tag.index()).unwrap_or_else(|| crate::sync::abort());
        // Account for an oversized peak directly, leaving prior bytes for the next fold.
        let Some(sum) = gathered.get().checked_add(bytes) else {
            return bytes;
        };
        if sum < FOLD_AT {
            gathered.set(sum);
            return 0;
        }
        gathered.set(0);
        sum
    }

    /// `bytes` of `tag` freed: what to take off its line now (0 while gathered).
    #[inline]
    pub(crate) fn freed(&self, tag: Tag, bytes: usize) -> usize {
        let gathered = self.freed.get(tag.index()).unwrap_or_else(|| crate::sync::abort());
        let sum = gathered.get() + bytes;
        if sum < FREES_FOLD_AT {
            gathered.set(sum);
            return 0;
        }
        gathered.set(0);
        sum
    }
}

impl Drop for Gathered {
    fn drop(&mut self) {
        self.fold_tags();
        crate::blocks::fold_thread(self);
    }
}

thread_local! {
    static GATHERED: Gathered = const {
        Gathered {
            allocated: [const { Cell::new(0) }; Tag::COUNT],
            freed: [const { Cell::new(0) }; Tag::COUNT],
            warm: [const { Cell::new(0) }; crate::blocks::CLASS_COUNT],
            cold: [const { Cell::new(0) }; crate::blocks::CLASS_COUNT],
        }
    };
}

/// `f` of the thread's gathered counts; `None` on a thread being torn down, which has nothing
/// gathered left: its caller adds straight to the lines.
#[inline]
pub(crate) fn gathered<R>(f: impl FnOnce(&Gathered) -> R) -> Option<R> {
    match GATHERED.try_with(f) {
        Ok(value) => Some(value),
        Err(_destroyed) => None,
    }
}

/// Adds `bytes` to `tag`'s `allocated` line: what a [`Gathered`] handed back to fold.
pub(crate) fn add_allocated(tag: Tag, bytes: u64) {
    if bytes != 0 {
        line(tag).allocated.fetch_add(bytes, Ordering::Relaxed);
    }
}

/// What a frame copied to grow blocks: a block that grows while it is not the frame's last
/// (another allocation came after it) moves to a new one, copied whole. A frame counts these;
/// a block growing in place costs nothing and is not counted.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Copied {
    /// Blocks moved.
    pub copies: u64,
    /// Bytes copied moving them.
    pub bytes: u64,
}

thread_local! {
    /// What the frames of the thread's ended tasks copied, never decreasing.
    static COPIED: Cell<Copied> = const { Cell::new(Copied { copies: 0, bytes: 0 }) };
}

/// What the frames of the calling thread's ended tasks copied so far, never decreasing: a
/// span's part is the difference across it ([`task_ended`] adds a task's at its end).
pub fn copied_on_thread() -> Copied {
    COPIED.try_with(Cell::get).unwrap_or_default()
}

/// Records abandoned bump-arena bytes left behind by non-top growths/shrinks on `tag` so
/// process-wide snapshots ([`snapshot`]) expose bump fragmentation per subsystem without touching
/// shared lines when `growths == 0`.
pub(crate) fn frame_abandoned(tag: Tag, growths: u64, bytes: u64) {
    if growths != 0 {
        let line = line(tag);
        line.grow_abandons.fetch_add(growths, Ordering::Relaxed);
        line.grow_abandoned.fetch_add(bytes, Ordering::Relaxed);
    }
}

/// A task of `tag` took `peak` bytes of its frame at most, all given back now, and its frame
/// copied `copied` to grow blocks. Warm, it writes no shared line: the peak is written only
/// when it rises, the bytes gather per thread, and copies, which only a task that moved a
/// block has, are added to the tag's line.
pub fn task_ended(tag: Tag, peak: usize, copied: Copied) {
    if copied.copies != 0 {
        let line = line(tag);
        line.grow_copies.fetch_add(copied.copies, Ordering::Relaxed);
        line.grow_copied.fetch_add(copied.bytes, Ordering::Relaxed);
        if let Err(_destroyed) = COPIED.try_with(|it| {
            let was = it.get();
            it.set(Copied {
                copies: was.copies.saturating_add(copied.copies),
                bytes: was.bytes.saturating_add(copied.bytes),
            });
        }) {
            // The tag totals above survive teardown of the thread's counter.
        }
    }
    // The thread's meter (D169): a task's frame reset, and the most it held, by its tag.
    blaze_meter::frame_reset(tag.index(), as_u64(peak));
    if peak == 0 {
        return;
    }
    let line = line(tag);
    let peak = as_u64(peak);
    if peak > line.task_peak.load(Ordering::Relaxed) {
        line.task_peak.fetch_max(peak, Ordering::Relaxed);
    }
    // A thread being torn down has no pending counts left: the bytes go straight to the line.
    add_allocated(tag, gathered(|it| it.allocated(tag, peak)).unwrap_or(peak));
}

/// Bytes of frees a thread gathers for a tag before taking them off its line.
const FREES_FOLD_AT: usize = 256 << 10;

pub(crate) fn committed(bytes: usize) {
    // The thread's meter (D169): pages committed on the thread that asked for them.
    blaze_meter::add(blaze_meter::Count::Mapped, as_u64(bytes));
    let now = COMMITTED.now.fetch_add(as_u64(bytes), Ordering::Relaxed) + as_u64(bytes);
    raise(&COMMITTED.high_water, now);
}

pub(crate) fn decommitted(bytes: usize) {
    COMMITTED.now.fetch_sub(as_u64(bytes), Ordering::Relaxed);
}

/// Records `bytes` of committed memory whose pages were given back to the kernel outside
/// [`crate::chunks`] and [`crate::blocks`] (such as [`crate::Root`]'s purged large extents),
/// so [`Snapshot::purged`] excludes them from the resident footprint.
pub(crate) fn purged_add(bytes: usize) {
    if bytes != 0 {
        PURGED.now.fetch_add(i64::from_ne_bytes(as_u64(bytes).to_ne_bytes()), Ordering::Relaxed);
    }
}

/// Reverses [`purged_add`] when `bytes` of purged memory are reused, decommitted, or released.
pub(crate) fn purged_sub(bytes: usize) {
    if bytes != 0 {
        PURGED.now.fetch_sub(i64::from_ne_bytes(as_u64(bytes).to_ne_bytes()), Ordering::Relaxed);
    }
}

/// A region of `tag` reserved `bytes` of address space.
pub(crate) fn reserved(tag: Tag, bytes: usize) {
    let line = line(tag);
    let now = line.reserved.fetch_add(as_u64(bytes), Ordering::Relaxed) + as_u64(bytes);
    raise(&line.reserved_high_water, now);
    line.regions.fetch_add(1, Ordering::Relaxed);
    let all = RESERVED.now.fetch_add(as_u64(bytes), Ordering::Relaxed) + as_u64(bytes);
    raise(&RESERVED.high_water, all);
}

/// A base-page region reserved `bytes` ([`BASE_PAGES`]).
pub(crate) fn base_pages(bytes: usize) {
    let now = BASE_PAGES.now.fetch_add(as_u64(bytes), Ordering::Relaxed) + as_u64(bytes);
    raise(&BASE_PAGES.high_water, now);
}

/// A base-page region gave back its reservation of `bytes`.
pub(crate) fn base_pages_released(bytes: usize) {
    BASE_PAGES.now.fetch_sub(as_u64(bytes), Ordering::Relaxed);
}

/// A region of `tag` gave back its reservation of `bytes`.
pub(crate) fn released(tag: Tag, bytes: usize) {
    let line = line(tag);
    line.reserved.fetch_sub(as_u64(bytes), Ordering::Relaxed);
    line.regions.fetch_sub(1, Ordering::Relaxed);
    RESERVED.now.fetch_sub(as_u64(bytes), Ordering::Relaxed);
}

/// The most `tag` should hold; `u64::MAX` (no limit) until set.
pub fn set_budget(tag: Tag, bytes: u64) {
    line(tag).budget.store(bytes, Ordering::Relaxed);
}

pub fn budget(tag: Tag) -> u64 {
    line(tag).budget.load(Ordering::Relaxed)
}

/// Whether `tag` holds more than its budget: admission throttles its tasks before the
/// machine runs short.
pub fn over_budget(tag: Tag) -> bool {
    let line = line(tag);
    live_of(line.live.load(Ordering::Relaxed)) > line.budget.load(Ordering::Relaxed)
}

/// What `tag` may still take before it is over budget.
pub fn headroom(tag: Tag) -> u64 {
    let line = line(tag);
    line.budget.load(Ordering::Relaxed).saturating_sub(live_of(line.live.load(Ordering::Relaxed)))
}

/// Bytes committed in every region now: [`Snapshot::committed`] without the rest of a
/// snapshot, one load.
pub fn committed_now() -> u64 {
    COMMITTED.now.load(Ordering::Relaxed)
}

/// One tag's counters at one moment.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Counters {
    pub live: u64,
    pub high_water: u64,
    pub allocated: u64,
    pub task_peak: u64,
    /// Blocks its tasks' frames moved to grow them, and the bytes that copied ([`Copied`]).
    pub grow_copies: u64,
    pub grow_copied: u64,
    /// Blocks its tasks' frames left behind in bump memory on moved grows/shrinks and their bytes
    /// ([`crate::frame::Abandoned`]).
    pub grow_abandons: u64,
    pub grow_abandoned: u64,
    pub budget: u64,
    /// Address space its live regions reserve now, and at most; how many regions it has.
    pub reserved: u64,
    pub reserved_high_water: u64,
    pub regions: u64,
    /// What it holds in the global heap now, and at most ([`heap_moved`]); 0 where the global
    /// allocator does not keep blocks by tag ([`Snapshot::heap_by_tag`]).
    pub heap: u64,
    pub heap_high_water: u64,
    /// Its blocks' bytes allocated, and freed, in the global heap in all, never netted
    /// ([`heap_churned`]): each within a megabyte per thread of what was. 0 where the global
    /// allocator does not keep blocks by tag.
    pub heap_allocated: u64,
    pub heap_freed: u64,
}

/// Every tag's counters, read with relaxed loads: each number is exact, the set is not one
/// instant (no counter is written under a lock, so none can be).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Snapshot {
    pub tags: [Counters; Tag::COUNT],
    /// Bytes committed in every region now, and at most.
    pub committed: u64,
    pub committed_high_water: u64,
    /// Address space every live region reserves now, and at most.
    pub reserved: u64,
    pub reserved_high_water: u64,
    /// Of `reserved`, what base-page regions reserve now and at most: on Linux opted out of
    /// transparent huge pages (`MADV_NOHUGEPAGE`) whatever the host setting.
    pub base_pages: u64,
    pub base_pages_high_water: u64,
    /// What the process told Linux about transparent huge pages outside our regions.
    pub thp: crate::huge::Thp,
    /// What the global heap holds of blocks allocated outside any task, or of every block
    /// where the global allocator does not keep them by tag.
    pub heap_outside: u64,
    /// What the global heap allocated, and freed, of blocks made outside any task (of every
    /// block where it keeps none by tag), in all ([`heap_churned`]).
    pub heap_outside_allocated: u64,
    pub heap_outside_freed: u64,
    /// Whether the global allocator keeps blocks by tag, so each tag's [`Counters::heap`] is
    /// what it holds ([`heap_by_tag`]).
    pub heap_by_tag: bool,
    /// Of `committed`, what is purged: free chunks whose pages were given to the kernel
    /// (`chunks::Cached::cold`), cold free blocks (`blocks::cold_bytes`), and explicitly purged
    /// extents (`purged_add` / `purged_sub`, e.g. `Root`'s purged large extents). Committed and
    /// counted to [`Tag::Chunks`] or their owner's region, but not resident, so not in the
    /// process's footprint; taken again, their pages are the process's at once. coord-108 (B5):
    /// 10 GiB of a 12.47 GiB burst of frames sat here, and a release counted it as held.
    pub purged: u64,
    /// What the global allocator has committed, its live blocks and the free pages it keeps, where
    /// it says ([`heap_committed_by`]); `None` for an allocator that does not (std's). An upper
    /// bound of what it holds resident, not a measure of it: mimalloc's count is of the pages it
    /// ever committed, and a purge, which on Unix gives the pages back (macOS's
    /// `MADV_FREE_REUSABLE`, Linux's `MADV_DONTNEED`) but keeps them committed for reuse, lowers
    /// it by nothing. coord-111 (memcap5): 37.75 GiB here with the whole process at 47.28 and
    /// blaze-mem at 21.49, so every release read "0.00 freed".
    pub heap_committed: Option<u64>,
}

impl Snapshot {
    pub fn get(&self, tag: Tag) -> Counters {
        *self.tags.get(tag.index()).unwrap_or_else(|| crate::sync::abort())
    }

    /// What every tag holds, summed.
    pub fn live(&self) -> u64 {
        self.tags.iter().map(|c| c.live).fold(0, u64::saturating_add)
    }

    /// The live regions of every tag, summed.
    pub fn regions(&self) -> u64 {
        self.tags.iter().map(|c| c.regions).fold(0, u64::saturating_add)
    }

    /// What every tag holds in the global heap, summed; the global heap's total is this and
    /// [`Snapshot::heap_outside`].
    pub fn heap(&self) -> u64 {
        self.tags.iter().map(|c| c.heap).fold(0, u64::saturating_add)
    }

    /// What blaze-mem has committed less what is purged: its part of the process's footprint.
    pub fn resident_committed(&self) -> u64 {
        self.committed.saturating_sub(self.purged)
    }

    /// What the global heap takes of the footprint, given its live bytes `live`
    /// (`blaze_graph::arena::held`): what its allocator committed where it says, which covers the
    /// live blocks and the free pages it keeps; `live` where it does not say, which is all that is
    /// known of it there.
    pub fn heap_footprint(&self, live: u64) -> u64 {
        self.heap_committed.map_or(live, |committed| committed.max(live))
    }

    /// What blaze itself takes of the process's footprint, at most: the global heap's part
    /// ([`Snapshot::heap_footprint`]) and blaze-mem's ([`Snapshot::resident_committed`]). Freed
    /// memory the allocators keep is in it, purged chunks are not; pages the heap purged are too,
    /// and committed pages never touched, so a limit is held to the system's own count where it
    /// says ([`resident`], `blaze_graph::admission::Pressure`) and to this only where it does not.
    pub fn footprint(&self, live: u64) -> u64 {
        self.heap_footprint(live).saturating_add(self.resident_committed())
    }
}

/// Sums every source of purged committed bytes: cached cold chunks, cold free blocks, and
/// explicitly tracked purged extents (clamped at 0).
fn total_purged(chunks_cold: u64, blocks_cold: usize, explicit_purged: i64) -> u64 {
    chunks_cold
        .saturating_add(as_u64(blocks_cold))
        .saturating_add(u64::try_from(explicit_purged).unwrap_or(0))
}

/// The counters now. Another thread's tasks' bytes reach `allocated` up to [`FOLD_AT`] per tag
/// late; the calling thread's are folded in first.
pub fn snapshot() -> Snapshot {
    let _ = gathered(Gathered::fold_tags);
    let blocks_cold = crate::blocks::cold_bytes();
    let mut tags = [Counters::default(); Tag::COUNT];
    for (counters, line) in tags.iter_mut().zip(&LINES) {
        *counters = Counters {
            live: live_of(line.live.load(Ordering::Relaxed)),
            high_water: line.high_water.load(Ordering::Relaxed),
            allocated: line.allocated.load(Ordering::Relaxed),
            task_peak: line.task_peak.load(Ordering::Relaxed),
            grow_copies: line.grow_copies.load(Ordering::Relaxed),
            grow_copied: line.grow_copied.load(Ordering::Relaxed),
            grow_abandons: line.grow_abandons.load(Ordering::Relaxed),
            grow_abandoned: line.grow_abandoned.load(Ordering::Relaxed),
            budget: line.budget.load(Ordering::Relaxed),
            reserved: line.reserved.load(Ordering::Relaxed),
            reserved_high_water: line.reserved_high_water.load(Ordering::Relaxed),
            regions: line.regions.load(Ordering::Relaxed),
            heap: held(&line.heap),
            heap_high_water: line.heap_high_water.load(Ordering::Relaxed),
            heap_allocated: line.heap_allocated.load(Ordering::Relaxed),
            heap_freed: line.heap_freed.load(Ordering::Relaxed),
        };
    }
    Snapshot {
        tags,
        committed: COMMITTED.now.load(Ordering::Relaxed),
        committed_high_water: COMMITTED.high_water.load(Ordering::Relaxed),
        reserved: RESERVED.now.load(Ordering::Relaxed),
        reserved_high_water: RESERVED.high_water.load(Ordering::Relaxed),
        base_pages: BASE_PAGES.now.load(Ordering::Relaxed),
        base_pages_high_water: BASE_PAGES.high_water.load(Ordering::Relaxed),
        thp: crate::huge::thp(),
        heap_outside: held(&HEAP_OUTSIDE.now),
        heap_outside_allocated: HEAP_OUTSIDE.allocated.load(Ordering::Relaxed),
        heap_outside_freed: HEAP_OUTSIDE.freed.load(Ordering::Relaxed),
        heap_by_tag: HEAP_BY_TAG.load(Ordering::Relaxed),
        purged: total_purged(
            crate::chunks::cached().cold,
            blocks_cold,
            PURGED.now.load(Ordering::Relaxed),
        ),
        heap_committed: HEAP_COMMITTED.get().map(|committed| committed()),
    }
}

/// The most the global heap held of blocks allocated outside any task (of every block where the
/// global allocator keeps none by tag): [`Snapshot::heap_outside`]'s high water, as each fold
/// ([`heap_moved`]) left it.
pub fn heap_outside_high_water() -> u64 {
    HEAP_OUTSIDE.high_water.load(Ordering::Relaxed)
}

/// A heap count as held bytes: one below 0 (a free folded in before its allocation) is 0.
fn held(count: &AtomicI64) -> u64 {
    u64::try_from(count.load(Ordering::Relaxed)).unwrap_or(0)
}

/// Allocation rate per tag, from successive snapshots. The caller gives the time (from its
/// clock effect), so the rate of a replayed run is the same as the run's.
#[derive(Clone, Debug, Default)]
pub struct Rate {
    last: Option<(u64, [u64; Tag::COUNT])>,
}

impl Rate {
    pub fn new() -> Rate {
        Rate::default()
    }

    /// Bytes per second each tag handed out since the last sample, `now_ns` in nanoseconds of
    /// a monotonic clock; zeros for the first sample or when no time passed.
    pub fn sample(&mut self, now_ns: u64, snapshot: &Snapshot) -> [u64; Tag::COUNT] {
        let mut allocated = [0; Tag::COUNT];
        for (out, counters) in allocated.iter_mut().zip(&snapshot.tags) {
            *out = counters.allocated;
        }
        let mut rate = [0; Tag::COUNT];
        if let Some((then, before)) = self.last {
            if now_ns > then {
                let elapsed = u128::from(now_ns - then);
                for ((out, now), before) in rate.iter_mut().zip(allocated).zip(before) {
                    let bytes = u128::from(now.saturating_sub(before));
                    *out = u64::try_from(bytes * 1_000_000_000 / elapsed).unwrap_or(u64::MAX);
                }
            }
        }
        self.last = Some((now_ns, allocated));
        rate
    }
}

#[cfg(test)]
mod footprint_tests {
    use super::{Counters, Snapshot, Tag, total_purged};

    const GIB: u64 = 1 << 30;
    const MIB: usize = 1 << 20;

    fn snapshot(committed: u64, purged: u64, heap_committed: Option<u64>) -> Snapshot {
        Snapshot {
            tags: [Counters::default(); Tag::COUNT],
            committed,
            committed_high_water: committed,
            reserved: 0,
            reserved_high_water: 0,
            base_pages: 0,
            base_pages_high_water: 0,
            thp: Default::default(),
            heap_outside: 0,
            heap_outside_allocated: 0,
            heap_outside_freed: 0,
            heap_by_tag: true,
            purged,
            heap_committed,
        }
    }

    /// coord-108 (B5): a release counted 10 GiB of purged chunks as held and none of the free
    /// pages mimalloc kept, so it ran on a number 8 GiB off the footprint the watchdog read.
    #[test]
    fn the_footprint_leaves_out_purged_chunks_and_counts_the_pages_the_allocator_keeps() {
        // 33 GiB committed by blaze-mem, 10 of it purged; 21.5 GiB live in the global heap in
        // 24 GiB its allocator committed.
        let it = snapshot(33 * GIB, 10 * GIB, Some(24 * GIB));
        assert_eq!(it.resident_committed(), 23 * GIB);
        assert_eq!(it.heap_footprint(21 * GIB + GIB / 2), 24 * GIB);
        assert_eq!(it.footprint(21 * GIB + GIB / 2), 47 * GIB);
        // An allocator that does not say what it committed: the live bytes are all that is known.
        assert_eq!(snapshot(33 * GIB, 10 * GIB, None).footprint(21 * GIB), 44 * GIB);
        // What it says is never below what is live (its stats lag a thread's last frees).
        assert_eq!(snapshot(0, 0, Some(GIB)).footprint(2 * GIB), 2 * GIB);
    }

    /// `total_purged` sums chunks cold bytes, blocks cold bytes, and explicit purged bytes
    /// (clamping negative cross-thread skew to 0 and saturating without overflow).
    #[test]
    fn total_purged_sums_chunks_blocks_and_explicit_extents_and_clamps_negative() {
        assert_eq!(total_purged(0, 0, 0), 0);
        assert_eq!(total_purged(10 * super::as_u64(MIB), 4 * MIB, i64::try_from(8 * MIB).expect("8 MiB")), 22 * super::as_u64(MIB));
        assert_eq!(total_purged(10 * super::as_u64(MIB), 4 * MIB, -4096), 14 * super::as_u64(MIB));
        assert_eq!(total_purged(u64::MAX, 4 * MIB, i64::try_from(8 * MIB).expect("8 MiB")), u64::MAX);
    }

    /// `purged_add` / `purged_sub` and `blocks::cold_bytes` flow into live `Snapshot::purged` and
    /// reduce `Snapshot::resident_committed` accurately.
    #[cfg(not(blaze_check))]
    #[test]
    fn snapshot_purged_includes_explicit_extents_and_blocks_cold_bytes() {
        use super::{PURGED, held, purged_add, purged_sub, snapshot as live_snapshot};
        const DELTA: usize = 64 * MIB;
        // Zero-byte updates are no-ops.
        purged_add(0);
        purged_sub(0);

        purged_add(DELTA);
        assert!(held(&PURGED.now) >= super::as_u64(DELTA));

        let block = crate::blocks::take(
            crate::blocks::AT_ONCE,
            crate::blocks::MAX_ALIGN,
            crate::blocks::Fill::Any,
            Tag::Other,
        )
        .expect("4 MiB block");
        let block_len = block.len();
        drop(block);

        assert!(
            crate::blocks::cold_bytes() >= block_len,
            "blocks::cold_bytes {} should include dropped {block_len}-byte AT_ONCE block",
            crate::blocks::cold_bytes()
        );
        let snap = live_snapshot();
        assert!(
            snap.purged >= super::as_u64(DELTA + block_len),
            "Snapshot::purged {} should include explicit {DELTA} + blocks {block_len}",
            snap.purged
        );
        assert_eq!(snap.resident_committed(), snap.committed.saturating_sub(snap.purged));

        purged_sub(DELTA);
    }
}
