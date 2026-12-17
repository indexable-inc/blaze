//! [`Arena`]: one slab of this command's own uncommitted puts, shared with the
//! pool's readers in place (the `InArena` side of [`Visibility`], the put path's seam; rule 78).
//!
//! WHY. Under [`Visibility::AfterCommit`], the next phase's workers read a put only from a
//! segment. Each phase commits from private chunks directly into segment write buffers,
//! seals the segments, flips the head and maps the result before the next phase starts.
//! Under [`Visibility::InArena`] the one copy a put makes (the worker's bytes into this arena)
//! is the copy every reader reads, in place, before any commit: a [`super::Snapshot`] taken for a
//! phase sees the records put before its take, and the commit moves to after the answer (and to
//! a checkpoint by bytes or age; blaze-cli store/plain_place.rs).
//!
//! WHAT IT IS. Three blaze-mem [`AppendVec`]s (the tree's one structure for one writer and
//! lock-free readers below a published length, rule 12), each a reservation that never moves:
//!
//! - `blocks`: the records' bytes, each record from a block boundary (16 bytes: a segment's
//!   payload alignment, so a reader that reads in place reads the same alignment either way),
//!   appended with ONE publish per record ([`Arena::append`]), so a reader that sees the length
//!   sees every byte of every record below it (publish after complete, by construction);
//! - `entries`: each SEALED run's entries, sorted by key; a run is sealed at each snapshot take
//!   ([`Arena::seal`]: the puts since the last take, sorted, appended with one publish);
//! - `runs`: each run's `(start, len)` in `entries`, published after its entries.
//!
//! A snapshot holds an [`ArenaView`]: each slab shared (`blaze_own::Arc` in the caller's
//! `Sync` allocator, `blaze_mem::Kept` of the store's tag) and its published run and block
//! watermarks. It reads runs and bytes below the corresponding watermark, so a record put
//! after the take is absent through it (the
//! oracle's word "a snapshot taken at seq N saw a record of seq N+1": arena_tests.rs).
//!
//! WHAT MAKES IT SOUND: no `unsafe` here. Every byte is borrowed from an `AppendVec` the view (or
//! the `Lent`) owns a share of, through `AppendVec::as_slice` (its published prefix, its
//! soundness argued in blaze-mem append.rs); a published slot is never written again; the
//! reservation is freed only with the last `Arc`. Nothing reuses a block, an entry or a run
//! while any view or lend holds the arena: a commit starts a fresh chain (the type says so: there
//! is no `&mut` to a shared `Arena`, and nothing takes one back but its last owner's drop).
//!
//! COST. A put: its bytes copied once into committed pages (the one copy), one release store.
//! A take: the puts since the last take sorted by key (a scratch of 56-byte entries in the
//! `Lent`'s allocator, then one copy into `entries`), two release stores. A read: per run below
//! the watermark, newest first, a binary search of its entries (32-byte key compares); a hit
//! slices the blocks: no copy, no check, no allocation, no syscall.

use core::fmt;
use core::sync::atomic::{AtomicU32, Ordering};

use blaze_int::Int;
use blaze_keyed::kind::{Namespace, Tag};
use blaze_mem::{AppendVec, Kept, MemError, OsError, Tag as MemTag};
use blaze_own::{AllocFailure, Arc, DropWith, Erased, LinearGuard, Share, cap::Vec, replace_linear};

use super::lent::LentError;

/// The put path's seam (rule 78): where a reader finds a record this command put and has not
/// committed. Chosen once, when the store's owner is made (blaze-cas `Lent::with_visibility`,
/// blaze-cli store/plain_place.rs `VISIBILITY`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Visibility {
    /// Today's: an own put is read through the `Lent` alone and is not in place
    /// (`NotInPlace::Arena`); a snapshot lists committed segments alone, so each phase commits
    /// before the next reads its records.
    AfterCommit,
    /// The one copy is the read: own puts lie in a shared [`Arena`], in place for the `Lent`'s
    /// readers and seen by every snapshot taken after them; `shared` is the `Sync` allocator
    /// the arena's shared owner is made in (the store's tag, as the snapshot's own list is:
    /// blaze-cli store.rs).
    InArena { shared: Kept },
}

/// Default block capacity of one slab: a segment's bound ([`blaze_keyed::store::SEGMENT_MOST`],
/// 4 GiB). Reserved, with pages committed as records arrive.
pub(super) const ARENA_BLOCKS: usize = blaze_int::Cast::<u64, usize>::narrow_or_stop(blaze_keyed::store::SEGMENT_MOST / 16);
/// At most this many records of one arena (rule 18: a table has a cap): 16 Mi, a record of
/// at least one block each fills `ARENA_BLOCKS` at 256 bytes a record on average.
pub(super) const ARENA_RECORDS: usize = 1 << 24;
/// At most this many runs of one arena: one each snapshot take with puts before it.
pub(super) const ARENA_RUNS: usize = 1 << 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ArenaCaps {
    pub blocks: usize,
    pub records: usize,
    pub runs: usize,
}

impl ArenaCaps {
    pub(crate) const DEFAULT: Self = Self { blocks: ARENA_BLOCKS, records: ARENA_RECORDS, runs: ARENA_RUNS };
}

/// A shared arena's memory failure, retained by value in a cloneable `LentError`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArenaMemError {
    Allocation(AllocFailure),
    Narrow(core::num::TryFromIntError),
    Reserve { tag: MemTag, bytes: usize, os: OsError },
    Commit { tag: MemTag, bytes: usize, os: OsError },
    Exhausted { tag: MemTag, reserved: usize, wanted: usize },
    TooLarge { tag: MemTag, what: &'static str, wanted: usize },
    Evict { tag: MemTag, os: OsError },
}

impl From<MemError> for ArenaMemError {
    fn from(error: MemError) -> Self {
        match error {
            MemError::Reserve { tag, bytes, os } => Self::Reserve { tag, bytes, os },
            MemError::Commit { tag, bytes, os } => Self::Commit { tag, bytes, os },
            MemError::Exhausted { tag, reserved, wanted } => Self::Exhausted { tag, reserved, wanted },
            MemError::TooLarge { tag, what, wanted } => Self::TooLarge { tag, what, wanted },
            MemError::Evict { tag, os } => Self::Evict { tag, os },
        }
    }
}

impl fmt::Display for ArenaMemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let error = match *self {
            Self::Allocation(failure) => return fmt::Display::fmt(&failure, f),
            Self::Narrow(failure) => return fmt::Display::fmt(&failure, f),
            Self::Reserve { tag, bytes, os } => MemError::Reserve { tag, bytes, os },
            Self::Commit { tag, bytes, os } => MemError::Commit { tag, bytes, os },
            Self::Exhausted { tag, reserved, wanted } => MemError::Exhausted { tag, reserved, wanted },
            Self::TooLarge { tag, what, wanted } => MemError::TooLarge { tag, what, wanted },
            Self::Evict { tag, os } => MemError::Evict { tag, os },
        };
        fmt::Display::fmt(&error, f)
    }
}

impl core::error::Error for ArenaMemError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Allocation(failure) => Some(failure),
            Self::Narrow(failure) => Some(failure),
            Self::Reserve { os, .. } | Self::Commit { os, .. } | Self::Evict { os, .. } => Some(os),
            Self::Exhausted { .. } | Self::TooLarge { .. } => None,
        }
    }
}

/// One block: sixteen bytes, at sixteen-byte alignment in the column (a page-aligned base and
/// a size of sixteen).
pub(super) type Block16 = [u8; 16];

/// A sealed record's place: its key, its first block, its length, its kind and namespace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct RunEntry {
    pub slab: u32,
    pub key: [u8; 32],
    pub block: u32,
    pub len: u32,
    pub tag: Tag,
    pub namespace: Namespace,
}

/// A run's place in `entries`. The start is assigned when reserving this slot, while the
/// length becomes readable at publication of `Arena::published_runs`.
struct RunAt {
    start: u32,
    len: AtomicU32,
}

/// One slab of own puts: see the module's docs.
pub(super) struct Arena {
    blocks: AppendVec<Block16>,
    entries: AppendVec<RunEntry>,
    runs: AppendVec<RunAt>,
    published_runs: blaze_own::CachePadded<AtomicU32>,
    caps: ArenaCaps,
}

fn reserve(what: &'static str, wanted: usize) -> impl FnOnce(MemError) -> LentError {
    move |error| LentError::ArenaReserve { what, wanted, why: Some(error.into()) }
}

impl Arena {
    /// An empty arena: three reservations, nothing committed.
    pub(super) fn with_caps(caps: ArenaCaps) -> Result<Arena, LentError> {
        let caps = ArenaCaps {
            blocks: caps.blocks.max(1),
            records: caps.records.max(1),
            runs: caps.runs.max(1),
        };
        Ok(Arena {
            blocks: AppendVec::new(caps.blocks, MemTag::Store).map_err(reserve("blocks reserved", caps.blocks))?,
            entries: AppendVec::new(caps.records, MemTag::Store).map_err(reserve("record entries reserved", caps.records))?,
            runs: AppendVec::new(caps.runs, MemTag::Store).map_err(reserve("runs reserved", caps.runs))?,
            published_runs: blaze_own::CachePadded::new(AtomicU32::new(0)),
            caps,
        })
    }

    /// Blocks published.
    pub(super) fn blocks(&self) -> u32 {
        self.blocks.len()
    }

    /// Runs published.
    pub(super) fn runs(&self) -> u32 {
        self.published_runs.load(Ordering::Acquire)
    }

    pub(super) fn entries(&self) -> u32 {
        self.entries.len()
    }

    pub(super) fn caps(&self) -> ArenaCaps {
        self.caps
    }

    pub(super) fn can_fit_put(&self, need_blocks: usize, pending_entries_in_slab: usize) -> bool {
        let caps = self.caps();
        self.blocks().widen_to::<usize>().saturating_add(need_blocks) <= caps.blocks
            && self.entries().widen_to::<usize>().saturating_add(pending_entries_in_slab).saturating_add(1) <= caps.records
            && self.runs().widen_to::<usize>() < caps.runs
    }

    /// The concatenation of `parts` (`total` bytes) copied in bulk by 16-byte chunks, padding
    /// only the final `< 16` byte tail block: returns its first block. The one writer is the
    /// `Lent`'s thread (`AppendVec::writer` stops a second).
    pub(super) fn append(&self, parts: &[&[u8]], total: usize) -> Result<u32, LentError> {
        let need = crate::ceil_ratio(total, 16).max(1);
        let wanted_bytes = need.saturating_mul(16);
        let mut writer = self.blocks.writer();
        let start = self.blocks.len();
        let start_usize = start.widen_to::<usize>();
        if start_usize.saturating_add(need) > self.caps.blocks {
            return Err(LentError::ArenaReserve { what: "bytes past the blocks reserved", wanted: wanted_bytes, why: None });
        }
        let mut next = parts.iter().copied();
        let mut rest = next.next().unwrap_or(&[]);
        // Grow the column and publish the whole record as one operation, even across parts.
        writer.try_extend_with(need, |_| {
            if let Some((block, tail)) = crate::split_prefix::<16>(rest) {
                rest = tail;
                return *block;
            }
            let mut block = [0; 16];
            let mut remaining = block.as_mut_slice();
            while !remaining.is_empty() {
                if rest.is_empty() {
                    let Some(part) = next.next() else { break };
                    rest = part;
                }
                let take = rest.len().min(remaining.len());
                let (src, tail) = rest.split_at(take);
                let (dst, unused) = remaining.split_at_mut(take);
                dst.copy_from_slice(src);
                rest = tail;
                remaining = unused;
            }
            block
        }).map_err(reserve("bytes past the blocks reserved", wanted_bytes))?;
        debug_assert_eq!(self.blocks.len().saturating_sub(start), need.saturate::<u32>());
        Ok(start)
    }

    /// The `len` bytes from `block`, when every block of them is below `upto` (a view's
    /// watermark; `u32::MAX` for the owner, which reads all it published).
    pub(super) fn bytes(&self, upto: u32, block: u32, len: u32) -> Option<&[u8]> {
        let all = self.blocks.as_slice();
        let seen = all.get(..upto.widen_to::<usize>().min(all.len()))?;
        let len = len.widen_to::<usize>();
        let need = crate::ceil_ratio(len, 16).max(1);
        let start = block.widen_to::<usize>();
        let blocks = seen.get(start..start.checked_add(need)?)?;
        blaze_own::pod::as_bytes_slice(blocks).get(..len)
    }

    /// `sorted` (entries sorted by key, of records whose blocks are published) sealed as one
    /// run: its entries published, then the run. The runs published after.
    pub(super) fn seal(&self, sorted: &[RunEntry]) -> Result<u32, LentError> {
        let count = sorted.len();
        let published = self.runs();
        if count == 0 {
            return Ok(published);
        }
        if self.entries().widen_to::<usize>().saturating_add(count) > self.caps.records {
            return Err(LentError::ArenaReserve { what: "record entries past those reserved", wanted: count, why: None });
        }
        if published.widen_to::<usize>() >= self.caps.runs {
            return Err(LentError::ArenaReserve { what: "runs past those reserved", wanted: 1, why: None });
        }
        let len = u32::try_from(count).map_err(|failure| LentError::ArenaReserve {
            what: "record entries in one run", wanted: count, why: Some(ArenaMemError::Narrow(failure)),
        })?;
        // Reserve the run slot before appending entries. If their commit fails, this slot
        // stays invisible to readers and can be reused by the next snapshot take.
        if self.runs.len() == published {
            self.runs.try_append(RunAt { start: self.entries(), len: AtomicU32::new(0) })
                .map_err(reserve("runs past those reserved", 1))?;
        }
        let run = self.runs.get(published).ok_or(LentError::ArenaReserve {
            what: "the next reserved run slot", wanted: 1, why: None,
        })?;
        let start = self.entries.try_extend_from_slice(sorted)
            .map_err(reserve("record entries past those reserved", count))?;
        debug_assert_eq!(start, run.start);
        run.len.store(len, Ordering::Relaxed);
        // After its entries: a reader that sees the run sees them and its length.
        self.published_runs.store(published + 1, Ordering::Release);
        Ok(published + 1)
    }

    /// The entry of `key` in the runs below `upto`, newest run first.
    pub(super) fn find(&self, upto: u32, key: &[u8; 32]) -> Option<RunEntry> {
        // The runs first: their entries were published before them.
        let visible = upto.min(self.runs()).widen_to::<usize>();
        let runs = self.runs.as_slice().get(..visible)?;
        let entries = self.entries.as_slice();
        for run in runs.iter().rev() {
            let len = run.len.load(Ordering::Relaxed);
            let start = run.start.widen_to::<usize>();
            let one = entries.get(start..start.checked_add(len.widen_to::<usize>())?)?;
            if let Ok(at) = one.binary_search_by(|entry| entry.key.cmp(key)) {
                return one.get(at).copied();
            }
        }
        None
    }
}

/// What a snapshot sees of a slab.
struct SlabView {
    arena: Arc<Arena, Kept>,
    runs: u32,
    blocks: u32,
}

impl SlabView {
    fn of(arena: &Arc<Arena, Kept>) -> Self {
        // The runs first: a run's records' blocks were published before it was sealed.
        let runs = arena.runs();
        let blocks = arena.blocks();
        Self { arena: arena.share(), runs, blocks }
    }
}

enum ArenaViewSlabs {
    One(SlabView),
    Many { views: Vec<SlabView>, alloc: Kept },
}

impl Drop for ArenaViewSlabs {
    fn drop(&mut self) {
        if let Self::Many { views, alloc } = self {
            replace_linear(views, Vec::new()).drop_with_fn(*alloc, drop);
        }
    }
}

/// What a snapshot sees of its shared slabs at the take, in creation order.
pub(super) struct ArenaView {
    slabs: ArenaViewSlabs,
}

impl ArenaView {
    pub(super) fn of_slabs(slabs: &[Arc<Arena, Kept>], alloc: Kept) -> Result<Option<Self>, LentError> {
        let slabs = match slabs {
            [] => return Ok(None),
            [slab] => ArenaViewSlabs::One(SlabView::of(slab)),
            [_, _, ..] => {
                let owner = Erased::new(alloc);
                let views = with (alloc = owner.handle()) { Vec::try_with_capacity(slabs.len()) };
                let views = views.map_err(|failure| LentError::ArenaReserve {
                    what: "snapshot slab views", wanted: slabs.len(), why: Some(ArenaMemError::Allocation(failure)),
                })?;
                let mut views = LinearGuard::new(views, |v: Vec<SlabView>| v.drop_with(owner.handle()));
                with (alloc = owner.handle()) {
                    views.extend_from_iter(slabs.iter().map(SlabView::of));
                }
                ArenaViewSlabs::Many { views: LinearGuard::dismiss(views), alloc }
            }
        };
        Ok(Some(Self { slabs }))
    }

    fn views(&self) -> &[SlabView] {
        match &self.slabs {
            ArenaViewSlabs::One(slab) => core::slice::from_ref(slab),
            ArenaViewSlabs::Many { views, .. } => views.as_slice(),
        }
    }

    /// The planted bug `SnapshotPlant::ShortWatermark`: the block watermark one block short, as
    /// a take that published its index before the last record's bytes would leave it.
    #[cfg(test)]
    pub(super) fn short(mut self) -> Self {
        let slabs = match &mut self.slabs {
            ArenaViewSlabs::One(slab) => core::slice::from_mut(slab),
            ArenaViewSlabs::Many { views, .. } => views.as_mut_slice(),
        };
        if let Some(last) = slabs.iter_mut().rfind(|slab| slab.blocks != 0) {
            last.blocks -= 1;
        }
        self
    }

    /// The entry of `key` in the runs this view sees (every run published by now when
    /// `unbounded`: the planted bug `SnapshotPlant::SeesLater`).
    pub(super) fn find(&self, key: &[u8; 32], unbounded: bool) -> Option<(usize, RunEntry)> {
        self.views().iter().enumerate().rev().find_map(|(idx, slab)| {
            slab.arena.find(if unbounded { u32::MAX } else { slab.runs }, key).map(|entry| (idx, entry))
        })
    }

    /// The bytes of `entry`, when they are below this view's block watermark (or anywhere
    /// published, `unbounded`).
    pub(super) fn bytes(&self, slab: usize, entry: &RunEntry, unbounded: bool) -> Option<&[u8]> {
        let view = self.views().get(slab)?;
        view.arena.bytes(if unbounded { u32::MAX } else { view.blocks }, entry.block, entry.len)
    }

    /// Runs and blocks this view sees.
    pub(super) fn seen(&self) -> (u32, u32) {
        self.views().iter().fold((0u32, 0u32), |(runs, blocks), slab| {
            (runs.saturating_add(slab.runs), blocks.saturating_add(slab.blocks))
        })
    }

    #[cfg(test)]
    pub(super) fn slabs(&self) -> usize {
        self.views().len()
    }
}

// `ArenaView` crosses to the pool's workers inside a `Snapshot`: a field that is not `Send +
// Sync` breaks the build here.
const _: fn() = || {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<ArenaView>();
};
