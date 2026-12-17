//! A reserved region: address space taken once, pages committed as the data grows, never
//! moved (docs/plan/design/memory.md "Virtual memory reserved up front").
//!
//! Growing commits the next pages in place, so every address and `u32` offset into the region
//! stays valid for its life and nothing is ever copied to grow. Commits are geometric (a
//! quarter of what is committed, at least a granule, at most 64 MB), so a region that grows to
//! `n` bytes makes `O(log n)` system calls before it reaches 64 MB and one per 64 MB after.
//! On Linux and macOS the reservation is readable and writable from the start, so growing never
//! calls `mprotect`: on Linux the new length is published first and large growths are prefaulted
//! (`os::commit`), avoiding `mmap_lock` write convoys; on macOS fresh growth needs zero syscalls
//! and regrowth into previously discarded pages below `purged_hwm` issues `MADV_FREE_REUSE`
//! (metered under `syscalls::Kind::Reuse`).
//!
//! A region of huge pages ([`crate::huge`]) commits base pages while it is at most one huge
//! page long and whole huge pages past it, so a small one costs a few base pages and a big
//! one is huge pages from its second 2 MB on (and from its first under transparent huge
//! pages, collapsed when it outgrows it).

use core::{
    ops::Range,
    ptr::NonNull,
    sync::atomic::{AtomicU8, AtomicUsize, Ordering},
};
// The mutex is `RESERVED_GROWTH`'s (below).
use std::sync::PoisonError;

use crate::{MemError, OsError, Tag, huge::Pages, os, tag};

/// The largest single commit: past it a region grows 64 MB per system call.
const MAX_STEP: usize = 64 << 20;

const UNCLAIMED: u8 = 0;
const PREFIX: u8 = 1;
const RANGES: u8 = 2;

/// Held while a region of the reserved pool grows: mapping hugetlb pages over a range replaces
/// what is there, so unlike `mprotect` two growers must never map the same range. Growth of
/// such a region is rare (once per quarter of its size, at least 2 MB), so one lock for the
/// process costs nothing measurable.
#[expect(
    clippy::disallowed_types,
    reason = "below blaze-core: blaze-mem is a dependency of blaze-core; a cold lock inside the allocator (brief-locks.md's exception): parking_lot's parking table would allocate from within an allocation; taken only as a region of the reserved pool grows, which a grower that waits needs done anyway"
)]
static RESERVED_GROWTH: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// The huge page a region of huge pages commits whole past its first.
#[inline]
fn huge_unit() -> usize {
    crate::HUGE_PAGE.max(os::page_size())
}

/// A range of reserved address space whose prefix `[base, base + committed)` is readable and
/// writable. Any thread may commit more ([`Region::ensure`]); giving pages back takes `&mut`.
pub struct Region {
    mapping: os::Reservation,
    reserved: usize,
    committed: AtomicUsize,
    /// Upper bound on offsets ever purged/discarded (`MADV_FREE_REUSABLE` on macOS):
    /// subsequent `ensure()` only issues `MADV_FREE_REUSE` over `[old_committed, new_committed.min(purged_hwm))`.
    purged_hwm: AtomicUsize,
    /// The unit of commits below [`huge_unit`], and of all of them on base pages.
    granule: usize,
    pages: Pages,
    /// The NUMA node its pages are preferred on, once placed ([`Region::bind_node`]).
    node: Option<u32>,
    /// Made by [`Region::reserve_sparse`]: every byte readable and writable from the start, and
    /// `committed` the prefix its owner said it uses.
    sparse: bool,
    /// Chosen once, before publishing a prefix or charging a range. Separate counter
    /// checks would let both modes win concurrently, or forget the mode on last eviction.
    sparse_mode: AtomicU8,
    /// Of a sparse region counted by ranges ([`Region::reuse`], [`Region::evict`]), the bytes
    /// made the process's and not given back since: what its tag holds of it besides
    /// `committed`, which such a region leaves at what its reservation counted.
    held: AtomicUsize,
    tag: Tag,
}

// SAFETY: the mapping is process-wide and can be released on any thread. Moving Region
// transfers its sole release obligation, without moving or dropping any values in it.
unsafe impl Send for Region {}
// SAFETY: shared operations expose only raw pointers. Counters are atomic, overlapping
// commits preserve data, and RESERVED_GROWTH serializes replacement of unpublished pages.
// Purge and eviction require the caller to exclude conflicting accesses.
unsafe impl Sync for Region {}

impl Region {
    /// Reserves `bytes` (rounded up to whole pages) for `tag`, committing nothing.
    pub fn reserve(bytes: usize, tag: Tag) -> Result<Region, MemError> {
        Region::placed(bytes, Pages::Base, None, tag)
    }

    /// As [`Region::reserve`], made of the huge pages this process uses ([`crate::huge`]):
    /// for the big, randomly read regions (frames, interners, memo and node tables, the
    /// store's index). Base pages while it is at most 2 MB long, whole huge pages past it.
    /// Errs when `BLAZE_HUGE_PAGES` names pages the system cannot give.
    pub fn reserve_huge(bytes: usize, tag: Tag) -> Result<Region, MemError> {
        Region::placed(bytes, Region::chosen(bytes, tag)?, None, tag)
    }

    /// As [`Region::reserve`], made of `pages` whatever the process chose: to compare them in
    /// one process (the tests, the bench). [`Pages::Reserved`] is an error but on Linux.
    pub fn reserve_pages(bytes: usize, pages: Pages, tag: Tag) -> Result<Region, MemError> {
        if pages == Pages::Reserved {
            os::reserved_pool().map_err(|os| MemError::Reserve { tag, bytes, os })?;
        }
        Region::placed(bytes, pages, None, tag)
    }

    /// As [`Region::reserve`], its pages preferred on NUMA node `node` from the first
    /// (see [`Region::bind_node`] for what each system does).
    pub fn reserve_on(bytes: usize, node: u32, tag: Tag) -> Result<Region, MemError> {
        Region::placed(bytes, Pages::Base, Some(node), tag)
    }

    /// As [`Region::reserve_huge`], its pages preferred on NUMA node `node` from the first.
    pub fn reserve_huge_on(bytes: usize, node: u32, tag: Tag) -> Result<Region, MemError> {
        Region::placed(bytes, Region::chosen(bytes, tag)?, Some(node), tag)
    }

    /// A sparse region: every byte of `bytes` (rounded up to whole granules) readable and
    /// writable from the start, reading zeros until written, and only the pages touched ever
    /// backed by memory (Linux and macOS; base pages, never huge ones). [`Region::ensure`] does
    /// no system call here: it counts the prefix the owner says it writes as committed, so
    /// the tag holds what the table uses, not what it could reach. For a table read at any
    /// index but written in a few (the query database's page directories): a read past the
    /// committed prefix is valid and finds zero. Windows commits it whole, and counts it so.
    /// Never decommitted ([`Region::decommit_after`] refuses).
    ///
    /// Its owner counts what it uses one of two ways, never both: a prefix ([`Region::ensure`]),
    /// or ranges anywhere in it, each made the process's with [`Region::reuse`] and given back
    /// with [`Region::evict`] (the store's buffer pool, whose
    /// windows are slots of 1 GiB in a reservation of terabytes). Mixing them panics, naming the
    /// region.
    pub fn reserve_sparse(bytes: usize, tag: Tag) -> Result<Region, MemError> {
        let granule = os::page_size().max(64 << 10);
        let reserved = crate::align::checked_align_up(bytes.max(1), granule)
            .filter(|&size| size <= (usize::MAX >> 1))
            .ok_or(MemError::TooLarge { tag, what: "a reservation", wanted: bytes })?;
        let res = os::reserve_sparse(reserved).map_err(|os| MemError::Reserve {
            tag,
            bytes: reserved,
            os,
        })?;
        tag::reserved(tag, reserved);
        tag::base_pages(reserved);
        let region = Region {
            mapping: res,
            reserved,
            committed: AtomicUsize::new(0),
            purged_hwm: AtomicUsize::new(0),
            granule,
            pages: Pages::Base,
            node: None,
            sparse: true,
            sparse_mode: AtomicU8::new(UNCLAIMED),
            held: AtomicUsize::new(0),
            tag,
        };
        if cfg!(windows) {
            region.publish(reserved);
        }
        Ok(region)
    }

    fn chosen(bytes: usize, tag: Tag) -> Result<Pages, MemError> {
        crate::huge::chosen().map_err(|os| MemError::Reserve { tag, bytes, os })
    }

    fn placed(bytes: usize, pages: Pages, node: Option<u32>, tag: Tag) -> Result<Region, MemError> {
        let granule = os::page_size().max(64 << 10);
        let whole = if pages.is_huge() { huge_unit() } else { granule };
        let reserved = crate::align::checked_align_up(bytes.max(1), whole)
            .filter(|&size| size <= (usize::MAX >> 1))
            .ok_or(MemError::TooLarge { tag, what: "a reservation", wanted: bytes })?;
        let transparent = pages == Pages::Transparent;
        let res = match node {
            Some(node) => os::reserve_on(reserved, transparent, node),
            None => os::reserve(reserved, transparent),
        }
        .map_err(|os| MemError::Reserve { tag, bytes: reserved, os })?;
        tag::reserved(tag, reserved);
        if pages == Pages::Base {
            tag::base_pages(reserved);
        }
        Ok(Region {
            mapping: res,
            reserved,
            committed: AtomicUsize::new(0),
            purged_hwm: AtomicUsize::new(0),
            granule,
            pages,
            node,
            sparse: false,
            sparse_mode: AtomicU8::new(PREFIX),
            held: AtomicUsize::new(0),
            tag,
        })
    }

    /// The unit a commit or decommit ending at `len` is rounded to: whole huge pages past the
    /// first on huge pages, the granule below it and on base pages.
    #[inline]
    fn unit(&self, len: usize) -> usize {
        if self.pages.is_huge() && len > huge_unit() { huge_unit() } else { self.granule }
    }

    /// Prefers NUMA node `node` for the region's pages not yet made, so a worker's memory is
    /// on its own node. Per system, with no other path when it cannot:
    ///
    /// - Linux: `mbind` with `MPOL_PREFERRED` over the whole reservation (pages go to `node`
    ///   while it has room, elsewhere after); a kernel without NUMA has node 0 alone.
    /// - Windows: a range's node is chosen when it is reserved ([`Region::reserve_on`]), so
    ///   this is an error unless the region was reserved on `node` or the machine has that one
    ///   node.
    /// - macOS (and targets without virtual memory): one memory node; node 0 is where the
    ///   memory is, any other an error.
    ///
    /// Pages already made stay where they are. A decommit keeps the placement.
    pub fn bind_node(&mut self, node: u32) -> Result<(), MemError> {
        if self.node == Some(node) {
            return Ok(());
        }
        // SAFETY: the range is this region's whole reservation, alive while `self` is, and a
        // policy change touches no data.
        unsafe { os::bind(self.base(), self.reserved, node) }.map_err(|os| MemError::Reserve {
            tag: self.tag,
            bytes: self.reserved,
            os,
        })?;
        self.node = Some(node);
        Ok(())
    }

    /// The NUMA node its pages are preferred on, if placed.
    pub fn node(&self) -> Option<u32> {
        self.node
    }

    pub fn base(&self) -> NonNull<u8> {
        self.mapping.base
    }

    /// The address `offset` bytes into the reservation.
    ///
    /// # Panics
    ///
    /// When `offset > reserved`, naming both and the region's tag. The check runs in every
    /// build: this is a safe fn, and past the reservation `base + offset` could wrap to null.
    #[inline]
    #[track_caller]
    pub fn at(&self, offset: usize) -> NonNull<u8> {
        if offset > self.reserved {
            self.past_reservation(offset);
        }
        // SAFETY: the reservation bound was checked above.
        unsafe { self.at_unchecked(offset) }
    }

    /// [`Region::at`] without its check, for a caller whose own bound already implies it, on a
    /// path where the compare shows: the query database's `Dense::place`, `Dense::get_mut` and
    /// `Dense::slice`, whose indexes are below a length it reserved for.
    ///
    /// # Safety
    ///
    /// `offset <= self.reserved()`.
    #[inline(always)]
    pub unsafe fn at_unchecked(&self, offset: usize) -> NonNull<u8> {
        debug_assert!(offset <= self.reserved);
        NonNull::new(self.base().as_ptr().wrapping_add(offset))
            .unwrap_or_else(|| self.past_reservation(offset))
    }

    #[cold]
    #[inline(never)]
    #[track_caller]
    fn past_reservation(&self, offset: usize) -> ! {
        panic!(
            "byte {offset} of a {:?} region of {} reserved bytes: past its reservation",
            self.tag, self.reserved,
        )
    }

    pub fn reserved(&self) -> usize {
        self.reserved
    }

    /// Bytes from the base that are committed: readable and writable now (of a sparse region,
    /// [`Region::reserve_sparse`], the prefix its owner uses; every byte of one is readable).
    pub fn committed(&self) -> usize {
        self.committed.load(Ordering::Acquire)
    }

    pub fn tag(&self) -> Tag {
        self.tag
    }

    pub fn is_huge(&self) -> bool {
        self.pages.is_huge()
    }

    /// What its pages are.
    pub fn pages(&self) -> Pages {
        self.pages
    }

    /// Makes at least `[base, base + len)` readable and writable. Lock-free but on the
    /// reserved pool: threads that grow at once may commit overlapping pages, which is
    /// harmless, and each byte is counted once. Errs when `len` passes the reservation or the
    /// kernel refuses.
    #[inline]
    pub fn ensure(&self, len: usize) -> Result<(), MemError> {
        // Windows commits the whole sparse reservation at creation, so even the
        // first prefix request takes this fast path.
        #[cfg(windows)]
        if self.sparse && len != 0 && len <= self.reserved {
            self.claim_mode(PREFIX, "committing a prefix of");
        }
        if len <= self.committed.load(Ordering::Acquire) {
            return Ok(());
        }
        self.grow(len)
    }

    /// What [`Region::ensure`]`(len)` would leave committed, by the same geometric rule, as
    /// the region stands now: for an owner that reserves the growth from a limit first.
    pub fn committed_after(&self, len: usize) -> Result<usize, MemError> {
        if len > self.reserved {
            return Err(MemError::Exhausted {
                tag: self.tag,
                reserved: self.reserved,
                wanted: len,
            });
        }
        let from = self.committed.load(Ordering::Acquire);
        if len <= from {
            return Ok(from);
        }
        let step = (from / 4).clamp(self.granule, MAX_STEP.max(self.granule));
        let want = len.max(from + step);
        Ok(crate::align::checked_align_up(want, self.unit(want))
            .unwrap_or(self.reserved)
            .min(self.reserved))
    }

    #[cold]
    fn grow(&self, len: usize) -> Result<(), MemError> {
        if self.pages == Pages::Reserved {
            let _one = RESERVED_GROWTH.lock().unwrap_or_else(PoisonError::into_inner);
            return self.grow_reserved(len);
        }
        let from = self.committed.load(Ordering::Acquire);
        let target = self.committed_after(len)?;
        if target <= from {
            return Ok(());
        }
        if self.sparse {
            self.claim_mode(PREFIX, "committing a prefix of");
            // Readable and writable already: only the count moves.
            self.publish(target);
            return Ok(());
        }
        if os::RESERVATION_WRITABLE {
            #[cfg(target_os = "macos")]
            {
                // Readable and writable already (`os::reserve` with `MAP_NORESERVE`): fresh growth
                // issues zero syscalls. Only pages below `purged_hwm` that may have been marked
                // `MADV_FREE_REUSABLE` need `MADV_FREE_REUSE` before `publish` exposes them.
                let hwm = self.purged_hwm.load(Ordering::Acquire);
                let reuse_end = target.min(hwm);
                if from < reuse_end {
                    let page = os::page_size();
                    let start = crate::align::align_down(from, page);
                    let end = crate::align::checked_align_up(reuse_end, page)
                        .unwrap_or(self.reserved)
                        .min(self.reserved);
                    if end > start {
                        // SAFETY: `[start, end)` is page-aligned and inside this live writable
                        // reservation; marking it reused before publishing `target` ensures no
                        // thread writes to pages the kernel still considers reusable.
                        unsafe { os::reuse(self.at(start), end - start) }.map_err(|os| {
                            MemError::Commit { tag: self.tag, bytes: end - start, os }
                        })?;
                    }
                }
                self.publish(target);
                return Ok(());
            }
            #[cfg(not(target_os = "macos"))]
            {
                // Readable and writable already (Linux, `os::reserve`), so the length is published
                // first and the pages it adds prefaulted after, by the one thread whose publish
                // moved it: a grower that lost the race, and every thread that touches the new
                // pages meanwhile, goes on (a touch before the prefault faults its page in, which
                // the prefault then leaves alone). Past its first 2 MiB a huge region is advised
                // huge pages already, so each 2 MiB's first touch makes one; its first 2 MiB, base
                // pages while small, is advised and collapsed once, as it grows past them.
                if let Some(before) = self.publish(target) {
                    let start = crate::align::align_down(before, os::page_size());
                    // SAFETY: `[start, target)` is page-aligned and inside the reservation
                    // (`target <= reserved`), which lives as long as `self`.
                    unsafe { os::commit(self.at(start), target - start) }.map_err(|os| {
                        MemError::Commit { tag: self.tag, bytes: target - start, os }
                    })?;
                    let unit = huge_unit();
                    if self.pages == Pages::Transparent && before <= unit && target > unit {
                        // SAFETY: `[base, base + unit)` is huge-aligned (the reservation's base is)
                        // and committed (`target > unit`), inside the reservation.
                        unsafe { os::promote_first(self.base(), unit) };
                    }
                }
                return Ok(());
            }
        }
        let start = crate::align::align_down(from, os::page_size());
        // SAFETY: both ends are page-aligned, even after a sub-granule discard. The
        // range stays in this live reservation and overlapping commits preserve data.
        unsafe { os::commit(self.at(start), target - start) }.map_err(|os| MemError::Commit {
            tag: self.tag,
            bytes: target - start,
            os,
        })?;
        let unit = huge_unit();
        if self.pages == Pages::Transparent && from > 0 && from < unit && target > unit {
            // SAFETY: the first unit is committed and in bounds. Only Linux requires
            // huge alignment, which its reservation provides. Other targets do nothing.
            unsafe { os::collapse(self.base(), unit) };
        }
        self.publish(target);
        Ok(())
    }

    /// [`Region::grow`] on the reserved pool, under [`RESERVED_GROWTH`]: the first huge page's
    /// worth in base pages, each huge page past it mapped once from the pool.
    fn grow_reserved(&self, len: usize) -> Result<(), MemError> {
        let from = self.committed.load(Ordering::Acquire);
        let target = self.committed_after(len)?;
        if target <= from {
            return Ok(());
        }
        let unit = huge_unit();
        let base_end = target.min(unit);
        if from < base_end {
            // SAFETY: even a sub-granule discard leaves a page-aligned prefix. The rest
            // up to base_end lies inside the reservation and never uses pool mappings.
            unsafe { os::commit(self.at(from), base_end - from) }
                .map_err(|os| MemError::Commit { tag: self.tag, bytes: base_end - from, os })?;
        }
        let huge_from = from.max(unit);
        if target > huge_from {
            debug_assert!(huge_from % unit == 0 && target % unit == 0);
            // SAFETY: `[huge_from, target)` is huge-aligned (committed lengths past one huge
            // page are whole huge pages, `unit`), inside the reservation and not committed
            // (`huge_from >= from`), so nothing reaches it; the lock held makes this the only
            // commit of it.
            return unsafe {
                os::commit_reserved(self.at(huge_from), target - huge_from, self.node, || {
                    self.publish(target);
                })
            }
            .map_err(|os| MemError::Commit { tag: self.tag, bytes: target - huge_from, os });
        }
        self.publish(target);
        Ok(())
    }

    /// Publishes `[base, base + target)` as committed and counts what it adds: counted before
    /// it is published, so a thread whose `ensure` sees the new length (and hands the bytes on
    /// to another tag, as `chunks::take` does) comes after the count, and a tag's live bytes
    /// never fall below zero. A grower that loses the race takes its count back; meanwhile the
    /// high-water mark may read high. Says what was committed before, when this call moved it.
    fn publish(&self, target: usize) -> Option<usize> {
        let mut before = self.committed.load(Ordering::Acquire);
        while target > before {
            tag::add(self.tag, target - before);
            // Release: the commit, and the count, are ordered before a reader that sees the
            // new length.
            match self.committed.compare_exchange_weak(
                before,
                target,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    tag::committed(target - before);
                    return Some(before);
                }
                Err(now) => {
                    tag::sub(self.tag, target - before);
                    before = now;
                }
            }
        }
        None
    }

    /// Gives every page past the first `keep` bytes (rounded up to a granule, or to a huge page
    /// past the first on huge pages) back to the kernel: what a frame or table does after a
    /// burst, so resident memory returns to the working set.
    ///
    /// # Errors
    ///
    /// On a sparse region ([`Region::reserve_sparse`]), whose bytes must stay readable: its
    /// owner reads past the committed prefix. An OS error can leave a shortened prefix;
    /// call [`Region::ensure`] before accessing the suffix again.
    pub fn decommit_after(&mut self, keep: usize) -> Result<(), OsError> {
        if self.sparse {
            return Err(OsError::SparseDecommit { tag: self.tag, reserved: self.reserved });
        }
        let keep = crate::align::checked_align_up(keep, self.unit(keep))
            .unwrap_or(self.reserved)
            .min(self.reserved);
        let committed = *self.committed.get_mut();
        if keep >= committed {
            return Ok(());
        }
        // The syscall meter can unwind after a successful remap. Withdraw the suffix
        // first so ensure cannot take its fast path over a PROT_NONE mapping.
        *self.committed.get_mut() = keep;
        tag::sub(self.tag, committed - keep);
        tag::decommitted(committed - keep);
        // SAFETY: the old suffix lies in the live mapping and covers whole pages
        // (whole pool pages past the first huge unit). Exclusive access retires it.
        let remapped = match unsafe { os::decommit(self.at(keep), committed - keep, self.pages) } {
            Ok(remapped) => remapped,
            Err(error) => {
                // A refused decommit leaves the old pages accessible.
                self.publish(committed);
                return Err(error);
            }
        };
        // If `[keep, committed)` covered everything up to `purged_hwm` and was remapped with fresh
        // zero pages (macOS `MAP_FIXED`), no page at `>= keep` remains `MADV_FREE_REUSABLE`.
        if remapped {
            let hwm = self.purged_hwm.get_mut();
            if committed >= *hwm {
                *hwm = (*hwm).min(keep);
            }
        }
        #[cfg(target_os = "linux")]
        if let (true, Some(node)) = (remapped, self.node) {
            // SAFETY: the range just mapped afresh, inside this live reservation and holding no
            // page; the new mapping lost the placement, which this puts back.
            unsafe { os::bind(self.at(keep), committed - keep, node) }?;
        }
        Ok(())
    }

    /// Discards every page at `>= align_up(keep, page)` (rounded up to a huge page past the first
    /// on huge-page regions) without promising zero-fill on recommit:
    ///
    /// - macOS: single `madvise(MADV_FREE_REUSABLE)` (drops `phys_footprint` immediately, zero
    ///   `MAP_FIXED`, zero VMA split) and raises `purged_hwm` so subsequent [`Region::ensure`]
    ///   issues `MADV_FREE_REUSE` only over `[old_committed, new_committed.min(purged_hwm))`.
    /// - Linux: `madvise(MADV_DONTNEED)` (read-lock only; never `MAP_FIXED` except hugetlb
    ///   [`Pages::Reserved`]).
    ///
    /// # Errors
    ///
    /// On a sparse region ([`Region::reserve_sparse`]), whose bytes must stay readable.
    /// An OS error can leave a shortened prefix, as in [`Region::decommit_after`].
    pub fn discard_after(&mut self, keep: usize) -> Result<(), OsError> {
        if self.sparse {
            return Err(OsError::SparseDecommit { tag: self.tag, reserved: self.reserved });
        }
        let align = if self.pages.is_huge() && keep > huge_unit() {
            huge_unit()
        } else {
            os::page_size()
        };
        let keep = crate::align::checked_align_up(keep, align)
            .unwrap_or(self.reserved)
            .min(self.reserved);
        let committed = *self.committed.get_mut();
        if keep >= committed {
            return Ok(());
        }
        // As for decommit_after, retire pages before the meter can unwind. Include
        // them in reuse tracking even if it unwinds just after MADV_FREE_REUSABLE.
        *self.committed.get_mut() = keep;
        tag::sub(self.tag, committed - keep);
        tag::decommitted(committed - keep);
        let old_hwm = *self.purged_hwm.get_mut();
        *self.purged_hwm.get_mut() = old_hwm.max(committed);
        // SAFETY: the exclusively retired suffix covers whole pages in our live
        // reservation, including whole huge pages wherever it intersects the pool.
        let remapped = match unsafe { os::discard(self.at(keep), committed - keep, self.pages) } {
            Ok(remapped) => remapped,
            Err(error) => {
                // No replacement took place. Restore the original prefix and accounting.
                *self.purged_hwm.get_mut() = old_hwm;
                self.publish(committed);
                return Err(error);
            }
        };
        if remapped {
            *self.purged_hwm.get_mut() = old_hwm;
        }
        #[cfg(target_os = "linux")]
        if let (true, Some(node)) = (remapped, self.node) {
            // SAFETY: the range just mapped afresh, inside this live reservation and holding no
            // page; the new mapping lost the placement, which this puts back.
            unsafe { os::bind(self.at(keep), committed - keep, node) }?;
        }
        Ok(())
    }

    /// Lets the kernel reclaim the pages of `[from, from + len)` (rounded inward to pages)
    /// while they stay reserved; their contents become unspecified, and [`Region::reuse`] makes
    /// them the process's again before they are touched. Pages of the reserved pool are kept:
    /// one given back would be faulted in again on the next touch, which kills the process
    /// when the pool has none free. Returns the bytes given back: 0 when the kernel refused
    /// them, the region is sparse (use [`Region::evict`]), or the target gives none back.
    ///
    /// # Safety
    ///
    /// No live references may cover the pages. Exclude access during purge and until
    /// [`Region::reuse`] succeeds, then initialize the bytes before reading them.
    pub unsafe fn purge(&self, from: usize, len: usize) -> usize {
        // A sparse prefix cannot be recommitted by reuse (it requires range mode).
        // In particular, MEM_DECOMMIT would leave ensure reporting inaccessible pages.
        if self.sparse {
            return 0;
        }
        let page = os::page_size();
        let Some(start) = crate::align::checked_align_up(from, page) else { return 0 };
        let mut end =
            crate::align::align_down(from.saturating_add(len), page).min(self.committed());
        if self.pages == Pages::Reserved {
            end = end.min(huge_unit());
        }
        if end <= start {
            return 0;
        }
        // Record a conservative bound before the meter can unwind after purge.
        self.purged_hwm.fetch_max(end, Ordering::Release);
        // SAFETY: [start, end) contains only whole committed pages of this reservation.
        // The caller excludes references and access until reuse.
        if unsafe { os::purge(self.at(start), end - start) } {
            end - start
        } else {
            0
        }
    }

    /// Sorts and coalesces adjacent or overlapping page-aligned byte ranges within the committed
    /// portion of this region and purges them in batches, returning total bytes purged:
    ///
    /// - Linux: up to 256 ranges per `process_madvise(PIDFD_SELF_THREAD_GROUP, MADV_DONTNEED)`
    ///   call (one TLB shootdown per batch; single coalesced range uses `madvise`).
    /// - macOS: one `madvise(MADV_FREE_REUSABLE)` per coalesced contiguous run, raising
    ///   `purged_hwm` so reuse tracking stays sound.
    ///
    /// Each input range is rounded inward to whole pages and clamped to the purgeable committed
    /// prefix (base pages only on [`Pages::Reserved`]). Sparse regions return zero as in
    /// [`Region::purge`]. Allocates nothing on the heap.
    ///
    /// # Safety
    ///
    /// As for [`Region::purge`] for each range. In particular, `ranges` itself must
    /// remain outside all pages being purged.
    pub unsafe fn purge_batch(&self, ranges: &[Range<usize>]) -> usize {
        if self.sparse || ranges.is_empty() {
            return 0;
        }
        let page = os::page_size();
        let mut limit = self.committed();
        if self.pages == Pages::Reserved {
            limit = limit.min(huge_unit());
        }
        if limit == 0 {
            return 0;
        }
        let mut buf: [Range<usize>; os::EVICT_BATCH] = core::array::from_fn(|_| 0..0);
        let mut len = 0usize;
        let mut total = 0usize;

        let coalesce = |buf: &mut [Range<usize>], count: usize| -> usize {
            let active = buf.get_mut(..count).unwrap_or_else(|| crate::sync::abort());
            active.sort_unstable_by_key(|r| r.start);
            let mut merged = 0usize;
            for i in 0..count {
                let Some((start, end)) = active.get(i).map(|r| (r.start, r.end)) else { continue };
                if merged > 0 {
                    if let Some(prev) = active.get_mut(merged - 1) {
                        if start <= prev.end {
                            if end > prev.end {
                                prev.end = end;
                            }
                            continue;
                        }
                    }
                }
                if let Some(slot) = active.get_mut(merged) {
                    *slot = start..end;
                }
                merged += 1;
            }
            merged
        };

        let flush = |batch: &[Range<usize>], total: &mut usize| -> bool {
            let Some(last) = batch.last() else { return true };
            let asked: usize = batch.iter().map(Range::len).sum();
            // Sorted disjoint runs end at or before last.end. As in purge, track
            // even a partial batch if the syscall meter unwinds after a call.
            self.purged_hwm.fetch_max(last.end, Ordering::Release);
            // SAFETY: every range in `batch` is non-empty, page-aligned, inside [0, limit)
            // of this live reservation, and inaccessible to callers until reuse.
            let given = unsafe { os::purge_batch(self.base(), batch) };
            let Some(sum) = total.checked_add(given) else { return false };
            *total = sum;
            given == asked
        };

        // Ordered inputs stream once. For arbitrary order, a full buffer keeps
        // its lower half and finishes collecting that address window before
        // flushing. Revisit only the unprocessed suffix of the address space.
        // Clipping both ends also splits any run straddling a window boundary.
        let ordered = ranges.len() > os::EVICT_BATCH
            && ranges.iter().zip(ranges.iter().skip(1)).all(|(a, b)| a.start <= b.start);
        let mut floor = 0;
        'windows: while floor < limit {
            let mut ceiling = limit;
            for r in ranges {
                let Some(start) = crate::align::checked_align_up(r.start, page) else { continue };
                let start = start.max(floor);
                let end = crate::align::align_down(r.end, page).min(ceiling);
                if end <= start {
                    continue;
                }
                let slot = buf.get_mut(len).unwrap_or_else(|| crate::sync::abort());
                *slot = start..end;
                len += 1;
                if len == os::EVICT_BATCH {
                    len = coalesce(&mut buf, len);
                    if len >= os::EVICT_BATCH / 2 {
                        if ordered {
                            // Later ranges cannot start before the final run.
                            let (last, prefix) = buf.get(..len)
                                .and_then(|runs| runs.split_last())
                                .unwrap_or_else(|| crate::sync::abort());
                            floor = last.start;
                            if !flush(prefix, &mut total) {
                                break 'windows;
                            }
                            let carry = last.clone();
                            *buf.first_mut().unwrap_or_else(|| crate::sync::abort()) = carry;
                            len = 1;
                        } else if ranges.len() > os::EVICT_BATCH {
                            len /= 2;
                            ceiling = buf.get(..len)
                                .and_then(|runs| runs.last())
                                .unwrap_or_else(|| crate::sync::abort())
                                .end;
                        }
                    }
                }
            }
            len = coalesce(&mut buf, len);
            let batch = buf.get(..len).unwrap_or_else(|| crate::sync::abort());
            if !flush(batch, &mut total) {
                break;
            }
            len = 0;
            floor = ceiling;
        }
        total
    }

    /// Makes `[from, from + len)` (rounded out to pages), which [`Region::purge`] may have given
    /// back in part, the process's again before it is written: macOS counts the pages back
    /// into the footprint, Windows commits them; elsewhere nothing to do. An error when the
    /// kernel refuses reuse on macOS or commitment on Windows.
    ///
    /// Of a sparse region ([`Region::reserve_sparse`]) counted by ranges, it is how a range
    /// becomes the owner's: any range of the reservation, page-aligned at both ends, counted to
    /// the region's tag from now until [`Region::evict`] gives it back. On macOS the pages,
    /// which an eviction marked reusable, count in the footprint again before they are written
    /// (`MADV_FREE_REUSE`), and their bytes are unspecified, so its owner writes all of them
    /// (the pool's loader zeroes what a short read left, [`crate::racy::zero`]); on Linux they
    /// read zeros until written. Its owner reuses a range it does not hold: one held already
    /// would be counted twice.
    ///
    /// Returns [`MemError::TooLarge`] if the page-rounded end of a non-sparse range
    /// overflows, or [`MemError::Exhausted`] if sparse accounting would exceed the reservation.
    ///
    /// # Panics
    ///
    /// When the representable range passes what is committed, naming both and the region's tag: only pages
    /// once committed are ever purged. Of a sparse region, when the range is not page-aligned,
    /// passes the reservation, or the region is counted by its prefix ([`Region::ensure`]),
    /// naming the region.
    #[track_caller]
    pub fn reuse(&self, from: usize, len: usize) -> Result<(), MemError> {
        if self.sparse {
            return self.reuse_range(from, len);
        }
        let page = os::page_size();
        let start = crate::align::align_down(from, page);
        let end = from.checked_add(len)
            .and_then(|end| crate::align::checked_align_up(end, page))
            .ok_or(MemError::TooLarge {
                tag: self.tag,
                what: "the end of a reuse range",
                wanted: usize::MAX,
            })?;
        let committed = self.committed();
        assert!(
            end <= committed,
            "reusing bytes {from} to {} of a {:?} region with {committed} committed: past what it committed",
            from.saturating_add(len),
            self.tag,
        );
        if end <= start {
            return Ok(());
        }
        // SAFETY: `[start, end)` is page-aligned, inside the committed prefix of this live
        // reservation (checked just above).
        unsafe { os::reuse(self.at(start), end - start) }.map_err(|os| MemError::Commit {
            tag: self.tag,
            bytes: end - start,
            os,
        })
    }
}

/// A provisional reuse returns its charge on error or unwind. Eviction
/// accumulates completed bytes here before the syscall meter can unwind.
struct SparseRelease<'a> {
    region: &'a Region,
    bytes: usize,
}

impl Drop for SparseRelease<'_> {
    fn drop(&mut self) {
        if self.bytes != 0 {
            self.region.held.fetch_sub(self.bytes, Ordering::AcqRel);
            tag::sub(self.region.tag, self.bytes);
            tag::decommitted(self.bytes);
        }
    }
}

impl Region {
    /// [`Region::reuse`] of a sparse region: counts the range and makes it the process's.
    #[track_caller]
    fn reuse_range(&self, from: usize, len: usize) -> Result<(), MemError> {
        let end = self.checked_range(from, len, "reusing");
        if end == from {
            return Ok(());
        }
        let previous = self.claim_mode(RANGES, "reusing");
        self.held.fetch_update(Ordering::AcqRel, Ordering::Acquire, |held| {
            held.checked_add(len).filter(|&sum| sum <= self.reserved)
        }).map_err(|held| MemError::Exhausted {
            tag: self.tag,
            reserved: self.reserved,
            wanted: held.saturating_add(len),
        })?;
        tag::add(self.tag, len);
        tag::committed(len);
        // The first claimant owns pages that have never been evicted. They
        // are writable already, even on Windows. Only an established range
        // owner can encounter a reuse error, so failure never fixes the mode.
        if previous == UNCLAIMED {
            return Ok(());
        }
        let mut rollback = SparseRelease { region: self, bytes: len };
        // SAFETY: [from, end) is page-aligned inside this live sparse reservation.
        // Reuse is idempotent if the meter unwinds after a successful syscall.
        unsafe { os::reuse(self.at(from), len) }
            .map_err(|os| MemError::Commit { tag: self.tag, bytes: len, os })?;
        rollback.bytes = 0;
        Ok(())
    }

    /// Gives the pages of `ranges` (byte offsets, each page-aligned at both ends) of a sparse
    /// region counted by ranges back to the kernel, and says how many bytes went: the store's
    /// pool evicting a batch of pages no one pins. The region's tag falls by those bytes now, as the system's own count does:
    ///
    /// - Linux: `MADV_DONTNEED`, up to 256 complete ranges per `process_madvise` within the
    ///   kernel's iovec byte limit. Larger single runs use `madvise` directly. The pages
    ///   read zeros when next touched.
    /// - macOS: `MADV_FREE_REUSABLE` per range, out of `phys_footprint` at once; their bytes are
    ///   unspecified until [`Region::reuse`] and a write.
    /// - Windows: `MEM_DECOMMIT` per range. A decommitted page faults when read, so there an
    ///   optimistic read ([`crate::racy::copy_out`]) of a page being given back is not defined;
    ///   the pool on Windows is not designed yet.
    ///
    /// Never plain `MADV_FREE`, which the kernel goes on counting (rule `one-memory-measure`).
    ///
    /// The ranges go in order, and the kernel's refusal stops the call: the bytes given back are
    /// those of the ranges of a prefix of `ranges`, each whole. A partially advised range
    /// stays fully counted and may be retried. The owner finds which went by summing
    /// lengths. Adjacent ranges are best merged by the owner first: a range is an `iovec`.
    ///
    /// # Errors
    ///
    /// [`MemError::Evict`] when this system cannot give the pages back at all, checked once per
    /// process (`os::check_evict`): on Linux a kernel without `process_madvise` of any advice
    /// for its own process. Nothing is given back then.
    /// Returns [`MemError::TooLarge`] if the sum of the range lengths overflows.
    ///
    /// # Panics
    ///
    /// When the region is not sparse (a committed prefix is given back with
    /// [`Region::purge`] or [`Region::decommit_after`]), is counted by its prefix, a range is
    /// not page-aligned or passes the reservation, or the total fits in `usize` but exceeds
    /// the bytes held by the region.
    ///
    /// # Safety
    ///
    /// No plain reference (including `ranges`) may overlap the pages. Only on
    /// Linux may [`crate::racy::copy_out`] race eviction. Elsewhere exclude
    /// all access, even atomic reads, until reuse, and reinitialize before
    /// reading as required by Darwin's `MADV_FREE_REUSABLE` contract.
    /// For batches that pass validation,
    /// each page must be held by this caller after [`Region::reuse`] and evicted once,
    /// with no overlapping ranges in this batch or concurrent evictions.
    #[track_caller]
    pub unsafe fn evict(&self, ranges: &[Range<usize>]) -> Result<usize, MemError> {
        if !self.sparse {
            panic!(
                "evicting pages of a {:?} region of {} reserved bytes that is not sparse: give a \
                 committed prefix back with purge or decommit_after",
                self.tag, self.reserved,
            );
        }
        let mut asked = 0usize;
        for range in ranges {
            assert!(range.start <= range.end, "reversed eviction range {range:?} for {:?}", self.tag);
            self.checked_range(range.start, range.len(), "evicting");
            asked = asked.checked_add(range.len()).ok_or(MemError::TooLarge {
                tag: self.tag,
                what: "a sparse eviction batch",
                wanted: usize::MAX,
            })?;
        }
        // An empty batch has no ranges to account for. Like a zero-length reuse,
        // it must leave an untouched reservation available for prefix growth.
        if asked == 0 {
            return Ok(0);
        }
        // Only reuse can establish range accounting. An invalid eviction on
        // an untouched reservation must leave it available for prefix use.
        if self.sparse_mode.load(Ordering::Acquire) == PREFIX {
            self.mixed("evicting");
        }
        let held = self.held.load(Ordering::Acquire);
        assert!(
            asked <= held,
            "evicting {asked} bytes of a {:?} region of {} reserved bytes that holds {held}: a \
             range given back twice, or never reused",
            self.tag,
            self.reserved,
        );
        os::check_evict().map_err(|os| MemError::Evict { tag: self.tag, os })?;
        let mut released = SparseRelease { region: self, bytes: 0 };
        // SAFETY: checked whole pages in this live sparse reservation. The caller
        // owns each once and excludes access except for Linux atomic reads.
        unsafe { os::evict(self.base(), ranges, &mut released.bytes) };
        Ok(released.bytes)
    }

    /// The bytes of a sparse region counted by ranges that are the process's now: what
    /// [`Region::reuse`] made so and [`Region::evict`] has not given back.
    pub fn held(&self) -> usize {
        self.held.load(Ordering::Acquire)
    }

    /// The end of `[from, from + len)`, checked page-aligned and inside the reservation.
    #[track_caller]
    fn checked_range(&self, from: usize, len: usize, doing: &str) -> usize {
        let page = os::page_size();
        let end = from.checked_add(len).filter(|&end| end <= self.reserved);
        match end {
            Some(end) if from % page == 0 && end % page == 0 => end,
            Some(_) | None => panic!(
                "{doing} bytes {from} to {} of a sparse {:?} region of {} reserved bytes: a range \
                 must be whole pages of {page} bytes inside the reservation",
                from.saturating_add(len),
                self.tag,
                self.reserved,
            ),
        }
    }

    /// Claim a sparse accounting mode and return the mode before the claim.
    #[track_caller]
    fn claim_mode(&self, mode: u8, doing: &str) -> u8 {
        if self.sparse_mode.load(Ordering::Acquire) == mode {
            return mode;
        }
        match self.sparse_mode.compare_exchange(
            UNCLAIMED, mode, Ordering::AcqRel, Ordering::Acquire,
        ) {
            Ok(previous) => previous,
            Err(chosen) if chosen == mode => chosen,
            Err(_) => self.mixed(doing),
        }
    }

    #[cold]
    #[inline(never)]
    #[track_caller]
    fn mixed(&self, doing: &str) -> ! {
        panic!(
            "{doing} a sparse {:?} region of {} reserved bytes counted both by its prefix ({} \
             committed) and by ranges ({} held): its owner counts one way",
            self.tag,
            self.reserved,
            self.committed(),
            self.held(),
        )
    }
}

impl Drop for Region {
    fn drop(&mut self) {
        let held = *self.held.get_mut();
        tag::sub(self.tag, held);
        tag::decommitted(held);
        let committed = *self.committed.get_mut();
        tag::sub(self.tag, committed);
        tag::decommitted(committed);
        tag::released(self.tag, self.reserved);
        if self.pages == Pages::Base {
            tag::base_pages_released(self.reserved);
        }
    }
}

impl core::fmt::Debug for Region {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Region")
            .field("tag", &self.tag)
            .field("reserved", &self.reserved)
            .field("committed", &self.committed())
            .field("purged_hwm", &self.purged_hwm.load(Ordering::Relaxed))
            .field("pages", &self.pages)
            .field("node", &self.node)
            .field("sparse", &self.sparse)
            .field("held", &self.held())
            .finish()
    }
}

#[cfg(all(test, not(blaze_check)))]
mod tests;
