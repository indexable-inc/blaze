//! The code area: address space reserved once, handed out from its end and never again.
//!
//! The invariant: an offset is handed out at most once. A program counter in the area
//! therefore names one body for the life of the process, whatever was freed since: a profile
//! sample, a backtrace or an unwind lookup taken at any time is still right later
//! (docs/plan/design/launcher.md, section 1). [`Area::append`] upholds it by only ever
//! moving `end` up; the simulation (`tests/sim.rs`) checks it on every range the core hands a
//! driver.
//!
//! What a freed range gives back is memory, not addresses: [`Area::free`] names each whole page
//! that no live range overlaps any more and that the end has passed, once.

use core::alloc::Allocator;

use blaze_own::{Erased, cap::Vec};

use crate::{Error, Range};

/// The code area of one process, as offsets from where its driver mapped it; its page counts
/// in `A`, the allocator its maker names.
pub struct Area<A: Allocator> {
    /// The reservation's length.
    limit: u64,
    /// The page size: a power of two.
    page: u64,
    /// Where the next range goes. Everything below was handed out or skipped for alignment.
    end: u64,
    /// By page number, for each page below `end`: how many ranges not yet freed overlap it.
    live: Vec<u32>,
    alloc: Erased<A>,
}

impl<A: Allocator> Drop for Area<A> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() { self.live.clear_and_free(); }
    }
}

impl<A: Allocator> Area<A> {
    /// An empty area of `limit` bytes in pages of `page` bytes, its counts in `alloc`.
    pub fn new(limit: u64, page: u64, alloc: A) -> Result<Area<A>, Error> {
        if !page.is_power_of_two() {
            return Err(Error::Config { what: "the page size is not a power of two", value: page });
        }
        if limit == 0 || limit % page != 0 {
            return Err(Error::Config {
                what: "the area's length is not a whole number of pages",
                value: limit,
            });
        }
        // Ranges are nonempty and disjoint, so at most one per byte can overlap a page.
        if page > u64::from(u32::MAX) {
            return Err(Error::Config { what: "the page's live count can exceed 32 bits", value: page });
        }
        let pages = limit / page;
        if !usize::try_from(pages).is_ok_and(|n| core::alloc::Layout::array::<u32>(n).is_ok()) {
            return Err(Error::Config { what: "the page counts exceed address space", value: pages });
        }
        Ok(Area { limit, page, end: 0, live: Vec::new(), alloc: Erased::new(alloc) })
    }

    /// Where the next range would begin.
    pub fn end(&self) -> u64 {
        self.end
    }

    /// The bytes not yet handed out.
    pub fn room(&self) -> u64 {
        self.limit - self.end
    }

    /// Where a range of `len` bytes aligned to `align` would go after `end`, and where it
    /// would end: `None` when the area has no room for it. Changes nothing, so a caller that
    /// must place several ranges or none asks for each in turn first.
    pub fn plan(&self, end: u64, len: u64, align: u64) -> Option<(u64, u64)> {
        if len == 0 || !align.is_power_of_two() || align > self.page {
            return None;
        }
        let at = end.checked_add(align - 1)? & !(align - 1);
        let after = at.checked_add(len)?;
        (after <= self.limit).then_some((at, after))
    }

    /// Reserve counts up to a planned end before any range of an edit is handed out.
    pub(crate) fn reserve_counts(&mut self, end: u64) -> Result<usize, Error> {
        if end < self.end || end > self.limit {
            return Err(Error::Config { what: "page counts requested outside the remaining area", value: end });
        }
        let pages = end / self.page + u64::from(end % self.page != 0);
        let Ok(count) = usize::try_from(pages) else {
            return Err(Error::Config { what: "page count exceeds address space", value: pages });
        };
        let additional = count.checked_sub(self.live.len()).ok_or(Error::Config {
            what: "page count would shrink", value: pages,
        })?;
        with alloc = self.alloc.handle() { self.live.try_reserve(additional) }.map_err(|cause| Error::Config {
            what: match cause {
                blaze_own::AllocFailure::CapacityOverflow { .. } => "page count capacity overflow",
                blaze_own::AllocFailure::Refused { .. } => "allocator refused the page counts",
            },
            value: pages,
        })?;
        Ok(count)
    }

    /// Hands out the next `len` bytes aligned to `align` (a power of two; `len` is not zero:
    /// the core checks both before it asks).
    pub fn append(&mut self, len: u64, align: u64) -> Result<Range, Error> {
        let Some((at, after)) = self.plan(self.end, len, align) else {
            return Err(Error::Full { need: len, room: self.room() });
        };
        let pages = self.reserve_counts(after)?;
        with alloc = self.alloc.handle() {
            self.live.resize(pages, 0);
        }
        let Ok(first) = usize::try_from(at / self.page) else {
            return Err(Error::Config { what: "page index exceeds address space", value: at });
        };
        let counts = self.live.get_mut(first..pages)
            .ok_or(Error::Config { what: "missing page counts for range", value: at })?;
        for count in counts {
            *count += 1;
        }
        self.end = after;
        Ok(Range { at, len })
    }

    /// Frees `range`, one [`Area::append`] handed out and that was not freed before (the core
    /// frees a body once: its state says so). Calls `gone` with each run of whole pages that
    /// now hold nothing live and that the end has passed: the driver gives them back to the
    /// OS. A page the end is still in is not named; it is when a later range in it is freed
    /// (a page the end then leaves through alignment alone, with no later range in it, stays
    /// committed: one page, and only when the end was within an alignment of the page's end).
    /// Empty or out-of-bounds ranges and ranges touching an empty page leave all counts intact.
    pub fn free(&mut self, range: Range, mut gone: impl FnMut(Range)) {
        let Some(end) = range.at.checked_add(range.len) else { return };
        if range.len == 0 || end > self.end {
            return;
        }
        let first = range.at / self.page;
        let last = (end - 1) / self.page;
        // The reservation fits usize by construction. Check every page before freeing any.
        let (Ok(lo), Ok(hi)) = (usize::try_from(first), usize::try_from(last)) else { return };
        let Some(counts) = self.live.get_mut(lo..=hi) else { return };
        if counts.contains(&0) {
            return;
        }
        let mut run: Option<u64> = None;
        for (page, count) in (first..=last).zip(counts.iter_mut()) {
            *count -= 1;
            let empty = *count == 0 && (page + 1) * self.page <= self.end;
            match (empty, run) {
                (true, None) => run = Some(page),
                (false, Some(from)) => {
                    gone(Range { at: from * self.page, len: (page - from) * self.page });
                    run = None;
                }
                (true, Some(_)) | (false, None) => {}
            }
        }
        if let Some(from) = run {
            gone(Range { at: from * self.page, len: (last + 1 - from) * self.page });
        }
    }
}
