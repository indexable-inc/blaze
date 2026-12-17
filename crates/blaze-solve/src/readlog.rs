//! The solver's read lists and nested-goal lists as one append-only log of dense ids in nested
//! segments (solve.md (e)).
//!
//! A frame of the stack owns the log's suffix from where it started (`Frame::reads_lo`): what it
//! read, what its finished subgoals read, and what the cached results it used read. Each
//! segment is a SET: an id is appended only if the open segment does not hold it yet, which
//! is one load (`last[id]`, the id's latest position, compared with the segment's start).
//! When a frame finishes, its segment, which is the result's read list, is folded into the
//! parent's ([`SegLog::close`]): the ids the parent's own part already holds are dropped,
//! found through `prev` (each position's previous occurrence of its id), so the parent's
//! segment stays a set without sorting or hashing. Truncation (a rerun, an unwind) puts
//! `last` back from `prev`, so `last` is always the latest live occurrence.
//!
//! The cost is one load and compare per id appended and one pass over a finished segment: no
//! per-goal sort (the profile of tempo's check on 2026-11-17 had 22% of the busy thread in the
//! sort this replaces). The order of a segment is the order of first reads, a function of the
//! evaluation alone (rule 25); a writer that wants another order sorts once where it writes.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::cap::{CompactVec, Vec as CapVec};
use blaze_own::{Alloc, DropWith};

use crate::guarded::{Guarded, guard};

use crate::error::SolveError;
use crate::facts::{Log, Read};

const NONE: u32 = u32::MAX;

/// A log of dense ids in nested segments, each a set (the module doc).
pub struct SegLog<'a> {
    columns: Guarded<'a, SegmentColumns>,
}

/// `SegLog::push` checks both the id and the log position with `error::row`.
#[blaze::linear]
struct SegmentColumns {
    log: CompactVec<u32>,
    /// Per position: the previous live position of its id, or `NONE`.
    prev: CompactVec<u32>,
    /// Per id: its latest live position, or `NONE`.
    last: CompactVec<u32>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SegmentColumns>() == 48);

impl<'a> DropWith<Alloc<'a>> for SegmentColumns {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.log.drop_with(alloc);
        self.prev.drop_with(alloc);
        self.last.drop_with(alloc);
    }
}

impl<'a> SegLog<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> SegLog<'a> {
        let columns = SegmentColumns { log: CompactVec::new(), prev: CompactVec::new(), last: CompactVec::new() };
        SegLog { columns: guard(columns, alloc) }
    }

    pub fn len(&self) -> usize {
        self.columns.0.log.len()
    }

    pub fn is_empty(&self) -> bool {
        self.columns.0.log.is_empty()
    }

    /// The ids from position `lo` on.
    pub fn from(&self, lo: usize) -> &[u32] {
        self.columns.0.log.get(lo..).unwrap_or(&[])
    }

    /// Appends `id` to the segment that starts at `lo`, unless it holds it already.
    pub fn push(&mut self, lo: u32, id: u32) -> Result<(), SolveError> {
        let alloc = self.columns.1;
        let columns = &mut self.columns.0;
        let i = crate::index(id);
        crate::error::row(i)?;
        if i >= columns.last.len() {
            with alloc = alloc { columns.last.try_resize(i + 1, NONE).map_err(SolveError::Allocation)?; }
        }
        let last = columns.last.get_mut(i).ok_or(SolveError::Limit(crate::error::Limit::Table))?;
        let p = *last;
        if p != NONE && p >= lo {
            return Ok(());
        }
        let at = crate::error::row(columns.log.len())?;
        with alloc = alloc {
            columns.prev.try_reserve(1).map_err(SolveError::Allocation)?;
            columns.log.try_push(id).map_err(|e| SolveError::Allocation(e.why))?;
            columns.prev.push(p);
        };
        *last = at;
        Ok(())
    }

    /// Appends each of `ids` as [`SegLog::push`] does.
    pub fn extend(&mut self, lo: u32, ids: &[u32]) -> Result<(), SolveError> {
        for &id in ids {
            self.push(lo, id)?;
        }
        Ok(())
    }

    /// Drops every position from `to` on, putting `last` back.
    pub fn truncate(&mut self, to: usize) {
        let columns = &mut self.columns.0;
        while columns.log.len() > to {
            let (Some(id), Some(p)) = (columns.log.pop(), columns.prev.pop()) else { break };
            let Some(last) = columns.last.get_mut(crate::index(id)) else { return };
            *last = p;
        }
    }

    /// Folds the finished segment from `child_lo` into the open one from `parent_lo`
    /// (`parent_lo <= child_lo`): an id of the child's segment whose previous occurrence is in
    /// the parent's own part is dropped. Both segments are sets before, the parent's is after.
    pub fn close(&mut self, parent_lo: u32, child_lo: u32) {
        let columns = &mut self.columns.0;
        let mut w = child_lo;
        for r in crate::index(child_lo)..columns.log.len() {
            let (Some(&id), Some(&p)) = (columns.log.get(r), columns.prev.get(r)) else { return };
            let Some(last) = columns.last.get_mut(crate::index(id)) else { return };
            if p != NONE && p >= parent_lo {
                // The parent holds it: its latest occurrence is that one again.
                *last = p;
                continue;
            }
            let (Some(dst), Some(prev)) = (columns.log.get_mut(crate::index(w)), columns.prev.get_mut(crate::index(w))) else { return };
            *dst = id;
            *prev = p;
            *last = w;
            // push bounds the log with row(), and w never passes r.
            w += 1;
        }
        columns.log.truncate(crate::index(w));
        columns.prev.truncate(crate::index(w));
    }
}

/// The solver's read log: each [`Read`] interned to a dense id once per solver, the ids in a
/// [`SegLog`]. `lo` is the start of the open segment, the top frame's (set before a rule runs).
pub struct ReadLog<'a> {
    ids: Map<Read, u32, FixedState, Alloc<'a>>,
    rows: Guarded<'a, CapVec<Read>>,
    pub(crate) seg: SegLog<'a>,
    pub(crate) lo: u32,
}

impl<'a> ReadLog<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> ReadLog<'a> {
        ReadLog {
            ids: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            rows: guard(CapVec::new(), alloc),
            seg: SegLog::new_in(alloc),
            lo: 0,
        }
    }

    /// The read with id `id`, if it was interned in this log.
    pub fn read(&self, id: u32) -> Option<Read> {
        self.rows.0.get(crate::index(id)).copied()
    }

    /// The id of `r`, interning it.
    pub fn intern(&mut self, r: Read) -> Result<u32, SolveError> {
        if let Some(&id) = self.ids.get(&r) {
            return Ok(id);
        }
        let id = crate::error::row(self.rows.0.len())?;
        self.ids.try_reserve(1).map_err(SolveError::Allocation)?;
        with alloc = self.rows.1 {
            self.rows.0.try_push(r).map_err(|e| SolveError::Allocation(e.why))?;
        }
        self.ids.insert(r, id);
        Ok(id)
    }

    /// Appends the reads of the open segment from `lo` to `out`, as reads.
    pub fn export(&self, lo: usize, out: &mut impl Log) -> Result<(), SolveError> {
        for &id in self.seg.from(lo) {
            let read = self.read(id).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            out.note(read)?;
        }
        Ok(())
    }
}

impl Log for ReadLog<'_> {
    fn note(&mut self, r: Read) -> Result<(), SolveError> {
        let id = self.intern(r)?;
        self.seg.push(self.lo, id)
    }
}
