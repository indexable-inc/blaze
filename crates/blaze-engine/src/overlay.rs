//! This request's writes over the last answer (docs/plan/design/runtime.md, "The answer's
//! stored form"; the seam is last.rs): what the engine asks of the tables, answered from what this
//! request already did first and from the last answer, through [`LastAnswer`], second.
//!
//! # The working set
//!
//! [`Work`] holds what this request wrote and nothing else: the rows it put (`Some`) or took
//! out (`None`), the cells it moved, the reverse index's entries it added (`true`) or dropped
//! (`false`), the file plans it replaced, the findings it set, and the owed tasks and cells,
//! which are small by construction and so are read whole from the last answer when the request
//! opens. Its size is the request's work, never the answer's: a request that enters `k` tasks
//! holds `k` rows, their cells and their reads.
//!
//! # The shadowing rules (rule 53)
//!
//! 1. A row this request put or took out shadows the last answer's row of that name.
//! 2. A cell this request moved shadows the last answer's digest of it; a cell it took to absent
//!    is absent.
//! 3. A cell's readers are the last answer's, less those this request dropped, plus those it
//!    added (`Plant::ReadersStale` drops the "less": the planted bug of last_sim.rs's control).
//!    This request's writes to the reverse index are the engine's while it runs (readers.rs, the
//!    strategy seam, applied in engine.rs `Engine::readers_into`): the overlay answers the last
//!    answer's half ([`Overlay::last_readers_into`]) and holds the writes once the request ends
//!    ([`Work::readers`], one sorted column).
//! 4. A file's plan this request replaced or took shadows the last answer's.
//! 5. The owed tasks and cells are this request's whole sets, started from the last answer's.
//!
//! A row the last answer holds and this request did not touch is asked of the seam alone; the
//! engine never walks the last answer's rows, and the seam counts the rows it was asked for
//! ([`Touched`]).
//!
//! # Generations (rule 53: the rule, stated once)
//!
//! A form that keeps no digest a row saw (the rows form; last_gen_sim.rs's `GenLast`) judges a
//! row of the last answer by generation, and this is the whole rule:
//!
//! **A row stands iff every cell it read has a moved-at no later than the row's serial. A cell's
//! moved-at becomes the request's serial `s` only when `s` ends with another digest in it than
//! `s` began with, or when a row `s` put read it and saw another digest than `s` ends with; a
//! cell re-made to equal bytes keeps its moved-at. A row `s` put gets serial `s` when every read
//! it holds saw the digest `s` ends with, else `s - 1`.**
//!
//! Inside a request no finer serial is needed: a row this request put is judged by the digests
//! it saw, which [`Work`] keeps until the end, and a row of the last answer was made before
//! anything of this request, so one of its reads moved iff the cell moved after the row in the
//! last answer, or this request left another digest in it than the last answer held
//! ([`Overlay::moved_now`]: a cell this request re-made to equal bytes did not move). At the end
//! [`Work::generations`] turns the kept digests into the rule's serials: a row put this request
//! that saw a digest the request then moved on is already stale, and `s - 1` keeps it so (its
//! stale read's cell moved at `s`, by the second clause). The cost of the rule against digests:
//! a cell that moved and moved back re-enters a reader that saw the first digest, whose result
//! then comes out identical (last_gen_sim.rs counts them).
//!
//! # Stale counts (plan row B1)
//!
//! A cell is owed until every reader's row saw what it holds (engine.rs invariant 5). The
//! overlay keeps, for each cell the engine visited (`Engine::readers_of`: each owed cell of the
//! last answer when the request opens, and each cell after it moves), the number of its readers
//! whose row did not see what it holds ([`Overlay::saw`] `== Some(false)`). The invariant, from
//! a visit to the request's end: **a counted cell's count is the number of its readers, under
//! shadowing rule 3, whose row read it and saw another digest than it holds now.** It holds
//! because:
//! - the visit sets it so, asking each reader (`count_stale`);
//! - a cell's digest changes only by [`Overlay::set_cell`], and the engine visits the cell after
//!   each (`move_cell`), setting the count again;
//! - a reader's freshness for a cell depends only on the reader's row and that cell's digest
//!   (by digest: the seen digest against today's; by generation: the cell's moved-at and
//!   [`Overlay::moved_now`] of that cell alone), and a row changes only by [`Overlay::take_row`]
//!   (its stale reads of counted cells leave the counts) and [`Overlay::put_row`] (its stale
//!   reads join them), the reverse index changing with them (the engine's index writes).
//!
//! So `Engine::finish` settles a cell when its count is 0 and asks no reader again: what it once
//! asked of every reader of every owed cell, each a walk of the reader's read list, is a lookup
//! a cell. A count below zero, or an owed cell never counted, is [`EngineError::StaleCount`].
//! `Plant::StaleKeptOnTake` drops the first bullet of `take_row`; finish_scale_sim.rs catches it.
//!
//! # The end
//!
//! [`Fold`] says how a form takes a finished request's [`Work`]: the in-memory form applies it
//! to its maps ([`Work::apply_to`]); a form by generation takes [`Work::generations`] with it
//! (last_gen_sim.rs `GenLast`, blaze-cli's `RowsAnswer` through `NextAnswer`).

use core::sync::atomic::{AtomicBool, Ordering};

use blaze_answer::{CellDigest, Flags, Serial};
use blaze_drive::cells::Cell;
use blaze_drive::key::{ABSENT, Key, Kind, Name};
use blaze_hash::hash_map::Entry;
use blaze_hash::{DigestState, Map, MapOpts, Set, SetOpts};
use blaze_id::ContentId;
use blaze_own::brand::replace_linear;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, BTreeMap, BTreeSet, DropWith, LinearGuard, SharedAlloc, Vec};

use crate::cell_table::CellTable;
use crate::engine::{Answer, Cause, CellId, EngineError, Gen, Phase, Plant, Planned, Row, SMap, SSet, SVec, Stage};
use crate::last::{BatchReads, Found, LastAnswer, LastError, LastRow, Touched, guard_column, try_guarded_column};
use crate::pages::bep7::{sat_u32, sat_u64};
use crate::readers::{NameKey, ReaderEdits, canonicalize, merge_readers, name_order};

/// 128-bit Bloom filter over looked-up `(namespace, ident)` hashes inside a `ModNames` or
/// `ModExports` module cell.
///
/// Stored sparsely alongside `(ModNames/ModExports cell, reader)` edges so a module binding
/// change wakes `reader` iff `mask.is_none() || (reader_bloom & mask) != 0` (0% false negatives,
/// ~96.5% filtering of unrelated private-item edits in the same module).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ModBloom(pub u128);

impl ModBloom {
    /// Empty filter (matches no masked delta unless `mask` is `None`).
    pub const EMPTY: ModBloom = ModBloom(0);
    /// Wildcard filter (matches every non-zero mask: conservative fallback with 0% false negatives).
    pub const ALL: ModBloom = ModBloom(u128::MAX);

    #[inline]
    pub const fn new(bits: u128) -> Self {
        Self(bits)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Maps an arbitrary 64-bit `(namespace, ident)` hash into one well-mixed bit in `0..128`
    /// using the splitmix64 finalizer (zero `as`-casts, 100% deterministic across platforms).
    #[inline]
    pub const fn bit_for_hash(mut hash: u64) -> Self {
        hash ^= hash >> 30;
        hash = hash.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        hash ^= hash >> 27;
        hash = hash.wrapping_mul(0x94D0_49BB_1331_11EB);
        hash ^= hash >> 31;
        Self(1u128 << (hash & 127))
    }

    /// Maps a domain-separated identifier payload into one bit in `0..128`.
    #[inline]
    pub fn from_bytes(domain: &'static str, bytes: &[u8]) -> Self {
        let digest = ContentId::of(domain, bytes);
        let [low, ..] = digest.0;
        Self(1u128 << (low & 127))
    }

    /// Bitwise union of two filters.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Adds a single bit or sub-filter into `self`.
    #[inline]
    pub fn insert(&mut self, bit: Self) {
        self.0 |= bit.0;
    }

    /// Adds a 64-bit `(namespace, ident)` hash into `self`.
    #[inline]
    pub fn insert_hash(&mut self, hash: u64) {
        self.0 |= Self::bit_for_hash(hash).0;
    }

    /// Whether `self` shares at least one bit with `mask`.
    #[inline]
    pub const fn intersects(self, mask: u128) -> bool {
        (self.0 & mask) != 0
    }

    /// Evaluates the Bloom wake predicate: `mask.is_none() || (self.0 & mask) != 0`.
    #[inline]
    pub const fn matches_delta(self, mask: Option<u128>) -> bool {
        match mask {
            None => true,
            Some(bits) => (self.0 & bits) != 0,
        }
    }
}

/// A moved cell together with an optional 128-bit `ModBloom` change mask for Bloom-filtered
/// forward wake (`ModNames` / `ModExports`).
///
/// - `mask: None` wakes EVERY reader of `id` (e.g., globs/traits changed, or non-Bloom cell).
/// - `mask: Some(bits)` wakes a Bloom reader iff `(reader_bloom & bits) != 0`, and always wakes
///   any reader without an attached Bloom (0% false negatives).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CellDelta {
    pub id: CellId,
    pub mask: Option<u128>,
}

impl CellDelta {
    /// Unfiltered delta: wakes every reader of `id`.
    #[inline]
    pub const fn all(id: CellId) -> Self {
        Self { id, mask: None }
    }

    /// Bloom-filtered delta: wakes readers whose `ModBloom` intersects `mask`.
    #[inline]
    pub const fn masked(id: CellId, mask: u128) -> Self {
        Self { id, mask: Some(mask) }
    }

    /// Whether a reader with optional filter `bloom` must be woken by `self`.
    #[inline]
    pub const fn wakes_bloom(&self, bloom: Option<ModBloom>) -> bool {
        match (self.mask, bloom) {
            (None, Some(_) | None) => true,
            (Some(_), None) => true,
            (Some(bits), Some(reader_bloom)) => (reader_bloom.0 & bits) != 0,
        }
    }

    /// Applies [`Plant::DropBloomBit`] for Rule-43 DST controls: clears the lowest set bit of
    /// `mask` so a genuinely affected reader can be missed and caught by the oracle.
    #[inline]
    pub(crate) const fn with_plant(self, plant: Plant) -> Self {
        if let (Some(bits), Plant::DropBloomBit) = (self.mask, plant) {
            Self { id: self.id, mask: Some(bits & bits.wrapping_sub(1)) }
        } else {
            self
        }
    }
}

/// A row's fixed fields as the engine asks for them, from this request's row or the last
/// answer's: what a worker's view and the engine's walk read without the row's lists.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RowFacts {
    pub key: Key,
    pub phase: Phase,
    pub file: Name,
    pub source: ContentId,
    pub out: ContentId,
    /// The request that made it.
    pub serial: Gen,
    pub findings: u32,
    /// Made inline: no file's plan lists it.
    pub inline: bool,
    /// The task failed on its reads (engine.rs invariant 7).
    pub failed: bool,
}

impl RowFacts {
    pub(crate) fn of(row: &Row<'_>) -> RowFacts {
        RowFacts {
            key: row.key,
            phase: row.phase,
            file: row.file,
            source: row.source,
            out: row.out,
            serial: row.serial,
            findings: row.findings,
            inline: row.inline,
            failed: row.failed,
        }
    }

    /// The last answer's row, or `None` for one owed and never made ([`Flags::UNMADE`]).
    fn of_last(row: &LastRow) -> Option<RowFacts> {
        let has = |flag: u8| row.flags.0 & flag != 0;
        if has(Flags::UNMADE) {
            return None;
        }
        Some(RowFacts {
            key: row.key,
            phase: row.phase,
            file: row.file,
            source: row.source,
            out: row.out,
            serial: Gen(row.serial.0),
            findings: row.findings,
            inline: has(Flags::INLINE),
            failed: has(Flags::FAILED),
        })
    }

    /// The task as its row plans it again.
    pub fn planned(&self, name: Name) -> Planned {
        Planned { name, phase: self.phase, source: self.source, file: self.file }
    }
}

/// A row taken out of the tables (retired, or replaced by a result): its facts and its lists,
/// for the reverse index and the cells it defined.
pub struct Taken<'a> {
    alloc: SharedAlloc<'a>,
    pub facts: RowFacts,
    /// Its reads, in read order.
    pub(crate) reads: CapVec<CellId>,
    /// Its defined cells and their digests, by cell.
    pub(crate) defines: CapVec<(Cell, CellDigest)>,
    /// Whether this row came from the last answer rather than written earlier in this request.
    pub(crate) from_last: bool,
}

impl Drop for Taken<'_> {
    fn drop(&mut self) {
        let cap = self.alloc.local();
        replace_linear(&mut self.reads, CapVec::new()).drop_with(cap);
        replace_linear(&mut self.defines, CapVec::new()).drop_with(cap);
    }
}

/// A file's old planned members taken out of the tables, optionally paired with each standing
/// member's certified key from the last answer's single `Ask::File` lookup.
pub(crate) struct TakenFile<'a> {
    /// Old planned member names, sorted ascending.
    pub(crate) names: CapVec<Name>,
    alloc: SharedAlloc<'a>,
    /// Only made members with a key can certify a plan. Membership order lives in names.
    pub(crate) standing: Option<StandingKeys<'a>>,
}

impl Drop for TakenFile<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.names, CapVec::new()).drop_with(self.alloc.local());
    }
}

pub(crate) type StandingKeys<'a> = Map<NameKey, Key, DigestState, SharedAlloc<'a>>;

/// A membership is undefined iff both its cell and its defining row are absent.
/// Ordinary failures are indexed by reader so removing an example promotes the next
/// one in the driver's (reader, observation order). Signature failures need only a count.
pub struct ReadAudit<'a> {
    missing: SSet<'a, (Name, CellId)>,
    signatures: u64,
    heads: usize,
    examples: [Option<(Name, CellId)>; 8],
    examples_changed: bool,
}

/// Fields for the answer writer's verified record. The base is the answer root it
/// describes. All ordinary failures are needed to promote examples after a later edit.
pub struct ReadAuditRecord<M> {
    pub base: Key,
    pub heads: u64,
    pub signatures: u64,
    /// Strictly ascending (reader, cell).
    pub missing: M,
}

impl<'a> ReadAudit<'a> {
    pub(crate) fn from_pages(answer: &Answer<'_>, alloc: SharedAlloc<'a>) -> Result<Self, LastError> {
        let mut audit = Self { missing: BTreeSet::new_in(alloc), signatures: 0, heads: 0, examples: [None; 8], examples_changed: false };
        answer.visit_rows(|reader| {
            if answer.row_facts(reader)?.is_some_and(|row| row.phase.stage == Stage::Heads) {
                audit.heads = audit.heads.checked_add(1).ok_or(LastError::CertificateCount {
                    task: reader, column: "heads", previous: u32::MAX,
                })?;
            }
            for cell in answer.read_cells(reader)?.into_iter().flatten() {
                if answer.row_facts(cell.of)?.is_none() && !answer.has_cell(&cell)? {
                    audit.membership(reader, cell, true)?;
                }
            }
            Ok(())
        })?;
        audit.refresh_examples(answer);
        if let Some(error) = answer.refusal() {
            return Err(error);
        }
        Ok(audit)
    }

    pub fn record(&self, base: Key) -> ReadAuditRecord<impl Iterator<Item = (Name, CellId)> + '_> {
        ReadAuditRecord { base, heads: sat_u64(self.heads), signatures: self.signatures, missing: self.missing.iter().copied() }
    }

    pub(crate) fn from_answer(answer: &Answer<'_>, alloc: SharedAlloc<'a>) -> Self {
        let heads = answer.rows.values().filter(|row| row.phase.stage == Stage::Heads).count();
        let mut audit = Self { missing: BTreeSet::new_in(alloc), signatures: 0, heads, examples: [None; 8], examples_changed: false };
        // A decoded page has already established its reverse index. Classify a selector
        // once for all its readers, walking individual edges only for ordinary failures.
        for (&id, readers) in answer.readers.iter() {
            if answer.rows.contains_key(&id.of) || answer.cells.contains_key(&id) {
                continue;
            }
            if id.of.kind == Kind::Signature {
                // These disjoint, resident reader lists together fit in the address space.
                audit.signatures = audit.signatures.saturating_add(sat_u64(readers.len()));
            } else {
                for &reader in readers.iter() {
                    audit.ordinary_membership(reader, id, true);
                }
            }
        }
        audit.refresh_examples(answer);
        audit
    }

    pub fn heads(&self) -> u32 {
        sat_u32(self.heads)
    }

    /// Missing memberships, excluding signatures, followed by missing signature memberships.
    pub fn undefined_counts(&self) -> (u32, u32) {
        (sat_u32(self.missing.len()), u32::try_from(self.signatures).unwrap_or(u32::MAX))
    }

    /// The first eight ordinary missing memberships in the exhaustive audit's order.
    pub fn examples(&self) -> impl Iterator<Item = (Name, CellId)> + '_ {
        self.examples.iter().flatten().copied()
    }

    fn refresh_examples(&mut self, answer: &Answer<'_>) {
        if !self.examples_changed {
            return;
        }
        self.examples = [None; 8];
        let mut slots = self.examples.iter_mut();
        let mut previous = None;
        // The first eight pairs by reader cover all readers that can supply an example.
        // Within each selected row the task's observation order breaks ties.
        for &(reader, _) in self.missing.iter().take(8) {
            if previous == Some(reader) {
                continue;
            }
            previous = Some(reader);
            for id in answer.reads(reader).into_iter().flatten() {
                if self.missing.contains(&(reader, id)) {
                    let Some(slot) = slots.next() else { break };
                    *slot = Some((reader, id));
                    if slots.len() == 0 {
                        break;
                    }
                }
            }
            if slots.len() == 0 {
                break;
            }
        }
        self.examples_changed = false;
    }

    fn membership(&mut self, reader: Name, id: CellId, missing: bool) -> Result<(), LastError> {
        if id.of.kind == Kind::Signature {
            self.signatures = if missing {
                self.signatures.checked_add(1)
            } else {
                self.signatures.checked_sub(1)
            }.ok_or(LastError::CertificateCount {
                task: reader, column: "undefined signature reads", previous: u32::try_from(self.signatures).unwrap_or(u32::MAX),
            })?;
        } else {
            self.ordinary_membership(reader, id, missing);
        }
        Ok(())
    }

    fn ordinary_membership(&mut self, reader: Name, id: CellId, missing: bool) {
        let changed = if missing { self.missing.insert((reader, id)) } else { self.missing.remove(&(reader, id)) };
        // A failure after all eight reported readers cannot change their examples.
        self.examples_changed |= changed && !matches!(self.examples.last(), Some(Some((last, _))) if reader > *last);
    }

    /// First reclassify standing memberships whose definer or cell changed presence.
    /// Then the net membership delta is valued entirely at the final availability.
    fn advance(&mut self, before: &Answer<'_>, work: &Work<'_>) -> Result<(), LastError> {
        let row_exists = |name: &Name| work.rows.get(name).map_or_else(|| before.rows.contains_key(name), Option::is_some);
        let has_cell = |id: &CellId| work.cells.get(id).map_or_else(|| before.cells.contains_key(id), Option::is_some);
        self.examples_changed |= self.examples.iter().flatten().any(|(reader, _)| work.rows.contains_key(reader));
        for (&name, row) in work.rows.iter() {
            let old = before.rows.get(&name);
            self.heads = self.heads.checked_sub(usize::from(old.is_some_and(|r| r.phase.stage == Stage::Heads)))
                .ok_or(LastError::CertificateCount { task: name, column: "heads", previous: 0 })?;
            self.heads = self.heads.checked_add(usize::from(row.as_ref().is_some_and(|r| r.phase.stage == Stage::Heads)))
                .ok_or(LastError::CertificateCount { task: name, column: "heads", previous: u32::MAX })?;
            if old.is_some() == row.is_some() || work.plant == Plant::SkipDefinerReaders {
                continue;
            }
            let first = CellId { of: name, cell: Cell([0; 16]) };
            let last = CellId { of: name, cell: Cell([u8::MAX; 16]) };
            for (id, readers) in before.readers.range(first..=last) {
                let was_missing = old.is_none() && !before.cells.contains_key(id);
                let missing = row.is_none() && !has_cell(id);
                if missing != was_missing {
                    for &reader in readers.iter() {
                        self.membership(reader, *id, missing)?;
                    }
                }
            }
        }
        for (id, cell) in work.cells.iter() {
            // A row presence transition covered every selector above. If the row stood
            // throughout, even a selector it never defined is valid.
            if row_exists(&id.of) || before.rows.contains_key(&id.of) {
                continue;
            }
            if cell.is_some() != before.cells.contains_key(id) {
                if let Some(readers) = before.readers.get(id) {
                    for &reader in readers.iter() {
                        self.membership(reader, *id, cell.is_none())?;
                    }
                }
            }
        }
        for (id, edits) in work.readers.iter() {
            if !row_exists(&id.of) && !has_cell(&id) {
                for (reader, added) in edits.iter() {
                    self.membership(reader, id, added)?;
                }
            }
        }
        Ok(())
    }

    /// Cold fast path of [`Self::advance`] when `before` is completely empty (`rows`, `cells`,
    /// and `readers` all empty).
    ///
    /// - Counts `Stage::Heads` rows in one linear pass (`O(|work.rows|)`).
    /// - Skips the `work.cells` loop completely (`O(0)` vs `O(|work.cells| log |work.rows|)`;
    ///   provably a no-op when `before.readers.is_empty()`).
    /// - In `work.readers` (ascending `(id.of, id.cell)` order), caches `last_of: Option<(Name, bool)>`
    ///   so `work.rows` is probed once per distinct definer `id.of` instead of per cell, and
    ///   `work.cells` is probed only when `!row_exists`.
    fn advance_cold(&mut self, work: &Work<'_>) -> Result<(), LastError> {
        self.advance_cold_impl::<false>(work)
    }

    fn advance_cold_impl<const SKIP_CELL_CHECK: bool>(&mut self, work: &Work<'_>) -> Result<(), LastError> {
        self.examples_changed |= self.examples.iter().flatten().any(|(reader, _)| work.rows.contains_key(reader));
        self.heads = work.rows.values().flatten().filter(|r| r.phase.stage == Stage::Heads).count();
        let mut last_of: Option<(Name, bool)> = None;
        for (id, edits) in work.readers.iter() {
            let row_exists = match last_of {
                Some((prev, exists)) if prev == id.of => exists,
                Some(_) | None => {
                    let exists = work.rows.get(&id.of).is_some_and(Option::is_some);
                    last_of = Some((id.of, exists));
                    exists
                }
            };
            if row_exists {
                continue;
            }
            if !SKIP_CELL_CHECK && work.cells.get(&id).is_some_and(Option::is_some) {
                continue;
            }
            for (reader, added) in edits.iter() {
                self.membership(reader, id, added)?;
            }
        }
        Ok(())
    }
}

impl<'a> Answer<'a> {
    /// Retain writes above immutable pages. If the caller drives a second request from
    /// the folded view before saving it, keep both requests relative to the same root.
    fn keep_work(&mut self, mut next: Work<'a>) -> Result<(), EngineError> {
        self.serial = next.serial;
        for (&name, &with) in next.findings.iter() {
            if with {
                self.with_findings.insert(name);
            } else {
                self.with_findings.remove(&name);
            }
        }
        let Some(mut prior) = self.work.take() else {
            self.work = Some(next);
            return Ok(());
        };
        prior.serial = next.serial;
        // A later row supersedes earlier filter writes even when its edge
        // membership is unchanged. Keep the clear relative to the stored root.
        if !prior.reader_blooms.is_empty() {
            for (&reader, row) in next.rows.iter() {
                let old = prior.rows.get(&reader).and_then(Option::as_ref);
                for changed in old.into_iter().chain(row.as_ref()) {
                    for &(id, _) in changed.reads.iter() {
                        if let Some(filter) = prior.reader_blooms.get_mut(&(id, reader)) {
                            *filter = None;
                            self.reader_blooms.remove(&(id, reader));
                        }
                    }
                }
            }
        }
        prior.rows.append(&mut next.rows);
        prior.by_file.append(&mut next.by_file);
        prior.findings.append(&mut next.findings);
        prior.owed_tasks = next.owed_tasks;
        prior.owed_cells = next.owed_cells;
        for (&id, &cell) in next.cells.iter() {
            prior.cells.insert(id, cell);
        }
        prior.cells.finish_order();
        // Keep the newest membership for an edge across requests. Each column is
        // sorted and contains each (cell,reader) at most once.
        prior.readers = ReaderEdits::try_merge_newer(prior.readers, next.readers, next.alloc)?;
        prior.reader_blooms.append(&mut next.reader_blooms);
        self.work = Some(prior);
        Ok(())
    }

    /// Attach the proof from the writer's authenticated record to the decoded answer
    /// whose root is `base`. A materialized answer supplies its row count directly.
    /// An explicit restore on a page view counts its rows to validate the proof's bounds.
    pub fn restore_read_audit(
        &mut self,
        base: Key,
        record: ReadAuditRecord<impl IntoIterator<Item = (Name, CellId)>>,
        alloc: SharedAlloc<'a>,
    ) -> Result<(), EngineError> {
        if record.base != base {
            return Err(EngineError::AuditBase { expected: base, recorded: record.base });
        }
        let rows = if self.stored.is_some() {
            let mut count = 0u64;
            self.visit_rows(|task| {
                count = count.checked_add(1).ok_or(LastError::CertificateCount {
                    task, column: "rows", previous: u32::MAX,
                })?;
                Ok(())
            })?;
            count
        } else {
            sat_u64(self.rows.len())
        };
        let edges = rows.saturating_mul(sat_u64(crate::READS_CAP));
        for (field, count, limit) in [("heads", record.heads, rows), ("undefined signature reads", record.signatures, edges)] {
            if count > limit {
                return Err(EngineError::AuditCount { base, field, count, limit });
            }
        }
        let Ok(heads) = usize::try_from(record.heads) else {
            return Err(EngineError::AuditCount { base, field: "heads", count: record.heads, limit: sat_u64(usize::MAX) });
        };
        let mut audit = ReadAudit {
            heads, signatures: record.signatures,
            missing: BTreeSet::new_in(alloc), examples: [None; 8], examples_changed: false,
        };
        let mut last = None;
        // Generation rows have no seen digests. Decode each reader's delta-coded
        // cell list once, even when many of its reads are missing.
        let mut reads = BTreeSet::new_in(alloc);
        for (reader, id) in record.missing {
            if last.map(|(name, _)| name) != Some(reader) {
                reads.clear();
                for cell in self.read_cells(reader)?.into_iter().flatten() {
                    reads.insert(cell);
                }
            }
            if last.is_some_and(|pair| pair >= (reader, id))
                || id.of.kind == Kind::Signature || self.row_facts(id.of)?.is_some() || self.has_cell(&id)?
                || !reads.contains(&id)
            {
                return Err(EngineError::AuditWitness { base, reader, cell: id });
            }
            last = Some((reader, id));
            audit.ordinary_membership(reader, id, true);
        }
        audit.refresh_examples(self);
        if let Some(error) = self.refusal() {
            return Err(error.into());
        }
        self.read_audit = Some(Ok(audit));
        Ok(())
    }
}

/// What this request wrote (the module's "The working set"). Its tables are open to a form's
/// [`Fold`], which reads them once at the end; nothing else writes them but the overlay.
pub struct Work<'a> {
    alloc: SharedAlloc<'a>,
    // Keep the original base across folds that accumulate unpublished changes.
    base_serial: Gen,
    // A detached overlay must carry its refusal even if applied to another answer.
    refusal: Option<LastError>,
    serial: Gen,
    /// The bug the simulation plants (overlay.rs and [`Work::generations`] read it).
    plant: Plant,
    /// The rows this request put (`Some`) or took out (`None`), by name.
    pub rows: SMap<'a, Name, Option<Row<'a>>>,
    /// The cells this request moved: their digest and this request's serial, or `None`: absent.
    pub cells: CellTable<'a, Option<(ContentId, Gen)>>,
    /// The net additions and removals since the base, sorted by cell then reader.
    /// Filled by the engine at finish. Changes reversed in a later wave are absent.
    pub readers: ReaderEdits<'a>,
    /// Optional 128-bit `ModBloom` additions (`Some`) or removals (`None`) attached to
    /// `(ModNames/ModExports cell, reader)` edges in this request.
    pub reader_blooms: SMap<'a, (CellId, Name), Option<ModBloom>>,
    /// The file plans this request replaced (`Some`, sorted) or took (`None`).
    pub by_file: SMap<'a, Name, Option<SVec<'a, Name>>>,
    /// Whether each row this request touched is one with findings or failed, from now on.
    pub findings: SMap<'a, Name, bool>,
    /// The owed tasks, whole: the last answer's under this request's changes.
    pub owed_tasks: SMap<'a, Name, Planned>,
    /// The owed cells, whole, with the request each moved in.
    pub owed_cells: SMap<'a, CellId, Gen>,
}

/// The generation rule at a request's end (the module's "Generations"): the serial each row this
/// request put stands from, and the cells whose moved-at becomes this request's serial. A form
/// that keeps no seen digests takes both from here, so the rule has one home (rule 30).
pub struct Generations<'w, 'a> {
    work: &'w Work<'a>,
    /// The cells a row this request put read and saw another digest of than the request ends with.
    stale: SSet<'a, CellId>,
}

impl<'a> Generations<'_, 'a> {
    /// The serial `row`, put this request, stands from: this request's when every read it holds
    /// saw the digest the request ends with, else the one before (it is stale already).
    pub fn row(&self, row: &Row<'_>) -> Gen {
        let serial = self.work.serial;
        match row.reads.iter().any(|(id, seen)| self.work.ends_other(id, seen)) {
            true => Gen(serial.0.saturating_sub(1)),
            false => serial,
        }
    }

    /// The cells whose moved-at becomes this request's serial, ascending: each this request
    /// touched that ends with another digest than `before` gives (the last answer's), or that a
    /// row put this request saw another digest of. `Plant::GenIdenticalMoves`: every cell touched
    /// and every cell a row put this request defines, equal bytes or not.
    pub fn moved(&self, before: impl Fn(&CellId) -> CellDigest) -> SVec<'a, CellId> {
        let mut out: SVec<'a, CellId> = Vec::new_in(self.work.alloc);
        if self.work.plant == Plant::SkipGenerationBump {
            // Planted bug for Rule-43 DST control: drop moved cells so their `moved_at`
            // generation does not advance and generation-checked readers falsely stand.
            return out;
        }
        let planted = self.work.plant == Plant::GenIdenticalMoves;
        for (id, now) in self.work.cells.iter() {
            let end = CellDigest::of(&now.map_or(ABSENT, |(digest, _)| digest));
            if planted || end != before(id) || self.stale.contains(id) {
                out.push(*id);
            }
        }
        if planted {
            for (name, row) in self.work.rows.iter() {
                if let Some(row) = row {
                    for (cell, _) in row.defines.iter() {
                        out.push(CellId { of: *name, cell: *cell });
                    }
                }
            }
            out.sort_unstable();
            out.dedup();
        }
        out
    }
}

impl<'a> Work<'a> {
    /// The generation rule's serials for this request's writes (the module's "Generations").
    pub fn generations(&self) -> Generations<'_, 'a> {
        let mut stale: SSet<'a, CellId> = BTreeSet::new_in(self.alloc);
        for row in self.rows.values().flatten() {
            for (id, seen) in row.reads.iter() {
                if self.ends_other(id, seen) {
                    stale.insert(*id);
                }
            }
        }
        Generations { work: self, stale }
    }

    /// Whether this request moved `id` and ends with another digest in it than `seen`. A cell
    /// this request did not touch holds what the last answer held, which is what any row of this
    /// request saw of it.
    fn ends_other(&self, id: &CellId, seen: &ContentId) -> bool {
        self.cells.get(id).is_some_and(|now| now.map_or(ABSENT, |(digest, _)| digest) != *seen)
    }

    /// The allocator the working set is over.
    pub fn alloc(&self) -> SharedAlloc<'a> {
        self.alloc
    }

    /// This request's number.
    pub fn serial(&self) -> Gen {
        self.serial
    }

    pub(crate) fn base_serial(&self) -> Gen {
        self.base_serial
    }

    fn validate_base(&self, answer: &Answer<'_>) -> Result<(), LastError> {
        if let Some(error) = answer.refusal().or(self.refusal) {
            return Err(error);
        }
        if self.base_serial != answer.serial || self.serial <= self.base_serial {
            return Err(LastError::Pages(crate::pages::PagesError::Base { serial: self.base_serial }));
        }
        Ok(())
    }

    /// The in-memory form's end: `answer`, the last answer this request read, becomes the next
    /// by this request's writes, table by table; the owed sets are replaced whole.
    /// Invalid work leaves the tables untouched and records a [`LastAnswer::refusal`].
    /// Page-backed answers require [`Fold::fold`] to retain their delta.
    pub fn apply_to(self, answer: &mut Answer<'a>) -> Result<(), LastError> {
        if let Err(error) = self.validate_base(answer) {
            answer.read_audit = Some(Err(error));
            return Err(error);
        }
        if answer.stored.is_some() {
            let error = LastError::Pages(crate::pages::PagesError::Base { serial: answer.serial });
            answer.read_audit = Some(Err(error));
            return Err(error);
        }
        let alloc = self.alloc;
        let cold = answer.rows.is_empty()
            && answer.cells.is_empty()
            && answer.readers.is_empty()
            && answer.by_file.is_empty()
            && answer.with_findings.is_empty();
        // A cold request starts with the empty proof. Legacy page readers populate
        // the public tables directly and can certify that base once decoding is complete.
        if answer.rows.is_empty() && answer.readers.is_empty() {
            answer.certify_reads(alloc);
        }
        if let Some(Err(error)) = answer.read_audit.as_ref() {
            return Err(*error);
        }
        let mut read_audit = answer.read_audit.take();
        if let Some(Ok(audit)) = read_audit.as_mut() {
            let advanced = if cold { audit.advance_cold(&self) } else { audit.advance(answer, &self) };
            if let Err(error) = advanced {
                answer.read_audit = Some(Err(error));
                return Err(error);
            }
        }
        if cold {
            answer.cells = match self.cells.into_present() {
                Ok(cells) => cells,
                Err(why) => {
                    let error = LastError::Allocation(why);
                    answer.read_audit = Some(Err(error));
                    return Err(error);
                }
            };
            for (name, row) in self.rows.into_iter() {
                if let Some(row) = row {
                    answer.rows.insert(name, row);
                }
            }
            answer.readers.apply_edits(&self.readers);
            for (edge, bloom) in self.reader_blooms.into_iter() {
                if let Some(bloom) = bloom {
                    answer.reader_blooms.insert(edge, bloom);
                }
            }
            for (file, names) in self.by_file.into_iter() {
                if let Some(names) = names {
                    answer.by_file.insert(file, names);
                }
            }
            for (name, with) in self.findings.into_iter() {
                if with {
                    answer.with_findings.insert(name);
                }
            }
        } else {
            for (name, row) in self.rows.into_iter() {
                let previous = match row {
                    Some(row) => answer.rows.insert(name, row),
                    None => answer.rows.remove(&name),
                };
                // Filters describe the old row's lookups, even for edges the
                // replacement still reads. Fresh filters are installed below.
                if let Some(previous) = previous {
                    if !answer.reader_blooms.is_empty() {
                        for &(id, _) in previous.reads.iter() {
                            answer.reader_blooms.remove(&(id, name));
                        }
                    }
                }
            }
            for (&id, &cell) in self.cells.iter() {
                match cell {
                    Some(cell) => {
                        answer.cells.insert(id, cell);
                    }
                    None => {
                        answer.cells.remove(&id);
                    }
                }
            }
            drop(self.cells);
            answer.readers.apply_edits(&self.readers);
            for (edge, bloom) in self.reader_blooms.into_iter() {
                match bloom {
                    Some(bloom) => {
                        answer.reader_blooms.insert(edge, bloom);
                    }
                    None => {
                        answer.reader_blooms.remove(&edge);
                    }
                }
            }
            for (file, names) in self.by_file.into_iter() {
                match names {
                    Some(names) => {
                        answer.by_file.insert(file, names);
                    }
                    None => {
                        answer.by_file.remove(&file);
                    }
                }
            }
            for (name, with) in self.findings.into_iter() {
                match with {
                    true => {
                        answer.with_findings.insert(name);
                    }
                    false => {
                        answer.with_findings.remove(&name);
                    }
                }
            }
        }
        answer.serial = self.serial;
        answer.owed_tasks = self.owed_tasks;
        answer.owed_cells = self.owed_cells;
        if let Some(Ok(audit)) = read_audit.as_mut() {
            audit.refresh_examples(answer);
        }
        answer.read_audit = read_audit;
        Ok(())
    }
}

/// How a form of the last answer takes a finished request's writes: the next answer, in what
/// form the caller keeps.
pub trait Fold<'a>: LastAnswer + Sized {
    type Out;
    fn fold(self, work: Work<'a>) -> Result<Self::Out, EngineError>;
}

impl<'a> Fold<'a> for Answer<'a> {
    type Out = Answer<'a>;

    fn fold(mut self, work: Work<'a>) -> Result<Answer<'a>, EngineError> {
        if self.stored.is_some() {
            work.validate_base(&self)?;
            let audited = self.read_audit.take().transpose()?.is_some();
            let alloc = work.alloc;
            self.keep_work(work)?;
            if audited {
                self.read_audit = Some(Ok(ReadAudit::from_pages(&self, alloc)?));
            }
            return Ok(self);
        }
        work.apply_to(&mut self)?;
        if let Some(error) = self.refusal() {
            return Err(error.into());
        }
        Ok(self)
    }
}

/// The walk `Plant::LinearSaw` restores: what the first read matching `is` holds, and the reads
/// compared to reach it (all of them when none matches).
pub(crate) fn walked<C, T>(reads: impl Iterator<Item = (C, T)>, mut is: impl FnMut(&C) -> bool) -> (Option<T>, u32) {
    let mut compared = 0u32;
    for (read, what) in reads {
        compared = compared.saturating_add(1);
        if is(&read) {
            return (Some(what), compared);
        }
    }
    (None, compared)
}

/// Loop-invariant cell state hoisted once per moved cell before scanning all of its readers in
/// [`crate::Engine::readers_of_masked`], eliminating repeated `last.cell` / `moved_now` /
/// `last.moved` lookups across thousands of readers.
#[derive(Clone, Copy)]
pub(crate) struct SawCell<C> {
    id: CellId,
    now: ContentId,
    last_cell: Option<C>,
    moved_now: bool,
    last_moved: Serial,
}

/// One frozen reader, including the plan used when no edit or debt overrides it.
pub(crate) enum BatchRow<'a> {
    Point,
    Missing,
    Made {
        plan: Planned,
        generation: Option<Serial>,
        matches: Set<CellId, DigestState, SharedAlloc<'a>>,
    },
}

/// The last answer `L` under this request's [`Work`] (the module's shadowing rules). `Sync`
/// when `L` is: a phase's workers read it at once through the engine's `View`.
pub struct Overlay<'a, L> {
    last: L,
    work: Work<'a>,
    plant: Plant,
    /// A worker's view question the last answer refused (a `LastError`): the next merge stops
    /// with [`EngineError::ViewRefused`]. A view answers infallibly, so the refusal is kept here.
    /// The flag only ever becomes true and publishes no payload. Worker completion
    /// happens before exclusive merge or finish, so relaxed coherence suffices.
    refused: AtomicBool,
    /// Each visited cell's stale readers (the module's "Stale counts").
    stale: CellTable<'a, u32>,
    /// Only these readers can have reversed a membership change in this request.
    replaced_again: SSet<'a, Name>,
    /// The `saw` questions `take_row` asked and the reads they compared, for the engine's report.
    saw_calls: u64,
    compared: u64,
}

impl<'a, L: LastAnswer> Overlay<'a, L> {
    /// The request numbered `serial` over `last`: the owed tasks and cells read whole (small by
    /// construction), nothing else read.
    pub fn new_in(last: L, serial: Gen, plant: Plant, alloc: SharedAlloc<'a>) -> Result<Overlay<'a, L>, EngineError> {
        let base_serial = Gen(last.serial().0);
        let invalid = |field| LastError::Pages(crate::pages::PagesError::Total { page: crate::pages::ROOT_PAGE, field });
        let mut owed_tasks: SMap<'a, Name, Planned> = BTreeMap::new_in(alloc);
        let cap = Alloc::from(alloc);
        for planned in guard_column(with alloc = cap { last.owed()? }, cap).iter() {
            if owed_tasks.try_insert(planned.name, *planned).map_err(|r| r.why)?.is_some() {
                return Err(invalid("duplicate owed task").into());
            }
        }
        let mut owed_cells: SMap<'a, CellId, Gen> = BTreeMap::new_in(alloc);
        for (cell, at) in guard_column(with alloc = cap { last.owed_cells()? }, cap).iter() {
            let id = last.cell_id(*cell).ok_or(EngineError::LastUnnamed { what: "an owed cell", by: None })?;
            if Gen(at.0) > base_serial {
                return Err(invalid("future owed cell generation").into());
            }
            if owed_cells.try_insert(id, Gen(at.0)).map_err(|r| r.why)?.is_some() {
                return Err(invalid("duplicate owed cell").into());
            }
        }
        let work = Work {
            alloc,
            base_serial,
            refusal: None,
            serial,
            plant,
            rows: BTreeMap::new_in(alloc),
            cells: CellTable::new_in(alloc),
            readers: ReaderEdits::new_in(alloc),
            reader_blooms: BTreeMap::new_in(alloc),
            by_file: BTreeMap::new_in(alloc),
            findings: BTreeMap::new_in(alloc),
            owed_tasks,
            owed_cells,
        };
        Ok(Overlay {
            last, work, plant, refused: AtomicBool::new(false), stale: CellTable::new_in(alloc),
            replaced_again: BTreeSet::new_in(alloc), saw_calls: 0, compared: 0,
        })
    }

    /// The last answer and this request's writes, for the form's [`Fold`].
    pub fn into_parts(mut self) -> (L, Work<'a>) {
        self.work.refusal = self.last.refusal().or_else(|| {
            self.refused().then_some(LastError::Pages(crate::pages::PagesError::Total {
                page: crate::pages::ROOT_PAGE,
                field: "refused overlay",
            }))
        });
        self.work.cells.finish_order();
        (self.last, self.work)
    }

    /// What the seam's questions cost so far.
    pub fn touched(&self) -> Touched {
        self.last.touched()
    }

    /// A worker's question was refused by the last answer.
    pub fn refuse(&self) {
        self.refused.store(true, Ordering::Relaxed);
    }

    /// Whether a worker's question was refused since the request opened.
    pub fn refused(&self) -> bool {
        self.refused.load(Ordering::Relaxed)
    }

    pub(crate) fn check_last(&self) -> Result<(), EngineError> {
        self.last.refusal().map_or(Ok(()), |error| Err(error.into()))
    }

    fn id_of(&self, cell: L::Cell, by: Name) -> Result<CellId, EngineError> {
        self.last.cell_id(cell).ok_or(EngineError::LastUnnamed { what: "a cell", by: Some(by) })
    }

    fn name_of(&self, task: L::Task, by: Name) -> Result<Name, EngineError> {
        self.last.name(task).ok_or(EngineError::LastUnnamed { what: "a task", by: Some(by) })
    }

    /// The last answer's row of `task`, `None` for none or one owed and never made.
    fn last_facts(&self, task: L::Task) -> Result<Option<RowFacts>, EngineError> {
        Ok(self.last.row(task)?.as_ref().and_then(RowFacts::of_last))
    }

    // Rows (rule 1).

    /// `name`'s row as it stands: put this request, or the last answer's untouched.
    pub fn row(&self, name: Name) -> Result<Option<RowFacts>, EngineError> {
        if let Some(slot) = self.work.rows.get(&name) {
            return Ok(slot.as_ref().map(RowFacts::of));
        }
        match self.last.task(&name) {
            Some(task) => self.last_facts(task),
            None => Ok(None),
        }
    }

    /// `name`'s row when this request put it: a row of this request's serial.
    pub fn row_now(&self, name: Name) -> Option<&Row<'a>> {
        self.work.rows.get(&name).and_then(|slot| slot.as_ref())
    }

    /// Whether `name` is a made record no plan lists: re-validated only while still needed
    /// (engine.rs invariant 10).
    pub fn made_only(&self, name: Name) -> Result<bool, EngineError> {
        Ok(!self.work.owed_tasks.contains_key(&name) && self.row(name)?.is_some_and(|row| row.inline))
    }

    /// The cells `name`'s row defines, by cell; none for no row.
    pub fn defines(&self, name: Name) -> Result<CapVec<Cell>, EngineError> using alloc: Alloc<'_> {
        let mut out = guard_column(CapVec::new(), alloc);
        if let Some(slot) = self.work.rows.get(&name) {
            if let Some(row) = slot {
                out.try_extend_from_iter(row.defines.iter().map(|(cell, _)| *cell))?;
            }
        } else if let Some(task) = self.last.task(&name) {
            if self.last_facts(task)?.is_some() {
                if let Some(defines) = self.last.defines(task) {
                    for (cell, _) in defines {
                        out.try_push(self.id_of(cell, name)?.cell).map_err(|refused| refused.why)?;
                    }
                }
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// The rows `name`'s row read a cell of, each once, sorted by name, into `out` (cleared
    /// first); none for no row. The ready driver's same-stage finality walks these (ready.rs R1).
    pub fn producers_into(&self, name: Name, out: &mut CapVec<Name>) -> Result<(), EngineError> using alloc: Alloc<'_> {
        out.clear();
        if let Some(slot) = self.work.rows.get(&name) {
            if let Some(row) = slot {
                out.try_extend_from_iter(row.reads.iter().map(|(id, _)| id.of))?;
            }
        } else if let Some(task) = self.last.task(&name) {
            if self.last_facts(task)?.is_some() {
                if let Some(cells) = self.last.reads(task) {
                    for cell in cells {
                        out.try_push(self.id_of(cell, name)?.of).map_err(|refused| refused.why)?;
                    }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        Ok(())
    }

    /// Takes `name`'s row out of the tables, giving its facts and lists; `None`: no row.
    pub fn take_row(&mut self, name: Name) -> Result<Option<Taken<'a>>, EngineError> {
        Ok(self.take_row_with_grown(name)?.map(|(taken, _)| taken))
    }

    /// Like [`Self::take_row`], plus a conservative `has_grown` hint (`false` only when the
    /// single-page fast path proved `name` has no `FILES` entry in `last` or `work.by_file`).
    pub(crate) fn take_row_with_grown(&mut self, name: Name) -> Result<Option<(Taken<'a>, bool)>, EngineError> {
        let taken = self.detach_row(name)?;
        // A later wave may retain an edge but observe different identifiers.
        // Invalidate only explicit writes from the previous incarnation here.
        if !self.work.reader_blooms.is_empty() {
            if let Some((row, _)) = &taken {
                for &id in row.reads.iter() {
                    if let Some(filter) = self.work.reader_blooms.get_mut(&(id, name)) {
                        *filter = None;
                    }
                }
            }
        }
        Ok(taken)
    }

    fn detach_row(&mut self, name: Name) -> Result<Option<(Taken<'a>, bool)>, EngineError> {
        let alloc = self.work.alloc;
        let cap = alloc.local();
        let mut pending = guard_column(CapVec::new(), cap);
        if let Some(slot) = self.work.rows.get(&name) {
            let Some(row) = slot.as_ref() else {
                let _ = self.replaced_again.try_insert(name).map_err(|refused| refused.why)?;
                return Ok(None);
            };
            let mut taken = Taken {
                alloc, facts: RowFacts::of(row), reads: CapVec::new(), defines: CapVec::new(), from_last: false,
            };
            with alloc = cap {
                taken.reads.try_extend_from_iter(row.reads.iter().map(|(id, _)| *id))?;
                taken.defines.try_extend_from_iter(row.defines.iter().map(|(cell, digest)| (*cell, CellDigest::of(digest))))?;
            }
            for (id, seen) in row.reads.iter() {
                // Its stale reads of counted cells leave the counts (the module's "Stale counts").
                if self.stale.contains_key(id) && *seen != self.digest(id) {
                    with alloc = cap { pending.try_push(*id) }.map_err(|r| r.why)?;
                }
            }
            self.check_last()?;
            let added = self.replaced_again.try_insert(name).map_err(|r| r.why)?;
            if let Err(error) = self.unstale_all(&pending) {
                if added {
                    let _ = self.replaced_again.remove(&name);
                }
                return Err(error);
            }
            if let Some(slot) = self.work.rows.get_mut(&name) {
                *slot = None;
            }
            return Ok(Some((taken, true)));
        }
        let Some(task) = self.last.task(&name) else { return Ok(None) };
        let fast = if self.stale.is_empty() && self.plant == Plant::None {
            with alloc = cap { self.last.take_row_fast(task)? }
        } else {
            None
        };
        if let Some(fast) = fast {
            let Some((facts, fast_reads, fast_defines, last_has_grown)) = fast else {
                return Ok(None);
            };
            let mut taken = Taken { alloc, facts, reads: fast_reads, defines: fast_defines, from_last: true };
            taken.defines.sort_unstable_by_key(|(cell, _)| *cell);
            let has_grown = last_has_grown || self.work.by_file.contains_key(&name);
            let _ = self.work.rows.try_insert(name, None).map_err(|refused| refused.why)?;
            return Ok(Some((taken, has_grown)));
        }
        let Some(facts) = self.last_facts(task)? else { return Ok(None) };
        let mut taken = Taken { alloc, facts, reads: CapVec::new(), defines: CapVec::new(), from_last: true };
        let mut calls = 0u64;
        let mut probes = 0u64;
        let has_seen = if self.plant != Plant::LinearSaw && !self.stale.is_empty() {
            if let Some(seen_iter) = self.last.seen(task) {
                for (cell, seen) in seen_iter {
                    let id = self.id_of(cell, name)?;
                    if self.stale.contains_key(&id) {
                        calls = calls.saturating_add(1);
                        if seen != self.digest(&id) {
                            with alloc = cap { pending.try_push(id) }.map_err(|r| r.why)?;
                        }
                    }
                    with alloc = cap { taken.reads.try_push(id) }.map_err(|refused| refused.why)?;
                }
                true
            } else {
                false
            }
        } else {
            false
        };
        if !has_seen {
            if let Some(cells) = self.last.reads(task) {
                for cell in cells {
                    with alloc = cap { taken.reads.try_push(self.id_of(cell, name)?) }.map_err(|refused| refused.why)?;
                }
            }
        }
        if let Some(cells) = self.last.defines(task) {
            for (cell, digest) in cells {
                with alloc = cap { taken.defines.try_push((self.id_of(cell, name)?.cell, digest)) }.map_err(|refused| refused.why)?;
            }
        }
        // By selector, as the engine's merge compares them (engine.rs `apply`): the last
        // answer lists a task's definitions by dense cell id, and a selector interned later can
        // sort before an older one while holding the larger id (lane A1).
        taken.defines.sort_unstable_by_key(|(cell, _)| *cell);
        // Its stale reads of counted cells leave the counts, asked while the row is still the
        // last answer's (the module's "Stale counts").
        if !self.stale.is_empty() {
            if self.plant == Plant::LinearSaw {
                for id in taken.reads.iter() {
                    if !self.stale.contains_key(id) {
                        continue;
                    }
                    let (saw, compared) = self.saw(name, *id, self.digest(id))?;
                    calls = calls.saturating_add(1);
                    probes = probes.saturating_add(u64::from(compared));
                    if saw == Some(false) {
                        with alloc = cap { pending.try_push(*id) }.map_err(|r| r.why)?;
                    }
                }
            } else if !has_seen {
                let row_serial = Serial(facts.serial.0);
                for id in taken.reads.iter() {
                    if !self.stale.contains_key(id) {
                        continue;
                    }
                    calls = calls.saturating_add(1);
                    let saw = match self.last.cell(id) {
                        None => false,
                        Some(cell) if self.plant == Plant::GenSawIgnoresRequest => {
                            self.last.moved(cell) <= row_serial
                        }
                        Some(cell) => !self.moved_now(id, cell) && self.last.moved(cell) <= row_serial,
                    };
                    if !saw {
                        with alloc = cap { pending.try_push(*id) }.map_err(|r| r.why)?;
                    }
                }
            }
        }
        self.check_last()?;
        let _ = self.work.rows.try_insert(name, None).map_err(|refused| refused.why)?;
        if let Err(error) = self.unstale_all(&pending) {
            let _ = self.work.rows.remove(&name);
            return Err(error);
        }
        self.saw_calls = self.saw_calls.saturating_add(calls);
        self.compared = self.compared.saturating_add(probes);
        Ok(Some((taken, true)))
    }

    /// Puts `name`'s row as this request made it; its stale reads of counted cells join the
    /// counts (the module's "Stale counts").
    pub fn put_row(&mut self, name: Name, row: Row<'a>) {
        for (id, seen) in row.reads.iter() {
            if self.stale.contains_key(id) && *seen != self.digest(id) {
                if let Some(count) = self.stale.get_mut(id) {
                    match count.checked_add(1) {
                        Some(next) => *count = next,
                        None => self.refused.store(true, Ordering::Relaxed),
                    }
                }
            }
        }
        self.work.rows.insert(name, Some(row));
    }

    /// `id`'s stale readers from this visit on: `Engine::readers_of` asked each.
    pub fn count_stale(&mut self, id: CellId, stale: u32) {
        self.stale.insert(id, stale);
    }

    /// `id`'s stale readers, `None` when it was never visited.
    pub fn stale_of(&self, id: &CellId) -> Option<u32> {
        self.stale.get(id).copied()
    }

    /// All storage is ready before changing counts. Undo the exact prefix on
    /// underflow, including repeated cells from an inconsistent read list.
    fn unstale_all(&mut self, pending: &[CellId]) -> Result<(), EngineError> {
        if self.plant == Plant::StaleKeptOnTake {
            return Ok(());
        }
        for (done, id) in pending.iter().enumerate() {
            if let Some(count) = self.stale.get_mut(id) {
                if let Some(next) = count.checked_sub(1) {
                    *count = next;
                    continue;
                }
            }
            for previous in pending.iter().take(done) {
                if let Some(count) = self.stale.get_mut(previous) {
                    *count += 1;
                }
            }
            return Err(EngineError::StaleCount { cell: *id });
        }
        Ok(())
    }

    /// The `saw` questions `take_row` asked and the reads they compared, since the last take.
    pub fn take_cost(&mut self) -> (u64, u64) {
        let cost = (self.saw_calls, self.compared);
        self.saw_calls = 0;
        self.compared = 0;
        cost
    }

    // Validity: what a row saw against what the cells hold today.

    /// The first read of `name`'s row, in its read order, whose cell moved since the row saw it,
    /// and how many reads were looked up to find it: the walk stops there (engine.rs invariant 9).
    /// `reverse` walks from the last read: `Plant::LaterReadFirst` alone. No row: nothing moved.
    pub fn first_moved(&self, name: Name, reverse: bool) -> Result<(Option<Cause>, u32), EngineError> {
        // Infallible iterators and cell queries may return placeholders while
        // recording a page failure. No such walk can certify a standing row.
        let result = self.first_moved_inner(name, reverse)?;
        self.check_last()?;
        Ok(result)
    }

    fn first_moved_inner(&self, name: Name, reverse: bool) -> Result<(Option<Cause>, u32), EngineError> {
        if let Some(slot) = self.work.rows.get(&name) {
            let Some(row) = slot else { return Ok((None, 0)) };
            let mut compared = 0u32;
            let mut moved = |(id, seen): &(CellId, ContentId)| {
                compared = compared.saturating_add(1);
                let now = self.digest(id);
                (now != *seen).then_some(Cause::ReadMoved { read: *id, was: *seen, now })
            };
            let found = match reverse {
                true => row.reads.iter().rev().find_map(&mut moved),
                false => row.reads.iter().find_map(&mut moved),
            };
            return Ok((found, compared));
        }
        let Some(task) = self.last.task(&name) else { return Ok((None, 0)) };
        let Some(facts) = self.last_facts(task)? else { return Ok((None, 0)) };
        match self.last.seen(task) {
            Some(seen) => self.walk(name, facts.serial, seen.map(|(cell, saw)| (cell, Some(saw))), reverse),
            None => match self.last.reads(task) {
                Some(reads) => self.walk(name, facts.serial, reads.map(|cell| (cell, None)), reverse),
                None => Ok((None, 0)),
            },
        }
    }

    /// The walk of a last row's reads: each `(cell, what the row saw)`, `None` when the form keeps
    /// no seen digest (the generation rule).
    fn walk<I: Iterator<Item = (L::Cell, Option<ContentId>)>>(&self, name: Name, serial: Gen, reads: I, reverse: bool) -> Result<(Option<Cause>, u32), EngineError> {
        let mut compared = 0u32;
        if reverse {
            let cap = self.work.alloc.local();
            let mut all = guard_column(CapVec::new(), cap);
            with alloc = cap { all.try_extend_from_iter(reads)? };
            for (cell, saw) in all.iter().rev() {
                compared = compared.saturating_add(1);
                if let Some(cause) = self.moved_read(name, serial, *cell, *saw)? {
                    return Ok((Some(cause), compared));
                }
            }
            return Ok((None, compared));
        }
        for (cell, saw) in reads {
            compared = compared.saturating_add(1);
            if let Some(cause) = self.moved_read(name, serial, cell, saw)? {
                return Ok((Some(cause), compared));
            }
        }
        Ok((None, compared))
    }

    /// Whether the read of `cell` by `name`'s last row (made at `serial`) moved: by digest when
    /// the form kept what the row saw, else by generation (the module's "Generations": moved in
    /// the last answer after the row, or left another digest by this request; its `was` is then
    /// the last answer's digest).
    fn moved_read(&self, name: Name, serial: Gen, cell: L::Cell, saw: Option<ContentId>) -> Result<Option<Cause>, EngineError> {
        let id = self.id_of(cell, name)?;
        let now = self.digest(&id);
        Ok(match saw {
            Some(saw) => (now != saw).then_some(Cause::ReadMoved { read: id, was: saw, now }),
            None => {
                let moved = self.moved_now(&id, cell) || self.last.moved(cell) > Serial(serial.0);
                moved.then(|| Cause::ReadMoved { read: id, was: self.last.content(cell), now })
            }
        })
    }

    /// Whether this request moved the cell `id` (`cell` in the last answer) for a row of the last
    /// answer: it holds another digest now than the last answer held. A cell re-made to equal
    /// bytes, or moved and moved back inside this request, did not move (early cutoff, engine.rs
    /// invariant 12). `Plant::GenIdenticalMoves`: any cell this request touched moved.
    pub fn moved_now(&self, id: &CellId, cell: L::Cell) -> bool {
        match self.work.cells.get(id) {
            None => false,
            Some(_) if self.plant == Plant::GenIdenticalMoves => true,
            Some(now) => !self.last.content_eq(cell, &now.map_or(ABSENT, |(digest, _)| digest)),
        }
    }

    /// Precomputes loop-invariant cell lookup state once before scanning `id`'s readers.
    pub(crate) fn prepare_saw(&self, id: CellId, now: ContentId) -> SawCell<L::Cell> {
        let last_cell = self.last.cell(&id);
        let moved_now = last_cell.is_some_and(|cell| self.moved_now(&id, cell));
        let last_moved = if moved_now && self.plant != Plant::GenSawIgnoresRequest {
            Serial(0)
        } else {
            last_cell.map_or(Serial(0), |cell| self.last.moved(cell))
        };
        SawCell { id, now, last_cell, moved_now, last_moved }
    }

    /// All targets except the remaining owed cells have moved to ABSENT.
    /// The batch never outlives the frozen rows and cell contents.
    pub(crate) fn batch_row(
        &self,
        reader: Name,
        owed: Option<&CellTable<'a, ContentId>>,
        compared: &mut u64,
    ) -> Result<BatchRow<'a>, EngineError> {
        if self.plant != Plant::None {
            return Ok(BatchRow::Point);
        }
        let mut matches = Set::new(SetOpts { hasher: DigestState, alloc: self.work.alloc, capacity: None });
        // Only retired and owed cells can be queried. A wide reader may
        // reference millions of unrelated cells, which must not be retained.
        let target = |id: &CellId| {
            owed.and_then(|cells| cells.get(id)).copied().or_else(|| self.cell_tombstoned(id).then_some(ABSENT))
        };
        if let Some(slot) = self.work.rows.get(&reader) {
            let Some(row) = slot else { return Ok(BatchRow::Missing) };
            for &(id, seen) in row.reads.iter() {
                *compared = compared.saturating_add(1);
                if target(&id) == Some(seen) {
                    matches.insert(id);
                }
            }
            let plan = RowFacts::of(row).planned(reader);
            return Ok(BatchRow::Made { plan, generation: None, matches });
        }
        let Some(task) = self.last.task(&reader) else { return Ok(BatchRow::Missing) };
        let (plan, generation) = match self.last.batch_reads(task)? {
            BatchReads::Point => return Ok(BatchRow::Point),
            BatchReads::Missing => return Ok(BatchRow::Missing),
            BatchReads::Seen(plan, seen) => {
                for (cell, digest) in seen {
                    *compared = compared.saturating_add(1);
                    if owed.is_none() && digest != ABSENT {
                        continue;
                    }
                    let id = self.id_of(cell, reader)?;
                    if target(&id) == Some(digest) {
                        matches.insert(id);
                    }
                }
                (plan, None)
            }
            BatchReads::Generation(plan, serial, reads) => {
                for cell in reads {
                    *compared = compared.saturating_add(1);
                    let id = self.id_of(cell, reader)?;
                    if target(&id).is_some() {
                        matches.insert(id);
                    }
                }
                (plan, Some(serial))
            }
        };
        self.check_last()?;
        Ok(BatchRow::Made { plan, generation, matches })
    }

    pub(crate) fn saw_batch(
        &self,
        reader: Name,
        row: &BatchRow<'a>,
        cell: &SawCell<L::Cell>,
        compared: &mut u64,
    ) -> Result<Option<bool>, EngineError> {
        match row {
            BatchRow::Point => {
                let (saw, probes) = self.saw_prepared(reader, cell)?;
                *compared = compared.saturating_add(u64::from(probes));
                Ok(saw)
            }
            BatchRow::Missing => Ok(None),
            BatchRow::Made { generation, matches, .. } => {
                let current = match generation {
                    None => true,
                    Some(serial) => cell.last_cell.is_some() && !cell.moved_now && cell.last_moved <= *serial,
                };
                Ok(Some(current && matches.contains(&cell.id)))
            }
        }
    }

    /// [`Self::saw`] using precomputed loop-invariant [`SawCell`] state for `cell.id`.
    pub(crate) fn saw_prepared(&self, reader: Name, cell: &SawCell<L::Cell>) -> Result<(Option<bool>, u32), EngineError> {
        let linear = self.plant == Plant::LinearSaw;
        if let Some(slot) = self.work.rows.get(&reader) {
            let Some(row) = slot else { return Ok((None, 0)) };
            let (seen, compared) = match linear {
                true => walked(row.reads.iter().map(|(read, seen)| (*read, *seen)), |read| *read == cell.id),
                false => row.try_read_of(&cell.id)?,
            };
            return Ok((Some(seen == Some(cell.now)), compared));
        }
        let Some(task) = self.last.task(&reader) else { return Ok((None, 0)) };
        if !linear && cell.moved_now && self.plant != Plant::GenSawIgnoresRequest {
            // Generation-checked rows store no seen digests: when `cell` already moved in this
            // request, both `Found::ReadAt` and `Found::NotRead` evaluate to `Some(false)` without
            // scanning `ROWS.reads` or decoding `row_facts_v7`.
            if let Some(exists) = self.last.row_exists_if_gen_reads(task)? {
                return Ok((exists.then_some(false), 0));
            }
        }
        if !linear {
            let Some(last_cell) = cell.last_cell else {
                return Ok((self.last_facts(task)?.map(|_| false), 0));
            };
            let read = self.last.read_of(task, last_cell)?;
            return Ok(match read.found {
                Found::NotRead => (self.last_facts(task)?.map(|_| false), read.compared),
                Found::Saw(seen) => (Some(seen == cell.now), read.compared),
                Found::ReadAt(serial) if self.plant == Plant::GenSawIgnoresRequest => {
                    (Some(cell.last_moved <= serial), read.compared)
                }
                Found::ReadAt(serial) => (Some(!cell.moved_now && cell.last_moved <= serial), read.compared),
            });
        }
        let Some(facts) = self.last_facts(task)? else { return Ok((None, 0)) };
        let Some(last_cell) = cell.last_cell else { return Ok((Some(false), 0)) };
        let (found, compared) = match self.last.seen(task) {
            Some(seen) => {
                let (saw, compared) = walked(seen, |read| *read == last_cell);
                (saw.map_or(Found::NotRead, Found::Saw), compared)
            }
            None => {
                let (read, compared) = walked(self.last.reads(task).into_iter().flatten().map(|read| (read, ())), |read| *read == last_cell);
                (read.map_or(Found::NotRead, |()| Found::ReadAt(Serial(facts.serial.0))), compared)
            }
        };
        let saw = match found {
            Found::NotRead => false,
            Found::Saw(seen) => seen == cell.now,
            Found::ReadAt(serial) if self.plant == Plant::GenSawIgnoresRequest => cell.last_moved <= serial,
            Found::ReadAt(serial) => !cell.moved_now && cell.last_moved <= serial,
        };
        Ok((Some(saw), compared))
    }

    /// Whether `reader`'s row read `id` and saw `now`: `None` for no row (engine.rs `readers_of`
    /// skips a reader that saw today's digest and counts the rest, the module's "Stale counts"),
    /// and the reads compared to say so: a binary search, O(log reads), in this request's row
    /// (`Row::read_of`) and in the last answer's (`LastAnswer::read_of`). `Plant::LinearSaw`
    /// walks the read list, as before plan row B1.
    pub fn saw(&self, reader: Name, id: CellId, now: ContentId) -> Result<(Option<bool>, u32), EngineError> {
        let linear = self.plant == Plant::LinearSaw;
        if let Some(slot) = self.work.rows.get(&reader) {
            self.check_last()?;
            let Some(row) = slot else { return Ok((None, 0)) };
            let (seen, compared) = match linear {
                true => walked(row.reads.iter().map(|(read, seen)| (*read, *seen)), |read| *read == id),
                false => row.try_read_of(&id)?,
            };
            return Ok((Some(seen == Some(now)), compared));
        }
        let prepared = self.prepare_saw(id, now);
        let result = self.saw_prepared(reader, &prepared)?;
        self.check_last()?;
        Ok(result)
    }

    // Cells (rule 2).

    /// The cell's digest today ([`ABSENT`]: no task defines it).
    pub fn digest(&self, id: &CellId) -> ContentId {
        if let Some(cell) = self.work.cells.get(id) {
            return cell.map_or(ABSENT, |(digest, _)| digest);
        }
        self.last.cell(id).map_or(ABSENT, |cell| self.last.content(cell))
    }

    /// Whether some task defines the cell today.
    pub fn has_cell(&self, id: &CellId) -> bool {
        if let Some(cell) = self.work.cells.get(id) {
            return cell.is_some();
        }
        self.last.cell(id).is_some_and(|cell| self.last.content(cell) != ABSENT)
    }

    /// Whether this request explicitly tombstoned `id` (`None` in `work.cells`).
    pub(crate) fn cell_tombstoned(&self, id: &CellId) -> bool {
        self.work.cells.get(id).is_some_and(Option::is_none)
    }

    /// The cell moved this request: to `digest`, or to absent.
    pub fn set_cell(&mut self, id: CellId, digest: Option<ContentId>) {
        let serial = self.work.serial;
        self.work.cells.insert(id, digest.map(|digest| (digest, serial)));
    }

    // The reverse index (rule 3).

    /// The last answer's readers of `id`, pushed on `out` in the last answer's order: the first
    /// half of shadowing rule 3, which the engine completes with this request's writes
    /// (engine.rs `Engine::readers_into`).
    pub fn last_readers_into(&self, id: CellId, out: &mut CapVec<Name>) -> Result<(), EngineError> using alloc: Alloc<'_> {
        if let Some(cell) = self.last.cell(&id) {
            let readers = guard_column(self.last.readers(cell)?, alloc);
            out.try_reserve(readers.len())?;
            for task in readers.iter() {
                out.push(self.name_of(*task, id.of)?);
            }
        }
        Ok(())
    }

    /// Attaches a 128-bit [`ModBloom`] filter to the `(id, reader)` edge for this request.
    pub fn set_reader_bloom(&mut self, id: CellId, reader: Name, bloom: ModBloom) {
        self.work.reader_blooms.insert((id, reader), Some(bloom));
    }

    /// Removes any [`ModBloom`] filter attached to `(id, reader)` for this request.
    pub fn clear_reader_bloom(&mut self, id: CellId, reader: Name) {
        self.work.reader_blooms.insert((id, reader), None);
    }

    /// Returns the effective [`ModBloom`] attached to `(id, reader)` (shadowing rule: this
    /// request's writes first, then the last answer's).
    pub fn reader_bloom(&self, id: &CellId, reader: Name) -> Option<ModBloom> {
        if let Some(slot) = self.work.reader_blooms.get(&(*id, reader)) {
            return *slot;
        }
        if self.work.rows.contains_key(&reader) {
            return None;
        }
        let cell = self.last.cell(id)?;
        let task = self.last.task(&reader)?;
        self.last.reader_bloom(cell, task)
    }

    /// Filters a slice of candidate readers of `delta.id` using `ModBloom`, pushing every reader
    /// for which `delta.mask.is_none() || (reader_bloom & mask) != 0` (or which has no Bloom
    /// filter attached) onto `out`.
    pub fn wake_with_mask_from_readers(&self, delta: CellDelta, candidates: &[Name], out: &mut CapVec<Name>) -> Result<(), EngineError> using alloc: Alloc<'_> {
        let effective = delta.with_plant(self.plant);
        if effective.mask.is_none() {
            out.try_extend_from_slice(candidates)?;
            return Ok(());
        }
        if candidates.len() <= 8 {
            for &reader in candidates.iter() {
                let bloom = self.reader_bloom(&effective.id, reader);
                if effective.wakes_bloom(bloom) {
                    out.try_push(reader).map_err(|refused| refused.why)?;
                }
            }
            return Ok(());
        }
        let mut blooms = guard_column(CapVec::new(), alloc);
        blooms.try_resize(candidates.len(), None)?;
        if let Some(cell) = self.last.cell(&effective.id) {
            let mut query_tasks = try_guarded_column(candidates.len(), alloc)?;
            let mut query_indices = try_guarded_column(candidates.len(), alloc)?;
            for (index, (&reader, slot)) in candidates.iter().zip(blooms.iter_mut()).enumerate() {
                if let Some(&overridden) = self.work.reader_blooms.get(&(effective.id, reader)) {
                    *slot = overridden;
                    continue;
                }
                if self.work.rows.contains_key(&reader) {
                    continue;
                }
                if let Some(task) = self.last.task(&reader) {
                    query_tasks.push(task);
                    query_indices.push(index);
                }
            }
            if !query_tasks.is_empty() {
                self.last.for_each_reader_bloom(cell, &query_tasks, |t_idx, bloom| {
                    if let Some(slot) = query_indices.get(t_idx).and_then(|&index| blooms.get_mut(index)) {
                        *slot = Some(bloom);
                    }
                });
            }
        } else if !self.work.reader_blooms.is_empty() {
            for (slot, &reader) in blooms.iter_mut().zip(candidates) {
                if let Some(&overridden) = self.work.reader_blooms.get(&(effective.id, reader)) {
                    *slot = overridden;
                }
            }
        }
        for (&reader, &bloom) in candidates.iter().zip(blooms.iter()) {
            if effective.wakes_bloom(bloom) {
                out.try_push(reader).map_err(|refused| refused.why)?;
            }
        }
        Ok(())
    }

    /// Bloom-filtered forward wake over the last answer's readers of `delta.id` (combined with
    /// any finalized `work.readers` delta under shadowing rule 3): appends to `out` every live
    /// reader for which `delta.mask.is_none() || (reader_bloom & mask) != 0` (0% false negatives,
    /// ~96.5% filtering on unrelated module binding changes).
    pub fn wake_with_mask(&self, delta: CellDelta, out: &mut CapVec<Name>) -> Result<(), EngineError> using alloc: Alloc<'_> {
        let effective = delta.with_plant(self.plant);
        let mut readers = guard_column(CapVec::new(), alloc);
        self.last_readers_into(effective.id, &mut readers)?;
        canonicalize(&mut readers, alloc, |&name| name_order(name))?;
        readers.dedup();
        if let Some(edits) = self.work.readers.edits_of(effective.id) {
            let stale = self.plant == Plant::ReadersStale;
            merge_readers(&mut readers, edits.iter().filter(|&(_, added)| !stale || added))?;
        }
        self.wake_with_mask_from_readers(delta, &readers, out)
    }

    /// The request's writes to the reverse index, at its end (the engine's finish).
    pub fn put_readers(&mut self, mut edits: ReaderEdits<'a>) -> Result<(), EngineError> {
        // Within a phase and across waves the live index always answers with the latest
        // write. At the fold, omit writes that restored a reader's original membership.
        // A row changed only once emitted a symmetric difference already.
        if !self.replaced_again.is_empty() {
            let last = &self.last;
            let replaced_again = &self.replaced_again;
            // A compact generation row stores delta-coded reads. Point probing
            // every reversed edge would decode the same prefixes quadratically.
            let alloc = self.work.alloc;
            let mut original = Map::new(MapOpts { hasher: DigestState, alloc, capacity: None });
            edits.try_retain(|id, reader, added| -> Result<bool, EngineError> {
                if replaced_again.contains(&reader) {
                    let had = match (last.task(&reader), last.cell(&id)) {
                        (Some(task), Some(cell)) => {
                            let cached = match original.entry(NameKey(reader)) {
                                Entry::Occupied(entry) => entry.into_mut(),
                                Entry::Vacant(entry) => {
                                    let ids = match last.batch_reads(task)? {
                                        BatchReads::Generation(_, _, reads) => {
                                            let mut ids = Set::new(SetOpts { hasher: DigestState, alloc, capacity: None });
                                            for read in reads {
                                                ids.insert(self.id_of(read, reader)?);
                                            }
                                            Some(ids)
                                        }
                                        BatchReads::Point | BatchReads::Missing | BatchReads::Seen(..) => None,
                                    };
                                    entry.insert(ids)
                                }
                            };
                            match cached {
                                Some(ids) => ids.contains(&id),
                                None => last.read_of(task, cell)?.found != Found::NotRead,
                            }
                        }
                        (None, Some(_) | None) | (Some(_), None) => false,
                    };
                    if added == had {
                        return Ok(false);
                    }
                }
                Ok(true)
            })?;
        }
        if self.plant == Plant::LostReaderTombstone {
            edits.retain_added()?;
        }
        self.work.readers = edits;
        Ok(())
    }

    // File plans (rule 4).

    /// Compare a planned member's key against the batch of certified keys from
    /// [`Self::take_file_members`] (falling back to `last.planned_key` when `standing` is `None`).
    /// Rows changed or retired in this request shadow every proof in the last root. A task newly
    /// listed by this file can still have a row elsewhere in the last answer.
    pub(crate) fn member_stands_with(
        &self,
        file: Name,
        standing: Option<&StandingKeys<'a>>,
        name: Name,
        key: Key,
    ) -> Result<bool, EngineError> {
        if let Some(slot) = self.work.rows.get(&name) {
            return Ok(slot.as_ref().is_some_and(|row| row.key == key));
        }
        let certified = match standing {
            Some(members) => members.get(&NameKey(name)).copied(),
            None => self.last.planned_key(file, name)?,
        };
        if certified == Some(key) {
            return Ok(true);
        }
        Ok(self.row(name)?.is_some_and(|row| row.key == key))
    }

    /// Takes `file`'s planned tasks out, sorted by name, along with batch-read standing keys
    /// when the last answer's single `Ask::File` lookup provides them.
    pub(crate) fn take_file_members(&mut self, file: Name) -> Result<TakenFile<'a>, EngineError> {
        let alloc = self.work.alloc;
        let cap = alloc.local();
        if self.work.by_file.contains_key(&file) {
            let names = with alloc = cap { self.take_file(file) }?;
            return Ok(TakenFile { alloc, names, standing: None });
        }
        let members = match self.last.task(&file) {
            Some(task) => with alloc = cap { self.last.file_member_keys(task)? },
            None => None,
        };
        if let Some(members) = members {
            let members = guard_column(members, cap);
            let mut standing = Map::new(MapOpts { hasher: DigestState, alloc, capacity: None });
            let mut names = try_guarded_column(members.len(), cap)?;
            for &(one, key) in members.iter() {
                let name = self.name_of(one, file)?;
                with alloc = cap { names.push(name) };
                if let Some(key) = key {
                    standing.try_reserve(1)?;
                    standing.insert(NameKey(name), key);
                }
            }
            canonicalize(&mut names, Alloc::from(alloc), |&name| name_order(name))?;
            let _ = self.work.by_file.try_insert(file, None).map_err(|refused| refused.why)?;
            return Ok(TakenFile { alloc, names: LinearGuard::dismiss(names), standing: Some(standing) });
        }
        let names = with alloc = cap { self.take_file(file) }?;
        Ok(TakenFile { alloc, names, standing: None })
    }

    /// Takes `file`'s planned tasks out, sorted by name: this request's, or the last answer's.
    pub fn take_file(&mut self, file: Name) -> Result<CapVec<Name>, EngineError> using alloc: Alloc<'_> {
        if let Some(slot) = self.work.by_file.get_mut(&file) {
            let Some(names) = slot.as_ref() else { return Ok(CapVec::new()) };
            let out = CapVec::try_from_slice(names)?;
            *slot = None;
            return Ok(out);
        }
        let mut out = guard_column(CapVec::new(), alloc);
        if let Some(task) = self.last.task(&file) {
            let tasks = guard_column(self.last.file_tasks(task)?, alloc);
            out.try_reserve_exact(tasks.len())?;
            for one in tasks.iter() {
                out.push(self.name_of(*one, file)?);
            }
        }
        canonicalize(&mut out, alloc, |&name| name_order(name))?;
        if !out.is_empty() {
            let _ = self.work.by_file.try_insert(file, None).map_err(|refused| refused.why)?;
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Materialize the inherited plan once before appending bodies at fold.
    pub(crate) fn ensure_body_plan(&mut self, file: Name) -> Result<(), EngineError> {
        if let Some(slot) = self.work.by_file.get(&file) {
            return match slot {
                Some(names) if !names.is_empty() => Ok(()),
                Some(_) | None => Err(EngineError::FiledUnplanned { file }),
            };
        }
        let alloc = self.work.alloc;
        let task = self.last.task(&file).ok_or(EngineError::FiledUnplanned { file })?;
        let tasks = guard_column(with alloc = alloc.local() { self.last.file_tasks(task) }?, alloc.local());
        if tasks.is_empty() {
            return Err(EngineError::FiledUnplanned { file });
        }
        let mut members = Vec::try_with_capacity_in(tasks.len(), alloc)?;
        for one in tasks.iter() {
            members.push(self.name_of(*one, file)?);
        }
        canonicalize(&mut members, alloc.local(), |&name| name_order(name))?;
        self.put_file(file, members)
    }

    /// `file`'s planned tasks from now on, sorted.
    pub fn put_file(&mut self, file: Name, names: SVec<'a, Name>) -> Result<(), EngineError> {
        let _ = self.work.by_file.try_insert(file, Some(names)).map_err(|refused| refused.why)?;
        Ok(())
    }

    // Findings.

    /// Whether `name`'s row is one with findings or failed, from now on.
    pub fn set_findings(&mut self, name: Name, with: bool) {
        self.work.findings.insert(name, with);
    }

    // Owed (rule 5).

    /// `name`'s plan when it is owed.
    pub fn owed(&self, name: Name) -> Option<Planned> {
        self.work.owed_tasks.get(&name).copied()
    }

    pub fn owe(&mut self, planned: Planned) {
        self.work.owed_tasks.insert(planned.name, planned);
    }

    pub fn unowe(&mut self, name: Name) {
        self.work.owed_tasks.remove(&name);
    }

    /// Every owed task, by name.
    pub fn owed_tasks(&self) -> Result<CapVec<Planned>, EngineError> using alloc: Alloc<'_> {
        let mut out = guard_column(CapVec::new(), alloc);
        out.try_extend_from_iter(self.work.owed_tasks.values().copied())?;
        Ok(LinearGuard::dismiss(out))
    }

    /// Every owed cell, by id.
    pub fn owed_cells(&self) -> Result<CapVec<CellId>, EngineError> using alloc: Alloc<'_> {
        let mut out = guard_column(CapVec::new(), alloc);
        out.try_extend_from_iter(self.work.owed_cells.keys().copied())?;
        Ok(LinearGuard::dismiss(out))
    }

    /// `id` moved at `at` while a reader of it may not have seen it.
    pub fn owe_cell(&mut self, id: CellId, at: Gen) {
        self.work.owed_cells.insert(id, at);
    }

    /// Whether `id` is currently in the owed-cells map.
    pub(crate) fn is_owed_cell(&self, id: &CellId) -> bool {
        self.work.owed_cells.contains_key(id)
    }

    /// Every reader of `id` saw it.
    pub fn settle(&mut self, id: CellId) {
        self.work.owed_cells.remove(&id);
    }

    /// `Plant::OwedForgotten`: the owed cells dropped.
    pub fn forget_owed_cells(&mut self) {
        self.work.owed_cells.clear();
    }
}

#[cfg(test)]
mod cold_apply_tests {
    use super::{
        ABSENT, Alloc, Answer, BTreeMap, Cell, CellDelta, CellId, CellTable, ContentId, EngineError, Fold,
        Gen, Key, Kind, LastAnswer, LastError, ModBloom, Name, Overlay, Phase, Plant, ReadAudit,
        ReadAuditRecord, Row, SMap, SVec, SharedAlloc, Stage, Vec, Work, sat_u64,
    };
    use crate::test_support::Require;
    use blaze_sim::{Broke, Config, Tape, check, control};
    use crate::engine::by_cell;
    use crate::readers::{Mapped, Paired, ReaderIndex};
    use crate::sim::{broke_harness, broke_oracle, oracle_msg};

    fn mk_name(kind: Kind, n: u32) -> Name {
        Name::new(kind, ContentId::of("overlay cold apply test name", &n.to_le_bytes()))
    }

    fn mk_cell(of: Name, sel: u8) -> CellId {
        CellId { of, cell: Cell([sel; 16]) }
    }

    fn mk_row<'a>(
        name: Name,
        stage: Stage,
        file: Name,
        reads: SVec<'a, (CellId, ContentId)>,
        alloc: SharedAlloc<'a>,
    ) -> Row<'a> {
        let by = by_cell(name, &reads, alloc).require("distinct reads in test row");
        Row {
            key: Key(ContentId::of("row key", &name.subject.0)),
            phase: Phase::new(stage, 0),
            file,
            source: ContentId([3; 32]),
            out: ContentId([5; 32]),
            serial: Gen(1),
            defines: Vec::new_in(alloc),
            reads,
            by_cell: by,
            findings: 0,
            inline: false,
            failed: false,
        }
    }

    #[test]
    fn a_broken_read_rank_cannot_prove_absence() {
        let alloc = blaze_own::testing::heap().shared();
        let name = mk_name(Kind::BodyCheck, 1);
        let id = mk_cell(mk_name(Kind::Signature, 2), 0);
        let digest = ContentId([42; 32]);
        let mut reads = Vec::new_in(alloc);
        reads.push((id, digest));
        let mut row = mk_row(name, Stage::Bodies, mk_name(Kind::FileItems, 3), reads, alloc);
        assert_eq!(row.try_read_of(&id), Ok((Some(digest), 1)));
        row.by_cell.clear();
        let invalid = crate::readers::ReaderIndexOverflow::InvalidEdge(0);
        assert_eq!(row.try_read_of(&id), Err(invalid));
        row.by_cell.push(u32::MAX);
        assert_eq!(row.read_of(&id).0, Some(digest));
        let mut answer = Answer::new_in(alloc);
        answer.rows.insert(name, row);
        assert!(matches!(answer.read_of(name, id), Err(LastError::ReaderIndex(error)) if error == invalid));
    }

    /// Deterministically builds a cold `Work` from `seed` with mixed `Some`/`None` rows,
    /// `Stage::Heads` vs other stages, mixed `Some`/`None` cells (including orphan cells whose
    /// definer row is absent or `None`), mixed files/findings, and multi-selector reader edges.
    fn build_cold_work<'a>(seed: u64, use_paired: bool, alloc: SharedAlloc<'a>) -> Result<Work<'a>, EngineError> {
        let file_kept = mk_name(Kind::FileItems, 1);
        let file_dropped = mk_name(Kind::FileItems, 2);
        let mut rows: SMap<'a, Name, Option<Row<'a>>> = BTreeMap::new_in(alloc);
        let mut cells: CellTable<'a, Option<(ContentId, Gen)>> = CellTable::new_in(alloc);
        let mut by_file: SMap<'a, Name, Option<SVec<'a, Name>>> = BTreeMap::new_in(alloc);
        let mut findings: SMap<'a, Name, bool> = BTreeMap::new_in(alloc);

        let mut paired = Paired::new_in(alloc, Plant::None);
        let mut mapped = Mapped::new_in(alloc, Plant::None);

        // Definers: mix of present Heads/Bodies rows, None tombstones, and absent definers,
        // across both Kind::Signature and ordinary kinds.
        let mut definers: SVec<'a, Name> = Vec::new_in(alloc);
        for d in 0..16u32 {
            let kind = match d % 4 {
                0 => Kind::Signature,
                1 => Kind::Given,
                2 => Kind::Code,
                _ => Kind::BodyCheck,
            };
            let definer = mk_name(kind, 100 + d);
            definers.push(definer);
            let h = seed.wrapping_add(u64::from(d) * 31);
            match d % 4 {
                0 | 1 if (h & 1) == 0 => {
                    let stage = if (h & 2) == 0 { Stage::Heads } else { Stage::Bodies };
                    rows.insert(definer, Some(mk_row(definer, stage, file_kept, Vec::new_in(alloc), alloc)));
                }
                2 => {
                    // Explicit None row tombstone.
                    rows.insert(definer, None);
                }
                _ => {
                    // Absent from `work.rows` completely.
                }
            }
            // Four selectors per definer to exercise the `last_of` prefix cache.
            for sel in 0..4u8 {
                let cid = mk_cell(definer, sel);
                match sel {
                    0 => {
                        // Present cell (even when definer row is absent/None: orphan cell).
                        cells.insert(cid, Some((ContentId([sel + 10; 32]), Gen(1))));
                    }
                    1 => {
                        // Tombstoned cell.
                        cells.insert(cid, None);
                    }
                    _ => {
                        // Absent cell.
                    }
                }
            }
        }
        cells.finish_order();

        // 12 reader rows reading multiple selectors across all definers so >8 ordinary missing
        // memberships and multiple signature missing memberships are present.
        let mut file_members: SVec<'a, Name> = Vec::new_in(alloc);
        for r in 0..12u32 {
            let reader = mk_name(Kind::BodyCheck, 500 + r);
            file_members.push(reader);
            let mut reads: SVec<'a, (CellId, ContentId)> = Vec::new_in(alloc);
            for (di, &definer) in definers.iter().enumerate() {
                if ((seed.wrapping_add(u64::from(r) * 7 + sat_u64(di))) & 1) == 0 || di < 4 {
                    for sel in 0..4u8 {
                        let cid = mk_cell(definer, sel);
                        let seen = cells.get(&cid).and_then(|v| *v).map_or(ABSENT, |(d, _)| d);
                        reads.push((cid, seen));
                        if use_paired {
                            paired.try_write(cid, reader, true)?;
                        } else {
                            mapped.try_write(cid, reader, true)?;
                        }
                    }
                }
            }
            let stage = if r % 3 == 0 { Stage::Heads } else { Stage::Bodies };
            rows.insert(reader, Some(mk_row(reader, stage, file_kept, reads, alloc)));
            findings.insert(reader, r % 2 == 0);
        }
        file_members.sort_unstable();
        by_file.insert(file_kept, Some(file_members));
        by_file.insert(file_dropped, None);

        let readers = if use_paired { paired.try_finish(alloc) } else { mapped.try_finish(alloc) }?;
        Ok(Work {
            alloc,
            base_serial: Gen(0),
            refusal: None,
            serial: Gen(1),
            plant: Plant::None,
            rows,
            cells,
            readers,
            reader_blooms: BTreeMap::new_in(alloc),
            by_file,
            findings,
            owed_tasks: BTreeMap::new_in(alloc),
            owed_cells: BTreeMap::new_in(alloc),
        })
    }

    fn apply_reference<'a>(work: Work<'a>, answer: &mut Answer<'a>) {
        let alloc = work.alloc;
        let mut audit = ReadAudit::from_answer(answer, alloc);
        audit.advance(answer, &work).require("consistent reference counts");
        answer.serial = work.serial;
        for (name, row) in work.rows.into_iter() {
            match row {
                Some(row) => {
                    answer.rows.insert(name, row);
                }
                None => {
                    answer.rows.remove(&name);
                }
            }
        }
        for (&id, &cell) in work.cells.iter() {
            match cell {
                Some(cell) => {
                    answer.cells.insert(id, cell);
                }
                None => {
                    answer.cells.remove(&id);
                }
            }
        }
        answer.readers.apply_edits(&work.readers);
        for (file, names) in work.by_file.into_iter() {
            match names {
                Some(names) => {
                    answer.by_file.insert(file, names);
                }
                None => {
                    answer.by_file.remove(&file);
                }
            }
        }
        for (name, with) in work.findings.into_iter() {
            match with {
                true => {
                    answer.with_findings.insert(name);
                }
                false => {
                    answer.with_findings.remove(&name);
                }
            }
        }
        answer.owed_tasks = work.owed_tasks;
        answer.owed_cells = work.owed_cells;
        audit.refresh_examples(answer);
        answer.read_audit = Some(Ok(audit));
    }

    #[test]
    fn advance_cold_matches_advance_across_mixed_work() {
        let alloc = blaze_own::testing::heap().shared();
        check(Config::cases(32), |tape: &Tape| -> Result<(), Broke> {
            let seed = tape.next_u64("cold work seed");
            let use_paired = tape.coin("use compact Paired ReaderEdits");
            let work_ref = build_cold_work(seed, use_paired, alloc).map_err(|e| broke_harness(format_args!("cold work: {e}")))?;
            let work_cold = build_cold_work(seed, use_paired, alloc).map_err(|e| broke_harness(format_args!("cold work: {e}")))?;

            let mut ans_ref = Answer::new_in(alloc);
            let mut ans_cold = Answer::new_in(alloc);
            apply_reference(work_ref, &mut ans_ref);
            work_cold.apply_to(&mut ans_cold).map_err(|e| broke_oracle(format_args!("cold fold: {e}")))?;

            let audit_ref = ans_ref.read_audit().map_err(|e| broke_harness(format_args!("ref audit failed: {e}")))?;
            let audit_cold = ans_cold.read_audit().map_err(|e| broke_oracle(format_args!("cold audit failed: {e}")))?;

            if audit_ref.heads != audit_cold.heads {
                return Err(broke_oracle(format_args!("heads mismatch: {} vs {}", audit_ref.heads, audit_cold.heads)));
            }
            if audit_ref.signatures != audit_cold.signatures {
                return Err(broke_oracle(format_args!("signatures mismatch: {} vs {}", audit_ref.signatures, audit_cold.signatures)));
            }
            oracle_msg(audit_ref.missing == audit_cold.missing, "missing set mismatch")?;
            oracle_msg(audit_ref.examples == audit_cold.examples, "examples mismatch")?;
            oracle_msg(ans_ref.rows == ans_cold.rows, "rows mismatch")?;
            oracle_msg(ans_ref.cells == ans_cold.cells, "cells mismatch")?;
            oracle_msg(ans_ref.cells.iter().eq(ans_cold.cells.iter()), "cells iter order mismatch")?;
            oracle_msg(ans_ref.readers == ans_cold.readers, "readers mismatch")?;
            oracle_msg(ans_ref.by_file == ans_cold.by_file, "by_file mismatch")?;
            oracle_msg(ans_ref.with_findings == ans_cold.with_findings, "with_findings mismatch")?;
            oracle_msg(ans_ref.serial == ans_cold.serial, "serial mismatch")?;
            Ok(())
        });
    }

    #[test]
    fn control_advance_cold_planted_bug_is_caught() {
        let alloc = blaze_own::testing::heap().shared();
        const MISMATCH: &str = "cold audit differs from reference";
        control(Config::cases(16), false, true, MISMATCH, |tape: &Tape, skip_cell_check: bool| -> Result<(), Broke> {
            let seed = tape.next_u64("seed");
            let empty = Answer::new_in(alloc);
            let work = build_cold_work(seed, true, alloc).map_err(|e| broke_harness(format_args!("cold work: {e}")))?;
            let mut audit_ref = ReadAudit::from_answer(&empty, alloc);
            let mut audit_cold = ReadAudit::from_answer(&empty, alloc);
            audit_ref.advance(&empty, &work).require("consistent reference counts");
            if skip_cell_check {
                audit_cold.advance_cold_impl::<true>(&work).require("consistent cold counts");
            } else {
                audit_cold.advance_cold_impl::<false>(&work).require("consistent cold counts");
            }
            if audit_ref.heads == audit_cold.heads
                && audit_ref.signatures == audit_cold.signatures
                && audit_ref.missing == audit_cold.missing
            {
                Ok(())
            } else {
                Err(broke_oracle(format_args!(
                    "{MISMATCH}: ref=({}, {}, {}) cold=({}, {}, {})",
                    audit_ref.heads,
                    audit_ref.signatures,
                    audit_ref.missing.len(),
                    audit_cold.heads,
                    audit_cold.signatures,
                    audit_cold.missing.len(),
                )))
            }
        });
    }

    #[test]
    fn invalid_detached_work_cannot_change_the_answer() -> Result<(), EngineError> {
        let alloc = blaze_own::testing::heap().shared();
        let id = mk_cell(mk_name(Kind::Given, 1), 1);
        for (base, next, target, refused) in [
            (0, 0, 0, false),
            (u64::MAX, 0, u64::MAX, false),
            (1, 2, 0, false),
            (1, 2, 1, true),
        ] {
            for direct in [false, true] {
                let mut last = Answer::new_in(alloc);
                last.serial = Gen(base);
                let mut overlay = Overlay::new_in(last, Gen(next), Plant::None, alloc)?;
                overlay.set_cell(id, Some(ContentId([1; 32])));
                if refused {
                    overlay.refuse();
                }
                let (mut answer, work) = overlay.into_parts();
                answer.serial = Gen(target);
                if direct {
                    assert!(work.apply_to(&mut answer).is_err());
                    assert!(answer.refusal().is_some());
                    assert_eq!(answer.serial, Gen(target));
                    assert!(answer.cells.is_empty());
                } else {
                    assert!(matches!(answer.fold(work), Err(EngineError::Last { .. })));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn detach_refusals_preserve_the_row_and_stale_counts() -> Result<(), EngineError> {
        let reader = mk_name(Kind::BodyCheck, 1);
        let file = mk_name(Kind::FileItems, 1);
        let first = mk_cell(file, 1);
        let second = mk_cell(file, 2);
        for owned in [false, true] {
            let mut failure = 0;
            loop {
                let fail = blaze_own::testing::FailAt::never(blaze_own::testing::heap().shared());
                let erased = blaze_own::Erased::new(&fail);
                let alloc = erased.shared();
                let stale = ContentId([42; 32]);
                let reads = Vec::from_slice_in(&[(first, stale), (second, stale)], alloc);
                let row = mk_row(reader, Stage::Bodies, file, reads, alloc);
                let mut answer = Answer::new_in(alloc);
                answer.serial = Gen(1);
                answer.rows.insert(reader, row);
                let mut view = Overlay::new_in(answer, Gen(2), Plant::None, alloc)?;
                if owned {
                    let reads = Vec::from_slice_in(&[(first, stale), (second, stale)], alloc);
                    view.put_row(reader, mk_row(reader, Stage::Bodies, file, reads, alloc));
                }
                view.count_stale(first, 1);
                view.count_stale(second, 1);
                fail.fail_at(fail.seen() + failure);
                match view.take_row(reader) {
                    Ok(taken) => {
                        assert!(taken.is_some());
                        assert!(failure > 0);
                        break;
                    }
                    Err(EngineError::Alloc { .. }) => {
                        assert!(view.row(reader)?.is_some());
                        assert!(!view.replaced_again.contains(&reader));
                        assert_eq!(view.stale_of(&first), Some(1));
                        assert_eq!(view.stale_of(&second), Some(1));
                        assert_eq!(view.take_cost(), (0, 0));
                        view.count_stale(second, 0);
                        assert!(matches!(view.take_row(reader), Err(EngineError::StaleCount { cell }) if cell == second));
                        assert!(view.row(reader)?.is_some());
                        assert_eq!(view.stale_of(&first), Some(1));
                        assert_eq!(view.stale_of(&second), Some(0));
                        assert_eq!(view.take_cost(), (0, 0));
                        view.count_stale(second, 1);
                        assert!(view.take_row(reader)?.is_some());
                        assert_eq!(view.stale_of(&first), Some(0));
                        assert_eq!(view.stale_of(&second), Some(0));
                        failure += 1;
                    }
                    Err(error) => return Err(error),
                }
            }
        }
        Ok(())
    }

    #[test]
    fn refused_cell_lookup_cannot_certify_absence() {
        struct Refused;
        impl crate::StoredPages for Refused {
            fn page(&self, _: Name) -> Result<Option<&crate::pages::VerifiedPage<'_>>, crate::pages::PagesError> {
                Err(crate::pages::PagesError::Base { serial: Gen(1) })
            }
            fn finding(&self, _: Name) -> Option<u32> { None }
            fn refusal(&self) -> Option<crate::pages::PagesError> { None }
            fn visit_rows(&self, _: &mut dyn FnMut(Name) -> Result<(), LastError>) -> Result<(), LastError> {
                Err(LastError::Pages(crate::pages::PagesError::Base { serial: Gen(1) }))
            }
        }
        let alloc = blaze_own::testing::heap().shared();
        let reader = mk_name(Kind::BodyCheck, 1);
        let file = mk_name(Kind::FileItems, 1);
        let id = mk_cell(mk_name(Kind::CrateScope, 1), 1);
        let fresh = || {
            let mut answer = Answer::from_pages(&Refused, Gen(1), alloc);
            let reads = Vec::from_slice_in(&[(id, ABSENT)], alloc);
            answer.rows.insert(reader, mk_row(reader, Stage::Bodies, file, reads, alloc));
            answer
        };
        let answer = fresh();
        let view = crate::DeltaAnswerView::open(&answer, &[], Alloc::from(alloc)).require("delta view allocation");
        assert_eq!(view.refusal(), None);
        assert_eq!(view.stands(reader), None);
        blaze_own::DropWith::drop_with(view, Alloc::from(alloc));
        let answer = fresh();
        assert!(matches!(answer.saw(reader, id), Err(LastError::Pages(_))));
        assert_eq!(answer.stands(reader), None);
        assert!(!answer.content_eq(id, &ABSENT));
        let overlay = Overlay::new_in(fresh(), Gen(2), Plant::None, alloc).require("open overlay");
        let key = overlay.row(reader).require("owned header").require("reader").key;
        assert_eq!(crate::View::from_overlay(&overlay).hit(reader, key), None);
        assert!(matches!(overlay.first_moved(reader, false), Err(EngineError::Last { .. })));
        let mut overlay = Overlay::new_in(fresh(), Gen(2), Plant::None, alloc).require("open overlay");
        assert!(matches!(overlay.saw(reader, id, ABSENT), Err(EngineError::Last { .. })));
        let reads = Vec::from_slice_in(&[(id, ABSENT)], alloc);
        overlay.put_row(reader, mk_row(reader, Stage::Bodies, file, reads, alloc));
        assert!(matches!(overlay.saw(reader, id, ABSENT), Err(EngineError::Last { .. })));
    }

    #[test]
    fn replacement_drops_the_previous_waves_filter() -> Result<(), EngineError> {
        let alloc = blaze_own::testing::heap().shared();
        let reader = mk_name(Kind::BodyCheck, 1);
        let file = mk_name(Kind::FileItems, 1);
        let id = mk_cell(mk_name(Kind::CrateScope, 1), 1);
        let row = || mk_row(reader, Stage::Bodies, file, Vec::from_slice_in(&[(id, ABSENT)], alloc), alloc);
        let mut overlay = Overlay::new_in(Answer::new_in(alloc), Gen(1), Plant::None, alloc)?;
        overlay.put_row(reader, row());
        overlay.set_reader_bloom(id, reader, ModBloom(1));
        assert!(overlay.take_row(reader)?.is_some());
        overlay.put_row(reader, row());
        assert!(CellDelta::masked(id, 2).wakes_bloom(overlay.reader_bloom(&id, reader)));
        Ok(())
    }

    #[test]
    fn retiring_a_head_refuses_an_inconsistent_restored_count() -> Result<(), EngineError> {
        let alloc = blaze_own::testing::heap().shared();
        let mut answer = Answer::new_in(alloc);
        let name = mk_name(Kind::Given, 1);
        let file = mk_name(Kind::FileItems, 1);
        answer.rows.insert(name, mk_row(name, Stage::Heads, file, Vec::new_in(alloc), alloc));
        let base = Key(name.subject);
        answer.restore_read_audit(base, ReadAuditRecord {
            base, heads: 0, signatures: 0, missing: core::iter::empty::<(Name, CellId)>(),
        }, alloc)?;
        let mut view = Overlay::new_in(answer, Gen(1), Plant::None, alloc)?;
        assert!(view.take_row(name)?.is_some());
        let (answer, work) = view.into_parts();
        assert!(matches!(answer.fold(work), Err(EngineError::Last {
            error: LastError::CertificateCount { column: "heads", .. }
        })));
        Ok(())
    }

    #[test]
    fn uncertified_non_cold_answer_keeps_missing_read_audit() -> Result<(), EngineError> {
        let alloc = blaze_own::testing::heap().shared();
        let mut answer = Answer::new_in(alloc);
        let existing = mk_name(Kind::Given, 1);
        let file = mk_name(Kind::FileItems, 1);
        answer.rows.insert(existing, mk_row(existing, Stage::Heads, file, Vec::new_in(alloc), alloc));
        // Simulate an uncertified decoded answer (`read_audit` is `None`, `rows` non-empty).
        assert!(matches!(answer.read_audit(), Err(EngineError::MissingReadAudit { serial: Gen(0) })));

        let work = build_cold_work(7, true, alloc)?;
        work.apply_to(&mut answer)?;
        assert!(matches!(answer.read_audit(), Err(EngineError::MissingReadAudit { serial: Gen(1) })));
        Ok(())
    }
}
