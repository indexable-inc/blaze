//! The lazy open's reads (drive.md, "The store under the command", point 7; D114 piece 3, with
//! the coordinator's three answers of 2026-11-16).
//!
//! The open reads the head and its manifest and maps NO segment. A segment is mapped at the
//! first probe that reaches it ([`Plain::find`]): one `Effect::Map` for that one row, its proof
//! made as the eager open made it (this boot's row or a sealed row gets index bounds checks), except an
//! unsealed segment of an earlier boot (the crash tail). That one is mapped and its length
//! compared with its row, then PARKED: its index is searched before the proof, only to decide
//! whether the one full check (`Verified::check`) is due, and the check runs whole at its FIRST
//! HIT, once a boot (recorded for the boot by the next flip, as the open's check was). A miss
//! in a parked run is a miss: its records count as lost until checked, and a key that matches
//! out of torn bytes is a 2^-256 event, never served unchecked.
//!
//! WHO CALLS WHAT. The main thread's gets go through [`Plain::find`] (in the command:
//! `Driven::get`): the nothing-changed command maps the one or two segments its certificate and
//! leaf table lie in, and no more. Pool tasks read through the lock-free handle (handle.rs),
//! which cannot map, so [`Plain::map_all`] is asked once, when the request's first pool task
//! is about to start (the certificate missed): every row mapped, every parked row checked
//! (a pool miss would recompute what the segment holds, which costs more than hashing it).
//! From then on the store is WHOLE (`eager`): every later generation is mapped as the eager open
//! mapped it, and the `&self` reads ([`Plain::get`], [`Plain::locate`]) answer for every row.
//! Foreground compaction maps its reachability dependencies and candidate rows in the
//! compaction state machine. A scrub asks [`Plain::map_all`].
//!
//! PROBE ORDER (answer Q1): one order, largest segment (by records) first, ties newest first.
//! A root is a NAME in the newest manifest, never a segment probe, and records are keyed by
//! content (two values under one key are refused), so the order cannot change an answer, only
//! how many probes a get makes. Computed once a generation ([`Plain::order_view`]).
//!
//! THE GRACE. A file retired by another process's compaction is unlinked [`GRACE_NS`] after
//! its retirement, and a generation read at the open names rows retired after it; a mapping
//! outlives an unlink, a map asked after it does not. So a map is asked within [`GRACE_NS`] of
//! the open or refused by name ([`StoreError::Lost`]): never a lost row taken for a power cut's.
//! A short command cannot reach it. A long-lived holder (the `blaze run` parent, any helper)
//! calls [`Plain::map_all`] once its child has started, off the path to `main`, and re-opens
//! the head whenever it needs a record committed after its own open.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;

use blaze_core::Effect;
use blaze_ids::ContentId;
use blaze_int::Int;
use blaze_own::{Erased, Share};
use blaze_keyed::{
    kind::{Namespace, ReservedTag, Tag},
    store::StoreError,
};

use super::super::format::{Entry, LostKind, Segment};
use super::super::par::{Par, Serial};
use super::super::verified::{ProofKind, Unverified, Verified};
use super::{GRACE_NS, Got, Phase, Placed, Plain, Plant, Then};
use crate::Key;
use super::super::extent::{EXTENT_TAG, ExtentError, ExtentLoc};

pub(in crate::plain) enum ExtentProbe {
    Map,
    Search,
    Hit(usize, ExtentLoc),
}

/// What one call of [`Plain::find`] came to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Probe {
    /// Found: its bytes are [`Plain::got`]'s.
    Hit(Found),
    /// No namespace asked holds the key: every row of theirs was probed (mapped, or parked and
    /// missed) and nothing held uncommitted answers.
    Absent,
    /// The next row in probe order is not mapped: one `Effect::Map` was pushed for it alone.
    /// Run the effects, hand the completion to [`Plain::complete`], and ask again.
    Map,
}

impl Probe {
    /// Shared by live probes and lazy snapshots that missed the unlink grace period.
    pub(in crate::plain) const LATE_MAP: &'static str = "named by the generation this process opened, and its first probe came more than the grace period after the open: another process's compaction may have unlinked it since; a command maps every segment (Driven::map_all) before its first pool task";
}

/// A record found by [`Plain::find`]: read it with [`Plain::got`]. A mapped segment's place is
/// valid for the life of the store (maps are never removed); a record held uncommitted is found
/// again by its key, held or (after a commit) in the segment the commit wrote.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Found {
    key: Key,
    tag: Tag,
    namespace: Namespace,
    at: At,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum At {
    Held,
    Mapped { map: usize, entry: Entry, digest: ContentId },
}

impl Found {
    pub fn key(&self) -> Key {
        self.key
    }

    pub fn tag(&self) -> Tag {
        self.tag
    }

    pub fn namespace(&self) -> Namespace {
        self.namespace
    }
}

/// What the gets of one process probed, for `--stats` ("probes per get: mean, most").
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Probes {
    /// Gets asked through [`Plain::find`] to an answer ([`Plain::count_get`]).
    pub gets: u64,
    /// Runs probed by them, mapped or parked.
    pub probes: u64,
    /// The most runs one get probed.
    pub most: u32,
}

impl<A: Allocator + Clone> Plain<A> {
    pub(crate) fn session_pinned(&self) -> bool {
        self.session_pinned
    }

    pub(crate) fn opened_ns(&self) -> u64 {
        self.opened_ns
    }

    /// The open, for a process that reads through the lock-free handle from its start (the
    /// handle's own open, a push of whole segments, the eager DST): every segment the
    /// generation names mapped at the open, an earlier boot's unsealed segment checked there,
    /// and every later generation mapped whole. The command's open is [`Plain::open`] (lazy).
    pub fn open_whole(&mut self, effects: &mut Vec<Effect>) {
        if !matches!(self.phase, Phase::New) {
            return;
        }
        self.eager = true;
        self.open(effects);
    }

    /// Whether every row is mapped (and every parked row checked) from now on: after
    /// [`Plain::map_all`] or [`Plain::open_whole`].
    pub fn whole(&self) -> bool {
        self.eager
    }

    /// `(segments mapped, segments named)` of this generation's local rows, for `--stats`
    /// ("segments mapped N of M named"). A parked row counts as mapped; a lost one as neither.
    pub fn mapped_of_named(&self) -> (u32, u32) {
        let mut mapped = 0u32;
        let mut named = 0u32;
        for seg in self.manifest.segments.iter().filter(|it| it.local && !self.dropped.contains(&it.id)) {
            named += 1;
            if self.by_id.contains_key(&seg.id) || self.unchecked.contains_key(&seg.id) {
                mapped += 1;
            }
        }
        (mapped, named)
    }

    /// What this process's gets probed.
    pub fn probes(&self) -> Probes {
        self.probes
    }

    /// One get ended (an answer, hit or absent): `before` is [`Probes::probes`] as it began.
    pub fn count_get(&mut self, before: u64) {
        let this = self.probes.probes.saturating_sub(before);
        self.probes.gets += 1;
        self.probes.most = self.probes.most.max(this.saturate::<u32>());
    }

    fn same_incarnation(live: &super::super::format::Segment, parked: &super::super::format::Segment) -> bool {
        live.local
            && live.id == parked.id
            && live.digest == parked.digest
            && live.generation == parked.generation
            && live.boot == parked.boot
            && live.sealed == parked.sealed
    }

    fn is_live_unmapped_segment(&self, parked: &super::super::format::Segment) -> bool {
        if self.by_id.contains_key(&parked.id) || self.dropped.contains(&parked.id) {
            return false;
        }
        if let Some(row) = self.extents.local_row(&self.manifest, parked.id, parked.digest) {
            return self.manifest.segments.get(row).is_some_and(|live| Self::same_incarnation(live, parked));
        }
        if self.extents.covers(&self.manifest) {
            return false;
        }
        self.manifest.segments.iter().any(|s| Self::same_incarnation(s, parked))
    }

    pub(super) fn prune_unchecked(&mut self) {
        if self.unchecked.is_empty() {
            return;
        }
        // Batch the live-unmapped test in manifest order to avoid a full scan per parked map.
        let mut parked = core::mem::take(&mut self.unchecked);
        for seg in &self.manifest.segments {
            if seg.local && !self.by_id.contains_key(&seg.id) && !self.dropped.contains(&seg.id) {
                if let std::collections::btree_map::Entry::Occupied(entry) = parked.entry(seg.id) {
                    if Self::same_incarnation(seg, entry.get().seg()) {
                        self.unchecked.insert(seg.id, entry.remove());
                    }
                }
            }
        }
    }

    /// The probe order of this generation: its local rows not lost, largest (records) first,
    /// ties newest (a later row) first. Called whenever a generation is adopted.
    #[blaze::max_complexity(O(N log N))]
    pub(super) fn order_view(&mut self) {
        self.prune_unchecked();
        let segs = &self.manifest.segments;
        let dropped = &self.dropped;
        for segment in segs {
            if let Some(mapped) = self.by_id.get(&segment.id).and_then(|&at| self.maps.get_mut(at)) {
                mapped.update_seal(segment);
            }
        }
        self.view.clear();
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) {
            self.view.extend_from_iter(segs.iter().enumerate().filter_map(|(row, seg)| {
                (seg.local && !dropped.contains(&seg.id)).then_some(row)
            }));
        }
        self.view.sort_unstable_by_key(|&row| core::cmp::Reverse((segs.get(row).map(|seg| seg.count), row)));
        self.last_hit = None;
    }

    /// The mapped segment of `row`, when it is mapped, proved and not lost.
    pub(crate) fn mapped_row(&self, row: usize) -> Option<usize> {
        let seg = self.manifest.segments.get(row)?;
        if self.dropped.contains(&seg.id) {
            return None;
        }
        self.by_id.get(&seg.id).copied().filter(|&map| self.maps.get(map).is_some_and(|m| m.seg().digest == seg.digest))
    }

    /// A short file id may outlive the generation that owned it. A collision cannot
    /// be treated as a miss either, since the id still occupies the mapping table.
    pub(super) fn checked_mapping(&self, seg: &Segment) -> Result<Option<usize>, StoreError> {
        let Some(&map) = self.by_id.get(&seg.id) else { return Ok(None) };
        if self.maps.get(map).map(|m| m.seg().digest) != Some(seg.digest) {
            return Err(StoreError::Lost {
                segment: seg.id,
                generation: self.manifest.generation,
                what: "the mapped segment has the same file id but a different digest",
            });
        }
        Ok(Some(map))
    }

    /// A directory hint can select a mapping, never create its proof.
    pub(in crate::plain) fn probe_extent(&mut self, key: Key, now_ns: u64, effects: &mut Vec<Effect>) -> Result<ExtentProbe, ExtentError> {
        self.check_ready_for_map()?;
        let Some((row, hit)) = self.extents.lookup(&self.manifest, key) else {
            return Ok(ExtentProbe::Search);
        };
        let seg = self.row_segment(row).ok_or(ExtentError::Conflict)?;
        if self.dropped.contains(&seg.id) || !self.cfg.reads.contains(&seg.namespace) {
            return Ok(ExtentProbe::Search);
        }
        if self.unchecked.contains_key(&seg.id) {
            let dropped_before = self.dropped.len();
            self.check_parked(seg.id);
            if self.dropped.len() != dropped_before {
                self.order_view();
                return Ok(ExtentProbe::Search);
            }
        }
        let Some(map) = self.by_id.get(&seg.id).copied() else {
            self.ask_map(row, now_ns, effects)?;
            return Ok(ExtentProbe::Map);
        };
        if self.maps.get(map).ok_or(ExtentError::Conflict)?.seg().digest != seg.digest {
            return Err(ExtentError::Conflict);
        }
        if !hit.checked {
            let Some((_, entry)) = self.probe_counted(map, &key) else {
                return Ok(ExtentProbe::Search);
            };
            if self.maps.get(map).ok_or(ExtentError::Conflict)?.extent_location(entry)? != hit.loc {
                return Ok(ExtentProbe::Search);
            }
            self.extents.insert(key, hit.loc, true);
        }
        self.note_relied_mapped(map, key.0, EXTENT_TAG);
        Ok(ExtentProbe::Hit(map, hit.loc))
    }

    /// A canonical lookup after a missing or torn directory has no proof of
    /// admission. Check the payload once before remembering the location.
    pub(in crate::plain) fn recover_extent(&mut self, found: Found) -> Result<Option<(usize, ExtentLoc)>, ExtentError> {
        let At::Mapped { map, entry, .. } = found.at else { return Ok(None) };
        if entry.tag != EXTENT_TAG {
            return Ok(None);
        }
        let (verified, _, _) = self.found_payload(found).ok_or(ExtentError::Conflict)?;
        let loc = verified.extent_location(entry)?;
        if self.extents.row(&self.manifest, loc).is_none() || self.dropped.contains(&loc.segment) {
            return Ok(None);
        }
        if !verified.lend_extent(loc, self.generation())?.verify_bytes() {
            return Err(ExtentError::DigestMismatch);
        }
        self.extents.insert(found.key, loc, true);
        self.extents.repair = true;
        Ok(Some((map, loc)))
    }

    /// [`Plain::find`] in [`super::PlainConfig::reads`], in their order.
    pub fn find_read(&mut self, key: &Key, now_ns: u64, effects: &mut Vec<Effect>) -> Result<Probe, StoreError> {
        // Moved out and back (no allocation): `find` takes `&mut self` and the namespaces.
        // An empty vector in the store's allocator holds no block (`new_in` does not allocate).
        let reads = core::mem::replace(&mut self.cfg.reads, Vec::new_in(self.alloc.clone()));
        let out = self.find(&reads, key, now_ns, effects);
        self.cfg.reads = reads;
        let out = out?;
        if let Probe::Hit(Found { key, at: At::Mapped { map, entry, .. }, .. }) = out {
            self.note_relied_mapped(map, key.0, entry.tag);
        }
        Ok(out)
    }

    /// Keep row indices stable for the complete lookup, including early hits and errors.
    fn with_probe_view(&mut self, lookup: impl FnOnce(&mut Self) -> Result<Probe, StoreError>) -> Result<Probe, StoreError> {
        self.check_ready_for_map()?;
        let dropped_before = self.dropped.len();
        let result = lookup(self);
        if self.dropped.len() != dropped_before {
            self.order_view();
        }
        result
    }

    /// The record under `key` in `spaces` (asked in their order: in each, what this process
    /// holds uncommitted, then already-mapped rows, then an optional creation-generation hint,
    /// then remaining unmapped rows in probe order with verified Ribbon filtering), mapping at
    /// most ONE segment a call: see the module's docs. The store must be ready (not mid-commit).
    pub fn find(&mut self, spaces: &[Namespace], key: &Key, now_ns: u64, effects: &mut Vec<Effect>) -> Result<Probe, StoreError> {
        self.with_probe_view(|store| store.find_in_view(spaces, key, now_ns, effects))
    }

    fn find_in_view(&mut self, spaces: &[Namespace], key: &Key, now_ns: u64, effects: &mut Vec<Effect>) -> Result<Probe, StoreError> {
        let hint_gen = self.hint_gen;
        let every = self.plant() == Plant::IgnoresNamespace;
        for space in spaces {
            if let Some((_, entry)) = self.held_in(*space, key) {
                return Ok(Probe::Hit(Found { key: *key, tag: entry.tag, namespace: *space, at: At::Held }));
            }
            // Pass 1: probe already-mapped segments first (zero syscalls / zero mmaps), starting
            // with the most recently hit segment for intra-commit locality (root -> pointer -> lines).
            // Uses single-pass `probe_counted` so Ribbon is hashed at most ONCE per segment.
            if !self.maps.is_empty() {
                let mut tried_last: Option<usize> = None;
                let last = self.last_hit.and_then(|row| {
                    let seg = self.manifest.segments.get(row)?;
                    if !seg.local || (!every && seg.namespace != *space) {
                        return None;
                    }
                    Some((row, seg.namespace, self.mapped_row(row)?))
                });
                if let Some((last_row, namespace, map)) = last {
                    tried_last = Some(last_row);
                    if let Some((map, entry)) = self.probe_counted(map, key) {
                        let mapped = self.maps.get(map).ok_or(StoreError::Other { what: "last-hit mapping disappeared" })?;
                        return Ok(Probe::Hit(Found { key: *key, tag: entry.tag, namespace, at: At::Mapped { map, entry, digest: mapped.seg().digest } }));
                    }
                }
                for i in 0..self.view.len() {
                    let Some(&row) = self.view.get(i) else {
                        break;
                    };
                    if tried_last == Some(row) {
                        continue;
                    }
                    let Some(&seg) = self.manifest.segments.get(row) else {
                        continue;
                    };
                    if (!every && seg.namespace != *space) || self.dropped.contains(&seg.id) {
                        continue;
                    }
                    let Some(map) = self.checked_mapping(&seg)? else {
                        continue;
                    };
                    if let Some((map, entry)) = self.probe_counted(map, key) {
                        self.last_hit = Some(row);
                        return Ok(Probe::Hit(Found { key: *key, tag: entry.tag, namespace: seg.namespace, at: At::Mapped { map, entry, digest: seg.digest } }));
                    }
                }
            }
            // When the store is whole (`self.eager`), every non-dropped local segment is already
            // mapped in `self.by_id` and was probed in Pass 1: skip unmapped Passes 2 and 3.
            if self.eager {
                if every {
                    break;
                }
                continue;
            }
            // Passes 2 and 3: hinted generation first, then the rest in probe order.
            // Each row reaches the Ribbon filter and parked lookup at most once.
            for hinted in [true, false] {
                if hinted && hint_gen.is_none() {
                    continue;
                }
                for i in 0..self.view.len() {
                    let &row = self.view.get(i).ok_or(StoreError::Unfinished { what: "probe view changed during lookup" })?;
                    let seg = self.row_segment(row).ok_or(StoreError::Unfinished { what: "missing probe manifest row" })?;
                    if (hint_gen == Some(seg.generation)) != hinted || (!every && seg.namespace != *space) || self.dropped.contains(&seg.id) {
                        continue;
                    }
                    if self.by_id.contains_key(&seg.id) || !self.may_contain_row(row, key) {
                        continue;
                    }
                    if let Some(probe) = self.probe_row(row, key, now_ns, effects)? {
                        if matches!(probe, Probe::Hit(_)) {
                            self.last_hit = Some(row);
                        }
                        return Ok(probe);
                    }
                }
            }
            if every {
                break;
            }
        }
        if every {
            if let Some((namespace, entry)) = self.held.iter().chain(self.sealed.iter()).find_map(|held| held.entry(key).map(|entry| (held.batch.namespace(), *entry))) {
                return Ok(Probe::Hit(Found { key: *key, tag: entry.tag, namespace, at: At::Held }));
            }
        }
        Ok(Probe::Absent)
    }

    /// One row of a lookup, `row` not lost: `Some(Hit)`; `Some(Map)` when it is not mapped yet
    /// (one `Effect::Map` pushed for it alone); `None` when it does not hold `key` (a miss in a
    /// parked run is a miss; a parked run that names it is checked whole now, its first hit).
    fn probe_row(&mut self, row: usize, key: &Key, now_ns: u64, effects: &mut Vec<Effect>) -> Result<Option<Probe>, StoreError> {
        let seg = self.row_segment(row).ok_or(StoreError::Unfinished { what: "missing probe manifest row" })?;
        let hit = |map: usize, entry: Entry| Probe::Hit(Found { key: *key, tag: entry.tag, namespace: seg.namespace, at: At::Mapped { map, entry, digest: seg.digest } });
        if self.by_id.contains_key(&seg.id) {
            return Err(StoreError::Unfinished { what: "probe requested for an already mapped segment" });
        }
        if let Some(parked) = self.unchecked.get(&seg.id) {
            self.probes.probes += 1;
            if !parked.names(key) {
                // A miss in an unproved run is a miss: nothing of it is served.
                return Ok(None);
            }
            // Its first hit: the one full check, now. Lost by its check (reported), or its
            // proved index does not hold the key: a miss.
            self.check_parked(seg.id);
            return Ok(self.mapped_row(row).and_then(|map| self.probe(map, key)).map(|(map, entry)| hit(map, entry)));
        }
        self.ask_map(row, now_ns, effects)?;
        Ok(Some(Probe::Map))
    }

    /// The rows a replaceable record's read walks: `space`'s rows held here, NEWEST first (the
    /// manifest's order is the commit order: a commit appends its rows, a commit of bytes named
    /// already moves that row to the end, and a merge replaces a contiguous run of a
    /// namespace's rows in place: `build` and `plan`). Not [`Plain::order_view`]'s order
    /// (largest first), which serves content-keyed records, equal in every row.
    pub(super) fn newest_rows(&self, space: Namespace) -> impl Iterator<Item = usize> + '_ {
        let rows = self.manifest.segments.len();
        let oldest = self.plant() == Plant::PointerOldest;
        (0..rows).map(move |i| if oldest { i } else { rows - 1 - i }).filter(move |&row| {
            self.manifest.segments.get(row).is_some_and(|seg| {
                seg.local && seg.namespace == space && !self.dropped.contains(&seg.id)
            })
        })
    }

    /// The NEWEST record under `key` in `space`: what this process holds uncommitted, then the
    /// rows of `space` newest first ([`Plain::newest_rows`]), the first that holds it answering;
    /// a row is mapped at its first probe, as [`Plain::find`] maps. What a pointer is read by
    /// ([`ReservedTag::Pointer`]): its newer value lies in a later row. At most one probe a row,
    /// so at most [`super::SEGMENTS_MOST`] (the tiered merge's bound: `Tiers`; and the
    /// rows committed since the last cleanup) a read. Ordinary lookups allocate nothing.
    /// Dropping a corrupt parked map also rebuilds the probe order after the lookup.
    #[blaze::max_complexity(O(N log N))]
    pub fn find_newest(&mut self, space: Namespace, key: &Key, now_ns: u64, effects: &mut Vec<Effect>) -> Result<Probe, StoreError> {
        self.with_probe_view(|store| store.find_newest_in_view(space, key, now_ns, effects))
    }

    fn find_newest_in_view(&mut self, space: Namespace, key: &Key, now_ns: u64, effects: &mut Vec<Effect>) -> Result<Probe, StoreError> {
        if let Some((_, entry)) = self.held_in(space, key) {
            return Ok(Probe::Hit(Found { key: *key, tag: entry.tag, namespace: space, at: At::Held }));
        }
        let rows = self.manifest.segments.len();
        let oldest = self.plant() == Plant::PointerOldest;
        for i in 0..rows {
            let row = if oldest { i } else { rows - 1 - i };
            let seg = self.row_segment(row).ok_or(StoreError::Unfinished { what: "missing probe manifest row" })?;
            if !seg.local || seg.namespace != space || self.dropped.contains(&seg.id) {
                continue;
            }
            if let Some(map) = self.checked_mapping(&seg)? {
                if let Some((map, entry)) = self.probe_counted(map, key) {
                    return Ok(Probe::Hit(Found { key: *key, tag: entry.tag, namespace: seg.namespace, at: At::Mapped { map, entry, digest: seg.digest } }));
                }
                continue;
            }
            if !self.may_contain_row(row, key) {
                continue;
            }
            if let Some(probe) = self.probe_row(row, key, now_ns, effects)? {
                return Ok(probe);
            }
        }
        Ok(Probe::Absent)
    }

    /// [`Plain::find_newest`] over the mapped rows alone, committed records only: the map index
    /// and the entry. The commit's layout and compaction ask it, over a whole store.
    pub(crate) fn newest_mapped(&self, space: Namespace, key: &Key) -> Option<(usize, Entry)> {
        self.newest_rows(space)
            .filter_map(|row| self.mapped_row(row))
            .find_map(|at| self.probe(at, key))
    }

    /// A copied handle can come from another store. Bind its map slot to the
    /// segment digest and check its range against this particular mapping.
    fn found_payload(&self, found: Found) -> Option<(&Verified, Entry, &[u8])> {
        let At::Mapped { map, entry, digest } = found.at else { return None };
        let mapped = self.maps.get(map)?;
        if mapped.seg().digest != digest || mapped.seg().namespace != found.namespace {
            return None;
        }
        let Ok(start) = entry.at.narrow::<usize>() else { return None };
        let bytes = mapped.bytes().get(start..)?.get(..entry.len.widen_to::<usize>())?;
        Some((mapped, entry, bytes))
    }

    /// Reads a handle from this store in place. A missing record or an incompatible
    /// mapping returns an empty slice with the original tag and namespace.
    pub fn got(&self, found: Found) -> Got<'_> {
        let absent = || Got { tag: found.tag, namespace: found.namespace, bytes: &[] };
        let resolved = if matches!(found.at, At::Held) {
            if let Some(got) = self.held_get(found.namespace, &found.key) {
                return got;
            }
            // Committed since the lookup. A pointer follows the newest row.
            let committed = if ReservedTag::Pointer.is(found.tag) {
                self.newest_mapped(found.namespace, &found.key)
            } else {
                self.find_in(core::slice::from_ref(&found.namespace), &found.key)
            };
            let Some((map, entry)) = committed else { return absent() };
            let Some(mapped) = self.maps.get(map) else { return absent() };
            Found { at: At::Mapped { map, entry, digest: mapped.seg().digest }, tag: entry.tag, ..found }
        } else {
            found
        };
        let Some((mapped, entry, bytes)) = self.found_payload(resolved) else { return absent() };
        let mut checks = self.checks.get();
        checks.reads = checks.reads.saturating_add(1);
        self.checks.set(checks);
        Got { tag: entry.tag, namespace: mapped.seg().namespace, bytes }
    }

    /// Where what [`Plain::find`] found lies, for a `pread` into the caller's buffer; `None`
    /// for a record held uncommitted or an incompatible mapping.
    #[blaze::max_complexity(O(1))]
    pub fn placed(&self, found: Found) -> Option<Placed> {
        let (mapped, entry, _) = self.found_payload(found)?;
        Some(Placed { key: found.key, tag: entry.tag, namespace: mapped.seg().namespace, segment: mapped.seg().digest, file: mapped.file().share(), at: entry.at, len: entry.len })
    }

    /// One row's map asked, within the grace of the open (see the module's docs) or while this
    /// process holds an active on-disk session lease pinning its open generation against GC.
    fn ask_map(&mut self, row: usize, now_ns: u64, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        let seg = self.row_segment(row).ok_or(StoreError::Unfinished { what: "missing probe manifest row" })?;
        if !self.session_pinned && now_ns.saturating_sub(self.opened_ns) > GRACE_NS {
            return Err(StoreError::Lost { segment: seg.id, generation: self.manifest.generation, what: Probe::LATE_MAP });
        }
        // A single outstanding probe always owns slot zero, even when the
        // manifest row is near the end of a large store.
        self.phase = Phase::Mapping { left: 1, then: Then::Probe };
        self.queue_map(row, seg.id, effects);
        Ok(())
    }

    /// Whether a map completing now parks an earlier boot's unsealed segment (a probe's map)
    /// rather than checking it at once (the open's eager maps, [`Plain::map_all`]'s).
    pub(super) fn parks(&self) -> bool {
        matches!(self.phase, Phase::Mapping { then: Then::Probe, .. })
    }

    /// An earlier boot's unsealed segment, mapped by a probe: its length compared with its row
    /// (a number in hand), then parked until its first hit. A file of another length is lost by
    /// name, as the full check would lose it.
    pub(super) fn park(&mut self, unverified: Unverified) -> Result<(), StoreError> {
        let seg = *unverified.seg();
        if !self.is_live_unmapped_segment(&seg) {
            return Ok(());
        }
        if unverified.len() != seg.file_len() {
            let file = self.segment_file(seg.id);
            let why = format!(
                "it was written in an earlier boot and did not survive its end whole (its file is {} bytes, its generation names {}): a power cut before the kernel wrote it back; its records are dropped",
                unverified.len(),
                seg.file_len()
            );
            self.lose(seg, file, LostKind::NotWhole, why);
            return Ok(());
        }
        self.unchecked.insert(seg.id, unverified);
        Ok(())
    }

    /// The parked segment `id`'s one full check (its first hit, or [`Plain::map_all`]): proved
    /// into the maps and recorded for the boot by the next flip, or lost by name.
    pub(super) fn check_parked(&mut self, id: u64) {
        self.check_parked_par(id, &Serial);
    }

    /// Parallel twin of [`Plain::check_parked`]: verifies large parked segments (`>= 128 KiB`)
    /// through [`Plain::check_map_par`] using `par`.
    pub(super) fn check_parked_par<P: Par>(&mut self, id: u64, par: &P) {
        let Some(unverified) = self.unchecked.remove(&id) else { return };
        if !self.is_live_unmapped_segment(unverified.seg()) {
            return;
        }
        self.verify_parked_live_par(id, unverified, par);
    }

    fn verify_parked_live_par<P: Par>(&mut self, id: u64, unverified: Unverified, par: &P) {
        #[cfg(not(test))]
        let proved = self.check_map_par(unverified, par);
        #[cfg(test)]
        let proved = if self.plant() == Plant::TrustsUnchecked {
            // The planted bug: a hit in an unproved run served with no check.
            Ok(self.trust_for_a_plant(unverified))
        } else {
            self.check_map_par(unverified, par)
        };
        match proved {
            Ok(proved) => {
                if self.plant() != Plant::TrustsUnchecked {
                    self.checked.insert(id);
                    self.report.checked += 1;
                }
                self.register_map(proved);
            }
            Err((seg, file, what)) => {
                let why = format!("it was written in an earlier boot and did not survive its end whole ({what}): a power cut before the kernel wrote it back; its records are dropped");
                self.lose(seg, file, LostKind::NotWhole, why);
            }
        }
    }

    /// Every row of this generation mapped and every parked row checked, then whole for good:
    /// restricted to explicit maintenance, scrub, GC, and whole-store audit paths so no CLI or
    /// JIT startup path can accidentally scan a 33 GiB store on boot (Rule 16, Rule 54).
    /// `false`: whole already, nothing asked. Within the grace of the open (see the module's docs).
    pub fn map_all_for_maintenance(&mut self, now_ns: u64, effects: &mut Vec<Effect>) -> Result<bool, StoreError> {
        self.map_all_par_for_maintenance(now_ns, &Serial, effects)
    }

    /// Parallel twin of [`Plain::map_all_for_maintenance`]: checks parked earlier-boot segments through `par`.
    pub fn map_all_par_for_maintenance<P: Par>(&mut self, now_ns: u64, par: &P, effects: &mut super::EffectList) -> Result<bool, StoreError> {
        if let Some(why) = &self.broken {
            return Err(why.clone());
        }
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        if self.eager {
            return Ok(false);
        }
        // all_mapped_par will discard stale parked mappings. Exclude them before
        // computing the outstanding map requests so no live row is left unread.
        self.prune_unchecked();
        let late = !self.session_pinned && now_ns.saturating_sub(self.opened_ns) > GRACE_NS;
        let mut to_map = 0usize;
        let mut sealed_to_map = 0usize;
        for seg in &self.manifest.segments {
            if !seg.local || self.dropped.contains(&seg.id) || self.checked_mapping(seg)?.is_some() || self.unchecked.contains_key(&seg.id) {
                continue;
            }
            if late {
                return Err(StoreError::Lost { segment: seg.id, generation: self.manifest.generation, what: Probe::LATE_MAP });
            }
            to_map = to_map.saturating_add(1);
            if self.boot.proof(seg) == ProofKind::Sealed {
                sealed_to_map = sealed_to_map.saturating_add(1);
            }
        }
        if to_map == 0 {
            self.mapped_par(Then::All, par, effects);
            return Ok(true);
        }
        self.reserve_maps(to_map, sealed_to_map, effects);
        let mut left = 0u32;
        let len = self.manifest.segments.len();
        for row in 0..len {
            let Some(seg) = self.manifest.segments.get(row).copied() else { continue };
            if !seg.local || self.by_id.contains_key(&seg.id) || self.dropped.contains(&seg.id) || self.unchecked.contains_key(&seg.id) {
                continue;
            }
            self.queue_map(row, seg.id, effects);
            left = left.saturating_add(1);
        }
        if left == 0 {
            self.mapped_par(Then::All, par, effects);
        } else {
            self.phase = Phase::Mapping { left, then: Then::All };
        }
        Ok(true)
    }

    /// [`Then::All`]'s end: every parked row checked, whole from now on.
    pub(super) fn all_mapped(&mut self) {
        self.all_mapped_par(&Serial);
    }

    /// Parallel twin of [`Plain::all_mapped`]: checks every parked row through `par`.
    pub(super) fn all_mapped_par<P: Par>(&mut self, par: &P) {
        self.prune_unchecked();
        let parked = core::mem::take(&mut self.unchecked);
        for (id, unverified) in parked {
            self.verify_parked_live_par(id, unverified, par);
        }
        self.order_view();
        self.eager = true;
    }
}

#[cfg(test)]
mod tests {
    use std::alloc::Global;

    use blaze_core::Mapping;
    use blaze_keyed::exec::RecordRef;
    use blaze_mem::Frame;

    use super::{ContentId, Key, Namespace, Phase, Plain, Probe, ProofKind, Serial, Tag, Unverified};
    use crate::must_ok;
    use crate::plain::{format::{Segment, seal_segment}, lazy_tests::cfg, test_root};

    fn parked_tail(root: &Frame, corrupt: bool) -> Plain<&Frame> {
        let mut store = Plain::new(cfg(2, 2, root), root);
        let mut bytes = Vec::new_in(Global);
        let record = RecordRef { key: ContentId([1; 32]), tag: Tag(1) };
        let desc = must_ok(seal_segment(Namespace::LOCAL, &[(record, b"tail")], &mut bytes), "segment");
        let mut seg = Segment::of(&desc, must_ok(u64::try_from(bytes.len()), "segment length fits"));
        seg.boot = 1;
        seg.generation = 1;
        assert_eq!(store.boot.proof(&seg), ProofKind::Check);
        store.manifest.generation = 1;
        store.manifest.segments.push(seg);
        store.phase = Phase::Ready;
        store.order_view();
        if corrupt {
            bytes[0] ^= 1;
        }
        let file = store.segment_file(seg.id);
        must_ok(store.park(Unverified::new(seg, file, Mapping::copy(&bytes))), "park");
        assert!(store.unchecked.contains_key(&seg.id));
        store
    }

    #[test]
    fn retired_parked_maps_are_neither_registered_nor_reported_lost() {
        for corrupt in [false, true] {
            let root = test_root();
            let mut store = parked_tail(&root, corrupt);
            store.manifest.generation += 1;
            store.manifest.segments.clear();
            store.order_view();
            assert!(store.unchecked.is_empty());
            store.all_mapped_par(&Serial);
            assert!(store.checked_ids.is_empty());
            assert!(store.maps.is_empty());
            assert!(store.report.lost.is_empty());
            assert!(store.dropped.is_empty());
        }
    }

    #[test]
    fn first_hit_drops_a_corrupt_tail_after_the_lookup() {
        for newest in [false, true] {
            let root = test_root();
            let mut store = parked_tail(&root, true);
            let mut effects = Vec::new_in(Global);
            let key = Key(ContentId([1; 32]));
            let answer = if newest {
                store.find_newest(Namespace::LOCAL, &key, 0, &mut effects)
            } else {
                store.find(&[Namespace::LOCAL], &key, 0, &mut effects)
            };
            assert_eq!(must_ok(answer, "lookup"), Probe::Absent);
            assert_eq!(store.dropped.len(), 1);
            assert!(store.view.is_empty());
            assert!(effects.is_empty());
        }
    }

    #[test]
    fn maintenance_remaps_a_replaced_parked_segment_before_becoming_eager() {
        let root = test_root();
        let mut store = parked_tail(&root, false);
        store.manifest.generation += 1;
        store.manifest.segments[0].generation += 1;
        let mut effects = Vec::new_in(Global);
        assert!(must_ok(store.map_all_for_maintenance(0, &mut effects), "request map"));
        assert!(!store.whole());
        assert!(store.unchecked.is_empty());
        assert_eq!(effects.len(), 1);
    }

    #[test]
    fn a_short_id_collision_cannot_answer_a_probe() {
        let root = test_root();
        let mut store = parked_tail(&root, false);
        let id = store.manifest.segments[0].id;
        store.check_parked(id);
        store.manifest.segments[0].digest.0[31] ^= 1;
        store.order_view();
        let mut effects = Vec::new_in(Global);
        let key = Key(ContentId([1; 32]));
        assert!(matches!(store.find(&[Namespace::LOCAL], &key, 0, &mut effects), Err(super::StoreError::Lost { .. })));
        assert!(matches!(store.find_newest(Namespace::LOCAL, &key, 0, &mut effects), Err(super::StoreError::Lost { .. })));
        assert!(effects.is_empty());
    }

    #[test]
    fn completing_all_maps_removes_the_corrupt_tail_from_probe_order() {
        let root = test_root();
        let mut store = parked_tail(&root, true);
        let id = store.manifest.segments[0].id;
        assert_eq!(store.view.as_slice(), &[0]);
        store.all_mapped_par(&Serial);
        assert!(store.dropped.contains(&id));
        assert!(store.view.is_empty());
        assert!(store.unchecked.is_empty());
        assert!(store.maps.is_empty());
    }
}
